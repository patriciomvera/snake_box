import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 136904835899593) (lf 286739) (lf 286739)) (node (lf 29139809902627) (lf 3522869) (lf 29139809902627) (lf 29139809902627)) (node (lf 855787295844221082) (lf 128655343566906) (lf 855787295844221082) (lf 855787295844221082)) (lf 8855378520966094717072)) (node (node (lf 1433759) (lf 1957999) (lf 1433759) (lf 1433759)) (node (lf 128104447385737) (lf 3449251) (lf 128104447385737) (lf 128104447385737)) (node (lf 105015911309487) (lf 16107995236) (lf 105015911309487) (lf 105015911309487)) (lf 53332287234073)) (node (node (lf 118208171548823) (lf 1153058409375531192) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040583343) (lf 13422362631) (lf 16040583343) (lf 16040583343)) (lf 125907571876035) (lf 123709890978005)) (node (node (lf 10805813403) (lf 9482761497348356702400) (lf 10805813403) (lf 10805813403)) (node (lf 855785096552530070) (lf 116558433779736) (lf 855785096552530070) (lf 855785096552530070)) (lf 129206509478091) (lf 123710025179345))) (node (node (node (lf 303109) (lf 1630363545496281130) (lf 303109) (lf 303109)) (node (lf 125906229436579) (lf 3195205) (lf 125906229436579) (lf 125906229436579)) (node (lf 68723839311917) (lf 139650862661696) (lf 68723839311917) (lf 68723839311917)) (lf 1531274456747122756)) (node (node (lf 1812127763) (lf 132507192107241) (lf 1812127763) (lf 1812127763)) (node (lf 102816082665643) (lf 3539327) (lf 102816082665643) (lf 102816082665643)) (node (lf 96718788228421268288176160) (lf 139654620758136) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 136903762026697)) (node (node (lf 84628054252200188107210760) (lf 140754468700348) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 7084346957107568115856) (lf 1966215) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 56630151028807) (lf 9298167940976811344076)) (node (node (lf 6375596055) (lf 3195149) (lf 6375596055) (lf 6375596055)) (node (lf 66524816023605) (lf 116559507521576) (lf 66524816023605) (lf 66524816023605)) (lf 7315529805) (lf 9445746396616225063072))) (node (node (node (lf 79790579942186610048679940) (lf 1071985919098699946) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 96218610196643) (lf 3424597) (lf 96218610196643) (lf 96218610196643)) (node (lf 139101174472885) (lf 14227914836) (lf 139101174472885) (lf 139101174472885)) (lf 1761367)) (node (node (lf 29139004497941) (lf 141303419314353) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315234859) (lf 14362386518) (lf 7315234859) (lf 7315234859)) (lf 9445602264933595545776) (lf 12765570287955624935450)) (node (node (lf 7969822190145161576584) (lf 70927023841401) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1387141674337476644) (lf 12885426193) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 99135754491495030974873608) (lf 123710025195735)) (node (node (lf 53328528793625) (lf 3277079) (lf 53328528793625) (lf 53328528793625)) (node (lf 136901614297257) (lf 117659824472116) (lf 136901614297257) (lf 136901614297257)) (lf 5436465227) (lf 128108474425541))) (node (node (node (lf 1417373) (lf 130307900350637) (lf 1417373) (lf 1417373)) (node (lf 89464347790445215167578120) (lf 3539297) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 35738356211759) (lf 125358956118106) (lf 35738356211759) (lf 35738356211759)) (lf 48934106603593)) (node (node (lf 117110136348821) (lf 1040487) (lf 117110136348821) (lf 117110136348821)) (node (lf 8707709976289488486564) (lf 17046683653) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15235375299) (lf 999919527894007962)) (node (node (lf 120409073901723) (lf 141304358969537) (lf 120409073901723) (lf 120409073901723)) (node (lf 846777897163571364) (lf 15704342545) (lf 846777897163571364) (lf 846777897163571364)) (lf 128106595131529) (lf 9371954918371161194702)) (node (node (lf 8265006124671624741008) (lf 3227943) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1531963) (lf 123157516910646) (lf 1531963) (lf 1531963)) (lf 8781650092566125297862) (lf 7449927719)))) (node (node (node (node (lf 1204357) (lf 136905372803241) (lf 1204357) (lf 1204357)) (node (lf 55528894275619) (lf 3440955) (lf 55528894275619) (lf 55528894275619)) (node (lf 1548349) (lf 139650460008506) (lf 1548349) (lf 1548349)) (lf 14698586323)) (node (node (lf 1187857) (lf 140203907735787) (lf 1187857) (lf 1187857)) (node (lf 8560118009301034123428) (lf 3187075) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 140200551866527) (lf 15704342630) (lf 140200551866527) (lf 140200551866527)) (lf 119311441764553)) (node (node (lf 118209782145171) (lf 1711438235534458972) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737416622121) (lf 14362001415) (lf 35737416622121) (lf 35737416622121)) (lf 117111747322053) (lf 121510733455565)) (node (node (lf 10805813397) (lf 3219847) (lf 10805813397) (lf 10805813397)) (node (lf 1515577) (lf 125354526933016) (lf 1515577) (lf 1515577)) (lf 129206509461699) (lf 123710025113761))) (node (node (node (lf 1351813) (lf 131407546245291) (lf 1351813) (lf 1351813)) (node (lf 125906229502117) (lf 3424585) (lf 125906229502117) (lf 125906229502117)) (node (lf 95507501207548606221221916) (lf 123158724870216) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 12544200349672429617172)) (node (node (lf 14161191059) (lf 141303419363561) (lf 14161191059) (lf 14161191059)) (node (lf 129205167038635) (lf 10201636888) (lf 129205167038635) (lf 129205167038635)) (lf 106115691421873) (lf 123709622395033)) (node (node (lf 119307280507029) (lf 8658083935) (lf 119307280507029) (lf 119307280507029)) (node (lf 12282405043) (lf 17046683655) (lf 12282405043) (lf 12282405043)) (lf 118211393167559) (lf 9298154428528259072156)) (node (node (lf 10805829783) (lf 3326221) (lf 10805829783) (lf 10805829783)) (node (lf 35737953443865) (lf 125355600674856) (lf 35737953443865) (lf 35737953443865)) (lf 14027432139) (lf 15772442819))) (node (node (node (lf 7379382255801213173892) (lf 59930565189677) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 783718705347707014) (lf 3359067) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 139100905971869) (lf 138552693194836) (lf 139100905971869) (lf 139100905971869)) (lf 122610110881943)) (node (node (lf 83417800140907063963435012) (lf 8892402629997261095088) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7315365933) (lf 15033475168) (lf 7315365933) (lf 7315365933)) (lf 9445602263833815416992) (lf 122610379350219)) (node (node (lf 50031738724379) (lf 70927023808577) (lf 50031738724379) (lf 50031738724379)) (node (lf 11363464596172608667668) (lf 14227767313) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 114912455614661) (lf 123710025162959)) (node (node (lf 53330676293657) (lf 3473689) (lf 53330676293657) (lf 53330676293657)) (node (lf 136902151184565) (lf 12080431156) (lf 136902151184565) (lf 136902151184565)) (lf 7449731147) (lf 125909316706469))) (node (node (node (lf 253969) (lf 132507057823949) (lf 253969) (lf 253969)) (node (lf 97318121824421) (lf 3506533) (lf 97318121824421) (lf 97318121824421)) (node (lf 69823216705567) (lf 136354072559706) (lf 69823216705567) (lf 69823216705567)) (lf 66526963769431)) (node (node (lf 7822230220957683957892) (lf 843831) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228243499) (lf 10200743943) (lf 4228243499) (lf 4228243499)) (lf 55530236715075) (lf 53332555816989)) (node (node (lf 981886983952629915) (lf 141304224751857) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 846777897163456660) (lf 16643981329) (lf 846777897163456660) (lf 846777897163456660)) (lf 8560262138234951729288) (lf 9371954918370892693662)) (node (node (lf 1306066984232058915) (lf 3522857) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 1414163272302936090) (lf 16107618358) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 53331750395977) (lf 57731273498697)))) (node (node (node (node (lf 1335431) (lf 1117024664621449384) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 3309887) (lf 55528894341157) (lf 55528894341157)) (node (lf 33539064504365) (lf 119859653066816) (lf 33539064504365) (lf 33539064504365)) (lf 14430134467)) (node (node (lf 663569) (lf 140203907735727) (lf 663569) (lf 663569)) (node (lf 8560118009301034107016) (lf 3416479) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 9371810785588751548590) (lf 17046683750) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 136904298930391)) (node (node (lf 7896026202252887867526) (lf 1711436585126035516) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 132503030849709) (lf 15033171975) (lf 132503030849709) (lf 132503030849709)) (lf 7822338331541218279556) (lf 139103053766813)) (node (node (lf 14832345237) (lf 3449251) (lf 14832345237) (lf 14832345237)) (node (lf 66524279136309) (lf 136349643374616) (lf 66524279136309) (lf 66524279136309)) (lf 1053955576194228418) (lf 141302345474209))) (node (node (node (lf 319495) (lf 131407411962059) (lf 319495) (lf 319495)) (node (lf 8412526040113556504708) (lf 3162443) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 139101174472891) (lf 16107765832) (lf 139101174472891) (lf 139101174472891)) (lf 121510599237781)) (node (node (lf 12013756563) (lf 141303419363505) (lf 12013756563) (lf 12013756563)) (node (lf 129205167022243) (lf 12214255621) (lf 129205167022243) (lf 129205167022243)) (lf 141300197744825) (lf 8265118743802991411352)) (node (node (lf 119307817394325) (lf 141304358756543) (lf 119307817394325) (lf 119307817394325)) (node (lf 12550856883) (lf 11274616849) (lf 12550856883) (lf 12550856883)) (lf 963883583378350214) (lf 53332690034767)) (node (node (lf 12819095707) (lf 3260687) (lf 12819095707) (lf 12819095707)) (node (lf 106115288719541) (lf 136350717116456) (lf 106115288719541) (lf 106115288719541)) (lf 14027432133) (lf 59930430971973))) (node (node (node (lf 630801) (lf 68726792429613) (lf 630801) (lf 630801)) (node (lf 1384489) (lf 3342685) (lf 1384489) (lf 1384489)) (node (lf 9298023808194401632412) (lf 125358687682646) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 122609976533143)) (node (node (lf 99516071190675) (lf 1859795) (lf 99516071190675) (lf 99516071190675)) (node (lf 12684992683) (lf 1089638) (lf 12684992683) (lf 12684992683)) (lf 13356277955) (lf 122610245066955)) (node (node (lf 10404368998033204142098) (lf 70926889394241) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103915996995749) (lf 14630469649) (lf 103915996995749) (lf 103915996995749)) (lf 128107132035271) (lf 140202833862815)) (node (node (lf 123708011454623) (lf 3244315) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115288604825) (lf 138550545711156) (lf 106115288604825) (lf 106115288604825)) (lf 14966989007) (lf 130307497435301))) (node (node (node (lf 647199) (lf 139104127590605) (lf 647199) (lf 647199)) (node (lf 101716705222823) (lf 3391851) (lf 101716705222823) (lf 101716705222823)) (node (lf 106115691405487) (lf 15033221216) (lf 106115691405487) (lf 106115691405487)) (lf 66526426882073)) (node (node (lf 47830433718291) (lf 141303956185305) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879702695) (lf 12080021511) (lf 11879702695) (lf 11879702695)) (lf 46734412161093) (lf 53332555767885)) (node (node (lf 1946378261) (lf 141304224686273) (lf 1946378261) (lf 1946378261)) (node (lf 101717107957927) (lf 17046683665) (lf 101717107957927) (lf 101717107957927)) (lf 50033081294923) (lf 106389051217826615441096736)) (node (node (lf 15235063971) (lf 3178801) (lf 15235063971) (lf 15235063971)) (node (lf 103916399648939) (lf 105565599039546) (lf 103916399648939) (lf 103916399648939)) (lf 132505178595533) (lf 57731273269289)))) (node (node (node (node (lf 1597603) (lf 9150666052578913616040) (lf 1597603) (lf 1597603)) (node (lf 99517145063587) (lf 3506497) (lf 99517145063587) (lf 99517145063587)) (node (lf 68723570860061) (lf 128655746220096) (lf 68723570860061) (lf 68723570860061)) (lf 8043744303020015894674)) (node (node (lf 1712273) (lf 1144046262788374702) (lf 1712273) (lf 1712273)) (node (lf 58827831894059) (lf 3539325) (lf 58827831894059) (lf 58827831894059)) (node (lf 9371806279240076607646) (lf 16644964472) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 136903762043033)) (node (node (lf 84626873552489231146975240) (lf 141304224522429) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 106114751766697) (lf 835591) (lf 106114751766697) (lf 106114751766697)) (lf 8412670172896167501956) (lf 139103322218701)) (node (node (lf 2214846491) (lf 3383707) (lf 2214846491) (lf 2214846491)) (node (lf 31339772715033) (lf 100066832859176) (lf 31339772715033) (lf 31339772715033)) (lf 5167996997) (lf 8302034753247350751392))) (node (node (node (lf 1368199) (lf 1071986469458690250) (lf 1368199) (lf 1368199)) (node (lf 56628003282983) (lf 3260753) (lf 56628003282983) (lf 56628003282983)) (node (lf 139100906021037) (lf 117661971955796) (lf 139100906021037) (lf 139100906021037)) (lf 990910679573217428)) (node (node (lf 15944596496403) (lf 132507057856689) (lf 15944596496403) (lf 15944596496403)) (node (lf 1053944579064422562) (lf 12885991488) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 141300197728441) (lf 52233044189211)) (node (node (lf 6789122479188201341064) (lf 140754602934462) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12550824083) (lf 12214255633) (lf 12550824083) (lf 12550824083)) (lf 57729796874309) (lf 69825498701911)) (node (node (lf 14966841503) (lf 3277077) (lf 14966841503) (lf 14966841503)) (node (lf 106115288719529) (lf 102266661453876) (lf 106115288719529) (lf 106115288719529)) (lf 15906480325) (lf 1603338648727093284))) (node (node (node (lf 1679505) (lf 132507057873101) (lf 1679505) (lf 1679505)) (node (lf 57727649128485) (lf 3408225) (lf 57727649128485) (lf 57727649128485)) (node (lf 35738356244535) (lf 136353804124246) (lf 35738356244535) (lf 35738356244535)) (lf 999917878962077846)) (node (node (lf 117110136283283) (lf 1040505) (lf 117110136283283) (lf 117110136283283)) (node (lf 15906250925) (lf 1966213) (lf 15906250925) (lf 15906250925)) (lf 13624729795) (lf 8191345281055680184474)) (node (node (lf 120407060603027) (lf 141304359002337) (lf 120407060603027) (lf 120407060603027)) (node (lf 103916265447573) (lf 15301640209) (lf 103916265447573) (lf 103916265447573)) (lf 128107132035269) (lf 140202699612367)) (node (node (lf 123708011454617) (lf 3359011) (lf 123708011454617) (lf 123708011454617)) (node (lf 7084382990303170461848) (lf 109963377180726) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 16040714443) (lf 1062975421309026468))) (node (node (node (lf 1695889) (lf 8855504637150434525356) (lf 1695889) (lf 1695889)) (node (lf 101716705222821) (lf 3482023) (lf 101716705222821) (lf 101716705222821)) (node (lf 106115691372703) (lf 138553498501216) (lf 106115691372703) (lf 106115691372703)) (lf 66526426865737)) (node (node (lf 84023517546408279781031942) (lf 140754200363224) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819226795) (lf 12482723847) (lf 12819226795) (lf 12819226795)) (lf 97926090784102505085681668) (lf 68725987057693)) (node (node (lf 4093878293) (lf 141303956119745) (lf 4093878293) (lf 4093878293)) (node (lf 105015642841239) (lf 100065759117336) (lf 105015642841239) (lf 105015642841239)) (lf 58829979639883) (lf 106390194929469984315408416)) (node (node (lf 12013887651) (lf 3391797) (lf 12013887651) (lf 12013887651)) (node (lf 105015911276699) (lf 119859250413626) (lf 105015911276699) (lf 105015911276699)) (lf 132505178579145) (lf 66527500509225))))) (node (node (node (node (node (lf 548883) (lf 136904835899561) (lf 548883) (lf 548883)) (node (lf 55528088969251) (lf 3424567) (lf 55528088969251) (lf 55528088969251)) (node (lf 855787295844155546) (lf 16107651130) (lf 855787295844155546) (lf 855787295844155546)) (lf 8855446076609906966672)) (node (node (lf 1695903) (lf 69826438324327) (lf 1695903) (lf 1695903)) (node (lf 101716705222793) (lf 3473785) (lf 101716705222793) (lf 101716705222793)) (node (lf 105015911309471) (lf 136354743648356) (lf 105015911309471) (lf 105015911309471)) (lf 66526963769369)) (node (node (lf 118209782161559) (lf 1153058409375531192) (lf 118209782161559) (lf 118209782161559)) (node (lf 8781505959783715651750) (lf 13422878792) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 117111747289283) (lf 123709890977997)) (node (node (lf 10537361557) (lf 3162371) (lf 10537361557) (lf 10537361557)) (node (lf 828762948696850582) (lf 117657945423896) (lf 828762948696850582) (lf 828762948696850582)) (lf 120410282221763) (lf 141302345490649))) (node (node (node (lf 565253) (lf 1630362445917274154) (lf 565253) (lf 565253)) (node (lf 99517413531813) (lf 3227973) (lf 99517413531813) (lf 99517413531813)) (node (lf 68723839311901) (lf 116561655005256) (lf 68723839311901) (lf 68723839311901)) (lf 1531274456747122708)) (node (node (lf 10134659219) (lf 141303419363565) (lf 10134659219) (lf 10134659219)) (node (lf 129204361732267) (lf 1106053) (lf 129204361732267) (lf 129204361732267)) (node (lf 96718788228421268019740704) (lf 139654889193596) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 119311307448473)) (node (node (lf 84628054252200188107194376) (lf 139104060407996) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8855234388183685070992) (lf 16643981319) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 56630687899719) (lf 8265136760400524181660)) (node (node (lf 6375858207) (lf 3244301) (lf 6375858207) (lf 6375858207)) (node (lf 31339638497305) (lf 117659019165736) (lf 31339638497305) (lf 31339638497305)) (lf 6241755205) (lf 15772459235))) (node (node (node (lf 79791760605864921497911300) (lf 1941613) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 100616656707747) (lf 3473749) (lf 100616656707747) (lf 100616656707747)) (node (lf 139101174472877) (lf 128657088397396) (lf 139101174472877) (lf 139101174472877)) (lf 122610110882003)) (node (node (lf 46731190542357) (lf 132506789224625) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288703013) (lf 14630469637) (lf 3288703013) (lf 3288703013)) (lf 9445602264933595545760) (lf 1558296054712582170)) (node (node (lf 7969822190145161560200) (lf 70927023841377) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1387141674337476628) (lf 12886089792) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 99135754527523827993837576) (lf 123710025195727)) (node (node (lf 53330676293663) (lf 3326231) (lf 53330676293663) (lf 53330676293663)) (node (lf 136901614297241) (lf 119858847760436) (lf 136901614297241) (lf 136901614297241)) (lf 5436465223) (lf 128108474425509))) (node (node (node (lf 1679517) (lf 139104127639757) (lf 1679517) (lf 1679517)) (node (lf 89464347826474012186542088) (lf 3391845) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 35738356211743) (lf 14630568026) (lf 35738356211743) (lf 35738356211743)) (lf 66526426882133)) (node (node (lf 6641530511650192507012) (lf 1040471) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1433647) (lf 17046741118) (lf 1433647) (lf 1433647)) (lf 8338874188302428700867) (lf 1810525)) (node (node (lf 120409073868947) (lf 141304358904033) (lf 120409073868947) (lf 120409073868947)) (node (lf 846777897163571348) (lf 15704662122) (lf 846777897163571348) (lf 846777897163571348)) (lf 8560262142083443769540) (lf 8265145767599913156766)) (node (node (lf 8265006124671490523280) (lf 3408169) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 34638576050203) (lf 125356540198966) (lf 34638576050203) (lf 34638576050203)) (lf 1712209) (lf 13208364209916567142438)))) (node (node (node (node (lf 1335429) (lf 132506789159081) (lf 1335429) (lf 1335429)) (node (lf 29140078370853) (lf 3522875) (lf 29140078370853) (lf 29140078370853)) (node (lf 35738222026805) (lf 109964048269376) (lf 35738222026805) (lf 35738222026805)) (lf 14295916739)) (node (node (lf 139273) (lf 132507192090831) (lf 139273) (lf 139273)) (node (lf 8560081976655523119240) (lf 3219847) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 140200551833775) (lf 1966182) (lf 140200551833775) (lf 140200551833775)) (lf 136903762043093)) (node (node (lf 118209782210711) (lf 1711438235534458940) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737416605737) (lf 14362402902) (lf 35737416605737) (lf 35737416605737)) (lf 125907840344261) (lf 139103053766869)) (node (node (lf 12684894365) (lf 3227907) (lf 12684894365) (lf 12684894365)) (node (lf 35737953558581) (lf 10201382936) (lf 35737953558581) (lf 35737953558581)) (lf 129207314800843) (lf 123709890961617))) (node (node (node (lf 1613957) (lf 130307900334283) (lf 1613957) (lf 1613957)) (node (lf 6641602578041397330052) (lf 3457353) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115557187765) (lf 125357748158536) (lf 106115557187765) (lf 106115557187765)) (lf 119311307530437)) (node (node (lf 10403111059) (lf 132507192074449) (lf 10403111059) (lf 10403111059)) (node (lf 102816082649251) (lf 11275378728) (lf 102816082649251) (lf 102816082649251)) (lf 141300197744829) (lf 136904298930329)) (node (node (lf 101715631349911) (lf 14093889002892771967038) (lf 101715631349911) (lf 101715631349911)) (node (lf 12550840499) (lf 17046757502) (lf 12550840499) (lf 12550840499)) (lf 118211393151171) (lf 9298167940976408625308)) (node (node (lf 12819112095) (lf 3162383) (lf 12819112095) (lf 12819112095)) (node (lf 66524816023593) (lf 11275124776) (lf 66524816023593) (lf 66524816023593)) (lf 13758980293) (lf 15772442787))) (node (node (node (lf 7379454313395251101828) (lf 68726792478797) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 819747502366670982) (lf 3391835) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 7084401006900703232156) (lf 139652204838996) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 119311441649815)) (node (node (lf 83418980732527781374738436) (lf 9445818464107209818288) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 90673421238059478307651620) (lf 15301640197) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1597507) (lf 122610379350171)) (node (node (lf 50031738740763) (lf 70927023611969) (lf 50031738740763) (lf 50031738740763)) (node (lf 103916265447603) (lf 14228267092) (lf 103916265447603) (lf 103916265447603)) (lf 119310502125765) (lf 140202833862871)) (node (node (lf 106113677910173) (lf 3490073) (lf 106113677910173) (lf 106113677910173)) (node (lf 101716973658265) (lf 128654940913716) (lf 101716973658265) (lf 101716973658265)) (lf 6375989319) (lf 130307766132933))) (node (node (node (lf 385041) (lf 132507057823917) (lf 385041) (lf 385041)) (node (lf 101716168335525) (lf 3539301) (lf 101716168335525) (lf 101716168335525)) (node (lf 96114251527134608588390430) (lf 138553095848026) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 53332287348761)) (node (node (lf 7822230220957885309060) (lf 712759) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4228243495) (lf 10201653272) (lf 4228243495) (lf 4228243495)) (lf 46734412128323) (lf 51133398294605)) (node (node (lf 981886983818403986) (lf 141304224751841) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1499191) (lf 16644186232) (lf 1499191) (lf 1499191)) (lf 8560262142083443769480) (lf 1843297)) (node (node (lf 11208532131) (lf 3162411) (lf 11208532131) (lf 11208532131)) (node (lf 105016045559987) (lf 136351656640566) (lf 105016045559987) (lf 105016045559987)) (lf 12396576851988690042896) (lf 57731273498665)))) (node (node (node (node (lf 1597575) (lf 1080992018976014504) (lf 1597575) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 3350935) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 33539064504349) (lf 123158187999296) (lf 33539064504349) (lf 33539064504349)) (lf 14430134419)) (node (node (lf 1187977) (lf 140203773485263) (lf 1187977) (lf 1187977)) (node (lf 1400875) (lf 3441021) (lf 1400875) (lf 1400875)) (node (lf 9371810785588751548574) (lf 16108044394) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 123709622509721)) (node (node (lf 7896026205551489900678) (lf 14020102025498287898684) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106114751783081) (lf 15033491552) (lf 106114751783081) (lf 106114751783081)) (lf 8412634141899923931268) (lf 123709890928845)) (node (node (lf 14832607389) (lf 3482023) (lf 14832607389) (lf 14832607389)) (node (lf 35737953558569) (lf 138548666662936) (lf 35737953558569) (lf 35737953558569)) (lf 1053962173398212802) (lf 123709622460577))) (node (node (node (lf 581639) (lf 131407411962027) (lf 581639) (lf 581639)) (node (lf 8412526040113757855876) (lf 3178833) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 103916399665325) (lf 136352864600136) (lf 103916399665325) (lf 103916399665325)) (lf 119311307415701)) (node (node (lf 14161240211) (lf 132507191877809) (lf 14161240211) (lf 14161240211)) (node (lf 837765199746654370) (lf 12214902838) (lf 837765199746654370) (lf 837765199746654370)) (lf 141300197744817) (lf 9150593986187843141784)) (node (node (lf 119307280490633) (lf 140203773386943) (lf 119307280490633) (lf 119307280490633)) (node (lf 12282388643) (lf 11275477032) (lf 12282388643) (lf 12282388643)) (lf 963883583311200390) (lf 69825498701915)) (node (node (lf 14966579355) (lf 3293455) (lf 14966579355) (lf 14966579355)) (node (lf 101717107974313) (lf 138549740404776) (lf 101717107974313) (lf 101717107974313)) (lf 14832771277) (lf 57731139018789))) (node (node (node (lf 9887797121271134814212) (lf 13429720636300764741676) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786663461) (lf 3318163) (lf 26940786663461) (lf 26940786663461)) (node (lf 9298010295745849426076) (lf 14362132566) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 999917878962176198)) (node (node (lf 117108257235091) (lf 1859763) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906218155) (lf 15704342533) (lf 15906218155) (lf 15906218155)) (lf 13624713411) (lf 122610245066907)) (node (node (lf 87421711769747) (lf 70926620958785) (lf 87421711769747) (lf 87421711769747)) (node (lf 103915996995733) (lf 14630920282) (lf 103915996995733) (lf 103915996995733)) (lf 128107668906183) (lf 122610245099727)) (node (node (lf 106113677893785) (lf 3277083) (lf 106113677893785) (lf 106113677893785)) (node (lf 136902151184553) (lf 139650057355316) (lf 136902151184553) (lf 136902151184553)) (lf 16040730831) (lf 1062977070778040516))) (node (node (node (lf 9961593105864873607174) (lf 139104127590573) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104984289447) (lf 3457387) (lf 128104984289447) (lf 128104984289447)) (node (lf 106115691405471) (lf 128657893703776) (lf 106115691405471) (lf 106115691405471)) (lf 53332287332425)) (node (node (lf 30238650343447) (lf 141303956185273) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819243183) (lf 12080701492) (lf 12819243183) (lf 12819243183)) (lf 55530505183301) (lf 68725987057749)) (node (node (lf 4093878299) (lf 141304224555201) (lf 4093878299) (lf 4093878299)) (node (lf 101717107957911) (lf 17046839422) (lf 101717107957911) (lf 101717107957911)) (lf 50032947060803) (lf 106390194929471084095537184)) (node (node (lf 11476983971) (lf 3211569) (lf 11476983971) (lf 11476983971)) (node (lf 103916399648923) (lf 109963645616186) (lf 103916399648923) (lf 103916399648923)) (lf 123709085573321) (lf 66527500738633)))) (node (node (node (node (lf 873787397950718084) (lf 1925227) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905424130211) (lf 3522881) (lf 125905424130211) (lf 125905424130211)) (node (lf 35738221977645) (lf 16107700288) (lf 35738221977645) (lf 35738221977645)) (lf 1744981)) (node (node (lf 1204243) (lf 1080995317913600174) (lf 1204243) (lf 1204243)) (node (lf 58827831861283) (lf 3359103) (lf 58827831861283) (lf 58827831861283)) (node (lf 1581121) (lf 16913399932) (lf 1581121) (lf 1581121)) (lf 123709622493385)) (node (node (lf 84628054144109948558278664) (lf 139104127525053) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 132503030833321) (lf 1106022) (lf 132503030833321) (lf 132503030833321)) (lf 1630279) (lf 139103322218653)) (node (node (lf 6375612447) (lf 3178761) (lf 6375612447) (lf 6375612447)) (node (lf 66524279136281) (lf 102265856147496) (lf 66524279136281) (lf 66524279136281)) (lf 7315497035) (lf 9445746397716005191840))) (node (node (node (lf 1630343) (lf 1071986469458690218) (lf 1630343) (lf 1630343)) (node (lf 56628540153895) (lf 3342673) (lf 56628540153895) (lf 56628540153895)) (node (lf 139100906021021) (lf 119860995244116) (lf 139100906021021) (lf 139100906021021)) (lf 972894631594852500)) (node (node (lf 29138736029715) (lf 141303419347153) (lf 29138736029715) (lf 29138736029715)) (node (lf 1417261) (lf 13422862408) (lf 1417261) (lf 1417261)) (lf 141300197728417) (lf 51133398212635)) (node (node (lf 7969714099905612644488) (lf 1153061708313116862) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 6863008549520194945170) (lf 12215001142) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 44535120437257) (lf 69825364451415)) (node (node (lf 8191210140627843104918) (lf 3162391) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115288719513) (lf 105565196386356) (lf 106115288719513) (lf 106115288719513)) (lf 15906611405) (lf 1603340847750348836))) (node (node (node (lf 1286277) (lf 132507057873069) (lf 1286277) (lf 1286277)) (node (lf 57727649128457) (lf 3440993) (lf 57727649128457) (lf 57727649128457)) (node (lf 35738356244527) (lf 138552827412566) (lf 35738356244527) (lf 35738356244527)) (lf 999917328870719638)) (node (node (lf 99516339658901) (lf 991335) (lf 99516339658901) (lf 99516339658901)) (node (lf 12684992677) (lf 16643981317) (lf 12684992677) (lf 12684992677)) (lf 14161600707) (lf 999920078253867162)) (node (node (lf 120409073885339) (lf 141304359002305) (lf 120409073885339) (lf 120409073885339)) (node (lf 101716973625493) (lf 15302008932) (lf 101716973625493) (lf 101716973625493)) (lf 114912455598217) (lf 140202699612319)) (node (node (lf 7084274890716363292816) (lf 3424547) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 9150449853405433594024) (lf 116560447045686) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 14966972615) (lf 1062977070777794724))) (node (node (node (lf 1302663) (lf 9298240007368015970476) (lf 1302663) (lf 1302663)) (node (lf 128104984289445) (lf 3252619) (lf 128104984289445) (lf 128104984289445)) (node (lf 140200686117047) (lf 139653010145376) (lf 140200686117047) (lf 140200686117047)) (lf 48933972287513)) (node (node (lf 100615582834835) (lf 140754200363192) (lf 100615582834835) (lf 100615582834835)) (node (lf 16040452267) (lf 12483354682) (lf 16040452267) (lf 16040452267)) (lf 97926681079912863791333380) (lf 68725718556749)) (node (node (lf 6241361941) (lf 141303419248833) (lf 6241361941) (lf 6241361941)) (node (lf 100617327796375) (lf 102264782405656) (lf 100617327796375) (lf 100617327796375)) (lf 58829979607107) (lf 123710025212121)) (node (node (lf 15235113123) (lf 3424565) (lf 15235113123) (lf 15235113123)) (node (lf 105015911211163) (lf 123157785346106) (lf 105015911211163) (lf 105015911211163)) (lf 132506252353741) (lf 136905372803301))))) (node (node (node (node (node (lf 548899) (lf 128108474212521) (lf 548899) (lf 548899)) (node (lf 29140078338083) (lf 3359035) (lf 29140078338083) (lf 29140078338083)) (node (lf 846779546229620890) (lf 136351925076026) (lf 846779546229620890) (lf 846779546229620890)) (lf 8855446076609772716176)) (node (node (lf 1695919) (lf 61030076833871) (lf 1695919) (lf 1695919)) (node (lf 128105521160329) (lf 3506553) (lf 128105521160329) (lf 128105521160329)) (node (lf 140200551866551) (lf 138553766936676) (lf 140200551866551) (lf 140200551866551)) (lf 66526426767385)) (node (node (lf 100615985488019) (lf 2072701) (lf 100615985488019) (lf 100615985488019)) (node (lf 1450033) (lf 14227767303) (lf 1450033) (lf 1450033)) (lf 125907840311491) (lf 139103322218715)) (node (node (lf 12684861595) (lf 3187075) (lf 12684861595) (lf 12684861595)) (node (lf 855785096552431766) (lf 119856968712216) (lf 855785096552431766) (lf 855785096552431766)) (lf 129207314784459) (lf 123710025179297))) (node (node (node (lf 1122437) (lf 131407546245347) (lf 1122437) (lf 1122437)) (node (lf 125905692598437) (lf 3342661) (lf 125905692598437) (lf 125905692598437)) (node (lf 68723570810925) (lf 117661166649416) (lf 68723570810925) (lf 68723570810925)) (lf 1531272257522401300)) (node (node (lf 10403094675) (lf 132507192107217) (lf 10403094675) (lf 10403094675)) (node (lf 102815948431523) (lf 1187845) (lf 102815948431523) (lf 102815948431523)) (lf 96718788228420168508112928) (lf 136903762026649)) (node (node (lf 88520954929301) (lf 1153060608667254972) (lf 88520954929301) (lf 88520954929301)) (node (lf 8855301943827497320592) (lf 16644104312) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 113812943986883) (lf 9298167940976811344028)) (node (node (lf 86441664369572614550798358) (lf 3260685) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 66524279119913) (lf 119858042454056) (lf 66524279119913) (lf 66524279119913)) (lf 7315497029) (lf 15369789635))) (node (node (node (lf 110512261243017) (lf 68726792478821) (lf 110512261243017) (lf 110512261243017)) (node (lf 100617059377319) (lf 3490133) (lf 100617059377319) (lf 100617059377319)) (node (lf 139101174472861) (lf 16107864148) (lf 139101174472861) (lf 139101174472861)) (lf 119311441748119)) (node (node (lf 46732801155093) (lf 9445818464107210014928) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094009381) (lf 14630821978) (lf 4094009381) (lf 4094009381)) (lf 9445602264933595480224) (lf 1558297154224209946)) (node (node (lf 1269787) (lf 70927023841345) (lf 1269787) (lf 1269787)) (node (lf 1387139475112755220) (lf 13422362641) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 99135754527527676485877768) (lf 140202833862875)) (node (node (lf 35736342732825) (lf 3408153) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115288703145) (lf 123157382692916) (lf 106115288703145) (lf 106115288703145)) (lf 6376005711) (lf 130307497681093))) (node (node (node (lf 1679533) (lf 139104127639725) (lf 1679533) (lf 1679533)) (node (lf 89464347826477860678582280) (lf 3424613) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 69823350956087) (lf 128657491050586) (lf 69823350956087) (lf 69823350956087)) (lf 48934106603545)) (node (node (lf 7822122132367603810436) (lf 1040439) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3288719403) (lf 1187847) (lf 3288719403) (lf 3288719403)) (lf 1613893) (lf 53332555817045)) (node (node (lf 837756402579759250) (lf 141304358904001) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 828761849185206420) (lf 1966097) (lf 828761849185206420) (lf 828761849185206420)) (lf 7969930299079227113608) (lf 9371954918371161194654)) (node (node (lf 1335331) (lf 3424553) (lf 1335331) (lf 1335331)) (node (lf 1414164371881812010) (lf 12214648886) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 53331750412365) (lf 1908841)))) (node (node (node (node (lf 1597573) (lf 136904835670185) (lf 1597573) (lf 1597573)) (node (lf 55528357437477) (lf 3277117) (lf 55528357437477) (lf 55528357437477)) (node (lf 35738222026797) (lf 116561118134336) (lf 35738222026797) (lf 35738222026797)) (lf 14295916691)) (node (node (lf 270353) (lf 132507192090799) (lf 270353) (lf 270353)) (node (lf 8560118005452542083208) (lf 3375485) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 140200551833759) (lf 16643981414) (lf 140200551833759) (lf 140200551833759)) (lf 119311441764505)) (node (node (lf 6715326495144419672198) (lf 1711438235534327868) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11215841098488869093392) (lf 14630469639) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 125908377215173) (lf 121510733455517)) (node (node (lf 14832378013) (lf 3252619) (lf 14832378013) (lf 14832378013)) (node (lf 31339772813353) (lf 128653061865496) (lf 31339772813353) (lf 31339772813353)) (lf 129207314768067) (lf 141302345474265))) (node (node (node (lf 73735) (lf 130307900334251) (lf 73735) (lf 73735)) (node (lf 8412490009117514285188) (lf 3490121) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115557187757) (lf 13422608456) (lf 106115557187757) (lf 106115557187757)) (lf 121510330785941)) (node (node (lf 12013723795) (lf 132507192074417) (lf 12013723795) (lf 12013723795)) (node (lf 129204361715875) (lf 12080021509) (lf 129204361715875) (lf 129204361715875)) (lf 106115691389105) (lf 136903761928345)) (node (node (lf 119307280507017) (lf 141304358887647) (lf 119307280507017) (lf 119307280507017)) (node (lf 12148170915) (lf 10200743953) (lf 12148170915) (lf 12148170915)) (lf 927851487757353094) (lf 1826911)) (node (node (lf 14966595743) (lf 3211535) (lf 14966595743) (lf 14966595743)) (node (lf 66524816023577) (lf 128654135607336) (lf 66524816023577) (lf 66524816023577)) (lf 14832738507) (lf 1053967672365564066))) (node (node (node (lf 237585) (lf 68726792478765) (lf 237585) (lf 237585)) (node (lf 819750800968704134) (lf 3440987) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 9298023808194401697964) (lf 119861129461846) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 122609976631447)) (node (node (lf 83418980840616371454885892) (lf 9445818464106941382832) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11879686315) (lf 15301910628) (lf 11879686315) (lf 11879686315)) (lf 5033730115) (lf 121510733439131)) (node (node (lf 50031738707987) (lf 70926889590881) (lf 50031738707987) (lf 50031738707987)) (node (lf 101716973740197) (lf 14362001425) (lf 101716973740197) (lf 101716973740197)) (lf 128106595147973) (lf 123710025162911)) (node (node (lf 106113677910169) (lf 3522841) (lf 106113677910169) (lf 106113677910169)) (node (lf 136901614280873) (lf 16107601972) (lf 136901614280873) (lf 136901614280873)) (lf 14027448523) (lf 130307766132901))) (node (node (node (lf 647185) (lf 139104396091597) (lf 647185) (lf 647185)) (node (lf 92919941079177) (lf 3424615) (lf 92919941079177) (lf 92919941079177)) (node (lf 96114251522628260181950494) (lf 139652607492186) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 66526426882121)) (node (node (lf 1237015) (lf 2039929) (lf 1237015) (lf 1237015)) (node (lf 7449600047) (lf 11274616839) (lf 7449600047) (lf 7449600047)) (lf 55530505150531) (lf 68725718605909)) (node (node (lf 981886983952621714) (lf 141304224751809) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 11437260579666835849238) (lf 16912449553) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 8560262142083443753096) (lf 53332555735073)) (node (node (lf 11476967587) (lf 3309867) (lf 11476967587) (lf 11476967587)) (node (lf 105016045559979) (lf 138550679928886) (lf 105016045559979) (lf 105016045559979)) (lf 12396644407632502292496) (lf 66527500755017)))) (node (node (node (node (lf 1335443) (lf 1117020815994978472) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 3408193) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 68723570860085) (lf 125357211287616) (lf 68723570860085) (lf 68723570860085)) (lf 14698569923)) (node (node (lf 1319057) (lf 140203773485231) (lf 1319057) (lf 1319057)) (node (lf 32438747504683) (lf 3473789) (lf 32438747504683) (lf 32438747504683)) (node (lf 9371810785588751483038) (lf 136355146301546) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 136903762043081)) (node (node (lf 7896026205551422750854) (lf 141304224653533) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 132503030849705) (lf 15301640199) (lf 132503030849705) (lf 132503030849705)) (lf 8412670170696942895236) (lf 139103322218709)) (node (node (lf 8117414157133615939732) (lf 3514795) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35737953558553) (lf 139648178307096) (lf 35737953558553) (lf 35737953558553)) (lf 1679437) (lf 141302345441441))) (node (node (node (lf 1122439) (lf 131407411765419) (lf 1122439) (lf 1122439)) (node (lf 1368103) (lf 3211601) (lf 1368103) (lf 1368103)) (node (lf 103916399665309) (lf 138551887888456) (lf 103916399665309) (lf 103916399665309)) (lf 121510330671253)) (node (node (lf 7748434236364146507923) (lf 141303419347177) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1053937981860438178) (lf 12482723845) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 141300197744801) (lf 9150593986187708924056)) (node (node (lf 101715631349897) (lf 140754603065566) (lf 101715631349897) (lf 101715631349897)) (node (lf 12282388627) (lf 12080021521) (lf 12282388627) (lf 12282388627)) (lf 1646665) (lf 53332690034719)) (node (node (lf 12819095703) (lf 3178773) (lf 12819095703) (lf 12819095703)) (node (lf 101717107974297) (lf 139649252048936) (lf 101717107974297) (lf 101717107974297)) (lf 15906513101) (lf 1603340847951945796))) (node (node (node (lf 1286289) (lf 132507057873125) (lf 1286289) (lf 1286289)) (node (lf 57727112241161) (lf 3342687) (lf 57727112241161) (lf 57727112241161)) (node (lf 9298023808193998979228) (lf 128657222615126) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 999917878962176150)) (node (node (lf 99516339626131) (lf 1728691) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879686309) (lf 15704563818) (lf 11879686309) (lf 11879686309)) (lf 14161584323) (lf 122610245001371)) (node (node (lf 120407194837147) (lf 141304359002361) (lf 120407194837147) (lf 120407194837147)) (node (lf 99517816152213) (lf 15033171985) (lf 99517816152213) (lf 99517816152213)) (lf 128106595147913) (lf 140202699612375)) (node (node (lf 123705863938201) (lf 3522845) (lf 123705863938201) (lf 123705863938201)) (node (lf 136902151184537) (lf 102266795671606) (lf 136902151184537) (lf 136902151184537)) (lf 13893198023) (lf 1062977070778040484))) (node (node (node (lf 1302673) (lf 9298240007368016167116) (lf 1302673) (lf 1302673)) (node (lf 128105521160359) (lf 3342701) (lf 128105521160359) (lf 128105521160359)) (node (lf 140200686117051) (lf 16107962464) (lf 140200686117051) (lf 140200686117051)) (lf 66526963769429)) (node (node (lf 47830836387863) (lf 141303956054201) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040468655) (lf 12214255623) (lf 16040468655) (lf 16040468655)) (lf 55531042054213) (lf 53332555767837)) (node (node (lf 4093911069) (lf 141303956250849) (lf 4093911069) (lf 4093911069)) (node (lf 105015777091735) (lf 92369177608216) (lf 105015777091735) (lf 105015777091735)) (lf 58829979623499) (lf 106390194929471084095471648)) (node (node (lf 12013854883) (lf 3309873) (lf 12013854883) (lf 12013854883)) (node (lf 103916399583387) (lf 116560715481146) (lf 103916399583387) (lf 103916399583387)) (lf 132505178595529) (lf 66527500738601)))) (node (node (node (node (lf 73733) (lf 61030211084363) (lf 73733) (lf 73733)) (node (lf 99517413499043) (lf 3547567) (lf 99517413499043) (lf 99517413499043)) (node (lf 35738221977629) (lf 136352327729216) (lf 35738221977629) (lf 35738221977629)) (lf 51133264076869)) (node (node (lf 1543675923) (lf 1144046262788145326) (lf 1543675923) (lf 1543675923)) (node (lf 10994520702001000833058) (lf 3383707) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 96718788228421268288241712) (lf 17047617662) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 136904298930389)) (node (node (lf 84628054252200188107210772) (lf 140754468831452) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 132504104607917) (lf 15704580202) (lf 132504104607917) (lf 132504104607917)) (lf 56629748359235) (lf 139103053717709)) (node (node (lf 2080595991) (lf 3227913) (lf 2080595991) (lf 2080595991)) (node (lf 35737953542185) (lf 105564391079976) (lf 35737953542185) (lf 35737953542185)) (lf 5436448837) (lf 9445746397716005126304))) (node (node (node (lf 1122313) (lf 1071986469458493610) (lf 1122313) (lf 1122313)) (node (lf 56628003266595) (lf 3375445) (lf 56628003266595) (lf 56628003266595)) (node (lf 106115557138605) (lf 123159530176596) (lf 106115557138605) (lf 106115557138605)) (lf 990909030104334484)) (node (node (lf 46730922074131) (lf 141303419347121) (lf 46730922074131) (lf 46730922074131)) (node (lf 3288703019) (lf 14228168788) (lf 3288703019) (lf 3288703019)) (lf 141300197630113) (lf 1558297154291458122)) (node (node (lf 7969822190145161576596) (lf 140203706269886) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1482805) (lf 12482723857) (lf 1482805) (lf 1482805)) (lf 57729259970569) (lf 52232909938719)) (node (node (lf 1318945) (lf 3211543) (lf 1318945) (lf 1318945)) (node (lf 136902151184567) (lf 109963242962996) (lf 136902151184567) (lf 136902151184567)) (lf 8707854109071898132676) (lf 13134568226422339960868))) (node (node (node (lf 1417349) (lf 139104127639781) (lf 1417349) (lf 1417349)) (node (lf 89462576903014139050622984) (lf 3490145) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 35738356244511) (lf 139652339056726) (lf 35738356244511) (lf 35738356244511)) (lf 1777753)) (node (node (lf 117108525703317) (lf 991319) (lf 117108525703317) (lf 117108525703317)) (node (lf 15906218149) (lf 16644087928) (lf 15906218149) (lf 15906218149)) (lf 15235342531) (lf 999920078253801626)) (node (node (lf 102815008776339) (lf 141304358969585) (lf 102815008776339) (lf 102815008776339)) (node (lf 103915996881045) (lf 835601) (lf 103915996881045) (lf 103915996881045)) (lf 128107668906181) (lf 140202699579599)) (node (node (lf 8264866511433774596240) (lf 3227941) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 9150449853405433495704) (lf 117659958689846) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 16040714439) (lf 7449944167))) (node (node (node (lf 1433735) (lf 9298226494919463764140) (lf 1433735) (lf 1433735)) (node (lf 101716168319113) (lf 3408249) (lf 101716168319113) (lf 101716168319113)) (node (lf 140200686117039) (lf 15301656676) (lf 140200686117039) (lf 140200686117039)) (lf 66526426865689)) (node (node (lf 118207768879251) (lf 140754200232120) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819226791) (lf 12885426183) (lf 12819226791) (lf 12819226791)) (lf 112713432342723) (lf 68725718556701)) (node (node (lf 6241624093) (lf 9482770506747171569856) (lf 6241624093) (lf 6241624093)) (node (lf 105015642742935) (lf 105563317338136) (lf 105015642742935) (lf 105015642742935)) (lf 12175328513094859710530) (lf 141302345490653)) (node (node (lf 8338730055520019054755) (lf 3473717) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 102816351084699) (lf 125356808634426) (lf 102816351084699) (lf 102816351084699)) (lf 132506252353737) (lf 132506789388489))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 136905372803273) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528357404707) (lf 3391803) (lf 55528357404707) (lf 55528357404707)) (node (lf 855786745484361882) (lf 138550948364346) (lf 855786745484361882) (lf 855786745484361882)) (lf 14430150867)) (node (node (lf 927837191354318982) (lf 61030076833839) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 6789194545579406164104) (lf 3539321) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 140200551866543) (lf 139653278580836) (lf 140200551866543) (lf 140200551866543)) (lf 123709622509781)) (node (node (lf 118208171532435) (lf 68726792364093) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737416622125) (lf 14228185172) (lf 35737416622125) (lf 35737416622125)) (lf 125908377182403) (lf 123709890977949)) (node (node (lf 14832345243) (lf 3195139) (lf 14832345243) (lf 14832345243)) (node (lf 855784546461073558) (lf 123155503644696) (lf 855784546461073558) (lf 855784546461073558)) (lf 120410416439491) (lf 141302345490641))) (node (node (node (lf 1220741) (lf 131407546245323) (lf 1220741) (lf 1220741)) (node (lf 125906229469349) (lf 3408201) (lf 125906229469349) (lf 125906229469349)) (node (lf 68723570810909) (lf 119860189937736) (lf 68723570810909) (lf 68723570810909)) (lf 1531274456545656852)) (node (node (lf 12013707411) (lf 132507192107185) (lf 12013707411) (lf 12013707411)) (node (lf 129204227498147) (lf 1187973) (lf 129204227498147) (lf 129204227498147)) (lf 106115691421881) (lf 136904298930377)) (node (node (lf 101715094462613) (lf 2089087) (lf 101715094462613) (lf 101715094462613)) (node (lf 8855301943827497287824) (lf 16912539772) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 118210990497987) (lf 9298167940976811278492)) (node (node (lf 10805829787) (lf 3293453) (lf 10805829787) (lf 10805829787)) (node (lf 66524279119897) (lf 123156577386536) (lf 66524279119897) (lf 66524279119897)) (lf 7315628109) (lf 15369789603))) (node (node (node (lf 6198790635083801870468) (lf 59930565189709) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 100617059360931) (lf 3539285) (lf 100617059360931) (lf 100617059360931)) (node (lf 139100905971885) (lf 136353669906516) (lf 139100905971885) (lf 139100905971885)) (lf 122610110881991)) (node (node (lf 46732801187861) (lf 9445818464107210014896) (lf 46732801187861) (lf 46732801187861)) (node (lf 7315234853) (lf 15033171973) (lf 7315234853) (lf 7315234853)) (lf 9445602264933327044768) (lf 122610379350227)) (node (node (lf 32437673631771) (lf 70927023808609) (lf 32437673631771) (lf 32437673631771)) (node (lf 1387141674136010772) (lf 13422960712) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 99135754527527676485861384) (lf 123710025195679)) (node (node (lf 53330676293661) (lf 3424537) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115288703129) (lf 125356405981236) (lf 106115288703129) (lf 106115288703129)) (lf 6375989323) (lf 130307497681061))) (node (node (node (lf 918828892453732484) (lf 139104396091621) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 89464347826477860678565896) (lf 3457381) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 69823216705591) (lf 16107913306) (lf 69823216705591) (lf 69823216705591)) (lf 53332287348809)) (node (node (lf 7822230218758660702340) (lf 843863) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4228259887) (lf 1187975) (lf 4228259887) (lf 4228259887)) (lf 46734143692867) (lf 68725987057755)) (node (node (lf 981871590655615122) (lf 141304358772929) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 846776247694688404) (lf 1966225) (lf 846776247694688404) (lf 846776247694688404)) (lf 8560226109437932765320) (lf 9371954918371161129118)) (node (node (lf 2885984291) (lf 3457321) (lf 2885984291) (lf 2885984291)) (node (lf 1414164371881811994) (lf 128655075131446) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 53331750412361) (lf 66527500755045)))) (node (node (node (node (lf 1204359) (lf 1117024664621449416) (lf 1204359) (lf 1204359)) (node (lf 55528894308389) (lf 3277119) (lf 55528894308389) (lf 55528894308389)) (node (lf 68723839311931) (lf 117660629778496) (lf 68723839311931) (lf 68723839311931)) (lf 14698602707)) (node (node (lf 401425) (lf 140203907735759) (lf 401425) (lf 401425)) (node (lf 8560118009301034123400) (lf 3391869) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 7084410014100092207262) (lf 16912449638) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 123709622509769)) (node (node (lf 7895918115861830975622) (lf 14020102025498287898684) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106114751783085) (lf 14630838362) (lf 106114751783085) (lf 106114751783085)) (lf 125908377247941) (lf 139103053766861)) (node (node (lf 12684861589) (lf 3416479) (lf 12684861589) (lf 12684861589)) (node (lf 31339772813337) (lf 16107372568) (lf 31339772813337) (lf 31339772813337)) (lf 981897982156300482) (lf 123709890961569))) (node (node (node (lf 188423) (lf 130307900137643) (lf 188423) (lf 188423)) (node (lf 8412526037914533249156) (lf 3539273) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115557187741) (lf 128656283091016) (lf 106115557187741) (lf 106115557187741)) (lf 121510599237829)) (node (node (lf 14161207443) (lf 141303419363537) (lf 14161207443) (lf 14161207443)) (node (lf 129205167055019) (lf 12080685108) (lf 129205167055019) (lf 129205167055019)) (lf 106115691389089) (lf 9150593986187843240136)) (node (node (lf 119309428007063) (lf 141304358887615) (lf 119309428007063) (lf 119309428007063)) (node (lf 12148170899) (lf 10201735192) (lf 12148170899) (lf 12148170899)) (lf 963880284776317062) (lf 53332690034775)) (node (node (lf 10671579287) (lf 3244303) (lf 10671579287) (lf 10671579287)) (node (lf 66524279021593) (lf 16107503656) (lf 66524279021593) (lf 66524279021593)) (lf 15906480331) (lf 1876069))) (node (node (node (lf 368657) (lf 68726792429645) (lf 368657) (lf 368657)) (node (lf 819750800901554310) (lf 3490139) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 9298023808194401697948) (lf 123159664394326) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 118211661586583)) (node (node (lf 86321931657363) (lf 9445818463007429755056) (lf 86321931657363) (lf 86321931657363)) (node (lf 11611234469) (lf 835589) (lf 11611234469) (lf 11611234469)) (lf 1450199766641705027) (lf 121510733373595)) (node (node (lf 10404224882845128286226) (lf 70926889590849) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 101716973740181) (lf 14362484822) (lf 101716973740181) (lf 101716973740181)) (lf 110514274869385) (lf 140202833862863)) (node (node (lf 123705863954585) (lf 3162395) (lf 123705863954585) (lf 123705863954585)) (node (lf 136901614280857) (lf 136351522422836) (lf 136901614280857) (lf 136901614280857)) (lf 14027448519) (lf 128108474179749))) (node (node (node (lf 385055) (lf 139104396091565) (lf 385055) (lf 385055)) (node (lf 128104447402149) (lf 3359083) (lf 128104447402149) (lf 128104447402149)) (node (lf 106115691405495) (lf 125359358771296) (lf 106115691405495) (lf 106115691405495)) (lf 48934106505241)) (node (node (lf 30238247673875) (lf 13872528070709319761976) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879702699) (lf 11275395112) (lf 11879702699) (lf 11879702699)) (lf 55531042021443) (lf 51133398294557)) (node (node (lf 1286173) (lf 141304224686305) (lf 1286173) (lf 1286173)) (node (lf 105015777091763) (lf 16912621692) (lf 105015777091763) (lf 105015777091763)) (lf 1663051) (lf 106390194929471084095537232)) (node (node (lf 12013838499) (lf 3457325) (lf 12013838499) (lf 12013838499)) (node (lf 105016045559963) (lf 139650191573046) (lf 105016045559963) (lf 105016045559963)) (lf 114912858317001) (lf 66527500754985)))) (node (node (node (node (lf 1597587) (lf 1117024664621220008) (lf 1597587) (lf 1597587)) (node (lf 95119098552483) (lf 3440961) (lf 95119098552483) (lf 95119098552483)) (node (lf 68723570860077) (lf 12885737536) (lf 68723570860077) (lf 68723570860077)) (lf 14698569875)) (node (node (lf 1450129) (lf 1144046262788374734) (lf 1450129) (lf 1450129)) (node (lf 58827831877675) (lf 3506557) (lf 58827831877675) (lf 58827831877675)) (node (lf 9371810785588483047582) (lf 139653681234026) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 119311441666201)) (node (node (lf 1253401) (lf 141304224653501) (lf 1253401) (lf 1253401)) (node (lf 132504104607919) (lf 15301927012) (lf 132504104607919) (lf 132504104607919)) (lf 8412670172895966150788) (lf 123709890928797)) (node (node (lf 1302559) (lf 3547567) (lf 1302559) (lf 1302559)) (node (lf 66524816023607) (lf 98967321215016) (lf 66524816023607) (lf 66524816023607)) (lf 5436448843) (lf 9445746397716005191888))) (node (node (node (lf 1237127) (lf 129207851638955) (lf 1237127) (lf 1237127)) (node (lf 56627600613411) (lf 3244369) (lf 56627600613411) (lf 56627600613411)) (node (lf 139100906021045) (lf 139651399532616) (lf 139100906021045) (lf 139100906021045)) (lf 990910679573217476)) (node (node (lf 1220629) (lf 132507057856721) (lf 1220629) (lf 1220629)) (node (lf 1053944579064430763) (lf 12483338298) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 106115557171377) (lf 1794139)) (node (node (lf 119307817394313) (lf 140754603065534) (lf 119307817394313) (lf 119307817394313)) (node (lf 12550824099) (lf 12080783412) (lf 12550824099) (lf 12550824099)) (lf 44535120453701) (lf 53332690001999)) (node (node (lf 14966579351) (lf 3227925) (lf 14966579351) (lf 14966579351)) (node (lf 136901614297269) (lf 100067638165556) (lf 136901614297269) (lf 136901614297269)) (lf 14832738501) (lf 1603340847951945764))) (node (node (node (lf 1417361) (lf 139104396091627) (lf 1417361) (lf 1417361)) (node (lf 26940786647049) (lf 3375457) (lf 26940786647049) (lf 26940786647049)) (node (lf 1564735) (lf 16107880534) (lf 1564735) (lf 1564735)) (lf 972895731106496662)) (node (node (lf 117108525670547) (lf 15168323762) (lf 117108525670547) (lf 117108525670547)) (node (lf 12685025453) (lf 1966085) (lf 12685025453) (lf 12685025453)) (lf 15235326147) (lf 999920078253867210)) (node (node (lf 102814874558611) (lf 141304359002353) (lf 102814874558611) (lf 102814874558611)) (node (lf 103916265447589) (lf 15033573472) (lf 103916265447589) (lf 103916265447589)) (lf 119311039013061) (lf 122610245099679)) (node (node (lf 123708011454621) (lf 3408159) (lf 123708011454621) (lf 123708011454621)) (node (lf 136901614182553) (lf 105565330604086) (lf 136901614182553) (lf 136901614182553)) (lf 14966972619) (lf 1044961022799544484))) (node (node (node (lf 1433745) (lf 9298240007368016167084) (lf 1433745) (lf 1433745)) (node (lf 128104447402121) (lf 3285391) (lf 128104447402121) (lf 128104447402121)) (node (lf 106115691372719) (lf 136354475212896) (lf 106115691372719) (lf 106115691372719)) (lf 53332287332377)) (node (node (lf 47832447000599) (lf 136904835801273) (lf 47832447000599) (lf 47832447000599)) (node (lf 11745452199) (lf 12214919222) (lf 11745452199) (lf 11745452199)) (lf 55531042086981) (lf 68725987057741)) (node (node (lf 6241394717) (lf 141303956250817) (lf 6241394717) (lf 6241394717)) (node (lf 101717107859607) (lf 98966247473176) (lf 101717107859607) (lf 101717107859607)) (lf 50033081278531) (lf 106390194929471083827036192)) (node (node (lf 15235080355) (lf 3375413) (lf 15235080355) (lf 15235080355)) (node (lf 105015911276715) (lf 117660227125306) (lf 105015911276715) (lf 105015911276715)) (lf 132506252353743) (lf 57731139051561)))) (node (node (node (node (lf 172037) (lf 1630363545496281162) (lf 172037) (lf 172037)) (node (lf 125905692565667) (lf 3457347) (lf 125905692565667) (lf 125905692565667)) (node (lf 68723839311925) (lf 138551351017536) (lf 68723839311925) (lf 68723839311925)) (lf 48933972254741)) (node (node (lf 1812111379) (lf 1144045712696787118) (lf 1812111379) (lf 1812111379)) (node (lf 10994736874783114616866) (lf 3441023) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 96718788228421268288241696) (lf 138555109113976) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 123709622493337)) (node (node (lf 84628054252196339615170568) (lf 140754468831420) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 132504104607913) (lf 1966087) (lf 132504104607913) (lf 132504104607913)) (lf 47834058006599) (lf 139103053717661)) (node (node (lf 4228112407) (lf 3178765) (lf 4228112407) (lf 4228112407)) (node (lf 35737953542169) (lf 109962437656616) (lf 35737953542169) (lf 35737953542169)) (lf 6241787981) (lf 9445746397715736690848))) (node (node (node (lf 40134926082057) (lf 1062978719843958954) (lf 40134926082057) (lf 40134926082057)) (node (lf 88858040197222780681601030) (lf 3391829) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 106115557138589) (lf 125358553464916) (lf 106115557138589) (lf 106115557138589)) (lf 990910679573102740)) (node (node (lf 46732801122323) (lf 141303419314385) (lf 46732801122323) (lf 46732801122323)) (node (lf 3020251173) (lf 14362001413) (lf 3020251173) (lf 3020251173)) (lf 7121298999747529801888) (lf 1558297154291458074)) (node (node (lf 7969822186296669536392) (lf 2105473) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 31339638464533) (lf 12483436602) (lf 31339638464533) (lf 31339638464533)) (lf 57729796874249) (lf 105785658223678075989245982)) (node (node (lf 35736342749209) (lf 3227927) (lf 35736342749209) (lf 35736342749209)) (node (lf 101717107875993) (lf 116560312827956) (lf 101717107875993) (lf 101717107875993)) (lf 1695823) (lf 130307766132963))) (node (node (node (lf 1679493) (lf 130307900350669) (lf 1679493) (lf 1679493)) (node (lf 89464347826477860678582308) (lf 3514795) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 69823350956091) (lf 123159932829786) (lf 69823350956091) (lf 69823350956091)) (lf 53332287348821)) (node (node (lf 117110136316053) (lf 991287) (lf 117110136316053) (lf 117110136316053)) (node (lf 15906349229) (lf 16912523388) (lf 15906349229) (lf 15906349229)) (lf 14161633475) (lf 990912328639266970)) (node (node (lf 120407194820755) (lf 141304358969569) (lf 120407194820755) (lf 120407194820755)) (node (lf 6936804533563976614036) (lf 1187942) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 119310502109321) (lf 140202699579551)) (node (node (lf 8265006124671624773776) (lf 3309861) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 9150449853405299277976) (lf 119858981978166) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 16040845519) (lf 7449927751))) (node (node (node (lf 1695879) (lf 9298240007367613317292) (lf 1695879) (lf 1695879)) (node (lf 128105521160357) (lf 3424633) (lf 128105521160357) (lf 128105521160357)) (node (lf 140200686117023) (lf 128658162139236) (lf 140200686117023) (lf 140200686117023)) (lf 66526963769417)) (node (node (lf 100615985504407) (lf 136904768684216) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040452263) (lf 12886007872) (lf 16040452263) (lf 16040452263)) (lf 117111478853827) (lf 105181121517887267174711324)) (node (node (lf 85837127663781805736280084) (lf 9482770506746634698944) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 855785096552530086) (lf 109961363914776) (lf 855785096552530086) (lf 855785096552530086)) (lf 120410416455883) (lf 123710025212065)) (node (node (lf 1351717) (lf 3506485) (lf 1351717) (lf 1351717)) (node (lf 855787295844221098) (lf 12483084346) (lf 855787295844221098) (lf 855787295844221098)) (lf 8265082710607389065360) (lf 132506789388457))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x239c5a74e8f8132025c049807900ee2b9c405828b0ace0a4446d8b6b07821a5412780190a653a364ab8b669d171b943104e89933e014a743c20f1a393a164868e83952626444fd83429d0325945b34e7f88ea131273ec8df167539ee06286229cf31fcc27a87b49cef2dac73ac8d916e639ce4b18b669ce323745b54cd7930a335a737c8dd169d39b620484c9168539ae42188cf16cd39a654b8d570c45399e46c8b729ccb236c5af4e63818a0d0a730c4f51cbf1ed472ecd510c41364e3078d929cb70a5c14d86bf0d7a05240a6857b0aea334272bc20f1cae39666a087b69caf031410783a3068928c65448a30889f134c2d58516889b113c030844c9cab182436d4d8792e2394c6ad886d1b0d394e490891f0e3e36c2728c0ad0219356e2228d5a9c9f16d42d887d29c9b0ee41bf4e499c92392e38c8871123939266c7891d123e1c6c6ad4e479a06163a722c935127211fc6844e438b76019c38d887c9c8316dc2884e3f98de1a446284e3d9c7a30a43488c249c7b1a543538c4e9c7716dc28b4e39812a02645a78b570d221e7a71bce37111e021c5778b0b16361a543f88b029c6f2ccc5a78695168e1fc45af4e35806e00ec32d8b0a9c67015c02c809910fa233a718cc370fee321a710ce21190138ae713887110e638aa717cabb0fe22b42716ce2710de21b4715ccdf00ce38a622289209c4f247448f844319bd38961d1803f0245388e62e868b1895388661887f7175d387e70e8c2d0fee2eaa70ec7e90fd62e7a70dc60f0dc21b5c32d80ab0e22059266fc71119bd386623e88911275385e44785f51199385623d89389c270f440ec81409c231aa43cf4e0f88820d8a706c8d10c7535c63468d709c17116424f4e098a021f5a703c2410519381612183829c0723541c04a2b94f228aa700c7491bff14a432c4dfd8e5e1dca569cad3108a2b2a6fdc2db00cd37e61e788fa9bef08d41c14df58d3223fa6f9c8891a0d37c6533899313fa0d126f7c3cf11f937ae22484471bd537b63d188d69bd721b40334d8b8046007c6c54de9865610ac1b04de7878a0c7c25f4de5882a0f9a6f1c8d3107537860b186e09b6f183c6db4ddf947e2a4452c4ddd89a214b26edc3b711fd376643480669baf110449049e9932e27a24f2ca8113c937560dc82fd0929374e6e6890c9ba3354c68e4dcf8a1a1f4a6d8c86d1b6135b623d8d6c9b9b32f44fd4dcb997a29026cec46f1b39372619884850801371e6d989e29b8b105469d4dc393f227126aec9371aba24e26e0c2fd010d36fe4c88a5a9b7b0edc47e4dbb93f228526dcc3c911f927e654889f89b6f1d0432a4db5944e36ce5488a629b6321bc0334daf94be272a6d6c80711f136ae4c88a7e939f2a244e74da994fe2a0450b4da7901a35126d2c60f0eaa1b6a6d1c32b0801368622083b10985367e21b84009b3b0cc41c04d9b8a1e019a6ccc329076e0e026cbc40f121936564fe826313cf264c4f34d938ea636462c586e09b1f21cc0334d8d87a623ea6c5c6f30c5136261dc83849b0f1c7448e4d8594fa360e5488a8e9b031a444bc88f89aff1a2c47f4d7d8d1623f26bdc69112be1d2c3cf86550cb218442e788f90aa214b26bcc68b11f135de4b08d75879223ea6b9c68b1ae3181c32b4d6f8d2a23e26b6c32907620e026b5c3b91ad311ec1c24d678c0e1a1c6b2c74b0ca9358e4b284c69ac3265c5004d5f87a60c7c1474d5d8ebe22440434d5b8886019a6acc32907660e0a6abc995148935564b688fc9aa718946a8ca6714f2290a6a7c3451a9b29146a5ca5f13fd35265138d47952228fa6a2c3cd11fd350e3dc8d4199ce27f254dca9d153534fe46983609a7b1d5432d4d3b8dce243269cc3350666006a4f0ca7b13c128161de88fa933326645024d37877a23f269ac50d0ad928b64ca8a2c9a67217448f4d318d4223e2697c3c91a5b25dc47d4d2b891a122c0434d298c0e1a2432b4d2788821322692c329076e0e0a691c97511f1348620a83409a3f16dc0334d1d89ea1ee268dc1930e4e16b42dd883e9a33257c35588fc9a2f036431c4d038b5a340a68ac6070d161952689c7d70faa16e443580669a231f5c3ea85b90a2134262ee8d089a1f0ac44204d0d908a207a685ca8d14df2a745374d098602021a683c95d1269341620f89451215340e2d7891c9a0323541f986da99ff0a842014cfd8912121c0434cfb8f4e235a67cc88f19ef255c49a4cf5911e31d2679cb8719e303145e24cc19982001a677c0b70c4533b6244875f127933ae0c9840099d3058c36d4ce79326299a672c75b0eb2021a671c98f147e188a670c7d90fa6200c1154ccf800e08446674cdf8e1e019a66ec43b1995336e19b83390035336641d884105be16bc03349ad92aa24e24d0c9ad1313014c4c489a099af260c0034cd58f52163441f4cd38f521eac00d4cd1800e333e02989831512267a666c9ab151228ca665c86510c6019a664c58b0eb21b5a663c32b08561002662c41f1215330e27a8c28998301cc4c38a8b135932fe4d68072997b26445494cbb89ae134c41c4cb98c22184c00d4cb78206195a65ac21906c932ce06f863a99630e845eb4caf995e313c33f8c24995f19a43368c28995b0e441cb8bba99573264654cc810fce322a653cca7195230e43348c3c995319d43318c4e994f311c62c865f18ed32960b2800900cd) (q (ReplayFast.packedGroup 6 0x2d5c3548ead168d3aae32e894d0de639a44844a8f8cba2a3c3568b57168e1bcc27a8ec49d1b02dc75b8e8d16de39947558b6a9d770f3447d4eab819a3aa45478b570cba1a2c74f8b4b0f761bcc7614e8d9d763a343d781171d56015455389210c6203ac0728015002e02a41978a1a9d77033475b8ebd1d563aec7638ebf12413b264718b4e9d7f016402a8ebe9d8f033408b8eab1d6e3af475d80b70cba01e403a805900aa2a9c49086e30c622d2c0728017015202942c886e10ed2399c5b58e9f1d8b1eec761cd510c513b0638289209d772dcc05b8a8f1d753afe31887229d7b399c65e8b6a9d6f3aac5b18843108a2dbc5b38eb316e63adc4b48ebb91b22daa75cc5910dc13ade755884316c6211448f8b6e9d67255c48f4eb192ae2472755ceab1d5f39945b54ead9cf213d46a94eab822e01545538ea5169e1a2c07580e506a6005400b80a90f5e286e3d688d6932f265c50d4e6d913e233265ec96916cd2a3e32e86a70d3a2d1c5a584f51aa61eea4e5cdcb122126464bb8b66819b39945b581ff16c6025c04a8093132203345a189cb166e083c59983d3052223c42638b5f11c223a45b9847b1675272e1e489b5169e1a4434c868b1d3e2d5c7578b4b081211045b788450de61ed448889bb997a29924dac097012a23ac4718b3b16e611ec4b084c6819b03345b3498f876e0ca41b040cd932239945b580cd131e289c4e281ff0cba3a945a786910d2a1a643458e9f16ae2d1c5978b4b039226d440488f71666083c1068203007e0ea459b85471376048a4dace6516d63a945a78699165e1a445ab81c90d162d2c34a8b471d3e2644066898f144e27140ff865d133e2cec4da8b33041e0834101803f07522cdc2a38123076e26ee2f48eac936b025c04983c10521267e4748b5e932339945b58ea5169e1a544c6cb470fd22d7a4c2c8e51675260e49f8934908f0ec426440cd9d562dac46e80cc84a7094c24e47b389e61ed2066c7b316663aac5b5820f166e2d3c73680cd076a39f2066cb4f1cda3aac5b587b31666083c5478a6303fe2d8c0668b4b108e2dbc4228e79168e1a3c5ab86f3129a2422423c1ff14c61ecc599820f041a080c7558b4f1cda03345a58b6b0fea2cdc51f8b630cba0154553898d016e0d64072809b108e2d5c3478b471cf213d4421862116ce1b8c4b78924908f211c5728aa5011226442778007130626144cf8053132b1bd431149918f6a188442186e3124526365318eab0f662ccc0ff820f169e39b40668b4b132226345ab499196d61ebc3478b471cf22d9c4b788151cd526365b18a631d562dac3d98b330fea07fc107820d169e39b40668b4b108e2cbc1c48b370f5e19745728aa501123acc53f8a851322265450b89cb131a26d420484411d6210dc5a183dd017a030c59f81c912a60dac029849f094a267c22e8257130a04844dd80f8936b016402b83670652248449183dd12e221e24c6c65d0f662ccc1078b371d562dac3fa8e6d1d6607fc75b40cd965e2d3c5998b6b0fea2cdc32e861b0d121a1c5a38b571d6629fc5428991132a285c52d89cb019a39f20cfc8451215033601f8389166e2b94552808906d60ec41948b430392254c0918121016e02741b38409093e12940cf830901f226ec4df8985131a26d44d780cd00e605ec2f387789d670e24477895311be3aca75bc6e3165e0e245b58a7f1322285c52d8eb506ce1024220843712322d0c59f81c912a6127c3b9845708be1cb449c8b729d672d0c1d88b3a9cdb1ecc5998eab16d61fd41078b37040608345478a6303fe2d8c32e8ae5154a02247598b6f108a1ed42728eb7165e0ebc75c86890d0e181c5a38b57007e13cc274894d1cda23bc484890b00a62a143718409133e265431e8361130a272c05b83291306047c59d80ef000d3ae675b8b4b1d5e39e42048b4712221a3c3798b569d6f1a5c3468b471cf22d2a759ceab16d628fc32e8eb3165e1a5c3468b47169613d475b80b70c493ade04a80930272040c73e4eb38f662ccc7558b6b0fea083c59b8a63147e07fc32e8b63075e3acc3438b571d6e102422084371d622d0c59f80b70392254c1b288ef065229fc59d899108b2285c24f4eb786c23ad61948e7c9d6310242208eb116853ace08b87f5041e2cdc101820d03fe2d2c757840908822d0c4238eb31d5b2b9c55380b71d5a0d94265832d065e006a423c84709ee1ed2759c7f50cba3ac45ab868f168e13d43124eb1875e07244a988ef14fe2a144c88995142e272c252825702453abe02a8aa706c20da419780e49d571ecc5998a63147e2d8c32e8eab1d4a2d3c34a868b168e2d2c3fb87b5108621145b78b671d461b8c3104e6b8132025c7354ead95ca2a9404480bd01863342755ce9f1d533a945a74ea783ee0922752c8e716bd39b604b80950df22424488893f12a239b2751c96912393a864aa891c8f671ecc5af4e9f8d2a1a2c5a384f516953a764728b729d370714060811c930f2a2c4c349a1934201ca162c2c5058612923d9cb6703fe1ecc74d88f51d293a6e04b8093052223c474a4e8f879a0a423d9ca3f0132025c3d98e8f1086233c74cc8091d293a5e06083428f6707fc32e809701261f943f387e90f660a445b58b47079a1a843568b3716962cbc749c0c50c493a3e53181ff0f6a13947478b4709ea2d2c7498e9591b62daa749c68b1d23) (ReplayFast.packedGroup 6 0x16437188d316be334c79a8e81021a03943d284e116b639cc70d4cd39dc632f45a7860f19b6196c5af8aa715ce334c0848ef09d03183c32d8b5f11a61a545a38699165e19745a5807500aa2a9c573807900b23cd42c8810d01ca386c7a58b5b1ce73a7c3f480cd0f72299c53c8a430c52031459b83b7086e0d8a66dcb4f1cca2dac412869515ce01e47728cbd169e183c77188d71e862cec66d86e11e8e0fe47398e9c99b72d3c7328b6b104a1a54573807909b214b2412ce6516d638e465e8b4f0c1e3b8c03b8075154e2b9c03c80590caa194c7708955127224d447e882506ea123c74088d707f23c4c66d4e8180ee38e47328b6b1dc2255465e8b4f1dc624e4307865511fa0dd403a805900f22b9c49a8825091e194c47c88d309ba14b44038e81113620c437049c79502271a7a1cf431a723c4e26c86e0904b0dd41ea84a7021a394448f8f35104a235a71ccb4f1cca2dac65e860f1dc601d4573807900b22dbc7ad86551e2624fc71c894312a22d9c5b98b43126a3c3447e888907aa3cd40864f5b9cca2dac5a7805500b21a2c348872a9e273c4c7a94f59891e24f27abc96111f93d4e4cf8b3a9ea325dc6dc4f4f906e1b82789ce6516d63b8c789876b1e6238e2789cb6f169e39945b58cbd0c1e3b8c02a8aa700b21b8c395868b1a2a194c77b81091e9e2d0c7a98b731e26038c31d84d11e96144c2a68f5111fd3c4e65e8b4f0c1e3b8c7328b6b0ca601d402a8aa715ce01e402c8dbd06523c4c46b816519a6137475c4f558ff623fa7a9cb6f124e1a2c77b8b430c1e01545538ae700f23d4447e88ff12fe201c2968ddd09ba18ec79f80e29ea32d7c02a8aa715ce01e41db83c1166e038c5998f330c762a4c2728ddd150234d45328b5b1d7f1fac75f4f4f8d160ef44c888fc94532a045144f4d96ae1c045a54f4b954e2b9c00d8d3919f53cd600b80ab1d711fb63f387ed16b62d1c3448f349e9320dc2034e739dc639ca7a3c07500aa3d1605881649a732a9c5738d389e8701d402a8331066a05927a0c60f0cb6042419883331c36163400d4f3f8652235a65eccbd1d5d3cf604c809315ce01e42b5856d09fe14ca790c52d002e006426e8e778676235a65ece771e423b8c02b8055197a3b545b9893911fa23e449a8b6711422d7c48f84a71d56112c2428ef0997b32f473bcee301323c8404a805500b21c9c3cf8f311ced36166c288ee9e7708ec01f82629e6b1f943f68f349e731a144774d35900234d279bc7fd16cd3cd669a8b469e67107c4864f3192ea2d9a69ac099012634d2797cb671e5b219c04c809712d23cae3fd88ce9e53181c3294f219dc63c843b5878d1d4a38e47574f27948a352e6a583429a4f025c04a83c91a4d3c9600a80190c313c8e2058342935f26bc0394f2180aa01643918e6516d63c7e3458ea89e3b219c7594f1b8ff223ba53fc1c912a61dcc53f88ee9e33256c70a4e739ce624e252eca5f14b93c4e7398485167624bc7718b671a0e3c4a78bc01702c63ae2739ce731e2325745b34e739ce63b8c02c805516d62d9c4ab89630e4e1cac3048f111e2b222449e4f119e220ffc73ec3311cf93c4603b8057056a07ec0fc88d69a17342c4104e818d9a058c78a88d69ce7015c02a89191ce60cac7404e739232015c02a8e731d033a0422a4e739ce62464771807900b2015439587270c123c444ae893d11ae3c5400b81630dc2101c41a85909e2b01e403b8ae7154e334c44d4f119e222cec789c8df16d53c4602a805912321cac39386091dc624f446b8eaf00f201dc5738aa712ba366444d883319a602ac2034f0f812a024c1e786a51e013c2e1e48f0a9e1b258404b809508f60ef42634f0b812e025425f893109913c2620a890c9e0f07fc4c74f0596c622244654ee39dc63aa2781ca991ac20d02780c0df02853b8e7718ee09dff072477ec41f1df71dcc4868ef99b06296277bc0950126040c77ac3c302813b8e7718b669ddf115c49b4eed816e3bb2773c0d906cd3b8e02a80590e961d543938ee31dce3bba779c1031ae13b9e757805500b21d2c3aa872712ae3b8c34588fd0c0e1a2c47c88a1100e24dc5af8ee71de323a459d4eef92ae3a343aa86070132025c03b807500ae015475988cf119624cc5af88e911b62cec5b5868b0ff623f46de83bd08960cc446b8ec702ce101c0fd82b49ddb139431d4eeb9d8e235a774c20f0f6d3b9e03c8ae706ea0dbc32b88d71dcb13742964ee380b201547548ee10e961d543914ee19daa2dca76fc6991bdd3b7634a88fe9db719dc76cc1c90ee53b5e06283449dab23845af4a039502280a769cebd16b529b65408a6c9da3083c1a08d411a393b3e08183bb02813b3608181409d97015c55381ef04553b1e00a80170f593b1652c87729b7f0264049807915ce016455385330a2e159a53fcdbf14fd3afe10787b89d7b1fec5b34eb7879e050a756c07500aa02cc0b34eab91fa129c03b8075086e36f42474e8d8132025c444885711952a3e5478b669ce313d43104e6f8c2e0592735c3c107052a3e4228e6b12d22dba4c9c0cd16c6197405b8e8d165e2a3c5b78e6f169639c43568b4709ea1894521899314ce1eec68e87e516ce25a47354e7196d603347468b2f1cde2d2c05b865d1ce22d3c34b8b470fe613d46e84a8f908a2a3c5a58e6f8d4a1a347378b6a951f19745478b6b1d56))) (q (q (ReplayFast.packedGroup 6 0x23ec1c483d3078229126a5c75d19f129167ca8f931f1e13d43f4862117fe2e2c60b8a45018a102c6a54f959ede31027c9ce5f1f2313d47c7cc2d1f1b23a45ec4f8b96363e1e4748af69b4b0c5444888cc94cf3e0434886990d1625746938a011d66219c42189210dc6298c70f8da51f1624e467c8f871c3e11fc2468a669b4b22446d289369f171d7c3ae8e1f1f0f021c5778b071cae2baa7c0c95d1a4e28047598867108624843718a6311f21f9440488a1126a24dc3a5875d0ebe3dfc6d2808716062bbc58b8b13160e3d7e10786731ebd369623e848b14ce36927bfc6071ca63dee013802b0c75299e79d8f7b041e1edc5338a7914863dfc2058c0d18263dd46054f7f97ea2fcc5fd8f758ce639c26d2cbfd182a102c7bf4d278d2a36b2500cd271122223c4448a6312ba19045008da50eaa183c38789391c6a021c0d881b50dc2196c71bc4d90b213696500891b032636944ae8a631a4e223c44884091c6e019402e82db08863dd40098b1b1c3a2c5c3fd8f4311f218bc7204e1d9c3a35ca7bac0870ebe24e40d581b51af634543914d73806e00ec57f8d73160538de500891b03261b8c6d28d271122223c19e8a63089638dc3a5875f010e00445518b1b16062c4c577822b1ab6361c3f885b7160e19cc7a18b17041e3d7e27a8f129e871fec3ed4e3792ba298c44788910812190449c8f19094e11fc47e88fb010e38dc34587fb16062bdc5778b07162e0e347684a0192ba298c693888f1122241447686411d620b7c433886d11423d0c47d88f90712197434c869114023e1c7c08f5f162e3dd27c4c48d12713e1e3aa860f12721b6c0d88185194936964ae8a631a4e223c19e8641101223ec47c838907a60f041eb86950d22229474f82df1236219c22581851b4a3e0647689051e8619745008f811ebe3e0e4748c7c9ebf102427a8f5f18c631c45c586e5018a3c9c3104f8191da24147a18be31ebe2f9274fc91d119e064c16b844a914b229474f4d278812298c4ae8935126e1d2c3ae875f1a4e3e0447d88f90cba1a2c34c86951f060f0424782f31f0b231c466886d0bfd3e0e1c4833d07b2122c0438aff16062c4c5778b0715d600fc0e480c50246370c1a14f8192ba298c49b89350eba1d7c693874b08121f943fd880710123a9c7c0848b010e00dc01d8aff16062c5c6b9caef073a3b446b98b069f03102424782f31196210c7bfcf7b1efb31f44748be29ef73cec7bc839d071a2f5a79dcb9911d22eaa755c6070d1618e2753c8b71d3f17fc2d9891c9a4f11f422184450952021c5518db100ce24742d988ca94c72574320805500ae025c04c88251e5a3a34758892116b6210c2048f7b14c624d449b88cd0fca20245998d27166e112c7868f79071a2cea693c641104a248403b807515ce349c755848f11ee1924321832907063a9c46b4a63908625744508b5f11f623e41c486990d2a3a7c0668b2f168e1fa43dd8a6314ce2a4453c89e313fa0d0459b83cd076e2ccc79d8b3a9ef7257432088251242102475888431e5a2d6c7468431086e2d0c59b8f7b114223ec47c83890d161a6474f80cd16962cbc3dd80c514d635841a14f7b9e5a2d6c04c809712ba24dc46684850fca202459d8b3307163de27b4c08719fa3da27bac0871ee312347b4c75f12713d7e4ab8eb1114223ec1c488f91086102450087e909ea3b443da8a6714f227f41a180c516ea0f04672c8e916f1280632e8eb110da1024448888f11122aec71e8b0316fe36c40628185068633945008c27143a1b9452386229e873d0c448888f1ed23dc475888a11ec23dd447c868b18a6223c4488f431ed23d7c7b88eb11ec23dd445088f90d161a8461288fb0712210c20487e91ef22e8c1e088e917b93de61078f671dd13dd65928c59010e181c31c8f750c793dde59280869eeb01ec344875f1bba24e47b9c1b50cb53dc6448888f18722c1c62080870ebe24e42468f6f91d22f6a790cf210cb53da67af8f6911ce3102672cce51edb1b6c36e84df0b213dae0c286de9ed322247588f6111420b7c4218f4311223da431e863f11a22354305860d11ce323458d8ad111f61a94350801b1b620e245c58c2d08760adc4758be50782387c568833d04662eac0fe820f007e08d43db8dc79b8e098a7b4ceb110da228442184091e8600ac6d8843b11ce3da24d5ca8913553da601584e5067a323447c88fb0d4218ac1c48513002e006426b88d706760f045d58e1f041e1ed47b3cd4106813d9626985909ec731a43508c269ec3009c0c78db09ebf3d0c6418c7d187e3ac445088f91ebb1a2c7a5c8e718a13d0e4ab895d193d37ae75889211e8637ac3038f4b1b623d6e013802b0c793d2e303818f089218e43458bce9bd72b046f58bc09e872efc55e8dea9e8324f449a847513013c4e3108d510f713b9624283869d87255449a4e9d908a2422740c331070d38e675288249a6b1a8469a4e1b9b961882520ca8114810ff61fe88d699b70cc446b4cd393761eda532ca8114c920965af8cbd1c721c2c5a58b4f1cca2dac4128699165e183c66988d715ce3b8c66d865b00ea39441948b37018a2a9c7a086e31d022d6c0668e1a9d0338e47328e739e5e2daa70dc695168e197474f87e91d861ee2669cb4f1dc639945b58cbd0c1e336c32d88250d2a2d1c34c8b2f0cba38e43858b4b00ea01545538ae700f2) (ReplayFast.packedGroup 6 0x32e00f80ca8427008410942158042085207cc02f01f108fe018823e89f7008c27d44f9804613e2020c01d008117b604885ec8bd702442f54043803a010a064c01f01913f9e4008edc9f5325b47d44de9879237a27f0c0971fc13bde34c8ef69bbb00ec6ee4e8d92ae3a32720c02b1c8138ee0158e3a9ca300dc7284533807614ca297c03b0a5d14c601d85308a5b00ec296451580561452025c0350095181604c86048bff02642ff46038132180a300c0990c01038e01380e281cf009c07340e5804e0392074c02701d10c8e04b83228643025c1904327812e0c9a0edc09503b5078604a81e0808f00d402341e3812a078a024c0350091077604a81dc9a1300ec684410d806e0432087c037021d044e01b8112822300dc088424d8072093208ac03702291446015851081d7009c0754325812e0c92119c0290465077e04a81de849700e4125424f8072093a124c0390491145e01585168a2700ac289451980561462118c029046108b6014822c845f00a4117422b805208aa7c8c0951f213d962d58f64889f00ac2274fe5900623fa7f1c69111f93f8616683249fbf07241cf849e9fbb064c3958fdb80ca11527ecc04502813f5e2c586d69fab162c41f4fd383b21e827e8c5df0ba223327e7c8c70ba6233a7e6c58b0bc129ce53c8a729f9701140a14fc9905e1b7a7e3c34113f72a044fd4a71952229c27e2c18109853f0e28587da9f8306cc2004fbf90b2216c0334fbd85520ffa4d5c9ab00e53eee16982b49f731d2c49c4fb78df2109c4864fb58182109c1a149a780a6294c4d34fb38dce30ea7d8c8eb18711e4e3c988ce9f5f0c141484987930e001a7d6c6e30dad378e6f183fe944729ec5114fab855e0ffa545c0b70685288651a8a8b14413ea6218891e9f4f2034356890083eb07d40f983fe9f4b1b9c4844fa391d62f6a7d0c2cf07fd3e7e4068695120133362f58ccd00e53e7615883fe9f37149c32b4f9983fe0d027cbc5270ca53e563aa893c9f27183c46b4f91834e06040ee4f8f901223ea7c6c80311f53e1e40689009f0b25ec2fe88cc9bb3101c1ff818519b121de4358dd890eb21d403288769dd702cc7754f8192ee31127bfcf7f11ca23ac62e4f7f97ba238c5f74f6f97aa3da64758bf69e77237446f8bdc9e4332444718c529d4f018c03088789d03182438589211caa397e36b82df030a340c0334493836a06e468a44918926020424841759526296c37c890d02ea1dca71bc4831a1138d617d82b49c3b1c7c38e80669c071c6438d806684fb09fc13e856c9bd712e4255837e9b83018c032844a9b6b0f0c0818dc1028215546da88fc9b8306240ef81ad0356380c32a4db58cae196446a8381070624c46ea4d7b837212526b9c95d11f1357632f86209a970d941b0818f01c93446600840f183132e66888a6380561f5a500c9511e650d2e1a58b1b006e00e45008af31a4a3e1a452c8091d750d2e6a58a6312ba35741a582f31122257453189350e96352c6938f851d4e232c42187e5091628046b98cb915a22f246388c2d1b6211244908e530dc622946204cb992ba298c6938d4b14020d2c44882f3091624d43a58f851ae63a9c46588430fca23a45db8ab317b22f846d884491242394c3718bdb114b13d41a8c6731cbd0d2e5318d4b12ba349c043875f08fe12340d581b5126a35ec452834b0c2214b432c869906a232e46b9c7fb1ef932e64ae8a011972298c47d83d91bd6219c7be4cb991a2202447d83cd155e2f1c65c886719fb086c3ea43519a96298c043895d091a28041a8880911f60f34522cbc911d22eda1a8cd4b14c6021c3af81b512ba349c1a586110a5a196434c865d1a2a06ac6bd848d08fe33f47ca864114c625746938a01148a352c043875f126a37cc6b983511c3e093446a88d1114a37044508eb303261c8c02f806519720adc6da81fc9b83387c4ae88fb07b237046f5ceb3119e111c1904dc1923621b4391819106ce36d60ff8f911e2535ce4ae8eb11242228447d83d9089236c4695cad119cb23a4559435192ba23b43718eb1124237ac45088fb07b211246d88ac90dca2b121a5c95d0ebe24d40da8d15091a298c6a58cfd1a4e3c8432a865b0cba1a6428d8ddd0a5a137446b8d2b1d660d441a58f4311f61f944048f7d123a1b8c6da8ce511d22e62672cce51f1a35cc7b74a3f952228fc3104db5988230b45c58bab1ae713d401f86211a92150a695c84310ce228447d83cd1efa387c79d8d7311d231046168d2b171535ce5ed8bd916f234ae27a803f0f6a36d42a14a459a96298c4ae86410eaa183c49c89351be638d44488087036206d436d86e10cb61c3c71b4a019a9625746938a630c820cf450087550c1e24e449a8e3519fa2244043848d036a3c82500c33d12ba349c5228d2b0022004c5518b170ff6219c47d88f9123a3acc34586910326390450084390e463d0c2d9822b04f2233a695cd4b14c625746ae8a451a9625746938a6319fa2804759886718fa23a46958be294cf00e46e04a459a9625746938a63148a1a2c47c8f7f1f021f94404840908623e2c6b98f68948b352c4ae8d2714c629144218eb3081228042188f8b1ed22c6c70e880911f60f047c34a459a9625745318a451f163da45338037007212147404f8b9122121c49b4a679f163da2522c95d1a4e3e045008a670cba1a6449088090dc6)) (q (ReplayFast.packedGroup 6 0xe2860c7a310c21f627b5c03f0a8d29461078c828dff014c52886fe9cbf248448e8e5f0db53d6e665891e9d031c2c490891d05be18247ad8e811ed621744388067030a063c36f863d217f175c7b24f6b8e16248448e82df0c123d6c7408f6b031e019c68186df014a40727b5c2df0c121c2c7ad86390c7a1a842dc851300ce134c7b550bd8d3223f285dcd4d0c5142e627a8a410c41353e0628d4f216942de3fb8d1ca16b19dc73d50b396ba2c644d050b1841e3bb66d989f90f723bb41a250af8c0e1a34856c1030ca942ae11c8237198142a62f4876ea14f096424e50a58fae1f4c16e822aa147393c2ff50a182060e0284fc411213b082c1a0509b98ce1ccc63a509790ba425c70e891ca133302c1de8bd8a12f21cc3d1891f05b60b443ec883b107e141c2ec8e46a12b1e8c42e891d123e1f4c2db909383261c8a848d091187a198461450918cbe199c611508f8dca188a550c997154142363fd8c9ca1171fec5e650898ff61f52481c3d51205421e3fd8c56936f26dc4e8508591d62fa2841c60b0a0e138a840c8d30701103647e83bd07862df2165c20d081a0c2c14b82caa0ff1f943db507d8d4a41ee1e188fca0f3053466850778d4a41ba83ac091011a1dda4f5c9d313d617aa839cc6f18a21cbc63050719be6319a5a9cb530026003c0088a06a0df0f5447e4a6f93aa29bc72d8820a0db312c835c8e3187141a664388e318a10b2e42482caa0cf0f0c47d5065923a24842228ccaa0c70ccc124506190862472378c6f120bf13dc310505d97861cbc5e0505b987a30ec3978c38a0b341641d583a1172d41665ce83a51775415e2058b0aa0ab415482b8c5f0e76313a82bc7330e72313282acc7b18ba1cbc6365053854620f2828c63b09a2195a827cc770dce31a2826c75d0ebe004a825c5d10bb615aa824d02f09ba195a6ecc2b11bb1411e2ab855d1191411652f88df14f5410e070843f06c541065f3884517c540fe0d98166a07b31ec3738c6ca07706b40ee50398a1e1f6281bc2fb05fe07f281acfbf107140ce04285d72063210457b82b2a05f00ec01b8656a05b06dc089502b83921dd2814c5db0a65409e47288e117c9409622f846717ad408e80d9021992e2114643501f91ca2fa280ec1b302c9406e3da8c869327264c5ad5019908a1ed280bcc93108a3202531c02914c5405664888e917dd404e2ef87672023020444e500f8bbe2274806c0810ed1402e014802706c940263d58765865a235a3b0c76501061d82803c07f00f61da2802c60b0f52235a801c1b7021d19fe80190050cfe1a145c3500598521a0c5bf500398ee2e443408c32a00314242b24fe189fe1592751cfe11d453ffe19688d703e20d827fec36306d20cb4116404b8126012a7fdcffb17320e545ba4ffb87520e4c5bc4ff998de1b9c6304fe19fc2313c3388b869fef00640fc858f10813fd63d48ff38f56006a7f8cfef0e4e18da7f7c63b032218da7f6c32f0c1a235a7f1c10907013f86334868317053de653b866915212cae269850316552c5e00a832f162d3a8e63b8c590cd62e42724c33b006e00e41c24e0b80c60592595c83915ee21fa593cbeb14be07cc1bf4aef83da2bba592c389079e0edc5c78be90392382a590cb7707862eda58ec20f1a412c6e5f183c317112c5e06c8b1386ca0d8c16d822c961f18242c685850d92144c31b4b0b873a2c1e1078340960716342714aff8d422bee40088fe95ef20e4169884095e707241d484a495df0b3c1154aeb99761e8c287858f10712b9e10687b695bf1fac7bc4ad592e63922562c95f1fc52a8e71c8ea280372b6400d4a9195822a42544cabd15112a0655c8a8094f72acc53d4a7995be29e253bcac914ed297e56e8a5e94a72b8c5294a4f95aa293a525cabb149529265578a4894732aa451c4a1f95a2287a50ecacd1439284e5558a1294172adc5054a07958a281a043caa7010d27be55389ee806b009401a4a9d85de3f82025c0250095011e012804680930094024404181160102021c08b008501060168040808700b402140879546021a009c013010d00460088086801f003c043401b9642006a548cb0b00352a26583801a95032bfc00d4a7b95ee006a53ccb27003529de589801a94bf2c9400d4a539656006a527cb1d0035292e581801a94932bcc00d4a3995d6006a50fcb1b0035287658b801a94272bbc00d4a0b95f6006a503cb0f003527be573801a80fb01f400d407b80f6006a01dc03b003500e601c801a806b00d400d407f80fe006a01bc0370035014e50980529387284c4e1407394a601ca4d2ca771349262e53b898a93d729dc51c400794f6001a4eeca7b13b926fe53d89be936f29ec4db499d94f626724edca8913d507a654081e893b32a4452549d79522281a4d4ca9d1351275654e8a4882ff28740bf49cd943a282a4d9ca1d139926c652f8a4e899f29e426742cb94f20b2a267ca1f099d0b2e4f782ca83d3276c0f449a993b207a20d2c9d7034905fe4ea817e80e726cc03949a5936201ca029c9a900a5268e4d180529317269402940079316001a687c7ab1a1d3b463fb8ed09cc31fa47304eeb81623baa79ac6171e693c5e30b8f169c8b00ec7224e2d92e238b274dc39f1d3538ce04b8e329f4f0f5c7d34e37807638da7f5c8031b19367e1958d9e9fd31fac7744e1992ca3862186c08f0619) (ReplayFast.packedGroup 6 0x27ec54992290dc61bb43798a0715921d0436d91d51b6d2c1e4698a63159a48e490b8abd157613d458389fd13fe339c6ab925324aa2aac92b88ff0cba1a4431492598de62b2292bd239242e2af446a800d001600241eb83c1147219ec31486e30dda1bcc5038ac90e821b6c34891d50ca949564698a63159a48e490b8abd157613d41078e2f0f71494e55d88d314c62b3491c9217157a00340058009018a2aa434c88ff07aa0f5c55c8a13083e3b42583c8d314c62b3491c9217157a0034005800924a60314554869911fe0f541eb8ab91426107c583525391a6298c5668025001a002c004802906860d1420f820f15022aac1e98291063e006a928c79d11e21e62927c7fb24562b32926c00b0012003447e924b92ea006a919d233159949260a1813f248f06a40ef524592d2006a921c65f2483072473d923f9bbe1dca91ed21d149548ee23a8961127148e65609237801a0024005923591ce287a919c7fb003548c6404801aa45f002c004800d244e23ea916c80d11fd48ae006800b001220244038a131da22aea914c00d001600246cb8a0b06563ccc524522792ee006a912c00d0016002490e522391c62b02910c8d503be069c90986daa43f238c571521d900e006a90dc5d70dbd48660d8848ea42f23543458f7aa42b078c0ed8785035624e2909c1ad03bd484642884211225483e343919aa41b08443db520b90c2217c0335209879e481e06f8362a40b018c030887ca407201c2b6520189b6173c29951ff888e11240334d1f923e247422384491a3d37ee48f891d0faa064c6fd51fd9d021c2c490891d087210ec2dc8066a3f71b9485a51f990aa23128fbc665018a3c9c31251f58bfa15aa8f9c4d10a6547c60c38404a3df199473d51ed88020b4420351eb9b46101417c8fbaa3d3089c3ea51e7841e4662587c60923521c0489c86db161e1b7a8f2c1ad03b5478e24283fe89f3166427c51e196ae00440078a76999f08246674425884a214448551df876e0dfa8e9c0331312474a8eec4150dda439a8edcd4d0c4547664b090bca3af259c7dc51d5835e04328e9c5cb0347068c65f51d181760d0a7e3c41f073e3f1a8e7c9772225366e31c863b0326366a8e6c0450ad140c64699030a39700440098036a39307640a151c7804e00ac31f51c58cae470e2ed8ddca38317746ee51bf8d3a34da8decd41223d46ee45b87a0a37302440458547168946de18e84c4a36b0c7446551b392de24828d8c9791a6d46be78489cd939a2a62731c39f1cc546b616f844aa35715342688512a35318243808638a34f1c6c49051a5805a00c458a820f04c5468e04a8099104a1e726c7c8711b1d4686870820f16b1466653287b69dc73b8c8cc519f804e00ac55e87150c7d3b8e04a80991dc61e828cec7152337181c31c4ecf83b21a4c7675199812a02643cf46eb80a628ea362c6c50d7a05340a486eb19a1465e1d2839d183946561d4912ea2770ccc89d519389ca35728c8c3a90392128a8c7c69721594636269918b8b56144a893c45f224d3be677c8778a3134464784518792ee3272706c6a11002143470687d6a30b25a464e5183933a268a8c0c45b134145fe468863ca2fb181c3448636a2f718243858638a2f31ab457d51778faa1f644008510a2eb373478451738746398a8b8cbe9171e319c87f8c56a2df197447f516d8de6311289ac39d071a44d28b5c50d0c7545a67848ef90edd459e1cf8dba9deb040c34c8ef4a2cb275452b51638746104c84f8988a2c3407436f515f8d42441a8adc96d22b5457675591391ca9456e4b48c1aa27f44fc36b515990aa1f4a8abc7d922ab2bbc41f5153a1fa13aa8a8c617229f0cd446b51458dd245128a6c45f2297102c7ef51498666451e3d588d6a28b052435f5143807e150a8a0d1390dbd44fe0d986de8b3f1ddc2cf8772a27b42b45c5513b848e0dfa89cc183014a038a89bc9d7142944d65eb8b7d215e303a899c85d12453a5e42e87d88827104c74b51318cba19d46538b91082f183c85642c1882e242c16083e48a3f179c28f8544a25f117c894512d8b5217fa895c4e70c4144a620791278392127a892cb37001e004c0088a489f671bcc7d9440d8cba1032891c18d0285448601f8120a23f1fac3dc511d8022284a88dc01114bd446654b8a5d0ee542a637b90a8a21f1a348875117900e311288ac9bb1215444e3fd8a04a223179c3bb510f82060e046b8838506660cd431b84d10071443634586a51705442e28687daa213040c09f51078a1a18da882c341213e440e1008cd0a203141c31b50ff8c1e1a6485650fd817e188a275c9ab09d632fa87dc0c3024543e63718409124143de490891f10e6337a87ac1c916ed43ce27a854289d73a2427589868143028407c476d93fe36bc6ab89fd1456031433b803f09ea39c4712876d0a8d43c627287d6a1df1e8c3ea50ed83e60aca875ce291996389a6ddc40b1b75434e35690d2a1d3308422c8beea1cf3c9c31150e58d3241ea871c333066a294a870c08b011e099a86fc1450db513ae2758620a1bb2cec5978ef7169d436e3fd8c1aa1b31fec56c50d787aa0ef45bc50d589ea18a2869c80111f138a63888e28a1a32b0455490bd87aa42f2867c6950ad943363fd88fa9b7703147ef8dbb0685432e3d582a71075432620581c3093d431e20990c5818e0d0a861c013001e)))) (q (q (q (ReplayFast.packedGroup 6 0x43e47ef50618392031486c8acd1b1a0034005800901da04744e28db31a8e238c5488695157613d486a86e320c21ed2986cebf00354c2e004800b001a4c1c9228a78a613016c013802524914c1e0058009001a402c52492fd157a2ae46c688e315224b7c8888a38a60b03b422b8380a5fb4bf49589238a607121449b530192be23f297fd25f14bd4bf60068009001649ba97dc95712714be66958d3712da4aa297bcd2b00b6009c012907d0d4a050c09f91c703521e44954896d03bd487e23d921ea5bf4b7c6954d8d87120034005800924da2b748058a491b1a28e41d1839f15564a945404d8d9b1a2b8c9368add07124bbe695800d001600244718a9125bf1a649294d8d80160024006838924da2b748058a491b1a2ae41ce839f15562aa450f92f71a56016c0138025091a4b7c1be813925de04fa96fc05d004a00a4143828d10124b7a97bcd2b0f0e0e0408192ea9b1b0e249368add1a561e1c23d83811b1a040c91c4d8d9a560e243c3847b06fe0e044b0800b001200348058a4900b628e41d18aab1b1a09cc26381a9021e2b140ee52f580164b62979c96111f54bc627a86f30c414bbe35581dea5db25b447d4d8d801a00240058a1f1b1a4bae4738ac09b1b34ac1c487870702002c004800d201629240818a39073e2a044b08d8ca0171e1c80552e988121bcc48652e79a564b9623d926aa5c71b5c2ef8838a5c3224c3ac893ca5bf0bcc19252dd927a22a449c52db82061a4c6db40878916123404352d383b61e7a889c2fd049143668898ae30012002c00690d8a22734ac9368add00ba2b644ae91130ff623ec1e092d309161234190808724ae3f4468352d985fe092296bc90b25ab360c50a52d39a561e1c00589371272495c44881b725a309241c3529b92ca4a6a967c40906814a6e23d89369d2f1974006800b00122b047bc867125362aa22f6c7a31d2d170e2e185eca59b1de42e285eaa597139c66852c98f0e016c02f87270d961d6c3ac9103010d4b1e21b8366a58b003400580090cfa198c5548a91257a4b0e3a5925712694b06376890ca13b1bb4311441b88364272161c41b06820b0c24e52bf92a21bcc784518391122602501c2af080d0db64a98ad906962b72020d1830081094e1c58a93153227ec50189970682094c1b652bd8d26009c01281cf020204ea95dc2f710754ae692b801aa2070abc2438406a18b082c881441d883a431295bc9631269499656c8a4b005700ac012880b24c94ad60d48114a223107c06286f30cee439a39bc73722214ace6d78a18a5631a2c7bd52af9112006a793c80907b139ee06286651e4e39ea956c8fd11f2200c1ec52ab801a002c00490d514962b6494cc8072531435633d90d48edb03143b652a980b600ac013805f0c76471c3048726a54f2b24912929900354a9694f801aa52b1aac94a52a392ee201c48050b7841e42da92cd25900354a86741890aa53f202492c529d90ce006a94dc3d123914a6601580250bfa1a3c2b652978c1218f2717c02b004a1f949328e2ea33f0024006800b15121a7c8cf4f7b8c0e3dea94ac3d523914a4e006800b00121a4435586a7158228e455d929189ea47da947c00d00160024544869d233d4726013802523914a3635591c8a5170d942538366960f258449b4a0d92b62c1a214c98b141a10a2944c75b0dad4a16006800b00124a12943c0c523b94a164b2801aa5071e1c013802908820d9a940c2f5064549fe22b927d8e5a24f2864c45d219149ee4ac8934a4f31a5c32a527787e20aca93ac745127149ce1228477070949c6157883aa4df297c936c8db15a149ae46c8ae28f0f0024006800b0f0e49a652f926791b6287a92cc02500524962932c5fd0ad9498e0dc81b3080549863a78cf8a4bf2374560525d91b2297a92dd2531521496618f8290a4af22444478086a4571a44914c9791b711e1e3c38aaf065234aa913c10103bd1db6107876d0689485e02e802500520a3414882f106493afe006800b0012202450f8ebf14251e1e91c8009001600343c38a7915b20d2c57190d991c2287a559c69914c70f5c47e4787801a002c0048787247a48a453187872472485c55e805b004e0094006800b00124364566922b11e6495456486f30ce62acc0628aa9028604fc0d4922703bd4956006800b0012492a915d239242e2af486c8acd09ea48a453187870fca1904006800b001223f4915841f150243441e980c50cf6284c559820f120e37c43de522ba472485c55e90d9159a298c3c3800d00160024915801aa1b343643c352339ca2020c296522994c61e1c91c9217157a003400580090cba1a5434c8691157628e456480c50de62acc9194b07926e1d7c3ae847d010d2ace006800b001213d43148a471ac20d141078ce494c748a41c49239001a002c00488fd160e2aa49298ab30716298a929c027004a4422583c00d0016002458352298f0e48e4006800b00121a6451c83a319cb48c45554787a472003400580090f0e0e2447f88fb0d3228e4583c39f14c7489c540478791a6298c5669239242e2af40158025001a002c0048b070d2a15b447c88ff143e1e1c0628aa9078633923c3c93f2472485c55e88d5001a002c00492291426083c1a288e913f629ec549833106e62adc32a8f090f0e4962914c93f2472485c55e88d5001a002c00483d707a60f0455c841f0686) (ReplayFast.packedGroup 6 0x2aac1e08ab724c938be695800d0016002433b865f15522a441e192de8c3b19b4014865d001a002c004861d24aa24046c6d23d156f1974695800d0016002433d866124b62aa230ed0d9159a083c33680291a5600340058009078628e433280c51522287c6f8911f0c3a0d144ff8d57255519b686c8acd00521974695800d0016002454491c70dc6354c53c9143156e2424549866d15ba49341e08a1323ce38bc56c466d8012002c00680291512354c53c865d238e1b8c86c8acd156e24245498a651b1a2aac336801a9b1b083c3fa87b68cdb450c32e8d2b001a002c004802b0cda2aea55bc029001200340058a892286197486c8acd1a562b6455b820f155600ac55d8ca514be19b6336868515222aa41df9238994b20246914ab78012002c00680291512354c53c8ca5149e19748e38ab71b1a2b8a917d1431a560034005800912f646fc52f867115520eec94a51439aa619749544d538cba471c006800b00121c547bd8f791582450c6a98adc956f1b8c4828ad9245e2adc8bad1751a4148be4448d2b090a24dc49e89632591450e32e800d001600247bc92f915b93636006800b001223644718add25622a426a9c65d1a562b243358aa907864c22652c65d238e43645668d2b001a002c004884514f22b6438a8f7b15922b047bc866b15ba2aa44b4907a954f255c49b402980522b42503c1af021d0d7e27a8d53216d097e35388f88053003400580091a560d7c01483c124450836296865a805300a4975405f8616083412f405d8fd6148c27a914280b717f49014029a54a281c0148d2b001a002c00484850eaa496495c893c8053281c695800d00160024509835f250a497c55c8ab70052183c69590d9159a1fac1af8d8d154e017402d800d0016017c004905713fe27e46ab8a7d11de2b741e192b114722af40628ed114961a54470862315c61b8c3aa86db0caa06bc6524a07801a002c0048a1324be0d7c6c68a07245e2adc97492e68053102c0148aaea5d3210c55b8d2b00ba016c006800b0012236c4708add15c60edc1e192b11492112c51c8abd250e29e44aa891e8a3b00fc28e52e7a1b22b3492f8ab906be3634695800d0016002495d928480531e1c013802908120d9a972c45712714aee2058adea45f34ac9178485254b2384571522f80120034005835f1a56016c92c8167254a48bc942d285155d48be006800b0012284c86c8acd245e35047f452a58012016c92c8167001a002c50390d9159a284c3f5835f1b1a34ac42192a5149248bc4ff89f91aae29f44778add07864ac451c8abd018a42743118a790dc61b9448e896b15914a96004800d00160d7c6959285876e488a917c00d00160024509835f1b1a43645668d2b0f0e083c91783c3256228e455e80c506921024200525f86be34ac006800b00120ef491152599a561e1c005808102164b42917c00d00160024911c8db14bd3396085838686bf3394695878724462b8c23d837f06be4a1497a893686bf0034004800b19ca0d7c90f922ea447003400580092446006a927d2bb0491488e1af8ce5001a002c004925d25461a54911522f801a002c0049258a43f202c00d435f801a002c004921f14be497c55d924f157a363491787e5001a002c004921f14be23bc53e8ce51a564a94929926b001a00240058a391a561e1c02d847b07020dfc08592e5159207741af8a7912b624dc263827325e90d7e6c18d4721b22b343c38027001a002c00480290de64ba486a835f018a2922972cd2b259f11ec8eb52a5a49e00340058009243e297c6728d2b0f0e4a941c081030d6a23648eb8ae2a5770bfc95d52a5801a002c0048a5f25ce3392927d22f001a002c004921f14be339469592a525ca3dec00680090016297c69587870702192493590d9249d48e691c8d2aa54b00340058009243e4bfa94ac69f2391493e49c8965101d487e9178abb19ca36346958787001a002c004926d20162a2495892f71582493c94a92a5243e0e02952c00b0012043c0408248a52b34ac3c3800906fe0e0c23c810ea0172b2486c8acd00160024006900b149213d49278a13041e4a545348a6b1aae358431086e30de629e44b692cf12414a5686c8acd09ea00340058009261949b686c8acd00160024006900b14922aec695929512f228e48df8abd09ea03146a9800d0012002c8058a491a5625e48df8abd21b22b3427a930ca45f3394936922f15b94a4e3798f12a49f003400580092549492e8058aaea4731a3492950f989d21ee2043c0871a5537de0768df6a0c3072408e4ce58012002c0068ce524dd147628e854299cb436456692fd157a00340058009201629246728ac920c229e44b588fd11f61aac3538a391576031427a86251486339c986506199ca2b240058009001a492c6c68ab925fa2af46728ac900160024006900b1492107c86c8acd2526002c004800d2016292420f8901249e2b62672cce515524b7c91c4ce599ca2b8c3b5800b001200348058a491a564bf455e8ab91b1a1e1c08b90610702444453c895521f223f449c86490d6143e647e8695200624e2830cd2b08ae12148b38ab699cb002c004800d2016292469592fd157a2ae43c3930714f24c2c47e88fb0fca4bbc51c906107020e0c22b8ce5149620348894ce58012003400590d9159a072406290f91c4a339287cc0c5138a271c6a38a1721aa)) (q (ReplayFast.packedGroup 6 0xe02929c01701c94936158883ea47b0d941b0818f2479492e1958361086b10cc21a8066a48b0cb43d3836506c21f543eb818f0b7248f616f806694f70cdc19c8a7aa473121c44a893ca46f0f341e78046a07f234c1ff8407030a40fa917c607245d48d63d387d8a45f1a2c31b52258c2e185453d52238b76064c033521b8656481a90bd20b0e3636346a98439123d482e490891d0876354a900cae3089224828ffca650f7147f62fe869b0f2d1ece42787b2839725dc8fe84c30396019a8fec97723970c7426051c98ebe471e23f8938a37f11f449b519f96760044007801314f5450e0db810ca21f1c049074a758f7a307c4a48ca28f7b25044a78c208047008c01087bc90a7014c53a8852a21303640708166a1ef182490d8e549bbf377c31150eb815e400a86ccb2f0022004c0078a38a1a3071c37a8772a18723541bf8383036a043a84bc56d240215a2832c0a901cd41260c780e2a06b23ac817c8e918a5402e2ae8e40a00f23a44738b3b169e4394194868b11ae347e1b280a91a9500260048d1e9f7f00248fe4f87801247fa7bdc0092395363e0048d8e9ef300249054f5b80123d6a6fdc0091bf5366e0048d9a9cbf002472f4ebf801243da74fc009221d394e00490ea9c4f00247134e498012430a721c00920c938be00490969bb300246ec407d801201f2716c009200d38ae004903480f7002403d4037801200da70ec0091c9101fe004807e8073002401c4e03801240ba01dc009007537c600490489b63002470e4877801221da6c6c0091c05361e0048fbe9a9700246a54d718012394a6adc0091c85354e0048db09a5700246c34d13801238aa56ac00915a933860048d5a99bf00247164cdd8012337a66cc0091a25332e0048ce080cf00240334ae780123362571c00919952b760048cdc9573064c0c38402941b283450f8ab90d42488a55ccadd15722484933924514bd2ae656e8ae3157227bc573801a999f16e42894ae791aa21b47b085130c7928360048ab913de28340048ab911aa2b7431b85b915c6144c31c803b006a063c4908ae70ad622d400d4ae7957222ec00d4ae3a53a2ae256ec009157227bc48a891b1ca6006a55ccab900352b66351813a9577002446a8aba95a316ac2c74acd85a249da564c2d706492aee345902e95732ae448e8eb115752af60c28164957300244f78abd001201fc3858ab911aa01ec01b803b1592294c3b3865b11c62a42564c00900fe1c744f78e1d23fe10e452489190dc62ae453b8d871502235401b803b15820d2c32d902f1ae234a452f872d0cba28e42ff83a114fe1f9474f4ac1a46a2a4255ece531d662aee4b4925d14a50ae615c82e095731c544b7891c956f0b3c1594aaf888206344904aab831a0772554c18702cd068e2e281a2941b36c400d478786c60d9c1e6822c8c3b256448e436d883e244a07bc4f709de333a015c7b715ce080c66840298ffa006a012c0f702390036403825e801348dc004400b818a0d7a004c029127e34ac006800b00122a440128ac915b200ac53c894d12a2250c56e8a8115c60ef423d878724ae24da015c009001a002c5488025159200a40158ab912960db4571402b801200340058a9115b2009456480291a5600ac52f894715c63c643af9257141900ae0058009001a4a0c5248a9115b200940158029127e34ac95883bd157a349c50290d1253e2aec80583a314250096006800b0012006c695800d001600240128a810c3a2aac1dc929f24dd1e1e695878708f2042c1c0461d801a002400582510c3a297c935800b001a00240128a81005224fc695874b08f6496492b893a8c3b0034004800b1a560094540802b005224fc3489299077a49b448040259a5600a449f90d9159a00340058009004a29e44a78add25621a4494c8abd1b7a2aec524841f0c3a284c336c39d1da11876014893f1a56021e1e0802790122402012cd2b005224fc86c8acd001a002c00480251472009c571894915ba1a4494c928f1b7a2aec47e88f9149213d41c483c1018a3afc509820f1be1009e014893f1f72498404340259a5600a449f8027004a0034005800902061a4c95e813f0786297c4a492c315c500ae014893f1a56003400580090cba00ac554861d14be19b4548925307762ae44a78953129229e456c8ac915c64b148cf466d801a002c004861d14be00ac55480290c82198c7bc8a89233e29e44a78a81245e2b6230ec02b15521974014893f1a560034005800907864bdc4808d8d157900ae006800b001200ac55e86650cf619f433b8a9114964a9c56e402b8cba00a449f800d001600240158add25622b0447c866f244a292a015c009001600346a98a79228600a46958671129e25045488a81259e2b8a014cd2b001a002c00480290cba00ac557861d076e0ed452f8a390cfa19c45448f7b15211876925802b80521974006800b001218741c4866d15ba2b4455492f7157a2adc7178a4b1592472455c839d155600ac406921695a32b44560866d15ba34ac006800b00120e7c332866b15022a245648e9792f246fa568c66d15ba0e2432e800d0016002495892df157a28e455b8e2f07460e7c5258ac915562a044bc8f868cdb0e2432e8d2b004e0094006800b00120e841d283a715022aac55491091d2d1876568800d00160024911866d00521974695800d001600247178ac90c3a) (ReplayFast.packedGroup 6 0x26365af8e951daa2dcc9478b668fdb39d45ab807700ea01e437986e7262a2d2a066cb5f1daa2dcc5b387ed019a3a345b78ed516e63c1483f8e32819b1fb45b38b5f1daa2dcc03b807500f203345a189651c662634892820f1d322cca4c6ced516e603345a18b6712ca2d7c8038e94819b3b545b98b5f16ce2a8c3f68b6f019a3cf473a8b5712a20724444811700ba022403b8075154a01e499588d726724494107821104120e7c20f8cbd24fa1b8c37b86f9131227cc1868a17142a27ec6c1933309964b0c36d898d1d5149f620f8e7516ae2544444836d152e2a6452e8997093e115c49e89370e5a1d544ae8ea30ee532f620f8e7516ae254403b807500f22d4c65e86e7198a4a8454b8a99016e29744cb8639093e197422b927d0ee54ce673a8b5712a207241958329167e2cec207839508b24aa4485532b96be2d9c76a8b730fda2dbc7468f04861b127c25282e706193b8624f84a513120b9c4f9830c96c722244b2899388ea24da066c0cd1c721fb45b78b63108a2a8c5b387af0132024c03c8993168e4cac94a8e330fca3b843da529596ce2d7c76a8b731d1b257474a49938fda2dbc5b188450f5e2a8c4c98b5e8fdb2a8c5b38b5f1daa2dcc3d78e391d1a255c48e88430fda2d1c4c9c7e90f6a13944c98f3d8c0e3a423f6ced516e6255c71c891d10863a345af87ed019a1a845b587e70f6d1fb694a8ed516e6255c71c891d10862d7c04c80931ae615b479e8b6b09ca1fb43da52958f5e38e476a8b731d1a4cac4ab891d1086026404980790fca1edc3da80cd1dc31394770856495472d9c94a8b4b16ce3b545b98b6f1d5e25747828e330fca201c55187b49c673b545b987af0132025c46688891c654cde26d8532a66b39fc59f53339cea2d5c5728089154a0e7c20f91d11f6e3342803c1ff16be01741e490071b714cbe00a932ea663256c6eb532f83d6352a996c6130c2227ba995c60b09fe264a994c4091b91264e31b89930c794c9e48e8b6ea64b11ec72653238c7e18e43058512a643005c071531f9a6e42f4086531d96961bcc484531b91ea0e0298cc5a70b421de277bcef71cea2d5c4a5807700ea015403c8331066a0ca459f912501c6117c8b38eab16953bb6303868b1dd94c5e1cf91109d5b0cc403a86090c1a182c75689ef080e07cc1bf83870786043a98ac60916a54c4e19491dea623183c66d530f908a067c3db840903fe0d82986c1eb04594c2e46b93098c2e18544f75307812e024c14881eb051d4bfe148828f03d608c297ec4d90a594be642b891ca5ef02dc1a180df166d2cae2838b2aa5eb227441d52ef802a0592975c4230dfa2432278c6fb09e21882974c095012601540a18141014603a2831c3c311fd3a961c09063070939d67528e74a5cf07cc20352df9a4a125a964c61511ad4a0e062834899d3185c6744f3189ca1f4a73acb4f1cea2dac7989282a58b372c84e4f4780ba1b6c46b832b1e8d468e0ff82629ceb39d48d18e66a58702c47a3833713dd4af6207890aa573235430980e506cd4ac6210849ca53f163436b527789aa235a890c3650146352a7a6c4dd0a593cb626e85329de30e1c13a83809dc345f42994e6d82c61012412ccbd104a19a43318f4c9b7f21143db4aa389ea2d1a02ec05d1d5d1bae37585ea945b28d42f5498d80ee01d403c87550e962d4c3738b5680bb026404980791dc201745ad87a30f4a28b45a38695100214cc2b387c5131a2d9a516cb6716be3b84516927716ad2a3e3768908945b01745ad87a30ff626344218f2d16de1e9403c85350a5a3b8432e894111a23a945a7868b0d322d2c59786f312122a4c54b89c714ba3b545b9895d1de223ec5a18389039244443b98b370e5a229432d8b3301da44824c6c099012e01dc03c88c9119e257444f405d80ba3c7c770405d96ce1ebc7708099012601645a592a500ba2d1c34a88071b7d01765af8b671dc201745b18ea5169e1a445ab898d15462dbc422929c931b2d7c5b387af00ae016443e834b253d01765b38a8f10122ccc77088f109ea2d7c4c6865d0132025c73688cb1086215c3da8b6f14d24a745168b570d221aac5a7805d165d2a3e5af8e9116be2d9c7708099012e1a445ab8a8f1cda23244218857253a2dba736cb5f16ce222494f4a8f9dc21a445ab8b5f16ce026404b807700f22d8c547929d16de25a41a58e6c931b3b8495886a113194ac63f287af1dc202640498059254a2d7c3f48b470d2a36fa955c8f5051d36fe6df84dd0acd4aa696a849ea54f1d9c32a52a589ae145a797cf2f16dd3b865af8ee116ce257494fc8e116e53b8e0b186de9dc33b847718b5711f238e4468805916ce1fec4038b5f16b62d1c94c863716964a7c5b7834b1d214a7e782929d8de619cc7304f058132025c42188451e094a6626b85129cff025c04a8e7e92832d9c4a08b6f252b39945b58ed516e64a3e1a58ea8a50b135c66752838d223b8a4a0cb5f12823a528d1cb4f0e96468a4a0cb5f12822dcc49f8ef1168625445ab8ee324ef1a447484ef196be3c34778526f898e11d42294941927e25044a18b6b16ae3b8c3488ec8a4db02bc05688d6a4d7050c0a080a30229499e06f8638a3e715ac8f9856ca4cb103c5ea525f863e231a72cc7f7041e396482b525d9012496e1e088faa4b310dc19583fea31732ec8c5525791c2302292ac3832226))) (q (q (ReplayFast.packedGroup 6 0x39d45ab8055016e0d64054862301ca19cc8bc8b46997b2d2c73a8b5706c20d9c1e780b7165e19dc3114b3f9cea2d5c5a1895112824c721c8ce7516ae2d0c4a88253025e25045a586f3120a24247578a9314820e245a180cd16b639d45ab807700ae01547198b3307520e4c86e8b3b0cbe188c05b836506c6088422888e316e61214124837e84a7094c757807900ee01d4892894107222cbc1cf838f16862cdc59d4391871232f4974425380f201dc03a912512822d2c73a8b570de639945b58391167e094c85a8b2f197a4ba41e18f52997b1a64754425380f201dc03a912512822d2c73a8b570de624145238a411ac22a4c1298d3916862dcc7488961166639fc65e840907aa45cc5974d399286242259bc0cd16b6267e8e78b66872339945b5807900ee01d48928941169639d45ab86f3082a24445498a4113f610541a180c51cea2d5c1c8865f133e43721c8c415068602fc69081ff218e39d45ab86f3019a2d6c02e8ae501122a9431084e50fae20044018b47166613c42739104825f04bc5b58d3900f201dc03a812f16d63ad48928b37165e25045a58e7516ae19d44a686f3120a03345ad805d00ae01541f084151546114c5498a4113f636ac1c8834111de07fc3f290f10c410e4603c807700ea449404b8095012601541c4839107422cec5a18335097e03a41bc8138966f39f475a8b369cfb25045a58e7516ae25341d380c50bca34e673e8b3e8bcb1054950412f92822d2c73a8b570de601dc03a8079025e005400b80a7067202b41978335167e449459d841512222a4c4fd85e5165e27be062838f068517960668b5b00ba02540498057027204ec1eb88f70d5a08ac65c412f819a2d6c75e812f16ce0ca46978b4326722cbc6fc83cf11fe257434c8f7e825f3a3c73a8b5712822d2c37980cd16b6017403b807500f24494765812f165e19dc06285e50fae139485d8e8f166604bc5978941169601e403b8075224a45cc20a8b3f06623d4a2f2c0cd1da504be03c807700ea44944a08b4b1cea2d5c37989050bca2d0c1298a93148227ec09745e580aa03a404b80950126015c1ea813916be0de41988453097d094e4a8836c825f250402a80e91d1e3b2c03c807700ea44945998b4b1cea2d5c3798059120a1cac0668b5b00ba02540498d3916760e345af83d51686254420f836d083610741a08343040202fc097813b0d3223dc5a791930fad04be54b8a5d167603345ad8e7516ae2b9404c8093011201d455280ed025e0454129846108c6116459f833713de132c4c38cd7197e3a242f28f110ede19cc5a385010a4e1592788c8d51cea2d5c03b807500f21cb4398865316a6136436b4b5f80aa03a404a809300ea2d7a69cc11700f201dc03a91251cea2d5c3798905019a2d6c5728097012a024c044805700aa2a941b58d3907860cc486e84cb027245e459f84530cbe188c1bc8b47082a43f406384bf09e244141ce8b429d1f25045a58e7516ae1bcc02a80cd16b6025c04a809300ee01d403c88031c6644940748f1f16860f4c7f58291051e24fc0ff8909152627ec79e8b2f1e223a3a79ec0c51dae0d1c1c7841516760cc459f4f1f80f201dc03a8e33224a03345ad880312822d2c73a8b5712a2107c6628a9313f63c7c1c483d722222cba78fc097012a024c148828f03fe0d1c1a080c507162cbc59d8f1186f604e2748ce3312c20f4c65e4e8f80aa38cc0748095012601d41eb8b5fa5d23cf409c49419cca2dac71c8b5f12823aac74849419cca2dac4a08f111c6638e45af805d00aa038c3068e8f1d213c460668b5b1e1f200c4c64e33819a2d6c4018097012638ca781c0df1dab0f2c1b24ead883e3c0a747ceab014e235a719c2271d1d2a8e20a890a931b1a944c2c3d711fd25067578f1f019a2d6c4a08f5516cd25060668b5b1d7a2ccc4a08b67019a2d6c04c809700ee01e46b98985168625dc46788cd10aa227a4c2cb73131a2cdc1db8984931b2cbc73a8b570392126c4a18389019a2d6c69a8b470d022ccc01f8e39067a341420f83d915262a644e389970246449c24f80b7167e115c31c8eab1d59250671c80cd16b601dc03a80791e1e1a948928b670ff635cc5b989031686341420f839d152627ec47f83c325ee2502481c97712050d164b09076819b3b545b98eaf1e222a8c75780cd165e39d45ab807700ea01e44c68b6f200e44945b38e331012201c5af8b33168e3fa45348d57068a197435292f116950d167578b6716be26347198807168e2dbc5518e7516ae0d1494e8b4a868b2a8c03c807700ea401c892898d16ce38cc757880916662d7c7f48a6b1ac2083c4038e390f5e016499188fd016e0e241a25007931a2dbc5518eaf019a2cbc73a8b571e1e37bc5a5865d0d5a1bcc5a38e6116bd2a8e71c8843252a2a8c9934f3d8d320452785c1ed04593c1621b89229283025404980750c72250409d4e998d4618e274ac2b11075209673a8b570cba19d4334882516962d3c06f919a9a7b183c69e4e8d883e479c549890a997b025c04a805700aa49bc26449418c1a181c08a47ed84860dfa066c941252a26345b78aa31cea2d5c5af80cd19ce236c5b58a951daa2dcc03b807500f232f420489090dce1fb45a98e8d224a107c20a933516853a3602e88d71c724ce47a38f0b168532f694a898d16de2a8c88a80cc95473b545b98f0516cd) (ReplayFast.packedGroup 6 0x1012939c5290ca549be246848b224949360ec879ea4831d3c906c88f1269478e40588cea3ab0c742644107820e01ea8cec1b50169466e6e58908850701541418046a32b173489651938c021e5a8a6d12917a544d634a89b4a263238c5e0512f8d22194a894c8e11791449e16d83fea22b3a244ed829ca2230ef41bf50f191ce2f22876c6611cc143762d68590a1a3197c397876ea1770e2c1ce8b98a16706d424750ab8dc21b5c0c38164a1070184395507f81560592748c05512723a4449a506197762edc5bb8bb920a30e5422c8b5ea0671fa4618500780aa003c7bd4df198822f246f88c709fef4c5c5c74fe38fd62eba7a9cfb3187a1bb462f4f4798ea311494e8c309e7b0aac1ff4f379e6e1b8436b81870b661caa79bc5cd0b52180a798c44f0dc21b5c0c385b70e553cbe33b92409e5709141bf4f1f818a0e7c8304f1183be07840c48045027d3c360c784549def0f0420381f304913b4e0db8e729d97122c75a4ec98eba3af644989349d6b225449b4eaf8602226a754c0550022004c0078a789d3f15a42b585b10a2d3a460da8d089d1f20245f44e7f91d22fa273ac045052139ce17f80589ccf042c32a4e6597ae4c5c5bc405980aa0162724c0951c7322446454df197164c5c60b476d87461db25b9c61b16e534d630392b894ff1a0c53f48499092483244cc3351fc5225e02a818300cd1c9644b808511311c8639080630e491db63fb876c81ef008407b4b738cee44c2018c03121552dbe4a5919496d7252c8934b6792a244ba5afc95122512cae26b8b2a96b7234c7fb4b578c1641425a7cacf216529fe1d68a7e96970e7495d47378cce1cda20dc39d08352d1e3038e9e96870e8c89a4b3b9296453228fc6670a3d2cde2ef9032966723446f841a38122068a597c9451e652b363d5924c956f0ee49394a678d0e467227cc4cd09f1067619891e2814306740504a078f4a420a4dbc2f721d926d62ea92fc8f8b1f14942499f83f22b32412c1ed156d033605591d4813315a42e7856c812f223c645409580aa00440078013143d022602a8011001e004c54040798156281a03bc957193101d602a8a6680b30044724405580b22d1c0668b5b1e6e01545b780cd16b639cc02a8b6f0132025c5b38095119e255c73340579366291a02acf5300aa210c4da8b4b00ae2cbc7578059168e03345ad805d878645e202bc05700f201dc03a8089224a39d498b8b5680af2d0c4db8b6b00f201dc03a8089224a015c02e8b2f071e2cec7868b73019a2d6c02c8b4707123f9c764405d80ae0e240668b5b00b22d1c4db917916d5015e03c807700ea022489280cd16b601645a389b716d634d45a58801168639d45ab805d00ae0f545978677018a20945b780550de6210c3ea87d303fe139485d8ed6812710c44904057812603345ad8059168e26dc5b588011686267c02b92ed16dd015e03c807700ea022489280cd16b601645a38fe7169e34d45a5880100ba015c02a8b331086291c3ea8d6103fe08ac76b801516be2cba4cfcb43136e2cdc5b54093819a2d6c4db8b6b1686267c4db8b6b16860f4c0494d398de6353a049c0cd16b601645a38805012e024c03b828f260e093a4dbcb430132025c4db882516de01544218d38936b01645a380cd16b601746e74825936e2d0c5b38099012e02544b888ce811303345ad8059168e20945a1808907923f9c4da8b4e81132dac4128089168538ce20480b706c52cce02a884300b22d1c0668b5b00ba1f4c719850d169520967a98059168e03345ad8b330cba20945b583b715f5209673a8b570d0620945974b339d5e0ca40668b5b00b22d1c73a8b571c7234d440083b7169623ec7f39179127e2d3c59781c91bee2ccc52d8a411e5e38ce0668b5b1cea2d5c02e80550de6210c7988d5c9bef00541108d4a966739d45ab805d00ee01d403c8b330ee61b949858b52997b271c4f281211bee098a4c8c38b068101667328b6b16ce0254719895d16e6017471c8991168632f429a805911c623945a78b3b21ba39f477b88d69cfb135430385109b2b1ffc8f44b3f866e235a4c8cb3f1d5e26446ca8eae9c6703345ad8099012e3caa6cac0cd16b6026404b8f2b16cd358e30388d69a732d9c46789651ccd099e01f83a904cd32f64db80cd16b601743e98b3f812a2d9a599ce7516ae01dc03a80790e5a1cbc5a993091e8d2b9626f858e954b0cc4242837e936f2d9c0668b5b0ff63aba4a0c32902060ed41c14391802a038a04ac0cd16b6210c433809484a700fc6ca8ed6825f0ca46a59121002a495204acb6f00ab015412980cd16b602545b58b6701931fec697409580aa094c044c097012a237c46c8b3b16e60ec423d8d6316cd01567578b3f1532265c54b8a5d151a27545498a41072239d45ab8b4312a2094c19e812f12822d2c3798905019a2d6c02e807700ea015c02a8079011208845728b3b076e2a945a7865f0c4602dc1b1845107c2235c9848b530e5e43443b986bf0392070c04f80c9136e053a552c05d15492b960668b5b04a6250473a8b5716961bcc0978b4312a20e4459f8a9314822a5c52e8a99132e0224110805d11d62d3c552d32d11ad02267198b3316862d2c73a8b5700ba2b940448aa5197a102446b8d3906ca0f3c597867703922bcc31186210ef21dcc24f83090616030c2ce8989034534e65a580cd16b6)) (q (ReplayFast.packedGroup 6 0x3929f8c891111e3dea2e1c5430b86151a9f7c8db19154fb6803848b1ce624f29f5c28f051a0b5419253e9912624f29f3c32907663caa9f2c0670a1e18da9f1c063031218043cc53e19ea624329efcd4b01ca018411653dd9b063e929ecc9b315313c6e46d88dd18a536a616a83228f2b08841b246d9a09a184432d426d84da4f6c1da832911b6237462990a11282040c22b848b08f6123404a875d215e310436c86110072090c0f58bab06ca0d8405b80db08121e5402581331bfd1e5646d8c1707562374629860f18c61d743ca86930cb205042ee8529037a24d4616893f0cf21fe424f8da911dd1e5646d8c17075623746298c7103be254c33a86e50282188c34b8d47185a29f478d46d991b6237462993db076a0ca4850848d091602543ae90af188211ec60b8103128209b49ec90ad0cb6197434b86930a5626d46168c710072254c12181eb1756012c1d587f911de29f46a38795016e036c31181650dc61b9436c8c628f2b0da409c818b03bd09b69ed83b50652236c46e801501f603446b683830702123403a8c5324aa184c3ae80b50cb617743ca826d06c91e5609f81390302077c3ca8934a7b7236c46c8c90a7b3236c46c88dd19220ed419484852142314a9ebc48512794f56197832d14a52ae62dd896d15721314260818d07aa019c169840307fe3e440d383390e0a059a55cc5bb05b2019c0c38ab908020bbc19b832310ae0ad29e9c3d30982130c18c818d00cd4f4641e883903f60aca9e7c3bb1b394f3623f8936a7973e2c49b888f200d4f1e48d93c6a793036c1b153c786c6036c6a953c58dda1b0a9e1c0850106019c0b3858b27820c9c43a82e0a783230445a82e0a77f10fc21e8066a7774eec36d53bd8c1239549ddc6d702b6161403353b991a2210457b89b68cd319d4334938118814ede6fc8def0d5a204a9dac9771a4d4ece1e183c1008d4ec63458f289f7b10e47de53af92b23ee29d6c80d0d424eae1e088fe8737236c46f8be4872f0e6c5be839716f10e6e1d6839b17ad47963d091e50f2d4ea6861824300714e9e6b8886d27414e9635088071ae537164a88dc4a74710242058dc917fd4e8648f891d0e3a3e1a9cfc2d1056d4e7610d87d6a737360c69d539984320d829cbc921123a21b64368f86855b0ab40085395926a24dc0dc874f08fa00429c9c2d3123d4e463b1893ca71f235410e844706cd4e2662988e118b940e612188168c5b18b42238449207118b646a8367271218b46c78922a71b22fc3cd538b880a06c40b3538991aa03841b35387885e10b40335385887610e403353838aea268281cc8d100ce363c81c5217887236c24b7c96f242d342e0cf88451a154e0630388db18a54dfe237837ea6fb2ffc9bdc8e717ed4de64718c548feb059c03381b108721fbe15283fe8fcf1f9c5d487ef18f91f9e3f387f51755072e63b86e518d1015602a81caa4470154911523780aa48da91ec0552479492e02a924aa42f015490b520b80aa482a922c0552489002602a80089f7f01547df4f8780aa3e1a7bdc0551ef5363e02a8d8e9ef301547bc4f5b80aa3d6a6fdc0551bf5366e02a8d9a9cbf015472f4ebf80aa3afa740c0551d01394e02a8e529c4f01547134e4380aa390a717c0551c5d376602a8dd880230154008400f80aa003a009c0550025413602a904c9b6b01546da4db180aa36c243bc05510ed38de02a8e369b1b01546c64d8780aa361a7b0c0551ec135c602a8d709ab701546ad4d5380aa354a695c0551a55344e02a8d1295ab015456a4e4580aa3912670c05519c1337e02a8cde99bb015466e4cd980aa3362023c055008d012602a80489a130154684406780aa019a573c05515cd2b8e02a8ae295bb015456e4429859210a2554c40507fe06c45544ecd877e3b329bbc85710794dd602a870d0e12019a9b9c6070d1a18ea9b8c8d50c1618341b28219006d4dbe06f818b031a481c46a8638828f268c0a389aea6db0b6c118536b830a059a9b4c3bf21414d9e1cf91d0a6cb258c7dc536380aa3e1c48f936185ba0d9a88dc0550026446a7bbc0550eb21d6c7bb535d80aa4d743af875d001d4d7e4228e60a6bb01543af875d0022413452f535b926e39cc1c3535980aa089c8f487d70b7248f29abcc9d08ca306a816c65120594d563cd879f0b6618022a8c74b1f7224d4180848f216606ac32c85510f3d4d4e02a874b1f7224d42448d0926a3194c32c861302194d3e4ba8d26886b015421a534d85b64d2e0c98450a6930b7c16e8368a68f2d9c96a92bca68b1bcc74e534380aa2b8c41d53418ca6196c34b810ca23b0154009911ca67f176499ec60f0dc234f436b933b830e41fa99ccc99129a31d299ac94f18354cce99686550c0e184c072532d81460432995c48707fe0bec49e4fc183723f026e3cdc7223d148629085e70a8935963488d64a64f0154389871700cd4c7619a80151a4a0edc0518b12a62b1c2436f530b907e20e417d82b2a6130154008800f0026282a983c839260e20f2715c055111238ac41e8937260f1eac97ec2f905654bde02a870f0e223e1c7ad520180aa480448e52f183220d8a976ca75193d4ba65f8894918094b0e02a850d220e1f4c3eb8fef0b760b74033402787a625dc01352bb8baa13642c752b982120e1a94ac017021d41fe0d7907ea51f06240ed5285837206c436d527d82b6) (ReplayFast.packedGroup 6 0x431c16183e5219212741728b4e9ad7184c00b874b087e195429689b50d2617745c5927b27ae323c5ff928718c61b5c3c6893484eb236c8478c2d0cf22374629861b27b623b46b58081091a1d7c87d8a1f280e184426e89b509a219549f9928907024da413583b904ea2e2c35a8c17018a4ebc647894f083e4a841a1884313f21f6c53e8c7d0fe623ba944c8dd11b6314c9ed875f091a19e4198893917fe24fc9448c7127c219e446d86f322ea3c240ff8a93148236ac31088ef09ea1f943eb8c7ca5134ebc349878d191e4a245c553f38ebe195404090fb280e26d4246861b150e0e1419883bf12722ffc5c586b512b21e346479289a5124a1c63150fb8666090c5434d6b91b6423c616867911ba314c9ed90fb0e964fcc50f8333048635ac1c38383182e115c24283bf17fe2e2c205940d018a0d0c32d89f713fe23444cc8d5707ca189414984f503fa4fee10d8c7ca7e7237446d8c5327b64e3c24593faa1f7237446d8c530c364f6c4768c7121f6287c308938f0916091455b8385182e0efc4a98b8b0d6a195439687551e5e1b94631538f802614ac36c50fb8666090c6b583870706305c22b8485077e254c5ff91671715423e46e88db18a64f6c87d938f143e0ccc1218d6b150e0e1c1c18c17090a122c1df8bff00222e2c205875d0a5219f406283430cb234f44ff868f18c6355c8478c70a71f237446d8c5327b6184c8d9938f0ebe19543478c71091a237446d8c5327b61d7c19a936911322e2c1dc8c17262e4f866638c8ea71f003c2948e78a3670cd42458245257143ee46e88db18a64f6c30885270cae196c36c8d3d0d2e1a3c3968ab718c62e2c6388c170dca254c79750df891a04141c3501b818a2fc48ee8c1e9f5b004c00d4e79887e1d740074ce58cfa19e45bf4a87891a3392362c4e70d892a0e6c28fac94eb11bc200486d9086219c80d4819843632e23c0c2f31195096e46d88d904b6324237fd23f0c4505ee610865d176a321c3f2872d16e22b845ca88ed186e206401f886d1e7229f45418a85150e36cc1658daf14ba265c3c08c7b0ece1ad40e48b5f14fe1adc30d81230b3e05ec37f47818d0e1e0c3c08c4b1196210c73c486d984224fc53a895318f61dec48e886d23653eb60dc85df06023c6e007801314a536162ef81b90602004224fc1c521f510fe08486130cb50af623c807506520ec423b90070705096e46d82bd1e36042c6b68c1711b6096c645426d927e24e212dc2bd1e361d7c24688db25f64ff415e848d1e360ca408583810766236c5d582bd091a3c6c085875f11b64d9412d865d0caa19a4638425b91b609b412d8c7084db0af42468f1b0ebe4bec194810b07020ecc1c483870102236c9eb8939114622a41248c8f03ee07d40f581f308121f542038d630fce05846c293e084b709b446d8b8b11b60af4040848d1e360ca4085838707020ecc21f825b18c510fe307824903ee3cfa12dc2bd091a3c6c3af92fb0652042c1c0838911b6323c46d88df11ba096a1d6c58d26150af646d88dd057a314a0bbc40f14fa2a1c6c189d7132e365c95e82c107ca127424f81770b4e0b940df89a0857b3eb486f848b090a10fc6b6826d1ace1d2c22b88db17162b3c58c8b5d182e2ffc04a8c41281a34f432c865b280e318c347861303ca30b415e8c8f12b249ec2e993f3271e36343ce89210316076a15ec67d075a253c20786ed25822a4c5468a99148226644cb84f1213a18841f2849d018602f427382bd19a1503646d874b1a1224d4a05c96319153eb686f848b090a115c21f8d6d04da236c46e8b8b18a6305c6388bff012a0eb44a9875d2816323c5af939b142a318c6c1860f1a7a365c2ea8faca8171d74a04ccf91915501e36c865b0c26287aa02c013001e0044548540392a60222a00c00f2663004400d50df887e35b413688db11ba437c9988c53182e4ebc9fec94f191d437e86f88db11ba314c9fdd3651915437e194843f07020ecc1c483871ada09b446d88dd21be1cb45c58c53182e2eac638875d0eaa01647398c6305ee072434188db11be237449b93fd191e096c9fd83fea7fb255c64550df865210fc1c38d6d11b623b466390de84b71b9c34181c916ba2c645ff840f273634ec22e845b15262a5c54c89c71b5629744cb88ef0ee61294398825b135e048409189bf27eb027407c50df927224f44c0888f1ce5331e97d8c8a887f09b446d8f1b02122e2c9fa8c710d06437c998843f198e305c0e493fd27ae4ffe9f88c8aa7fb1cb4324864d0eaa318c9fd8da3028a059c0c1818727fa1b9431c8c40a7fb1dcc8b286bea7f7102421b93f7191d331e08483290762331c215837f1f220ffc0fa84bf05ee0b3401b8f7b056a41349f4533198e225344a98c8f182e0ec499853ef991625949f8893a887f437c9fa8f1b021209b419488db27f6305c1d8837f27de25949f8893b0eba401c17884c1098e10fc0ee533188824cc44ad8aab09854fee46d90df04da2e2c9fa8c711e36042464593f98392236c34193f11f2a318c5ff893d126e1cb44ab8c8f081e4fde69d86e72231437e46d93f518e209b45c58f1b0212115c242848b08f62ffc7bd8c170eba0eb44a98c8b19f2323c2078b5f273628546318d8313ae183c6cb83e70dc6437a9cdc40f16be4e6c50a53f59e3604243a593ef12c64fc449a53f3a51e1e7c3ce86870322))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf404b872d0e961d7c3ae875518e2025424582452366287c1999369264a0dfc1c38b8b182e0e2407686490d06072446b8cfb03f640fc5ff840b02ee1b8c31c80b70686370c08e417791b6254c46e8c5311da29fc9fc8caa812f237446d827518824e0462993db02ee025c61686890dd219540858095127a236c71c4097807a237446d8c5327b614d404b80830102042c87d852d280d025e46e88db18a609d462090af0a6a01240bb803d27024f6c47680970a5a025421f8245143e0ccc99281e725f6235c67d893d03e2203c17a828a83cf236c46e8c5304ea31049c0843f02ee4f6c47693e0812f05dc46d88dd18a609d4620938127b6025c34386530bba502c49d409782ee4f6c13688db18e24f6c0f38bff012e4f5a0f3c8db27b605dc12d8bc911ba314c13a8c41215e2e2c1288c8b0b7e1a141d388db16ba2b3c46e8c53111e33e47ca893b191e318c4b284150dce34ec60b917515262a5c54c8ee103924e6c4fd8a5d132e1cd422d84130ef20b142f48b4e82ef096c46d8bc911ba314c13a8c41215e2e2c1d3938104a24f6c22b8485091611ec2468bff012a305c20586e9185a1a140bb868718e2254c0e4914b142e285450c89fb1b56360c4eb8a5d0682104c47783e503ce0dc20bbc8db11ba314c13a8c41215e2e2c9c093db091a122c04a86e9185a1a1402485bf08f6305c2428bff08ae096c5e483a7007a2d7458c8acf04a2194c32a8d0901da04241ba837d143e07944ef8c710f62323c4a7817711de1f943f993fb0519277e342840b074e254c0e4914b142e285450c89c713f636ac6c189d714ba3a6c1a088ef07ca0dc615f83708dd31a24939437192a6236c5ae8acf0fe6322c10a8cf913be323c4d39319198900f646d827518822374629825b17924f6c1b8803d08ae1214245847b17fe413436c8c17081642bc794837506fa0e845c5865d0d0e1a24638804912a6452c50b89fb1b560d0447781ff0fca0a3201ed3db11ba236c62982751882431c01e8c1707724b3c4fa8c8f12b63c64374875f209a111418981dd098d27d646d93db11ba314c01e8c17259e31c41dc825b179209d462090c717160e9c00b93811c9227d43aa904d18c6091455b83130dce2a943248bff265645d427f81ff14c3012414349f591b64f6c46e8c5304ea31041b880172702196c49e810b27fd1ba6967895b1e322484261875f155500f646d93db11ba314c13a8c41218e4f8c9d78c71198e236c13a8c4106e2005c46e938118a6096c5e493db0ebe1d548268245007a4e8c89c816d02ce336c38f84d70c7900f646d8b8b0392254c34183a711ba314c3748a5b14c2271c4fd8dab132e0d0447784a503fe1f94182828b007a012409080ed1a511ba646d88dd18a61d54631904d0e5a07244a98683074e4e04128859f0ee61ddc37186e90bc627d48e889f906860d0405b821127de18f28e8ca7d11de1f9464589571b4927d61d388db16ba2b3c74489a713ea47444fc8a15061947461d384cb11ba4e0446d8b19159e0d0c8e88341016e335c31e820927df141c63e4ee18392254c34183a715262a5c54c89fb14ba265c1a183410b3e0b140608ee0a7c7126c46d93db11ba314c13a8c41218e2e2c1b880172702096c5e488ed191e392420f93e10e5a1d2c3aa8c7118c61a0c0e493f6a7c3196c49e89391e52042c34393f113014a2612283869c9324fc4a68fb918e10dc646d93db11ba314c13a8c410a56191c26e938106e2235a323c48b091a004a1b8c8db11ba314c268852b002e09d4620938104b64f6c863932b0c96191c49e83710c7a44e40718189037639221b8c01709a2431c9958647127224f45e48b8b074e149c024833117fe1b8c1b8928919154cae31d8fef01c54a2649f88a91162255c944828a86e3431c5c583a706622ffc1228371209a24f449c893f191622a4458895705224a2664781ff22e9431e08190af077e423e8268e79848a0e126b5c63d025218da654c7830efa18da3d8c74f24f514f6993863927c6038a13ac25b11b62f2413a83a707420e249ed825b11b623746298c17171611ec08193cf11324da455b83331c3a1b648268e4505cb25946454275a7b6236c46e8c5304ea03b4081810b02122e2c33e8ca905ca323c29e8c71262e305c23d93ee8a7b236c9ed88dd18a609d40818b8b0cfa03b40858ca905ca323c0628109259e305c4a7841f06864a844ff89f91086355c6d78a7d0c46189484e811f11de1b8c27287b118c61f9429e8c7d0c1e1b5c61687db0d1e086c32984d9006d32a6062874b0eba1d54638809518c6091437286231a9e291c0ff89b31e3e047c60b803d077219e6189828685cb236c46e8c5302062e2c062867d021603b49ed8f19182e0b945ff840b068627fc6ab8daf0c463c7c08e86e318e206f49d7927b12b2122c3ce85d3200d0b9646d93db1e32305c062867d11ba314c1988485275e4bec638826d1e3e27146d78d4713f22a1485a862506863b5c47786e30dca139420481ff0fca32a4631932b033a1f6c8998f9303f63eea13ac8dd11b6314c9ed908f04ea005c8d9849d0a5a0b943ae9409191d127621f875f1cf10b9646d93db11ba314c8478c2d0cf209d46b58c710de625343098335002e186c476852d0b7e1d742ee865527ae1ad45ff9369082a3c2422b847b15262a3454c8c17148227ec4cc899709e2) (ReplayFast.packedGroup 6 0x4da662c873918ed4c9698b8b88a6331bcc63a52db8ea64a7a963c6f318dd4a7e64e91a791c6315a853c337010a00642428759218e429c3d388010f9e200c46b824d0c1207f428883fb0b561b72853c759234e431c23a8337002a429c87b860907f60fbc0ad86d711ae15fc2ec81f1253224d440693c2a14f00643ac91a7218e121419b808509ca1f9428b844f0a2a01942d886d70dba43ec2ae880d11a2183c1fd892f214e09340fe81ff04664a169db8c9b250a4a4e949929f170219ac61e529f8cbe19945c35293989e30e433b8b82a50b3204622929318e949f681a91d197ba46ce4738be4a34f469c2bf93851245469e36e83ef1245463e5f688eb18b5236e64f88db191d45ce00c85110b5616c429785e0a2a74ce464d513d998a2424606910f8de6304a882c03d17d623ac62c50fb8dae182428b85150b6215342f050c7807a3262853c3011b0a1e643cb81ab125e0044392858b159941e62ab85b10a2140fe21a927c9e7306d40d784069e37323c3768c629dc3018c03284529d37050c7f2804a9c93083c1ce82629c731ff46e74e118c2a4a7a6d5c227078a0da256ac973234e2b52663c8d10cae19542ed8f4c838307043b981a102412a9e3a68749150b004478d4a7d88ee131a508c44710de247a4fac32b258d277e30490f71eca1b7a483c70b0c123afc48e885d1b1e06140c790f70dbe3d9431e48ef9196231417782cd0ffe0c823dec7bd183a251465048cd80ce4efc9e447f98bfa38423f9c8d7065a0cbc01d47e791a60d92334c68d24cd15de34683a701be18e42db8db11f0e15ce11183688083071c0e4804088d701cc508846a8ae3284423643a781be4dca1cdc14920f105a60c28168807b00f41cd428b8ebe1d7402c426d83660cc42038fc105a20ad212dcc750dce319a0ccc6ed1e6505de007801a807b4f6c46d817704da323c01e893f129e385460b403d91b6322c1368c8f033205dc46e8c53007a4f6c12d88ed05164d9449e893918e2224444789650de60254620810b215e0f7c752428b82ee066437188db27b62374629826d191e322c2b88c630c1e1b6c0a2825b17920a2c64483a7120e1b5c01e8bab074a115c242848b08f612345ff8c17012a0f9c2ea8a0913ae194c4fd8dab142a19741a090a711dd15c637386ed18e231044b193651ace24d4246810927e10e9e30786d70db615bc0a283a7127a24e44408965103e305c5398a9519890e9e22b848517fe105455182e5939a0f9a145c6e3111224f449a848b091a258c04a8c710dce318c3078cc884eb0ccc03d426d82ee236c13693da833305dc9ed88db0332323c136cc8b25f6122c1d3419991b64f6c0bb82e511b64f6c0bb827518e209b446e8c5305160664631860f04b62f2401e8bab074a107c7998a93153227ec6d58997068223bc3fc8259185a2bcc8c78b8a84eb4f6c46d819918c605dc12d8bc9007a2eac1d288dd18a64b6c9678b8b182e09d42b88c8f083e3ccc54989fb068645cc05b910f188115c630793af0e0a49ec942848b0dae176404a427584ea4ff20ccc17711b6237462993db033231c42b88275191e253c2b9457191b60664638817711ba314c9ed8571191e09d69d7848b04e915c646d819918e22374629825b17924f6c2b88a7d1b063ccc2b9d2cf182d15c646d819918e2322c0bb825b11b62f2401e8bab074a237462993db12c64b3c60b841f1e662a4c4fd8b0b18fa0dc45c5917318824e046b3868702124cac2868c2d0ff23ce21b8c1030d2619647dc8935091a34220ccc8db27b605dc13681990e6a1cc42b8837105cb305c1728e1486e3236c9ed817704da2374629828b04b62f2401e8bab074a2d7458c8acf083e3ccc5498a99148227ec6d5899708360d04477820104b2129457981c7171642bc1b88c4105c6454a2b8c8db27b605dc64785710916331a2b8c8db02ee4f6c6478275874e322a136c94d12a6323c78c8c168333236c46e8c5302ee0a2c12d8bc927b609b40cc8b8b19160e9c647827514b21dcc0e48c17099711ec1ddc96512710e9e97d8cf9091a02520ccc26d11b6237462981770516096c5e4803d17560e945ae8b19159e4f6c8578c4106e223bc53e8a851a8e27e44ec827514ba188c87e86210d7e1af464787730ede05c42ce81450332133478c8c172746106c8828e89139e053a1b8c10317561f943fc87e7191630b434b8659215a149c29488d111aa184c50f8095150e12340f5893d1272228c3ea428b8cba1a0c334913c84db05dc46d93db091638e449e417784b6236c5e4803d17560e9446e8c5327b61cb43a5875f0eba1d54638809518c60b8c245826d191e25343738275142a296453e828b1716040c1b88c17083e3ccc5498a8d13f6275420d834306821afc35e809f02e208040a283a717fe0cc40bb8406874f2d7458c8acf21920e9c2bb857122090e9e5ae8b19159e26bc5a78573000d0dc608186e705c62d7458c8acf17924f3c1dd8bff2142226489d84151e1245d470e8a93151a080426589fb13aa0d0c35f86bd228a027c0a59105000e15c44d7428b8d061dcc3b788ef0392178c3f28c17191622444b28317119909d66c189d9121a3c2435f840917fe05146e4426da7b6236c46e8c530eba1d7c04a848b012e322a0f3cce70f7105de17b8386812f2244553403da7b6096c46d88dd04ea2f246298c412702)) (q (ReplayFast.packedGroup 6 0x254463a5457a02e324c6018c81183651bc6df543f9dd601f2a08c3cb06c5503e2ac85b10bfd4b6e25789df036250bc30486d70b56134ca1f4cad9c0638b2257ccad095e33eca2b940f289a515ca08844f2872520c96d8012a90b19cc62754838f5a336ca40c6170035505601b9254a823113ca08540f99f612bc656940f28ae113ca1c88070a2a1854a0a8012a81f515c2279439281d51fe0098176a82333a436b86150035503ea07941128fb003ca31c03d2235503e227940f0dad515e227943922e61214a3d919f200e34f4658c8eb280932b6a3084ae949f293c5f5838b1839293e6568cb089631d047bf44af889e50e467d84b1149e515c24c8495095e382c72e86d70ea650244b6891c9c1f0ca47075457889e50e4a3d8e0b28ae1b72527c44f28721f945278499092a12bc7058e5d282912bea31844f0dbe1b7446a86150c1e185c28a80371c5a00e42ae84af0705293e227947b09ca382c527547b8eb21b5c72ec6150c2e01fa527d2ed0dbe1b74009800f1d52183c3a28a89152247845278a1d0cbe1bcc72e90189c17004c0078e0b0a2d51e6638946591ce313a258c44f19f651dc36f84b101023bac55e8922a8af24c448e44b1889e33eca3b86df0dae51e4a3d945708ee5132257c4b1095d50be052942ea8af113ca3b86df0dae51ec04094650aba45cca19943d28ae1242a3dc48b0eaa49f2a3cc08128ca0bcc1809463119624c44039432a8ef185430b807ca8eb50ec3a0929e895f12bc3d05473a02e242aa2bc081010a515c32b8768a8e3020404294570c921da2a37c9bb257951b64708c41175631f46168bc918e21db45c5546b990e312c61b8ca31922408494e8c7aa8d3408c6515467980e2f4460f90571765519628a8519002e382aa31c5590b621462a1ac06300ca11428b9c54d09a2145267dd43519f645cca2c801128c3121c240944ca8b7321c5e98bef176a32446109021071a107c56f544da04e40527ffc8f31ffd50d667d917328b2004417c830100ea1824a2687a70f9e1434287883b03fa50d47b283330dae516c3fd868b28b9517e5ff9429226e3792a2ecbe911d6315aa2dc07500220be43d381fd0666513c179830112621d143aa85ff11963ceaa2cc1b903623952a2bc47706ea25fc47e54358c120054a1a89dea8ab1a743b4545391c2323aa28d01f1939513ea03803d11ca2faaa26d44d0f564a12a26c08122e6182400c801513be0594a17944b80c650fea0b8512a2e733ec00c9173287e1e9c3e79443289200440b081b90dba3d942c282b10a2220ec3fe889ca8930cdc17e9445855607f2a21c48709120042a1fd17319f600642278515288606e40088487287e51129f0d3e11935511e80b8c9aa88b06e400884872865510e36e86d702c2183c0088487271150ee9f18c9aa2e7006400a917311a21f0428b844f00c6458436b517399f650ec8b988010ffa431a942c30105f220ea8b9ccfb2876156400c84e50a2e113ca1c806322e601949429441a86650fe40393c2a87b1d049c45285802a059436e801105e60c0485389310e8a1d54465891d250a08cc4069104a50b07fc3f28219250a2042a1dc0190a2a14443d387cf00c616ac8b9d173287306e40d886dca2e70054008807502ca0be436f88d503f9429e246848b002133ee67d90a722e615740418609002a43dca1ac639285f060c0b2517399f645cc8539435285d0ade03082b6a86f17644654caf995e30cc62c866718ed50d63048083010a1264a18c7a7286150ce01e8c8d11c23282a18c33311ad50be0418cfb214e006400a851300c6059487b5173a14e182467d8085010600543ac86d721ee15fc2ea85d902ca060c8b994178aba18e28b9c6090032144c3d3863922e6505ca1788f1126950be46b83331e75505e3d388d7066624d44b2848ea2e734f46b1868d06663942853c01922e61e9c3e790a70afe17542eb91770a2215743fe941b282d50b6a128c44a85704fc0a0818901d150a66388bff182e2f248a58b8aa84f00f4a09d41318b150966018c1b179a31d48b38b8e9e773cec64c5423988a2f347498b8ea837183c32950a7a836429c9e15421a77e507e1d88360a83b15742a68652a14f020c67d941b22e6006400a87fd0a22018c0b290a6a83745cc3e787a719f6020c00c80150eb24bb436b81650c1e018c8bb851128331ff4a0bcc57282700f44738c8ca58f4b1c61f517399f6020c22780150032145c031816525da45cc9e152ed8eb21b728b9c44f21f6429ea0986dc99f70cdc8b9860919f645cc30490a700324bb440385130b5643eca0ac6d728271d4c9c4540d91c231f29e7c7b920322f2c1078baca7134f3c9c452eda2e64bb4853940d28231d4ca0452eda14e45cca0686090dae15fc00c85130dd250223dec7bd25d9503630480190eb243ec2bf85d50a2615743299381890a44128b9d0a7003245cc40387fb0a2945ce853940d22e64e04a0451738ffa1d64447938122e5503600c90a7089e43eca06940f8c1e502287dc759111e43eaa06c6d728171d4c3ac94099e42501e01e8ca0a7330f349cc53ff879a0d829fecc8f27f723a45f653f9993a315c39c8c74a7ef315c9f9c8e719154fbe12681fc9e43238479053e3993a250c63a53e1993a251460d53db8c12235a853d0a727854f3e4738f20a78732749d1c8e119154e063d383371f25) (ReplayFast.packedGroup 6 0x505c2ef94a31505532646c945900525314a3094b302f633ec24289330eaa1d648cf8cbb11d62a42a30d4610051531646c8609005205ec67d8e1119d21b5c01b803b231a157432c8a91298a531e4718a52a98b33ec0bd802919d2384401d80370aba1964a61c48524f92366014817b19f6113ca1c8ee30f062364a0b89330bbe004c28a807f28c65306403889ca82f20e441e88d107f61b7a46cc301197601f23c1c6d70dba23441fd883e80531e0c014850719f651640bd87c1250a236459b800f282e528c5295417805251640bd87830f824a1467d850711b22cdc007893112661d1441d940f05660b34465801a91b318249428e550dae3f5c0b2858b00c24bf441d941714a6236452f94bd8ff62272a0bcfd7255d00a60bd87830f824a1467d941703722cdc009800f005212c2a5bc60f2919505e0bd87830f824a1467d8e1109621ff48c5801b1faf185c7eb800ea31706c403d86170db512c6a2584b10a21382e014944a8f0752dc67d817b1c16516430494b90f06005c00790f70bbe50bca0b918a8f0752dc67d817b1c165164a5e86092982157427f948d00fe1e0c52954c1a31a1b7c0b2806300c252fe94c930aa97b52dc67d817b1c1651643048cc90026003c803803b1a7a52eea02949b91ce02528c5d18b2936144aa5cc6090dae1b6c8c6942f282d52de67d817b1c16182418084af1976462c03e855d0a9a18e40518d29271252d6245927c9c17113ca1c84af1c16397436b8b370bbe4a94a4dc065260d382e2278e0b00261b7c28b88d10963019498544af8602414c983417b82f612bc3e084b10c12517c4ef44b199f605ec25787c109621fec400944b1dc6006c30a86df28bf0fe446b44b199f605ec3e784af28be1f04258949b08de513aa58cce909561b5aa4dc7c10962526ca588496a8bf021417c82f328ee3d9477186df00fa0fbc0ad850528bd52c63e084b1296152ce00785d71dc552c63e09311281152be19892c89dc7185c77144b1890a12c43aa9104896312142589104a95b3aac34580a30cad3b9e9d8938892fb0cbc77344af895e25f4a26516da2da2432a55cbe9295323a464554a78cb6194c34c80cca90f495c5ff497d92fa12bca4d817b19f6521c9c484770ea6529654294a391c20252a43c7c109624e22a2bc54d2835512e2d584d30a21489632a94872835453e83f86dc895f25f40bd8cfb08fa11eca4d87c1229e12ba817d02f17b9453e3078e5d19624892257d49b095e1d64a25497da93605ec3e08cfb28ae124424a808528ee3d944be89230dbe06148a78164a93f0f9c602545f85c2019a4bed49f2936515c24a80851eca33eca3b817b12fa1fec9c482fd0922115c3a0897f28e2439469286df028a517a4bed457293e526c24a82f306020214a048741281e25f446590c6a9430ca48908382a93f526ca2b8495010a3d9467d94770dad515ea4d817b0f8233ec22b94570a0e18244ef8145285e12bc49887590e8a241c46b80b102ca01f45408a79006a00dc5058a770302123c20789511e7e0dbc1f3926f0272275c86c8a151fbd515e0bd87cf0f8233eca2b87590eaa3d94a4f87fb2902235c36f80b1203a018c8bb864728b9520630a9480a93f515ca4ec755284d526e0418f65287152663fe93c2a92f102c1f3549382760dd40a1545fa876514c64e88e128be2f22a48c8e1182d515e67d94572922185430b947700f6123aa48c6db0dae06c47b2948b810a123aa2bc17b0f9e1f0467d848d095e235430a8617007200d401b84ab07061b74a17816500c606140c0851122ee0d9c2ae880502760f7a258c60f095f235c36d86d7016212aa0bdccfb095e1824a2c817b13be058c25586d7096211c423784751efe1d4c54288e5233d12c6257860902f633ec4ef816309561b5c1fc94590962515c24b807d09ae4f6aa2bc6090dae121ca3d944b8eaa4b6e658919e8963120424284b10e861d04542878391c65012258c6090962235c26b8e2d0d16380a258d4090ea6518a255cf6509a601fa0bdc4af28b2182422b84b11246277c48e8409028a50bc0c284ab22f6059483f855d11e2005c058918d0a261b5c6e089310f061254248808506020bf417987690d1a35641c1838902f600f46028c1d18ee2e441f3913716d505ee6048c9702f63282258c4af19f64b6ca2b84b128965142a44c32906c9512ea259459253e11dc30494932919512e23b94590c124e24a44855d0d16203a258d2db095e5164a48948b093212c4a25549598b6239c6475491a8ae4b6c257945929161264042830105e6503c4658977289d522ea2b92db095e516467d8477291652449c4949388ee1d4c345947ca9231824a469388a91f25dc69b548d8ea6004c0078e02a9171824a198807231a1b5aa44c6551e52401ca43c109290714ac01d5457a5b612bca2c860919f61254248944b2906521c3a094090d3a515c31c5487810a25fc3b49487101e204c34583c111f9521e2a684ff1a52042403e5483895e516496d849528960bcc1808085287a503c3b488cb12fa3aaca2bd42f13bd514ea298ca2a89712bc30480851eca1b5aa1fc0ab021d4b6e257860919f6277c0d8942f25b61d6449989310e8a503ca1f8013001e512c0b2543f836250bc3f282f3091611f4465943f002e13fc28184d702ca0614407932311ae23dc19d8c9b06d207fca2b946f9836))) (q (q (ReplayFast.packedGroup 6 0x4dd446b949929de53c423f8fd5283153c622b848f2166113419381ab05c204ec14992ad127e2f346018c9b0d9f538436754ef94fe123ca76c9611b71526619994eea8af1b2449988389c1730147848bce9a270d841b4832f01c9236601482b9094e236408987c11a2618247059104a8330cec7a28d91001d382e942848d11ae531c19a940511ba446a253c615094d344e46c8113005250647204a7f91ae4024197807a91b30ae408987c1250a00a430788d7094e124431793750caa06d40568fd5006d129e00b858d29311246720900b28ad0ae608987cf0f8200a42db88d9057213442808507094e29fc2489388893325b468944918ff6006400b81b90d8e1cb422b87530e82235c009849119ba382c24c86991e7e11dca1694cd993a31d44a58c1a9d3731ec6258bd318423cbc5ca44919006012c3fd86e3193a1caca1d8191031a064c248833b11c23bd423b8bcd18822e2c6388f2f182d124679f83690792124253fc4a728651e0e3838066894f0ae43c188d88573236401486c702261f04a76850d0c6a18bc15c84a7271206e43a988d70a5a195c1bc8e5109220f5485e84b51d35129ea1982b9805253b49ba862f0c6a1c34089850d0e0223640dc86c70f9e1f04371875512621d6446b940f14fe200c47e804b299a11f425384ad00220ae2a66c8d706de06e490994cd091d29fe499893114fe3cec85394ef866a006a53fc1b90e5a1f943ff91b50f02012c909848f0022003c8f0911b0112524c53f8a38a9db236401481130f9e1f042db917709675274a194499892212646898ce109660be41705459865a0cbc70148d98052236400b861528b153ae62594e791c23102a62c19103260d9a46cc8d9298a4f0aa6bc3b32911236601494d70c5e1c34089850d0c121f04a3088d929ce506c93e4daba77e36aaa74c3011269531601481130f82535c30494610c5e1c3428687fb29ce531246cc48b11b1539e304852f136a358c7a286e0a9af044c3e787c100523904805854d29ad5396196801aa8430ca4a1054dd83fa01f2331c67d0cc62e0aa6ccbcd1e12300aa6bc5b722ee5312a5ec95b1a2549364b3924ca66b326499a8c9a99f70ed4a4448d9a97a531c46b41138052236408981b90d9212bc67d8cbb28e3177c0094cfb91b200a408986c9095e06e4a3893751faa33ec2db851329ae4e240dc875902ed535e4039426a8e316dc71d92a500322cdc009411399f6044c9c4521da29248727eac2a700221eac7ea521d836a06c403d83350169044e01488d9243a535c27f93750c6a15642b0855d19f616dc8d59471022611fc23e94d911265002089d3750c125374882880d02260c04497848f216623f40d581b102760f64370900910623fb403d4113a6ea1c2c38687010c121b8c22b90cb126a24fc4798113036a06c403d80b5162e234c41d829319362f3460189cd882a1b3e78489cd07c9044e0ef848f02864a14257807d0226234c36780b4a9c7316c46e8c9ea9c310542078bbaa9bf02d403d54dd891a122ca6c889329b7429c0bb54d99f9a432c0bb54d7889e38ec00b8615293151c646c8cfb1112341ca135059a0b23fec60e53db97fa365c60a521d8b6e535c28c4cfb91b200a42db91ab19f606e43648753095e004c80385171a52144a67dc60f005216dc8d58cfb0aba194a67dc60f0b6e1464317865291b300a446c870126ea487467d81b929b24f6c3b480850ba2177c24a9441253d4f6ea6c8cfb037200a490e88d90e1618bc38086090b6e46ac3a98657200e4f6ca38944ca7b733ec3a981b9005216dc8d588d90c1218bca6c8657200e0c04380940f243a4dd4403944125324f6c1bc8490a9b34874a19478186021e0267dd21d0052236431786090b6e46ac67d54d78c124634289801729315326a648c791296307aa64c9451286304aa20c9772369487601488d90e161c042db86e3288206e449889330eb2503ca6494d70026003c008921d0a25535e179847d119613943f28c9b29ab511ca69d46f1212534654994cf94ca1ed464054cd91ae53347f680ad2995533603e8115065a532e09d83d8a9931d54a64803d1eed53262459104a883236430480292882005ca2cc4d32931510646c860928c200a49ba870b0c5e18d438687010b6e144c2b0854d28365164a5e94c5100e2034a648961126a1764a2054c9891e077c1939493298e235c3d68ec703ee07ec0f8810f05c2349422654c786660cd403f54c5a836509aa5ed4611eca003ca4cc17b0dc1518604181b11eca1b82a2cc02911b21c34304808501023d94a20c6e11dd60592a0bc96d1a6d382e32b88d706f23944248896d2179236601485b70a3238ec22788d9288133ee329938891b3005c0bd86150dc21e0e3aa87590c8e49f2368c909193505ee0c381b102c900a667d817b005223643e092850da2141c30494591c161e0ca59807f28fa1fec44e94c51075382e3048783126620ec1fb88d68f07182472a83f91bd91b4646c86d129321e0c0dc802902f623643e092850da2512ca0b85df297a51f23c1c17b11b200a467d8e1119d2382c3c146d191b21f04014817b28c224cca0b883b0da253161fb8deca8c300a4242817b19f638446748037007634f493e4a83886a0d9a46cd4c911b2516401494c528c252cc304817b19f62a0c2ae84ff2996531c54854cba966380a541d459231a) (ReplayFast.packedGroup 6 0x55d6aba8621188955d652095739526559464d5571aa463102ab7c2b900521fecab6d2752633311498c8c9aaa47548c647413180ca018cab5943512c20f246dc893706ca352c0989281098d55ae1b38361079e0392ab4c8d50dbe44fc7a2527592be49d215cc2b9286519c6296865889232434a708c0917722cbc5f842b98ce2402c248802905721434ab3d563284d559648694e117f62ee45008bf0aac752647ca85dd0a593ceea708f3b17710ae615c9426aac3300c6cb8c1aaabf183c3a086d6aabb0ca4850812eaab70dfc0938386aab32fcc22f8c0a8d3f1a7c933555780b2401c1c255558caa554e2ed852caaa302ac01b50e9a1d23022aa7cc0717f61bcc5fa554d97fe117c60b554b836e552a9b4d3691941552e0d786dcaa8f1d1caa386dcaa9323bc41d5547834e1e72971c58b25c5551618782e0aa870ab4a6e5531806e00e46c4552f86520ecc1b054dd907639cca6e889c8ce319c4a194e1d9ce60e12338c4910f8200a433889231d62517ca978e1d2a820614a9855418db61b7c3ac8f64aa5f5274a2f8cc90ce2248c36d818520fe54bca0e9426aa7f23541c380592a7a00e2a99c93d2a2e1b7240bcc3d178a3a4c5c34671a8be205a331c66318b2311c3328b908cc7198c61c86711701547e1f483e705d20a7a41ac835054e1b740aa8066902f205c3ad86db092206bc041951f0a1a54be2968d3d284d547ea9794269c3b1d6c0408083113624f240bc4910f8200a4a9986090a1e205c3a28e550dae3874a9f8cc92a3e003c0ac951b00cd54fe3a295189e77107c5f84e1d8e8a258ca9a8dab911224ea40bd5412a661824a9f8cc90922143428787c10052235caa189811b561d544969511102e3cec79f8335077238726d5c6091992395449e942f016239cc44a88170022401c6d58d890675550ea4e8938aa8354fc44480291f2a509a7e2c1851f8954fea998029293a1824a8c5533a8be54caa9ec8d5048e0e1aa9dc94d1d5154e6620953791ce30e2a3bc8d5206e51da83ad07516a912c6a2584b12a420042a99d533218d54d67b295170eb224eaa99c4910f821ff4a2585110dbe018ca98cf4511ad54be3aa86d7283a512aa96cc1b08b22fa2a92d52517b554ae3d59529814600daa93c8eb17d5549622c8c0caa471bcc638552190720bec41f551fa6622254a88807c842f085c0fe550b95b204fc1e881dea9731b5c2c5863929724044a85551d9a22203aa8dc895054620ea13ac33504e93dee7bd824506fe0e1c1df943eaa3324f4a8b86d6aa07088c1b04f298e823ca26f0cde113be540c31c55178bb23d92a8ac2d106cd544e5f8846517a954463d582ad107554260aa815f2a12019aa87c65711ae04243d58036aa1b1b5ca8186deaa171b6ca5c8897014a5426865807aaa0f23541c3837f076a43aaa82c38106fe00dc1239006aa0706cca175501902a0ecca6b826f07093dee0078f7b00b20e1a248c491286553fe3a987570cae2264803913b1c0553f663b8b910cee311a95ac143162e4ad409f5469990e325c651946913763a722acc55d0ab21e5aa7dcbfd08be3052a60d18d0a2616dc36b5471980e117c60f44918922517e3079426a703083c5e8521d8e1638ea830c31711953f3600781649bc31b5ca5c80831ec912462488d118aba1534441d499284d12468c685130b6e527436b4327a7b6243474e8d1082ef41845e241139916220c6494029822600a4a38861528c2135c269861528be53da014c491022600a42db94af270205dc3e087cf100645dc3049375064e48720bbd381005216dc24894af022646ac28b85130c124dd42ac82a902ee48743d58de10d923b9a6f0c83d060253042ef8de100fd05de24384891f9a05da9c0c0290b6e1244a57811327021f043e7880322ee18249ba832729ef336ca2654ef8672534e19b801a87d718249d894ef0cad0c9e2438475064e0faa9c0c0290b6e1244a57900b02261b8c27287e52356145c30487010e16511c9c0848508ea534c9fe5381a89a12049c09388845f0cac11754af8ff6201c28944918922044c30a947128c2135c269945f289e135ca57545f8c2a53dca2f54f98dc2061c395547189ae134c30a883f250a32ec1fd86e1037251c2a7bc4870eb2004aa2fd45f0dc153d6154883e87d70fac46b54f38ffe202c28941779faa05daa77c753200d51860dc9460a9bf1f0446b4491892250ca117c337045d523646987ab29bd4e06241941b0ea60044a4644918052124438587012016044c242847509124e04a7787ff13024414a78c7552932342449a494f929e31e464f8953183d53be08984850052402c248848927021f04286804b0e0211d438681df0c6a16dc3e78a8307b6050c88286090eaa358c7288654a70300a4089900b0b6e46aca4c93809f9b1d644498fcc929f253c60e895118ed253e4a6894f182552663aa941a95070cac5414491892250caa2bc2a50035487694282a921c720ec41f858b113923660da9006892300a408982b929850fae1fb83eb05c10ae63aa8490822700a42db81130f821f3c15c928511b22cdca2b91770c6a4dd4a268609250a487446b8fd521c60cd455d8f20966f00642538b370372004a805c62f2015515e46c9432a83300d414348d98572044c3e092850f9e00a42db86e328ae129c46c87fb100620048bb804b0c121c3431a862f0e16)) (q (ReplayFast.packedGroup 6 0x19a805c6d3026252c485f900aa2e73b8c00d500b9dc649a27d0c33911ad3b5619c801a9d430a940fe46d38262182430b945f1daa1454227880729fe183c9c4945f0c123b5428a880d100e15842ae851700ca018c09882b900521394a998ea124ea08cc304861701d2183c46a88d10fca511c00d86d311e6258464081df0f6a050c53492931f413b5676a945e9f43355ca114ed58ff6183c62b87fb27e51b4e49c89370eb240dc44d46af84de0c0a34fd381176512c61588406857304c4014832b057212c42db863526ea10d47d08a8289630ae4304813106561a7c25886af0aba18cc47b918d0a260d9446b8ee300ca07c4918822c8d5f0ae4304863901b2499c098869f09620cac01486af231a144ca6093150da61d4c29694b9019a195a369c69f02620ae430484b1005218e435794c1231a4e24304863901b20cacab18759297249f2357c0d901c20cac28488070da51a7e09882b90c121abc2ae863320164634a608ee30d3e0cac40a8ed5043249a276ac8151daa1acc3aa94328d3f0ae430486af0aba04c4319900b231a3b8c014869f0d0e4824a809104a01f30544228c18a0171f3c7c9c50f1505203e19588d68d5f0ae4304863901b249a409882b90c1200a4933863901c20364357900b0b561b5c2848049102a44fc407940b1f25402e195843500ce0ffc1529268901f0cac407832b0a1e1b4a7c9c32b043200441558241062a0ffc1ac8286901f203c28486d3886a019ca2b83fe8d5f1824258c32b29bd0ae60988029057216dc71d8e41086a1ff46d1816320150ae6098832b00520ae4807855d0a2a1f047c98ee30a22018c3e791730d5e1ac43fd880311ee55aca82836511ae04a4a408d990962487436981fca2e7403c2ae85150f9e04c401482b91dc60cac94088f70d56352a807c13100520ae47718f0509ca1f9480785170a2a018c8b98807295a006c566957f081210aca23948519021ed46738a9528e6326aabfc32b07fe07b4ab5557d8de6310aa99c1610eb654ca8b9d173286555e680c89bb033d55de0088247288945ce8079173110555a64728bdcaabf23945ed5281826200a415c9280a6af4d5c5f4554b82c21d1c36e5281aabe509a807c13100520cac3e0900f0ff6200494084b111ad48761fa82ab2a664bb490e46d3849a07cc81b84070da624f2a82cee329ff2b3400d54b99b320edcaa59504a95b49d4aaf9388a88b5114008521d8eb60042807d00f28661ff40149566a01f403ca19501d9072548444e500f826200a415c8ee32ace402e3e7832b0a1610d454183ff1b46515c44b42b9865616ac22784350f9e0ffc6d18a8302c6225c15482a5095504c601482b90262453c80e921d123a248c47888f312d225ac4b6900b1b8246ac28b85130c1245ec6f0880d2a1a063ca5c85d700ce5134a7f900f0ed2432c13a81b724a9402e15c901d229e487448e88f112463e1c2d5900b0c1254348bd500ba03a453c90e82b9124611247c385ab088e2474479813100521454406944d2ad2402aa1fc6092a1a18e2904d54b021d407615c9579229e04c40149577100e52bc8c680630b6e4824a9a86090c724e2480e87530a5a195ca5680e302065132806c08520194826403918d295e018c2db9569101218249048977079223f4319943f06c948262db806500c64634a1a92090c6623dc7fe5209aad24824304863901b24e2480e87570ea614b432b810d076e53faabdd18d2a19477ea949254a017477c986900aaaf30ae48a78515100e55de09893c2aaeb1824a8689df1eca020ca1755358d164e228a7c2b902621fec9e1501da29e1952805d55d271112c63079388826304c415c89551d02247448f85b71c76337416d87c122ed04c601482b9026212c4a9a901d0aba153480594991eae0ef4a2e48319062235a80ec609231a144ca6080630b6e4c543ad87592a1a40747e686391dd622544788936a0170ae401481310962402aab7cc7d1756305c82b8bc8a0172034a9a900b09ca300c6458c81175e306c5e691bd841e46f482b556d93761ed2a9ac609100e52bc4ae92dd231a018c98a89370eb61d644488fcca0171824805918d0a26204c03185b7286a0f34ab4950d06c5402e2a6855d29322034304900b0c6a49f4a72c329076e5224a1fc8d703e22c4a805c55d0c12378431c900901b2006a6dccd3728b912c615c88010ff600a4258900b250112c615c81310c121f043fd88d7005212c4400928111e21a9434588f71b7224e449b86df227e1d64a1f8e73070a5172a6acc1708b22f92940d56327ed42464738c569b7323c447b8939126e54d43ad8759112a555c0078011067512c67f694e4826300a415c927509ca1f942588e3b0a2e1454227917300c601942ae8807101a526409889611b7224e449b8ee10eb64a0426084c507aa0772098d2752ada04c46228c75290a42446428bb318b62f441079476a12355945498a411aba315a098d56d286a018cab48065212249d403288d70c2e04c40ff822d03da20fc63a94d5190a316c62494778cbe3c4a848c8d12a1a0d9c0f8878689630ae401487c10f9e1fec40091771c82512c031956911ae42444b08939126e1d6c3ac94770962226a848c4e500520ae493a87fb10021f04720944b0f9e45dc031956911ae183c4018617026255bca4290912ae95216a378c9aa123424461294851871) (ReplayFast.packedGroup 6 0x4c44a49387059a131244fcb0f295d0c3e15c87010e164dd4117893f09661b242db802914ee50ec187900d063a201c94c842d281e1da4a2081ad113e1314716c2d1107d1b1e194944c845f1b1c3aa822f2785389e5d78c9b1902300c5e68b8f041e0e8c8ba4949a70e100a363c22f27ed15666738a950da1113e15c937500521b2c36394df0a0e04c44a48ed487d725b4713430f85721b2c014850726ea04c44a491ed067238b2125c30f1a6e131412582d1060508be25982b90d961b2436385b70dc600a427287e50ff6201c40494af23564a6428c804b002e0064317870d0c6a4dd43858701243a4e243ab83eb16ae235ca90822f089e53947a8810d24263ada227c33b28a651a41b988fd12ee124454988e114ca43ea117ccdb05420cac11793fd08061564a2d8409281a2434abc844f15262eb410791fea43b25745875209993231d44a98c1a99ff10e467f5173a84e5264a194949866e0a9420342b98572185426989490dad4586a0e93889b7336e45e84fd38d4a499a4a4c9491a223f4a7f9d3192ac13f4e4a493c29e7b1d4c3ab80129bc31a2c1f547478e861d1c0094db9986a31245d98c8518f21db45c94d118eaa4fda680d57d18e52b06a2394cf153d298666d8f7e8ab34e1c2ac806692930ae42698a611292201c3fd8615002e2b0428c806322c12b0601482b912922b0434588f127122c3e3ac875b126e22440094ac192920ae430a84d309ae0fc453087fb1bc129dea648ca318f625446104a618572134c30a84d71292336c89f944d0eb248e400943f387e608bc1704a398cc219945bf4a1f985630fc33d8b8892930ae4269861509661b5a4a3d38d0f3122b64568ca1183a252c63b48ad915a25244a38c12915b31ec4a98c209023303c4738c168dab2efc1078ba08da710e449145ab886a0ffa2acc2a12a8914561228302889f2f1c5e89579179510b62e885df11950fc630a913f25c6548400942b9805204c43698811089e24fc48e82b919d21b5c90485ab295e24e4a1d83f10ab252c47b2918d066e0a9404287cf24390fc609885ab295e00a49f08ff3085a3e7215cc1311022113c49f891d0da60ae401483f1217e3b8c36f913f02b61b5493a87590eaa24dc7398ac1066e0044a6f82ab24720ffca4288d703e214542ae8db88a2b298428a46d5889e24fc48e947502621b4c40882b9089e24fc48e83f1217e3b8c36a83370dbe056c89f80290ff6201c40494af0a2a01942d88233143e0ffc22a8f3d010a177c3a19173119607dc25b837f1159287e15581fb0022336c3a188ada7fa40544a187ef91c231c236aca7914a6250ca1e8a7687e300a409886d5089e24fc1f888ad255e24da1f8c02902621b54227881105721fbc1f88d108fdf24fc3fd8807295e463428a85b11dc629e4529894512862a0453b869d1fa62c3a227c8110da604c415c802909ca1f9451c87ef0812287c67486d70db652c49048d010b563d941fa843905b652bc042921d2982113ca23855d101a18e48b9904903ee556c9fe94d128e548763e0880322e5287e3f78a3910221b4c0988029217e3b8c36f83f3143e24744aa88f111e625ac46b8cad03ee0dfca264a1f82621fbc3698a39217e1b7c1f9815b227e3b8c40882b90052287c90e87590eaa0044a6f88d703e207dc91c92810a2e1454032855d08aa258469b927ca50329842ae86392092556c93e4a618a26204c0328455068a0c4c1e98a60a47325747c5521d82621b4c3f78a39081213943f29239243a514c4708c892af231f291cc7c129ed45ce66d93ee9e7b25dc83b80e30c723aaca2a4a1fa17e3b8c50f87551581287e85f8a1e8fdf28e4369813100523cf4a589209066e1fba79ed0bf1dc644fc8b987590eaa2b0419b8f3d0021488698c8908a2e742fc50f833707fe3c560fd88d6947320443698131005228e478a8ce90dae1b6c9dd8d0102c20b6c8b98831127945ce2d594af0b163fcc3d595429fe716aca57801a9e2b00a409886d51fe628e478a83f1805204c436a9173005204c436a86d30bae3d241f888d69fe728e440886d302621fec403918d0dbe0fd441e88891fe528e640886d302620ae40148f9d2472248c9408ce90db64eec524803700fa01ec01a807f007629e40ad82a907fe378c198865b113a49d491d893914ee2a0491088f111e649ac0718a390c724bd698b8a88a50348e401481311f3a3446688917287fb0ff441f5239805204c47ce88111fe6257444489369fe720443fd8131100e463450fcee3143e238452946d5959a1b542584f4991a61b547a44f9d866e3e721f8c33907e201f497a4f15915a006a688c6d51daa1002408c4b3102112c619b84b0915b1d6c19c8163220652ca408cd110da604c40148ce90dae1b6c9dd85ab0b160aa440894f325020aa40b08ce91a020b6c4568ff329b922b60b09239266120464568d110052204478a9432a503534c1ff48ad8262344436993bb05521f0441d87cf19d200a494083ff05c20cdc456801aa503344409886d31a0237b290ecc87192e55e465150fb991e4f3c63e4d119a2250ca805c24306fe09fc0fe4d11a01648743698131005255040b092811a22202c8c690fb002222441558241062a0c0a688d21d1a222052830c89112ca4182940d21d2a3948c664a8c9f2af2320a90ec6d302621f0459f900aa4131b5c36d85ab02b6)))) (q (q (q (ReplayFast.packedGroup 6 0x23061e884c68d5f121c6ec807c854701f4151806701ae4a5a151c8c127820a8c35753c185464f02ad2d5a30eb217fa715c06300ca38aaad1c88912690fc63d4858d07e1568669081769e9f23440b18f4f1cd9068603081a0869f0d3c802559b8ee6566aacfc755126938ae715806696071854581559d81fa00da715c5851c55566e6098d9717f503de05f80f6aa1b1c2c3048921123a10dc7c385b90b5e543494b559995c61c44acbcadd12411a0e31c86832a01565689c86388d0744e44ef467d8d0619f461e5593855239b2ac8ccdd122a0c64260558f82c601faa82c6a30c6d3a663048e98a07f0b6c16b8286878b305c1d08bc885c30f14220870f19ba088c18c950528420d84196824f05fa0bdc260891505c13f260ad8fc9207d344e1e284410e16337438882231a2556362bf85830a65562e3078329215a250485087530eae01d297bd2f724012bde57b93bcab134d249ba4679848219e29d4c6150c2e4ea2ac3c2b103f956160c4818b06c53e5e7cb9458ab072dec5be8d9717255606465912d1079559e3a987572acd55fe3519266a22b221c88a557d854a08749e04ea1866e3a828b0c6e103224582ab3d4f7150a294c1578e6caab70cdc202519d916e46746a949918f7235044c8554585f21002737c6d71cde1b72aa1c2a107fd3d863858d7125f224746a98f61030a277c94b554190de110c492553380264782a8ec01501c954161e28223050d3e867638fa0aa03182431b54ff812202343bc47ed86661fb22a2c09101162d342918544909321244dd8424a9f301fc2c854f78f56420ca7b8010875b00643d483aca9ef2234a8854f38f52163457b54ef97fe365c60b519d83161e728b9c33922e64674007503f865640fc0334775946a1dd2a6ec60f02c60ce48b98d93080e1d5c157800e9bb31eac19b8dd8a9a70ce48b94775997e17ac0e18774a77b4dd49de521d8f52163490e54d190b216142fc85090e1216f2251c08d011e128a88ec00f2239533e7c38922a97303b408e4b038f522c0aa58c2a900cd52be2c285bca5630c2c9584f0b859e3c2a3fcc1d90ff152b60d394818302076a8fec70123f951d61078dbea8e70424672c52700751a166728b810d0a308aa34c0d9252d105e20b8caea8c71b840c38f78a8371a8c65940fb81f600da8efc3290fb20d943d287a723bd49c63e6885f247932ce3048cb2a1c7493ca31824721c5154e32d85530ca9105e32e860f2836105c32a89b50cfe1b5c370870720fd068630480e124e1066e0d0819aa8c707cc927545f882a0f920cdc19b0241515e0e289a0a8ab0ca43078f3f0f4a1e9c3e191df0fcd50f63e58028a8470514a4f540f9216326a53ac33114e9502e9ba8e54a7df12249c6c487001e4e329c0d381293a4b729ddcf3f0f194e36243848928c53ade75b947aa70312143c652e38eb24832957c88f12754a9621c8cdca503120c24080109cdb0ce47365271a6ea18f23a1c32b02c61d0c674521d8a4e138a8dbc6150db61b5c0ad858300cd45ce0b18ce923da100437093750f06064c8b0c5ad0e5523363d387a500350f1e1e388cca237003c88d4a7b866229ea8a7c88d24e11e0e3818782a24f449c11550fb936a196a106c013200e0832841c58b111620e2812c30b169d407631b863d01be1aca806c43f11053b9e8f693749dab080411b89a89d6f161c03f4b578b0e004a4d6c0652105220e15c865a8e871b842d684350abb368c20282f90569094e1c6823b04a5145e42689a0889f183c3708163054a0a8401d852b02610ae63d287a7006d08be1e48b128263185400981610dc100a611780290a2e04c44d68882826304c422782b90b6e14642ae91ab22e5145e15c85b70262113c28b8615045e00a43a1888324ea3cc2441c22f02620ae42db844f0a32145c30a91608e8704c422782b90b6e145c30a91ab045e00a47988743286516ae60e841f179d113e1178029110616ac4d6844e8b57220c2d5914f09a61854098822f057216dc014844f24ea53e2227c2b90b6e04c4441844f27852c3e81290e8929346dc03348838b56453c26884d3045e50cc99e94268b571f3c3e08131045e0ae42db80290b56220c400917724ea24e4a25861512aa53e244fc07d1135220e3e0942726221e3601e8747991a23a45f54743a84e3ee43c694988b5716ac3e787c1026208bc15c85b7286620048bb944b0c2a134466d86e1294e5172364c435065655aa2d5c22f00521fec96e9432861f325c5e58b2f183104c611782b90b6e00a418785ab25ba04c48d593b127ed04c611785ab00524b74304850729be53bc09845ab861e08bc15c85b70b5618243e0850729ee04c22d5d1ab1dcd12ce541832b059e16aa187d433057218bc2db830f2356220a187d433057218bc014850d0a0e559a125c03b006e1962117c22f0eaa0ae425985b7061e113c9fb422f857216dc259830f089e08bc01486c90e864a9428c8517101a092a3a1c4b3045e0ae42db830f089e1b2401487c10f9e200c12591768d9350ec1f594cc8497006449f86c90e0a1dec38387430efe1d1c9f08067203a1c94125444f8ff6201c28c430f845e24fc25982b90b6e18bc31a870b0e020c3c3aa875714ee50eca578017263e2d5a187c2b90e021c2c9ba870d0c5e12cc117893f0d9616dc014830f11fa227ca42844f068a0f4c81d881309fe) (ReplayFast.packedGroup 6 0x34feaf288f71a7d4ad606f83cf0d4a4ad2b01cba3181e19b45e056018d5641ea6e8c4f506c60d8405b81ff1ba157fe0f58038abf7238c5d14d3f8c1e4024af695fb136a1b8436b8187135a361c228822d1a7e4c2aaf2c60f2bca1952af6c3b72bd957f630783c9201257b4afd89b50dc21b5c0c389ad1b0e08b41d6930b007602943f355fb8c1e4024798865b294e2c0c99d86db2a5216144d6872b03263ff2af6d0090652539446b92550f5254a2ae3d5ed2b8e051c40395f9abc64e22987cdb31b064c3aaf1c6091a2a578c9d855edabda571c0a387fb100e1f94afc8c7d18e232446448c41185a323c4a1884509ea55b6ab69344abf3051c3fd95ed2b8e201cafbc8e128d557d64738c5aabe7238464355f191c230daaf7c8e1189557b60a395c7100e579aaf5c691271157a600b810cabcf4e246dbc6910c1e36dcaf2c6532bc726d499d55c7828e257449a889125c6236449c927d27271234a5d495391ce5012368c2131932084c4a98c1b2b8e4e4c44a88930da15786304870b1cbd254e4a98c74a73f24d49cf8938abbf21c4387891cabb733e488d4147807a576c49f9433028e32629cfd33f1d5d4cee36b933b0dc14e4e4ad8938842f090c10b939f2725577622c9166abb700f40158c9881ef031c07b55d988fa11fc88d42e5881e4af422c82e4abaf21cc10f87d8abab17642c849239b1e248c3ec82db0895574e63981c91719574611394d6ab9f00643d28e76ab9b2564382927b2afa573430b8ec112722af4ae78eaeab9b49ec38289592b99573e2ec86dc913f185c30a8e5d113d573636b85d91d5e24e2ae5cc75188a306c5e68f1f171d56a65fd8bf117aa2fdcad48b7aa917020ca45500b8106005c2c381650dc13dee16d818500cd20d6449883515c6209c36e8155030a3dec4978920906b2254449891d124624bc6e08ef1200e00dc41a900aab932f845ed8bb7216a2de2ae3c95b1269571660d840b17995696a1a859089c717742ec84e300fd55f60418081113555264b391c6a8c73de4413870728c54cc60099330a8c7055436e533f8bba4cfa79ac0ab1e6a1b842d686daa80338444d69400a8b30b3c66a521d8c12487434485531ac618ec7f79459200e040405680e2a8031634708946307594e069c08938a78324e418093c0a7030c0430792c70aa6342499f90069d732b9c168845094ab1c2438686090d12154ca4c907f0a4e3ae239fc1b112791b4623f841780265002161ca930da10a8e03185bb1cdd00aea19938128665274a1982a32866051c01e94330f1a1cfc01e802b116a420c64a85bf010a105ca198965183a327c6028c4712c631dc3fe8c330ce61ffc5d88b6916462b6c96e845705862f3cabe942685871bcc6cb8a99132e2a344cc8a9313f62904a2f90fd073a107486482c305320a6c2754417a866105c4e1c9571ec1105e01e9433082e1e3439fc73f25ba123488d473f89164b7220bd43325c650cc44785bf010a020c01e8c9f005650f43fe87ff1762258c4b29427183a31dc6028c33124e1adc3208f9508ae53dc24786e306d6105c8578b9103920ea45af803f142e28644e38a5d024604843b981c1013a1cfc07c89c314a9548e244807b29a7185ca6951b590d621dc0ad940aa1071e8c8414e2b8f46222442a8e2b2b4a20eca889549236a418415941a79882548ca774181834e06047e655c3830a1142ae0c1ab091d56ae2d686e0ab4f222442a9422aafb50cc30792c7091e083479f94550f4e0ed435a9224a9ef395494b81b1285d407680e8e54a8471e8c942883b104a1f62015d433293a00aca1995ad0f192bde2c58af6857f10ccabe402ba86600ac151c957028d084e4ab95a2805750cc0158965028f2364a13402ba86600ac4b195ab284d00ae01e8c05193e30742078c83191a2da45918adb28661f9463b94270f1a1d5446c92dd116a22a422b848d0916446c0a38c4729ee1bcc5b98c951a0248c4422935f15262a3427784f71866299452089991016188c1f38bb1013e05c40154147807a50cc3c694270eaa4b74246848b223616fc22b88d90c1e31dc6028c9f183a103c6418b6916462b6c3f286e9215e20546198b9104a20a8c64a9231033e13cc5498a8d153229944cc89971b7e0f9c1f2914b057e0a6414d814704250a8e3aa90af17221234245911b116a00a422b88a9117e31dc60e8c0528460a8c2c58d9326ea285441e942f059e452ca6b8bcea9ef53dc2c58e5d260e26b436b54af891a122c971911a828f27740a3542387e252bc72a9509203b50bc94b42a3916a00a44448c05193e30742078d8313f2275c6cb86e307e2508cad3875b12623ddca7b8a5f05462ec482b9469179d0a8e45f88b5005252bc304880b203a113415155a79caa0514ad3949ea8471d547ca8e5508ae508aadec3312b7956fe5ae8545168956f624293cb26b556ee0088013143956b624292dc91b31d5446c95ac9dcf1b2c77355b9935a1d0aadbd05717412366307959f0aa64b8c96e889111b156d67a58c7cab67020c042888f091e24eaad8cfcd00263ae2ad7c93511423ac2ad6c60f0eaa567c97192dd11224b1c10655ab8e8a183c7dc959f258e53c497188910d1e0832aa7c48b126d4f062468ea8a58f1d540da81b127821b82680c3272a9e4b1c6808845257a30349a28c12ab53072401255a788ae4b729e0c55321f5)) (q (ReplayFast.packedGroup 6 0xb7c8ce8e6f089657340c28db6842f0b840a3849905b2203440492c7276e49f40a38809101a4b1c52a89551d86085c72f891d1242234446a86170c2a370416f883510f1085e0a383c114aa255449c848d10123b0c180870f19ba129c7578e290bb205ec37088d111aa085c44f44a799ba1c441808893094e2b8c7ad8fd500b2003c56482db28314ede0a382d91012126440692c714aa3c6493e48a1ac36322a16cca55028e126476189551142204c9c082d924f936de4aa8ec3123a209c36e42d985b2126452a81471d862554450881327020b8449c8db714263abc2ec93571c8b1b8c71dcbaf18062f3460d95c5073a5152714ceeb1439284e49c848d0602224c1f5c64729b50b664508813093229540a3895512723b0c1f58e451c52394c23f8eaf0bb2174c9ab8cdd12360b6450988f707aa011c2b28d139c7618548054a1391fa132435681dc91430b8452a814709323b0c4aa89390602201c1a5821319be228467c804b2b5e3acc38787110812284c24790b3035606c450e80e91a2623dca654d1391fa04e43584a1d802e185caea86e0942749bc2468647214e56c4803800f1512235492a8a1d1496284c1c48ed085c3126452a814712aa24e47618d3f25ee3abc2ec93570e1e344c7c393b705c254bc3e153b794aa051c24c89551a7e4bdc76189391d5e17649ab8d13276e581c3e183b7025d4d5e4aa8939123a3a9ca1c4d138e1e33747c382dd123d12660a38a551a2612644b587051d82577c48e885d1b1e06140c58f6d0dba17343ce449994aa051c6898499100620043fd943d2712183caf288f711e21a6475f95df284a397c3888cdd12360b6c86092350fb2234c3d291df26ae551e0849254a84b3afcaef8f869cdf3b043828e2919c2340c2da95471cdd4d5ea668c4526ae50929d4cbd3186e2ed43b68b949a27344ca265349982a2ff45e38c87187e31bc5c4921d88be459a8b8ccdd0e221c3c1e083eb19c20c64ac884c908f207726dbc6ad20f5344e689814714aa4d244068809078231146408bcd22e225ac3828db7275145c66018c9d186213d40a3836b14aa1f9435b8c75253e190430795e522e223c40628e5f0dc643545218a4719ce265c3da8b3b24394d26689814714aa4d245ff8c8b188231f45d58bc9100e337c6168c170cdb102c3365349828e4e249a488072c094d260a390ff0c1e344c52a881312d2337c72f87111aa6247c20495f31686238461b8bb5189630845ca83a91da1487642183eb1835375e5cf8bbd1696302a689c14714aa34fc90e8c8a85c30f341f5896d1bae344c1708cdd1bde04cc9a453a9ac024ea472f5439a87239bab03cd3f07d625b41e48e290882375c66e93b721730b749a490b906c1546e4b59608a43b051c52a96051a7f25a45088cdd272d295669f8a55191542ee40183b70f7e3cfa85cc0a701c93ffe1c683a316f1295669f81472c0e295440092c721212d0e4708bd294ab3ffc69f81472c46182485c86410d1634549d896272c2a4b1c748880d283a1ba4293893f12c218dc31d8a552a522f349ba80b70f56326c90e8c032a36210c2f28b4321762e72b13c1472c4642e468a868b0c123ffcb14941d2c4d58a60a396232bc642e2b13c63b01464cacb12d0ff2899588e7ff8d3f028e581c85c860f258e20342a986950ca63a444af89611936587eb0f8c80a58f183c9638146ac2b051c30796150aa61a54084810b0ca614a42938e91200e092c4799621891644eab0ac60f028e5854af288f112723b2c764848d0419587ea428c03175e4c645e68c1b041e0e748ba561d8c1e1b6c36b89b5294d586e62b8c45190243b46184f47a88e326c7a38c80ac330bf4127501181064042a38cc791726307c5e8947122cd572e54989c72b95585e2dd887eac23312c62e8e7b1729515662b8c451cf62e3a7ffd4551ffe051c40095e32c211d963d38764a3bf01ec03f807d2b611f0e49c893529163aba3dfc7c30f7e477ab09c6090e021a7431b5455ac0e051c7ff88011a7e5154b09927d2c2b051caf288f1273d584ea2a81471ffe2004b098db724f9584e7ff87a328aa581c0a388012c22183caf2940111ae1a643f98a7f1ca234f2b08d27d28ab051c7ff88031a7e0edca2a9090ab4b0cb46fb50e38f46200ca1e83b706523cfc93886170c2a1f648718221006e34927ffd0b92c0e183c0a38d3f1ffe2034963d5e511e224e49cf8935258e3b24180820c9fff183c0a38d3f10261a542a986531f2e4cec29485271d22235c4b088f32c1e1eacad28ffeac1f54a4589560d89ea30dab05c2d505ae0d9ab04c6a71b79581e69f960591c23272afec48d1ce6401c69255f9abce49f2addc00f2b7535766e58d5cabcf258470a55c783fe02dca4450b9a12234fe0a388072b8e37ccafc90b9028e1fecae38df3192220244038d3f271236dcaf2869928d947de1d191f69a7f051c40395c71be6579cae3814710121fec40396052bfa34fab02c1471be64e2285cd5c7028e37cc40395f9028e571c6f988072bce051c3fd95c71be623846438807186e312c27a8ca3181220245da87e518f61bcc85c8bd3082a083c3b68ed128ee2e541c68c5d21fe2fba85cc1472b8e37cc4708c4b194631ec37987fb1812201c61b9605184242e453b8a931b2d42e66258c7b0de619cc85c8c86ac0b051cae38df3100e1fec40495fd2711) (ReplayFast.packedGroup 6 0x51cae188faa48b16bc3e94fa38442491215bc2b7028e49f45028961271137de35595f8856f016c6fb8fa32712051c93a895f126a38f41809463056e123a7d1cfa32711520635590629f4737dc4af805b028e23ec7d19463078223e493a86ab091a24d4a4087a31126454432390a70035520675785d30bb2391436ec79d29021b72a31c14712be23e43539275126a0c043e1848f0f46518c3e987d52896532a7d1cdf700b63e8c9c455f987ae24028cec7e7072a2dda7d1c975028e49d46f98d071ae623ec97188910d4e1aac9c9848f07b206c47d188d10c2e185440c807a9bef52546fb8c8b233a4e240a395f924f946766fb9389233a322a6fbd389028e37dc93e90912bf335cc4ae90670d61573e1108cb8ab87257462255afa8965646a9094cb904a20fa97ac3d711f537de6fb9388a5e34bc436d5179879e45e26fbcdf7233a300a6fbd19d00b6051c93e8df729960174a428ff3152629044fd9319179a538497a943991ce2e0a6fbc3b7065245e46fb8f7b1cde50e4a6dc7a31e7d532e8ce8c44a97b284c49a4e4f9e6e234472786030ba65156a45893ca84b1d940a3941928723dec469832f1e8a018c030818710f6509436b54398db61b844d685ad0e564d2c43d819106c6234c197942589561f4aa0cc0832afa24f40d894610db61b844d685ad10f616449dbc7a50fa54db60d581e0a5eb47bc7318c0ea3c30f5c8bc4a7f8f46500453f519d828e341c6b9895d1122223c3568939233a2fdc984848d11d62f528cec95d1272341c4478891028e467471e90a70c8e123493791e10112436400792f4a33b257449c805b028e23ec6b9865d1a0e223c4488df3091e06ac0d884a7233a0ade4ae8939028e23ec683888f112237cc452824d26da234446a86170c2a01ec1108cd9056e07f29b6c1b128c21b6c37085ad0b221e9446b834d0fad467622694e107b23e8c46886170c2a419403d821b19b21f543eb8195108613943718e1b9c3624427d1c6db0dc216b42c88a1d2b9d129e7d18c3880b7129c02d919d0d22051c6918c9aa33b016ca4a50c18c1e36063488655225e257c748405b80b6322c253805b1b02257cb024d819b02129c348814711f138f61db88fa9b03016c645909100b7129c0a390c100b60ef46c0927c9473314c51c8bc917562e2c0058c2c80b7129c4ba814700b6097e34888f880b7129c860919d12ea051c93e83b707820f0c02d8bfd17ee2ee45cd8b7b0cca002c12f8bf280b7430493e93b307860f041db84a7233a538471e8c7d18a62f245d58b8b0cca002c8fb8c2d09ca1a9c02d4e3d9e96129c4ba814711f2430493e83b729c20f04253919d0ed6239cb018e3ca33b25d40a388f918821a44a9b4793863e0a3c14881eb26da08c426482dd0f254306253814712ea23ea3f3c38b071e2df2253c4a70fce579c86094aa8fcf43043f38c9a964b2a644cb90508fcf430463a90c1290a46743f38c4518061bccab08a99132e306c2078b248fcf430464090c118ea430464593b70de646740a388ff0cba4304a4288e92ac22a4c5208e710c4602dc8488edd0fce2f644d6832926960d8a978c6e1135a16b49a592f10e554676a0c90c118ea4304a42919d1916311437995651526290447495c90782389aa0cd0c1233a0f5cb0f5325a62e2dea8ced19d028e430476e95e50d3252149db8c75283230549928bc6a8331bcca0c8a9329b150663798a41179a3fdc44f53b7a18231128ced3f72183129c0a3895d1a0e24e497188911ae643ecafc84a712ba24e49718d071122051c6b990fb21824f0493e50c1894e257449c92e31a0e22440a38d7321f623ec86083b724f94306253895d12724b8c6838891028e35cc87d88fb218249f41e18df0a1f7183c34a820d036206d487d86e0a18349f4473848d280934b61db944c894f129c6459605094f34b4253938925da43048ce52ed871255c4b128834a1834e242538d2d28a6513447090ff076e4302253c4a7258f31c48cec8e118f543563f49578894f34b4253938921aa323c6208c1717924c5cb128b8aa1ab4e242538d2d28a6513447090ff2183312c7eacc2114aa2f4a253cd2d094e1f9c9c44f7b9c760d8c1b294351ef53a0616d80668fcf051c47f86990d2a183cb0e83290db6235c71d87e706c6539411195c29cdf0ca430b8615218657fc6a54d2d9a5a0ef4a264d2d828e34b271dc0a503060392253c1470dc626b4253893f12ee4d2c9c49453289a43fc71d9565152629046f888e1189631ec5ca90b517a538ee1db88ff0d2a38ea72ac7eb1b7d33be67783629c770ca41b1819101ca005c21f8109113214b469282fd010612526dbcc7b14ab4c5c5ca489f98162df406290d4894f1b8c0a384a711f60e249c488f90d3220d44709453289a312c6108c7b172a0edc98b8b42906b29dc5ff8c8f192231c460b954d171653bc96a8b5e894f051c502944c893316ec2d988ce85b314cc2b342178fe22ea20a3c14714aa085c3048e810e1623c431c8e550c6e060c0148ae32ae9085e52a81470932085c3fd82d905c32554aef8ebf12723b0c72f891d0c2a21746c795d51d5e061497642d9828e085c40087fb09324b1c52a89551d7e509440194bd287a24e476186e319ba246c16d90c1246a1f6475787c3113e234c2ec933b24aa0f0c71d4217828e295424c895505c2085c3828ec10c3a))) (q (q (ReplayFast.packedGroup 6 0x443e95e910f1211582617f89369347268ca134e79877e39e2afcc8092bf11e4e1e98793004d581e6108e631729570e60a8e631711268e4d195c327121d643ad809524fa122cad78c8a9d6b11f475a560387aa1ab495155fda3de2e52aebc8eb17dd573623e95aeaa93003c0099548ab87268c9c4927d11ce1d643ad94050916315cad7c95d2b17224449b4a4b801e004c0088a4aaaef43647658b8caaeb0e7c5bc556787ae3e32aa4c0111511496e406925a9c8b391462e5547970e252c5ca5541984a102cb01553d8816398c82b8b749b7725a43fd8dbb11f14bd64b4880925e9542e40386ad1ae554062da8602a9df004419990a72a7a235aa6ccb8712a22df24eecc0d12a230f24d1c05b284d085674489a319ae277405f8343068e0e7410a54afa95e24e2a5bc45d292d26560638994a91b031c31153ed808a536295cc10b27d945c638291708d9f0cf436747f5802a1fd2737c60f1cdd489600a92248f7f1f043df50df8eae52da00ec08d003909b60dc826c9237246c7d44e4b8f5252322bbc3cb0aed38be19a90de95ab0cd495c4907920e38ba4b9c97315aa392c67045518d1e15423c9c97b0f2553863aa95669c57420c7154fc99f92019a8b9c16322e55366351950aa73725449cd4db58d5a36d28b8c96d22e1205e94988168feb1fd40b54dc78fd6371a9a3c943268d1c3e382870ea44b0cd4aa34ab98bb222722aec32b0ab9010672e9224803b0074020426d810209b248dc91b15714d8e03293628a3b1fc428e51eb865647aaa65c3012bf912ce03284b2a97b18d4aba518b8372462a59bc7a9166d5236468948ca9670cccabb5445866e5112005c67b001515de30385769e3f19dc78f50d18dca434299ec75526792dce3b58b72a12b38bc84a4f9791aa3e5aa39c3b52b151abe44a86aea8e31d44aa4500d91a24032441c8d111053ca63438f28a8c752cc6745399865a4e629cac96727294c5630386e886e31d2c1b84aaf8c124c5225ac4b5155d2c3e1f08b0ea33b126c8ce50c18e824302a12c9712a8150063d395d69c1f1c2ca804a4f867a293a1d8c3b11c1d2a9e3a58aa68f2b0cb43ca4f21924e3c82875c64d21d52b462698ad0a4470b7c9114e7587a239d29d4c08d011e1292877c85d21dd4d5e3f6824309164faa97bc1c30ee5420e42a9082a5e3027ca8f42e1aab230a46058bbd22ce2dfa02dc05b27460b8289ac7a310ba1f4cad787d49f87195489a865a85c30b8402d8c9c922f245c7e18f86a5db04a492a52c78d2a1954a398652a48b1a549c45079ac222f4a72fd3a9190d016e170805b028e25a472f92f90e0a1c3c69393889fe7252c7974e5f80b6337c69f89691cbe1c14760891d1b82354c0c581850f3a17dc7b64e5f80b625a40a38ff30c1e349c3878e5e9b7725a475f88671b7624743d28cdd05b60b5c7a19079119d3fce17093888e1f1c3c3888cdd1aa6247c16b8fcf919e3f3c2ff4e45981e252c6274d13978a2eec4a58bd285c3016c0a3895511f6491417092f707920edc3e142e1a48a016c4aa92c7297a016c4aa89391d864b1c2468d09028e23ec9d983c120ce3c6447c92451fe6573475786b10ba6159c6898e4505c1344e76185d926ae1c4468952c780b6051c4aa88f9248a3fcc93e524580b63b0c4aa893906020d2c971939300b63e061a5927c9c9f2ffc6fdc8e917a936eeaef88671bf529fe4738c0e856f2f6c5db8be11b762de202dc2b7028e016c34888f912ea43049e1405b856e29fc02d83bd289a284e0a3896111f23fdc7f9405b94fe0adc307805b028e284c1db92371f0223d432a8653248a25fc72795e52676433c7cb85291bda3d92922ca7f1f02284c1db90fb92ba51325b3cd9725aa2d9a7c0ca13056e051c47c8f811fe629fc1db94509fe724d49cf89391d92225487d4f81828e284c53f83b7056e23e47fb944c942729fc15b8ff31f02326c50988f52bc9284e50982b7028e23e434c8df094270adc02d8f811fe624d49cf8a1329953e067c08147056e23e434c8ff714ee36de6db8df1180e51c46244df19be236da7fbc93512724b8c44890fa9fe729fc15b860f00b6051c34a86550ca614a42938ff326763fdc3d188d706e652aa7fbcf351eca164415c92449fe70adc34a814711f23e064ae8a7f056e4bb4a2690ff11c236de6db8c4a94ff051c47d8f8112ee322c53f814711f63e044bb96049f5f3e8c1138291051a0c4c1274f8194fe514c53f92c714fe521c0a3805b056e23fc34c8fe7009223ec49f8f8114fe53ac3798ff3182e3244aa68b8b106a53bc20781c907522a645d589971f5d3fce4708147056e23fc34c88fb127e3e0453f94eb0de6183c6108b951b2e2a644cb905117de0ca47bd92f09f5f12841138fae94ff3e0415b805b028e23fc34c88fb0c1e25844ae94250f46536c53f940111ae39443f98d3c9f03051c47d8ff312ee326c15b814711f63fcc4bb893f11fe1a647c08c750de62f34a6c8a93148242d45c74f81828e3fcc7c088fa9fe70adc0a388fb127e23fc34c94631fe636dc7fb9471180d3fde6db8df191c237c26dbcc2117a636dc6514ff3828e23ec4ae8c9b056e051c47d895d28c624fc47f869918062f34a708ff315263fdc4fd95c29fef2f347fb8c1aab87304c7318b86a997183c0a387a32802235c65c81ef067602c40568d930a5a34f2a31cc412bde) (ReplayFast.packedGroup 6 0x37c26ddd62f07fa4f0cb2787fb1b762f2ca298db700ba37c26dbd4532c5e012c6f886992d1d2f2ea318db687fb0ff4a264b3f8c1e0cac46b91470076058c7a78757205a003c05a83590c950c3e379830e8e231e9c59f464baa8a10121fed62f07fa1a549e1880711fe1c44325860f06624c441db93b31f362f2cb3e8fa10a52149c01d928103f60ffcb408fdd0ca21b5c79885910b52433a5e5c3310d2a183c3d287a71c062f2c9634f9b866258bc34a860f228e4b249638cad179759ec86f4a81919e231417a832094ab1e9c3d2962f2b7200ec44143fdac5e192c1fe944d1493183c19588d72cce0edc912812f03e259843d294e51e1638ec7e443fda7861c44325962f07fa312c6108c7b17a65134b338a5487fb51347cd83fd27861c44b17931129ce192cb17860f1492305c6098c1f181630648a786f326be30543d287a7150246dc7e14a498c9658bc3079453294e2f245e28bbd1796453c379935f178e1e943d38a4922c23f0e0b181091f861b82a53c7ef262e520e4708b8a8e2325a4952920b0e22354a1fec64b278658bc1fe8f9b28d951ae6058b7d173a30543b68bbaa36f1d5c3a98331011259ec54051618eae1d4c19891252cf629227cdd62f2ce6192eb17864b0d2a5a2ca264a53908a2f2a387ce03021a3e6a325d16127862024b17860f0e1e192c6488c4b18f6328ca358c87186e4a744219483065635141e6900928c659948db92c90c92012452994e12c4e058c1ae80b4a9074f0c404870f0c96328c63d8c4b2c5e518c7ea464b8c9651329a2c60f294e1b828dbc32b2592183c80488d71e9e58e403e807b04190c3e18793452d0e305244fc89f1829451e19b91468e1f25a43874ec793760f04198860f2c8e196c7e1838104861b84241807502c6520a4ddc3c11e565a0c86f464ba2c24f0cb3b8a772c5e59a41e083311012183c988966511fe3b1c32596830cb65a7489081ff0446086401b91b70dc623846208c7d185a323c64484f5108a3a744dd87baad3b58bc9e196772cd223846208c71182e2e2c5e49317191d5a0e1e08f2b2d055a1e4848b2f061e21145e3567792d24972b34c3c106623814b345161ac5e4f0c6dd91612899456630786530caa59dc2949686a29f453c611867716fd453e339868117013cf630786530caa26d4b3a43fd8c1e1e8c8ac88552896453c1fe86e10dbe3cf4720566d90ee1f4aa31c3d71be94586307833107824c4479587a50f4e59840b18109113202d4241966d28c61d4c8b0569b8ad615a42d88602ad330f3c6fa569797f630f46098b87178a102c7314b6b96d62ddab4acc0d17020e545ed569390060f34b1442e185c22fcab48c6950c1e040c1e18df52d1e155432b568dad1a3492b47d47302060f0c912942a9ab33564b46c0751b315a2e1e0922c9cbf312c72f8c7aab7358bc30795b92c39100e15a8402ad130f047c65687819a437637090dd0db55a161e08f9e9e8f3d1c64556838ea61d5c32480592c8d192e34a864b1e9a1374b23824300fd5a06599967f83ee0e1ab3ec56909ae3a7a86fc7530eae004486f4f2b86621204795567b82c6183cb338109090202d4200818f01d559e61e0944c9b87370c78f56778c1e194c32a84d92ceb03343705673acce5132b38c60f0ca626d436b566f94aa3082b36c339021212042418059070559ae16f84549c0b040c70256698d3243fc850848121bd599e19890ff02060f0c850875325024952accd59925495996198931107824b243d596611132058c08484831b26598e03a8382acc300dc01c8382acbf1a6430790ff02064c443a98f4d0cad597626384c1031607726e8c7e91ba1596e8e7927cacb348e44ae92e32c9250129ffc22727fd564e4ae88a4a5bf12143f64fc986ba10127a7c16311a23d3cb2c86e09f7b0cac21b8fc92b263ef401c807d00f600dc96f4fc999ba3c144318fc8acb3161421a56579c7a49f2a91c75b2a455956031806110f5557e4738c70a9b71e8c19582212b0d5056aaf8c4aa3d317e42b34e6f879e39ba871c803079a4d62737c32b086a492c1b1822901b6019a6fcc7a3076e536c8a892c91cde37e43fd88551f4647a4a0a4df992fe438c6fc56538fb200a43ea4ee580ba2e2a53dc0590026401c8cf8a7b1dc959468f682b4ac9f29dc6dd94cc94ab2954651564d87822fa2387c70f2415592e198837ea2b31fec8ac56498eb6577e24489389df33be41b64ebf92aa3afcaef9384ac8f0cc473556459d8e4542972c72d25c94a9648e92a5123d590e24496408d5f1abc19c8163220559060b084b12c7d58beb1793f6ac7f02043ad81312a4558f63568985901a2612098c58d026158ee2438489082d1abe44a82af0d5e1ea42c68840a8f71d64970858b1126343c72e947b0dc226b4b0b83fb107958e62c5888b2592343c03f4ef786620e0477b8386ac6f0e041c383c1049158beb179388a5931ea4964563581ee0d02b19c6ad100e23fab17c9a324722574971962f2c631d6ca5d562f92ba530c49c562d8102058436d86e10b5a3f744d6872b080a06448b9962d0b22006415a562d8b1a0ac403d562b9932562e4b2962b25c63ddcaec958aac57259449c92e32bb158a61138fa32c4f0a4414682f1049d45663d19158ac4b1d643ad96112611588e24593e6ac3f0f3440688faac3723ac5f1561583924462b08c48b2b5d)) (q (ReplayFast.packedGroup 6 0x25ac47c5173a7be2c4a4c8c6e10dae061c805440382c212243ad80810106548c3be861506561b6c4c889ad080543063aa945c9fbb56140ef4fdb92ee28127c7ccdd1fb93db66818ee29e57020403d83390ef93c5e78584049d4309b47bf477daca2101a3bdc77b0efa23e272ed61b18a13466aeb8c5c99a732045c78baf001630c2658cc4b2bfa31723c1c1630f0633a24c8cfdd1eda22860318fda854b0a942024783ab563c5a383c01300223e6a36ec085010618545ab86d689c713d4107899087e7312c61b8bd3176a2e540058c86826b51ac609405b87e601043a2805b24ea1214a55409387e601043a2805b24ea12244af89351a1248ec04984e30d4e23e447e8801100e58ec2f988930f2e1e7c43a87070052076c09a856489c701041f9874500b6257c93a8489090e430427192e329365962271c04107e61d1402d809309c6257c49a9275091248ec8608ced0dba58ea381d4471226334c64046dd912617642e9944711421b72364d19d2ae9138e02083f30e8a016c93a895f21821b2427192e319611b261f980410e8a016c93a8489090e48ec4af893521821b34a5d85d90ba61b741fc87030e0e1e0c30b86c88d9b0f3c68c44e380820fcc3a2805b012649d4244923b12be24d486084e30d5632c444985d90ba61b743c183f911aa185472e86cd1c82087c15292351f4210121fcc6e102c60fe47fb88d6996312242438cb114f5138e3a29275090a121c4af893511f2200ca1e824d2c76174c3cb878309c6234472e821f1d41138e2ec87110dc2058c7fb84e294ab22dc52a4df78cc23c4a52ad00714a9230e4ba88091bed22de1e08f2a889f17542b143f380824e243a0869100b6024c1f98979217a46c479e8f8f22b10fce02093890e82016c9e187410c1e1a4432a912f12ea4d3c47c88fd2ce226d43fd88090f061b8422791731e7a04ac3cf85f7116e230c7a683f311ad45ce3a0860f225e4d3c4da86e112ea1a44988965f1e9a52b42fb879ea2e306ac3cf516dacd60ffa819c7a50f4e01f2806cc0f11d62f5a7fbc7a50f4e01fa7d0d6552cd53cde5648290842f387c10b8c2a9e63239c63e479392ea20243c98df70091085e10b8c7c9d8f01e42034ec1982e3afe4748bd69d6f0b741184df183121322676c6ab14c6204c47c4a3991ce28e463e4a5586620f04b238075070129260248290919b21ec3e985af00cd1b2611486c891431b8c450487b8fae0b743e9472587163a12382c13102c2534c258807a826302040418130812725ac3828ec1254a024c21d93850b6a340c3ce87972a961aac0ed4041ac5e183c392875500b6010434a94990caa14a42938e9112aa257479b82f5200e121c7ca94d31ce63e6c19b87111e6252ac34a8df12d162a9402388f3219d0106b1787250eaa016c91d804112ba23647fb88f88ab311d449c4041808252aa17ac08319da1224b20957c808358bc392875500b621eca4282f50c1e0cc49eb8cdb2cbe22040208a491b721564466947b0bb232045e686d718363f74649841f033a0a4c68548cd8eaa121449c93d71ce63d3455288f529311566041962c808358bc392875500b6597c024887b090a534c49c948505ea0f0476396650fda3cac0859007288e322c75b80410dc626b44788325052207fc64090330ab21eda43dc75512aa3b0cacc89392c9212147578d090bb24d1217ad62f0e4a1d5402d860f1d7e1c44806961d135a0bd48b6887b22e258fc106487bac5e1c943aa805b1d7e58744d6916d10f60ad47d088cd14aa3f7473651718c1e37b497083f91b2545b675f8755090e1abca69887b119a3e8217ad62f0e4a1d5402d900d0c1e1c4475f880328c63cf4024916d05ea021412793eb11ea567c2ec85dd26890bd63aa860f041a121c7ca89391ce60bd4955516d8e22020cb1f9418a01b183c3888ebf0eaa121466d94d3201a1e9401d47258e4a51328b0cbcb18e11c961fe93c32c5e25dc85e872500b61d5c3a983bd205a529286fc677171d40b618b84772cb93f2617f88409f872b2c58a8b5913411c96392944c9f43183c38888d7065608ac3ea943d199521ee2dd887a9f3700ec01b865a9f1f1a5430786530caa14a429391470c1e092ca9494dd08e245ca7a3c8e9012937e61e989771f1d2c0e127828e92371a54916472587fa11bc392891b06620ef4b1790a1008e592c44c8d9d0c1e336c15c81f72cc2092496484d709ba0bc417b83ff080e10247c884c7127e25dc7a38c75188a1a5496385650e5a178ca29916d0de62a5c52e876f0cee26eea418b94923725b448d80928e4b58bc1fe83bd1b3a042c23788992c960cc4850860f13763cac3f680592a62161c29586e10dae056c8b8872b0b6616dc2dd85e116061c944bb831f1012233a6f8c1030786598c8504dbb892a555a6acc3151a7f091414743fd87fa51320d3c1a7191d20d637988352b052f2e4748be0906b0724acd43fda7862f2c69f962f07fa016c3ab8753076e35646dd8df11bf25a3432488ff100e57dc60b8bab171655c41d488349bf31a64a394df186520edc3fd8fa311fe192492a4dbbac5e4f0c1fe805b0ea61d5c6ac83291a7e183c6fc95ec9ab320246a286491ab12f2e5e5944c9b6f2024a314bcb87fa4f0cb178dbb1796514c6f88db6979729dc4048bca9b7736ec9e1962f12d259dc69390e51e9f51b472f4df1ad22) (ReplayFast.packedGroup 6 0x36441295149e53384436b86db0b0a05546c3950895ef182470894c1203921ae9f7893c8e7f224c2c58d0f15ed1b4e30486db22724a5a1bcc70b10ca1b4a106d18d0a2620f42d8820c85eb20f416688c8841b0bbc4644203876a0e0203bc0b10c12506403b893f2bc251acacf89390602080c8a9820d129d080e38086872ce101dea0c860900ee1c0436b89b51e52506403b80b1007a316464c8963295e549a0cdd57d0e7d01de058803d2c5651ac058803d00ee327c63b8c332832307417a95e5028e30149cf865d0d1a103c5c883790dc64dd43178631057646043c6819b045221ac3ed419b8652072464a8c9f191a2da45918adb190624343f48a93152e2a649188a65138e29744cb84e91b7e1de43b981ff0bce14ec1b294d707122ec4252819b0242048c1848203013a33028c0c1c9180a103c5b48b2315b62f3c705839f152e2a647428a5d132e03043bc914b2192179c2f4918086f302c4af2868d1722182436b86db136a051432d80cd035e02aca1793f1157a3e5422b837506f20d8c89bcbcf293e44dc7ef42f5a8d602c403b941905ea530c9ba949b0f19530e30486d70db633a4b3889b502c21a3432d80cd27e24f5a03bc03d283202c403b95e0a73f26049cf420da5c611fc106549b890a526aa5acf95114624e217ac0b10c1226047a082f5127212147578d0929e2176432d868d2ce9529e18d8223052128760b18783143a1b842e688c9059a0b5c736549b86d60cc49eb91ed1122223c0b08a7aa933239c62a455992ca156288ac7a7043e1f520bec19f108a3434411817d222941160089044a90753dc49e547f9122121c49e515d862245728dfc891237d3dde7bb9473aa7654caa35c0b1284d519e19b80110556510c1ff5419816252729efc48b1cf146b675391aca727057c86e538192c6431a172cc1d05ca2faa9a2c9f91b060c9ca338c84a5730cdc506515d8bfe23228a8cc951906211464f507f8162431a7f1c03d18ed38a61078bce82ef2a644fd8177132e56845f84d91a676164486e806320fd244e1b68bc488670cac5418433059e10121b6c41f06d902c630480b1127e25544ae8e2922a21d5487f868b1a2a042408593450dd24b1c9d690a72572401ca1891491f2a4c4c17d94471b224574995819d19361b8c27284091902244c5498a65279e3f8c6455345a2a21d549d8868b1c521824af1848519b61374ab1533180f20e1a988c3311dcd4aae245893ca4df0e745ba5151816225749fb511197d22f34741c41f0e490db6741836c95ef18243ac88930b162bdc37087a92b1d39760078013006938ae0ef8189031a18e2714c0b112ba52aa6ebc7a3258536466c880650c1255f471490ab2a2e4caa6c8c60928164dd4aca433b802e006419d90049967034c31d48318d4a182493380df079e562435283cf196600a447f47c3989e0fae4758be086df1a846d3417795262a644fd89971b2205da058c7c31bae0dac76580b12c9212149708a7a816318243e18dd71d9602c41b7893925c24cc21b7cecb091a0fac49a8147112623ec007836f106242aa1f5c48d0eb20faa6ebc0b10f8618246eb96490d5e451c71592e128fd38ae3e18dd70162397471589349cbb1d64b1d4e2b912658ea6ebd27d1af21d5449a868b2702579246cd18d142620f2058c8d90162497493e40b18f8637cc3ad88d925c602c4ade927c81631f0c444893708ae37cc3a2875b274a4b8c7b0881b016218247158dd7091657b483e96252aee3aa40449533223a56ec937839f16be083c7e38a169baf1f0c6f987450eb64e947158889126e115c46c92e31ec202c430492ab05f20bccac0884310b6361c9ba8a13034218dc31e865d016e1a94408949522a23974888937b257a49d46eb5111952644445328b751fd22dda509d18d0f8a21023e1ca13010602143ac8939126a34246f094c30f8546be3528a628f87284c3ac95e101624b8c30489350bb21b5c38094850dc20514371893908ae1f0c0a38e3d1806326c5e691af1bc9284e5099311113624d4998c75b082d4c4698888d991b235e2988ca1324fa4e4cb1889389cef123c49981b10dc2437400b801909c239da955cd07126e1d6c247527592a231bc5d38bfb1cb22f12509ca132c222244acf927ca47723ac628515198a623ac5f251119ff62a4c54c89c7132e56a45af8bcaa18331c44a88c169f7f55bc5ff4fad8f8a00a2509ca13126e567ca5a4e1d9f7e383a6c8c41f0681284e1808a129a231824385950d12423efc824863c95231a8440688f89427344449c40b1952202c43ac923b14264fda058cd910162234c548927512c2003c23e8939126e1d54739911128b934c64008d309b2349d44b086091b221d6491d8fac9b2325841a29275152238749559330816349d44b0860911ae02c400a83371b2200443ac8fad926a17648554d9192c202c430488d706662a4495540b18c12235c93a89611f5a02c46c890c10eb243dc49a870914394306304896124ea3eb446b80b11b22454400b8a91218243726c8ceb5001e1d646c84fada4ea18247d6875900fe161c91d90aa9f5b0d147d68e1da4ea2584af3847b077a1d5449b90031c393eb6548927512c23eb4955c47d218224e2548d27512c24b8cae680110026003c01d8de129362a42952c47b077a3a9293ac9610eb6471a916ccb9214a08ac0328510a36f)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x270c195843529361abc46f915906da12ec447802486db46d49cf4025865610d446f84bb0bea0094541926b05aa2322012cea30dc602dc01e8c9518ee320c64f8c59183a2e445f58e9d27b200920bec177283201dc30486d70db605f42868f65010602141b694bd2a323bac24784ab157a0ca479f81f106cd0db6058860900ee506436b817d1eca1ba4a8b83da82fb18240bb80772afe506436d86d7016241fc0159469034245f403c817d1122223c8ae94f706da23343d387a50b0653e21b6d10506523cfc1c384e103ee1eb20bed419290605dc03b917d034251a430494190db61b5c058907f005605840be88cd1fee1e9c3d290331e5a39748f494f882fb50649eb817707c24a5c05b86090c6e197403b917d034251a4abf86d70ade02c483f89c306da1b742bf807f00ce079415d803d15b62da464a8c771906327c62c8c1d17222fac6468025138a360c5388e9d0dee05f21b6c6090db60584058938d127905dea0c80b100ee41fc01589c30c1205dc286850906da38644b283bb089e1b5c370870d26ea0c7470b8fcd28c224e2227c9652a2e3d942fa8e17118a0c7443e43bb8ab241fa1b6c07702ee142427f850d283241fc4e180b10c120eeca5e836d2a2e224444786d70dc24cec0c0870d1f9a4ef47ac946123be113c73b827504860e1a227c04515b10db61dd80b120fe270ca0c836d0dc6113c79a893c889f05dc1b6862f0e1a0eeca5e807709fe1434a0c80b120fe270c304893d28c2077c2278a1d2925113e304948b1b2246821b6c177077641fc4e180770162506430486d70db63d940a286e9089e546422b94e3007a0db463b444f80ee05dc1dd94bd1d310eee03b817709fe506483f80b10c120eeca8b8891111e1b5c370878326ea0584a4d9044877750649eb821f81621e320bbd41920fe18240bb821f089e259488a888f07761c34384901da38e56c21ddd07f0c121b6c1dd81b12039445683f896512693d669c995b0889f113c9f687090e1a087c0bb941920fe01dc05886091cee3d6449e888f2b62509c82cc6891ccd3d6610f93ed0dc6113c058907f13863cd622b803d1c1731dc5e78c05193e30745c88e0b25aa452a73bc0b110f750642c8444fa7da1c249ba870d043e5064058807720fe00ac304844f10ee445443d92350f4a477a227c0770d464fb4384870d043e05dca0c80b120fe00ac4e18609089e42bc73b95b1091a24f449c88af25124ef273bc5f50ada287602293bc889f01dc351821f02ee5064058907f0056270c304844f111e4ef4022856d115e39dc49c444f80ee087c0bb9419016241fc01589c30c123d649de91cd089e06c4369caf70dc1113ea0c893c86db30742d591371721087ea0c907f043e15641b6421f816241fc03b802b0c1246d436987db1b9e4dd4384821f0f4a2874934436d816241fca0c844f26ea526c1b68591a2b24412227c177283202c483f89c30c121b5c36d8ce902c22d5c22795d50bb2019445080110b22293e15a819c889f01dc83f80b1005650640bb844f0d120f6e9eb910486db5064058807720fe00ac30486a3149e0db40b0848907b61b8449c8af7115e158a527c78302c60b94370436da83241fc03b80b1005605dc351844f26ea526c38686e3138618241b643db891224f21b6c6a303be16442fa856d008a0db437483db016e045409e436d807a0db22c8c0132089113e30486d70db633a40b08b5705ca00442c8803b1cba17e480042e58bea113a0bbc0b120fe270ca0c8077005618240428081112238649f686e30e1a4dd452792ab27de005c79a90dd028a50bc8d082e510ee1f6c0ff822520b2236cab281771525456603b868922b146860ef86a323414fbe52793ed0e121c340408085283202c483f802b0c1242ac2c884e1119a02c403b907f005622449f680812832182452790ab0e1a059457b92ab1c32270c9de91cd021a34f488251cd8d464732527d07f283251fa1b6cbcf193e454460e8a4f06d94fb6a0c86d300ed4ef601e9151179e30146418c1d191a2d2c5d8539f84521f6a9cec2f707fd0b9601e8c05193e454417253618916091c1998386a56f04f456c804507b535661df80451ab146869f683db0279145659a91a116610c5618a8514a51301148f9526ba4464d8291ac6a319654606041858b215545760588161097712ec88d50a3900a4e727ecc48b251128360538a0c95ef175426c90dc93230f447ec458380c6160c03d81648da71824a8286d29307088491a48df890e550a357c48902c247b2012c1c9072a009225dc8df14f512e6a678f8726c10de62d1859d0edd0c6e25c84bb24d501de03b941920fe22241bc898306350de603b907f1112506495b431b80ee41fc444941906f2051c18d87a310aa420c851883b0faa23241778824863702c401e8077283241fc1098c9f11120de460281470c12320c35780831e524604371870d26ea1c245e78e0b1b0e17fc54988c5119227ec4b2831b183a1b3e82b8bb08d5f02c401e8077283241fc1098c9f11120de460281470d5e1b8c38693750e12361c57b858b132220f45e782932b164b8422b86ce95ef457488d46af80ee506457b8379807a506403b80b1277a1abc39f83792463590c88d51818c12020c794870d26ea1c246c390cb0bfe232416682d705aa33544be807a9323432c30480850b16264403f883d2062) (ReplayFast.packedGroup 6 0x946238213193e1bcc30782f50a52175464c95e518661b84646958b0cba4d7c90c82691905057e01e8c95034200946238c77284e183c17a821f2236160c7ca888106da2fac5b9810b1a7a195464681471136562ca5a8c1d0806320c2c885270a96437413a87db02be57fc5434403804a084c01e8c77188e327c37981a1180a365c54b8a5d152a29cc207819716d22c8ca13860f043e4d7c6858d0d18660a642b7862f0dae1b845c889ad02aa072403387790b2a1704666436da84e087c17a803d2236160c7ca8c77004a311c1098c9f0de60684602836d1a7a04045c8889b2b1630745928d9686db00f40d08c05284e087c17a911b0b063e5463b8025188e084c64f86f30c1e226cac58c1d1b2e103c22c8a8d13320f9c0a286d2842700f410f8213007a087c1b68cf919310fe64eb949686db00f410f942705ea446c2c192fb1931068601e821f03424f5c1b6888f19310db610f82f5034200f421984ab0806562c1b641a1807a0bd410f86e903420fe436d923087f3068401e86e9284e431cac58403111e0fe47ca436d843e3d0417a889a83431ba401e942705ea00940d092311126162c6c992e128f6343c0ad816307f61b2c52f41a1807a320c63b8025188e1ba464f86f3284e183c10f9151218e562c20180830342194c32e8c8d1cc230cc1b69341002a1aba0d0cc830a52323461987e90341100e01e94270c1e0bd410f80250806446a374c03d05ea087c21946dd82c24372134c21f267e3e5423d860f028e020c17a80250a52175429585cf21561b5c370933b298e26b4720815910ee23243ed832104f209a41c146db9126420c7a043f98c1e087c1fc87110b0e1aba365cd8719a91abe17a821f004a01fc67489ad056a1d0c7c78e6c8cfb4cfca458f948ceb19f45c08675170d18be08092788b233d346ee87d28b07183c0da81b10da634f22bfc00f0e0d100e0b0840300324372109c2131931156e6a389f92c6a18822acc93d230624e22a7c9651b5512ee11d826489570dac24292e10e0a29ea208ccd7000e3a244e88297082205441f4445381a25742227cc4525f633e42469548886732644ab96492bb5080e19480ff04050f6e61984f519050eee61e8cc318dd0bd60128093007a58ac17a821f0776122c3c643bb927224f4448898086db005c1b642f5807a087c17a8c9886db149c9a0431199b2089403342f5912233da172c88923f10b6626084c7270e4efc16f818b08a501de4ad847d086201dc490421f804a024ca4e41a198ee30cc64f915109ea55b464a4181807a30720bed5411781059601e8c04816324848d6891c80ef33743658cfe8057188c61e402580ee41fc012874512c647f2012d07f004a2224015893f0302059449a402ba0fe009444480b10056087c38693751b0e06844b2817c8343087c9ba907f004a22243868d87219653cca0c807729a2182416c81a100f6542419780d9016a06d449e42d9843e4dd483f802511121c346c390cb29e61b8c0c09419016201dc4e182d9034201ec01e893d08ae06ac24690b31c161a8c06992b683430094058807720fe00aca0c8181043e22249ba870d1b0e0b9486594f30c12446c0078f9b03410b962fa858b05e90b6683f888901621cfc435421f8c12009466480b10302506483f88891e52446c7eb8e110022401c01d8d3d03432374a024181804a506483f88892556087a0bec31d118d05ee765910482cb1d6c3ac907f138602c47bb4025816241fc4e18025129e24fc0b28e150f1905dea39958a82cb41fc4e180b1004a253c3ac875b2b160594448947282cb1d6c3ac907f138602c44a7893f2b1624dc23e9472804b41fc4e1807701621824015941902ee009470c896502ca143427f850907764efc22786d70dc21c349ba831d1c2e3d640c0817b09890596a0c907f004a259470c8177016201dc01586090342506c0b293750e120c7470b901d087a0cac23a86af155613120b2d41920fe00944b28e1500ee05dca0d9159034202c401586090dae1b6c7c8816529ee05f49df894882fb17e42d7958d119e159c18f804682cb01dca0d907f12ca386423a842b02c2379c49d84c516ae011c44788b305b100960bb9419016201dc83f802b0c1205f438693750e12009428684ff0c6a059417283291e7e49acb0583112a2e223c3d6933b214e59fa188d07f00ee1824955893d119251842fa95b085cb50640588591283205dc0be870d26ea1c2403b802509fe18d40b280b120fe182417295171122223c370933b03022b642a7933d22090b96a0c817702fa1c349ba870900ee009427f863502ca5154a0c817702fa1c349ba870900ee009427f863502ca02c483f802b0c120b94a30893c85cb182427f8d9121ba18d438493750e1a077c7a295b115b249ac188855b1191059683f807701620cac21a949b150610cc3578363044608740b181df07ba00d401b8ad8804b05f49ba870d02ee02c483f802b004a21dc9cf4025804a01dc0bb941b02fa1c249ba870d283202c483f802b0c120db479f81651122223cad8848d127222bc17290591e590b962b185670c62011c11194d682cb1c24386907f00ee1824955893d091a56c4b22870d0c12402c2fa941b0e124dd4855816523be2bdc172821d0ace18c4a6b804686db02c403b8177283621ea012c07702ee506c0be870926ea5064058907f0056)) (q (ReplayFast.packedGroup 6 0x1c742dc80850fda3c1424a40e3901a297c40189c302120c949d891ab00c61c740718eaa864b181c3458803101a463453d8a5f1386042c53888f312d625b44aa893f135a1cb48098767010a0c9431c871d122a144c94c8cbb19b62a42192c1090092038c03180610a264a64192801904620a1c1bd88d695233274089949111c22e2caa68c7117922ffc4958aa1229529ee8bd870b2281297e345860714bd29c63458607152235e447e91af10060f341e089a31386297e8e28d1493871a2c30389c3143b020c0db8ddd2761270e996810d0c72005c38e8512935b20244b48d789347181c31d932b0146005c68a95530cad2646352860d196523763528143027e18fc0c69246919b501c29a81471896321c52088dd193a233463d89a3041e26424d1ca41190e312c29a814711ba32744668c7b14ca34747188991976a25263128621018a1bcc5ca92f5194523364668c9c91bb3274625867318f6233629a8147190e32446258a4114ca1fa468e820f176a230c5ca80c50cf61892463c103285523066fc8c9c90fb08a4033487b86724ae2435c63b0c0e425a3d6c50d0d42457c31f88d1016e1f5c0ff83488f0727ec7318c4a8ed3389418580c113111d8e4bb8dac8397072c623475b91aa1844aff83608eab3d4c6358c790dca312233cd14f185219ec5c345559262423a292cbc718c231bc27ec6e51e5d12f62aa804a8637247c48e84391b190c4e91193a083a725549c441cd936e3f22092c1b70eb100e63c1803881fb13f400985250f5900e607e83d1008a04fc70981d3132203440e68039062619e418d84bd024a47cc2b4969b0b62529c03344bd81fa01141e8813f01a200e44c881cd062619e418d875500750c6e32c852704950c4e01c80fd1bfe021407e8991039a0f440229427101a5a2c7d3831b097a4e645814039808a00e4189904a807303f44c881cd008a0f4409f80d11c261d6433c8ce5008a0f4407e8991039a19e470987590eb600e233cc2190cf2004201cc04507a203f409f80d101be00e44a0921f1f5e3a7a3adc7590c22195a3acc763004a1da23aac013156e49f2328c5bb0e4512fe3ae865283a70f4406d81d31f9503f607e8313901a202c8634125901a509a07ec0fd020203fc93e40fd8f0604943ad8da701fa401c294942681fb1e0c3ad83d1008a0c4c73a828f043209143aa80fd0a4e193c3288f9a824b1e0c1e8804501be034406d81250eb254a425f85690a4a149c8038115062634fa3acc01904323e8c70380110eb214a474f44bfaa5213f49df8067063212fa3d6c5ef0acd1e0e34b86ad284d12fe3c1828f097e0df41274783810a0204189828f00ea12fa3adc3d1008a3f2c2b5856903a616c49df857300cd1d56127808501021d523acc037022a0864121828c8eab14cc3a2c01702291d0e184845b23211cfe2e985df0f3d1c163828707202a1cae07083b71bb652241b187cf032618fa383c61b0db6388a382c61b11aa0ca49ea8bef0a0e3fbc4758e228dd30f2482146db91ce3242368c3b72bad151e07083cf0d4a4dbc0a1401d9486351c5158a590a8e00743bc46cb888225b448f46af92d6247c48e87191f0d19f64ba8c9c8c5f5a2c9d686a70d2a024c6258c7b18ba4344636459598422e546e196068b230cac1b1924b01c20b7403345878f4621742c385dd113a26d4a9045878f4626d441c45838d1a32da2bfc8d52201156646a874b1b0112ae6b28e91225d12761cf841f0dda39ea0ddc92d125e06ea219c025108207e481892fd010a02049c844038ca6195c3ae875f015a00dc803889516b50f6e449852c875b1e8c7bc87d90452088498585ad00cd0db6a2c83ac853b00949e14275853a208a0bdc025289d051e625960d190d01de1ed8c46804b0094049803d028e01dc3a2817b04ea24d217ac3951721087e44a92aa82f7051c0bd803d25c632620bdc03d02f601dc3a2911b028e087c2c18fb8843f00f40bd911b028e0bd48824213890a24e20bdc0770e8a051ca138177a9d23ee20a3d38100ef00940498077028e24fc0bd88952b3e05da0bdc077028e24fc0bd9153043e568a0bdc077028e24fc36887590eb6394c1094177828e24fc0bd8077828e24fc01280770c1e1d5449a89390602160c2bf933f25c6024c23a920880ef00940498077028e24fc8a9894f220a0bd415192e302ed09a60e688c0843f051c3ac875b1eed01de012809304d20db466f814704d20db478c8759127e11ec49b889b00ee087a1b6c147127e0bd490492e30546084a17ac75b1f110a8e448954e84d300940499104843f00944d14213a236500ca994147804a024c0a341a197f64c945dc4159a98a55aa0a3d427043e084c0a382f5007a06840ac911b04d234f40da836c82b3183c012808325c2224c2c58d93199246040ac89ad0e560a8c9834269807a09a417a911b284e051c246836d9f2a09d64448c9884d30bd401e911b028e31dc0128c470426327c37981a1180a509c307821f17d6431cac588891e5230742ac8b371b2e14b454c862f132e41445c8415f818a3a120a3c03d18ee00946238213193e1bcc0d08c05284e0bd410f815f267e3e5422b82691a7a4cf42c381471932562c60e867d1b2e103c24e810306ea0df454c8a5f1722382c4cb81c916be12841d48305176208641444269a84e087c0d0815f267e3e5401e8c9518ee) (ReplayFast.packedGroup 6 0x92c195843711ea23c435083610b2201240f68f0b10c60ad417b828e8cdf12f416781591e0a25a44aa896d12d610dc92c866f0b2216e491793888cdf0cac20281b1076e48dc47988f5092e0214a80866f0c16181c30491f32212333c31f466f8c6e18e42dc8896859f056478284bd12aa10dc0328d2d0b21056625e895504960cac21b891514f22aa40ac8db1059e34b41b0415982b207b416789531496064433783630f4a23cc93b87d29497254c072806706c61e1c2db88f3276d12f621b8921149612f453cc70b0125292e21b891f124216ec1fc832b002a19bc7ad806723d602949b1466f80c206443c344bd886e247c49085bb07f20cac55482d31b62019c0ac819103da1e1a125c32b086e0f3c90d836106c6024c06d80d10cde0b3c033824b123e16ec490424b865610dc1e7836301a20d8490d809301b619bc0f682cf12d6255425e824b1efd282e19581670c96125c6d1495380fe01f403d800e84970cac1e7836301a2036c90d80930d32254c03f807b0ece092a4a9c32b0c22235c59987a90202059c2ae466f865610dc337488392aa461225ec43712d625b419583cf06c20d8c06881d32d321a641e78f231282040c14084bd0eb6195a39ec32b086e0d841b18b171e160384337d38b24b1197e1958437079a4e64a8183630b220364070886323d6059c04081b1056a49621fcc32b086e247c4908d331b1e21cc0c394c5044215721c2c9611d6a3b241afd1c9001d09de0e486810ef10716b4c86991e4625040818277097a19620dfc74b02ed069642e87a322ad02560e2830c806b1b946a7401b801e51f2009c31f10163e12008c14b037e117439e80f507f20692007c011001e004c01a801a81130ef46b44035806a3d1c8cf40599012357a01dc6a10ec500d68038059006a0ef41c2847b294900d60078011002600d4a5d868b1f2900d632f90d90112401c02c8d25224a004c008800f151200d44b489751d524c5ca9940358022004c0078a89012a2a9c1e0900700b23494892865f21b2031433794050126349c0088013001e2a2488e900700b2349489280350076292c1af95bb0ff6097c9168767110519be0088013001e2a2404a88e31509025680380591a4a4494044865f21b20e7c01a80130022003c012895d2b7a2d4c04a8a0b250e29e41a589528cbf0f0c553895d012a43944a94035a00e004c0088059001e51f432f8417006a4364337907d078659841c2895d12ee0cc424a466f801e0044009865d0cbe3e5496d4035882e003c00880130cba51f432f8f95280a00ec01a866f0cd6292c7019532954f004c008800f2cc20cc46dd465fa8fa19740088013001e00ec01a8a89154e501432f86612a66292c00d8e03900e47d2553c0130cba003c008824b082e380ca518aa69c07004c32e800f002251f4701860f049654cc3b3867312ba349c5254f958c0e380a7c8c8671d613e3e47e88ff101225fa79ec5db0a523cf27c4c63b0b6e3aaa7bbc6a51309345e0db810f21d6345a7b2c1930e513d6662586f319453d1619493589e8330dc5de8c0b0c362dfc0498c270dca1ccc7974f359d4e1942794c0c30c45050e34583cf0a8e037c705813f028625b49134f23879e0ca477a90a103563f7278bc8e118d93c364708c629dd7089c3e880470ad93a7e8f9808320963a663cb879f1cf706340ed4e778c46312a73ac71514ce41244924e6d87823f92442c579110a207a716d22303261ea47164e5da446064c3d487d91c5b16dc2698e2d00cd394e30585070c7a488c3ec4e17804a2f7c6088c6718ca222494d45c796a200945b840038006027c9e286bf0b8e15f2709c7390e5e2fbc0128bde8aff181c7f6876511ae203c7018507075a15fa705c6070d4a151c41883a724ce381e2db87269bff1a748d44de780c21c9a6e1cca30e6631aa6d5d5d31831364660a8b892c2a4f6a6c0c4571b4535ee01f877314b6271c65e95c70245351681e8ca29a7f313c62d86e7189934f658980a322e5343e5ef88eb189928ee51d85c299ff23945ef4cf7987a0eec33c862099cb31ec66fc8e517c133565eb88e5184133361958969241610dc48f8d53298a061c78b4cc997ae49945f64b0fa1d22c3ca894cc397e225146034cbba0822fb2659d02119452dce6308c6b108a31925add09d0c4a2d5e61a84f519092d1e072819112492cde5ef846518212c0e5c18c4f1db2303a57bcc5b128a303a56cc40f121d097e4ba825e957b238c6274aab90123512550c74b0f2d2a4652f8ddd01064cb22c1c3c3215e2d1c08185830666176c249966294f747b4786840094e323945f0873317bd0dee345860706f602dc31c86e32aca29ec54c437b86f6285c47289fb176e2f5c7918bd481c7038c53889550d1623fc1e089ad28a129ee4cb837b91ca0dea4e1ca1d26590dee5f08bb716f22f5c59d8bd481c729c44b5896d12aa1a2c303880d11e6038c1bd8103215e160c52f85db1fde383c90987671dea124c13b838486f72554a2643258dc648ba152c3370549038e538880d12aa1a2c071922f134636c448c82232a5e5132071ca7111e620344018a5f1386038c19483251b622464a8143258d16181c538895512da200c40688f314be042408583250ca60ca44b58eab01c20dec7c3950300cd0dee19485b90a0600a478296610ece1fb40428d7a864b46ac2688ddd0076))) (q (q (ReplayFast.packedGroup 6 0x24c390804312aa25a49e1447598623dd464040f3880a0ffc0d8849681df25a44aa88e51939010e23a80930e4203943718f050a4a59dc43687c31566024c371872101ca11d4782852510da2024b3b825119aa4a4c80680ef17be2edc5bc8a632b92031436481c91ae628f45238d470d6227544d98a590a6a23140918771008626745f340ef8dc6024c39080e5201a4a4c1f0919d11d631345e08b8323f603140e48f2f147a291c72289d5136635846b98f1f0246107435880ef01e614d4021899b139e053c35f499d933a28dc35e85970af217aa462c8571112247c46285f927093356049872125ea1492559c0930dc61c8407284751e0a14944369677094d21b6b3b834b282a202447c865d11f60e241a58ab31dc659dc6728cd514c63a6c6899547129603140e48c6d186e47ec5218a471a8e339c4d98d6114b2048c4f787710a7614fc204886d123d298e5db8b791fe62fba292d4a92c9a31d4049872127ee2acc6228a631dc652a4782847501ca1b8c7c6852517d222dc7d34525a99a14947cd8f408a4b2e242928c149f373e6c5e64fa784260a2c5524f9b89ea2e3c60d80c5039248fc3144f959d4e247a74dc8e51d353e165e18c1118be3cbc5c24f0581261c847828c3d18761ccc3978c4b18720d2c6224f058e5a024c3908f05126a084c49c83010912006c67c94aa9ee72de44748b8a9e0b024c39080e520aa298c7828c6d18f62f4c5598b951e8f47ec788ca471ac21b8c5ca8c9d2cee2fbc4f78409123e210c7718c3710ce321c7308c909e0b024c78287331e2229c2531cee30cba298c33c4f11a4ba31d2782ca711dfb49746334ee3901a35ba766ce611c7d11d6049872112da3ea42dd843127a611d4237944c9c2347ec5e6470d8e1a024a6afc69d1abe18e488080d781ae01ea051cd15283a18ec051932a99d33844674807a9d7b0edc7d182271d260ca492a8ddb021e191479f4ea9a58a2a3a749c329076e495404081b504924c4a73dc69911ee1a2cad28329025e49543e786452175383eac281dc9c0719ec84e862109e2030c05e92ca9bbf02dc1ac916f0c4536ee158955a9b3f11fc23e801a9b03258c9204d758c1a182c03d88d10a1a428a6b4c4ff0ac5357e99393e49aab1f543e982290a1e019a33ac67529f9353e16e822c9a3f235468f46858d0a2e44623867b186521fe16e887e99df1ccc61e4b5380462b2a599cc9b18ce31144e5d09d0dda272a30bca410c463112239c47307fd185630b861500f521e60dc8f7280ff3a9c85c887880fb25b46ba407b80f601fc03e801a82ab055436f4b17841e0e3476b8d41216d2aa61ea869912012a9e5c18ba3184a30e40058c5095432584502466b98ce315c5e68b8f18ea326c335872f03921b9c77e4a9d876a428254dcaa11ace1d2c38b810b25a51a6e34d91069513258c3a5893a950b39ec3cb4a57984200946084a4b93aa2a324fac045215a040c76681ad1e2125f63af875d003525ce4718c0e92a7200c9794871a8e2257c75a882f80361d3c75e431b91ce2f720bbc31b275e1d2c0bb8973291657049aa471b8ff62fa218dc31b1b1e1c6c21d89208f8f257c47c473d8d223dfa37fcbad07822f9a36ac8e9182d1b4634891b68cdf398c4f78bd68cbf19ec27a8e928c5f23a461645b5891a006a25ec33d08160d0425e953d0da915766088ba520ae318225ed5c3187d12e641e8ae7119613842fb858e8967522c49b85df127110de0b681e103290b4e1e48d548497195434a8f4c81cb12f44aa89692c0a03920acc4f516fd039616780e5097a25a44aa896d12d624fc125832b086e12cc30981590b6a37b460b8b8b192231046388c630226072433b86e50e661dcc52c8a5713b22a6c35f892b028a36020acc4b3065603941678015097a25544b5893f049610dc8ad8159097202dc71d80d5080a0b4c2ae8ae31e0a2e2c6488c4118e2318c37181c90cee1ccc37f42d380ca0b4c3918f0489730b3c0728015097a25ac19584370f0e01940308723097105660ac80e50c260b3c25e895512da25ac195843701b225f434580e3092653947858497080a021405592a6896712f44b484b318ad16e61db83628b6b039425e832b086e183406c897d06c608a447a8db10c7112ce25e896b12aa0b3c82a80e5127e092c195843722b6238c63d8c6d172a072433584b318961b94475877317de296c1db8a4119dd12ce06c86d106c50b3e0728017002a12f44aa896d0126182453c8ce91dc651a47de90be82b3039400a832b086e367c05284b30f0d039625e896912aa25ac49f824b065610dc0ac8f05059e024c2da85b906c20d8c05b80e51c76018c75384051b4620b441482b1105e3c2c4a9865f0906295466d861109b64a4c3b085e10bc6181462b88e3189631ec636862f0dca377a32fc8d70c222a222dcc4bd12aa34b22dac5b502b23c14439885d086e0b3c25e8955049638ec2ae8d2d2b4916d619581591e0a12f44b489f504421f1c4a988d70c224fda167c1591e0a12f421b82cf1b1e21c4070859113ea23d43e8863e859f0b3c0ac8f05097a25a419584370cde292c54285b500ce21e407082b10f0d16d625e824b0b7216d4707865f008e1cf4479856c950b12f4782896912aa2a1443c85b9245e383c32f873d11e6376c544cc9d1916239cab44a8595c6218c0709322949712f44b4896d153a) (ReplayFast.packedGroup 6 0x2f4c63d8c4b028e581c6a689488e3325a492e89ad24f9155e4b4925d1f01025e04b8f9b25f512b616d886f10ae09e44b48d5b1b622b3c4538557069624dc49a8ed911f612b417987590642010c92e84b28aaf4e2416d886f1b6209e442b8d5b12d2349c47d88f90aae1a6443683bd1bf21c62436c96911f21a6432e855711f60b6c4378db119ba09e442b8d5b0dc63c4471f8a7110d938fe4b488f90d32155c47d8e3f07b129c61e08a709e2325a4693827917a631ec6258c6d172a3d1c1f94acf85b621bc6d88cdd04f2215c6ad86e312d223ec47c865d0aae2b3c97a83c11bf240b47bf869510da29c45e98c7b1896051c7888948a05b2b3c4b488fb07823e0276cc937037224d2567c55712d223ec13c82db10ae21bc6ad8ed9069640b4824950b159e341e00d87591122341a567c86f1b62215c6a9818d030e33746ad92230dc6210c26283d91b92123497d89370e5a22045678f4b20a62fd46a8d05317722e6c5fd8bf916f63fa46a891faa0a7239c5aecbc117462d2c6074acf959e2d7458c8c6319122ffc7df8a6f13ed131623f84c4a09325a476c834b11f223ec16d886f1b6209e442b8d5b0d620f0c7c0502d9fa233e276cd44d1c7f0b6c42b82790aae25a447c886f1b62356c83392451e9d36867978b8a9a9f2df45ce800b181504160dc8936806f041401b4d17982a252c9a44867973a2e5c5cd8b751742117c4a591668f171a543208bc5174e30a471f8c131cb22fea38cc71911ca0fca38ccbb717c62e645f090d717b21db45ed455792d223ec1db84b79f02513224cc3cd06c50b6e4b4891d123e064c47c82db00ce338416b88cf0f163f3c350901d004a0ff216dc96911f6064c03284990e321c742d984b71502010c452844a84f325a43fd886705b623ec48e891f03260b5c25b80670b6e16cc7a1827915010b6e43387fb12d2233c47c891d123e1e2c24c81931f9e019c2ab82db1e85344e5e28bbb1a263b624c9c961132522ce9aa8063031a464a3c4c08120591e1619483811b421dfe0d48e0e862f0ca423d837f062e3e6c49d888f1ce609240e881eb098e508409788b30e261e7218bc47b1ada0ca418b8e1914fa44ec260874b0f121e140c5877f20c2345c43b8d4f22413e561518f94a08b0c5c23e84c6975b2eb44228ba89b1b363422191d494fb0c5c53e4f959c2a51c4822415982b22e02357cf3f043e3c14a8346519242194448f444988923e5203fc07f0d5d41163a7801aa0873b247658f719ee2006a0bbc9550da21a447e5880102ed39765e0905d0e7200945e946198c323972820c6910f8d40f647f88fb0d2225fa819c0db22452d1e00c87a72b9d0d761ae8b46a0633c943b2502183721d627fec8031d7537c63df8f3e917311046a9886f117237c47fe501d923a424c48f500b8f4e08aa803c321119134ce196832f00f521ce447801a8c3b21cc22384491b1e1872439c95910e518766c6861c87f30cbc06a836680130fe442e92011a6600240c983ac90e7247c49088731b193fde06a807a9f371d3c7cd4ff39e4a1c427eec9551faf24e449b957d1f9b177c3ac46afac020edc71e86af2a3604bc3e688129f97257c7dc86910e96123447e927b06ea342668486589f931fec71e444fa4c20a8c00d8751089d3ef64b68fea9f5f21546224da39f5e03540ab83631b4606541e4936c9f5f0f3c9e44fa98f462154844455f900658a47f287d70abe01227d3c1890647130c26482f3064539763d1885d1a6624740c9806705b639748bb48638f4620fcac88aef270a010c899461990c6247468185b7034902a640680932bda0edca44812f015236d430c4f9b8ea2006a19cc33900f53cf634e8d229e3f20241e0953511fd38ee3508dd69bd31e8c3e987d52b222bbc6eacad10bb220ea656c85519392cfe7ce81850961282e47f88fd100e25fa454c8ab11521e840d687969117222c446801a838b0ca41e190a1128237540e2498792d658023a0c6ed18cd13b634a8f050ca911c64c384ed131110ae19584048497105456f40f391a220ec2ec883e819b03cc215832b010a0abc32583ff09020c04066824b06ce0d8c24b914711ae11c41168d4f0f521a2c03290530126163a24bc8d10c22183c239c83b108216bc2c74471810a0cac8a388d70cae08b46a787a9167e01942c7905284970cac32582af07fe12040668487010202940c18e3b1416181c34590051a2a1d048a38cac81e70cac079836106c63c2c1ff8405036211c400d40f388560cac1db80f31e160ac41b38f0511ae1ea403d9529014a1004239801b0372092c43c44738106125c3ae8ec911ea1952079c3ff080a03cc0d880cd00361d744498ec911ea195432c88d10baa2102238c0a5030638ec0b386070d161d4caf6933288570cac6f4842b07923c2c1b183ff08e610142378471003602940c18e3b019a059c303868b1e7a195a782c6130c2201ea74dc6791a4e4a4a719c41f250533961dc8d9c86b310d41ac86390b6e18ea501c4811405335606e81930c712ace9c289690e3a482a531c6a5079e037c09f4a378106021424a499d8dca31b2462d6791189266e34a8f7e918b246c9c447718c8249f203fc809079a01fc3a787512c46003a03fc6af0d56579c93d89392996224c2e98ea7242a4944911871900fd1b2652d8a591482360c5ad8e332581149648d80488087)) (q (ReplayFast.packedGroup 6 0x93e3d38818846f12b422780e3100608dca26895511f609ac65c87a7049e5864b0444ad80225a244aa93c2889f3ef4401844528c600441e0891b00920a3c9f582f322762b5403d4445802252aa1fed19d0fce2eea1d8c80328c65a4c1e6852486bb0044622434b802231d213cc93f00221b9444187331e5e306a11bcee312aa2312101cb8b18c631c48fd8bc882fb004460d40f18af24e0a008c0111a5612dc4b4817d188203c4872953681e305f410180f11012310440384b712d2004469b88e118960ff422786b0840712dc00883bd12d234dc25680f1101209e41d88723088222e4492898f040616549868d25263a04a41ae4011896e05f44b480110c820d2c11b8dbd0d16539c711423792d212dc00890e5069605f40788807101209e411b844518822e2c60b8bff2ade2f24648868b13f2268c50a8a5f16760424085855718e1111611b8969096e0044872834b02fa03c440388090fca09e4af7868b13461394af984450a3d1ee65bd868117f5147e4708bb4888b11141078b42888b23846108bd31812350c82b4267938e048211bc969096e0044872834b02fa03c4403880904f225bc222946d189500460be8011088a54e2008d37d02fa54e425680110e31025e4738c4c8023232c3918969096e41f407888090fca09e49c482a3012e1cf4ada93890022239c6078abf169a2c245d18b8316ba313c1d4803f20ae083c4218681039227f44ff8eb119ce279c6d78db10f7243e47248e2502420aec2798237013a0304668401197562e2c60b8c532ade31c401f820f002227f44fb872f19ce279c51589d50f72099c28f914509e60c248124097a4c216d404b486f91c22fba391c969274d05f60be87228cbf197c5ba478b98fa1e2c616478f87020dfc80180150491080e3c78d8c82fb05f4078880912d20d2cae68f812bce4a6c7ca92a5111e04920bec723069649f439180f112d20a8c0be92dd19f216d20bec72312d20a8c101817d12920d2c30d80f1100e202413c8f9b0d6236f433688e7056d080e0be87230696186c0788807101209e46668a39056d05f6391896902fa21bc25b417d92921c8c1a580f1100e202413c82030cda239c628817d17ed252e48f8dc1203919b65e48c7d182e2eac3368bfe84071c8c1a5861b040649f24a4c7230696232e07888070d9b30b44738c24840725a45089397079e1b341a584ad01e2202419482a3278e0c8480e85b31196223c68394cb040521be10983c3066212141c081b727951c8e07888070e4657c461647238c361c8c078880904f225a44379389289a0edc6de8329025e48948b981f103d63494453c64511ad21be39189691dbe4e22436c9731841219ea068c868e47186c0788807101209e44b4944d271243941f9940d12d251349c490e501e22024391878b97922eac0058b8a8e4709e407888071012186c4b4944d2712439447083f28e33313438ac8e718c5168e6778c3a8b2b0194030872328490d761d8832911720d746a545578e2a299c73a928f237513f64708c5282fb05f460744ad92d23d8404942db85b62f7a222c969156635c2208cbdf05c323a463142db98c2309c5d28bc3170a2c5c61d42b7954e2f0212ad1fb170503c64b482db1aa612b490593971242111447c871905c21a5400686ad01e2249c83688e317822fdc6278b831c8a487460740f58dca490a078c2b712d212b49cb88fb05b6354c490844511f20b84356800d0d2a1c6432e83890812482c0b78857108609e407880252b6a03d45be8c1317762e746068c11041e00d207ac0f517ea35445ff40f581ea414c5e440f5897a27fc6ab80f516ea2e945d391fb174103d65a5820f18e2318c5c58035188103c65708b2916e22f4c6438c7b18ba325c6048b9518422ed462590792c0e083c2ca91f70f0603140e485a30dca27dc4ff80f101ea13bc50484111b5e395c14d812304aa26a2170c71912d223e447d82b705b6354c2568921088a4e5c17084fd0d320f0c93e44fd84f225a41ec83fd0d620fcc9308097054616d21fec2790d220d2c72f42e18e3225a447d838911f20adc16d8d53095a24842228409272e482c4218279124e0ff443686910f161a641ec836b05c2345c43384fd16fa2eec3b68c0c89fb219c3fb855709fa2efa2abc94b09ea1ed45358d61132e155c7ef953d16f50b86611909912960b82436c96911f6249c43683c31efd21b64b488fb095a24842049397056e0b6c13c8719124e354c222920b108641a41c4886d11c63092436c86d10de44c476884fd9cb22fd21fec9270e3225a447d838911f20adc16d8d53095a24842228409272e482c4218279161e5564a7d906707fa1a4427e886d96ea2e845d19291172d13f6437845f17723b445fa43fda9f6556449386b10f16219c27e83fd10d913f627e886f96fa2eec0058c0c89fb1ccc22f894b17722fd427e8b7a90db304422f8bf88e330adc4b484ad11f60b6c6a98921088a23e4350868b0712210c13c95b50e322e8c4738baa8e334e5c38c873da1e22f0238cc9210812482c107937d06821c644fe8c0b19ce1fdc3db4719969639646164557978a2ee45b58bba816b02d403d42b792d249742ab88f90e7a25a492e855711f2266c16d8d5312d212b44908445241649742ab8b0f11f2197447d838925ea4e5c20482790e3221b44728bd717c22f544a582b690db) (ReplayFast.packedGroup 6 0x2b340ca8405061e07b43fd8cd8884329dc3aa8b3515e22ab45dd8b7717862f145df8bbd17a62f4433b87331a26296c52c8a411b06380c210890c924b04d449291cf289924966fc8241026a181c7a74923974e002c63748cb94961afa0acd14f216a18840ac8b88918b1e2c6204241826a1a4412091b1289922e6622867198ce30c45c78bcd180619ec9434491880e4dac1ff42418d2204d4303860f0c26184478288b921d61d343a4824104be1b4447f93e10ce22494248467187822312120c8b90e921d3400d90eb1e0a235433882411cd62312338c8b90e921d348758691026a181c30986111e0a232c3fd897507e62064a9f92810ce1232e45c87490e9a04d41a6813527c2006c87586070c1e184c3088f0511aa234440984911246232c492c3d9250254fa491c60f0c263c142ab8d8509624dac7ce48cba7c21244155892303fa232ca2481f4924757fc1c1944c919722847d09176918b04d4a2648b9826a076ca26488385b621ee39f85d315091d0616d81ab26a9076e0ed897512d62e3c49f87411935218e24f86ef19c627123a0c607188a306c3078bcd0e8203147998a931482188c2c3c67b18611246391945329d6094c4dd858709222a4c4fd8bcd083e398a391c27f16fa49bc5bb427f84fe0e8c1cf8b9c84ff2eec1d48b9683b71a4430881a10cb2042c13f82db002204d4303869111fa0f0447c861103421964085827f05b61fec1f9860f1e0a23440ed8061046652cc338c8e10cd9076e0ed89470f3e17ec39442dba6aa22cc0ed427f8d2204d416d827f0f2d161e3768f171e350b6e34881350c0e183c16d81db0f3e16cc1a6872885b706343cf827f8bee4f0a129cc0d16fa302c33d85ec834314b42e780831d3104d6303860f0c223c14129827f0b0e04d4348874b037e24d40d090a70bba1c8a0d0c74b26a642cca458670826b3c14307860704a609fc2c38457026a00440d090a7090a410c3ae894b126a210c440817d188a2f3433c870f18be31cc5fd82db2d2e27f44fb8a731332207c35d94968e4719641ba88fc8e1f319c5c78c032b8a16568fd8d4d1cc50b6e6098b8717f6102c06291db1cc502c679a80b08343111409acf050c1e181c129827f0b0e165439290a72886206432e8135101223ec1c481a10e1e1c8c5c58c6318822f249438bfe834317b443181a105b6323a431c9dd18910b6e9fd81a1a9b225440d0886318bd04d640c865d07b223ec3fd82db1b7219b439189dd29b204d40d08ffb12a2218e9438bc48cdb31043368c2c903323e479388fc8e4b1d7490645958c0e094c13f8457290a165439247e7a90a55ca392d4850c0e183c3f34587927e25544ae895f125e24c43aa85871526326cab293d70e49161e520895f12ba322c4aa87550b0e257c4ae893f08ae1656242942c895b303460990b516f909fe12986070c1e12b413f875d0b291f9e3aa8725148252a4ae447258eaa2a4c5e68c9b1e663b02391c7550e4509fe25682530c0e183c13f85958b2a24e2391c70f2aca2a4c52085868e1f307c5c98bed17a231e462495dd180d17b66068b7d1776406c608459592be25544ae8c9b0eaa24fc5e68c45171e03148888ec084ff12b41298f0511aa2344321875f003656bc2ca893711f223f481b827f07b116563a5860704a6183c39689550eaa326c5e68c45127e16546098b8717c2107c06287248b2b24fc5c78f2f1d81155e78282ad092d12b63098611095a1d7c3ae90eb2a7d12b612986070c1e235449c893f12aa25744af8755095a155c1c345259126225400d44ad9272257430382530c1e257c4aa8755127e24f446a84ad0bba14941c0855781da326c5e68595181a30f48a785568b2b19e460d8557ab963cca292c8f506ee1962256c61111aa14b4739810b26361962227c0b11e6a252a129c4b7089e2584303860f1e0a235446884ad0a4a190c3af875d11f23d5c00d87e507120f4c23e95cd126e40dc0ff8557170a318c61d8c2717862f7c1298ba48aaf2f3462286e50aae080c2c3c8e92b91155e5238d611dae3dca292c44f12c224d449c847f08fa006c4478be912c224e423f847d003624d444794a88a0b1b9423a44b792c2184c782947123ae1a443a59395263e3422256c4ad12fa573463a44ad92c224d449c8cf51b3d113e4b08d370c86579a1d6c99d18950d3600893c284f33d04611410d846e00443d1885d04f2043402d834d0c3225544b688f112d6113c1d68f050c22184c256944b0bda2bbc079883b0b1e227403185ad01020c040b384b1124512b63088f0510ba06945668e7d1c823704899444f90ba1e8c4da81a5238220e21d6c6530cae06dc80987670bae20e21a6c10d04f21e8c008800912aa23cc47885872b4a3c146f68f3f0ca6195c1979142821b2174008868b0c0e241c6f68955021a48bc4d18fef01ca0eb2086c7a30a0e297c0568abb066607e4086883f1076020455c427990ba08dc36890ef04f2113c345860711fe37b41a681ef141a21ec8bd8de8889f1e8c42e87d321de44d4a2580e522a909e63d1885d0fa643bc283850509a644d40728862846f200ca31823704f2184400c801712361a5429383c10ca6195c0db870e84f3038c0088c450022200c3688c7501c6004402d8c671006518c0088b8f1f7a004411b87a51006518c024844f179a09e4b4494aa889f200cb4983cd1e89)))) (q (q (q (ReplayFast.packedGroup 6 0x255483d405b9916016c474906317d1016e6459091191639fc9e183c3158a4f0c5048c1b0fca050c02d8c67188a326c37680a3186231d4a4286730f4239b4640847509ea29047898a9303fe4b047998409131e2f323d0c1030786012c9128f23285518063cd87a10e9e1802197c02518cd050e53394aa822b037c1e786a50096151c7808a63035226440a18115256a0cbc28792071d020d920a1c60702863b7a4c8ca63079e1a9478081a913220e9c08a4a6794f241f41e186a501464fcc62b8607020642b465b8a671fde176c29693c31eae1554909804b1de92a1606f8cfa94f3028c645909114e3040c52f4a678c0e32a48564a39a31a2cac6678838941b0e343f590b094130f547ab49a1829626824f3c02512be096a4b9c39312e5277e552848512be24e449b87510e9e39ca4e8c6bf0d7a05c42668cd09377248438f8f5a930f1a9447e4973841e02a23c8c95511f1050e1e7869924ce050c3c88f00901b374c1a040a99d5a3cca051d3c3007a326464588e711d2315c5f486952d16028c406897310862f34a768ddb1b7a0edc400895512be4894a238ff52bda18444c3955d090a02a24c3cf0b2bfe20ec4979312814700f464c8c8b11ce315c34a88e917d2181c4c3895f0e964104b008dbd0145261e64588e718ae181c01e8c9911d22fa434a968b175e00946338c75130e35e483e8d311b7a34dc0518c81179a306c3ae875f041e006c2458ecb133a326c055954f180639cc82b8ad513fa4cac67389ad89ca447a4cec6e71335261e63a8c8b11ce315c303803d193223a45f486952d162ebc0128c67127e25544b08c9b18361b9c4c387e511e620049128c8113362f344ce8a9314ca57b46498e55203207fc272898f245e3fbc1d38727008e16cc80094350a4e2a9466d81f700f526767d295ed288d266e20f8a011b9a2c2a4c3cc75004a319c01e8c9912aa326c3738961183624fc64588e718ae181c4748be90d2a5a2c5d78ddb11fe2f341c4841f14023a1454980b713f618ec585850d190125ce01e8c99188a20344b9895512c2257c64d9319183631d420f8a01262e2a4c5c789fb007a326464588e92c7a2fa45d7805d161632024b9c02518ce00f464c8695191623a447c88fd1dc62fa44008389175e43946408b8f041e00d463a8fcb2086511a406c02518ce00f464c8695101a23e477187e51002266c5d7480d807a3264622893f12aa25844af899d19364c6460d8c7515262a5c4fd8a5d101a2ebc4b99317083e2e3c5858c8100ba52aa4b9c03d19324fdc5e68987004a319c01e8c991fce25ca406c535004a319c01e8c99101a2f34b1e83cd1b4e2e3c48d865d039237f462b499b990231149d18c9d135a26745498a65133526b69fb803d19321a5464588e911fa2fa41db83c3179a395c5c7499d807a326449f895512be488464d499b99023ba49e193f7179a00f464c8973130f0edca55497392e62ebc6408bcd188a2b1463a86e506a230c434a94ed11fe23f43f2893f12aa322c64d88e912122fa45499225065229943db81ff2aba0d946a584851b690d4637284f50fee0d424b9cc81179a31141e6891b158a30c463a86e50ce63984645494981c62522406c02518ce30c47d28a93148225cc40688ff078252aa4b9c6ad0d422e3c8fd8c44912f18249ba86370c72277c284889692df037c924496b8d42282a4b4c68b155525263458d7911fe0f4c4bf4947970e0e3c5f042319d6e08c40328fce87fb0ff45bc8bb7073e2f5a492c68b0da1231e5f08e1317b9226e01387930d611b460128f7e8d07004464e42cf80220b3c02d464b80225142307c3cd19690b3e00880250e160b3c917929e859f0b3c3858025297a3aac9c442cf859e00440128c9d0c1e192c34591a68c1f00440128c9d0e161824352863722f6034c34186d100f6135c30746d18b0652aa341c02500224a7a325c70b0c121a0a307ccdb203d168e53c80931c3a248435293851eda3442187c48900350906202864b056902ae1988485042624dc2ef957d11364d6c17d819d080e10ec055816682ef0bf41264135826a09040bb88e9061d138e3fd8d72861f108409a8699022e0c3c5eb8bd9176e2fa46db8b9917c2181c5ed860f17be2fb4376841f04be25d43f287fb11fa2c6c27a820f23fe2a4c597891117de32ec3a58df2884304d478288d507861084702804a861f004463a898717d105de09a81771b6e322a0bbc135009631c4210830f00225144368801102ee204a187cc71061e2f245d5813500961084645860704be1f943fd8c41182e30b46478c7d17ca107c27144ad8e9624d2210c6990c0e184c1e188c6861f04d4120d0bd12ee25e463a4135848204d464e8241274509e67a9824fa58a3cca120c241026a181c8328f0503ca183c30888d511a200443aa892514ee10841278c13170e30f462f8c791e66031433c92c4849f0794008842114ee1d548a7824f181a2e0462585a31dfe3122127c1e50022108453b87552cde093c60f8b931b863cba127c1e500221084127873318224c5c5c2424f802229dc13c914f03ca10843aa8f85061e12b40ac91fb21fa18844ca8d8b1e661fec1278cb915d2139c5468a970e4607fc00389d514ba45d44e886bf0ee6070c0a7430f802229dc3908755147a351c52089d514b22a4c35e86bf0ee6559489e890d0ade05140de88430812) (ReplayFast.packedGroup 6 0x4894226816c839b039c06e812d10aa016c35840e790aa016c09680e710aa217420b8aa700560f6a09dcf252861039e20b80dd025a00ac5538f7910ba215409d84211e0a017440080e7090a2cfa073c61301ce011c3908843089a10dc04195010ada1394a428755193607345498a41188a31d486f86208277410c20b885d154e04b406e872100563de43d18cdb11ae4524226833500f604ec852880111e61e840b6c0e7086e0204246810b1d4904ee3e584d111fe0dcc32b40dd9ef21e8c09d80dd1ac6181c3458333066a3fbc2838aba81bb04ec096802b154e217442a87a301ba1a9421988d50c1a182c315807b08ea05b447888f707d624d449b90c3021e53bc2eb8485277105b603d812d00562a9c7bc885f10ba215442187a315421f5c39181ff03da05b464d4475912a224c853847515420f6a23ac8f111ee1e3c49c443381ba04ec0ea812d005621843d18cdb11ae452419a807b0a0e429447884331126209c2988a06886710cc49b85890c8d037642a812d10ba04ec20b802b154e03743e588ff07860f6a06ec13b082e0754025812d1ef211d406e83c311b911d609d841710aa04b40158aa710ba0f6a20bc9611a6d0fae040848d126e24f4479878e87b752143358c1a82db5214420858f0106175c0f093d7089a05b41ed86e3032a02dc1f586e7178a17945fd43eb978617945fc43dba90a326c5e691751805075602e88010d42143402390971c7504ee096802b154e3de442f88550f4604ec4b081d510022bfc350850d1c760f6485287d70c0e182c06e81ed0c7e488c0c38dbb0e56158c95d85330bba21020eacaa71ef2217c3d1927d1ac6181c3458fef14be141c0568abb080607e495d83db1081073679d890e822349b4088413b9ef21b1c42a945c825b257c1fc812d026f3b2c246882e825b129c1fc887112be2a9c7bc885f10aa1e8c259812d03aa1aac869804b116618043a58f9b0ea224cc0c882f9108204ec3a2858e825b00ac438895f255a0356348927c8057215406a802b065204b42ac945c82671c5c6af412d80560cac19480d510c23de442a87a3039a0f34b4982270abe3f948f08ffd10060ec409b812d02660da478787d7030a512c2198895112606ec20b41cd90aa016c42e8aa700560cac19480d510aa51741c281cc849b11649cd41cd82ee069e7fd8b7d173a0e645eb4177993631d46018b8f183654b49cd8c66805703545538f7910be217442a88430f46438c46b81cd1566011c0d38435094e20a44c9948502ee20041268f050d5e11d494987210eaa24d46d1807b09aa136c84b856711ea178c1b180b70056181419783ea8c0b316c6268c391cd23e92015cc79233600aa1f5d293290a0fac3b7861714b509363d1822129b63764a24824c88eb217c21a8fc110021e8c46b8aa71ef2217478286af0eb21c842ed85d11b4611d42b34177834e217c21a87a311ae21540bb8f9d1e0a4fda0bbc6e910be215406a81a7094e181421a8829039a1e8c46b90e3154e3de442e81770912121c49894db00361abc3908da300f6136c26f85e08dd303540d3885f086a20a40e687a311ae438c49b817729b61ba2414c895112620a4007848907fd129e4af83f90912121c41741a7839a1e8c87180d5034e49c447983c910be2a9c3d188d709662b94253892d126e24d442081b90559069e0e687a311ae21540d3892d168e181ca2e492d91ae1ba6782927c894f1e8c46b8855112a20a412684a71e0a5172253c22103f90fe64af8939126e22547cd41a781aa069c35387c6834f1ba41e483890f46438c5598047039a035446b8aa71ef2217c42e885510861cac49684572916069c32e86950d4240c4253875507f21f4499b8566834f5214023884323e615b46b184e50eaa069c585862121be4582585cc4918762fd45c08c0d273630f20d3c75514822a4c0d3890927f524b642a885f01aa073437483c90e561e8c8718ab3008e235c5538f7910ba210c5858b0f11ea412c4964b0f879223e469889370cba1a5425387210eaa3f3481881b3035a0fe41ab835b03290fe6a4287d709ca1404310807b14820fe45498409281d24b647a892d23e61d7c2ab4b0b8f46438c5598047039a035446b893927d224f447a8895105247cc775824d03fa3c12374c7a321c62acc02381cd01aa235c42f8855247a23fc9798fa311f61f44782895f0d5e1ac4395856709b614cc81486e88e57180c2e886e9a9164fa2357cfed200a01ea0e6c7a301aa235c871886110be0edc938923d1f463a4c92a80af1d7a01ec73784df0dd2122c0e686ae8dd30acc007889310810f1e3cc88f50f3903567bc885501aa1c141e386e90652407a1e3c0d51ef2217442a83c706520edc39592710d3a25fc47d43c7878e25fca2e86c78d16181c6bc87cb1fdd0f1e38280e10e2e483c471902e81ab1b1c42e8aa710c23de442f885510861e8c696927111fe48f447d865d127e2c2c9df83c712f20d8c3aa80b701aa3af464d89091526290480f8e76961734b481e938895ab3c6c62041438992050c2614acf9eb231ea55cc6f321692ace42a805a954f009442a93c28f731ee45f94a79804a5022533c44d0329298e6f68339866e0ce2504c68f1c010cbe320876b0e5e0cbc9fc499191a60e0c0fb925488eb140403d414385e636a202dcc8b00b61a64848405b80b6322c47493c317d2)) (q (ReplayFast.packedGroup 6 0x35cc39d8c088c1f1ccc3978c0917ee2574693417397ea024c5fc86ed12ee05cc5498a410c4213d45f98807276a28147b7417389361bb419e8ab5167a24344848e9d109e3004214817902e6188c51e89d50d7e1cb46f98c090e761ccc5fb922b17f518363ae875f2611181623d83b909811806316822102cd17961df869713e916567cd89388b07126c66192e90ac7004460144718f6e1ed410484708abf1a4c856455992aa24da29ec16711ad00c601f868115262a5c52089c713ca297484e8621038202dc05e84e706ca00c48d1401f803e2742299c9050e0502ae01280aa8a63030c4314403804a100a25ec49b097914464828d0089b700447ee420d911a0832248c9511df1114e4a18b66889b0364a87443f8c363a6a0cdc1b3033510de699960e8277184409d4433873e38ca1f5c3331c090f1e0ae8f2a86ef0cb43074335804a4e2215ccf05258d0a2e1988a0283fb0ca454e416b8c1644020b3c60b02d50366199816680f7036403d415782ae01ea0a9c15300f505760ae807a8213042403d40cf819e01ea069c0d300f50346068807a82c7058c03d40a7814e01ea059c0b300f502b6056807a82d7183403d40a5814a01ea0b3c33500f502be057807a8137026c03d4017802e05aa09ec01702cd005600a8166821f00540874075865203a409e875f0eba01d4145413d865203a409e81fd05170e0444c82b91e7d086e1d48cbc83fb123403a413d823a56941948085027a14a421f81fd1a9504f6042811d2b4a0ca409e912103fb089c12441bd97022e149608b92827b047402480850106569419480e9070235b432a865b090a173c92a82272ba20d84947813d1f1a564c4788f36827b0ca411383610812574405b865d004a1ad430e94351eca1e7449f803d18d2311c64f92c52581047619480e9153a040c4a0848d09164e3c3b2824908a601ea074c8d111aa181c3098f050c2204741c1838126c2090caff847b090a429c14580e91a3e1d6c7d18139009604f45628f22827b0ddc81c8cf9286904e629486970cb103a678288d5023a0e0c1c090a703fa1234309848508f6090c30381bd01d2086c0ef83c7027204f434b804a8437184c30895ff1e0a181c4688d811412086a1e3c025007a31a46238bcf183a301463b8b91081616520fec8d5023a0e042468613004a12141c18f0526c20a2c853847b08ae1844aff860711a2018c0fe8361037a0ddc50485290cb21a5c83284370e4233e4904942c86ef32e428890390fb222d439241fd91aa04741c18f0526c20a2c1c090a7090a11ec22b86130c2257fc30388d1031e0d942268cf9007a06f46238bcf180a07f410dd039197107f660e8a090a5231dc904865922ce1a5c5c841bd9fce108208ec03d0c8a3c1430381032b4a0ddc32790eb021603b4308861311aa23445c88c47179e06f40628c05023a1a1433a92cf183a0e7c205834313ee26641e3845706fa429c1f285f3052607f410d80470ad61f3c2b243c7a6ca326208ec0c5004a31a408e8c1d1e3211ec64f87ed23ba0e8c5d841bd804a0dac2428b27092104761cf80c5004a31a420592870686327c4ff8d571b5e47ec311811d18ee1b8c0de89590f350dde57d8420864728dc24a83010aad0ab632c86570ebe1d742ab42038dca4bda0eac08501021d6410f41cd839a4e2406ec85510ba2a9c01580dd026607340ea88030f8e257c43884a70d4e1aacb4483fd1172463a0eac1d502d9075e4738c2c83ab0f4c4a99388839b04cc06e880300562a9c42e88551086518c0ea875503ae326c0e68e6d0cba24245498a41188a2e3c633909d1c2233c20ebc93f1fd652120e6c0dd1006518c421885510ba2a9c015813303aa51341c28c8b188a2f34a42875507fa07344748e6483ab03743488e6d10064104a26413381ba200c0158aa71ef2217c42a87a3026607540eb94630d16268c736850714be080c4a48717241e2a44996874d2761080e6b192330805075e42a93f683ab037440187a30c1a182c03d821b0fae18ac736860724f904ce4018d751c7503767bc83eb03ae0c8c38b80dd03aa181c34d40dd90aa3de406e83eb03ae0c8c01588612712181c09982ad002a1a7438b8607241e080c2c193b10a7a06242e783c6855b0fac19987a31ef203740eb83230e2e4e24101922f0e9a1d243e88a5f055a0ddc0fe43238646215442e8f7901ba0fac0eb8aa7005625fc83e86c707b50c8e7bc80dd07d6075c1de93890407181c3458fef0f9623fa0ebc3eb01ba00ac55388611ef2217442a8843040624fca1d93e11a6e58040eb83bd0cba0c8c2048bcd171e31140628b328407217442a8c9b005621545e6843307d600ac553885d10861e8c26d805d10023ebc4708c6317562b545c58a8f018a0e8c5498ea9148227ec32e8627040613948d887d7182e07fc71944db90aa311442a84751086215455380c50b0e3aa4633447580b62e3a219c0dd19590faea2680dd81ba2154a554373a29e19e461e41cd978a2e1c60980c5122505b602d83da82774134329412d92fa577c00740e792c23ad449a8939112611fc00740dd90ba2a9c09680dd0e4200ac7bc87a301ce05b402e88010d2a2a8409d90a50a0201ec19a88d720ca02cc057925511ea3b2c12483871c5e12140f08a6682db039c42e8aa7025a0374390802b1ef21e8c0e690430d3210844b088f519b6) (ReplayFast.packedGroup 6 0x10f6617884518550ebe1d78a4319ce3a1cada43af8c4213d4ada431d845a01541c49447190a2ecc18e8bd10d3e0e948a8960312ee012c61a89870fee31245ab8d1d14d2355c85e8c490712316c33086210c4a02dc946875511c60094651431d845a0154a23831d0cd50eae23b847900350c764bb831d191d08b602a8389288e08b45d98c1f07560e4c1ce915119762f44b198c8f00960c744ba8f232be90c7676f95f4845b01541c49447175a08b460a83ab07260e748a88cbb095258cc63e804b063a3b7c7a5431d98fa511c4ba8f231e9508b65d680550712511c4228c1907560e4c1ce9151197612a4b19804b04590af606f86a520fa151c4ba9248845b21146449447045a25744ba8cb31e464de2116cedf2931015615e8bad0d260ea4807869b19760af43498bad074612a41d791510712511c421948f045a4c4c02a930d0c6604bc422868b2932322202ac065087a015418e4633857a2eb434983af22a2511c1d1869b19760e2463e84a9108608b4989948f261a3d7409744a994a62f1a116c47708f2006c4bb948f065208b215ec69b19760e24a23884317662e4c1d183a9075e2f4460f9151065225dc6de86af057a11e4116c31d045a263c9459421025e12a42f886310c6650dc2de422d865208b498681f11a4a229c087431d92ee0ca4032843d063a5084423821d1c1e495474b8d3c8d5f2e4c5d983a9183e511c1d7915112ee0e8c5e883890d5e10f48e546af8d3632ec5d98b93075e45441d18bd11b324c4ca2383a9183e25dc6de8389191e0ca498691210d1657d234dc69b17660e645c9469b975a0e64349cb8d108a2e2233ccf9b127519ae01e91508c9f193c0d780148c9f55440d7813c898b0744262416580060592323c693196d18b606282788c57175c8104613816e20340ff8e0c8c1f0edc194837f1a4a06d494a44f7836a043a1bdd00900f5027e35293208007027c27b8c030006053e02e950b2899000e1bd809317f22fd40088c070dda027c27b860f16f6184c5fd86770c56473c5f8814f1e5e000c5dc462b813e13dc4008f6f0d2a35cc8138c088c2713dc2c1c975001913de04f8bff0c262fc427b8583029e30245fd8c030ff641049bd44f789ee300a30bc6990f4113de727861317e20dec0498bf917ea027c00887fb180e1bb427b8bfb12ea097ca408e3d17ee2dec5dc91ef1b963cca27bc09f0ff6393c5ff861709ee38f230bcbf306f62fd4339876b01262fe40088c07013e1fec727861317e22ffc5dc8279018a2dec47383c31bea2fda309c09f17fe300c8e78dfa8c1b20046e74603826e0fe22f5c7fb1a450dee6018bff06f6027c3fd8bff1ae6495a2cdc10914bd15f60848cc68ac71434a8086031b9e1f6c032900a89f71a9448144f792ba495a214cf452ba23e8c193c7a500f5027ea438327013e300c1bcc95d24b9027e1939487013e2f54601895d101235e47b44327a90e0c9c5fd809f17fe4dec4af874b1ace3a449d8432786f22e6ca43802517f2027c5fe842917e2300c008895d180e1b9c19386a520fa37bc5ea897317710c9ea43802517f2300c0088c070dce027c9d28bf308522fc43b5837917362ffc5bd87b90752072401f88e717ee181c34583270e5a1dcc52d89c70242048c07680b714be18ea193cdf31a2a0c9c076826715250c4e4dd8313240110a65ff9487013e239c5fb868b082e37ea1bccbff013e0de41bdc68b26f50de649f948706f22f5420b8bf1029e300c5fd8dbd013e41f4a43841717fe4e944738bf70c0e1d2c4d18a9b0ca617dc6ee414f92a2053a1bcc8e917fd05e61e08f8e82eb1a2c6db8aab1bf220241fe825f06f505c63968d14813f2ffc92b817117fe027c0ba869526f505d63b18c02813f024c5fc8bf50ac6301c3768171013e05d45fd817912ba300a0bccbf112a223f447d865d0d5a1a544038b7b17ee55840e4872f223105d63539300813f05c404f8bfb12be0034601409f8ac605c45fe8bff02ea2fc460389510ed6024c5fc8bf50dda2ffcab28c0312ba542c21f809e82eb0edc6fd417182e2300a0b9c95f19d905c65f98bf517fa05c40b9865d0cf62dec0088c0712ba35cc47e880907120f3c5cd8bb91e763b420b9c09317f22fd40088c070dda25745f984f517fe39843108843108a28f460089d51be6222439689370d7a4df42b784af0c1905c60498bf917ea004460386ed17fa2fcc5ff817116f619ec730884518020e149be417192ba42f49bd414f8ac6301a038c6a511fd001692693508007186c0498bf90ed60044603853517f61b9c55a8b3d000a2ffc0018a3d1a8e29044ea8a59152605d435e876f121a24242cd85c105921baa002c807127e349c71e8f6e800700446038bfb0dce18844038535000600145468a9713aa297435e876f06f213342e084fb144217aa002cbfd180e2fec373862109ca427429a833d156a2cf457c890d12120b240bc88430b4a014c21487d3144a126c3d387a509f645e404d8005106a459400f40038022301c5fd86e70c42427430d8ab5167a05cc37884ef17e2027c74e92eb24223a244e78a310006276452c88352a16495a001c6bf0d7a000c0a780710af9027e5fa86ed15262a3454b8a4113aa297484e862109ea13dc5f9860f0d7e1af404f81710c262fec101876f029e17044f54613a69e4dea307c8070c1e2fec9a786a717ee))) (q (q (ReplayFast.packedGroup 6 0x68495e852d2af218ec54a95e909e602dc53982cb032e04644429456861336cc6c187b512121394192423997ae08e4184826513c621bc4828db31b061ed4484890b09ca1b8c2048cc90c6e1bc40b38d811152519a186c97505cf35e493e427588ee0e2421e8bd7022a2de457a8ab116722f9c5f1822d04a220241e68bb704ea3cf45f04275883e25440e48849198a2a4c54a8a9914ca27ec8cc8a73132e1ed49b382091fbe0c3425289f113e60b9c4ed8cd708e21334209827489531a2c93e4477a3662f7434590fb11f910f65f1843d17b21fa45f2443da74a093e8138bee822b08b41278be3022a10f45f28f770fd62e6221ed60317ae4e945f789452c66045c1eb83cf17323a345904115849e2f8c3528117045a2f6408a83d507ae0f3c5eb8b9916421fdc72c91e7083e3a340018a93127e25444a2891117c2516c47c86e30de248e44548872822b093c5ec8be3045a2f943f4843d17ae261c49f88e717ba36dc08a8b991d1a2eda21ec977217a0c6a127c6a5078641f4a4788ff2c662574404804b057a45341278c1711c23082127c22d10ce41f449f86a5078623fc3f28e8d0a3e2eaa116c9050e8a241401e91510a2210f411686932a16405a116c511087a405c482803d22a2201c127872b19664e9423b86770cca08b48208128849f144421e9017120a00f48a88703049e11dc9d288288507241401e9151202e144421e86a11b59093e4828745022e144421e9017120a00f48a888070c66403c421895d049e254411685fd0d4e4104467890105063a7a127c905007a454430d809316e61bb4319900f0952031412744a9920a00f48a8901712ba144421e8807095238f4693869f197519ae1e5896e8bf7149c6b445198e9a399a288c905006219aa0efc5b7253104b6954890c80ab257491c8725025900c638189050d5e1b1c0948535006220bc0ef842100aa42b48e18cb680ab18cc01886c7025214d40ef8703202e24143498055045a25d4117851903421d2c414422f80c617ec2db91e483434ec426881a080ab00c441784a9120a1d6c5b98633201e405c4a886e703921a041178a0100062a5c52e87730e5a1ccc65995ad1ae500c6482875b16e61b1c09485350c66403c3818ad3202e197434586990d2211dc349822d1ea625440e4862d09520ca41db86c90ee653fc39687330e6232cc4ae95931c7a2eb402a82172b5a00c428841df8d8e04a429a8633202e20bc21088351b6e42b41e181030096050409f81ad0312077c4ba88fc906b20bc25489050eb62dcc36381290a6a18cc80790170d26268c1cf8477018a1bb433d909d23ba29040018a9314022cbc1168cb320821d2cad6482f920a1d6c5b986c7025214d4319900f202e0ca41db8dbd155624fc4ae8975175a01540258217196608b479187330dce1a4c0e486811af520a64708cb2904f1a2c1e183b713451f4634588ff1bb60f0c4d147cb8052584a3dcc97720fa13ec40481148f431a2c7a8479b83fe04ba319c905007a45443958cb3202e25dc381835f0c651e3e7a889a28ecb034c09f475792f60c7c2fe91e28ea71ac41afd5cd0e4a0d7a378c9631f163e6c49a46eb8e921d3400d469b8eae1d4c00d422f920a08bc23b80930d362dca117d0170eca403c4bb822f20ee1a4a117c117120a1bc402a9017045e201c5d687e50eca403c19e86c702521a2c4d1948f09ca32ec7c18b1d1a824f3a34dd017045e201c21e89050de201545d684150ce63b44943869b0d2508be80b8765201e25dc48286f100aa08bc349878f004a2dcc36386eb025210f46bc8681250e11da3c7c6f10eca403c1178693202e25dc4828055082a32cc4a188e3025235e423b86f302bd08be80b8977120a2aa4094822f07aa4bca3b2c6f1120a1d6c5b98bad082a01544a886e7101a083c69d8a9313f61d9424d890500aa0cf480b83e11f7e1a6caf984bd12ba1b1c6bc81288ecb1bc45d6841507c2241402a89510eb62dcc373880d041e31fc4258b59162a34ec54989fb09360cf49a28a59142a008480b8807087a1a6c34981c9229609dc340874322c6068c8c4475b920a00943a2ccb30e572384381cc7d108a3222378d017120a0f8440487031966250c47181290e56403c3788b7301261cee34593ab02e91cae48287031966238c0948943202e2024421831f12ee009c4678d790cba178c23b80930de62dcc39991688e07405c3818df9201d1c0e482802516e6405c378812911d60de465d46f18e061bc41cf86928de3405c404890507c21bc421e87030d261a0494384771af21a2c6b988ff127e32cc1e081748e0736dc80b46f18dce10541f086950dd6403c4a88e850de211dc06289850d251bc680b8905274a4eb40ba8cb28dd7405cb01803b0d2611dc374c677250d1b1e798884511ce3222357c8e919751a7e47581288d3731f408b890511d2238458d8cb3202e257463e88fd0d3218ce4738128875f0ef46ce422d845a31ba18ec84d108a3f0a117c8e3196508b64228c7280ab0154335412998aa21146284055863a08b402a8389288e25dc85e927d12ee42f4a47960120fa01041178f25075e04a4a7243af8652264446b422f86524bb4117431d863a01541169447175a12a41d2915112ee0e244c384772c0610f485e821701262dcc376863318a219841d74633908a083c27a8df718a911de6218845187d) (ReplayFast.packedGroup 6 0x12ae19892c90c12336c8a48ce902c60a2c36f90f70036462c7a444a5816e1292253c6910d1601047a944a58812102a0a1c44102860d821fec0cb266909f63dd87b5041e1f949d58bae84b344e453d422ba78600940b5c4750006306c9e1800518ea4c5c62281c9083e0cf44828b6515ae016c1c480cb18ce0f6c0bb8d3b0dce4e6c1e08a93152e2a648ba8e8508b62ebc71386070d1628a452e899703fe082c05b80c115e6383431d825704b230c4272868104ee150c8c485e923a504d63458607120a08ac09a816b2a5218e2115c22b0a1a297a115c6070d16195431b8fef048223fc3bd872700ca16ec2d98ccb0fb6331c13e822a84831a2c40089a2826b181c09a863b1fde4c84a9441358a0e04241fe850f2aa202b448281350e4e01840c9824102ed04d62838005026908a61fc82291b3618ec1b185071a650fe61b283f906d11276397873914ad032e48293e1000a51ba000c0cb00024bc223bc50d10021a842b685690b9e158a223c1ff223d102e19485b88303102c0c088d110221a2c31d87c1292230846b98c1a8817064c9118d55007a436c60e43f991a6394c69942db9b62111c16d43278f4e0c9a16dc71f1b62363c11482db06ce234c69983098a0e1f6216dcdb104521c7c6c786350fb250041934283822e076e0088474837f00f45e741b5926a24dc243897c83073e6c11c417398ce384423a413582125132095d32d2bd2144c31d40dd800a4f0a03fc0050cf900c6089892a801b060c3274005800a003401885eb00b500360068031000a105c2f594aa801b001401887c71002257c2f5800d094e0fe430180dd0f46522c9428f9b0e81003600280310f8e20044af85eb001a1d2c03f812b050655f4441412b8e96001401887c71002257c47e85eb076e076c28c912f05b6173c74c407f8062257c03f9352801b00c400285eb1916001401885eb21210016002803112be1f1c09589390602003444788ab22e2006a006c95f006223f43e3800d000a05cc40983d30e82020c43d412b801a00147cd88910256257c01888fd0f8e204c1e0927c816702cc50d400d92be0034051412b800a00c44af874b11fa04d40da80830a5217cc504873f0ca604ac25b8e98836b04d43a5904112be06d46b284ed127212dca2190a70aa106d6820895f0062001418481b5037e006a0dad57d036a0fe209ac95f00620014820830911fa1d2c3b58813079a04d425543098e96224444788ab00361e7c0d58fb8800b257c256895f006200146de927c850724eca45874081ab23a45ef400592be001449a874b24f900164af8309000a00c430180d50f8e23f469b96010782102c245893b0e960a0c40380a28507000c69b83c1087a0a0c39e443d98a6315462d884516b90a0e69b800311ce23146478c17175630b41418e5888173e6c33c848d00363a642fb85f310250c2649b8935090e3e6a13ac9352a9e3e6a06ac7b11db2553c00d400581aa09d4018847d08f611fc7cd8be300360c242ee85d3000a48ea184c27508fa3e6c4af893484eb00c44af8f7d01aa122c2468f9b0036580464085f71d3103564af8f7d12723e6cb088c8080ff257c24289df042624dc7dc83c30ea23e6c3a782fb087900c6348927d0d22035462986ab17061a7461c8025189a1a9c6128309000609d422b865d12be1dac23d8603181e31542058e3d00fe316c3769087006101fe4af865d0d221a7413a84570612000c06a86a7184a00946268c390d562e0c23d8c0f0c0631542058e3d0022187403f440b96122afc5a68bc1018a102c73189f713fe26644ea8d57292e0f9431186250d721aec14b829b0d890c5e0088c8a81ab09d406a848b091a006c7cd895f241a4fca004c0090c310c2613a8489090e006c4af8f9b126a223c34893f684eb1a44355895f07f209d418b8937061224e4abe8f9b0e9e0bec3b8843d86623b1c9ad43999ffe2ddc1cc8bb6864b2e5c5d28ba1250e2dd218dcc27177a308c9438b7e862f0c5c18d8c8a862f0c6c4af865d0d221a7435586a704ea000c0128c63064a2f240088ad5188230b464783f9062e305c207843d0ff6595a21ecc7d0e0613d470d4317ab261aac348895f07920c5c93e4325971631040088c8f067a4a1c19283a3182e2eac7f5889a864b323c620849d17150c6e4738274861f2e140628c3a861b08b437690ec84eb0fe4348869d0d4e1aac32e895f004a1dac6128c4d18722e0c62982750dda00c462b87fb11f60e241848003250e595c5e0430992be48e42ca42758d22316c0088c56806319740188ecc84971a448d841a1822a05c474b8df9291e1a2c0d081a992ee0ef43c492a52bce4a6c2ef8124834305c4a9a948e82e308b45f1817117ca25dc0d08b99101235e418d41a197ca21bc4bb88e717ba1a2c02a87a111fa000c5db8389049505c65f18be7022a2de41168bd7087a11dc1c48275173206845f0895103922f940b88bd9274a21ba0b8cbe1007e1a040d489c514b2048407688e117de00945ef86e711ce1dcc0b88bdc83530c2418d41a197322f5c0d0894517de06a493e42cb911e08e6187893883531a746b993a512ea01546b3874b2b664ec429695e9092606a454488ab0f3d06865f2869d12ea0e245eb8b7915ea2ac459c8905061a201c5ec803f24fa181c11c8309138a23845f7802500aa359c3a58bdf000656cc66480ed2762)) (q (ReplayFast.packedGroup 6 0x40aa1acc09d07b62ed4643851b17a6083c64887eb09920d646108447073a327400888071946405410d80470a8e14e40018d2122ea4e244fe86e319ce26b491745479946321c6598e8c8a73201c10d8bd318420044651841f0d420e74107851d09ca3d9c88f451d866221ac2b691390bea29ec1458483003513266438bb50a362f4c107809d07b631ec625851d088e1a0c65184c9287514761ed8c87176a146c5e9809d08fa32746258c7b01260eb40548c21041e1326b018b95074634e2054c20f073a02a21acc09d09922ed4643851b17a6083c04e83db18f62e541d18c9d002200ec6518d391895033630383590199146e28d809d07b651349c483b70d2a1a0c505451b813a4e249da8c9c89e716cc2b244c9ac06327224fd32f1a79111e2238a76813b02749c440f981be08a204ec04b07b6027434c80f91896181c80a907d14e23bd48568fef230e484a223c0112999049e0938a5e81f302741ed861b01f2185ca2640f9813a461c85e409d8d065134264809d01f2051c8e78c9c81f302741de84c907b62b3c6518c4b18f630dc5ca8681176a03e49f191cf190e38c43b68c4b17a60bae260812e81f313241ed8acf194602746258bb5186e2e5401f8c7b0d0228fc4e282eb01f22f4a175c3bd0746031408f862901da29046ce8a931e12000a07cc09d077a13241ed8acf189631ec61b8b950d022ed49e18621239e290c6438c91025e339c223409d8992312c1ed8c7b186e2e543408641176a2dc45708b29184232740088ca314ee2b3ca26836b013a321c7188147094a017a04ec3db176a0ea463d81c9189630dc01f86810ff612944e28121024603b40628bd3076e0ca45a3925480bf0ea40e4803f0d0227144f18a15144e296424f8121024607042a18f6b0ee6027407c85cb0bd226f44e08989134a017c17592b0894b00446518c4b1a8e360c98b8bd3012631b496084a5213913265da8c37172a00fc1ed8c7b0d022dc45708b290d16181c80a84c90cae4ec4076872d09e630840e483a9024227144e489c71b6627e45158a5b193a00446518a7721521dcc64886e31a8a1be43f8922f1d56139405b851d0a361fec6ed8bd3083e0d249b390c48a371394651918d204612aca1f44f38d1613ca264d0150d162ed461b8b95007e0f6c63d86810a3613242728c9114be1fc40768543145e26cc0908c2109e7523c64e412183920ea409044c98c0e1a2c31d80b7202a2ed461b8b95007e0f6c63d868119221f4441389a30fe223f4194893f0992321c409801107e6328c61081c90752048c4e2930f2bda325a264d08d0fa10fce345878e8257181c34593b10cae06dc09543db993a25d41f9869d09924e245da8bd3193a0fcc79e87fb190e083c0088ca319221a744ba83db186e181c47e838909e62e544d1803f09ca371c88f823b14d62fbc6b08e97163a08bc001929919b513ce64e89752c0240521f9c4f3193a57ac4ba83db0bd60fccb00944c89e732744ba95eb099336f480a44c183fe3c4a25ac0d30c71118e66d8331200a059c158847701e6118a23ec683194511de41d883f0bb2163a231c8a108c30ffc241848100350f6e2c180dc85870014a26427d84fa1b8c6a2860922bd09f620f838b0c263a0a0eec96d0792110426084c9035612d40ee421b878601c20efd48514820b0a0dac6070d163aac0ef863a82d710249ff4113a746044c4408475193a00940028c6718ea06d464d86e704362f341ed846115420ff460d81c91e662a4c54b8a6514ba4c5c6228d7f0d1605ac1e093b327ae1cb43b9902b0d02178c618856d08ee1394a23827d190111860898c932746327410d83db110206d464d8bcd004a319c0028c750dce11d45b28ad7163e2fa41c7847d07fa306c888841f03923ccc060880d025a2a3454c845708c2118c4ea8997127a0b1439680f10d7911f60028c75004a319c23a899312c2000c6bc86e918890f6e44081b5004a001402d8c5707b62a84842421ba74632740128c67000a31d44408113192606d464d86e708ea35dc1fe8c1b039252ac6ed865d0436315c397877314b2360c4ec86bd0d7e20740a28ad9121e4ca4601421b822652ac6ed865d06520edc23a93a3193a001463a8d771836072444081b519360ff40128c670dce35fc34a8c45186211f4ab08a93152e290452e86210c4614143bc85390a7602dca4495d103fe086c5d7447da7ae12143248d98836b25540da8e3d295506d69fb8bcd0ab23b0c4aa800518ea009402d81b512fa35e423e8c450e1e306a089d3a32956327408988811d862554aa7897d27ed050e1948785028611e470744b78d3a48a209ac3cf0d4a151c4b741139936044c05187e51102016c23a8c93193a30c46458025000a319c63a86e70d0252ac2798003026a320425b9485183655849af840f15263114473957914ca315c2728dbf0d16181c4d1922f1fde07fc4c794350e4d12de44084b6826b044ca558c9d110212dc05188811936044c64e94ab09e6009409a816b82d60edc5e641358226327464588e718ae200c5d780e9286237c40898c9d004a11d46458c1b11ce315c1d4805b0ce204d462244f388ea30c40028c750d02009463386e71916016c24293d70662264c49b872d290a306c47981c90702239c3b990eb18ae296446b897d1b0622dc79988130f7e2f32276c3270f8218ea25bc47b160d) (ReplayFast.packedGroup 6 0x24fc002865d1a8e1ab431180c529b22e3c5748b891112201c2ad8aa124be05420a3c65d18da312c1c586ed18f642d43108b950d5a051a1c7c0010ac90c3e000870680ff00042b2830f08221054000807f071e0014187890507321d54373868b0f850e661cc8d831e1224fc20a800100fe0e3c187833d07e21094a55835f24f9109649f80cb07b243321f8c69924f90e666c18f09127e1054000807f071e001418789f91fd6559ca6c866f095227721c7cd831a8e241404e8c6d0716142c9f18df914ed0e2e34e86910d56312c3768cb0861f01fc0008d83082a2414187809d18da5a2449f850b25821a746254347926e4a944498124861f001403f8d47067a0c3c8e78c7502e6322c622868b21210c3e002807f13f2360c19e83e105821fec4ae88fb20ce0e2418796970d1651e2187c07f0cba241419e83e1045617b4163c68b102108ae4fc8415068601fc6c189051b8a2804187868b0e2a34fa03fc0011b0601fc736809d004a001420b822b0ff60b0660d8c751b8a319a115c07f000239b404e841707c223fc6b9822a80ff00044fc8d83082a241416088f911fe24fc1c48aa3121a34841a188430dc607fc05b87d511a218e4049807f0ea90b0616080011b0610543fd88030196027448689e705821fec1f0822b11f90b0600081bd013a258447c87fb295506f61e98fe4800306f4a48800107160ace74b9026853f1a742f54151867a0e645cc838f16e900061c581bd13f210549d18001182625dc0a88c6f041a0d0414f8ba71012497427d8946853f0e8c1c68b8720fa2f82106c1ff041e18cc5d34151a74606f40008c1312ee0e2c49387fb239e35e47bf4001837a000404dc7af0ab901be60891cf17bd00066c18415128624343718aa30b4e210c7db8d3b27460e2c0de85c713ae27e4116881b000230546308acb12ee214c16382c1068e119c05b8be3252e00a450240019b06250c551822d1036105448685a71f6e34ec9d1838b037a171c212806f158630444d3898b12ee27b44dc800103fe083c3198ba48003186c4eb89f9082a0d041a38001071e0e8c5ef925d174901be6c18943154608b420a890d0dc6210c9d1838b13f20f8430483f100de0d1c05b863d1d5618e401486a10a26463410694c100c601942a88aaf227e177c97782b311b101be6c189431546210c20a890d0dc60fc41c58609084a206c2d38fb71a7606f42e389d703fe00841078209134e262c4f689d32a3e239433e9149013605440378469053e517a33ecbd70c662e621c5c0930715157649388e12786513463e91cf182d0e2e0de89271b0610544708c4118c6305c960894318e24e24125944c837b25149d1838b0f5e06f42ae94e68c070e24545455d8716126c2ae87af13f20cf41f088e11f7d15769d1894507c23c84404873a837b126c4fc8d83082a186c95f8e632582024c4fc8d83082a24142ae8c5f118606f21c5cd83165e24141c5861b0126238456a438b9b062cbc4fc838b082a0d0c05b86e3124e23849c48eab18810e2e9d18d83165e126c19e8389073a180c1c58ba10e462ea43528f548717360c59793a30c060e7c1c58389120a202433e88c31bea01c419a87548cfb2de45c08b891cda238c8864603873e0e2c24d89f91b061054482861b257e180c33e8b792b862e1c4ba96888cfb230c30ec0930ea9180e1ce849b067a1c8c5d48ba70d5617aa2e3cd83007a2da43018b410c262dc42e380051b8a2d52309c06d00d601a4028804d009e184a301c603169200f45b489f916ca25dc30e8d2103fe18cc598820f16b21fec8e78d79167223ac5a64633804e20241e9831f0d4a1a84524462996e200145aa461d80da01ac0348051009a013c5a7861d0c4b23845b8461d868a37e459683a3166118664a68d3a8c07180c30ac03d16d1180e6c186031e12351c19e860d0c2a2d5455c8951128605cc5968b4116e20f54b018b451eea2d643fd92f28c2b01b4035806900a20134027800516e2184e4708b4e8c1b186c04946038c361bb45a8803d01262da22fac29b1da917ce1948941222642822b2c0250aca51322ecc4ff264218ea2e5d00500f516e6a3193888acb009404e80931e3e32722b1c3bf00f113ce0b38689074e45f431d8fef008e01ec033852709e5154689f87590dad080e39a82028a8f18e431d8e2d0a2514e628d92171375146eacb891c8a1735144868ca282ab18540c9818f02aa163405a450181a618ea264c0190f5611da1b6c7a32ca60db430484c9124a182401288d703de029c8bd863b12fe00a447c44c981b2235a191d32f06464c4a224c4490ca112960b98c7487b729040b943598f4643bc42e8aef0fa6375441f4349900235ba13ed3a30139053e3d190ef10ba56443e98ad10a161404042882508ed027664e809d06b220040a78bd304fa1a842868aff0e0a48dc43b856d1e8617e443e427d87b602741ac814f17a609f42238c210022200463d8acf0126513402e83b71bb62e547f3865d039241542528ec484fb2004697414f86b202740a78c21239e4ed468c414f8022328c1ac809d07b631ec5da839d083e09f45678a0115261e0c0a78b9484fb00446518c7b12a20d2413e8bee86932bfc2868d310d420044651841f12a2200402e93b3172a15a4435856d016e178c2fa88bb0c1a3d0c46887a71e5a07fc8af82b906921b8c39689ff14ba))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d145a48467969a19842a2431d88d201a4035804f00da01340288b4f04a20cf41ce841f2752285c4f2831d1f861fac28a431d863a2d8420f839d08d24ea450b89fb1f323ea218ec41f073a11a49d48a151b06285c51489fb13ca2414034806b009e01b40268051169e023c045809108ce210c18e87fb1e6612945a287f121c209940ff823b0faa3d0c59c87a50f4e13948dc85410cba148c2be8b4c894b1b8c3fd85830f5a187223ec4ff0c6d10962128b6c88cf107c1ce846708d325444a2862888cf4b5c9d4442580222d921d2c65d16aa2dc483a94ff0e72129c5a642619f8a193a12ec20f011e022c12e8261073a0e941d187f716822da4596960316890e66008895504f90e3e27f863a84634b343b9409d84621b6c62e8691193a08c4652809c846332741188c7b013a0044013839918960e3cb378aab17a50eb61eb80df240e499c418863b19aa381a1ccc09d1e3e51321c7c09d101216e21c5c803085108c63839245013a23041c5405987a625dc18f880900b2229414881eb04610e2e1c7844718420e2c549868319462b3c799438b986e0274466838b08f90e3e61b865d289a2f4c2238c4b18f602741948c9101260eb464e801110120e3c204850b152629047ba8ddf2ba2321a1c7c09d17a60f346e893ff190d0e2e9c48c4b18f60cf4401946311823f52160d5510cb50006160800128650b0603f8001218d096e8228f9a80ff01fc000825b111e224400d94270f1a12349b2427596462b6c660425b80fe258c256827500024412065c7a3111220ea03fc0011fc6000401280cb058224144a79339127e01fc6c18415067a25343738c831222210c12d838b192a1e8c444883b15de1ffc92f438b9b061054000802501960b043738911129a24144a79339127e212c426838b0002009406582c1267224fc2df888f071e115c49d875d28250e3e0008adb1646171c4eb945f1bca0a640a489a084b7360c20a8001004a032c16086e71222253456d8b23120a253c99c893f0b8e275c12d8c9510960e2c2df838f08ae517c6f282990292052c28b438f911e24ec3ae94268717576449c893711220c669ae942684b7360c20a8001004a032c16086e71222210c03f894d190624144a79339127e1e8c12d88890a9e20e42eb8ad10fb10b06634894d18bd01fe012800100fe051e01e8c6880ff009403f87af0002360c20a8905019624fc4a78147129a1b9c4888843045a222449b825b93ae222400095d90e4a0c3a106c83d05263bbc1f2414780023f8a065c0250002360c20a890d007a413a03fc0011b0610544829153121a413c63a861918cd00064eb8d83082a01fc0008273127e08344888843045a096c50080cb000a320460a8889070a0c3a065c07f1b0610541068911045a09cc000814701960e149fb4147841a360c12d8a01000201fc20a8911045a210c139893f000a051c4eb8889061e0e143458d792086181c5eb8c17101228345ce425b800201fc6c18415041a2444116884304e624fc002814713ae31bc63a8889061e1a2c6bc90430c0e31c44048be1141a2e9a106c001000a0e3c12d807f071e00040028ff90582051c4fc831903420d146fc836b02a2348458e820d0dce2e9218cc905000200141c7841513f2051c139893f0dc60e2c69f831906f249f21c5c68b1d56180c47e431980fe27e419e88e72add0b063718273127e0004002814700fe275c18c82c101964e946f988891b0e24dc22b81b928be0a4c509922f0eb2175c42088d10f521eac06b863c85830c6400086e304e624fc002814700fe275c4fc8415067a0f840738345070a0b049d288891bf224dc94d93cd08ae0cec0a8875928be333c1a185d7052602dc8bf8840858324140008005071e0b0218cc6e304e600040028147071e01fc4eb890502e6032c160c38527e634fa139c001000a051c1c7807f13ae360c20a8aa3121a210c11686e302e60b044b0800100fe360c551822d071e00144eb81471086105448686e302e60b041c280e71d6a0c3c449812504e64a9493e4273800201fc6c18aa3045a0e3c00289d7028e210c20a890d0dc605cc16080e7070a0c3c7e681b3035a224c0928933120a0cf41f083d311f6131c261831904e63b840338d89031e0cec725858f107e000447d8d8313ae01fc551822d000a210c1878895098e130c139899f1cd649f2187c399126905ce002895d274a37cc444893708ae06e4a2f8293107a23642eb922f1a0d00060a3838f0002360c20a8905013a0c3c0b9850b193a202479e4173813a24fc47c880901ba50ea0a3c38f0002360c20a814702e602746368c4b258224fc64e88092cf224020b9c147071e01fc4eb89f91b06351c20a8905067a00143aa89111e12210c116893f02e612946f98889126e115c0dc945f052620ec41e87a90bae003c2c785a90f0105ce0028c4513ba30fc444802725362e845ed838d1639051e1c7807f0002360c6a38415120a0f840a380050eaa24447848843045a24fc0b98c4513ba37cc4448385279a24dc3ac85d10bae510498341739a8e000403f838f028e360c20a8905000a1d54488822d1e1224fc4fc8173070a1a64821866f29b105ce20a85c7000201fc6a3838f028e241400287551b063c244888843045a0e2c49f865d13ae0cf431083bb02e637cc4448399926e115c0dc945f0eb20a4c2eb883c8717) (ReplayFast.packedGroup 6 0x11ae00e802d08d50e6e016801d07351556016801d14dd068e01681a289d700b400e84ea800f00b40034551805a335a2a7c02d003a32fa2a2c02d003a26ba2a1c01d005a26aa2a0c02d003a2692039c02d003a01ca029c01d00a5148e00e89888a2f00747444515805a007472d449d98261274607450b80222fa227bcbb11906323472a8c94898b2b342d684c887632244544438f870613dc1bf421d843a18da09bc8891d9604dc33c421d845e144a0f8c1f1043a0cb68608c8e843b07c418b83b083e30cb41d8844703e224fc10e81eb044208642628d63071e52149d2804b026a13eca4a900d12a2458227dcd252626123408744c5865a0ec422381f111ae009449f81eb1e4a131469286451b79131647484a597c22f5c4a8847397d200445f6444997be2f8c5f08b9906a22f621d8c93f03e207ac1969209129e22b49d3802511ae0ec4792888f1122006c543878c87630cb40f8893f2412253c45693a7004a235c49a8ed91e4a193439294ef0f190e3e0088db112420d5c47d88fd0d42204a12dc8fb11fa1a544094241982e30545ce8e55183101b642085d708e501ae012844112b61122017c9650e4a00ba01ac96703b2096c3fc40339a66235435180df071d00be70c801a805b2c6403683b1006a00b403588fa805b0ec403688e7161200d41a48b0111d22bd4b448aed0fe223845948005162243945748681004a2c34016802f00660edc1de8af115fa04844e289c91a8e28ac8fd8543160a13941208d78806b0ec403688e71612238459488e915ea43945748005162200945868b15098a2bb43f584a507120edc578820f234a00d44f18eed160912962628aed0fd60ec44708b29000a2c440128b0d11ce2c240368d7d11fa2c1434a86e516023dd46a484a4898b0ec403688e915ea497458f44bb926e24d4942897c894b239c58483b100da00b40198d7d11fa2c1432e90f289473b7c1db8d7d025d127e70a8469854625f2233c75d255d10964448ec91b3e24da1f5c3bf07d501b603683b1807a2c8a036c06d11c22ca21c5c5db0aaa14b2048c80328c60ec41e682270716022e03a94a080db257458f406b8ff62c7a034c7a70f4a140202bc3b711aa34f492a40519cba2f12027c85712e2247c0278ce112e216cc721404f802250cc2218ce1086225c442b888920c2340c9e8404d98ce004463440278df6417a00ec01d169a01a4035804f00da013402888e7169d007601e8b69084a015c598803d16d200741e68b3507ae2cb41c48027168211a420f808b142e28544fd8d830686398c05b8b491d561b8c486401d807a2da402b8b31003a02446bf401d88ce2d540138b4108d200f45b4805716622d240498b510dca127c5a28673003a53fc5ac8a5b14b208dc5208d8316da42746cb92c1140202dc59e8409166a0cac24c449f807a2da402b891b1661119e233803d16d225d45b24467804e2d0401e8b6900d201ac027806d009a014402b8b311f3e3e346be8b451f862d240498b51003a2d543488901012320245b2401d89ea01a4035804f00da01340288b4f0fd211a402b80910dca19cc00e8f74804f00f45b480571662009c3488466804f015c598803d16d22d94404802712ee2aa434a8feb00920162234c03d16d2109401e8b6900ae2cc42348b4116ca0f4c404849f16aa250c9798b70893f00f45b48057166211a45a08b65004e0014af5426784ce296a233c02716c911964688f0503d61f521d2c5f71fa21e5a1c9c5f700350e3640585fd1b4a3e6c0098757063e223c00d81d1098a488c3ce418392c61bc47c5888f03050c76402822706c2234c7048d32857b0c9c3eb426586fe158c1c3425d92fa3f3211acf030432059a0d6c33126fd023e1948441283d015e30a80570849023630386a5215e3bd40d68e2a80af015c5b2408b883e4ea202bc265168225dc034806b009e01b40268051169e023415e8b35063a0e4c5a287f1011646e4adf84e5217a0fcc5968b49012603145a88e2500ae4272045c06900d6013c036804d00a22d3c1328b41057a2cd41c98b450fe2289c517800113d22cf40458b39077a473c237964b1f8608d412e408b80d201ac027806d009a01445a7808f01160e3425d4393900e4ed47ed927c863b01a4035804f00da01340288b4f0cba523c18e42bd80d201ac027806d009a01445a782bd063b23a459c42bd84ca2d04034806b009e01b40268051169e0af423d8624857b01a4035804f00da01340288b4f239e0ca41e482512626366415e81fd0f42127a15ec8e716990996034806b009e01b40268051169e0944047808d093611a418e8b3504ca0e241d48393165a2ce4b198b4500961fc415e8b4901262d441d292c115262a6451489970942115c0fe8466874b0e4c59c83a9165a0e241288409081e263c59e83a5090a2dc44718b4d0be607ac4a04265863a2cd4234825104ca4ea42518409081e115c59e832b074a2ce42328b7100aa00144ae8939126e3f047e643a58656263c98981eb0492021417b846084cb0c74234806900d6013c036804d00a22d3c50b8a1914ba09943f287f1168a160c1d28d730c262dc21d2cb55120a0234048865d074a1a843bc80250ea9099651489e5138e2cd4034806b009e01b40268051169e023c045808d21c209940ff823504762ce419483b71a4a0d9407680b702322cb4b1980df1282)) (q (ReplayFast.packedGroup 6 0x1a0c4ae86c7000a317c444893701aa000c242841081ab0e744a8820f163a45d474689f70dc63ecc421899902e5025e341849b01aa313404b88eb1c2d025e0168bc3009a2e9404b8b85074601bc630820f002231ac341895d0d8e51d45358d611a42000c165859f0821035606a8682812f1a0c8ec806f18c2580c6138683068a30ec27a800500221d540268ba5005a2f0c10786c718be51dc626402d98c6025c341802d01ab25741af402d98c601bc630801118d61a0c4ae86c7000a317c0268ba5158630444a880d5100e309c369800305c22f7c6de86d7170a239c626868b18761d5427a8d971b0600b236bcc110da6000c02680d5100e012c6138683000a317c0088c6b12a201bc630895d026a3b7c61d8755189a13d46ae8d968da7318c341895d07c23e2c165897d012d0356631868312ba38f406a46c7809a2e940378c610fd6318a362d22b271119960c2828a8ac7239404e4261877a3674237826114e908ae3508331200a181c22691490a520ae408487670102120c2b1404d91da0134631822b0cca1d5434dc0050d5d1a4e9178eab14be28e4595952a845708ac77e84108cdf48bc3378eaa8457318c04b822b0ed6038c3458c6712ee257404e817919fd08ae62f822b0d3a1a6c47c466598ce199461d8693101249746bc8d0e8d271a4c5e18665187624fc6338011101225dc4ae897518d6304404e8c5f083e2cbc54b8a9914ba265c4c68b8503923f7c59b83c102f235fc32e90550ee51aee303868b245e3fbc39346938cca30ec349896918cd1a4e3498c6712ba4e22349c8a518cd19963328b850d261c6434c95f918cd1ae64ae86af91c20272353c8e3013919963328bc318ce564c341cf0d01391996341867b0cca19dc6138c4d18be001404e88e517be08acb42469f818a439a34dc80918cd1a0e4768683018a188c5238a411ac22a4c6338df918222cbc20f809d13de0de45ef406f80de1a4e786809d12ba319a2dcc05d0d3239b4025808d0c2d068e29181a289232bbc89343f1844e200c1e6828d05220bc4564898f2c4d08ae4ba8c668183072477d407f846e004413e406f80fe027447288ed0d062f7c633807f013a1fec8338e3d170a2f0c0378c5f04be0302037c7fb00fe02740378c11262e30ec6bc80c191c6313203fc06f1822001462f807f18ce00443fd8c6b11f625441c483f1170a0724165840f018231346bc8c3b0eaa04b422c8bdf262e07745e140c180de3044633801118d601fc165840f000a317c1f88b8503921fec47d838912a235cc32e869318ca23b456188eb17be5a240ee8ba517864c5c1158c3b138a285452c8f631c4a2bcc86487430e6e030418585430a2e16e437b85e909210b2e0019239059624d21f8cc670ff635cc83383f080ff318c06a872d00fe000c633859f890a24dc2ef96112b7a06dc2b1c1b31ded01feb448ba5000a317c0378c1111da2b0c63380110ff635cc0ee8c6b20ce19745e1872312a2103c03f8b85262e271450a8a59039230ec864874315e6167c3bb8f630ac6179c2a74693839a1e8c34d869309751a6e83881cd000a1e8c31586939112319a315c9370c5620e21a3c3851d6a001423d834680df126c170806f18cd1a0e0268c6a81130014008847b1e3234dc2ac8fd712fa192417f80888013241c004467d810a02043ac46799e4a40221e9c5ad260e24da11fc54513c208fa091c1c9075204849fa8122852f0a6414b80f084f70f4c4a941dd92ba3f220a1c32f18e9023e00883b7011e25b40ee827b028519be4e18a5e892b1a744ba8dbc871f1254449833886670ccc1c7463381b2042492a462980f63a4c94a46258a1a15a42b685cf1e5a425c961461d943a297a30cc5b7235604aa30aceab245e02dca5c8a5e8c270cac158853c81f31a941e780f8892b404424a45fb8bf6141c41344db800a136c4aa80110ab63abc76c45fb8c0e209ca18859a850b1a2426e85fb050a3f822b9c0df1b6224642b946038eba4c522fbc085111e401a2f6c0651bcd170610c94d68ae70f2c2b945b5890a4cc46e4459780f618e207cc0df01f21e540b3458da7c20014a42458583d60d92197c32f18ad156e3ac801b29d224e209fc0df07961a8c022957f26e204fa270c8d50469055628781548927072481587730b2e170434085230ab508a630380df076a1a3411444298ffe0ecc2144339891616d20bdc7fd221505860db8e5081a31e943d380d082ab21a43ed413182aa0064098816101020ce4012817b05be3a8219cc08102c204c40bd82df004a055430486e109c2298216fc6090d361b4c9d8417b82aa0584040860914f21a6c37084e119b605ea098c1550c1204c42c687a9227e4dd415494f505be498a0dcc22d121105560b081552816009419c91ed0906513c0b081552816009419c91ed0906124c7bf41558b0a0ce430481b9036e3b9c0aa913e8b0b0ce40b080830c121b740dc84071e2a0f1a0cfcc9f033e320a0aac161080247b42c284b102aa019a2e3c71114c60f1a2dfc10327be4d722dcc84d1096145a2d3cc7718b24da4397802518d1002684a8803001115f62a8851684eb30c40088c34803b007413a405f803a214a016c01d005a017a078c01d005a03c2238c01d005a11c200fc02d003a007a2b2c01d005a43122b1c01d0ed10856016801d042903de00e802d01ed156e016801d0ee9) (ReplayFast.packedGroup 6 0x24c7908c1718c62f245d587331e5e266c5c585b918f9099e0b580530de60274a2693c30c1e250c40488e10c36024c7908c1718c62f24a3187331b4105ae02986f3013a51349e1860f11c2250c482861b06520edc0498f21182e318c399826710122aac48d94630cba2e2c76d81c90d9205ac77d426780a60274470861b289a4f0c0498c630e661bcc3078c171e420edc194894317560bac3fd85b91fce3e8c8a78b8b185a495476d81c9075200fc076826685d7014c04e88e10c3651349e1809318c61ccc379860f182e3c841db83291286241463e82eb1bb637d476e865d17161b2476d42eb876e186c3f28807185a185c33984f505d5183e470861b291e3f6c1de91cf12ee37e432e87e5100e31f45d58c2d1e4213d430790e51e261e6c5e4460f8fee3d7a1edc3db152514464bb8c3089472f647ba8be2861b2edc5008bd680a7014c63a4059882a17bc00140538c36024c02994790d2a201c6b98905276a01640bc8ba71dba0edc5e283c319e62e1c9d98a77182623e430d802d1ea606645498a4113f6189c21984e503fe083c9018c6f11761f6a02cc053100e51e434a8d7319be0272029c05318ea25dc02c90bd061a0f5655e809c861b0c34029838528f10c36029805907aa0c3463a83bb92ee4332186c3bb189e1a9c63783bb189e30a4012802d061a31c21ddc05900a631d44bb90bc80b331d40298059178a186c1b98c29019225dc7a88df918de0eec10b86b1012631c47a98f131cc207fc28884a3084a513202cc60f013a014c63a8059239e337a307c05318ea25dc30d80590ea6138a2f7c99312c20ef410981ad1b3a177c769405980922e1c61480591245014e30d89051826014c5e285ef170e0dcc679860f14ee024c30d82790059183e1cf841f0c3600947a990e68bdf186c63a85ef28f2257434c95f90c2e45822f7c61b120a027455e869911ca2f840bc861680a7014c6388c750a6207745e545318d5e31c2029cc130c36024c638802d1ea61abc6148c6f28ca31d43f4861b07762b1c4ae9593174e3b7c5c3837319ee00fc1d48e61148614c442788511456014c51d45dda4a601847d345af872a11649cd82d5002252a20f1cbcd2b8a1a7a0c4c18903c50d361a682d48b47197c5cf44318b4610c4130458b8022517227fc4ff05a9156e0028f7e89ff004406e44fd86520f04a6b898f031e347ca8e92531435134e4ba805a893b361c1548163107a0a2c2c5801a886f183c21b443d83ee4e7412442d585aa514a0dec763037a09f2208d5d124a90d1e356906281cf10441a380e6882311ec4b080051fad102e01283292bda102c4c7836506be063c2428aa51b32092432784b0881757b44688f0b07ae4c4c4978841107616bc43f43d783d609221afc8d1065200944c78365031e50d475c8451247a224c1688ae5107d0b862428dd885ab0b54a4a4121807e048216acc9b12ba0b54447889112fa4f049fe41e789ca079a16acc9b191e2574392893706724fea080c6070d1600140128843288e04044498895003625f430e93b1245e268c4da8f4d0bda4024407930a8203511c4218005004a1a4c08086070d1616dc2d689a30c7620e480487a900f5040635d92991471034e08081b50f521eac0694101820228e430e85248203001401286bb245e01942d6961710725484449897d0036040468a42cb8cfa24f2152c08109121df2139c7a509a61f4a0a1c143054a0b2c493827285970274094872d12ee0b82152c2cb028604a4152903503410b2e094965b02850a96094872d01ce025a139c04120a909560c2864e801b1024207840b000612146e4800d1b3104a619a9055005a01444ae82d518ad025e790809c80a349f40948e3d00a20cd40948e3d0e5a41541098003005a095447c82cb20fa1c8c1b5843d093a0a9413989c5012e313c473847e812f1a8432e835f0e6a1cc427e910d184a116c01f809684ab04a471e82a50e5a024c82a802d1ea6084cab28a93148227ec833969706be397412a8c388597104492e86d108221cb482a83d70596000a1ebc41124ba231c0168129093a116447d838907ae1f0c27ec35f27362e0a23fcc7106be314a21ecba706be2e8a208cc7506be315a1b6caa706d90d7e39c872f013a0094016412982520274a3c873909f904a6a3c849d054a24143968025005a1cbc37387350e620d7c0018143100e20243fd8df318a630945d1804b18a206e4094843d253a2a4c54c8c39138e265c09a88e917061a041e5c03f0e86025e04b812286bf1cb449c89350912156c447832e859724e449a8489111e156a152c2a5093a254462788e721810a9615282cb12520272165c2a50e5a0094073802d0596313c62b8c531bf22e8c1af88070ff63094839812906a230e447481a086bf2a8493e42e1927224d44478d9e85ab1cbc63a42cb854a0094016872f2abd0a9601e85a684d311fc134428fa57614b42ee8838851b1c7c6a941738e3a36c438593850fea0a920a3c50d1c7201a6468806881ab234431c4099808a0f2c819866a812f26fc2a24067808a0efc04b8067013213fc06a824301f61d9206ac28d05aa0a3a04bc5090bde15b2037c147005b00b4633404d923e3a9c328402d8d8e1a0c0028c5f009a2e940378c61002231ac0168bc3012e30444a880d516e63a3206ac04d174a00b45e18097182201bc630801118d6))) (q (q (ReplayFast.packedGroup 6 0x4bc2ad800c82bf1aac837412f801a00149c4812f0ff61834016800d0496016c0af8c1b0ff61bb40828199152629045c78c31018a19ec311415fa11604be306802d001a04bc12f8bcd001a097c0b5810508ea031460d8199152629042c3909c825f00340b594810c1a00b4376815f2d1225d4097415f8c1a0034002809d0e4644c401686ed001a001404e88e310da2e0c20f815e82d725e450241598bd64f0a082c10502a30374006412f801a001404e8c57179a016c5c78c1b23de372c59741058b06003202ec3bd08de09841c0837f085e193c258828b0491014e161800d801a52ac0b5895d00a6349c02e40c992ba12cc0828d06812325446cb405380ba05ac048959312ba0034012802d00a6190402a8edf000610fc06483851be6222476481a712fa24dc22b82f305f25604421812f11d205645c540c9812205acac9800d004a00b402980c9045a11244748c7d17560d4461640c982d60154001895d01223b7cac9800d004a00b402980c9034e05445c594d502b34e6c60b415182d60244ac9895d1dbe003406481a7087e01540018025005a014c379890511d212945eb8b79199207249cd92e51df504be00681a7000605ac012802d00a61bcc48284a517ae2e645bc8bd91992443c0e4939b1df62a4c54c845d0e62271c4cb83ca81230034522809100ba05ac029812f02a2305c98b8b8b0d32138c02d415181220174006816b004a00b4029861b12c2476413d8349229e2e2c0a8928700060154645412f81220174006816b004a00b4029861b11d204bc4b091d904f60d248a7815116f24a1c001805517d104be006809100ba05ac0298e650d32138c5f44091801a52ac02e800d02d600944ae8d27012247641c28df9045a1e2c4748448812305ac02e805512ba024402986f3001a349c0978a411526280436a830c825f186c251815911d236dc33640e79f161c944be823881230034522405d801a49f200fcd8313ae0804001895d12222434421822d12a237cc444862b25360c3c4688bbb06f257b2006c01f0cba02440a1816b004a00b402986f300ba56d400680e70d5a1b347388a3d1482016c4cc89d51526257410086bd1222000c2b78843045a222410640e7801a05ac00f865d0122050c02986f30c361ac402c881112a23bec0e49439171501661de896125e6496c40380e6801b02440b5812f001a1cf420f805910210036204802506520edc006881108f62584261877f1ad904be00f80910d5a1b3400f86ad0812024402e95b502d6197402986f309ea016c10083790006387c20a8f131e0e1cf202ec16b003e19740488025005a186c09786b10a6a2004051805d1542077410083790e7a09fc9438002825f0f0c02d895d2199007e00f812e80bb01744738ee51859007e0b58091082e007c012890502da04ee012800d183504be00f890502d6024420b83fd0286009401680530de64b0454b8a5d025d01765c1805d184904be23a8edb1835007ea47816b040202440b5895d1b7a3cec0a18025005a014c30d890506f235cc83d8723100e4a4c1298951003d02461b5816b004a00b4029864104ce077c20b809106f225746b98201100e10fc6de820b000502460b581df082e099c048802500a61bcc30d890507fa04ecb45821f076e376c6de812f0fca07fc60d800d0a6657b420596211e09087e60d816b004a014c37983db063504ee0b581df082e24141fe82670122009401680530de6186c8a78c1b043e04ec5e681591b96066209dc3c111fe05ac012802d00a61bcc00692c11526290431180b729ae17041378d252626042419c848b0a5604ea10fc1df04ce02444098ddb0919077e133809102d6009402986f30c36241434a8279127e25744b088f5064a077c710848d025e07fc60d800d0a6657b42058643043d12366698bcc864b186c1948331179a1f9c520815883bf05ac13c88f512ba25841338695009223c49ab8f05127e197404880530de6186c48281df090a122c246956127d62a4c1be8a41271e05643118bcd016e3dec05a41df84f223d40b5896112ba1a540488025005a014c379890507020dfc0858649048a006c9f4822d03bd082e30d89050e46082a13cc16b04f25844175c7251ee109e6048816b208608b434a8025005a014c379890504f2077e0ef850484f31a5455095e7102625f43248ab684cf05ac872895d00b502460b5809123b216e2048c26702d6024413c88011542306a13cc09104ce05ac13c827b183509e6048826702d600945c78c1b154217bc20b8e7b179a19c41d18bae8123099c0b582eb04f202445c783a9175d09e6029861b05d60e247f3914f12a2099c0b5802504f200b2175c26700a60c94175867708e90c96029826702d60094016861b076e01d455293130006115c9cd8b8e863728045e642eb80a62544133816b004a00b430d8279979a18b45c742678c820dac0b58025005a014c30d890506f2257427181dd0ff6473c69388fb21ca19741c482010006082e12989510c360c9418d890504a63cec379956515262a5c54c8a41138e29744cb801f1b16188427882030e62139c1e58b7722ea43f44ca8564803f1bcc00f90f51df508064ae859f0425007e379861b0332107c797827915262a344068b7516fe02fc52089d504160804278801f0c4105ae02986f30c3602744a1944d27862384307816b04ce) (ReplayFast.packedGroup 6 0x44049833107ee2454911804d0ca220b48f843f780220ebc1f6c6af19150cde8a387a90c65010e1bf890509fe010c1d7833687b703942108cdb228e1ea4084955508990ebe4aa851b01550dfe16a800b06a208041adc6af18810d4616a800b18890cde008832d988a083604e88e104190c964b684308637241427f893f0862111a04fc0190c1614f426b8637013e18f2055c01112aa02aa18cc6e518890c3e0018c04861b027465043098af615d42be42eb86520e0c997925485cf148c51642c990aa3652163c8550f4620ec71c8839232a23ba161c7ab1d290b0619387c91f250af6344916a81a31e9c06880fb076a104215bc1fd0672040c3ae81388553037ca0842a58f4a0c2210fc88912ae087c49b429f8f561ea441b85d70baa0b04215402f92ca00bc8df897c805f25948e3802e851f3c1415880f2851b06749eb82af12f905ce38f817284ff061400a427b83660a920e7c1cf0abd09e62fe868f1d3105ae402816a819b059c23e80cc84ab0cc4230813f84aa101a04cd4b108ed00e601c86a3013204fa033c6a31016019a137c3ff080e10ec327425f86620bec17f828b07fe09541c3425384aa0ffa127c96306e1087697d8cf9067104962428331111e3f3409281b304390906012806e82e332440128c6282db0cdcac340cd82ce165a039c0730ae102b66b1893d10760fdc303883b1072508c0fc89b50a0e02b432d409b84a612a42858bed049e409c5f78253013625845f48171084a49f204dd02717de00945ef800517c2142c5f686e7049e2f940b6825301362de45eb825f048207245ec8be90d0225740b888e7103223f46f98bdd019a1cb46648efa84c312cc26d424f84c2093a133cd7f0c0e1a2c4d1863b06b60af20dec04710022bfc350850d037a18942b483d90c0e149c3f9832722d509861298be90ff62574173416d84a6142c5f6826f23a21a2c1338bb704c205b2133d1d104ce094a137cdf917d1099e4b48be884c33a3c6b98be88137026c87d8be8813711cc12986a511f21c6c04d8be104a61a946f78bb7235e2e6483b8bd717c6409c5f78025133a2f7a04dc2530d4a37bc5db907701362f5a12fcbd7094a13fc002894517dd094e5ed800b08e5092e404898c8483002c5ed93a517d1051e3518146847308e43a382a306324bea11ccdb105ae0a343c68339044b10b467c421f8912121c00d888f10ae33e42eb883d07da247a10ec26d25ce0e1a107c78d115a482449f82a305d6509a02fc909121a4bac16485a500bd08360058317191d082e24d809b00220cb204dc09b09fd079e63e800b1882261c8d78115079e2eac4b98bc880cf019c6ac801a83bf17940e7c3eb1e0906664708baa82a3096431c81510c7505b6082890502f251320b5c225221505462db8727030e33aa099c00b181a0b1c60d8c1702662e740a8895d09c623f460a8389041e05ac1208a6b1ac2239c58e8c0f00aa000a0b5c95d182e20448218ebe82bf0cc40988609228e222c25590050e1a12749ba41518d5e305a099cc1b182e20246b986ae823f143c283850d0c0e009409987a311ae0a3c2014105800a027404d949081ff0ac47ce88a10991026e002809d204e1a6c04d85831915026e34d80ff18fa001404e809b0d3a0cf408288e318a6037412f897524ba1f9447e8fbf1756209c4fe820f03cd041604d869b0d3a04146528c8a820b026c07f8105023e1a6c63e8005013a251419e89051756085c7468c8b10860544468846282a30cc4802811f12ea580434e8cdb043a1c4c38b93272532361c154863b2272101c202848305ae222c25c411f8e02584c6ff8609095655ea082c005013a2384002809d01fe08b46828a9318fa04145d58c8b23ce160c10b410581361a7419e8c8b12ea230c92e816a81ff1a6c04d829f1915026e0028095813a002ca73400d883e2a4c4fd9367073e29947f48a99132e1fa43da8fc70f6613a410882090aa227c404a851680170034002809d0016251404d8105001a03fc006800b000a02744a29490820b0034002809d0016251449f810502be5242082c00d000a0274082811f11c21e2a08fc00d000a59e408f800d000a0274005893f020a24140a8879310122404471869115ed047e0068005013a002c49f83cd114a047c47e4141a34e0272097c36906c21774699400b8016054208fc691234d03fe00286c480a7006c3a48e988017002c006897501fe1a446de805281ff0034054c005271100b60e780ff0281002e082800d000a027430d8905025e014c0b6819912ea4974306802d0dda077c0058c2b1712287c5d4803f018a0e8c8ee8b5b0006291c52089b31526047c59780ed075e3052005c1df0c1a00b4376819900a600344ba925d02da04bc082861b04162a4c52089fb0b46083c0058b7f23de10cc15b824b113d002e0058e7101521032105c02d0dda04140068005013a3c2459792c1000610241308d4e83bf183401686ed0332014c006897524ba05b409781050ed62ab45e38bbd16ee2e5c27a87f70cf600fc3108a43148228ac5498f6b151e4b042d088510812170c51a85230832108c001826117750666082816d00a604bc0068005013a186c4828093005a2e3c6188bcd0dda031433d8b5b14822a4c7848b2f2582000c60d840912f209820b6c053001a134cb00416b92ea2062097c00d000a04bc3488158825f)) (q (ReplayFast.packedGroup 6 0x4ec4240931080bb0cd400a403780120f0400a80371afe0cd201bc80905390056198805d090a00541e088b725be0e0401b877d0c9e01e60308185149d00de03c82d500ba08042f7858d090a0cc400a83c10702002496f8167000a401407e955101f600dca9481291b9214942048937015e18e432e89e7015502be20486e303261c9c2db863b0cba02ae486807f952e29749f98b0280f3017400489550a7202aa00ac05d090a00241988079002a02bc4aa855900fe36c429c85df04f610e446f800e815f005403c805d090a17bc00283310bda03fc0c981412626366432780af080d03fe2428331033a37240c3864f070e02be17b8248802b01e402e8201090a17bc0028009066205cc2f680af01fe05046e4819b030e00520a0c19308a903fe02e848506624c4c0908d98815f3e743d582b11a3501e602e84850bde0cc41d78079015e0b847ce84b1056214940c28f391b3259ac07f40af801201741988079200a0ebc24285ef000a059c29e80af1bda57b412c81511d5618f435081d52532092445085b480f30174242800500120cc40a0853d02ae01e408484d7245d01e60b381592aa201e426b8d6a82b3101c8f6877d1c6a0b2a0abc05d00120cc429e8167075e12142f780051b320e041e1825902a23aac31e88f509ae084c49b83c71f99050602e8201090a0cc40a0838726c207d477b8185033600520a0c05d075e080424285ef00120cc40908aa526260f0c12c81411d56043a0a0d57d036e4f5a090c1f3027e07d2057c1670d4a12d202ec34d015e0ef402e83bb278504562d68ff080bb02bc004833106d64f0c6fc81a112ee017207ec607066240148a38108815f027408a91a700120cc405780fd120a027408a909b18ea25fc83e8121200a181c3458d79089a451c0bc8dbd102614a415c815109061d9a090d3890d16050208ac0fd015e0274037800906d6048408a93890d161fbc3998141813a238463e8c8900de1b9c4828179013a532474e8a9714ba06644708c17171607243b98681185a25ac1db899d1791048607e80af120a002419890050242050423187ab02b222840ab8509231a16c42cd87610a5e05741ff8401055e5544b1b415d890612040b6415782b2002409089050282118c3d588d106624014057815d02ae140431b8151134616cc2d6848309021d84297816c82af2414057812102ba056445080090282118c3d588d10662401407e868b0d4a1d842978049034a18f489c825905161014241801b106e20cc0ab41a580121a943458065066240142d985ad0c62069405a822b078223dc47a8a8084570cc492a838124ba202497f83fb116220f20d2c079006e0a2c0b6c88b0bc2006a0acc009024224140a084630f5605649c4415d801225ac350880707864ecc28e415980120cc480280af120a08ac2cd86ba828303f40048331200a24140578859271208ac66786ba824303f4057890500120edc4b581410242216421a8590828300241989005015e23443d5837b2bda06d424c87610a5e10d40a0803714aa222c2c081578be217820a0c3311b320fbc05a412180120cc429e88d70c2603cc94082551b3103f61f68905015e002409080fd0a6104863fd850d15fe1a849d98625219e17e435d40fd813a01bc39986e700121fec10d87af120a02bca6493890d16376c470855d171630b45e4841f0d02030207acbbb172e2ddc5de80eb8d020482072c8e3160502be05780090d3a0562057c0091d2e04140578bc7092a3202057d3890f5e00243038cdb01ba3a5c34e849512ea160cb0089a3045e4a62004c00906fd025600589751b7a04145df404d812a0b52021c00b20d900260268009008501fe4aa82128087024c48284ff064a0394008806f188a306c23a8bcd18ea0cbc3728f2f0156111a004c093009a241427f832501ca0044037800901d6156418d9055188a306c23a8bcd18ea03d462b40098126013407e8009120a13fc00880430662055c124807f02820e1cb25826f078620cc35888d70f2202bc808929482830044242814080ff024c03f81578902097a03fc04300120d1c023804d120a13fc9498881012603f4072801100de092403f84570906121471b801b013a0c6c82a85d31256159c54f84e51482205c7458c4480ff0cc403f838681fb3c948a4407f8126097c0218009068e011c0268011066201e413784b1080220cc03f938511ae02bc87584d501fa425c80888f5042503ae242809680ff010c049833104de592c15782488013004400480430146204a004c04d120a13fc072804301260cc47f9800906b237b43d1885d11e6493c1c180af09be13540d2404d920a13fc19280e50086024c02685b900fe0d64400810c80ff02ac03f804d80220134055832c809b013434a890509fe03940088043012603ac0ab8cdb228e1ea415c8109089a14a40b680810906057477b416d920a13fc007876712aa3b2a0abc011051e3c1415882c32502131412f83af113903ae4328add046603ac4688f050c220ac40b68f9d250206741be85290cb2404c03640eb95ba2b8c1988cdb228e1ea441681570809013619b804d01d50cde021890509fe0c9430b80e5015651b404e40eb81ca108466d8043120a13fc192861701260cc41ed91470f520cdc47a8109123e407421d8d0301d602d41f783f5070e4b6441e404d81ca108466d890509fe) (ReplayFast.packedGroup 6 0x64604e8191204d066606f91af06ee15cc0b38fd28323025400481c5271105f64108297103d05e60d38095001205da0bac2d50016025400480032a4a2c2a0b9c2d50016056404a8009000602744bf88f91af2129c60684531701056e1db801482b3025463a809502b6004416a800b187a0564298815fa74a003a0acc09502be05641db87c282b3025400882d5001630f462786a7274a056408b81311825057e04a8531012a057c0ba81731af905d604a947882e7257463a416d86522c4c314925482bf02540af41639a4a13ec21b415f987a002c0af415d812a038c3458f8e82b702541a5815d012a056c16a800b187a35fc4048c7482bb02540ae815f86960b520aec0950782056c004800b187a1a2c0ae88091ae60274223817482b702540ad815d06f21f0a0aec09518e9056e04a83d482b3076c04a815b02b231c20adc095170e0b540058c3d049611d20acc095170e0b540058c3d22c2086c0ac804b011a51920acc80708e904c604a947900a3009403780950012000c028847f18a630b45e48b8b0cce0724645801104160b54373918880a3239c5e08c2517061a040e48c57004a025400480030022257416a8d3f00a225448c4412b977604cc095411f8d16268c52f80ed02620374474809b001e0254004800318ea2ebc23a8c31179a03ac4e2800105aa255408f4157801e02541c487230b72185c409807082830254004894a8263003c60d411f9afa35e42fd8812820b003c9e1800f076e012c04a8f2301ea0d44303868b1afe204c2768f3e81eb0edc4aa8d7d11fa38f412d82eb0c8a37c206ecc8b001f002400882d50016003c3fd80dd18821a2c271809d2a9a51340058c410d1602548608009000616e46ed8bc901cb50a40008a1481bb004416a80d3001e1a2c27186ae81a7002c32080950012000c6068c3d13ba2e840498c231f661fc46cb8a93152e2a644e38a2914ba265c474809b0c2e2e041b983a9007e14840e083ca801f004416a800b009602540048003001e303461e89dd1742024c6208c23187e3ecc6cb8a93138e27ec82b88e9177e026c79183b705d62e0407680ea801f004416a804b012a002400188ed0d16003c70580d3182e31c45d58b8b185a0ea434080dd061a05c44ae824d1b7a026a06ec1c9075200240018b6f08a6285c37189c70c29034e06986b91af9034e069800f801e004416a809500123cec06e8bc517922d0c012806f11d2257469d809b1afa2a4c1e18827138e297c07680f481bb003c00882d50096025400480030266000450a80dd1afa257404e845f11c2409c046942881bb004416a8133001e23b406e809b07b2049c47286e3061a23a44ae80a703cd0376004800300220b5400089c50266003c10b80950786209c2728a5f01da037408280e517562e2c0758c2c820b2ea45c480eb185503961b5801105aa002479d80032af246f428f86ff12ba410a06ecc71174e46f4637400f80220b5404a8009127e111c8608d7d11d2026c1db882714be18741ba8467001e3b2c11680dd0266254493a8c2881bb2eec4a88bc481a70edc06a409581a613fc0058c4501a613fc06e8691000a0254a2640dd81ca034e00280dd01a61254a2640d389fe041400291290139029e002802500120e14303868b00aa029c07180d30cde17b408f80312c2e064431a8727134616b4804837b0f524c2a08fc68b1006047c13340d381c63c3c06941278d16181c31c922f024e19ba064c00912aa0982053c0090c0e1a2c06487a3039a047c6b18fef0c761f640f7857f0676029a064c68b0c0e015440987911afe034c01883d9069e0dea02ac005001237cc4ae888901923b2416389370c0e1a2c4be82f905e62364ac08fef1b0d0026004805524f904ae0be82d481ff08d41d640fd8d4220043124055801203f402a944c81fb0024a54809a80631a2c30380310c76144c268812a81f7082418440e5800a027427f800b20d50356474809a815f18e431d85030e4d02ae475809a813f177c2e98798812f005404e405d8c6e3fc42dd85ad107100de2c78ad10b5a18f2018c68b1f110056472809a80130cc40048015004a1824098809d006240148a4815f02c60a2c00d8d93234d00c600a82cf0662002430488d70156025c02e83bd07860edc0188259036a0cd2018c05d076e005416782d5012e02ac1e183bd006e0cc4004860911ae009404e813108ae120400d80af02b644e46ff81b514ee050c06a8639013e4a5c47a88f709ca144c3e280650b622a0410b8ac10061035630486e30e1206e494c8a970c76297432e80e4815f0b3c16a822d004a027416f90f70dc61c0453b81b9152657ec4719069178230943fb91e6812f00540128009015601742fd8096815701749d983c3077a0edc00a82cf0662002430488d70d42225c03085d901561e9c8b5880102c60964312848105bd02ae00a82cf05aa009402e83bd00120edc1e186a1112e018405583911bfe0cc430488d701aa1b8c01b809d0fde06644708c1718fa266c5e440ab80ba0edc1e180090d420054304889700c217641988a1a80bb00dc00a82cf0662002430488d7004a017457f86a111fe225c403806510ea1f2c4b5846f035a4e1c21e405d806e0cc400a80090c12235c02e868b1afe35f47d6922f0c763fbc9ba80ab09ba3d342ed8633053a43fc15f83908157002400a81311bc2)))) (q (q (q (ReplayFast.packedGroup 6 0x55345e4821b01c9003e014809d100e003c7904029803e004416a93a512ba00ac34586a5002e0564014805102662912015c95d003e4e946b98809001e49f4014c01702b204ac83e8050803f004416a800b002e0254004800311da2efc049875513ba31046068d97152627ec470830d12ba007c02a8b81073e00a42718087097900a600882d50016303404a8017177e277404987550012000c6cb8a9313f623b462088e1061a007c014805512ba1a5492e800e803f004416a800b003e1a64a9c401f92ba004416a800b0012000c27195f92b6e30fa00bc017079e00ac008963305aa007c0058c4111ce30e46db800e8057016c00b401f802e0f3c04a813500e21a9406f883100960a041bb819901fe0da40b38d3319aa02ba00bc01702b20024001802b003e09441e680310082044c019829d00de0fb402680e31afe0b542c681010fca306c373840f15b22a4c54a8a97153229b45398a5d132e2e3c649881f104241442bc829b053230c40e486e704ee1a046458c810ee6435439a8537047e1f8a026c0411836010414e815900de0c6400f802b008200cc1f68017053a05648a7835112aa3aec3f2806f0012000c6228c3108ea16bc640809b09ea130427e40418062007c008959312d20132018c031271100ce00f83cd005601244018fa307e100c600f959327ed007e0158033001e49f40158033001e00c416a8159012a007c4a88a7f2181007e00b803105aa00cc02081dd045a00ac10b8159004a01bc3738095001e25746de865d00520edc0b6816303d6263c2048911152629945a98a8d13aa007c52c80092912038422882bb03ca050c00187731b221dbc6d595790b3a1af435f84cd073501060158033001e4e22019cc8b00560354473810518ad00c601580170062026c0198057019100ce32580318022322c01889550d5d00c60188329076e00ac0088e3d10261efc30088d6806300440158095006236f435880f50d5e0372018c955013a238406e8f20805700c4400804100660edc71e8aff01260e640154041806220041e6836f2c3e0c741138093122e00aa019c031034e00cc0088041037a024c02a4041802200949d28174806700c400b803304fa25541a480c88067069c04a800904fa00940bb4031802e056400480030062305c5c5803301360e54645801105aa08b49a3824d02e100ce01883b7012a0c5c16a800b188225ac9d28c8a806300cc03780310c36002c16a801101aa0edc194804105d634f4997833301ea1aba020c3b700160b5492d891b03a500ce00b8095004a0104167809d02b625aa018c01702b2025400480030d6e03541db80310d4236f46ed893f0fca201c357895505aa511c373813b121e2a4c5468a6513aa2d4c64087b70f6a07fc2729489131e0384a1a84511fe21aec15d816702521afc35e81e5099a16641cd4031876e0d740154017802e00cc0188093088a015202bc8e901b9015616a817500165a52018c0090006005c049806f0066056404a8031229e015400882d50eaa002c4ee8029188230345c080d3081e0724ac98efb0e66027202ac031076e005c019809507da011c4aa8350808f23f482186b080630edc00b8093006600ac018804700aa074c92d4055812619e402b95ec808f0024400814e806300cc00b8093076e00ac00883290012246c7f380f505d657b408583231a7900ae04a82d50eaa002c01491171db900a604a800b13ba00240018c0d1b2e2a5c52e81591702072494981430ee5005e0198009002e0dbc3508047005203f401583b71b7a376c018816d100e234419981eb03e6091ca44898f01c22b9c1c78d99021e40444aa840a8057005c0148097274a5172014c01706de181c01580310052057ca264031802e00ac1b795ec80571a844008dd6805300cc00b86a1005234cc7cb852702c234a2014c0170d42181c80480cd00660dbc0d38095200a0dec31d802b006217b49358025005205ca018c00926961e1a015c09b01de0c4a00bc033002e004401580e30c0e043480488132bda00c46bf834f00f500ae00b81d30625005e0198095001200ac00b84470b1a564c02a83b703ba57b40b681f106bd005e015801700660024053807f27ee01541db81dd2bda05b40b181eb06bd01fe16a8159004a01bc3738095028600241e6959311fa197403f40a7a71200ae00b8009006602543458d7d1af236f41e6800f10260db40bc4017812a005c4bf8d2d00560574007402ba712005e4ae8017076e029ca2e401792ba025400b802b0d1603e2015c00911fe00ac40982230432059c088863b0c7246342db9617297d04461aa85ca80570094004802b0f4608843e7959102ce045431b40f992ba0094037893f0cba0b5404a814302b21b9c00480031836103c77d81c908e9005e16a8159004a01bc373895d127e00240198095002e1974345814300ff01fcab0401792ba00940198095001203e40c480e10322263c1b080a711a623546998111002e0684595805c834306ec292419181c20094004943506a61144802923d05a2132403d40f987f20d941b488d5034900ce04a8009079e06440d0813500e21a9406f80f9130e2554019804b05020ddc1b48167034b50d42a3403381be1a941e78071012a04d400480330ac2481c1b2934d0c7d06861e781a12c66016a0d0c28305aa002c62088e718725a64069880900b5) (ReplayFast.packedGroup 6 0x15e9028fbb22d901460018ce503060cc42428381077e0ecc1c4803107c20dac9eb8881111e006c0cb8015007a16ac001894f004a01bc4938c9f192a320c8a88c8d183a31dc8278b911216342c0e48a95025a29cc174888500e500ae1988485070e00c4012805110ea015c0f9802b080e06cc9eb88a30425015e198848525a101461988485070e014446b81f7049101460018331090a0e1c0188025049200640f981f50056101c2048083033606cc2c9818327ae084c457893f007a327c64a8c83191a2ec40cf87eb152655e453284e528ea509c5e78607086a1c842de4031800600c41988485070e01440fa819d05ee3eec15a806500c20b348638331090a0e1c1248ef1062223443d285c70036223c9eb80558ba22322028c331090a00c41c3805103e60bdc1fa877c80a301041988485080e06140188387002a009443b805100aa015c124897d003207ac01592dd0fb6020c232865b0caa152c29640578006039c49f802f002a00c4028818510ee060c0a28409066212141c08387004a0214040936105fe0bc409e8f0527ae02942c9872d00b2015c3fe88bf29be14b432b865d00b60ed421a86b50b7a1b8c0c0803d18ee03045c8405b8006009403783df1de63d4c465890c80af23243ed85b100ae17fc2a4865680b30d5c24840578b62411c2ff405583060cc4242838700aa092417f867d27ad01561988485080e0e1c01287a703d600ac0d992dd0fa90146001818510ee060c0a28409066212141c08387004a3f641d98ef1077e3394121826b0fb6253c22a84e500a23a8c02a816702d61acc0a84055804a01bc7a9890d15262a3452089d50c42416c35f405192fa3c1432a93d70cb6152c4478ddc806312141988025006204fc1ff4031806212141988025009a0bec9eb80510de219f4084864d0f4a336a028c003066200942428031009a0bec98182f700aa10046f593d700a2260202ac02506621214018804d05f64f5caa887a500aa19f432688d680ab00c40128331090a013417d93d7030601463a593f6809b1df415a80610c9d00c62428331004a011c1558030808f3ce4015403180624f5c019810b0036010e4478041807a00ee0018c988067000ca134031800600b64be942680570ffc13f84068053033c05a401f80061bc45b1894e802f0abc2408314802b000c46d40119512119c448801a801f011440583bf004a17f43548f9b005a1e7c3cb856d031a16dc0338728801b000c56d8c05192a05340a4830880170e9c2db82a91e0615dc21a934c80130594037803d000b000c63b8c1d17222f3c64f839f2735000e00180091915000e47088e7001200340018005079223b418689611afa315a004c00d000600143d09389001a000c002800f0a6a1ee44bb88a50f4212dc0d4927c800b00340018005001200444bb82d51dbe002ca9c400980b6001600680030792002400582d5002225b403e8441000a3ef409787cd0d950016002800f0a6a0034001800900160b5416986b1002200541c2806a802b000c002800d0012002c16a807d011e025a004cc410d5e3114002800f0a6a00340018f51005e1ac2002c00d0006001427f922b0085000e001802500564e24049800d12ee41dc00785350d160fcc6be8d79291e50f430c81268007005400b876b003e2efca9c8c41001a00240018029187e0d7416a8755082a00c41c2822d122231145498a651fd237e45d04031802a007c1ad4029802a007c0148c408057005400f8c448053003462291cf01a9007e00f80170ed623b4014830d001a0d149fb927d001a0de40d440299e42007e006868b0052523c645801f0d5d00a604d8563003f1a2c0078535001a25841a284171af2268c04d866f0c3223a42718c8a802f005400688ed002e007c61e8c710d161fbc18688e9082e026a00fc015001a001404e869b0566310200bc0a928f10056006800b05aa25b4008820d1916239c62b8385011252aa007c00f002a308c0058274802b005400b809b001a105c34a8058802f003c00a8017100e52a200bc00d12c235bc1b580170b160b5200bc00b1f6100560079389013a409c34a800d077a505c9518350801f003c00a800d00764f0a00ac6a1001a105c04d803b2951003e007800d184a1a2c00a84170c5e026a00ac09d001a14440078c250d16003469b8014801f02ac0eb8641001a1a8420b9388801b003404d88e90051003600793c30056003430d809300160b5400f800f002e025400489550692410c227402b801a186c0ac801f012a00c430b914f002e055c049806f0dca003c004802b000500c6007805b001a002c16a801f046e0f0430d8093001e005c04a800907da2554023402b83c611d2006c029003e003c00b81590012000c0158535084200c4019802500de010460d8475179a571456b8c450d16038c73682d50b1a0404640800d1a75011e0a08047016101061e081030d3232dc856838b11f900ce01883c1003e003c0ae8c448063007c00b802b0a6a02540258031013a53ac345808d1346297c076800f002e05640048003183611d45e68baf16764acc0754031805614d400f8017001e016c08f8c448057003c051800f186100a60078c8a803f003c02d800f18364e2400b800f014604c2007c01f0052003c04e944d1e420f040ae400f812a00a4223809d003e004416a80170012000c00788e1289a)) (q (ReplayFast.packedGroup 6 0x25f449e8457004a123c859948b10f20ab42c7869700c650d469a8008809b000c40a897d127a115c24d80251e0a154c32988790d2e1a240f0801b0eaa1c842f0858902125544a94848f007a000c7fd85890b02126c4a78c77193e320c5d88b9117d607244b9812d179e102414f804c80bb000ca13800300d601e401e8c8d0f1a000c02e8c050086320c42d88591b0e210c02d849b0062222403f8047179e007c5a581df176101fe0819043004a07f41da80db12820ca449889b710824aec32d85851e0901e6001805911b6000c012806f008600c402c805b1086017403e807900ce410c0358d8702de126c4a780610dce2a4c54b8a99148229744cb803d15b6320c6028c8d172200b420781c9065212846b18675188e1dcc3bc929d0406009c398823105ce28cc183854280fb000c7f1407980ba05944448457127a1d7c3ae855700ce410c035803d00e73cfc0164071807a01b60018c77193e30149cd8b9080d7000c03590430f1901ae00188890062016402d849b1b0e017446888d30f561ea4036882b117601ac3ae893d0bc2522c29481090f8a195432e8071016a061c31e86b5007a007a038c00301ae033c35a406d804a041c3af8153127a02d422b80cf1fee0022035c00300b2236c001801b117a20b43d487ab11a6234442d8d8710860164018805b0936253c021888900ce122c084831506064c3401e8c83191a2ec43f58e8d179e3fdc1b381850169019e001878c80c34af47d28bfa80bb000ca1380031b0e222402e878c80bf25f44988faa80bb4f5c146866512f9016e0018889007a307494d802f22090166444821f12ae215c97c8eb300b2110c1e98ce080b3255c97c805910ae087c44480250326112c16b82d1044a4d0c3d48e4726ed016642b8957043e2224508891f24020f4c7c34031800600c2028c003072e2fac17a8c1c809f000c62c8c33188e43b464140438006010c018c963111212b40189104809b065404c4043807a000c3d1888910aa20e40128c7700862e4402c802f0976083c60e89570392327c827804f009a23243fe87ff0cfe2ec41d48051179e016c3af875d0aae4eea02dc003111231dc02c802f041e30740218b91039221543d184bb12ae327c012904f1072013c02688c90ffa26d449e80ad28961ad4ad3865309120a3c2ab4051883e04b493f8efa809b000c42a88890f4612ec4ab8c9f005e307402682ef059a25f4190893d0592115c5e785ab073e04b2027c0250b52173445f805c8087000c56d87a31112215441c856f009a1ebc012881b00a21ff402181cb188e016c6538061009e0b9464f8055127e259452689b1183a290454b805f0c41018644488550f4620e402887fd004a018202dc7fd004a00bc02d80618b52173402ec2730b1d016e34b88c905de0b3419080450ad615b42948ad080a3000c63b87a31112215441c802518664654027805900a219743398c470c0e017457585d5097d01660019412809f013442a888912ae013c47740558006009403785a7193e413c35e4051803e000c3a3404d90aa032a00fc003005e30741078889004a30cc63b904312ae327c827801f127a4f5c8578c05188e103c4868a931482188427295a700ed007e001904312ae327c1b5802f183a22244938adb0e5a25f449885bf05c607f45d88bcf0b56243477d839d003e2a4c0e381c3142a29644fd90a90ede179c2a185410a2e283c84f846d2561011e0018889253630740188c770cba011c6578c332086040c33982ad188e42bc4be875d126216fc6468f4d136a07f45d89521179e210c42a8b4b1905011e001865d0062222494d820f004a00cc821810303be255c1568bb1193e14a4293904f0672036449e81fd070e42844be8bcf05ee0e2403691750f462942021c855028d00b60018bcf12ae24fc444929b193e16ac0128031209e243454689d5152627ec00f8a59142a307463b8adb00de2e440168005073e0724209872d08b6203416284930d7900c64b18136803f000c0128d8300020c3c0c1801f209e2432016c00325360094037893d27ae24d422b8c0512c60012015c031090a0cc4012802b010200b41c3936105ee0ffc20380b3030a04f2016c03d000600c40158025010a121412a82ab05ee0cc40218f0519b6042426b82fb27ae1d2c32481030e5a2a94150802d127e01bc64f9151172231dc82793dd14b2326494d8c1d03923b6c8158773188e178c33f8151050a13ca021c00300560094042848504aa0bec9eb867d0306431a016c081010a1214198802526064d6c17d8254805700ac0169303042606dc7cd825c805b000c1988485005a1004204802b004a013402381fb11ae01441498121006224fc01e8c9f190645445d880551216220454993d714ca25f427b95071c5100b60018331004a1214015804d0242011c0fd81ed035e5114021802d27ad015e0018c9f192a320c2d5957880a3009402b8dc900a2193a02bc4850fda0efc8758213127e4f5c4408331004a011c1498031081200f402ac003193e32546858c8280a3000c24287ed077e43ac10993d7066200940908e4d008e07ec0f681af04ca52b40c394450c8a223c04f8980809b1df40268252805700c42428331004a0e1c01582430efa01440cd80b300f204f2028c331090a00c41c083b319ca0e1c121805704e23bc40c1805104da25f409280550eb1) (ReplayFast.packedGroup 6 0x194018807f101a07fc0bd82a5008e0364038802d000a01cc98280ea80e33bccaa990ae80cb01bc035804d0dce0c3c0488a99132e2a4c51489c706d619041148065005a01c403e8047007e11743f885210795022e4ab8f91013a3c72010c02501ca0c34010804d0066034c06e40218066210c04980e5061a0174426884b004200c400f80f500620174425884d120a01ac072830d048200dc372800300be024c00f80631086019c015830f01222a4c54b8a4114ba022c07980af005a02540e48edb0c461de439880c2815f0ed47d180bc811700c400f80af016a022a07ac06b0006017c3ff87fd008e019c079c0370ce601bc320890504821b941b5802b061e02445498a97153229044e38a5d132e188410184e5130602f401683cb04ee171476d4021920a01ac12080370dca017c02e801f00c60cf45008a8d00662754033802b061e03d407987ff0ffa01bc010804681eb0904372872d12fa1afc35e914505c6052c07840f380d600dc02f9317005a040c20f833d0006007c079806f00fe0084406804703fe1a5c3ea88d10ca903ce035803700be4c5c016810314022a4c4fd8a41083e000c00f806301c60efc0ef8f05008e00e4310899509ca139c10a87d30536420422b89cc81df00bc019402180d619cc02f8003011e01fc50090e7101a2a4c06380bf148244ac01040e5924e0232071c7a719f9037e3d285070fa50376474805880a3045c02f8051075210a403740db844e365416087da8117007c01882270766022a032c6070d1214348be89831fde0b6c2798065019100e632e90ad0071024e049808c81af0a6c00e40d58dea3ca2049c7af012600ec01980d300cd030e06182e681a7255c234821c81a311740a583e6819f00f4018401b92fa042c08486530a56006a066c94105fa07f2065c6eb039d02d63d280b481931adc3934023804611c2060c8452ad900a67828028817b0ed42f940218042159205acd3301a102ce4b2849e816325941c640af87663d12056c6e51ee902ae4058d588153181c15e40a7807a018a052c3c50049016e02d802a813f040c1f58f050abe191c37582451cf2027c17c830111a6036426c8840801f202c6ac8963001d028e5e8804d0742307a04fc103077e0e0a014d59d0051000e001820e813b000c11c409b8006169a04cc0030b7d0076001801c812f000c3424095800619d203bc00300ed024e0019150811f000c2d5408d800650ca044c0030cc5021e001894e8107000c8a9408180061ef203fc003232d01f6001867e80f3000c1ee407380060f7a037c003176101ae0018c7680c7000c56d405f8006307202ec003192901660018bea809b000c64f4047800630ca021c00318b100e60018ca6806f000c623403180062f3a016c003172100960018c8c803f000c6414019800632aa00bc003286600260019427007a000c00480590062016c24d894f008600940378c9f1906413c00c80672086005c6028039005a00dc023801e802f002444493d7002e25f201cc003003200246028067208600b42df90ae8033000c012803100b2327c8278043190631dc004805b111201bc00c8c050122103c5498a8d153229044cc8997007230cc7ba8c47009a2fac22c905107ca2e4414988d9074d01363039009004a0ecc194900502120dec05a838106c606c40b440398006327c8278c77180a024454c89970936253c01b860700721a248048b91019a41442f6934b17d60ecc194952f02220d8a01bc0030a6a31dc6028091152e29745498a41151a323456d849b188e1e340ef86751722080c0138621213a072476d84ef018602f411887790e6228cc17385430aa20a54103823d13510066001888900321cb402640198006222402e832b01ce00940188059193e413c02d849b129e0134012806f12fa017c1579103081220f40a2890d0ade292c36040098006017402c803100b6126c4a78889004a01bc00c80850102155ca888009127a1cb403182af1bc620ec41e840911a61ea42b79103028a029401b87550d8226c454b803d121a327a031c00300623f8c0018009004a2224021803100b2016c00c893d0e5a019c031806b03fa24dc042805d010254442ab849b129e00f464f8c0517622e44048840f03922a5c54c8efb14ba265c32e86750cfe01cc8158af3019a1ea42f18305089a17b4464854d09e501ae00181bf0006126c4a780152aca2a4c4fd803d19061b3c602406380060094037803100b201f437388da8013000c00c808500ba222404095110aae016c24d80590062010c0128457090e4a1424582f3095e234c3d4858f286a16a43c088c9126220542a9959d2a520f741b18008803322244be893d0032018c19c806680c7000c02e805b0936010c44485290baa173c40a883d11920b342fb4019800622244be8019009b4f5c3c64019803222244be893d00ba016c24d80590062010c026848f2166522c43c86d9092e23447828f0b054e20e41908063225a2322026c889127a0164018805b004a01bc19c806b009a196a035c05d00b6126c44488d11e0a03cc41c82a70b9a17da026c45700f10066001888912fa24f422b893500ba0164018805b0936010c012806f117e205402680190f560b0c41d8839104a07e40f9806300d601e6081803d00e3000c5d88b91075201b2035c025127a0ce422b806f02720e0c1c4807080c7))) (q (q (ReplayFast.packedGroup 6 0x24243768c3c80030004033808d019e00144b18013007a017c1cf80da800b0004033808d001200ac067824107120014009803d00e6029403f805f011e000c031806b00ba0084187806f073e34ec373802d15262a545468a4114e6266444280bd0096011c4738043013201940748039006e43f44e580c90c420cfc0be84e70fc2221c00e829b03d1001604680cf0002019c0078005007a01fc02f806f073e00b40328032800b0004033808d001200ac06782410712259423d803d009a00940358021061e007c373841512222a4c5328fe900de0c7c30284c700ae062c02d800520763852002c31f12ca02cc2658269085a1d62000c08d00ce022c01e800d011a033c003802d009a0024033802b061e000452c8a15082a00cc0108063048201ac3738911152629044fd90b506820d0c7da8037016e02a4023807d005e017c0018005039209dc22d8efb058a0062003c0670066093c01e8067006602cc02f804d001200ac1878001142a1054012802100ba018c120800300d6018495086e721922a4c54a8a8d016e203452089fb14e622140088037083a02fc0be87df110e153c003806f07d6077c04c8f05008e00e431084f109ce148c102801c800f151405f85f50836001c27580f10c3e133a008d373215e0044779875d1bb900662f481a2802f17f413c801703564d92008c7fd0a1a004200bc74d0d1e1e7a008c6070d1a01a47f7966c801b003c006808d12c600cc03386070d0e0dc428c801108f6122c1c98052801b02340068003002e00640194017801e00f4018808d001a013c49f806b009a0904373801f0066002402e802104820134031860701ce0c3c20a80e3122202dc5498a8d14ca27ec00b919913aa1ed410484e526e600d401686891f6a02ec02383090f6613a41cd86c2801b00f4035804d011a09043738031003e003c006802303722a4c54a8a8d13f629cc4cc89d50076006402f808f133a2034037820900ba0084120804d004a019c44287dd005601944108d0d061e00b414c857b017a4d9c00e403b80ba01ac02682410dce018c04d927d00aa1afc015830f1a4205240a6821101f5006601780188047002400c400d807a01ac026808d04821b9c018801f001e00ec02f808f1402203454682110412275405a8023013649f402a86bf00560032011c04d00d60904373880d04220174010804d00d609043738a01152a29cc54989fb14ca2674037802500ce2214032802b005a01b418793671f6a116c22e8022807700f40468033005e00ea014c0c3005101ce06180a280db030c036405581860152015c0c300550016061800480b7030c16c40158186005202bc0c31dc1013e0618082809b030c02640458186114201ac6370c761b8c05b80e2802f08448cc400f8082030c007803d009a007c018803700d61bcc00b8067008a021c02f807f006a0e7c799806f048200b45498a41015a011c025c1df00650116061806706d600f40268037001e01ac379803100c6126c04689270482002402d802100ba0c3c20a8911151a26644ea80b30136015428a85550d7e1724a2f814b05da11aa00bc0c3007a013401b800f00d61bcc018801f00c6004c043805f011e005c799805d152a29cc01a8241018e3a1440680bf01ee082410880c1061234343ee8024806b030c01e805f001e01ac0268031006e021c3798f3315264c5c0168a65002e008400f830d004a4a747f488e3289a011c03781df0085004e077808c801f030c01e801f006200dc01280df009e0e24033800f008e01dc04b87e90cc2010c009807f013e01bc02b80cb01020214039401392f607647678a7d0196012a007c0c3009e019c01e80310026017c03f839f00de00b4055800f2711004e0278389007a00c4009806f0746023401a802c802725ec02780670712037c32e880b008a1d5c009831f0112024406c8eb705ba222c3f68d5b074a0eaa027c0c301be00f401280370062007c026808d048200244b186ed0042037403780b1012e013c1b880668163030c01880090042013401b82410dda02c404780e3018a00cc01680ab00cd037606180090042013456f841501b9038e1a18dcd1221024618f801312f60ee406c8091048a090c73986eb1e0a49ca022c0450ead037e061803d006e00c4026808d048200244b1802100ce00ac18784151396031406dc0db005903760c1830e81b70dc40194045863e0f4402240c7884e1bf40638e8481b3074423c84c681a7279413140cd819a0f5c4a040758766089c03a8941294102ae05580ca81931bbca46409f80be0e7c03f802d013e01ba061c08d00ce01040698032817b052ca5b40b5801200ea011c0230a9d02be29f853b0f69027630386688127181c0b384e104860cca048c2870512202c0244045808a202c97f82dd0521008601d802100ce0234045c9631b020a8c19c859480e70ce41d840718ffe036a010c0210075019604c90ae8043039418680ef006603941868093003e0084045804d00ba212c426884300c900a61d385071a66181c34683a724ce16dc06494c5030e0884014406580ce181c120806b003e022c02686e70006017c031802b061e02445498a9713f6297403287ff0852037c071803101b204247ec897d215e195401680050cba07241cf8fb508b646240d1877880cb01ac02686e700be0c3c0488a93138e103c001802500de) (ReplayFast.packedGroup 4 0x4a74120805d0dce242454a8a73110a2a5c52e8a931482017c016800d039203540138203046205f451988870a85001e0338033007a0054009805f011a0024015830f081e0dac30d80210482009402e806b0dce000c4848a9514e6221454c8997151a27544cc8a93138e299400f86410c0e002c03780070fd639540169019075207243a18af309ca03442a28257137e288c091865d0d0218ec27c80b70d86028408c400b807a0054303801300be0234004802b061e103c01a8021048201ac373800312122a5c52e8a93138e299400f805d004a002c00d802d03920064023804900fa1fa413b8efb1b7e02bc39681ff008600bc0c780b7008a046c025903f01da090c778865b009a14ac19c401980361a2400c400b8016015a003c00700cd007600e87ff00b6055443b803900750006028800080b701c40004057813a0002014c0290001002e005800080ab10a40004053864e0002027c80f0001013603d80008097529c0004043aa5e000201dca83000100e60708000806b0ca4000403186c60002017c3650001008e1958000803b089c000401b87660002006c095012e003404440198002024c194860306721fb49f3801b0701005e15b8000802300042148074801f00041da811c801b1d2c4b18016800f00040668a848003000402040059f4a)) (q (ReplayFast.packedGroup 3 0x601e8015011a001c120806b0dce004c001805f001200840128607005200b4000801700b200641878023003a013c037807900a608ec0178031015207fc2048047121e1fc401f80d31525006600a8b2515b1005e01e80150026017c03581c9000e000404682410dce000c012800900ba00840158055061e01bc56c840f152a2a3454c8a73133227544cb888516be1d0c57980d100170c2c053803d001615ec078814902fe0fa405c80d680171b0c1f18822800f019c01e8015011a00240108025003e01ac0038037253a011c015830f0016005c019400b807a0054053808d00120084012801f00d6004c0018007006e) (ReplayFast.packedGroup 2 0x41011a00040458066800300cc033803d002a023400480210482009402e80010026000c0028a9514e6221454c8997152e297454689d5133200dc003806b0dce017c0158011001e0c3c037802d001a103c1d4874315e60724101800b0259)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458786 : (runProg 6 (evenMask 217) (s2458786,get4 s2458786 0) p2458786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h56 h58 h59 h115 h122 h125
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2687,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z847,Z3570,Z847,Z847⟩,⟨(R Z1477 u125 125),Z4085,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2060⟩,⟨⟨(R u71 Z311 71),Z2806,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z993,Z3861,Z993,Z993⟩,⟨Z1571,(R Z4149 u56 56),Z1571,Z1571⟩,Z2241⟩,⟨⟨Z507,(R Z3103 u123 123),Z507,Z507⟩,⟨(R u71 Z1156 71),Z3955,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1722,Z2356⟩,⟨⟨(R u70 Z661 70),Z3316,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1371 u123 123),Z4021,(R Z1371 u123 123),(R Z1371 u123 123)⟩,Z1881,Z2466⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z2722 u49 49) u61 61),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z880,Z3633,Z880,Z880⟩,⟨Z1496,Z4101,Z1496,Z1496⟩,(R (R Z2138 u41 41) u58 58)⟩,⟨⟨(R u1 Z379 1),Z2886,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1032,Z3886,Z1032,Z1032⟩,⟨Z1611,Z4166,Z1611,Z1611⟩,Z2263⟩,⟨⟨Z552,(R (R Z3207 u122 122) u125 125),Z552,Z552⟩,⟨Z1210,(R Z3972 u56 56),Z1210,Z1210⟩,Z1752,Z2376⟩,⟨⟨(R u7 Z704 7),Z3373,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1388,Z4037,Z1388,Z1388⟩,(R u6 Z1921 6),Z2487⟩⟩,⟨⟨⟨Z162,(R Z2752 u125 125),Z162,Z162⟩,⟨Z925,Z3710,Z925,Z925⟩,⟨Z1520,(R Z4117 u115 115),Z1520,Z1520⟩,Z2170⟩,⟨⟨Z433,Z2903,Z433,Z433⟩,⟨(R u6 Z1067 6),Z3920,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1635,(R Z2300 u61 61)⟩,⟨⟨Z578,Z3265,Z578,Z578⟩,⟨(R (R Z1291 u25 25) u58 58),Z3989,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,Z1822,Z2409⟩,⟨⟨Z746,Z3427,Z746,Z746⟩,⟨Z1410,Z4053,Z1410,Z1410⟩,(R u7 Z1962 7),Z2570⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2786,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z974,Z3764,Z974,Z974⟩,⟨Z1539,Z4133,Z1539,Z1539⟩,Z2225⟩,⟨⟨Z466,(R u59 (R u57 Z3010 57) 59),Z466,Z466⟩,⟨Z1105,Z3937,Z1105,Z1105⟩,(R u65 Z1685 65),(R Z2328 u125 125)⟩,⟨⟨Z622,Z3297,Z622,Z622⟩,⟨(R Z1317 u122 122),Z4005,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1841,Z2429⟩,⟨⟨Z790,Z3501,Z790,Z790⟩,⟨Z1428,Z4069,Z1428,Z1428⟩,Z2005,(R u59 Z2612 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2691,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z854,Z3593,Z854,Z854⟩,⟨Z1481,Z4089,Z1481,Z1481⟩,(R u121 Z2096 121)⟩,⟨⟨Z315,Z2834,Z315,Z315⟩,⟨Z999,Z3866,Z999,Z999⟩,⟨Z1576,(R Z4153 u115 115),Z1576,Z1576⟩,Z2251⟩,⟨⟨Z516,(R (R Z3179 u58 58) u61 61),Z516,Z516⟩,⟨Z1168,Z3959,Z1168,Z1168⟩,Z1730,Z2360⟩,⟨⟨(R u70 Z670 70),Z3320,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1375,Z4025,Z1375,Z1375⟩,Z1890,Z2470⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2730,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z889,Z3654,Z889,Z889⟩,⟨Z1502,Z4105,Z1502,Z1502⟩,(R Z2143 u58 58)⟩,⟨⟨(R u65 Z403 65),Z2890,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1039,Z3904,Z1039,Z1039⟩,Z1615,Z2267⟩,⟨⟨Z557,(R u59 Z3217 59),Z557,Z557⟩,⟨(R u121 Z1246 121),Z3977,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1777,Z2380⟩,⟨⟨(R u71 Z717 71),Z3380,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1392,Z4041,Z1392,Z1392⟩,(R u70 Z1935 70),(R u121 Z2531 121)⟩⟩,⟨⟨⟨Z189,Z2760,Z189,Z189⟩,⟨(R Z947 u115 115),Z3733,(R Z947 u115 115),(R Z947 u115 115)⟩,⟨Z1526,Z4121,Z1526,Z1526⟩,Z2203⟩,⟨⟨Z442,Z2908,Z442,Z442⟩,⟨(R u6 Z1077 6),Z3924,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1639,Z2304⟩,⟨⟨Z590,Z3271,Z590,Z590⟩,⟨(R Z1295 u58 58),Z3993,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1826,Z2413⟩,⟨⟨Z758,Z3436,Z758,Z758⟩,⟨Z1414,(R Z4057 u115 115),Z1414,Z1414⟩,(R u7 Z1974 7),Z2577⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2791,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z978,Z3782,Z978,Z978⟩,⟨Z1550,Z4137,Z1550,Z1550⟩,Z2229⟩,⟨⟨Z472,(R u59 (R u57 Z3014 57) 59),Z472,Z472⟩,⟨(R u7 Z1124 7),Z3943,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1696,Z2333⟩,⟨⟨(R Z630 u69 69),Z3301,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1321 u122 122),Z4009,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1849,Z2433⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3515,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨(R (R Z1453 u25 25) u61 61),(R Z4073 u56 56),(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2022,Z2650⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z2695 u115 115),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z863,Z3611,Z863,Z863⟩,⟨Z1486,Z4093,Z1486,Z1486⟩,(R u121 Z2104 121)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2841,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1003,Z3875,Z1003,Z1003⟩,⟨Z1582,(R Z4157 u115 115),Z1582,Z1582⟩,Z2255⟩,⟨⟨Z524,(R (R Z3183 u58 58) u61 61),Z524,Z524⟩,⟨Z1193,Z3963,Z1193,Z1193⟩,Z1741,Z2365⟩,⟨⟨(R u70 Z677 70),Z3333,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1379,Z4029,Z1379,Z1379⟩,(R Z1901 u69 69),Z2477⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2738,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z896,Z3661,Z896,Z896⟩,⟨Z1511,(R Z4109 u56 56),Z1511,Z1511⟩,Z2156⟩,⟨⟨(R u65 Z411 65),Z2894,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1048,Z3909,Z1048,Z1048⟩,Z1620,Z2271⟩,⟨⟨Z566,Z3247,Z566,Z566⟩,⟨(R u121 Z1255 121),Z3981,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R Z1797 u115 115),Z2384⟩,⟨⟨(R u71 Z726 71),Z3386,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1402,Z4045,Z1402,Z1402⟩,(R u70 Z1944 70),Z2553⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2771,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z951,Z3749,Z951,Z951⟩,⟨Z1531,Z4125,Z1531,Z1531⟩,Z2214⟩,⟨⟨Z450,(R u121 Z2942 121),Z450,Z450⟩,⟨(R u70 Z1091 70),(R Z3928 u115 115),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1670 65),Z2313⟩,⟨⟨(R Z602 u5 5),Z3280,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1300,Z3997,Z1300,Z1300⟩,Z1831,Z2418⟩,⟨⟨Z775,Z3445,Z775,Z775⟩,⟨Z1418,Z4061,Z1418,Z1418⟩,(R u71 Z1993 71),Z2586⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2796,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z982,Z3803,Z982,Z982⟩,⟨Z1562,(R Z4141 u115 115),Z1562,Z1562⟩,Z2233⟩,⟨⟨Z478,Z3095,Z478,Z478⟩,⟨(R u71 Z1142 71),Z3947,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1704,Z2340⟩,⟨⟨(R u6 Z638 6),Z3305,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1350,Z4013,Z1350,Z1350⟩,Z1854,Z2457⟩,⟨⟨(R u65 Z828 65),Z3545,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1459,Z4077,Z1459,Z1459⟩,Z2040,Z2657⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2699,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z873,Z3618,Z873,Z873⟩,⟨Z1491,Z4097,Z1491,Z1491⟩,Z2112⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z2854 u115 115),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1019,Z3879,Z1019,Z1019⟩,⟨Z1586,(R Z4162 u56 56),Z1586,Z1586⟩,Z2259⟩,⟨⟨Z548,Z3200,Z548,Z548⟩,⟨Z1200,(R Z3967 u115 115),Z1200,Z1200⟩,Z1745,Z2369⟩,⟨⟨(R u7 Z688 7),Z3341,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1383,Z4033,Z1383,Z1383⟩,(R u6 Z1912 6),Z2483⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z2747 u125 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z905,Z3692,Z905,Z905⟩,⟨Z1516,Z4113,Z1516,Z1516⟩,(R Z2166 u122 122)⟩,⟨⟨Z422,Z2898,Z422,Z422⟩,⟨(R Z1056 u69 69),Z3914,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1626,Z2280⟩,⟨⟨Z574,(R (R Z3260 u123 123) u125 125),Z574,Z574⟩,⟨(R u121 Z1261 121),Z3985,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1811,Z2388⟩,⟨⟨(R u71 Z732 71),Z3417,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1406,Z4049,Z1406,Z1406⟩,(R u70 Z1950 70),(R (R Z2565 u49 49) u58 58)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2782,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z964,Z3759,Z964,Z964⟩,⟨Z1535,Z4129,Z1535,Z1535⟩,(R Z2221 u123 123)⟩,⟨⟨Z457,(R u59 (R u57 Z3000 57) 59),Z457,Z457⟩,⟨(R u70 Z1099 70),(R Z3932 u56 56),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1679 65),Z2324⟩,⟨⟨Z613,Z3293,Z613,Z613⟩,⟨Z1307,Z4001,Z1307,Z1307⟩,Z1837,Z2422⟩,⟨⟨Z784,Z3477,Z784,Z784⟩,⟨Z1422,Z4065,Z1422,Z1422⟩,(R u71 Z2000 71),(R Z2592 u122 122)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z2802,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z988,Z3830,Z988,Z988⟩,⟨Z1566,Z4145,Z1566,Z1566⟩,Z2237⟩,⟨⟨Z500,(R (R Z3099 u122 122) u123 123),Z500,Z500⟩,⟨(R u71 Z1150 71),Z3951,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1715,Z2345⟩,⟨⟨(R u6 Z650 6),Z3309,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1360,Z4017,Z1360,Z1360⟩,Z1866,Z2461⟩,⟨⟨(R u65 Z835 65),Z3564,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1466,Z4081,Z1466,Z1466⟩,Z2049,Z2667⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2688,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z849,Z3575,Z849,Z849⟩,⟨(R Z1478 u125 125),(R Z4086 u56 56),(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2061⟩,⟨⟨(R u71 Z312 71),Z2817,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z994,Z3862,Z994,Z994⟩,⟨Z1572,Z4150,Z1572,Z1572⟩,Z2242⟩,⟨⟨Z510,(R Z3104 u122 122),Z510,Z510⟩,⟨Z1158,Z3956,Z1158,Z1158⟩,Z1724,Z2357⟩,⟨⟨(R u70 Z664 70),Z3317,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1372 u123 123),Z4022,(R Z1372 u123 123),(R Z1372 u123 123)⟩,Z1883,Z2467⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z2725 u49 49) u61 61),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z882,Z3635,Z882,Z882⟩,⟨Z1497,Z4102,Z1497,Z1497⟩,(R (R Z2140 u41 41) u58 58)⟩,⟨⟨(R u65 Z396 65),Z2887,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1034,Z3898,Z1034,Z1034⟩,⟨Z1612,Z4167,Z1612,Z1612⟩,Z2264⟩,⟨⟨Z553,(R (R Z3209 u122 122) u125 125),Z553,Z553⟩,⟨Z1212,Z3973,Z1212,Z1212⟩,Z1754,Z2377⟩,⟨⟨(R u7 Z706 7),Z3375,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1389,Z4038,Z1389,Z1389⟩,(R u6 Z1923 6),(R u121 Z2519 121)⟩⟩,⟨⟨⟨Z164,Z2753,Z164,Z164⟩,⟨Z926,Z3712,Z926,Z926⟩,⟨Z1522,Z4118,Z1522,Z1522⟩,Z2197⟩,⟨⟨Z434,Z2904,Z434,Z434⟩,⟨(R u6 Z1069 6),Z3921,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1636,(R (R Z2301 u41 41) u61 61)⟩,⟨⟨Z579,Z3267,Z579,Z579⟩,⟨(R (R Z1292 u25 25) u58 58),Z3990,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,Z1823,Z2410⟩,⟨⟨Z749,Z3430,Z749,Z749⟩,⟨Z1411,Z4054,Z1411,Z1411⟩,(R u7 Z1965 7),Z2571⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2787,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z975,Z3776,Z975,Z975⟩,⟨Z1540,(R Z4134 u115 115),Z1540,Z1540⟩,Z2226⟩,⟨⟨Z468,(R u59 (R u57 Z3011 57) 59),Z468,Z468⟩,⟨Z1110,Z3938,Z1110,Z1110⟩,Z1687,Z2329⟩,⟨⟨Z625,Z3298,Z625,Z625⟩,⟨(R Z1318 u122 122),Z4006,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1846,Z2430⟩,⟨⟨Z791,Z3509,Z791,Z791⟩,⟨Z1442,Z4070,Z1442,Z1442⟩,Z2011,(R Z2617 u49 49)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2692,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z856,Z3596,Z856,Z856⟩,⟨Z1482,Z4090,Z1482,Z1482⟩,(R u121 Z2098 121)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2835,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1000,Z3868,Z1000,Z1000⟩,⟨Z1578,(R (R Z4154 u56 56) u115 115),Z1578,Z1578⟩,Z2252⟩,⟨⟨Z519,(R (R Z3180 u58 58) u61 61),Z519,Z519⟩,⟨Z1174,Z3960,Z1174,Z1174⟩,Z1731,Z2361⟩,⟨⟨(R u70 Z673 70),Z3321,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1376,(R Z4026 u115 115),Z1376,Z1376⟩,Z1892,Z2472⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2732,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z892,Z3656,Z892,Z892⟩,⟨Z1508,Z4106,Z1508,Z1508⟩,Z2145⟩,⟨⟨(R u65 Z405 65),Z2891,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1041,Z3906,Z1041,Z1041⟩,Z1617,Z2268⟩,⟨⟨Z559,(R Z3235 u61 61),Z559,Z559⟩,⟨(R u121 Z1249 121),Z3978,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1783,Z2381⟩,⟨⟨(R u71 Z720 71),Z3382,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1393,(R Z4042 u115 115),Z1393,Z1393⟩,(R u70 Z1938 70),(R u121 Z2532 121)⟩⟩,⟨⟨⟨Z190,Z2761,Z190,Z190⟩,⟨(R Z948 u115 115),Z3735,(R Z948 u115 115),(R Z948 u115 115)⟩,⟨Z1528,Z4122,Z1528,Z1528⟩,Z2205⟩,⟨⟨Z443,Z2909,Z443,Z443⟩,⟨Z1079,Z3925,Z1079,Z1079⟩,Z1640,Z2306⟩,⟨⟨Z596,Z3274,Z596,Z596⟩,⟨Z1296,Z3994,Z1296,Z1296⟩,Z1827,Z2414⟩,⟨⟨Z768,Z3437,Z768,Z768⟩,⟨Z1415,Z4058,Z1415,Z1415⟩,(R u7 Z1976 7),Z2579⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2792,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z979,Z3783,Z979,Z979⟩,⟨Z1559,Z4138,Z1559,Z1559⟩,Z2230⟩,⟨⟨Z473,(R u59 (R u57 Z3015 57) 59),Z473,Z473⟩,⟨(R u7 Z1127 7),Z3944,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1698,Z2334⟩,⟨⟨(R Z631 u69 69),Z3302,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1322,Z4010,Z1322,Z1322⟩,Z1850,Z2435⟩,⟨⟨(R u65 Z821 65),Z3517,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1455,Z4074,Z1455,Z1455⟩,(R Z2034 u56 56),Z2651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z2696 u115 115),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z866,Z3613,Z866,Z866⟩,⟨Z1487,Z4094,Z1487,Z1487⟩,(R u121 Z2106 121)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2846,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1004,Z3876,Z1004,Z1004⟩,⟨Z1583,(R Z4158 u56 56),Z1583,Z1583⟩,Z2256⟩,⟨⟨Z525,(R Z3184 u58 58),Z525,Z525⟩,⟨Z1194,Z3964,Z1194,Z1194⟩,Z1742,Z2366⟩,⟨⟨(R u70 Z679 70),Z3335,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1380,Z4030,Z1380,Z1380⟩,(R Z1904 u69 69),Z2479⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2739,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z897,Z3689,Z897,Z897⟩,⟨Z1512,Z4110,Z1512,Z1512⟩,Z2158⟩,⟨⟨(R u65 Z412 65),Z2895,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R Z1051 u69 69),Z3910,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1622,Z2274⟩,⟨⟨Z568,Z3257,Z568,Z568⟩,⟨(R u121 Z1257 121),Z3982,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R Z1798 u115 115),Z2385⟩,⟨⟨(R u71 Z727 71),Z3388,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1403,Z4046,Z1403,Z1403⟩,(R u70 Z1946 70),Z2557⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z2776 u56 56),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z952,Z3756,Z952,Z952⟩,⟨Z1532,(R Z4126 u115 115),Z1532,Z1532⟩,(R Z2217 u123 123)⟩,⟨⟨Z451,(R u121 Z2943 121),Z451,Z451⟩,⟨(R u70 Z1093 70),Z3929,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1673 65),Z2315⟩,⟨⟨Z607,Z3283,Z607,Z607⟩,⟨Z1301,Z3998,Z1301,Z1301⟩,Z1833,Z2419⟩,⟨⟨Z777,Z3446,Z777,Z777⟩,⟨Z1419,Z4062,Z1419,Z1419⟩,(R u71 Z1994 71),(R Z2588 u122 122)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2797,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z984,Z3806,Z984,Z984⟩,⟨Z1563,Z4142,Z1563,Z1563⟩,Z2234⟩,⟨⟨Z480,Z3096,Z480,Z480⟩,⟨(R u71 Z1144 71),Z3948,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1705,Z2341⟩,⟨⟨(R u6 Z641 6),Z3306,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1351,Z4014,Z1351,Z1351⟩,Z1857,Z2458⟩,⟨⟨(R u65 Z830 65),Z3546,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1460,Z4078,Z1460,Z1460⟩,Z2042,Z2661⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2700,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z875,Z3619,Z875,Z875⟩,⟨Z1492,(R Z4098 u56 56),Z1492,Z1492⟩,Z2117⟩,⟨⟨Z368,(R Z2855 u115 115),Z368,Z368⟩,⟨Z1022,Z3880,Z1022,Z1022⟩,⟨Z1587,(R Z4163 u56 56),Z1587,Z1587⟩,Z2260⟩,⟨⟨Z549,Z3204,Z549,Z549⟩,⟨Z1202,(R Z3968 u115 115),Z1202,Z1202⟩,Z1746,Z2371⟩,⟨⟨(R u7 Z695 7),Z3351,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1385,Z4034,Z1385,Z1385⟩,(R u6 Z1915 6),Z2484⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z2748 u125 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z907,Z3696,Z907,Z907⟩,⟨Z1517,Z4114,Z1517,Z1517⟩,(R Z2167 u122 122)⟩,⟨⟨Z424,Z2899,Z424,Z424⟩,⟨Z1057,Z3916,Z1057,Z1057⟩,Z1629,Z2285⟩,⟨⟨Z575,(R Z3262 u123 123),Z575,Z575⟩,⟨Z1263,Z3986,Z1263,Z1263⟩,Z1812,Z2394⟩,⟨⟨Z735,Z3422,Z735,Z735⟩,⟨Z1407,Z4050,Z1407,Z1407⟩,(R u70 Z1951 70),(R (R Z2566 u49 49) u58 58)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2783,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z970,Z3760,Z970,Z970⟩,⟨Z1536,Z4130,Z1536,Z1536⟩,(R Z2222 u123 123)⟩,⟨⟨Z459,(R u59 (R u57 Z3001 57) 59),Z459,Z459⟩,⟨(R u70 Z1100 70),Z3933,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1681 65),(R Z2325 u125 125)⟩,⟨⟨Z616,Z3294,Z616,Z616⟩,⟨Z1309,Z4002,Z1309,Z1309⟩,Z1838,Z2424⟩,⟨⟨Z786,Z3481,Z786,Z786⟩,⟨Z1423,Z4066,Z1423,Z1423⟩,(R u71 Z2002 71),(R Z2593 u122 122)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z2803,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z990,Z3854,Z990,Z990⟩,⟨Z1567,Z4146,Z1567,Z1567⟩,Z2238⟩,⟨⟨Z503,(R (R Z3100 u122 122) u123 123),Z503,Z503⟩,⟨(R u71 Z1152 71),Z3952,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1716,Z2346⟩,⟨⟨(R u6 Z651 6),Z3310,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1362,Z4018,Z1362,Z1362⟩,Z1869,Z2462⟩,⟨⟨(R u65 Z837 65),Z3566,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1468,Z4082,Z1468,Z1468⟩,Z2051,Z2684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2689,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z850,Z3589,Z850,Z850⟩,⟨(R Z1479 u125 125),Z4087,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2063⟩,⟨⟨(R u71 Z313 71),Z2818,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z997,Z3863,Z997,Z997⟩,⟨Z1573,Z4151,Z1573,Z1573⟩,Z2243⟩,⟨⟨Z512,Z3158,Z512,Z512⟩,⟨Z1163,Z3957,Z1163,Z1163⟩,Z1725,Z2358⟩,⟨⟨(R u70 Z667 70),Z3318,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1373 u123 123),Z4023,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z1886,Z2468⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2727,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z884,Z3641,Z884,Z884⟩,⟨Z1499,Z4103,Z1499,Z1499⟩,(R (R Z2141 u41 41) u58 58)⟩,⟨⟨(R u65 Z399 65),Z2888,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1035,Z3900,Z1035,Z1035⟩,Z1613,Z2265⟩,⟨⟨Z554,(R Z3210 u122 122),Z554,Z554⟩,⟨Z1213,Z3974,Z1213,Z1213⟩,Z1773,Z2378⟩,⟨⟨Z709,Z3376,Z709,Z709⟩,⟨Z1390,Z4039,Z1390,Z1390⟩,(R u6 Z1924 6),(R u121 Z2522 121)⟩⟩,⟨⟨⟨Z187,Z2758,Z187,Z187⟩,⟨Z929,Z3713,Z929,Z929⟩,⟨Z1523,(R Z4119 u56 56),Z1523,Z1523⟩,Z2200⟩,⟨⟨Z437,Z2906,Z437,Z437⟩,⟨(R u6 Z1074 6),Z3922,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1637,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨Z580,Z3268,Z580,Z580⟩,⟨(R (R Z1293 u25 25) u58 58),Z3991,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,Z1824,Z2411⟩,⟨⟨Z751,Z3433,Z751,Z751⟩,⟨Z1412,Z4055,Z1412,Z1412⟩,(R u7 Z1967 7),Z2573⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2788,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z976,Z3778,Z976,Z976⟩,⟨Z1541,Z4135,Z1541,Z1541⟩,Z2227⟩,⟨⟨Z469,(R u59 (R u57 Z3012 57) 59),Z469,Z469⟩,⟨(R u7 Z1113 7),Z3940,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1693,Z2330⟩,⟨⟨(R Z627 u69 69),Z3299,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1319 u122 122),(R Z4007 u56 56),(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1847,Z2431⟩,⟨⟨Z792,Z3510,Z792,Z792⟩,⟨(R (R Z1450 u25 25) u61 61),(R Z4071 u115 115),(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2013,Z2647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2693,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z858,Z3602,Z858,Z858⟩,⟨Z1483,Z4091,Z1483,Z1483⟩,(R u121 Z2100 121)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2836,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1001,Z3873,Z1001,Z1001⟩,⟨Z1579,(R Z4155 u115 115),Z1579,Z1579⟩,Z2253⟩,⟨⟨Z521,(R (R Z3181 u58 58) u61 61),Z521,Z521⟩,⟨(R Z1186 u56 56),Z3961,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1733,Z2362⟩,⟨⟨(R u70 Z674 70),Z3322,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1377,Z4027,Z1377,Z1377⟩,Z1895,Z2473⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2733,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z894,Z3658,Z894,Z894⟩,⟨Z1509,(R Z4107 u115 115),Z1509,Z1509⟩,Z2150⟩,⟨⟨(R u65 Z408 65),Z2892,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1043,Z3907,Z1043,Z1043⟩,Z1618,Z2269⟩,⟨⟨Z562,Z3245,Z562,Z562⟩,⟨(R u121 Z1251 121),Z3979,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R Z1795 u115 115),Z2382⟩,⟨⟨(R u71 Z721 71),Z3384,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1394,Z4043,Z1394,Z1394⟩,(R u70 Z1940 70),(R Z2537 u115 115)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2762,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z949 u115 115),Z3737,(R Z949 u115 115),(R Z949 u115 115)⟩,⟨Z1529,Z4123,Z1529,Z1529⟩,Z2209⟩,⟨⟨Z446,Z2910,Z446,Z446⟩,⟨(R u70 Z1086 70),Z3926,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1647 1),Z2309⟩,⟨⟨Z599,Z3276,Z599,Z599⟩,⟨Z1297,Z3995,Z1297,Z1297⟩,Z1828,Z2415⟩,⟨⟨Z771,Z3439,Z771,Z771⟩,⟨Z1416,(R Z4059 u56 56),Z1416,Z1416⟩,(R u71 Z1988 71),Z2580⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2793,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z980,Z3787,Z980,Z980⟩,⟨Z1560,Z4139,Z1560,Z1560⟩,Z2231⟩,⟨⟨Z474,Z3052,Z474,Z474⟩,⟨(R u7 Z1130 7),Z3945,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1699,Z2335⟩,⟨⟨(R Z632 u69 69),Z3303,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R Z1343 u25 25),Z4011,(R Z1343 u25 25),(R Z1343 u25 25)⟩,Z1851,Z2450⟩,⟨⟨(R u65 Z824 65),Z3524,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1456,Z4075,Z1456,Z1456⟩,(R Z2035 u56 56),Z2655⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2697 u115 115),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z868,Z3615,Z868,Z868⟩,⟨Z1488,Z4095,Z1488,Z1488⟩,(R u121 Z2107 121)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2847,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1006,Z3877,Z1006,Z1006⟩,⟨Z1584,Z4159,Z1584,Z1584⟩,Z2257⟩,⟨⟨Z526,Z3198,Z526,Z526⟩,⟨Z1196,Z3965,Z1196,Z1196⟩,Z1743,Z2367⟩,⟨⟨Z682,Z3337,Z682,Z682⟩,⟨Z1381,Z4031,Z1381,Z1381⟩,Z1905,Z2480⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2742,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z898,Z3690,Z898,Z898⟩,⟨Z1513,Z4111,Z1513,Z1513⟩,Z2161⟩,⟨⟨Z417,Z2896,Z417,Z417⟩,⟨(R Z1053 u69 69),Z3911,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1623,Z2275⟩,⟨⟨Z570,(R (R Z3258 u123 123) u125 125),Z570,Z570⟩,⟨(R u121 Z1258 121),Z3983,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1799,Z2386⟩,⟨⟨(R u71 Z729 71),Z3412,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1404,Z4047,Z1404,Z1404⟩,(R u70 Z1947 70),(R (R Z2562 u49 49) u58 58)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2780,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z961,Z3757,Z961,Z961⟩,⟨Z1533,Z4127,Z1533,Z1533⟩,(R Z2219 u123 123)⟩,⟨⟨Z453,(R u121 Z2944 121),Z453,Z453⟩,⟨(R u70 Z1095 70),Z3930,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1675 65),Z2317⟩,⟨⟨Z610,Z3291,Z610,Z610⟩,⟨Z1303,Z3999,Z1303,Z1303⟩,Z1835,Z2420⟩,⟨⟨Z778,Z3458,Z778,Z778⟩,⟨Z1420,Z4063,Z1420,Z1420⟩,(R u71 Z1997 71),(R Z2589 u122 122)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2800,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z986,Z3817,Z986,Z986⟩,⟨Z1564,(R Z4143 u56 56),Z1564,Z1564⟩,Z2235⟩,⟨⟨Z481,Z3097,Z481,Z481⟩,⟨(R u71 Z1146 71),Z3949,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1707,Z2342⟩,⟨⟨(R u6 Z647 6),Z3307,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1354,Z4015,Z1354,Z1354⟩,Z1860,Z2459⟩,⟨⟨(R u65 Z832 65),Z3550,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1462,Z4079,Z1462,Z1462⟩,Z2043,Z2662⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2703,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z876,Z3620,Z876,Z876⟩,⟨Z1493,Z4099,Z1493,Z1493⟩,Z2128⟩,⟨⟨(R u1 Z370 1),(R Z2857 u115 115),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1025 u5 5),Z3881,(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨Z1609,(R Z4164 u56 56),Z1609,Z1609⟩,Z2261⟩,⟨⟨Z550,(R (R Z3205 u122 122) u125 125),Z550,Z550⟩,⟨Z1204,Z3970,Z1204,Z1204⟩,Z1749,Z2372⟩,⟨⟨(R u7 Z697 7),Z3353,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1386,Z4035,Z1386,Z1386⟩,(R u6 Z1918 6),Z2485⟩⟩,⟨⟨⟨Z141,(R Z2750 u125 125),Z141,Z141⟩,⟨Z911,Z3707,Z911,Z911⟩,⟨Z1518,Z4115,Z1518,Z1518⟩,(R Z2168 u122 122)⟩,⟨⟨Z425,Z2900,Z425,Z425⟩,⟨(R u6 Z1060 6),Z3918,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1633,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨Z576,(R (R Z3263 u123 123) u125 125),Z576,Z576⟩,⟨Z1269,Z3987,Z1269,Z1269⟩,Z1815,Z2395⟩,⟨⟨Z739,Z3424,Z739,Z739⟩,⟨Z1408,Z4051,Z1408,Z1408⟩,Z1952,(R Z2567 u58 58)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2784,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z972,Z3762,Z972,Z972⟩,⟨Z1537,Z4131,Z1537,Z1537⟩,Z2223⟩,⟨⟨Z460,(R u59 (R u57 Z3002 57) 59),Z460,Z460⟩,⟨(R u70 Z1102 70),Z3934,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1682 65),(R Z2326 u125 125)⟩,⟨⟨Z618,Z3295,Z618,Z618⟩,⟨Z1312,(R Z4003 u115 115),Z1312,Z1312⟩,Z1839,Z2425⟩,⟨⟨Z787,Z3491,Z787,Z787⟩,⟨Z1426,Z4067,Z1426,Z1426⟩,(R u71 Z2003 71),(R u59 Z2599 59)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z2804,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z991,Z3859,Z991,Z991⟩,⟨Z1569,(R Z4147 u115 115),Z1569,Z1569⟩,Z2239⟩,⟨⟨Z504,(R (R Z3101 u122 122) u123 123),Z504,Z504⟩,⟨(R u71 Z1153 71),Z3953,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1720,Z2348⟩,⟨⟨(R u6 Z653 6),Z3313,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1365,Z4019,Z1365,Z1365⟩,(R Z1875 u5 5),Z2464⟩,⟨⟨Z840,Z3568,Z840,Z840⟩,⟨Z1471,Z4083,Z1471,Z1471⟩,Z2054,Z2685⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2690,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z852,Z3591,Z852,Z852⟩,⟨(R Z1480 u125 125),Z4088,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R u121 Z2093 121)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2819,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z998,Z3864,Z998,Z998⟩,⟨Z1575,Z4152,Z1575,Z1575⟩,Z2250⟩,⟨⟨Z513,Z3178,Z513,Z513⟩,⟨Z1165,Z3958,Z1165,Z1165⟩,Z1727,Z2359⟩,⟨⟨(R u70 Z668 70),Z3319,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1374 u123 123),Z4024,(R Z1374 u123 123),(R Z1374 u123 123)⟩,Z1889,Z2469⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2729,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z886,Z3653,Z886,Z886⟩,⟨Z1500,Z4104,Z1500,Z1500⟩,(R (R Z2142 u41 41) u58 58)⟩,⟨⟨(R u65 Z402 65),Z2889,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1037,Z3902,Z1037,Z1037⟩,Z1614,Z2266⟩,⟨⟨Z556,Z3211,Z556,Z556⟩,⟨Z1214,Z3976,Z1214,Z1214⟩,Z1774,Z2379⟩,⟨⟨(R u71 Z714 71),Z3378,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1391,Z4040,Z1391,Z1391⟩,(R u6 Z1925 6),(R u121 Z2523 121)⟩⟩,⟨⟨⟨Z188,Z2759,Z188,Z188⟩,⟨Z935,Z3715,Z935,Z935⟩,⟨Z1525,Z4120,Z1525,Z1525⟩,Z2201⟩,⟨⟨Z440,Z2907,Z440,Z440⟩,⟨(R u6 Z1076 6),Z3923,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1638,Z2303⟩,⟨⟨Z583,Z3270,Z583,Z583⟩,⟨(R (R Z1294 u25 25) u58 58),Z3992,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,Z1825,Z2412⟩,⟨⟨Z755,Z3434,Z755,Z755⟩,⟨Z1413,Z4056,Z1413,Z1413⟩,(R u7 Z1973 7),Z2574⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2790,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z977,Z3780,Z977,Z977⟩,⟨Z1547,(R Z4136 u56 56),Z1547,Z1547⟩,Z2228⟩,⟨⟨Z471,(R u59 (R u57 Z3013 57) 59),Z471,Z471⟩,⟨(R u7 Z1118 7),Z3942,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1695,Z2332⟩,⟨⟨(R Z628 u69 69),Z3300,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1320 u122 122),(R Z4008 u56 56),(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1848,Z2432⟩,⟨⟨(R u1 Z798 1),Z3512,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R (R Z1451 u25 25) u61 61),Z4072,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2016,Z2649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2694 u115 115),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z860,Z3610,Z860,Z860⟩,⟨Z1485,Z4092,Z1485,Z1485⟩,(R u121 Z2102 121)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2840,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1002,Z3874,Z1002,Z1002⟩,⟨Z1581,(R Z4156 u115 115),Z1581,Z1581⟩,Z2254⟩,⟨⟨Z522,(R Z3182 u61 61),Z522,Z522⟩,⟨Z1191,Z3962,Z1191,Z1191⟩,Z1736,Z2363⟩,⟨⟨(R u70 Z676 70),Z3331,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1378,(R Z4028 u56 56),Z1378,Z1378⟩,(R Z1900 u69 69),Z2474⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2736,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z895,Z3660,Z895,Z895⟩,⟨Z1510,Z4108,Z1510,Z1510⟩,Z2154⟩,⟨⟨(R u65 Z409 65),Z2893,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1045,Z3908,Z1045,Z1045⟩,Z1619,Z2270⟩,⟨⟨Z563,Z3246,Z563,Z563⟩,⟨(R u121 Z1252 121),Z3980,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z1796 u115 115),Z2383⟩,⟨⟨(R u71 Z723 71),Z3385,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1395,(R Z4044 u56 56),Z1395,Z1395⟩,(R u70 Z1941 70),Z2541⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2770,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z950 u115 115),Z3739,(R Z950 u115 115),(R Z950 u115 115)⟩,⟨Z1530,Z4124,Z1530,Z1530⟩,Z2211⟩,⟨⟨Z448,Z2911,Z448,Z448⟩,⟨(R u70 Z1089 70),(R Z3927 u115 115),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R (R Z1661 u41 41) u49 49),Z2311⟩,⟨⟨(R Z601 u5 5),Z3277,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1298,Z3996,Z1298,Z1298⟩,Z1829,Z2416⟩,⟨⟨Z772,Z3441,Z772,Z772⟩,⟨Z1417,Z4060,Z1417,Z1417⟩,(R u71 Z1991 71),Z2583⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2794,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z981,Z3801,Z981,Z981⟩,⟨Z1561,Z4140,Z1561,Z1561⟩,Z2232⟩,⟨⟨Z477,(R Z3078 u58 58),Z477,Z477⟩,⟨(R u71 Z1139 71),Z3946,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1701,Z2336⟩,⟨⟨Z633,Z3304,Z633,Z633⟩,⟨Z1349,Z4012,Z1349,Z1349⟩,Z1852,Z2456⟩,⟨⟨(R u65 Z826 65),Z3531,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1457,Z4076,Z1457,Z1457⟩,Z2038,Z2656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2698 u115 115),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z872,Z3616,Z872,Z872⟩,⟨Z1490,(R Z4096 u115 115),Z1490,Z1490⟩,(R u121 Z2109 121)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z2853 u115 115),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1013,Z3878,Z1013,Z1013⟩,⟨Z1585,Z4161,Z1585,Z1585⟩,Z2258⟩,⟨⟨Z527,Z3199,Z527,Z527⟩,⟨Z1198,Z3966,Z1198,Z1198⟩,Z1744,Z2368⟩,⟨⟨Z686,Z3339,Z686,Z686⟩,⟨Z1382,Z4032,Z1382,Z1382⟩,(R u6 Z1909 6),Z2482⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2745,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z902,Z3691,Z902,Z902⟩,⟨Z1514,Z4112,Z1514,Z1514⟩,(R Z2164 u122 122)⟩,⟨⟨Z421,Z2897,Z421,Z421⟩,⟨(R Z1054 u69 69),Z3912,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1624,Z2276⟩,⟨⟨Z571,(R (R Z3259 u123 123) u125 125),Z571,Z571⟩,⟨(R u121 Z1260 121),Z3984,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1800,Z2387⟩,⟨⟨(R u71 Z730 71),Z3415,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1405,Z4048,Z1405,Z1405⟩,(R u70 Z1949 70),(R (R Z2563 u49 49) u58 58)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2781,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z963,Z3758,Z963,Z963⟩,⟨Z1534,(R Z4128 u56 56),Z1534,Z1534⟩,(R Z2220 u123 123)⟩,⟨⟨Z454,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z454,Z454⟩,⟨(R u70 Z1097 70),(R Z3931 u56 56),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1676 65),(R Z2323 u125 125)⟩,⟨⟨Z612,Z3292,Z612,Z612⟩,⟨Z1306,Z4000,Z1306,Z1306⟩,Z1836,Z2421⟩,⟨⟨Z781,Z3462,Z781,Z781⟩,⟨Z1421,Z4064,Z1421,Z1421⟩,(R u71 Z1999 71),(R Z2591 u122 122)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z2801,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z987,Z3823,Z987,Z987⟩,⟨Z1565,Z4144,Z1565,Z1565⟩,Z2236⟩,⟨⟨Z484,Z3098,Z484,Z484⟩,⟨(R u71 Z1148 71),Z3950,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1710,Z2343⟩,⟨⟨(R u6 Z648 6),Z3308,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1356,Z4016,Z1356,Z1356⟩,Z1863,Z2460⟩,⟨⟨(R u65 Z834 65),Z3563,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1465,Z4080,Z1465,Z1465⟩,Z2045,Z2663⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z2721 u49 49) u61 61),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z878,Z3627,Z878,Z878⟩,⟨Z1494,Z4100,Z1494,Z1494⟩,Z2132⟩,⟨⟨(R u1 Z373 1),(R Z2858 u115 115),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1027 u5 5),Z3883,(R Z1027 u5 5),(R Z1027 u5 5)⟩,⟨Z1610,Z4165,Z1610,Z1610⟩,Z2262⟩,⟨⟨Z551,(R (R Z3206 u122 122) u125 125),Z551,Z551⟩,⟨Z1207,(R Z3971 u56 56),Z1207,Z1207⟩,Z1751,Z2374⟩,⟨⟨(R u7 Z703 7),Z3372,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1387,Z4036,Z1387,Z1387⟩,(R u6 Z1920 6),Z2486⟩⟩,⟨⟨⟨Z161,(R Z2751 u125 125),Z161,Z161⟩,⟨Z919,Z3708,Z919,Z919⟩,⟨Z1519,Z4116,Z1519,Z1519⟩,(R Z2169 u122 122)⟩,⟨⟨Z431,Z2902,Z431,Z431⟩,⟨(R u6 Z1063 6),Z3919,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1634,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨Z577,Z3264,Z577,Z577⟩,⟨Z1283,Z3988,Z1283,Z1283⟩,Z1818,Z2408⟩,⟨⟨Z745,Z3425,Z745,Z745⟩,⟨Z1409,Z4052,Z1409,Z1409⟩,Z1958,Z2568⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2785,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z973,Z3763,Z973,Z973⟩,⟨Z1538,Z4132,Z1538,Z1538⟩,Z2224⟩,⟨⟨Z463,(R u59 (R u57 Z3003 57) 59),Z463,Z463⟩,⟨(R u70 Z1103 70),Z3936,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u65 Z1684 65),(R Z2327 u125 125)⟩,⟨⟨Z619,Z3296,Z619,Z619⟩,⟨Z1316,(R Z4004 u115 115),Z1316,Z1316⟩,Z1840,Z2427⟩,⟨⟨Z789,Z3495,Z789,Z789⟩,⟨Z1427,Z4068,Z1427,Z1427⟩,(R u71 Z2004 71),(R u59 Z2611 59)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z2805,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z992,Z3860,Z992,Z992⟩,⟨Z1570,Z4148,Z1570,Z1570⟩,Z2240⟩,⟨⟨Z506,(R (R Z3102 u122 122) u123 123),Z506,Z506⟩,⟨(R u71 Z1155 71),Z3954,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1721,Z2354⟩,⟨⟨Z656,Z3314,Z656,Z656⟩,⟨(R Z1370 u123 123),Z4020,(R Z1370 u123 123),(R Z1370 u123 123)⟩,Z1880,Z2465⟩,⟨⟨Z845,Z3569,Z845,Z845⟩,⟨(R Z1476 u125 125),(R Z4084 u115 115),(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2059,Z2686⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
