import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2460513 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 128654135607336) (lf 548883) (lf 548883)) (lf 12684992683) (lf 16040714439) (lf 1085497268139327664)) (node (node (lf 10403094675) (lf 128658162139236) (lf 10403094675) (lf 10403094675)) (lf 106115288719541) (lf 104576584825608357357961242) (lf 3187075)) (node (lf 120409073901723) (lf 106115691421873) (lf 7181475939) (lf 3162443)) (node (lf 8412490009117514285188) (lf 99135754527523827993837576) (lf 109412288176132714901618730) (lf 3391869))) (node (node (node (lf 565253) (lf 16912908412) (lf 565253) (lf 565253)) (lf 11745452199) (lf 6107619411) (lf 1693419987324829752)) (node (node (lf 47830836387863) (lf 16107159664) (lf 47830836387863) (lf 47830836387863)) (lf 34638576115739) (lf 68725718605853) (lf 3260685)) (node (lf 12684894365) (lf 5033730115) (lf 13208364209916567371846) (lf 3424599)) (node (lf 100617059360931) (lf 58829979639883) (lf 68726792429645) (lf 15436128358))) (node (node (node (lf 110512261243017) (lf 125357211287616) (lf 110512261243017) (lf 110512261243017)) (lf 132504104607913) (lf 122610110881943) (lf 8389501021)) (node (lf 7896026205551422750854) (lf 106115557187765) (lf 1826911) (lf 3178785)) (node (lf 12819095707) (lf 918844288368394372) (lf 62129454243913) (lf 3359079)) (node (lf 128104984289445) (lf 1053955576194228418) (lf 61030076833839) (lf 15436144742))) (node (node (node (lf 1695903) (lf 131955757547606) (lf 1695903) (lf 1695903)) (lf 11437260579666835849238) (lf 8120901705) (lf 8523817073)) (node (lf 7969822190145161576584) (lf 34638576148511) (lf 1008928926440472734) (lf 3391803)) (node (lf 2617548835) (lf 118210990497987) (lf 136904835915977) (lf 3391859)) (node (lf 102816082649251) (lf 15906611405) (lf 1076488969238724782) (lf 1187966)))) (node (node (node (node (lf 1335429) (lf 12215287862) (lf 1335429) (lf 1335429)) (lf 15906218149) (lf 101553901350691461298487312) (lf 811059)) (node (node (lf 1677893651) (lf 15301853284) (lf 1677893651) (lf 1677893651)) (lf 106115288719513) (lf 121510733373595) (lf 3260675)) (node (lf 1286173) (lf 106115691323553) (lf 6913024067) (lf 3178833)) (node (lf 1368103) (lf 128107132035269) (lf 130857723322570) (lf 3359103))) (node (node (node (lf 1613957) (lf 131953610063926) (lf 1613957) (lf 1613957)) (lf 16040452263) (lf 6241689621) (lf 136904768684216)) (node (lf 87421443301523) (lf 105016045559963) (lf 105181121531399715726917660) (lf 3244303)) (node (lf 1302559) (lf 13624713411) (lf 131407143297191) (lf 3391835)) (node (lf 6715398561535624495238) (lf 12175328519692063703115) (lf 132507057873101) (lf 16644087928))) (node (node (node (lf 368669) (lf 136352327729216) (lf 368669) (lf 368669)) (lf 3691405331) (lf 118761685827734) (lf 16980484317)) (node (lf 84628054252200188107210772) (lf 103916399665325) (lf 69825364451407) (lf 3227941)) (node (lf 14966841503) (lf 1026932878649892996) (lf 66528037642341) (lf 3506535)) (node (lf 8560118009301034123400) (lf 7315497035) (lf 69826438291503) (lf 16644104312))) (node (node (node (lf 270353) (lf 125358956118106) (lf 270353) (lf 270353)) (lf 105015642742935) (lf 123709622509769) (lf 8523751489)) (node (lf 50031738740763) (lf 106115691405495) (lf 123710025179297) (lf 3350935)) (node (lf 6644129827) (lf 127008023060679) (lf 136905372803273) (lf 3539315)) (node (lf 837765199746654370) (lf 7449747535) (lf 132507192107185) (lf 109961363914776)))) (node (node (node (node (lf 1597575) (lf 14362771542) (lf 1597575) (lf 1597575)) (lf 7449485359) (lf 123709085556937) (lf 2040037)) (node (node (lf 99516339626131) (lf 138553901154406) (lf 99516339626131) (lf 99516339626131)) (lf 136902151184565) (lf 122060556427418) (lf 3449251)) (node (lf 6241394717) (lf 106115288670369) (lf 13134568226422340206660) (lf 3375445)) (node (lf 56628540137507) (lf 8560262142083443769540) (lf 130857655943338) (lf 3473791))) (node (node (node (lf 581639) (lf 128655343566906) (lf 581639) (lf 581639)) (lf 106114751783085) (lf 1531274456344330260) (lf 8389615675)) (node (lf 118208171548823) (lf 104466222637210) (lf 139103053766861) (lf 3178773)) (node (lf 2080595991) (lf 55530236715075) (lf 127558852591782) (lf 3318163)) (node (lf 1384489) (lf 120410282221763) (lf 139104396091597) (lf 1089662))) (node (node (node (lf 1679533) (lf 123158724870216) (lf 1679533) (lf 1679533)) (lf 103915996881045) (lf 5973401673) (lf 8523735135)) (node (lf 88520954929301) (lf 106115557138605) (lf 105785658228184424664121374) (lf 3195187)) (node (lf 106113677910169) (lf 47834058006599) (lf 57731139051561) (lf 3441003)) (node (lf 58827831894059) (lf 13758980293) (lf 132507192090799) (lf 1106046))) (node (node (node (lf 1450129) (lf 14630764634) (lf 1450129) (lf 1450129)) (lf 855785096552431766) (lf 119311441666201) (lf 8389599297)) (node (lf 87421711769747) (lf 106115691372703) (lf 123709622460577) (lf 3162439)) (node (lf 93469629776035) (lf 127008023109831) (lf 9150666052579048063176) (lf 3424633)) (node (lf 1417261) (lf 7449862223) (lf 132507057856721) (lf 136349643374616)))) (node (node (node (node (lf 873787397950718084) (lf 15436513382) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879702699) (lf 712787) (lf 1876149)) (node (node (lf 1237015) (lf 138554169589866) (lf 1237015) (lf 1237015)) (lf 136901614182553) (lf 6510321755) (lf 3178761)) (node (lf 10805813403) (lf 869299194305052832) (lf 13134568226422339960868) (lf 3490133)) (node (lf 127004935774371) (lf 8560262142083443769480) (lf 68726792478821) (lf 13422862408))) (node (node (node (lf 1630343) (lf 12483280954) (lf 1630343) (lf 1630343)) (lf 132504104607919) (lf 12617996333166656897094) (lf 8255266907)) (node (lf 118209782145171) (lf 1548349) (lf 1135030266232520908) (lf 3490073)) (node (lf 10805829783) (lf 6778593349) (lf 66527500755045) (lf 3391845)) (node (lf 31338833158153) (lf 129206509461699) (lf 62129856929895) (lf 13422878792))) (node (node (node (lf 1302663) (lf 138551887888456) (lf 1302663) (lf 1302663)) (lf 30239992635415) (lf 48934106505241) (lf 8523849849)) (node (lf 6789122479188201341064) (lf 7084401006900703232156) (lf 123710025162959) (lf 3473719)) (node (lf 123708011454621) (lf 56630687948871) (lf 128108608659657) (lf 3309935)) (node (lf 129204361732267) (lf 14832771277) (lf 131407411994799) (lf 16644186232))) (node (node (node (lf 3422724115) (lf 136354475212896) (lf 3422724115) (lf 3422724115)) (lf 66524279136297) (lf 136903761928345) (lf 8121098305)) (node (lf 120407060603027) (lf 864796144030826654) (lf 1013431976714698912) (lf 3408201)) (node (lf 10773096719422698307588) (lf 1646665) (lf 1925227) (lf 3539321)) (node (lf 4094009381) (lf 13893198023) (lf 1085498367919587536) (lf 100066832859176))))) (node (node (node (node (node (lf 548899) (lf 136350717116456) (lf 548899) (lf 548899)) (lf 15906218155) (lf 16040845519) (lf 1007715)) (node (node (lf 10403111059) (lf 131956697071716) (lf 10403111059) (lf 10403111059)) (lf 101717107974313) (lf 104576584825607806998102042) (lf 3195139)) (node (lf 120409073868947) (lf 106115691421857) (lf 6778806339) (lf 3195211)) (node (lf 8412526037914533249156) (lf 99135754527527676485861384) (lf 131407546245323) (lf 3416479))) (node (node (node (lf 1122437) (lf 1474686) (lf 1122437) (lf 1122437)) (lf 12819226795) (lf 5839151171) (lf 16712016089)) (node (node (lf 47832447000599) (lf 138555109113976) (lf 47832447000599) (lf 47832447000599)) (lf 94905178124558541550665770) (lf 8389402717) (lf 3326221)) (node (lf 14832378013) (lf 6644392003) (lf 13208364209916567371814) (lf 3473751)) (node (lf 127005338427555) (lf 58829979607107) (lf 68726792429613) (lf 15704563818))) (node (node (node (lf 6198790635083801870468) (lf 126456722931776) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7084346957107568115856) (lf 122609976533143) (lf 8389500989)) (node (lf 1253401) (lf 106115557187757) (lf 52232909938767) (lf 3277089)) (node (lf 14966579355) (lf 8412634141899923931268) (lf 66527500755017) (lf 3408231)) (node (lf 6789194545579406164104) (lf 1679437) (lf 69826438324303) (lf 15704580202))) (node (node (node (lf 1695919) (lf 136353804124246) (lf 1695919) (lf 1695919)) (lf 11437260579116744491030) (lf 5973286937) (lf 8523817057)) (node (lf 7969822190145161560200) (lf 69823216705591) (lf 1004422578034032798) (lf 3440955)) (node (lf 3422855203) (lf 127007083520195) (lf 128108608430249) (lf 3424627)) (node (lf 129204361715875) (lf 8707854109071898132676) (lf 1974385) (lf 92369177608216)))) (node (node (node (node (lf 1597573) (lf 12483723322) (lf 1597573) (lf 1597573)) (lf 15906349229) (lf 114912858317001) (lf 679987)) (node (node (lf 1946361877) (lf 128658296356966) (lf 1946361877) (lf 1946361877)) (lf 136902151184567) (lf 122610245001371) (lf 3326211)) (node (lf 1946378261) (lf 106115557171377) (lf 6913024035) (lf 3211601)) (node (lf 56627600613411) (lf 128107668906181) (lf 130857723322538) (lf 3383707))) (node (node (node (lf 73735) (lf 136351656640566) (lf 73735) (lf 73735)) (lf 16040583343) (lf 1531274456747098180) (lf 8523849851)) (node (lf 100615582834835) (lf 103916399583387) (lf 123709890977997) (lf 3260687)) (node (lf 2214846487) (lf 13624729795) (lf 130857454854342) (lf 3440987)) (node (lf 8486285992611741450374) (lf 113813212455107) (lf 132507057873069) (lf 16912449541))) (node (node (node (lf 9887797121271134814212) (lf 138551351017536) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3959840803) (lf 999917878962077846) (lf 16980484285)) (node (lf 84628054252196339615170568) (lf 103916399665309) (lf 69825364451359) (lf 3457321)) (node (lf 8191210140627843104918) (lf 1630279) (lf 62129454227529) (lf 3539303)) (node (lf 8560118009301034107016) (lf 5436448837) (lf 110621361578709332567638062) (lf 16912449543))) (node (node (node (lf 663569) (lf 128657491050586) (lf 663569) (lf 663569)) (lf 104465954168998) (lf 136904298930391) (lf 8523620417)) (node (lf 50031738707987) (lf 106115691405487) (lf 123710025113761) (lf 3547567)) (node (lf 11208532131) (lf 118211393151171) (lf 136905372803241) (lf 3252619)) (node (lf 1053937981860438178) (lf 5302214727) (lf 132507192074449) (lf 117657945423896)))) (node (node (node (node (lf 1335443) (lf 14631207002) (lf 1335443) (lf 1335443)) (lf 3154468903) (lf 132506252353741) (lf 2039989)) (node (node (lf 99516339658901) (lf 15436071014) (lf 99516339658901) (lf 99516339658901)) (lf 106115288604825) (lf 120960977551514) (lf 3482023)) (node (lf 4093878293) (lf 7121298999747529801888) (lf 13134568226422340206628) (lf 3391829)) (node (lf 56628540203047) (lf 7969930299079227113608) (lf 1941613) (lf 1474565))) (node (node (node (lf 1122439) (lf 131953878499386) (lf 1122439) (lf 1122439)) (lf 132503030849709) (lf 1531274456746983444) (lf 8523833451)) (node (lf 118209782161559) (lf 855787295844155546) (lf 139103053766813) (lf 3277077)) (node (lf 6375596055) (lf 6778560579) (lf 130857387475110) (lf 3342687)) (node (lf 31338833174565) (lf 129206375243971) (lf 139104396091565) (lf 1474567))) (node (node (node (lf 918828892453732484) (lf 125357748158536) (lf 918828892453732484) (lf 918828892453732484)) (lf 846777897163456660) (lf 8120901719) (lf 8523735103)) (node (lf 119307280507029) (lf 106115557138589) (lf 123710025195735) (lf 3359031)) (node (lf 123705863954585) (lf 56630151028807) (lf 66527500509225) (lf 3457387)) (node (lf 58827831861283) (lf 14832738507) (lf 132507192058063) (lf 1474577))) (node (node (node (lf 1712273) (lf 125359358771296) (lf 1712273) (lf 1712273)) (lf 104465886920854) (lf 136904298930377) (lf 8389533793)) (node (lf 102815008792731) (lf 105015911309487) (lf 1013431976714764496) (lf 3211591)) (node (lf 1351717) (lf 7896134315035445444742) (lf 9150666052579048063144) (lf 3449251)) (node (lf 3020251173) (lf 14027448523) (lf 132507057856689) (lf 138548666662936)))) (node (node (node (node (lf 73733) (lf 15704948842) (lf 73733) (lf 73733)) (lf 11879702695) (lf 745555) (lf 138555109966004)) (node (node (lf 30238247673875) (lf 15704506474) (lf 30238247673875) (lf 30238247673875)) (lf 9150449853405299277976) (lf 6241869901) (lf 3178765)) (node (lf 10537361557) (lf 869299194036617376) (lf 15638241477) (lf 3539285)) (node (lf 100617059377319) (lf 8560262142083443753096) (lf 59930565189709) (lf 14362386518))) (node (node (node (lf 1122313) (lf 109964048269376) (lf 1122313) (lf 1122313)) (lf 106114751766697) (lf 12617996333166656897046) (lf 8255266875)) (node (lf 118209782210711) (lf 68723570860077) (lf 1135030266232520860) (lf 3522841)) (node (lf 12819112095) (lf 6778626117) (lf 57731273498697) (lf 3424613)) (node (lf 89464347826477860678582308) (lf 129207314800843) (lf 69826572574823) (lf 14362402902))) (node (node (node (lf 1433735) (lf 13422805064) (lf 1433735) (lf 1433735)) (lf 11437260579666835947558) (lf 66526426882073) (lf 8523849841)) (node (lf 7969714099905612644488) (lf 9298010295745849426076) (lf 123710025162911) (lf 3506487)) (node (lf 123708011454617) (lf 98530627489893313900199942) (lf 136905372803303) (lf 3342703)) (node (lf 102815948431523) (lf 15906513101) (lf 1080995317913796814) (lf 16912449553))) (node (node (node (lf 1812127763) (lf 138553498501216) (lf 1812127763) (lf 1812127763)) (lf 66524279136281) (lf 1117012018962432152) (lf 8120967233)) (node (lf 120409073885339) (lf 860289795624386718) (lf 1013431976446263456) (lf 3424585)) (node (lf 95119098552483) (lf 48933703852103) (lf 61030211084363) (lf 3187075)) (node (lf 7315234853) (lf 14966972619) (lf 1085498367919587504) (lf 109962437656616))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 138549740404776) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906250925) (lf 8781650092566125297862) (lf 1007667)) (node (node (lf 84672462880915) (lf 136354743648356) (lf 84672462880915) (lf 84672462880915)) (lf 101717107974297) (lf 122610379350219) (lf 3219847)) (node (lf 837756402579759250) (lf 106115691389105) (lf 6778806307) (lf 3244363)) (node (lf 8412526040113556504708) (lf 128106595147973) (lf 130307900137643) (lf 3441021))) (node (node (node (lf 1220741) (lf 125356540198966) (lf 1220741) (lf 1220741)) (lf 16040452267) (lf 5839151123) (lf 16712016057)) (node (node (lf 47832446984211) (lf 16644030584) (lf 47832446984211) (lf 47832446984211)) (lf 94905178124558541550665754) (lf 8389369933) (lf 3162383)) (node (lf 14832345237) (lf 97322144410151951708749891) (lf 13208337187768711561254) (lf 3490135)) (node (lf 127005875298467) (lf 12175256455500821782594) (lf 110016824881924623630434348) (lf 16107217008))) (node (node (node (lf 7379382255801213173892) (lf 128655746220096) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3959873587) (lf 122060287959238) (lf 8389369917)) (node (lf 13745439023113) (lf 106115557187741) (lf 69825364451415) (lf 3178789)) (node (lf 12819095703) (lf 1026930679425286276) (lf 66527500754985) (lf 3424615)) (node (lf 8560118009301034123428) (lf 5436448843) (lf 69826438324271) (lf 16107233392))) (node (node (node (lf 927837191354318982) (lf 138552827412566) (lf 927837191354318982) (lf 927837191354318982)) (lf 105015777091735) (lf 8120901657) (lf 8523817025)) (node (lf 1269787) (lf 69823216705583) (lf 1843297) (lf 3195197)) (node (lf 2886000675) (lf 118211393167559) (lf 136905372803301) (lf 3473779)) (node (lf 129205167055019) (lf 1695823) (lf 132507192107241) (lf 12080840728)))) (node (node (node (node (lf 1204359) (lf 12886376512) (lf 1204359) (lf 1204359)) (lf 8707709976289488486564) (lf 132505178595529) (lf 1666398938913718322)) (node (node (lf 10182728842672787832836) (lf 131956831289446) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 106115288703145) (lf 122060556427466) (lf 3350935)) (node (lf 4093878299) (lf 106115557171361) (lf 7181459491) (lf 3244369)) (node (lf 56628003282983) (lf 128106595131529) (lf 1071986469458493610) (lf 3408255))) (node (node (node (lf 188423) (lf 138550679928886) (lf 188423) (lf 188423)) (lf 8781505959783715651750) (lf 1531274456747098132) (lf 8389615723)) (node (lf 118207768879251) (lf 105015911211163) (lf 139103322218715) (lf 3293455)) (node (lf 4228128799) (lf 111063963566275) (lf 130857454854310) (lf 3490139)) (node (lf 8486322024707362447494) (lf 120410416455883) (lf 132507057823949) (lf 16912523388))) (node (node (node (lf 1417373) (lf 12885934144) (lf 1417373) (lf 1417373)) (lf 3959840787) (lf 122060220711062) (lf 16980353213)) (node (lf 84628054252200188107210760) (lf 139100906021037) (lf 69825364418639) (lf 3195179)) (node (lf 1318945) (lf 47833655337027) (lf 66527500738633) (lf 3359083)) (node (lf 1400875) (lf 6241787981) (lf 132507192090855) (lf 16912539772))) (node (node (node (lf 1187977) (lf 136354072559706) (lf 1187977) (lf 1187977)) (lf 104465954168982) (lf 123709622509721) (lf 8389599345)) (node (lf 10404224882845128286226) (lf 106115691405471) (lf 123709890961569) (lf 3457347)) (node (lf 11476967587) (lf 127007486173379) (lf 132506789159081) (lf 3375481)) (node (lf 1053944579064430763) (lf 6375989323) (lf 132507192074417) (lf 125354526933016)))) (node (node (node (node (lf 1597587) (lf 15033860192) (lf 1597587) (lf 1597587)) (lf 4228243495) (lf 132506252353737) (lf 2072805)) (node (node (lf 702645114753925252) (lf 131957099724906) (lf 702645114753925252) (lf 702645114753925252)) (lf 136902151184553) (lf 122060489179290) (lf 3514795)) (node (lf 6241361941) (lf 869299194305118384) (lf 13134550210374361710628) (lf 3424597)) (node (lf 96218610196643) (lf 8560226109437932765320) (lf 62129722712165) (lf 1474693))) (node (node (node (lf 1237127) (lf 136351925076026) (lf 1237127) (lf 1237127)) (lf 106114751783081) (lf 1761367) (lf 8523833435)) (node (lf 100615985488019) (lf 103366643761306) (lf 139103322218701) (lf 3211543)) (node (lf 6375858207) (lf 5167980613) (lf 1908841) (lf 3514795)) (node (lf 22542605918217) (lf 129207314784459) (lf 9298226494919463764140) (lf 1474695))) (node (node (node (lf 385055) (lf 126457259802696) (lf 385055) (lf 385055)) (lf 1499191) (lf 5973401625) (lf 8523604031)) (node (lf 101715631349911) (lf 139101174472877) (lf 123710025195727) (lf 3408183)) (node (lf 123708011454623) (lf 56630687899719) (lf 132506789404901) (lf 3342701)) (node (lf 10994520702001000833058) (lf 15906480331) (lf 132507192058031) (lf 1474705))) (node (node (node (lf 1204243) (lf 126458870415456) (lf 1204243) (lf 1204243)) (lf 1515577) (lf 123709622395033) (lf 8389533761)) (node (lf 120407194837147) (lf 105015911309471) (lf 8302034753247350751392) (lf 3227975)) (node (lf 55528088969251) (lf 8486430125394151096454) (lf 8855486620552901755048) (lf 3473785)) (node (lf 7315234859) (lf 14966989007) (lf 132507057660081) (lf 10201579544)))) (node (node (node (node (lf 172037) (lf 16107602032) (lf 172037) (lf 172037)) (lf 12819243183) (lf 680003) (lf 2039929)) (node (node (lf 47830433718291) (lf 136355548954736) (lf 47830433718291) (lf 47830433718291)) (lf 1531963) (lf 8389369947) (lf 3195149)) (node (lf 12684861595) (lf 869298094524989600) (lf 128108474179749) (lf 3359063)) (node (lf 127005338443943) (lf 1663051) (lf 59930565189677) (lf 15033475168))) (node (node (node (lf 40134926082057) (lf 117660629778496) (lf 40134926082057) (lf 40134926082057)) (lf 132503030833321) (lf 12617969311018801217558) (lf 8255135803)) (node (lf 6715326495144419672198) (lf 68723570860061) (lf 1135028616763637916) (lf 3244315)) (node (lf 14966595743) (lf 112713432342723) (lf 57731273498665) (lf 3457381)) (node (lf 89464347826477860678582280) (lf 129207314768067) (lf 69826438324327) (lf 15033491552))) (node (node (node (lf 1695879) (lf 119861129461846) (lf 1695879) (lf 1695879)) (lf 11437260579666835947542) (lf 6510288969) (lf 8523849825)) (node (lf 7969822190145161576596) (lf 1564735) (lf 122610245099727) (lf 3522871)) (node (lf 8264866511433774596240) (lf 98531217821735768159698950) (lf 132506789404873) (lf 3482023)) (node (lf 129204227498147) (lf 14832738501) (lf 1080995317913796782) (lf 16912621692))) (node (node (node (lf 3422740499) (lf 15033417824) (lf 3422740499) (lf 3422740499)) (lf 66524816023593) (lf 1794139) (lf 7584096321)) (node (lf 102815008776339) (lf 1581121) (lf 1013430876934635680) (lf 3457353)) (node (lf 99517145063587) (lf 44535120453641) (lf 109412288176133265261609034) (lf 3219847)) (node (lf 11879686315) (lf 16040714443) (lf 1085498367919390896) (lf 125355600674856))))) (node (node (node (node (node (lf 1204357) (lf 11275321384) (lf 1204357) (lf 1204357)) (lf 12684992677) (lf 1712209) (lf 811091)) (node (node (lf 1220629) (lf 138553766936676) (lf 1220629) (lf 1220629)) (lf 106115288719529) (lf 122610379350171) (lf 3227907)) (node (lf 981871590655615122) (lf 106115691389089) (lf 7181492323) (lf 3342667)) (node (lf 8412526040113757855876) (lf 128107668906183) (lf 131407411765419) (lf 3473789))) (node (node (node (lf 1351813) (lf 128655075131446) (lf 1351813) (lf 1351813)) (lf 12819226791) (lf 6241804357) (lf 16711884985)) (node (node (lf 84022336846697872777953286) (lf 16912466044) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 94905178115550791936065562) (lf 8389369885) (lf 3211535)) (node (lf 14832607389) (lf 13356277955) (lf 131407277777063) (lf 3359067)) (node (lf 127005875364007) (lf 12175328513094859710530) (lf 139104396091627) (lf 16643981317))) (node (node (node (lf 7379454313395251101828) (lf 131954281152576) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3691405347) (lf 122060287959190) (lf 14020088513050138345532)) (node (lf 31337759301653) (lf 139101174472891) (lf 52232909938719) (lf 3195173)) (node (lf 14966579351) (lf 1026932878448541828) (lf 57731273269289) (lf 3457383)) (node (lf 8560118005452542083208) (lf 5167996997) (lf 69826438291535) (lf 16643981319))) (node (node (node (lf 139273) (lf 14362329174) (lf 139273) (lf 139273)) (lf 101717107859607) (lf 66526426767385) (lf 8523751521)) (node (lf 50031738724379) (lf 69823216705567) (lf 123710025212065) (lf 3277117)) (node (lf 3422871587) (lf 127007486189767) (lf 132506789388489) (lf 3506547)) (node (lf 129205167022243) (lf 5436465223) (lf 132507192107217) (lf 100065759117336)))) (node (node (node (node (lf 1335431) (lf 13423247432) (lf 1335431) (lf 1335431)) (lf 1433647) (lf 132506252353743) (lf 2072825)) (node (node (lf 99516071190675) (lf 136354877866086) (lf 99516071190675) (lf 99516071190675)) (lf 106115288703129) (lf 999920078253801626) (lf 3416479)) (node (lf 4093911069) (lf 106115557105825) (lf 1876069) (lf 3342673)) (node (lf 56628540153895) (lf 128107668971721) (lf 129758144315562) (lf 3441023))) (node (node (node (lf 319495) (lf 12214845494) (lf 319495) (lf 319495)) (lf 1450033) (lf 1531272257321074708) (lf 8389615707)) (node (lf 100615985504407) (lf 104466222637226) (lf 123709890977949) (lf 3326223)) (node (lf 6375612447) (lf 1613893) (lf 1071984270166769830) (lf 3342685)) (node (lf 8486322024707295297670) (lf 129206509478091) (lf 132507057823917) (lf 1032197))) (node (node (node (lf 1679517) (lf 117661166649416) (lf 1679517) (lf 1679517)) (lf 11289668611578869858322) (lf 1777753) (lf 139104060407996)) (node (lf 84628054252200188107194376) (lf 139100906021021) (lf 69825364418591) (lf 3244331)) (node (lf 87046201075363972919820304) (lf 56629748359235) (lf 66527500738601) (lf 3391851)) (node (lf 58827831877675) (lf 14027432139) (lf 132507192090831) (lf 1032199))) (node (node (node (lf 1319057) (lf 138553095848026) (lf 1319057) (lf 1319057)) (lf 101167352037526) (lf 136903762043081) (lf 8389599329)) (node (lf 10404368998033204142098) (lf 106115691372719) (lf 123709890896033) (lf 3490115)) (node (lf 11476983971) (lf 127008023044291) (lf 136904835670185) (lf 3408249)) (node (lf 1053944579064422562) (lf 7449731143) (lf 132507191877809) (lf 128653061865496)))) (node (node (node (node (lf 1597603) (lf 15302295652) (lf 1597603) (lf 1597603)) (lf 7449468967) (lf 8855446076609906966672) (lf 2072757)) (node (node (lf 810733704834072708) (lf 136355146301546) (lf 810733704834072708) (lf 810733704834072708)) (lf 136902151184537) (lf 1810525) (lf 3383707)) (node (lf 6241624093) (lf 869299194305118368) (lf 13134568224772871192612) (lf 3473749)) (node (lf 100616656707747) (lf 8560262138234951729288) (lf 68727060930667) (lf 12885991488))) (node (node (node (lf 1368199) (lf 138550948364346) (lf 1368199) (lf 1368199)) (lf 132503030849705) (lf 48934106488855) (lf 8523833403)) (node (lf 118208171532435) (lf 104466155389082) (lf 139103322218653) (lf 3277079)) (node (lf 10805829787) (lf 55530505183301) (lf 62129454243941) (lf 3375461)) (node (lf 31338833174537) (lf 120410416439491) (lf 1957999) (lf 12886007872))) (node (node (node (lf 9961593105864873607174) (lf 136352864600136) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 31339772698647) (lf 66526426882121) (lf 14093884496544365527102)) (node (lf 101715631349909) (lf 139101174472861) (lf 123710025195679) (lf 3424567)) (node (lf 106113677893785) (lf 56630687883331) (lf 136904835916005) (lf 3285391)) (node (lf 102816082665643) (lf 14027432133) (lf 131407411994831) (lf 16643981329))) (node (node (node (lf 1543675923) (lf 131956428636256) (lf 1543675923) (lf 1543675923)) (lf 31339772715033) (lf 136904298930329) (lf 8121098337)) (node (lf 102814874558611) (lf 864796144299262110) (lf 1013431976714764448) (lf 3375433)) (node (lf 55528357437477) (lf 8486466157489704943750) (lf 9150634525732254580904) (lf 3506553)) (node (lf 4094042157) (lf 16040730831) (lf 132506789224625) (lf 12080971816)))) (node (node (node (node (lf 303109) (lf 16644472952) (lf 303109) (lf 303109)) (lf 16040468655) (lf 679955) (lf 8120901689)) (node (node (lf 30238650343447) (lf 138554572243056) (lf 30238650343447) (lf 30238650343447)) (lf 34638576115755) (lf 6241869853) (lf 3244301)) (node (lf 14832345243) (lf 1597507) (lf 1892455) (lf 3408215)) (node (lf 127005875314855) (lf 58829979623499) (lf 68727060930661) (lf 15301910628))) (node (node (node (lf 79791760605864921497911300) (lf 123158187999296) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 132504104607917) (lf 12617996333166656798742) (lf 2072701)) (node (lf 7895918115861830975622) (lf 11658630518499585654812) (lf 1135030266232406172) (lf 3277083)) (node (lf 10671579287) (lf 125907840311491) (lf 66528037642343) (lf 3506533)) (node (lf 97318121824421) (lf 981897982156300482) (lf 61030076833871) (lf 15301927012))) (node (node (node (lf 1433759) (lf 123159664394326) (lf 1433759) (lf 1433759)) (lf 11437233557518980268054) (lf 8120967257) (lf 8523849793)) (node (lf 7969822186296669536392) (lf 34638576148527) (lf 122610245099679) (lf 3359035)) (node (lf 8265006124671624773776) (lf 113812943986883) (lf 132506789404841) (lf 3359091)) (node (lf 129205167038635) (lf 15906480325) (lf 1080995317645164718) (lf 1032209))) (node (node (node (lf 10134659219) (lf 126459138850916) (lf 10134659219) (lf 10134659219)) (lf 66524279021593) (lf 104576584825608357357961290) (lf 3162371)) (node (lf 120407194820755) (lf 106115691421881) (lf 6913040483) (lf 3490121)) (node (lf 99517413531813) (lf 99135754527527676485877828) (lf 109412288176133265261609002) (lf 3375485)) (node (lf 11611234469) (lf 14966972615) (lf 1085498367650955440) (lf 126455112319016))))))
set_option maxRecDepth 524288 in
private def p2460513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7c0bc40a7805a029a1adc03106b501ae018835c807f01ac204401b803600fa046c01d01190dce31688e2805300a44a1434580720dda121c03906e5025601c8374808f00a41a240338066011a039c073082d00960128094812f009404b407180e2090a0aec6671165010e0198042808b00cc022406f80de05721a0c03911c102f601a80bc817f00d405f41ad806e06b20d4c0370351030601a80c0830f00a41a04027804e061a0afc06f02bd06be01b81ae835700dc0d5434780520d1a1a1c02906850d260148348830b009c0c24181804e06020c1c027030526e601289b8935b0f444d6494d805225324e9c04101c127461dd848c939f0dc429949cd89f213cc0ad847a939701041cc49c9877610124e3c03b03911d4e3ae8752938b0104071474f8f061d3a4e1c41309f127062d485ab00a51a963528056937f080c0f5498786aa261a4dec421087126ee303851087b717ec1ed85fe8d071a0c00249b98102046c04b49b782de0aba4dac1910a16148a4d9c1e7055d230e20a85fe8ef7062404c82708b5f0adc157811d118516b62d785ac8de31dec37849b1833e09aa25bc24505c60a9225ac4b5096e014a16cc04f00a20b624d7c2f1015e09b24a8c4ff12a11d863b0860c91b7141c46d497b8ee20e0248bc037122d25c622e841b12e123a619c88e90a2223343b2488b89fe1404445495992b225ec4b9468f86aa14ec306868f0a411a963bd86a4935b0ca41e049ab8a4224a428849a98c1a25ec21c49a78696269a35bc057014e1aac3ab86b68e7b10ac39e8514934f026421e47158ee61c524d2c73d0a211cee3b9873a93470dfc3b8851093431e1437dc7730df5267e28385bd13051b7637586dc933b00541b780bd089910ce19c843293370d544ccc4390a42265e3a38722932b066429647898f1210aa4c9c42b0e271c4c3c1876f0c41264636d825c8d531aa402b498f86aa10f24c6c5b70bf9262e210897292bb13fc4ae49898bbe16222dcc5b9130f141c290496d869625b24c2c5930a21260e0c785229303063c30685230d1f1a3c3b046d78ee61b5a4bfc78f0e8b1dcc3a2497d81660a2407046db8e4a1cd436d497b8e3e1e0c3b048c788320d5419c8439118e10aa4bcc34b072525de13f89758aa618824b9c0a3087525c619c842a92df1064215496d8b6e14824b5c41908591a6e02583a50e021a6a454c60d115218824b4c1a50a65259e0d2853092cb16f429048ab9156191a4b1c5bd0a452586140831c866f0cdc288495f86620d341c0495d831e14924adc5010b360cec28849598c76091430646838efa1a0a34ec69d00ad16ce2d9837e92af16042bf83c907491f663ec86170fa9255634d804a92a7130427c47dd8a9a0ce428847d98fba1f6430987d48d03241c288467f8d0219fa3f0c35508711f763ee86590fc1254619c85110e7a10aa4a7c1cf03a6120423f80e701d60e8c1cf88bc8e031dec380494d86520f441a3494b89fe140444785cd112d0b5e143819f03910b5616b82d4929317540d1852c928f0a1c135492d86e224b24a2c3e100a612dc2da494387ba0d1a4a0c5d50bfd24fe49f88550aa21ffa49fc53b0a7a1fea49ec139028a0c62462c4b311890fce1fe83f30bfd24ee149893982b6038249bc47509f524d61b3852a92671364279490982b62422498c195038d1bf63ae86fc925f13641b2844a925b174c2954789920a1dba34bc905086516ee39b85bb0d2e1e2432b492b831209ba390c7730e411c763c5871c925323bc39b46cb8d961eaa372c77d0dc9249e1aa8520924b169c3a0c4ad0c9d1abe14689088d1b015c34686ae8b671d043c586f68b5b16b402945b18b6216ca455c8ab0e29248e27f852092430d5448fc4ff0a492476174826c9237067c296491986d214aa48bc22700c924562348446922710542b682410bfd1dc637c87398f061ce22d9c5b300a51ae639a86b88d231a443b8491191e21ebc36586590f551b2e30b87928d271a4c365490f84820c6a3c0c7830f011a3e3478742921b0a04136490b882a13ea484c24106391c661de849485ab0b5402946958d2a1c62483c42f0e7b1cf43ae8716920b1e0c38949038eda24063c5878891ff237431048fd86a6148247dc6fd0eba1dd236fc6970dbd23c647887a68dff1a5437f48f986b210e41f8852091ef1c843b9878e8deb1dac37a48f58842130c1ac843891e71dd431048f18c261e4a477c78b0e8123b619c851491d713fc28948e98c72106c30648e188022382473c1e70b2123962e6859091c714042cc857c8e9b1e2c3a648e18456019246fc5010b01237639c87830edd236e12d85230db21d1e3ae874691b306440c988af915e001246bc0870859235607982b091a70ac40a4849091a3040c24848cf86661442466c6930e79232e051825c9193063c12d48c78e3a1a5c38848c58962014a461c58b0b22082c1ea80528d4f089c0b8469d8d4e1a1602586850d3923062dc85228cff19fc00248bf877a163a45ec005009619fc3bd869a91770014384877b0cfd1b4e3c586d291731a5c1aa87410a4122de16082b0916b0da422248b38cb6198443d860f10f122c61af83b7065922be02b86830efa1a9a456c6a700ad22ae348878491531d7c3c5876c911b0ca42c4453f8696149229bc53f110a223c29b889c8a7f223443f853f1105223629c85491119) (ReplayFast.packedGroup 6 0x1c02d47b7800e1eda02cc00700b100d6003803480bb001c02e4037800e00da3d1c0070f4500e600380388ecf001c3b345ad800e16b225ac007096916be00385ae9383001c4e04945800e25122d8c0070b610b5600382d4918b001c4624053800e014a351c11d02090ea647c835707521a8a53cc4150aba0e523b1c8eb0ec629e24edc18d13b6148a064c0a1087604bc06447a988761ea40644a7b82ee29e60ba88bc94ef0a1c17489b094eb0064330872c94e7028c0644a51817609b22ecc5d914a129c63858a6f807a2674413838094db04fc05f45e78bce13e2535c0a1098e2752534c53d06aa0ce44fd4a61807a2982533c1550635299621084c50875298e20785f894c30d3c1c04a5f81320b741364a5d891a100c2c441ab844e06aa52dc229035529360d5827289eb055427a49538492107c394482787ce00fa3d4c14d12a51e56199842a8c1b11544b9443388361274216400b8c1a063c413400988c610ca003c009000e002c3ca87a90c2601923d8c5690c511e563d8800b0012001c3ca86171499170e2e186a48ef31b743bc862094b319643984a5786420e92373c68b0dce0afa52ac6ad0ed9294e16082ae879b114c4b543cb87960f344b74117822e044c4b5427183360bbc1384a5183ca162a527c14902860aca526c6590ead263627f818f0f9a1b5436c87390d261bf43a38511037a0e0c2918593045e101c4c64a4b8a06141433f46978d2e1d0a524c65b0031291e39b85108b730d542dc4a458a4a02844744a4386760ccc45e4a41809e01342da4a3f8ad20e6a51ec35706b222ba51dc6dd0c1928e61938344946f105427e4a35823e0ad2519c2b104020ada0b2c21302ca07524dfc2b1056a088c4df4a318672106c508ca110a2102f609f80bc842b097410a825e945f108c1a6843c9183141c4604a2d801e004401a4a2b8b9a14b2499c40f12651166233845910c528a620984fc944f056c14480e2944b08fc18c4a2388361202510c23f0bf9287e22989d4943b1c8421e49a193422672463c4a7094a231a50dc6950dd928660ad84f6942f0e141938342942b0cac1fc82429427021c2174a11919a1aaa507c33506fd25f60ad846d12f903ae241847f01d6039c24d88bc941b16542884a0b893610aa45ac4691169282629086070871084610882170379281e285818b0a45281619483d10685280e20d842a94030d34211843893ff106421c49f993f212324fec8970a0222124fdc03d070127e60a1849293ef068413549f585ce0b9445649f3827a138246cc5a30ec51f5612288d881df1f540068011001e019203dc13100f603ba4f8c4ff0a7a14524f7c00f0e6101de03b8425087527b62de888e93d7109403d843a93d31d1c35549e78aba24624f2c5050a061a0a4f1c16f03d1278620c886693bf233428949dd834a0dc44d549db8422085c0dd49d98c9e124415c80e50549275e19c851893ab106421d49af88321b424d5c011001a00da4cec03d0705258e1fd89ac92bb17342954951883a107c33f47558aa223b22d2c5a500961d524a7c55310a5250e059844691d306340c588ae91c702cc13648e1880e0dfa46cc2e304b9231e17382e50d39225607588bc904f1b7412d48258dd61d34459857e8ff30cec21547e7885a1c5439547e3884210ea3e8c7f704f220223e6c24504b51f260ec858c8f8b0fd41ff83988f87028c21f47c18f821fe413f87e68f8309ec13c87e28f7f209c2cc88248f7b22242a7880680df04f403747bb844a08a40b847b983ce27042c547b7938216223dac06307f616443b281e88f5b157429547a587fe0fec19647a3807200d422447a187fe0d123cfc50712c51e663cc879d91361664444479b828604123ccc89b0f0622223cbc88b0f17166428847838a0214422cbc597112a1664441477d9112201c449895d105d01b6318862b1071008e03680228b2f165c2cf88808ee702e4136476b83fa162a3b4c04f02091d9e01c80370a651d962c482030b211d8e0bb88ea8ec3114446340198f4a00623afc79b0ecd1d763cb87648eaf1eb43b147358f3a1d82398c7a90ebd1cb63d8875c8dd31e8c3ab40678f321cd2032c7950e6101163d0872c80671e7c3744023804600ca021c023008500ae01180448037019c015801a80230044032400f801e0192006c00d00c900663e280188ecf1eec00c47658f6e00623b1c7cd00311d863de80188ebf1f2400c475d8fa200623abc7c300311cd63dc80188e631ed400c472d8f820062374c7bf0031016e02d801880b3016400c40398072006201bc0370031017602e8018806b00d400c404b8dd2012a002c6e90009015e39880568d431d5c350468b8eae1a2a344c7570d111a1e3b586868d931dac364424f8efa093a381c77d0e051b363be86cc8d8f1df436346d18ee61b42394c7830ec11c9e3c187288dc31e0c37046ad8f161ab2375c78b0e4d1aee37586ba8d471cd435147258e6a1cb2377c7350e490c963ae83248c1b1da430646ed8ece1832368c7630c191ab63af860c8d571d9430643258dda0c92351c6ef0649093e368824e80af1ab402b46a18d56015a025c6a300951a7e34f804a8d171a8402540058d160012344c68900091a1e3438004916718ec4a744178a0223a2204c4ff13550dde29d895086eb00bc46c435d802226720a7c289135d01a6034814e82f3)) (q (ReplayFast.packedGroup 6 0x208430888170b321404316813d0f16204407784d3043e089411588130836197c40682430efe191c15c82af062a202c1458809048a24e617187b18e521e3432b42438c26106c32084c10c1e208430888170b32140431687d30f261ecc37588250486288a320c6130c1e208425186408f17184c09e84db1021190640a849d027a204c26988108c070524296852b07fe245a2eec6131046184c307865b104116ce309860f1042125c24e848d1025160e122880a89e30d542de840888ef1f641de83b501f6040c029858300b50a8615082b11015090e2ee880a827b10d4309860f1042184401d8243101e04f41bc840301de16cc41184738fb211cc32f865b101a20742b484150f620a5c14a8043147104f63ec8473027a13c4411865f0cb6203440e8a370ad210543d88297147d0de6309860f1042208c153c7d908e6197c32d880d103a15a43d888c3052e0a5411c80430f8a03ba121c03b0982184c20c84350c1e2084308881706f2114419c84770c821a3c40c878b06960ffc121843906561c7c48286e10c4610ac30186090a02125c322849d1036204c2c884d70926073407780e5054e0794405478b8c26183c410852b0ab6152a347c33908a2106427f87e10c461c7a320c33908a2130420c85b70c82206427f899a8c83100c2d980ef09ae208c409865b093a20744b785cd0e2e206c46685010f1516ce2ea854b903a196c41144f1829204f4411865f0cb62034278881c88ef00ec309860f1042184440b85510a76152c3fb8819103a2a0423b840301de208c0a4813d0cbe2034278c295121d11de3098611102e152c40e853b103215443fb8a810a6a0ce422884c10832183c410852b06960ffc21c80ef0e3e135c4828813093a10aa01dc7d90c26183c4108611102e208c32f865b101a2074563880f0b66189c40c855b0a5a00ec2a887f715120a5412081990c5217fc23b84f100560c740e5820b030900ee3098611102e183c41088230cbe203432d881d158e203c31388190b66156c295834b0672114420c843500762414311842b0a02125c24e881b102612341dd83bd048500ee37c871f07020dfc21e803b080e02642ff82410fee00f43f28477052e24e2313c33908a2106427f83550a76188c38f87430fc2194429046238e7224142888641085516ce3088613102e2b1c407833908a2183c410862b0b6e1a3c5688623080e17bc313881909fe0d5429d85b28c4f18443098817158e203c19c860f104217342ea881b01de16640aa831b0c4e0a5c14a84f70fca1fdc24b8551133a26ec37c46238fb2184c30788210c561a3c3088817158e203c19c84511592188c23b86270fca00ac49f815509f20c5c18d8497057209044b787f70e2e1c5437e878514d2191c40c85990b9a206a49fc80f15a216dc07782290baa174410f81c91032206c49f8355159d2b462db85d30b9e206440d83550a762b3e2cc840895930ce422884fb09e6055424b896f0e2223bc56780ef0ba6173c5644acf8baa1744564c81910360d5429d88d8958f1f642b4841508e61ec42798297052a28fe0218a3f07320c9c014468f8c26183c4108611102e08ac56780ef02820bc4176880910160914347880f082a2b22347c5b70c261064308881708a20ce4563881b0b9a206427f868e958f184c30788210c22205c28086ab0d5a1d4c388837308560e7424e8ac6959f16dc2e983f70b9e206440d85991592203c566c33906aa2b2e29d8408959311cc3d8830709f52b1e24a8812958b020c08240078fb200340034ac3929a1254246811f07ba12fa560c19b04d52afe3ec81e50b5d16ce2d98520957b0d942224a7b8fb2003c008800d0ead0d161a28a3d872e0e641eb8346935705141a048e98082072a114c2290c791e5e05d84468c7b1f644d545dd81ca0ada075c63d01d5176e2bc87968977176c03185dc897312e402784ba81d7106c075401f803e29ea018c031147900be01788e8952b150c54a4a6988aa29a24b2c45514d51ed620187b491b3141c4b245b98a7a23622a0c5410b712a062ea8a80896f18dc25b4271850e09c24f1c22113c52a861fc8aa0817b020c05e4935865e0e423b3c9350ecd29b60418a6c8ecf1f640068011001e1d9a48bc7d9122d26ae00789aa95771aec38d4ab9848a097a55bc2e30f992ad637f837e956702cc142826e83f3005408241f783f207dc0dd4ab182da0602557c1e70b1526ee4828739137610aa556c017068d2aae05f8a86947328fc51c8398955313fc2914aa7804e05c2552c16b03012a8e37288ac95430cac04a4a9f884213143f047338026041219ac4a5066a10aa268c68d0e66134254ec0a1099e10ea4d8c28713612a6e1de848c9533040c15a4a978b32144a54ac45713352a4e081849295231ce438f4a8f848a2a3639486d511952a2e1cc8a39073506fe17481bf023622da0dfc619009a0ba4140825304d60abc158816f023206040df8312951309042fd4a8784de06ac1364a45802a0092504c1e70b1d1a9e16482cb00a5160e2c182090d4e16ba21fc8ef0e3a282421c843f0b8e181c211842514892826477871d14112a161f0812700a52a0e2e984d908092a062af819d0a590cde2d08336904b18e44124a7f94fa212c33288a694fb1964338884c945b008400f8518800f001c51649dd800e27724d5c00713551ee600387b880b7) (q (ReplayFast.packedGroup 6 0x17542e685d3103603bc280863302aa10e411f82410bd217bc25a87f70c9e13e427e854f058e0c2c14b846f089e202c40888090fa2188420c845d848a295221cc0650baa174c0778155088210e4407855d082a180432586490632052427c44418fb2055418e831b0c9a0b540a489c288731f6430a88170076207c2a6833908c201942ea85d301de05542e6881b0c6614042db82750c421dbc3b68739120a240428885930272193c16382d505fe202c20984f90c0213040a385270cae099e13986408273125c256894880cb1f6430a88170076207c03285350aba203c23081390b26169c32585b10be6206c0ac8501063a1f7413a88fe82731f6401d881f00ca157440784610c2a205c19c8139027a157c01185350bfa193c11c82c706020b54187830b10160f0c27c84fd0c6e099c34a86ef052a0a5c408847b0832284c06c429789b2136c07742958982026422089d51021099e260880b067200ec40f84610fee1f4c3d9873f0eee18843e8827f08de09b413581a50fca03bc04c844101561ed4408805d1036106421d831f0a021c7c37688ed120a093400f896f022a10ba09ec7d90c92288425a41398fb214d42f884130bee0b543278497095a13bc409831d083609d44c940658fb2185440b803b103e14ac1a581270b26192c2d8864902b201942d388111036106422985010272101c20a880f067215343b887dc827314ac1a5803b103e17fc27c82410982180c3fb8439062e153c37782750eee1882032c7d9024e16c40ac86490c96164c295834b0c2a205c01d881f125a279c1b7880f08c20ce42a6806510361404288873f119a1bfc3ba837f0c42101c13a84f90c060c5a093c7d90bf617e411f8413096a0b5432740658fb2169c2c485f9079e0efc16a87408077184c308860f102e208401d881b00ca177440e8823024e17342ad895d0a5a0d2c0c4865d0cbe04f440a880d102211ac5638139088e18a4407809904ea0a5c133829506721f9440487f70aa200f41c086f90dee1b4c12f86090c16188a05bc0b700b1087e2c984070bf104e630985dd103a00ec40d81270b9a279c407855b12ba0dbc496852d00ca113c23184470fca02b405887a3034603ba093c613024e04f440841278fb2184c01d881b00ca177440e88231032183c410862b0c22205c32e865f102a20342358ac7088e111409c880f06962a842c989c10b66090c0ac85b709f613dc2c8840f0bea049c4a0893d043d04e6309880f0272205422e860f1042128c40c8611102e14ec19c803b103601942ee881d09fe111c222834b154216242db854b0b9e14840778743027e241424a89498856238620d88128273184c40c8611102e203c29d83390076206c03285dd103a13fc307882108d6111c222834b154216242db854b0b9e14840778749016204e437f87e509f6118c470478b85c609144c8464185c620222c1c2e3048a098a032c61300ca183c410803b1036152c4cd88150cba208a2a5c5d10a9511be0a3814904d90196309860f1042184440b80650b3e20742c9846f0076206c2c588230cbe197440688151336086449f85fb06f3189418d40658c26183c41088230c56190401d881b0c22205c09e88110cbe197432d880d102a20743c5899b09a60de411c8813101e24fc4a0806505de206440484ff0a7628c417585829283184430988170672183c410831b0632189414a8297057217fc3fb87e50c8e101c2a88463134124fe3ec84eb02b227042fe490b8336251a09ec6130c1e2084411813d127d11be0a486130076206c2c4858b07f6087e11180ee80cb156c301403b8c26183c4108823127e184c0328811043e00ea032c94900ca087c30985dd103a11bc223844506ca03bc09c8941121620524a4c21f0c26208c30788210c22205c2cc880f129220642de824306960d54408844508d624fa4a4c6110c26205c407833900ca087c41185dd103a183c41085990a02156c4a088150cbe04f44068811125a11ac0778447088a18a40aa80b106960a5427d87e50fee101c231855113451dc63b8837e9283184c411860f0cba20820ccc199038d019630988230c1e208449f821f0c26177440e860f1042184440b859900ca16dc2ea88191282203c121834b06aa204423584449283184c2ee881d043e208c30788210c222b1c52340658c26177440e821f1046183c4108611102e16642bc813d102211ac22284470696019440c85bd0486203c20a84f30ad21f642ff85f904662512121c339159501961a586130bba207430788210c22205c2cc85010ab62a044f3836f0a5a25243fb880f00ca086c19c8551015a250428887e5080e1cfc2318ab4843f1f6430988230bba20742bc860f1042184410f82430b7a20642ad852d0c0628e410d8a3f0bf617fc1ed8a4109d6014c1058319148f197c4064a3f8c26208c307893f104128e6309860f14722082121c6130c1e20841218a39927e266e309813d0f16204426c80ee8487087c32084c10c26177440e860f1042184440b85990a0218b402f865f0cba203440a8239027a0de4408880f09a60ce4409841b0486206429d83770a22118c39b87e512020a5c0ad865705ba0c6a121c6110c26205c19c85dd103a183c41085990a022a042ad87f70a5a180c2a882210486291a10fc6130c1e208410f893f8cba205210fc4030b6e190426086130c1e) (ReplayFast.packedGroup 6 0x135424982ad150a009c30b86730a96227a542c063150919ce33988a10cba21da542c171035a0ba43078a850997132c44f4a858cbe19ce0ae867310f9197e450865f108d18b6315862d113529a628d8a689507282425d840494d32534246849309aa0aa432785b294ab227c4538661114516ce2d9889f114619dc43d4a478a360d1a51fc145027e0ada51cc13f01060302509c35508320dfc37f86ec85b7013c02882da941f117c229887d09a6219a4f7c2750c4229fc232828f0fe9279e16f82e1115927760c685c10a45240e0ad846d051e240c18e86af047208fc4ec84f709f624dc209802300a6049407149d989b6136447f4903851e11b40ad880905a2104c51484fb0e82136c26c88ff04720c6c48185fc91ff003c47f49c387ae0f7427e49c185de0c6a4d5c2410abe07224d1c6171045268653e88490cbe22920ccc17d033124de20a893693370934356499382fe094a44ac0e71129264611381a8931f00ac0e14949846a070a4a2c36f00711fa623284610fd1240e4708902904f0dc417882ef104d25061b78532927b0ba4158492f833e0a1c2af85dd1361249633688a092070524201822b11ff0034008872c91c3100c0a4822b001d2316178891705020bbc003826e904f003c40c4679909a19e445046c98d921a7a40cc36f06e2003401c4811875610141eb832c87070e04413838285070a0c56047678a5a069c3b340f589ae03d22e2c4191351170e2e285c287970f2c507480f8b7a141c54a480d88ea2acc05988e3029e24bc48b480985a60b4402942018922123407d83b500a507b610081ec8fcb010c1c941e383c6003a3ecc2c50586014a167c2cf059a014a34ec39f0d391f46174826a8f730d544d447b78b9e174400647938f261ff42a2887e8f2714e42a787fe8ee3221c2a788048e831f6454246a78fb22772348c7d90f7119563ec87b6801f1f64007400d8fb20032008c7d9002116b63ec85ac896b1f6425a45af8fb216ba326c7d91381192e3ec89448b631f642d842d58fb20b52324c7d91189010e3ec804280571f6401543418fb20d02029c7d900a514be2ae85d306ce14ba320c4ff0a721442301c457131d081e2808a96830b081c0c245f78fb200444f743f991de1b4c1fc860904bd17be3ec86a68bd3082c10482528bbb1f641378531135614b22d9c5b30cda19bc43b45b390f219cc44e454b89aa132e453866710f5128e334884a88df11bc453862f10e111be315863510dd07a62c78589044a07a2235c8450cca225a220ca7f11450fe60c785470a490cae1fc832b077d10e600b83b903d503d63ec83b500a612bc07a8490861704fc56242a186e2103c541429789fe1f7214ac4610a9a0ce41bf4213831e06440bc41f382b613ea09ec065104504e62b68600824f140445440658076207c32c86610cc61994410881d102a203430a881700ca206427f8539024e0a54133827503e6193c24b84ad1026106c09e815b060e1f94232862102721dbc32a87270e52288c07282a0827b1f64093806510320a54133827503e6193c25a823f0076207c18c82dd0272113c2308453101e204420a813d09f608ac14b41398fb2049c0328819052a099c13a81f30c9e12b4409841b096a08fc24b8615102e00ec40f853909fe1f4c3c986210ede1dd43b689050e521d1c4808139085a0ce41998079101e105409e86010b6e15b455486570fee132c264802e83e71f6430a88170076207c29c84ff0fa61e4c3d985930b4e16c4324881b021205642de830b0ea215f42bf84390c421dbc3ba876d0e721d1c38e895b0fba23ac5548521101e05840f9821307d628dc23a84690d0a25543f28811115a254454e4439889e118451b880e86171cec34887dd0c42203c2278a3684cf1f6409382950c2a205c01d881f00ca206429c826709820c2c32785930b4e16c440d81590b7a0c7418b82410bea0b743fb84fd0cae113c3c7873b0e8a1a444758aa903661882185c7d9096a139c11f831c852b18cc31a881b124a204a133c127052a193c13384ad0c6a204a14ac7d90b6219240ac84f90bea0c72133c7d9024e185440b803b103e019440c853909fe1f4c3c9864f092e12b425a8813047e106c18e8441062a056c27684ef05ba1f9409e860108ca16dc1a0822b088a03bc40883e5098a2a5432b8999101e1e3c1ab856d0e2a1c843a286d10fee10b44b28aa900f200ba093c7d90c2a205c01d881f00ca206429c84ff0fa61e4c3d982c70c9a192c16a880b0786104c31b812702b60554181830f061a1f9430085fd08ca16dc13384f3052a2024135818904522aa41fe874307c6123439c8905065e0e2c40985110a2a011c20d81fb063e1ca4215842f0496093408a88bc852b00ec40f84650c6e185440b853909fe09ec12282e30c421dbc370872913b22382133c5b70c6e00ec40f84c1080608a4135880904f60b8c31089030cad049e3ec82c7101618dc16a84130c96193430a88170076207c03288190a7213e427e84c1089e049c2fe85b708060c2c13a82ff0c421dd43b6874712021c745548657052a0624133430b8636110411580ee824f1f6416a84130c9a13f422784f9058e202c3258615102e00ec40f88190a7213fc11c824106160a5c4088419087211bc077840307f6049c1f1838b0aed10e640487d1048a22a2032c7d90c2a205c01d881f00ca)))) (q (q (ReplayFast.packedGroup 6 0x61c0c28649059a12cc25683dd069215b42ae838d07162b0442f83270652005c17b809705d6288400886170806060c24a82ad10ed025e0d6862505f2005c00a82f502be185c04b80db05362aaa154c18507ba0d242ae818710be0ca41938ac10ada0e2c24b832f0a6a21845618495095e040415682a900a622fc440844510ee05cc22082e903e6220c44288a5112e200c447882b0a2a2836494899e91071f044e88659110621924e8c867110719cc32f4877841a06b42f684050021218642f8ac102922a5c52c801085ef052417b46258c4a0be40a281490895189617a844509ba003c312485f830a211e28d80288cfb00541de89d0830f146c0c346678cfa199c43b8669107d199e333866b108d19f643e88a10cfa2132419c6650cc2211a414c4af00a51fae20c88648f6b1964411459580c21652339c46508a61faa32fc71312dd16ee2018010830f061c0c28ab5090a29240a48029002e1ed4008459580c60bea17bc061028226b424a4187830a25345608029002a061c2ca84950c1e052425686490b76004417b8403144205722ddc4ad045608742fe815c8b2b06141ee834900522b041978ab50292165442f80108b2b130456882dd0a6a29642b4856f0ac21654440865f113e28342dd88908cbf22042ac8ad10cbe19cc32d82ef09a620cc4418861105209145084ab5830a2534014801513a312540c3c11f028204120c2c51b030e06144a6858f055a124a0c3c51b030d1da64e8800c830f06140c3876894b3087411585fd0bbd1da64a68ac914921da43da848c8ed325343b48492949308ac2c4483191a220c424641858a3606124dcca2100a5222e44c882d1122267c40248758cb22264432889110b221ce20c880e86d715542ef4265888e0dac22240db81b609940714831935a0ca402e47a3910a225c451885710c6223c278c59909e119de44488a710ce216c3ce889306aa1022312c4dd002200343d1436b81720dac01c456b8cb2222a113c8990b7a22420c2c94d030a2b74113430588322662113c227030a253456481870cee0c142a0856b0c4a0cbc29a80470ac215bc30988c10996208426a865b001a00622b5c6770a822534564856b0c4b004426a84ca8ad7253402385610ade124c0818625006a2a1a1fcc75714921cb2182c185044e19dc4a68ac915820cbc29a85690ad6156c0238349004600440288493091a137426a8403098217f4038830905d2184c1828a391372208406c883107f119de4a68ac90a822a5c47f800d14f619642fb4541929a123217fc75714b21cb2113c185129a08ac11382eb043a0bcc249848d0552193c5608675065e14d417f8541088215842b78ae28a8315a42ae856d15950bfe29a85fd15ce14cc570889b11422b6c433889310b61cdc4778540830b25345648ac1030a21cc17b8ab515a61da41c582ff091a100c43a860f02bb19dc0ae889d0cc621da33bc8a110fa19dc45248758bfa0c043274873929a2b2455a8ad30ed2123442fc4d5152e15a42654769802200343b4834690631974428887510e61a3c42f4633952e004400688ff14b229ea0c2cac10cea25340c3805f0456089c10e849315a60e3457286330bfa183c0c242ff8c9e0c0c27e41858a6615cc30b864f030a0bfc0e1463380be253424981f915c90b6616c86370c6620c216cc8390c76226a0fcc64f0c2e0b6408e81f9068d2b9602f894d09262b4c246822b065e14d457285df0ac215bc2ca84cb0c260a9e1538820958f02045634ae789a6132a52ac68f10cd28364438899141a227a2efca550bbe229432d889c95cb08ac10e8ac10bf92b6e3cc88a695a7011c1a480150ed12b061c483d7069124961eb85fc8ceb0e1419380468947197c25188a68cbf197c33a45978b2e177e32c89248b2f229c330889e8b2b2b4c17788c08ab3165c2ca8886835b087411585fc830f06b400b8ac115b61474572800f0202052424789ad076a079c0c3858b0ab2159c2ef4ae5844e2b7e0f0817095b72b040d68017065e14d41a3894d008e0144504848d0292003c48b81e105d60bcc56d8adf0ade15a45718617154d2b8e4608ae18cbe128e251889e8cbf196c32f45959132165444f4adf8292003c175844115bb124c154864e95b707842b0856302e2009c30b84409183201c4538893113622844178799031e1cdc47788c095b3229c444879d0d012b3e3168ace9583146c5604ad780da18dc41b4ad58456088c2c54ac1802e0d1c4a6804f15812b4e4538675909a19d44504ad180da2b3e54288a6959717f42b94ac195822b260a48141091d2b060098ac0958f046c08241ad8a3606b2562c5070a45218620c8860899719cc26541ad835a01844a68013002e0d1c0278ac1820a124a55ac94d09250fe642d88071136229c4448867112620bc3fa83550bb6063c051827707f21cda54bc4d514d12a16315863311310c1618285fc93db23743cc454b93da225a0d6c54b002e06b44d0c5690aca011a0d6c51b035911064d08440835b152c00b8347129a011c02883d70aba15b40318493091a0ab426a8403035a05c40138a838c2e29a6541887b94d2228c331887a950721f4452866f114d06b60d682e90c2129a632c865d10f1222e44b85db1109184603885fc8a9729a43088a69002e0d1c4a6804700a20f5c1c285610ade152c541488191162204283887e8a97) (q (ReplayFast.packedGroup 6 0x1c453484d3002e18cc2ef8441047213041978535158217f42db8033067a19dc43a87a28067177c3198441047200cc04b87d9055d01c600b851d067e014c22086330fb2019e0eb85ba80cb1184428404788321f82022c01100e20fd2019c1d7044a2494029402793f2189413380108033009c3078019091a0f4415484cb030e146c502401980ca009c307804712c627e4549816d012e0cbc29a8019131e00cc25184cb09761354269800f03c20abc3ec851b008a15d41c589c3061e08b40d0882108e62302022c235071100ce4d08026803314d437487570e5a196c32e80190e6a15942b4855b09a600cc033804509e21d7a023c0271342025c03281a305160702013c09700ca009c15582ff129a011a17fc09700ca009c1558615008e11041e887d8855726cc32782ab11a20bfa155c9b305562a4c4fc87ba8557122c15841c195260fe20d1ca09091623ea023c4930556163a013c06502da146c3ae81c10ae2258c4fc81a30c9e0b341638047158215b4013859f00c6100c30841a380ca15c44b1849301f627e40e081a30eba146c0b68097065e14d4534844109aa134c00781e104720abc161805307ae17f42db8229154e15b433b87a30ae719644104571891a0f445234389832a08b20e0c0650eba146c0d180970ae615c425d83890bbe193c16682c70cea199c4a6867309aa124c00782ab032a08b40e081708ebb01944188963152627e4398805b0e5a18cc332864f058e1d721fac3f5080617f233ac48d09220f4407d80528347146c0d1855d008d0c2e1ff84030a65068e28d806502da025c1a38047129a19d40288563152627e424680271142068c26a84030bbe14cc4db82c70ccd068e18581a3001d263e2ab8561008d26262ae85de91f7079c15b48a194ea1cc23ddc05b0c6505b6423816d0716146c023416d8c26146c0b680470aba10fa0b6c61702da29a22cfc00f06161eec10d85fc82db146c1a3805100ca185c0238097087e15b42cf818102da0abc16084408b3f019404b828b0c2e2a4c28d8347087e011c560859f009e110451b82c102b6061c157802509aa094c18885fd044a17822cfca0905fd10fe30b85de86172b7c007428b8a362532032c0650c1e0a2a153c1a704d50a2e28d8065008e15a426588a100ca146c02385610ad20e2c1a3804f129a2b040148097065e14d44c4843f030e0a2c2cf88fb09760a9a145c28b06152626032851b008e15a4251430b84da0c2c24948a18c2601922cfc8891072229c44988a1105e13fc2cf806d048a22e44f08a1091f7099c312898880cb146c03248f3920a25ba45fc0af000d22e6269848c911b028c3ea48778c421dd43a388618cb2222a42fc835112e200c447882b10c609144cf8507083227a2364c8fb1339020e04180348ce7135c247813709f118961dd8a5c83b307642ddc23104191506143800d033609c411a80ab131d13d61dd84d5091910fe26b84f4881319cc43184550fe10e163648178861b0914415407f80fe00d2032c06505b3185c09e42678b1208942c741f984ea0c6a07fc0ff00b1078e20c8a1080cb177c0148065068e2534027848d092627e42c487b70f3506160f1858a82bf07742c7414390ca22443f0885880ef09b413580350342001a032c2d9012e0cbc29a807700521504023838b071215742b68881068e253402784930f360c2c0a1807500ca13f432781f90c2e0c3413682670309019603b80290a82011c1c58347129a124c027879b0aba01d4440856d070a0b6404b832f0a6a057c0c2861700c906163ef87af0f9e222441c88a51126201c4178a0f048a063c13c86210ede1dd43b687390e521d1c3698515083a1df4554825b02ea1a0c1f789e682bf00a44a68493068e013c3cd801302860c2c22484e100c6293203bc535030a29a40af838b071215742b680768687221444b8803114620ac4478a0d0bb501de44084d30052130416c832f0686110427e814d02b601dc3d387c70fae20d444288971006228c44788630ad616642de873708122404477874d06ae0d6432b8a070afe27d414f8683084a284203bc8810cb220dc44387ab0f961f6c4488899100a21943f985bd04fe116c310876f0eea1db43bb87390e8e240438e843f0d721454554865706ae0d640da82e7005e01dc0674343914a219c56d8807119a1dd422084fd02b61fd413f845b0c41057e0c28a6909a6135426b802909820b6404b832f0a6a0d0c02783d702be16ec2af88810c4a110412085fd0b6e217c32c856b10ae223c43188b90e6d217e42c889110ca12fc49387c192fe195a312c67711fe16dc11b85fc8b77135426b8577088209cc007863284e7175411c85fc82bf13544d684d704e615dc249830b02be09c4220427389260c2c0af81a704e512fe41b82e3105906160c28a690052061a17bc837114620b443287f3048a0b8c3e0877911950ab6452882f15b61fd4466827b11e5061e1c5838909e50616502834307ba12320afc00d0209025e28d818710be057c17b83270652025c0c283dd06922b042b4856109760ab4026860f097e128c1758011071b135420242ad8c92014c25784ca855315942b48342812f146c04b429b84460874106415f8652163c56a888d055a12540a485ba812f061404b815f095a05720afc5df012f217c1948187030a0aa4324809701b7077c2c740978552) (ReplayFast.packedGroup 6 0x24dc27d844f08d20bdc1788291095b202409e414b8cc619640a5822d01aa15dc5348441095e12ac15582410fb2180c01588210cb60a340bf833705d20bac12981af07d3004c0124337851a05fc0e1414b8cc6052c116c4ad0c2e20520a5c56d01aa1964331814b110214d44028a690882221c44c84ab0fb20684227847505221fcc174827f10ed068620a88910ada201429a81f300861fcc13f84650c421dbc3ba87390e8e132c4bc88d8829703540a58577034212c432484ad0b4e0b3c11e81df012e05ec54c8734834329a422084eb095e0aac12087d90c9a077c0bd809715321d5a0a5c56d029612c432484ad0b4e0b3c30b81df0342025c1168a990e6a0ad40a08218829729a4220841509d612bc155856103be173c2e88a7b02020bb40aa8a3f02950a561f783e905290cd619b860706691976275865a8c6708f4319465b84820a34404831489d7104c2754633851a0b4418a462583be2a640bd873087830094129415d91a20144164817f041a076c0eb8491091a04040ae805d0781185615584f90232124210cc21903bb003c2e8818482f705ec0ee820c83b305fc11e804d00a20a34404859f0c0607641298769004918460aa84ef0f6e17f2301c2930bef056c18e45bb877a1d922cfc1550d5d0a5e448829710b109ce1da8a08812f0ef410c8273012d160609282528ad303ec248448b882a134c234848b0ad213ec2e8815505a915d62e383590a4115c617582ed05a915a62e7840d06ca27222b2c8dd0995158632689b88ab7174411c82eb127e0c62275c5a9003213aa03bc28106ca0d84462877300ed155e29a88090a3a16dc2f685cf0ba2260c53d882d02aa25820c6c18d0b922aa228ec41509e2146e2d58a2089e3014c0ac82fe89d716a41da84ab07c5132e29a832f130a011225dc1ff156112ce19d85a10a210fb61f68a5680031c0c366800089470f7c022424f82b624da0b2c41508d213ca000c24f00020e942be85810b3a0592245c41508d2134c51082ab09e511ce04c80cc88d70d8401c445f918a09b219fc44f067e13dc279815907f3104c02940d58c2a03521dbc39d0af902ae0558034871f1424290438d83e61fd207cca690cb20aac269875701f21242099c65113fd04be099812e81ab186406a412f825e03321c5c805106e2244430882d097e1d2c13c818f0dba1f32131c4cf0cad096e41a8803112e223c568882b048a267c0c782e30e961b7412d826304ea09dc04c87f102b60384236885e87130f0c029437985ba1dea06ac0d510450dae1618203055d0d261558a68868f21641aa886485e70bd4179800e86870d84196433f85560192194c491091a03ec1d8805285ff0aac182406780a20134519806702060bfc16a430589f20e3c27b42ff9162017216ac00d0bed0b3654d8756858f106430142ab895620a2154c46d03e509ce56a85d1157d08661dd85cf0b1100ce1758032834716f44cc415d876e0042032c45f00c904de30c813c820b11b450c40d58ae6207a037c88f11b2225a00cc04500de00641ee80d4812f0044080849480df011400c83dd00de12b428d83490aba0572037c06f00320f740228989069101be1b5804585b201bc00c83dd0a360d241a3801507162b044a6804515861254257810480df00641ee851b069204dc2b7806f068e2b044a68a17008a025c5618495095e040402980db0976101400884a30432068a09bc01907ba146c1a38045158612bc4a68495002a0d241c58ac104e60416082813709f509ce2ef82a900320f7428d894d008a2b0c257805301b60d241c58ac1092e025c19785350ada11043ec81f3047e102418a8275051609cc1408883068509ce40f87b504e50aa600c83dd0a3601141a4838b142e1112148c4af09da289402942738cbe2192133c40f071908ce27f8926846300e401a844a845b1f640ef89b30307060c11f87d9041903562ab85610691011600c83dd008a01bc04b80d5095a12bc27384a300a6146c1a3822d04620de206ac60f099501be2b285690691011600c8045095a057400c8045095a12cc3248273064e0f7404b829104ce08cc0d0861500de0e2c1a4406f85aa0c6418a806f01aa1122148c019008a12b432483dd012e068416a823f06320fd44f9404594d2177c00c83dd09ce09cc26b80970a36110402288090c350a2e4e888a484e7211c00c426789ba137c008422d89aa135c00841a38346005c0c18575067a019a00cc03b003108960ad87f484330b0414881c1855e086418a41a38a3a0cfc033c7d900ce014a019c2390631006600c8329091a006419480150066068c24989f90d46193a0b6c875112e223c42b88630a0e16f40b641a38bbe00cc00c8329002a025c24989f90f361a8c08c8a69008a1102038c28104a5011626a831904720042019c019064e0ca424989f901f6009c019851b1582193c16682c700a60cf40228071114a2274334884880e320cc33c404580e2157c0224071834214d444080710aed06860c388a5109219ac43c4187830e1994331883e830f21f433d884c80e3130426a84d3002208dc2fe85b700e2223c42b886302db0d54228830480e301c42358665107620f44398842808b01142ea85fd043614ca038c85b1126219c4f08a94806700641948027092603ec4fc8017012e177c53484410c6608e4019827307ae13ac3ec83188067))) (q (ReplayFast.packedGroup 6 0x1b443c188f9153a1e7c1268333005d052e17f82d1103d0416160881e80df13ac022c809103d006611c85d1127d002e00088a30c56110453480d5110a223c29a800b112e16f400c84c109a6135426b816d05aa15b420a8239008a217c17783150502207a022c4d310c6106426a84c1111e13fc29a85710632056c0ac840913320d2c082804507be0dac02940198002223c00588970b7a035444288a3088229a429a80190aee215c1208603067200ac2b587a30e6e23bc3a6879f06e606241ce88b905560cdc40f40198002207c000844114d2105406a88a30016221400c85350ada019c315885f00de0c140ac815509e60e1c0ae828102960c520aec5ed047208fc16a8053075a10120a5ca69082a035400084411146002c44280190a6a15b4033862b10be01bc2798387060a05540ac830905de0b540d0805302ba0eb40a541a1850201c624683fd0bfa17a4563849080df218c2b68497055608fc03884ed02b605540218409103e08fc20a853505020c5417782d500de0e4c022894d02971794202406f847e0d2c200806f0bfa1d0c2f48905010e25aa038c961103d019e20a846909f607cc0aa8043103e11a412d8077088900662b68803082a223c44b88a30a6a006418288d109e6056c0ac802508d21fc443181a1103e16f42cc862b09fe0abc0e6857f0ea21cec3a28207133e05cc038882a803315b44018897111e14d4155823f0296218c0eb815b02aa1fc40d082af06d6076c0ff801900cd068616e82e9105609dc0d041d7863a0c6449b827505ba0ba43f8882b0343267c0c780a30e961b74130414b855612bc20a846909f607cc0aa881f0ada010c0a5820306d6082454c83070781052e00c8a2107260d941a082d503ae0aba005c001114618ac2208a6901aa221444784ff0a6a13ac0a584c109a6135426b886305aa1a3c20c82390ba2215c49f856d063a0c64148880304ea0b74177883510560914005414b94d20004451862b08820354442888f09fe052c2bb82410c0600ac0d084f5103e0904275865d0d5e167c48b8159066e014a0d0c2410342207c0bdc2ab048212bc326817b0cba1abc19b867d0c2200da0d0c1a1153608042d58624834312bc155864d012e18920a5c4eb0a3a17942f685cf0ba2122c16a886302aa106418e8319126e09d416e857105e21fc441a8a8f1055000616c8000820b13a40ad87e48003000426080d50cb214d453484411122221c26984d509ae13fc4328a7b08a6106411c8105044e05b44cc856d082a0d2c0a5811d045a0e2c41081838502202418d84e902b6010c25183928297196417782eb0715047629a8319062a13a40ad8275008618842b28392820b11040008a6909aa196426b8a7b0472134c432845301aa052c27585d1127e04142bb813d10121aba082c2390522196429a856d146e11d42b082f680030b6400040f98afa1d3439b40018296035432c8a690882224444384ff0002060c07c8899034215b419f811d0c0e0b6c20989cd09f204140aa830300561fcc0f7828d082615b442c82410a6a00641f185fd075a0ec411481c302e605f44768757119a1dcc3ba882d04f6188208ec56d023a05640298413139a2084106c241051a0c540ae81ef87aa22e20aec41300320f8c2fe81ad075a178208ec6af104103e60c1865901aa1104534814b09d62a6c0ae80530aee056430a84f70be217ac07c811d092103e6220824114d2180c23d858901f203d410c41838cb2000406a8887088229a40a5853500a2060c44c81a10ada181c44c823f1122180c01588210b3e0cdc0f781890b261e7c494829683df08fc028865b02fe0cdc14d82fb041a065c0f741a18cb2000441b8ad701aa221c44884ff0fb61eac2208a69029614d42bb8805060a06840ad844f08d21fcc432827f083218843b787750eda1ca43a3871d049609340c688d9153a00c20c1c05101aa16ac0ae857703b220820aec3050a3a05542e785d114f5000632c844114d2052c46880010ada09040ae81830826273427c88b902aa0ca41ea83ad0eae17f453d81e104560abc116c2c11041060e2b4805282bb110432c8a69000215b4120814b11a20354443889109fe0b0c0c18acf1132089c0ae85930be20a5c4e6873711721d341db415d91a20904161818302ba20820c1c04d0c9a05ec1664001853a196406a8887112213fc3ed87cb088229a40a5853508fa15dc4028415060a13cc0ad815902aa113c23487f310ca09fc20c86210ede1dd43b687470e3a06342ba8a9d115a0004275818309e1000644884ff0aea1d3c39c8419159e226411387290f3e267c4ad8a070001060e0288805110e13fc32681df0432155c0c1414b8cc608b40a584850982125c06a86590a6a29a42208891110e134c25784d509ae12ac15584e7047e219453d876110b215b414884b1071615861778319101215ca258c64d0ba21f22148c7d905d60c620a5c663045a035414885770296125c32c853514d21104448888710b212ac155824108c20ce425888990ac2181e40488208ac3180c0158821051a05fc19b82530312021c34b879e89632084257864d04820aac255865b10121abc33e817b0c221d5a148c663045a15b40a580d50cb214d453484411122221c25582ab047e13fc148889907160684276882110122582148c4ab082a15b432c85350a3a173c2e88a7b02aa) (q (ReplayFast.packedGroup 6 0xffc201852a8717077c2d5858a870f0cfc48b83410a590cfe29882290a550ca620c860c85570aac194433783360722182c891110e13fc1824045808a0ad2184c59910350c1e05d8006860b14ec4764237846e0722039c399072e0f5c039430388e6113217fc2490d0d0bde1ab838e843b0c7410e831685b718c431b88a68437072c0e3821b035d0b3612287b885971ac404642c3848a060c4b942ad8ea61aaa0a9c47502a613da14dc475082a272a03dc6bf00f50a6629e8298837f0b2c0df411b8ade11e408d4299945a1d8a14bc4510795070617581c08523114c32f428b8b0a11da141c54714c1063629e818c84e711844ba42658a0e277212dc2851019011e2288046846708ec19b422d8a7218820d3c1a70d4d08961e383ec8447018c21c421f878e295a10cc20b0e81083614988e8840717040c98ac484030d2c49a411b853218a2040c451083213fc4f4841909fe1aac46683390a7608cc50985110b6e087a012c081023600920ffc53d040d07e627f833903b507be1f083d90c01076e50d842a83b30ce439e41d793d2249a0dac22b05f5068619c885a832b184c41141838dde1bb20bdc03d05c609dc4c6416d878a1c2401f415f88a61c4c1e6415d882620220a5c9af10c5050609d814501c1047611d8312822f114c43241058a4a096435640d582b213e2013c3bd004d000606a89a30002035403386610c2e207206ac0010bbd01c60ca894880df012c39784a8801711a422240018002268c534800100de15b442d88a70016130406a8889112614d42698a5480df0004453800b01aa22942bb880700de01b441c844114d2222429a84d309aa135c20a88ff047201c408b886711261f3c3d787df08fa283c4f081050c41045e13f82790fea20bc0ad82ef03f1041627f876f0eea1db43bb87390f021ca43a3871d0b7212cc320824d020a0ccc32382bd0ec501be5348441000203542bb800b114a135426b841511fe08e4037882280e308e42c9879d0ba217f2037ca0f09aa135c47f82eb1112224c27f85350582070408e89ef05020d2c3ba87470ef9002e00089a314d20004411800101aa222423e8141114e002c036883900de045c2b6885b06722294230889309fe14d40a588cd0eea1884038880909d6104c27c815b02aa0c0c156848d128e0a0c1d6863c80e3050414682410ada0004452859f0d5e180c18a81590fea09ec41782ef11fe103c4e684f5041a01c4029414b911215b442d83390a6a1f7456d859309d60764404805302b21aba08bc889112613fc45287cf0f5e1f7c29a8577100e0c1420a815b09e6052c3fa846904fe219c4f086210ede1dd43b687770e72241439487470e3a12cc2dc824b020a0a2c1e683330116025c4aa410589fe1ca4125824d0e7212cc25389550e02041433f85db075101be000882300de29a204bc951133619fa037c0010016050406a8889112613fc4528535095e12ac1558809047e01bc2b6859f051a1abc0bf860310b613b4129802b0fd20ce4043802502f60ab456c80130a8209944f0406f82820aac11f84ab1012125c000800b1072229c03680d51112224c27f88a50a6a15dc4038415029601bc0ad815509da1fd4021827f0c421dbc3ba8739120a1d1c265839306961df4290828100ee16dc43385fd079a021c2f4406f89f6258418e8469105e27bc4f0845c801700044118001114e03540a0806f00161e7431688d114d20a7444488a50a6a0b0404b856d04820a34301885b02ba0c5204bc00102820354444889309fe229429a8577100e0c1420a814d02b60564279814b0fea0094234827f10ce2784310876f0eee1ce431186b90a2616e40b9809704a610a41408a73105d01be00088230002229c06a814114d212ac155806f0f3a18b411f81f10fb2125c14e8889114a14d408b856d0c66180c42d815d85d21fa419c82ac822f050406a8001111222942bb8807082a052c04b827504fe089418e4097882a201c17e889309fe1ebc3ef85350c421dbc3ba87770e7224143c087470d72132c25985130c8e1b9c0878113022e219c48184690fea010c0678393036a0d2c48f400b91a2002c54d87d90e5a16a4139406f858616ac0ef809700de0ad20a5c44f08ca0e320a0c00113461102082c333084e1ca4126824b0cfd03e60ef82b480df1224081815f0e59002e4688a9b0e5a079c4d982b5028203ec32682188003002c00080678c2e207a022c2230561002e06a8001110a223c29a8a690882228c00580670982134c43180450d1e215a022c4d309820ae4315888f0a6a15b4401806f112e041441a804501f2056c3f885bd0b32218c31584ff0fae1f1c3d38409083205744cc87510f0a1e3c1ac857f0c8e195c0e788c681f3135426b82d5082a15b403781050472134c29a8a37070e217c1778183103d0116255804480cf002c15c80011146110453480d5110a223c3eb87a70a6a11f403388570296225c0b6888f112e16f4442859910ae18ac27f82c30fb20aac20989cd067222e42b5839d01f105b641a85bd0b3218ac27f8339048615ac1a9834f0e6e23343a687870afa15fc32381cf094e129434d414b800229a4220806f0015019e15c88a30c56223c3eb87a70a6a15b4401806f112e16642de8105106a019c431814b02b61fc4204815d0ea21e141b98647073a125c246415d883213fc39d87210e8a) (ReplayFast.packedGroup 6 0x2102192c3990b322114184c27d071e184c184413f87fe04fc192839886130c2440b43ff900a1fcc192c27f063f00ec1c7413f8fde16643f640eb90120c5c18a8159047e014a009c85908fa1dc440285590c16181444388990b3a166c1db87ab0fb61f2c38f87230e421bbc393878f0eee188413a827904fe05ac41087f302b60e5c09f88910026053c41b800d049609341f2811b01d609b413581a501560c7c44a8683090627d42bd865681d7092c42c860b0c0a221c2ce87ab0fb61f2c16e86570af602a4075834d064904fe305880f114d020e1228279024d00562ae840d0bf1004e0df828105d2247445b8015027e004a00ac083027e00521fec5dd04d500e6236803887ef171c47e43ed8abe2a22077c15b01dd00e6144803882f70da40bd425d84ba20da1ebc25d106e20e418986591069067e0cf89b1050e177205fc145017d0c8604e8089085e2aec06543138c26202a16dc4510e7e1a544b7425d8c2e202a0ccc15509f105ee234819881e303c4042412188da250a00ec01d0641041e29d817a81ef007412e400f8a0e003a02cc0f700b103c6078805881fb03f402c40b981720162047c08f00b1040e081805880eb01d402c4015802a041a009c013020d02fe00980be8183004c060411982420464189406d85b601b441b4095888e1134234809484b323ec47088e6840b0f8418b83150246081402941278a9e049a023c60908a20d5420d871f0e86011c47a843d124e1494263807d04b2085c35b4039816600e2190c48108fe042c19088bc879f0264532438782920e1a1b7c36f0a550f261d0869c816b0d142fe405f80c2017c2f04085810a016201ac0b5006908261f082090c9a16b42da43c18fee201c32c861710090e6640085990ff9047e1f08219023d0e5e11c89c086d7056c23a84fc82cf142c39481670a490d9e05182770f1625ca048c09100b10d861ff814700190d7e1f686ec868b173c2e8800c867f125c06a4337848a28ec3e6432b8b160ff42c743238bae273a08fc2b106d6047c029431383ce0ad216ac36f0333111426c844903321112167c2a5089e0b3c20484450892051c21f855d071a0cfa167c40906d20a963f487f108c6215a151c94506e2003416082ed01fa0ac2149c433093a22aa131c2ed001901763fa827b105d016e2af82410389016602c805d00b600320c3c5a9082617e207ac1870bbe17342af852d030e177c2208a690b9a157c544864d0b5609041ed85ff081e067400680f50a5508ee3ec82ed063103d607a88e513c61f6417688d481eb03d41954187914a08ec2e6855f0b4e162c2c485f908022a241e78187096a193c16789e3145508ee21f8822846b067c2af8a2a846317542e9800c843713e427b841508f508364fa8263115907d61b387ac82d318bc371872b0f0a0a94151847f0c8e05a419183c903ea22520e4c01700a20f7c0f441c788b6262a0d1c0a311961b6c53240ef8526243a007c4c503450036008800f001a071c3ab861701dd071e47f803b0cb20b520d7c415072506662218147067d05f62a7862111ba081a0b5c7bf1059046e3ce88a681af21a4437859910d50346219842f0153216419c888680e70ce43404071869e0d4c4574039928609bc13684db09b2245a01bc50d0e51001e30b800708ea11e45344007800e0a4c02080df127606641e0808f02a2185c0be803700e202a401c8073007200dc00383c102a2010414985630c3211dc0088a3c80e70344545839700e60f5c0bf80528073001c02086171276034400383c100820a4c06f808f006e0544038803906c60044138823504360724128891701ad02a62258361046100de08d8617000e010414980df011e24ec05485b305260104120840d039208341cc816b06be00da0bec617000e010449d817d01a21f120bec00707820544020829301be023c49d84e100e211ac02080070782054449d81ae80e305f4038800e835f112427041998526024c0ab89c4823b08cc0294007800e185c2b7856d0bbd03462b780a98ada16ca03fc41b08322172003c0a90626010400380610162186403f8017068901fe0038313052605444e28041015202bc10d814504a20c5a003c3130526001c4e2815b0c262a0a003c0a906260a4c020808f012603440cc807f023a0e5c1af8361000e030411a83368333005c0be86191262003c0e383651479047603f833d1012014c11d81ae81530c4c14980410ac611dc054800706ce11cc1cc808f07ee246c48c80c08153158c149804103320c4c054814502a201644e2836301260e641cb83d7101204740294477833a08d40e4440b86ce102c1ca431388ea11e454141af88ee07241898269035d11de031805f046a072448b831288e70a4c02089c507320e5c0ab83d708bb20244c98052838f00d4060819782fa065c0e3443987ee100c27d44278c2e29fa12ec079022622f2096c41b10e102b605689450a6504ae096812b04b906860d08888880316ac3b585fa87db1bbc21e416f82de06a21f1c857067222121e5c7590b9500b601686b687630ec442a854d10fd035e18c80d706290f1e443892311210f0614989d2876f2264280888686fb010c1ca430390b221944908886847b0d2c1be830282ff08f40bf81ca876314e42a188528753227c2a48886871f225c4428599114507f62a6854f0ff507ae0fe81ea871b))))) (q (q (q (ReplayFast.packedGroup 6 0xa3c1cd8617076610441d581f307320dac1e983e108ea056c4e184fb00a201fc2fc839108720d8427180dd00be17343d0801703d1017e12881ed00be0d8c2948171011d01fe1d5828f0736185c1d9841106d601fc0ad847509f60f4c1f0849700a211bc1ca821d000e14d42ae8567078e22041e0808701ba02640a380c1018a0f5c1228a3b0fa90f1e2c483450bda052418d43ab851e0e6430b83b30822056c23a84fb06d60f8424b821d000e0b0418b82ed001a100c2fc85350ace0eac04383c182be219c32c8864876711d4404839b02b6001c1478597082a28dc0f984bd0c32024c1d5439b8c3a0e6c127843e8757094c06e84bb14720ad21cdc28f0c3a135426b800d087e0e6623a815b082a034c51b421d843a09e41cac617105a1964417421d800e0f020f9c47502b628dc0f98317071a16540a484e282a7056c14784f702a60dac26c8411001a202410e438d882a07cc069813e815f056c0574387829e0d6e1188766868700ec3e383430f9d054e26d815286871ecc32c86170f950bfe12382fe865b114c230884e81e7079c0ef80fd01e60ecc02940678c1e019a12fc4a50ff104d6051825f04c2182c09a897280b301640294319893a25ba184c4d915790a262a6862084b7130412741098fa6042412d427d8a9e1882084c1090c2e1f6a12dc6130fad08be4538227078d062e503818b123e0fbc1ad41f782aa13bc05a41bb851e17da0d5c4670d9225da096c0d901ba11d401141258f8e1e9c4574123871a0e1a084c6590fbd034e11c815b0bee0c6c10c81ac818b03142378195114e224c452812d01a629f40ad82c11072091408484ff023718644444109900e063c0ca88a50a8a1ca436a87430ede097c2928621013210dc227886702120372069c12d018a224c24b80d310ce06f4084c497024a023c02983dd07a604241a1885a82130654452880704e611843b7890511ad034e0ca88a5100e15140af8087037903160ca8a6904ea201c0ca88a5104609e4417827f0fea046c433827d109a034c40483d307ba031424b810882372acc0d588e282130654452882f0fea048c438841b05820ae423788a70c322a1c0f480990156046c19683090c8d034e4038195114a09e4417882304fe1fd413e884d04ea12e40ad8109024a023c02983dd07b20c5c0098a8701a61e9427d412388c2114c42d825b10cd031610c83e100a60494062810984ea0e52062c31907c2014c0918125021208640ca88a7112622944038545092e29a453e85df025a07dc11785f504720314144882f031e06ec227845309f6276443341bb94fa18843ba8693037605cc411828f04a50a260ca88a514fa0a241cac1bd104503160ca88a5100e15143fa804308ca1884411876f0eea1db448286930e8e1b4c215842d065e03144178281037b094c30c8180818b063c0de803d018a216c12f83950c1214fa18cc3e100a6048c084839903ef08640ca88a5114e125c44988070a8a11bc2c9839b14fa0c6416e86710fbe1f3c25c812d07561fd4232862110461dbc3ba876d12c224143c086930e8e1b4c417842d0c8e23240c781f70c12091413085230a4a0afc04f80c504220fbc55143ab8bee0a3c411439b832a2294403827504fa0c744264399832a17cc2ef438f88ca1fd21c0c82f04f2201a193c505064b092c3564113854e22fc136410f821e044c06740f1816e03c211dc15504750c261a58a1d0f090276050809d115d0c064ff88f30e3d0a6e00982a70019099e287861d0f7a14e407a8892832f065c022849109260fec00641978202234a06fc155001901060208197082a11d414d839b064e023c05580de842f136c3cb41b98a4a085c29041398482105409c41b78842115c454416b84d214ca09fc4d909b6003200ac5d30029035e1188a6301ad02ce31f80b281af08c400682390bf500de123803680030004059c03b071e196408d40af88ea28da000c821100a00040b582790c260e3a000c55904ea04fc184803b0002117c0578a7b072e056c534401385de0bc40064001802604fc184803b071e1dc4059800104b629a2000c559007606e400040b3802604fc184803b071e1dc404c80b3036d00064328559081a046c13a803b071e22642c980150bf2224400080d7084224ac13a879f0e8629a430f890502b60dac23a849711ae03720dbc8650ab2103408d8acf04ea00ec1c78593037200542fc81b7044e00040c480d704d6131416e86570f1e1c8450f41b98806093c53441b78ab210341c788990b2600542fc80011122035c3cf87490dde187c5324013914e04fc184855904ea221c01d8023036e0c94432814f04620e3c44c859b076e164c54281b9054e2434135800d01320694055836d083229a45428859071e115c1db830904ea156420780eb0756099c20280d70982299438f80130e5106e642c886508ae053c118877104ea221c01d88050f561f2c2f182e9118a20dc53484e5081e28842fe83010fd602a40dc88ed0e7a1cfc24b8695139a10bc1858087154a094a0dcc27502e605d40dc8253010e10bc38887170d5a1bf4126895f11760e0a0dbc023027e0c2401d81b7064b25f453441b7807621641c78771100a219422b889110b221941aa888701520c9418181b3036e25ec18243258e861d2439c86ff13e206e41c0430986122014425827d063d0c261cc83250612) (ReplayFast.packedGroup 6 0x14a287ca51001914360aa82308a170eb424644d3820212bc24842f3881e12ac27c420f89a600320eac20f03a9019e03382f2863f202420982a885670acc30c8617063d12a6254871083d70ba415787d103820c544db81ea89a7040415843b589a60ed400644df80ce0c7a26ec1e91271135e074834381ce0d0a26ac35706660c0225ec7270e52288c125843889270224010416b82d61132166c50705990ff60d283fc88ab0c240064121827e04820b4c60902d1000e29e8002840f15e4103413b8abe04ea082c6090209034620d80d0864311541904059955e016223ec47d09790efe23e83be8917124c245448d891a122a248c491091503fe07f848a8207040c24540fb81f6122a080c1010915134e26f848a895f135c24544ab89aa122a231c4d30915117e257848a877b12ac24543bb8776122a1dac4dd09150eb61d6848a875f0ef4245437b876a122a06dc53b01b508f61bd823c831718e41d740038006062a103c50f040d04ee146813a870f15741c340838c76020a190c41f0641083631b820c801f1084007428589e61df20d5c553035507ce0f98390813b244404e4041850a0102010c02108c50bbe177890a833f158c0cf43d18502117a102c219040907d62e981f483930f440e4445d851a117224cc49912e10c26234830884cf099c0ca42098b6208221d4c3a905e5045e08b82f289eb1dc417944f38f7a0652247c48f0915125624a848a807700ec2a5443d807610f20f4c03b03d1042601d810889e300ec4fe421b8076086a07ac03b01e90b3e01d82ce854b00ec15243e380760f8a0a5c03b0295121e01d89cc881300ec204447b807621ea220c03b088111c601d894a88df00ec4014395807621e21a4c03b112d0be601d882a85e700ec45142c38076215a15bc03b10c50ad601d847a856700ec40f42ab80761fc2145c03b111d096601d888484af00ec2bb420b807614da0efc32f0c8106de01d8a6880fb1f8c210807d13d61bb43928480832f00ec048861a81b713fc21081b708ae0d5406d412988ae0d5409440db8e52095a036c03b1056218c41a82c30fe100460088ace80b3162c02c8588804f172c1ca875a802311bc03680110202009c08181e701b616442d78aaf05160eec13182f305f1036e01d806d09e20042013c06d00220404013803b14d2177c15583450715009e01d806d002203ec24380270c9a177a008c06d01b6065c38c83bd0021065e01d80db077a0d2424940db807601b406d82b503be0d240cb40db807601b406d844100761f641da8a6911ce12ac23840db807601b406d83bb0b0e0adc131844081b7125401d806d01b609641a4847081b7077c15a820b0b1d00462dd840303be036c10582b3149e08ac00844f182020d142ef44e18076177a241c63509051166232842b085a022c23143c98076218c22c8972875f15fc1e4857c862705bc4c882b2830710840c1843a84d70c4c41a4195832a2292111c28104d503ce0a482fa80b307940ef80f3001a0ebc11180588917122c409426385d6098a245c03b10da122c270412982521882277c241051a0c52275c5a106cd138e095806889c3185c43744d1861e0c44129413b84820c543578a89027608c2224c543130d047620784130cb62024357813b02b2245c08e42d588d20b521b4c15b050a0b04174831685ab0da42ae896705aa02e422444cb8502104c207801301d5131e120860289730f0438244b5824a1c32258c00d081e136415443d7867215443c1408d81ce02341eb86b289531bac511439f91ee0ca21ccc74d0d5a15f42bf824b07460e7c0e7839884430f1c1ec865681fb03f4158416f844205ba251c339120e275a12bc35f0e86095c48f4203840600c2245c65910e101062b68040847717f4207841304760032082c60b0c0a23bc38e8104891309dc464448593c616342938a5a879307440e783c888f302e4543447789761642239c5ef00890bfe137826d03120bfa238c103092510f60f486ac82531db438e87750e8e0416082843c81db04a4076446b87820e6a17fc2dd05fd0e661d9830c870b0ce4476851103f60e121a1c39906190bfe3e08aa8824b0d0c17f41098212049204ec343021202721e4c10906860f22023c3430212011a00ec34302120072106c10906860832038c343021201c20b4c343021205a207bc343021203da231c3430212290a1c2c1090709110e1a1810909a100b6084802c887f04242d240978686025a037c10900dd10e61a18109112910de1a18a4a88230d0c08485c2881b0d0c0848824803f0d0c084801e853304241a182988063042401843ff868625421f7c34313c90f661a1810913e900161a1800487af0d0c34443c786861a0a1e0c3430d0d0ece1a1867e87570d0c08488ac87370d0c08486a8873304241a186a4872b0d0c084868c871b0d0c08486a080af0d0c084805686fb0424345404b8212012a1bac1090d3d0d9e0848684861b04244aa402f821200ba128c343021222ca10ec10906e907f60fe894f0ff9081e1038887076e02a428a41f388ea0df205fc26f017e09aa0f6c421098a0d9a0f4c30d106901fe2b6839080bf017c03f81518c3a05420a9c15b08e20e3451b41518c2e11c41478153071a177a06ec151016203720c0c2eb056505c65568180818b014c04981bc80bf017c03fc61d1505017e30b861d0bbe)) (q (ReplayFast.packedGroup 6 0x13fc3658469046e04e403b804307260cbc28a842f03f6022c005843f098216f414f4161827a164c14081210ae6159c2b884ff0ade1b2c27282170ad602a418281fb03ba089c117857b15520d3c2cd8161012e1b143848a6f02f1077609e8217050207721d8c45f0c990bd622085590aca04f40cd820b0502138432c81210f5e20e43fa84650c421dbc3ba876d0e7224143a383b1100e16e42dd821705ea068432043b189fe09042698641065e0684234807e8417082c3c983b105de08dc22a45bb88ca106c24e8433064e1516044845889a704f426582810a8e02d62c980b50165085e09e8469042e01dc1e542f5827a02cc14082f5038a006217ac13d0502164c05981dd838a0772128c0510619000e37a80028303094444940fd81fa07940c0426d89a614dc00641298a8604a20d1c56f097e19642b48573034615da05dc0bb05ea09b226dc24f02b600cc09f423782aa105426d846909f506760ce823682030bb408045318a86118431041dd88c614dc2468aa1075e113405d81dd017111262b8856b0ad2089c224857a8a0f15142a187fa86370bcc009831a892b03ec24a83bb0a6108ee03185cf04750abe17482ae8953277c2c643138c9a0fb207ec93d062614cc19189411032098c07e40118022141a0f1c01103c511ae008846a855b004415642038022080a082c011020907de00881f680a3004402842c580220b1216cc0110951013616c804c897b004425e447d85b211f2166c011059901f6008807c832f0b640cb40db8022036a094c011025101b6008806c806f004401b45b5802226021ccc011073110f6008843c864f0044193434785b20d1a117c2d9045d081e16c82068b670044546400185b2000200ec0110039049e0088126866f004419b45b180221ec21afc01106bd059e008816681a30b6406841f9802207e2054c2d9015116be16c87ea876f0b641db430385b20c0a182c2d906090ea616c83a883b700440ed4081802202020ebc01103ad025e0088096822f0b6408b414b8022052a2d6c01112ad089e16c822689c30b64270414385b2050a2d3c2d9111512fe16c84be8b4b00442e2447b85b211ea27ac2d909e9167e00889528b33004451845978022288a2c8c0111421163e16c8a408b1b0044355458780221b422c2c0110d5915fe00887288afb00444d444818022120223fc01108fd15ee16c88988af3004432b457785b220b22b9c2d90fe515c616c88908adf0b64453456b85b221622b4c2d910c9159e16c88868ab700442bf4541802215f2275c0110c8d0ed616c88048563168c275404581f60ac40228263076a0eec24a437f88ae2a7a03fc415122625b403f41df882a04e403f859303bd0a1e1a285f90bf6103c14341c7898a071a0dbc593036e02ca198c55f0b2602cc2e68a888527156c09f428784720032114c4150aba17e20dbc5cd0a81066e16c81b68207090448982870a8e070c0cd8229027e2af2025c011052500fe025830d0e1e0ecc01f8331069e0dfa07dc0fb0c9a040a090c15b072e04822b2c65911250066234841502ca13f400c813e8403004420c85c50402076a2b1c65901e9111e23184468ac3118c45a45598cb22222200c5cd0aba10544618187080208e4029851d02b2035417983be8aaf129c010444185b21102080c10109a628cc28e42d78482157c16b401185b200422a7c263001a055418b44118eda1c7428084c514d6104414f418b83160d22283c793110222a20c5c28b0076141c0c5454b87e612520c1c6350305078e12c83e303c5060e26281828a9305cc0c481c28a8f0554178831a8a130a3c0ab809301c51376009850e8227004c08944c9810e1172261c3af0929124e1f7851088d713145328a5f0cad025605e8094888b029453242ad855a15fa082c50702090fc60458492804f0fc401344178c161e5409242ff883e10743ba87470ede1ce4186801f0de20ffc476800284070d5c01883c103a217043828956820b1dbc39487750e8e1db40828953006e080a173c5010b3a05dc28941f78836141c29d81f706720ddc288824d093e0e6439b422188a6118443382d510b5003e29c85bd0c6a1314007835906ae0a7c116827505fe026453281830e42092c126878f04410a7e31a876f0eda1d3c3948901064e195c17282e7053d0a26230828882f715740bd43eb8c6a13241f5847e8797118c22243bf895e00321d1c41b0676282a1d0c3e9004a26fa02bc39b00ae0f2c2844103820604041a2429f849a0a7c46f83a3074211aa1a8c351098626f216dc85b0a9a2222128c539111102fe0d280be8317106c31c8579056623c435586d10f621d4c39582e70afe062c24f8250858b0be426e826a83ef14ec20b41e785660d24161825907c60b6c1eb4119881e1a4447381e702320b141fd8a3509f1005e00b869111ce013c1df41c5877a1474404823f0b5607dc18e41c3838607142b6802a841f0b0429f85d904c6083a081c0fb0a8e1a440814547875e1622284c9b5032614241e04193936a148c290819300e115062ec8aaf0b120eec1d7837b04c600343ec80fc8a7f175c29f44b98972087a29fc3bb0b1114de1dd84ab091914c613182b08a5b0f0438644a9893e039c254842a8a1f0a9c287452986960d4c222846905850c96081849080a30c9404b404d80a2013423e45278aa227ea28ec3bd08be) (q (ReplayFast.packedGroup 6 0x155449684dc818305ec01c802b05ae0ed415285730ad6159c05485270696030406883a30116051a060c13d01820f2c1de851d09da202411f8960828f02a42b585670bc61b2c2b9802b01120b5c1da8a6f0e121c2c21b849306ce07ec3aa407b86fa01ea0a2c38d0d86138a034c13d0c3201a208dc0c101ed033e25080ce810704f4140826f121a113417881a680d3020c03486591112216c0d0854d13da0a2207fc13d051e06ec0ad8239047e0bcc18b800d028a12bc06c848701260fe207bc13d0502132c24384af09560a6a078c1a10f31030609e84630502132c27c81550462021428780eb075a0a82042c82702d5020e22084e1010601a40058085065a158c0fe86210ede241405bc6590123068418c8866810b002c0418069010a164c04881fd0cb2222442d8807034209cc24e846113761dba048c13d0c9a17342af8a81125a26541b7800d012203c2042c00b010601a407b865910b6201c0d0841b04e6127423087888107138409e8427027a01a404280ff0046020c2d4864d0b56202408d80c1056a066c32c815908be13f442d8807034202dc3fa40c1827a0a3c0ab809301b20c5c0de81450181046e32680270335020e0428069001603fc2e685890b16020c50a816f0a6503fe2b1800a81ef17341f64085827a178c034800b0a3e10d404281fd033619bc32c822f08c6222442d880703421fd41678273007a06ac3b787750eee101c39c89050dfa1ae419a89fb07060f9c11e8709029a1bc427c806b092e107421540b7880e06aa041c13d0502020c29f8112810b17342af8a81132a25741b78819016e03fc0428197062501a603484e0810704f4140853f00260f4411182a70a1e29b40d2800d006a051c2614069888204f40cd800b01ee017c167817b0cb220e443389e10fea20bc08d813d048a01a444d80830a02201c2d9828d1226090416e8a67046101a62e6840104ce08a424e862102be164c148876f0eda022c0448781064e01a401041438aba08c406b88c30b1e08e411f8053001a0f7c205413382aa12bc10d412f827a244c28686ae81ef066c005819f01c20b541c38409026e19643d788391136201c4f087f5111213cc0be827d0a02049c0bb81750ede093448286230aae1162070c13d0aba0a041fe895d03ea0d6c1b1803507a1033e15e84ea80af04f40ad828f08da0382005c13d0c32002a02ac06109561ccc2474027827a0a04027815908be03ac17980128037141c42a85530ffd002e220813d0016006c2b8825d0ade159c2b484ff0a72009c2bb80490ae6017c2d781290ad5012622d87791119009e09e801b0ace15c429c84ff001615a42b7825d0d960a042d781170c421dbc3ba876d120a1c9c3a7857f0e8e240438e8327049a15d40cd84e10996009c00283c1078e1c1c1ec8049098a0e8c2bc85c90b7a0e6c1d380e90905012609e85710ad213fc2ba86cb078e0f6400287070782045c2d78055038a012402b814280ab089c2bd820d03a216b2024c4ff0aea1b2c0578573153a0e6c2e4818d037215e41da8203098204e42bd80d50c99009e1ab813305ed006e09e800b0cb219b444987af10ce20e444484ff0a72006c41780270fea017c4f0812910b5009e122845b014618843b787750eda15fc3a386d30e3a109421188cb157208541708191043a00c429087c30b7e009a00dc13d0cb22224449853909fe20e400588670cde13840cd82810996278422986210ede1db439c89050f02188c2bf832709660ccc0d0801b092e0f3402480550b4601a615d84ea80ab15fc12689050f5e116425e825b0fe9012609e84970a3a07140f880b301ee13aa00dc53908a618843b684ff064e1ebc19980970d821a643b7857f049a0f1c38e87750e8e23e419c873909661ddc35c8781120a0bf405787f5025e01540c980490b72168c15d8069003613ac21480ce83270c342538458825f0ce41998453013a0eac50f87a9025e022c00d85b90041015e26084868017002c0cd844100ae15c412e85670aee13fc12282130ede064c0da4213827a08b429884650ad6017c2b941b58aee09142b3857109fe15bc365876f0eda1ce42bf86d3156e1f540c8809907fe1b140da856b060a1f740fd8212836b118c48a40578882002c32c88931072222441784ff048a040c3b780570327106c2bf4103827a08b4298846510b6017c3fa40578cb220e4005882f048a2224449853909fe1ebc270844103361dbc3b687390afe1b4c02b87cd1192064440383ff0d8a040c42d87dd11da168c1094103911213fc41c882f048a1dbc2bf8237020606d448940578eea1d1c37e8889112613fc3b7859f048a15fc39c85390f5e178c16e82e105be040c42d81a10326176c14a8056820704f444484ff0ede1ce4259878108c61ebc21a810302ca125c28e84eb03e218cc15e82ff100d0a0e0ba82830a5a29ba117c13d08c6056c147846d038a13da081c13d08c602cc2348415046e006427d80b506220712005c13d03360bd42b8825d0ade159c29c844109c219841408121099615cc23286210ede1ce4005864111d60cbc054817308d208dc08180770fc9002e09e87750e8e1bf43b789050e721db414081210ae6159c2b884ff0ade1b2c272816108360e8c193857f049a002c2b580d1060a0fdc04581fb007d002e09e876f120a0e8c20d85930e720a0409085730996) (ReplayFast.packedGroup 6 0x14e413d8577048215bc12e86cb04ea066c2a381391226164c2db83450af6119401885690b5e003c028c4ff0096133426780470e86248c5548189038605cc25488eb049a092c39b874d0405011e39c88cf008d012e27f899906b20d5c023871f0e861e3421d8aa906f215e2023c7390e9e15fc2888541049a092c25c403185de1152016c13d003615bc12e8571001609d4016856b0a8600c42bb8279048a0ed430c856709fe066c230812b0ad216bc1a3857d0ca2075a018c13d003615c4005827504ba00b42b585430ade066c01c807f08c215a42d7834706fe131438f87230e72241437e8747052e059c01883b50c3215ac2b8830503660c0a018c13d0ad615c436581b10c32159c05484ff05b20e12016c13d018615bc2b886cb00be001c09b8255076a159c27f819b02b6054412780af00fe15a408b85af0982125c26a80310e3e1d0c47a807d14ca063404c802d025a04c404387e7090100c648287270afe0f342cb824d0496023200dc00b006205c4018800b02ae04f40638031022a030c0258619065a006c12b86591126219c444885b0122020448280468097031c08a819b0836056c018800b04ea24dc09b80af09821e4c24b865911261ebc41c880710ce222427f845309aa03dc07f83c300960af415d84bd061a1c7c028807d0e6e0a62025c45309fe13ac02587850efe1cec39086eb064e16e4320807d003903fe09e815b101211f4049812d04a602640b987e31522144a07bc13d001609d407b8453015e125c0ad8937098211d409b84cb0b2600042d185a101be12f44e183d30e3e27fc1a581f30bda162207bc0af02b624dc1cb85470bee003410c83f481bf04f440480eb08fa004c049832b0976094a063c0310016031c0b840db827a08e411f80730a3a03fc0ae8486818f00c40cd800b04ea01fc0ab4055827a01fc0138239047e01cc28e8053043604cc187800d075a123c02a8025037901fe09e84cb02b60e5c03984f9077a1474404823f037501ce25583be8063002c0188145027a01cc0188619022a017c32c8893107220bc433888910b6091406d40738062002c039814480eb04f4404865b0d5e165411580de80e704f401881150336002c13a805f01de242419682d310120ef42098487098212bc17d81ad0c9a19644498839105e219c42d89e1059a226a018c13d0c32090408a819b001609d4269854700e601fc32c88930f5e20e443388890fea13fc210853908b612741bb885b122604e42db83451136163c03a845d0786064c38f874314d614842918189038605cc2548513049a092c39b80310e9a07442ad4075810e29141f48433009601d438882bd073101fe09e80730c32066c12084d3022a001c196841b0cb2224c44480f710b501ce09e8619033609042698115001609d40b586591126219c44487f509fe14e422d89e100fe216c0d080730c46031c38f82c680ff04f40058275033605ac12080270ada04e403f83bd0432081422e86af00260094273854a80ff04f40cd81150cb2090400582750a8e244c1a2889b0b6e04e430c84d31126219c44489e102d61fd422d853909fe20e43d7831b01360f0c1ef83d503261d0c03f84e90919064e482874f0c4615fc2ad8333049a092c0e783b30325064627f876f0eea1ce43a388eb0a92149204dc13d004e196c04d84ab002505ae09e824102b6242418d83bd10110456005811502d605c632c838082d704540cd800b0072055e32c814680ef04f401c804308d208dc03b81af02ae01341ee880908fa05c42c04157827a11a411b80770072010c0d78165126604fc00989f701d60cf423c4147900e09fc3fa41158336002c13a8115028a04ae09e846d02b603bc484812b02920bec404841301a628a20a2c65900b904ae09e831f1211045609e86190482066c00582750072134c2a3820b05de11541528659112622240d087f510b613fc288873f0d2a030420d80f7893a0dda060c13d05de016c09f8039004e029424b83bd09920022052c0270a16026e09e845d004a1242034c13d038a14da02dc13d060e0f42024c21502560512005c13d0016026c270806904ba11042b7819b00b618642b4856b08ae1b2c2b3854d0c421dbc3b689050da603042bb824500921f5405285af015215fc4b7842f086e045416540c1827a15a42b584570ace1534310876d0e3a24043ba86930ede2414140892f076a008c060846b084213141a88a65064e280404c80d90ae600f4108809c81b3056c06c808701a103062b4856b08ae159c2a686210ede24142b480f70152125c4b7409b826e04f4034805b09c211040cd800b0b5e045c2b4856f04ba026c2bb84bf00be09142b981a30b6610041db409b8ace16bc08b85690d96067c1c380e1076a13d42b9857b04fa049c3b7824d04961ce448282e712b6116404d8411093e0c3204dc497070e1574099835a80b701a42b7866303361104270825d001603042bb813702f615ac23082450bc615bc36585670a9a18843b787750eda1ce448286fd0da62adc3ea81890132051c02d83b50046015c2b9809b0152106c1d1857f14de0fbc385405b827a15ac2b3854d0abe0a3402d8a2b02e6081c2bd4147827a159c0bd856b08c6111c226846d069615cc01580a90a4e0ed414689aa818304f40bd856b00720a0401582d7076a154c139876f0eea1ce448286fd0182)))) (q (q (ReplayFast.packedGroup 6 0x544032805f02ad0226000806500b20ba408e405d81f603e402240038006003c32c844109c2066c44487af0fea017444d80890186127420d8079100e051c0be827d02ee05d43b789050a8a10ca044c05d0cb222240cd84e10882000c0078001018601e40218807028e09f43b7873901e204040a1407980020194007855f022a017c120858f074207042a780b90ba60f6a02ec001088201940cd84e10cb2000c00785cd01ea05441c58147008a005c06180590c4212740d4876f120a280c0d0855d1455005e08c801680b3003c000893d055e023c01284bb01050046000800f0022118c248835d017a0c94226837104c600340f080f68063019402c8aaf01f90046047802c80071384018808900060174007849d0836196440388890f5e1fd40a3889b04fa00440be876f02c605dc482845900f210ca044c44100ba000c05980311102003c021866f0cb2066c403888911261fd40a3889b04fa05f43b787750eda1ddc0bb81750e721d1c38e86b90a2203c4132832f066602244f0886711f2027450f844307e20322044c469042e06bc1a5828480631964007838e8007138400180310cb2003c204805d100e22243d788930fea051c433849d0522057c13e84ff06760ccc04580890ede1dd43b6801f0e721a4c3a3871d0a26276c4b288f505620eaa018c441000201940a8849500e6066a001c441086a017400780010062196440388890f5e224c3fa8147083613fc23286210ede1dd439c89050c4615fc3a385b9096610cc19c808b00f20084001837480bb1104007800100ca017c0b0840902ba220432c84e1012204744f088890f5e224c3fa8867113609040a682e9105e0174051810302521db43bb810510b61b4c38e86b9026a15b40668189138d0586000805f00ca003c0ae80b30cb213840cd811d1112224c3fa824105d2119402e86210ede064439c834b01e211a40ef415d80be0004032815109c2066c0abc0910482153c0ac864d0475054617581e501ed04f6284813c828b083c09e413f838a04f209dc4d102790476277813c822f047409e4115827604f2089c4cb027903fe1b4813c81ef294c09e40c5818a04f2075c1bb0279036645b813c81a303ac09e4041808204f2063c2a30279030e167813c800f001c09e40b988ba04f205bc17f027902ae119813c812706fc09e40918d5e04f2047c28102790236169813c810b024c09e408384a604f203ec2c902790196160813c80c70b4409e405f851a04f202dc28f0279011628e8044801f003c2204045827a03ec245826d06f611ca019c4630919003e09e861909c204f40008033001e016c022806280b704f4000800f0066066c1b48170806704f4000828f0582003c03e856f0ace017c011856b00ca0a240cd815b037600cc18b82ed096215a402d80da80fb04f4000800f051e0b0402f802303fa0194310876f120a066c0ad81bb00660c5c17684b1016e036a032c13d00020b04032832d02b6015c01980b10961017e09e800100be01161b4819a806304f41608044801f04f400082c1051e24240cd400180021382005c5d707761d92000c441001e000403e800a801f00c4000800f001609d40cd808100ba19640304081827a09042af800701de2424404841307b607bc1188149090d00c6000800b006201f61c0865900c70ed413c8576806304f4007800b04ea157c09b82410062066c0bd802b023a06740e585ff0c0204fc2e682310b1e08240cc40618aee09ec2b940318002002c13a812b03350006220813d0c32003c0058275033600b449780010ade219c0a384f313c20e1c089807f0442174c04887110e2e1c7446680f1006206944b489a704dd00c609e800b04ea044c2e984cb006202640558a1f06da0ee42608404806304f408985d302b624bc265826f025a024c047836d00fa14aa000c00f001624bc0008030806b04f4070814300c20bc41e880eb006a0cf41b18a78800304f4007800b04ea066c016892f09960e1c089815b00fe0cb401185d30cb2159c2b4856b098a018c38f89ff14ca0d2c04c852b12d214cc06c812d0e2e024c04788cd000201f632683b914421212031c13d070e02a42b5800b04ea00b42b4856700fe044c2e98063125e008c19684cb0e72241406c896f092e121c1b0830b12d209a405580eb0f4a0724000c001076e1f7202dc76f0eda241438e83cf01b100c632c801a805b04f426e85d306e213644b48083010a02e440880ea80370ed413f8572801f110409e800b04ea006c365857104ba15bc016857304fe09ec1da85770c32159c29c84ff001e15ac233819b015200c42b485af068e016c1bf84c50e3e1d842d282d90e72126c125838480b704f42d785690482151c26585730ad6119c2b886190ace13fc29c86cb004e00fc2bd82270892014440781d70e861674260824d04962414243849708b100fe1a2864d0bf900c609e86190ae215bc2b580a90482151c26584e50ace13fc2b9825d0d96178c177813f00b60f94018841b00fa15ec11381f70b3a166c01f89230f3e0d3c0c481c302e60c140ec8737093e094201fc41b09fe1d0c3a489050afe1bfc068824d0496022c01f407d868a17f42c9864d067e0dda018c13d05de016c30c85670ae609742f180c100d21c4438b857b11de233437e81610f05003e09e801b0ae2002c016857304fe0ed430c856709fe) (q (ReplayFast.packedGroup 6 0x1cac2dc84b309ae165a01bc0030002065415b84c50516096429e841b093a13fc155840909aa00e44cc8359008a00dc2c681830e8e281c04e404585ca0634020c97f0af100e6000800312220a2c15b8195098a096424e84d5083613fc2e385c9006e052c2c2818303b61cac39b80a10676165c2dc8342806f000c00084c5093a0934125809d02122994074871f0e4e165a009c41506d6004c127402180022444001828b04b214f420d849d09fe06541a482b3031600ec206824d04961cdc3bf85b90bb6033c01040138026053c1a24013811e00dc326820504320214009808307f611da01bc08f01be0f4c2c440338002006c2378005083609ac0cd828b04b213fc0ca803305f207a4171818f0afe0cdc36a827504ee160c155809902a6008c02b40338002000c488828b04b211bc29e841b093a139427f85e3011e01dc01c82c307c60a94155802f03b2280c1bb824d0e2e1684014c6fd0505006e00089110006001420d849d04d6066c145825909fe065402f824100360adc262876100520b0c26985470082244c20485b7068a13541a4818b081a093412587110efe0f0412f84eb019e0aec1ba401b8006000402f841b093a09640ca801b03d204ac01484c1005e244c09c816507c201d2017c00105860a940fc40298002000c488841b04b213fc0f485870e56127413582c50b2e16dc2e385c901ce03a448983ab05860ac429d85988037000c000824100be0964269854700720bbc22a800785860a941bb40058002000c488828b04b213fc0ca819b000e003c1a482b30076004417c801b08de14f44cf87430e8e1ce43a7859f0f2207fc2ed85410ab605d419981cd000a03dc38382dd044a15e200dc001001e00ec159834900ca0964145805f04820244263811d03820564131807300360adc56682c30ada04e41f983a1091a0ef405c401b8002000c145825909fe0c2416183e3005614ec2ed873711de1d343cf854103120e74055851d006500460078065011e07aa003c00103360a2c12c84ff032a09ac00882f903d20b8c003846f0a7a063c00d82b7083215fc2da83370e8600ec13a82770a4a04fc1558355015e0b0a00dc0010516063c12c853d05c6006c1a482b30076267c46d874304ea09dc39c82ab07ae054c161401b8002096429e82e309fe08bc15584890db21d1c4c185b700360b0c1f182a5020d006e20a80190a361472003c001032a09ac00882f905c607a4145825909fe06c40038349056600ec00d82b7029610643a8878f087a0ab42d885410e6e073c0e981d1099a0834363870302f2087c28b401b8002000c4888195000e00ec159834900be00440f482f903360a2c12c84ff0256118c00d82c307c600ac29d8243022e16442ed8353069e107c39b88ef0e9a1e7c4da854103120f0405587050a3a0e9406a83888037118c4898165077a01d2003c00100be00440f482f903360a2c12c84ff032a04fc00d82b70832001c15584090266028c1a2835f12260d5416140078002000c00386270585006e02f813f0256118c019806909220ebc04a401192220004001826b03360a2c12c84ff032a178c047807f00220d24159803b003611bc29e8029056e102420c804b099e133402387430f1a06343cf82f7041a00bc381824d029616443a8822506e500a600080031222096429e82ab09ca13fc10b846305860f8c152824307ae14a41a787370e7e23bc3a686ff140e0dcc4ce809702d9006e4888001011e01fc13582590482006c15b840908322b3402882c30a6a04e4014809b07aa00dc1388a6d091500de04782410a8e01fc03980a5001900a609c8913011e09042a3807f0226009c1de8205043202e41a08091148a00a4276839080370004047807f0556096427f821705860f8c29d89a501810046047807f0226009c09f864d03ba04cc01f824100a9000e0338001800600dc0008137075100062208137006e00040088065000613d42b3854d003615aa01bc137006e000c32c84f2806f138409b8441000600dc32c82da806f00040088065003704bc0cd4011826e004432c81810005004600185670a7215c2001c13700061102007c04500fa0172001c4e10006027c2bd80710ade003c2b984650ace066c008841b00f20ed400d827d024e1dbc3ba876d0e72241437e871d12b60b9c01b80890aed00de001841b09ca178c007857308ca159c36582470492071c22c8569093e05ec010836714e215aa008c4e50bc6000c1db857b001e15cc23285670d960004080805900f215dc03083b50c421dbc3ba87770e7224142cf86fd0d72256c17380370ac200442b580a9040e125c01e838302ea10ac1ff8708806f2414007857308ca1b2c2b485af006e11640378111011629ca04fc09f09c10166000806514ee0162005c151028a09b408f851d0016098a04fc0710002054403280030ade003c2b984650ace17340cd805d0166022400b83b5003615dc0d4827d0eda1c740e38569018e14ca038c4e10112000c2b884e100e215ec2b782270336159c007806104261dbc3ba87390e8e2aa42d3818900be09040e18173040e23ac2c9813880e30004001856709fe01942b7800f0ae61b2c0cd805d083602242bb806104261dbc3ba876d0afe167c3a386d30e3a091c0e38569052602cc1da818d031e260c48f86530696098404c809f089601c4234856a8167) (ReplayFast.packedGroup 6 0x2420d8005089e030c228805b02b60b0c51b855d049e01342608195002213c432580d7045205242db831700ca0b12008c001000a030c02d819b001a0adc22882c3082a113c0ad8a3701a6093c2ae8081001600242e68019030e03cc068400d8006000412c800d00121274002819b02f60f8c5018717119a001c16187150f0a13ac15c800f08de1544288850308e214640bb83d706921c6c35d86fd0e221bac369843505fa002c17c841b0a3e065400882ab04ee00f4293810f06960fac299806b03121bcc55b86e5057d0046002817b001e008c02d85f702b6015c0108239062e02c417d400f800a157c02f8241121202440158155022e08c42ff400d8002000c003800b0012127420d8005089e030c02d819b02f6056c1f1800d010e10c438a878509d60ae42fb8317121208e40118141096100360ad800502f6016c07180dd004612c407782eb0255001e00180010012127420d80050b26137c2e68195033608a416183e3000e0adc22884c514061c44375847f073a1622003c00300022444321800509be17342c9819b04520f8c198800b032a09642d085a305f2002424e841b006209ac0f480070186280c0ed87110a06141436f8439096d001e00180010016137c002819b066217342c9803103d209ac1148023032a0be40048057000e02c40c48323030a02b2005c4410002065400180011222002c004849d001e0b0c006878509d61cac1f1808f04aa106c12c800508f600b415b892f098a11442378301090211fc5018551069a043438887170e3a233437e8a6513d614640988493003e1ad41e2899d014d003e04780050aba0e1c1fe819b006a067c021400d80021c5400683490e76002c12c800507ae24bc237400d80060004004849d08360964002823501c2008c16183e30932280c2188395089e030c0438a268017000c000808f000a002424e841b0b26137c2e6823501c2065416183e308f600b408982b70bf22884262845112de0c04388834b0e3a1bac4b4853314ca11fc04c839d123a1212004c4410002000c488819504b200142f1800d05f2066c2728009056e002c15580c30146004416183e30056004c23785510036003c0db834909e2079c1eb81e3094a1cdc39f871d0dfe28bc25a8a6e80370004488800305f209dc01e83210aa210642f1826b03d20b8c44685b30daa1b6421b8739120a1bf4384833514dd004e002855f00be090408b80b70bfe147409982308023000400582ab00120adc20c819b001a0be40ca8005080213c4008846f008609dc0a1810104d607a417185b28023066c00284010016002409789130272018c118864b0265002e001800100120adc0cd800d04b2001402d808108de002c16180230aa2036c0758065011a12b40f48413077a121c25780b5007e13c40f1400b80b6105412780af01a601ca004c0010336139400682f905fa0964002817b08c60b0c1f180110556030c009846f04ee154401e800906920acc1eb87370e7e1b4c34a86b90dfe149c4ce834b080e0f9c11e844d029a026427c80cb092e022c215860b009100260008003122200140bd82c3002611bc2a882f900220aac13b80c308c60654005826b003600741a585270df21bdc39c89050dc226ec36983350012168c32187d5011601ec25b401d800a1734231844d0a6602f40b784910762162a00dc00100060aac17c8195092e191424880e5017a12dc22686e306961bec2934013800a05ec008802b08c6157c02f8241022e02dc30085ff0a3a08c40aa85e68023118c02d815b08da0aa427b84130a3a12b411f85f6801b0004002808f03360044013802d022601fc15b892f017e015423780430a8e00fc01a81e7092e046a003c003093a106c0ad846d027a001c26084f70552104c23e400780062444171805b02b6015c04c80b10b0612c436a86d7047215fc18e82b902d1001609b8441000209640ca828b000a066c009801b08de14f400382b7098a00741a4803b004a0aac00682f9133e265c1944025800211bc032805b02b603fc18b82f905ba01044cf401d8002000c15b84c5093a09643b082c3083611bc29e84ff001a0be400c82ab08120ca405181830e3e091c1248739120a1c9c31185b909660074216401982a21054032805b06d6093c2a7804d08060fec00b8655009e0312006c065011e0ba407f82af127a0c5418b84bb004a04ea003c0030002001420d849d051609640cd8013003611bc29e8195001a0b0c00c834905660f5c003873700b60484477899f05f1006600080031222095c1f182c308361274145825908de14f427284ff0bc6006417c802105560a94003802f03b2280c2d0824900521c5a010c0650526054402d82a9081e153a00cc08f012602ec3268286801b0004001891108360a2c12c846f0a7a019414e84ff082a08dc26d8469008600641a482b30076008417c899f0b6a1d0c12387390e9e16e42ed855b065e0ccc1c9812506ca1b3c0ea800c8043023c03b401988d208dc20a806502a20a4c00c800d09f601341b2815900a60f740d7401b800600040328195051602cc263811d056600ec15582dd05d2098c17c849d0836001c18482b7098a0e7c2bc40078002001a009c001000624440cd80050516096427f819504d6127420d801b08de14f401982b7098a1d841618021006e004c0f4843d058a052c39b85c70b92))) (q (ReplayFast.packedGroup 3 0x3c2fb812d08de08fc04380850aa2128c02983c3003d001600089110006002400682b7098a00440cd800b05f2127420d8259000a004c1a484f1002a0aac036832901462564032871f030604bc48287270b3e010c21984170902050c08586bd01d900560018001002613c40cd8415000a1574004800d056e1314008800b093a016c0578475009a034c100864b03d20054032854e8027000c00080050aba002400682b7098a00440cd800b05f2127420d85cd1226230c237823900260aac19481ed0e3e09ac3938017090206a4072852f04c60362009c0050b9a15740c3805b049e048c06840118002066c00682b70016) (q (ReplayFast.packedGroup 1 0x2c00682b7000e0be4004849d08360964262800505860f8c50183010e221c541a6871d0dd61e141e489d5088a120427582ab01320ae4086805b02b6) (ReplayFast.packedGroup 0 0x9c204dc2208001032a000c00080110336))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2460513 : (runProg 6 (evenMask 217) (s2460513,get4 s2460513 0) p2460513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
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
  intro h26 h42 h58 h59 h64 h122 h127
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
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
  have good : Claims4 f s2460513 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4043,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1091 70),(R u71 Z2003 71),(R Z2911 u128 128)⟩,⟨⟨(R u65 Z399 65),Z4148,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1402,Z2299,Z3318⟩,⟨Z622,Z1615,(R u57 Z2493 57),Z3661⟩,⟨Z894,Z1823,Z2726,Z3874⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4061 u26 26),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u71 Z1148 71),(R u57 Z2076 57),(R (R Z3076 u58 58) u59 59)⟩,⟨⟨Z481,(R Z4164 u127 127),Z481,Z481⟩,Z1440,Z2339,Z3376⟩,⟨(R u70 Z673 70),(R u1 Z1647 1),(R Z2615 u59 59),Z3719⟩,⟨Z935,Z1866,Z2770,Z3928⟩⟩,⟨⟨⟨Z187,Z4095,Z187,Z187⟩,Z1207,Z2203,(R u64 Z3172 64)⟩,⟨Z526,Z1508,Z2382,Z3469⟩,⟨(R u71 Z726 71),(R Z1741 u106 106),Z2653,Z3784⟩,⟨Z990,(R Z1901 u69 69),Z2819,Z3968⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4128,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1347 u59 59),(R u42 Z2237 42),(R u64 Z3269 64)⟩,⟨Z578,Z1546,(R Z2433 u127 127),Z3591⟩,⟨(R u1 Z795 1),Z1774,Z2681,Z3835⟩,⟨Z1041,(R u70 Z1951 70),(R Z2858 u127 127),(R Z4014 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4048 u26 26),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u70 Z1102 70),Z2035,(R u57 Z2927 57)⟩,⟨⟨(R u42 Z425 42),(R Z4152 u127 127),(R u42 Z425 42),(R u42 Z425 42)⟩,Z1407,Z2311,Z3323⟩,⟨Z633,Z1621,(R u57 Z2502 57),Z3689⟩,⟨Z898,Z1837,(R (R Z2747 u113 113) u125 125),Z3880⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4073,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1155 71),(R u42 Z2135 42),(R (R Z3103 u123 123) u128 128)⟩,⟨Z501,Z1457,Z2353,Z3385⟩,⟨Z686,(R u65 Z1673 65),Z2639,Z3735⟩,⟨Z945,(R Z1876 u5 5),Z2782,Z3934⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4099,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u57 Z1232 57),(R (R Z2220 u105 105) u123 123),(R u122 Z3201 122)⟩,⟨Z550,Z1512,Z2396,Z3491⟩,⟨(R u71 Z732 71),(R Z1745 u106 106),Z2658,Z3791⟩,⟨Z1002,(R u6 Z1915 6),Z2824,Z3974⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4133,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1365,Z2254,(R u64 Z3273 64)⟩,⟨Z596,Z1561,Z2468,Z3613⟩,⟨(R u1 Z811 1),Z1780,Z2690,Z3841⟩,⟨(R Z1051 u69 69),(R u7 Z1968 7),Z2889,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4053 u26 26),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u7 Z1120 7),Z2048,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z453,Z4156,Z453,Z453⟩,Z1414,(R (R Z2325 u105 105) u125 125),Z3333⟩,⟨(R u6 Z648 6),Z1630,(R Z2562 u58 58),Z3707⟩,⟨Z913,Z1846,(R (R Z2752 u113 113) u125 125),Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4085,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1191,(R (R u42 Z2142 42) u58 58),(R u57 Z3112 57)⟩,⟨Z507,(R (R Z1477 u89 89) u125 125),Z2363,Z3412⟩,⟨(R u7 Z697 7),Z1696,(R (R Z2644 u113 113) u123 123),Z3756⟩,⟨Z951,Z1883,Z2793,(R Z3938 u127 127)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4105,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1312,(R u42 Z2225 42),(R u64 Z3219 64)⟩,⟨Z554,Z1518,Z2406,Z3555⟩,⟨Z771,Z1751,Z2663,Z3805⟩,⟨Z1019,(R u70 Z1938 70),Z2836,(R Z3978 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4139 u127 127),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1373 u123 123),Z2258,(R u64 Z3277 64)⟩,⟨Z607,Z1566,Z2479,Z3642⟩,⟨(R (R Z840 u89 89) u113 113),Z1789,Z2694,Z3860⟩,⟨Z1057,(R u7 Z1978 7),Z2897,Z4029⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4057 u26 26),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u71 Z1139 71),(R u57 (R u42 Z2067 42) 57),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z474,Z4160,Z474,Z474⟩,Z1421,(R u42 Z2330 42),Z3351⟩,⟨(R u70 Z661 70),(R Z1637 u128 128),(R Z2567 u58 58),Z3713⟩,⟨Z928,Z1850,Z2758,Z3916⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4089 u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1198,(R Z2191 u59 59),(R u57 Z3122 57)⟩,⟨Z516,Z1481,(R Z2376 u106 106),Z3437⟩,⟨(R u71 Z717 71),(R u42 Z1707 42),Z2649,Z3776⟩,⟨Z965,Z1890,Z2807,Z3956⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4111,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1336,Z2232,(R u64 Z3265 64)⟩,⟨Z574,Z1528,Z2413,Z3577⟩,⟨Z781,Z1763,Z2676,Z3824⟩,⟨Z1034,(R u70 Z1946 70),Z2845,Z4010⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4144,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1384,Z2269,(R u64 Z3282 64)⟩,⟨Z613,(R Z1585 u127 127),(R Z2485 u128 128),Z3653⟩,⟨(R Z866 u26 26),Z1799,Z2700,Z3864⟩,⟨(R u6 Z1074 6),(R u71 Z1997 71),(R Z2906 u128 128),Z4033⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4045,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1093 70),(R u71 Z2004 71),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z405 65),Z4149,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1403,Z2302,Z3319⟩,⟨Z625,Z1616,(R u57 Z2496 57),Z3663⟩,⟨Z895,Z1825,Z2729,Z3875⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z4062 u26 26) u127 127),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1150 71),(R u57 Z2078 57),(R u122 Z3092 122)⟩,⟨⟨Z484,Z4165,Z484,Z484⟩,Z1450,(R u42 Z2341 42),Z3380⟩,⟨(R u70 Z674 70),(R u1 Z1659 1),(R Z2616 u59 59),Z3721⟩,⟨Z937,Z1869,Z2771,Z3930⟩⟩,⟨⟨⟨Z188,Z4096,Z188,Z188⟩,Z1210,Z2214,(R u64 Z3173 64)⟩,⟨Z527,Z1509,Z2393,Z3472⟩,⟨(R u71 Z727 71),Z1742,Z2655,Z3786⟩,⟨Z998,Z1905,Z2820,Z3970⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4129,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1348 u59 59),(R u42 Z2238 42),(R u64 Z3270 64)⟩,⟨Z579,Z1547,(R Z2434 u127 127),Z3593⟩,⟨(R u1 Z800 1),Z1775,Z2683,Z3837⟩,⟨Z1043,Z1952,Z2859,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4049 u26 26),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u70 Z1103 70),Z2038,(R u57 Z2928 57)⟩,⟨⟨(R u42 Z434 42),Z4153,(R u42 Z434 42),(R u42 Z434 42)⟩,Z1408,Z2317,Z3327⟩,⟨(R u6 Z638 6),Z1624,(R u57 Z2503 57),Z3690⟩,⟨Z902,Z1839,(R (R Z2748 u113 113) u125 125),Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4074,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1156 71),(R (R u42 Z2138 42) u58 58),(R u57 Z3106 57)⟩,⟨Z503,Z1462,Z2357,Z3386⟩,⟨(R u7 Z691 7),(R u65 Z1679 65),(R (R Z2641 u113 113) u123 123),Z3737⟩,⟨Z947,Z1879,Z2783,Z3935⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4100,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u57 Z1234 57),(R Z2221 u123 123),(R u122 Z3202 122)⟩,⟨Z551,Z1513,Z2398,Z3512⟩,⟨Z735,Z1746,Z2659,Z3792⟩,⟨Z1003,(R u6 Z1918 6),Z2830,Z3975⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4135,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R Z1370 u89 89) u123 123),Z2255,(R u64 Z3274 64)⟩,⟨Z599,Z1562,Z2470,Z3620⟩,⟨(R u65 Z821 65),Z1783,Z2691,Z3854⟩,⟨(R Z1053 u69 69),(R u7 Z1971 7),Z2891,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4054 u26 26),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1122 7),Z2051,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z459,(R Z4157 u127 127),Z459,Z459⟩,Z1418,(R (R Z2327 u105 105) u125 125),Z3335⟩,⟨(R u6 Z650 6),Z1634,(R Z2563 u58 58),Z3708⟩,⟨Z916,Z1847,Z2753,(R Z3907 u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4086,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1193,(R (R u42 Z2143 42) u58 58),(R u57 Z3116 57)⟩,⟨Z510,(R Z1478 u125 125),Z2365,Z3417⟩,⟨(R u7 Z704 7),(R u42 Z1701 42),(R (R Z2646 u113 113) u123 123),Z3757⟩,⟨Z953,Z1884,Z2794,(R Z3947 u26 26)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4106,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1316 u89 89),(R u42 Z2226 42),(R u64 Z3220 64)⟩,⟨Z557,Z1519,Z2409,Z3572⟩,⟨Z772,Z1752,Z2667,Z3806⟩,⟨Z1022,(R u70 Z1940 70),Z2838,(R Z3983 u26 26)⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4140,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R Z1374 u89 89) u123 123),Z2266,(R u64 Z3278 64)⟩,⟨Z609,Z1571,(R Z2482 u128 128),Z3644⟩,⟨Z845,Z1794,Z2695,Z3861⟩,⟨(R u6 Z1063 6),(R u71 Z1988 71),Z2898,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z4058 u26 26),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u71 Z1142 71),(R u57 (R u42 Z2070 42) 57),(R u122 (R Z2998 u106 106) 122)⟩,⟨⟨Z477,(R Z4161 u127 127),Z477,Z477⟩,Z1427,(R u42 Z2334 42),Z3372⟩,⟨(R u70 Z664 70),(R Z1638 u128 128),(R u122 Z2581 122),Z3715⟩,⟨Z929,Z1851,Z2759,Z3920⟩⟩,⟨⟨⟨Z141,Z4090,Z141,Z141⟩,Z1200,(R Z2193 u59 59),(R u57 Z3123 57)⟩,⟨Z519,Z1490,(R Z2378 u106 106),Z3439⟩,⟨(R u71 Z720 71),(R u42 Z1710 42),Z2650,Z3778⟩,⟨Z973,Z1892,Z2811,Z3960⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z4112 u127 127),(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1344 u59 59),Z2233,(R u64 Z3266 64)⟩,⟨Z575,Z1532,Z2415,Z3578⟩,⟨Z784,Z1768,Z2678,Z3825⟩,⟨Z1035,(R u70 Z1947 70),(R Z2853 u127 127),Z4011⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4145,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1385,(R Z2273 u106 106),(R u64 Z3283 64)⟩,⟨Z616,(R Z1586 u127 127),(R Z2486 u128 128),Z3654⟩,⟨Z872,Z1804,Z2703,Z3866⟩,⟨(R u6 Z1076 6),(R u71 Z1999 71),(R Z2907 u128 128),Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4046,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1099 70),Z2005,(R u57 Z2925 57)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4150,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1404,Z2304,Z3320⟩,⟨(R Z627 u69 69),Z1618,(R u57 Z2497 57),Z3665⟩,⟨Z896,Z1828,Z2736,Z3876⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4070,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1152 71),(R u57 Z2080 57),(R u122 Z3093 122)⟩,⟨⟨Z490,(R Z4166 u127 127),Z490,Z490⟩,Z1451,(R u42 Z2346 42),Z3382⟩,⟨(R u70 Z677 70),Z1661,(R Z2618 u59 59),Z3722⟩,⟨Z939,(R Z1874 u5 5),Z2777,Z3932⟩⟩,⟨⟨⟨Z189,Z4097,Z189,Z189⟩,(R u57 Z1229 57),(R (R Z2217 u105 105) u123 123),(R u64 Z3174 64)⟩,⟨Z529,Z1510,Z2394,Z3488⟩,⟨(R u71 Z729 71),(R Z1743 u106 106),Z2656,Z3787⟩,⟨Z999,(R u6 Z1909 6),Z2821,Z3972⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4130,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1354,(R u42 Z2239 42),(R u64 Z3271 64)⟩,⟨Z580,Z1549,Z2435,Z3599⟩,⟨(R u1 Z804 1),Z1777,Z2684,Z3839⟩,⟨Z1045,Z1958,Z2886,(R Z4016 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4050 u26 26),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1105,Z2043,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z442 u26 26),Z4154,(R Z442 u26 26),(R Z442 u26 26)⟩,Z1412,(R (R Z2323 u105 105) u125 125),Z3328⟩,⟨(R u6 Z641 6),Z1625,(R u57 Z2506 57),Z3691⟩,⟨Z905,Z1841,(R Z2750 u125 125),Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4075,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1158,(R (R u42 Z2140 42) u58 58),(R u57 Z3110 57)⟩,⟨Z504,Z1468,Z2358,Z3388⟩,⟨(R u7 Z694 7),(R (R Z1687 u105 105) u113 113),(R (R Z2642 u113 113) u123 123),Z3739⟩,⟨Z949,Z1880,Z2791,Z3936⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4101 u127 127),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u57 Z1235 57),(R (R Z2222 u105 105) u123 123),(R u122 Z3203 122)⟩,⟨Z552,Z1516,Z2399,Z3519⟩,⟨Z739,Z1748,Z2661,Z3801⟩,⟨Z1004,(R u6 Z1920 6),Z2833,Z3976⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4137,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R Z1371 u89 89) u123 123),Z2256,(R u64 Z3275 64)⟩,⟨(R Z601 u5 5),Z1563,Z2474,Z3627⟩,⟨(R u65 Z824 65),Z1784,Z2692,Z3858⟩,⟨(R Z1054 u69 69),(R u7 Z1973 7),Z2892,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4055 u26 26),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1127 7),Z2054,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R Z469 u106 106),Z4158,(R Z469 u106 106),(R Z469 u106 106)⟩,Z1419,(R (R Z2328 u105 105) u125 125),Z3337⟩,⟨(R u6 Z651 6),(R Z1635 u128 128),(R Z2565 u58 58),Z3710⟩,⟨Z925,Z1848,Z2754,(R Z3908 u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4087,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1194,Z2170,(R u57 Z3117 57)⟩,⟨Z512,(R (R Z1479 u89 89) u125 125),Z2369,Z3424⟩,⟨(R u7 Z706 7),(R u42 Z1704 42),Z2647,Z3763⟩,⟨Z954,Z1886,Z2804,(R Z3948 u26 26)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4107,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1322,(R u42 Z2227 42),(R u64 Z3221 64)⟩,⟨Z559,Z1522,Z2410,Z3574⟩,⟨Z775,Z1754,Z2674,Z3817⟩,⟨(R Z1025 u5 5),(R u70 Z1941 70),Z2839,(R Z3984 u26 26)⟩⟩,⟨⟨⟨Z368,Z4141,Z368,Z368⟩,Z1375,Z2267,(R u64 Z3279 64)⟩,⟨Z610,Z1572,Z2483,Z3645⟩,⟨Z849,Z1795,Z2696,Z3862⟩,⟨(R u6 Z1067 6),(R u71 Z1993 71),Z2901,(R Z4031 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4059 u26 26),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u71 Z1144 71),(R u57 (R u42 Z2072 42) 57),Z3052⟩,⟨⟨Z478,Z4162,Z478,Z478⟩,Z1428,(R u42 Z2335 42),Z3373⟩,⟨(R u70 Z667 70),(R Z1639 u128 128),Z2583,Z3716⟩,⟨Z931,Z1852,Z2760,Z3924⟩⟩,⟨⟨⟨Z161,Z4092,Z161,Z161⟩,Z1202,(R Z2194 u59 59),(R u57 Z3124 57)⟩,⟨Z521,Z1491,(R Z2380 u106 106),Z3445⟩,⟨(R u71 Z721 71),Z1720,Z2651,Z3780⟩,⟨Z976,Z1895,Z2817,Z3964⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4123,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1345 u59 59),(R u42 Z2234 42),(R u64 Z3267 64)⟩,⟨Z576,Z1534,Z2419,Z3579⟩,⟨Z787,Z1772,Z2679,Z3830⟩,⟨Z1037,(R u70 Z1949 70),(R Z2854 u127 127),Z4012⟩⟩,⟨⟨⟨(R u1 Z382 1),(R Z4146 u127 127),(R u1 Z382 1),(R u1 Z382 1)⟩,Z1393,Z2276,(R u64 Z3284 64)⟩,⟨Z618,Z1587,(R Z2487 u128 128),Z3656⟩,⟨Z873,Z1806,Z2721,Z3868⟩,⟨(R u70 Z1086 70),(R u71 Z2000 71),(R Z2909 u128 128),Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4047 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u70 Z1100 70),Z2011,(R u57 Z2926 57)⟩,⟨⟨Z421,Z4151,Z421,Z421⟩,Z1406,Z2306,Z3321⟩,⟨(R Z628 u69 69),Z1619,(R u57 Z2499 57),Z3670⟩,⟨Z897,Z1833,Z2742,Z3877⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4072,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1153 71),(R u42 Z2122 42),(R u122 Z3094 122)⟩,⟨⟨Z495,(R Z4167 u127 127),Z495,Z495⟩,Z1453,(R u42 Z2348 42),Z3384⟩,⟨(R u70 Z679 70),(R u65 Z1670 65),Z2627,Z3733⟩,⟨Z942,(R Z1875 u5 5),Z2781,Z3933⟩⟩,⟨⟨⟨Z190,Z4098,Z190,Z190⟩,(R u57 Z1231 57),(R (R Z2219 u105 105) u123 123),(R Z3183 u58 58)⟩,⟨Z530,Z1511,Z2395,Z3489⟩,⟨(R u71 Z730 71),(R Z1744 u106 106),Z2657,Z3789⟩,⟨Z1001,(R u6 Z1912 6),Z2823,Z3973⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4131 u127 127),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1356,Z2243,(R u64 Z3272 64)⟩,⟨Z590,Z1550,Z2465,Z3602⟩,⟨(R u1 Z806 1),Z1778,Z2685,Z3840⟩,⟨Z1048,(R u7 Z1965 7),Z2888,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4051 u26 26),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1110,Z2045,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z450,Z4155,Z450,Z450⟩,Z1413,(R Z2324 u105 105),Z3331⟩,⟨(R u6 Z647 6),Z1627,Z2541,Z3696⟩,⟨Z907,Z1842,(R (R Z2751 u113 113) u125 125),Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4076 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1163,(R (R u42 Z2141 42) u58 58),(R u57 Z3111 57)⟩,⟨Z506,(R (R Z1476 u89 89) u125 125),Z2359,Z3390⟩,⟨(R u7 Z695 7),Z1693,(R Z2643 u113 113),Z3749⟩,⟨Z950,Z1881,Z2792,(R Z3937 u127 127)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4103,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1237 u26 26),Z2223,(R (R Z3208 u125 125) u128 128)⟩,⟨Z553,Z1517,Z2401,Z3521⟩,⟨Z763,Z1749,Z2662,Z3803⟩,⟨Z1013,(R u70 Z1935 70),Z2835,(R Z3977 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4138,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R Z1372 u89 89) u123 123),Z2257,(R u64 Z3276 64)⟩,⟨(R Z602 u5 5),Z1565,Z2476,Z3629⟩,⟨(R u65 Z830 65),Z1786,Z2693,Z3859⟩,⟨(R Z1056 u69 69),(R u7 Z1977 7),Z2895,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4056 u26 26),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1129 7),Z2061,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R Z472 u106 106),Z4159,(R Z472 u106 106),(R Z472 u106 106)⟩,Z1420,Z2329,Z3341⟩,⟨(R u6 Z653 6),(R Z1636 u128 128),(R Z2566 u58 58),Z3712⟩,⟨Z926,Z1849,Z2755,Z3914⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4088,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1196,Z2179,(R u57 Z3118 57)⟩,⟨Z513,(R (R Z1480 u89 89) u125 125),Z2371,Z3427⟩,⟨(R u71 Z714 71),Z1705,Z2648,Z3775⟩,⟨Z959,Z1889,Z2806,Z3954⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4110,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1330,Z2231,(R Z3237 u59 59)⟩,⟨Z565,Z1523,Z2412,Z3575⟩,⟨Z777,Z1760,Z2675,Z3823⟩,⟨Z1032,(R u70 Z1944 70),Z2844,Z4009⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4143,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1383,Z2268,(R u64 Z3281 64)⟩,⟨Z612,(R Z1584 u127 127),(R Z2484 u128 128),Z3652⟩,⟨Z858,Z1798,Z2697,Z3863⟩,⟨(R u6 Z1071 6),(R u71 Z1994 71),Z2904,(R Z4032 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4060 u26 26),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u71 Z1146 71),(R u57 (R u42 Z2074 42) 57),(R u64 Z3071 64)⟩,⟨⟨Z480,Z4163,Z480,Z480⟩,Z1439,(R u42 Z2336 42),Z3375⟩,⟨(R u70 Z668 70),Z1640,Z2594,Z3718⟩,⟨Z933,Z1860,Z2764,Z3926⟩⟩,⟨⟨⟨Z164,Z4094,Z164,Z164⟩,Z1204,(R Z2195 u59 59),Z3158⟩,⟨Z522,(R Z1502 u26 26),(R Z2381 u106 106),Z3446⟩,⟨(R u71 Z723 71),Z1725,Z2652,Z3782⟩,⟨Z978,(R Z1900 u69 69),Z2818,Z3966⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4124,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1346 u59 59),(R u42 Z2235 42),(R u64 Z3268 64)⟩,⟨Z577,Z1545,Z2421,Z3589⟩,⟨Z789,Z1773,Z2680,Z3833⟩,⟨Z1039,(R u70 Z1950 70),(R Z2857 u127 127),(R Z4013 u127 127)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4147,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1395,Z2297,Z3317⟩,⟨Z619,Z1614,(R u57 Z2490 57),Z3658⟩,⟨Z882,Z1820,Z2722,Z3873⟩,⟨(R u70 Z1089 70),(R u71 Z2002 71),(R Z2910 u128 128),Z4042⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2460513 ok2460513)
