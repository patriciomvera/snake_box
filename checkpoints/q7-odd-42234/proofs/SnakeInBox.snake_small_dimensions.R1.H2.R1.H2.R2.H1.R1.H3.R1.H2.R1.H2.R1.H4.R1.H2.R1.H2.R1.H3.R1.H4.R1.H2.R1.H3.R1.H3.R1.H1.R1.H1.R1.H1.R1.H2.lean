import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2449881 : Store4 := (node (node (node (node (node (node (lf 1335443) (lf 9482761497348356702400) (lf 1335443) (lf 1335443)) (node (lf 1053944579064430763) (lf 1785946) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 17248559295) (lf 195720318328868)) (node (node (lf 1253401) (lf 3473717) (lf 1253401) (lf 1253401)) (lf 1080969475564863656) (lf 1071978771065200842) (lf 62129722662957)) (node (node (lf 4228128799) (lf 3309933) (lf 4228128799) (lf 4228128799)) (lf 66524279136281) (lf 1558312547588472923) (lf 132507192074449)) (node (node (lf 99517413499043) (lf 125355600674856) (lf 99517413499043) (lf 99517413499043)) (lf 16980074653) (lf 53332690034719) (lf 8255135803))) (node (node (node (lf 1433759) (lf 3293453) (lf 1433759) (lf 1433759)) (node (lf 1417381) (lf 136354743648356) (lf 1417381) (lf 1417381)) (lf 15369609413) (lf 66528037642341)) (node (node (lf 119307280507017) (lf 3375425) (lf 119307280507017) (lf 119307280507017)) (lf 31339638579221) (lf 14698569875) (lf 139104396091621)) (node (node (lf 14966579351) (lf 3506547) (lf 14966579351) (lf 14966579351)) (lf 106115288719513) (lf 999920078253801626) (lf 974899)) (node (node (lf 100616656707747) (lf 131953475846196) (lf 100616656707747) (lf 100616656707747)) (lf 35738356244527) (lf 1008928926708908190) (lf 69827243663423))) (node (node (node (lf 46731190542357) (lf 3424537) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040468655) (lf 139654620758136) (lf 16040468655) (lf 16040468655)) (lf 127557309071496) (lf 1117024664621449384)) (node (node (lf 1270064574955225115) (lf 3408215) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 31339772796951) (lf 990910679573217428) (lf 69826572574767)) (node (node (lf 106113677910169) (lf 3473789) (lf 106113677910169) (lf 106113677910169)) (lf 9150449853405433594024) (lf 68725987057741) (lf 974903)) (node (node (lf 97318121824421) (lf 105565599039546) (lf 97318121824421) (lf 97318121824421)) (lf 106115691405487) (lf 12986944727638820388896) (lf 140204310388927))) (node (node (node (lf 954862087250813074) (lf 3408169) (lf 954862087250813074) (lf 954862087250813074)) (lf 11215908654132681343016) (lf 13758980293) (lf 1071986469458690218)) (node (node (lf 2214830101) (lf 3440993) (lf 2214830101) (lf 2214830101)) (lf 7010591510958326464662) (lf 66526426865689) (lf 1974385)) (node (node (lf 11476983971) (lf 119856968712216) (lf 11476983971) (lf 11476983971)) (lf 12819325107) (lf 123709890928845) (lf 141303956054201)) (node (node (lf 8560118009301034107016) (lf 128655746220096) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9371810785588751548590) (lf 9445746397716005191888) (lf 141304358904001)))) (node (node (node (node (lf 17717067785) (lf 3449251) (lf 17717067785) (lf 17717067785)) (node (lf 3020251173) (lf 138553095848026) (lf 3020251173) (lf 3020251173)) (lf 106115691323553) (lf 130307497681061)) (node (node (lf 84628054252200188107210772) (lf 3408183) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 3959873587) (lf 184725470322764) (lf 68726792429613)) (node (node (lf 6375596059) (lf 3309935) (lf 6375596059) (lf 6375596059)) (lf 31339638497305) (lf 122610379350227) (lf 132507057856721)) (node (node (lf 125905692598437) (lf 136350717116456) (lf 125905692598437) (lf 125905692598437)) (lf 16980123821) (lf 8523604059) (lf 208915598884972))) (node (node (node (lf 10134659219) (lf 3244303) (lf 10134659219) (lf 10134659219)) (node (lf 3288719403) (lf 1966192) (lf 3288719403) (lf 3288719403)) (lf 14564335813) (lf 1621361844068098148)) (node (node (lf 101715094446217) (lf 3522881) (lf 101715094446217) (lf 101715094446217)) (lf 1387139475112869908) (lf 186923151458389) (lf 139104396091565)) (node (node (lf 35736342749209) (lf 3408249) (lf 35736342749209) (lf 35736342749209)) (lf 136901614297241) (lf 53332555817045) (lf 2023635)) (node (node (lf 100066833784994) (lf 102266795671606) (lf 100066833784994) (lf 100066833784994)) (lf 35738356211743) (lf 1843297) (lf 14093884496544902529086))) (node (node (node (lf 1243039678521868309) (lf 3195163) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 12819226791) (lf 120410416455883) (lf 1630370142700273771)) (node (node (lf 120407060603027) (lf 3227993) (lf 120407060603027) (lf 120407060603027)) (lf 93696104730989123407855654) (lf 6376071191) (lf 140203907735787)) (node (node (lf 123705863938201) (lf 3383707) (lf 123705863938201) (lf 123705863938201)) (lf 9150449853405299277976) (lf 105180088500219139439820828) (lf 139654621749430)) (node (node (lf 101716168335497) (lf 125356808634426) (lf 101716168335497) (lf 101716168335497)) (lf 106115691372703) (lf 141302345490649) (lf 1153061708850118846))) (node (node (node (lf 2080579607) (lf 3162411) (lf 2080579607) (lf 2080579607)) (lf 97318524526761) (lf 14832771277) (lf 1941613)) (node (node (lf 10537361557) (lf 3375461) (lf 10537361557) (lf 10537361557)) (lf 9076653869361651826838) (lf 136904298930389) (lf 62129856716849)) (node (node (lf 15235113123) (lf 128653061865496) (lf 15235113123) (lf 15235113123)) (lf 12550824091) (lf 139103322218653) (lf 1153058410315055288)) (node (node (lf 96218878664867) (lf 139650862661696) (lf 96218878664867) (lf 96218878664867)) (lf 9371806279240076607646) (lf 9445746397715736690848) (lf 141304224751809)))) (node (node (node (node (lf 630829) (lf 3383707) (lf 630829) (lf 630829)) (node (lf 7315234853) (lf 128657893703776) (lf 7315234853) (lf 7315234853)) (lf 12953526433) (lf 128108474179749)) (node (node (lf 88520954929301) (lf 3359035) (lf 88520954929301) (lf 88520954929301)) (lf 12148170915) (lf 132506252353743) (lf 139104396091627)) (node (node (lf 10805829787) (lf 3441009) (lf 10805829787) (lf 10805829787)) (lf 66524816023593) (lf 121510733439131) (lf 141303419117745)) (node (node (lf 1026915284316102818) (lf 102266661453876) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 864793395117523100) (lf 123710025195727) (lf 208915598770268))) (node (node (node (lf 10403111059) (lf 3178773) (lf 10403111059) (lf 10403111059)) (node (lf 4228243499) (lf 131957099724906) (lf 4228243499) (lf 4228243499)) (lf 14564237449) (lf 132506789388457)) (node (node (lf 7969714099905612644488) (lf 3342673) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101716973740181) (lf 186923151433748) (lf 9298240007368016167084)) (node (node (lf 53328528777241) (lf 3506553) (lf 53328528777241) (lf 53328528777241)) (lf 101716973658265) (lf 51133398294605) (lf 1728691)) (node (node (lf 26940786663461) (lf 123157516910646) (lf 26940786663461) (lf 26940786663461)) (lf 69823216705591) (lf 53332690018337) (lf 115457101795695841518534718))) (node (node (node (lf 117108525670547) (lf 3211553) (lf 117108525670547) (lf 117108525670547)) (lf 1450033) (lf 119860593524939) (lf 131407546245323)) (node (node (lf 120409073901723) (lf 3490139) (lf 120409073901723) (lf 120409073901723)) (lf 105015777091751) (lf 6510288981) (lf 140203907735727)) (node (node (lf 1008894837821505688) (lf 3506559) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 67624193450011) (lf 123709890977997) (lf 1693419988264353848)) (node (node (lf 128105521160357) (lf 136351925076026) (lf 128105521160357) (lf 128105521160357)) (lf 105015911309487) (lf 141302345490593) (lf 141304359002361))) (node (node (node (lf 87421443301523) (lf 3309867) (lf 87421443301523) (lf 87421443301523)) (lf 132504104607919) (lf 15906611405) (lf 62129722712109)) (node (node (lf 1319069) (lf 3506533) (lf 1319069) (lf 1319069)) (lf 31339772813353) (lf 136903762026649) (lf 13577312605488510795824)) (node (node (lf 55528357437477) (lf 139648178307096) (lf 55528357437477) (lf 55528357437477)) (lf 12953542837) (lf 8265136760400524181660) (lf 8389615723)) (node (node (lf 129204227498147) (lf 1736788) (lf 129204227498147) (lf 129204227498147)) (lf 1441187619047669808) (lf 15772442787) (lf 141303956250849)))) (node (node (node (node (lf 1679533) (lf 3178765) (lf 1679533) (lf 1679533)) (node (lf 15906218155) (lf 139653010145376) (lf 15906218155) (lf 15906218155)) (lf 17248559265) (lf 1044961022799544484)) (node (node (lf 88520954929289) (lf 3522875) (lf 88520954929289) (lf 88520954929289)) (lf 12282388627) (lf 16175079633) (lf 130307900350669)) (node (node (lf 10671579287) (lf 3359091) (lf 10671579287) (lf 10671579287)) (lf 101717107974313) (lf 122610245001371) (lf 9445818464107209818288)) (node (node (lf 30239724216359) (lf 123157382692916) (lf 30239724216359) (lf 30239724216359)) (lf 1135009372759752860) (lf 140202833862815) (lf 16980484317))) (node (node (node (lf 14161240211) (lf 3227927) (lf 14161240211) (lf 14161240211)) (node (lf 7449600047) (lf 136355548954736) (lf 7449600047) (lf 7449600047)) (lf 15638077577) (lf 16712081641)) (node (node (lf 7969822190145161560200) (lf 3473749) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101716973625493) (lf 119311307415701) (lf 9298240007367613317292)) (node (node (lf 10625756950164884652056) (lf 3375485) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 136902151184553) (lf 68725718605853) (lf 991351)) (node (node (lf 57728185999397) (lf 131953610063926) (lf 57728185999397) (lf 57728185999397)) (lf 69823216672799) (lf 53332555735073) (lf 141304358887647))) (node (node (node (lf 117110136316053) (lf 3162407) (lf 117110136316053) (lf 117110136316053)) (lf 35737416605737) (lf 6241787981) (lf 131407411962027)) (node (node (lf 1286173) (lf 3342685) (lf 1286173) (lf 1286173)) (lf 135802102669479) (lf 6510288921) (lf 1144046262788374702)) (node (node (lf 11208532131) (lf 100065759117336) (lf 11208532131) (lf 11208532131)) (lf 11585104751532957909018) (lf 139103053766869) (lf 136905775456441)) (node (node (lf 8560118009301034123428) (lf 119859653066816) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 140200551866527) (lf 141302345474209) (lf 141304358969585))) (node (node (node (lf 86871620378770) (lf 3227955) (lf 86871620378770) (lf 86871620378770)) (lf 132504104607913) (lf 16040730831) (lf 68726792478797)) (node (node (lf 1810589) (lf 3359083) (lf 1810589) (lf 1810589)) (lf 35737953558553) (lf 16711884953) (lf 141303419363565)) (node (node (lf 1315106069726691365) (lf 105564391079976) (lf 1315106069726691365) (lf 1315106069726691365)) (lf 12550840493) (lf 9298167940976408625308) (lf 8523833435)) (node (node (lf 129205167055019) (lf 138552693194836) (lf 129205167055019) (lf 129205167055019)) (lf 1441187618644951072) (lf 195720318353509) (lf 9482770506747171700928))))) (node (node (node (node (node (lf 1327250) (lf 3219847) (lf 1327250) (lf 1327250)) (node (lf 1053944578930204834) (lf 128657491050586) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 106115691389105) (lf 130307766132963)) (node (node (lf 18143619768341) (lf 3506485) (lf 18143619768341) (lf 18143619768341)) (lf 1466419) (lf 1712209) (lf 68727060930637)) (node (node (lf 6375612447) (lf 3342701) (lf 6375612447) (lf 6375612447)) (lf 35737953542185) (lf 12765696389844770185242) (lf 132507192074417)) (node (node (lf 125905692565667) (lf 1376296) (lf 125905692565667) (lf 125905692565667)) (lf 12953493677) (lf 8523620447) (lf 2072701))) (node (node (node (lf 1695903) (lf 3326221) (lf 1695903) (lf 1695903)) (node (lf 15906218149) (lf 138553766936676) (lf 15906218149) (lf 15906218149)) (lf 15369674949) (lf 62129454227497)) (node (node (lf 119309428007063) (lf 3408193) (lf 119309428007063) (lf 119309428007063)) (lf 29140480991253) (lf 119860996235410) (lf 132507057823949)) (node (node (lf 14966841503) (lf 3539315) (lf 14966841503) (lf 14966841503)) (lf 136902151184567) (lf 990912328639266970) (lf 1007667)) (node (node (lf 100617059377319) (lf 136351522422836) (lf 100617059377319) (lf 100617059377319)) (lf 35738356244511) (lf 1144037465621479582) (lf 69827243532351))) (node (node (node (lf 46732801155093) (lf 3490073) (lf 46732801155093) (lf 46732801155093)) (node (lf 11745452199) (lf 139654889193596) (lf 11745452199) (lf 11745452199)) (lf 127557845942408) (lf 1925227)) (node (node (lf 102815008792731) (lf 3424599) (lf 102815008792731) (lf 102815008792731)) (lf 34638441930775) (lf 972894631594852500) (lf 69826438324271)) (node (node (lf 123705863954585) (lf 3506557) (lf 123705863954585) (lf 123705863954585)) (lf 9150449853405433594008) (lf 68725987057693) (lf 17114800375)) (node (node (lf 92919941079177) (lf 116560715481146) (lf 92919941079177) (lf 92919941079177)) (lf 106115691405471) (lf 123710025212113) (lf 140204310257855))) (node (node (node (lf 954862087519248530) (lf 3424553) (lf 954862087519248530) (lf 954862087519248530)) (lf 11216124826914795126824) (lf 14832738507) (lf 1071986469458493610)) (node (node (lf 6241394717) (lf 3490145) (lf 6241394717) (lf 6241394717)) (lf 9076653869361651925158) (lf 66526963769369) (lf 62129856946257)) (node (node (lf 12013854883) (lf 123155503644696) (lf 12013854883) (lf 12013854883)) (lf 12819325099) (lf 139103322218709) (lf 136904835801273)) (node (node (lf 1400875) (lf 131954281152576) (lf 1400875) (lf 1400875)) (lf 9371810785588751548574) (lf 8302034753247350751392) (lf 141304358772929)))) (node (node (node (node (lf 11342651529) (lf 3482023) (lf 11342651529) (lf 11342651529)) (node (lf 7315234859) (lf 139652607492186) (lf 7315234859) (lf 7315234859)) (lf 141300197744817) (lf 125909316706469)) (node (node (lf 84628054252196339615170568) (lf 3424567) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1378133375436881971) (lf 14027448525) (lf 110016382146554406048989228)) (node (node (lf 4228112407) (lf 3342703) (lf 4228112407) (lf 4228112407)) (lf 66524279119913) (lf 122610379350219) (lf 141303419347153)) (node (node (lf 125906229469349) (lf 138549740404776) (lf 125906229469349) (lf 125906229469349)) (lf 16980123805) (lf 6376087583) (lf 208915598884956))) (node (node (node (lf 10403094675) (lf 3260687) (lf 10403094675) (lf 10403094675)) (node (lf 3288719399) (lf 2031736) (lf 3288719399) (lf 3288719399)) (lf 15638077637) (lf 1621357445551783976)) (node (node (lf 119309428007061) (lf 3547567) (lf 119309428007061) (lf 119309428007061)) (lf 11363446580124630417428) (lf 1531274456747122708) (lf 139104127590605)) (node (node (lf 53328528793625) (lf 3424633) (lf 53328528793625) (lf 53328528793625)) (lf 106115288703145) (lf 53332555817037) (lf 2023603)) (node (node (lf 100067236446375) (lf 105565330604086) (lf 100067236446375) (lf 100067236446375)) (lf 69823350956087) (lf 53332690051161) (lf 14093884496544902398014))) (node (node (node (lf 86321931657363) (lf 3244315) (lf 86321931657363) (lf 86321931657363)) (lf 16040452263) (lf 129206509478091) (lf 13355992209000642732074)) (node (node (lf 120409073885339) (lf 3359067) (lf 120409073885339) (lf 120409073885339)) (lf 93696104730989123407855638) (lf 778263) (lf 132507192090831)) (node (node (lf 123708011454621) (lf 3408255) (lf 123708011454621) (lf 123708011454621)) (lf 1531963) (lf 105181121531399715726917660) (lf 2039929)) (node (node (lf 128105521160359) (lf 1523770) (lf 128105521160359) (lf 128105521160359)) (lf 140200686117047) (lf 123710025179297) (lf 1153061708849987774))) (node (node (node (lf 3691192343) (lf 3195179) (lf 3691192343) (lf 3691192343)) (lf 132503030849709) (lf 15906513101) (lf 62129722712165)) (node (node (lf 1286299) (lf 3391845) (lf 1286299) (lf 1286299)) (lf 9076653868811560468630) (lf 123709622493337) (lf 62129722499121)) (node (node (lf 8338730055520019054755) (lf 131951596797976) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12550758555) (lf 139103053717709) (lf 1121531562716496056)) (node (node (lf 102816082665643) (lf 119860995244116) (lf 102816082665643) (lf 102816082665643)) (lf 1581121) (lf 9445746396616225063072) (lf 141304224686305)))) (node (node (node (node (lf 147339658756124) (lf 3178761) (lf 147339658756124) (lf 147339658756124)) (node (lf 11879686315) (lf 131956428636256) (lf 11879686315) (lf 11879686315)) (lf 17248559289) (lf 130307497435301)) (node (node (lf 84122774184073) (lf 3391803) (lf 84122774184073) (lf 84122774184073)) (lf 12148170899) (lf 15101206733) (lf 132507057873101)) (node (node (lf 10805829783) (lf 3457393) (lf 10805829783) (lf 10805829783)) (lf 66524816023577) (lf 121510733373595) (lf 9445818464107210014928)) (node (node (lf 1026919682631049378) (lf 105565196386356) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1135012671697354924) (lf 140202833862875) (lf 141304224653533))) (node (node (node (lf 12013723795) (lf 3195157) (lf 12013723795) (lf 12013723795)) (node (lf 7449468971) (lf 136355146301546) (lf 7449468971) (lf 7449468971)) (lf 15637979273) (lf 16712016101)) (node (node (lf 7969822190145161576596) (lf 3375445) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12148170901) (lf 117112149942421) (lf 8855504637150434525356)) (node (node (lf 53330676293661) (lf 3539321) (lf 53330676293661) (lf 53330676293661)) (lf 136901614280873) (lf 68725718605909) (lf 135255098540210)) (node (node (lf 57727112241161) (lf 125356540198966) (lf 57727112241161) (lf 57727112241161)) (lf 69823216705583) (lf 53332689952801) (lf 141304358953199))) (node (node (node (lf 117110136283283) (lf 3277089) (lf 117110136283283) (lf 117110136283283)) (lf 35737416622121) (lf 128656686547147) (lf 130307900334283)) (node (node (lf 120409073868947) (lf 3178845) (lf 120409073868947) (lf 120409073868947)) (lf 105015777091735) (lf 8120901717) (lf 140203773485263)) (node (node (lf 1008911880453079196) (lf 3539327) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 32439015923739) (lf 139103322218715) (lf 13872496543862660726840)) (node (node (lf 101716705222793) (lf 138550948364346) (lf 101716705222793) (lf 101716705222793)) (lf 105015911309471) (lf 123709890961617) (lf 141304359002353))) (node (node (node (lf 100615582834835) (lf 3178801) (lf 100615582834835) (lf 100615582834835)) (lf 106114751766697) (lf 8707854109071898132676) (lf 68726792478821)) (node (node (lf 14832378013) (lf 3539301) (lf 14832378013) (lf 14832378013)) (lf 31339772813337) (lf 16711950553) (lf 13577312605488242360368)) (node (node (lf 55528894308389) (lf 98967321215016) (lf 55528894308389) (lf 55528894308389)) (lf 12953542829) (lf 9298167940976811344028) (lf 8389615707)) (node (node (lf 129205167038635) (lf 128657088397396) (lf 129205167038635) (lf 129205167038635)) (lf 1441187619047669792) (lf 128658163130530) (lf 141303956250817)))) (node (node (node (node (lf 13691617436) (lf 3195149) (lf 13691617436) (lf 13691617436)) (node (lf 11879686309) (lf 1867876) (lf 11879686309) (lf 11879686309)) (lf 141300197695649) (lf 1062975421309026468)) (node (node (lf 101715631349911) (lf 3277119) (lf 101715631349911) (lf 101715631349911)) (lf 12550824099) (lf 1080987069898670284) (lf 130307900350637)) (node (node (lf 12819095707) (lf 3391859) (lf 12819095707) (lf 12819095707)) (lf 101717107974297) (lf 120410684874907) (lf 9445818464106941382832)) (node (node (lf 161631296618535) (lf 125356405981236) (lf 161631296618535) (lf 161631296618535)) (lf 1135012671294636188) (lf 140202699612367) (lf 140754468831452))) (node (node (node (lf 7748434236364146507923) (lf 3277079) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702699) (lf 138554572243056) (lf 11879702699) (lf 11879702699)) (lf 15638143113) (lf 136905372803241)) (node (node (lf 1269787) (lf 3490133) (lf 1269787) (lf 1269787)) (lf 12148056213) (lf 121510330671253) (lf 1957999)) (node (node (lf 10625756967207516225564) (lf 3391869) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 136902151184537) (lf 53332555767885) (lf 8121147447)) (node (node (lf 89464347826477860678582308) (lf 136351656640566) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 96111964126363120197550110) (lf 12986944728738600517712) (lf 141304358887615))) (node (node (node (lf 117110136348821) (lf 3227943) (lf 117110136348821) (lf 117110136348821)) (lf 62125695672361) (lf 7315529805) (lf 131407411765419)) (node (node (lf 2214830107) (lf 3318163) (lf 2214830107) (lf 2214830107)) (lf 105015642742935) (lf 8120901657) (lf 1080995317913600174)) (node (node (lf 11476967587) (lf 102264782405656) (lf 11476967587) (lf 11476967587)) (lf 11585104751532957843482) (lf 121510733455517) (lf 136905775325369)) (node (node (lf 8560081976655523119240) (lf 123158187999296) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 140200551833775) (lf 141302345441489) (lf 141304358969569))) (node (node (node (lf 100065759912082) (lf 3375413) (lf 100065759912082) (lf 100065759912082)) (lf 864788446912544936) (lf 14966972619) (lf 68726792478765)) (node (node (lf 1302559) (lf 3391851) (lf 1302559) (lf 1302559)) (lf 66524816023607) (lf 1117015867454554264) (lf 132507192107217)) (node (node (lf 95119098552483) (lf 116559507521576) (lf 95119098552483) (lf 95119098552483)) (lf 12550840477) (lf 1826911) (lf 8523833403)) (node (node (lf 129205167022243) (lf 139652204838996) (lf 129205167022243) (lf 129205167022243)) (lf 12953575609) (lf 1603340847951945764) (lf 9482770506747171569856))))) (node (node (node (node (node (lf 1122313) (lf 3350935) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 131956025983066) (lf 1417261) (lf 1417261)) (lf 106115691389089) (lf 128108474425541)) (node (node (lf 18143619768329) (lf 3522869) (lf 18143619768329) (lf 18143619768329)) (lf 3691421747) (lf 62128917192781) (lf 68727060930605)) (node (node (lf 2080595991) (lf 3162479) (lf 2080595991) (lf 2080595991)) (lf 35737953542169) (lf 1558312547454246938) (lf 141303419363537)) (node (node (lf 125906229436579) (lf 128654135607336) (lf 125906229436579) (lf 125906229436579)) (lf 12953493661) (lf 6510338079) (lf 68727732019293))) (node (node (node (lf 1695919) (lf 3162383) (lf 1695919) (lf 1695919)) (node (lf 1941677) (lf 139653278580836) (lf 1941677) (lf 1941677)) (lf 125908377247941) (lf 66527500738601)) (node (node (lf 88520954912905) (lf 3440961) (lf 88520954912905) (lf 88520954912905)) (lf 31339638464533) (lf 1744981) (lf 132507057823917)) (node (node (lf 8191210140627843104918) (lf 3252619) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 101717107875993) (lf 999919527894007962) (lf 203417839386674)) (node (node (lf 100617059360931) (lf 138550545711156) (lf 100617059360931) (lf 100617059360931)) (lf 69823350956091) (lf 1144037465621381278) (lf 69826438225983))) (node (node (node (lf 46732801187861) (lf 3522841) (lf 46732801187861) (lf 46732801187861)) (lf 12819226795) (lf 127557846040712) (lf 67627415085163)) (node (node (lf 120407194837147) (lf 3490135) (lf 120407194837147) (lf 120407194837147)) (lf 34638307680279) (lf 990909030104334484) (lf 1648379043718709294)) (node (node (lf 123708011454623) (lf 3539325) (lf 123708011454623) (lf 123708011454623)) (lf 9150418326558640242840) (lf 68725718556749) (lf 16712130743)) (node (node (lf 128104447402149) (lf 119859250413626) (lf 128104447402149) (lf 128104447402149)) (lf 140200686117051) (lf 141302345490653) (lf 140203773386943))) (node (node (node (lf 954862087519273109) (lf 3457321) (lf 954862087519273109) (lf 954862087519273109)) (lf 11216124835161333678124) (lf 15906480331) (lf 1062978719843958954)) (node (node (lf 6241361941) (lf 3514795) (lf 6241361941) (lf 6241361941)) (lf 9076653869361651925142) (lf 12691900407449987481624) (lf 62129856946225)) (node (node (lf 15235080355) (lf 125354526933016) (lf 15235080355) (lf 15235080355)) (lf 12819325083) (lf 123709890928797) (lf 1153058410315186392)) (node (node (lf 1342104577880981547) (lf 136352327729216) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 9371810785588751483038) (lf 9445746397716005191840) (lf 141304224751857)))) (node (node (node (node (lf 11275534473) (lf 3514795) (lf 11275534473) (lf 11275534473)) (node (lf 3288703013) (lf 125359358771296) (lf 3288703013) (lf 3288703013)) (lf 141300197744801) (lf 130307766132933)) (node (node (lf 84628054252200188107210760) (lf 3506487) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12282405043) (lf 15101206735) (lf 110016824868412175078228012)) (node (node (lf 6375596055) (lf 3375473) (lf 6375596055) (lf 6375596055)) (lf 66524279119897) (lf 122610379350171) (lf 141303419314385)) (node (node (lf 125906229502117) (lf 139649252048936) (lf 125906229502117) (lf 125906229502117)) (lf 16980025517) (lf 69825364451359) (lf 1711436586065690716))) (node (node (node (lf 12013707411) (lf 3293455) (lf 12013707411) (lf 12013707411)) (node (lf 4228259887) (lf 2064508) (lf 4228259887) (lf 4228259887)) (lf 14027366537) (lf 136905372803301)) (node (node (lf 101715631349897) (lf 3178833) (lf 101715631349897) (lf 101715631349897)) (lf 1387137825643986964) (lf 1531274456747122708) (lf 139104127590573)) (node (node (lf 53330676293663) (lf 3449251) (lf 53330676293663) (lf 53330676293663)) (lf 106115288703129) (lf 68725987057755) (lf 1859795)) (node (node (lf 100067236438178) (lf 116560447045686) (lf 100067236438178) (lf 100067236438178)) (lf 69823350956079) (lf 53332690051153) (lf 14093884496544365527102))) (node (node (node (lf 99516071190675) (lf 3277083) (lf 99516071190675) (lf 99516071190675)) (lf 16040583343) (lf 129207314784459) (lf 1630370142566047786)) (node (node (lf 102815008776339) (lf 3391835) (lf 102815008776339) (lf 102815008776339)) (lf 93696104703966975552176150) (lf 1540295950055702550) (lf 132507192090799)) (node (node (lf 123708011454617) (lf 3441023) (lf 123708011454617) (lf 123708011454617)) (lf 34638576115755) (lf 105181121517887267174711324) (lf 1693419988264484952)) (node (node (lf 101716705222821) (lf 128655343566906) (lf 101716705222821) (lf 101716705222821)) (lf 140200686117039) (lf 141302345490641) (lf 1153061708313116862))) (node (node (node (lf 3691241495) (lf 3244331) (lf 3691241495) (lf 3691241495)) (lf 106114751783081) (lf 14832738501) (lf 68727060930667)) (node (node (lf 14832345243) (lf 3424613) (lf 14832345243) (lf 14832345243)) (lf 1515577) (lf 16711885013) (lf 13577312605488510992464)) (node (node (lf 1351717) (lf 136349643374616) (lf 1351717) (lf 1351717)) (lf 105015911211163) (lf 139103053717661) (lf 1153058409375531192)) (node (node (lf 129204361732267) (lf 123159530176596) (lf 129204361732267) (lf 129204361732267)) (lf 35738356228129) (lf 15772459235) (lf 141304224686273)))) (node (node (node (node (lf 1417373) (lf 3211529) (lf 1417373) (lf 1417373)) (node (lf 11611234469) (lf 136354475212896) (lf 11611234469) (lf 11611234469)) (lf 12953460897) (lf 1062977070778040516)) (node (node (lf 101715094462613) (lf 3440955) (lf 101715094462613) (lf 101715094462613)) (lf 12550856883) (lf 16174948557) (lf 132507057873069)) (node (node (lf 12819112095) (lf 3482023) (lf 12819112095) (lf 12819112095)) (lf 66524279021593) (lf 122610245066955) (lf 9445818464107210014896)) (node (node (lf 1026919682631073957) (lf 116560312827956) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 1135012671697354908) (lf 123710025195679) (lf 17249050861))) (node (node (node (lf 14161207443) (lf 3227925) (lf 14161207443) (lf 14161207443)) (node (lf 4228243495) (lf 138554169589866) (lf 4228243495) (lf 4228243495)) (lf 15638143185) (lf 136904835899561)) (node (node (lf 7969822186296669536392) (lf 3391829) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12416622757) (lf 121510599237829) (lf 9298240007368015970476)) (node (node (lf 53330676293657) (lf 3187075) (lf 53330676293657) (lf 53330676293657)) (lf 136901614280857) (lf 51133398294557) (lf 2023543)) (node (node (lf 31339370061861) (lf 1490998) (lf 31339370061861) (lf 31339370061861)) (lf 69823216705567) (lf 53332555800657) (lf 141304358953183))) (node (node (node (lf 99516339658901) (lf 3178789) (lf 99516339658901) (lf 99516339658901)) (lf 62125695688745) (lf 128657491869899) (lf 130307900137643)) (node (node (lf 837756402579759250) (lf 3195229) (lf 837756402579759250) (lf 837756402579759250)) (lf 135802505339063) (lf 5973385241) (lf 140203773485231)) (node (node (lf 1008911880453079192) (lf 92369177608216) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 11584834533905444192282) (lf 123709890977949) (lf 1693419987324829752)) (node (node (lf 128105521225897) (lf 139650460008506) (lf 128105521225897) (lf 128105521225897)) (lf 140200551866551) (lf 141302345474265) (lf 141304359002337))) (node (node (node (lf 100615985504407) (lf 3211569) (lf 100615985504407) (lf 100615985504407)) (lf 132503030833321) (lf 14027448523) (lf 59930565189709)) (node (node (lf 1286293) (lf 3178857) (lf 1286293) (lf 1286293)) (lf 66524279136309) (lf 15101272217) (lf 13577312604388730732592)) (node (node (lf 55528894341157) (lf 100066832859176) (lf 55528894341157) (lf 55528894341157)) (lf 12953542813) (lf 9298167940976811278492) (lf 8389615675)) (node (node (lf 102816082649251) (lf 131955623329876) (lf 102816082649251) (lf 102816082649251)) (lf 1441187619047604256) (lf 1876069) (lf 141303956119745)))) (node (node (node (node (lf 385055) (lf 3244301) (lf 385055) (lf 385055)) (node (lf 1450157) (lf 128658162139236) (lf 1450157) (lf 1450157)) (lf 9445602264933327044768) (lf 1062977070777794724)) (node (node (lf 119307817394327) (lf 3309887) (lf 119307817394327) (lf 119307817394327)) (lf 12550824083) (lf 14698586323) (lf 139104127639757)) (node (node (lf 14966579355) (lf 3424627) (lf 14966579355) (lf 14966579355)) (lf 136901614297269) (lf 999920078253867210) (lf 9445818463007429755056)) (node (node (lf 161631833538599) (lf 1474612) (lf 161631833538599) (lf 161631833538599)) (lf 1564735) (lf 140202699612319) (lf 2089087))) (node (node (node (lf 1220629) (lf 3375385) (lf 1220629) (lf 1220629)) (node (lf 11879702695) (lf 139654083887216) (lf 11879702695) (lf 11879702695)) (lf 127557846040772) (lf 16175145129)) (node (node (lf 50031738724379) (lf 3539285) (lf 50031738724379) (lf 50031738724379)) (lf 828761849185206420) (lf 990910679573217476) (lf 69826572574827)) (node (node (lf 88521357631641) (lf 3416479) (lf 88521357631641) (lf 88521357631641)) (lf 136901614182553) (lf 68725987057749) (lf 1040503)) (node (node (lf 89464347826477860678582280) (lf 138550679928886) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 96114251522628260181950494) (lf 12986944728738600517664) (lf 141304358756543))) (node (node (node (lf 810733705035423890) (lf 3309863) (lf 810733705035423890) (lf 810733705035423890)) (lf 62126769446957) (lf 7315628109) (lf 129207851638955)) (node (node (lf 1946378261) (lf 3375457) (lf 1946378261) (lf 1946378261)) (lf 135802505322663) (lf 66526963769429) (lf 1144046262788145326)) (node (node (lf 12013838499) (lf 105563317338136) (lf 12013838499) (lf 12013838499)) (lf 11585104749883086422042) (lf 139103053766861) (lf 141303956185305)) (node (node (lf 8560118005452542083208) (lf 125357211287616) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140200551833759) (lf 141302345441441) (lf 141304358969537))) (node (node (node (lf 100066162573463) (lf 3391797) (lf 100066162573463) (lf 100066162573463)) (lf 1080961229026328744) (lf 16040714443) (lf 68727060930661)) (node (node (lf 2214846491) (lf 3441003) (lf 2214846491) (lf 2214846491)) (lf 31339772715033) (lf 1794139) (lf 132507192107185)) (node (node (lf 99517145063587) (lf 119858042454056) (lf 99517145063587) (lf 99517145063587)) (lf 16980074677) (lf 6510338139) (lf 8255266907)) (node (node (lf 837765199746654370) (lf 123159932829786) (lf 837765199746654370) (lf 837765199746654370)) (lf 12953575601) (lf 1603340847951945764) (lf 9482770506746634698944))))) (node (node (node (node (node (lf 17716936713) (lf 3416479) (lf 17716936713) (lf 17716936713)) (node (lf 3288703019) (lf 136354072559706) (lf 3288703019) (lf 3288703019)) (lf 141300197744825) (lf 128108474425509)) (node (node (lf 18143619751945) (lf 3359031) (lf 18143619751945) (lf 18143619751945)) (lf 3959857203) (lf 184724396580940) (lf 68726792429645)) (node (node (lf 4228112411) (lf 3285391) (lf 4228112411) (lf 4228112411)) (lf 66524816023605) (lf 1558312547588464666) (lf 141303419347177)) (node (node (lf 99517413531813) (lf 131952670539816) (lf 99517413531813) (lf 99517413531813)) (lf 16980123829) (lf 69825498701855) (lf 1711436586065690716))) (node (node (node (lf 13825851550) (lf 3211535) (lf 13825851550) (lf 13825851550)) (node (lf 1433647) (lf 1917034) (lf 1433647) (lf 1433647)) (lf 125358554316997) (lf 66528037642281)) (node (node (lf 101715631349909) (lf 3473729) (lf 101715631349909) (lf 101715631349909)) (lf 1387139475112869924) (lf 51133264076821) (lf 139104396091597)) (node (node (lf 1318945) (lf 3375481) (lf 1318945) (lf 1318945)) (lf 136901614297257) (lf 1810525) (lf 2023651)) (node (node (lf 95668787273890) (lf 139650057355316) (lf 95668787273890) (lf 95668787273890)) (lf 35738356211759) (lf 1144036915530023070) (lf 14093884496544902529118))) (node (node (node (lf 1243022086335823893) (lf 3162395) (lf 1243022086335823893) (lf 1243022086335823893)) (lf 16040452267) (lf 1044953874766004360) (lf 61030211084331)) (node (node (lf 102814874558611) (lf 3539287) (lf 102814874558611) (lf 102814874558611)) (lf 30239992635415) (lf 990910679573102740) (lf 1648386740300103726)) (node (node (lf 106113677893785) (lf 3359103) (lf 106113677893785) (lf 106113677893785)) (lf 9150449853405433495704) (lf 68725718556701) (lf 17114783927)) (node (node (lf 128104984289447) (lf 123157785346106) (lf 128104984289447) (lf 128104984289447)) (lf 106115691372719) (lf 123710025179345) (lf 1153061708850118878))) (node (node (node (lf 1237015) (lf 3522857) (lf 1237015) (lf 1237015)) (lf 11216124835161333661736) (lf 14027432133) (lf 1071985919098699946)) (node (node (lf 10805813403) (lf 3539297) (lf 10805813403) (lf 10805813403)) (lf 9076626847213796245654) (lf 15101272277) (lf 62129856913489)) (node (node (lf 12013887651) (lf 1245208) (lf 12013887651) (lf 12013887651)) (lf 12550824107) (lf 139103322218701) (lf 1153058410315186360)) (node (node (lf 1342130966160048171) (lf 138551351017536) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 9371810785588483047582) (lf 9445746397716005126304) (lf 141304224751841)))) (node (node (node (node (lf 630813) (lf 3547567) (lf 630813) (lf 630813)) (node (lf 7315267629) (lf 1835104) (lf 7315267629) (lf 7315267629)) (lf 12953526449) (lf 130307766132901)) (node (node (lf 84628054252200188107194376) (lf 3522871) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 12550840499) (lf 16174948559) (lf 132507057873125)) (node (node (lf 6375858207) (lf 3408241) (lf 6375858207) (lf 6375858207)) (lf 35737953443865) (lf 121510733439179) (lf 141303419314353)) (node (node (lf 810742502202319010) (lf 100067638165556) (lf 810742502202319010) (lf 810742502202319010)) (lf 16980025501) (lf 8523603999) (lf 1711436586065690716))) (node (node (node (lf 14161191059) (lf 3326223) (lf 14161191059) (lf 14161191059)) (node (lf 7449485359) (lf 2080894) (lf 7449485359) (lf 7449485359)) (lf 15638143173) (lf 16175145189)) (node (node (lf 6789122479188201341064) (lf 3211601) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1387139475112755220) (lf 186922882998292) (lf 9298240007368016167116)) (node (node (lf 35736342732825) (lf 3473785) (lf 35736342732825) (lf 35736342732825)) (lf 136902151184565) (lf 53332555816989) (lf 1859763)) (node (node (lf 1384489) (lf 119858981978166) (lf 1384489) (lf 1384489)) (lf 69823350956063) (lf 53332690051105) (lf 14093884494345342271550))) (node (node (node (lf 117108257235091) (lf 3178785) (lf 117108257235091) (lf 117108257235091)) (lf 8781505959783715651750) (lf 129207314800843) (lf 1630370142700265514)) (node (node (lf 120407194820755) (lf 3440987) (lf 120407194820755) (lf 120407194820755)) (lf 93696104730989123407757334) (lf 1777753) (lf 140203907735759)) (node (node (lf 864779649745649816) (lf 3473791) (lf 864779649745649816) (lf 864779649745649816)) (lf 34638576115739) (lf 123709890978005) (lf 1693419988264484920)) (node (node (lf 128104984289445) (lf 131953878499386) (lf 128104984289445) (lf 128104984289445)) (lf 140200686117023) (lf 123710025113761) (lf 1148553160883421374))) (node (node (node (lf 1252030385236410391) (lf 3260715) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 132503030849705) (lf 15906480325) (lf 62129722712141)) (node (node (lf 10805813397) (lf 3457381) (lf 10805813397) (lf 10805813397)) (lf 35737953558581) (lf 14564368537) (lf 13577312605488510992432)) (node (node (lf 29140078370853) (lf 138548666662936) (lf 29140078370853) (lf 29140078370853)) (lf 855786745484361882) (lf 9298167940976811344076) (lf 8523849851)) (node (node (lf 102815948431523) (lf 125358553464916) (lf 102815948431523) (lf 102815948431523)) (lf 35738356162593) (lf 15369789603) (lf 141304224555201)))) (node (node (node (node (lf 1679517) (lf 3227913) (lf 1679517) (lf 1679517)) (node (lf 1417387) (lf 138553498501216) (lf 1417387) (lf 1417387)) (lf 17248559281) (lf 1062977070778040484)) (node (node (lf 119307280507029) (lf 3506491) (lf 119307280507029) (lf 119307280507029)) (lf 12282388643) (lf 132506252353741) (lf 139104127639781)) (node (node (lf 14966595743) (lf 3539313) (lf 14966595743) (lf 14966595743)) (lf 106115288719541) (lf 122610245066907) (lf 8892402629997261095088)) (node (node (lf 1368103) (lf 119858847760436) (lf 1368103) (lf 1368103)) (lf 1135012671697289372) (lf 140202833862863) (lf 17249050845))) (node (node (node (lf 12013756563) (lf 3277077) (lf 12013756563) (lf 12013756563)) (node (lf 7449468967) (lf 139653681234026) (lf 7449468967) (lf 7449468967)) (lf 14564335753) (lf 15638241449)) (node (node (lf 7969822190145161576584) (lf 3424597) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12416622741) (lf 121510599237781) (lf 9298226494919463764140)) (node (node (lf 10625612834976808796184) (lf 3219847) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 106115288604825) (lf 68725718605901) (lf 8523817079)) (node (node (lf 57727649128485) (lf 128655075131446) (lf 57727649128485) (lf 57727649128485)) (lf 69823216672815) (lf 53332555800609) (lf 141304358953151))) (node (node (node (lf 117108525703317) (lf 3227941) (lf 117108525703317) (lf 117108525703317)) (lf 62126769446959) (lf 1679437) (lf 131407411962059)) (node (node (lf 981871590655615122) (lf 3277149) (lf 981871590655615122) (lf 981871590655615122)) (lf 101717107859607) (lf 8120967257) (lf 1144046262788374734)) (node (node (lf 1008911880453062808) (lf 98966247473176) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 11585104751532957909034) (lf 121510733455565) (lf 141303956300009)) (node (node (lf 6789194545579406164104) (lf 116561118134336) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200551866543) (lf 141302345474257) (lf 141304359002305))) (node (node (node (lf 100615985488019) (lf 3309873) (lf 100615985488019) (lf 100615985488019)) (lf 132504104607917) (lf 14966989007) (lf 59930565189677)) (node (node (lf 14832345237) (lf 3309929) (lf 14832345237) (lf 14832345237)) (lf 35737953558569) (lf 136904298930329) (lf 132507192107241)) (node (node (lf 1315079681447624741) (lf 102265856147496) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 16980123835) (lf 9298154428528259072156) (lf 8523833451)) (node (node (lf 129204361715875) (lf 136353669906516) (lf 129204361715875) (lf 129204361715875)) (lf 11806208975238511067168) (lf 59930430971941) (lf 141303419248833)))) (node (node (node (node (lf 18119770142) (lf 3260685) (lf 18119770142) (lf 18119770142)) (node (lf 15906250925) (lf 131956697071716) (lf 15906250925) (lf 15906250925)) (lf 14295867589) (lf 1908841)) (node (node (lf 101715094462601) (lf 3350935) (lf 101715094462601) (lf 101715094462601)) (lf 1482805) (lf 14295916691) (lf 139104127639725)) (node (node (lf 12819095703) (lf 3473779) (lf 12819095703) (lf 12819095703)) (lf 106115288719529) (lf 999920078253867162) (lf 1007735)) (node (node (lf 96218610196643) (lf 128654940913716) (lf 96218610196643) (lf 96218610196643)) (lf 35738356244535) (lf 1144037465621479630) (lf 69827243663455))) (node (node (node (lf 29139004497941) (lf 3408153) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819243183) (lf 138555109113976) (lf 12819243183) (lf 12819243183)) (lf 118761216049288) (lf 16712016041)) (node (node (lf 1270046982769180699) (lf 3359063) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 1499191) (lf 8117540287063797563540) (lf 62129856929839)) (node (node (lf 123705863954589) (lf 3441021) (lf 123705863954589) (lf 123705863954589)) (lf 7084382990303170461848) (lf 53332555767837) (lf 8523800631)) (node (node (lf 89464347826477860678565896) (lf 139650191573046) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 106115691405495) (lf 12986944728738332016672) (lf 140204310388959))) (node (node (node (lf 954848893111279762) (lf 3375401) (lf 954848893111279762) (lf 954848893111279762)) (lf 62126769446953) (lf 14027432139) (lf 1071986469458690250)) (node (node (lf 6241361947) (lf 3408225) (lf 6241361947) (lf 6241361947)) (lf 135801968320663) (lf 53332287332377) (lf 1144045712696787118)) (node (node (lf 15235063971) (lf 116558433779736) (lf 15235063971) (lf 15235063971)) (lf 94905178124557991190806554) (lf 139103053766813) (lf 141303956185273)) (node (node (lf 8560118009301034123400) (lf 1572928) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 7084410014100092207262) (lf 141302345375905) (lf 141304358904033))) (node (node (node (lf 100066162565266) (lf 3424565) (lf 100066162565266) (lf 100066162565266)) (lf 1080969475564880044) (lf 16040845519) (lf 62129722662989)) (node (node (lf 2214846487) (lf 3457387) (lf 2214846487) (lf 2214846487)) (lf 66524279136297) (lf 52233044189211) (lf 141303419363561)) (node (node (lf 125905424130211) (lf 123156577386536) (lf 125905424130211) (lf 125905424130211)) (lf 16980074669) (lf 69825498701915) (lf 8255266875)) (node (node (lf 1053937981860438178) (lf 125358956118106) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 12953575585) (lf 195720049893412) (lf 9482770504547611443392))))))
set_option maxRecDepth 524288 in
private def p2449881 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xa243924c5d8fa21e6a62dc66b0c4217e262cc13507f1315e0998a939526007a62ac06b0599314e14282ca98a304b41d483f6807f00fc1544c4f860e2c4a626c5830f4d312e29484a89893114c2914c478cd617e2622c7531887249c48cc81112321c9240cc8190025310639c8752987f23e44934c3d861a2dc261dc307186a1e2a61cc92916e130de60e878a986b2d7c5b84a6f94de24aa619c043095930c61868750985f19cc2fc4c2d808612ba477c8ef0bf130ae4948807116a12ba614c6730f0d309e25488b5100e24a43a64c2592622d0c2564c2387961072610c0430551307e3b8866d0f0e307649f8809901222dc2544c1b803e1b1441688db121130661d287ac872b11842134393872a00541c942d782b20b5c15e4c17893a147a5b1c7ed16921a9c5b14b4987162d2260ac46b08ce1852609c31f05c5304660885670d561e6a608cb670f3615a45a44c0f95d61142606c46d084d302e6028c078d561ab46034c09980a1aa635486a7180f0e2c00d4c058f36300e1c48aab8abe2aaa600c47d08ea1c6a47cc81111f219225ffc6cf091e1c6a5fec3cb0f952fee19b814d016d2fe627a85e897ef1cb4261488580ae1594263482f910a20bc3a74bf5860e2dc25f9cad90e992fc63bc8bcc97df1c74120871297db067c0ee4beb929a2e1c3a64be98afa16f25f3c56317cb108c2634be387622e925f0cb3b12512f7e110801a97bb0eac3d44bdb866a1da25ecc78717af2cc449c4bd58d922bda5e9cb570f4d2f46408894717492f3e2c18bcd8e7e0eac3d54bcb925a230a5e4c949117d226e11082bc8777007c1dd882b120e226a54ac18b0c62185a46aca9511a92f0e1c7838d17852f1e2f68732978b0cac5bb4bc38d4e006a417c80f1265201600f8805105d2f065d987a6977f15f42814bbd81a614925ddc8b5127a237a5dcc31d0ed52ede069836e976b1a8c00d4867901e219a431c92d10c52ece59888e8976323a42ff4baf884618525d6c6a70e392e4e3538b9297571d1c1e58b4e975329b443f4ba794da22da5b9c3bf16e52e962c1873d0f552e8e59888dc974309240134b9f90122382406c8bb0f1620344a14ab19562251a5cec31d0ed12e6e5cb88a297330cbc3b44b97927a21f25cac93d11d52e4e354801a90bf2a2442f484391ca210a5c8c6390ec92e3e2b08b8d883e12f25c5c887171325244504b87901224aa5c2c873108f24d44234b83925624b44524b818c7e2ce25bfc73b0ea12df600f80c1104e212649b884896f713b43b54b79852a1d1c20982e496ef09e420e4b758b22113c2904b73852a0b925b8c7390ea12dbe15d861a96db109400d48658e8a0a3418e82e49017202c4324b6b8e4a21ec4a4891896d3113c2924b678d5a006a5b2c3390ecd2d8e2b5879a96c31e2c5afc92916bb24f449d4b5b900e24ec3c54b598fea1d925abcb3110f52d56197876696a72a2443d4b518afe1eaa5a7c28d062e0b925a6c49d0a9e147a5a5c80f11092d261c4801a968f24a449e887d05552d16146831905cd2d0e40688ba96831fa43b448ef895e23bc48a88b8967f0aac45d8b3d91ca220a59dc93d11692ce6199876a966f2b1c4404b358656062c0ec4b33924e2cc64a48946965f24ac4968910965b14b43c54b2b924a216a594c7e9164f0c8c3b34b2586ae2246408889096471f5c3cd4b218c5e108c2234b1f925e1d4a58ec4ed0ec92c6e461892d12992c6619787f30ecd2b5e56b887c962f0a343a2831d05cd2c563f8876490df2134483886e96270a1c1534b1188da006a587c0f90aea118c2388664961b1d0c3ed84f70ed12c2e02984c096130e141c1801a95d7118c5754b07850a251c4a68811101221ec450888b05520fcc04182ca960b186430b846f0d4a006a581c1fb0ccd2c06335864a95ff1cdc3d44afd8ce6192257dc93915f3252447c4af78e861f643e34af583f6000a579cae30f9d2bc65568aef83ea0dba576c4650a452bae232879a95d31cc41b4851e95cf17bc0014ae581a2009a571c3d915c30f5c0134adf81a6000a56ec5ef0e652b6e36787d30f8d2b664758ad7927a24a256ac96300862662569caad0a492b4601e84ac959f05b430d4acd8a4e12a2565c15702492b26069851e958f202c4774ac580d60b2a561cab1117d2b0601c8002957f11c432f4abd94c62aee4948ab9900e22d42544ab78b3a2ad62cd802695671c9c32f4ab1902222ca557c523155b12840014aab8aba006a554c38114f52a9e1c0837f00352a9614d8aa3853a000a550c6610cce089454fc46500352a760b6816a9537113400d4a998daa2a5e3698026952b24dc4284a93904e200e009880310352a4623e8a8f8496009a546c5f100052a2e4938a899292221a543c6210bf52a163a187d10f8d2a0e4948a81900e23ac2fc4a7d94fa209253fc1f5000529f649a88ac94f71a7c34e801a94f3113c2cd851c94ef1cfc1d887a894eb19f43c44a73904e007a538c03d007529be3c38a6d901224fa535c325016d29a6310874e94cf108c30c4a65800605f415e4a638e721d3a530c0590985297e522875094bb277c3a88a5b85f626d252cc18b0c31295e18389aa94ab26ac529c31112e929462678a45149f108c25e4a4d949626ac183898e94970bd417d8992949328ac50d86211451291e26b8a0c948b291426984d713d929164fb84d11429) (ReplayFast.packedGroup 6 0x375e2f68dd69a7b1cf469e42d7852e0b5a60cc77b18312f8e3bd8be296f30f545bc4e198e6e1d3a6dcc33d1b712d9631a8b649b4f0cf46d34d5b8642356a5fac4d717e92dfe17d8b7e94ef1dec53b4e178ede2bfa57ec77115f936be10a8dae99ff1d1c67f4e1588c2114a709c6350ed5384626d8c9a9c1f05dc2fd4e0d842609fa705c4cf0afa326c27c895e9c1304d418283f29c0f03e42bc8e0580320e6a701c00b016d3806227851c9bff113c3324dfd8b121eaa6fdc187003537e64a387a89bef113c32f4df588fe11dc38d4df38e2a11e438e4df196662dc26f7ca450e9937b60058444922b113c24048ff922a23fa6f5cdd50ea137a623285209bcf002c05c4de5924e2cc46474de3854e21fe496887e9bc3108421e4ddf8312185a6eec92911f724f447d492b8e861f22413c93f125a24ac52f481b8ede35dc00f8827126e206c3c4867b0cf2004a6edc6991bb3108430e4dd78d32197c23086149bab24ec4944dd38d261a5400d4dd1890616fa6e7c239046e0b226e6c3b91b97161c3d548db81ca0aa2410c01311b620826e4c7711b8f19b43c44dc58a5a27aa6e1c71508d61c6a6c5cd8b0dd937066478bd719f936fe3b787889b7b149c28e485b924a216c0cd4dbb95061d326dcc63f1b6f13e43b648c3925a230c2664db58c7e1d9a6d9c02b01d2018a6d8c84f104b24d4412801e9b5f056c0c94dad801602ba416c8db105a007a6d5c483088936a64a386ee9b4f002c27c80b69b4b1dcc29687869b4701ac4af4da18e9a24a4475c93d11d617fa6cfcb1b193524ee49e893b0f11367627c876a9b37327c3a64d998926178a53eca7d003d347e2bf8d1e9b2f044407381509b2b149c67e4d938c6a1d9a6c8c7f709321c6a6c7c583099936363778d8b8f122d744874d8988421852665c06705c12ed61b780eb15411ac63528bb48d5f1abc00c86b0807300e46654d878c46325a6c2ca770f52360e1d289aa9b031d0439e89be9aff1cf45174d7d802e00543594d7b893a156460b8b898a3a089445fc0eb07c72bac00d43e187c600841f042e985f204d464d83f3171222fa170c2e90e560b826bcc93f1aef150c3c54d75877235ce2c787aa9ae3091c0ff4d6f8e3e1c8c3a88d6d95ae0a9a6b5c56d0ad6006a6b4c5670ad2006a6b3c41308020b8a6b2c01700320e426b1c12307c935863a187d90ec9357e26884a89abb0af407a805e9ab70f2403a82e49ab30a241cf82c89aaf18ec641491b92361c926aac17f0c2d354e36883d70f91354613786d10e35353e316861c9a9b0f743e54d4b850e0a144d44cab88a6148262fc74118be32ac64d4d4989da281a6a3c0f5172535162698c269a871f3c3e383c51001241649a89049077007c037882b120e20ea6a0c0b7017200a403f4d3f850a2b12614c771185134f63b78c4c9a771dbc3c34d3984be1bd215cc2b90c3134de2798444916f24b445b4d3594da17ea476c92d11d9210649688409a671f743b44d31850a1e2c1778d2f927e222c165488f9156223a696c03118f134ae3bb87a89a5319741b74d27806e0352692c6e907ed348e14687329a431aec3304d1f8ef21d3468ecb330f4d344e68987aa9a37338c3c34d1996be1d3a68bc6bb0f513456681894a9a272ccc3a74c7b929231ea489c915122534461498732967b114433248bb91762cf41544d0f874a1ea2686c06b05f2326c1d5888d0595128e00084a29a1718bc38e48299052007a684ca6f0e99341e3b1841c9a0b24a4681c93d119a1402680c6bb0e312e8e5d185bc973f04d42de8b9f0ea933fe3eb8bfc91c723944714cfd8ee219b43c34cfb89ae1d4267cc0d318f133de33585fa95f72bec3254cf596be1e42679c67d0bf133c6035808899df04d44088c9a99db19a430b4ceb8f7e197a674c7750f15339e03384cc99cb0f543e44ce398fa24e2670ca690cfa29ba66fc78b02e633764a28b4b054d251e4a389491219336e36e865e99b32f5c3c54cd797ae1e9a66ac5bd0f16334e5ae88de99a30a141534ccf873a1bbc35d87c8994b138c6524ccd868201641a34ccb995a1cca664c1730bfd331e32c836e998b13743a64c8f8eee323a661c6690bf1328e26f8ca29983010c1554cbf87562f3465ec2c919772534445c92d111532e64a88cb7968612a265ac321016d32ce2708043196330943a94c7b8ef231ea657c4e106261d42446c8c511ca2232656c0010be532ae460893d123532a62688aba994f2aec5b84ca5862604d43a885bd173f2e7c4954c9b8e82326a408c8bf102223742de4ca3826a16f25cec7451739328656184cc993f133445acbc9124d201e25688b5100e24a43a84c9d917e204445984a8993701ac2664c9991661d040358811117e1332648cc910551325e12f86ee992b1aec38b4c938a4e179a648cbc910f5323e35e87a6991b128406a4c8b928e2044644c8b3095d2f0633586bd178217ea639c77718e5321e19382e6990b1ce4615cc2b0e99320e199876697e72fcc2fd4c8195b217ea63fc8b318fb204463dc8cb0a0131e6229852498ef1f4c3cd4c75855e21f643e8807187122a62f98732901f203c4544c738d7a1cf46264c718a7a12b4637cba70f1d31561428c5498db0a241654a6d94da23b2635c527098931a61cf82ca98cf1fac3cd4c658cea17e2443c887129220f2631c77118c319cc3c44c5f8efe)) (q (ReplayFast.packedGroup 6 0x27fa65bc529196d208e3a1882312f627b44f58995050e246443c887b118a24f44eb83cb135a326c4af833b1c161da2411c82312fa265c5048173050e31fe48c88e911663bd4254482398fe208a780c529050e32de65b88789047285c4bf899902e60a1c43c882311a22b1c2808ef58a4e1e6c33486009ddb3bd47764eaf91963aba776ce9b1dd93bfe59d8d5e9deb3a6c7708ef513f63bec4ca4ef59d363bd277ec33b0ed13bd67708ef51416265c77dc2871df33ac43d54ef59dca3bd44d389990f563bde2948cb89deb3b1c3d58edb14313b1e1438eb0810b3b1c0428ef38e861f2a70ec8ab1c39021674d80851ddb271c4e189d5138a14a42688ab91dd93bc675980be9ddb270c4e384d10e7a271475085291182237c4a584cd0b7a1eac3d380ff0472007c4268eeb0a06202640488ce9dd703fc06d80be810b3a6c77080851dda3bac777c73d13f53bae775873d09a22862776c73d14153bae39e8a1918ff14a463f84a89dd30ca43b340859dc23a6c04289a7132a26644cb852909a22ae44ca899909a214a446088df129613342de87ab1ca6019c09383a5131e3ba44c94ee18ef61e045054085810a27c2374c79b071629ea042c2871d361ba44c08a0d144a27fc466808490c30ecc41d408589a214a443088c111be252c26685bd0f56394c033812701fe0ecc1d289b313ba3adc3a28323083a0c24042876705c2094430f819703791ba61438e9b0dd23b844c688cd12fe134429488c111be252c26685bd0f56394c0338127074a25d44bc8ee98e8a0c8c20e82e105ca08f4773c297034d3b867708ee589a2283a771ceb11ca53b8674d8edb14322d5c4ed8ea91182252c2668e5300ce26c43a2832305ca3b7e14b829900053b76334879a9db714a476cc2871daf20ac76ac8cf0a013b4e09b8ed1903e214a374ce9b141627f44be8a090dd20bb41788309135e25843a28ecf89f21da2374cb5713b205cc2688ea910c2230446f894b099a394c3d587a700ce26bc1da83b30e8a0c8c402876705c222c430f81970376094420e8127169216fc22b86e909113b3629d84a89d8f28ac52289cb1d8a1ce4763897b132a3b2e1858eac9d93310c3a84ec7933a0a1c7638a0f0a52286c39c89830c4a309a763c73913fa27fc4be88cd0c4a24a46624ec58f022802761c9991d8315f44cb4ebf93da3af62be89ea9d771ce42948c269d73213c09b4eb78a5216f400f8853026e036c0708503095a22dc4674eb596d62c4a5abc3a5127a2d5c3d54d058c4a14a46828cc49d6721245394eb190562532757c5290a013ab63a88eab92523aa614388cc9d4f16f429d8a929d4b3a94188830712e53a964bc830b13253a8e75182ff0616263a751c97305ea25d2750c77b0ef2271274fc77b1b053a6e74d8e9d8b0616244fe4e9b943215f45054e5585120b226c1cd831ca93a660f686629d2f28542968a069d2b11dc2224e93873e0fc2748c9790c46278a747c1fb17693a363a8874f148e1894745c4d712fd3a2650a8a3912da04c62de85bb026204ae0958e87890a2a4a742c429085e1c5a741ce8312ea0c544ac4e8386020bfc4aa4e81936e19cc4d94e7f8e9a1cdc39d89be9cfb28642968a0a9cf72894312898c9cf3045c0a84e77884a186a73ac247049605aa739c1fb1ba61982738cdd30cbd39be012847b0cce08640fe4e6d8eea1dc44e64e6b8c4a2e7a734c7390e99399e090807c9ccb1dcc3b88a029cc73954730ce531369397e1d283b11355360e3d58e531b05395e72b8e5d946e19cc5124e5b9ca626e464789b69cb3047406a4e578bf2289272ac9c1179a26a271fce3f146219cc50f4e538e7e0ec43d54e5188fe1b7401085a49c9f17c42d1c2910e65167e2d180230b3d393637f87070cbd392e3ba876f13a9392609080789c8f107c21f4e299c6e38a2722c12100fd390e311862714412dee30f8b7a9c8339044ba82f912a9390618782f712b138fe336867d143938f64c489d1134638945104e3b99d21e2433e8a0d0a5a27fa71cc9b31c1a263a71bc4d709b6258a71ace2f0f1138ce26180f7097938c6149849f0e6538be3b98775138938b610986609c5701640594c7180020a4c6384e29942a13644b64e279332135c4d14e258eea19f47068ba90f11388e32f82190d71388630d891f82b6247a707c62714c538360b98b1298e3014c608c2bd129308840c8493d850e24de181893582e60a9a496c39f05ee0fc2492c4ed124718cc3b542198cbe08643334921826a0c3c1fc491f842a063a48ecb8b07e1246e1428e0e920f134463848e58fde304244fc23b1c19004e44f8012803f241c00f481f920e207a145c9250515232649288c890af249442b4839924a20e241ac9251069205e492881690d724dc4354833926e20ca434c93510d1216649a8858905724b441548cd927a246a465c93d1199224e49e889291572524465489991562262422c8ab1089234647288d0918b2394462472592461c9243cc9210e4920ae48e87249047247c392428b90f20a2a00fc82b003d004e4118012903b2074009481f903e004a70fc47100352c0e2f88b029c3b1dfc2804bc18eee2f02583c2f3160d34363a08d0c997f1cfc65f4e1b94be285201cc0370071347e39b8d1e9a5b12846964cb3861a32ca67cc4a119f130263f68c0894a31d2c5284dcd8e7e37326bac73f1ae9) (ReplayFast.packedGroup 6 0x2d5e042834b16ae1dec3bf898d148627ec51b85591ea61e6c76d8a410d2e0c0c4178a2496af02147ac8b5714593d9615480dd06b1242648486e10d893d8e424886b03ce3d7e060835c9eaf0d740f38ed990d629ca748c5ed0d36186a730c42309892f0678b8ba496af0d2c5ab898d13f6290424e855906161e6c5c48225105e289460586971eae0e425abcbc116ad35ee33f84850dd919d63618674978312742ac8ed91af60c2c18189e51cc22e246058c090af6288451c81731c862f026bdced90ab21e6c7af8e910af635ea748ced906961eac1d28e911ec620bc6058c7f181228746478a1e905f05cc312882f16253d8e7308c09191e28e2748c5590f360894334849d13ca0e445c480eb01ea148c26084c508f6133c70a87510d2e1a4449489dd1d222e547b0c1730bf93d7e2ac849d050e13f44a68f1710fe3d7c4f28b13181605cc5104ed98ab21e6c24e8287069626245c48ed9129a3d7c7528f5187162d24575846f0a463d442624ed98ab212745c4857b0f560e944bc8c7f18123b644c24f5f90fe2e1c1548751007a133c2604f59810a3d645164f1792a6203c4a58893129a21fc14383a51e2d3d762de85bf08b2004c46c854c9eb30d2c7ac8f5313f53d667ac8b5792f6160c5ab4f1984662df25c4c79b1712147a5abc28709fa2d5c4f78c0b13ae0e941818f190f552d5e0b98b5713ae30244fa8623178227cc7adcc030dd13d661a58f529eaf03ac07a8523098a3d5623d8e149e973d2c1ac4f538ab21e6c112849d1af63d3c07a801b15d6148c7a8c02b1cb13d3e24e85591e9b13b42604f4b9132254a7a4c53f0a76200a7a3c30b1e8b0a1c77a4f4386122cfe0218b3f1e813c763b48f1d13bd3d0626f8c329a270e941888d129e7f004c4814f3d8c7228f268ecd1d0e9d3cee62781b707e13ce618587509e67097c1f84ef582de0a9a770c19d03793b2e12f89209d6f1a5c75b8d6b0f353ade35685ed042e1984332847d181d02167708e9b010a3bd476589f91412285c4d2898b148614a426882871d621eac72983b507660e944de89e71e5228fc1858751125224c459d88e3095a010c75b4f298c662c9a765cee11e5229147998a41131a3b2c4d34f33933a3b8474d8f29148a3ccc7978a01141e0a1c7708eb11dc21e9c35d8a27191e28ac4f8898314520c2c29486a10e261d4424189311e6f238c2dd4f33933a187c1438f371e663cd450a4f378c3e281c79acc430e993cce1438eb10c3e1eac1da83b3074a28ac4f8874d0a5224c465988e31d6d3ca67948a2e9e6312b448c88b29e533a6c77086331e5226544cc899709a214a465c87ab1ca60e944c78b2713253cbe2f686970f3618542368f2d81f215c2794ce9b1dc23ca2795ceb10f4d3ca61438eb10f56394c1d289b5164e277a793cb1b0f4d3bd677a8a2c9e4b2e947048f23901e254a77aca2f133a3bd45074f21874a3be278fc25f06060fc278ec33b12cd3c6e19d876c9deb3a6c77a4b278e8a2c9a77acee11de93c664a6894b12a621fc449880f1e2f0aa41ac8e0907e6036c07e80c1009220d44254f1387620b2a77ac2871e260e9477a4f15993626e2789c287119a252c78989df18fe289a789cc8f14522d8c4ef4f118c4e1af468f4f0f89ae3b22786c4ef08793c1633888029d9f135c5074085810a286a468c7450ed1095612a86f2810b167c1a58085094a3a6c77088d11e0a282450b89a5147e262c52184d71d1a05cc5ab8ece8ceb17ec539867510053c1674d8ee11e0a269c4b989a3132e389c312874d1252249c46588cd16621eac785c34f0a0d3c1674d8ee11e093c261da83b315253c161438919124e3c145208e8d13193c1678289829e0f1cbc1724f05850e23344a587ab074a24644938e8d13ca39846478b6314713a361858e8c9d9f24a44938931172e232c5e48b3111c6133476787aa9cc331fc51948d19d3628044688e6113393bf63a28efc9e070a247584e61899e3b841438a0f09b23c0c4c688cd12961eac73083a51d853c0e51782871dc22d5c7618eb11cc33b847304ec38e8a1da4191832912b9234677088d11d853c063a284f11dfb0ca43b448d191a2267276ec06705c92346770828711a226344c588cd12961eac1d2897918fe26145b18ed9991e261a468cee111a23b7476c4ef59d622e9276ec28712322334474887b12961eac76e4eed89e23bf2468c173050e1294770891910f223a446e887b118a234449e84cd1d9e140476eca43127a27a40b985271dba26fc1788b129dcb20d440e4edd8e8a0c8c3b3861f1dba17ea767c10b0766007c41b88531dca140c2de80bd1d9d3b96143852f055a2c4c18480489db728dc63f89e89d9f04dc1848b129d8728644bf899916ae0a1c4ed88cd12963b0c72989b09d871d141918d0589da1da263fc6e9104715ac5a44085810a0e747768823139527fe1948ece9047208c75f89ff1d8a31fa4ffca0d0afa27fa63fcec31dca0a1c682857d12fa31fc5044d05850e285c4bf8c7f82e631fa411cec5104629146828a2113023b2c4cd4d05948a34144bd89951d9627da705c30b1d9134167058edb12e6268c68289969d5f3abc4944edb9db625f47658a069c1725fc50a8ecb1331208e4118e0b13de13445064e0b899e1d0c772897b13da265426c828712be1da419d891913ae21ec49e4823904627bc506899b1e02))) (q (q (ReplayFast.packedGroup 6 0x2e5c4498b3119d235dc1ac87ab0a82161c7e148f791ee260a7e5c94311c616f2108c3b3076a135c3a8892916ba2e5c6748d770f122c4c2a08211152523de5b5834b010a392c47b8fcb13e20ec418489b5074a13b47614fdb80920ab27ecc6890d0a27bc4fa8fd58c5a2c9a7e5c0850696392c5b588f7061628aa770c5ed0c353ace0b782ac9c7327dc24e8a211f9617b402b804f097a1984001842503e2006a468c32311a123de77088f71d661364143887f055200f426783a507623d7c24e84c31d86108c71c4f5f9d8626b247bc4fd1d663d7c314c28710fe0aa401f8e0d1e8a218c3a583b3076a3f544a08939128623fc44888e31fb22a4c1d283b307620ed42a085bd0b7620b40438e8710ba21dc47b86289fb30ecc1da82870f4a29cc4018f630cf219227eac28710fe00fc7a283b3076a33a47e8c54115253d7e43f828705523f544a188e31ebe0ecc1da887f050e3f441544fd590fe0a1c7e7c2a91e8a33a46bb8541103e3f3a759c93f1d653f3649f8fc69dc30a1c7e6893f10fe0aa401e8e0d1286238c49c8b3111222e1c4318ee109ae3f527ebc4230c393f5626789f7144212747e9c42309853f4600f8fcf906e0122770c28705523b847afc54301c2160c2de4ee18ea2383414382a91e8a13f477085411ebd3b861d883a507660ed4143801f105a29cc429885d10ee23dc7b185830b7a323c09b80870c5309943148ee09f9b33a46bb85411d6621fc7af4fcb93ee12742604fc987660ed45394fc799d215046bb8f5f87660ed47e34eb399d215043c48d7709fa22541d983b5050e3acc539880304163d7a7e3cf4515253f160ce81ba9f873d1440f884d01813f067a38fbf95ae1d425b5c08516d63eb450c4b6b810a0d2c7258b6b1f6a283a7dec10509993eee42388189f670a1c00f8825109a3ecc67487890a8a151c40c8b259e8a082c592887a9f670a1c49f893910fe22447d983589f6b14f46748bd197a224e27d9cf6901813ec602284ac9d5714f460e8ce896d70d2c0428e4b076a0ec41d98eab1f6225fc4d88b6b0612258c4d882870696392c7d98a0d1f5e15142a38fb71f6a1e227dccce91f6f20ac49f4b6b850e3edc4b1804316d60aa27dbc97f1f6628347068b4b128a33a43c485450a8e3ed63448a929f671d147be4fb18a7a3ebe6748f8f9f1e24e27d6c53d19d23eae49f8fa7916e357a7d2cec312b13aae1d283b3076a0e743c1834b1d5625fc4c489790a7a1374674893f12862e1c471875118620bb47d34eab894a3e9450a830b1d56386a7d4c1e706b93e9e2c185bd024e1074412821d109e0e6406c81369f4b14f4674893f116e3dec2544fa389ba1d42042c08513393d462ac879b093a3d445c44fa19d0e16ea7cfc99f0d7a2682790c4dd1e4102160428a0e9ef33ac43d44ee98e8a3ba25bec303074a1dec143887b172e224459888a306b20d5c3d487ab07e6042411980db16f93ab675689269db7284c35e8a109d5b1dec48c4085810a28b25abcf491e8121862f68616854b05840fe4259876a2182042cb57010a09643bd8a2e84b30a1c152898d04b20c0c7bc89e884b33ab44c6828709fa3de44f484d104b23da47a28eda9efb13e47be4edb850e20ac48c8895114a22cc1ac8f6f1db50966268828710f6220c5cb88911686228c1ac8f6f07e60fc406d82591db73b6c0604ead89a23ab27cec9e9073e26fa756c98d050e3ab44b880431f3a27a41d083a30552220c5cb8b43114612b4490853f0a76209412c88189f3b302c512817316d60aaa756c98d1d5a29041438f7913d20e7c4df89ff8e8a27fa7cdc8bb09593de64c68c0b180a289433481731ef23e6648c88e90bf53e1606083589d5b0c2c7564edb909a3b3440f42a5854a3b6c7c289891d4a302c4c084dd050e30244c38f978c423cd27c2cedb054a0c2c18189e5050e160c7588f850f4d3e562668f91919a23027c2c38b1812301451c8a7b0d7a28ca7bdc4a514893b6e1528edb1f0a3dea753c4dd1b6204dc7534f859f0a3e427c9c0bb0a3d3e36117823703753e160b98ead1f093e2e26e875112522cec7904f85981628827bdc9891d5b13747564f6b94e63d242554f2194e63d242544edb854a3b6c2c18f209e572e1c44a4f219d8e0a1c3d583b507660e944f284dd0ea224a44988b9711c63da47a28ea71b62308409b4edb850e13f44c4897909ba0e9476d87510f521eac4948587172e224c7b483591e320d5a152cf211ed60bc418183091f160a1c7908f2b054a30147c28f7b1e63246447442a582e60a947c2879b09a2149c7984f2b8b063caa7bdc6691ef53e2e7c689aa9ed73dac7908f8b1f232c4c43d8f8f850e24627c6c95d09f23b0a7c5c1731f163e146024f8b9d8e160c7c5486f818221bc0f34f8b8f563e261d289de9f0f0aa44418b431e813e161c58c0b181229ec7c1ca1f0d7a28727c0c9e10d7a278a7b5c5831ed53dfe19d832312b13df631987649ef717ec7bcc623181228a27bbc1730c4617ea790c5831e413dd60218e0917360aa27b6c5f103e21982790c2871ed63db479089789db7254c40783a509fa3dbc76d4f6d9812261c35e8f6c9ee721a40f34f7180da0b2a7b7c12d07e53b6e4a6887f1ed23b6a7b6cf5b13093dae76387a69ed30a1c7b3c04505513d66143882a9db7254c407894b11260a1c1d2835906ae0fc406082291d65) (ReplayFast.packedGroup 6 0x213c4568137001e1222108c21119f62532108c2590ef608445d250118a7a3e8c807cb5f19d1403630d891f0cc93ec629f8fb0a00f12847f9c2990e65096678782589e2f16f42dd80ff026e12147684f0f8ef63b1a746c3a51c11382e3bd83031e2d096612c8f0f142e28548038e9b142e25fc3bd82871c16156424e830b099e29447f98e8ca0170a5c804c5f10e65401e50a897f06161dec14380850f560e944ed87ed1426189c802cc430e9d3c3e7878a2aa007232c2835001823a00ea787cf0f13053ffe08e85229ffb16f47fdcdb1026d3c3e185877b050e3c3a7fcc1a505c53fde074802b00b93fd644988a29fe70a1c4948b971d3612742ac84c11fdb00f415448db850e236a12cc2591fda28527f8c9291fdf1dec7544fed92fe27b47cac77b1e330a1c2698e0a8c530a1c1ac835702123c6212cc0850c52160c4c1877b0f560e941d983b504b20c247ca89f913ee275c2718c311f8224a45cb8fe914e6200c22b8b489f2b0c243bd87ab07660ed426f804314e63d247a28f7b91063d1e5a184ae84b31dec3d583a507660ed4143825913f227dc4eb830b0fda27d43138e19003e24a44988853172e238c5228f4711b604dc74385be84b31dec3d58e53050e3dec12c8f949f4311744014ea790d6079a314c287010a3a9c2c18629131225ec18684dd1e8730c40218e8992522e5c15446298ef61eac1d283b3076a0c2431489f913ee275c2718c311f821fb4494893113ea2e5c4718fe91f4118a63bd87ab074a0ecc1da82870c5228fc4f287ed1f923a240b78f429d13137c0408e8911c222dc5ab4feb8d2e186a7f4c287007d3f9e1438f748c53137c6188fc10c513a9e4c1858313e23dec7538a2a9fcb0d747ecc1e30cc13a9e3bd87ab074a0ecc1da8fc11fb23ce449888e31d4d3f66185875115ae3da27e0c30b1f81082e3c4820b06ad3c4e1448f129f9b0e947b24085810a26727e3c0c106b53e9e2778a4e9ecb04d41f94f219f4e25325b5c259099918a64948b3b1e41082629e84a8810b021410486291cfa33a449c834b1c96282c4558e9b0a0118a6104834b010a392c314897f16d625f2413cbd719d118a6314830906160bc41048287069602147258f6513fa26c450a89631e02209a7b2c62906120bc41048287069602147258fc71eca3aac4d78f0112c13d96314830b010a0824143834b1c963d927e3c2870696392c7dc8dc58a7a37127b2ce971f7118a61048287010a0d2c725862912fe25f4755c52d1f7118a63148a0e9a9313043968616904f27b42998fb88c5308241a580851c9618a45e88f65050e3f7477c4629904e0ec41d28eab0e9618a45a5894519d214b44d789d90e8a0c8c6a487688c53209c7558b6b0c513ae62de882501c23ae2314c3a5076226bc4ec8fcd0e8a3c0419189610ed2133c3144eab9d562dae2968ce916d624e2794c0f301713aae5038eab127e33ee5c38cfa9d573f1c5a5893319f5209e143882717a227ac29e8ce91272224459883570f521eac11985871f652f46296857f19d2297e5eb87aa904f0ec41d2882714be27ac4d689d70a5a33a449f887f1c1a3ca44f74a5f850e14f4674893f127221fc45582a914be010c29e8ce9127e22dc1d283b1135e12a43a284cf1e39209e5e889eb13ee14b44138ce897a314f47558ce909ba24e45038b6b9156297e2bf8500820b04140604209841228ba47bc1071f8508261048a0e91af0a1c674878908ba2c942a480df01ca0d64154887f112915262a4881f11ad08265b584fd050e02141a58e4b11ee297c4bd820905da160c3d5894d129621fc5c38b5d112633a46bb878906b20d5c29385410176078c105881d106a215c5e889891fb2255417989750e8a34127ecc49d09e21da426087270e561d147f24bd1861a2f44761c4d70e992f461058049055a17dc0bc4209850e3d942c187ab129a252c43f8b5d11262c4c674835906ae08242a0881d1042207c42b8871109a05e40608c63003b00740f34a5f850e0d2c7258a5f17a20bb4178830b06060c242c187ab129a252c43f8bcb11260d641ab8b5d03c602ec24e84fd050e0d2c7258ce91aee1e24293854104163f647f187691d861304393872b12b23f9601e804f182e148c156800308f605b42d2816b004206aa7f1c4cf1f7b207c4268fbc9fb3127427e881d103e20d44268fbd099e293c51081731fb52f4652f849d09fa2f447afcf65050e33a43c485270a822c942c187ab129a252c4a8887f1126238c154835906ae00f426084cf100620847e188af10e2007407e81e70cda3d7a7b2c2871ec93f3e2718c309ebf12242df4a5f89fa0a1c52f8fcf05e20c0c18489ad13ae160c5d2894d12962f2c5ae889319d235dc3c483590a823f6440c88471f7a133c7af4fbd9f7a03027e7c2871f9e26b47f18f659aee24fc49c887f11223d927f1c4fd050e160c3d5894d129621fc4458b5d11260b2c6748359020a15047e14fcf8e8a13f41438fcf1fbe3f743d5894d1e2e21fc4eb8e0d064627bc7f0c6330ecd3f7e6bb8ba9007d3f762c382871fba24e44488b3106b20d5c78c87a89fbb161c1438ce90f1215045928803104229cc4808fdd0f5225344a5887f11263f0c1ac4fdd850e1b0c11986c106ae1a2c44a887f1c192c961438b249f9f0a1c5d2894d129621fc5ae8fce94bf13f44fb830b14be0a1c494892716ba)) (q (ReplayFast.packedGroup 6 0x41463f38563098e13042f5872908561d9275ac7e70ef60a1c832905e96fb41743bd82871f1241d475a8b7d1476279c1d2830320a12df62798b7d0fce15ec1a590830ef60a1c2c7858913b20e941818f33114a228c450887f11262cc41548f4506b241a43d480dd14e61af47b14b7d850e278c84284f709d225ac4fa8e3b0b122df2842c7e70af60d2c83c90838aa61794840c79b01e241fe11283909d6b3ad4516507b893a153c2604eb5945213cc3fa877b11a2239483d82f10fea23444728eb4a0fb188c67b507b9366419431189b70d7a19ac67b88f911d13ad62bd877b050e162483d8eb10ef60a1c53b86bd20fa05cc75a507da0ca287283dc9af0aa630142f0846b169141e62c48a04a0eb41d451489df20ab0c0c82a5075a0ba3e245149075145933de0b98cf6a0ef26dc64d8968a0eb1fd44728a1b02e6188c8329071129a23b42fd90738cd6289a838cc8f144d41be2748768a0bb41744c1506d98b62ecc647506b807a12ba82fd05f130941468288f32a0d31dec1d990678d821ea25b3c6ab16cd3cee829877b13c60e9468987ab129a254c43f8f3aa0cb1ba4831c3891ad14176514905d1455418624380131161417e466894b191d4176143830b1d5a4122472c38b11c9416e02184d5095d416661689f0a0af14c425450558ef60e947998f230f55414e185830313c9414645288a3114221fc44981b996623d141ac81b906ad413e79c858909a6281482589f497cf139c5f34f3b901e3cea826c4e72097153c24e8a4e9e7728e479d89e2a093189c3a75047861e3f32822d0431aee20642a086830f0d3fe614b8ff8a0871a143c4504180d6255a81fc53d1abd40f6187813507ed40e6414883900df01bc266503782e217ea816cff709893e267c4899ca057188c33e8789127e40964768f609fc7334c2e04fdf9f9633a25fbc4ed0c66108c5fb8618902f205c40e4fdd901e239a7edc0bb0a493ed6143877f12313e2600e8a2e9ebf04cc07285bc91d705cc4754ea7893a15642604db1893a15645274d359b6204e25e8c87f05512dae1438e3b076215142a38f091d66129c5b54bc189f2248a44bc82110e20a1c44b48f78ef62d2c4a2883599d21e242a285471a69007600e8a0e842317b424e84c10e66013c7ff41b98f5204241198a730d7a3a9a042cb5d111100764c1902504221dec04281b911ee00743f98fb50ef62f444eb83031781007600e85830ef60a1c3d5894d129621fc5ae889319d235dc3c4820b0a8214f4334881d13ea20d4336867d13e627bc2f68eb902da3f6a75cc6330c2d00763bd8bd1003a3ae43d54ba9975233a275cc3090ef60a1c7ef8bd11fb9007618482871fbe25344a5887f16ba224c71d8f4519d21e241ac835713ea150433688211f8621c400e48f7850e0ed41d983a511ee275c29e8ce9127e250c45b887f11c638ec26884ad0b063ae271dc309184123de3f988f69c172ea415448f791ee3526815893e91ef1dec6748d770f12150429e8d3513e9225e47b8fa8837340943c18211010a06e43fe8583112d2dee24e8e9a912f12943bd8287112e3e245e887ab129a252c705887f16ba25744ec8ce909e212742938f5f09820bb4178803d13560ab43a281730ed618b44ee4897894a1dec1848f8917a21eac4a58e0b16ba276424e8f5e8373160c0dc425b84b61a1437745b58c3e3cdc3b541b9a04a08443bd8287010a0d2c0dc85b5112e2dec6a4894d1296222c5ae889319d235dc71a8e3b0a8214b43428819108e40dc1ac81051fc640b44d750378a5a0ec44d78fe38e8a24926a4c8970ef61eac81281b9050e3edc3bd834b19d235dc71a85411a6b1a147844b7b8ef63dfc19d83b117a2258244bc08504221fcc51445b58fe61dec14383090b6a389444b8eb106121dec7298f37206d299e6748cd30b75225e3f9877b050e0d2c3b0875f0646225c4a6894b10fe2d741548b1319d238d471d803d02da149c3348d48912f1dec7298e5b135e26cc2f6852d19d224fc43f8b1302da299a2dac77b061228145e883b113721d1419190368373084404287f3204a13f424e88971a6a25344a5894f10fe2f2c5ae8893122628a481c877b0f121a143368ce90a82149c6bb849d09fa0a1c5bd8f5f06b20d5c7f184c1007a0ab40dc81b509fa40ec37985b51f7940ee36081e7104221c25bdc3b116f540e63bd82ed1efe0ec47af4f378e8a26d269ac77b1ca63dfc3f98a290f562dee1d983b50ef613b44da8745104a248c5bd8a1b02e619f469a8f36a04723b42fd4f3799d235dc3c485410d12206244bc77b050e3ac427e8211010a1fcc812877b1ca61eac26c8f371372323c44b887f20713cde3a28323061240da44bc3091e8a0a1c1d983b50ef63f7c7e48e8720463d8c2a08f37112d40e61d983b50ef60a1c1848fdf127e33a43c488250a821a1440c503789da248c51490359c4a286a819c3051fcd40c68178978a04b08440429025145940be1d2877b1df540963f48f0f204940b617882caa0571dec7ac50298cbe409e3c9851ca04b1dec7c48ba4a0470c247f48f45100540861d28f1ea03f0e943d5501d8846110a80dc2cb1379406672c85229d670a1c7595017807a3d3280ac4ed149d404e2ac8a2c9fff0a5c0014cfb9ffe1472427c68f0c2908461088a2a84b3085c3304211941e084409bc30b1305003e2dd85bd104a) (q (ReplayFast.packedGroup 6 0x3e2441788c913f2275c47289ee91930c2c41783a507620e7427f8f89069624044de89e70fee23244b7814d0642107410e83990aca015c2f585e520f602cc24880750b4d2326185882f1446020400688c892031fac2b1879b16c61a844ee48d784ee1c62464c499164121ae35d87a7106b400c4a544ff807e260a272c4e11e85129e26984cc855b18844c04211927e2e1c26987508373134c3a641b582ea17ea084c4cd116a1d4201fcb7d1f1200fc27f8109036a13cc3bd8f8f03720c0c178830904221dec1438ce9208615142a388030b1e29cc75890688423129c4f88f3709ca277a0dcc77b050e06e4108883510f60ab241acce90a662322156c21119d2151c2a285331a9108ce0b68cec84231dec14385a910d606e649f893910fe22440dc41b589e6042471e810909fe20d43bd902b074a0ec418482ed0f4a15ec3bd8287094e08cc2da8901127e250443f89130b12235c83d854f007a0ab40da8d8d0de619b424182110fea1782480c3b1074a08cc2bd877b19d21e2482185270d0619b4784853911ae08443fa903084230e944ee8e5f13c21d14108483589fe0e941d88109050e08cc41a893f10fe0aa401e907b0b12235e4ec80bd135d13963fa8eec894f25743fa8fa48467275c05e89ac821313fc253823309ee13a44b589f506120422119c57b0ef6235c08483030612278c4b587f5029a17942938fae82131dec1438fb70ef60a1c67487890a8a151c592882110062404272868b1c1a21ec4488b3106ae0d643d48109046629ca272c77b050e20ac3bd8895129a139246bc9f511ae0c0c18482f113c625ac4dc87f51e01235e3bd82870b523edc435c77b0b12235a253c4f3094d13fe27984fe908b211446344ff8ef63bec43584fe9c7324fc46dc8ed1eed21ae1d8886b20aa3cdc1848f1d0fea277a435c3b3076a1dec1438835127e24e443f889111562cc41548f45191e29cc43581e706ba0374401905f1ec520d63bd87890cda1a0c67490431e120ecc1da877b050e236c06f887b11223d5a27fc77b1df6129e1d883a51372278c05ec7f511a100fe5be8f89007e02f425384ff0b123acc25388351c7224e446486469c73129c71c8835850e20d449f887f09ce27dc77cce3b16d520d641a864789ce27da27fc6470b1202f4253877b0b1e3e3c503877b050e33a43c490430d0619f451084ff0a8e207c401884d14e641a44a588931f0938e63bd85a919d21e2446b86830a8e232443d8d498b1e1dec1438fb31f863d2c83448c98ef60a1c4488b3106b241a40848fb28c8f02f42538d490c8d225e33e86ec8c8f1dec6748789208619f444b86471441225e7de8a068c8f232427fd04b13ed129e3bd828706164124494892716ba2e5c4498b3119d21e24821906911b61a0c33684a706ae40ec3d444a791b60a1c3bd8819112e21a427f8fa8817b1dec1438a39061620bc05e84cf1e723f04494892716ba2e5c4498b3119d21e2446d845d1042240434584a709cb0d5c32387a8894f24a45ae8ce90ef61e2422e8b970616236c78440bd94720c2c4178a1f017a2d2c499904e817b1dec05e8f1913e902f61858287055200f483d9078807f2df43bd82871f12139401f84cf1c723be425380bd1d670c245b5c4f512d902f605e84e716d5129e3bd830b209202f42534e398ef628e41858f391f8224a44938b5d172e2cc467487890f56236c47bc45d1e1113963bd905309ca415405e89e52092129e4938b31094e1eaa272cf3b1471129e7a2877b209224a45ae8ce90f12236c3418f08807f3e245be8a290ef60a1c01f830b061225b40a68ef9007e0c2c184896d0ef6129c43d8b4b11ee2cc44a287a7191e33a43c490430d7628cc29386690cfa3ef471c8a06894f00fc18584e51c7a27da037c4a700dd38f63bd82871f6e20d63bd88349193151c2a28f0889cb00fc185830912da0bb414385a9094a38f450383b3076a1dec41488c91d6600f4059806709ca13344608b5d19d2410c7de4eb38ef60a1c7598fb91f7b14dc29c8f089c7b0c2c83d803d055a05cc8258a20807f1dec14380bd05523d1401f8b6b0f5625344a58bcb170e2d74449904919d20d644fb85470a8a129c2998fbc96d72dac3bd8ff1209227dc2998ce319d12dae1d98f450ef62dac4a6894b170e2d74449904919d21e244fb85470a8a19b444b4b6b8ef6323c1d983b51e8a0a1c7e48e3d118224a482489f71ed22dac7b18ce91d6b22644a24e3d850e2d744498ce911b63d8a05ec77b050e0d2c43d8b4b11222cc44a289330f561e9c6478ce90f12410c82486bb146619a43418e3d0bda3c2406f8fe4807f1dec14382a9007a41ec77c8287055200f41a5803f129a252c5c38b5d209233a471e852717c900fe1d98f45050e0aa4252877b191e00fc75a8fc9106621ac0f380bd06ba20ac44a40bd817a012275acf45050e281c75a904911b6403a01fc77b191e3d14143803f1d6a417449c88ab1e12417e29b8500a0bb0a1c01f83b3076a3d14674853715253ad61d983b50ef6281c8248fc91252224c7b14b7d9f1241745be898b130e3ad4279857b0fce0d2c82f90830b1225f282fc57b0fce1dec143906511a226144ba86bd07621ea44a6888b20be0b2c1798955029a17942c4855312f9417e3f388d112ea15ec2c4806b12fa25542a99031829a1792610c30518413ad64c38eb52061) (ReplayFast.packedGroup 6 0x9fa8b5c0eb01a945a62b18c66a2cf0e346b55165842a07f28b1c4dd095945866218a68a2bf0a24466515d81e605426b6c2f50e760a146b6874ea2b725348acc8ed0bf1455e26e84a8a2ab160c2688d0ca2a7163c1d787aea2a3160c2dd514f8faa1e6a081c069099a040c04450658fde41928a6c31f05c1452e31c914989e61d928a3c4f3219d451631d876c9a931fd46a44ce18e7233825d4cba91625450e3e987c8a283046403c513ba27644fe4948b9518b544f62c48c8e8df71bec2f3513b8c421d5289cc62511d71d544758928a26f05d4157513580ce0baa6e8cdd1087d44ce034858b099943a687481a6a26308f420e50e9849643a2897c589099944b609a8088a2571c7c3c28c26a25314f47a051278e461e9a892c4e90fb61da2891c3af152537f63bc8dfca2431f4c3e5511f8afa13326c7c73d1b1d447628e911b88fe197a88cc6d30b361f3a88bc10102061eaa88ac7cf0dfe1f2a889c93f22232e1c887c4d316e144361908078917b203c45e510b8492069a884c24b034d363612f8d8ca20f0fc43c4910596ba228a881c7750f1144063b8878aa1fb1f8487e50ff828a178a87ec3cb0f9108ae11a822b07e13fae2f68feaa1f7011c25746eb8dd60fe287cc4d5193543de29987730f1532a629e8ca8a1eb14cc25650f3854e083610683f0a1e31b2440050ef8a7a4242876c1f906dd43ae5ad88a2a1d3090c33050e7849a0f9a872c1f907ae0dba871c3ab050a0bbc4a6895310fe222c40782a7059243860d883f094bf1dbc299858914be42427b8c741050a0bbc1d48f70a1bf2dc45c183f290b7216c41450dd8d7a34aa86dca8316e143665af8b7ea1af01ac6984f87808614f47c350d58c760cfa45dc04309aa22ec61950d38ed21d9431a833e993313546198589193143465ad88c0a19f1fcc31c876ca19b382c3c443b98a4e1e2a086c73f07720b2c08687aaa1971a1c7b050c9850a23327a3c24303fd21e67a38878a18f1564862c49d0989430e02184e1095d43064668889158942fe2a28786a17b053419b80b896a72d4c15450bb87f60af2808c2f5202142e65af8fa2a16f1f743e450b5880a1792859c7290f8d42c603684cca15f167428e50458eea411267bc62319ed42b6120827c9edf0e8c7b750ab8ef60ed46e544e5861a1392854c4d30959429e3ea87c6a14b116425450a387e6038c07084ac86cf0d9c0fe50a184ae373c377509f8b261f2a84ec1a3078e0b8284dc175054d42661db8dcf15fd425e0fc8660a12b0eac1644d0f8ef6343a849c77d119942463b7878a9f3305cc7cc4c818c4a05cc640874ea11f165c56d508d9f6e1e2a845c7f51731422619e8768a10f049c842c5e70eba178a841c25f1259324626a80431922326a83cc4d51a1941d60b9862304be408c45283f0a0bf1d04562505d817202d40898152a0ab134409a8c3320a72eec2de5051878a1f743e5504f8c7e1daa825c4d119362b0c7a0504988f6148a81dc157029e172c08a87caa06302bc801c11702a5387e1118e1e9fcb1a6c34c801a9fab005c00a86b69f9318e42234fc3871a0e3c00d4b118f360e341c78b1097bf1e6c30b80f917bd3ece1bf83811f653f0644787249f6735ac00d846f0f353ebe7a985590f360dfc1c0846f00353ea626a8043117612ba7d2c49908893e56395836f042e0e6a7c7c21706dd3e1608885e29eef062c30b4f6384be189c3794d2f87560a146978dbe9eaf252c5ae8a749e97188c35e85f91e63361c5ca890e99ef3cc467b4c199832251c6c34f438ac61e6c1128f43003611ac2f085eb08223d1608b814e9e8703c407a90509e773cc42fc4f3983163c7634d8699057a3c6607a801a9df70f7403c4ef98d121e2271ec31d05c533b6165823505992f4e3f98fd496fb130426180f916d92dae00584429193183c30884728c8f18943a742119f1208445e98b6b050e3c64323421189fe3e241a588c90f060e4c3fb83b1073a0844676882f16fa26ea676c21109fe3e241a588c90f060e4c3fb83b1073a26cc5becced16fa3bea676c211069623243c18ef90725084627f8f89069623243c183930fee0ec41ce8e3d042226ec5be896c84232324676830b06961e0c108839299db0c2c71e88c907620e7427f8f8906961e0c1c987f7050e1264676893f10fe2c4c154816d007a3c744d6895f0642053420e85eb043a03e41cc4f1d8c5e108c263861d0aca1ac278cc0431c76220c5a184cf095d08461088ced9f1213fc3fb849919d2149c2f5814d19d93bee4b68965105f0c2c4174ef99f1213fc4648ef91df6149c49f8ce89df70c2443f8b871c1a288426d87509df3126418487f70ef617842bd8ef910f62d2c598894512661e9c3c486bb0cd21c4c30f8e1914553be61848e0d14353ace13b8ead8aca158400d4e3d9f1213fc0408ced801a12643178444919313fc7c48ced1191352627488d099db13cc1d289df0fe20ec446889b4919313fc1438f89119233b451f830b09ce27e427284f512dd33b61d2877b050e2f4c4f28b6313ee246443d8ef897a70a1c2678ead1e7123261d284ff0ef60a1c7c488c91f2a28fc4f287eb1692159c24b86a70bc217ac2bd8415029a1c644b686bb17a638ea5bec14d0642107410e839901f22c9624c85ea9643125c2f548c9874a13fc4648a3f13ee2d8c4f249018b122822464c30b074a))))) (q (q (q (ReplayFast.packedGroup 6 0x9ea973c5cf0296374c38c52e58346304a971cd0f17ae440a970c8cd25bf252c3d852dd85123eda96dc591004d4b6688192d797ae407a96ac639093213cc867833b06724b4e0068444a5a318e4279843ca59f0a2496452cd93220a244c752cb88c6114a634c2ef18d14b267db8786a58f27240b98976a58b047c1ef52c38a4a147407680d4a58300542bc52bf939e19f44e452bd8062035295dc993131e255c4c892b985f20e7c7b252b793e244a64ce8a0f2252259a95acdc513da14cc4fe52b388ea117c24d52b1872a149428e80ed255f11b42bc52ad83460b8a896c043060a44b2955c0f507354aa6193836f02c2069a953c121151d4a961ed92a0a5471b4c3e352a18daa1f2294fc24d0db5022617784d1050a01ac021813520be221c0444b5396a6417a94ec443088a119c213529b879a009a94cc00b03c1438e00581de91b7236c4c14211853e084201fc1af007d3d2e3358f4a89ff1e7427f401d853e0072735c3111cd52b1617c8ac49a7f1cfc8714d2f8e7e34ba648c28519212e7e2718b9e8db30bcc69f41b58cee06d236bc0e9003515ce36b80250db115be2b780170ae501be021806e842306bc1085075860641d201fc79d007d0ba626c82e8a3d71d048f552978eea37aa27fc29f09fd082e3ba820a803b1e7400e4e6b89c639aa72dc77b1cb52b1639e8ac494bf1cf452f4d2f85de34ba640c30b190132461798c909d3f0d2c74f4d858ef636125cfc313173d4a5639b87a6a39b1cfc8e6501f8ef6407a84ac73f212934fe3a08d3ea0231cec8084f87860a3e1a949c4d522653bd61818ef4a5231dd46bb528f8eea410a737c47f1cdd37f639e8dfca25f1cf489744a78e72129a729c77b1ca546ee2f891baa24b1d0c892509d863e4272946c743145d0a9612182a486cf059c1b3516582b64592945d03f141d45668ac893ea5130c0c712514180624502943c04f00752af626e853d15794a164fc8d8f14854a0e0c7861aa5031d1c399527f8e8a49f61948bc0a4f70c5c1e582e2a4f30ec472a4cd185de334293bc29b0e65315e0968c56a4eb1fa43cd5273860e35bc3c552718e8e0a541ea82e2a4df000402e526d851a35748f28001237942e629e8d3b0e6e42e2935ccb91a7949a63b78bcea4cf05b430c52658eea4332931c04305e60aa2930c05924bf0cc415e525d852a2f1a92dc7430fba3bb292cd103220a420a92bc4d7223d49560ad8190a4a713bc260525183f61982927c57b19cd49360b99025127e17ec3c48ac70e3e24bc3a7524b83420b8a924c0310a3d31b61cf8c6ca48f0cc427780591bcd491636487e124870f143e4524186260104403523d800248f291fc4fb087d48f60ac8d5c92170a1416646c792161b1a91dc3cb182548e6310866b17e548de3398a80a46b1aec69e52339dda2e6402e523199b21ea2917c53d1a7548b66698d3aa4572e5c1575229841e0fe2913c45d08b61702912c19502d5488e1948078a4430a3471e4d8f89a2363a90fc52d185148760ac8190a4370c4432352198d022062461c8c3129937e635e8df91b0d485e0f081df02b2064a5f8c57f17e14856348879aa427343464d8723179625345e7521181c60fca907c2850551483629c85371005482e00080d4a4131eac903c10b099948162a3878aa407203c1fc52018e7e438c5e651ff86521daa5abc25716ad3b9e1728ee705c12ff63a38bfca3fb019c43251fb85f2010c1428b53158947e636083b71c2d47de3428dea959312845644d098cfa188468451f58a6612a2562c3ab1589333e66783f0a3e7097c1fc51f18dca17e28f7cb331a5547b63138c96a3d72cc454487ab0e462b128f4c6210cd6479e39c8bf28dd71bac2df51e5857a00a46ae46e58dca0fc28f1c2eb03960b928f0c6730bf5477e015851ea3bb1cbc393831f05c941b639b906ca3ab19f48ea85f8a3b714f467e51d981a6148a8ebc1ad03b5475656389410f0d474e4608c9aa3a33ac46fe51cf806a00cc39951cd876e1b043d751cb866e02da8e4c5831949471e02c84c0a38b09e438a51c38e8a18ec8e0c3270ecd46fe3358648a37b0b9c88582e4925b0e7c144892d1fea0d5a8ddc1fb0cc946ce15e80f5236546e61bc837b003546de14885ef057a185c30c80f5236b11bc8d9c22500353ce630f85ed0c2e3ce48d8c291235f0a4c001490b900a242a8d6c3d703f21b543e787270cc146ae1169066a3531cac1b780f9042e006a8d3c333066a00328d2c00d08813dfe1978f7f131e30ce26a8c32a347097c7078b2f0ddd46862f7861aa33f11c48cec0f90035466e8cb919986fe35a2778c5070a02041c06f8ef0a32f1e6c1c08b92a32b0e3c53d519391da17fa5c1c49909ce17823a8c3cf0f9516c62d8878b0b5e16ac1f98b830ea116c649f8945170e203c3a885b107e546463d49117045e29ca8c7c4990fee17aa895cb5d0f1644ac3c8518da27e29a2824c49d2092305a5ddc4d1008a461c5dd84aca31700d47245189850a0bbc1645151890a14ec8a85187826614fc2de51858e621ca417182e7023e01e28c1c0f500b946063a082cb00d6259a8bfc2bd005e35725abc25d152520560218135226e023c5ab8815001145f635d8648a2f7010c2578b3b187145e63bc85890f4d45de277805ca2eb2a0c73451738e723cd28b8c4ef016145be230845086cf085c1b3516d843a) (ReplayFast.packedGroup 6 0x147424e842708ce1202a31c7391476279c51a8a23060e4632a30c771144d517e39c898f1342267c4cd8a4b23195176224945b06ca147aa2dc49d084e18cc55387f8a8b3165408a85e2a8af23ec32554558036113473854538cc2514634991b8a89f047c08c836ea89b0464018807ea89728b42998a00a893005c00c8398a88f18bc5d74fa38e723e8aa22c4e109512c863fb8b20a887119c23685eaa88309b4a1fc3c708393cf63348a25072a109c32f8467146e11143358f3ca87b12748248e150a453efe39c84c5097a00f42678fbf055150ee2ac849d0f361a5c5b380eb01ea41242918e15098950e638c87130476084c318827a9a330c1c68c8a74a86f008401186da97f312645fc54358c623dda44ec72f05790ef644e83bca8670c447995431872a11029dcc7d3277150be0398348a85b0f742cc87ce9e6341f43358f30a85725fc3138a12a853440ca13ceb506b1301e6038b22a84b14a47a051438da2450aa11c1a305d550862618e3300b9507e0d182e0a83b17242e284bca837165c853541996be440aa0bc26d03ad50568198966a8270f7403b82eaa82304d450c540f847e1c62a06c47f024609340134a9d83c62a72a05c3c928130f1c01354078e361c4c10f827aa80b120c38d540390ae2072a00c6b10e2d4ffe078814ea7fb14b45cf53fb870a05429fcc62713054fde40087ca9f27149c7c953f59eca228c9f9cb5d26f94fc60ef81dd043609fa9f7c6d30f9d4fb6146831925594fae00d842509794fa66ae805f002a06429f3c4eb1d5a13029f2c18505794f8e1ed82e291930af460888c916114f8640087c6a7bf06348d9861a8bbb02d405780e702a617743e353dd87aa1f3a98ec59526394f6e1378716a7b30a4400153d78cc6197c0b481fca7ab1b0c41253d386422dca9e8cd530f921b3c01353cf89ae1dbc29e878b0a7a1dbc2c1893f1272250c5c38b3111c6443c5d283ed0b791cde39b81b898631384618485590aa147a54dc49d182e215628e80cb153506c611583f1054e43cc0d8819b10aa05e27d0c76f114a24fc4a683f107e636fc3c5820f2322038c7d053cd86264f2e09a90dea79313e45ed53c787e22e6c15353c586520c9c00653c38c7e13b4193876aa7834f044ae82fb12b14f06189830113554efe4b4831313c13d162f58f450bc14ef63bf877d13894eee8c281a100054ee65e193b4a76f13b431c8d60a76b459c3cd4e0da0fa2cdc70653b382d6080610b8200a76305fc30c53af8fd231fa9d6c25f20794eae5e1879aa41b061430d4fbd8e6e24a45ae920d251e1e047de878aa41b249c598906912522d7494787810f561634539920d0f154ea6006843e8e770e7c39d41f783ee009a9d3c563229d39de1c6838f1ced4e9638685e4a7470dd49d0c37300354e7e4298138a73b1cb430d939b884a2a9a9ccc79b272f0e045b34e778e5a006c5b38e76a72b0dfc6b553938fa6465a9c8c3d524e21f3c17583251c91466e3f5919aa71f318c3398afaa71b0efc171538b98362bfa9c4c99d13e2260c9238966a70f1f243e5824708fe009a9c2c36d264d4e0e17682bd1d454e06365937f8d9a009a9bec4fd1c5e2cb29bdc04f24a54de650d862513054dde511862513154dd650a8529140d4dce621910ea6e328246fe8a42a6df1a44331536d8ab6155c00d4a658e62127c532536b82fa000a9b4c31b126f01649ac41938442064a390c721126d4d9e2ce8026a6cb1f2454782eaa6c735ac35a53618e5a11bc23884c49eef062c7bb861908de46ca9afca3d0756278a9aec7270e52387a39dc2fb0e76037c3a7535b9bfa136c6f85359857a2c249abc22126ab03e41cb5353a20a440a9a8c53d184d4d3e39c8cc51262238c4938b3112522d742c184d70a7a34f43b78d770b7a32cc3d5911704723fea9a6c53d18514d2e39d8b7f073e037a9a4ca7b0cc11bee37c86faa68f3f0c3508d88a68b133c370874b13be2dfc4da8b710e720bb41898311060e1d344b38983133a2924146818b057a3ce427784f5007a289c4f88a0f0ee219b4483534381da4af29a0c001084e00640c9533f8e72368299ec4e709814cee2ab8522a6730eac3d74d0d8e46160c6865337a66a290c3b98a0aa66b1dbc3bc8a08a667199432f824703f94cc62518e4ea65b4cb41be89caa653197c9948662a65f1c9c3e0865ea65b4c849918ec4a6571b2473886630f924ca62f89327848a07f2992cab911454c8e2ae8fc2a64346543cd531f8fd23d6a70fc423149e185430c8e331c3d34ce3a18d32a28b0ce43f99144a0031cbc396812120014c76226801b0aaa031428f531b82fe39d298cc06700ee263c6c78b1b14ed4af608c92bca62f03bc0a753158cda267a989c5331a754c4607385e6a61f136c4ab50e38c7a438a986c301131d4c2e091811b0a3d4c2609192da90b32cc46fe485590b22152983c3dd07b6009a850c25d07e1246e40c881d104a215c48d90a09ee705342f440df9266203c4938a891252224c5ae8775051233a4881928f1caa0d641ab845d01be19b440c822b1ee54c1600584faa607165c980c6cf0f8d4bfe31e871ca5fb002c21f52fb879e4a6a97cc28918851d4e5f08752a5ef047c01d522d8e361c542418669245a16ea97ac44525e7074c00652f1867a379a977c07100054bb63b78d3b0e7e335a975c76f1a762f5c5e652e98426)) (q (ReplayFast.packedGroup 6 0x1f9ca8d839d145e1eac4a6894b11da2d742ff8a1d1446371c50f54c5a98a1e6c3f587ef0c8205f46b254c582da0e7430f94c52a37392ca8cd4d51485545639f89b4a98b28aca8a94c4aa2f1fdc38c55158e7215ec2ff8da111d22cc43d5951389a627eaa88c57b0c3e35fca6285ff11d22b1c598892f0f5626344f4921b148153166bf89ef298a134c515550f91d22b1c598892f0f561d3c5205469800203542908027047e09341ce861f260e0f343de87c30b26391438c81530f36543c0318195016218fca34550f8c3e05f432093c928ea54444e98a23147628d43bf866b2a1d5446a3a8e3f1cda28a450d85f92a1e23cc4e08977138e256c40793acaa1f17e479d88f30512203c4d589b112ea4eb44ac4f3d9e7a5436091811b0a413cf600080271742035412285230e6205aa45ccf3d117210bc011849d00024124a8484c0aa1700744e98977139253444e6550981d20352a83ca2b0e7254167c489caaa0710bc26054fd944653f451d55018bf22722a7fc28706b153f662d8a34a9d3058c39954e38e6605ac3a381aa91733cf40128023073a187c45c85ef0c22538c224844f08fa11d423d8eb9085e10cc31b862f29d20f945a494fba942178420685e2a9d353a42f085e30fc653daa7cc98313be3c7c4ce54f787be0a5c10080f102d6053c16d82d1016a53ce01e89f128ca28ac2698c2aa9d300041ce8a4529d23f0c59183df052e08040b582db05a253d4a7989f729e353c4a6154f5816a02dc0778062a9e753c4a6189d113ca28544b69033134553c649994ef901e53b650789df133a38244b354eb939e278c4d08a13206625aaa74d3e1035628b473693b30506519c5228f3528e553964fa89a1185a25aa9f0c74707964f82a71c8b90c2217bc75c8f3d1172008c01294e307ca17bc1ce861f29ca53a42c8847f0cbe10845a494a0a9d3008c00094e7a2d61482a72c62f1171538e79e8023000253868b594dca8cb1ce451548b99e7a00940118001073a187c2138395002e006421780d529ba0fa41f294650c7214842bd859108fe35fc99488d10fd22ecc7258e3f11715216a4289eea8cb3cf40128023072a0004213801701aa53741f28019073a187ca3285210b2211fc99494a129bf10043cd54dd8b361482a32c4270032005c1ca802500460e7430f946507ca1484291857b0b2211fc3968d7f148a5154604935129aa523451554db943651ee2ff8c2f133e05cc4c24f3da8f63cf2a6ccea30e9d535e5198a21185e28faa6ac76f0eee28d2201c40708061c62a69ca41131a28dc5218a25134e53463398c80a99f28ac75294c312522e1c5ca8a2d143630bc7d089e0a99b529c3d554cb9482290ca4987390e9a532656c8e56a98f24a45ca85ff1435531650d8da1145552e63ef85e09e7b3cf431c8f3d0c5e52e2a61cea50ea95306a5793519482290c4fd9351143152fe4a68b87297952e679e80250c3e109c1ca80170032119c8dd842f086618f4a44872d28ca52e42c8847f297e06541be8371296152fe23f8025148a15ec14d839d06c605ac0d582db077e0b4480194b1016e0df4a5a8d7f297652f63a68a2aa977249c4998b31101e1eac3bb8a0f13c2267c7048968a96b52d44d354b9872a51c2a5bca410e7252daa57d4af1459397672e8a42a8cb166c3679464a96f29046d08a24a96728ac4c194b3143552d6520898d144a1ce4a59c1731b4152c613d87fb0e310b76399816b05ba1d22a57ca0f145627c44ce934fa79e4d3a72eca41131a289472e89a7295b1ce46404f3da8f63cf2a55ca430b06285aa54ca2f294f160c507545d947a160c5094f3da8ba18cc79e54a5945e277c5078983144e259c6398f23275951be0d5816a9e7b5174a37839d0c3e109c1ca8467237610bc219863f0ae6526c2c894890e5a52945d9837706fa3cf483aca291436277c4c18f4b144d3cf651e898d144a3cf44d3907513d12ece51d8a43146a288c50b866b0bf22ecc63954a58af651dc71f839d1afe22e645c949d0f562534a51c8ed28fb17e450d54778ede1dc451b545da8fa108ca37839d0c3e517423d85912376523ca505473a8ee28e2a2ed46f073a187ca39842f0856526c227945d294328b45228a291afe51dc3a68929124e2cec598949d0ede527e5d28a0ea93b286481f89faa8ef28cc4fb94771429526e8dd8573090151762f085e3081a5172a4cc583142951f6a3d947ca92f24a44938b95166241c472b5495948e2882a49ca1909ae2902a46cbeb0f5551f6a378427072a005c00c91bb29121cb4a46857b0b2251f4a47c79b06ee1ffaa3ed483148a520430f8641145251f41df948f073551f66c0947d292314f4507548f86c60a6c012802306e205f41f381a102d55236a378395237615cca32548b8b062832a44c3650a45521e3a48732a90b14f450654839476290c51f8a3520da288aa40c9ef13f627cc4fa906d13ed22e645988b916622b1c72b947f8ede1eaaa3ecc27183e28caa3dc365209151e6a3c895f09b227b2a3cc4d109aa258aa3bc53d183d51d63a089b4a8e751c42248aa6a8e30d94290546fa8de18442f783d50536009431b81ab06c605aaa37c59b06ca14848248394a8d32914a2f946b28d251b6a318a3ea8d338fca34546b911224a473489bb0db225b2a34cb9516ba1e243b885f91439519e39c87411375517ea2f89a2a8cb) (q (ReplayFast.packedGroup 6 0x28ac3d5894d170e56b2ad5d0190c6656aaad7c9d3148613fc4d255abaa4615ecabb9565073a187cad59561145e28ac3d5894d170e1d3cad6c99d03720c1c4eb55abaaee22e480c8605155a348c1f05523ab4a55dc1f280251c2a22e4a9155a9939a19b44e7559d946e19b451e5577ab3a1f0c80c86050b36385445c8aad0e6655dc29155a79c22256aad2c0231c2a5432ad1cd7f2aba28bc515874f12522e1c44989df133a53fc7d089d2a8e71ce4a3955a181620b4c05c559d91725674556851f0a3a046c70a959f804a0f7aaced0190c0a22e43a38aad2b371ccc28f9577806e000a80cd0192aee22e456f943cab330a3415e5597a58e2642acac9cd139227444e389cf0b0641b2ac9c9bf05ea269aac8c31718215636a6595612b19563e39c86731bd556363d594d7929a23b45c3874d29ad562eaa78926ab133e244e489d113224b1c6d05587898256160298002ab071304a84943cab0350f4a84907aaaff133c3a6552d939227745128981141a2594a96901eaafb385428e557b806201e2a36c941220550a6aae945f1a96295cabc946d1c7e50a2abcc9cd139227448c689ceaaef4064a1e811b2a121274a8155758fc20e4aab9c745052a1ccaab8cac90005406680c956d872a22e4ab4caad15be148a52bca5713760bbc4f24a579496295a9a6d4592a1e55243d5894d170e1d3ca6b52758eae1cca80cc3952a1a10ac45c9019269a55c41f28027155a14742bd847f2ada49d4ab2839d0c3e55a2ab6c3fd2ad955c61ca950d2ae14d361ca950d08560e7430f955d2ae60fa41f295752a12009c556851d0b224d34191863f1afe541414688c8aaeb0e545575573872a55c6013955f8b36548e556851ca69b15ec2c89561299629143d5894d12962e1c5ae874d13ee28845198a3f269a285280cc42b072a22e40128021155a147421790192a46557c2d287ef2adf0ffc2f5556d8fda1c62aafc39511722ab4291851d2032548c01083e12abe1d14ab5c03922d5557e010839511722ab480c851d2a4655942bd823f049a0094215839d0c3e557cab4d48128ca559eab187ab129a23b45c381b91442311e5198c471471558e520956315b206e2ab2d5650ef61ddc4e6556593aa1dfc51b5563944a28dc51e8c5b1481558639c873d1481557e38c87eb0b49548e3de879aa0330e5445c8aad0a46147480c9522aa6b2904a9a89a6aab7101caad550980565422aa3d4d91441548e1ca8aad0a461474aa3857b073a187c5178d7f2aba548aaa3c7c32a8d557673689d30efe28d2aa3c0390005546e5229473a8e628fa80cc021086610bc11f824d004a10ac38c87bd0c7a18e480c9511aa2e169280cc61f073a1ef451587392a3615ec1f0954720321feca88828d0f5617440b6894d170e1d3c176955d016e30440158d5caabb00c403c95090171556e20285eaaab3288c51a8c471475555e71f8788aaab1ff45ce9504aaa70084aa8c0250b49553e59894ccaa9b2faca66554b8e7227e46628a16aa93395c521554794561ce4752874f12522e545cb8a1b28f655164e989a513ce24f44c55529837227e239bc73713dd48960dc89f29e7b005c00c8396917322e479e953b004e54a49128f3d06ca50f2aa1c7ab2a8324ec4a5553f970e1d3aa9ec94d170e5362912c8b91e7a54ec9128026aa77048c08d8c16aa73097c4ee5537878e0b4c3fe8768aa6b1ce45128a37147a26fc17a918caa67138c4b855318296006aa97c66d220554b67919046a98f38fca638a22aa571ce439f89baa44b4894a94c5f1298948960108f3d093a0004a1e95092a053cf645c8f3d244a17bc3088ae32912009c06881230a4238540fd86610c5e1b72a44c29b049251de0fa816aa8e30f6401352259e7a0a6c45c839d0c3e109c1ca8017003246ec217843328e2048c0138ba103ea0f5c1e894890c7e18e4a94837d28ee4892a94c57b1b025164517952394361eac4a688ed0bf238fca63ca350cd628eaa44c123004e0f441eb83c103ea2e842bd91bb0536000430f948906fa018ca3b816b02da06540e8863d00fe02d46bf948128be5324a63951f13ca26ec4b6828520f1547e9e0874ea99353245205489a37615ec1ce861f28b228ac39c94890c7a5204a6487ab129a54665c381b8a9931ce45128a3713d228f44df82fb231952261ce91bb28b20a6ca88816d02d651de3969488a0331ce45218a2529924062a34d075145d5166a3b9518a033263490d89e89e7b000479e872d0c0a109c1ca80172032147279ec8b9085610cc217861f28d2184431b84210c6618bc79e8e15298a009ca2c8123298a009c08d839d0a3e519452287290e62547c36e866102c2548c1f08b4926a25484a66894d170e2c24a9255279d461d52a92cf8929b22742a91ca4528ca047c1ce83c905ce1ffc176879b26a25484a66894d12a62e1c40787551472262479989e4aa43392c3bd89d2aa3f1cc4a628027022a047c1ce9307079e06ac0b581f10cb6006c85988011f8603d44ce80b129e32914a358b3b29e227dc616896caa3b27444e184e512b5531612682450cc13cf679e94c50246009c5d0824502d61cc40758522a98b14840628027174209140b587310a3951a645c842b086610bc21383952a1a005c79e816d0032000430f802701aa0934290865f0af651a429187291afe1694a62863f0c72065484583e1173a) (ReplayFast.packedGroup 6 0x531ca418787127e24e44768b312a921eac39c95d6abd70f943fd940f849a503aa36d4291172574c2ac84b50a9e11b4293861f28da18e431f8d7f2bd62c24af855f38302000aaf8c3e10ffa2e72af5d55d1f1227344e489d30ce6528aa36c8b92ba650a42ac955d0a9e149c30f95612bca574c2158433285222e4ab0861f0ab2153ca65946d26da12ec31e8a2b2a1657acaf695ef88da2c22af6d5611c4e2fcaaf5d56129960e741f287fb023e04548b88e2929af5574a6b9555843a1c62a6bc6bb29ae1ea25f9cf89139a27244e989d12b2e19cc5f9546d9172574c2a7802508563854010849d0ab612d4a14936d0ab2149ca3686390c7e55541f095eb2bda1d6429280d518e2579aaf6cb992bcd57ae20083e0abcf35fca8255559afe0f1caaa55dd82da17faa36c24d2aba187ca3683e12ac2187caf2840111ad51b6ab0823f049a0f1c3fd87192bc950a645c95d30ab255742a785270c3e50a409187bd0f8a166c215946d004e08fc1ed83cd0e32187c31f8a2d298e55743c38ff3127e228c47685f9139226cc4ee8a1f21062602a36c59b0f8a1ef40918027047e0f6c38c94672bc950a6ae9849d2bb622e49b68559096a12ec2ad854f086610aca1495dd28da1d0caf387dd0f8e11f429295e980720352af3c3df02a6568476f87330be632b40b28079162e0e4aa36d55d0a4e187ca3683cb28ce578caf2d4c72bae3fcc494874d148e17e456389410f0e135c50b4ff3a98e3fcaaf1c7e10d9e235aa36c527073a0f7c0a995a10c3e5194714955d2bc228844e88a33147e19cca368ac7185d57863a6892916ba1e2c50b89e72bbf4f344b755dd804e576e011811b1c2a1492aecc7472bab3b7c39954299172574c25a842b08664db42ac84bb0ab6153c24e8527004a00841268249047e0f6c1e68e1502a6149405d80d5006202c401c955d073a187c39a87b70e861c643208e292852061c0eb82ed2baa575e5108a3f23aa28e2aead4c72a3e37ac4948b952ab1574e60688b8aba31fa446855cf93de309c51055c991e22b1c5a1892f0e9a55b625489f6aa770a2479d54a38f0e4806a51893e9fe72e545ae87872ab139be076811b01a922e67f992010c0a531473788b92b9e048ca6f5201aada54ec73795cf24024c24ae45201ab9e15ecab6953b093a39bc7f988b9073a009412683c107ae0f44001950f1b021134217842b26f646e42608051003616941bf8f45240218e431f8a2d145e1dbc3d5894b16ba1e24a3f867d136a27744cd8d3f130151fe4dc898713c634fc4d052019b02187c3fc863d145a51fc52089a3131227944dd876f240151fea8f8927166251fc4b884db2969573e45c95711cdd573617d874eaadb55b473755bd8c721b72a87c65f0cc61cb41b685229cdf3fcca878605298a22e4ade81231cde009aae5c123004d56f67f9950f0c0a531445c956f000638062508e01004d55be08d80030942147aa87d50f11723fccade953b093a009cab79048ab9322e400155bf94f2009aad5c49d0a3e55bea849502aa1f22e47f995bd2a76127401294c52b761c9c397844d000610bc219842b26f61304a848051182e15ecadf85a51afe543cab78f450fce56aaab7c7f52add543e24e84c10052014c01e8249073a187ca878b4907c20b9c17695c12b8f274452089e51346407c14395c597a22532ae0ca2f0e9e24a44938b9716621eac391877b2ab70aa44c8550f80a608fc124824d073a187cae083e12a2e556c32081d702da28acae1894d2a1e54843d5550f93aa290c3ba950eab8723b45c385ff0e9e26cc1808964aa1f2894ac9950f0bfd57061e395aaab7f0f343de879b2b5556f61ca950d2b76009c556851d08fe109c00c9328ab77093474c9328ab4b0dfc1c0842100353fce45c8ff32b765694a6f9570ab77009470a9568a9bf000c984c02708f640628ecd49d1485406625091d89fe73fcca6f901908464c22adcc9d1146628fca978a38a61340643199308ab6f548c517552b8f1614f44f98dc713e9548e4ce84ff13954c26a9193090e9254aaadad55d1252249c5ae8b310f56275452195b3ab3a440aa95d5232612557480c88b9073a187ca95857b2b6618dca7d8a2f145654f43d555b3a0323fccacdc421161154ae55686052b3553ee39c952b14814c26a918ff32032187c1e395b30e521d14a7d862f261153ee28e862f29f556ce80c86331fe60f1ca91861f2b6656d4984c39d26125282adac62f203156ce45c8aad2032181445c959aa9f70e7430f8e1508ea10bca7d4f9f9f3e269a85ac407216956c6584831708c25664a848520807f274c5218a3f1316269439c803eaaef274452084ff1345548e7f990191172108c1e683cb2aba18141ce861f155a548c3a187c30f6e147428f8e1508c211d405d842f0c5e1784a8d8a45145a39a44948b3b11262c245078209138626546a58358aa47569455a959a9fe7569480c86110c0a22e41ce861f2aee55941f083e5004a2ab470a95230af63fcc3cd852301d602eca8480d505321ccc93a956105aa566451787ab0c6e25344a58b871126568cad6cea50e9d568e4e894ff13453fceabb88b9155a0f8480c86110c0a568c00195ab1fe60b54acc8392ab57014c1c955a3aa4615ecad2957707ca009470a88b9155a0f84ab290190c220e7430f95ab0e6a1d1416a852301765424acc8a2f2b46)))) (q (q (ReplayFast.packedGroup 6 0x2294a758abb2a4e53dc4c4561381f24c8c2bc51af8e66393c8d756118e8e348aadac7e9181556a67c489d49bff155400d43e985a6108c1f447c399d256a43c343e987d222e416986110c0a11b4293861f085e3ae421986370c5e1f0ca328dff0aa63f0cafc4dffa8ca55942bd839d0c3e37fcada960fab2206e4abb4dff8a12149c8d89465073a1ccc3a482d51612566401e8dfe8f87048c2848527073a164c3de87c30b361cccb07855f28522c448019611053200cc0168341133a02bca785611873a4c1c03f8341133a53d4a78560f8b262914a32951b2bd61d344948b3b16ba33a4b06c9f91abe285ab04c9a119fa267ab03c9f713a226244b689a300860c241438f9aac0b24fc5c39601837227c21f4c2d308460fa2afdc3192b31562e5148ce919fa273265ac06b12b50fa616986110c0a22e4236839d0c3e10bc75c8433085618dc31783e9196a154c5a4958aabf32914abb8f892bd7309c4e1558b948a5194ab287ff162228bca66894d12a62e1c40794c3131228e4a7bc9e51e3e268a65ad46508da32d41f08b092b6d42ee20284070bd132d623690bb01ee15e41598b0900c60194014814d19690ace3fc85e9022a4c5c1f28249048a0e4c159804d294305ac00150bb873a52842aa94f728ca149c76f90bb2aee562c2699591938627ec27f8994ab175194516874d2a9b24a4a9bcb5d2be953de3fc85e9022a053c206839287d33ae429383e90aa651945228a2b184e27c2a14c7d718151d4e3a984a887d33ae4a328527073a0b742aa83e9007a53dca1484a100be3dcca32955d1bfd3dce3f18f72a853576ca8485251c2a0094a1454f7807a5574293839d079637fe6ff8eb593f2351451f4dff8f1624fc4a288b7101e12c44fa89f712f650cc4eb43e985ba1554aae852707d228b475a8731145651949c18dfe9d6b576ca328a2d1d6a50a61ef87e307fe17a2a04c4db09a6257a75ad5db2aba00941e68e150a4a0e4c06a80371bfe0bb415e4dff8f16209eac6893e87d30b743a395d50942143c1f4440d863656621f4c00307b60f2c1ee930709021eeca7b85e885bb11b416dc0f90af10b4ea1488b905ba142cadd8123181a4db46ff84bb0a9e1434284846d086610342d283e907ca000c23f8edf1afe198c01d916504260b4c16d8b0903ae5412206c1231569100e3ba91d485bb50a445c842f086610ac606849d0a9e156c25d855926da3ad416e84031b02209c31f840d0046008408f811b2b7a3db4001803b05265412206c3e126da12741f4824d298a3db4393940906763bb42068d40904f153c2ac85270c3e209c08f8115016238a46c094bd124e2cc4a9b89d3142e26f45f18a42aa6f24a45ae8e4b0f0e52de67492be904f0f842a7855926da1274293839d0c3e0fa41268249047e3db4a048641066e075c0b695911b02524c7258827139247544e754939446285c26b8da0904f360472594b72926209ca6654b79b0252dcac58e7e88075534201863f0e8a54dc12695bd07ca37fc2278edf0646442c29292bd05cd54de48a8f6d2a6e502c1f255378e8a5314add80032a6e5812aa6c023004257e436e8f6c88075584293839d0c3e100c35d824d07ca009c22786410a4a0c7c95e80b51c5255343a6959194825484aeb554d924e2cc451795210f5137fe0f880270be237fa201d5610a4e0e7430f89151eda57ec5d0823f298a56ec00183c70e5e144c0a98641007656841698e2903ae05b4a5b95212a9a575a16ed36d0ab2153c24e8527073a187c31c863d05ba1d2420186cd07d2047c08a811b0162149432b96072b1355847c48a2f2a4a271c4d4895b13a2249c2c1830123d5100e1f0854f2ac24db47b688d70806103405c8e29000631c4ac45409ac120fa216ed4090d9a1b2c16e83c9004d39ae146959085bb5584af581152bf256840f882970be20b740c08f891392271c4e0895b13a225dc4ea85831cd5502648a8f6d2bf25024af555f9823e046c00195df853200ea75ac8b92852303425d842b086610bcafc8eb5079e0f34aff4eb5893a187cb0095df0e8618fc75a824d0f760f7c9628769022a046c058833f0a4a393c32b960b9c62000a75ac74326da15642ad854f093a149c1ce8f6d0f8e1d7cb05811f0236000c01d872f050619840f18a2d139633a43ba8eb506ad582e0a983df01725826a6295bb000601f4b02c72f0a2600eaaefd36d0ab2153c24e8527073a2004b02824d0f820f7c9628115023602c429286572bbe581e71895e19c9e000aaefce292bc2285c4f395df147d578671495e1138e27044ad93cd13a1578671494670eea1e2caf08b5d28d6268ab02cf6d0f8e1c9c395932f298a144c96296038076000ab00c3dd07b657fe54b95fb922a009aafcc8b9285210ac219842f08da149c36484270a9e12ec2ac936d122a3db4afc87e111ad57e63648af728ca18f41ce861f260e57e41ef92c5022a02c41a3800318e257ecafecea51c822792afdd4652b1a2294a7655f98c7a1b2430f823f298a1c642f880032aea31c4176958d127e57de51695f58f1657c63ba89caaba733a44e4558d970e51b63a78a2aa85322e4ae9854f096a50a4a3681232b1a169401283e507d21004468558da8da048c2bd94291172574c2ac955d26da12d425d854f0a4e0e7430f95f10b4a5634012847708fe38a41f283e90866235c20695a0abe3) (ReplayFast.packedGroup 6 0x1694012847f034e52c417083172ca539767408c2f05fe261256cca411cba2b648e39512963f598c5208a192a662c7ab31d4652aca28acb2d8e830e9d59866178a2cacbf28544b684df13ed59765258a57131d596e4948927172a2cc4516964d0f5559665169657985e289ab28c9d3076226f2b26ce8107625932523c345148e18f4b2887f72a8e593a73fca2b28ca559473f5655944a28dc521954914da30a2b29d5ed1cb95946958841f0c3e532c58495edaac257b258fd4fb148226fcaa48971158e0c0458f564f885e10ac2f04e7f9c5239fc4948b95139628b48af8e80ac9b59344e44e819d0226ca56cca412a922b6473f564d985e2732740ce810bf157b6af68f892a162742b25d645144d291e52395472c8f1474b208394a9af27241d289dc948f0d1430f92b1085e18f4a6b8d81145a532c3a48a2b2a16592caf691c700b2149c523872f2c8d535e958841f0c7a10ac1a287fb2aca187ca3294cb1dbe28aca8595ed2c82149ca6b564baaca547c4938b31294e398aa6bd36d26d238a43a694d712522d743c5964993a60e944f35645985e286ab1fc9cd074a27821a2c2b3068a1ca424e9115181a109c63b8ab70da21f243f08f3cab0705cc4d24345868a31dc387c55918190d16217842b2b0658fc31e82b30e1e1f841a28ab70da2590e1388718868b1f8431e843325621f3420f86d10d9e1c0cb208e1509761494a268b09004e044420e91710689560e2c987df0bc2551e2a78c0c8e1f187cb22859d0b36560c3879546ab0728b439595e92c86560aaf4cf3d084d551e516955d28ca57a4ac185270f161ccc49f88ed170e591ca3d9546ac8f38c49ec5645945a187c95891150e565904b21c5270976291eaae94650f1624fc4768b872c8628845238e68ac8730bc2ff8a33130a05b49c18646ac831474ad580231c2958fe1598747222a16742cd95d90e1f17cc0b4802702ca1b443e4870f049d57a66068427072a42bc29180172bd158e64f98abd1421584e3da8038a9470e7c4ee52bba576266245cca290d7a289a1b0c59109010ace1b082b30c0a184475c42b3a94622e423682b30a4e0e74213854f0ab210acb099638ac7b0f4cb1dc3d1004d58e66bf8a2d145e1dbcb12ccd929992ef65de8002ac270f5c1ec962ea9470d8431988b908da0d8431c85270c3e109c2ac94c7145a48043c84c47ab92311c4f789f713ea51b662d89f2988f5724ae78d45188d47264d982f51335406e0f9866486c3584c21188b92c26589423683610c7a4db425d842f0566187c21983730ab2153c9b6855b093a149c8e491b92946588c2f8872f20360f9c08f80d12c05406e1ce852729465194010824d1d32000c0a985130076019c03e8de705da51b44948927172a2cc45449637299a1c8c3b7901aac6f289451e8cf31485528ea2c94c71456517ca519462a39351942ac854f0ab6149c1ce83d302a65684714963714561d344938b31299a283c3b789e7239225bab1bce29143229044f493cd12e10d86b09842306c1576e09195da86c30d8432054cfa8b257921b0d613084622e4b09936d05660dcc45c846d085610ccb12961326da156425d855b0a9e127421782b30c3e1feca0791b9299e1d241f3811f01a2048caed83612c6b1cbc2f8960286c30d8439954cf873a0f4c0a995a11c52533c0f99633804e4e042278662a99f5194a6794caac4b584c2119624ac6326944de86d912dd589645c96130a9e0acc1e2855b07b2054c9b68559097610bc2368527086610ac1ea83d9078a0f5c1ce861f23725894b15962f804e24562cd86d31229589630f863d145a0d0405c8e292c4a07cc364962dac2a198ab15d46728be295caf2962914661dc451f5629a98e518c3a7877112522a0450e56278d921982b12d4672c4a28cc4dd89e5134625b486bc77121ad58963a68929172a536ab09c8b90c3e584ab11d4c503e658763308665089e1b72b09c52728ca28aca7bcd4513e14cbe1b6852487d326dc33689b885a70dfc55542b385a618cc15942d59afe13fa159d32f07d20b4c30288b908da187c159849d0a1e558433286370c5e2ab40f8801b0aaa53da159c8b90566153cb0e42b3917210bc99783e905a61814a62861108da149c30f842b0c6e18bca32961f2c26154c1598749235e0b52159c2b305ab56446a2957685672c2415982d4ac3f142c32f847f0db9587699782d31172108cb0942d59a460b54acc561388da187c31b862f28ca53daafcc749235d53de29396132bf14cbe1f482d30c0a22e4a7b8633265d56364e389a9139e25dc4e0895b05e246045c593aca9ef142c3e2865ea65f0fa41698605117211b4293861f29ee15542a78553003610bc219842b0c6e4cbc250850f0cca07c4001532fa8ca5314b0e95d9265e047c08a83cf068202dcafe8a2d2b1a24fcb0f962109a633a44e1562199d22742b0fd4652bfa563449f960719d257aa997d4c507be585c399932f089e4beab0ed6112c3a2c241ef561d822a46bc3db85e8a9ef0b4c21194f6ac372d8473456179a4e585aa7bc3e905a61814a6288b908da149c30f842f086618dc31796132c36143c32f86d3260e4beca7b561ba98a11b429395d929ee0f3ca1485792c3303b4b0bc5252c2b113c01354f7873a0d041ef92c5022a02dcafe9465148a563445294f712f627d44eb8f1f132953dea3295fd2b1a)) (q (ReplayFast.packedGroup 6 0x5194aacca452a365794aaac74d12522e54aac85f929095546b20943d148e1302a9dc47d1c2954c639c8d1caa0f3e24aca54b58b2a4b6a726c1710c81333629395472bae1ce4af24703ac8250f4260859d2a1105c60b887030e1e393431e8ccc9c9b1cb424e9215072a3932666c171085e0acc381870f18ee187c90a8c090dfe1fac666841f1d4e3f0ca92950b01ea0e442278f6d042e4d24393872f0b4a000c0108121009e069c1758e29296a50bea328f892b124ba64e083ab135133363878427072a006428e8cfb2aa24f5a381c1710566187c666872d0e6212742508c0d084e0e5400c863d0cbe199472693330d921c0c365815b03ee4ba49a8c5952c9d4ba6a328a452a0e4d44a908f3d25d210740a08d5ca5d30bb418b89cb148a1aeca328a2b0e9a34744938b3114ee160c4d84ccda5d23334a17846d2a8e18f4a9d542f999a4ba40b8942f19f6113431e842f2a6254ee5849506aa6305148c755118cc655440fe542f82e24e040b8842b085e3334974942f083e56ac2609525089e16943fb918f11ae54c2a58c5f103ee1982a17c427072a006428e865f0cc617c40fe802504e25442666d2e902e2187c6668c0d09764db4aa3863d08565194a17802129621aeca9d85130cae196ca8391af05b21cac001803b182201dc038834685b30a440c0816b057a0b640d5553baa66000c06785250af60484b038293007554ce2f881f10cc952c63fd9554a85f1fec9c08719042609acb164ccd8c7a33329bfc0c5019e54ca9acc119019e0bac0b08002a59b0bac171942f00053336974817128ca10cc217861f26b24b349bf86bb19f60e5432b84c1199a52c42bd85952bf2581aa58c51f01d200ac95e8111016e1d248d7805ca6ff4b340b8842b085e4ba49bf841f2a7613029bfc021084e0e5400c851d0b2a52c2966c171270205c49ac842f056657a420f84c12a4a113caba85f10cba4b3401381a9003609ac1275359a5d205c4a32842f0566187c9ac841f09824dfca9d86bb0dfe57b42bd85952b02581e7c489d113a627547528e4b1a3957b6a32842f0c3e593cac08f8913a2274c4e389d51d4a392c2c18d1cab0351948e38e2914561d344938b31189a56044e54c4d93d2276ca908c4cab03343c517553ba8ca542c2ca953b2a094dfe0b8842f05664d642609525089e107c9bf953b072555d633081f72a7e07b4013553f963e006aa9dc05b00a654cea6b801aaa4b14745238522a6b3109c1ca801700321474291811d1cb2349c95e800127024ccc3318727054a0baa974c17125d210ac48a86c9181a4db49ac817105661b24606936d222a544e3938258a6b316742858e99004d4ba60b886c9056629e421592e90fc21f3438c859d26d14ba631e842b085e05c436493590e4e197c330844d072a1304a8587b50e3208ec974550b8a3e1b5c01594d79eda000a9acc42f056605c436487c926b21cbc7268661072a059c26094cb805a000a9acc2b302e21b243e4842f0e6617c49ac9574a7b328544fb853d2c0d4d66ac395e8a59b005c2138d4b89822c7e02880028e6f0e5401386630a46090c95e82ea868b352c96641718566187c1a2956502e21ca4398849d09423034213842b072a558421784330c7a1cdc604879b0fd62c7a9a6c7310e520bac171831b23152c7e5178a2b1306272ca538d1313bd23be508963f17491cde00c80172ac2559439b857b11de391458f89d1144228cc51f89bb0ce654ea58fca2f269a5584b318b1f05da02dc0a68f3ca69b5584ab28a451456596c3a648ef8af628bc47785950b2239fc51582ed2ac255949a68d1d0fee34069b48d009cff0b8c5f9c003034a009a477c57b2ac2291400195ed2a160b9417182d713e200f46158a21146628fc33988ee8e6f558429080d5257a008c01081110dbe178c52294b117e62d3c73f832d016d05c639b870f18ce05c272ec3b1135905c639b870f2c8e10bc56c8427072a148c00b8e59195a00dc1a2863d08660acc30f94870e1e2b641ca8523084e005c72c802b0002047495e94650af628bc2d28025034e0b841768c09200605c405889d1142a27944b6901f1e463f3256cd43d1d4e291e08e950882e351942bd9565084e115c522874d124e24c459888e30f563024a6b8da113e2260c4e58a0f13be05c48c38f088e6f0d14159861f148e15ec56c95470b2a10bc219842b0c7a4f645158a2f2ac25594b2d9359163e598c1768d41029a398c516894d11da397439b53d99456551c2ca95812a8e16542c88a2f2ac238542138523002e15ecab292bd004e3cf43fb82710e321aec54787a705c22534176953ea6d309c4013534da69a1d3cb1f94d712522e54b305359a6d22c7c9ac84eb1d054da64e88a21146628fc4dd867322b6394a9accb1f1d06471c7514b1fa69a1d3cb288929172a593256cca470af60d14ab282b30c3e10bc219842b0c7a51949b48b1f2996107c56c8a2b2cb654943a791c700b20bb49ac8c7127b12b66b2a852715b1532e2bd8b1f28ca55946068427072a2b6400b85231456596c72c92bd0e9e00ac17680b4a6d315eca89841f2996542cb298edf2bda4da48e3550b94565194a859532aca7532c76f95ed18e2000c72482e102b20af425d805b1cb250f2a99d46505da4d343a78929172a286c4ce83172cc258faa89cc0d084e0e5429180170032396495e811d0002) (q (ReplayFast.packedGroup 6 0xa244da4ad982ce1c3c0b882b32c8e4c3c2c985911c2a148c56c8427004e005c00c8641283e0352836d5612aca558cab38785076227444e489cd20da273aa0fd2bd0f3600e43f7874907220c64a0f4ad995b217243cd530f82ce1c3cb23857b02e2187c2178ad9084e0e5400b8523261e52fe522948128ca5594ab188b9297e1e9a987d30f01a958de648896cabcb27bc8c689f2aa0f4dcc61694878efe25a2987d6130f351e164d989b7137641b44dc4703aac21e6c3ff9563070e541a0b3c17105661c0c0b3872d093a1284606842708560e5400b8019085e10cc32f86651c9a4ccc6798785229b1654af24785804645940f184a1093a1cc4394861f148a1904a3286dd145616743e58521100202ec088811926b21e14031805f065602da3c2c74d12522cec058914d068a1e128a6c32b057933ce06a81f708fe14820b3c1672a8e33cc2ca851f085e10ac7c24cf382e21c0c0b381c72a8e0acc30f8cf30af61644ab086411456009c2178433229a1c9c39785f10006521c20f84c126f6549402980510cae197400d8269049e068cb2d874d0e9e096498754878af60e54291957b2cb658028a6c0272a8e39341ca80271c9a113451595610982453435d824b048259343a782ed03ae03d400d817b000600a401682e1290d4536726844d296219840f6953e9c9b197c123866499e7059caa3851d2b560e5212cc2f5061a25620e3d5470b26147428f842f08560e542f181112b55059e38181710566187c726842f038e15ec67994651456524c20f966300460084090811d0dba059c001914d04b21c9c39792871c521d348f1965aa29b008400d81fd00a258d43304167883e15ec2f88f6d2c3e198400d82a502ce51945158a2d09821ccc02b87491c5245343a68929124e2e545ae8b312c6e277c80f92bf1b7d598e0b88703038e33cc72885a5004a113c32f86630be2598610b81fcacb724a44938b95166258dcb29c9cb1ca626d2b26c929124e2e5459896372a421e9aa88d5211a39524e6068427072a005c00c852319f639640008e512a214d06331802503f933ce3818e4d02e210bc0e3859d0856245421982b30c3e4d045158cf30e5e524cae1936ca927187c0b887031c9a10bc0e3842b122a0acc2199341145633cc397841f0b3a1304a4996418036570eaf6802699e705c43818e4d0c3e0acc2178433038e10ac48a93410b3a33cc9b694d78a16009c9c3c6d51d3133ce30f81710e063934217842b122a071c2ce82b308664d0420f938728ca130401e9493003633cc494874d1c524dec00185f103ee05ec013819f02d533ce159861f172a2e5c01386d504d207b412781a3068a570cb038cf3137a535c4d256079366535c4cd55c393722684a6bc2f50551524e02880270daa4f2ea588002a70f51949c3852709764f2c9b653878982014c02d801b004e1b54a6b5341a8ca16746068427072a291400b80190a46549495e80bb1cb2349c01380010daa4ccc331872703c60a949c3823b2bae2004515874d12522ceca499341068a075c19b87858f0a54de4fc89a5185a25ba3c2c74d1252224c5ca9607290a17e495f878506b9524e19582bd016a05b46d094932b86521449f94b6838f05c43818e4d038e28aca3292b1083e10cc217861f2bfe149c2ad84bb26da54dc8d893caaa6f51945158a2d2c0e38a4713953712521d3c17682f5060e02d46f389df257a044c1398525089e088401381d70346135c4d853cb830e57ec9e5562d82f605aab0bd171016a0cdc0a955ff8a3a113c26095ab2a16106e01086dc838f05c43818e4d2562107c2158433085e0acc30f9465038e149c2ad84bb26da28ac20d87270e561d1caf695ff279628b451594652c0e38a4713953712521d3c1768a570282379ab03c74d12522e545ae9606a797061c15e8b0905da0cc4a8f8e2912522d74a5b89d313ce285c4de896f073e4f2aa5bd4b70f21581eafc8ce919e62722afccce9139d57b636a81ed0cc1106e48a87cf0daa106c2f886570a4a57a601395d3819e000a20dc7cb100209cc3e786d51456519439995e92c2e000c76f8033006e06b4092841b0282075c714816d0e9a24a45ae94931b42574aaf4c27302f6058c20981d6aa03286c516892916ba272c8e5ca2914bb19f488141c78e06147c28e8e4d02e210bca3292b1083e10cc159861f098256aca8586d70056044408c865b0cae000c0bd91cb0e561d1c3d9816b0396071c05b841d1c5228ac52e93c112522e545169501257e56044d98a1f0e762772ac0c67d145154066f587752a01472e08c8111235e1f2c7fb91cb10011c0e0b8861f2aba531c381849d09423034213842b072a005c21794652ab257942bd85932b01579629085e302220352aacd4c72ab1575eabd8026ab2b531caae874d12522e545ae878929f955ee0d182e305d60c94abd55558f9e54ec28e4ccda98e0e5428e8593148a546ca399555188d1c0e0b8955d0566187c7268ccd0e0610bcaa855898ff2179c088814ea92f295ca2f47038e06187c213842b072a005c217851d0a4633ec72c92bd0072525c2c880270e9242740d187f91e8a0c9417054978af65204a4194652aba2914a8d95e50e9a14f4a4b8a12ab035204ab188b90f4e25344768b870bf206e4510557589a627c2381d55d0c3e3334aae9575085e1c0aabad4c70c3e30341ca851d0b26) (ReplayFast.packedGroup 6 0x258a1aec2b301be16740b394031e7600843088605215e147c23080cf26fe000c32d835d0e56453631b94e286bb037c2ce851f019e031485782b302ce500c79d81190222190c3028733235e0a0c76f842308c2006c102851f0176187c031842f086610ac31b94650162178c71494bf1c524f6471495271d4624a459d8b5d11260d72822c995041226621aece29229a1dd41ae83591bd61e2c11881e708ba21c443494e5104241142a389ec9e77167401080231c2a14743948f3aa807167401182b3222a1ca4857851f08c23854364937e81bf059c21180de9dcb009c0648cebabda006a381c6c90f99041e39c866d252d037e0b386110c0a0acc083859301be1ca425087cf02e21c0c290847d004d1c0e06a80e7085e10ac2f140df820e164c0b386050c3e147428f946508c254242178433085618dc317964f0bc61f8c073814f00364af46938081016a081439982ed0e8e33ac51683412aba0a7c515874f0e06134c4e189f5135a275c83680de8e071d34a01892916ba1e2c2a2854718563b94023410782ce0acc08387290e06446401386d529622ab2381ca450c3e18bca8d94730e9a24a459d87031459521e10489f099431cc439481a505d51c0e4f88209141d05c63988e751559041e0b386050c3e29140b8946514f21084083872b0e0633ac2bd87bf0a3252c400180272bda006c07a803b00ce328451f8c9f2a953286033857b28ca2914a438a1513ee328410454878af6019c6cd4ceb8c0a29e4210851f19d61ecca40d4b12c82507e0648002820f059c302817114f2108431b8433085e18bca328a450c3e13f43998283283e200476f94810af61ee4a5886610006078c0168027052600ccaf6801b290e041ca5fca3f13f226944b780431855041ea438a45020e4f62a43c1470161041ea938ea31252249c59d8b5d11262f2406c80f1016241043ba835d06ae37ac3c581070182117442694e5251e207aa40ca7905662b643e7541f94f20acc56c87c8a80727d44d689d72696270a675ca7905661f3456cc6d5004d1c0e675851c82e305c4a8d8a4528e6187c0e3c74d12522d74aae8a2d2a56283a0b8c62f02cf05c40e3872d093a0e5456c802300421c0c32f81670db94536a8e899082cf2b640108167038e1cb424e83950e0619948b284a1000605840f1870f0856109c00b842f229a10cc22b87310e5205c4159861f0b3a2c8c290864128ca35948b680bb26b206bc14f81d705da0cc4a0189d113ca25b44dd8289073e0d5482f888b1129500e522874d12522e54a40941f051226b44dc89b31f0a500aa40c74d12522e544e489c71386273caf5853f2805507e3a6892911262e541aa906d1f0a41e4a0194a31365500e6d085f90d0205dea018176a0f3278c1cf89b8a0db558c4d64f8598560394613470382ce1c3c0e384a1093a10ac1ca8427002e10bc56c914d08661ca40b88f852ac255943cd861f148a1ffc1c384130832018c05c870327760d14a9a94bf1e6a5262381c79b0ffe0e1cab087032b213e1601080230566167479dc6db0f9d3a26a9c898095b3071c24e84270032005c1ca84a10e5a059c3878ad90cbe1994679933295b3059c0e3849d072a1c3c2508427002e0354290857b0f361cc439481710566187c56c85930fde1644a408d650c8241b418c8e7e95b3059c0e3849d072a1c3c2508427002e0354290857b085e1e6c0b8861f15b21ffca4083870826106438180631bce4eec8364ad982ce071c24e83950e1e1284213801701aa14842bd8433085e1cc439481710566187c2cd8b2302a6359432094651d122b6402f82b71cfe3502744c9d1144228cc55b8a390efe19ac9f68f3b051226ea56cd4650c82291430f874d1252249c5e484cd00ce02c48f19041136a0a2464d94871199071e0b3870f02e2071c0118cfb1c2a11345a4842f08561e6c56c87ff0b2a3e1428f4ad982ce1c3c0e38cfb072a10bc753803d0f36008c70a844d08663f0c30f859d0a3e542ca32811102323fdc32b87b3133a02dc39982ed050628ac174ce890e9d071e0b3870f02e20acc30f8ad905d2071c83c879b2b5641942e4857b0b2241ecab0803d2a4a03d4226801b1f8610cc10e8221042e1904a0f94b126921cdc393872f23c60d14aad89d11482268c74f8a572b89556e001937b27825704a35ca2f1cbe272aa0fc6bb151e075c17695c7145e1d3c68e89290e461dec5cb955aa0f32b6417481c702ce1c3c0b882b30c3e109c1ca8017003210bc219851d0a46549432094651a4e035495e857b0b22000499987270f364194aeb85d10162507c4e88a4113ee26ec4f2896d051241e2a0fd41f124e547aa0fcb311792410474f89bf1c2225c2820d5a713510ba656c81670e1e05c4159861f0c8210bc21982e9083e3a9c3cd95ab16923f0c01e950901ea1ffc1c890490f6a1ee410e821729624d24397873723c60d1482089d1134626ec00189e514ae4dec1cf82a91c522e5ca355041a8ca000c9bd80271c524f041278755032e24a44938b9715124f044da82a920820b3239bc02900050ba63878427072a005c00c851d0a46549469380d5257a15eca4980bb0002166c01393330daa1c9c33187371646078c0a980b1283e274450a89bb13ca25b41cf82e8a83f2914a32874d124e2f244948893136a507cad35563873e275aa0fc28906aa0e7c708895ca61f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfaaf5c739124e24cc598880f1b0a25dc4e789c113520eaca1955d9a03e277aae3c61f0c6e108431794651f862d24abb8ea50e9e24cc4078a2f2ace4434a7c48d5aace3a943a78933101e249c598892f122624a459d95c712ee26444e084d31a8a30b47c2825f22a63d8c1fc90a5027223542a555c789fe57166878992807f059c317803ea08f273450889e1130a411c4b455c18b221782ad9c2e3012a0baaa9cc4eb238d3cee07183f8841328d4508820913e5083eb1c8a34827b44343d5403f9e7604f406f8167007e083aa78c66d0ddd396e72d94f11399083e31b8a2f084253ec1078b092a45544653b89b4841f108c31b8433085e53ec308861f0ff2083c515964f2a725444a9182ed1d0653cc05a82bd052601faa88c57b28ca54e445c951114555676250868caacf273c27f89a0aab7273427f899ea62b00c40014bf3a62a268201fc0df2ac23cec09e955d02ce1844159861f085e10ac211863708422fcc5849591007e55dcaad8929124e35145ae8b310a7a567445c87a70af6559cad3cf89138d559e215842f2acd5676ad989d4aacf593cab1c4190bc52fceab0955d0ff2083c2f085eb0af61644a9c88b90f4e25345c3955b01e23d142068091063601345f982e0aab75584b075539aaba290452189fb13d22634269959d062237aaa9ad4a72ca53cee0b3862f1e753e767ce89d4aa3b274c4e3853d13853cee09e80231c2a037c0b38f3b093a33ea9a8c12126a1542e1d589c0aa0f526452053518232148279dc63726a210bc21584211e7651945849591007e56a4abb8f89132227344bb89c7139e0c2c33690b8a9e3323c4e753518ff2187c9a8820fa8ca083ca8d4c4d989a343c4e98d3d138d04f60b3862f027952fe2ca85210222179a88ec44f2239083e522820ea237113c88d524f874a480e2c189c6a21b277c5bac3a51395240e10e8398827b240c06f813d29f6059c211863708422c2401f9577068a56447258ea326e52af60758d269207037c3fc813d02ce187c21186371206059c215842f0726037c302964f0bd603c43a48397042e199428a91ae827b04f406f816728ca2dd430f84230c6e108458495911f1255dc01f8977138e26441858abc96eb037ca32813d02ce108c31b842116125644abb8edf085e10ac79d82b30c3e2dd48ec81b909a6249c6158bc9007a44328ecc44f0b221472886c2b3085e10ac79d8b750c6e1844302910d0002009c8748e4d240603248ec52038566476428c92bd2c9e104c17051d98a3e493c01d510da1fe07dc00150ff8cc22a3ca504b75894245ac5ba90af8e621ca473f910d0d193cee2ca90fe827b037c0b3813d0c3e108c31b8903a8ca2914515820f8e9a24a459d91d90e9a24a459d820f124e2cc4a908903299a0c441d28976920754843aa8929124e2cec59894cd041e0e944e989c7279e270a107c9d713ce08244ed413d81be1fe40b383930c221814159842f0856593c2f585950b2203c41cb8f45042e103418d866101222a3c17040df82ce181415980df28521e6c63b914f027a083c79d95d9208203ac69387330f6a14742308fc30c3e10bc21984230c6e240a820c51f0a46166c70a4903933a0d14a328a4501d65424a2681531205083e09e816701be1e6c8a78c772852181453c90410b3a1ed43dc87332962197c330828308c2085c7e1801b000603d407882990066519430f842f0866108c31b80b1148a083c4ce5041827a29e40b380df0f36453c63b94290c0a147c28e80eb08c24af400d8fc32bda085c013934902221ecc39982831dbe187c2178433084618dc5228db3133a5194481c0b1041f5474a78906d20f228aca6184e5126625644aa895d101e420a09ec16701be453c63b942905661ca424e84a1027a083c8b5853b0af6166c4814ca19936259a481c61f085e10cc31b84211f8628aca328a4529863a94494892712662cec5e4880f141e240c03f899d068a0d04a7a94e52082541c3454903a8ca339c346c0271942000a29dc7cf2a761482107c72902ce184430282b32232083c32f85150f9d083e0b88026827b059c06f914f09421ca463b94290566167479d80030f9e1aec3218021093a1cc439487830c2218142fa82b30c3e18dc2108fc30cb619940b5851b035628aca3280fb00422914a618ea51266203c1078075024a049c09e801b040a14ec34689cf13ea278c7c583a121bd1a36a618933101e3a9479f453b92fe284c8f989da841f2914a618929167651941a48ee700ce0d74a618933101e249c5e4892f122624a459d94e5099a1a2c613853b0b5a1bcc10786ec8d17257c4bd8ecb13ad14ee7c28c270a7616b400986ed12061a321aec9ed133230b44b140df82ce184430285f50566187c06f80210b3a500c79d864306ba1ca4398849d09421f2c3e79465000642bc3f1842f085618dc21085e30cb6049c09f8113028605ac00d81ab040a0b9417693d90d1628fc51d898b13ce1d3412f920312654f66a0489f709aa25b2345d46514561d34499880f0d1625dc4e791f313811a2e3a68933101e24a45ae87751bd61e2c22e868b1e7f277c8f989828d1727d43458f851e7d42bea32802102ce1844302861f148a200431b84210cb605ac0d58b091ab642bc9ec8a3e8cb7196c0f88521290f031400d50af8e9a24a459d8b091ab654dc3a6892916764114a4389ed2186) (ReplayFast.packedGroup 6 0x1f2c6dd9691947e28845368a329b77531cb488a451b76573ab48c7e30735530624e816d2b92164c1cd87e30bc151a61428cf695df10bc577535fa6be26e2a2dc9df075626d284fd09f13e94e86398872d28d12bbe24e803f08422a9c16e803f0566187c210862f15de12840018a4528ca530439887292742145428b91bb2ce20dba9d0c7290f96350c40096910a42032c9d04aef8942000c31784210c6e10ac39882dd007e0acc30f969328b616442ca851715de009aa2dc42b007e178c2f0841928b55a4ea3287290b26178c3e587cf024e1f8cb4891bb145a28ac752874f125224cc5ae880f23e657fe3b895fea3e728c44f091f313095a46398953b0a365a3e0fd836ead1310948dc42dd85ba00fcaa4c41f23710b7601f82dd08da46e2a34c027033e51da16ec03f05660b7480c837d0c3e5524b4486390c7e51a400191bb298e286c2fc8ac7128228b463187912ab3283c29e89f28a7703442ce853aa8d340640b3800323760dc4a344c2fa8b25584aac4a6d985e29b4631568d804e51dc73a823d0e315a2e01381a528ed5726ae78a450bfe3684ae489f7147e14f450a55cf948a288ca4295cead1300fc16e837d20325524a96861f1436519451589f1037224a45ca9658acff03442ca8520acf700f4615567186d607d429d94dd26cd59165168a2913e2289c6938c1eabff371c5145477a8ee009aa5cc593297155463649454aa93232401f552da376000aa49c65f1c9a1b72679c7711b8e24fc5c38a2b2b9a277a464c42123710b7623091b8807f00fc944966f11921c3c3cd87570eba1d7c3f287e70fd20b746b28427093a3a9caa8863f2a4a03d4aff847b003633cc9a0cd812a0933ce72885a51eda3b7c09091bc85bb2324b37870f007e0e3c7e1846105ba0e343cd87e90fca1d7c944863f19e649d4a92967b113933ce31f8a2f0e5a33cc83a50479f12556cab389c912ee26444e086bd1e61232601f86391191396628e852319f6394472c85a500024d0401c4c4d893a549426048c9a9264a2401f863f2bce31344648d83883e2c22626c03f0c7e10bc94494932cde1ff462695050e6a28b43b489cb1452286c4c1967f133931369449493007e2324b378c4d0a4e12ec9b690470c7e10bc3fe8b9d145a187c51794a71b05411e11096889b0728bca908d811b06252c5ae87fd279254b48ea95f8989b4a24a49803f0c7e10bc3fe8b9d145e3604464849d2cde187c8e3954911723134516894d12a623b44079645208d5526464841f085e1274260805b0036014ca4992892bfe000c7288f6ca92700fc31c9289007e18fcaa49492ab631cdc8de55499192107c584803f119213a483d805300b61274b379547238e10ac7a287572bc25a1a679c6391c9a336c32f93330cca1284ade802319e52326464803f0c7e18e49449493945e35fca9148c9807e59bc31f8639086610bc2138017072a303494482b30c3e2324aa487270e5a1474291949300723962aa4c019002e0e5479e9549145e0b74a9095b1298e28b445c8789127e24e44768b311d0229dc4e555b1865e336c72686650e5212848b296711ab955261ca88650e8a0a3471e9351243a56c42bd8e511afe197caae8bb31452555c49f893911da2cc48389548919300fcb378427002e0e542158c0d1e7a18fc217832f0fea422cb2787290e56549429188c900023962b44c72b0eb20af2adbcd812b6d5a1e24e9525287a3854b42c0232a11447627f899c99b7393488e8cdaad070a248c05681a6a201e2b38c32f17b610646a09351016d4a26944803f0fa23d4c3cd8c0d155608843028eb8a51300fcb378639085e18fc9448d3305da0cbc51689cb1452286c4c18e2513394a26516803f2ce259bc94456799436260c4ef893d13394a2631f86392cf2272c5148a1b1306277c944899cacff0bb47125679945a18fc24e8743139659e425d967d1452286c4c189df136a19f492c567d851a0c74acc87332cf7057c6085679885e12743a19551098259de7279584aceb277cb39c39f136959c601f87432cde109c2178f3d0fba2e64a244fab9f561e2ab37c633007d59b625489f0a923349c4f8509f947614f45094d27a92228b216ec7310a4633ec69341678e861f6c84f403f807e059c30f94651456156429394f682cf059c31782dca5af4b5c67442dd85ba28aa258cce917ae343a16ec2dd007e059c23685270c3e108c31b84b0acd7392c3c544b1a8ca598c2589669201e2c24b3244ab895627c2807d00f2ccd59a66a289c2accf1d3c1889640accb35144eb44b19a8a564216ec03f02ce12c421182dc896300fc21781670c221814159861f086610ac31b84b11455598e6a289f8ac730bfc4da560f9dbe4b32258d4650a9e164c236852709621f2c3a3960f16123dcca6c93d912522cec5ae95f52a6d583ea328a2d2be21e2cae3c93f170e1d3cb2082ff062226aa258c46d0aaa006c10b94650a9e164c29385d90fc60e4cae3955d2c1e12c4b088525145a51343c5893f170e547c3a782ed016d12c639487310f9e05c4556816b035658e4a04840d007a12c4494965b8e9e5904b26c31113bd59060dc897a89632cec5ae84b10f1627e2b1cc74d184e24a45ad89f8ac1f5194293850f1c2a58440118a2d0f1624fc5c3951f0e9e0bb46a055c78cca198428787b323621cca06fd4a7203d00fe0b380df2b8e)) (q (ReplayFast.packedGroup 6 0x10bc2608aa301ea3e5439954038c66017602e81c5007e0acca0194db29a652caa6dd1bb0a325292a69d5691a531cbc28c8d28a9831184ab454b3a95e1184a41d4af0a325294551836f03e607e400d80f50006520c98454af8a460dac33254a585365a3aa41c1210075518e2ce829d01a64394984540380ba071401f90ff8a3a147c42a844f03e603445648ae904422a3487f420f84f61c6202ec05d0c7a083a62ec19f049d083e62e803f041e0b7430f946506ee28acad68929172a286c4ce85ff26a305cc4c14c5d80ba18f462e4ccd943619cc5134c5d999a083c16e803f038a4d4402e8c5d0566187c217842b28ca41147aa852328ca534ca2c80cb19f60a6c1b981950036107ca01872728ca0a6c3a495c90b225a2aa01c0012b9215ec2c88b21082a1044a8b8e7f0d7628b457787a714da2534510951913dd4d4602e9465007e083c0e282dd0c3e36ec31e837f06e6411651595ad208324a45ca8e81a9b628b272bd4b3133907563bb8a2680bb187c159803f05ba083c62e8ccd038a01747aa8cfb0a46395c2b9864105360dac0ea8727291e16440138749033e5304b4541d5807e071415982dd041e3174666805d1eaa148c065861f19f6395c1bf801b083e0ddc1b58433085e15cc320946505360754a4741d183420b8c0e8816a83ab0004031857b0c3e164401395d7033e513412781d529ea4f640a790449caf15eca3294592906555c49f893911da2cc472b8cf391721e9a02ec64128ca0a6c30f851d0a3e36ec1ca80cb03de0dfc10e837314560174393962d0342517ca4b8e8080bb28ac320817b086610bca32861f00021ccc260816500ba075cad982ed1d02517a666cccd0c7a333401f81c518ba0b74159842b19e631dc82080cb05362adc36881f51b420e6c135824f0e3205943da87329b431b443f0964299e700fc0e282b32aaa36ec39382211b41333601f81c52082032c0688c5d0536000410782dd0566187c320842f08665194679857b0b36164c666837f06ee006c0a9841f00c6291482290c38e8e575a822d44d28be525c058904513ee58dc4dd50458e9e24a459d94e52bca430c4b4918d12c9333614d904101a25194679859b004e067c0658ccd083e006c0bd81cb04d20dcc39381d72bae0bb4a2f96911d03531c7404cf3aaaa36ec3a3837f06e6531ca2f949719e63a06b1494632402555a107c62f041d368601f81c505361ccca018da10b361ed4215968c9b430a6c28e8dbb1c2a07bc01294e2841f00fc0e2860518ba0a6c399861105ba083c6d0948f06fe36ec2c885952d161d226d0c6371b4136ee28e851f08c2032c00d4cf399e626ea6d4c9b7075627826d0d4590c0a0a6c39987350c3e108c2108da10af63d5429180cb00360dcc51788b914563a9468e4da18c3e147c065801b06e61fe4517964f295d083e01f81c50c0a317414d87330c220b7430f90410e8e03440658da10a3a166c2c987b528ee009c3cd819f085e10cc21184211b662914a8d8a2d00364e0c7348373041e24a40a983410ee22cec5ae80b92a560d726d0d0410196181414d861108c2385400d802503de4532679ca33147233cc51f4c5d807e55c47aa956897670a743994afb9b4217e4339958295df28cc50e899f130a26dc0b98d6c86c3323c35e8da8839707bc0b541c5807e12746dd8395038a46ec55641c59b76127421382dd038a18fc31c8433085e005c1ca84a10e621ca401f82b303960d841bb879b0ebe1f9c577806302a602e457d4361893a07140e58d7f1b76109c00c82dd0c7210bc00b87290c3e531ca2c836117663a043b4839b0f12234419d893f28f223b445b8c5d10553a0630f849d038a36ec31c81cb06c22ecca2c84a1298e0b746bf8427002e018c219842f072a00fc159875f0ffa3a0406885210af628bc3c48cd79172335a740cd7f09421274398872908321e2405c893f00f251e447688b710560b9462ece81050a41121b0c1cb094236ec24e81c50c72000c2b9842700320b7400b839508561cc401f82b32cfe0d84013839b03ea1fd41b785172c9d072e0e2849d1b7618fc31c84270032005c16e82b318ba065425087310e521cb400181cb0fba0e6a6ddc63303892bbe9a894f515dd2bee03c8aef85ca14ee5178a2928b652920e7c7710cda2bec6e341cb8f9624ac2cd8e750db5071601f82dd0c3e2bbc6dd81c50c7a466c24e8a45133a5194a5941c5807e12745778395094254b45778641007e36ec24e83950856128416e82b30006072ca4785732cfe0d849d080271b5e073c0e2824e83970b74394873109422bbca32803f1b76000c3208377093a109c00b8063085e0e5439682b30c3e453cb38853b148a054c0e5816b02da07449388de728be295cae78da11ada26ca0e5c64128ca187c0e581a11bce517c52b95c12b9f27dc4b689bb050a3ea2ae0c74d12522ceca728a1b231a289a6ddc49d15de0e54250803f2a5a00fc5778dbb093a109c00c82dd0c7a06542178017072a10ac30f8aad2b9e59fcae055cfa8ca572652295cf2b92560ca3d88f1168629b41045583ab06262aae0c7310e5a0e6c3fb95c12d1936ee24e8aef085e0e5421584a105ba00fc159861f0c8236ec001952d0ae630bcb3f8361004e4e840fa819f2983073c1274dbb893a0e54250952d0e5212742138019002e14ec5569465093a1ca4a6093a10b36) (ReplayFast.packedGroup 6 0xb4c3cd519d945e28ac31b94e50c5e073c01f861f233a0b4ca4754839a56289a8cec5ef0e5e1c9c45c94650aa61e6c1be87ef07020dfcad6801b124e124c59884732c5615ec28c919d0f5e0e74a41562b95922b9aa72ca2b0c6e073c01f861b06fa18bc45c857328ca187c48f94e503060564555879b291e1fbc1c08ea50502006c3a78493124e24cc2398b31101e112428d839d1a56572e4ef8a3128662612a72c61b06fa533aa41c36f1e8e4b328cecea529ca289a28dc29b06de093c57241cf839e17b4317851b22364674a6295caa33b446ca4985150a161134a414ee18ede28b228dc1cf0bda18bc77084a12a5a113c28d8aad03f6529433094c50db93b8601f862f039e3b842f6962b2a5a000c2268183233a2152b15c29d01a659bc56485252c465314226844f003658ac013509fa37607ec0b5844f0cc2092c36e41cf945e18bca3281cf213e5a3451594590af633cc4a68b870c0e0a3c45c861f1a3a0bb41b882bd0c6e17bc39b82ed0e4e46f4a8f9691809a2b9ab47cbd90f515a36396904515cd427e0e7862f28b2519484f857b19e625344a58b8716ba28ac01f861b030a2ab401f861b030a0634147873328b2519401f861f0e9a133cb4684bd0006034c15d803b0e9201cc9ec568d8a4e4db46ff878b2a95427e0e7803f0c36061484f968b89423fca84fd04500053a069b684c4839f18dc31788b928b2519430f8e81213e1c9c396872f0bde2b9c069966f06de3e3c2bd81e303fe33cc121894d170e5a2c51c8a3f039e28cab45cd1d29b20bb4171566f81a62b247c7852526da37fc07c84630af1427e30f862f213e15eca329459145622e468e949b826e267284fc61f0c5e3a0401f909f01a2186c48f94cf05360dba740c8b928b251947408a2aa13f595401f862f0442063c14d8001123e0dbc07582b3003654ac515818f02b2247c2b9949b004e093c20b84152cd2427aa95c49d26da13148bb84bca13f5164a328a2d0c3e29143a6892916ba1e2ca95909f1b8e2842b34cdff2a79595601f861aaac7558c2f0549b89161124a4d553d8bce10d42f24e81873a3a043d483bf2a7958ae08f80f70075578e398836ea12f1b3484b4dff8aa237faa67c221031d530622786cb0cbd52a62a784bca7ef1274822c0d3208a2b22960c55723714a267c7936ca35b00649604e819d4a56b45c38e80a08b149423191b8a01f235c00d4ff395ce3e7630d8eb5830a000a740c9df1f4228b2159c221073501761978c10807f0174236803f084e0accb3746119cbe3e72284ceb52cd2403cb3242b38c22181475c805d05a60aca16ec7310a223e3a159c605007e017423682b30c3e18dc16e850905b61554a60801a8a13149c9d194651d6a28acad6892916ba1e2c3b8850895f7590c0014509946635144f9403f807e4a2457d850900ba11b49fb803f05661d0c88a855926da149c30f91b9085618fcb388ff3298e28b474087909fe703448d6962e807f00fc02e93f70a9e41142ac85270566187cb4594592caa3fcc4a594a92b814fde3198afaa08b18e457dc05d0a9e1564284846d0a4e0acc30f904508462bec01f82dd27ee4e8c400962b0e8e1f2a9fbd36d2d1e4fda57dd0450566142488a87470e561c9c02e84b508da108c2ac854f26da12ec2ad861f007e0b7431e91a9086610ac069851301a2513480d94cf02a602c471495fd28ca000c0f782212d222bbc0b5819715f5533e6d095e3004d4fde2a7855926da406c28991a927464fda822c05d0a9e156429382b30c3e51948228423007e5a2ca675663833e58b2a60d66320354116b46805d0ab25304a3282b30c3e00fc16e863d208a5a2e9b681f32d165a3e39785f115be3e3ab46c05d08da4e8c01f54c1a8ca01742ac846d0a4e0acc30f86050c6200fc16e94c127465a2ca2c8a2d0f1624fc5c395ad14555a2e9b686652cc7144cb3854c1a6da127423681ef29822b7c8d4551b93323ea44b14ba9930e28ec50f89cf134225ac0b98309175151ce4bd89f313de275c7988994a08f411cad452758fd23012104ca452a3651ccb3192750e9a24a459d8b5d19fa0822284c05d056600fc236850d23521424b45842729832a94a60568b8a1a4db4b38d64315463e3ab21c29b03de0dbab1bc4f1238d58a6aae952b142255743c58dc7213d48863a29220abcb1cf47c455cf851e1ccaae4c9b10a7a26b2ae0cd7f19e548ce07a9232a74b4e942f154a3a9462722a8cc99502e625eaa72c74f124e2cc43bb94dba8b61eaa57dc74d1252249c5ca8a8915f626cc4b28c551335534e3d581c5191e4d7a93ac9f5213e351287fc9bb07562792536c1a3049d295652a875785f60bfc4bc436988ee11fc38c41c593c22f344db406384da317202ec05d038a00fc159861f21fe018c28e851f2ae236ec5748e1506d60dfc1108639004a0da4a63863f28061c9c51692012aaa5164aab43698c0a18d4a014063a1fe01740e2803f05ba0acc7aa90190a4633ec065836914da0ddc3cd87d10eae1d743af87e50fce49d4001816505c60dfc00d807f083e018c219863f016a14ea740c93f11da3a02a60c6050e6552ce3a187d91aa529b602e90ff0c3e18cc5168a2714da286aa01d57328dd43fe0e2803f21fe00fc15994db28060e041bf94c10035500e159803f29b655a4a0182b3007e536c0e282dd08c2146469483952746))) (q (q (ReplayFast.packedGroup 6 0x1a5446b56d58036052cb3456d383e6006ab68c693089a154423952119266203c4948b5d24221e2ab67c1cf14355b365558854ad97154c3f59214ad93113423956c78026200c4588a730912445c2df54a9893a139ca544cc38c3e330c01f5255842a4952b62d205224519d633a8a26ad83163c5399205100519d63bb8675039e519430f898314365b1cb609237145a5b1460487ab13be25345c3921aad83187c494921b0e9e277c18a89672c025b0453e56c79436187cb618929246e28b4a5385530fd64eaab62cc0906fa4432b61c74f062a259cb0090af294d5b0658496bf88de00faa68c7f7190305345fc4675944e073ca6894650c3e260c4ce8a1b190205cc18586690cee1d3c01f8929172e5afc4f88c09133a260c185874f12522e5c50d81732cf219d44e556bf8ab23476862803d055d19d64ef874f124e2cc44948b97172a1ddc68e96bf0f560ebc33a8045055d5afe3a78933101e249c598892916762e543bb87a52d7a19d426990a2ad7b445c1f94d1d8eee34748cd94a6ad770444073814ead7343142778ff6a9a328b40e794d0ad6f153c5c154d1944e51944c1899d29a2286ab5acb5d2d615ace47d8afca74b12745a6849909ce153c5c193a50e0e0444073803f029e10fc05284bead63318c50d56ad86161d3c5678928ac83502c17253df80324f7aae2c31106262552abfc9271662302e68789ca91ab2e1cb2d41cf839e28ba1b0cad7189d084602990c4839f28ac31b860d06c2084434b85ed0c3618bc0e794650c3e23541c390652a09235634b85ed0f06519427e822115561e6c3ff85a9209a1d5c48f95910cc21aec46a475784421a5c2f681851f8611349994211945608440e783610c1a302c14683870eae0c640c582bd071e3f0c5b3855d0c361c9c39685ef2a4a1cdc22491e3168a4c2c5d047578422302c14683610c1a187c3ab894d170e55fc5b386ab0c1e1ab474091b305da0c6c9ec8754aaff18bc1b094651f8615743cd87ff209a187cb2d4c0b8c6e302aab3d5c513211d5e0e7862f2aca1d5a605c62f039e0d8430f94652c82302c3f79567129a2e1cb56957f1b615ab6ac88f89198a271aab3d64118161fbca32955b2ace3e2463989c6ac835594a3295ad124e2cc43abd10d2c8108465158637042218bc0e783610c3e1d5aaf5c38f16cd1d5e45c9465070e57ac4e596ad1cbe254c40796af0eae1d3ab57c9b912ea50cc4d542118c5e073c31b8210ad5b36144e5421191725594a32861f29b2272c4938b310421073e1b09397039d5aa6011859519555a8e4938b312c3b529c09e436186c228baa88c5470a8a20621b0c361145529f62778a6086c318dcb51961d2a220d84317860d28ca187c53e874d2d525a9ab55c07300055aa68269600ad4f133c5228a611c513486146861b057a1c9c2f795b094fb5484b538a2d0bda249c598892916ba183453e86bb2492197c2268d2116125762690c5ed0c36063435d865f089a006c0c2857b0f4a53346ff8aad1a42000a924c669220529f62f689271662183430f8aff1a1e1e9c1ce83b3076a15ec9248a7d0cd2186c0c681852666113400d800301921284b3352498af60a3430689e328ba0c5c78e85ed051a562430d82e305c206340c287291bfe492400156a7924e2cc4b208a2d124e2cc467983b5076622e430f8a2914fa5a963368a2694fb24a45ae892f122634ec37684590b5a29f424356a386c2272aa88d61d06c218bc30694650c3e18dc4e595112d453c763078f1cad47187cb525511aa425a8c516892716625444b2987a5136a249c5448b311252224c5ae828904165a9c3348fe50d3634ec06c8e8114521b044c189f105fe15140868a92ad4f0a245c385ed11295a8e4e596a32d4b1d3c4da82ff1305298624e8a60ad4722e4a88c92716625442b0ec3610c5e519431b9522ab1343a4ac481a52c395a7e143899cad3b03b42924acf972e2d748818b130cd22b3ab33c0f90a3d34465568d1100053a0624e805b1d013486064851e912b22544a683570f52078c690558982c243a2a4cc30b062a255a108caff14ee25d4108898ea15f12742a795388c1b183401f4361a8ca187c0e7866906c21a648dc93a30c6e28acad68a2f12522d746df8a2c9dc33b84a6d43618c5e073c306866928ca187c85786372372005c232847108d6599c519898906e2290451c89e504be0d842bd95892931599eb4e83712ccd5a76a2c9465093a413426280590a3a38a43a6857b124e2cc46798a2eaccf5164a328a2f2d3a56242bd8cf3129a252c5c38b5d2cce1e244f35589ab121482b4ed45928ca29143a68929124e2d745988789295633cab20c8b915fd42be51581cf0c1a5a7430f862f0c6e5a7c1b986b5002e11c423290192a5611ac2b9945928ca42bc2bd8a2f117233cc68e894d170e5904b50c30b133942be80c83bf0a4214740688481215d5a0617582e306425a02b4fd4590cd251945168a2b1baa5362b4ec62f039e18dca2c866928ca187c51788b9044a1ad400b846508e211ac5158ea51a3a15ec290958928b23a943a78d1d12522d743c494aaab131fe42f084f52b115a6e4948b5d0f0e28b287fd0ff14815a669b68c16ad2f114c80c569581960e6ab49c0cb18914c269848ac8a603166c980519d8d9e1c620e7c03f039e46742f6861b04422aac1c0801b2c57113480c952ca9cb) (ReplayFast.packedGroup 6 0x3746b8a8a0f14520cdc1f580810c3e3744267843509de10bc3a689f1294e24a4493893116762f2447184cd1e2e019cb8e8a7b028e59ec6d6571dad922d226e8d715141e0cdc005861f294e3b3c3a68929124e24c45ca8bc911c6330c2668067016e049c6e84f178a4e156455589f1040a160c6c790a90b7a038478b5715866e002c2a987ef029a13d4a9e85910b2a3504a208026987f30fc5154ff189de12f261fc0871fe222e4b5194650c3e28a44ef899d144e0c1c3bb866b187e1d3a7f8ca2b2d462364a32861f09fa3fc4b8a8a7b155203d4b8e9253893a494ab8ac0872e2a1ffc7f8879b11b15c56b5188d928ca187c27e84f52e2a29ec55497172e395c567f896a311b2519430f84fd007e5c5455394a92e3b277c4ce89f1221a272c183877b050e1d3c1748929124e01144498b311a1e18a43d5571b889a2a9ab8bc05720f55c3e541874e9fe35a8c46c94650c3e2aac1bf8ff0ad7f277c183899c9fe3277c4ce830713963fc43a748958ef60e941438894ad4728ac46c838711b2021c30f96bf0ffe5a8a838d4a720e15a8eb89946526461e6c1be8fc32aca11bcb5396a30e995afe46c96bf2e1e52a43ca803ead7f23640e780870c82519430f96bf27b21d34494892711f62cc4b8b88b914520df4ab287a9237e58fab8bc8d92e2e5c6600b8fc2ad7f3f0cb5f8fc30926002c27a843eae2f29ec01f855326423f0c3ca971589265b22b89d3232641236646c8a2eac0308949b652418a8e490246cc1cf143623640438a2b28ca187c51496012dff3b3c3a656019252249c5168b5d16622f243b7867d141e529c3d387ab1a7635dc77c84d70d8215049038a929a331274b808a7d2dfe4db246cc1cf1436346404381cf14561904a32861f145228b433e876f2e2a5c5c4ce88d90e9a1d3cb0084cf09b60bb417a849d0a9e259c4da814d001602dc03a9713252a5c26b84894aae271aec45c91d92e26009ab8bd4651456187cb8b874d2c02136c24e854f2e02259ab8bc08711b328b446c8a28ae2b28b4514861f0af623643a69601099e136c2a78967029a505e2f1842b2951236633e970a8a97067ca0b4013802623642a553bb89424eeab89c3c7034609b41278daf03ad314e17a8c529d8707ec0b54d19810e073c51594651a323b0c50d57118d06448e2a08d3a9d87187c5148a2d13be283ca538ec30ede19f4494892716ba2cc4b6c8d3b252a1eac2a085430d82448ab86c5f102d5346604387f9039e28aca32861f2e1a3464b87c4e70a9e1274857907b097a016c2158f449a3328a450d8a2d133a277c3b78d18ae1b021c0e78a2b28ca187c5148a1b145a19f4b00970b92525c265ae8dbeae0f256c674896eae0b154424985e0810f021c51757039a8e1e6ab80c4ef238d5bfe112803eadfb1a4cb3756d18322057c0ad96d0adf72e5c66841cb8536072ab6dc7092db62e4a988d3110a3d5be610b872715414b9e13886cd25cd323628e8c8d0a415bde2ac92150f362e4c6a380eb287a43129d4c5cb029a4ea2b7ac4992a7a178408884f5029d48ae9158928ade7374c3668e98976732b45d956f1893a12f2b77c0bb29fd5bb618383f0add7271c1438998a4970a5c92556e99322407c4c941bd892e06f2b73c5410d0e34eab72c53d13e15b862f894c12dc15b8e00196e1804e1b34a5856df868a2462b6ecdff2db703c42f3566f889a46ea97bc29d2cde4bdc01356d1a372113433240878c7a021c51556cb804e03447c79698ad8f000c747c5f105363a3ab62d1bb285f11349d153a5853a59ba54dc76f127e3e8433ac3ad2d89021e0e780871435094e9b68a9a810f19d40438d13093a187c129855916c61a4490a803f1f8612f486287eb09de3fdc07a83492306147c824801b000200a42d2955306fe4c2c0d382e1285d094e33a80870c3e094c33486951ba634744c18a2d133a0c2c9264e57a746277a68ed36d093a3a0402d950284a7094c33a80871a26519430f803f130628b43b78e57133a05cc185874f12522d745cb83b91a39395e516876f007e519430f8a7d12ce0c543a7892716621eac8dc8b092219094e043857b04a6529a689c693089a125420f855708e5094e2a78b830fee4e92043c675039e519430f80871306286c4f882530d2200fcb6196cb141e13747e18e569a032a9c4e5425393e21b8430f8a2d0ede094c22b8495037a283c66284dd1252249c4988b871af22d7459888e3245e1e9c68087aa84a728b43b789f10dc2187c68989df04a637bc5078929124e24c45c384dd16ba2cc44718d79245e1e9c3d586871a031a2411c96c684a73404494825316ba5b3e3348dbe9a03187cb0042538fee12643b7892704a62cc42ca85911a021e9a689c76f2436344c49489cb172a46e4664899cad871a4422684950aba11cab60c44d2d431254239500f904a16fc615c8ad091121466e9900e810f19d404396cb294d021eb67867528ca187c4c18a2d10a2021ca5342359f1a385c1168235037521463a796c32d41021e2bd825313be0c44043425392522d7424c81bd0ede1fdcb6a86cb0d9a009c0a283b90bcd06f6349803f2da1021e2d4861f12522d74b6c89f10ede4814499880f124e2cc4497880b0b1e134cb6d88032d82214412983ad07ee385c09c8237037a021c61556db93e21514a7b56d98d1236fab6bc45d0bf15b5624c87f72daa)) (q (ReplayFast.packedGroup 6 0x2d749c29512ae2b556451a570fad6228b29eec74727b95bd6511912b13dd5b8e4ee8a0d136649cc4b256c393ce285c4de927312dd5b06494938596ba4e12a89d10114454e166148a2c91ab021ca8988d52d82164c2a99384ad83021ca8988d52dee291431e87390c3e1d344948b972d822f0cb3d56c18e721d344948b9715560e34b3dd6791395595e3bf9372ac5f2b6c3a395ba97872f0c63b55bb8046009436783df0f994e169c2872917114e163e386f718ed2356a8981bd010e187caae93852b7618f4a5c8527145a1ce43c588d5127d52e624c85932a7a52e427a962f0e52147c07396f4ac5f4c0481d801701ce32aaaddc087270a164ca8996b6a70b06f439c861f2b764e12afbc3db0f91570e1ee8026ab7728b40de95c32b765542ae1c1bd12522e5450d861f2cad56ee01f846f044a1adaad5c74722294e1652293850e99544e04387d32a2628b2aa8c7390c3e1d3471b863d14fa56b2a89c087037a1f4c383803f0fbe1ce430f95132d4e1d344948b952c95544eaae87390c3e18f4ad6892929ae2724754899aa9af2e54a3d538592522d74516932baaba1e2ca8e94852ab219cc881531193c228444b489b724e704d46784def8e72187c6f74709860e14261438fbe837b021c28487070e121a446e98693037a4c449d19272a623164c2aa929b8296179a939c6690e72187c07c9273148a1d344948b5d2e1d49ce24e80f52a06431268ec337083906f628486951ba61c243838087037a164cb6e41bd810e14243838d1d1ba6032c98886c90d2a1a440de9273156e4a6a988d0e50e56354a94dd0b31c0e2152939c5091ba6347404386c90d2a12742ad825314f21674a318027248b0f5cb634d1d8a121a4433481bd0e72187c31e95ad12522d744e59103145921463a392a48e1b56ac78b45098e1a347404386c90e1a1f8482c8509093a00fc4288a79004e368421a84bc9e2f127472cc51f2a121312428c0870fc2396436490590ab64db4428848f29ae416494d87cc8e1b142478b96f70e192e160608b8504c53c5e04387d30e1b06f41c98509093a021c386936d10aa518c53c859d2dc5142631e85089cb3005c00c8e5895a7544c5694509837a021c30f85091a3a1b243f09059248a3c5c3f08e590d924164b7087390e4e1ca439587470cc25364993941f124e1f340018bc90af6164c07a803b148a339a922c6c90fc2416446b848f270a1c9cae14d1d810e4914386872706ea5542284c1bd010e34742848ad3955631da284c739037a187cad6892916ba2e5c68e8ad3007e021c36485092d82006c988932b0f8e164c5229272a657187c04381bd15a61f7c9955273945a56ec3c587752b2e264493989c0a6231ca499585930fbe1264988532b8e7256b44948b97265656eeb3c951c8a13149c39c861f15a61422995cea52bed2b4e01f8ad32d862a9a569c1bd1a3a021c364962f2656032cb3d971d15a6166cadd80872e3a2b4c2ce859b0d921ef4b8a86610e5e0dbab8ed6e107b25292b8ac1f9004d59ee39387292982425cb3d562f9bfe381aaddcae30f912b4e043911515c6113c5694d1d810e1b243868d1d0fa6544c98087c70f921674add850b18ed56eeadd8026aa270054364872728a3085c9a44d1d87261c3604386c903e61984331844f15c61c9c6949114837b06f43868dd30d2a3472386c63d0e193a0600a8e808e1b06f4689941316121c32a09cd1d00351c3604381bd007e1b247b6951322161c343e393012825442e10880028e1b1c3404386c91eda00fc8859119222a504e2ce94d6a21729f4043910b000631c41a3829328260f6cb174f178f924c0494d420f945a57c43c341bd8c3e1ce40438f17037a083c522874d12522d7433494512e1f5b54516523f801a48fab6ac7910f121dd4a8e56a3884e10faafbc7390e9e24a45ae95f69cb3554472c801aa0b30f3c2ce87cc841f416401f820f2d822c229c2d29b0f91416631e89f120b24e12b3dc0270b3a147a9c2c61f010e06f478b9384aa1f349cafa53858e72349c2845059a0b2005c8dc532b807e1b24aa8801b0e4e1134b64950f0e1a1f2282cc20f007e5b041bc801a841f06f40438f17041e1f841b880f9235a554472c85789e2f1f4cb894e598e4e1134995420f837a149c30f8f1712522d74afb8087037a18f472c80f9235a1b24aa885790e4e12546a9820e9e2f1ce46f74e59837a46b404386c901f255442bc87270e5a17c4226866303f2374488c9367222937463de93850a4906f604386c90b261f7c0de90b31cb25b546e84e599ba61a542aa966901ce147a6e8c7df0d92164c3e387470e4e42cc3e694c50cc239646e8851e9cb34dfc1b683de9ba337fc10984990e31021e0438a2e97d7015c929413981fe04e20e7c559093a1e6c1be8fc308de1194a9290c4810f073c50d8a2b010e5194b518beb0cd226744b3830d0c3e5c3a46ccff72879021e5f596a3010e519446c8a29133a259c513830d2319340627184e113d9236601f8beb2d4623640e7808728ca187c4ce8967061a1d3c4948933101e396426d8f171a02005c00c844d1ba134065a48d009e2f2ceca5490589a03283c4ef8e8d1a0139664b385270ab232cc4f84dd1ad92122ca4987270e5a523c72c4c3fa566126c23c865e97d728ac0e780870c82236461f971528ca187c6e88a270eee529c7678beb19e5) (q (ReplayFast.packedGroup 6 0x17b40de95c72826183430f87c70f9e1f8c1ce94d72e7a2e84334860f0aaa5864af08731094245ac290865529415786399851f006e5782b0cc7392b5a24a44998b5d101e440caeac9cf12ee50cc4e054138da6113cb92531d8a4a54ccae94df78da637da924cdff263a1472696c0c50a41071ea0981bd0c3e071c924435f806234b429284630a3d071e1af81bd2826071c36d8021282e183478b855708a657520e3c1bd28260d7ca0b87390c3e008c23e95d5148a071aaead55d0c1a1ce430f849d1e2e1494a8484c3099e1d344948b5d07730ee451655c78c6e505aa09ca2d2826505c31b835f010e1b5436985ed0c1a187caea87290e8e57c4ba1892916ba009cb0c861b22ca199422695c7030a0634001801b019e599aae3cb5d2b8d5756a0994170c6e0d7c04386d50da617b43068739037a187c522874d12522d7401395d52be2586430d96810942000c0c295c79d461e2ca8e8acf2b8d5a0639991af02ba000c0c780cf235a147aaeac5ed07ba1f2c40095d50e6212846ad800309f6003421f92b309361a64234861b02b25a02aeac5ed2ba9504e5168087282e18342f6835f0da61b5431b861f004e5ab43a397432be224a45ae96190c364594332844d2daa0634a0956d5893a1e2c2938a4f2d72305ab56c49d0bda1ce48d796acac3319a47f286510f0e0314293852086bf28b40de835f2dfe187c924d49104110d7e0439417037a4f84b7f87390c3e29143a6892906be2d742f6860d2c324bec3e787292bea149ca8e851d0a3e1134b6a802124925202b6ad4b91fca031401356198e72187cb7f81bd148a1d344948b5d282e021c30688010f9a535c33496d486bf17b40118025089e199c32f81e30cd23f941af839d0f9e1ca4b0c8a7886bf224c5ae95f10f0e149ca8e95c90a420a2405d835ea97317b4a5c56ff810e06f49f094170c1a5bfc40087cd0f8e56ac39385272e8a55743c5893f170e5cd2b7fd6ff282e021c0de93e10c1a187c31b92fb0f9e1c9cba1892916ba5d0478b97452e8d5d064948b5d093a1834ba0955d2e8e293c60b851d218a13bc06280cf1fee5d2c00d84651f395d2e4948b5d031a186cba4c6690f115d1e293958aae871ce4ba15741893a5d145278c17086a5d02ba2c55b26da3f9474882150cc15d060628fe52d924dfab7fd417010e06f430687390c3e008c78b85270ab65d043e6973d2dfe562aba0c087282e18340118f1726da149c0de93e10e72187c40086372e8224fc5c397438e9a5a9ca6c574188021f3c393958b2e7f113c10c573d9fca535a9f0c74727c21f3ab9dc24d21f95ce62379737844a1ae2b9ac7390c3e1d3ca8f8d192cb95cce3699605889e388aa0bca2d282e06f430f87391452286c4e5867d2c0a440ab98c02700ea0a348f1572f9542085c1cb473b943e27244ee873b13655cb608a811f016d5cae5148a1b1396524433e87750f0d5ca68af89b8957f113455f56ff927e2e1cb7f572796ba555aa0bd72709ce2d342a797290222505ab94c54f0e195c9e51681bd0e72187c5148a1b1d9e272c33e94190e995c962468480ae47005c2388c8cae431b441e687ccae3b0f6400193a589424e92a87d50f13e15b060888026837b18bc0de56ad93062674b5689caad3b112400d565988c61492965c51f25961492ae3c9950a7a2662ad5cc17218a046ca8454d78bda5314a5cc66122ca186a9c2cab70da20f5cb63946322570a749444707889e1c1cb4e8a7895a71a445694fd98efe457a630c24526de142c90a48d58fa61b243488ad30f8d06f60de8a2a8e0f374ca6047018eea2d74449910306ae19a47ec41bd9436235404387070fc206f439c861f2256164c6049385078a1f343808a27297231844945385810e1c1c3f0912b0b262ff446a81bd0e72187caae922509324e14a5cc74d099e3dcc9ec538592522d746318a2ca44b1ce491289cd25f226da895c70718121ce446a861f148a1d344948b95037a5962630c7e118c228b287ec3cf004d235646a8a1a9c6f1d1c87e48d5810e1c1c3f0971d11a93186b5986bb0f99235631e80870e0e1ce430f88d512521d3471b8d190fc21ce4a6c874717fa43f4980859d0da2009a46ac0870e0e1f84b7b8a2d16ba318c9c2470794364e1404388d518c2164cad5870722560df4a6b81bd0e72187c31e94b90a4e5b04b8f95c718515c7e26989f8ad831ce4b60874c98c32354895837d18c2535e383808729ae5c762c996b6a9af021c38396f711aa44ac14793852e3e167431e971d29ae4f461ea874727a15c7e9c280870e0e5bdc46a912b051e18f4ad5971d29af535c50d571dad4e00fca89c46f2371535e39c861f0e9a24a44988b9516ba210c6618a7d068e3a0ca898c63007a5b0a9c2c1bd144d44aea6b80870e0e23540de87390c3e18f4ad689292e3a5c7ca5c8527270a44aaad5c3d52b5544ae4f98a3509a644aab8fc8d52e3a535c630c1bd0c3e29146308a26ae3b021cb7ac2d327255ad6b5a8a26a9af187c31e87072dee06f4a6b5551850a3efa944c50d25111c1e04387d30fbe06f439c861f0e0e29143a689292aa2318651687390e9a24a45ae877118c21ce43a68929290a5bd2aa8ca3513e65c548954707810e1f4c383803f0fbe06f4aa889292e1f2d74b878a26aa27431460882bd03024db2a6bca1b145a1ce4ad694d712514e1639c95ad1252) (ReplayFast.packedGroup 6 0x190407d815d0e72021c30f874f070e21bcb23851f28de5a9c3a68929124e24c454488431bde272c912942d29431dfc987d30f119950b64f082fb136d48964e58739144e1dfc4f8930f26e537beb2387390e1a5bc48629701004210ec01e93c110e20aec15b916d03ae065c4da8d5913bd21c64e389c1135249cc4ad474f837a19040d780fb02ba021c30f886f2c8e2e2428f87d70176212ca3787392cba55e439c874f1252224c1a288710efe37ba438c345285a1ce43a78933101e24a44498b97172a48944f089b7073e21c2a37c747235e55aaa28c0232b3d50b639c899f2cae2652a0bc74727bf0f6c3e751af8e8e46561ee87ce90df05742ac8527037a03ec39c861f148a311a21ccfb513390d6e153899c86ab147c1a8c22101d6006a07dc15d037a03ec3208087285217b434b860d0c3605b43ab861f0e7256b44e581d193be24a45cb93de81f7057404380fb0faa154ca9e81790da61b54b608521038f19448a741798aa61f548598b8881f7057404381e7010e071c36a86d302ba1ce430f84390e5a1274522874d1252224c43980fb2e261eec0bc89cb2e3229ec7e1844d0a42199405d81e303a21c8c144835b2ce626aa0e8c7390e9a24a4449967506a905e639483192e624eea07dc61f010e05740e386d30daa10e424e8a4510e6128439887290e5a06bc4e581d12cba009c07d83450e721d34494864309fa23344ef87390e9a24cc407886f06a205e406d83f2820b3eec08241d183a229ec328865b81d614820e8c6d50da61e6c3dd8d65004e000c32d81d090e71284555850f0d3e54cc0014439810e071c0d7815d0e72187c21c8b890a3e14743d980bb0cae11343998fc305063b7cb2e874f1252224c4e588731bdf37bc1ac4873acba190c4ef886f933a1ce43a78929172e24cc4078893172a59cc438484bad725bc221cc087038e1b54369815d15561a7c21c97130f66212c0134857873e417a425d1af0cae4c7221cc15d155608142ac8527010e071c36a86d3035e190c39c861f09fa10e4522874d125224cc449880f10960d14b2e89cb10ae37bc1ac8357133a1ce417480dd2cca21b61f883f3045203f44374857acba190c27e802701f6267439c89df10da1ce4174874d1266203c4948893172e2e541f9887101c205e2425c7472b861f2a21cc79702b908364d889ad131e3d044ac41c782ba021c0e381e78fae3d6a0e3c08702ba10e430f81c70e5a1ca485987cf03ce46547e1844d0cbd079e52281af10e65974396879509fa1ce43a6892913960d14449839d0cc253140f38d6503c6085c07d8355003603644ef81798e721d344948b9727be1ce43a68933101e08344948b950182212c4268857103e05e4b6b94f690e71cb41ed83dd0f2a079a434c7391199079e3308df703ee59820e3c15d03ce021c0ae88691252224c0e38873139637bca0b851f017653fc4ce54179556157cb7c8ace9bdf59d44e54acf8f2e1f1a439c08702ba1d1c3e387cf0f2e29e49834869887237ba0e3c15d035e2b3c0e381e783ce098e28e844d1f85079e3cb9712838f24cc407892911262e5c5ca808702ba187c4e5965d04c61c9c4349029089e11343cb851f03ce03140e341e78176190c4398993004e263c113839f03cd21ce05d86432cea277c438c7232dda079c114835490db309c836486997122aac2af945084c724a45cb965d0c86272c499880f11262e543e387cf04c60f7c3cb930a84c70e7411387970a3e02ec4ef81e7a7be267410687230e725bb41f982e906aa03840f3887110da21a4410885710e605e4131867f0bf1504e4ef93df989e2672567c08702ba1d1c3e783dd07b6272cadf87470f9e0f741ed839d0f8e1e4c013892911261c8c22785250cc602ec3e1c1e306a910e624e85590a3e1c3428e80c5089a071e53d937e82bb28b4a0b81c7037a571c826815d010e1f0ca1b8acf0c1e4f7c39c861f0e9a1d3c26793d905da3dcc0a684391a814f7e0de87c302ba1aecaae8929145223ec51392cd8cda19227c9c31b00f134b6250847d29cd209e39785ef25991f0e04381bd282e071c0ae955d2b8e1f0c30687390c3e34b43f187cd0f8e1c9c3958f930a4e37fc9ef958b05da209a7c9c3ff2a7934b60de9417038e0574ae38acfa09a272c39c861f2cb624a45148b5d2a5e289a3e1c60d0e72187c4e587c30e5a42cc3f18ea52b5a24a45ae8acf1a591f0e30f89cb0c1a1ce43e187270e8e53647518929159e26723e1c7390f8e1f3c3f1839d2b5a24a45ae87c31a5b267c6e389a08f870a1c5ae88930f863e4c1ac4751a2d605c4290847d0db5183e3f18bfc842b1f8c3a8415d945a021c10a86d5038e505c2f695c72826183439c861f02ba1ca43a395f1004e34b4924861b0306063400194d9019e183a0aec087042a1b540e394170bda571ca09860d0c3e009c0ae84a1000634b430d8185285934b67f286510aaa34b2a16c4a100061b542f6861b22ca060c332844d003604fcb3487e3072505762f687390e664924748815d031a000c76f80cf2be25364307c51f1252149c5ad4215810e071ca0b95c70c1e0854516460f8bda183401094b90c1e3f9434d8555018a492429087290e62128432a942d28de000a10ac087038e505ca09860d29421ca410a8fe50aaa03ac28f42158bda186c32f8661089a0854a408dff0a3d528604381c7282e))))) (q (q (q (ReplayFast.packedGroup 6 0x48fc07d861f0cb718fc514867d220624fc4768f6113050fd607d863f01f6272c91f8a29145e28b41fa8a271172196c33687750c3e260c6c6952f13bd196e516866d13e2283c9178939166231ca1fac0fb0c6603ec91f89cb07ea26d432d863f145a28a450d867d130654bc92c89de8cb703ec31989cb145e0fd44da83b11b0248fc51687752e56553c49c43f5a47e03ec7ce96470c7e35fc516923f145203ec7ce8a1b0cfa1d1451789cb0c3e260c9c1952f13be4434971825f22061aec4a089450cb6244c4078d3907ea120c8435647945a27c44e587752e5624fc49c8bcb166258665078a2f1afe53346c791fd873a47f2af9c2f10612256248ec91d23114a963a18ef30f8e4a941ee8a968e1b153ca54842b210a2d34088870cabd30bc4712441b8046106aaf0c4710d7157564fd88bb12e134ce4fa88bb12d5168e2f785a2987f1d0c77987c728a24a7a3acc32f1a65181e91f8607007e107cb9b4607a47e03ec276849d2ba629f425e84c3001a155c9b680530c0e1c9c39587592be646cc61f843e8c0f1274b3b84c28c07181c3018d20aba712742a795cb89d212f2ae3c07d00753e762f6860d0e8a0c741468d231e3a12847ce55bf8e6e3042acfc4f3173954ce00b8019089a15449248c8caa5f13cc3fa9705161138f614687452b122c5c71e811f29ef53141f254e7851a0c743a1930710ca38f473f815900ea49b2a6bc7dd17f9504e3a2946f063a4f24a0954c386123ea2a5cc4a9174e57d2a37c74527053bf627b8efca84f1d145ce831d270613dca09c4a124da46149d9c15900054e0e18e8e4f051a56c4b3e534396ba318a72ece5d13854c2e01180170aa21124646523f8c7203ea658c4d3196148e63649059004d46be24e8559171137be355855d0f3531e6a1b905895f30bc44d14abf8a3a4d0c29240fb81f628aa287caab0a1e1a7ca99490daba6147a3a7c9e5073a0e7c3e7874713751d3657c890c8cb71cb42878abf1c45074629e92c882bb0a243ba9103073e509a07dc1bd010e057407d87510e9e18340e8872d0e9a50dc5568abd1556196c696818502e21b6a32dc15d010e06f407d87510e9e18340e8872d0e9a2ab455e8aab2852489400b82030cb52af635681830c351d360e8815d010e06f407d87510e9e1834859874d0f2a5a2a3dbcaab0f26063430d474d810e074439487cf073a12740de815d01f61d44522874f28521ce430f874d1266203c63c94f9145107460ae8087037a03ec3a8874f285218340e886bb286e21bc63c87b71712147c28e87bb0f6611f45478a452a1202ec39c861f157a03ac39992bd0c0e0bac9c189cb24721d548368929144e23ec3bf864f069a4dca3dbc1bd18f2021c0ae80fb0ea21d3c30681d1286e21bc30f8aab148a1edc1c689cb2a4e249c513899d104f1ce47da47b782ba2aac1c6808702ba06f407d87510e9e18340e8943710de50a463c8aab0d5a291430f94c312522e5c3db861b02da504c4e547b78c3e31e4043815d037a03ec3a8874f0c1a0744a1b886f2852157452294c31266203c4948893124e1d1c10185250176272c3db824d0496209a3dbc7390f6e17bc0d38827073a572ca37877f28660d6414389928f6f26147da8972840711f422941d182ba021c0de80fb0ea21d3ca14860d03a22e2428f851d18f246bc6f7923f0e4e1edc3ca838d1f86186c1408449030a06a4101824f2bd12dbe8628e8116ce2dba91fc51f01761d4452894290f9e0e749859509236248e630f87330c0e4e0c3aa89291266224c40795d52d5e572c144877f06b137be3a88a510a3e50a4306861f2a4e24a449389331126203c6f7872701d648965b3861b04420e426f7c51f017650a43e7839d1bdd46be63c815d03a2147c05d8087037a03ec3a8874f14a21474a14861f0e8e46bca0b87cf073a3b7c56e916b0062009c8de844905da3f0c3aa8929124e24cc449880f1bdf1ce4ae595d50efe51bc1ac828712e650cc4c94c79810e05740de80fb0ea218dc3a74acfa0be25a254eca11026a25a22eec18b2bf507460ae8aab071a074221dc04d0005074604381bd02ba03ec3a8874f0c1a18dc54e8aab0d5a1564522855f0aba50a430f9527139610ec393861b02da074221dc3410c1a021c3e79451093610ec7378c788877021c3e7835f08a6149491f8db3023617740a9843b01652a763a38ace90df156478b47518faa154c0bc94370ea21ca425087cb22d648e494f47518aa61f545c4474f837a190407d815d010e187c3a78729093a29143a887d707161f1c3e5943710de4a7c23e8c8c8ea3128424e87310e5a48946f786bb286e2a74556817d0ea148e623e8520953b1ce4522874d12522a741a2965d119a48e43bf8a26a4731ce4abc4a9d8e721d3449488fb124e272c5138fb50efe51bc4cd8003160248e40d08a9c9bdf12742508739148a1d344948def276652e4a508a26a9731ce43a68929172a27244e78c5b13994ecea0b80030e621cb40be81a1276537be52289cb133a1ce43a68def124d48962938a450e72311a3a7c1bd01f60574043861f0e9e1f5c7a88a45171221be3eb8f510e72149c623474f837a03ec3a794370c8252e4437851f2a125134386922505da4f046d680e702a552e60de80fb0e9e50dc32080870e8e21bc28f851d08fa4a7c36d8abd2af551be7da89a09bdf3ed4513474f837a) (ReplayFast.packedGroup 6 0xbcc4ae42db945a0b6c7c394d7256e4c8c176832f06720cec4e595352922272c9a08ce9127e21fc7ce553593de26544fa8e2512f54c8e16d8f870e861f7407d87669f0f28b495b8f8726460c7419a89cb141e277cb958967136a4d564a2880f25714c8e50782db0e8603ec3b584f91f0e4adc4e589df2e56259c4a2880f257226d414683511aba147c8d693549f0f4adc7c382ed139628a450d899d259e389419e8982a59f272c4f88a0f13be267499189669f0f283c16d874301f6272c4f889df133a0a1c7c38d9d12cd4ade51682db0fb21d0c07d876717aa4adc18e94752aba272c50d9491144e26d433992cea56f0b6c3ec8ef30e864c0407d876717aa5574995893f2a6a22dca3a8329256d54d698383451f6d0b6e50782db139628a451689f114365cac725867d127e24e45e58b312a6a2674143958d9afe0742a9ace4b145e5864a9a5341868a26844dc896b2bf20bcc0218e0aa46b20ac7d0522d9f42222c6345185860a010c1facbd11f410b6e16d8d7f29220fd21a8c05f057a3cf41a84d5d851a12848c293b31ab90b6e16d92b1245a0ce41919340a45b283c16d8d7f01f61fcc3b684cf2562272c5168a2f29222674a8294a7050e392c13c88cd245a252c91a52b18fe603ec58c87290a3a2c242268465092a1124389871d04821b7a02fc02b01d2017a16dcd7f05b61fcc9585415867a1daa991c2871f0d4ac629383f485b7149c16d8d7f07e93d6e4ad858320a90fd64e58a2d145e529c96b89de85b703ec5938d8105b60cbc19c950485b703ec1fa827905b6196e238865a87eb03ec5938d812a0a03ec3b3872b0e520fd41c2857908e2118c23485250e261c7412086df0046542406a800100b90fd607d83f504f203e46e985790cb711a438e43f581f62c9c6c0950501f62c6419787290eda4ac427c800d070a15e416ac495088103ee07d82d507ea12747a985590eba130460b84bd01d200fc53d968687eb0b5407d865b07ea18b491f85531eb548fe3e88def1de62a143cd869716ce080c94f80eb29b93d6e07d83f50c5a196c16a87d1183218d4a14860d1de60e74542874315561e641108e912342186c94f8c3f155a1cbc23e8abf237a0ca44ce89cb13e2283ca0a89de87eb03ec16a865b0fa24c8c1fa8553229e0894b6d8c8d07221d44075959e87eb03ec31f932305aa03ec32d8a850fa23bcc126839d247e3d6c1fa8345187e0f7c08d8a292b3e149cacb899d09f25634b2b8e412cb6097c9e381731435596e4bd897f20662552b2bc9dd1356275c4bc89db12ba05cc1788b3eab3f1f44542879b0ca21482acbc0fb05aa196c3e887430ed20bb4991923f1eb60fd45148ef3068a0e744ce959f12ee565c8f089c0ab3f28a4a7cd4f917372e6cb3c4fe7a63a1cb433247638ec610fa699c987139e26844f18303050e34ca1fac65b05aa03ec3e88ef3247e2a149918f5b13fe4a941ce86bb29d60fd44e489771322270479889cc87eb0b5407d865b150a1aec3e89323247e3d6c4ff92a51de60e74a7594731306267450789df12ce0fd47f3554f933619ac4cf553d807252faa97c99b12e6361c4c954eba9d627d2a73c6d3260d3d6e91f865b05aa03ec3e88ef3150a49d47ad929f08fa1e6468c54bf8942080c29253238cb60b5407d87d11de62a143039713253e11f49918d198fa23bcc3cd8d7d1a31420607580f11956148423a85e68cb703ec319865a983337bc7e1465b81f60b5432d8c190fce154c3cd8225191a0e44078953c991b154c1c58b4915d611aca5f8c8c983303ec31f8c191b02196ca824c1981f618fc32d80fb05aa579c3f3855309e654f446890808cb7196c6c080fb05aa49644e58a2f136a1dec14483b1145e3ac4a66465b81f618fc50d8a2f01f60b543038a2913960e1c4ef92591306196ca538a27117219ac60c52598fce154c3cd8fc308ca11aca5f9722a10f5b247e14d19aa1a3232386c7e72b3d196e98f97130c0e51bc39687951c79181e3f2838d15564eaa16ac65b0c0e03ec516923f1452272c50d867d05aa421c88142d5945a48fc07d82d50e1a283c30389cb0c7e28a450d867d0e861dd430f898309da1d644ef8d8d22061aec4a287cf101e0e749d68d1912cd181e303865b8c6603ea303d23f145a0b544e580fb0c3e286c3868a0f0c0e196c4ce460781f618fc5168a1b247e28a451782d50c0e289c45c96b3129631ca16ac0fb0c660b528f0c25f278d0fd61788303136a535c4ef42d581f618fc16a80fb23c2059c3a187db0f8e093435d8a2d247e28a450d867d13960fd44ce82870eea187c4c18d8d13be535c10a9475004e33dc3698a26a3c30fd416a8a2d139648fc51480fb292233a4843c93f10fe18fc7ceca1b133a260cb3c8e2529ae0bc44da43f581f618cc07d863f145a48fc5148a1b0cfa0b5407d874313961dd430f898307ea1f6c27987c717321aec6c689de87eb27c416a8a2d247e28a450d867d01f61d0c4e587750c3e283ca4884d10f0e24fc47688b7095a00f41fa8a2723c205b47ce89b528ea4b3a7cec31d081a49b21fad49113e228b450784d11452286c33e89cb0eea1e1c49f88b7095a00f44a2880f13061d0c1fa89b52106277c3ee8ef30f8e3d86369973a87eb0c7414694d728de304439684a129ce3cf4b9942d587ea267491f8a2f139603ec7b08a1b0c6a0b527b0ca2d1396)) (q (ReplayFast.packedGroup 6 0x30fe16d8607068a1e6460487e501f6324c3088c3f1cbf1a84958879b0e4e2aac3b28d33843a088438e84291a9d30fe60486070fca30042af8aab172608741108c3f0e2a37cc36f824b03b20bb47ba4c018fca1e6c5c48b930d4e1ca40758767084e14846558c0108ea4bcc2204d199ef25752649c9c3138e27044ea895b22aa26a261fcd811f111e6616d80fb0e861f443b38f9d0f325c4c197831d187d1e6616d87d119264a9416d87d11de62a14649874301f61d9c9e283271dd233fc7ce839d0ea24a7c23c84411a3248fc2938d330f32270c4e389c11322256c7a088bd917a38223ccc7430fa21d94267876705da3bcc1ce87991cbe26644ab899312e64c949d64e5f850e397a68cca8508fa303468c4799950a1f44779929f08fa0e7435d89ed13ae51cc4ca895f13e638246f7923f0efe228c3cc889317be53fc3968fda99270b6c07d87430fa23e743b382ed150a3bcc126839d1f9a4c7c1ef811b2b3e149c2ae855f1556154c53d82171fce195c5ef8c93067a3bfe51494f91395324e1a28eff1386264464989a89dff0d149788eff1ec33d844d54eff992626644ab8eff13254bc64d689ed13ae26544af8b8b9c122e2c36c4fcd85b603ec3a187d11f3a1d9c77983fb187d3e7616d8a850fa23bcc126874326023024ae183df1f3a04542a986fb18ed3e7616d8c090c0e235407d87430fa21d943b382ed1de60e741a284f91f9a3dd6a3a8f75135a26ac4c7895925e226da7bacf9d1926255c4cf8f7520bd4bc67da887b18413e764ca895f1f3a27ca958cdef0d422f7a93ec87b2cf13f364e189c7138226444ad808913513e7636c8f758efe3f027b0c9ad131e26c47ba8958880b33a48828fcc86a33e6c0c581e103ba09b40d642db81f60d44202832f05b61fd47ce4b1988ca185216dca2d01f60b6c1a8840516323d84958874524fa49ae197874513e235748db88b9141e1dac267853d24d54ac67b089f125e2283a8dbc5ed1a453e6e0c291b69ec303ec1a88405065e345c5174b1981f60b6c1a88405065e345c58c92b10e4e0e14358857908da185268bc7430fba1d9a202ca2d05b610143a2927d133a272c1a880fb080a2c9c3fa89f12922259c5b2cce916732e9c619440586a20b6c68b94b928ea10144e5899d01f63c6c4f887f5068a2ce488e8b651f363cda649cb5312cd2ce678d8b38880b52e407d8f1b0fea1d0c0b387c70ece10141768f61068a4a7c4ce8479192627c445d8966a973272c07d8f1b297228bc1a289f1133a26d47cdc96707622d4e02182f316a5345e5168f9b1a2d4bc6268853d0b0632e4b294fa989f24bc268bce4b068a272ca3a8d169f370d4407d87430fba1d9c1a2899d06760bb44f88e5f9f52259a68bca0f145e26d47588be2967327ec4d389bf2cb625c21a8c35114591c0627b968086a33e6c07d8b390e021d1418e828d2cae46146ae876b06a2175428f47019396277c07d82db1f362ce4b5696691afe392cb5c85ed2ce628bc72f89b51452260c1449083114622843808b311a2d59ce2f683331eee13cc3958b80acd35ab407d92f4a3ff13dc19a876c96732ce44e54fff89aa22dc6164b3993be5abc6bf80fb05b63e6c59c96732d7226743a285ed200e46148ff84ff064e4eec7ff8732a3ff0a1c4fd966912e146163a284f723fd2ce6b3996af1f360b6cb6a89cb13be35fc07d85ed068a27c44ce8a2f136a461488684ff05de259c59c8fa109ee0cf4033887f19a20aa40b6803d0c2e02cc0a48fe4adab272c4ef96732d5e5ae66bf92e3945e289c51488b90cda4b8ab57cf9b2d5b03ecb45c7db0e864522b39cf9b01f61fc4b398d7f2d163ba44e589f113be2674517918512cd5a2eb398d7f1c960d144e589df133a28bc4da839f246b0bbc91a5681867a1db28c2c3a5230959f67c382f912ad4bd63f884f309321d943b685e90bc21c9c97a81491bfe2c14358821b0e3959ce07d94b989e635827cdd4b914593bfe42b8eff11113d2614384d1026a010c182903318423e6c1d183a1172e228c1fc8a7304ba3d22a5cc9f12922283c26894b8acd30c147d456679c9a45943325665867a1d9ab30c9ed13ae27ec4ca895f074a3a347918ba4acbb0cd45e0554792ba0e7c4ac5341867a2f027b2d06d135a275c4af82f913da275c4d6895f1eca4ade5c5885685b70b6c516522d8fe213cc3b6934125e92ce614482ef24590b6e16d8b39256e551a78dc7f509ee3c6ab2dc28905e63ea2aa3c7f501f613ccaa3876d1afe28bc19783392a45551e3fa84f30eda0cec19c800d02ce42d4aa384429673286c59c89caacaf1d1418e876696734adc16d80fb09e62ce451496570e8a47fab2bc67d220624fc3ba94752c3326d4144882aabf3175c22255978e52147428f8395289a13cc0058da70bbe111a59cc2db09e61dd44f892b701f628a44ef89670cfa1e2449f893910fe222c59888571e6e26d4acb87db1afe28bc8868d0f117246144ce831d16723574a375185850e4612acbc76d173a0c9cb3c485785120be442b54d7872a10f295bc2db25aa0b6c3f880fb256e1d148a452b7939651d416d92b705da03ec4ef89b5073e0a2427994d720be4d044b354d78eea3f029a0c7f109322fe40568444a5eb1fc424c85e90bc203cc6ff814f0046008497a93238e3a1c6c34a86dea56f0b6c07d87f11f3b13cc3b64f8785de) (q (ReplayFast.packedGroup 6 0x4d1e317934696a31ce45a84eb7a8763adaa6cc7eb071a35a49d54815860a205233ac76f0ce9534ea8a911c90f31ce443c4d2d804634b297bc79d29a5480606992f69c7f38fc90054d789de585a16cc72705b14e463a39390a49b1894926524189c249026fcc7771bf12476177891ca9731e74ae05477802a5b72772cdf71dc90d76a3c835ca8e739b43c553a9ae0226729a5c2fb26954d963a39364a347188c8d14f3983163ce28e8c73d23a1401639c90049e8713a47a145d58baa57e22e7c5cf2751212e2ac884a99631ce465854638e7254a2a20c7392b594f9639c951ea79b1ce4a6c53c3804255ea174c73905d11d4e2698752a7771ce4ad44f858e723e129acc11b26b14dce26b93cc803b1ce400e51f78e724dca5ddc73923ed14fe29f8bbaa2a313448a84f7f86463dfa8fdc74123f54a5e39c92969bd71ce46f548078e72201a613c739184d4b9e2e892e6a71f17b4ba247078b361c1a3dbc7b718314dee3e9962ea6c700648dc533b89765a1a6a2c7391a894c96091956ea6371cb4b1a53198e725732979c29b28ed4bc63b8938e96a31de45a8512d89be44b2932c28724c94b4639f93389a1b13646864c69850a31a28c6c7392319342639c8d08a2a71cf48a9482f8e7220ba272c73909c93cbe75b8f2e99671ce46594ca58e723292958c4eb2e2d4a962ad8beaa50f0054b794c538e72314a922c6d5248908562cc8214a4b3518c564523f8eea53fa618c739186148ee24f937aa4370c7ca20519f8e8e48ea8aac47126c542a62f7931aa103127c94341b98e7206e2823c49d26753f9e24c92d09e271cfc78946478e72191a7e7c73924353f3639c8fce9ce717c47394cc58e723312657c739195d29a639c8a689f730facb3e4f9d8fc25c8255ec5ef157905e62c981789eeb1564b784a57853e295a0b8c72d02e13d6e14893e49e1f1d149e14d338f3a548261fc79d1afd2186112919e8f330a1c29e87751f7116ce19b929887ef1bcc2d983f687470e8c09690de8e1f011429f90a88c231a5c430450f8b0a0b6e09685bc84c71f4cb178747260e448202fc0fb05b6017c3f3855317121ca48a4405f80be143c16d80fb187e5c4c6918263066a1c3a131c2db00be30fc6998799263e098c4e594791afe1dec3088f9d2999098e16d805f2e260c746ae879704c530fe3cc82db00be143c6bf80fb187e3004a824c3f9a660b6c02f931f0a1e30fc4e589f1141e277c4ce8f4912cd30fe61f89ce9a671e645174d238bda1a5c3ab861698030cf427c876b0e4e1ca460086970c2a185c210818915560d52600c33d1b721c3e3cb870e80bf017c07d8c01191b1d146994c03ad5646f2600c7991afe0b6c60087e92aca143c51788b91eea272a387c4f90ed61ca428e92b329ad017e3878f5b05b630043f3850f01f6323402f8c031395017e3a2831d1aba147c28e8d2300be4accacc818b0c164692601cc0105b61fa43f38c030f3235fcab28fcd074a58747878992980732343a287990e1e3d6c16d8c010fce1fa428780fb18060c741468d5d1f36147c02f80032b3200c40c591bc9fb71e546ec8fc29f9b3464a664f15a8f225aca2e8f148e1f1c3c7ad8c8d0e8a0c741468d5d0a3e1ccc02f85f302be0af2646c2db18021f9c3cc8d7f0fd255942878c8d1f9a51e44e389cf12b626a44e685831b3e31ca7e6c50f0f32559416d8c010fd235fc64688b90fce51e46c28f9d929a2f2ca538ca1994226d2646c9d512e227a44df82891f82215a387c79905b630043f387e91eb655942878d7f208e300c45c870f0e8a0c9c9dd851f0072324c00a92bd01aa046c1728283139635fc6468c02992703ac1c8470f98060d143878c929ef311943594f759b0a58644a64f5b98021e5c16d4c0393f6300c4ea4d3386523672646c9df1d62343a61fc9e3074a53aa601c971134e27a450c8f49147930063cc82db01f6300c60087452cae1d9c19395e69807154c92c879b044a32346b29081072130063cc8d810a1e0b6c07d8c0117121ca43b38c032b6a306461f833d2a0930fe1a282ed1b02559464986112cc2546c61f88b91b0a3466a778952987f25c44d3903313d1300e16d80fb17121ca43b3879b044a143c359846f08d6300c6b2833506664692601c33b06724692600c2db0aba143c3cc8fc318060d146c09565145e22e44e5870f9d623612287c79905b603ec3f286071812300490a85270aa635fc387850f23863ba47c489c3138e27044ea8f5b13211c3e2f692b08a1f1a443f292151556085c10e87150d9a0884387850f1b7213e40d587650eda110c39387290e56027c054866502d6144cb01450f8fca48543488aab042e1c3c30383450aa6087438a86cd1afe1c74110855f0a4e30240328c930c22143c39386650a263e2439587290e4e1c5435d871d187e0bb43ad8443039205ac001938100764bc468c89992632269a68cd5d50ef6346261fc76d086e0782287c7670eca0cfc21b81db035a143c2f894e898030b6c60486070fca30042a9879b1aca2e4c07880eb0bce12446554c0185b61f9407d8c3f0e8a1d9460087e50d421e6c6998aaa98031e646bf82db0fca03ec61f87450ece0bb477491c30c0e3004293855d0abe2aac5c9821d0e2a37cc36f953d00420934125807905d60a0c7c489c3132222ec4ad4c3f85b6181c3f28799187e272c6c08db91f11) (ReplayFast.packedGroup 6 0x5c661ec96feadf31d0c169874b1f5a27c4b7c8a0d290a287c268836d183e28721b6c36d2e2f2b8cb7f9245804e4396922829d01a64392b7fc0d1294a5bcab7cc2d313e2283ca488a290cfa59943c856f38b3a5c72b78c4f9282b18fca0a436d8b36446422786d316062ab4aaf8525235a57841b6866291b7283c3fe8a2f13e2286c29e94a713be28a482a90910cfa259c49f8db911b53eae1428fb685a71d2c7d68fab0fca0b4c8cb56dd889e1b2ca59cb0300054aa63a2829505ca4aa41754fab945a27c4a598a2f0ede283ca488faaadb71eac3d3839d2dab1aec74752358ede0a141d59234ad7318e46ce54b38e963eb4898c74329661f6498093672261509e29e92e3850a4b2296cc285136944c63ec94b328e23bca71ec4f30c661db22e5c05f0b2a16442e583870b2615ec71e8a2f143628b4514867d2e12594a2e5c32f0fea1d1405e828d28160b8c2e59131004d35766ae89ca9c7b18e48e04d5d80be164c6bf857b133a3574a1396af13be28bc51683a525b21eac3348953101e5ae451492e30bda3ae40c589831c7a420c4da56b9a84e277c02f8593145e15ec5168d7f25b219a42ca859117dd509e3f38c18a3831fc427984990eda469c2224f0389e6248a6aec99d00be164c6bf857b13be28bc7818a2d1aba3b8c4da4f039436017c2c98a2f0ef616542c880271afe15ec96c86690cfa19cc5148a270fe21b348e094271e0535763f385531f862bac990805f0b2a1d1418e8efd1aba5752b57c7750ef6290a7d6cfad14553b8e3bd82891dc55ab659d903ea5f71f84b569301156e4becab756ad8fc21f2c98092faad0f062cb39cf9b19e1591e34b87572caa348ab17caab0a3d33c60f081dd047a06b2443c13505f2215c4438cf0a4d74fb414682e51ff256fa5e1c38d15562f0a427c5ed109d3eb6a74926b1f594c3e460894b1b1e594c8fe87aaa4d7017c2bd8a0f13e2272c4ce8387145a1dd49878d7f145e3c0cb14926b2c8d58a63f98639164d3c0e4e589b51e06594a987c7750e86166c2ce87dd004e4c3cacf83cd136a51d451487c905121b54b5281d0a4d71d14b2e863324d54c3e3ee874307964884b1780269f5b017c2bd94e9141e27c44e589df133a3eb4aa98d7f145e358c3bd901f129a252c5e58d8f00ce21949874fadad0e28a44f88a0f09a226744ef89cb00be15ec3a1859b0b3a009c7d6831d051a0f6c9f68ff92442260c556824b04be1f243e88d27145a58a449f8945116e203c2568921007a259c93f8c109f5b1d0c268899d136a59cc7d68967145a1f449e45687933a272c4f88a0f0c0e3eb4516568187b64fb26dac3331b6959f64b289b32ce7326c4468856acd346dca375629a20633a4b14867d236e5212b32c93f2cc322dc81f565b853201e27c8c2891f22326aabdc74307b655eab1ac18b23c958be12587c8ac3b4fb4a3754e991ee28aa630cc61228549d62a987e70d2e1e6a71dc3390c7e1db25f7cbef004d23dea748e3b0b2635fc2bd89cb145e3fbc4a595d90fea23dc516855324ea2d24237846b2c3923de4f88d7f25aa272c517877b050e246449c8fef129628a4881966b240a410c47b87aaac3b13cc2f584110eda18fc2e756178eca1db43a2833ea9df13cc5924bef8fe218e424c8beea9d727746108964a38309bca75502f911a1b6271dd4e9141e27c44e58287205e38ec5178d7f0ef63fbc415894b127e4704693878b1459470698f8c09144e31cc5144e3ba05e1d0c2cd859d0fba009c1e687c9151e090471d947506462344170841d01e202740a84e3b8b3616740138743205e1f741e687c90daa289cacf8a2913e2272c5078e3b0f32585c51695b5143540be4e5857b13be47045178d7f205d4b3e4a5901ea383277c4e589f10af61d0c2cd859d004e089ca77947507b655ec51491c106524b3c3e889fea59f283c29f828709a2349c5168ce914ce3f7c49f8485024e04b445b887f152612b477a84f9007a379c4c151c18e86272c4ef828713e2283c14f92cf12ce28b4182813518421f445cb91c12c33228c79f54ef8b3a166c01387431396277c4f88a0f0f3228b4a7787d114523d244b38f7d1396277c7a489670f3228b43e88027053e286cb0b8a2710a226d41cf8db929f1585e143877f19ee36e44c154ef8e8627c4abd839d07b626d404494ef12cd57e63a291c0a5430f349504e3b8b3a166c2bd829f1c760e2c73c802724ea4c7cada87dd0e860f343e48241083a0ce45a4838910c2065423281712bab55ac2914e3ba8f20a1c3ee87431c76009c97d896f0f922a3c36a955d146a233462f88c1137a13341918cca9c770a1c3ba88cd0e4a23045a584cd00ce1e644b18027193638ec4d8909d12fd573619d84f9219d57066198970ab5b25c464d89beab3f1d0c1e6957b8fb255be36887c8aa5313e4005863f1d2a169409081171b4d54861828958a38318fc8e0551f850e308449e89549cbf1f943168e5eaa371f9431d9664a9df18e427c8d60a9d718ec38a54e980be28aaa6bc273031216caa01c2210c392eb624a8bac9f171ce47c5481b8d86206a9fac29b28050e8e26b83a2a49b002ca6b51d186964fd28d1c303249916c639c85b09bf319ac6fc4ee5819e3b927a1c31123452dbe3bc91d096a71f9c7a14605850a2d4a301c6050c051ede3db8b6e8ea71ce43a953599dbe4d6200ec5a90039)))) (q (q (ReplayFast.packedGroup 6 0x2524896909f19e246e401e849508620014349844d2d921494293857b226e275c4fd89ad1b46257c1d582f923d620f40455137895a22cc483cbc9194123c639687270e963eb400188f107a25872478c8f127020ccc0139309089e241c44e88610e6e198c1b18864920f1cb4478802701a6113c292847726124e0431d88612c661c5c1b181c1244123c61e9807710c906fe3a58fad00de0db4483828f11e2181c6bf837900061284069913700462524a3c909f237200f407a8693089a5154a5785250d76149c2bd81bf11e727b44eb89fb135a27e43b788f2837f12b445988b716622f2449f81bf212256b289bc02726122184a60512d81a61284147802312920aec84fc0d3094200ec733920092930134038803a920f1b340fc9452837f279c0df89bc86db14ec3a58fad00de241c3a1894906d941160138ae32dfd25263e89712920f14ec3a58fad00de35fc48387270e5a17c41be8a0f0ffa000c4f880d309a236d4a0993c9145a252429e904501a60a3c8dc82b7089a00ec7338524a08b1cb444e91b9007a11342568525116615ec5988bc91fc33b84ad649078a761d2c7d6806f051e3f840fd837d0ffa411484f816b120e504c0d5824904962ed2483c9f10cd21d2c7d6828f06660af401e8a0f145a241c88dc76f145d41163a58fad00de14ec7f0837d141e05f40c096d1237219a42328b030d7628b48228dbf0f2214f44fd504592722cc469e8a2e9fc31d2c7d6806f06fa46e41bc844d000612840698aed0a4a446ca494f47889a46e2576c6b92bc22bb2050c04d014200ea6e8d6f3004d348630591b88a7714ec6908f471fc218cc396874b1f5a01bc5739045225a0cd46e8512d8e963eb444e91b9009a108430e846b234941160698743051e0ccc6c990450b3616743de802706de08ec12181d89fc33d1c3968d2100de14ec57387430e963eb414780d3208a167415d803b2cba01f27a3c74b1f5a01bc29d87431a2206143198f469cbf005c72f4f478c2e544c30c4e5f802a1ad2690c74b1f5a01bc29d8e5f051e0c741ea92711a4217bc57380d326c63d1c1b74d2180de1d2c7d6853b063a49c472f837d0e860a3c7b5900711e24ecc7cd8f5b0c1a00f46908669141e27c45138a2d0ee2241a72fc37d0a7f1d0c29f4dd1851e41140698e67056e00ea41cc015031a2c12305c6a31b1114ee517853b0e963eb403788390c160df4a2c8a0f136a277c516949111e733645e7460b8c5a1d2c7d6831d1f3623c44798dd10316182c16ac00d05aa46e26e8d1b90d4610846a748f38c5a0c747cd88f10e8a0a3c6e8818b11e646f26e8c62d063a3e6c21d840c91e31d14464d007000514ee41c874b1f5a01bc1be828f0ffa2324478853b06663dac3938fe091e31ff419a8e5e919318ccb2b48398e963eb40378839119223c241cc06f0e963eb414788391ba21ca48dc8fe38bda1a642268e4d19b6587c29280d32a593dae31a83331eed397e3198db69ba32ab45e348398bda0a3c0c2909f10271a648dc42d39f36000a044c61b007e185a037c74b1f5a02244f8899d00de0b4c5168a0f29221d0c29f8a272cca440229fc5ed21ca143c1ec80270b361b4cb9f844f0f8e199c5818aad1ba1143e87291192dfe009a037ca0f13be1d2c7d68d7f145e01bc29f8a2d29221dbc3c5893916622e9411c850e8a7f1aec72f88b90bda1a5cb8d865e80df28bc507806f145a52443b78cd91a7901be5178e5f145214fc4da8f3700de15cc2f68697200e5c6ca96453f8b0614fc40983ab050a0bbc4a6895112a621fc44588e3101e3dc48a890f31526095e12b83f080df160c29f89b51e6e0a547b58a2718e625344a88953116e2f2c471880f1b1e4544033883916ae01bc11383ad1abe0a5429383f105da3f8c89682e49fc70bb418182e70342260a41cc06924fe259a037cd5f09a220a441c806f095d3dae2f68697178e19840fd8aac8a1f1dbc2c1853d09a2424482a893f1272250c5e58b3111c6363c5e6850f107537be7c781fe8dd7238445285b90dd5321e3a2829505c5300693f89bc9027160c99c41bf948652ac99c400790262064003816f037d23ce0398ae691e318b442748e981960dba46dd301004e219e2ce884587b21f2a40acfe30f210b4e3e881039bde2a9a044c99d1436277c4f882d3011235fc46d9529141e20544c1862304be05cc1818a2f0b0614fc2688845114a23848a88c010d82321c2fd88e911e223cc5e48b431086219c5a581bf2326001c0218103226e3daa8c9c9830606204c412812d1e7d321e34086e3152604b42df4c01929a2444311825f0b06454c3d786f3192e0eb43408e86908b188c0b99192902b283c51785831afe1d2c7d68815129a31cc5138c0112ce4154422806b0a4e019c4da8f37190d205631f81af09a220544b3800b09f24a72643c295064e321c1728249034244b600183d326112116268912d108a1332643c745052a321aa94c2d31451300631f95291801022650d899d11b61d2c7d687d129ca2aa433482d30112277a420ccad200d02260448a0e902b22dc420887f102902264f887d10e865c844528911145202244c1830304be188c66740898fa257e46dc89b512ce0224648839d0af63bcab92c2570ddd5c8626887d111da22dc420887f1452289c83e8983102a5be66dc896691b7267416996f911b628b2b7cd6f91459) (ReplayFast.packedGroup 6 0xe6c00b8dff08a65d62bb0cae700060a6c0fa836f11d2032c5e98616ad8f00942f681f92d8e092cbb0976380062ede14e8bb6ad8f07e42f68bb5053a5b1abb0c29b11d24bca93ac4f30c6649fcb9894f503565d840138f7d0b221ca49d2975d24ea009c2c8844f23b221849d2952caec349fc0d5863309e61f9ca7a80270b224e94bae975f889e181c2aa973b1bfd5d76573975d0c32185472f82b2aebb1084552800311d2185c0e586b491d3247c47482b2a9eb1654068961f02865874b388dfe8ba349fc319800509e6002c380833d0fce5d740108d410ba24e9403f94f4aebb4fc40d6817f22da0782204c4910b221c6c13b84091bfe179abadc1e3049d5d660fa836b155d37a68dc836510c237a2aa1c76f2a855d5e39587272eab07e45da575385d65d468a0836eae9f032c5e9523193ba48d44cd4af581a22b24b54851f15ea1cb43304da38ede48c2697cda31a5d578eba195e30a3d5d3639491a90a3d5cce4fd89bf2e66269aba5c9f9134a18144b75747847e1c6aba2c9fb137e269c6488970ae872b2453f57418bda2c241c1844d0d324ccab9dc5ed03e63f9433257358fce236ab99c60512e15cc63f38102953f5b2454f8614ae570cec0a684f701655a3e3b7968ea4c70a149314607959254b43038520ae431c9c8d488610a261992911c29506de07d40b092a92446321ab7fd0090006034c9d28525089e58f2b7ec8b90f511a363988e7f0d1a0ca48a056d1a4ee000ab64c61904461852b37c28513392f7645c8bdcac3b0344b0e967eaccb0a1417781d0ac6726b47ff8958ac3f03449d294a5000558762f1845f2d51575619e8e12ab6b034414a83d306de3e3c9d28dff00062bd40b096a92442005c1cd559f8fce154ca72837707022a9c2358aeb0bce1784b3f84f7029d3de61c48f792ba9563651e867d1449562600b80150d71335e66b8d3aaaa711c435a554f801616cc0ef8159032554a613781a303bd543ea878a2ca4ef17bc93b55138e3a1c4c120827aaa17157c5c954c18ce6267aa57c78b1b7e5c543399484a0130a6c8045455888a110c233849aa8a70b2c789950a984327b44ed896318422662a13d72b1459504e4eb895f05f226b299cc327209d019607b80649b270c9c6c952ad946a26944f38a3b1e62262a8fec16505d547ce14a83d1255947ae4ef8a1b117236040509193929e244c51391519452260c3358d86a26f0bbc17b8972a26311cc553512daa9e268284fc9b3136e19ac4dc500181ea0192050d45b0141377e2af8aab16ce377a7bfc22103293b760fd958923761984643844f049a1b72678c223032932f612081de97a708941cd48db955253922bcc797154e113480c453f997a1ea20e8ce0b0f150016002874b1f5a0dc400285790fe61d2c7d681d10e86236a0e8c53f000a15e4604874b1f5a35fc678945913e2283c4ce8a1b145e289c51694910ce634ec0e8893f05060a1445b89b51e6e2f4c7bf83bf1db933c66bf80050af23024370864319e227c4507899d145e28b44da876f050a233444488c11296363c69e8dcd174a0b0c7f1cdcf183533c6b1480048af300143a58fad06e215e25adc9f1141e134450d8a29145e28b4a48867d095a2e9c91745798a7e00143a58fad19e215e43a187dd078a1f2c63c87c90b362a3c5ad837713e2283ca639475133a289c51689b50ee2509a2bcccf10af200143a583771f5933c6002874b1f5a4c7c6788743078a143a678c53f000a4c7c50789f1145a1d2c7d68cf1145e1dbc4ce8a1b145226d4142867d2b193d1e1428eb099e3283c3a2832316e6019c5178bd38a7a1dbc8688d8e8a7f00143a58fad06e214fa479c44f155d14fe3a58fad0a7e44c447948dbab3e236a479c0050a7e56d43a58fad11e6283ca2c8bd328ea28b44ce8a2f144e26d41428eb11a7a35d47db881a91e718b42f6860b274514fe4f8874b1f5a0014479853f0fba31e43a183c50f921f2c2cd8a8f16b651d4ada8a0f133a28a45138a2d136a0a14336877103a12d6e191927091e714fc00295b50af351645078a29145e289c516949118e619b45ec453f800a56d43a58fad0a7e00143a58fad274606fe0df85788c0f032c7f24579955a3f8a29dc33b178106fe34c966e80df14940658578800b27c40df874b1f5a44c429d806f037e181c0028b5b00de06fc303800528b2283c5178a2d292223ca5adc9df143628bc51389b5145a5244a53867325d523ce5ad88c11296363c8fe8ba491e34414490483d93c22a748f941bf837e27c21b6c3d5249506fe507874b1f5a01bc002837d09a25912050c8b90f5d00163a58fad00de0db405080050e8643943ec8bd526024d9a050d6fd23710016037874b1f5a06fc00180a12aa60db43a58fad00de0a3c29d8607037e1c9c39680052706000c41e93810142034c1f3802726123e3c23b886104f618e438b483d814215ec069872d051e2524091900128f234a401e90190a4e44dc47940a181a61cb40504005837e1cb4037874b1f5a000c06980052aa602867a38524800b1d2c7d6806f051e14ec1b68607037e1c9c478800301a60ccc31d876b099e1cb46bf800507ce4c249d285270af623cc41e8cf1113a028401e9136907b1cb415d803b00ce13344608a2d22362d6a002c74b1f5a01bc147853b06da181c0df872711e2000c06983330c761dac267872d0046)) (q (ReplayFast.packedGroup 6 0x11140ca863903a61c747ea8bd285a318e43f892f50b2216545f786a50d6237fc07894ee8133001427980910c721fc43b28745093202649168595037f439cba383e68133001427980910c721fc43b2876d23361264a7a922d0b22111404c8195ac2e02b4a7785510a1a46a204cc63903a6009c366871a812335fc04c819501220b741ce85d105a20df40df45d1800a46e42a8844d2cfe406487394b285bb024404c8d7f000a0b441be91b9136a28b416e94592aae24e45988a2f0a232f744ef42dd8aa228b422690192c5619a4517876f28b61e2449c8b3100065b543d442d1813218cc00284f32372124c6f04091832a026400284f31afe1c343a2831d2b6a248c048839d2c7a0b440dfd459037e290c5118a3b13ce262c6fc8a3485a300142c8946f089e12846f4952c81231d1400284f3063a1dac491828f05c60b948dc83790aa2124c90e91e5057a01cc04890850b2239fa0dfc2d1145d065604c800509e649d46bf8195037e28bc31f84f306661db43f39459051e2e043938f6b28b60b46b7e9727129506fe00284f317021c9c31f872923721544249844d23b2524c237843c832b13cc31f83330eda1f9c51640999afe001404c839d05a206fc16e85d90ba217543f385530f3614441bf8aa706ca11940ca85230e5a522455645d1800a0b440df8d7f2e6a26d45168a2f0ede17444ce8fab0f11174691889df0cfa48d44d042dd85a202641ce82dd2e6506fe1688099073a00146bf97310bbe28b4517876f0ba217b41ce81bf298a19a434d8dff2a8636fc2bd893f128a215443f880f0e522ab47819489133a277c176816d0d1906fe0df85ed073a0f9c0d580230b2a1b7430286690d3637fc9248607264a1ca439886551e0605ac6df82ed02da24fc4a2887f101e26744ef868d99a20fc44dc825f12e9177e002973105a202641ce84f31afe17642ef868d28b25ccc474852715d240041f34ae98b2a0454b0e48e999b25bf2346c00501320e7416897310bb2177c6bf85ed0d1a5314334869b1fca37fc06588e90a3e15ecaa1974491d300840128aad02fe4e82346c1bf0bda001404c839d05a25cc42ec85df1afe0f9c01185950dba1814334869b1bfe4924b3f93250e6219540bf816b032e5ccc6df893f111626744ef91892c6518162ca96231bfe2bd22efc9f9137a26944b786d909aa222459d95368bb313cc005833d2e5a1762168c099073a00142798d7f07a60f4493a860527ea1a3401385910baa0f4c1e88027052a1d141ce96ff089e177c39684a1155a0b44a9681fb19e205aa346c0050c0a13cc93a809907a20f4c319800d004e12342224605800a13cc93a809907a20f4c1ce8d7f24fe3bf419487e7004e16442ef85d5945e531c45c85d51459177e3a296ff089e1cb45568b031dba1aec3348a2d145e17563b797090f511746b7e894b027f2d74aff4099813204fc51782dd936a27c44b3945b0c0a267209fc13f004202642e88d7f000a17544da85d9145a28bca2d876f0bbe15ec16e8e5e8bbf28b4a2d8ee128fe286c33e954285bb4e940fc85df0aa237fcb9082dd2d75177e9d28ae9000623a42f88e751d1d1766279863f00161c0419e84450bbe35022eac0990ba200143f3959f11b636e42bd91eb145d04fe04c85d11afe00142ea93f513e226d409f863f035628b4517896728b61dbc34696fd298e22e44a7947f13be244c8fd952e827f00142ea93f50132174427992ad027e009c2c8848d28b2531c4da8d7f27fe178c29385d914864b8c4d345d9936a35fc45c85d928b6368a2ecc9e707565d2a09fd3f509e6008c2ca80d1274a01ec092813f1f2a1d942ec85df0a42385421e52ad800a17549fa94f5004e164422793a500065294ba791ba8bab02642e88d7f000a14444da85d5035628b4517945b0ede1a3472fd4c711725bf44a6894f28fe20ac48982852a5d1a36a7a80270b224e94001829b03f617c4474816a8bab0014279863f00161c0419e85d50ed652d4acb40998ba20014279927501324ab400693f50d1a516451788b90d1a531c00284f324ea4a7430f8e5f14351a360108025052a1d140fc836f01a61a34b5dd00900054fd627987e70aa60e0455384931e894ab614a874506520b94911cff92d55397e95689df145236344c1409989e649d414a874501321444ada80270b2212349d2807925520bac06596bb034e05640b0839b0bc6059416e93f48a2352d4acf409989e649d414a87451dfa461419487e705c60b94ada81a7004e05640b08073244605942c8848d27ea032c2888bd30bc600fc04c843e8ba3001427986332e62174472f800d2c2e5b1c22285d70b9a2b24bb056c79cbe174400297310c665b1cbb481ab2eb2009c2c893a52eb95da6b9895b52ed24b6c9d25769ae6256d43a284f32da201e4954959d2d76144428b9767891a178aadac5952b695b1e00297312d8d397e2e8800509e649d472f8021200301f4bb384a1053a034c800803aaecf2b9c01080250006067c0bf92f2aecb26ac87c895cabff57fc5134e5f800a13cc93a85d12e6218ccb639759004e16449d28ae71cbe5d7e6aa80029cbf397c5e95759ae6218cc279859501a24e9403d8125027e3e543b285d90bbe3784b5456c7a9ea009c2c8975ea9eb1654b0f52758e8a4ce22e8c0052e6218cc27985d129ea49d401296c72ec20a740698f8f06de) (q (ReplayFast.packedGroup 6 0x3bec0b280029df70c741468743162e3bec1714bdd8c1a1f445168eff0c1a1f643ed849d17ba13b431984231c3e42d42cd8ae701a61494959843c9c7313c4aea4e0b9c161e425eec16713be3bfc30687d90fa21f6c0b38743093a2f7487290092de6009c5dec49d17792f7627694c717ba2984a0a8a1b14522674aff8e3913052f7624e8bb30d5e531c276947523a6508401f876b05da289c4da8a1b133a57fc3b88285127e2f7486651eb807a149c26051d3a98e42147208a2912ce283c50d8983026a188c5409618977b166c2278bbca383054c07780f309813bfe77f91d301f61d0c278876b067a18340b387d914c247ac8e089dea45b17b470f51eb89da474c07d860d0fb21f6c0b38743093a405421190b51c3e155c261802328a217b45739509297e1f3a65ec027151e32f28e9c60d0fb21f443ed81670e86166c77f84f114c228b48f589e3138226ac4c9941512f20bc471291d313b909a60f68269049d47ae53084f1282a47048e9c6332169470651489cb136a0e7ca7c515d809e130a530c4f1093a471cb0084f1066a298401f876a9dff059c30687db13be3bfc4e5512596ba474a77fca0f12ce3bfc4da50b5893a13b480a84230aae422624d843c810b021442b508589da2e02828c96b1372284c4e78effa56e4ae255ac345127e251443f880f054e4aea306c7431ea6183254bc9e7142e26f44b78b8b134918363a1860d1dfe214454b87cb22324d9a54bc74310a20f7455a8a970f8d2ad61ee8ab49dff1d0c3068eff11b6143c87288671faa2ad43e34fd58da62b8a77fc60d0e8641443a181671faa4edc1ce8a8d1dfd3f5630687431faa41463e587c92232167456c4fd5893a18343a18e4f02ce13b43b280fb0b3a1f141ef82452b0e142c430866296d33f544ef460d8e861274306859b1de61f1c23e852506ca2da2682c4f121112da6306859b0e862da2306cd05276e1832800ca0d12ca26cc44389c89fab259c50789cb110e26d27d7c87f2cf5341624e854f2ba6164cabe460d8e863414278860d1f073ebc7ba460d89e218343b480a90eca12747be86af1f0518363b2849d1d4e130c30690009a0b1d0c24e8d051a0e3f5439984ed151a1d943b486af007e508415884c29fab341468387431ea612740068ae70d5e13b4a2a8f83807e10fc70384bc9a0f12742ac81cf1f5e460c2624d058e86059c6838e31200e34147a9c4ed0c7e1d92682c33f1a09341e3a18d068c1b12743b2860d0985059e3ee874302ce166c8288b6981f62c720b3c16716d23e0c3ee8743004e4a84683ccad151b18cc58e41679f061f743a1849d02ce166c828908482cf2a347a98167276e3e0c92d87dd0e86009c1e68fd50f92003412084ed28aa48cc6834f538fba0ddc7a84a8d951a2da20b3c54f09d2164c0b390b522492da67c187dd0e8612743998b6900020a6c7a980270b3642163e3847d25853d4e3a187dd1f062da48ae849d0e660a6c7a9829100024edc92d83cd02ce1f2412091832109457695080270b364a8a5b4c743093a1ccc7c187dd000600dc5b4915d0b3641243e38557297d457624e87430fba3e0c0018733006e2da414e8f53005a4edc92d802725960f342c987c90482421658e8d07893a341c30690018d5e00fa683c4c5098645746834b69a542009c2cd8b689fab0ce43ee8743079a09b43e5841d01e239e27d5c74307960c8c7734f838fba16741e78ef29dbb1f9c3b24edba7d2304273fc9c3135243e44ad4e5faeca275a71ec6690c2a531a345c9ed0d1627d2703c469093538165658e072d2d37be1f385cc9bd32bac80c4de184862eda6d9c02100060a742e64d5d8ede33643d34cf993ce0eac4de45cd9bde0dba2e3c5c70b9a1d92678c9b30db22592655c9a7137e1b644b84bef815a00325eec8ed0c020a8c4154b19ab8227ea586c1f30d2a198257acf8314491c06069870115912ba67038cab1597005c70248f79a7e1ea2474caad17791c06b2c8cf88d1b01ec565420dab920832303c99b050a26ca302cedb1431177e2ef80cb16ce569430a45df8a4232ac2308b1880bf0244002859300be059c1ec87430fb61f1c828959f09e61d943b486330c722b8c24686d30bc217a43578555007e053c056843e8bb33ee4a9045cb866a2c32168c2eb03a7069400141bf8fe218ec3804195864e47ca04cc29b0a360dbc10e9694812300143a5809111ee35744ce87f5065e38f42e54091800a024496a809106e2001404887f506ee13cc04c83c3078206540138591091a17842f490bb0a4e37fc0a687690e4e06fc3349623298d06fe0e9899c832b0f041e187f509e638f496d83c1078642ec24680268133001404887f509e638ec1bb81bf05a21abc04c81950baa00fc9d185510b9e17aa2eac7f509e638ec78d92d285a3024400284f306ee26744f880bd136a53d404c857b0b22009c0fc8bb705a201fc395836f1b665cac2e8cc9112cd0b4604880050fea13cc71d837729ea02642c8802703f20b443b4833b001a4e8c24982dd88de10fa168cbb72d8a000a04cc005013202420e9c9f1145a28bc4b38b391a7506fe00280910fea13cc71d86331e360034222819589264e8a04cc4f30fea5c149d14091800a13cc04887f10c7212643b28745032a470404c4195837e165408a85e88133026400284f3012218e43f887650eda466c24c82d1245a) (ReplayFast.packedGroup 6 0x12740b38037039e1ed452487bd2e0216745d98f5102aa392486295252e8e0a341685747ae024acc01e8e29053e1294ba381af2e09427e84f866b142625ac44389e2ae8f4f043aa893110865c72b99ca8314d15cc61768ea51d460f3417255798b76285a919c4d7246553e6a808e68a5eb1ce4aae8f3498ab2924ba3482f89ae4bd201bcbb30e72059c24e9731247638a4a7c841f267650f42608037019210bc218801b2e6645040b38f51105e1d1c1ed82e527860d22417c7392a424f041a1945f1252249cabc8b95151233c4b9387390cd2427c3cd821d0442085c3de882f049e07840cb8c5512a95c9e52485f899e326cca518cf0a9f3059c91d8e290002166c24e90c52a4a00b422997450be64a04aae974729f25d2c12c972718715d2e4d0862113355d1e39c9594a3472d748d157459ea23592b98cbb30b3a5cc4b9ad16b28795cce5249594ae63166ca728bb3093a5cae86284532a495c1632091a4a9cb005c20f9176976716742cd8027176646e40b3849d2e020a3ca7283d70b3a166c20f8211218a392401e952b86e238a45248e691262210c494880126ca4f04b6196e3246e4c425d9d4e502ce2924b828bb30e8e4e8c24e80170032107ca9584bd218a48ec267803d1cd224a45ae8b972e565cb25d9d70517664e8ab96c99f134237244d2572b84b20aa439182852aae26f225fc04f09de12fa5d9c41f0032005c24e8bb2ae43104c20c8d40ae0b059c52494e5298e0f5c40087c90e8e29345318929172a29242fc949528f945de24e84bd22ee4312a72d705093a53941be87b5154e0dfc1c0841f17672ecca9557058d5e0df4b82571d941e4e24b84c9b524e6277ab82caa71097127420f84651096148ab7fc3cd0daa1f32b6acfe52bd95b2e5868252ad8f28a44e58a5d14355b1622782170cc55aee28e851f089a03146e9937e95e71c9c5794e91831a3a42b58c5ed2d912ef6369844f16062ef2b4bc49d0a3e3fdc862534b9452272c9a589b4acff2004b3f4c7f8fae31fab4ac9df145a272c0ae89b4ad27198c1098716a1434a3c88290a0acff28a44e58027269621444da567986360b92984c7b50ab2167424e90e526125aeab2cc107145158ce4ef8a2912ce19b41898dea9feb268cad18ff51c114bee97d872b0fc23e741e287cd0d9e5b2a481c3d5120558ae13a818703c1588e2939472992b120c64a561d8626259ab0cd6bf16e158060698701297e149423a95e9843a1c5a614ca271852286a481c29527ba3e3c36886cf15c902ae3f093a1093a147c3e686cf2d823c5c86284bd018a3fdc0558902846708cc58952e393ce26f44d289d3073e3cae50b89e725c63cac5fa54c1972e2d741a28a2d2982468aaeac5ef0306185aae0c7d7235d2b763a38adca9832934b0382a9298156d6b588a26ab3f166cb49559786623dda9a5c9df269628b283fca27020f267451682f5020d240e481841c9afb35f483f4f518fae3d42a3ece6912522e54a3e52bb8f164aec3ba92c71add55f650b89e71c122692aa2ca23134a52b44c5552f819e4b2aa96c9e502ba26eaa90d3c116e153e651d8621144553d675282e8a96b279c42b89bca967127428e80250042385478b54898f8e0f34400547faaba2d7447d9557147628d48df8a22a7eb1f548d753e9972e2d74a3995451445468e88189c1139225dc8d18990a7431f4cb7b5367944228fc4c489d1137657a44d152f5a206271a971d4ff13a544065779101137a288c4d295831ad94b6e5af8e68a2570f5c89580029bbb155c2ac93a310012bf657e8ddd1cd14b5606892caa57b28cc5108673147d4ade51989bb147e268c3b89137219948fe51c8a1f134252b44c35233942a2664a56897e966f551c4ad493d927a2cdc83e5231957e114c96580172579470609983f2a0a304d44b2474d992e1d348df4efb873e4adc9d64e25a0a2278a705c49d053a034cb8e807d1592374625b803a97bb0f64068868c97530a14705460da3823502201c49d1eea12f4a1092892749059e5ee860d0fb21f443ed81670e8612742768f0f24663bec6e8938308060bb4194875f278a515453c9119089e149c1ce8ba92462166c29280bb1c4948c64f3898b1446274c4d2825f02e63a2614393c69c4b267474489c113ba38944bc4e89a96e24e44a28891101e48fc1f989c7026a256a661c4ed0885100e30687d10e861f6c3ec8bdd246612747878efb2706402c6e884ed02ce1dac918859d0f7a470496a92db007e000c8038653189a149c5d48a2d0c3e330c4e0840313b9330e01f86690f2224fc4a288ed101e330c5068e8912ca24844c052db8986508414c802905c94b5696a84330006013c05c52d5893a4ae626192ad809e000a919c4ed124618cc21193c508853bee5ee8f0f09da18343ec87d102ce12749198329063a3bec956933b0982149c516958b1f5e24fa956c74307aa55cc14a85f3246b05a40b29752a46718343ec87d10d5e2f7478784ed02ce1d0c24e876b007e12f491887bd24663bec91a8a2c9df71d0c5ee884109da127477d9420a46b13b43b58f0f093a1abc01f84bd0a4e51cc4e5893f10fe2984b3c5233852a4a22918c0fb27ba55cc9388165221137461ea90e5201244646e851d38606255256ec29715b942d67fc80029dff166c2ce87bd004e068c17082e30532392277dcbdd0e8612741468733195a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x83e01b813108463a2c9b6849d041e130c483818301a6013c29292b3087a10fc31b800c920f04c4211849d041e130c01e80371d16404c9b68701120e19a41f48bf305ea0a1457396c90c36187c0b68b4714c5241e01b820f0262108c74590130a4e241c9ae861f0c6e33d49e64907893a00dc38096d10261083e01b813108463a2c2ac936d02ce382c0c1820f120e19a439382210c35382e27780011c15060e0128423093a2b9c00196c9030607bc14d914c841f133c01b813108463a2c0b3855920264db429389070e4e5b2430f820e920f350c94f89070f9504c60b3813114553a2e24e851f1592032c8bb4e2787b203447c74d9b946a28ec51189a5137a0bd48c64b7992522d746144afb99ea298a483c3731001142657292ca841f33d473441318262149c2ac816714923b3ca638e6912522d743c88a2c840b26946b689bc8263127401b851f019614749598ac902ce45dcab88dbb1c2a54ec0f7802527ba29240988d430d5e531c393803f040a51f42678ded1c510816a63829b279a538c494816d172a180450d413195925394553403782ce28ac01b84230af6059c24e8739041e149c9b685590a1a04c4b53818d258208143978ae700a600ec43080670c3a187c6cd4205aaba0634b64861b0c3e19a4b4d8e688263083c9b682050ab2149c01b84230b3a166c2bd81670a12241c7148027044e04c4734861f10c2500a098c92912622d74471958b1476285c098896e94a31efc73449078a12059c10785590a4e00dc211849d09de130c0278ae71c3e187c31b87bf1cd2298c713830b1d15212e65289e68f7f24a45ae958b14591426107859d0b36073c013420f806e108c2bd849d149e431452884ef041e3a041088e490a121efca92884b1756241c53fcae7153d241e30f8e69120e249a425cae72c224d2a3dfc20f06e2127401b820f14a2142452784ef0846084472490c5007a16742cd81671002009c14783d726ca4f045b887bf1262210c98847bfa7825484494893116ba210cb618dc9142625ac4f1927313711426211821115ce1eda107c0370846431401e849d149e13bc528859b0f7e2adc1078709109600b40148509133e27344b48287061a3efa284ca7f0e8e4274b988afb134214244e74afb945a26744e5866d24c9212e24e8423218a293c2778ff715f6148a107c037093a108c8628a4f09de2adc3df803d14a216742cd83d71096083c14e802916f229fe53f899f1f2a26da5bccb7926c929fe53f89a113723e5612c955094ff29fc4948c5596e2267417a89b494ff2d745cb972d1b92096490789bc841f108c53f820e9097059c400884a95f75394229484b8846431424e8a4f09de3fdc1eb820f048e1f2407a8f948f7f127401b8423218a293c2778ff70a46166c3df974508a51c264ce89df0e12272a3dfc59d0b36009c01b943b0f7a108c1078243093a431452784ef0f6a50a401e8a51141e212c14e802905d629343df95209097127401b842322ee5394acf47bf9262210cb848966841f2edc16841cf87ae315201bc03702ce28aa01bc59d0b36009c0b380370f72073c3e287bf0b3a1274524884b041e107c7aa8afb0a46149c7a8955d247e24a45318e6905da38a48d8893695f700e48dc916a841f212c0b3803714921ee40e794c70f8a5a9c734892916ba2bec293820f1ea30a3c9444afb9096059cb5380370f72073c5248e691252167453e87c50d76166c8628211007a3924a3f828f2a55212e0b38037048e1ee43e28afb10953156286936d2c8644aa57dc1cf15f63b3c62a4afb8a1a4db45db8afa909700dc12387b9039e1f140b3884b176e315491d8e289097059c01b8a490f72073c3e2859d0b360b4420f8f55287a000c4258c55099e3132425c29b2746212c4948a632882430c526484ba98e2e545ae85f929fa28746e48a1e85a3127425e90c509de460a0e7c559039e1e6c42582250d6500de2ce859b004e3d440b380370ab214342ab8527093a0b44aae90b500020a4c029803b25fa399c49b82ed066248fc4948b7114c6135ca15523fa98e48fa97ec74707b64fb43e48e6b100142d601b855905a255747a88167298e4db429390b52676000c1488181057a29241768a63125248fe5ca8b5d0f0e53f285ac0370ab20b447a88167298e149cb538a491cd224a45ae820e9ea300dc2ac94c70d5e166c2ab849b0a1a149c2ce8167093a42d400080272256557491f92f5099e38a40278f5100e6577a85ac59d0b36009c01b8559298e1abc2cd85570936149c0b382d12aba42d491fc4b5007e292497a84451c525254005923f23aa551285ac527216a38a497aca4925e942d62778f510e8e0f6c3e48801064242d297ad55d298e39a44948b5d0f0e274c4d2828725e93d46aae8f51292a4bf4ba3d4c71d4648fc67095449ea30d14aae94c71bba002c223861f25e937767518b71176724a45ae87872a890b46286855702ce0f5c6ee91a90f9100de2ce859b006e009a0aac62122e900de0b3849d006e5c040aa8211083e3f0ca638e29149251f20aac49d006e5c042ce859b02ce39240aa82d1051a0f6c5d5880126c90b465d9859d2e6a05540b3849d006e5c047148bb30b3a4314740952502a24acc9a583cd2e0a0cac13682d10f6a1072168c3cd093a09b40018c5d052205a43994155806e2ecc2ce81cf0f6a0554ab5943c82ab) (ReplayFast.packedGroup 6 0xb4438852726da155c2ac81ed14fa072402984c3099e23fc07d96b1149221846ee8ff10da65b127f8c49b2e0937760298187161257ec6ee8e69142a274451f896d137627949aa94b69bbb24a44938b5d151252dcb838c93a96a274a47fc49d21ca2ef490041c983da29f401b802d10e2155c9b68167093a23fc07d8d97093610f425b96b108825c1400181870be20a440f882bd039205aa47fc55911fd07b6016887103da00dc2ac936d1bba03ecb588c929e571d1c8034c9382ce00dc0168871093a324c6cd855903da377471fca2b149238a4a7c4ddd977a41126cdc4ef22b9324e01b802d10e24db46cd80fb2d6221c424e8c932842133c6cd81670ab22924a7c8a2a9ba31d1c8054d9b806e21c42ac8218992700b443880370ab2155c24e84ef11fe324c6cbc023089e4b0a649c0fb21112bb69b38a3891ff00dc10ccbbd2e2d07b601b85590aae4db40b3849d004a008487286d5093603ec9f0938f11fe07b452887270e56086403e85131ba210f2528d4890f9d07b601b80250042439447f80fb03da1b540b380032962088c10f970518ba067c1e6834303b123fe07d8f0c90e300b401b8167093a29e428e851f089a21c4b808e81042212f486284cf007a236c57280031c9e1d1c5848fc326961d3a46dc02121ca0352438c183005b00b4285936d006e2adc384c861270d0b4652b8a4d134500b63848037093a00b4b808e8104224314a92844d2566006c748803702ce5c1455b800303da17c4148966284d3005c00a86b9279500b655b8709093a4314a928037089a00b4393826905a20144b6a801a8f6f18dc9d84269805a1c9c01b86d50e1212748629525089a09a42ce859b0f6e014400d82252bd900b601b849d218a12f427788710bda1ccc0169182910f28b494b89ca90e300dc36a8709093a4314a9292b3007a12f4277816704d216742cd8a492e0a1edc016802910de21c451c89a313a2288451f89bb12da0bcc33e926490e312f426794f890df0f6ca1147bf84b24c344ab47b7893a12f427790c51fee45dc001801515da52c2384c59d0b36491401b42698b3a166c01b8167093a15647ba90c7099e13bc0989525089a3f0c63f82690bda03d49124269a56600f463f97050e121d1c13447098e121d3e50a89d113ca26ec443896c84d331fc80594cb0e66195c329879b01ea0e443de8027034609a2098d30911b500de24e80370a9e164c2738b4d209a4fd428e86af0262385401f8023091a17842f184450fc6039c0a780a520f504c6a548036807312342f180a5087d00de0b38a2b007204c401b874f0f6e059c3a78423026200e4524841f1f86557439587bf0a4e48fc4948e6914c638a417689368f7f2924a63849d2e0238a4a3e47b78846107c7e1849d0f6e54eca1b953d25851d3e01c8131006e1d3c740849d01f61efc3938a9f2d924db428e47bf81f61efc417d36d031a29423dfc49d0a3e3a2c78b47b782ce1f1c3e7840110011d3e0b38a490e9e04c4aae80392d4e39a44948b5d2aae28b23a7c03914fa0a7c098803702ce127425285590a3e570443790c7042252cc6cb96a7007a3a2c393872b0e8e1edc9e08a490eaa24a449888fb10865b8c43893110efe427c8f3864d02da078cb8e81af29c6000a101d00113b900e609881670406108c01c8a3314722884335874f2b7224fc47697268e9f059c098803913a228cc3bf8a1504064cec01b849d0ab2147cae0851d24a602ec4f2953b12da1d3c7fa40398406108c098803702ce127401c87bf0a4e2924417874727c22104a1b953b258520beaae923f1252298ca638d9b23924564ac547bf826200e41018423298e1ce401b8167093a1474a9d93e11b36292471f882f2b2900e6101842302624cec01b8167093a156428f95c11d4e147492984cf1c2a324c011801501aa292401c8e690e8e249ca4b945f151233c4514918d144d080e0b38a2b006e23fc0c1855726da04c407d96c90bde1274001872f0e4e059c2ac85270f7e4f84a1b8203297e542455f80bb09863cac1758ddd22113cae267955d073a0f2c737958b127e2e1c9a28b7113420c1c4f14e6f9e5626926eec7270f96477440047bf806e23fc0c1936d026203ecb6485ef093a000c39785590f7e149496592b3087a008c27784b72b8d1efe293802b0986133c3df818914a3218430e47bf9d461efc5b848ff82ce29445198ff10ab204c4adc894111fe5574a6380371bba45f49f04ddd82ce29444d18a331fe2156409895b912722744a338fb494a3059c7f885590a4e04c401b8a4901f637749598a51087937767f88559298e156c2938131006e059c24e8525157e3774067802b25ea38a4a4a924d2465377624e8131006e2afc292816714923fc42ac955d0a4e4b0c737943702224f843e68ddd10022944701942094a3133c5284ddda98e3774ba394949fe300dc0c14f95949253e2745d43702361f3a701c3371c05083e4948c40830712747f89696826304c49608037041e04c421193f7093a147428f90c51d1600640c184529d171b5c2328ff2968f06148d0420f8262552409892c1041e00dc0988379093a147c068851d256643141088a7d051e059c36b84492e0a000c5718027033e05f4ba1837102d62004483c7270f95083e1be8131806e059c09884231d161564483820f1455241e24e8747052a0f5439993a515cd)) (q (ReplayFast.packedGroup 6 0x5c1ca39884b142d05461eb8f508263018c740859d14fa054401690c502621f8413883cd056e1072098c063218a00f4740859d14fa054472481672d4e00b49d084a50262057447f800282bb080c3a79521278224a44988b5d10864c4463196c2826300f414f83d7051e04c43a382b705c904c65159521278224a449888432dc64c44b6192370c4a5c72031cab70262108c0b3802d27421b44001815d0a4e156c9b6850d097609ac0f4870914da557413487e1079a018c0de87150cd228ac1a0d37917664f32134d003068238a41a1819f27d22224494952113a2279413489ba833f09ac31e819f02f60762536c3d72c851c261ed81a5049d057601686d102623d5420f84232742059c0ae87e104e206f438d871508521adc1b98c4c82bb04c4a1e80bb000600b42118167274205747248e290e1223fc46dc8db1293274451f92bd2a5923fe3a383db034a0a5c17548dbaaba4b8ca9087b9ad6a24a2384c1671c5200b436884230b3615ec9d083d703ea02640d2819f145a1c245198a21137625b48928c628e1338a4a90937920810576098943d00063d54277815d18990d062778e45043302cc8b8800b06810576277802d0da216742cd93a102ce0f5c06581f517a60e6c8018099007e09ac0d2819f0e2e0d042168d4082632adc2cd802d093a04c43178ae71c3e182cb6484ef26da43147fb8c48826300b4368816702ba4db413581bd026208163f081cf90c21c52098c49d005a05740b381bd26da4e840e78a2b0a4e1b44346820507b604c40f48002840b519410282188d1b4de4a2093e912511976192800b2a5117f692683410165081627782050985073e0e7815c852328744cd8a230ee20742134c85712d90866714955d068a310ca904205807a110c00594c126f224a4a2041eda6f251044948b9715de072491b958304090726303960682bb166c24e917729ca43140748c48826309bc5364037a56e2792016c02d0b262d342738037005641ea01bc037093a00b42c9854f0a3a113482693f5169a02ec53c84e702ba04c4b8c80030222393c6e885e50f661f8c9bf81638cd25a52098c131004d057601b802d0b262d3482693f5093a153c53c8131004e000c016859327ea127401b854f2e32139c5a681110bca1f8c0b3904d145629246e88a4d2a02298a098c0210daa09a446d402d806e059c24e802d0846107c09881ed149205741498fc3043203ecb9b81630392008c06787b90a3e252429384b528aa38a46ee800c8393009c70086d32d8a4db20b1c02d0846107c098815d006e07b47e1973702ce1b540b1872714a105760b3802d084607b4098841f006e12747e185fd0cba0724b8c80030f7217c472782911ba200540f881810f82538c58492611c521a3471280bb269627445108a3f1376279433e815c839300b409881ed0bfa00dc0e480268cbb00b409881ed0bfa00dc20f81c9004e000c3dc85f1002a07c455045fd806e107c7e181c9084600842fe41ed826200b420f8423006e059c24e859b0b3a07b4000829300a6009c36a8fc325fa197491d8e6700761464064801b044a3a6232ed36d0a16218474c41ed8b3a166c0138037005a107c09881ed0b3a166c21185fd8daa000cb9b94b083db1274b8980030f6a393a0b1cee52bda5a62098c02d084600dc0988167043207b2098c16302620004016841f084600dc0b3849d0ab2147cae0890d24b248ec0648e0114f61b5477285fd0e4e4f7a14cc625130d058e01b859b0b3a009c872802d0846059c0b18e3f005a00dc2cd81310b3a009c20f92a52476006c285870882c700dc2cd81310b3a009c872802d02ce156463f923b0532058ca328423149238a447f429982ce28ac098859b0b3a009c0b38037005a108c5248559247638a463f90e51cd224a45cb967b005a108c0b380370262166c2ce80270daa29242ac923b1c5239a4499880f1e5621441ed82990e8e31fc24e95d71dfe068c29182ed0cba093c1288871941e259c62c89de8bfb51945248e2911fe058e50a89a313a225b44dd89e5073e2e2a098c0370262058c0e4c49d177a365a0b1c167005a00dc0b185fd2e3228ac438849d006e00b42fe80031ba2058cb8c813102ce0722438ce2908463e523dcd4872d31072607d8423149213bca2a800b039117f60b1802d084600dc00185f1004e07dc36a82691541058e0b3802d084604c4524841f006e12742ac91af0a3e57042fe80d1018a000c07d801b14f617c46e8937f068a087411087b30e66058c3dc8ff7068613040ec84cf2bfa26744e58a2b1cd224a44938b9715122c4c438817312ea255442b89788f7312742ac84231492494c9d4803d14ae0ba451545fd893a04c42ac95c10a3e00b420f8423006e059c2fe80cb254a2924a328e290f7228ac47fce69124e2a244b3899d136a277c4e5806b18d121c6678899a8bfb006c1bf80d483932bb4a8093cc826300b40b38037084604c40e481ed9456292476794f8839316742cd92448263059c01b802d0b3a166c24e8c7f026207240f687b915b2156424e88710bfa1302438ce29007a2da22fec423086217f23dcc7472016000a2fece2914920d0c51580271cd224a45cb8b95149a0d1400194b10cd217f40b68bed2cf517f62fe82a7133507b601681c9085e460c75341c98ab200dc2ce859b254a29ec3cd87b9279500b601b8167093a) (ReplayFast.packedGroup 6 0x4448b840ab80c600dc01693a12aba108c0b38033093a147c05d80ab1c5204c43a39555073a05440cf87b92c31067e25f8a1482a339bc51f413182ce00cc24e80631c52147c05d8037084600b49d088da8157018c01b933b24a500de0318033005a127401b953b0da21b3c5728524806f018c20f842302ce00b49d08033037a4f7401b85270ab64db425d84370156080c714946702a20e740988a330806268a0a8d3dd02ce107c21b936d0a4e108c01693a1274a59c42898151004e123c24041518686000c0cf815081574f7401693a1093a01fc5e99600806f00cc9ee80630846059c01693a1037a127428e851f1c2a0344065848f289a00dc7fb80aa82635484494892716ba2a24ada9630815712746dd802d044a087474284c0806f13bc1018445007a002c51680ab13464af44dd8285006d02ae526937914c624a45ca8b9728f60722031c03302ce00b40de93a10262081403187e117fa205436780ab0a4e4db413b8027079e1f2c39396c92aba12741488e2914560d065168b610f7e2dc2148c3452aba13bc0a084c3083a00f4176833705220d044d18a3f257a43321a0d55d26f20d045778673145902ae016849d0a3e02ac08d8f16902b00b43f090591e2e4db413b8bff004d073ea97802680c7073c0318527040a00b49d081671c52519440a8a331346274451f96211f6a24e240ad61912522d74a398a2c8e130e7471487092c321d3e50a89a3147e27944b69621220a3822384c92912662d74407970728e655f22fec02d274255740b383451c52519c0f4908d147d073e031936d0ab6059c01681bd093a073c35895d51b36000a0e7c0630a4e08140b3802d037a4e840e7868c897f27947fa896c840b04c4019802d040a1f841e287cd0f961b3c395818326da389c0134205826200cc0b3802d037a0814031855b26da240c25f85fd0d9e2f7401345fd82ce00b40198063040a155c09893a1086e17f225fc02d2742127470584be8bfb4db42ad81bd004e123c2fe91a482a3054451545fd891e09d45e98716880728fc4f2896d21ae26ea102c1310066059c01681bd09de100c2ab820501a20f6421b91a90f961c1421e44bf83da1c02102c02d02ce06f40988204886f03441ec91a90f9d081627782048807127428f80d1040b009c0f6c48f087904c60b3802d274200cc0de849d004a00843688f9d00c6149c2ad936d02625574a0b81ed06be4b2c05d9509040638a410286b10c3a05b40c495fd145a2ad43c5420583d22522101c15309de17f20f6c13100c6155c01080250066127422992c283d35484494892716ba2a24b8394731925073e2778b6a826300b4031936d04d6156c29380331f3a1b440b381bd274212741eb93dd0f9e1c9c39596c910c20acc38b8483026238a41a18403086e07840a88a15147e4af44f2896d026a20520a8d52126f224a45ae9100826313bc261803d0262268c51f92bd1376295c5d4413196d607b2031c1830067059c01681bd0b36167403180270da2073c7aa820326da00cc13582048067059c01680630b36167401381cf0da23d54019820303d20544293857b274204c44254203883e50f480c8c4d0192006c13582251d0904c6031803302ce00b40e784230b36167401386d1037a1274b80936d04d6218438a87b5195a38c2019c02d0b36167401386d102ce06f4098936d04d608140b3802d00c6166c2ce8027039e04c40f480012256149c2bd93a10066212a0f4c42303d100ce098855b200600b49d080630002166c2ce8027225655749b6826b039e12ec25a852708461b442bd8167037a1274a3285f31e56080c03380330e661ed438d8483085a350417684bf1346274451f89e513760e7c69844bf9d9e12fc5b84203883e006c135842322e202cc9268433085a0bb438b866914564de4aa2820314c504c6016859b0b3a018c01381cf083e50f4064801b04d604c42118f550da23134214842f2c261c6a101d1a31251073e031802d039e18bc101882f0421080e0b3849d00c6073c6cd8e29005a18bc2cd859d004e1b44000857b2742080c293855b26da44ac358826b2aba187438b87150312120c38487e1097e14367528b70897f24a44988b5d11c61e2cabc4203805a18bc3688001093a04c486280512a4a1ac4229861d003212549ed818e839f018c24e81cf052608440298a7d0a1a00ec0f48e66839f00b42cd859d004e1b440b384bf26da09ac10187e1037a073a384ca1513a2299c51f468d8d1a28aa101c02d0b3616740318027097e000489585270af64e840b3849d1b3638a40f48202897f00b42cd859d00c6009c3688167093a04c425f87e104e206f46e1972a897f166c031859d004e04c40b3849d00c612fc714802d2742431401e815d03d31d1c4204131805a4e8480c8453092a11946d08aca80c716742cd80270262107c031857b005a4e840b386d1000646e499d874f0a4e156c9b6826b03d221845848709007e1c5c8018e45085a45c4425ce2904051d3e2ce841f23725cd2098c131156d09a60c6861c8263018c740802d02622b9c35894468263018c53e8e4902ce5a9c2bd802d274204c4293936d037a05441c182030e8e0a341ed82e510de0bb40068441090609a45b88a15147e16ec669947284d324a44988b5d11c651ccabc4203840602164e88a3f13ca26ec4b6808528e5080ea90892916ba))) (q (q (ReplayFast.packedGroup 6 0x461c101c1b9124e2f24266806d193629cc4198047808e3212100ca271452286c524802d148a033a0fbc28923ed00ce0198a2a80c70a541008732806751940198a0f133a289c4ef80631395067e7da89ca806700b42bd819f148a0f5c01989f1133a283c4ef8bf51252249c59d8b5d179257fc0fb84a684032b9c6f082ea83ef28b408187b500ce49dc00184af01a60a7453841ed85060a1417589b483d300b44f841cf84a25d6a0cfca451492059e514813f944e035650d80cfa27e39a2031cbf51f6a249a029ca11141a266483e897e809f35f43cd4037827e24a2019c7310a2e2bc2016c02d0066164c3ef96b6806700b401986c902ce06f4067855b26da374c01b87e101a900de067936d005a00cc364855b1ba63db401b8d1327421274027806303da000c9bf829300a600ec08f87cf0e4e5cba031c02d00661b240b381bd019e4db42ad8dd303d2018c9d09044809f033c9b6802d00661b242ad8dd31eda149c031803702ce06f468993a1039e07b4001937f033e07dc3e7839d022a0f74962804f0e9d07de4f289d10e561d1c0fb89bb073e1d3a0cfc73904021f3c1ce811507ba4b14526804f1c522a5ca908929033e2d74b83878b00d61dd44d4404f89de013c10c42018e4e1cac3a38baf0cc206b4526916504260724494893316ba203c0fb8e290686076495d8a2c83ef01c484041ed8066059c01681bd00c6033c364936d0ab6374c01381e9891e113cb4941cf805a1b245de8af32d95033e0318037005a00cc364849d14f25aec0134063806e059c01680331a261b249d0849d004243947ce9417019e149c2ad936d1ba6018c94396e10e5e144c001839300a600ec03e8937145a0bb4515954d03933b3c5b8419f868a24a44938b5d15120b2c4de8ce91351033e067802d2742127401b851f00661b24a0b8f9d21ca0084a8480bb1a26127426081c90192000c0b196e0819f00cc8728021093a396401bc0330b361674067803681ab09dc38a40cf805a059c0de8027005a1f8468986c9093a09c4067871b0ab603d48628429098100de2ce859b004e00cc01680d50066439401b8167005a06f468986c927421274b808e29033e2144067805b1d02130421184290e261c6c6a88669047e0d1c3e48a2d0e5646cc0b68a2b2a423a0c6f589290eea2e5430089c8833f127401b970102ce38a4019802d1a261b243de87b51c9e067c21180030526014c71884c103920324291803b0ca6399c742926b04a20bb45158b711266203c43841c99ba6006c1358e84833f1274727910a81ab4db42859286819f374c00d826b0e2902160fb866680c7374c6754037805a4e841c9802d270a00ce01b80631b06018c01b803307064db2019c033005a018c3f0803714fa059c0de849d0a3a2c2424a84650e3a110413c800c80c700dc0198167005a06f424e806326da155c06a8423237202143a3828d2c22218410e80cf2a761b3c2f98abf260e47f2067c747005a1274a0b87cf0e2e576c2478026810b00dc03185572372059c01693a10a4e0214019803700c6155c06a91b902ce00b49d08423096a1274067953b0da21b3c2928abf2d8238ac92382ed145a588c49f8b87145605769bc8a62819f018c9b68167005a06f4067848f10c257a2067c033006e018c9b6855701aa12ec8dc8167005a06f424e92cb02ba0084aed80cf0222000c3e7924704020b620aec49d246212ec9b6855b02a6009c8b8886104d610b438b40d580c64db42ad803702ce00b40de80d50d6209a206ac03714fa018c9b6803302ce00b40de80d50e8e057436886cf004e0f743e58705087a110425b800d030e57ea0aec747005a505c3e783dd004e21042478a7d26da000c0f68181088212dcafd800c81ab059c01693a101aa00dc53e80630a4e021671481e90109035601b92c100c700dc0198167005a06f424e851d0a3e5c0403184231c2a008c0ae933b098210c4ab58e150046107c211802d02ce1d1c06a834718e245aa06ace15004a008c06a80c922d5035600d80d5030e09d400091d682bb00dcaa48063893a00dcb8080330a3e14740b3802d037a4e841088e81097a4314267803d2282018c36886cf15ca56ac53f815d0e8e0a34b0880ab85d605942f94063806e431401e849d097a133c74080330a3a5c040b3802d037a4e8403195ab0f9e1c9c3a38a9f02b9018e0198037093a14740b3802d037a018c22491b880c7127428f80d115c2127428f80d104225c04016802705aa5d0c1378c5d000500de0198167005a06f49d0849d00c6108c20f80371f3a1f845fe80ab2aba067c28e85250a4e4db413b8bff004e5b040e795db20b2000c20e87cb0d760bb4a3287270e56080411094e302d60cdc0cb8e29068228cc4d18a21147e25b44dd96b300d62224485419f8fc254ec70a848f17fe1c4c13b86b681574bec016403780c6108c019802d2742059c24e8037267602aca9d86d10d9e14742928abf2d82149c013868d039e576c00181310bfa1d1c76f81a105d504c60059170815700dc0b3802d274200cc0558527026217f43a387090f9d04c603180ab096a156c29380372676108c0198167005a4e8424e81310f9e576c0a9819f2b42002c346419f893a514491882028263018c25a855b0a4e00dc99d84230066059c01681bd27421d1c346800b0262054624784448263127496592310406) (ReplayFast.packedGroup 6 0x277a2efca27005a3eb473489290066277c4e58cff294110e6019816700c607b61bb89de82cf1b440de87d30c0242cc38240638066018c07d81ed0872059c51444398042009436a85ed0d2e375ca5895ed29022ab4b174167805a2914a3281e900c63eb40f68a0f006603ec51389cb02ce189c4c184390a3730640c58fda88730fac01080252d7e26748878f490a36259c4da8325001632f4a0b4167944e00840128e69124e10e428d89b50e8e505c1ed828d151e059a28dcfd912510d7e146816782ce0bac250835e83db28a40168a4528ca07a403180331f5a29240f686d5282e283c73489271266203c54489291676272c4da8ecd05f60e7c14482cb00da166a0f6ca29005a29140318fad149204fa0b3c28d05c63e4c1754103972a289c62d8a1a80c728ac1eb90e507d6009401981670a36091c5db8ae700c628a431385df1305018e0b383d700660fac28d8247176e2b9c1be86bb03d243940168a451cd224a44978b3b1226018c1138025144e283c514899d0b0a1c3c2ef8983192e3d8c3388e8680c700b4522946503d239a44938bc902ce0f5c01983eb0a36091c5db8ae706fa040c3d9802500422a3c35d90e5099a019c0318e69124e2a245078a29133a26d40f68f710e01018e01080252b3a018a380ce691262238c8c38929125e244c5cb8227004a177c4c18ef51d0e3d8a28dc10307ae439401287cf0e4e1ca438087970f2a0dfcba18dbb0c36000c0ac851b02fe0a020b3c02d148a292487281668e0b08fc38a950b17111ade3e687cf0e4e1ca4814468da56650c22efc6371bbe177a300c6d10fa61f322cdd0a30a2f2d5c1f840338b3a166c019802686870c1c14391f685b30bec8fb40338066020e016805e8067020c01986d505b238dc3a381e921ca00b47d69465079a0fac52282270af6283c1a185171cd22dc452482ed1ff22ab48db899d0bfb1e644e54517abe2074a1a1c0330106079c51642d983d200cc872802d1f5a020c0f383cd148a1b542bd8a0f05b21f8413881bd1b861c5438d829d09060bb40e4893111c616ec29e8a2c85b30fac1138a2d13961dd40e98e6916e226d430f8a4905da0bd44ce8f9b2e81074e29e8929124e24c45c38b3b1792238c6bc84ad094e0b642de4083805a020c2cd859d006643947d681d3037a07a4522950f127e2e1c1a18b708a1b277ca8784bfa1b226d21a3c35710da0d620e9ca452cfd020e019808315a60d1a041c9df006600b452281e9010617b452485f1000643947d68e69124e2f24396872f03a60f6c2bd8727094e019c172886f0c82272c25f831b09f6100e006929c83a7277c016803321ca3eb47348927179224cc407892911262e5c016857b044e00cc8728fad13961b542538a0f00ce074c2bd89b519420e7c144804d007602ec28c80c914f61f0c33141d3894e0d1452689b5133a0e7c03681d2810700cc872802d1f5a291436a859d0b36020c30f8a491bae1a5c691861129622f7c4ce816d155a000c3da87331e560a0c526820390fa0a9a041c1e9005a5194522840313be00cc1018083005a15ec8728fad097f283c73489271792129c15f8933101e089c51496bf133a3d247b7883a886f1a5cb2a8610880700cc87289ca8407277c016803321ca3eb44e58a0f1cd224c4471857b230e249c5e484a7125224cc4078b97044e26d417d839f051201b410181d3a1e63e2a041c3db0e8e020c80381d2868f1b543e98c608433440c4e14083a69a5842019c02d00be28ac0168a4500660f342bd808318121b443f08271037a370c38a871b0cd2120c14e82ed16e224c410c88e314225c542dd429d883a4e8c584822501e20e6210cca2d0ee23752041c02d148a15ec0f482191452289c14e8627141e28b4693898323b624fc4a188b717962e1c47184ad094e443c2de803d0106019c17681271b5a259a14ec1b912522d7450791db145909ae4e7877f2e510866019857b005a29140f49429149239a44938bc9094e24a4513803300ce09ac1bb9465043109ae1bb94290fae0f342ce859b0e8e567460288611ef10866a5089ca806700b402f802d04323eb401981bd04d627c414e910f0687277c65782fb0622259c4da865d13050b6607f80831ff50a764948b5d2a1d09ae01682191f5a00cc52286d10fa62f0c1378a4d16e209ac513426f8e8e57da135c03328ca08645e1819f924e067c4ce4219945600b401996f5037a2914368859d043209ac16c89f10686443c0dc82ed26f209bc14e952100fe002c0f091b9002e0aec818434393e224a45ae8341945a349c61442d984d62b9c6904219805a00cc4f8859b05b20d0488782190e8e29321a0c02d006627c452286d105b21434887829d14990b66019802d2dea27c416ac929141e2cec81f8a2c853b0a540d1939085233d944e1426b8da20f5c5db823b2372125438b886108ca4062134c9f713e627bc4fc87712b1d086601683d722863812019c02d00be00ca108ce871a71081626889c68403097c4c5403394560804019802d148a15ec1028a290c3e189c4ef898304221d1cb404211831626d417d8b71124e2f246508331001659ca102ca2928ca00cc0168a450af607a410281b9124e2f2426680671266203c3a3828d07b60b9443782ed0636283c4ef8967026a3cfa102d46503d200b4522857b0066089c4da81b91262238c14f8a0f13be)) (q (ReplayFast.packedGroup 6 0x1a602380690da6018ca38803305aa018c3e5802701a252942bc800280d300cc023806905ab1ca41bf96cc80d300cc02380630f8e2524013844f16062ab4aaf96cd0f2607cc3314047945601a4016804700660b545fe87e10e110b5601982d501f6011c034802d148a018c1a181e9145a0d04284840316e1166e2d9851b82b206b2201ca0f136a272c80882ff133a100c4c1450992522cec94543418e7255744da89cb25ba0d02201c27906562cd47cd81ac868727c45148a45145a283c1a18403144e29148ed893f170e2dc44da82ed05fe0c044c1884112cd0b560168033148a011c03489f1078a28b428d850905aa06f43f087cb0f9a1c9c39486cf0cde166c3e186148b370dc42cd466f805a3854292851d01964aba2cdcca916e20bb475182792a9e1efa16ac37105a91616a638a4925b61e1a16aca311372268417a82d48a130f14031803314261f843e587cd0e521b3c284451b805a2914023806913e20dc4201cc550dc21c121a1c53d0dc21ce45248c4685b332a45b842d58ee214f45b8892916ba476cb048a511371095e39c8f9680d328ac03481e9005a011c522825684d725ac4c3804d0bb9095e0169491183a543a09fc74713be009c65783dd10fa259a085c97b020b0a340c595972d221032034c0690e8e00b4023806300664f741ea82950f96200437f86cf004e5bcc068836f15d20dec0ad816102d221f4582927109f60c642014069805a011c52280690a19040e0c5861c81ab270c836810480d300b4522804700d228a40de803303d21e6406a89bd135626c44db95c90ee230ec4c7828f2d1a5ab44948b712a42565c21c40d5808e07a44ef82fb05aa443a034c02d008e291437089f113be26d486c8700808f00b45228033008e50a467f83771f5a01a4604946514622924135887080d300b4522804728521b845248377027e3eb2023ca2b01aa011c0198a2904ae098a023c10b01aa00b4522803301f61b840318a0f1396289c4ef877f05b2011c3138a49130601a428d899c80d3277c016834313e1011e01689f1144e272c07d87471cd224a4497892712662cec489880f0cde267408186eb0ce2166c108870f0dda1f3c1ce90a3103e20dc28b8e69124e2f242c284a700d2011a387c5271a891bb623e8d2d0a39166e35d87cf073a166a338cc19051a0bb41888f9b13062ab47bb879703162b9c8ef889c8b3724cc4078929167619c42cd46eb88ae3f0a338c933101e04b469289028cdf209c51342d98e8e1b6c0cfd195004d042e01680d506fa2914370806300664f7436d86bb07aa00b44f88a0f144e277cb5f899d221e042c16c8929167600b44f886e10c4e29240cf898285b3443c4948b3b0e1e24bc4898b870c8a19bc5ab86f31a8a16b4375419f8c6e1bb2085d10f1266203c4938bc90b0a04b4253810b07e503565158a2701aa519416c89b503d228a44ef8bc305f6067c88742d981aa095eb7a8a2881ab289c01680d513e2272c4ef82d91369084612e86710ddd03561be89df149a00cca32802d148a2dc449380d503d2283c5e48929167624cc4078b970dc2018c108861f0c4e26744da89830bbe0a144e886ed073a43cc12b8f8a8ddb299c3e7847d159a2b242908ae714a508465269465005a29145b8892f124e07a45078bc912522cec48982110dda2dc44948b3b1266203c4978913124e2f244da90a30bbe191433785168ddb26d43768fb113391bb62ef83a714e619143378f048c8b1bbc37690a516ad0846019802d148a51945268b7112522cec4978913124e2a2406a81e9141e2e5c35d86bf133a26d41428f710e1e20a459586450422260c53387cf073a066c8c442119dea0842533c7290e4e18dc6ef8ac90a3e294ebaf80cb16cd191632291f694a30a148fb40d5805a29143708a4901a9274636d8027129303441ec87cf0e525d342ae851e92170d34327487d851a21f212ac6bf04a9240e49888e3124e2f242c284a701fe16fa46dc621019d21f603a967885b31dfc14482d890e324a4734486f939a0e7c4db486da94626ca14cc2ad14720a6450f42ad9c860ab44c44063805a017c0314105aaba1ce44fc89c313e6275c4d68b7f05120bec4948927242237ac4498a890cf219ec1ac8105059520ce1ca92b30d1a4c1421e46538ca6409a40ac9c713620e7c4ed406f94922bf450f4063945600b40318a45006601bc41988149083002cb434815805a00cc031806f13e2205407d9465148a283c4e58a29145a210436a85ed282e29444da872b20225ab44ce8929297a2dc431382ed10973ddc4c14841945251945228021004a1c0449f8b87297a2dc431382ed13062104547824103b2077c0c5800b133a30c44b348419452505c52889b50e4e1cac7bb907e902b00cc037802d00c6291440a88338da23e74a0b850c905f0bec4ee481580de00b403187bd948a1ed65248e690e9f24a45ae942680df00b40318a45004a00cc87283d703d21d3c36881bd0f9e1c9c39487b50f7a1f0c30a8e1508da01ba3e1c6b10d46032cba647bd804a578c28e80cb1c2a2a7a3dac0330da2505c7ce90e50f330d0425fc4bf13bd1d3e03190e5005a1c2652296448e0b24a45ae8701941e28a451691db144d180658281890035177e2c290b088730bec52940638066059c03184392852277a21cc02d148a519421c803302ce292403185df03ce) (q (ReplayFast.packedGroup 6 0xb401985930cde194c32b466f8e8e0f543e5465793e2296c887465392522d746e44167944e00cc3f1816713bd14964bc831512b9059e0b3852484d70a344c3896b04d6194a292c0330fbe28a20b3c16700661f8c3ef802d020e1e0c2c9866d0cae0bb4189831103d203ec0b88525051a19bc49f8b87037229244b389830bba5a447bb466fa206272a32bc10702ce19b43c1955d03d2134c6f5416782ce289a2cec683217d059e0b3802d2ae9059e01987e313be00cc3ef8a29005a00cc08387df02ce27c401187830b261674176830705f60c444da874707aa0a5417293a500f2372449f8b870372187c524899d1306194e57395968b3b041c33687711bd515e61d48a9282cf00cc3ef80370b261b6c01383d901a2059c3e7450f89a627ca083c50d020e28b21afc0330b260f64068886702cf5d3439485510a3d041e0838099006e00cc2c981670ea2423c0134167820e00dc01380330b2602643e5855302f211f41b294dc820f00cc2c980990f96154c08d950d15d65aa2037c0330b2605e404c824d0f9500de0198593006e041c0378a2a820f1d1c1ed87ca80df00b40198593006e059c03780fb020e39b44f88a29136a134c3688f9d0f9a277c11f82fb0e2a19a46f54107944e00dc019859302ce1e0c016806f0dc205c41e687cb0e561c9c73680fb0f0627c44e589b509a60a2408381f704ae0bb417f884b143501be51580370066164c1eb87cd0f961cac36887470e521c9c0b38783274a00b403793a306e2154428e800308be39d4ab1816d099e13d42bc835f13ea26e44d0850f12d515e64f989b7133e25a4287c28509c90d7e3b8866d23d237ac8e490a91d4501be01b80330b260f5c3e687cb0da21aec3a381670f064e94016835f13ea28c44f189b90ee215e417d84d31bd601bc3348eb50a1d0d7e019859307ae1f2c3a3802d13e2289c4da89df09a61dc433682fb1bd5059e1af8a2d0066164c0b3875086bf00dc019859307ae1f2c51680998e5200cc2c98553171100de01680330faa1f8c3ef8099006e0d7c2ce94e9134516760168a2d1452289c292c66d13e2134c1ad435f8066164ca0b824b07b61d1c010802506bd00de01985930132505c12587d50fbe49c41768a2b145a00b44f88037221d0266515802d00661f543f187df013205c64f884d32695026601680330fbe1f8c3ea89f109a602643d985930a4a0f5c9d28ae702e229345b8892916ba57fc286457989a6293401b8b7082e3573c556818502e1149652484d31cd224a45ae8a2d0a2f5184aab40998a2e0f5c01985930f9e1ca43ea93a50fbe02649d9850f10c2089435a84650a39143e393808881330f5c01985930faa4e943f180250a1e08846ff80032e86061404c45178a1a00b401987df13e2134c52487b91cd1143e1eb80330b261f3c3938021004a4bcc001450d80661f5451645099f6e440a205cb870371101e0a08d1c88071d1c2ce8d4c86831b441374033805a017c019419faa6a270a064c7412181031617981d080d333a451640639a02257c26e8962808f59d4a764033805a01a47d68069008e018c01980c5033e1b4c0fe91190f8e0d041e5880101921cb46fb870b12290d6eb5f88868193113c369802d1b2e29e429291ad0192374c99443418066011c03480c5033e0d04369806303fa1f1c88c840b080e03ec227802d148a0d6c2f6973f1bee199c3349165054a4c9c0ec8f9b1d46221a1adc02d148a011c03480c5033e00cc1a080630da607f43e387e10f6907f622787270e525cfc3338d97000207f21a0c6d328a244643e687270e521c1c400419f805a0314034804700c600cc0cf835b06820f2c0f38a4513e2283c51694911396009c51487752d5a24a45b88e6905da189c4c18f39133a1e2c5b2893f12ce22dc03a8141095a00f46d643418066018c023834106b700b4522804700d203140cf835b13e10d86947951119d10d6e5078a2d139626d4808899d2d5a24a45b88e6905da0bfc79c8982833f03140348047005a00cc0cf835b0796079c3de435b8066018c023819f06831d1c06295c30f9e43c43e5419f805a03140348063033e43f4016804700d203140cf8a4500661ed40f3c7e10e05067e522850c818b011c03480c500661b4c0f3844f0d6e51443a387c7033e1cb43cb8a78833f113c36980232e7e3cac55594e0818b011c0198069005a29141a08cff01f603142f696470c2205b44ef89cb2d7e26741b08b70818b0d0403195c3005a2914023803311aa0d045248e69125207a45cb8069033e00cc3a387cb00c6283c01380c50e5a17c432b8653121a4c7455540c591aa28a43a38cff018a11341ad8fc31396277cb3d899d24963d24192896686b73cac00140c5818a14944398520818b03149ac8a7b0cc9067e01980630e8e067a1a0c047006601a40168a4501f60d04a1485ed2c8e18441a28a4d02da2dc44948b9706b50d0602381e7008e00cc46a8a49005a291403481e9136a39a44948a0f0e72249c5e485df1266203c50789df139628a44da967505f62cec8518ecd0a2d0b563a383d52232587c0134069808e00cc16a80690e4e1ca43e08341089e4cbc333406980d2011c01983410da6113c6a18b03155a149406996dc86830b541ec834085ab011c16a87270e52100c6fb886114f1100e0348033008e587c1a0c063004d0b56034850f008d) (ReplayFast.packedGroup 6 0x59aa038c097066e09e431e90e30b6605640c58b09070a06b424a80030be601c46e993810e2d06b60be8003031613bc27a84f900ce0cdc00580730dda18f424a81ac8ddb29244f88a0f145606e44938bc91b1e28ba0d6c17d031611041ca846f08da000c01a83870dda09e438b81df049606b2376ca4913e2283c5158c2f1a8a336c2c2d2b50a52282220bc00b088a110c2338b0885bf05f40d081dc84130cdc005872b057a05f416f81df082e10546dc80af04125aac3a4420980160cdc16f81df082a02bc395872716120af40be92ef0e525844104807e85bf0cdc39587271eee1bb40058337015e0b7c39582bd02fa161401081ac8ddb0cdc39582bd038205f41c2838306e22c241c387271eee002c0a6814107fe10646dc86ed249a1c0401281a304961d2401685a10f991c0639381ad004e1d1c2458441072a11bc999871d149230ba376c00b013a0b7c0d680250496370ca2a4585866e0e0c1b882a5070a0e1c393800b1f52491c0578de705be133c27a8749035a00b4012824b0b422a847ce955d145628b495a858484130cdc038838306e21cac1c387271eee002c13c826d082e10540138db9248e02bc6f3848b149201cc27a844110661d24237802d26660824375d2b5145901c603881411b591ade3cd846b0bd519c623c847f0bd1195e02d84ed08462fdc7198653830a164e24f80028a1b18cc276935c8173016c19a84f101e202e225cc7e70f3610262b38fc2880716a45058e9b0a5a33ba1a3c25f21d60fc216ac3ab21223e844a2887f1116203c15390e1212909ae1828533117508ce39e830507562b1410fc88b1f4107f688189a883d317b47f2861b031a061499984630035071e25c80e91fee29ec84341bd8fd62e0a050c5590ac627142bf89c681330eac8f7931880df28ac514809900de02844728a2c814328b4050806f070e291401694fb02c615ec5138de518a903fe08080ff05950286516809902c615ec01694fb144e26d46478db1129a133c2778b8712ce0c045b840999452286c0b18a49005a15eca7d8083144d01be515806f145a15ec01694fb136a28bc4ef80a105f625345c38099209a05e688789f0813300b43ff8a0f28763e8c4f8406f945629242bd802d00de28f451889e3137222e404c4167929a2e1c0dc89f082c700b4517406f805a29242bd806e827f134c4eb4107a222253204cc77705f654c2037d4c90f0a53ec0378099191e020c4a68a2113ba2e1c98c40999466278498c8b3325a1020e335915b191d01bea64878515ea3e0435e83ab146650b498c892912662e5440791f0805b020c016403785120322016c02d145500ce17c896c805b00dc0198593020e00b401286d3027e07f43e3402d806e041c01680330b2601bcb7f9239145101be01b8107005a059c0198593013203ec0378a290d921f1c85987cd0e4e039c9248dff07be147ca6280bb02c5039e34a8e2d0e2900b601b8107005a01bc019859302ce026407d84fd02f2039c0de87270e5254cc0e381e916121b844da84d3133a0bd48878929172e2d74443899d04665b1a0fbc18d0c2d071e04c89ca837b13f40168033013201bc0b380e72542087a0bcc06f1459059e42881bc81335c5c037c0330b26026403787cb004e00cc2a98179038e5432083c0370066164c01687df0fc61f540838023004a1b4c09f81fd22320f7c0b389cf147627d44f184d301f607dc49f8b87221e39a465783070622292413589a083ef440c67486690a4e37dc3968a7882cf00dc083813f0066164c3ef87e30faa00b4286802500461b4c0fe911907be4c2c22789cb13e21dd426981f7050e26740b3960514361cb46de8d0883ef00b44f884d3006e041c09f89cb0eea00cc2c987e3004a008c36981fd22320f7c3ef873903ee5afc0b38a491e6907de3ba91f682cf04fc0198593004a1b4c0fe844f004617b48db973f094237fca70413f889e1b4c0198593160623a2083c0330fbe28a40198037020e1f540b387e313961434019859302e203ec3a3802d13e204fc49482d516ba0a1c881899d0cd219f450d85ed03ed04fe887813f2d7d0b563ba835e83ef46dc2508eb50c2d05c636a941682cf00cc2c990e505a9041e01987df006e28a401987e30faa5c5c01684fd01cf190c51689b513be039c14489ca81cf27c417d910f1266203c494889313961dd41cf90a124220d1a06dc0fd01b634d201bca2b144e039c019859302ce00dc07d8171020e1b3c20487cc820f05c401b810701ce00cc2c9860f26161e0c01689f1139626d42698b092cb105c607380330b26059c01b80fb020e1e0caae802d02e21d1c3e3930108f227c44ef8a2909a619b4b198dc91bd624fc1888b8713064d146f641718f0656ec0b840d592b6498c4c84037806e039c083816701aa07da1afc739188507de0de89df03d200cc013814518f20f3c4da81f705da0bfc20e8279130507de3c1955d139607dc4da421f842a009a06ac10701ce059c01b80d5037b100c01340d5805a00cc2c9878307d606f427e80d5136a134c39c8b7f12521e0caae915f1395035601380d52812050c5fc41bd8db605c43a387c681cf289c01b810702ce194c1af8027145200cc2c981bd09224c0436787130e361ca410f8dff0bce147428f80e72d39194e019859306be009c32989df078a1f2c3e6872908fa14742a893a28ca7))))) (q (q (q (ReplayFast.packedGroup 6 0x151433c8d3a95fb10248a74af58d2e17b48064af38efa095a578caa905a52bbe2c48ef095db1ce41838fa095d3084c0ed4ae78a522cfa572c4990c7a1112570c2790c7a364256cc73d225e16247934ad38c721832119c28504651f062c187c0959b13b42334ab589e62ad2564c56324292afe1d582ef050a0fd255bc50d12492ad631c8fa48163015c0a480b09557158c112914e953f124c7234a9d8ac6130254bcf1b0fea3fdc197876c94ff1a8463b4a7d89ce158c52747bd802a07cc9a447998f7a285a388ca170dd61e62306c4f1001650546dc833d0e52183401084450e22438c28dc51b03c11ef62d4896f09b21ef253cc12100f2462c58545858b0a443a44fcdaf113e075a538c5611b3129b617d8fa294cf27ec29e8a4294a70a347bb4a518e7e27467a38bcc92934d4c7494915801a111a486c0f3029d240e3a28bb891d31d141938e1291ab1fd42798e3a91772d8453148738b0615f44df802d135d21c62378b4890cf13a483d47c189b21f02420c0150ae920ce02f8e9a904f2a744f047bd8f7a25ba408c9db1362258c42b89c68f7b279c3de89bc8fe739f45214029982200a476d47c3ab9226f23e0cd9f24d11ef652194ab24251ed64a6888b1e251e664b789e7137a27e45218a09026a137c2bf8ba317e11e4e72a8cb5059d1e162c487b08eff1ea43d387518b1226bc1d589d88e9f279c29989d68e1f275c09a895e8e17068c8cf47099f1e4aaa383c0f10222054a382c52d0a011bb637689b08e07361497487a88ddb263c4ac89ab1d1a26a2346c06b0e82136488f45a58cfe48622cdd3bb1481152e21184ed202a131c396803d0c32132e0b682ae895f14cc58c44678fe62e421a8d37513ed0b4e8cc879a852721849da420980b21e5c7e181c1883e131a0d6c1210b41054625789fa81a7006c5b38d88809b0e1c026407187920b82026c15109f213bc27a84cf00e20cdc005804d007a1bb46d6812706a2034c13c81ad21c5034e516800b066e013401e86ed02a213e452484f503820a4c03884ef041212844f88a2b141e00ec66280d30e9d08260058337009a00f4376815109f2292427a8071099e13bc6d68127141e0824734893111c60b4a0e0c071066e013401e8dad024e002c376815109de13e427a84cf03820d4630f863d010e283c1048e691262238c16989f9141214a45f442d3a56a16f4136c57d140108265078a3913ee281c51f8a210cfa4dd42be8fcb1b490706026803d26d609b20d6c04d007a09b40e0820900e20cdc6d68b0900161bb40a884ef09f213d4267837107fe10645a783430496370c52481ac84db01c419b8dad082a16ca026c071066e002c1368127015e01341a8863705a50d46038800b066e09b409380af009a054427784f506a22d6c19b82790c7a1c2c871435184da049c0a884ef09ea13e42678071005a2eac23382790c7a0d42233ca49141e119c51f89f928c62f842404467941e29242338e6912522cec24089f088cf283c51c89f7140e288433e8481174e36921a8c5a5068509b619b800b04da01341a886370e050d460a884cb04db0d44136802502a213bc27a84f9099e01c419b800b0dda36b4346846704120d0c1ff8b4e86a301c419b800b0a9618dc1a8828d079247747bb454b80e2002c19b8141015e0544265c4ef09ea13e4267868d0a96119e13c8467005a2d6a1a1c3370016166c0ef426d82a213bc27a84f9099e01c419b800b0996013401386ed161209b484e83430d1b18f404384668687009c2d081df17422a3c1218343092a1c5c23784408687119c34693a514560d0cb9186628b4b01c40058337015e09b42a5c2bb0b65132e00583370a96000a233ca0f14921c1c73489290b4a2cec2408ebc82a301c419b800b016a2fec3828e03007a0164093838702a2132c002808708cd132e2658467888a110ca2a84672c56006a265c6370c7a18fc265415180160cdc03880b500b200f43828bfb0e1200140438a4502a21c3c139801b0916111c2108a2b149232144f8470f80e2002c5fd8337016a01640028087009a077c385d3b30b651c260388e030282002c38492752e4236e2384c38700e2380c093800b066e02d40268059007a2feca32870902a2132c381c35115ce0a34acb415180160542265d465148a283c524870709961c0a384ca450c3e18dc31e8703141e1c1c265ce6909961692383ca4513ee281c9ba84810afa414a2d2c92912622cec47184810b7a4ad44fc454b82fa152c01345a18b4200b42d24705866e015420bc1471bcd01c620b863f0c3e1c14a798705082e18fca3280870c7a18dc30f807100ce0cdc6f38387024e0534381c70313f229144f789f713ea27ac95a87731a111c16038833700b2299426195ef2e011c0e5228a0f0e06281c9ba857d1022447a381ce69124e2f244948b3b223e40fc5044585916a129a043c02d010d12062c284ac882f01c420b409788961202038c071005a002c19b80970dda027427784f509f2133c033838706e21c1438182790fc22ffc8718bc5079e2e82381d46514921c0a382c02d28ca187c31e8703a97a24a44938b5d17921c0450b911f14111c0695a94b6835b51943a794bc80e701cc925800280e3002c19b80970dda13bc27a84f900ce01c41c3837103591bb62ee863706a106b652489f1141e28ac0dc8929124e2d745e492850a7a) (ReplayFast.packedGroup 6 0x259a216c99d050a3cda207c9df1e6e283c5f88a0083b707343f2879b01f22ecc2e987350e861d142078b1108da006c5a48aa7042e088410e834528d61c7438a8df30d76196cb7b84b50ac612ec74d916f15a61db433282ed251a10b4ab286df0f62076c010894d067e054c43f888b22e224d403394528cb711b404884990ae1103e2e987430fca1e6c37680190cb6159c2ae856b08d21c4c2078a2f0e8a1d0c1c3837d28d61aec3f2879b0aba159c74d87350a4e3a843d8894b11961404500440f8fca1c4c35d87431d36149c60a8377081e1db45178ea1099e1cd44f88f3713960ec455c92de982b03e4a89856f07211bb62e987e50f3603e400d8fc316922a9c10e871d09321bb25efc58914012b4e7968b3d0dbd1bb63f287150d761d141a2874328d61cd439481cd17be15c474d84ed0eda130c176928d007a3a843d8894d12a621fc445880f2cf62b4c37682a912ae2b144c94935931e26cc49a897497bf1f94b7b80048ba71f943cd80f90ba52ece3f2879b01f21c9c2e9c7651766006c10e871d0ba613b40028e5897671f943b380f90032196c2b3856b08d2103ca89856f1aae0e420e6c7e50c5a1a845ef8bb30e4e1d9c3cd80f9043a103c00d846d08d2353c0e6951297671a8431687e517652f7e350862d0fca1c7479a8c1517bd3cd6350862d0fca1c7439387650f36196c07c801b085208846a74f2d849608f438a4f2b8e861f74921474d8eee188c335874c8c1718bc3054f2986823ad2793c271079a1072791c61f1cd13c5e12181a69e0b38ec3e44eff89ea05348c74ee584e250fa75ac74717fa085475a42418e8e0f2c67f82150f92165c12080269db7053427a85ea9d83162480f4ebd930e25dc4c286bd1a1d3ae61d28b0b1e4640f2677c57d19dd04ae2de812b0b75031e06380029d6b165c0134ea5a642218425c4e9999363a3668188c09c4b3b042c1802d134d382e7058e249d0f1d0c3e88f7c95b301ac56c405580aa3ca2704c6332cba1c9c0fbc1f7071e3822742c94d1cfb222c6344e6f82461682736d5eb0971399e733857d1409399e016945c990718d46414e599e5a1e6a0c7c5ef031d39561c6838f16ce1ab66b4914e83d30df434b9321162203e40f441f78d5a07da703c5971c0d393e25192769c8b1f44721cef30f9238fea1b8e3b88fe1682716c7430fb61d92713c88d0d1938962f686970f3603e400d82211d71382e34e879b15eb2bac2368af49c1318cc0694e078b32009a434c28710d13816276922c88fb45bc23e86609c0707ec2f686151ba245bc8dd4aa3a0122a8c5e34e018ed61da431c87fc880713642014df78fce3bf258ccb19134d379627987fc9bc325ac4dc8ddf80d6135458d43e780460f9a37bc9971326269c4c789950b1214cc97546cd8d921a4432886cd0d961bdc0134ddd9666298a37cc93f170e298a37bc6f90dee1aec334839d10c2543499b8ddf07920f4c1c996571bc251946ee4de18f1228b26efcd81266e0e7451687891bbb24e459887a9145d3746396866108fa19926e1c6610cce11942284dbd863e2dca6ddc46d098536c61e890ec8377097c31181ba9b5f0cec5a04833804600941f2456f80be15bc3cb88329b33277c561d05512cd22f6703844490672b0c41995f9136120ce56188bd1066366402f856f06fa149c6dc95f912b226ac82a898e9b271d146c94ac39b7222f4419805f0ade0df42938ac3133a366e8258966958726644b18c33158643e245ec8331b32275c4f685271b7257e44af947919de26b2419c05f1d7e15ec6cc805f0ade0df429388330e861f2c1ce8a0f1d825be47a088bd13bd366602f83770add365e2bf92ec9b13156c02f4d4b89d2352c6904d8580be27c45008c9906ee512a6bed45919e53536b298a2e9a8b1d14146831d237a008408f81a72441338e2968ce31b49350e4d88e53138d34ee3fb929a9a6b1f7c3949302893f127c001872d1a5b108c3db4ae982f62ba4b164d2589b625aa690cead27d52db630b8615031a2db268ec05b0aca1302689cd690bc24c843cd846b0d65018e031965e887f30342e1843e9a031cc48bf4cf184461ae2637d0f50a6631ba675c1211a81334e1e1802696ab1fa45aa4cbd8d7a28e265ac45f0cbd32b64948ca98a662ae2649c14d09ea380a58ccb19158656b263cc9f70a66281a63bc4990bcd31c622c8d3898d3272c4ef89b510ae259a630c7dd164d31764f7862113e931666f88e5298ab139c5274ae589ea002c572490d921a1782624c4eb1539216642c8926963737f458d912e988f4db4b804c3189ba309a617c77b0f0230764f4802d13b13066455893898130cc400586372d0d30163d382390f552dde19b8b7697f7135c2de4bf78c6a345a5f6c637175d2fa63a182150fb64a845f0c0270b2e4a8a5eed39705a52f0e4df8d8122f1175e19787f50ed90ae63198ab70846143454691a7088e175c80a84c70e5a0ae25dec4db16e12ede2f6869717671e6c30a846d17bd2ea64c28327136d2e2e14f82a71716547ca8c4ba38cca198423e8450972320ac4a694da971753ac4f74b898cc61c64248845096d7453c331856708a12da64ee967d13912d96a2887c908fe1f2a5a7c32f16812d3623784bc87cf00941f34b3f89b233ba3d7c4bd098211bc36b47ad8ab2017a38fc7af0e3e1eb259ac67d1b492c2e2bf901e960b)) (q (ReplayFast.packedGroup 6 0x2abc01d800325e605b40bf820118312abe033807d0b0a27e4525c4eb20f51b9e67a8aae885300b40a9857b1fca1a643348429086a1b9c50a8a4113ee48bc3b789391662395cab0857b01965b6c52580f911e5395e0168a4129f61eac9d190fe8dcf1a3c40981530af61a5c0168429086a27c439c86691cde24fc49c8943170e2cc44718e571342269c4cc876f0a7a137466286e70f4d39be6df879114ce283a72bc699005a10a421a89f10cd228bc72b90b9141d395e1838e568dcf1b9c2dd4cf5a94a503458146558cd21954552836f073a550a21ac1531fca032c34d84348853204c34b868f02a63f94065869b0d3217b451d8a17147e10a44fc8435893a4db429190490caa2a94737836e885326942bd80cb085210d44de93a31496279c47983070a4e3de221ac02d148610d41ba89e69497032c14a8db1004e0f4c07c836f0caa55a221ac3071f4624cc4078927166224a45cb83ab050a47341f990f3025a3e2a214d4a503f6503409193a30cce279c23d83071f4658f45d092f3125226f40b696fa82a7204c7f280cb005a1a6c34c86970cd25a6402f8f7b294a0e749d180f90a42113cb1e8a4b1fca032c7bd94a501f21484227963d005a1a5c347869b2d32017c34c93a30ff203c440986690bda51dc2f284cf085210d427a87b70c3257f4516816d02a61dbc5208d6f134d054e6f589a313ca26ec1428152949728b45228a4b1482564c50c8b7114ce33d2525d5610ede550ca8387ad149637aa7bdc8612ae13de62698ca68997132c30e4f77829a13d42f14f658afe33ca11ec74705c608f475a4e678b52399a7b0c7390c4a31127a8c3b71b9e1c7a7a7c7270e5e0b9c0b291bc9e931c9c39785ef1805074e26b8739124e074c5988c049e8f1aac212856b08e53d0602b855b09813cd605c801a9e5b01642064d978a5a365a773c49d0706311a66fc2f719bd087e10f91889bc70bdc1428de29ccb49c41ea87db1de624ac2cc8597151d27463bc89d09bc705cc6f148b38b0622cc59d88b71662237c6bc8d75180a3ff272ec2851f313966278876899bf0a1466f4de39bc63e8236bc49d26da12f4260943d083e1b5a700c05920b933762768e008bb3337431d805f09d21fc43b6805f067a0ccc2ec4e4989da45126f4c1330b7d369ea2d954299bb017c66e95d310ce4cecaa4805f19ba13a404186af2ba600fc433854f287a2a5c07a8ff705660e6c19e8d61843a4a6266ecaf7010600b450794c71a9e35fc3c48939166228bc2c18d7c95ef020c51648d995ee25644c78305135521ce4c983ab134d1eb643989b08bb3219cae9854f11b1054e3c485d919b9020e041805e812b03d411082bb0721020e041809526763d3a04ac4ed1ee9020e1bb89df144e024451484ed02c61eb43f3855906ee0df424e8091097a3a9ca1e80cb01a23fdc0a9939b0106369c83a408386fa058c2ac849d097a4e6c4ce86bd0106024e7988a1a81073a9c1be8559093a12f4a1e8ff7012602543d687e702c603441bb80cb02a64e6c6a087450ed630fc30f863f130225fc2c180829a9f353c0168a270eee28ba6abc9e10eee27a2683c99f0eee269a3d6c7ad00be3e0c2788aa71bd2341a5a5ce65169628d26a7ca270efa28026a3d395273100c614a83d50cde1f2423f94370db64d94123836f070200c406b4249849206aa610c62d1ac1306614283ab278d2e9e5d38f40982b30642814bb3932626843a6899a921b19c423c890c9717228c8104b89971225748e9895697132e24184830512f12e264c9830f12e52d4e3b290d50ed12d2e3be8a0895cf2b9c50840c381860dba5a1ca0d142219ac5094ae795ce27ca58ec47b0cbd2bde7dc8f8713252b9e4b48a03284a267a569c9671402283ca12899c959f1cf44f4493589d22d4c3b4488385ca0b8c7248001034d1f96013807507923b9a32dce5d13f5171e2e988cc897706644c1440f842e08745c440918c7202420edc5632e062a720e6c3b120bd02460e687e50976465c9d58091081e1d9c3b282ed099e171c8a584f903b61cf43ce8f891322270c963895b00863dec15741db81221f9425d93ab081e1d9c0ed8b9307161d9427c914b0b8e0bb48cb81cd0cb600b450d888312ba276c4c9897913ae27044ec828702e62b9a441c9cb133a0a1c5c58883168624d44aa897d12fe50944bd4935850e05cc5078a0112ce2b9c4f8465b934e196c4b8898d298627ea376d08f126a0d04ae1464992ee0a1c4b945c78fca2c74207c09103b62e4c3f284bb07164eac8cb8691039a1d141a287432aca1cd406ac725169659ea048c1db17261f9425d80f11a8e0e2c9d591970d22470c1a280d50e6a1d0cab285c7012220ac4a68a2f29de103a2e3c7291e9903563f2914b03b62e4c3f284bb0716465c8e185c728d61a44ab2876705da546c3b293ab068a13b45178d810c925b7c43d8c2101aa160c7714649868a3d822e3c7e50eca133c3b382ed2a3612ec9d591972386076c5c980f107161a44334802d16ca171c376871d0d7651d44da89cb0c920e74aa3839f224227842bd8c5e8c93174c1a2882b0e4a23f444786488b8f171c37d8af68b8f381c2e38d50926b450c703912081ab26a406a89c28c931924567471d8f92048c3e346ed804e16843688af68cb7275414389a680ef01dc00145d3a77a27343c08a02897721840ed44b59b0a) (q (ReplayFast.packedGroup 6 0x2c13f44298b124bb213fcd41004209fc28d93f084d713cc46a88e90dee204c2148a0b137e25c44f4828504d5204e4fd89ad1a5e275a3c8c6690d1e1a5c002806300c2054c1ad86352d151d6e500877314590d6e4f88a2d0f220d6c3a186eb26821d6a1adc6eb266e1ff46c98a2d0f0e24fc49c8bcb166236e41ad47918dd60ce45fb9337145a1e1c4f88a0f127e22dc3758d5e8eb71e4449f88b72251054e0308635093e3812030c0611026054a309d5d91395054e34b8a2d00c626740a98061000a1a5c334927f13e22804184896716724c4a0a9c613145d018630988850eb628bc33480050d2e184c99b888500c228b40a986330fea13cc3b2850d140237f44a5820596ba4c4c4f8420195a627c2030c949110a184c6c08063000a1a5c34786690c662c6432d80611e363e24ad495af040a0802030c063110a2c644a48613000a1a5c334806109e62aba0fecaa50e65018652b8949110a184c6c08063000a1a5c34781fd1632196c946965129a601844c889a9138a14cc64c4aaf9b0251e455795a896331a649d141fd8c661a5c34786690eca1fd47c48aa303f9295e4a488850c26018c00286990d2e19a452b41fd83fa271a52bc7290a76295c26784f30dd63a6c58c93a3155f08045164a578c66248c2098764929322143adc6330a1a13b4211853b0eb5221630989491109292e67c8a429293516c517487390e6263a442c68f0d2e018c3098fe5110a28a400293370cd228b42148a0b131a26fc4f489fb0a6644dc1a348858846143455b8a8d09da0cfc44287fc8caf26d44c189df2106272a309c6570c26001434b86690dd628b45078791127e22dc6af89f091931f743a192a10f8e1f2c36990fc910f11ec8b746579026195a425c7dd11a1204e93f87c38c6613b4211875b801a110a32bc0631fca195c3ee8ab709da108c19f805710c2131a03dd1cf00f51b9e29684d919dd195e3a18a8c8c271d0c3ed82910c260f7642883dd17c1184e3ed87431efa184a32ac4510ccd184e0318be90fb61d0c27990d28b4715946a54063a362018a28ace4112ba25e417e89aa8937097c4a440638d3246e403144778e861f6c14883d907ae2f82031c63300c50a463ed87431de61f2436a8e0680c7018cb45849b065e17b47b585a30a2a018c3a180050d321a5c347866908ee4b4c26784ed05221bac309465193f227ac4e1895f13ae47444f64613895222dc49f8e351459126e2f68f6b0b46003428a80630e861a6434791b31a2e1d9c30987db088211de24d847728a24fba2d1c0630e86597228ac5ed00c61d0c3998f6b063a3c747cd91bd006b00d400140638d3246e403144a1945e10a651689b513be27c4a258bdf25d500ee01d8a3c86b7360474d94791fc1018e03186571fc9083651489cb1402260c4b389df141e097c75c4063a362018c34b80050d321a3c33485ed1ed6083478e8b091ed608343b38f030ff9083699b832f063a28b41068309a89627c2106c787128a277c4078a29139626d4841898280c7001434c86970cd22c2403142018dd63a6c99b81532ca632e432d4153a93e1bac5ec40638e8a51ac5178a2d17be1cd4aa1403b93ea378450240059fca052c031803b000a362424e8e8100b60d6c30984c10e561d6c15e403b8d2e28b4043814b00c617b41068309051a00b434b868f0076054c7f286990cd228ac6ea8200841b018c0a58309041908065b88e6905da0804313884a841b021c1068063005a1a5c0a5803b02a619a43a48a2b06b610a47cd82ed16e224a44938b3b16ba2cc4a4e8787293e54741d887c2885317b4688806286b717b424e8e3106b50c2652284232d4d083634b8a2c83fb10a418484a1135207f47c4893f116e0832184c9d513f625c44c689a70612010c93244a18e7e3e24ac880612a3a26445d3922e8853290cad7873f1379083639f820c80c700b434b868f029600ec34d8fe50cd210a42508a290e9619a428a806312ce267418688868a2b1ce43348081139627c45168a2f141e26749179011127e24e45e58b3120d242ac41d8d8e89434db451689cb133a440c49f8b8717d610d65078fcd12cd10a634b868f029600ec33485ed145600b46bf89cb145a28bc4ce94a709fe550c1ce910d07620ce44da8f37249623220a5d04d02950d6e2d1800282971a3c0a58a2884030bb4100898714a626e417d838513c508061888b0913c5052e0288a2b08520bb4028802d28ca1a5c01d81531fca036433489cb13e228b451784d3040252f431389831e7226741ad9103061a052c49f8967116e13d48358de6840324a44938b5d166241a42ce928f040110a60288a2b13e2444c0168697145a00ec0a9974884032a4c7848d7282a75abc72589d280c3255c27f895a80a31a6c6ff8051000212846a5805e80a33f94028805f00b6219a028c051093a017a028cfe500be4ac4433869b1bfe4054030403b9fca204c01d805f086a4ac44338051230500ee0a9857b10263f94065802d0d361a3c2f684291bfe16542c8802703f21b9c28a8651154a2ed46d880f51742080451e8a41134e564c4df8655000600ec033807d0b0a292c4fd4655a5e605b40bf8d6d0c4e2632100c153085216542c88fe501961a6c6ff80270dce2a940fc85ed0ca22ed45d08699274603d46d88515005a558440986970d1e15ec32a8a3b134a28fc4de89e714ae) (ReplayFast.packedGroup 6 0x33e494f833f091a19c42f080ad0ace5a8a1efc4f31c5a187c3ed87432296103c50d83df08ee2b8c6a7848d0bc2149c51491d514590f7e3ed874309e61da41768e2d0c3e3e4c8a58291081e093435d8a1b005a170c58a83df022a17a42418a2d1c5e28a433e8d8a8b87272c94f8e0d173a5142207c7db1de50a463ed84f305222e744da87db0e863f2c279829121162e743b483332296172ca3a8a1b05da0f6c4e5802d051231a451688891d4a171a158c5c30856131c25e82b10e5a05ac2c943db939659d44ef91cb127e2514445880f14520fc412f89751f3a2552148c7db0e863f647d88fcb13963e4c148892b28361c7401383cd28ea0f6c6a7891924f90f6e3ed84f31f263f6414894751c5a187c50d802d081e19a44c18a01133a26d46898e5c85233e4c2798e2d0c721f6c3a1876905da3f2c4e58a1b1fe20a443e38e0714520f6c4c187430fb63f2c0168a2d1c5e40aa1edc9a512e619f41ed4ff18fb61d0c7e58fe19f2613cc71686390fb61d0c3b482ed1396383450d4fd98e861f6c7d64e0d933a28a45138e0d13053ec63a187db1f963ec41a24fcb8f921f1c1eb8e069f633994b4f89ca9f5b1f1c1378e069f53506c38e826f004d3e9617687689ccb1f6c3a183d51cca19bc3e483290b32381c2cb82471f2d33e62b187db19f21d0c27987691f66029e55384c7014e1ada689cd4f0f0211dc4e5469f86fa1f6c279874321162e745b284b90122381c3e38d130d3e1b6a7cec28920bd382e0f48e0a9f33416c4b34f97852a5d449b24f95abe6255c17e898e8937258402189ea87b726841e683db1326126c4c74f9389e618fc7164acf8f3a264c56784fe928f325c4a386f6903724fc4a68dcd10353e463f884e90ed93e1e4da874506525ae27bec3311c01372e1d78dca9ef70ebcb5e4f758d76357201fc03f2ba502d695680b496c314b45b04f698fee09e47b44f6b9d5a2e0a7b4c49925fd3d4629c878a9e831f7c6a98e070f8d3ce62998c269e3b135c6f88d3c9e0f2ccc37b4f038fc24672771ccbb17c53ae62c792089d6b0a34b204b17999a28b20c8c191243a01e458b4ea79c0e1f32745d3150232000273bc4d316fd361602f87431e6e28bc516830911722f7c97646b9945a3cdc39387292ae62674334873500c639dc5ef8da70fea089435c95e108de11ac7408d851db6259a740c7292b9539de0318e6f80be5ce4ae94e578e4e3c1a611c7e31845116e2dd85bd08b6315a564c7eb1591392e17a82850219391639c90989c830eac576458d8b1a0ebc3d54b77829a1fdc5bb4e35868a095a718c4f71db9381624f8e1e96b313a45ac4921823e01e248bc25f122e203c4904daf89ee2f6a6cfc6231cb935863198bae962b1d141ee82908c5b18b458a4a8d8a1a2a32686c5dd1f36561267cc7db0e8624d2149c293264133d66868bcf09b2160c6cf48718fce158c2748729097a21c43cd4c4d89f236ba5b5c4f10ed5204e2788813067a020c7ba8ea714f602541c8803f1ac12cf624c85da8d5b0534190841c8bb718f46a845d399f2174a2b4c2170da62cf221bc74719e9103e016879b0d5a15a410b8b6b26921c9ca0d4355805a1a4436492151ad2159c20741c781ea29ea0a5d6d7184d00163bd89cf0f3a55947508d330e4612742ac8005138e41940a5879b038e176c2f68437084a0d5404a85c91539176e2ac9065138212744e486211c0a5494626844d060e176a702c559093a4cf2626c03d2a4a0ba422685db9f8626420e3c559093a431c7ba941d09d6176c0e3851e829741944e08669029629ec4e492b10c42256c1899732800b3a846998559093a1dec4e7879d2aca1d2c2d48c4d1c62431ca92844d000a15647024e318ab2273cab2874b000a1e6c3ff841f16910016334800502aa2722626c5590b521d2c26784e3189a3a9c4ad844d00ae29ec702cb490ffe1e6a2efcbc90bbd37fe117882482271f841e58bab178a044c9fd46538ca639da376c7470dd937862a28f78960b481458288190cea4f5457f4db38d0205d45434d73875e35ca6d8c6c1075a1ea26c9c30714d22d7c53a4d7dacc225326a5cb35139d34be2c391170b793446021880699f300b4ab24cf58faa0f744288cef9c0e1f2a66dc9b30c4226e2623cfe516d9306695684c097ef33f449c8b31121924ae3e8892a97d7164c39946299ed218a25f4c583261d0b5617882d4843f0bbc10f460dab9a1832288c76f0a2100c60168030890312942404047808e272a5f2d4d5295d2f863a08f9097b31e0c9954ba78e7e3d425d0c0911c892b4e3ce8d7c838f15640e34abf8e7e2afa04cc73901312abea8a94da94d70a7ca7a453f8e7e14fa3e0c02d19b5100e3e08402868f0c0c1a34a57823a3a2a4bec73f1dc525268d895be8b47164c2d141cd85120732486c73d2279177e3a085de910b000c6d94813893a3d023a7c49d188d06f62b181bc8def1cf48bc40d7852a36c2066d31f0105000e06680028097012c001402f805e000a015c02b0005000600080d680f3000403c407f800201fa34dc95f12c243dc4b7458b92fa14cc4bd45658e9e276228dc7d5121a429a16dc52905b505c601280210b4205c2253c7e310a23ad21adc0570aca2f9213fc00b14d509ae2c5806d094d018e0028fe50d361a5c347866900c601840a9835b0f2228b431a826b09ee0cf478d91850292)))) (q (q (ReplayFast.packedGroup 6 0x360451685270af61d949468ee10ede3362109c6390fe212647f38213003211bca894213881e13cc31c87f10eda084ca7780ad1569084e7f3821309e618e43f8840f0932024406a805f0aee00540a495130bd2109c34788f7280e19c436f493d803211c4a894213881e13cc31c87f10eda12648a587290426130c0548fc884271fc48a587290e4e18e420784f30eda126406a841f156a02a4056886727ce17a410988f7804a00842d34213a80e19c422893230dbe1bf41098664881f003455a43db80be4cda19ec33d094a0f6c47b833d07b628bc20784a50c663c6c02f89fd0b0624f2207ca29067a129493f805f081d23de02f8a08867b28b43198a4b17ee3c6c517806924fe13e46a78c0105722adc19e89af136e27846d4899f130a1cfc47b49afa09a28a43198f1b00d249fc6be89af1b9224e45988bc29afb28bc03489df1a531cfc1d58dc917ae34aa600ca2900d249fc6a789ad13e6275c39f866d075655046954bf78ece27b2525ca2f145201a493f85a90ece017c4d689f913d627cc3368d9687b728bc1ed857f145a24f693f95151afa2b4a1edca2f14520f6c49e853317ed24f649e8a2f07b601a493f86331a9e300450b89a50e7e3c6c1428a4b1b0924f651783db1452597451684a512790f6e514927f0c66284451a89b71e3614cc39f83da9a27020c500927f1a521fa46898a2f00d2353c4ed927f13621cfc14283ab1b0b3ac46954d29941e18cc0418a011dd2344e51780691a9e15fc29495151a2a1e9a49ec66d1b091d9e2868a8d0ece14ec3fe404f8ac61f9c4388e811f66013a463c5631d0212e42378fc28ecf2a3455b87fd06721f0a38ec9b11332378c4b1434786522daa0c8c33b16d501a645c8a2f00d228b43a181910fa21d9427c88b9145e01a43a18191145a1f4435d8a850ece1c7406a8a0f068e24f41be831d118d24f64b388b9145e00b450086bb00d228b4495839d0fa203545078743133a24f40188e01136924f64ce88b9145e035435d8191141e01a451687430fa21d9c1a389df12ce1d94495839d139640cc27689f0868f259c0168a0105da24ac1ce874316aa3cac59489b5068a389c8c04069917228bc06a8a0f005a1aec3c1893d14020d1c7958d29139626d4034893f1796344c34689669a2722e45178191068e33de3ee878d867636da1a3c9df145222e451780d5141e00b449e8d4f144e2804336834712ce04d426c857d0b7a237c5ae878c868f22e4517874319ee5bc41a34cf7917228bc3a18191133a0cd46ce4347930628a44ef88b9145e0354016893d0e861aec6a7878b068e24e41ce88ab005a28043e7857b0a0124f6507852d140124d61978d16918f2d942d0488fab0a3042053c4e90fce1da42b18fb3014e24d236cc067073a2c6a0c8c8b91a261aec6a78a2f01aa1f443a18a8512561c740c885a128ea28a451389b50db251441be899d050a18fc49e8cf713051b666898191136a28bc06a8a0f0d761d0c495839d070e267471588c7111e1b647064e2b810628043468e0d989a259a700d02f0d19378e179828501912e264cb8957131e2236346888d20bd06465178d130fa227fc68987d12bf2064449ec6331435064668986bb12560f544e587d107960e743a1871d0bea24f418e8b9d09da0e340c8926c927b26745c48287127a28c44c289e102e6478249eca29130624f44ef405d807a0a3c02e40b9866a13c405c8e009b1703845494d139a2628a2694c743079642da689c633145a22e430f8d4f145e286c01680d51402283c29691d499f3277ca8a89b528b6378a661c49d0e8a55cc805957115be035c2919049004e4c946944c1d8fce2bc258ac9df14521d1499c898304be37dc76e87e70e1a18cc4ce8b89143605cc58a8af1139644347444b15945222e47988a2684fb26c450c860514ed09be1e586ad043a09f4856826e91fb0cb471548a98b1a2092422cff70e111f6e3ed818d16f91f6e8d882bc8f8b15f42c18c1c8d3f108c3198cc28b9717bcac245c78e9638a4a9045c380321aac94145679c0e2114013451b8c3a11de1ba86b0887f40ac4c1440f9b0228bc18483dba8b622e4b52968e8563447451742919b023b844a6888b28b60b2a06ac4f301aa18cc71640d588ee267415887db0e8613cc3b482ed1f26103c14880d51c0e1b442cc8a1b0b962e741ed8a2d09720e3c0a78fc310c21ada158c7db0e8613cc3b4840f01aa1664158851b0b96469c8dc93ff092610fc2f5451b88ee2672158c477081e0a4406a8e07048e092c4ce87db0e8613cc3b48e2d0b960de415a837b1d5a0ac47a24477853e1f6c3a184f30ed20bb47c9829101aa381c36a86d1143611dc70689ca88ef11dc28d88fd0fb613cc716861f0522035470386d51a9e1b4435d8a1b1cca51d451485670cd20b4ca6345679cba46fc4db451b94361f6c3a184f30ed20bb4716861f1f260a4406a8e070daa1b449a8887f11da17ec33494c705a62c4c4e544779f26260a207c29101aa381c279874321161b5412387c50b3200b47f08aa506de0dd400083df958222a206ac29109e61f6c3a180d511921da48a587cb2176123494f40d58522103c12687db0e8600b48a58f9307be1a7c23b89cb0a362c54a3a8ec5068a035228dc4f30fb61d0c94f943728a23bf428d4477881e0a4412683df0d3e13cc7c987db0e86452c3b4847707aa) (ReplayFast.packedGroup 6 0x1be637c8786868718fc0058343004a22f23a8c4e11a211c4627788fc8e0350bc72646df9cd22cbc37a469b8c2a5b2435a42db8b020b6a25ac637176d12c69ca848195521e6a23ad3370fe61e2c5214429955a03d4b0143e98a9e03442ca8c16867b17c45d1420d84423c620fbcaad15be5c6c29140ad87b6018c02f80ad145227c4516944b1402286c05ec67d1a3502b6517805f17bd0176517805d09e602f402f837113962f7c4da897d145d01761c3805f065e018c51783db13e2283c05684d103ee020402e41f780c607dc4b384f917b62d6c01e820d051a103473581591acd083602f8a2f1d360dc4b298a2d12962d7438041f780be1bac51783db015a3a6c61f832f0e4e1cac1c28b5b007a0af492a8a2d1eea2a8202ec05d051a1b7c91087db10c9017674d8a0f145e30fc4da8c9b11822f2c59d894d0902594cb6d805c815b3a6c61f94c70dd6335c5164063945e18cc056803b00c6353c19e81f7065e3e6c02f8c3f041a51e474d94b9129a2f2c1f48745051a339c8de43e99d361bac5169479297225344a58bcb16ba3c5467e9076841b13cc2eb41f780be02b4031833d145e11d4056803b03ee1fd43758063067a28bc6a78e9b297225344a588b716ba2b9c67e8a2883ef02b4031833d145e22e401d8633164e360423a81f7132a265c5f9898f0a6610a20fbc4ff139612d44da406380be00ec03185ed0c660184acd86148077083401d80ad145e0fa46a788b900be1cf423a81f7134226544cb8bf3133e2434250cbd7262511d65048a3b13f225bc51a890d09aa253445b953683ef128423a89f313d619b40fb890c88eb11d449f893916623ffc37b896088eb372487b8a0287d3017c01d80638c66018a0fbc94d12962d743c4869b1ffe27e2031c0630bda07da01dc05f007506364b589e310ae26e201dca2f031a22e46a78633015a11d4106803b141226f44fc896f09aa2b6201dc0ad041a18cc23a803b1b0228bc0c688b91a9e0fa43a887a912962d742c48dc7140500ee9af803a87d3063451780ad041a18cc23a8d4f1b024bdc4a68bcb12962d7472f83e90e1e162c4a78913001a12c427988b904be19b46d586f08e1f280c29989f287d31e1c1f483ab007633f44f990f912d112c645c8d4f0dd61c446c08e9b25ee25344a588b717962d743878f1519fa28420c6c633015a11d40c6449b892611f6210844688eb595c6f28902831b17b403086330c2a10848dc8d81041a02b42f680610c66185c30a818d030a126c02f800d145e272c23e8a2d13be12c43318475088a13cc95a8e9b25ad12c635d84790962111427992b48937017c8b7949288fb272c02f81e3054a4c9c91089df14524cdc4c1825f125a26d2106c0ad0c660cf42f6820d00c2017c30b8615084246e45d1966705e34594012916e841b02b419e85ed0c66018402f81f788fa185a056ca2f0c6607dc02f8a4b1172353c056820d1d360bc4a3c88c3093627f44f68ad519161bda24dc8f70a52281450189970936322c63948f793ea275c4f9897b12be3bbc6478953101e3b2a178c05f015a3a6c517863303ee292c6a7820d24fe28a46c092f712a6203c47b89511562275c4d6897b132a0eac1788f32956314a45018d13132d25465088ab113d923de056820d0c6607dc02f8a4b1a9e49fc74d8a2f1b024bdc4a588cb12a223dc5088ab19a262662525c5ed0c221a5c23ec91f0c2a11f43324951a4fe360402f80ad1d3608345178d4f25ee25344a588b71196357c47bc50113d5230e74d88c313fa27b44b189990dee2ac461948c38e7a1e9c558870fa8f21e9c4a888e30b7a12a4387420d86ee07dc4e580ad2bca28ba056c6330fce239405641f78c660df40fb8d23010507de517837d1c1218cc0fb87270e5e17bc5aa8e6d041a240c18e91bd099e019c74d8d7f1186184a106ca2f1b0208320fbc63303ed226e2f686110d2e599c30a916f084200948b28ba28e9f0cd402f874f00b2226a3edd23d00511b7e19783c90dbe0a343a2832f05ce46f491e84ed08022e6236fc07912911ae602c87da897319a43c74427aae6164c0fd8acb17450b4eb0581fb15410ac610989cb01aa0ac42798b148563360415840ad842613cc21387650e6a02b416984b90dbd02b627987650e8a1db406a80ad00be219c4da803d145e277c51682b7157e2672148ce750db902b606a8a2f042628a410984f30eca1d143938427015a12343b682910d7622e44ef865f140226d4a2d898322de37f42218d3f234e2672148ca01145a13cc3b287450e521c9c21380ad091a124c3b682ed0d72267419a91a705221d142c486f7129a2f2c4da833512ce43e44f842918426035427982b91a3a26d44b3801b0b1201ac14882891396110c8b7901b20e91ae606a933709e61d943a287350d722a344da89df0dee34fc21f89808d731bdc4ef894b16ba1ae487b8d3f135912864fa8a050a66128235cc58b094316246ae442784261284279876d065247fc056849301aa1d9494688f7084e1ae4adb48f7954e23da4d7cf8300bd23de4e5899d01aa360427f44a18cd202b424984f3042603543b296170e8a3f0cb9b8a8d00be1282213c33d0d5d02b6279876d015a17ac5f78d36815b2184279876d015a17a45f78444815b13cc3b68d37001a469c05685eb278a084c06a8d81084e38c416986dfaa464a32213c0d509e6)) (q (ReplayFast.packedGroup 6 0x248417142ad8e8e1b2442883dd1d4d054698382e2816718f421e407f8cce11ec6e1406f870e38244da806f00fe02cc3a58a4516e224a459d802d055a0dc40a842ad869624a45ae86eb055a38bc3c542ad92522cec375960c816700b403f804d065a1ce44a88371148228244948b5d22be357a043c74b18820ab44c38b99143d01fe016832d09de01641b891b1057a0e1c584841f0986131c396886108c6599c5a58059065a13bc1c38b09083e130c2c98f5b098e158429387391c0201fc4948b5d0bbe233203fc74b16e2191ca4a406f80fe3b9c03f806f136a382404087390e962914517838716e224a44938b3b0166516404388cd2e2a51645e48b310e96291439c82c513da1c4450b42c58b062e9416284cc8e2335d43a58a4501020a7c2a387a9076e209438847a98e962914040829f0e721ea49ea8711906243ea043d4590e9629145b8893111c6249c4948b5d170e0fac39c808723ee177e14485de8cb733343c345df86e21e2c4e940b38e9629145b8893111c624a45ae8b87124e0fac39c8b0906e2113469980b3010e1e2c8fb828913a502ce6998b711252224c293951d05120ec462c83590af602ec2904087966227b44fc85df0b061dbc23a407f80de382474d808700fe02ca23acc051af23ff20a8c9c51386312c4e340b38e9629141b883870dd62dc4494892716ba2cc4b3584752ca24dc203fc9b51c12013419684ef00b20dc48d882bd070e2c2499b841f0986131c396852708e2118c305966700fe02cc5218e7b117502ce7298d4313a6135c6668dea810f01bc74d89b51c1201340a88e09009a0cb439c84ef00b20dc40598387161228bc20f84c3098e1cb42c9852708e2118c726808682a33a6c3a58a41148a24a45ae8387145e31641b88d5e81673824026832d0e7213bc02c837123620af41c38b0922ca28bc20f84c3098e1cb42c98527161e021e7ad8e5b00ff25344a58b8716ba298cb35937680df26d4704804d029a13d403783871612124c03f87f701663ddc388832d010d02ce1c38b09092601bc27a8e090a4e11b421e93370c3e22ec516407f870e2c24249806f09ea05344da8e09009a0cb476d856100fe021e520837102a101fe584849309ea0534a21843d065a2c242498edb0ac2053427a85e90a4e3824026861f0c5e021c01e80b3024201fc4a44151924e2cc44948b5d16764cdc505815100ce02cc01e89010cb637f44f5490195122cc42698901138a43d44e949019aea0a247298e450b12240441283611409282e5058a4313f61f6e2998f7882a32f245448f13138a270c269912e80df13d40a6806f1c4e2c22043ccb113e101be85789b51c120cb43a5857b0b22165401387db010e01bc8328a432e3e31641b889d2810f0cb42c88595004e1f6c2bd90af136a382402687390e9605443b78a411252249c5ae8b311ca61e9c35d8b0906e236fc95f8e5b010e375a520d10f14c625ec31389f482a31d2c19685910b2a009c3ed857b215e13d40a6804d131a27ec52084d31252161459d8067016600f40a847db89ea053424c87db231d38ae75c83ba900f14a426e880683a71dbc0e94e09ac723822713c4930aa2178a706c5330ede02f2640cb871e451c460a680590e220e0c09093e700fe00d24a8c7e3029a254464042c3a25e0b0c6fe4e09809a260a700c04d0e7213bc02c8371070e25dc584898b0eea0a2420f84c70a4e42326facccd1b4937ce3f18f2904dd3796318818b1612371e3518dd89623062c588861c935f3f5c0c48d6a8bab017c27487e7135d03be3f8805f0a9e219c274849929de03bc2ea8f449b6f46c45f94dab8bde4ae26cec72909ce3ab457384c10bd6006c02b93169b0b134c4d64d7d879a1ca43f0956e80530c743988729005246f26afc9c313a643dc4e24a09939638bc3c08a089aa738944cc4d519196140a69bc61f0c2a2922691c1fb0005344e0488a2a976324645d848178cfa2832004c817001134462b08b2099fb459c26284251f85339e31e84991aa2381c5708f690d9e009c0a288610bcd159e3ef8f411aa61b3c2b34cd9893e293a66bc5cb0989322e13c833721c530ce063801a984b053418f84f50c6e002c6f394d709363c62600c3190c6e34325f9cbf317ef49840be859297e70164930818727cd2fbe14a938c97b71d1c146927a97af14a46124bc38fa2018a5ccc62518812e3e81289108eaf184444d837d0ead2d6e497864696ab46ac1304b2f861a2ef2593d6ab2c052c5650c84dd13f52b9e2738729171d2b6600d8ead17192b56756801b083e3a022d1c6150c2e10940bf81890b46006a520ca411c1e28f255ac4e7231d1c6e2488df30e3637d443086fa956301dc01340898bda0222501ca0521ee27d24bac67d13dd258607c84790bcd25467938e06929f1f7c794492d925a1d1c7d6492da8ce2332481c4991b4123f62f696268fe7058c3ba828728ca233227bc631238912be23d916f0c350e4e2be850082c71fcc0b187f3072612bc06a878309ee13b437544f796ba33a2257cb5d16761e0c505847509d213dc25789fa91ef1f247d586d303590e4e47b87f3145e212c3c1834b053e0e4a47bc2870eea51d446648c38672384a45ec29f1f2a25d417989548f6b0bcc3da8e528fe70a1c3ba873d119912e621184e70986131c39685270972186a3edc2710fee053420e8861281d) (q (ReplayFast.packedGroup 6 0x3cdc3a18a2f24d2252c5ae804f038e014499b86eb0f1502f63a2804f0e8602240e3879912ce1d0c79b8051009e022414881c7266e3a6c39a80bd0a5a283a148c9fd0806276205eca0f00d61364746911e8113071c51680890e8601440e39337009e3a6c79b8a0f0a5a02f426c90d1193502f63a1804f141e0224296829100a2071c99b8e9b12ce1434ae68a1b017a28a2199c8e108e90a4602781c70e860144375829101123cdc1f59337145e1cd450789f109a2326445984a885230144500804f1e6e2674148833b141e1a3419984f112cd0cee027874300a23a6c51787451796253442a42918e86013c0e3899d00a24cdc74d8a2f0e6a283c4f8829106e22fa2199c1c7065e259c167c72b0e52471c1b880591b7624da148c8cb0dd61402119c76700c5071e79b81c70512272c1be842c838f1d0c0288a2f038e1de450041c78e8a1cd40e3874300a2013c106ce9b172228ba0e3c377009e1d0c0288e9b1e6e28bc4be89ca81df3cbc31a8e0a809f01443a18a2f0e6a03bc0e3809120ca353c034804f041a071c0778f370e8628bc1d883771395013e0e38091009e03bc46a874300ba10b2106cbdf25c1071e0e3874300a203bc0278f37133a280451789f1061232644b38f1b067628b45ef8633228e28a40e5ce0d1435071e3a1804f01de0cbc46a9147015903be028804f1e6e1d0c517874513e2277ca2d81c712ce1c4451481cb0fce36e401d8983143603bc7a5899d1d4a289a0e5c743145e014450089f114be28b20e3c0510e8628bc5008ddf1e6d06fe1d5806b23f62c6c4cb40ef94022f7c4ef877914a103a62ef8a1a809f013c07480ef0426013c07484e90c72175a077c63b06663e42074c04f0e22013c048874309d23cdc5178a2d133a259c11989df228a103a044c0511401013e27480511e6e1d0c51787450e6a1ca4044804f17be277c77083ab12962d74077899d01d20a141778527098200f41fa8a2c81df02243a1804f145e1d1439a805117be3b844a6888b1e6e277c1d584e90e521c9c68e80ef098258dc4b3806b10ae0be416789cb032e2b54ac28181039503be0448743009e28bc3a2873500a22f7c770894b16ba4cdc1dc40e9a12228b2027c50d09d21ca454e87e7118e158c3cd81c7009d030ea2d89df1306280469f8dfc81131434044833913060224438832f0e86267439a8f3700a24cdc5148a2d143619f46cf40898e8628bc02888710a1a2f7c04493370e6a33ccb87894a811313a43fa876d0a1a2b9c3a18a2f00a221c45ef93370fea13a479b87290e4e28a45168a1b140219f40448e230d76106c97686470a4e593c25e40898e52346c29384bd110e593a028c05f0e52030c30395d309d20144a1e8089044a1eba044c05f0186574c3038051287a13a4433803f152e03a42ec8213011103a607487291a425754015408980a2030c3a18a2f0bb241d2028c05f0186219c01e8f370e8628bc39a8727037e08344ce828500a202244e588d513be0bbc5e8889480a3030c07785d500a239ba106c05f09d2574c39587291a3a0ccc106846f1bf646ca106c05f09d21ca468e80ef0c0e476443385d50e861cac393803f0f82175cac2844d02fa46e4148972e837f030c07786070e52476402f84e92ba6219c3a1872b0e4e06fc68e91b50f825614226801b03020a447b641bf818603bc02f95d310ce1d0c5178735133a13fc4e580f5236a0226303872923b2017c1f4802703f203bc43385d50e861cac39387c1298a1c04330844d0e120834148802a80a3030c02f95d310ce0144212820d011103be1a181bf0c7603ba1a1c711081d030e79b8743145e0d0c39580c30e9e0b5650782d513bd030e1a1805f09da24043a18a2f0e8a030c2858aa7139651ac409877b1a32527a285c0c306863cdc3a18a2f0a16283c3fe89df1b720b52285c7450e86017c1a180c3133a18fc306879913be3cdc3a18a2f0a1608cc4b1450b9e6e1d0c51782d599ea259a159ccf512ad030e1a1805f0a1a1d0c51787450e6a1ea4293855905aa030c516899d0ede10fc51440c380be1ea49b688310e6a1d0c2ac8f89139607cc6c48527068628bc3a2872b0e521c9c6e98b0d0186425c35d93810a16144c0d5944f0566587c0e5839d2c064ab46d187988f530d0c02f84ed1202143479b8743145e1d1439484c1007a1ea455389cb28d61deca4f8faf12991ea64ce8a2d157e277a1a1c05f09da24043a1873512a225244a8805f09da240479b8743145e1d14724899d141e160c3d4936d04e60d0c4b3806b0f6a24823d4c743145e033402f88311c92283c2c184ed12a2267431f8f370e8a1ca426087a92a4a272cb29844f076225344a594551116058c005963092a3017c2768b0912031ca42ab8b8c85fb0bf44c1485586e2594a418c05f09da20c44a8885512012546418805f09da1b5c00c87430e6a24048a289499f1224869d189ca9203017c2868af7199a353c3a18a2f0e8a1e2449c8b31294e2aba3e2c7c513b5215619790ce90632bdc3a18a2f1a9e020c02f850d141e160ca5c894b16ba531c3c447a980be1d0c394872727460064226904710aa1f04728846f160600ac86240c38e561c9c33286671ba61b3406193808e2306fcae682128c8f11fc2d346078a9e017a16ac99b1366181c4ee898105aa288a2efc99d130633e451643dda376118c19e42c585ce) (ReplayFast.packedGroup 6 0x30e26a85d901aa28bc6c084ff1396096406189b484b3013c2a795d3093a096493b8ade89ab018c4f843db927e2f2c89742338b122aba0e5c14300ea02da0dfcf95117a25ca056c04f0fe22d4a031c4a50fce1e0c1ed84f301aa072c119804f0c5a1294056806324ea28bcb7884fd14be264c4ab898f09aa06fa52fcb3912ba25641d58a5e967314cc59c90f683970f6c25280d5169e017c5008a2f14522f7c0e540ad809e2e040564b4f809e09263f8914a835306a40d5824904963a3a5a5c77319c5199e19187dd1a2e57e431c866687b70f6c0168a010ee6281c5a58a0e90831f64420866e87b712943f38a0f145e15fc3c184a507b62d2e29e8b3f98fa24e43c54895ad564f4a3f3c05f1401037606e80be840322dc100470d9e561f7402783230cde2fbc5b9847f254d17567ee93ac85630a148494093945a1f9c02784f31dba18cc31f80931b5e37dc4ce80d51b02175444a8a2f012213fc4e58c1d167d024e516804f09e63b7431f8983145a024451482b1067e024c51342b189e60cfcae8870d009e3b7431f80d5145e30741584093809e13ccae8870d1dba18cc06a8a2f0122024c35e8bb28127035451786bd09e657440278edd0c66024c4ef433f809e13cc76e863f0c6603542ea88950122360419f8b4f20ca2cfe4da8a1b130628a44ce9469144d0cfe06a8d810fce013c27987691dba18fc2ea8895140228bc048833f06fa3a94a3580690b123a143d84b239e421e9a29fc58d180a29ca101c1a10405066636081990a7d2c3e0278d4f1a664cd46618051093a36249b693812016230e6e981f315be198c06b96148e6b209461544679dc63c4a213c04f09da413a119c633084e013c23388c30465109e02787f5229102a60278bc109f203540168423203a144c21380a90e22130c8aa87348a2713b428948318bba46f2333c66710622322333c3cb0fba03543b64569805a0a34a378667057a15a407a83d524e221940d38e8b2949199ea37872d24aa2c0c91087bb0cce19842328cf0960705640d345698e5a0a3401682bd01ea3cf4b978397236615a257cc3d51d1d2bde52a8a4095ab204c3e787cd009e2002563c433098d2a5e7338a1294cb03ac7454a5180be12740279668943f160c2be8a0b945e28260168a00940f283c1368583145d09b6507802d04d928162be8a0e880f0f3c20349fd93c60bec4dc41df80ae077a35bc5ed0d2e18542128b48814b1e542b180f5044a006c35b846b0bc2045c23784bd0b2602949ff838724dd029607a801b014a2a7a4f5c3a5050e2dba259cecf01ea29f45b384cf0e5a194c25986150c3e27664ce89c58d4e00f4396861b135f05b49158a62932f108ca2389518e5a36aa4a4c62502e62ec249bc1730c4a0c2c20bc5ff158e2d6a10dc72d0981077e19b841680ab002c19880551ef9077603a827e816b002c1928937003607740d096ab016907760ee821b03bd24de20f848b088d24861928de6920348a46f548f796762b42478d7571d4d235681188a51222333a463c8f10f1122ce33e825f220d22565178d4f266e30747504887971e34e2438c04f2de121561db9066884f013c551859302a6380a10fc73f043d00ee3f8869f007501862f68061084d21061ea957b27a2048408e92a89063013c95080d5079623da409c02500421682204c40926411fa66ff88188f8315ec2908e9a8f531fa4776479989d21fc45ce42c5a9ce1d1214bc29705891db60278e428ecf13c419a86b88e9f013c19a8b6b083e10cc79a474588360f923a1c66b13b9082602784ed04124f22289c423156e40543198443098e127c28947358e5a2eba2b6c6370ada2d9c4d7472b8b261312388c01910811c062f68c468d73016435c8f5b0b251b9e97796028567264c159898e8d4f131c2618d6b157a164a323c05906622994b8046238ad61a9c20f96a08c1b1cc45fb46079452188c4c143c3884a0f0a2efccf5167e269c296802d132d176602784e90c59175e4b38a010dce26d2289c0a90019143631883191a19142e396920d0b2511d60c586371fad10b604a861a885318bc7eb440f90462c8a201d6e9134d04b60968b5687eb13bc263434380d20d0a1f4c49f1cc10f4e0c58dc723710f0e351861c82df05bc6b643b989b6259a16ac4db12c90a469bc86f880a303441489699154a3e3c16a83d300a200b43a442d581a20a441f48aa52d323e3c1e1802d07720f4c08f849d2012580c9568a2f05aa26d2028c0d10522305c2ac9699005a2a947c783c307720de41f483d3023e0e74293849d00a228bc8048d812c0600f495687990ede1e2c49c8b310f561eb43e29665179e2662148c3b9154a1274091812125120a4467d43b9954a0344011849d25aa048c1b7888502d20ee4028873287731274552802325aa048c9448cfb08a6005c068836f110a05a40b08733005a1274068943d098a048409183b9056e0b843a443b9893a0344a1e84bd098a13bc9374343997a28ca148c0d11f1e1134a5284290035096624e8aa32879080e0fd970c838f096410140bd942a541c2be802d140d0226751898915f226ea027c1c7145a013c507808913be1d0c0e38051266e3cdc517926912962d741488b2d068602f42788743038e014499b8f37145e1ca44cb878b23d62afa1a1c0bd09e2071c02780510e52471c02c833b81f2130c20f85748523)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x203c1f8831104be383c499880f1e76189c4978913054e3714080825b20c23d8a080c6270622383c4978913054e097c499880f04aa04041fc42a78d0631c212ac2390622383c49789130c4e371440288251162206434284871a7108deb48889c837716bc2d590de833b25344a98b87101e2dc42db83f2818306740608a2a833b06bc9bc8a1b02e60c0c20b40c1833a0c0c50d852707d601840488a0f145a349c29685410a8627c4500802d145e33e458781bb10f62e5c43f8891114624fc3c48ef9199a207c661884d13964434a7f8f6f018106ee50d819d012228b41f58061141e14b45008d2713e212740b983030a4e405c157419d943606bc514860704aa08dc1538a2b035e0c0c0b9845914c624a45cb8933101e2e546d9892f101606ec1f5819c854f28a40d7860702e60c0c1f58061141e16b42dc83a7145e0ea43718f3f114a228443f8b31054e1c8489343a98b7205cc18181af07d63cfc81188a4874f0fac0308a0f009e28a412f81af0c0e05cc1818527005a28042968a2d0fa21e6c33488d4846f28a412f8a1b035e181c0b983030a4e0fac11b83a711022e5c489880b12521bcc69c8a691f1a19a433e845d0d0228ac516879b0dca1f445178f3f075e038c54943a7846e09545148a1b035e181c4438173060606bc1f5867d08ba1a0451683a71222218c0dd819d845606721d3c25f02e60c0c0d7852707d61bcc69c845d0d020e9c5158a63125e202c0dd8f8d033b3cfc15780e1033a2cac40e43a78cd20fac3cd86e50fa208e45178f3f055e0ebc6c542379452097c50d81af0c0e05cc181852707d6229445388a110c621fc5c38913166206ec53486f31a7208dc51586690cfa11743408061145a283c3cd87d1145e0a9c39082af0e4603946e58a9284ab286c0b9825507fa229212aca2904aa286c0d786070dbe097c1818527074e220448986f31a7219a433e8a2d0f361b943e883ab145d0e9e26f8a1a84ab0afc14f8a29035e28ac31393cd12522e5412a8cc91435095614f8a291456189c15f81af279a24cc407892f12260954a1983ab074e0ea425d84590df512ee321825f0d8e1bca12ac285053e28a431382bf035e4f344948b971dea24cc407892f12262d74181852704be289c6e48a2d09761bcc69c8255117219a422e8a2f005a453c50086e5141e14bc2bc44bb853e28a431382bf035e4f344948b5d144e37245168933101e24bc48983030a4e097c1f584bb141e1bf464b88b9145e1f545ee86568dfb19a4371914f013228ba37dca2b050a0a7c5148627057e06bc9e68929172e3bd4499880f06060faca198f3f14d60e9c1d48d8a8dbf097c18183eb00c2283c25d88a510fe137e0b98cd080c3018404944bb8b720fe222dc0a91436277c51480d5141e00b4500804f13e214a40318a07145a13443e88db913fe260c30393c9136a51d412f899d05de0a140b984df114a23844888c510dbe361c340845b09760e9c48e46df8f3a01a432186c71b9e217c7c644df933a260c50d817313be0ff643f8cd08153277c05489f100c628b41fe8e8712cd0ff606a8a0f09be04d40168063145a1f440778a010a5228a40278a070eda16f482a839d11ce26744078c83275a260a054c9df0152259c1fe87d115190ff606a8a0f005a2804516852d07f902a674380d5141e00b45008a2d0a5a1dcc3c58945101e013c71c8a290c6649fc054865687fb03545078a2d09b20354507813507fa1b4650385bc87fb28a40168a010ee6018c4f888df11f60ff4513806925990ff62f687911ac10f3e50d806313e2013c72c8d051f0e0cd44c18cdf13390c262be8bfa841f1aa401683cd0fbe0c2443083fd0da235f420e82ed0cd2035451586df079e2ad410746df945a107417682250cd21ac407a8375070a272c4ce87f312521b7c30f8d908dbf083c62084cf16f90ff63ef8e070df63a9a184c7df04e21bf4753420f93e2134c1078b5d140228b43b983090f1d0f3e3ef80d50dbe28aa1e6c3ff079a0f3c01384911c0e1f7c2f383cd079e009c1fe88611e051b7e67393788b8300446bd867f090a14ac36f85bb0b8208bc2c0813504c220b443b47e781ea49ba265c4c5007a132a31dc62f0846139c24c862d088e0624006463596ce015c353462d8c5e108c27384991d5a336448a45b5945a283c6d2893f170e3f322d1ca0f09b2259a2a5c0b50cba009a279c5310a01120e49888e3124e2cc4697443f892e2c2219dca0f186227c212cc84506761302109c1891fad058e028849d009e40249c08cc31b12230c9b640e980c2277a01dc4e911d203540278925151a4f1401d40c383f62b2c19e406189aa13a406a8a2f053e1e0c0308a1b02c603a46c089b501862afc514803d0cfa41ec5ef8da682c7018450d84d509d20354517876f24ea10fc1098a2882a70eb477840c3809e1fc431d876480c3035451784d509d21dbc02785d900c206bc71c88e91c2636040a988b9018628a469489b482a718d40a985ed0b45030e5d48da912d22c1cb7e406181860afc26a85d901aa28bc274876f053e1e0c514898304be058c4e584f304b2149c03090911172289c4a0866d12263634378861f0b6a120c21193c5088d13ce06a8a2f09aa1764514898302c6272c061829f0f0613cc661806082c7058c5c544f393060c0c514876f1172289c3368dc91b1a24fc30f887f0a95) (ReplayFast.packedGroup 6 0x122e01d8b5b10820f5438680d5052a122c289931506de3e3c2e68d7115a9144e01d8065009e0a542c98b5b07aa1c3406a886505ca0ca412c87610cde1f244428e3a891700ec42083d5009e122c47f92a901d6295c000448b807621041ea8295068649c41948079089750dc09093dc8687058410f40ed8b2613c460c403b807628b4076834286bb019402782950be50d0e03284ed06fe29aa076c03b145a01949ca851300ca3c3c0764229a0e6286a076c0ed007628b41bb837d145e08044ef8a1b0452260a100cf7f040108a65168091145201a43a68a26840317c43724165adb633ca076c03b145a0ddc04880931402019414a804f02ca05840d0873316f603b40778aa90b6d03be5168091145e1de403494b913be464c50d40ed8076019451693950a2500ee01d8a01145e3a74507852d145e1de459f406191961c1201dc06100ca352401d4061943603b40328d4900c2267407780650f3228a20cacf0f00c903be0328f0f0cfa28bc37080ed0bea01946a48a010ef2013c3a5898300c2181c5ef8d7f128e26741a193830b263d5cb6d40ed80ca35244ef4065969e27c4032805f14022c1c5918a2e80cb017c3c1809306ee0df4500806501da3234077892b1d36283c4f8852913be2b0c4ce40ef86fa1e0c049805f04022802076c04f00be03b41e8822881db06540328c8d0f06024ca3c86bb009e017c077837706fa024450081a701da0e741ea8a2f1d361c7c4a68953116e203c1ae8c4b0d1503b614a804f01da0baa077c4a3201503b602f804f00ca323414a91410dfa529432c80350e65019602f878301260654500848b0be201943e8875f145e3d3c22580672d560e74a3c8b1a80cb122c2f8872d032a1e0c049837d00be013c4ff848100ca03b42b7838101dd15be0338783012651e402f8a01073a0f545a940ef89021e0c049805f0ae211a4027819509161cb42f8837d01de27fc03280ed181a00343b1844a81db120414a960301da29ec2b8836506d62bac17586630452069a245c19500be1e0c049837d14020a5402787330946122c8de83290ebe12042b78201873a0f545178779040115be14a82eb21d203e453d448b80be128c01a444b832a017c14a86fd190e07e40d34431941e363c4f840ef8f06024c1be819500be0a540278e4f01de292c5e385ed0d2e1d7c8748327806a0b9a0cacb4f0f06024c2b7805f16b62ce414a804f089606545e38e4f006906565a7804f0896019c3c180930ade017c5ad8b39090249d43ae84cf06ee0df40488195064e28045a9839d24962aa42188ab088972d3c02796f10f06024c2b78b5b00be2804517877906fa0c9c14a82e5073a0806a4f8201129910c61bf8aa722da485c245844b086244c25adc7d109022c1a5a9cb1b145d2d3e26a8a2c967327c45178a011647018c516809100d2024c3bc8a0f0afe14a461f8b229643018c0498a0f0a5241544b38a2d012228a40278a1b1e622c3eb788982960f024402787d1006117ce2f98bea95b714a44f84ab38b9633f2548c35f16e129ae6b585ac94bf0c1c84d49978e46470415487a31ebd1afe35f9724928b2a9c1fc8457026620624a0c37d1f861a742e94543860e1ce461d8b711bd6150c2a08927170e19ec5988fa11006372c1d68a72924b1a3c2f69446923b17c4928454d891216ec6f4854c922b489c8914207874a46444248803040e3f1a0ddcb87039106761d28739033a06ec80f49118e5a459c2128cd6906317bc39396912d560c6c41848f98f922bac55943a78d921f4c1d387c9154e0e043938aeb1ce123a66028e2a9047208c60348e789de16b233cc5410cf21be246ac67b1bd5230e1448256917b529408e88b181d6000209cced1027117fe66691028027052c61385ff02ea004a395d1b9084a186c0c282bb0e551ae6275831b0d71084e31b8212914f4ab4ac28348839f24cc4078927151224a4449839f039d22860fc85ed17690d5e9d384e7014a2a720e7c2891ab23a4c1ab8197039d227614a821f94ca0dba0d8c21f050a06c2448d6d31745221e24c862f0e2522060fc81f31a46009c2258c3290c711ac65a485f8e8e3ea241cc49316910f061e08cd28c8f1a1c40140e381c615222a5cb090ac20d84590814507fe16ac0d0807905c10d860a684eb1a222c220efd069104a0d820a0c04d00ab13bc02a8646816b13bc0ef814103ba002c05a945483bb13bc31e854a828305040ee481d8c6e062c11b8a531811201641c95128f1f381c40047218c6e17b470246fd86de0e047454229852a092c06b8a6505d506de3ea8747086e00c207ec5a50bf103861438307129a252c4a9887f170e224c4078c4f0552298c1ab94ff07e643cc1f881b701c208a407e8b848df7378454940af866e012c05746e585363b0a36fd05b12b11b1e4fc89f71876275a32bc285038d16e649f893911162cc43d58caa830715ec74d936d030516de332866108362a422d7c5ef1a5916b62c984bd0982107ca9f45ab8b26561a2bcc483077507de2ac81f686672e1c2418332877b20b41de45258efa23e226fc76f127e1e2a25dc4ef132d11663a38f0517f9105e3c08ed687fb0da49bd43d7a72a4e4a1d3c3d907ae009c3678691074e2b6c23d83a986c6198a1d3c6910e4e0a9e1b1866084b7212406e4255ab8a149204bcdd32702235c04b801a82030c44707825f1266)) (q (ReplayFast.packedGroup 6 0xfac062894d12a621fc40780ed133a0bbc0d840ed81da135401f8ccd009e1d9c84287c281db0fac01d89b5075603144a5803f1a9e24ea062c063007651d401f8d4f2dfa27c45578a1b0bb2281a061c37d145901fe346895c80cb0244516403f80ca024c031803f13e1019601f8b4f06ee0df401f805f0076019403f852709021f445178a010ef226d43a080c313320a1410640c3940226d43a08a2f014e14a44e88994814f275c29489da80ff01941bb837d012200fc01d89b500a201fc032803f00be280401d89b5145e36044e881ec80ff0df44ce4065807e017c027857b1d362a143e88fd50f9501464f8899d141e116c6cd403f807600fc02886bb00ca12745008593294a02ec053807f275e09145178d8116f61de441a877e80ff029c01f80650b26529424e80bb117a2804028803b145a030c03f88c91b0228bc503877310d5030e032859323721274076872d0076013c061846f09da131c15d86e5170206a2061c03f00ca164c0538a2d140e12745008773294a02ec01d8507119e2f2c06184cf09e23282061c03f00ca164ca52849d237603ac000802322de1cb407680210076013c26382bb0dca2e040d540a7807e01942c994a5093a03ac000811101da22f402784e9014e178c2f287f500fe46e4235845f237501fea5280eb0185019602886bb009e402403f80c715be000c54c8065018a029c756837326c60962062c527145e00eca3a8e9b018a15ac6ae8a2c818b2a9c2ba4065809e402403f802b00ca07f203fc04f00a200fc03f40ad88fe11e42f1407f954a331c0fe4051954a014203ec4711699014601f8e8f00fe07cc02884ed0b59014601f80ad009e3a3c2c9807f00a228040f9852701f235ac756801b145a11b43b9807d018a580c2618067035a133c3e78a2f07b61e2a062c07f03f201f4013804f007e3a3c02881f31ad602b475685932cee1cdc25b87091e5603142cf8124818b013c20884190ed101f6027803f1d1e01fc0288a0103e635ac5168773015a03e400d85270b2600ec4da802300fa00f4b3b92ad133a259c14280c480fb164c03e9602815b01fc01f8e8f0b2607cc063802b003602b423684ed098502b6027803f1d1e2fac015806480a307e40f9805104a64db4a6f407f807e3a3cbb1803f1d1e01fc552802b06dd01fe056807f08e2118c331407f815a03e49d1807e815b00fc74785931e9901fe01f8e8f0b26013c0fe801b26c60dfc03282590ae90196276821a807f0d94027803f00ca02b480485f103f601fc19e891d298a37441e08ae31596024436e407f807e02b407681fb0be2280401d89b50cd22aa4516807f078a0dd420093a307fe28bc550846b0d7650342f38d97141d01fe0568aa90cd207ec2f88065007e0e745e9819503ee2b8c369807f17aa1e44ac441f7945a281c01d8a2f1b02550a0cac0ad007e07ec2f8803b01aa0f9c6e181950d9a106a076c1fb10c20f72056c1f700ca00fc500839d00762a9405680ed145a0b4c3b980d5065103b60278593140200ec4da80a7096209145538797145e11840768779293e131446c871d129a00f4159887f241d02b655281f700ca00fc500839d007602b406a8245145a1dcc194c3290a4e14b4076871c86532804516877301aa26d41ae803d255a0ca438e89931aa6177c4ab435d940228b43b98593136a580c0339475133a34c44ef4329acca277a122c7d1096102b6056804f0b2607f40fb803b07ce0b4c1228027023e4c6c58f8a7b075109161228aa90cc50b4e0fb803b00ca00fc1ce8a2d04b20b4c5008a2f0ef23604503871d0b722cb2169c0ed0e22144a12cc163145902b6027859303fa07dc032803f073a00ec35d819507b2047c98d841b145e4ab40488a2d04b213a4056425994021de46c0871d0a5a368a0fbc065007e0e7401d89b5009e4ebc1e2933708020fec72c81f680fb164c03e84f11b7603b20fbc99d1bc6259a032c371007e28041be8a2d0ee6013c1ce803b00ca1cb42c991b906f60b4c35d824d032a008c1ec8a2f1b021e144a58b5d03ee46ec230845f09da56f421e41f7ad9e28b2032c04f051e00ec80495cf2cee580c08f8065032a0d8c33193612371065654c90e680cb46e42318461098900fe027849d2012019401f91b9089a411a032c3c111e6155c9d1403f809e127480481f7145a00b41ce803b07ce00fc60b806502c703a44ce406580a2168201fc02d145e013c24e900903ee28b43b7803b136a1cfc293854f2c4900ee027829500ca00ec016849d145e00fc661900b0ab2153c2ab936d02c62b7c51693a30ffa277c5078f8f0ede3c041ce91b912ce3c944ce403f807e4f1403284ed032a18cc80e4195832a00ec01f806506520d7414a804f093a48d439941958076020c516802d007e019418e832909da1b5c00a835d24de219c6a78295009e1274399821b0a4e196c49c8b31145e0e746bf94cc807f00ec0418065009e00b455b84ed0ed61b5c31c80190d5e00fc9d18cdc807706540328259272a122c12c803b07aa1c3406a82950e2203e4289922110ca3a2c78b836e8917096401d870d01aa01949ca87110916144e07c839a891700ec1ea829524420d0c432425980760f54386829516b6122c12c8af9294a07ec54c80eb289e2194061cbd301850966032803b009e0a542458b5b07aa1c3406a859301da2f1c9c184ed04b1) (ReplayFast.packedGroup 6 0xb450087d1223e28b4034c7f3118101464388036808f00ec04189b5008e1d040148345015220aa023c03b0052020c03288a5008e01a4517803b018a00b4500893f26fa28b43e8804f006e34140284069810626d4062806905de00ec4e58037035e00a41a280a9143e32fc5f18953101e0bbc115846700da216a034c037010626d4014804f012201a2054c03b13961e043bd8a0a81235bc47dc40698052020c4da803b13960e7c01b8345018a013c0348a2f005a5bc45c44069810600a401b80c5009e5bc4159403780d200dc014803b1396020c514899d13be59d44c18f1f01522e6a028c02d1402020c4da8037005203140328a0700a227c2041c0370122020c05c845b1afd02e60418037012200a4032803b1396013c22d96f11f110246041809100be280406289f10a52287c6cc409180522672041cf0f006e00a401d89cb01063c0451489df00d21f44516899d130602a418190348107277c4c1800d006e1a7c4b38a29018a00ec0148ecb1f5e2292034c03b139628bc03280292bc900de04880371afe01945178029145a281c4ce803b1396277c3f992ce806f4edc0488b4e805300dc0148209017100a602780372de20cd45e093c90052031402f8a0113e2018c51687d1145e15fc0774037806e18cc0418069063a595c55b805f02c602445e14083806e18cc02790851b6a062c02f8fdb02c501a64da8037018a00ec4e589df12ce260c0348efb145101a60488a2d00c61f0c4f840378052353c01d89cb13be259c03489b52cea0be401d8037139501a60148a2712ce277c06280650076272c0278069210a017c4f88a07140214a46518e1d11b901a618e8a1b13be00a46a780c500ca013c4c18069145a018c66688c713e2097c66e93b7145101a64c18029144e277c062809100d228a448b9150805303a44f880e900be28040418029030e013c0d58db500be061c5008091018a15f406285290076272c4ef89831452259cb3a85d51945079682889dc8357031401d89cb136a1f44517857f12f9061e51681ab00c6504a014c28d063a00ec074805f1402020c0628065009e058c0489479036200a4afc87d1145e35fc74d8613129a22dc0f28067168a21940d188330e8a0f9408d81870e664c6c01e84ab15b628020c3c72d1a02061c15285b70d3a19520f2c94d179651e48974029809e017c9988029270506c601d86331135058e0328a2d0dd60194031803b1396275c674894311c603144af813528f21b42074c0830076013c84284ed001a1a7c074831d173a2ee40f281630c721cb414b815902c20694acc805b15420b14432807908361f442b440e98106013c84281b10106013c842851500ca00ec4e582930fa228bca35877b01d2527a0d8c0c500ca00ec4e58a2d0eea281c0d8802d140214b476a803b1cf906c60328a070076272c3ba81b083cb07940279085270507962768633245906c6517803b28d614540d840e9997603a20d8c0e91976398a041c04f066a020c0d88e590fa202e602c84f1066a013c5b58065017200ec8d88433057a4d5c26341b181062d3c048845a825b04cc0964083809e597402796f1145e019401d804f1afe06c45288e9b010608241c79383266229ec39690e91a8a53dc910408380ca00ec4e58a2d01061bac03192d713ad06c619a804f03625ae4032804f0ffa4f220d8c03b136a272c51780650412017c74d897c835728b403180650076272c8368650822300ec08889ca82c70a34447411192fa26d2062c065141d020e027834709e2019401d80b900b23cb49ab8ac680cb044401d89cb01aa28bc02784e900ca1fc43b2876905da020c3cc833528d63604074888b129a031474f40e98076272cb4189b480cb013c03290850105019627480930f0600ec041806513be260c17b830f136a259c796805926ae08843a784c6818b15ec07d8bde80cb024c06a8a2f00ca277c01d89cb14520e943ba89831166286a041c1630125019627480930572058a01dc065007606ac5168063009e2b344f8403f929a206c69e403b807e353c0748065010628bc50394b9018a253401d89b5050a51d441541ab86ee01920cac339084d03a6062804f012603a403187f5032a27c419c906e832b013c04980c501d204445ac861f007651d401f8d4f136a260c0ca8ccd1cba286a0cac093018a03a408887f51519044626a809280cb01944ef40c580ca277c1b8899c810700fc3ee83c50ed9019601f80c500c628b4048806906fa024c041805f140201942fa8a27140e2c844ce40c5810627c2028c52900a1030e76c81e48107019401f8d4f144e020c0348a290222281c5078195141603144c191511e62243c4ce8061018503160ca8a2f005a0444507803b009e13b47a994150fa203120cac111141e019401f8a27010628a401d9475136a013c1d58cf51bf22c3c4b3411180ca00fc5138083145219ac1f5803b28ea353c4da80d5012628bcaa085108107013c124803f144e01940488a2d0ce600eca3a89b5140e283c0418a2f0756550a041c091145a01942fa803f1a9e00ec0168a010fb2175c29683ce80cb0fac01d8083145e00b406a80651436283c0548c21012213c4062c5d7145901960418a2f07d627c450d806300ca02a2041c3eb007651d401f8d4f0f3a03145168093010608340628a2d06fa00ec076d66f1369031601d89b50756))) (q (q (ReplayFast.packedGroup 6 0x1ccc05681e300ce00ac500805f0e72031418d918b27ba1aec05c8a231316279c4b793771f9e136c49380a91792531c88f8567142d03160148739052a00b41ea809301460d0c938841305da1d1c04881690e6602b40f1815b00ce00ac1a4807525e60574062892727ba2f242bd8e071d9e1332062c0290056017c35d86cf298e28ac0ae892911f6192c4c28a1d295a267a056c3d50e8e492c192918b27ba1aec1768295005a02440f1802b00be02b451680b9999a37ac16a84db25e225a2056c029147e28cc9788a208153017c5318deb1252515c51a40a394ca1732049c02b07aa0a543a382eb012606841ef85cc813700a4515409380521d1c14a83d505ca0bb4175802b005a28040d3816101260dbc52b8567145605744948b5d145a37d4507408389261102015c29507aa1d1c04182eb00560584121836b0b9900ae014802d052a0f543a3809b06de295c04980eb00562b0405182250d6a11bcaa9808305ca0bb45168733098a02b45e98319015102b63a3829507aa020c17282eb23ba104c9e980ad1f2d028e014808301360a541ea87470172478c1b780bb05ca0bb41758a2d005a017c52b8093034e2b04012824b26ca4f7420988010af6171462a80a28173026c14a83d506de03ac3a3808305ca0bb4516805f01720c641928dbd0736084c014802d27b203145b8892916ba1e2c5018dc90e1d03160148a33147231e460f89f6817300a404d829507aa0dbc3a3808305ca0bb41758a2d005a02b452b8093151e4d9405c802b27ba104c2d085c50b92185c10d80a9815228aa051c0a9014502b61ea8295005a008c0128093034d026e14a83d506de03ac0418a2d0d62026c05640b9856a533a056c7470ace0a541ea82eb015a069c125881327b902b63a3829507aa0dbc175802d0bde0564049811d222a185a04dc02901d61ac43a3856701760a541ea82e500be0c641928dbd073638a4109802d14024ad43c5893f127222dc45584a91d7e140a041c3d5052a00b410f808307aa0a543a3802d0136091c9ee80ad1e82204a056c0290e8e0a5401683d50106026c1238069048602b46b3927105da4f742bd81eb00ce20042e285c901724fb4192870928ca28ac8c58b7d27b2042205cd6ab017102a602f8a4112522d743c580a9140502e601482ed00ce0d242d5946514564f6464f8a40815b020c98a40a98b1604042b240a3805200b45008a33147231e460a8dc8813717340ff80151d15020e1ea8295005a02440fa80828123513c04940838e8e078c041856708960a5401683d5068649c4048831b00f102460f180831c0e183c9ee81ef052a00b41ea834324e202a403a809b0146024401340a98e8e078c04185671c0e4f74a1b8078813f14cc4f8408380520a541ea802d068649c4516808327ba19bc04f9465052a00b41ea834324e20bb4033805f01522dc4494892711f62f2435d8067005a280488f864f142102a6014802d140202f450a84cd00c2230204fc029099e38a45228321013e407437f880081070a5401683d5068649c43a38121004e38ec03c8321013e028c041862f1d29024e458836e8123144c056408380521f243c787ce80d31d1c6724065805228fc767911e80c71f7c478856680bf1d6c016911b145901763bc850680a3002c31e8325005a126427a8e07039617a42f0844701e611b40ee8576809f12346ce403b89de407201bc2891f8231b2014c05d006e26d43338028806f00a402e87dd01aa00dc027803b070e1d649e48a2d099e018c5038050807700dc02e805f010618e431f80290fba0354054803b1396013c05c8093189a51e4034806501aa51e4034809081730afc0df804f09f23e92049c03b017228b2041c0290fba024c04140b980c6067a041c0690105024e3c6802881070354a3c8083012317440284083805224d406a80a90076272c6a98995133233dc268806597c2255a02fc02900ba035401680370076272c027853b0c66318449a9479136a017c51681b100d201944ab8c5f133d01a606a8a0680cb00a463089b50ba200a406a893518c226d402f8a2d180e149ca3c802d140202a44af8ebf1d31017ea3c803b1396018c503895f132a01a464d405d806e017c0328d7f00ba00ec4e58b4f0f06024c7c4405d80520194b14805c80cb00a4027863f16522d3a02fc0370052013c5a78c4d067e017c74d8111145d0146054803b13962f844af4037806e014406a8a0e80a300a40278acd09da0144191803b065e0ce4adb40518052013c3b487f5141d00de014804f0b5200dc1918acd09da248cae8884b145e35fc0328a0100a228a2032c02909da0c8c027803b1396109c4258d7f11a23e24146876b1dce03ec4098401110501465168a1f015200ec4e5852d143619f459a80611272252c4558ba50a060d3c96440478cfa286a01bca1f005202a401d89cb136a1d0401b925b145e0ec43d5894b16ba00a402781910f5228b492d85a9007618fca828a6126fa280201bc9b50b5200a401d89cb009e011c2768051019a4ebc5a082ed00ca0e741d8803680cb28044da803b13960a24446896680a326d43a0803b13960a240548a2d00a200b47558a0080a300ec4e58a2f12ce01ac17e8466808f06540144037974228ba014c03b1396013c03280c50052020c4da8037008e264c3e2874100a2257403584d91922275c7a987b5145e) (ReplayFast.packedGroup 6 0x3b8201fc771007d0f763b8854287b71de429f4199876e06621ecc77711510f4e39e8eb8879f1dcc68d43cd85a62da201cc4f500710f1e3c18be4878b174c09e43c1aa2a4bda1dcc7710cf10ea63b888d483fb017c0fe432b87961162162c32b0a95093612682c4874f1dcc596439b86421f920edc7eb03b50e46a8a870286eb0ae465040c98e7603221b6d5151cb50dae983936486cb1dd445d436389ce2b62196c6310c0101863b98060859f0cb4167435d8c5e0f4a0a8c74702a10d6e234893c86ab1de42c6426f8fc609ba1a8c73d1ae50d2621a809a8227253c0894347860e0ba21a1d54b02110cfe39c9240867b0f1c972429ba36220c2101c29b040506de8cd81b686731f845fe43358e7e49e2197c7e119cd0ca618b8eb485bf0c6416f432389de0d6a120c7d504810c7618c8a52861f139c53843038c6e535a180c4e7153d02c627580b085fb18f432e42f98bde1eda178c01927450bbe3a3836c85ab0cc440e42d385aa0322168c9fd02290ae61dc809a856b361409042b38faa217a156ccdb02410a9e3e986ec853331740774269ae9603a209fc13f03210966b5f809a84a75c7c0844249a85a04e2123d42b032909169df81388487250402f422ba65a017a10fc74727c5083e2908a0080a318f432e87df00a1083625d842309de127c71986b084172694084830713cd08263bd87aa83ff26d41808966805300a445341fd80521b1a0fbc02905a10226014808883eb00a414c40bd805202f20f7c0291a6d07b6014859a83d700a49f041e7805243fa0f1c0292b45077601493d8839f00a4abb41cb805251920dfc029291d06c60148348835700a43fc419f805226220cac0291429064601489e4830f00a43ff4163805213ea09cc0291465048601489ba822b00a451c411180521fea084c029147d0406014880081f700a452240f38052386a077c02913ed03a601489a281ab00a44b640cd80521d22064c0291441018e0148640809f00a4524404b85f6316201bcdcb180a2092016c03700c6012c01686eb00be28b40148a45186e27c2025c063006e013c025802d14020316014805f141e28ac5168a1b0a5a3b3c2be8c3b194a26744b3814113062d847e740bf965a26c205cca0f26fa28b2056cfbb017d028e18984e316e1024e8818da5138d01964948b5d1b4a283a027c02900c6013c51540638d920e9c3e98691242a01941c48063169101963e9921500ca1a441d386c9005a03e41c8821d042e0ff4607936e80cb1a443e983a70d920e349908fc300c723e42319328809f277c02780370d9238dc1b8899d1d9e017c39c89b505ea0a14764404f806e283c4ef802d140228b42be80371d9e1b243f0804b005a280429693f3009e237c30f93790b7609e4a02404f805a2804734892927e628b201bc04b0d92024c032804f006e018c01487df1d4e017ca338a2b136a277c4e582fb039e2cf40ae404f8fbe0d5201bc0650d921f7c04980370ace0f645718727161a028c056802913be26d45158e77009e27c2056ca2d00be3752051c6c9006e159c3938669054d00de03289df00521f7c032809328a2272c4da82891456017ca3380371c0e009c08a80a318862dfa051c02914562fe41dc403780521b243ef8093139626d41448a2d00be519c01b857b0f8e1c9ca6286690a1100de01486c90fbe024c51589b505f6272c516802d14020a2402f839d28ce16a449687251232105c01b80c91146226449c85390a6e028a054c63d1bd9028e1f9820b027100ce01493c1137600cc4f24065879a1f7c3648ea703ce4b9c107890280971b2401685ed0d1e02a432f804b0fbe019427b80a303ce3a9c23d8da122de10fc71040a380960f34032c04b0fbe1b2434780a9287212442f6865f005a125c228404b817202a41b1804b0c5e213a025c0b9019a03141d3805f01521b24347891d0bda197c44080ad1d9e1ce40168a0122de1184552889108f64fbc8dc804b27ba1ca4b018a4d16e2019c494892716ba2f24051878b00ca285a051c0b9019a03141d3802d01461baa066c6c90d1e24742f6865f005a0f143f084f706e2079ca6784ae818b02e41d3805f015a3b3c0168a01018a1d1c49286eb2a4224a459d88cb0a0212a475f40c58d921a3c05c891d018a164c55140c58d9202e405480c506c61f3a062c0b9074e00b4375805f015a3b3c2f686c90d1e197c500857b08f614048b788cf1902213a05cc5ed0d921a3c32f802d015218bc34785ed0c2e0bc442740ad805202e471485ed0d1e00b46898a3f015a3a5c4679447116e55b205cc029005a028c1a889f7148a344c40480ad805200b450080bd00be28fc74b850081531a3c47e40a38d1e12ea049c7df05590246703860e804300ac1ea82950e8e024401082eb11fe090c1ef836e804300a451580290056024401683d5113a091c9ee8813004217242e2857b048649c4176806701260c6c53c80a8812700a4048809300561d1c01683d5113a091c9ee881300421f8c2e485c50af6090c93882ed00ce0a5405193c3064a1c2426080a9a7b2161413440a380521d1c048802d07aa227412393dd102600843f1824303ea583a049c02d07aa22740fa80348043008401283d5052a00b40349365048e2272048c093012201a433781211c0e38ea048c02914560a5401683d50126028c1a1927108260bb43a3809102d2)) (q (ReplayFast.packedGroup 6 0xf96146874725020a5e2c9860d03af068414b411f8342492c17381d7023e08fc1f2464b817a1f1417d87ac8c8300cc268819f833e29540c8463f8e621ca40d08c128c773bfc75986ac8c73043c9034633954e0fc41f984570c5b04bc5ab44618826186c7fb849d091a1184a0e461b8826130426285c908c2125a307c7790afe54c228ac6150c36187c4d7448193ba14542fc4243869e140a112cb51044a0ddc0028ba4844b1164209879d0e72061c3cd82250af61eac3918243000a5afc7d984811f7e341a112c79b044a125c45f848c8c0f10cc24b41038c62040a301c43d1611076631e81d88c03106433244af8a664b2207bc0f10d61032e0658e73091502de504800b029a13d43f18de7016e350407b84af0b32124c7b945f38e4204222f1c7ef20c620e476d41f983f21b5433045df8bda16441b985d98ad217542ebc4192745175672691bb004e105c22684968b2310cc26191bb0b2117462bd84968b7316e432f45c58cbe2c342dcc419003516d620982310ae916b65988d7514e5088e3d38c950b750786005863d242e088c0f042618d8209821a4c14d0d5e0894359846b0691169e66284dd17ad167e2bd8f7685eb26d44ce82f50135165634188028b2315a420b858d8866112c24b4333924e2cc42bf852d0665162e20c8496816f02dc67585e481a70e2c06943498fde35a42f542f3853e042404d813705e619a41a485a316e2249c598858b145e1ddca5394b88b172dc44938b31039628dc508955b11721bdc78e8a2d08b206fa1a4c2f30212026c09b800d09ce239480e861f14c6249c5988349146e22e437b8475886a104c62a4349945219b451642f38212026c09b82f311ca017c15c8deb14590bce2d1813716e2249c59881cb145e070e8388a28821316bc084856d07d2070c5f68b1f16cd070e084856d07d2127c01d85af0e4e1cbc5598b1f0e6e2d9c3cd81c3069203a406a830505e60644090840123b90d2617687bf2d7e100417241c3821215b42d783e9163e2d9c31b84230c3a05b424f8ab3007a00ec53e85a3013631d44ce4109807616bc24f84750b16070c62a83e90b4628bc7fb83490e4e1cbc39b8109013628bc02f81cb16e2249c59894a719e5042602f81cb05da04242cd87bf124e0b94598839d2df90426176810901d203540ca8591060a0bcc29681910242127424682e508f6502a1a4c03b08ea070c1f48ff70b16127c62a8a2f0b46017c31b842317da38f434d84650f8252e4516894d12962e1c5ae87870b360654296849c838718dc24f83491c3e072c23a858b0b3e070c2ca858d145916560e584750b16167c2118ecf10c22dc410985948b1b072c23a858b0b3e10d42c6899c8b3f149c09c8115021228bc2c88dc10b1210d20e1c2ed0b5e127c1a48fd30e6e1cbc3938637203a11d401d87bf05ce070c4308fd68b37267461e8966869311d42c5803b0846139c43082130692165651781cb124e2cc40c18ad286930d244ce45918272045408480bd1b8111d631b849f084611d452c85cb10c213122c5ca09133a28b42c5809b0b1b00ec24f8a27057228a44b38b710cda24a42da8b5d1b2a31522c5c03b013615de4ce8281861a259a01dc637001600ea127caa70009069614a836f01a2122c01382f9034a0a041274575891612322b8ca95093218bc402456f89321c64389821d0c7a09ea1a0c7290fbe34d41a0930719dd005600c8015095d15a621e844900351596248844b0bcd157e24c8d0a8abb15ec246455b888e1e6a014cedf005256c22acc095098914463058b0886571d1c3f0872f0bde0cac1a081a70a21051e86e894d0eee20aa057c0d3028e02ba2abd399089e2a9a118c5ef1aa9030e11880c28a9f3bc43d5445f88be153a0bfc593273a05640bf81b1064d15560fb8c09033d154e14289cb00420482244c4890b751436286800d062e180c220447d892a11f22a8c4131fee39822a7c44f0035152e3cd844f1691150e24b8a47093914fe7aa8e152d0a123229dc0e9024207dc907452b89de2e32291c5cd0a43204c246451f93d6272a28ed30710f908a61148a288a3325ac09a8a128a2b278c3a189e08a2301dc17545098a02258a193c297064d141629989f31b9227d2278c52b09e10d4e47d88cb0e4619341a985048a031ce492b44fd89fa0c8c35884ba89fb18ec31686a5085113ee31b861c89f314cc68144f389a613cc73444f78c2a186c31b891e89e714cc53744f18a5e2d5a21cc06112510bde7db90f6833f10e409082f7033d13b639c948c89d3052422485e283b713ac20981da84cf2d54133423d862e08f2122c2451079029605293a683a7160c0e940318e8e00c201cc47b007113662e988ee89ab1df427944d19b6e0502261c0152e7512de27e85a6895f13f42bb44ab89fa15c2000c4fd0001128e27e84a288a313f4228445589fa115224ec5231401125e28e8a00891b147c500448b95be280223cd41f140111c62ab8a0088cf156c500445f8abe280222dc5191401032e0658a0081a3034450044598ab22802227c55d140111362ca8a008897164450044498aaa2802223c553140110f62a88a00886b153c5004433889e2802213c449140110662268a00882f2ab45004413893a2802208c78300be35da1ffc78300be33821fec78300be1e2a1fdc77915dd0f9e3b98b60847b0a3411e43df9b02) (q (ReplayFast.packedGroup 6 0x272a04cc563025e13ac04c87eb093217ac0a48b9322d10266058805d013203a40908285145e079c06d8b6f0825036e02e8a2f025e158c62482c7007a015c4e58363255a1dec10b85f10a764d24149887a8163017404c80e902420a1408a8a2f03ce36040a38138813328bc097805d05ea158c058809901b606341a2946b032e104c1878dfc832f312401e804f05d1063602e8d8105ea0b1c20985930ef2162418796da81b704bc05880811b02017417a85630b52266c4c989a110e629a449489271266224c598880f03ca104c2958aa7049e0fcc4e583451b62036c1ac40b189d6017417a8a7d08460c8c5b3872d0319026609784eb1b02017417a856301320b4c1a2946b08aa19644a6887f11162e1c531861f055a07d416482cb0016065c03380b11fda0fd4260821b00361cc4574859285a7017417a82d308260f04187c94d170e013c53142d3825e158c163c52b154d02664cf8f9f1326263c134809885272cc435d8390825f158c273812f0fd6053e24c8f4501e217aa097c05d05ea04bc0c8812103ce28bc074828501aa139c562888911162e5c4a68dfd08263fb454e412f89ce017417a812f029e29f421185ed0d2e06360f789d8829f28bc02e82c7124e053c598812f09ce36042b1818d0ef20a4c26085930b125b6a149c0f506fe49bc535414f95122cc4273856300ba104c54e8ff7091a15ec0a7830f000a398a097c4e700ba0bd42b1829305a629f421181090b26131c006926f203a005c30f84b32a4e249c553812e85a70b1c4938b310782269c5128971147a28dc4df86210efa0a1426d9172858f54849f282d30c423492149c563082612f454e8ff70cd9055e4938b311252232c0ab41e590e637f20c6d46b1bf9055e6fe834b0dee08e41fd412fa8d636045988a89061e063486e812e829f104c2b18aa708c22bac7d9902d0939030e0618b00825f267c4b489b7146e01ac6d48c5280bb3f0c2b5864100b904b650c83a5138d017602e89de80f3316c4f0405d858e017403c85a30e8e4ee47e1856b085a026c0ab841f009e1d54499880f025a1944396812f0d1504b604d8157058e017403c85a31f8615ac21693b9009e1d544948b95025a0df4114814f052614640f28c5b104d0a4e0ab809b06fa3f0c2b5842d00ba28249dc82c700f2013c2d18755025a08a40a789311266203c47189271792115c1fc822d0e7218e42be83090b7e13c439a414f8ba6168c3aa8927125223ec39c89c7142224641a6864c825b026c7e1856b085a01749dc82c700f21a3420f874708ae055c14f8933101e50cc09686510e5a04bc4bf937312a904be18c83e4825b24cc40783f104ba50cc1f985a3025a209c4b18a0d23d204bc0bb40798e8e0a347e1856b071e1f5457e82b308de11ac7a2903b0bce165c2cc930706d62a3c9a680790e6e131202ec37d01361ce40ab814f0b460e3414989e912ba270461787c516e24d6c4948927119624641a7805c85270e340a78fc30b46115c1be809b0e72055c5b88929124e24c419388cb1662238c284862305260f340c389d514321b841d083a30afa18b609a900e8c472cc439c85d30cd6275450c857d1e1624621c6c14f1f86107c2b5837d0136055c20984c50a8610644ef85a30e722dc4493838d1662282c1d2920307890e3649389331662203c1f9838d0c37529c1e2438da82225c2193c739124e24cc598880f0a1237f4a0883f2856f15ac20984550c9e13020a7c2c7051a3f0c2b5838f071a107c273836315ce053c2d584c70e5a536434e82b7064e05842db450992b63b044b843cd875a0e941fd412987e20fcc094862c873f37f451e42c79f8615ac216837d01361ce40ab861b14124ee431185a300fe0b1c40a886d166e199c1e68621026a249c4998bc9101e0fe41cf87ad173e44cc278407f8b4626ac4ed8b71116a01fa163c5a30e721a3434d83cd124e24cc5448bc9101e0fcc09a81e512b214244ad86210f260b1c3c091728d3728344088a8b14d11a36509937312d50e7e1cf868c879b29a42be83cc825b24cc407812c8ccf41e44e7412d87e204b41f946238c361f54149814e8c373f0c1be809b02ae199c149861b030e188c2d1841928d61a6c5b8461b8cce0df4a358fc30ad610b404d81571592186c5178dfd0b1225341e6888b170e29a40c6469b924e2cc45448dfd061f27a44b8830f137d186e7e1856b06fa104c20c85430c35199e1be946b0136055c2e9814f0b462dc44938b31151220445d289e926e625c222ac4130cce1302187c85713a9053e7e1856b071e0e3420f84e706c6124c2098f450f2a11cc22a847b0046053c187461b882615ac262861b08de4ed2346c68d12b51a2e4ef8a29141e260c76589668cf3232c3be83928ce737c437b466d893a3d54246466b8e720f146fe924f0f89199e20985430a7e12f2331c9c70c0a343a32ed01f1f021e9a32cc65913c224344f146598b1237f480f963f121a273a329c8b9290506360c689ce87831de42c483c08ca359dc262442d9f860df432986ab084a244421684c48c9f10642a141c1883212720abc09b0c9e07047e1801702ae0a7c25286508cab0684ac2465184aa06bc9c4831313bd193e7e1856b0c8301641fa460d93d20c444c643f5883e0fd20e0cfc30ac6183402c84eb038118367e18019002e026c32082ed04aa0d8c14bc729052d) (ReplayFast.packedGroup 6 0x13141c0828509de26d49378747005103b600087951a8d035621184ef0c6902862f68697123a1ef42c98d6b014102ee2f68d47133a02846b587bd0f662a8a050c5ed0d2e2a9c21284c5007a145202bc9df0e72000401c805d00ae1a8405d8423288e12ec214872d0ab2149c2b681ed1f1202844e38ca512b502f60b68610817704e400080570d42017401c96bf1a8e108ca23862f0e5a3b3c5b88929172e1e5c26540ab9d9e19ca02bc05d00721ce40008a2f030e3adc6a381092a45000604d89df00ba00e4b5f800100ae282405d802d009e298c49480bd0f0202aa05ec001139502ee2e98a0f017624a405589ca81772fd44ce40ab90d22672029cb71212624a2000c09b000202ac2c987310e52015c01c80bb00a6286a05dc3d700ba0f5457c94a515322a9c5548119083e46ec17582e5256606840d880631e19014e02e80ab0b26000401c80572d7e02ec1eb804f14123b3c5b88927141e2f242be805306e902ee0d4820080a713bc00590db0cd246ec9598e47154d000604d80ab0e521ce401c8ecf00ba5afc5b889271792015c50483d70b26014c88f80670e6226745148001143602ec4da400194120f54175816106de0e0452b800081770a145798a2680a73b3cb5f8b711266203c4938bc9125e244c4948b950e720d2c4ce8a090f3a276c5068a1314222d0c029862115e61afc4b1828522660ef43194053933a2824508805315e60a144d8832505dd02ae04d8a1b00ae0f5c027805d00723b3cb5f8b71017a283c50489271792140403380ab01760a543a383d505d605c480582e5034e06bc1928b711266203c49888e3124e2f2449789130e72277c4b38095026a44cc2e08b5707f102ee055805d00723b3cb5f8b71124e2f2405d84b106ea1e5c16340ab80ae02ac50480ad8efa289a055ca1b00ae0f5c02780391d9e0174b5f8b7112522e5405e899d0176283c50489271792140403387391262238c497891311960d2c05580d5052a1d1c1ea82eb02e2402c096837f034e239c0d7873913be259c04a8db30a0e44cc2e080ac81ab03b446640ab80ae282439c805d133a5afc5b88929124e2f242808067119a0a0c14289b50e8e0f540559280817b015c1eb8a28817700e41368056812b04cc297830880af28bc090805d0072015c20980951afe104c3bc8b7b0b261cc439496bf1d9e051c5b88f89124e2cc45e487ab1cc613341ce81a12269015e02e805701d2064409089cb074a1dec01c81951afe02f47c4901f1e4a25344a580d510fe224c0f180bb012a13bc02e845908aa127424684c1086616840d6803d022e09fc29d405780ba00e4b5f873902423b3c5b88929124e2cc4093877900ae37f437b81311d522702098c2390f4a1de44658739203e3bc2093c05d00725afc7678b711266203c49888e3124e2f24598892911262e5c39c8121094a1e0c22c8149080604f43918a0f0ef627044e484cd132e297c0338f5d1ade0aa40938135258e00f4098895a827b017401c96bf1d9e2dc449481210e72249c598889308b204f40a4d2030ef615ec6a987c5240612341d296ee824328bc02e8039069604845bd8d7f0136051e20987792d7e3b3c5b88929124e232c5988c050a9d04860908a2e825b1e5c25841218136048401c805d2d7e3b3c0ab8b70824300e422c82c7025a0174b5f87391d9e04845b88139025e051c14a8149073a52ea0a4c12d08b201745538381083e14ac2628ff724de148a0a3c05d00725afc7678b71124e2a2459881470e46355c3bb89b71b523dc45d3871f044a20b4484414780723b3c02e96bf16e224c44718927166224a439c87a7038a1af40a390c91355051e2528783006e22b4469854d08ae2a9a09cc05d133904b622c84b1025a061a097c039141d04b60658aa6824301741bf8aa7083e060a08fc12d13b504564ed8bcd1361032e20c849d014b032c0689380810b5afc6f8403980ba158c0428039054e06dc555914f086e359400d86b301ea2f9a01cc039014a076c27587eb0ac606f424c85eb0292050c5c984b7004a11fc2b740a5814a00e206dc589078902963f5856309ce053a04ac191145e147c07440579afe16242014039810a158c02e84e71dbe015c39687290b26025421184c7157a02941918635244a006c9ce849302b23d1cad980392c7902962738563012a108c26380570b2601743f340958136017402b8413012a28bc6bf8589009e184c4a68b870149025602b8d7f145e01742c984130ef2162404a96db129a2e1c02780a5ad7e298a04ac5890ef2013c45c80a480af158c04284e71dbe35fc02e8a7d153a036c04a89cb039e064451780e9050e1dec1d2811500ae4ab4005832506c6068444f817b2c5a1c9c08f411581d200f406a8ff7060a0aa443d8b311bfa15743d54095810a036c2738a9d1dbe35fc517811500ae4ab41b1812114f617c40f880950b6e05aa090c56309ce35fc53e805d01b628bc22a8659129a23b45c3812f009e298c1838480822b01740908589022904be4cd912d04d217e2090ca9d00ba3fdc2b1848d0af60456309894d170e0ae4b0c40db8ac6139c25e841f154d0296b5f95308133162430940858ac602648a787d5010a2e4c07884e71649021604c87d50ac6453c5558a0909ce29ac1ab80a5098e086c3948423083e3ecc5b2801b0d66114407885e50b322a6404240b18f02))))) (q (q (q (ReplayFast.packedGroup 6 0x183c68785571395021634b879b01f217b4330865f042e0f8a02bc9df1436000400981192d7e283c0278085145227c453189271662015a042c001002628bc08c96bf141e013c5318927166227c4514808514350466027807b0026061c517800101da27c46628927166204ba02bc4dd00f6004c0c38a2f0c42347c09296bf0c42331449789131af624c447184dd00ae1c7c8c383af075a046202bc621198a24bc4898d7b125224cc407893111c62e5c26e85871c4a015c4cb87a316ae0fda042ccc5125224c447186c109ba049c0998681010904ce5418cc4825f331449488cb0e724c8411581250a4e372c585857f0b4e140c12d83da825b331453682ac824f1e7c02b8e24824b4c8406dc44f1f85021633f86e318ae16fa03dc09b13be0004009807b141e036c514808513e2189c5368fa3136a260c05e96be810b0004009808500f7277c4938b3101b6004c5178739030e03b4092855700f504963bc8f6481db004c50740db8026000406d80ec822f275c26e89da81db013c04240db93be004c5178a29009e249c59888b901b631cc51340db8e72249c5988d0f125e244c49488fb14222834108812c810b03ec734407b945e198c26c8c730ba62a5c32e89ce80af2e546d987391b62372c7c54013813628bc09884d313be004c02b919b0176536432187390dc2586449389331662203c0768355221a26749c58aff045e5bb202bca2f00261fac03d86a10ab6466c098805709a61ce404280da80f701ec4ef41078ef224a449388fb119a2cc448587b080f7041c03d8013000227c439c80db129a2e1c65781b926f22b944b3410793be004ca6c96bf000201ec00994d913e20d2c26987792c3224a4465813d0b12054a03dc07b0026536439c800113e2041c2699618820f004c3f5844729b235944938b31078a15ec6338b9301d603c4107856508a503f6722938a81eb1aec44340ed8fd6111c90a40d18ef2249c598823281330344226848c80f7466c0094057a9b2004e04d801300f6026402b80ed2d7e17b434b82ed017a09547e1801708422d1c87496ab05c20934b9e40ed81365afc6bf8001017a095414d8fc30d5610840f7860d13be0c4475e812f12f502f631b85dd031603d47ed8b671621026602b837d04b1015e04d8a2f1afe000402b80bd13e2443c4938b31013102f602b80bb002603b434b8d7f088e02547e18131221e24a44938b9711262cc430980fd2ace041c4e08acf162618dc05e4107aafe443a07ec7a5133a18a44e54057802603b4000805706fa051c35d89f11e0e443a076c0ed017600046bf89f1221e249c598813281db01ec6bf8013000203f44eb8d5713c2278c8878927166224342b980ec81fb0d2c6bf81311452045c0098d7f00f604c42b9910f124e2cc40ea80ed888e2f7467996fd0af60e743ca837d06fe2a9c249842108e6109c01481a502d213da03dc01300f60bd401982d5033d01ee03d809a812b124c210812680f728bc000807b020e27c203dc0fd01760f84a358013012a0e4473186bb0af637f42f686970cc2197c22384190866085c7e1801b01da13dc07880eb2962056c24681250c221ca403d842b085e13a207ec0fd145d051e2f686970cc2569427b40fd93be02540098057069635fc00089f101fa045e3bc910f0b1224a449388cb16621eac6d88ef081fb4d7c083839e812b28bc6bf8001117227c4513945b020e34aa009ca2f0136004c6bf809513be013c00081671815025650d89df002635fc027800113e206e44938b31000227c40dc8929172a134c04a8a290d823e1441280fc8187017400c8fc28027026c4ef8a1b06fa04c40098a291afe051c494892f124e244c5988b9716762e5431084d322a6045c391814b2d7e16a4061899c824f106423940c389a618847b380c2822f2cc48a984d3167618846d888251f0a045a009ca2906fa04c450d85a90f0618840a38929124e24cc5ca8b3b1662203c09387790f42267412c84d32146004a0a3c6210371049e31086c109a60d4409388251f0a169209ec859221d04e63148d0e82674434b7e4131800227c2097c40b129900e63bb8929124e2e5447d8b31036a00e2096c7770071049e26981548243035c0134119904a2d5c2d286ee822f1694322410f889a009a076c5ed00ba105c23c848c818719145ab868120c21bca05dc77b139502562c7901f139501b62c7806d0b09017653d85b880af17b434b8591088e175420c8aa68073323c86e86bd021e030a014c4170ae9001e4448c688003026c4ef805d00ae2674b5f8001000e108c01480390d2e17b47f581ef02da298c4948b97189e272a01cc00100ba00e4b5f80571412267400380290212108c39c8ecf16e224a44998b97101e272c14382a9007a1a9c2779093048900a653f86a11ad60884214400780ba015c4ce80392d7e00041eb8d470846001c34b85ed03f202847f58bed09ee07bc3d98a990f7605b458180290176271476784ef0cae26d2014c295289e0baa003c0010846015c1eb805d133a5afc07680070e5a1ca4398939d03de05b44e284ef02fe35b44da4007825e000402b83d702120d2c02e899d14125afc01485271452289c4c1877d1c1e24c44718927179224bc40589291196097c313873909ae15f488f809506122efc2dd8ca51dd61214423800680530004211805d00ae2674b5f8fbf149e) (ReplayFast.packedGroup 6 0x282401b804b125208a42e98739119a015c05383531381015e2e98a0912521ce4466893111c624bc4898b95053e08a415f805700da14a41a9406d98b6284a02bc9cf138e1884145806c80a7014c1be85d30e72015c4f089b7139a4be403c405780221f4c9d5852700ae277c55d807994b62dc202bc01114121df439c800113ae26b417d8b7112520df48af89c280a7004c0088a090002014c4ee8a0d13de0374096405380020044504801300a6188402b80791d76284203cc0010022282400988db00a501b635f82db1051015e00080130022282402986211cd224a45ca946c80a7284c4f189f5029e26e2009c0110faa10240088afd0cd2536400080130566286c35d8037009624a44978927172a2cec489805300f218843778a0920ae0a7c8f6825d18b62614543816d02ee57ec29a8ad080a728242928a308097013c734403793e627d414c80ce802700441be89cb0e72282400989dd143a26cc17d828900a5004ea6c837d1396174c00989e3118626aa009c01329b20df42e98037194e0b44124819f006618848f482571cd205b4141892911ee497a01bc0111412004ca6c837d13962bf433485350a6200dc16888db049100de2e9873916e224a4497892712662e54b94891315122f244078621227626dc437908307e209ac12e891a80270044a6c8a09000227cc4fa89ad13de1df41be88c313950046000801300ae01b406f804b032203ec0778d7f145e1de407481950dc200444e58ec7161500462948cb90a521de42bf8355180a1eac55c88a311be16f42dd803707de1cd400883ed1289037e009800101f635fc0368001009603bc5178013032a14a40c8837d139632e4585404b945e277c009800101f601b4025864300ae1b8400089f101da036e2948cb90afe1de439c8355180a306c3d340c3810a0bec08b40a38ef22dc44938b31029604cc08a407b94da283a036c09b13be28bc02b804b01462dd409880ed09ba015c02580a30e7201b4b5f8b711252249c5cb8893166226744e5877b0272407a036c13101da137402b804b00da028c39c8691002600044e5877b01b60bb418883131306259c7e18019083201ec2bd84ed0f56187c4a682fd00162f2c2188d6305be019c72b933280f7106422780c300f6083c9c08729023621f206dc73916e2249c59880de81873f0c00b807b0e5a030a051c691154e113c20c80cb2376105a036c013000203ec0364085935a13744d8406d945e516c0098a0f0096015c04296bf0c861b840988b71124e2a24598806d136902164ef837d0176004c02b804b06fa000437089f128d6283c32189b5139603e417d828918b2249c2c38b31151203f2025c09b0026000407d804b010a036c0098001014627a44fd8a1901ba39a45b88caf0c3e5afc306810512e103762948aba814703742e9804b010a036c00980010146042c2948abb16e2277c39c85290afe049a085c0010026036c042804b01ba174c05189db021639a45b88caf0c3e5afc1888963020a25fa085c01301ba047c42c808481471ce44f689d7138615fc1d28b0b09da253430f8b8716e2028cb5f83110216257a06eca2f0696021409880dd01d9040e59d814681bb14a465c85290afe1de439c8c0513be0d540a48a7316e2201c424892901ba3542025c013000203ec04280130002040c02589e913f628644df814f8a522aec536404ba8d6012c0a9814f13b5054e77b8b50829f26c417d813c809727b44eb89ad138615fc0254103810a004c08189271662053c51b89e114222fc44db414f945e02143be8103124e2cc40098a0f0afe2aba0a5c9ed13ae2fc44d6410396e20df4b5f40858026000407d8085144d01b639c8583174a01b438f87231fc50216517814b057e04c40098001010a5afc4ef8b7112522cec4938bc916621ddc39c94a7141e30146e58431133a30b441d40858296036c1be873900ae004c30d894d170e39a45b8861f05da3e6c20b82ed010a1e5c08182551e924d1a081c6a10bba040c29f8542829728bc09880db0026277c5078777294e2abc4a68b871f461554a9040db8136036c517412f8cee40da06dc0db13bd049e65c814881b704bc00080db024e1de44f8873901da14a426e8fa31a2a052629487790f560d5480f83ed07b616f442488e111be22dc0a3c8cb095a0374281412f824e1de406d873900ae1b8400980011252249c49888cb1662238c602812f13ae276c4f080a709aa13742dd84830e6904be49381270026036c000812f13e62844099c52918f504be39c87790026249c5988c051252232c02b86e107b222b409884d5141e24c4471852909ba1222093c9df01b61ce4009800113e204bc0938caf141e13747d18cc52c320bb430f937900ae004c00089671f86002c227849505be0df420b83c5129a2f2c2208431072a19b403385430e0e36b2093c0010026036c4f88a0f00ae1b840978a271262238c4938929057e2cc439c87771b96301426e8bc91676049c218412f93e204bc07c8a0e825f249c59881d5155d049e766862d1075049617d8bcd023325345c380fb16e103e653689b481b7160c076408581b64eaa02bc057013501ee227858a80af01ec0098187145e015c0f48bb72d7e187c04286bb01f2276c4c9860f0aae270425a801c81f3004c0c3807b00ae021435d8bb70c3e07a4b5f8a63124e2cc439c8a2f141e)) (q (ReplayFast.packedGroup 6 0xb948ee83670cca118c5a44013802600e40568005007201b402782f5133a282439c80368073283c0698005141e013c5048ebb13e1004e002800118fe0ddc2e98345009e0bd48024005945e00041c3873900260014050803900a6253402e80bd0ba6272c7ac899c80bb1a5c2f680bd015e5412029c739017a548c00980050072014c05e80fd01420004181845f00ba22e42e985832529017600086970a9602f42f68b4907120e2c200841900ba4ccca49841b1c7618fc303403981aa004c17a8039142627d426e8b71124e2cc405e89b917c6273a01cc2f501aa00e407e80bb129a2e1c7078b7109ba25ea05dc0130e7200e47c480bb017a480c1b6403981760bd406a8013007202f408c80ee807302ec17a80d500a60284002801300020c0c22f80e9124e2cc401c80df037d03a639c80f281bf1e542ab40bb800a02f405080130e7254142f680ba81ab014c0508005082611647d3405380261ce40298f8901d1034e26e89f080a7014c3bc801301fe22e4507857f252a253445b80fb01bd02be00083030c6e002c11896ab015d02ee00083030c6e034a029ca29002602ec02980ed01aa04dc4c1899f1d9e3c42076c6051332091c37b81371bb9014e00280010142041419080bb1e92004c34b86b701da3b3c30f891f0cc21aec029410585ea041408580d58142001406a842309de22e44a881ef0c1d042e17a80130c0a02aa082c0bb000a004c00086970bda1adc767861f2a4e249c59886f70d76198448f80ec8177001405d8108814300041c380a1017a26744e5828713e213944b340ff800a17b400086370c22062406940df989627c2050c001070e028400280df0001028600280010d2e17b405d801101da247c05086011691028600286970bda02ec00880ed123e198435d80010d6e187c06e860f014103b62118fea8143001400880bb01ba004c39c899909fe02ac4e386bb0141037e179899c817717b434b8bec800b28a400083871436037c05d801301fa001407480fb0c42020415f87391cd2249c5988bc920d242ac2c18739207103a605e89ca800b004c05d80df0c4203f405e8081057e1ce40008ecf1cd2249c598800520d242ac27780e9056e2d22074ce69124e2f2441d8500800b004c07e862100023b3c73489271662089405d80bd000a2f2415f873907d6480c47440df943615dc07e80bd1396259c39c8a69124e2cc483490ab104a18844948b97133a3fa42d28a8081770004074806f017602f400982f51d9e037a05dc0e9000201bc05d89b3017a272400982f51d9e522c62c40bb800203a40378013017a0bd45348929124e2cc45cb8a0f0e7203fc05d89a9131e26b483490ab1f1605d458940bb802602f439c9505017a0bd41a281af017629a44938a8916621ce442a810d10522cac07689ca81ff02f400980051d9e38d207ec013141d03e64d88e1112c503b60cd833481d30044074801328f202f4507858305ea2dc44938929167603b44d686df131d03be2c1836c81db2f245988e531cfd03a60098ecf017a0014009801105ea0d145b88927166203a40768257291503b600882f516e2249c598965281d326e450989cf0762089206fc9b9152e31644e7403984fa271a009c0130071033e5998a40807301b406780ad00710376a4c8982819f00e426782b90ac600043f783490f3502f61bb8000815b00042f181dc814f30942cd407980863ed46444039800223940368a2f009e1ce40088a291cd226740278a1b12523fbc01c8a2680db419400040539e0e39a2009c8e5000100461c380018136014c04d801300225afc0008b7112522cec5048c4b0261000650780111412004c4ce87d500022f744e5828701625afc54840578b0203fc2de40018002026a003c2a31909000600980070022000407d96bf141227c45b889291676312c50740078136004400980012d7e001c153804f00ae55d462040578022004c4ce8007086e06dc4e582870ba60d7a003c00700a70004aba400780260044b5f8a09000e00b402983450162013c1af8c4080a71f545784007802600444ce96bf0e722824029919b068a174c4668929000e3104572937880a75afc39c804f006f310449392d9015a2462009c09b006e004c2678011000203ec09f81dd29b2395402982b304521aec02b84d313de25ec7a189f480af2bf40058fc308d60b7201bc0130022000401b80fb00a71f5420440378026004400080fb056a04fca6c8e5505f60df42e989cb0512134c39c89ef22c227d2017c02f0bb9004e0298037051a00443a3801316e239a4176861f1f3602f4601825480a70044504813101ba015a01bc011141204c400980371caa0df43ab861f1d76283a01bc9df00ae014c01b8abb01f1015e00880131caa283a029c0370022004c72a8a09000227cc4f689d7135a0bec5b88679125100de00980111caa014a009c013002201b401b802d00ad004e036837d0026004401b802d141200044f68299138639a449488cb0f020e4a036c0130022014e504800113e214a450740378026014c1be8001002200dc09889df00221f4c9d585270002098c3a38a09157632bc734861f071e2e4c25584690e261b3c71d851d12cd00de5048037141a27bc29480579576012a01bc229141200dc025892912662e5440780571462284431085a7007a01b40b68a8680db1034afd824480af) (q (ReplayFast.packedGroup 6 0x1260278a6312522d7453a8a28803b00740188a2f009224a45b880a100db126426780a905710126002899d13be16a400384a516ba1fcc6318ef91b7e42444e58a270cd21a1c29380490826152404c80a5019603640729381091a171400d8abf08961cbc7c7963b136901264ce89df0dc2001c252800516ba3be46df86871ea2207c41b8803172e318c39c858900da17dc157804909b62ef4048892680db1ce4531892716620f6a00ec031145e028400e8b7100da0ae2050ca2f006226740ae892916ba4de45ca8b9701de16a400384a50156001477c8a2913060ffc0b990cb014203542a440ab82ba24a45ae80070156277c4c180c1212103ce3fb93810e261c54248936881574de40ae8929124e2cc4497880b07d61b843f98983139605cc11a80f3015652b2079c7f7082610d404c8b83156a112c973802681df00c44ce80ed999a0574a56892926862612074d4d11dfe18ec756940b0d2a09dc1b440ad815a196a073c0051055037e00286830a6e1be206ec0050b1224a44938b5d16623d4482187890b2a0f6a06ac621000a298c4948b5d20863d444978913172a364c33e83ff0a6e20844018877115e121c2fd88970dea05cc13040bd93b626c41d58fa0817719840738715047609ea058c43916e102be002893111c6249c598892916ba36942968669044502460028bc91662162437b83d3012102b60dd893e815700143448a6312522d747a88687104221dc42e8803124e2a24598892f101602ac7258a72815705cc11a82651f89028607282ae8123301460d4007800e026a03cc0051ef501766568fa2800f001c4f8403992c21b6a003c039133a286c02784d3000d00e604d89f1007201e4b5f82f505da267409b830d0c7a09e407d805d07961d1c92581930b66259a02ec031145e01e401c899d2d7e04dc1868a0f010e1ce4002853d04f218f44b394a700ba233446f894b0445021e002853d054220348b1407993e200e407d800116e224a459d8d27095100e601c809a80db01747b4406380020a1c2a9405f800a31ba02ec279066e0782022c0050a8e01140e84039807227c2029c0051176039417440399436267401c893709ea12640548982807326740ee8967061a45ea003c00522e6001c99f4031800228b200ecf690cd25c2a009c005119900460028b71124e2f2459883d30df5001602f80018396004400088e50136001400894d90025001604d801d00022d8c002401d807200040089065013600c402e8001133a04dc00e8053130a25ec1bb877d0c92018a00ec05d003a267409b8011000228744f78a250efa0ddc153834500c7134c050405380ba00744ce81370002014c142806306ee143c05880a080c70a143be894880a701744ce81370022014c00089fb129e26b2029c625133a134c475401d803a004400090631dfd00763bc801100ba00744b9897b12aa138402188792336192200ec05d01ba00448cd801d143a27cc4cf89cd12d218942708173050e310456b8cc0803b00448cd8779003a255c4b2895b050e252200ec011233600744cd89ef1392138403c401d80ba03740ee8625173224a45ca8b3b025e44e44ca899118ca511429a8819124e2f242c4913327aa041a008c001070e026c02e806d000202f40088823141e021c031401181f62674002806d0122000435080bd0ba600441a282f500ba00746038b49071211b40558615031e187200ec01d141e00140368091017a174c0088345006232dc4fd401d941e001405e803100220bd402e801d00a6270a036c001000a2d8c0028031000a004417a805d00023b3c0368377005a0d142e980a08157187c62240a1a6f23112036ca2f141e00041bb806c80a715fc3bc8eaf16e10046008809b133a014c5078001017a01740508823010d028601c8053141e000405e803100ba021c1e58c0706562d2423685c309462b72048c0010fda017490a8af51691021e517801d1395018e7c4899080a700041bb8063010e026c0008039057e017404883cb0e8e450c5b18e37133a1b3c9bc8052812301740508091145d02862e98ecf141a25fc4cc96eb06163d82048c5d31d9e017400083eb0afa3e244e4899112ee273409b8b990c4a02ac49384ed0d862f2431c83ba810f026c000803916c600b40318377145e0174ad3806d9d9e017400083eb1f1226444e181370b121de4294910f027a120c6f88929124e30140818579109216b2031c0310071017601c800104f21fb431e8bad169100c600087ed006100e6009809a806f05141e4841c80631aa42a5401380020e1c002c005133a000400988e5006204dc7678b7112522cec4118c070a4e283c8ab89f0806300140098001180e239401b88231d9e0bd42938b7112522cecb364013800a00044ce87d70e7200e409b801300ba00c42e9806d04de272c143806303ba2334494808680c700144ce805d00021f5c009803100da272c143803904de00342e98063026e1ce42078b4908d623344948087099e1112036c05d000200143eb80130e8e0f2c3e494371c7633fa02ec039000200140098cff0e8e1f5c1e587c908fe26740fa8a09094e31fc42880538736283c4f889670a5232ca01cc001000a1f5c00983cb0e8e00dc0488241042a1c2c84e86ad2cb500de0008cff0e8e1f5c1e587c91c7e00043eb831f079633fc3a387c908fe214437481ad10c2) (ReplayFast.packedGroup 6 0x5afc1f58ecf03961b8450789f1294e272c0c38087028607040074213945e00c43218137041a17d418581cb0dc2283c4f894a7010e4d3c0a1862b1a7a070447a89050d8900562be852d0029081e49487f3018f031c4e3410b807e04dc18696bf05ea001c05fc9670c7a02d2007c7f31296237c7ef8153001d00fe0e5809b006200fc50480bf0215057e87b89f0817f057c01f899d005a04940188ecf16e224a45ae8a090426081c01582b1017d08c629689ec842f1ac46ec801a842b081c5b842139d9e2844058c57d0161081e49487f307ce271a01fcd7f007d07f62998750835b30d41fe403f807e026a0c1c4a1023d05ee4f884d30a6606d20a3cb71125232a44f8403f807e00c2060d10f1666047a01fc03f024a030427e810b8fb627c2070c0131251030604d8a2f133a060c07080c10062289c4ef89f11bc2134c887814912522e1c33d8b5d0cea2bb2060c0e10182060c01f81250bda1a3c0528591212e009c01889df13e2134c88781b5170e149c5768099073a529420b40e18182060c01f89f1221e24a459d8f991dfe0bc42b440c1945e026c0c1803f024a1b8424c862f035a07f4085810d020a03040bd910f01c224a480f8d0f172e224c0a341fd933a04944e587f3114624a44a58b71099e077409f83a5203e343c0dfc3f10af61aec12884e9280106b60df803081e71fdc31784990d1e03cc2af8145089a09dc0d641bf824a06f4120899c837b1fdc24c892912962dc40ee94d11dfe15ec2248569023e1ac435d88d6835b15a42f341978fe630e20c4c20707e1060e01f815f89fa0492091c7f70aca502c20e40f38d1e03ca01fcd7f007d034e0da81d303f903362968b8709bd00fe04d803f01a6033407e8a19037a269c58a81b513d10336507803f0199034e5178a0f006200fc4f884dd16e20fac0e940cd81a627c40188b7112522d7487740c79386074c060403f813628bc01f8125141e3b3c49289df006226741ee8a26807f049401f8f89139618bc211851b049e057ca6740a1924e2cc42bf852d16a2070410a403f933a3b3c5b8892916ba00fc0928631014203f450c87f307fa03644ea85270a5a19a42da841304622a94245849d08f616840d68123037e580a050cecf16e2249c5988b87125200fc09289df0062390405087ad032d02865ae87f301b2272c3348295041a108c109818302320e74108821707d100fe4ce8031145e0494063803f1d9e2dc44938b3112522e5c0668631084609e405082450a3606243048183023e1aec38b8495274502867678b710142283a122c49f084618c45d786190e661ac40b6828308ce0aac01e83e8807f18c4211884f1d9e2dc44948b870fe6271c4ea89a9007e2732063c27907d60494318831f048a091c1df8295049a031c7678423093e16bc5b8851b0312060c1248a190872093c39391f304a7122c2e6424f8c164e8a063c295077e18c423b82310b265aac95691dd2c061854063842506590936318884f084a4e8a124c92716620a5415f81190382283c10a80a10a4e15442914247939609163f989290391090e49482418fe6272a001c0032c05048604c80a50b1a0482092c01d013500160028124846b001442a4233800a090a111c005095d005600282228003000400a422f800a0cca115c005177d02de00080b680a300040284229800a0bda112c00509f1086e00284f28417000410540c58002031205fc005017d02e600080b880430004010402b800200aa10bc0010a2505960028164840f00141034215800a15e2070c00501c10666002819883fb00040fe421180022112100c005120107e600082ce83e3001414841ef800a33520f6c00504cd07ae00284b883d3000458b41e7800a0f4a0f2c00126ad078e0028dca83c30014b0d41db800a0d420eac0051b6107460028f60839f001458241c5800a22ea0e0c005180906fe0008708837b000453341bb80020a720dbc0050b3906d60028c3a8363000456541ab8002094a0d4c001284d069600081ea833f0014a5c419b800a48420cbc005155d065600083de83270014679419180020d0a0c7c0012a3906360029530830f0004693417f800a527a0bdc0012c9105de000944882eb00149644173800a47da0b5c0051de105a6002920482cf00145dd4161800a34220adc0052355056600285b082af00148c84155800a43320a9c005222d053e0029042829300146f54147800a18a20a1c0051d6104e60028918826700146bc4131800a3732097c0051ae904b60028afe824f00145e6411f800a1e9a08dc0010355046600287aa822300040884115800226f2086c00113cd042e00089a4820300040804107800225ba082c00113f1040e0008a3a81ff000450b40fd8002290a077c001073103b6000839681cb00143c340d9800a1e2206ac0011315030600089d2815f1a24323401d803a286a056c5d7082610d424b40aba55a086a050c57f015d00760008005003a02845048a2d141e14b41ff8a29005a02b2054c47101950286018801d145e00145078739294e3b3c5b88929124e2e1c5ae8b311af25b9c77c8c05000a2f2459883d31525012600283eb057e15e429381c127450076003801d133a00040028a2d009200040028a2d005a1f7c666878901da37ac49f84cf170e298c30f84990bb6381c7b585e904ea2ffc013814305710076018801d000a)))) (q (q (ReplayFast.packedGroup 6 0x36414a8593299e084429386690c2e540c262408f945e00c401c81cb141e001cb5f801d1d9e2dc44938b3102fe0e742c189df0c2606d414a82110a4e0fa201cca2f0062011476780072d7e2dc44948b5d003a283c01c83fc808b267400396bf1d9e2dc450796e501a5010e21e85ed0d3210642c885d4807f10f434c8094800f001c04d40398a4e14b42098fa68057150c262400b9b4a039429989ec801329ccb888802800f00c401f800f00120bb417a899d026e0c344b3814d000e28bc3f184a70796308c005921b04e6381c753803901dd001e01f800905ea267409b830d12ce309401f800905ea267409b830d12ce0bb405f8739001e001c0278a1b0cfa00ac02184eb029a003c649892101562d7406c4043877e0a5427582bf07d6104c21a8043025616348f980d706e61c9c3d785d88087104c21a8099069619f42758a2711724d0c487894b0dde0284329815b0b1e0eea015c0bf143619f4007804f1396456452e400b894e0082004c99d02a6007405f803f0e72002c517802b136a0a1400480e10261002601f801d02a6002c517802b0012003c08589f103fa259c19b80b68017002405f803f0b12002c0cb93f90319002e004858902a60d2c05f86c1001604c4494892711962cc40b58dfc801700242c4800f003a002c4f8810b007d002e88782251251002600e80bf007e282c00489b5050a011400581311306249c313816f03322cc409780ad1525002e01f80bf003a00244da8285008a282c0a9800f0086065c2c7808f015a2a4c342814902aa133c15c803d001642f2022c045014d02b600e8de1014f11d44f8408fa3f20edc4a6888b170e314c2648b708087282c05a88b88013282c0a98a090696007405f803f07d6003c15f8295077e05dc0048131130624bc493862712262cc40c68e170b1e0eec11686ef29e219a451385ed0b22175ca494009801e00fc00e815314160a541df8177017e065c2bd858f0086050c053892916ba053c004816913e237240568a268087115c9d14009835e282c14a83bf02ee16a439c83eb103e200c4298875115e04ec6128009090e259c15c8b2f125e249c49889131662210c0f6808f011a1bc402180670cd227c48ee8bec832f007439c800f0182042c4f841778d7622e474788a10bda105c5da812b03e615a20a9c99d010f02fc04382430261021e00e800f13961fcc4948b71221e133c0434143984a0ae2098ce0f130504ae04c858d004d042e27385f28057129c01540b59632177a055c5891296059439b40a1886a104c0cf8165023e163405586bb2eaa009a031c58f076a082201fc03f0061014e3a3925d004100fe50780a1141200fc02987bf00c50286517803f00a6283c3df85a316e224c44718927166224a45ae8411017e053c4da8967294e47e40988fd10255022639c822b223e3bac1844053933a00fc1408a0f00a6282401f80638a5a168c0d6405792522d741fe4053933a00fc1408a2f141e00fc2d1800f16e2249c59883eb032e0afc05a801d294e272c78e81d3033e1aec03189f0807f00c450783eb010200fc050810b133a282404487390a5a02fc4da8983050a383c3138053124e24c406f816f1512238c76780571da60c22092c4c30035042e5178a0f133a022405f89b513060a1470786270332014c493816f166204c454986830a822bea050c03f0142042c1e587470642008414a927102e2356c0d38a991d1d042e01f80a1133a04dc5048ecf0429028601f949b141e28bc0508ecf16e20fac08581d313e1042e0078ecf16e2249c598873901020fac117801d294e3c740c986bb00c50286af3803f8062283c0508a09007e0bd476780b081cf2d741d340bf801e28a2050c031141e00fc0078a2f07d6020417a80a114522dc44948b5d082224c447189271662053c4da91f902623fec48a8a928143007400784cf09ba021e2f989f0807f0cdc01f8a09133a1d1c1e5924b112a00c4767800f010e283c39c803b0bfa27c2043c04f1cd224a45ae87f3009327246a589c6807f267450780310142012401f8a2f057e3b3c1a5873907d600ec4f8853d010e529c0a1817f03820eec0a981ee8143012451782bf010200ec507873913961fcc460894b215605fc1d9883b086101260078a2f057e1ce41f58007141e013c7678e691252249c59880310fe602844e5841302fe160c0c981650382122c024403f801e28bc39c803f1d9e2dc44938b31038500fe0928a2f057e1ce41f58031007e0d2c7678b71016a02fc35d8a0f00c60b644f840bf924e2cc4a53811e816b3b3c39c80a1141d018e2f693a30d3211c4212841910c611ca01fc3eb0c6e02d407d820716e1003e01f825900c6003c01f894f05e9018e01f825900c600fc007899d017e04dc04d40bf807e0bd417687e1079600b40108279083a05dc07881bb065a03a473c890680c7003c4ce802d007e02fcb5f820b2b6a018c49f81cb01cd02fe05f809a81d309e43f08339080e0da42d040bf807e0bd44ce8137000e0c3405f400f8136003c4ce40158fee03a2007c00f007e0c3409b96bf12ce1fdc13c803f05ea2ddc0a6940b0e361244318800709d619c42f588612a2d003e04d899d007e0c344b38a2f006200fc09b82f505fa5afc64581a10216084c106863104f23b3c0e5800f052a0efc4f8847704a632a446f894b002a283a007c03f061a) (ReplayFast.packedGroup 6 0x1c011801514121ce41f58de500c6272c03e809d0b52253c27e81dd12ce260c4da89f1051201ac009883f1112230467682cd2526007c0d9885301160234020813a813b008c03e80151412259c50784e3016101f6003809500dd018e011801500c6282427e806d93e214cc3a94063802a282450783e714c5009e79c895e804700540168ccd0046009c031937900da0522031c015005a33344e5941914c50116003805906823cb411093e6804f001c66680151412009c9bc8a0f0292137427189f100aa259a013cccd14c62bec494852d16ba17fc4e34023800e00540168ccd14121ce4011802726f2013408989cb13e226d41448222804f001c00a802d199a282439c89cb0076253c4da8289002624a40568c40804700540168a091436289c0119379004e0cbc5078c35243d008e0038015005a286c4e58ccd1412008c4c1803b06c2253c4da82890572074201dca0f0a5a2bea011c01513961ce40118027136a310414480e0804f0cbc7674023800e2eac1e5894f062e1f840898bc501d22c2414b809d00f900560188a2f000e011401d8023002a272c51480271f7a2dc409882d502165022022ca2f0076008c00a910d004e13f409e89f0807728bc02280230e72272c4ef910d13e2443c6f084d321be24a449389330076224c598880f00c60622043c01f273e0802022c04508ea0052022ca2f0046009e39c89cb13be4434507819d02b24b5a011c031145e001c4e58027004601140438b71015b01bc15c4087924e021c59883b11bf901160118045004e272c00a80ad015e2dc40a18a40815f3ef451440ad800e1ae41c28b09084a02ac45c810b09ce003422185890c3e0632055c007084a006434c850b06c5007621e8017003900fe03181df1451008e00380151396009c022803f161100762f6801d0832008c7f294928047008c225920b041d00fe21e84750e7200fc24988b9015619a4056857b018227c2056cf7703ba0522055c493084200fc21e8475014e033c39c819f0ca615ec1da8f7703ba2dc44948b5d14521ce46e481df13e5029e003818b09f501164e58ecf16e2249c5c38b3102fe0ec405580a7008902ae3d69652808b001c7678b71124e2cc40138015062e00e458480450bda3f9400e84190cbe2d1c7ad841b1ca211b4a84820e808b529c0cf4027800e00540138045015602b43fb806f03ba2dc4494892716ba2cc437b89f10d764c4c3348886815b020c02240ab89fa0052022cecf008a2dc2053c00f141d02860038385161210943588095288e12542864027800e00544e58739004e1fdc27e80f3093206f45ae808300de07745b88927166227c46f08169014203d435884491a7615ec6a64027800e00546f28ecf16e2249c598808f0132009a050ce1714ee3c241d489b68107001c6f28095001a18bc584842101050266317809502c6003423e80979612001a04ac00705361442047c00708260e143588b09084a11c426285cb288d021e7de89b880730e14003401d803217b47f28419266500560188a2f1436005439c89cb13be443401c9379003a27c4269910f21be05244938933007602bc598880f02ae0fc200ec007094a134400e8967057216a45de935b035a052401d8689010d00e670c8365007224a4493803b033a2d7459896d9220637f4043c6870a9100ee1d2819a802b00c4517803b002a272c4da89f1051205ca01dc007002a00ec4e589b507624d6c03789668077001c00a8413007610d4a9c89cb136a259c5de8a8b039900ee00a8ecf16e2249c5988027a94e353200aca1b000e0fac39c89cb145e00544f8910f1bc2074c2698929124e283c5ae8b312db205a40318f090022077c09e8119025a089c3618a290af6289c3fb843f0c06179c69d8145012e009a00ac007062e0e1401d801526f22c2414b84d10032259c1b18bbd008b033450740158e72298c49489271f7a4d0c5148091144e0ae400a8ece8077001c1c28739082600ec9bc8b0909a2006422b896706c62ef450794a71252249c5c3813316ba2cc4b6c8063008900ee5318929172a4d0c01d8a2680f319f406c404583822a4a01dc007062e0a345848007082611c420c85432bba0af201cc73914c60d9449489271266066c2a28b5d1662203cb6c8d0f00f21fa41f84037800e10fc3fb8317006e19a466693810e3100765078967033a1012007c52d09bd001e04d8031000e021c0e58039133a28244f889b5050a08a2003c031000e021c0fb801d133a003c05f89b5050a011430f86270846260c08485f3007617b42679267038d011601c899d010e26d41428045000e07dc00e8a09263207146b68347125214b40b6803d16ba07ac5074087813600c40438045007226740bd8a08810f00c401c8007133a5afc00e8087000e00841ea8a0900a6164c57c94a50da606c40758451024900e604d8a2f0062001c12c803902f2072c05f800712522e1c5ae814f13be27c40db8a9a807300c425280390b52072c00396bf011e011405f8131125224cc5ae880f029e0ff406c845d1e7e0374071408f800e5afc00e8039001e042a022c00713bd00e604d8031145e001cb5f803903963b3c5b88927170e02f45988583032900e65178031008a072c5178ecf0062001cb5f8b71124e2cc44ce817f073a00e44948b5d003a023c507800f000e34f42c188b913be184c0b285ed036a)) (q (ReplayFast.packedGroup 6 0x24a44938b5d16624a3c0b481b71f7a025c00e8f090ca5047e4bd831512bd0456009895b062a25da063c0070026000400780c1020e009c00680cd00be01341f580e128f22c240b180c71cd2187c2108442818f1ce44948927018e2d745989291251e42ac8348008821f4fe473440c1806228bc02f8097021e013400780010e7204549fc811f1cd224a44938b5d1662048c7de80c08247124c00e843d0b3e064a08fc04d2ae904560008a28821f001c00780011612115c51493f91d9e28bc02687391cd224a44938b5d166205fc086966b0d0a063c1da8f0903be4a444f6410792d60c544c3405f809a003c00089cb13e207d4517802b8372249c494802b00610136007801300e2003c00982ed000e016403780a109de46c4796838503f22c241c1921d07ea006c17382e308e228bc76786d8801f001c0078013009a07fa007c031000e003c08385dd007a2c240c5801305da01342108d0103ba029c334846510c2150c02f89f0821b39a4085cb5f01b1041e00089cb01c6259c00789f109c200c401fc04f1cd224a44938a2f00572cc45ae802a801f001c584800f00260bb41c2829700320d8a015c739007d003e00980e303fe001c14680e3000228bc00982ed0e72003c600863703160c7458491e51bb6108472b80a7073a19a4329894b16ba0364018400f800e038c0008a2f07d6004c176804f141e259c2718e69124e2e1c598800f0b06067c01884df03a6149c4f882971612107c20c802a801f003c01840f79b6e001a07ac0d505fe0452079c43b000d009e06a8315020d00060008027002603be52d89de81d70ad417d813e81cb043417d8114804f0004013801301bb59344c140bd89a604fc05dc31112f5009e0008013004a2b94013407d800e0a5c27385ab1a3a06840be836304ea0762013c0010026009c03e8099821a0c4406a407d80260004013860d00fa59344bc897f279e25ea041c62f017501f600982550142001c00982551e5a0794767937900fa104cb804027804e00c203ece6912522d749be8a0e804f00040138a2f00c3283c4f88037a79e277a013c0010026005c012d61d13bd005e02a8006800300c400380130132018400980990002003401b801701064de403e81dd004a009a03ec00706022c22000c037002e28bc77f852700fa05343fb8bf90af6004c39c83cf000e0d8400085270fee0bb40a68ee50cd207a404b84631aba1aec9eb4037800e0264009806100260264176801701ba020c07281dd017a00da074c981062a259205ec7f704e209dc05e8569082a31da01bd3791cd224a45ae803701b1039600384350826139c6c184bc81bb001c21f87f7029a3b9405e86030bcd02f6225810e8133004c04c81ff000e01bc04cc017017a038c51780071bca09e401b873901ba077404c861f1b221aec4f885890305037600384e7058902f600b8a2f000e004c1768de504f200dc39c80e51ed2218457086bb1ed2025c23280dd017a36fc49c8b310ba2047a072c01305da039206ec00704f205343018122819b263418a8970813339a4102892880c301bc7414017802e0184037800680c307fc0094017802e01840118ecf26f2023e73480759252039c5074061945e283c0038b09070a005c6f28ecf0e7215f429680cd1cd2187c24a8075199a30a40ba80611272272c4a588ab046637f203ac52d04f21ce46e98f750e2d005e06e8017011e026200bc0dd0026005c038c967004b0c544c1401781ba3b3c9bc8e6900260bb43dc8097002e00643498419004a1c9c738860127020a9403a8070804b001c3498019051a356c9c093d7004a001ca05839b24460ca206eca0f145e001c6f280e300260bb4072809701d2106406e40e981d624fc45b903f13e1037600c863d04f21a4c06e80e90e4e1804b3382a503b103ae666922f13e103a6003828d067a075c558832881cb001c5848471052e09e420f84c5057619540ec40e3809a001a070c97f062a258a06ec48f0d961c5a06bc6c30259007e00f80e481a7561400340cf8a6608c205ec007082e05f4680401f8a66086200dc0071d5a190400d401596be002a009c031003e0054504801303ba2dc44948b3b23ea007c4f84013800e004c05e801f002a282416a8a4112522d744f885332be9030687b89c2817f001c3f1828d062e0f2c5ed8bab047a47945848c2303162c0c210824b0b9e1f3205bc00700de01346f9401f817a004c00f810b084602dc098892916ba02fc4e58007084631542858669283102fe00385271d5a3a44a3940bd8026013c531892916ba5b1a01cc0070fc62eac35c80391612006405cc5610926139c1b1918b0bc102de0098a28816b2a5c4dc8e1112d502c65ae81a8815f001c5d58067141e02b62808a088143001c211805909de3f4c26388610a15027679c89f481172f6c0458baa811b001c504806f051a1d1c5ed8bab1ab6022c0058669199a05c454c839b034e06942f88b1c8117001c02c82d71cd501261fe80490a5a284c52e8a0c80e7205c5094041879601cc5d54013802600c2011c0a10131004e00f80130046005450484fd03ba051a009c0150046004c00f8041141213f44ef89b513e239dc2698cac80831f7c020401f802a2824767801f16e101ae79c89f080c750d40034041800e13d424c828d05360c6c2b8860b01ee46cc0f285ea803f24a45ae80b88027) (q (ReplayFast.packedGroup 6 0x2964003406f8d72001a035c35d000d019e5f9800680c7172c003405f8e02001a02ecb6d000d016e2ee800680b321f40034055a372001a028c05b000d012e02c800680930de4003404586f6001a01fc185000d00ee0c58006803f0c64003400b80620014000800b003e00b40108a09001e00ec52a8ccd013e07c201dcae50015007e00385670e5201649b193e6801700c4002802d199a003c00080211412002c00f8a5526f200ea00fc007001e0152005cccd001624fc5c389f1003e045c03d8084802b002c49f8b87002a298a002c005006100de4ef81e7166227c451381cf0cf60362008c0070662062c11b8062800b28bc0038001000a004401b80a105aa003c52a89f128b604f2008ca2f000e0004002803f006e126427a85a905aa003c52a862f01420204147873900922dc44948927126601145ae8b31101e277c0b48011025a046435d857b09d2005c35885ef0e2e122c10e827b047e08ec1b74049800a0284aba4011875a0ebc0438010808b24cc40789271662003c52a800513ae26b41d58127037e04b201fc007000a0b540078001006e2954050803f008a28644fd8b1500b901160038001001e001401f82d5006e29540508ecf16e224a44938b311952052a01fc00702220b54147803f0d1e17b400e80a50106105c21d86e7270100fe0038111006e18bc16a828f002e1cb42f796910916580c97791b91bde0d6c2904017802e001a01bc0070536005e30591b8800b00c4002800f002e00dc5178a5501a2057200bc037002e0014000801b26f255d4035401b800e3cb4110837b003500de0028045007e003c9bc81e126f229545b88929172a00dc000403f808a005c002937903c20004293803f14364de46669174806f001c293964b014a007401b404580020064aba403f803a105c0904017945e001400b803f019e4de419d403f800e00048dc8ecf0c82149c9bc81e0802f00149bc8ecf00020064734892916ba005c614955918c6521200bc001002e007420b4019800e104cb808471237100160188ae5003200fc5178007001e01540028ecf009215fc0228ccd1695011637080448093276c4d88ca90b12252c09340458c863b3c2bf80a3044a036c460894b058626aa01fc0070032003c02a8081057e03ec4f88ca91182252c51787391bfa1bdc2c481e7047240e200cc019006100e60038379014a00742b48037882e127420c91b880332b9400c402b96f22dc200ec01d000d009e20b80168047001c0be8202803f061c25f8c28800b001c007805513ae27b44d68583000900760fd85f123721a4c3004019800e003c02a89f1141600dc5074017800e39a44948b5d000246e40f083c70027149c065400f800e0dc4000c0130002003c01240018026003c06e800705aa003c0008a090026005c04c8019003e007429983fd127e2e1c05e804a803f001c00b801903ea004c0078a55051a026400082ed00b23cb46088181243a0794076821f02a203c400f84eb1c0e5d9a00fc0011412012476792da8033004c007801700320074000802d03d202645049379043500660098017000200b40f4800f14aa02640228ecf26f2043200bc013001e006407280011412008c00b82d1019219f401380f7003e24fc5c380eb1cd1009e0038013001e03940008a090282005606180148047001c009800f003203940008a090e7200b45728ccd0282024c49f8939116e2f2c09c80011412004c007864b01861ce426682c11362312c4d640198062001c000801900a2013c1468bf31412008c734809d12522d741fe801f0a6625d2011c019000e0a345f99574803300045048ecf0032013c734892916ba012401840198062001c0008ecf14120504067802d17b224fc45b966c801f0004009800f00323a0c0138023007202fa011c0130032003c74180270046041c767802b118a24c4087402b800e004c007801901c200047418bab00ce02b2013c0070002003c00980191d060f2c5d5802705da00ac3f184a7129e08f40f481f5083a03c45848383021a02e40ee402b8026003c00c80e900023a0c0138a0901c214b401581071d9e0582015c007141214b45d58067005a30a449f8bcb0a010066003800f000228240098019005603d45d58df300ce03fc28088c51262035404a80a10206189c0c8402b800e01bc01f800f005601369fc8a288057003c0008df31d9e28240158041819e078201fc095003100ae0508019800e003c0008a09002600ac07a8bab1be6006403380ff020a06ac2948c9d0a0100ae00080b70002003c767802b009624a45ae808c80570004015802d03d23b3c0008a09001e4de400a402b800e003c000806f0033022c0034015802a39a2007c00f0026038c0ff400f800e000400982ed051a2eac00780192c6a00c4003800f003207740008113009e39a44948b5d0162129c28b4019800e00043a3801305da0f2c92580192b0a177200cc0070002003c00982ed070a0a5c0038113161200641b1804f1d9e39a44938bc9015d003e00380010e8e004c17680408003004c007800101b9007605d89d68003004c00780010049005e16882ad0c4220ba000c013001e03bc00382d5002e00044e5804f13e2134c015803f01f9005e003828d001e2fcc00b400f8026000400780c1020e4fe4060804d03ba004c007811f022a031c02f8001020e009c06687391cd2) (ReplayFast.packedGroup 6 0x26c0188003000e0024007800b009a27c4aba8001000a24fc87b4005800a22dc5c390f52a4200f402d40018016000c003804d00020034017800100aa0004003861f084201ec17c80a70e5a122c232849c801b00244f88005141e51e429e80130359002e0078009000a002c12a89f1001a14ccaba81ac801b003c0058009000a09540018011002a000402a843d001900564f88a0f00ae3e8a008c9f10006149c29e8a0f001b1264002800d000e187c000805500920044351849b007e544c2e480288017002c0014011800e187c0008049008a085a005c06b0001002600180070012002c084804c8017003c00180070c3e0014000803b04aa108c27e8a0f0392002c1f384130021002e02880630d620172004c003000e187c000804500bd000e003804f0062000c4f8800f0016002400a8a09005a14cc0154015801200c4007800b16e2249c5988a2f000e000c4f88015009e24a45ae8017179200da00bcb71125200046548038802b0024007800b00622dc44948b3b000627c40c384a8801300c4aba8003801e001c0278001000628240168021199a00242b38ae700a9002603280088007003c0058003199a01840a4400b800a0092004c0050b8d000e0039379009e00040058003001212642738055083e02ca004c00f000a00cc062807e8007001c0279379001e0004024801f0046022c00c8111000e187c0008aa500aa1a4c24a87132702034c03b8002800f00c400080091412005c0038015001e008400293e512522d7428283fc802b0014004801703ba000400a80550036159c393860a803700240208a08800f003c0048005000e4f944948b5d002e057c5044007802e002450480150002014c25180070d320152003c0530e8e0f542f68aa5000e43a401a82ea802f0054000801700361cb40428063098a158402a401b8036003c00080090042005400293e512522d7400b805501b215843348082802f0004004801b0042003c002801727ca24c44718927179224a4465803314123b3c00e40178002002401080150002015421280050066005c0e2872d00c631aa00bc015002e000200dc0150002006c02a80450155006e0078009005a000400a85ed141200140808ecf1cd224a4493893111962f24471801b0066007605a807f02ce037c013881f109a00745028009141200149fe80f8803b3b3c00280010696258c296808880370f543a3866f00d2021c54c811d294900260188009002700140254009802600245178a63124e003c00284d316621ce44b389df14520cfc6f081db03aa059c5494009945e004c00489f114c6249c59880150e72064c45c86f708ea529a004ca2f002a003c0098a63124e2cc449488cb16ba2e1c00280010e72277c15c8a29008e076c0ea81670036283c09980088037010c02a4013802601640078a2f09a6298c49484a5124e2f245988b5d006d004e321805909a6298c37089270036000400e841700aa004c0f0405993e228bc00a806d001e13f45318933101e249c5988b870e723b3c4ef8067144e283c02c83b903c604d40998201152500ee01d863107860152036c9f1124a0052008c0110989019e002896680b30eb406b4015802a00c2013c539038900560308e6912522d7406c8a1b2b02009c0168ccd002a001400080211d060162013c015004e333450d806715060572033c00500e1018600282b8808f2cc4000834b1bfa16241d6816a804f009c002896709b639a44948b5d145201e450d402f809215a200ac015005e2824002804703ba3ce2023c01513e100be0178ccd002a00140ee810c805f003c00a800503ba39a4499880f004e00944f881e10a66151401789b513be043400289672b1a0eac0948a28805f00040118417003e149c29e8029141e15ec095858507a2068c6654027800a00540ee8e6912522cec32180010dc200bc01c801d004e5272017c00503ba00bc7344015802a00144b384db021900560238ccd002a00b45144015800a0054025c00f0049005600a8ccd0c86298c017c9270037001439c82b9012228ba00ccead00f900566668a290017104c00080a900a900160188015005e001400d800b001e000402584eb003201bc52a8afb0a4e02142634019805e001400d800f0032295402cc10b02b900be0058001154a019c00ac9f1000a006c269810c800b001400a804e8037003c0178061003629540368061000a003c017801b15ee295450480590d0a282c494892716622d740078739032a27c40b4858f0df6075411a89aa80370184017801b001e0374036401b8002006c02a8669001600140078aa5141210f408d84f50842124c04684730bc2105c22d80f3164d0186050801a80b30014514402f8102006e002804714510066005801b00010056040804c802311c402a400b801e001400580190022033c00a805715ed0056040800b00220064767800f000a013c73480151252039c03940119412004200cc005001e0004080801107aa1d1c337806900b238ea008c00f145e0184005c00b01423b3c002804f011d002e00c8000800b00c4000800b000a00442b38727002d0046005800f000200140168021154a004452a8ecf16e201d45044007805e001a046cb47000d022e14b8006810f582c0034085ad12001a041c72b000d020616a800680f7))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2449881 : (runProg 6 (evenMask 217) (s2449881,get4 s2449881 0) p2449881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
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
  intro h33 h35 h43 h58 h64 h94 h115 h122 h125
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have u30 := (R u94 Z1481 94)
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
  have u5 := Z3893
  have u69 := Z3894
  have u66 := (R (R Z3928 u51 51) u115 115)
  have u67 := (R (R Z3968 u51 51) u115 115)
  have u8 := (R (R Z4003 u51 51) u115 115)
  have u72 := (R (R Z4004 u51 51) u115 115)
  have u100 := (R (R (R Z4107 u36 36) u51 51) u115 115)
  have good : Claims4 f s2449881 := ⟨⟨⟨⟨⟨⟨(R u65 Z31 65),Z3316,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1054 u69 69),(R (R Z4134 u51 51) u115 115),(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u94 Z1617 94),(R (R (R Z2566 u34 34) u49 49) u58 58)⟩,⟨⟨Z527,Z3568,Z527,Z527⟩,(R Z1215 u72 72),(R Z2005 u99 99),Z2766⟩,⟨⟨(R u7 Z694 7),Z3816,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1385,(R (R Z2297 u37 37) u41 41),Z2891⟩,⟨⟨Z876,Z4041,Z876,Z876⟩,(R u94 Z1517 94),Z2386,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3378,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u94 (R u70 Z1100 70) 94),Z4150,(R u94 (R u70 Z1100 70) 94),(R u94 (R u70 Z1100 70) 94)⟩,(R u100 Z1731 100),Z2658⟩,⟨⟨Z562,Z3614,Z562,Z562⟩,Z1272,(R u121 Z2109 121),Z2790⟩,⟨⟨(R u71 Z730 71),Z3840,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1407,(R Z2326 u125 125),(R u57 Z2922 57)⟩,⟨⟨Z926,Z4059,Z926,Z926⟩,Z1536,(R Z2430 u107 107),Z3226⟩⟩,⟨⟨⟨Z434,Z3434,Z434,Z434⟩,⟨(R u71 Z1146 71),Z4166,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 (R Z1848 u99 99) 100),(R Z2695 u115 115)⟩,⟨⟨(R (R Z602 u5 5) u9 9),Z3718,(R (R Z602 u5 5) u9 9),(R (R Z602 u5 5) u9 9)⟩,Z1325,(R Z2166 u122 122),Z2815⟩,⟨⟨Z771,Z3877,Z771,Z771⟩,Z1423,Z2343,(R u57 (R u43 Z3015 43) 57)⟩,⟨⟨Z978,Z4077,Z978,Z978⟩,Z1562,(R Z2461 u64 64),Z3255⟩⟩,⟨⟨⟨(R Z471 u66 66),Z3509,(R Z471 u66 66),(R Z471 u66 66)⟩,(R Z1184 u8 8),(R u70 Z1938 70),(R Z2748 u125 125)⟩,⟨⟨(R u6 Z644 6),Z3760,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1369,Z2239,Z2859⟩,⟨⟨(R u65 Z830 65),Z4023,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u94 Z1455 94),Z2366,Z3097⟩,⟨⟨Z1003,Z4097,Z1003,Z1003⟩,Z1582,Z2482,Z3299⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z3333,(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,⟨(R u6 Z1063 6),Z4138,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1621,Z2574⟩,⟨⟨Z550,Z3574,Z550,Z550⟩,(R u57 Z1229 57),(R (R (R Z2034 u8 8) u36 36) u39 39),Z2771⟩,⟨⟨(R u7 Z701 7),Z3824,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1389,Z2303,Z2897⟩,⟨⟨Z884,Z4045,Z884,Z884⟩,(R u94 Z1522 94),(R u43 Z2394 43),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3385,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1113 7),(R (R Z4154 u51 51) u115 115),(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u100 Z1836 100),(R (R Z2668 u36 36) u51 51)⟩,⟨⟨Z567,Z3619,Z567,Z567⟩,(R (R Z1292 u30 30) u58 58),(R (R (R Z2138 u34 34) u41 41) u58 58),Z2794⟩,⟨⟨Z745,Z3859,Z745,Z745⟩,Z1411,Z2330,(R u121 Z2937 121)⟩,⟨⟨(R (R Z948 u67 67) u115 115),Z4063,(R (R Z948 u67 67) u115 115),(R (R Z948 u67 67) u115 115)⟩,Z1540,Z2435,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u9 9),Z3443,(R (R Z443 u2 2) u9 9),(R (R Z443 u2 2) u9 9)⟩,(R u71 Z1153 71),Z1880,(R (R Z2721 u37 37) u49 49)⟩,⟨⟨Z613,Z3727,Z613,Z613⟩,Z1344,(R u43 Z2177 43),Z2834⟩,⟨⟨Z778,Z3881,Z778,Z778⟩,Z1427,Z2351,(R (R Z3050 u107 107) u115 115)⟩,⟨⟨Z985,Z4083,Z985,Z985⟩,Z1566,Z2467,(R Z3259 u125 125)⟩⟩,⟨⟨⟨(R u43 Z481 43),Z3517,(R u43 Z481 43),(R u43 Z481 43)⟩,Z1190,(R u70 Z1946 70),Z2753⟩,⟨⟨(R u70 Z664 70),Z3775,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1373,Z2261,Z2869⟩,⟨⟨(R u65 Z837 65),Z4027,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u94 Z1460 94),Z2371,(R Z3101 u122 122)⟩,⟨⟨Z1031,Z4101,Z1031,Z1031⟩,Z1586,Z2486,Z3303⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3341,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1076 6),Z4142,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u94 Z1625 94),Z2583⟩,⟨⟨Z554,Z3589,Z554,Z554⟩,(R u121 Z1251 121),Z2045,Z2781⟩,⟨⟨(R u71 Z714 71),Z3828,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1393,Z2309,Z2905⟩,⟨⟨(R Z894 u66 66),Z4049,(R Z894 u66 66),(R Z894 u66 66)⟩,(R u94 Z1528 94),Z2410,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3412,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1124 7),Z4158,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1840 100),Z2686⟩,⟨⟨Z575,Z3696,Z575,Z575⟩,Z1298,(R (R (R Z2142 u34 34) u41 41) u58 58),Z2801⟩,⟨⟨Z752,Z3863,Z752,Z752⟩,Z1415,Z2334,(R u121 Z2944 121)⟩,⟨⟨Z952,Z4069,Z952,Z952⟩,Z1547,Z2442,Z3237⟩⟩,⟨⟨⟨Z454,Z3470,Z454,Z454⟩,Z1163,(R (R Z1900 u69 69) u97 97),Z2729⟩,⟨⟨Z622,Z3739,Z622,Z622⟩,Z1353,(R u43 Z2224 43),Z2841⟩,⟨⟨(R Z787 u72 72),Z3885,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1444,Z2357,(R (R Z3075 u58 58) u64 64)⟩,⟨⟨Z992,Z4087,Z992,Z992⟩,Z1571,Z2471,Z3291⟩⟩,⟨⟨⟨Z501,Z3524,Z501,Z501⟩,Z1198,(R u70 Z1951 70),Z2757⟩,⟨⟨(R u94 (R u70 Z673 70) 94),Z3782,(R u94 (R u70 Z673 70) 94),(R u94 (R u70 Z673 70) 94)⟩,Z1377,Z2265,(R Z2883 u64 64)⟩,⟨⟨Z858,Z4031,Z858,Z858⟩,(R u94 Z1508 94),Z2377,(R u57 Z3110 57)⟩,⟨⟨Z1037,(R (R Z4117 u51 51) u115 115),Z1037,Z1037⟩,(R (R Z1609 u30 30) u64 64),(R u121 Z2532 121),Z3307⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3372,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1093 70),Z4146,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u94 Z1629 94),(R Z2591 u122 122)⟩,⟨⟨Z558,Z3596,Z558,Z558⟩,(R u121 Z1258 121),(R u100 Z2054 100),Z2785⟩,⟨⟨(R u71 Z723 71),Z3833,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1403,Z2317,Z2909⟩,⟨⟨Z903,Z4055,Z903,Z903⟩,(R u94 Z1532 94),Z2418,(R u94 Z3204 94)⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3425,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1130 7),Z4162,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1844 100),(R u100 Z2690 100)⟩,⟨⟨Z579,Z3712,Z579,Z579⟩,Z1309,Z2158,Z2805⟩,⟨⟨(R Z761 u8 8),Z3873,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1419,Z2339,(R u57 (R u43 Z3002 43) 57)⟩,⟨⟨Z966,Z4073,Z966,Z966⟩,Z1553,Z2450,Z3245⟩⟩,⟨⟨⟨Z463,Z3498,Z463,Z463⟩,Z1174,(R u6 Z1920 6),Z2739⟩,⟨⟨Z633,Z3749,Z633,Z633⟩,Z1357,(R u43 Z2230 43),(R Z2854 u115 115)⟩,⟨⟨(R u65 Z821 65),Z4017,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1451 u30 30),Z2361,Z3087⟩,⟨⟨Z999,Z4093,Z999,Z999⟩,Z1576,Z2477,Z3295⟩⟩,⟨⟨⟨(R (R Z522 u67 67) u107 107),Z3557,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,Z1207,(R u71 Z1994 71),Z2761⟩,⟨⟨(R u94 (R u70 Z679 70) 94),Z3801,(R u94 (R u70 Z679 70) 94),(R u94 (R u70 Z679 70) 94)⟩,Z1381,(R u100 Z2269 100),Z2887⟩,⟨⟨(R (R Z868 u2 2) u17 17),Z4035,(R (R Z868 u2 2) u17 17),(R (R Z868 u2 2) u17 17)⟩,(R u94 Z1512 94),Z2381,(R u57 Z3117 57)⟩,⟨⟨Z1045,Z4121,Z1045,Z1045⟩,(R (R Z1613 u30 30) u64 64),(R (R (R Z2562 u34 34) u49 49) u58 58),Z3312⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),Z3320,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97)⟩,⟨(R Z1055 u69 69),Z4135,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1618,Z2568⟩,⟨⟨Z528,Z3569,Z528,Z528⟩,Z1216,Z2011,Z2767⟩,⟨⟨(R u7 Z695 7),Z3817,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1386,(R Z2299 u41 41),Z2892⟩,⟨⟨Z878,(R (R Z4042 u51 51) u115 115),Z878,Z878⟩,(R u94 Z1518 94),(R u43 Z2388 43),Z3158⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3380,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1102 70),Z4151,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1733 100),Z2660⟩,⟨⟨Z563,Z3615,Z563,Z563⟩,Z1277,(R (R Z2112 u97 97) u107 107),Z2791⟩,⟨⟨(R u71 Z732 71),Z3841,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1408,(R Z2327 u125 125),(R u57 Z2925 57)⟩,⟨⟨Z929,Z4060,Z929,Z929⟩,Z1537,(R Z2431 u107 107),Z3227⟩⟩,⟨⟨⟨Z437,Z3437,Z437,Z437⟩,⟨(R u71 Z1148 71),Z4167,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 (R Z1849 u99 99) 100),Z2700⟩,⟨⟨Z609,Z3719,Z609,Z609⟩,Z1328,(R Z2167 u122 122),Z2821⟩,⟨⟨Z772,Z3878,Z772,Z772⟩,Z1424,Z2345,(R u121 Z3026 121)⟩,⟨⟨Z980,Z4079,Z980,Z980⟩,Z1563,Z2463,Z3256⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3510,(R Z472 u66 66),(R Z472 u66 66)⟩,(R Z1186 u8 8),(R u70 Z1940 70),(R Z2750 u125 125)⟩,⟨⟨(R u6 Z648 6),Z3762,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1370,Z2242,Z2862⟩,⟨⟨(R u65 Z832 65),Z4024,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u94 Z1456 94),Z2367,Z3098⟩,⟨⟨Z1004,Z4098,Z1004,Z1004⟩,Z1583,Z2483,Z3300⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z3335,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u6 Z1067 6),Z4139,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1622,Z2577⟩,⟨⟨Z551,Z3575,Z551,Z551⟩,(R (R Z1237 u9 9) u17 17),(R u100 Z2038 100),Z2776⟩,⟨⟨(R u7 Z703 7),Z3825,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1390,Z2304,Z2899⟩,⟨⟨Z886,Z4046,Z886,Z886⟩,(R u94 Z1523 94),(R u43 Z2395 43),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3386,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1116 7),(R (R Z4155 u51 51) u115 115),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1837 100),(R (R Z2670 u36 36) u51 51)⟩,⟨⟨Z569,Z3620,Z569,Z569⟩,(R Z1293 u58 58),(R (R Z2139 u34 34) u41 41),Z2796⟩,⟨⟨Z746,Z3860,Z746,Z746⟩,Z1412,Z2331,(R u121 Z2938 121)⟩,⟨⟨(R (R Z949 u67 67) u115 115),Z4064,(R (R Z949 u67 67) u115 115),(R (R Z949 u67 67) u115 115)⟩,Z1541,Z2436,(R Z3234 u64 64)⟩⟩,⟨⟨⟨Z448,Z3445,Z448,Z448⟩,(R u71 Z1155 71),Z1881,(R Z2722 u49 49)⟩,⟨⟨Z616,Z3733,Z616,Z616⟩,Z1345,(R u43 (R u35 Z2188 35) 43),Z2835⟩,⟨⟨Z781,Z3882,Z781,Z781⟩,Z1428,Z2353,Z3052⟩,⟨⟨Z986,(R (R Z4084 u51 51) u115 115),Z986,Z986⟩,Z1567,Z2468,(R Z3260 u125 125)⟩⟩,⟨⟨⟨(R u43 Z484 43),Z3519,(R u43 Z484 43),(R u43 Z484 43)⟩,Z1193,(R u70 Z1947 70),Z2754⟩,⟨⟨(R u94 (R u70 Z667 70) 94),Z3776,(R u94 (R u70 Z667 70) 94),(R u94 (R u70 Z667 70) 94)⟩,Z1374,Z2262,Z2875⟩,⟨⟨Z840,Z4028,Z840,Z840⟩,(R u94 Z1462 94),Z2372,(R Z3102 u122 122)⟩,⟨⟨Z1032,Z4114,Z1032,Z1032⟩,Z1587,Z2487,Z3304⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3351,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u70 Z1086 70),Z4143,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u94 Z1626 94),Z2586⟩,⟨⟨Z555,Z3591,Z555,Z555⟩,(R u121 Z1252 121),(R u100 Z2048 100),Z2782⟩,⟨⟨(R u71 Z717 71),Z3829,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1394,Z2311,Z2906⟩,⟨⟨(R Z896 u66 66),Z4050,(R Z896 u66 66),(R Z896 u66 66)⟩,(R u94 Z1529 94),Z2411,Z3198⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3413,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1126 7),Z4159,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1841 100),(R u100 Z2687 100)⟩,⟨⟨Z576,Z3707,Z576,Z576⟩,(R u94 Z1301 94),Z2152,Z2802⟩,⟨⟨Z755,Z3864,Z755,Z755⟩,Z1416,Z2335,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z961,Z4070,Z961,Z961⟩,Z1549,Z2444,Z3242⟩⟩,⟨⟨⟨Z457,Z3472,Z457,Z457⟩,Z1168,(R (R Z1901 u69 69) u97 97),Z2732⟩,⟨⟨Z625,Z3742,Z625,Z625⟩,Z1354,(R u43 Z2226 43),Z2846⟩,⟨⟨(R Z789 u72 72),Z3886,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1445,Z2358,(R Z3076 u58 58)⟩,⟨⟨Z994,Z4088,Z994,Z994⟩,Z1572,Z2472,Z3292⟩⟩,⟨⟨⟨Z503,Z3545,Z503,Z503⟩,Z1200,Z1952,Z2758⟩,⟨⟨(R u70 Z674 70),Z3783,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1378,(R u100 Z2266 100),(R Z2884 u64 64)⟩,⟨⟨Z860,Z4032,Z860,Z860⟩,(R u94 Z1509 94),Z2378,(R u57 Z3111 57)⟩,⟨⟨Z1039,Z4118,Z1039,Z1039⟩,(R (R Z1610 u30 30) u64 64),(R (R Z2537 u97 97) u115 115),Z3308⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3373,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u70 Z1095 70),(R (R Z4147 u51 51) u115 115),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1632,(R Z2592 u122 122)⟩,⟨⟨Z559,Z3610,Z559,Z559⟩,(R u121 Z1260 121),(R Z2061 u72 72),Z2786⟩,⟨⟨(R u71 Z726 71),Z3835,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1404,Z2320,Z2910⟩,⟨⟨(R (R (R Z921 u3 3) u17 17) u51 51),Z4056,(R (R (R Z921 u3 3) u17 17) u51 51),(R (R (R Z921 u3 3) u17 17) u51 51)⟩,(R u94 Z1533 94),Z2422,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨Z417,Z3427,Z417,Z417⟩,⟨(R u71 Z1139 71),Z4163,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1845 100),Z2691⟩,⟨⟨Z580,Z3713,Z580,Z580⟩,(R u94 Z1312 94),Z2161,Z2806⟩,⟨⟨(R Z763 u8 8),Z3874,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1420,Z2340,(R u57 Z3003 57)⟩,⟨⟨Z973,Z4074,Z973,Z973⟩,Z1555,(R Z2456 u64 64),Z3246⟩⟩,⟨⟨⟨Z466,Z3501,Z466,Z466⟩,Z1176,(R u6 Z1921 6),Z2742⟩,⟨⟨(R u6 Z635 6),Z3756,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1365,(R u43 Z2233 43),(R Z2855 u115 115)⟩,⟨⟨(R u65 Z824 65),Z4018,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1452 u30 30),Z2362,Z3088⟩,⟨⟨Z1000,Z4094,Z1000,Z1000⟩,Z1578,Z2478,Z3296⟩⟩,⟨⟨⟨(R (R Z524 u67 67) u107 107),Z3563,(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,(R Z1210 u72 72),(R u71 Z1999 71),Z2762⟩,⟨⟨Z686,Z3803,Z686,Z686⟩,Z1382,(R Z2272 u107 107),Z2888⟩,⟨⟨Z872,Z4037,Z872,Z872⟩,(R u94 Z1513 94),Z2382,(R u57 Z3118 57)⟩,⟨⟨Z1048,Z4122,Z1048,Z1048⟩,(R u94 Z1614 94),(R (R Z2563 u49 49) u58 58),Z3313⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z3328,Z141,Z141⟩,⟨Z1057,Z4136,Z1057,Z1057⟩,Z1619,Z2570⟩,⟨⟨Z532,Z3570,Z532,Z532⟩,(R u57 Z1220 57),Z2025,Z2768⟩,⟨⟨(R u7 Z697 7),Z3818,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1387,(R (R Z2301 u37 37) u41 41),Z2893⟩,⟨⟨Z880,Z4043,Z880,Z880⟩,(R u94 Z1519 94),(R u43 Z2389 43),Z3166⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3382,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u94 (R u70 Z1103 70) 94),Z4152,(R u94 (R u70 Z1103 70) 94),(R u94 (R u70 Z1103 70) 94)⟩,Z1736,Z2662⟩,⟨⟨Z564,Z3616,Z564,Z564⟩,Z1283,Z2117,Z2792⟩,⟨⟨Z735,Z3854,Z735,Z735⟩,Z1409,(R Z2328 u125 125),(R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58)⟩,⟨⟨Z935,Z4061,Z935,Z935⟩,Z1538,(R Z2433 u107 107),Z3231⟩⟩,⟨⟨⟨Z440,Z3439,Z440,Z440⟩,(R u71 Z1150 71),(R u100 (R Z1850 u99 99) 100),Z2702⟩,⟨⟨Z610,Z3722,Z610,Z610⟩,Z1334,(R Z2168 u122 122),(R (R Z2829 u39 39) u51 51)⟩,⟨⟨Z775,Z3879,Z775,Z775⟩,Z1425,Z2346,(R u121 Z3029 121)⟩,⟨⟨Z981,Z4081,Z981,Z981⟩,Z1564,Z2464,Z3257⟩⟩,⟨⟨⟨(R Z473 u66 66),Z3512,(R Z473 u66 66),(R Z473 u66 66)⟩,(R Z1187 u8 8),(R u70 Z1941 70),(R Z2751 u125 125)⟩,⟨⟨(R u6 Z651 6),Z3763,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1371,(R Z2249 u36 36),Z2863⟩,⟨⟨(R u65 Z834 65),Z4025,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u94 Z1457 94),Z2368,(R Z3099 u122 122)⟩,⟨⟨(R (R Z1025 u5 5) u17 17),Z4099,(R (R Z1025 u5 5) u17 17),(R (R Z1025 u5 5) u17 17)⟩,Z1584,Z2484,Z3301⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3337,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R u6 Z1069 6),Z4140,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1623,Z2579⟩,⟨⟨Z552,Z3578,Z552,Z552⟩,(R u121 Z1246 121),(R u100 Z2042 100),Z2778⟩,⟨⟨(R u7 Z704 7),Z3826,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1391,Z2306,Z2902⟩,⟨⟨Z889,Z4047,Z889,Z889⟩,(R u94 Z1525 94),Z2398,(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3388,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1118 7),(R (R Z4156 u51 51) u115 115),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1838 100),Z2684⟩,⟨⟨Z570,Z3689,Z570,Z570⟩,(R (R Z1294 u30 30) u58 58),(R (R Z2140 u41 41) u58 58),Z2797⟩,⟨⟨Z749,Z3861,Z749,Z749⟩,Z1413,Z2332,(R u121 Z2942 121)⟩,⟨⟨(R (R Z950 u67 67) u115 115),Z4066,(R (R Z950 u67 67) u115 115),(R (R Z950 u67 67) u115 115)⟩,Z1543,Z2437,(R Z3235 u64 64)⟩⟩,⟨⟨⟨Z450,Z3446,Z450,Z450⟩,(R u71 Z1156 71),Z1886,(R (R Z2725 u37 37) u49 49)⟩,⟨⟨Z618,Z3735,Z618,Z618⟩,Z1346,(R u43 (R Z2193 u41 41) 43),Z2836⟩,⟨⟨Z784,Z3883,Z784,Z784⟩,Z1439,Z2354,(R (R Z3073 u58 58) u64 64)⟩,⟨⟨Z988,Z4085,Z988,Z988⟩,Z1569,Z2469,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u43 Z493 43),Z3521,(R u43 Z493 43),(R u43 Z493 43)⟩,Z1194,(R u70 Z1949 70),Z2755⟩,⟨⟨(R u70 Z668 70),Z3778,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1375,(R u100 Z2263 100),(R Z2880 u64 64)⟩,⟨⟨Z845,Z4029,Z845,Z845⟩,Z1468,Z2374,(R Z3104 u122 122)⟩,⟨⟨Z1034,Z4115,Z1034,Z1034⟩,Z1593,(R u121 Z2519 121),Z3305⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3352,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1089 70),Z4144,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u94 Z1627 94),(R Z2588 u122 122)⟩,⟨⟨Z556,Z3593,Z556,Z556⟩,(R u121 Z1255 121),(R u100 Z2049 100),Z2783⟩,⟨⟨(R u71 Z720 71),Z3830,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1395,Z2313,Z2907⟩,⟨⟨(R Z897 u66 66),Z4052,(R Z897 u66 66),(R Z897 u66 66)⟩,(R u94 Z1530 94),Z2412,(R u94 Z3199 94)⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3415,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1127 7),Z4160,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1842 100),Z2688⟩,⟨⟨Z577,Z3708,Z577,Z577⟩,(R u94 Z1306 94),Z2154,Z2803⟩,⟨⟨Z758,Z3866,Z758,Z758⟩,Z1417,Z2336,Z2999⟩,⟨⟨Z962,(R (R Z4071 u51 51) u115 115),Z962,Z962⟩,Z1550,Z2446,Z3243⟩⟩,⟨⟨⟨Z459,Z3488,Z459,Z459⟩,Z1170,(R (R Z1904 u69 69) u97 97),Z2736⟩,⟨⟨(R Z627 u69 69),Z3743,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1355,(R u43 Z2227 43),Z2847⟩,⟨⟨(R Z790 u72 72),Z4015,(R Z790 u72 72),(R Z790 u72 72)⟩,(R Z1449 u30 30),Z2359,(R (R Z3078 u58 58) u64 64)⟩,⟨⟨Z995,Z4089,Z995,Z995⟩,Z1573,Z2473,Z3293⟩⟩,⟨⟨⟨Z506,Z3546,Z506,Z506⟩,Z1202,(R u71 Z1988 71),Z2759⟩,⟨⟨(R u94 (R u70 Z676 70) 94),Z3793,(R u94 (R u70 Z676 70) 94),(R u94 (R u70 Z676 70) 94)⟩,Z1379,(R u100 Z2267 100),(R Z2885 u64 64)⟩,⟨⟨Z863,Z4033,Z863,Z863⟩,(R u94 Z1510 94),Z2379,(R u57 Z3112 57)⟩,⟨⟨Z1041,Z4119,Z1041,Z1041⟩,(R (R Z1611 u30 30) u64 64),Z2541,Z3309⟩⟩⟩,⟨⟨⟨⟨(R u7 Z295 7),Z3375,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u94 (R u70 Z1097 70) 94),Z4148,(R u94 (R u70 Z1097 70) 94),(R u94 (R u70 Z1097 70) 94)⟩,Z1638,(R Z2593 u122 122)⟩,⟨⟨Z560,Z3611,Z560,Z560⟩,(R u121 Z1261 121),(R u121 Z2096 121),Z2787⟩,⟨⟨(R u71 Z727 71),Z3837,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1405,(R Z2323 u125 125),Z2911⟩,⟨⟨(R (R (R Z924 u3 3) u17 17) u51 51),(R (R Z4057 u51 51) u115 115),(R (R (R Z924 u3 3) u17 17) u51 51),(R (R (R Z924 u3 3) u17 17) u51 51)⟩,Z1534,Z2424,Z3211⟩⟩,⟨⟨⟨Z421,Z3432,Z421,Z421⟩,⟨(R u71 Z1142 71),Z4164,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 (R Z1846 u99 99) 100),(R u100 Z2692 100)⟩,⟨⟨Z590,Z3715,Z590,Z590⟩,(R Z1319 u122 122),(R Z2164 u122 122),Z2808⟩,⟨⟨Z766,Z3875,Z766,Z766⟩,Z1421,Z2341,(R u57 (R u43 Z3011 43) 57)⟩,⟨⟨Z976,Z4075,Z976,Z976⟩,Z1560,(R Z2458 u64 64),Z3247⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3505,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1178,(R u6 Z1925 6),Z2745⟩,⟨⟨(R u6 Z638 6),Z3758,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1366,Z2235,(R Z2857 u115 115)⟩,⟨⟨(R u65 Z826 65),Z4019,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1453 u30 30),Z2363,Z3095⟩,⟨⟨Z1001,Z4095,Z1001,Z1001⟩,Z1579,Z2480,Z3297⟩⟩,⟨⟨⟨(R (R Z525 u67 67) u107 107),Z3564,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,(R Z1212 u72 72),(R u71 Z2000 71),Z2764⟩,⟨⟨(R u7 Z688 7),Z3805,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1383,Z2276,Z2889⟩,⟨⟨Z873,Z4039,Z873,Z873⟩,(R u94 Z1514 94),(R u43 Z2383 43),(R u57 Z3122 57)⟩,⟨⟨(R Z1051 u69 69),Z4132,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u94 Z1615 94),(R (R Z2564 u34 34) u49 49),Z3314⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z3331,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,⟨(R u6 Z1060 6),Z4137,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1620,Z2571⟩,⟨⟨Z538,Z3572,Z538,Z538⟩,(R u57 Z1223 57),(R (R (R Z2033 u8 8) u36 36) u39 39),Z2770⟩,⟨⟨(R u7 Z700 7),Z3823,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1388,(R (R Z2302 u37 37) u41 41),Z2896⟩,⟨⟨Z882,Z4044,Z882,Z882⟩,(R u94 Z1520 94),Z2392,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3384,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1110,(R (R Z4153 u51 51) u115 115),Z1110,Z1110⟩,(R (R Z1744 u66 66) u97 97),Z2665⟩,⟨⟨Z565,Z3617,Z565,Z565⟩,(R (R Z1291 u30 30) u58 58),Z2130,Z2793⟩,⟨⟨Z739,Z3858,Z739,Z739⟩,Z1410,Z2329,(R u121 Z2936 121)⟩,⟨⟨(R (R Z947 u67 67) u115 115),Z4062,(R (R Z947 u67 67) u115 115),(R (R Z947 u67 67) u115 115)⟩,Z1539,(R Z2434 u107 107),(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u9 9),Z3441,(R (R Z442 u2 2) u9 9),(R (R Z442 u2 2) u9 9)⟩,(R u71 Z1152 71),(R u100 Z1851 100),Z2704⟩,⟨⟨Z612,Z3724,Z612,Z612⟩,Z1336,(R Z2169 u122 122),(R (R Z2832 u39 39) u51 51)⟩,⟨⟨Z777,Z3880,Z777,Z777⟩,Z1426,Z2348,(R u121 Z3038 121)⟩,⟨⟨Z984,Z4082,Z984,Z984⟩,Z1565,Z2466,(R Z3258 u125 125)⟩⟩,⟨⟨⟨Z474,Z3515,Z474,Z474⟩,(R Z1189 u8 8),(R u70 Z1944 70),(R Z2752 u125 125)⟩,⟨⟨(R u70 Z661 70),Z3764,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1372,(R u100 Z2260 100),Z2865⟩,⟨⟨(R u65 Z835 65),(R (R Z4026 u51 51) u115 115),(R u65 Z835 65),(R u65 Z835 65)⟩,(R u94 Z1459 94),Z2369,(R Z3100 u122 122)⟩,⟨⟨(R (R Z1027 u5 5) u17 17),Z4100,(R (R Z1027 u5 5) u17 17),(R (R Z1027 u5 5) u17 17)⟩,Z1585,Z2485,Z3302⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3339,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u6 Z1073 6),(R (R Z4141 u51 51) u115 115),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u94 Z1624 94),Z2580⟩,⟨⟨Z553,Z3579,Z553,Z553⟩,(R u121 Z1249 121),(R u100 Z2043 100),Z2780⟩,⟨⟨(R u7 Z706 7),Z3827,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1392,Z2307,Z2903⟩,⟨⟨(R Z892 u66 66),Z4048,(R Z892 u66 66),(R Z892 u66 66)⟩,(R u94 Z1526 94),(R u43 Z2401 43),(R (R Z3183 u30 30) u58 58)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3390,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1120 7),(R (R Z4157 u51 51) u115 115),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1839 100),(R u100 Z2685 100)⟩,⟨⟨Z574,Z3690,Z574,Z574⟩,(R (R Z1295 u30 30) u58 58),(R (R (R Z2141 u34 34) u41 41) u58 58),Z2800⟩,⟨⟨Z751,Z3862,Z751,Z751⟩,Z1414,Z2333,(R u121 Z2943 121)⟩,⟨⟨Z951,Z4068,Z951,Z951⟩,Z1544,Z2439,(R Z3236 u64 64)⟩⟩,⟨⟨⟨Z451,Z3469,Z451,Z451⟩,Z1158,Z1892,(R (R Z2726 u37 37) u49 49)⟩,⟨⟨Z619,Z3737,Z619,Z619⟩,Z1347,Z2223,Z2840⟩,⟨⟨(R Z786 u72 72),Z3884,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1440,Z2356,(R (R Z3074 u58 58) u64 64)⟩,⟨⟨Z990,Z4086,Z990,Z990⟩,Z1570,Z2470,(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R (R Z495 u3 3) u9 9),Z3522,(R (R Z495 u3 3) u9 9),(R (R Z495 u3 3) u9 9)⟩,Z1196,(R u70 Z1950 70),Z2756⟩,⟨⟨(R u70 Z670 70),Z3780,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1376,(R u100 Z2264 100),(R Z2881 u64 64)⟩,⟨⟨Z856,Z4030,Z856,Z856⟩,(R Z1480 u125 125),Z2376,(R u57 Z3106 57)⟩,⟨⟨Z1035,Z4116,Z1035,Z1035⟩,Z1595,(R u121 Z2523 121),Z3306⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3353,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u94 (R u70 Z1091 70) 94),Z4145,(R u94 (R u70 Z1091 70) 94),(R u94 (R u70 Z1091 70) 94)⟩,(R u94 Z1628 94),(R Z2589 u122 122)⟩,⟨⟨Z557,Z3595,Z557,Z557⟩,(R u121 Z1257 121),Z2051,Z2784⟩,⟨⟨(R u71 Z721 71),Z3832,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1402,Z2315,Z2908⟩,⟨⟨Z898,Z4054,Z898,Z898⟩,(R u94 Z1531 94),Z2416,(R u94 Z3200 94)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3417,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1129 7),Z4161,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1843 100),(R u100 Z2689 100)⟩,⟨⟨Z578,Z3710,Z578,Z578⟩,(R u94 Z1307 94),Z2156,Z2804⟩,⟨⟨(R Z760 u8 8),Z3868,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1418,Z2337,(R u57 Z3000 57)⟩,⟨⟨Z964,Z4072,Z964,Z964⟩,Z1552,Z2448,Z3244⟩⟩,⟨⟨⟨Z460,Z3491,Z460,Z460⟩,Z1172,Z1905,Z2738⟩,⟨⟨(R Z628 u69 69),Z3746,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1356,(R u43 Z2229 43),(R Z2853 u115 115)⟩,⟨⟨(R Z791 u72 72),Z4016,(R Z791 u72 72),(R Z791 u72 72)⟩,(R Z1450 u30 30),Z2360,Z3083⟩,⟨⟨Z998,Z4091,Z998,Z998⟩,Z1575,Z2475,Z3294⟩⟩,⟨⟨⟨Z512,Z3550,Z512,Z512⟩,Z1204,(R u71 Z1993 71),Z2760⟩,⟨⟨(R u70 Z677 70),Z3799,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1380,Z2268,Z2886⟩,⟨⟨(R (R Z866 u2 2) u17 17),Z4034,(R (R Z866 u2 2) u17 17),(R (R Z866 u2 2) u17 17)⟩,(R u94 Z1511 94),Z2380,(R u57 Z3116 57)⟩,⟨⟨Z1043,Z4120,Z1043,Z1043⟩,(R Z1612 u64 64),Z2554,Z3310⟩⟩⟩,⟨⟨⟨⟨(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u39 39),Z3376,(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u39 39),(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u39 39)⟩,⟨(R u70 Z1099 70),Z4149,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1730 100),Z2647⟩,⟨⟨Z561,Z3613,Z561,Z561⟩,Z1269,(R u121 Z2100 121),Z2788⟩,⟨⟨(R u71 Z729 71),Z3839,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1406,(R Z2325 u125 125),(R u57 Z2919 57)⟩,⟨⟨Z925,Z4058,Z925,Z925⟩,Z1535,(R Z2429 u107 107),Z3225⟩⟩,⟨⟨⟨Z433,Z3433,Z433,Z433⟩,⟨(R u71 Z1144 71),Z4165,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 (R Z1847 u99 99) 100),(R u100 Z2693 100)⟩,⟨⟨(R (R Z601 u5 5) u9 9),Z3716,(R (R Z601 u5 5) u9 9),(R (R Z601 u5 5) u9 9)⟩,Z1322,Z2165,Z2810⟩,⟨⟨Z769,Z3876,Z769,Z769⟩,Z1422,Z2342,(R u57 Z3012 57)⟩,⟨⟨Z977,Z4076,Z977,Z977⟩,Z1561,(R Z2460 u64 64),Z3254⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3508,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1181,(R u70 Z1935 70),(R Z2747 u125 125)⟩,⟨⟨(R u6 Z642 6),Z3759,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1368,Z2236,(R Z2858 u115 115)⟩,⟨⟨(R u65 Z828 65),Z4021,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1454,Z2365,Z3096⟩,⟨⟨Z1002,(R (R Z4096 u51 51) u115 115),Z1002,Z1002⟩,Z1581,Z2481,Z3298⟩⟩,⟨⟨⟨(R (R Z526 u67 67) u107 107),Z3566,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,(R Z1213 u72 72),(R u71 Z2004 71),Z2765⟩,⟨⟨(R u7 Z691 7),Z3806,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1384,Z2280,Z2890⟩,⟨⟨Z875,Z4040,Z875,Z875⟩,(R u94 Z1516 94),Z2385,(R u57 Z3123 57)⟩,⟨⟨(R Z1053 u69 69),Z4133,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u94 Z1616 94),(R (R (R Z2565 u34 34) u49 49) u58 58),Z3315⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2449881 ok2449881)
