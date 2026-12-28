import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s1835083 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 106115691372703) (lf 958515) (lf 141841429446674)) (node (lf 12684861589) (lf 5436448837) (lf 3408153) (lf 12684861589)) (node (lf 89464347826477860678582280) (lf 794717) (lf 3490145) (lf 89464347826477860678582280)) (node (lf 1499191) (lf 57731139051561) (lf 105565196386356) (lf 1499191))) (node (node (lf 1695919) (lf 9445602264933595545776) (lf 17181769912) (lf 1695919)) (node (lf 53328528777241) (lf 16040845519) (lf 3506473) (lf 53328528777241)) (node (lf 12685025453) (lf 1843297) (lf 3506539) (lf 12685025453)) (node (lf 35737953542185) (lf 15638012073) (lf 131954281152576) (lf 35737953542185))) (node (node (lf 10182836931263069331474) (lf 125908377182403) (lf 2105585) (lf 10182836931263069331474)) (node (lf 29140078370853) (lf 102762974726248130400632900) (lf 3391803) (lf 29140078370853)) (node (lf 16040452263) (lf 811075) (lf 3187075) (lf 16040452263)) (node (lf 12953526425) (lf 131957301805228) (lf 125359358771296) (lf 12953526425))) (node (node (lf 84628054252200188107210760) (lf 44535120437257) (lf 3482023) (lf 84628054252200188107210760)) (node (lf 56628540153895) (lf 15101272265) (lf 3424585) (lf 56628540153895)) (node (lf 434227) (lf 108203214755541699262988326) (lf 1245208) (lf 434227)) (node (lf 4362575901) (lf 1974385) (lf 4362575901) (lf 4362575901)))) (node (node (node (lf 13020446866) (lf 12819292335) (lf 811059) (lf 13020446866)) (node (lf 2080595991) (lf 14832738501) (lf 3178785) (lf 2080595991)) (node (lf 128104984289447) (lf 761933) (lf 3391845) (lf 128104984289447)) (node (lf 93696104703966975552176150) (lf 128108608659657) (lf 125356405981236) (lf 93696104703966975552176150))) (node (node (lf 3422724115) (lf 5033730115) (lf 208914994790492) (lf 3422724115)) (node (lf 1008894837821505688) (lf 62128917192783) (lf 3211569) (lf 1008894837821505688)) (node (lf 15906349229) (lf 12986944728738600517664) (lf 3441009) (lf 15906349229)) (node (lf 106115288719541) (lf 1630363545496207402) (lf 125357748158536) (lf 106115288719541))) (node (node (lf 117108525703317) (lf 1630279) (lf 17248952545) (lf 117108525703317)) (node (lf 10773132750418941878306) (lf 120960776315076) (lf 3350935) (lf 10773132750418941878306)) (node (lf 62125695688745) (lf 107598678076773038304280612) (lf 3416479) (lf 62125695688745)) (node (lf 4228210715) (lf 7584210991) (lf 131956697071716) (lf 4228210715))) (node (node (lf 119307280490633) (lf 119310502125765) (lf 3178765) (lf 119307280490633)) (node (lf 10847144907794660253730) (lf 6376104011) (lf 3178833) (lf 10847144907794660253730)) (node (lf 3691405347) (lf 130857454854310) (lf 131951596797976) (lf 3691405347)) (node (lf 105565801316524) (lf 13577312605488510992464) (lf 105565801316524) (lf 105565801316524)))) (node (node (node (lf 147339658756124) (lf 11806208975238779568176) (lf 958549) (lf 147339658756124)) (node (lf 10805829783) (lf 5436465227) (lf 3309861) (lf 10805829783)) (node (lf 368683) (lf 6241820749) (lf 3359079) (lf 368683)) (node (lf 855785096552431766) (lf 132506789404841) (lf 116560447045686) (lf 855785096552431766))) (node (node (lf 1220629) (lf 46734143692867) (lf 1711431637323710524) (lf 1220629)) (node (lf 3422871587) (lf 1008921229322191048) (lf 3506485) (lf 3422871587)) (node (lf 4228243499) (lf 123710025179345) (lf 3359091) (lf 4228243499)) (node (lf 12953526455) (lf 925805) (lf 123159530176596) (lf 12953526455))) (node (node (lf 30238247673875) (lf 1468229558850871362) (lf 3187075) (lf 30238247673875)) (node (lf 125905424130211) (lf 1777753) (lf 3473729) (lf 125905424130211)) (node (lf 62126769446953) (lf 127558718357668) (lf 3539325) (lf 62126769446953)) (node (lf 4362575925) (lf 7449927727) (lf 4362575925) (lf 4362575925))) (node (node (lf 253979) (lf 8560262138234951729288) (lf 3293453) (lf 253979)) (node (lf 127005875364007) (lf 6376022091) (lf 3473749) (lf 127005875364007)) (node (lf 93091568025198314593337380) (lf 62129454243941) (lf 109962437656616) (lf 93091568025198314593337380)) (node (lf 4362592311) (lf 13577312604388730732592) (lf 4362592311) (lf 4362592311)))) (node (node (node (lf 13691617436) (lf 11806208974138999439392) (lf 7852433461) (lf 13691617436)) (node (lf 35736342749209) (lf 7449862223) (lf 3375401) (lf 35736342749209)) (node (lf 1417261) (lf 1826911) (lf 3539303) (lf 1417261)) (node (lf 31339772813337) (lf 15638241481) (lf 1572928) (lf 31339772813337))) (node (node (lf 29139004497941) (lf 55531042054213) (lf 2105535) (lf 29139004497941)) (node (lf 1351717) (lf 5704933395) (lf 3424567) (lf 1351717)) (node (lf 91277957943850287122169894) (lf 827491) (lf 3506547) (lf 91277957943850287122169894)) (node (lf 101716973658265) (lf 7584194605) (lf 1835104) (lf 101716973658265))) (node (node (lf 100615985504407) (lf 113263121064130) (lf 3293443) (lf 100615985504407)) (node (lf 810742502202319010) (lf 53332287234073) (lf 3342661) (lf 810742502202319010)) (node (lf 864788446912544936) (lf 61029808136231) (lf 100065759117336) (lf 864788446912544936)) (node (lf 499765) (lf 16175194319) (lf 499765) (lf 499765))) (node (node (lf 2214830101) (lf 647243) (lf 3293455) (lf 2214830101)) (node (lf 1384489) (lf 1558297154291384346) (lf 3318163) (lf 1384489)) (node (lf 103366442524836) (lf 62129454243881) (lf 125355600674856) (lf 103366442524836)) (node (lf 4228309039) (lf 9445818464106941382832) (lf 4228309039) (lf 4228309039))))) (node (node (node (node (lf 1335443) (lf 12953575607) (lf 974947) (lf 1335443)) (node (lf 14832345237) (lf 6241755205) (lf 3424537) (lf 14832345237)) (node (lf 89464347826477860678565896) (lf 6510321693) (lf 3514795) (lf 89464347826477860678565896)) (node (lf 65425170178103) (lf 62129453998121) (lf 109963242962996) (lf 65425170178103))) (node (node (lf 13825851550) (lf 9445602264933595545760) (lf 17181638840) (lf 13825851550)) (node (lf 53330676293661) (lf 1712209) (lf 3522857) (lf 53330676293661)) (node (lf 15906250925) (lf 53332690051153) (lf 3285391) (lf 15906250925)) (node (lf 35737953542169) (lf 8855486620552901755048) (lf 116561655005256) (lf 35737953542169))) (node (node (lf 10182981059645553156114) (lf 125908377215173) (lf 2105569) (lf 10182981059645553156114)) (node (lf 55528357437477) (lf 102762974726248130400632852) (lf 3440955) (lf 55528357437477)) (node (lf 16040583343) (lf 811043) (lf 3219847) (lf 16040583343)) (node (lf 12416524441) (lf 1957999) (lf 126458870415456) (lf 12416524441))) (node (node (lf 84628054252200188107194376) (lf 99135754527523827993837576) (lf 3514795) (lf 84628054252200188107194376)) (node (lf 56628540137507) (lf 15101272217) (lf 3457353) (lf 56628540137507)) (node (lf 3557187619) (lf 128108608413863) (lf 123155503644696) (lf 3557187619)) (node (lf 4094074909) (lf 62129856946225) (lf 4094074909) (lf 4094074909)))) (node (node (node (lf 40134926082057) (lf 12819292319) (lf 679987) (lf 40134926082057)) (node (lf 4228112407) (lf 15906480325) (lf 3391779) (lf 4228112407)) (node (lf 8560118005452542083208) (lf 761885) (lf 3424613) (lf 8560118005452542083208)) (node (lf 104465954168998) (lf 128108608659625) (lf 126455917625396) (lf 104465954168998))) (node (node (lf 1812127763) (lf 13356277955) (lf 208914994790460) (lf 1812127763)) (node (lf 1008911880453079196) (lf 62128917192781) (lf 3375413) (lf 1008911880453079196)) (node (lf 3288719403) (lf 12986944728738600452128) (lf 3457393) (lf 3288719403)) (node (lf 101717107974313) (lf 1630363545496010794) (lf 126457259802696) (lf 101717107974313))) (node (node (lf 117110136316053) (lf 56629748359235) (lf 17248952513) (lf 117110136316053)) (node (lf 10773348923201055662114) (lf 120960776315028) (lf 3375425) (lf 10773348923201055662114)) (node (lf 62126769446959) (lf 107598678058756990325784612) (lf 3441021) (lf 62126769446959)) (node (lf 1414164371881738282) (lf 62129856897103) (lf 131956831289446) (lf 1414164371881738282))) (node (node (lf 7969822186296669536392) (lf 119311039013063) (lf 3195149) (lf 7969822186296669536392)) (node (lf 127005875314855) (lf 6376103963) (lf 3375445) (lf 127005875314855)) (node (lf 3691405331) (lf 127558852591782) (lf 98967321215016) (lf 3691405331)) (node (lf 105565801316508) (lf 13577312605488510992432) (lf 105565801316508) (lf 105565801316508)))) (node (node (node (lf 1417373) (lf 11806208975238779568160) (lf 958517) (lf 1417373)) (node (lf 12819095703) (lf 5436465223) (lf 3162407) (lf 12819095703)) (node (lf 3154468899) (lf 123160135106764) (lf 3408231) (lf 3154468899)) (node (lf 1515577) (lf 15638257865) (lf 1490998) (lf 1515577))) (node (node (lf 46730922074131) (lf 55531042021443) (lf 1711431637323710524) (lf 46730922074131)) (node (lf 3422904355) (lf 1080987069898670284) (lf 3522869) (lf 3422904355)) (node (lf 4228243495) (lf 123710025179297) (lf 3391859) (lf 4228243495)) (node (lf 12416639145) (lf 893029) (lf 125358553464916) (lf 12416639145))) (node (node (lf 30238650343447) (lf 127007083520195) (lf 3195139) (lf 30238650343447)) (node (lf 125906229436579) (lf 53332287332425) (lf 3522881) (lf 125906229436579)) (node (lf 11215908654132681343016) (lf 129757741613220) (lf 3383707) (lf 11215908654132681343016)) (node (lf 532541) (lf 16175194343) (lf 532541) (lf 532541))) (node (node (lf 221203) (lf 8560262142083443753096) (lf 3162383) (lf 221203)) (node (lf 819750800968704162) (lf 6376022043) (lf 3490133) (lf 819750800968704162)) (node (lf 93091568025198314593337364) (lf 57731273498697) (lf 116559507521576) (lf 93091568025198314593337364)) (node (lf 4362592303) (lf 132507192074417) (lf 4362592303) (lf 4362592303)))) (node (node (node (lf 148439304618014) (lf 106115691389105) (lf 7986798647) (lf 148439304618014)) (node (lf 53328528793625) (lf 14027448519) (lf 3408169) (lf 53328528793625)) (node (lf 3020251173) (lf 6510338127) (lf 3359083) (lf 3020251173)) (node (lf 35737953558569) (lf 15638241449) (lf 123158187999296) (lf 35737953558569))) (node (node (lf 46731190542357) (lf 55531042086981) (lf 17248936127) (lf 46731190542357)) (node (lf 29139809902627) (lf 680003) (lf 3473719) (lf 29139809902627)) (node (lf 11879702695) (lf 843875) (lf 3539315) (lf 11879702695)) (node (lf 12416622761) (lf 7315693645) (lf 1867876) (lf 12416622761))) (node (node (lf 86871620378770) (lf 1646665) (lf 3326211) (lf 86871620378770)) (node (lf 1026915284316102818) (lf 15101272277) (lf 3227975) (lf 1026915284316102818)) (node (lf 1080961229026328744) (lf 108203214782563847118798918) (lf 105563317338136) (lf 1080961229026328744)) (node (lf 499741) (lf 16040911055) (lf 499741) (lf 499741))) (node (node (lf 85837127663781805736280084) (lf 614467) (lf 3178773) (lf 85837127663781805736280084)) (node (lf 57727649128485) (lf 1558296054108602394) (lf 3408225) (lf 57727649128485)) (node (lf 103366442524820) (lf 57731273269289) (lf 126455112319016) (lf 103366442524820)) (node (lf 4228309023) (lf 974965) (lf 4228309023) (lf 4228309023))))) (node (node (node (node (lf 1597587) (lf 12953575599) (lf 974931) (lf 1597587)) (node (lf 14832607389) (lf 14027432133) (lf 3490077) (lf 14832607389)) (node (lf 101716168335525) (lf 6241820749) (lf 3539297) (lf 101716168335525)) (node (lf 93696104730989123407855654) (lf 132506789404901) (lf 1474612) (lf 93696104730989123407855654))) (node (node (lf 1543675923) (lf 9445602264933327044768) (lf 15571026104) (lf 1543675923)) (node (lf 53330676293657) (lf 53331750412361) (lf 3457327) (lf 53330676293657)) (node (lf 12684992677) (lf 53332689952801) (lf 3375473) (lf 12684992677)) (node (lf 31339638497305) (lf 7449698347) (lf 1638472) (lf 31339638497305))) (node (node (lf 117108257235091) (lf 125908377247941) (lf 2105537) (lf 117108257235091)) (node (lf 55528894308389) (lf 102762974708232082422267924) (lf 3522875) (lf 55528894308389)) (node (lf 1450033) (lf 1876069) (lf 3375485) (lf 1450033)) (node (lf 7084382990303170461848) (lf 7584211047) (lf 131956428636256) (lf 7084382990303170461848))) (node (node (lf 88520954929301) (lf 99135754527527676485877768) (lf 3547567) (lf 88520954929301)) (node (lf 56628540203047) (lf 14564270233) (lf 3490121) (lf 56628540203047)) (node (lf 3557187603) (lf 131407143297191) (lf 125354526933016) (lf 3557187603)) (node (lf 106115557138605) (lf 62129856913489) (lf 106115557138605) (lf 106115557138605)))) (node (node (node (lf 13423018121) (lf 864796144030826654) (lf 13651122103079349665842) (lf 13423018121)) (node (lf 6375858207) (lf 15906611405) (lf 3178789) (lf 6375858207)) (node (lf 8560118009301034123400) (lf 6510321749) (lf 3457381) (lf 8560118009301034123400)) (node (lf 104465954168982) (lf 16175145191) (lf 131953475846196) (lf 104465954168982))) (node (node (lf 3422773267) (lf 111063963566275) (lf 208914994659388) (lf 3422773267)) (node (lf 2617548835) (lf 62128917192777) (lf 3424565) (lf 2617548835)) (node (lf 7449485359) (lf 12986944728738332016672) (lf 3482023) (lf 7449485359)) (node (lf 101717107974297) (lf 1941613) (lf 131954818023496) (lf 101717107974297))) (node (node (lf 117110136348821) (lf 56630151028807) (lf 17248821441) (lf 117110136348821)) (node (lf 10773348927599102173218) (lf 118761551593620) (lf 3408193) (lf 10773348927599102173218)) (node (lf 62125695672361) (lf 129757943210180) (lf 3473789) (lf 62125695672361)) (node (lf 1414164371881738266) (lf 62129856897071) (lf 1414164371881738266) (lf 1414164371881738266))) (node (node (lf 7969822190145161560200) (lf 119310502109321) (lf 3244301) (lf 7969822190145161560200)) (node (lf 127005338427555) (lf 6241804363) (lf 3391829) (lf 127005338427555)) (node (lf 1482805) (lf 1071984270166769830) (lf 100066832859176) (lf 1482805)) (node (lf 105565801250972) (lf 13577312605488510795824) (lf 105565801250972) (lf 105565801250972)))) (node (node (node (lf 1679517) (lf 11806208975238779502624) (lf 7852564565) (lf 1679517)) (node (lf 14966579351) (lf 6376005711) (lf 3227943) (lf 14966579351)) (node (lf 385067) (lf 123160135106716) (lf 3424615) (lf 385067)) (node (lf 35737953558581) (lf 15638257833) (lf 109964048269376) (lf 35737953558581))) (node (node (lf 46731190509587) (lf 46734412161093) (lf 2105583) (lf 46731190509587)) (node (lf 87650737709102135901454371) (lf 696403) (lf 3359031) (lf 87650737709102135901454371)) (node (lf 7449468967) (lf 141302345490641) (lf 3424627) (lf 7449468967)) (node (lf 12416639129) (lf 7315693645) (lf 126458065109076) (lf 12416639129))) (node (node (lf 1252030385236402194) (lf 127007486189767) (lf 3219847) (lf 1252030385236402194)) (node (lf 125906229469349) (lf 53332287332377) (lf 3547567) (lf 125906229469349)) (node (lf 11216124835161333678124) (lf 1892455) (lf 92369177608216) (lf 11216124835161333678124)) (node (lf 4094074925) (lf 132507192058063) (lf 4094074925) (lf 4094074925))) (node (node (lf 2214830107) (lf 1663051) (lf 3211535) (lf 2214830107)) (node (lf 1035923583082487970) (lf 6375956507) (lf 3359067) (lf 1035923583082487970)) (node (lf 93091568025196665124454420) (lf 57731273498665) (lf 1376296) (lf 93091568025196665124454420)) (node (lf 35738356211759) (lf 9445818464107210014928) (lf 35738356211759) (lf 35738356211759)))) (node (node (node (lf 1433759) (lf 141300197728417) (lf 17248755897) (lf 1433759)) (node (lf 53330676293663) (lf 14966972615) (lf 3424553) (lf 53330676293663)) (node (lf 3288703013) (lf 6510338079) (lf 3391851) (lf 3288703013)) (node (lf 35737953558553) (lf 16175145161) (lf 125357211287616) (lf 35737953558553))) (node (node (lf 46732801155093) (lf 11953940561512800755778) (lf 1958111) (lf 46732801155093)) (node (lf 55528088969251) (lf 679955) (lf 3522871) (lf 55528088969251)) (node (lf 16040468655) (lf 6913024067) (lf 3252619) (lf 16040468655)) (node (lf 12416622745) (lf 131957302001868) (lf 1884262) (lf 12416622745))) (node (node (lf 100066162565266) (lf 40136939708425) (lf 3416479) (lf 100066162565266)) (node (lf 1368103) (lf 14564368585) (lf 3342663) (lf 1368103)) (node (lf 1080969475564880044) (lf 108203214782563847118798886) (lf 109961363914776) (lf 1080969475564880044)) (node (lf 4362575925) (lf 16040911023) (lf 4362575925) (lf 4362575925))) (node (node (lf 10805813397) (lf 5436448843) (lf 3277077) (lf 10805813397)) (node (lf 89464347790445215167578120) (lf 1558297153620230170) (lf 3440993) (lf 89464347790445215167578120)) (node (lf 101167217803412) (lf 62129454227529) (lf 131952670539816) (lf 101167217803412)) (node (lf 11732417495893667069982) (lf 958563) (lf 11732417495893667069982) (lf 11732417495893667069982))))) (node (node (node (node (lf 1597603) (lf 12953575583) (lf 811091) (lf 1597603)) (node (lf 2214846491) (lf 15906513101) (lf 3440927) (lf 2214846491)) (node (lf 101716705222823) (lf 761941) (lf 3375461) (lf 101716705222823)) (node (lf 93696104730989123407855638) (lf 15638257893) (lf 123157382692916) (lf 93696104730989123407855638))) (node (node (lf 1812111379) (lf 4765294659) (lf 140753059381432) (lf 1812111379)) (node (lf 10625612834976808796184) (lf 62127843434569) (lf 3178801) (lf 10625612834976808796184)) (node (lf 15906218149) (lf 12986944728738600517712) (lf 3408241) (lf 15906218149)) (node (lf 35737953443865) (lf 1630363545496207434) (lf 123158724870216) (lf 35737953443865))) (node (node (lf 117110136283283) (lf 954875284611965122) (lf 17248952513) (lf 117110136283283)) (node (lf 55528894341157) (lf 119311307415701) (lf 3309887) (lf 55528894341157)) (node (lf 35737416622121) (lf 107598678076773038304280644) (lf 3391869) (lf 35737416622121)) (node (lf 4094058523) (lf 7584211023) (lf 126459138850916) (lf 4094058523))) (node (node (lf 119307280507017) (lf 99135754527527676485861384) (lf 3383707) (lf 119307280507017)) (node (lf 10846928735012546469922) (lf 1008925627771322520) (lf 3539273) (lf 10846928735012546469922)) (node (lf 450611) (lf 130857454854342) (lf 126454038577176) (lf 450611)) (node (lf 106115557138589) (lf 62129856716849) (lf 106115557138589) (lf 106115557138589)))) (node (node (node (lf 13423149193) (lf 1581121) (lf 958565) (lf 13423149193)) (node (lf 86441664369572614550798358) (lf 8707854109071898132676) (lf 3227941) (lf 86441664369572614550798358)) (node (lf 8560118009301034107016) (lf 53332555767837) (lf 3506533) (lf 8560118009301034107016)) (node (lf 101167352037526) (lf 132506789404873) (lf 109963377180726) (lf 101167352037526))) (node (node (lf 10134659219) (lf 1613893) (lf 208914457788476) (lf 10134659219)) (node (lf 2885984291) (lf 12396644407632502292552) (lf 3473717) (lf 2885984291)) (node (lf 3154468903) (lf 12986944727638820388896) (lf 3506545) (lf 3154468903)) (node (lf 12416639157) (lf 7584194661) (lf 1736788) (lf 12416639157))) (node (node (lf 954848893111279762) (lf 1468216364308684866) (lf 3162371) (lf 954848893111279762)) (node (lf 10773348927599370608674) (lf 990910679573102740) (lf 3440961) (lf 10773348927599370608674)) (node (lf 62126769446957) (lf 129757943210148) (lf 3506557) (lf 62126769446957)) (node (lf 1548349) (lf 7449927759) (lf 1548349) (lf 1548349))) (node (node (lf 237595) (lf 128106595131529) (lf 3260685) (lf 237595)) (node (lf 127005875298467) (lf 6241738779) (lf 3424597) (lf 127005875298467)) (node (lf 93089501971846011145191444) (lf 1908841) (lf 105564391079976) (lf 93089501971846011145191444)) (node (lf 1564735) (lf 13577312605488242360368) (lf 1564735) (lf 1564735)))) (node (node (node (lf 1679533) (lf 11806208975238511067168) (lf 7852564533) (lf 1679533)) (node (lf 1318945) (lf 7449747535) (lf 3309863) (lf 1318945)) (node (lf 352291) (lf 123160135041180) (lf 3457383) (lf 352291)) (node (lf 31339772813353) (lf 16175145189) (lf 116561118134336) (lf 31339772813353))) (node (node (lf 46732801122323) (lf 55530505183301) (lf 2105567) (lf 46732801122323)) (node (lf 11208532131) (lf 5704933443) (lf 3408183) (lf 11208532131)) (node (lf 7449600047) (lf 6913040483) (lf 3473779) (lf 7449600047)) (node (lf 12953526453) (lf 7584194661) (lf 131955623329876) (lf 12953526453))) (node (node (lf 100615582834835) (lf 127007486173379) (lf 3227907) (lf 100615582834835)) (node (lf 125906229502117) (lf 48933972287513) (lf 3178821) (lf 125906229502117)) (node (lf 132504104607919) (lf 65428391780423) (lf 98966247473176) (lf 132504104607919)) (node (lf 4094074909) (lf 132507192058031) (lf 4094074909) (lf 4094074909))) (node (node (lf 1946378261) (lf 630859) (lf 3244303) (lf 1946378261)) (node (lf 1035927981531652258) (lf 1558297154291384394) (lf 3391835) (lf 1035927981531652258)) (node (lf 93091568025198314593222676) (lf 62129454243913) (lf 123156577386536) (lf 93091568025198314593222676)) (node (lf 35738356211743) (lf 9445818464107210014896) (lf 35738356211743) (lf 35738356211743)))) (node (node (node (lf 1695903) (lf 7121298999747529801888) (lf 17181769944) (lf 1695903)) (node (lf 35736342732825) (lf 16040714439) (lf 3457321) (lf 35736342732825)) (node (lf 11879686309) (lf 123160269275294) (lf 3457387) (lf 11879686309)) (node (lf 31339772715033) (lf 16175145129) (lf 126456722931776) (lf 31339772715033))) (node (node (lf 46732801187861) (lf 117111747289283) (lf 140753462083774) (lf 46732801187861)) (node (lf 55528894275619) (lf 1744981) (lf 3359035) (lf 55528894275619)) (node (lf 12819226791) (lf 6913024035) (lf 3449251) (lf 12819226791)) (node (lf 12953526441) (lf 131957302001836) (lf 1966192) (lf 12953526441))) (node (node (lf 1253401) (lf 48933703852101) (lf 3449251) (lf 1253401)) (node (lf 56628003282983) (lf 14564368537) (lf 3408201) (lf 56628003282983)) (node (lf 3691421747) (lf 108202919607636519910162470) (lf 116558433779736) (lf 3691421747)) (node (lf 4362575917) (lf 1080995317645164718) (lf 4362575917) (lf 4362575917))) (node (node (lf 12684894365) (lf 5167996997) (lf 3227927) (lf 12684894365)) (node (lf 89464347826474012186542088) (lf 6510321749) (lf 3473761) (lf 89464347826474012186542088)) (node (lf 846777897163456660) (lf 62129454227497) (lf 100067638165556) (lf 846777897163456660)) (node (lf 106115691372719) (lf 958547) (lf 106115691372719) (lf 106115691372719))))))
set_option maxRecDepth 524288 in
private def p1835083 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xe3421046c185be1afe0da84228d7b01cc2ed46b985be1ae22f2c393083d13660a884d4800308f400084d883d7122c2f281eb07511aee0da842088ff11fc23b46b98382108a26ec00109b9122611d82c0814f1224053452383a2148a0c2c167030908460f881d304210aae15582a908e91ade2df85bd078a0ea2322c04d03ce05ea2b4c5690ace1a7c2ae4553878a0e9a2a4c339068d15061d883b30b9114fe04a805a8a7b14f42b6819d0aa914f60d3819b0ab114ee18085b88a73020c18b82c881070b3404182c88a67000c29945378ce210a41db85888a6b07641db85350c5610aa29ac0c50be514ce02380db82fa05ec09280da8a630b74296c3930849148e0b081a1018a05c2281c1f10336084227cc2dd09ef0e6421244d58836135227ac0a5034e086226ac16703e2066c0708185096a0842257c375095d132620a864480031324000401b89f2006a22cc4f908b1116e291845a88af14f422b448f8a7a123a23fc53d08fd124e2a0849288f314fc23c44c58a9214ca05ac549016913062a484f6894b1524260446f8aa611ba245c55309e9121e26a84c480f7140c03d41398a5a04e2206c53b0819121629c840c88f314d4206446f8a621032236c537081904e62528138816b122c05a408f890e023a03dc48500f5006e23c801a802311b4008445b88de0042000c45b0001116622c800088af115c000428d851a0062344c3b70d1112be20b84ae8a1b1054286464586e619122eac40f0ba91ad6209852a8a87103c2a146b38736183a338c4130ce117ce20985f28d630e6c21246af814a068c109451f8a5a147a356c0dd04920daa256c53f095914762a4851c88e711cc00d4135826e04d40c2452b8072078c0b94471802213e423844a9876210aa22ac52b0a5a13fa229c4530001054e0a9801108aa12a2355c3010851038e20d80e3067e0d72354c39b084114961f485118a4a1442110c225044201fc05446a787d610ac1dfc5470a4d0ef61de8017077d1a96075818a8d470dfc32c46a18882107a34fc2ad078a0ddc1d883e8809f05f40bc8081009d1a7614382b08c8b0cdc322469b83361a660b381f103091a5e1cf86328c870ad416986428a6714cc206466585a60ad432b44af818a12bc33244738a8211ca257c4af02e11a560b081708a1b0b04286834a8d270ecc214469182a20fc2347c371068d1a3620883b704721a2e2148629058113be29f84ee8d13103c1be842908bf117c1a4450b8a7e142a241c53f09051a1e22284228d0b112c30d44e18a7e138225ec4d509791a0e1c383688d030774209842c8cff14b4295467d81aa0e2c1a8467b875e0ce41a4447788ee006a280c5030a0119e61d884288cef179c1d4467581720d22339c1b1044919c60ec842c8967154425981708a4b154c292466f809601b2336c329085a19ae2a384fa8cd30f1419d835a8ccf057c0b8446388c61402332c417018a17ba2fcc5f90035198e16a8661814a0ca232fc0e106b9197616982ad064d1176070840d06ba117429944b98a7e12e228ac53f0a29118e32884630a5d196e0a881008cb305441f5465784720b02319c1bb0841134e052863288cb1194269445f88be142a32ac1af02f1194e15683e88ca30ab41f8464f846e0d1a326c1f1030d150e1d9842a876b0ed411d834688a7150c229447588ea006a234c4690021192e01e82c288a308e41a3444f88a2113a324c54f09e60b0a323c03d02e5191611c8643868e143416041eb8222045c17c82f700de01cc13d82770bb507a60f5801303d10a161438285069919061eb80ed06d1146e28d86410ae20dfc2d4464187060df42bc45ad87ae0fe22bdc5bb06e216f228dc5c90b5a0e042be446788ce16ac1c0857a88cf0dcc1ba857085e310c42a284670a3614c41d382f1081918fe1e983668c7b0e3c1b444e38a5a138a31dc125003103f606e80fc8c7306f4210463782a2040a31ac1d9039918ce156832c89db13b42a484fa8c6306bc21244a388ca128a24ec53f093918be315842c8c5b090c1a6460984061822315c45f095918a622f84ee8c4f0cdc1ad462581d60da2311c29f07f1188609f80228c3f0e3420f461d835e108a30dc1b7084514262a485088c33175c24c44cb873a107a25ac4b50aa6132a30bc3a10c0518561228018893f074c216446188c2127a309c40d0956154c2984611872a183e0df84208a8f15242a3460d889a107a305c1b70841117622e85128c1306a40c644b388ca12ca279c46309e51436286852d09e1181e2798503096118162a484ec8c0706ec21244af8bc212ba300c3010859125629e849482ef06c4210416f82de10040bb44bf88ce12fa250c4e5094117fe1c3841e89cb118c27245fd85ba107a2fdc1b7089610822fcc47709b714f426d45f7835e063a2fac449083d17ce0b081d902e117c62a985108bdf0cdc1a445ed88860b8c21141e583ca00622f5c351069e0a2c1234143853e050a2f4c339075e0ea22f3c5450bcb154c28d41438286008a2e9c4130ba5145e29685168bc7038c07285cf8b9e00022f0c4610a1917660708184818f000406385d888eb11d4235c01108ab115423545df878a0d72227c44f0001177601b803f0bb700042ecc011089e150423445d78aa612d22eac3b70ba7077421545d18472169a2e7c01b08a6150c23a45cd88ea006a22fc45f0a95) (ReplayFast.packedGroup 6 0x34606885ea83fb023414c801b8036131c0fe448780de1af2202c40507f6195a1c4c3890105061e18a83af030d111e0ec876307eb121c0e6439185fe192a12ac3db04a90bf61e98390846308c417e42b784ea08b2100c20103fe008a0f3c3f907ea048c0ac415d87a6111c21f411f82a21a9a02ac02500a9029e0e980a7099a151c300410d821a042c08f815c82b7047c0ad412f85360962056c0ad025e046c15b41e583ce079215bc0e9056e032a3c1c3a105ba06cc212478185ba0e74350477f81e2062a3bec1510ded184e2918417066e184a363c3690d8e0daa3bdc2db089a108a3bcc3390a860ecc33b436d881e104c2c4425584aa0db23bbc3d30c7a0d9c12a86208eeb01fc384474f86721d3a39cc0d50e0a0d4414587388ee7049404281ec8e8f1cbc3a9418f831e0dac3a3836889270efc1f442a5849a0a9413242c9828203ca093c1af02f5020e12182c9069a0d44041812686c303841bd8360800b001402d42b7892612320edc20b0412008a095c459092101ee0788368806b0c34349854d0a3e17a42a2848b0cfe152c285854f07660ce43a2834907d20fac11980af02360aa409582ab0b9a0adc2298073006a0c0c0ed832500f51dc60b3857e8c9b0654326476f8de610a23b6c19d03e2029a3aec75d0b691a3e19b868e8ebb162c2e1859f0816159a370c301060e16c2334c6e10cd113b616a80a509da192a3a3c093028519ee0a0802288bb0de422e437386e61d1a205c419081517be1b885ee862b105c33d43138626005418a42fd856a0bf222ec41b08b9193e1db864e8e8b103c3a2437d86fa1d72303c1610c0d102620b84088e7b0ce439e41e38342078a11dc413047517be20785ee8c97106432546ef88321bba349c40f0d25114619c84508e53104439441d78832075a291c4170a451dae0da86f0809f000c069804e8ccf104c0ee81950ccd040e00581a702051da631c82e68ea3013c3a880030e651d9e1cb85fa8ecb074c28141b9837205f23b1c41303b210aa364c44b0d911d8622286b88e8f0cdc3a3475f82be06223aec40f04720c343a2463d87a618f230cc1890c3203fa205c1a308151d6e20783b30672150c1a481cf017205e23acc2e9074d1d5e20981dd02be05ca11ac411062208d4160414f8296053a3aac387084118de1c1800b034e18da3a9c1d308550a6614a829907d11d460be802f009d1d3e1d983488e8b0edc3a2468b8762104434542138e5e084a3a6c30d0cf1114620a837d08a11d2e208869f061a149c3a4c5470cf11d1e1868239081e1d161a385e10a9a10a2257c197095d1d0e02582ca8e830e7c39fc1b308411cf61d783a68e67063c399818c8e7305f40bc80810e711cee0be8179069e0d44040828b0e7304a400c46f5872a180a327c40f0d4d11461d7845088af0aec22b4535881e14d21ddc40f0776193a308c4450c210c3e051830f065111d62de841b0de9053e0a78474824304840ae45ef876e17ba37fc2950dfd08ee0ee8432818f08ec11980c68e6f030c05e85da8e6b0e7439a46fd889a1bf2315c62b0be51cd6170841e83c707440b084ae82df078c01c816e844b04ec112471d81220892205c30d0e3a102c3254733827e03d2398c41302a20774353472f8a8e1332396c2310bb51cae208830708591ca615a830705851c9e224861e8e4b05441f7c2ad07dd1c8e08d85da87230e441b447218122017238fc39508491c760ee8413007a0c340b984ad0a961a0238dc0c50d111c66225839d084d1c5e20983b90855181e15a803d0c0d11761e2833b08b90286050832e8e2b113430d471386d60f5c07947118216043c09d815c8e1f070c211450382a2140a055c06d00d6024405544ed89da0ca2386c3a108491bce2378544851b1bcc1094127824e0a32385c1bd0e13012c0bd440d897a1032383c1d309b11c1606a834e8e07103c0ee81a1018a10220c3c6a30a12149a04fc1e1013e0862099c187026607dc23944098a1612b41a4840902e11be637c8346818f02fc0634701835e062a303c41903b20c1c0b9860705851bfe04685cc8267061c09981888dcf112c373461585960b3404286148bbf0cec2ef46fd85b61b9237dc44d0dc9121e2438550890b13cc24246478346191a33dc37f018a19ea37cc5e108d90c1619d84c485fb0bf417b807300de0c142ed46d385b21b4a0aac10101fe04740aa46f7834e029410b46f581c20612374c6e90ce11bce232850486a702e41a946f185ca13da315c62b0ce11bbe0d28646877318ac0b9414d829a0ee41f546ed86de1092375c6710a5b19ac193452b85ca14b20eac1a50a5607542354303860601bc17c46d38016099436982668a57058429540a783a60294109407988e601e4053434b866e0dd41a546e98a9e140419446e7872e05da372c1b108451b8e16f85608593090c16446e18a2e11b215cc0a50aad0ade15b82b908a51b7e11783508dbb0b9436e4353845e0d4a36ec399083d07560ea80c10d2903ee1f480fb07d91b6e17285e48db30e5c21041d782c2075c01f81728daf002c13346d5855a0b64193464b85aa192a22bc2bd08ad1b4e11382508da30d441a6812701b10a1614282b08b97054427a45ab870e0e5c2d582ad0b951b3e11780b906a11b3607986cb800e02dc2f545ab870e0e642d546c98382109a363c29f04b11b161c383668d87)) (q (ReplayFast.packedGroup 6 0x964142c3d503cd094e220863d071a17ec3f08633083e1c4c129825706ca0b6c14285ad07a6079a40dc5010cc315842dc86610b310d961c6836507a60da21b2c63d071a18cc3f0871304a618e420f82e701e60d94198c13f0b5a0cc421f463d871a1f9c22087e1083e1c4c40d82dd05c218f240dc12f04b216b4079829e8c7b0e343f384410fc21c4c20f863905ce09ac2d680f30c7916b609e85ac8e271c4c1c2481983a610ba022c2df0089102605b86c686ff03141bf83b70811173e125824d0b9d132e22584ca902f0e54210418f872a063a04ac095063d1dd615a86e10585051e0a381f30ded19160db864480db01340de82df0eea01b23e3c75300ae152c2bc85710a161142382c7c70b6d0e2e1c58704902b0b442f287948f230e54319474d902a1d321c2c38506cd1e2e052855c8ba316c42e885c088670e1c21945c58b8a16c212ac0eb04a916361db858c8b9317242e085650af21e2c27a859c8bcf0e9c2f38790902b0ec42a6851f09b90a0e1418281064d027604e814e90271104361410d81d60432408c1a10aa914de0ee853684430b7c110480f8a1617ba406c37f0e89011602282cc9007185c3fec00d0ff9185e16e86168fcb0b741d0841e8bfb0e642fe43b988260ee22f5c20303620632123c259086503662f586d101b2005c123418f81d606cc0c786a4869b0eb41a685408cf706f4295462187b6095c1b34335889605da150c80308410a7614e82a106cd04f609e813b06d10cc61988335083d117e0e0852a828710cc310814306d1061e0c385be88670dac33d8366853f0da414f836a802b15043c3843308be005220cc7e5083117b60de85ec8ee30cec1d4465986f21962387c0070da10e8e171870f0746107a29bc15f032a0ee2110c1c30d6100562a080150b9107fe29b877082af055c0ff8220901716c42cd85630b0e074432345918b2e157c0ce85908ffb0e6c0dd87fc8b8b17042e284510b4d20260d9870c8d5306cc354480788960e7c30743b9877210b2402c41f1007070417346f183821bc23dec4410d2d0f0639784f4802b171c2ce857906f21ef2009c01500260f023f3c39b0fcd0fbe1bb83ee842f07742e541f583ea052c10b432382be11e211dc1dd0432133426885470cfe08ec19183ec9003052c1f547ff85ca1f661d087d88df7057c379433385ca0e742124225836e113437d820103160ccc11280228ffb035439d80f7821e042c09d80f68ff7152c3fcc5150eed1fde335865c8a230dc435185110cbd1c660df83a1084d1a761fc83f78d3a0fda2acc1c105ca1c6220cc1a30ab10ace0e186a8850f0e8439f4175873a0b943504173850e0aca008c41908d20044227848f006e05cc0ba81a10195177e1bc85de8f870f7403d472382ce1c8a015c41b005500d620880348eef1af43e1464f86e2193a334c6f10cd114de1b685368c8f1064323465f8836197a1dac40f0769177e20d85de81bf0cec06f436188360d821c7c38f0eed1a6e20d869a8feb0ad41c847e5841e1f923f9c29d04b11fc60b08419061a1fbe37986708fdb0f4407281a88f1303543c4453d8a7a166239dc0d30e751fae22284208fd3059c2c947e781aa06ec39d47e58fba06742ab47e3837a1bc2391c7530a8a12fc0e981f107ea072c01387228fc306bc21047df8886107a3eec1950332156a3edc7b90a95101e1be84070d191f660e184248faf0dd43a74485866e08e424247d588ce16ea0c3c5bb0b0a16640c385748fa70b9435f4485890a0b023e8c197034a15623e3c3b10f8d00ae0f8802a8f9f06dc34347cd81ea1c023e5c02f01b51be611c86f88f93124c21447c78ae6015c2cb47a3806205f2299c04b037a0b7c299479b83a619641df842e87eb059c0e9875303e20fd2327c14b079a193a2a9c5bd078a16fa00fc01f0f350f7e00f801d07bd137619d8552895f1e8c214842d076e074c2d043d982ce0764257420d803e00841ec820d087d01fe26e824e80fb01f403f817a8eb70584237464d82c216121adc1610b0d0a4e149835a8bc714242a3875a823f03143a7408984020632015c1670f3a1934044802b0bc5015e0e9811e8013015c00447c5855a16923e1c5750b7a164c07081a88b4716c415685a28f83103c2e447038e06152a33bc3b10cee12a23dfc1dd09511ef61e2811e8f770d742de47b989721ec23cac5a50f2a16ba34dc0e10d351ede3d2842c80b3016401147b588520ec424f85a08f670ec41f5452f89ca14ba3d8c5930b3207c43cf47af8f5e16423c5c78b0af100be01780088f5f07c42cb47718ce21632390c1610ee114ce03685330e4201aa3d6c1b702f51eae19c85ba8e630f1439847a9882616123d3c5a50b7216f43a585be835706ac0be41ad835a05f23d2c1d903a616023d1c49f0b3905fe0f2817e8f43103c2dd46f982ce1be2223c161088d1e7e2c984750ae91e760b081d103991e6e010820c8f33112c3724047808e00223cbc22b04b11e5616985b88bbf03842ef4793817219523c8c54108551e3e00a801703d91e362ce81dd0b111e2e0a8859c8e9f103c3a7463582c218d20d4c33b06b905e60d481788f1306ec0bc478786720cec2e347858b7216bc16a85608d7b164c20d85bc8c7f0e3431f466980da1ac40074657818a068407f464b8752147428940df81be0f441ae4601867619a2263c2b50581) (q (ReplayFast.packedGroup 6 0x15fa076c29f07ba008400e80ed048e10cc11586d087bb1b3414f4033860e00ca07ac2db04d216dc17082e305a2110c2d285af0ac2098c2de833b060e089407a85bf072e10840c986070b0a0ac43b387e10aea166435e8593028303841a540f585b609a417085a50b5e098c2de8307044a0b8c2b085b705a2110c1e283dd0b0a0ac40a0857508ba1c040d7804f01e90f761d88307007a1ca4277854b03b210c2131c2db0b5e0b842d285b705a20c1c13184070b7608e426384f109de17842a58451086216fc0ec83310b09098e171856105b616bc17085a505a2110c3aa83870326181c2c283310f2206dc0d785bf0aea16642c9826309a21d920a0c2db0b5e0b842d282690b6e110c0a085bf06621ef42de8575060e0cec1bd8225072e1f8435e87e908c5089616884070995050616d85af05c2169413485b7088605041ee8791087e15d418c838307620c1c02b8599036e1d542dd87ab08a207ac28341418b7a110c17085a505b616bc13483b105a20c1c26485bb056215d41bb85b7003a008402b859908ba1c041128141087d11763f4845d0b25125e17083a10fbd0fce1ca8624815702ac2c986fd066b0cd44038157871a112c0d88157040617ac0c5853f01ea10fc00183f30e3902ae2c982df036a1e642128333073e003c05585850b32101c2dd82df036a10941b784970ae9187e2d485710b2a125c2c14213842610b2306c73701fd174e22586c10ba60e7c022454985be187a295c1c50d85112610187008157012c16f86c100da11240554407876616ea14bc1dd0e550a060da852a843b0b4c20341f585b618320d6c297081e07d410c85cd03be11ac1408548824b06bc29883f905be1b040d6870b001e0494036866f003208743c74093835e024a31bc1af01de18da049c18b0bee024c0024637831617dc04980028c5b0e0c34845e585ba1792131c1a70016118413186cf0c6d17d61cb85f482e705cc31645d385be1b222e1c4410e8116ae16f8424892f1c0c2e940e9892e03a2288c3870b56170a122c269048910660b68418890b16dc2424171882605c2149c33705251056208874c87030cdc28842ff882a0bfa12ec38104b90d6e1ad880a8a6f104c29b46ad86f21cc2068c5b70d55001e00380d085130cec14445d988361762332c4150cc916d620d87ec80b7104c3df40038006016a1acc5b70b6a0d64382426b834e09aa352c76b0b4919263b685988b1f15b42c782ad0d21190e1df86508c77111437242cb87320b2a31cc5330b7d18be29e87b88bb707c405345338b2616f42ba87070b3109162db85af0c921aaa11fc7db086101ae2db855f0b2e029c2d8405d847e08b2022c04b037a003c03680450a660914384863b02f9011603581bd05be19bc048804500b906b602581ac80ef0be417b80770452176a06cc3870d7617fc15983870dba0b7c31c80d90d960a7a213c2e50726109a0b8c62f02e10bfe17f82390702190a259c04b01550fe616f81c30e3d041e1b4810707f110662e981dd083212ca32bc1b30d4919060d9871e8c67070c40b43a38ffe0e8a314c3970d41188e0d085d503ba0dfc2a540d1873603421fbc6e107ee1a022d6c36b0ab620442ab436b86d606940d1856e86d716040d3856a85af165c2ad859505ae0daa2b3c66b0e550dae2cb855b0c0e1602081c2ad02a20dac294849d09c2040a1c8c5670b860e442c5453f831a062c2d6853e8c27016c0a085ad800603d21a5c1f10109097620b84bb0a2e118425b8509066e03841b080c50cae09741a542c98b7616142cc8575059216f2236c7f50ac1118e23685170eed078e2c2857503c616620abc01d02ad01f6048807c8717118c18b4259814a067412c4123837603541c5810f024616b22dbc4110b5d16b606a8710881b1e2c2ca42b1873618ca06cc6d10842071436d82b101b2095c3cb436b87061c92196c3970fc10a3618b80a505d20cb212cc28d062d04be12c812f0c450b2e16e808280870184031802500850a7e14f836b0d8e1e5c38742a1870e0a842ff429386e20f2c14983e8810b059c20681848093012404282ca80d70b7c0de804b00d5138e22a8326862f0ab418b44cb899216ea242c4ef0f2a1dd42d743f78c521ca21f7c1af0e66007404987cc80fb01f4054403388220ad416b8729058208d401d80330e590f5e20a848484ab11140bb42178a7615842c285750d021cbc10b42098412082c12a8022879f0e6c3f54365855a0c043e4426387061184271865b0d5a098a1acc3c50b6d0d4e20783b70d55040e08183530dad0c5e05282d9065d0b260b0861283cf0b7426540178d3a005c0f3413d8b5a04f41eb83f684231d1c10842b18d8a0b241b5428984f20f3c1d3426b82a20ddc156800b014a0cbc27e84ff093a138433f865b04ca0d641f7415985120c5a0a1c3650632204c0dd81af06620e342fd84410d420f4c21f863f003e050c00e81e704d61a7400bc2b1002e05621b2c38d0bf6094c1988365102606f432086a105a21be640d854e8c831a4c2dd463d835e204a1b2c53b06630e3422487e10c660d94003833087ab16ec2ba85930b4a1eac20a83810df10cc6224838d07a60da419880f286cb0e34224841f05c218cc2fd863f050b09640978021050909a615a85ae84a7094c1e9838484a711041c6825301a60d443f38641000e17ec20f8269025e) (ReplayFast.packedGroup 6 0x1a3436f85ba813314ec2dc85a5037a16ac3ca80990b5e1a2c346822f0cfa16ea0d2c0790b7e154c1ff8269025b16942dc853b0b320ab41d886790a9a153c33f85010c5a0c5c2ba83f90ac103f61e180430aa601e409683f30f2a09a42db85bf0dc202642cd85a70b6215dc1d886790d1605441c1854b0a9a08bc2e8849d0cfe18b41a8836904c202e407e40998b32169437085b70aea05441c183b1013104b62d285b9008606940fb812d0ac107de03c8598825b0f0c2a983f30aea16fc16c82ad0aa6010c1e1800b034e0e0c1b383690492037409641a5836a16aa03cc04300f2040622288050fd501e62a986110086154c0d285bf00f207dc2dc81a502021582121c351016e1b42080c1b70326169422285ff05a20f0c1b480dd0d8a092415685750b0a0e0c005826509be139c2a384a302020f8c3b141f780861faa0d2c1c10b5501e62d285bf034a158c2b2855507920f1c19c83af00f106962d28575008606940508584834b146c2a983550b7e05b40fb85c105b20f241e3836d034907de2dc80c50b7e0c0419c8688834b07dc0d2423187620472096c2650942196a08ec7650e5e2062050c1b70fd5010e021820f0aa60e1c2a08395025a0dbc01582310afa15c42bc857706720d4c1be82ad060215342a785730d121d1433f85010ec208dc2aa811d05b20282118c553070e1eac09685a5008600ac2a983870a8204b411885bf078e0f2403c85c10ac6103c3b081c10dc216c42e885c5056a143c27982c105a21a1a03cc20f055a0c0412185650ec203442d9854b0a9e0b4c2778501064e0cbc394831d00f1090e18082ff0d1203142d787610dc61f3c2ab42318b7e0f1c1e4838704861e84118424380560b4416c87cf034b17040d2858684630d541b781f7044906960d28534844b00ac2dc41f780160ab418086790a96153c270850104ca1b5c36a822703ee09420b9c2db0e29010e0158553070e15041ca812d06de16fc02181730aee17042cd86230b0d05ce2ba830102e616742ca858106721c6a0b9c36d02a2187c04cc6430cf1010e2a983870a8204b41ca800f06de0f1c1e481730aee169c2e0859b0672010c2b1806d0dc217444064043872a15dc1c385c102da0dbc04c830706160c24042800b034e0ce4207854b0a9a142c241867f0e9e0d1c02186908133002c0d381510672203434982370472152c2a685510a16120c33f84650e9e1a4404f80438186097c22d846b08fa173404c804282e7003c0b985710af215bc180833906fa0d4c2b9854f00da140418b855482e71504180800f06aa05cc2ce859506720bfc1a982ad0b2e152c2a7806d09c214042ad86d50da607de18e85f882e705440b98225034e0e2c2d483530a9615342a8850b0cfe11943a786910efa13d404f80b90186073c155865503ee163a112c5650aba0d4c15683bf0c5905ce0a8800f037a01b4068854b0a9a142c277867f0d2219442d185a90e9e02e43ca87a30e5101b60de82df00da12ca0a9c2d904d5025601581b10406111421f853f031a008404a412d8726154a06bc17d01ae18540bd411d87d20fc408e812d02a504f6121839905ba09cc138829b02e500ce09e80168057110c019802b0bea1f7c112863b0e2a0e6c1b785ff0aa616fc2de85750b0a1ddc1d881d90826144c118845d0a3a0bb426e42318762161420987fb086108962218033005617fc2de8599005600cc3ef839b0aea00ac01987df07360dbc22185ff0bea16fc2a9815103c616143d9861d0ff214a20f1c3b10d5901be06285748057110c019802b0c3a164c01580330e2a166422180330056078c38a85ed0b761f7c21181bb032601bc2de8331081e101c2ba85bf02a20842037c36f0b3215d40e9840f03e2106c19b835502ce038423a8141096e12ec28484a508c216942b083bb039a0aec15e800b00de18320f1c02b088600cc38a861d0fbe108c0dd8735072618e2042c40f076e1d4a015c0850b7a110c0198423044a16ec01581bf0b0a164c01cc575080e0f62015c5850b760cdc11884430066108c0c987df06de08940f18085082e09741cf83a30056164c2df85610b32169415d81d1076e17542a587170832142c01c80bf07761c8a015c6bd0b7e164c2cc85a5082e0cdc22180330846064c131824d049611e4262834b098612dc0154263882e00cc3ef836f0c0109762dd8231044a021422180330846064c2d287b10b32164c12e85748463125c01987df073a110c21180f5832616ec07a8574844b021422185bb0066108c37281b3020b04142de41e38e4202142dd8033088605842c584230dca06cc082c3b303c5021604280330fbe0e542ba40858b7600cc22181050b0a00cc3938084820b064c21140f58b0a021629a85be8067098c019403d870e0f4c17e86c5020a1e5c1a8403385b60b8c16885af0ac200f42c980330b0a06643034033807a0b8c2b082db0b5e0b842d280f503de09a42db84430fd2164c35e85bd05a20c1c1eb85bb056215d4005837b033e03843cf8085096e12ec19f860508c200cc07f811d020100f62de82e30ac20b6c2d782e10b4a03d40f782690b6e0b4422182030b3200f43f0836f060e089435483970aea16fc2a981cb87621e6a01ec5850c9a00f40e88647095612c425f848b09e61e740e582c3058a0bac1778111022e08c2219c307093d0f763e88557033e)))) (q (q (ReplayFast.packedGroup 6 0x6042ba8599082607dc24085b905ba0b4418e831b014e1b8c2d281f300160142073c0570fc216dc37087b70a9613bc25686bb06b6161423685ae81b300a43a085930d2e015c2cc81f10842064c0e187a90b72029e05385608053015c07485750e7e015c06c803b01ce16642c986bd005103a606c85bd0b32074c02b80e90fc2164c26c85be81d316642df81e30b09036601d80e700ae166406c80350b26063c3f0818681b3015c210819306aa00ec073859901ee03642c985bf03e203a206cc59900ae03640c787e10b7e085c2dc40f780760ff402383a70a3e153429d881881d31d4c1fa82110a96153417a807302a2052c25c851f07560e9c08b84030682061422c80e8806b074c2dd840f06720fd417a85e6805316e42df8301063a16f419d8035068a107c16881030b6e16bc134824501ee1d2c20a876f005209dc13d8168806b16f43d085bb0af60e0401a83650aea16bc3f285a4820717f437182710b4903de2d782690d15039e1d885be80af16e42cc8301063a0c6c02b838d073a0e7c1cb85bd0b4a15d400787a10b760944203810506e6152c2a885af090612e4232806d0d36158416c800b028e014623f805080af16642dc830106de16fc02b85a5055a00ec07883b70b760e6c07340f189262062073c36f0aea010c0e5405786de0e641d087a10b7615d41db804300ad008e011815c81cb1f4c0d88255050e055c0c5818d07be184a011c205040e008c1c6863f071e0564310821b025d02d615686530a5e099a059c5bb06a616fa04fc1a70cc602cc04f86f703be11ac09b86fe81670f0421540b18eda12d434d4069838616aa003c00701aa0474044800d00d206e2044c0d5073606ec085810f0276048c090865501ed00861c380a10d6610f436286830fe608ac121401d8042007418f4083816202cc09c406388ee1254073406188120d3a02ac19f0bb1014605281a700c2015403140478b6e011c16587a0808f011c3d4404d837e0f3a023c089009a00ac04185b707fa0fec02885a50b721e8402e803b0b7e0ab41d883e9016a14a422480470a2a03743dd405d88820cb2023c5b7009a0b7c0288637035e09d405086090892011c1c3836303ca01743e540d787620992028c0d7014216dc02682df001a15842c987a10aea1d9c1c385bf00a216f206bc5b7009a0b7c015853d0f4216942cc81d30ac2164c2dc85750a761db40f884cf04b212e42df825308e9013601587cf009a02243d086290b7e034e2c985990aea14ec11840898fce1e82026c02b035e18c430e8441086a01341f9821301c901360d7861d08720634220803b0c621f3c01585b7001e01b43d0838701ae013407f80d30caa07b409485a5010615842dc85990aea040c2df40478c6e063c31e81af04ea16dc3d68179058e011c116809304ae03c404482010046056c048821e82070b6408140e5881e16a43e085c1055a0db404183fb01ca10e42a0870101ba010c29281a881ff011c1f78004819f0e6412e405187620ff4041803b0cbe146425e8401033e176407083fb0312022c28a8529029a0fa41f58291029211cc24684e9052209f41fe80830cbe104c1a285130a3a0ea40678051055e0c8407f85a4819f02bc06740ff827a16da072c40f0b8d02d616e82d10b721b8c2cc85a50ca61154156828c80a3002c070819f010610041fe83fb0c3203fc0298051093612642f885d706c2197c07283a5016a173a138c69f08aa0c5a135c3e90f8a16e212ec25d0b6d091e010801d048d099615684e30ca5098e2b0859909a61692041c7a101061f9c3d4425f8b6e0b74209836f0882097c2b5858306f6162c14f83d304860e14120828484bf0b7412982610ae9020e041825f0b6e104c16e85750b0a094c130c5a506f616f212fc5750b6e0b74083c5a5070616fa041c083020e16fc2d283830ae9041e1b786a081070dbc041403d902611041e9803d070a0a6c083425d85ba020a09ac0d50dea06ec33e82c702f9039620083fd07f604d4072835c8107020c2db4251880e10a2105c3cd100105a60b48000800717dc380820b00050196032817a849707040ac4249881e0c44244415988961b0a024c1c300961c243a182cd00920562109c39b0e710826203843083ef00ac29d85470ce106660b683dd0ada06642aa41ad83661ce20d2c2a906360c9a02cc77f00b2063201fc353101e152a008c19b057e16dc29b868103ba057c0b8803f0a9602ec06084ef095a11e411a833d0021018605281a700c1067622686b2823b06ec35840798cf6011201dc02b0b7201e42a985bf00860ec4180811d0b3200ec2c98281025a085c2b08575035e18c429882d101a209142a8803108ca049c0e785ca823b111405085e5084220542c285af08be064c3038560807716e418085bf0762166401d811d0ae900ee2df80790aa61ffc2cc85b906020ec42b080a5033a069430b82690b5e03443c2868b0a96153c2a88245045e142c2808465007619f419786610b760f9c1f2831d035906960ce85b9014a0c042c281a503ba07c410941a58b6e03f41b6412d8412195a07ec2dd071102662d285af0d1a16ea03cc079008616fc2a980fd034a16942dc85930a7616641d882ad025a161404c800d0ac20c5c27d84ff0a8e19fc1a9862d0b76048c2ba412d8b4a166429d81dd082606540af8171025a02e43ca85af0d16) (ReplayFast.packedGroup 6 0x5441db8249065e027c1f540778d5610b4340858d0f19019e18685a10b3a08742ca4037861a104401b82b90cd900de0b082b5061a104415f829703ba13b41fb854b0a8a05c42aa855d006e13bc24580c1017608d403b82c080830ad42a585450a9e13bc245850105860be4331830f004e0102031c6650b49016e208874880af06741c381f501d9015604987ca80730b74386403588360dc428985270c4e038c149807e80370254101844500560392009c255088200ac1e9863f00f6005c12b8284801b006c01c85bf006a16dc006804d0dc216bc2ba86790a9612b402a858503b2058437780130382158202ac00d088a006c01c81b70c161d541b7839900ad006e01c85bf076200ec01a85b7001a0ef422286e1062616bc2dd86790672152c2a6850b09de147c1d38275003606dc30d860b05a20dbc26387290f920d241178031054602e4147817e8037003401c85bf076200ec2dd8339006a16dc37086790a9a147c1d48111022a0e9c17a827704f2151425f854b095a16bc134820f0b0a1d6c31a808d0036060c23981d708d100e6006844b006a16dc18c826900461b842de833b00721d9c37385850e421af43f74039806a16bc00683190896201c2ba80230b7a1b842db85bb04a20dd42a5850b09de047c3eb8585017206dc342817d05a200c43944035801a0c6401a81b70072112c0f3869702b21d9c35c85750faa16f4055841b01c216ec0b385e3096e144c0d483c3087e07bc02a8560807316fc1d8803b006a00343e780a105ba0dbc02b83870b76103c01c40578b7e0ec401d85bd0676015c02383a70a3a149c1354057876200e62dc83650b4900d62c2800d088a07dc293816103b2104c1078035080e16ec3b183390a961534285851f007216fc01d85e9062a179c08a857505d20bd4308860f05e2111c2de836f083607f201cc5bb0b0a003418c84450156008c40380390b7900d62c2800d063211140fb8513096e05843b0804d0bfa15d401a80230dce16f435e859303320cec07085d903de10fc1e1826106b900d6006804d0aea11142fe858503ee149c28984b703b2104c2df803b076212a42a5854d0a8a12b428f84bf0916004c0c981b10d2a164c07d85df0b7a14442ff829f01ba00d40fc8057011a0a542c2841303b21a5405d86ff08ee115c02d827703aa1b8a02dc53b05f5015e17a81c9075500d631a818505ea100c1d34013801a11140ec84130b7e12a42a284bf0a9a147c1d8803b009a15d40fb85270a26083c3f5875506de16f435385df09ba05240fe82f50c69003601484410b7e00342ba859900760ec400985bb081e1a8c19c85270a8e14743ac8428802714ec1d88599001a15d40a88029088200ec00983fd008e0e9c28e80cf0a4e041c3d9401387621664006857502a200a4220803b0cf215342a8867f08ca0fb43d985b9064a041c00985850fc615840e985ca802705440d0823a801b00d42dc831b063a00a422085bf001a004c2dd80570b7a166401d83b10d56152c2a684ad0cfe147c34f84dd0b4a09dc3ff856100c6161406a805a80c702940d1823b02de053a02dc39b0376047439d808904da0d4202bc39b0b6e104c0348585035a200a01ac029088216fc1d8800d002616ec1cd8029088200ec2dc831b063a14ec2df85bd0b3200d402d842901a216140678069035a1ff201ac0f90a9a154433f851f08ca13743b880af0d3e09dc08d85a501961ffc24684910ac211cc23880a5029604c40f08214802700342de80f9005211042cc840f066e004c2df8585076e0dc42ea81dd0a9615342a2864f0a16145433f868f0bde0a6405f85b9063a11dc2e684db08ae00d402b841b0645015e2de806300760d7a01ac22708a6093c0b2836506ae11ba009c00d0b7a00a42208013017200662dc803f0b7d004e0b6800d0b7a0cdc1a280f9005211042cc85b90b7e0c7418d80b3076e0dc401f854d0cfe147c1058477091e004c2c986550356020400c80c9015e1ada00cc11903d9004e2dc831b063a00a422085bf076e00342de859906e20d14059854d0cfe082c23b848f0a96145401f80f90aa6038c00c400d805211040098025001a16ea012c0d5004900be30b85ae801b0ecc0148441007616640068593068a00d2012c3950c06048c1a8813504da001a00cc0c9019a077c08d8778802700a40068593088200ec1ca835501f216642df85850762104c0ee805b0a96153425684b90a3e0654333875702be00bc009873d074e0eac05683410686046c0c480cb004a04aa009c0b90052110401d859904f20ba413d82f106720d0c2dd8351069e004c14580190232032c246844f004a04ca017c029088216fc2cc858500b6152c2568413001a164c0af81950eae199c2a884650a9a147c0ee83b100760e5420183a70cee16e413c827704f6046c057831d0bba16bc0348561014a1ad40a78218801b0e5422081b30f8603ac320812d021a003403383f308760642002c005005d01460528560805300a402b8599063203642ba80510b2607c41068421083e029c21f80e70b7a050c1b481c5027e1b6c00b40e783a6066c26a869b028a12dc34e85470f0205d4395806a814f164c0b3859903a615d40cd83c307a616f435e833b01c21a6c25b84bb0a8e129428b8543039a06a42dd82f304be0502028c0570fc2161402b87e101ce107c06c86c10b5a)) (q (ReplayFast.packedGroup 6 0x18a00ac0110002001415a85b9061a104435e85930b0a1e1c0af86f30d01004600b8001000a1af415a85b9061a0afc1a285930b7a161400a85bf088205d41cb82b30f2a169400c85750022166200ac5850002164c0af80050b7a005c35e82b50b720c3420880090b321a042a5833b08f100261f080050de21e9a002c01b080e002400282bf0b7203442a584ef0029002600282bf001202843e7839305cd002600d8005057e1e1400685b9061a1044004401b870e006c0508253000a0afc3c2800d056a16e41868411003a08bc160860509f6198200ec2bf0f0a0c34208834d0df210a200dc005002f16e41868585002a13bc2a58670802b11b42c240098df20942002c00508be1ffc002839305ca1a842df800101a5001600282bf001216fc22083d3071a18cc080843f053a007400b40098b720f8400a801b00320024319401b80020054069801983821faa00ac2bf0f2a16e415a830d070e0262004c015056a0c3400440058872001200ac025001a11142cc85a50b0a07740284009857e1e5404c400580020ad42dc830d057e1b6c31980090b7e001400086db0c6600242df863301a500261e9838d0496007c01940058542205404c4001800210dc00440018002001400681b5056a16e41868411057e1d542138817102600ec28d84070b7e0d9406885a90a8a0ce40f54009800200140da800907b6076c02c4009800a06d400085b90822002410180150eaa109c0c786bb102600ec203836f0b7e1f1c0334015887200260008005001a06d415a85b9061a104415f843f088211143da828100b206340c5854b0a8a1e5407784ef09160b0400482f7045e095c15b4005800216e41868411057e001400a87b502861eda00ac54f0a020afc00080050f0a00342dc830d0cc100160d8863b05ce0e4c3f540018b720c3415f800d00320b4401b82e700361be40008019002a110401b82bf05ce006c2dc830d082212ba000c019002a107401b82bf0002013c013872b039e05ec3c4873307de0012013c019006e0afc173801b05a200342dc830d0df100061a28019006e0afc173801b04b600b4168800d0b720c3400084110f6d005601b82bf00320b9c00d825b005a0b4400685b9061a104400a81af00820d143db8001856a0c3420882bf0a961514277848b05860b043ae82f705f2009c13f82290676000423c81630b0901060d981af003200dc15f82e7003600b415a82c8802b00dc15f801905ce006c2dc830d08220a1c210836f07320e7403b8751007e02e400a403780320b942d2800d0b720104021805b006e16ea032c5470411016e18685670cb901462dc830d08821cac3fb85be80870064172800d0b720c3415f81cf0086110422285bf0cba13f42428031024e1e92021c041001a16e418680430b7e197402d84fa8087073c0da83e103b2074c01b859d0b12080c304806504450106016800d056a16e41868411068a199427584ef0916152c17c8209038e1e1c237402d80320b442dc830d082200b42dd804100860b942d2840509de152c104404380820064168800d0b720c3420882bf05ce006c2cc80510cd9006e2228287003501060208075039e06bc0e9859904061114111807d0c11010600c82e50b4a006417281cf005a16ec20182d1056a16e4186823906fa16fc2e1846703b214343c98584805b100c00c82d1001a16e418682bf068a010c01681cf00e60b9c02f80410cba13f42428031024e01d60ec858480e716e4006801905a2100c1a28043005a0e6412a81d30b31010e00c82d1057e00dc173825b073216fc020825500ba170c2c2836b0c0d00de0da85bf08821b62016c2b5061a1044395866d0a9615142a784ef0916140416182c105ee0be40d282830cba009c1148087047a000426b84730792044c33b4019801a16e418680370c7600b4395854f0a0216fc32e80190082017c16a8660803300642dd80730c7607a200cc0370c7600b439585bf003216ec1db854d0cfe152c285840308220afc0d7863106de0d2405c817d0062121440485bd0b3215d4021865880e716e4186800d006e00b439585bf076e0ad42a2848b05f2152c285801908061044181807300ea1614318865506de19d203ac30d08220edc03a80c70c560d240c986ec80eb0edc208868f0b7900b631d80370b7200b43d2803f839e074c32a80b9007d00b631d800d0b720c34208802d09f616fc32e87a503a606bc27b8594805b151c3da4019803200dc395854f0a0216e4006830d0b7e19742a584ef005a16143fa80418d4a1582016c5b9061a003401b872b0a9e14042df865d035e13dc2d24019806e16fc3c3800d056a16e418680370c761cac2a2848b05f21044237807b05ee152c28582bf0b0a06bc318836f005a1e542de85bb101200641db868f076a15d406180bd0452121a016c2b5061a1cac2a2848b05f200b417b854f0a02152c277854d082219b416182c1034a0a0c03a8087006208a40be80b9007e01040a7847b08e6113c1e481f3010501ee15a85b90f0e1fc201bc799088218743d2800d0b720afc2e186a10d7e16b41ce8785006e0b5a01fc5a10b3a00fc2cf40778b7201dc2d0859d0b3e16042b780c5007d01de2d682b50b720c3420880770a9615342a7855109de19fc28084650b7e0e4403d81dd081617241bf855480f70c3420885570ad6162416a80a506f2) (q (ReplayFast.packedGroup 6 0x1e4400680010022002401b800704b6089400980050076002c28d8541060209942df4003888a000a006c0010012000c1c380a0801300242de400b80060004008817300190026002800700120dec0018001002205cc3e782d1001a16fc2dc853b0069002600480030002004437187ce8013017c1aa8003000200440b9800704b6111405080170b2615d4224820302121914007400580060044003825b0002174c0b985fb08961a5c0ab8593036e204c01440018022000400186110b0a002c00480010006101c0ac81930ec6152c25680050be5002e2df80030016064c3bd85b9000e0ab4004800704b6000c00687610602004c29681fe801715d400585350b09002e2dd8009800611140018001070e001c12d80090d6617fc0bb82d1053e090c1178241004e0eb401086e30aea16e4011803b0016041c05a85be800300042d7822506020c84006800704b6000c3b080130032005419a80028033001c12d802e802b16fc15686eb0b09001e0038010801f000c0d8818d003a19ca003c5a505ba000c0f384450f9e1a1c38c85fd01e9000e2cc8003000e164c00781c3000216bc1fc80390051003e1128007002a07442c981f10ac2006435740038b32000c2c2800f000e16fc2c981d10032140c2ba401983ee1332003c007002100560018584800f000c2c2800f0b7e001c00d806906de088400a8783044a00ac00683010b3207dc27d85270b760cdc1db87450b4a194400c8237055a0114195401b800e1e0c11280130056003418081f7003d0056003818f0b79001e00a82df0b32089418080030f4a003c2df81b50036127c2a884650c9a16142ba800702a2068410c83b9012e00c4334401b80061ea200ac00f000608942c285610b3215d42df81d10b9600b426782cb095a148c2dd4013802a1582007c00f00221e0400d85c30025006e007838d088215243c082250602000c3d28593004a1ea401e84070862154423286490ac1003e00887810882003c16f801b0e8200be2c98029802e16f200dc003044a00a42cc400f844a0c0422080110f02000c3d286290d42108c1b6839f0326003c203823e801f000c11285990d8200a2001c003037a006c199800e8037000c00780470002010400181bd001e0b94212836f0ffe0d62007c011000600ac03682df0092003a001c003037600bc020822500561ef42cc800d0602084c2a0801b09f6149c2b480a50652005616c85a4800701042de8225008200bc00185930602005c00a4003807e01740208225060200ac220861d05a21e8400a81af0066000c05b8655039e019427d800d0cc100fe02085bd0b7e0894180802f0b3216942ba81530ac100be017803f035e13e4026403f805e0b2c027402f800201043c382250056010c017804d05ba18c41b7839d0a820c0401f842f0a96154428584650b92103c1a48347017208bc32a878f0a71010e017853d0082012c021404f808600042c8404d80561b8400ac5b7005600042cb849f0a9e1404112855f014a1e1400a404b8f0218e2023c04b05be06f42d5802b00da09bc384817d0ee60b3a022c0a301390106112802b000201042d285af0b32003401b814303a615842df82d904c613ec282854708ca02142e585bb026a15d2021c00100561ebc03540418cf6000411285af0b32158429880fd032606bc3d085db0b2500de09283f900f1004e1c680128067036c07f8732800717dc0018054805b00ac2dc8029805616142d2856105b2029401482170b7d00a601584410a7600a43744017805a00ac2d285b90aea00cc40387bd002e16642c287a90fba176c2b04033805616e401d85bf06ee0ab401985990a760ec407840338b7e0ddc01d8575005616e402685bb075e1e841b2402d8056003401585b90602038407c841b03021694130833b005a16140228561033e02c416c800b0b3200d42df8767080e00dc0208033022a0f4432580de8083059c04d805303f601c40c484b9011d00ce2398477094e00ca01bc289054a13942904035878a035a019c59901c2106c0b385bf02aa1d9c24d85bb0f421424182874f017a115a016c33b01c203e420d8167030207dc0cb849b096e144c3af85d90d321ec41b085b50bbe022c3b0824d08e61584253800b02a9009e030829f048e03ca012c5490a55007e27d832706520ab4206401d812202a200dc54709820c0435583ff008e0bda00cc2a707960fa200bc39f00d100560068328802300042d74009870e015c2268176800300ac00040078b0a16ec2ba86230b31001603785ba800310442dc800d061a0afc00480010f0a1664330866b0865000600380090002001400b85bf05ca1f642994007801216e400080050022005c2df82bf0f2a00540038532802b0ad418682bf0131002600887cf002a0b9416885b9002e16fc15a830d057e002404c401580221f3c05085b90002001400b85bf057e0b9c1cc85930b7a16ec3c38014802f004400b839d014205d43de8005000216e418684110c5e152c24f8598802f110400882bf002e18a41cb8768802f000400286bd00221ef420382b507a9005620d82b5061a10441a9821d076e0dc42a3876f0e8a05ac11983c5006900460028001056a16e42088011002a0f8435e85930b0a02cc3c386fa802b004400b8001000a1af415a85b9061a10442df80150b2616ec2c287870b32057c237855909d6) (ReplayFast.packedGroup 0 0x480010006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1835083 : (runProg 6 (evenMask 217) (s1835083,get4 s1835083 0) p1835083).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z869 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1329 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  intro h43 h60 h64 h107 h122 h123 h125 h127
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u126 := (R u127 (R u125 (R u121 Z3132 121) 125) 127)
  have u117 := (R u127 (R u125 (R u121 Z3142 121) 125) 127)
  have u109 := (R u127 (R u125 (R u121 Z3143 121) 125) 127)
  have u93 := (R u127 (R u125 (R u121 Z3144 121) 125) 127)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have u29 := (R (R (R Z4080 u43 43) u93 93) u107 107)
  have u45 := (R (R (R Z4123 u43 43) u107 107) u109 109)
  have u53 := (R (R (R Z4127 u43 43) u107 107) u117 117)
  have u124 := (R (R (R Z4129 u43 43) u60 60) u107 107)
  have u62 := (R (R (R Z4130 u43 43) u107 107) u126 126)
  have good : Claims4 f s1835083 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1566,(R u57 Z2918 57),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R u70 Z676 70),(R u6 Z1918 6),Z3433,(R u70 Z676 70)⟩,⟨Z976,(R u62 (R u45 Z2332 45) 62),Z3762,Z976⟩,⟨Z1322,Z2663,Z4050,Z1322⟩⟩,⟨⟨(R u71 Z313 71),Z1635,(R u124 (R (R Z3100 u122 122) u123 123) 124),(R u71 Z313 71)⟩,⟨Z752,(R u71 Z2004 71),Z3514,Z752⟩,⟨(R u70 Z1097 70),Z2435,Z3808,(R u70 Z1097 70)⟩,⟨Z1386,(R u124 Z2693 124),Z4098,Z1386⟩⟩,⟨⟨(R Z442 u2 2),Z1727,(R u127 (R u124 Z3295 124) 127),(R Z442 u2 2)⟩,⟨Z856,Z2138,Z3591,Z856⟩,⟨(R u71 Z1155 71),(R u57 (R u53 Z2505 53) 57),Z3866,(R u71 Z1155 71)⟩,⟨(R u124 Z1420 124),(R (R Z2803 u117 117) u126 126),Z4140,(R u124 Z1420 124)⟩⟩,⟨⟨Z552,Z1812,Z3335,Z552⟩,⟨Z907,(R u124 Z2266 124),Z3654,Z907⟩,⟨(R u57 (R u29 Z1223 29) 57),Z2618,(R (R Z4022 u43 43) u107 107),(R u57 (R u29 Z1223 29) 57)⟩,⟨(R u62 Z1497 62),Z2859,(R u62 Z1497 62),(R u62 Z1497 62)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u127 Z1578 127),(R u57 Z2927 57),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u7 Z697 7),(R u70 Z1949 70),Z3469,(R u7 Z697 7)⟩,⟨Z984,(R u62 (R u45 Z2337 45) 62),Z3776,Z984⟩,⟨Z1346,Z2676,Z4056,Z1346⟩⟩,⟨⟨(R u1 Z376 1),(R u1 Z1647 1),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R u1 Z376 1)⟩,⟨(R Z787 u72 72),Z2019,Z3546,(R Z787 u72 72)⟩,⟨(R u70 Z1103 70),(R Z2458 u64 64),Z3828,(R u70 Z1103 70)⟩,⟨Z1402,(R (R u53 Z2722 53) u61 61),Z4106,Z1402⟩⟩,⟨⟨Z460,Z1746,(R u124 Z3307 124),Z460⟩,⟨(R Z866 u2 2),(R (R Z2164 u105 105) u122 122),Z3613,(R Z866 u2 2)⟩,⟨Z1170,Z2563,Z3875,Z1170⟩,⟨(R u29 Z1442 29),(R u53 Z2810 53),Z4149,(R u29 Z1442 29)⟩⟩,⟨⟨Z568,Z1827,Z3372,Z568⟩,⟨(R Z921 u3 3),(R u45 Z2278 45),Z3689,(R Z921 u3 3)⟩,⟨(R u57 Z1231 57),(R (R Z2642 u113 113) u123 123),Z4028,(R u57 Z1231 57)⟩,⟨(R (R Z1529 u93 93) u126 126),(R Z2880 u64 64),(R (R Z1529 u93 93) u126 126),(R (R Z1529 u93 93) u126 126)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R Z1609 u64 64),(R u62 (R u57 Z2952 57) 62),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u71 Z717 71),(R u7 Z1962 7),Z3495,(R u71 Z717 71)⟩,⟨(R u53 (R u29 Z1013 29) 53),(R u62 Z2346 62),Z3784,(R u53 (R u29 Z1013 29) 53)⟩,⟨(R Z1373 u123 123),Z2680,Z4066,(R Z1373 u123 123)⟩⟩,⟨⟨Z421,Z1695,(R u62 (R Z3183 u61 61) 62),Z421⟩,⟨(R u1 Z806 1),(R Z2059 u72 72),Z3569,(R u1 Z806 1)⟩,⟨(R u7 Z1124 7),Z2466,Z3833,(R u7 Z1124 7)⟩,⟨(R u124 Z1408 124),(R u62 (R u53 Z2755 53) 62),Z4115,(R u124 Z1408 124)⟩⟩,⟨⟨Z477,(R (R Z1772 u3 3) u43 43),Z3318,Z477⟩,⟨Z875,Z2223,Z3617,Z875⟩,⟨Z1181,(R (R Z2591 u113 113) u122 122),Z3879,Z1181⟩,⟨(R u29 Z1482 29),(R u53 Z2819 53),(R u29 Z1482 29),(R u29 Z1482 29)⟩⟩,⟨⟨(R u45 (R u29 Z596 29) 45),Z1849,Z3378,(R u45 (R u29 Z596 29) 45)⟩,⟨Z942,(R u45 Z2287 45),Z3712,Z942⟩,⟨Z1291,Z2648,Z4036,Z1291⟩,⟨(R u29 Z1535 29),(R Z2885 u64 64),(R u29 Z1535 29),(R u29 Z1535 29)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z1613 u64 64),(R u57 Z2956 57),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z745,(R u7 Z1978 7),Z3508,Z745⟩,⟨Z1057,Z2382,Z3792,Z1057⟩,⟨Z1378,(R u124 Z2687 124),(R (R Z4092 u43 43) u107 107),Z1378⟩⟩,⟨⟨Z433,Z1707,(R u127 (R u125 Z3241 125) 127),Z433⟩,⟨Z845,(R u57 Z2074 57),Z3575,Z845⟩,⟨Z1132,(R u57 (R u53 Z2493 53) 57),Z3840,Z1132⟩,⟨Z1415,(R u62 Z2768 62),(R (R Z4124 u43 43) u107 107),Z1415⟩⟩,⟨⟨Z506,(R (R Z1794 u67 67) u107 107),Z3325,Z506⟩,⟨(R Z892 u66 66),Z2241,Z3641,(R Z892 u66 66)⟩,⟨(R Z1210 u72 72),Z2613,Z4017,(R Z1210 u72 72)⟩,⟨(R u62 (R u29 Z1488 29) 62),(R u127 Z2840 127),(R u62 (R u29 Z1488 29) 62),(R u62 (R u29 Z1488 29) 62)⟩⟩,⟨⟨(R u6 Z644 6),(R u53 (R u45 Z1866 45) 53),Z3388,(R u6 Z644 6)⟩,⟨Z951,(R (R u45 Z2299 45) u61 61),Z3756,Z951⟩,⟨(R (R Z1317 u89 89) u122 122),Z2654,Z4041,(R (R Z1317 u89 89) u122 122)⟩,⟨(R u29 Z1545 29),Z2910,(R u29 Z1545 29),(R u29 Z1545 29)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u127 Z1567 127),(R u57 Z2920 57),(R u65 Z31 65)⟩,⟨(R u70 Z677 70),(R u6 Z1923 6),Z3434,(R u70 Z677 70)⟩,⟨Z977,(R u45 Z2333 45),Z3763,Z977⟩,⟨Z1329,Z2666,Z4051,Z1329⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1636,(R u124 (R (R Z3101 u122 122) u123 123) 124),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z755,Z2011,Z3515,Z755⟩,⟨(R u70 Z1099 70),Z2437,Z3823,(R u70 Z1099 70)⟩,⟨Z1387,Z2696,Z4102,Z1387⟩⟩,⟨⟨(R Z446 u2 2),Z1733,(R u127 (R u124 Z3296 124) 127),(R Z446 u2 2)⟩,⟨Z858,Z2140,Z3593,Z858⟩,⟨(R u71 Z1156 71),(R u57 (R u53 Z2506 53) 57),Z3868,(R u71 Z1156 71)⟩,⟨(R u124 Z1421 124),Z2806,Z4141,(R u124 Z1421 124)⟩⟩,⟨⟨Z553,Z1823,Z3337,Z553⟩,⟨Z913,(R u124 Z2268 124),Z3656,Z913⟩,⟨(R u57 Z1225 57),Z2630,Z4024,(R u57 Z1225 57)⟩,⟨(R u62 Z1500 62),Z2863,(R u62 Z1500 62),(R u62 Z1500 62)⟩⟩⟩,⟨⟨⟨Z161,(R u127 Z1579 127),(R u57 Z2928 57),Z161⟩,⟨(R u7 Z703 7),(R u70 Z1950 70),Z3479,(R u7 Z703 7)⟩,⟨Z1001,(R u62 (R u45 Z2339 45) 62),Z3778,Z1001⟩,⟨(R (R Z1370 u89 89) u123 123),Z2677,Z4057,(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨(R u1 Z379 1),(R u65 Z1670 65),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R u1 Z379 1)⟩,⟨(R Z789 u72 72),Z2025,Z3563,(R Z789 u72 72)⟩,⟨(R u7 Z1113 7),(R Z2459 u64 64),Z3829,(R u7 Z1113 7)⟩,⟨Z1403,(R (R u53 Z2724 53) u61 61),Z4107,Z1403⟩⟩,⟨⟨Z463,Z1749,(R u124 Z3308 124),Z463⟩,⟨(R Z868 u2 2),(R (R Z2166 u105 105) u122 122),Z3614,(R Z868 u2 2)⟩,⟨Z1172,Z2565,Z3876,Z1172⟩,⟨(R (R u29 Z1450 29) u61 61),Z2812,Z4154,(R (R u29 Z1450 29) u61 61)⟩⟩,⟨⟨Z577,Z1830,Z3373,Z577⟩,⟨Z933,(R u45 Z2280 45),Z3707,Z933⟩,⟨(R u57 Z1232 57),(R (R Z2644 u113 113) u123 123),Z4032,(R u57 Z1232 57)⟩,⟨(R (R Z1530 u93 93) u126 126),(R Z2881 u64 64),(R (R Z1530 u93 93) u126 126),(R (R Z1530 u93 93) u126 126)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z1610 u64 64),(R u62 (R u57 Z2953 57) 62),(R u70 Z277 70)⟩,⟨(R u71 Z729 71),(R u7 Z1965 7),Z3498,(R u71 Z729 71)⟩,⟨(R u29 Z1015 29),(R (R Z2376 u109 109) u126 126),Z3786,(R u29 Z1015 29)⟩,⟨Z1375,(R u124 Z2681 124),(R (R Z4067 u43 43) u107 107),Z1375⟩⟩,⟨⟨Z425,Z1701,(R (R u62 Z3184 62) u64 64),Z425⟩,⟨(R u1 Z809 1),(R Z2061 u72 72),Z3570,(R u1 Z809 1)⟩,⟨(R u7 Z1127 7),Z2468,Z3835,(R u7 Z1127 7)⟩,⟨(R u124 Z1410 124),(R u62 (R u53 Z2758 53) 62),Z4116,(R u124 Z1410 124)⟩⟩,⟨⟨Z480,Z1775,Z3319,Z480⟩,⟨Z880,Z2234,Z3619,Z880⟩,⟨(R Z1184 u8 8),(R (R Z2592 u113 113) u122 122),Z3881,(R Z1184 u8 8)⟩,⟨(R u62 (R u29 Z1485 29) 62),(R u127 Z2837 127),(R u62 (R u29 Z1485 29) 62),(R u62 (R u29 Z1485 29) 62)⟩⟩,⟨⟨(R u45 (R u29 Z599 29) 45),Z1851,Z3382,(R u45 (R u29 Z599 29) 45)⟩,⟨(R Z945 u67 67),(R u45 Z2289 45),Z3713,(R Z945 u67 67)⟩,⟨Z1292,Z2650,Z4037,Z1292⟩,⟨(R u29 Z1536 29),Z2892,(R u29 Z1536 29),(R u29 Z1536 29)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1618,(R u57 Z3014 57),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z746,(R u71 Z1991 71),Z3509,Z746⟩,⟨(R u6 Z1063 6),(R u45 Z2384 45),Z3801,(R u6 Z1063 6)⟩,⟨Z1380,(R u124 Z2688 124),Z4094,Z1380⟩⟩,⟨⟨Z434,Z1710,(R u127 Z3246 127),Z434⟩,⟨Z847,(R u57 (R u45 Z2081 45) 57),Z3577,Z847⟩,⟨(R u71 Z1142 71),(R u57 (R u53 Z2499 53) 57),Z3841,(R u71 Z1142 71)⟩,⟨(R u124 Z1416 124),(R u62 Z2770 62),(R (R Z4125 u43 43) u107 107),(R u124 Z1416 124)⟩⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z1799,Z3327,(R (R Z522 u67 67) u107 107)⟩,⟨(R Z894 u66 66),(R u124 Z2261 124),Z3645,(R Z894 u66 66)⟩,⟨(R Z1212 u72 72),Z2615,Z4019,(R Z1212 u72 72)⟩,⟨(R u62 (R u29 Z1491 29) 62),(R u127 Z2849 127),(R u62 (R u29 Z1491 29) 62),(R u62 (R u29 Z1491 29) 62)⟩⟩,⟨⟨Z656,(R u53 (R u45 Z1869 45) 53),Z3412,Z656⟩,⟨Z964,(R (R u45 Z2301 45) u61 61),Z3759,Z964⟩,⟨(R (R Z1318 u89 89) u122 122),Z2657,Z4042,(R (R Z1318 u89 89) u122 122)⟩,⟨(R u29 Z1546 29),(R u57 Z2914 57),(R u29 Z1546 29),(R u29 Z1546 29)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u127 Z1569 127),(R u57 Z2921 57),(R u65 Z32 65)⟩,⟨(R u70 Z679 70),(R u70 Z1944 70),Z3456,(R u70 Z679 70)⟩,⟨Z979,(R u45 Z2334 45),Z3764,Z979⟩,⟨Z1344,Z2674,(R (R Z4053 u43 43) u107 107),Z1344⟩⟩,⟨⟨(R u1 Z370 1),Z1638,(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u1 Z370 1)⟩,⟨Z758,Z2016,Z3540,Z758⟩,⟨(R u70 Z1100 70),Z2444,Z3826,(R u70 Z1100 70)⟩,⟨Z1389,(R u53 Z2716 53),(R (R Z4103 u43 43) u107 107),Z1389⟩⟩,⟨⟨Z451,Z1736,(R u127 (R u124 Z3297 124) 127),Z451⟩,⟨Z860,Z2141,Z3596,Z860⟩,⟨Z1163,Z2541,Z3873,Z1163⟩,⟨Z1422,(R u53 Z2807 53),Z4143,Z1422⟩⟩,⟨⟨Z554,Z1824,Z3339,Z554⟩,⟨Z916,(R u124 Z2269 124),Z3658,Z916⟩,⟨(R u57 Z1226 57),Z2639,Z4025,(R u57 Z1226 57)⟩,⟨Z1518,Z2865,Z1518,Z1518⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R Z1581 u93 93),(R (R u57 Z2929 57) u61 61),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R u7 Z706 7),(R u70 Z1951 70),Z3488,(R u7 Z706 7)⟩,⟨Z1002,(R u62 Z2341 62),Z3780,Z1002⟩,⟨(R (R Z1371 u89 89) u123 123),(R u124 Z2678 124),Z4059,(R (R Z1371 u89 89) u123 123)⟩⟩,⟨⟨(R u1 Z385 1),(R (R Z1687 u105 105) u113 113),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R u1 Z385 1)⟩,⟨(R u1 Z795 1),Z2028,Z3566,(R u1 Z795 1)⟩,⟨(R u7 Z1120 7),(R Z2460 u64 64),Z3830,(R u7 Z1120 7)⟩,⟨Z1404,Z2753,Z4109,Z1404⟩⟩,⟨⟨Z466,Z1752,(R u124 Z3309 124),Z466⟩,⟨(R Z869 u2 2),(R (R Z2167 u105 105) u122 122),Z3615,(R Z869 u2 2)⟩,⟨Z1176,(R (R Z2588 u113 113) u122 122),Z3877,Z1176⟩,⟨(R (R u29 Z1451 29) u61 61),Z2813,(R (R u29 Z1451 29) u61 61),(R (R u29 Z1451 29) u61 61)⟩⟩,⟨⟨Z579,Z1840,Z3375,Z579⟩,⟨Z937,(R u45 Z2281 45),Z3708,Z937⟩,⟨Z1269,(R Z2645 u123 123),Z4033,Z1269⟩,⟨(R (R Z1531 u93 93) u126 126),(R Z2883 u64 64),(R (R Z1531 u93 93) u126 126),(R (R Z1531 u93 93) u126 126)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z1611 u64 64),(R u57 Z2954 57),(R u70 Z278 70)⟩,⟨(R u71 Z730 71),(R u7 Z1967 7),Z3501,(R u71 Z730 71)⟩,⟨(R u53 (R u29 Z1019 29) 53),(R (R Z2378 u109 109) u126 126),Z3787,(R u53 (R u29 Z1019 29) 53)⟩,⟨Z1376,(R u124 Z2682 124),Z4090,Z1376⟩⟩,⟨⟨Z428,Z1704,(R u127 (R u125 Z3239 125) 127),Z428⟩,⟨Z814,(R u57 (R u45 Z2070 45) 57),Z3572,Z814⟩,⟨(R u7 Z1129 7),Z2469,Z3837,(R u7 Z1129 7)⟩,⟨(R u124 Z1411 124),(R u53 Z2759 53),Z4117,(R u124 Z1411 124)⟩⟩,⟨⟨(R (R Z500 u3 3) u43 43),Z1778,Z3320,(R (R Z500 u3 3) u43 43)⟩,⟨Z886,Z2236,Z3620,Z886⟩,⟨(R Z1187 u8 8),Z2594,Z4015,(R Z1187 u8 8)⟩,⟨(R u29 Z1486 29),Z2838,(R u29 Z1486 29),(R u29 Z1486 29)⟩⟩,⟨⟨(R u6 Z635 6),Z1852,Z3384,(R u6 Z635 6)⟩,⟨(R Z947 u67 67),(R u45 Z2291 45),Z3733,(R Z947 u67 67)⟩,⟨Z1294,Z2651,(R (R Z4038 u43 43) u107 107),Z1294⟩,⟨Z1539,Z2906,Z1539,Z1539⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),Z1629,(R u124 Z3097 124),(R u71 Z311 71)⟩,⟨Z749,(R u71 Z2002 71),Z3510,Z749⟩,⟨(R u6 Z1069 6),(R u45 Z2386 45),Z3803,(R u6 Z1069 6)⟩,⟨Z1381,(R u124 Z2690 124),Z4095,Z1381⟩⟩,⟨⟨Z437,(R Z1716 u2 2),(R u127 (R u125 Z3251 125) 127),Z437⟩,⟨Z849,(R u57 (R u45 Z2083 45) 57),Z3579,Z849⟩,⟨(R u71 Z1146 71),(R u57 Z2502 57),Z3854,(R u71 Z1146 71)⟩,⟨(R u124 Z1417 124),(R (R Z2800 u117 117) u126 126),(R (R Z4126 u43 43) u107 107),(R u124 Z1417 124)⟩⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z1803,Z3331,(R (R Z526 u67 67) u107 107)⟩,⟨Z898,(R u124 Z2263 124),Z3651,Z898⟩,⟨(R Z1213 u72 72),Z2616,Z4020,(R Z1213 u72 72)⟩,⟨(R u62 Z1494 62),(R u127 Z2850 127),(R u62 Z1494 62),(R u62 Z1494 62)⟩⟩,⟨⟨(R u70 Z670 70),(R u6 Z1909 6),Z3417,(R u70 Z670 70)⟩,⟨Z974,(R (R u45 Z2302 45) u61 61),Z3760,Z974⟩,⟨(R (R Z1319 u89 89) u122 122),Z2659,Z4044,(R (R Z1319 u89 89) u122 122)⟩,⟨(R Z1559 u63 63),(R u57 Z2916 57),(R Z1559 u63 63),(R Z1559 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u127 Z1570 127),(R u57 Z2926 57),(R u65 Z33 65)⟩,⟨(R u7 Z688 7),(R u70 Z1947 70),Z3463,(R u7 Z688 7)⟩,⟨Z982,(R u62 (R u45 Z2335 45) 62),Z3775,Z982⟩,⟨Z1345,(R u124 Z2675 124),Z4055,Z1345⟩⟩,⟨⟨(R u1 Z373 1),(R u1 Z1644 1),(R u124 (R Z3104 u122 122) 124),(R u1 Z373 1)⟩,⟨(R Z760 u8 8),Z2017,Z3545,(R Z760 u8 8)⟩,⟨(R u70 Z1102 70),(R Z2456 u64 64),Z3827,(R u70 Z1102 70)⟩,⟨Z1392,(R (R u53 Z2721 53) u61 61),Z4105,Z1392⟩⟩,⟨⟨Z457,(R Z1741 u66 66),(R u127 Z3299 127),Z457⟩,⟨Z863,Z2158,Z3611,Z863⟩,⟨Z1168,Z2562,Z3874,Z1168⟩,⟨(R u29 Z1434 29),(R u53 Z2809 53),Z4147,(R u29 Z1434 29)⟩⟩,⟨⟨Z562,Z1825,Z3341,Z562⟩,⟨(R Z919 u3 3),(R Z2271 u107 107),Z3660,(R Z919 u3 3)⟩,⟨(R u57 (R u29 Z1229 29) 57),(R (R Z2641 u113 113) u123 123),Z4026,(R u57 (R u29 Z1229 29) 57)⟩,⟨Z1519,Z2869,Z1519,Z1519⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1587,(R u62 (R u57 Z2951 57) 62),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z709,Z1952,Z3491,Z709⟩,⟨Z1003,Z2342,Z3782,Z1003⟩,⟨(R (R Z1372 u89 89) u123 123),Z2679,Z4065,(R (R Z1372 u89 89) u123 123)⟩⟩,⟨⟨(R u65 Z396 65),Z1693,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R u65 Z396 65)⟩,⟨(R u1 Z798 1),(R Z2033 u8 8),Z3568,(R u1 Z798 1)⟩,⟨(R u7 Z1122 7),(R Z2461 u64 64),Z3831,(R u7 Z1122 7)⟩,⟨(R u124 Z1405 124),(R u53 Z2754 53),(R (R Z4113 u43 43) u107 107),(R u124 Z1405 124)⟩⟩,⟨⟨(R Z469 u66 66),(R (R Z1768 u3 3) u43 43),Z3317,(R Z469 u66 66)⟩,⟨(R Z870 u2 2),(R Z2169 u122 122),Z3616,(R Z870 u2 2)⟩,⟨Z1178,(R (R Z2589 u113 113) u122 122),Z3878,Z1178⟩,⟨Z1481,(R u53 Z2818 53),Z1481,Z1481⟩⟩,⟨⟨(R u45 (R u29 Z590 29) 45),Z1841,Z3376,(R u45 (R u29 Z590 29) 45)⟩,⟨Z939,(R u45 Z2285 45),Z3710,Z939⟩,⟨Z1290,Z2647,Z4035,Z1290⟩,⟨Z1534,(R Z2884 u64 64),Z1534,Z1534⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z1612 u64 64),(R u57 Z2955 57),(R u70 Z279 70)⟩,⟨Z739,(R u7 Z1968 7),Z3505,Z739⟩,⟨(R u53 (R u29 Z1022 29) 53),(R (R Z2379 u109 109) u126 126),Z3789,(R u53 (R u29 Z1022 29) 53)⟩,⟨Z1377,(R u124 Z2684 124),Z4091,Z1377⟩⟩,⟨⟨Z431,Z1705,(R u127 (R u125 Z3240 125) 127),Z431⟩,⟨(R u65 Z821 65),(R u57 Z2072 57),Z3574,(R u65 Z821 65)⟩,⟨(R u7 Z1130 7),(R u57 Z2490 57),Z3839,(R u7 Z1130 7)⟩,⟨(R u124 Z1414 124),(R u62 Z2764 62),Z4119,(R u124 Z1414 124)⟩⟩,⟨⟨Z503,Z1784,Z3321,Z503⟩,⟨Z889,Z2238,Z3632,Z889⟩,⟨Z1198,Z2611,Z4016,Z1198⟩,⟨(R u29 Z1487 29),Z2839,(R u29 Z1487 29),(R u29 Z1487 29)⟩⟩,⟨⟨(R u6 Z638 6),(R u53 (R u45 Z1860 45) 53),Z3385,(R u6 Z638 6)⟩,⟨(R Z950 u67 67),(R (R u45 Z2297 45) u61 61),Z3735,(R Z950 u67 67)⟩,⟨Z1295,Z2653,Z4040,Z1295⟩,⟨Z1540,Z2907,Z1540,Z1540⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),Z1634,(R u124 (R (R Z3099 u122 122) u123 123) 124),(R u71 Z312 71)⟩,⟨Z751,(R u71 Z2003 71),Z3512,Z751⟩,⟨(R u70 Z1095 70),(R (R Z2430 u107 107) u109 109),Z3806,(R u70 Z1095 70)⟩,⟨Z1383,(R u124 Z2691 124),Z4096,Z1383⟩⟩,⟨⟨Z440,Z1724,(R u127 (R Z3262 u123 123) 127),Z440⟩,⟨Z854,Z2117,Z3589,Z854⟩,⟨(R u71 Z1153 71),(R u57 Z2503 57),Z3861,(R u71 Z1153 71)⟩,⟨(R u124 Z1419 124),(R (R Z2801 u117 117) u126 126),(R (R Z4128 u43 43) u107 107),(R u124 Z1419 124)⟩⟩,⟨⟨Z527,Z1810,Z3333,Z527⟩,⟨Z905,(R u124 Z2265 124),Z3653,Z905⟩,⟨(R u57 Z1220 57),Z2617,Z4021,(R u57 Z1220 57)⟩,⟨(R u62 Z1496 62),(R Z2855 u117 117),(R u62 Z1496 62),(R u62 Z1496 62)⟩⟩,⟨⟨(R u70 Z673 70),(R u6 Z1912 6),Z3425,(R u70 Z673 70)⟩,⟨Z975,(R u45 Z2330 45),Z3761,Z975⟩,⟨(R Z1321 u122 122),Z2660,Z4048,(R Z1321 u122 122)⟩,⟨Z1565,(R u57 Z2917 57),Z1565,Z1565⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1835083 ok1835083)
