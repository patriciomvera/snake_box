import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 16107315312) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906218149) (lf 981897982156300482) (lf 16175194345)) (node (node (lf 1543675923) (lf 131953610063926) (lf 1543675923) (lf 1543675923)) (lf 35737953558553) (lf 5839069209) (lf 139654890193088)) (node (node (lf 981886983952629915) (lf 139652607492186) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115557138605) (lf 129757943210148) (lf 3375461)) (node (lf 56627600613411) (lf 4765294659) (lf 129758144315562) (lf 1187975))) (node (node (node (lf 1613957) (lf 10201333784) (lf 1613957) (lf 1613957)) (lf 16040452263) (lf 8707854109071898132676) (lf 1892567)) (node (node (lf 117110136316053) (lf 139650460008506) (lf 117110136316053) (lf 117110136316053)) (lf 136901614297269) (lf 122060556427466) (lf 3293453)) (node (node (lf 1302559) (lf 136354877866086) (lf 1302559) (lf 1302559)) (lf 35738356211759) (lf 57731273498697) (lf 3441009)) (node (lf 8486322021408760414342) (lf 125907840344261) (lf 130307900350669) (lf 14362402902))) (node (node (node (lf 9887797121271134814212) (lf 125355600674856) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 8855301943827497320592) (lf 62128917192783) (lf 876635)) (node (node (lf 100615985488019) (lf 126457259802696) (lf 100615985488019) (lf 100615985488019)) (lf 9150449853405433495704) (lf 139103053717661) (lf 3244337)) (node (lf 53330676293657) (lf 105015911309487) (lf 132506789404901) (lf 3359103)) (node (lf 128105521160357) (lf 118211393167559) (lf 62129856929895) (lf 16912539772))) (node (node (node (lf 1433735) (lf 126455917625396) (lf 1433735) (lf 1433735)) (lf 1396149973103861782) (lf 120960574849172) (lf 17114587327)) (node (node (lf 828750302635278484) (lf 119861129461846) (lf 828750302635278484) (lf 828750302635278484)) (lf 35738221977645) (lf 140202699579599) (lf 3350935)) (node (lf 95119098552483) (lf 11806208975238779568160) (lf 132506789159081) (lf 14630469637)) (node (lf 129205167022243) (lf 1044949476249747652) (lf 140203907735727) (lf 13422960712)))) (node (node (node (node (lf 1204359) (lf 16912621692) (lf 1204359) (lf 1204359)) (lf 7449485359) (lf 5436448837) (lf 16175177937)) (node (node (lf 84672462880915) (lf 105565599039546) (lf 84672462880915) (lf 84672462880915)) (lf 35737953542185) (lf 6510256153) (lf 3195139)) (node (node (lf 4093878293) (lf 16107044960) (lf 4093878293) (lf 4093878293)) (lf 139101174472861) (lf 1892455) (lf 3539301)) (node (lf 56628540137507) (lf 111063963566275) (lf 68727060930667) (lf 12080021511))) (node (node (node (lf 1122439) (lf 131951596797976) (lf 1122439) (lf 1122439)) (lf 62126769446953) (lf 14027448523) (lf 2039929)) (node (node (lf 7822230220957683957892) (lf 12885688384) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 101717107875993) (lf 120960977551514) (lf 3244303)) (node (node (lf 12819112095) (lf 136355146301546) (lf 12819112095) (lf 12819112095)) (lf 34638576148527) (lf 62129454243881) (lf 3375481)) (node (lf 57727649128487) (lf 8412634141899923931268) (lf 139104396091621) (lf 1106016))) (node (node (node (lf 1417373) (lf 136350717116456) (lf 1417373) (lf 1417373)) (lf 1387141674337476628) (lf 114912858317001) (lf 1711436585126035516)) (node (node (lf 7896026205551422750854) (lf 138551887888456) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 103916399583387) (lf 1826911) (lf 3424565)) (node (lf 864779649745649808) (lf 140200551866527) (lf 132506789404873) (lf 1187973)) (node (lf 8560081976655523119240) (lf 7896134315035445444742) (lf 62129856897071) (lf 10201735192))) (node (node (node (lf 1695919) (lf 138550545711156) (lf 1695919) (lf 1695919)) (lf 12819308727) (lf 14967038151) (lf 17114833145)) (node (node (lf 87421711769747) (lf 128657222615126) (lf 87421711769747) (lf 87421711769747)) (lf 68723570810909) (lf 12986944728738600452128) (lf 3473729)) (node (lf 125905692565667) (lf 106115691421857) (lf 9150634525732254580904) (lf 15301910628)) (node (lf 3288703013) (lf 1044949476249747592) (lf 140203773485263) (lf 14362484822)))) (node (node (node (node (lf 1597587) (lf 98966247473176) (lf 1597587) (lf 1597587)) (lf 11879702699) (lf 14832738507) (lf 8892402629997261095088)) (node (node (lf 86321931657363) (lf 119859250413626) (lf 86321931657363) (lf 86321931657363)) (lf 66524279119897) (lf 6510157849) (lf 3449251)) (node (node (lf 14832345243) (lf 126459138850916) (lf 14832345243) (lf 14832345243)) (lf 9298023808194401697964) (lf 1612349146650951718) (lf 3457383)) (node (lf 127004935774371) (lf 97926090784102505085681668) (lf 62129722662957) (lf 12483354682))) (node (node (node (lf 1122313) (lf 98967321215016) (lf 1122313) (lf 1122313)) (lf 106114751783085) (lf 13893198023) (lf 16712016057)) (node (node (lf 47832447049751) (lf 136352327729216) (lf 47832447049751) (lf 47832447049751)) (lf 101716973658265) (lf 68725987057749) (lf 3277079)) (node (node (lf 14966579355) (lf 138554572243056) (lf 14966579355) (lf 14966579355)) (lf 106115691405495) (lf 66528037642341) (lf 3473785)) (node (lf 89464347826477860678582280) (lf 1630279) (lf 139104396091565) (lf 15436144742))) (node (node (node (lf 253969) (lf 102266661453876) (lf 253969) (lf 253969)) (lf 103915996881045) (lf 1080978823225868432) (lf 139104060407996)) (node (node (lf 88520954929301) (lf 14227865684) (lf 88520954929301) (lf 88520954929301)) (lf 855787295844155546) (lf 69825498701903) (lf 3408183)) (node (lf 11476967587) (lf 9371810785588751548590) (lf 136905372803301) (lf 12214902838)) (node (lf 102816082665643) (lf 8486466157489704943750) (lf 132507192090855) (lf 12080783412))) (node (node (node (lf 270353) (lf 109963377180726) (lf 270353) (lf 270353)) (lf 12819292311) (lf 6510272597) (lf 17114800321)) (node (node (lf 120407060603027) (lf 139652339056726) (lf 120407060603027) (lf 120407060603027)) (lf 106115557187757) (lf 1603338648727093284) (lf 3342661)) (node (lf 125906229469349) (lf 12953575585) (lf 7449976939) (lf 15704563818)) (node (lf 11879686315) (lf 129206509478091) (lf 9372026984762097385646) (lf 1187936)))) (node (node (node (node (lf 565253) (lf 109961363914776) (lf 565253) (lf 565253)) (lf 11745452199) (lf 15906513101) (lf 2039991)) (node (node (lf 117108525670547) (lf 128655343566906) (lf 117108525670547) (lf 117108525670547)) (lf 66524279021593) (lf 122610379350219) (lf 3178765)) (node (node (lf 12684861589) (lf 138553766936676) (lf 12684861589) (lf 12684861589)) (lf 9298023808193998979228) (lf 1071984270166769830) (lf 3342701)) (node (lf 127005338427555) (lf 117111747289283) (lf 139104396091627) (lf 13422878792))) (node (node (node (lf 7379454313395251101828) (lf 116559507521576) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 106114751766697) (lf 16040714439) (lf 1024059)) (node (node (lf 118207768879251) (lf 117661166649416) (lf 118207768879251) (lf 118207768879251)) (lf 136902151184553) (lf 121510733455517) (lf 3457321)) (node (node (lf 8191210140627843104918) (lf 139654889193596) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115691372719) (lf 66527500738601) (lf 3391869)) (node (lf 128104984289447) (lf 98530627489893313900199942) (lf 9298240007368016167084) (lf 16107233392))) (node (node (node (lf 1302673) (lf 117659824472116) (lf 1302673) (lf 1302673)) (lf 103366241058964) (lf 14765695172) (lf 2089183)) (node (node (lf 88520954912905) (lf 131955623329876) (lf 88520954912905) (lf 88520954912905)) (lf 35738222026805) (lf 140202699612375) (lf 3178813)) (node (lf 29140078370853) (lf 9371806279240076607646) (lf 136904835899561) (lf 14227767301)) (node (lf 129205167038635) (lf 110514274869385) (lf 140203907735783) (lf 12483436602))) (node (node (node (lf 1319057) (lf 12214599734) (lf 1319057) (lf 1319057)) (lf 31339772813353) (lf 6510272585) (lf 16980517057)) (node (node (lf 120409073901723) (lf 128657491050586) (lf 120409073901723) (lf 120409073901723)) (lf 103916399665309) (lf 130307766132901) (lf 3342673)) (node (lf 8412526037914533249156) (lf 12953526449) (lf 130857723322570) (lf 16912449541)) (node (lf 11879686309) (lf 120410416439491) (lf 13577312605488510992432) (lf 15436226662))))) (node (node (node (node (node (lf 1204357) (lf 16643981329) (lf 1204357) (lf 1204357)) (lf 15906349229) (lf 1053955576194228418) (lf 132507192074417)) (node (node (lf 10134659219) (lf 136351656640566) (lf 10134659219) (lf 10134659219)) (lf 66524816023607) (lf 8120885273) (lf 139654890127552)) (node (node (lf 981886983818403986) (lf 15301640288) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115557138589) (lf 127558718357668) (lf 3391845)) (node (lf 30239724216359) (lf 13356277955) (lf 130857655943338) (lf 10200743943))) (node (node (node (lf 188423) (lf 125354526933016) (lf 188423) (lf 188423)) (lf 16040583343) (lf 1695823) (lf 1892535)) (node (node (lf 117110136348821) (lf 116561118134336) (lf 117110136348821) (lf 117110136348821)) (lf 106115288719529) (lf 999920078253801626) (lf 3326221)) (node (node (lf 4228112407) (lf 138553901154406) (lf 4228112407) (lf 4228112407)) (lf 35738356211743) (lf 57731273498665) (lf 3457393)) (node (lf 8486322024707362447494) (lf 125908377215173) (lf 130307900350637) (lf 14630469639))) (node (node (node (lf 1286289) (lf 126455112319016) (lf 1286289) (lf 1286289)) (lf 8855301943827497287824) (lf 62128917192781) (lf 876603)) (node (node (lf 118208171532435) (lf 128656283091016) (lf 118208171532435) (lf 118208171532435)) (lf 1531963) (lf 995415378645057692) (lf 3309873)) (node (lf 106113677910169) (lf 105015911309471) (lf 136904835916005) (lf 3383707)) (node (lf 128104447385737) (lf 127007486189767) (lf 69826572574827) (lf 17046683655))) (node (node (node (lf 1695879) (lf 128654940913716) (lf 1695879) (lf 1695879)) (lf 1396146674501730326) (lf 1761367) (lf 17114718431)) (node (node (lf 828746454143238280) (lf 14362083414) (lf 828746454143238280) (lf 828746454143238280)) (lf 35738221977629) (lf 1004422578034032798) (lf 3375425)) (node (lf 99517145063587) (lf 11806208975238511067168) (lf 136904835670185) (lf 14630821978)) (node (lf 837765199746654370) (lf 936859236700815496) (lf 140203773485287) (lf 14227767313)))) (node (node (node (node (lf 1335431) (lf 17046683665) (lf 1335431) (lf 1335431)) (lf 4228243495) (lf 7315497029) (lf 16175145169)) (node (node (lf 1220629) (lf 109963645616186) (lf 1220629) (lf 1220629)) (lf 35737953542169) (lf 8120868937) (lf 3219847)) (node (node (lf 10805813403) (lf 16643981408) (lf 10805813403) (lf 10805813403)) (lf 139100905971885) (lf 1612349146718330950) (lf 3359079)) (node (lf 56628540203047) (lf 1613893) (lf 68726792478821) (lf 12080701492))) (node (node (node (lf 1237127) (lf 136349643374616) (lf 1237127) (lf 1237127)) (lf 91880723694654925561987088) (lf 14027448519) (lf 206716307046456)) (node (node (lf 1237015) (lf 125357211287616) (lf 1237015) (lf 1237015)) (lf 106115288703145) (lf 122060489179290) (lf 3260687)) (node (node (lf 14966595743) (lf 138554169589866) (lf 14966595743) (lf 14966595743)) (lf 34638576148511) (lf 66527500755017) (lf 3408249)) (node (lf 89462576903014139050622984) (lf 8412670170696942895236) (lf 132507057823949) (lf 15301640199))) (node (node (node (lf 1679517) (lf 138549740404776) (lf 1679517) (lf 1679517)) (lf 1387139475112755220) (lf 132505178595529) (lf 16980484317)) (node (node (lf 1253401) (lf 139651399532616) (lf 1253401) (lf 1253401)) (lf 105015911211163) (lf 53332690034775) (lf 3473717)) (node (lf 864779649745617040) (lf 140200551833775) (lf 132506789404841) (lf 10201636888)) (node (lf 8560118005452542083208) (lf 8486430125394151096454) (lf 69826572574799) (lf 11274616849))) (node (node (node (lf 927837191354318982) (lf 139650057355316) (lf 927837191354318982) (lf 927837191354318982)) (lf 12416639143) (lf 122609976533143) (lf 17114833137)) (node (node (lf 102815008792731) (lf 131955757547606) (lf 102815008792731) (lf 102815008792731)) (lf 95509714830349899919622172) (lf 1876069) (lf 3522881)) (node (lf 125906229436579) (lf 12953575613) (lf 9150666052579047833768) (lf 15435874309)) (node (lf 4094042157) (lf 1044949476249731208) (lf 140203773485231) (lf 14630469649)))) (node (node (node (node (lf 1597603) (lf 100065759117336) (lf 1597603) (lf 1597603)) (lf 11879702695) (lf 15906480331) (lf 2089209)) (node (node (lf 99516071190675) (lf 12483035194) (lf 99516071190675) (lf 99516071190675)) (lf 35737953443865) (lf 8120967193) (lf 3482023)) (node (node (lf 10805813397) (lf 128658162139236) (lf 10805813397) (lf 10805813397)) (lf 9298023808194401697948) (lf 16040927463) (lf 3539303)) (node (lf 100617059377319) (lf 112713432342723) (lf 68727060930637) (lf 12885426183))) (node (node (node (lf 110512261243017) (lf 100066832859176) (lf 110512261243017) (lf 110512261243017)) (lf 132503030849709) (lf 14966972619) (lf 1040509)) (node (node (lf 84023517438318590189256710) (lf 138551351017536) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 136901614280873) (lf 68725987057693) (lf 3375401)) (node (node (lf 12819095703) (lf 139654083887216) (lf 12819095703) (lf 12819095703)) (lf 106115691405487) (lf 62129454227529) (lf 3539321)) (node (lf 89464347826477860678565896) (lf 56630687899719) (lf 139104127590605) (lf 15704342535))) (node (node (node (lf 385041) (lf 105565196386356) (lf 385041) (lf 385041)) (lf 103366442524836) (lf 1744981) (lf 2089087)) (node (node (lf 84122774184073) (lf 125358553464916) (lf 84122774184073) (lf 84122774184073)) (lf 103366643761306) (lf 69825498701855) (lf 3424567)) (node (lf 11476983971) (lf 9371810785588751548574) (lf 132506789388489) (lf 12483338298)) (node (lf 129204361732267) (lf 1646665) (lf 140203907735787) (lf 12214255633))) (node (node (node (lf 401425) (lf 116560447045686) (lf 401425) (lf 401425)) (lf 855785096552431766) (lf 5839167561) (lf 17114734785)) (node (node (lf 120409073885339) (lf 14630518874) (lf 120409073885339) (lf 120409073885339)) (lf 106115557187741) (lf 1603340847750348836) (lf 3162439)) (node (lf 125906229502117) (lf 12953559225) (lf 131407546245323) (lf 16107217008)) (node (lf 11611234469) (lf 120410282221763) (lf 1974385) (lf 15301640209)))) (node (node (node (node (lf 1122437) (lf 116558433779736) (lf 1122437) (lf 1122437)) (lf 12819226795) (lf 14832738501) (lf 2089191)) (node (node (lf 117110136283283) (lf 131953878499386) (lf 117110136283283) (lf 117110136283283)) (lf 106115288719541) (lf 122610379350171) (lf 3195149)) (node (node (lf 14832345237) (lf 139653278580836) (lf 14832345237) (lf 14832345237)) (lf 1564735) (lf 1908841) (lf 3285391)) (node (lf 127005875298467) (lf 125907840311491) (lf 132507057873101) (lf 14227767303))) (node (node (node (lf 237585) (lf 117659019165736) (lf 237585) (lf 237585)) (lf 132503030833321) (lf 16040845519) (lf 1040491)) (node (node (lf 100615985504407) (lf 119860189937736) (lf 100615985504407) (lf 100615985504407)) (lf 136901614182553) (lf 139103053766861) (lf 3522857)) (node (lf 1318945) (lf 106115691372703) (lf 66528037642313) (lf 3416479)) (node (lf 101716168335497) (lf 113812943986883) (lf 8855504637150434525356) (lf 16643981319))) (node (node (node (lf 1433745) (lf 119858847760436) (lf 1433745) (lf 1433745)) (lf 846777897163456660) (lf 14765695124) (lf 2089151)) (node (node (lf 101715094446217) (lf 136353669906516) (lf 101715094446217) (lf 101715094446217)) (lf 68723839311931) (lf 122610245099679) (lf 3195197)) (node (lf 55528357437477) (lf 1581121) (lf 128108474212521) (lf 14228168788)) (node (lf 102816082649251) (lf 128107132035269) (lf 132507192058063) (lf 12885426193))) (node (node (node (lf 1450129) (lf 125356540198966) (lf 1450129) (lf 1450129)) (lf 31339772813337) (lf 8120967255) (lf 16712081601)) (node (node (lf 120409073868947) (lf 131956025983066) (lf 120409073868947) (lf 120409073868947)) (lf 139100906021045) (lf 128108474179749) (lf 3473751)) (node (lf 8412526040113556504708) (lf 12953460897) (lf 130857723322538) (lf 16912523388)) (node (lf 12685025453) (lf 129206509461699) (lf 13577312605488242360368) (lf 15704342545))))) (node (node (node (node (node (lf 1335429) (lf 16644186232) (lf 1335429) (lf 1335429)) (lf 8707709976289488486564) (lf 1053962173398221003) (lf 16175194321)) (node (node (lf 10403094675) (lf 138550679928886) (lf 10403094675) (lf 10403094675)) (lf 66524279136297) (lf 6510256201) (lf 139654621692096)) (node (node (lf 1286173) (lf 15435874400) (lf 1286173) (lf 1286173)) (lf 139101174472885) (lf 129757741613220) (lf 3424613)) (node (lf 56628003282983) (lf 13624713411) (lf 1941613) (lf 10201653272))) (node (node (node (lf 319495) (lf 126454038577176) (lf 319495) (lf 319495)) (lf 8781505959783715651750) (lf 5436465223) (lf 1761463)) (node (node (lf 6641530511650192507012) (lf 117660629778496) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106115288719513) (lf 122060556427418) (lf 3162383)) (node (node (lf 10805829787) (lf 139653412798566) (lf 10805829787) (lf 10805829787)) (lf 69823350956087) (lf 66528037642343) (lf 3482023)) (node (lf 8486322024707295297670) (lf 125908377247941) (lf 139104127639757) (lf 14630838362))) (node (node (node (lf 1417361) (lf 128654135607336) (lf 1417361) (lf 1417361)) (lf 1482805) (lf 62128917192777) (lf 745531)) (node (node (lf 118209782145171) (lf 131954818023496) (lf 118209782145171) (lf 118209782145171)) (lf 105016045559979) (lf 1135028616763637916) (lf 3375413)) (node (lf 106113677893785) (lf 140200551866551) (lf 128108608659657) (lf 3441023)) (node (lf 6789194545579406164104) (lf 127008023060679) (lf 69826572574823) (lf 17046757502))) (node (node (node (lf 1433759) (lf 131953475846196) (lf 1433759) (lf 1433759)) (lf 11437260579666835849238) (lf 5839052823) (lf 17114587327)) (node (node (lf 828750302635278472) (lf 125358687682646) (lf 828750302635278472) (lf 828750302635278472)) (lf 68723839311925) (lf 1144036915530023070) (lf 3408193)) (node (lf 125905424130211) (lf 11806208974138999439392) (lf 9150666052579048063176) (lf 1089632)) (node (lf 1053937981860438178) (lf 8560226109437932765320) (lf 131407411994831) (lf 14228267092)))) (node (node (node (node (lf 1597575) (lf 17046839422) (lf 1597575) (lf 1597575)) (lf 7449468967) (lf 14027432139) (lf 16175145137)) (node (node (lf 46732801122323) (lf 116560715481146) (lf 46732801122323) (lf 46732801122323)) (lf 66524816023605) (lf 8120868889) (lf 3227907)) (node (node (lf 10537361557) (lf 16912449632) (lf 10537361557) (lf 10537361557)) (lf 139100905971869) (lf 1612349146718330918) (lf 3408231)) (node (lf 96218610196643) (lf 55531042021443) (lf 68727060930661) (lf 12214255623))) (node (node (node (lf 1368199) (lf 138548666662936) (lf 1368199) (lf 1368199)) (lf 91882494582086001678942224) (lf 14966989007) (lf 2040041)) (node (node (lf 47832447000599) (lf 126456722931776) (lf 47832447000599) (lf 47832447000599)) (lf 106115288703129) (lf 1810525) (lf 3293455)) (node (node (lf 10671579287) (lf 139653681234026) (lf 10671579287) (lf 10671579287)) (lf 69823216705591) (lf 66527500754985) (lf 3424633)) (node (lf 89464347826477860678582308) (lf 8412670172895966150788) (lf 132507057823917) (lf 15301927012))) (node (node (node (lf 1679533) (lf 139649252048936) (lf 1679533) (lf 1679533)) (lf 11363464596172608667668) (lf 132505178579145) (lf 16980484285)) (node (node (lf 2214797335) (lf 117661971955796) (lf 2214797335) (lf 2214797335)) (lf 104466222637226) (lf 69825498701915) (lf 3522869)) (node (lf 864779649611399312) (lf 140200551833759) (lf 136904835915977) (lf 11275378728)) (node (lf 8560118009301034123400) (lf 8486466154191170060422) (lf 69826438324327) (lf 11275477032))) (node (node (node (lf 1187857) (lf 102266795671606) (lf 1187857) (lf 1187857)) (lf 105015642742935) (lf 14967038103) (lf 17114833089)) (node (node (lf 120407194837147) (lf 136353804124246) (lf 120407194837147) (lf 120407194837147)) (lf 95509714816837451367415836) (lf 1603340847951945796) (lf 3547567)) (node (lf 99517413531813) (lf 12953575609) (lf 9150666052578913616040) (lf 15436128358)) (node (lf 7315267629) (lf 113813212455107) (lf 9372026984762366017742) (lf 14630920282)))) (node (node (node (node (lf 873787397950718084) (lf 102264782405656) (lf 873787397950718084) (lf 873787397950718084)) (lf 12819243183) (lf 14027432133) (lf 2040039)) (node (node (lf 117108257235091) (lf 125356808634426) (lf 117108257235091) (lf 117108257235091)) (lf 66524816023593) (lf 8120770585) (lf 3547567)) (node (node (lf 12684894365) (lf 131956697071716) (lf 12684894365) (lf 12684894365)) (lf 9298023808194401632412) (lf 15638257831) (lf 3178861)) (node (lf 127005338443943) (lf 117111478853827) (lf 110016824881924623630434348) (lf 12886007872))) (node (node (node (lf 6198790635083801870468) (lf 102265856147496) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 106114751783081) (lf 16040714443) (lf 1024107)) (node (node (lf 87421443301523) (lf 139650862661696) (lf 87421443301523) (lf 87421443301523)) (lf 136901614280857) (lf 121510733455565) (lf 3408169)) (node (node (lf 14966579351) (lf 138555109113976) (lf 14966579351) (lf 14966579351)) (lf 106115691405471) (lf 62129454227497) (lf 3187075)) (node (lf 128104447402149) (lf 56630687883331) (lf 139104127590573) (lf 15704580202))) (node (node (node (lf 647185) (lf 109963242962996) (lf 647185) (lf 647185)) (lf 103366442524820) (lf 5704818709) (lf 1720444884026638398)) (node (node (lf 101715094462613) (lf 126458065109076) (lf 101715094462613) (lf 101715094462613)) (lf 104466155389082) (lf 69825364451415) (lf 3473719)) (node (lf 93469629776035) (lf 9371810785588751483038) (lf 132506789388457) (lf 12885991488)) (node (lf 102815948431523) (lf 114912455614661) (lf 132507192090831) (lf 12215001142))) (node (node (node (lf 663569) (lf 117659958689846) (lf 663569) (lf 663569)) (lf 1515577) (lf 8120885333) (lf 16980582641)) (node (node (lf 102815008776339) (lf 125358956118106) (lf 102815008776339) (lf 102815008776339)) (lf 139101174472891) (lf 13134568226422339960868) (lf 3227975)) (node (lf 6641602578041397330052) (lf 12953559217) (lf 130307900137643) (lf 16643981317)) (node (lf 12684992683) (lf 129206375243971) (lf 62129856946225) (lf 15302008932)))) (node (node (node (node (lf 1220741) (lf 117657945423896) (lf 1220741) (lf 1220741)) (lf 16040452267) (lf 15906480325) (lf 2089175)) (node (node (lf 99516339658901) (lf 136351925076026) (lf 99516339658901) (lf 99516339658901)) (lf 101717107974313) (lf 121510733373595) (lf 3244301)) (node (node (lf 14832607389) (lf 128658296356966) (lf 14832607389) (lf 14832607389)) (lf 35738356244535) (lf 62129454243941) (lf 3375473)) (node (lf 6715398561535624495238) (lf 125908377182403) (lf 132507057873069) (lf 14228185172))) (node (node (node (lf 368657) (lf 119858042454056) (lf 368657) (lf 368657)) (lf 132504104607917) (lf 8781650092566125297862) (lf 1040475)) (node (node (lf 118208171548823) (lf 13422559304) (lf 118208171548823) (lf 118208171548823)) (lf 9150449853405433594024) (lf 139103053766813) (lf 3178801)) (node (lf 53330676293663) (lf 140200686117039) (lf 66528037642281) (lf 3441021)) (node (lf 128104984289445) (lf 118210990497987) (lf 9298240007367613317292) (lf 16644104312))) (node (node (node (lf 1695889) (lf 12080382004) (lf 1695889) (lf 1695889)) (lf 1499191) (lf 14295793812) (lf 17114718431)) (node (node (lf 6789122479188201341064) (lf 138552693194836) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33539064504349) (lf 140202699612367) (lf 3277117)) (node (lf 55528894308389) (lf 35738356260913) (lf 136905372803273) (lf 14362001413)) (node (lf 129204361715875) (lf 114912455598217) (lf 132507192058031) (lf 12886089792))) (node (node (node (lf 1712273) (lf 126456051843126) (lf 1712273) (lf 1712273)) (lf 66524279136309) (lf 6510272537) (lf 139654890193136)) (node (node (lf 837756402579759250) (lf 136354072559706) (lf 837756402579759250) (lf 837756402579759250)) (lf 139100906021037) (lf 130307497435301) (lf 3318163)) (node (lf 8412526040113757855876) (lf 7121298999747529801888) (lf 1071986469458493610) (lf 17046741118)) (node (lf 15906250925) (lf 129207314800843) (lf 13577312604388730732592) (lf 15704662122))))) (node (node (node (node (node (lf 1597573) (lf 16912449553) (lf 1597573) (lf 1597573)) (lf 3288719399) (lf 1679437) (lf 16175177961)) (node (node (lf 10403111059) (lf 139650191573046) (lf 10403111059) (lf 10403111059)) (lf 66524279136281) (lf 8120967253) (lf 138555110064320)) (node (node (lf 4093911069) (lf 15704342624) (lf 4093911069) (lf 4093911069)) (lf 139101174472877) (lf 1062977070777794724) (lf 3457381)) (node (lf 56628540153895) (lf 13624729795) (lf 62129722712165) (lf 11275395112))) (node (node (node (lf 581639) (lf 128653061865496) (lf 581639) (lf 581639)) (lf 1450033) (lf 7449731143) (lf 1144050660230742198)) (node (node (lf 7822122132367603810436) (lf 119859653066816) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 136902151184567) (lf 999920078253801626) (lf 3211535)) (node (node (lf 10805829783) (lf 131957099724906) (lf 10805829783) (lf 10805829783)) (lf 69823350956063) (lf 62129454243913) (lf 3252619)) (node (lf 1384489) (lf 7822338331541218279556) (lf 139104127639725) (lf 786439))) (node (node (node (lf 1679505) (lf 131952670539816) (lf 1679505) (lf 1679505)) (lf 1387141674337476644) (lf 101553310987325458780586000) (lf 2072701)) (node (node (lf 6715326495144419672198) (lf 136352864600136) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 105016045559963) (lf 1135028616360984732) (lf 3391797)) (node (lf 725166411895472272) (lf 140200551866543) (lf 128108608659625) (lf 1187845)) (node (lf 8560118009301034123428) (lf 118211393151171) (lf 62129856897103) (lf 10200743953))) (node (node (node (lf 1695903) (lf 136351522422836) (lf 1695903) (lf 1695903)) (lf 105015777091735) (lf 1540282755446259734) (lf 140203773386943)) (node (node (lf 828750302635262088) (lf 126458199326806) (lf 828750302635262088) (lf 828750302635262088)) (lf 68723570810925) (lf 1144036915261587614) (lf 3440961)) (node (lf 99517413499043) (lf 106115691421881) (lf 9150666052579048063144) (lf 15301640197)) (node (lf 1053944579064430763) (lf 1044945627757707400) (lf 131407411994799) (lf 14362001425)))) (node (node (node (node (lf 1335443) (lf 92369177608216) (lf 1335443) (lf 1335443)) (lf 7449600047) (lf 13758980293) (lf 16174948529)) (node (node (lf 46732801187861) (lf 117660227125306) (lf 46732801187861) (lf 46732801187861)) (lf 66524279119913) (lf 8120967241) (lf 3416479)) (node (node (lf 12684861595) (lf 17046683744) (lf 12684861595) (lf 12684861595)) (lf 7084401006900703232156) (lf 1612345848116068390) (lf 3424615)) (node (lf 100616656707747) (lf 55531042054213) (lf 62129722662989) (lf 12214919222))) (node (node (node (lf 1630343) (lf 139648178307096) (lf 1630343) (lf 1630343)) (lf 97318524526761) (lf 16040730831) (lf 2039993)) (node (node (lf 47832446984211) (lf 128655746220096) (lf 47832446984211) (lf 47832446984211)) (lf 136902151184565) (lf 68725987057755) (lf 3227927)) (node (node (lf 12819095707) (lf 136355548954736) (lf 12819095707) (lf 12819095707)) (lf 96114251527134608856825886) (lf 57731273269289) (lf 3449251)) (node (lf 89464347826474012186542088) (lf 8412670172896167501956) (lf 139104396091597) (lf 15435874311))) (node (node (node (lf 918828892453732484) (lf 100067638165556) (lf 918828892453732484) (lf 918828892453732484)) (lf 103916265447573) (lf 1080978823360118928) (lf 16980353213)) (node (node (lf 2214797333) (lf 119860995244116) (lf 2214797333) (lf 2214797333)) (lf 104466222637210) (lf 69825498701911) (lf 3359031)) (node (lf 11208532131) (lf 7084410014100092207262) (lf 128108608430249) (lf 12080685108)) (node (lf 8560118009301034107016) (lf 8486466157489772093574) (lf 69826438291535) (lf 12080021521))) (node (node (node (lf 139273) (lf 105565330604086) (lf 139273) (lf 139273)) (lf 12819292327) (lf 122060220711062) (lf 17114800369)) (node (node (lf 102814874558611) (lf 138552827412566) (lf 102814874558611) (lf 102814874558611)) (lf 106115557187765) (lf 1603340847951945764) (lf 3227973)) (node (lf 125905692598437) (lf 12953575601) (lf 1925227) (lf 15704342533)) (node (lf 7315365933) (lf 120410416455883) (lf 9372026984762366017710) (lf 786449)))) (node (node (node (node (lf 303109) (lf 105563317338136) (lf 303109) (lf 303109)) (lf 16040468655) (lf 14832771277) (lf 2040023)) (node (node (lf 99516339626131) (lf 126456320278586) (lf 99516339626131) (lf 99516339626131)) (lf 66524816023577) (lf 1794139) (lf 3383707)) (node (node (lf 14832378013) (lf 136354743648356) (lf 14832378013) (lf 14832378013)) (lf 9298010295745849426076) (lf 128108608413863) (lf 3309933)) (node (lf 100617059360931) (lf 125907571876035) (lf 132507057873125) (lf 13422362631))) (node (node (node (lf 7379382255801213173892) (lf 105564391079976) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 132503030849705) (lf 14966972615) (lf 1024091)) (node (node (lf 100615582834835) (lf 116561655005256) (lf 100615582834835) (lf 100615582834835)) (lf 106115288604825) (lf 139103053766869) (lf 3424553)) (node (node (lf 14966841503) (lf 139654620758136) (lf 14966841503) (lf 14966841503)) (lf 140200686117051) (lf 66527500738633) (lf 3219847)) (node (lf 101716705222823) (lf 56630687948871) (lf 9298240007368016167116) (lf 16107044871))) (node (node (node (lf 9961593105864873607174) (lf 116560312827956) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 101167217803412) (lf 121510330671253) (lf 2089199)) (node (node (lf 88520954929289) (lf 128657088397396) (lf 88520954929289) (lf 88520954929289)) (lf 1548349) (lf 122610245099727) (lf 3522871)) (node (lf 1351717) (lf 9371810785588483047582) (lf 136904835899593) (lf 13422862408)) (node (lf 129204227498147) (lf 128106595147973) (lf 132507192090799) (lf 12482723857))) (node (node (node (lf 1187977) (lf 119858981978166) (lf 1187977) (lf 1187977)) (lf 35737953558581) (lf 5839167513) (lf 16980582593)) (node (node (lf 120407194820755) (lf 126458467762266) (lf 120407194820755) (lf 120407194820755)) (lf 103916399665325) (lf 130307766132933) (lf 3342663)) (node (lf 8412490009117514285188) (lf 12953559201) (lf 131407411765419) (lf 16644087928)) (node (lf 15906218155) (lf 129207314784459) (lf 13577312605488510992464) (lf 15435874321)))) (node (node (node (node (lf 1351813) (lf 119856968712216) (lf 1351813) (lf 1351813)) (lf 12819226791) (lf 15906611405) (lf 2089143)) (node (node (lf 117108525703317) (lf 138550948364346) (lf 117108525703317) (lf 117108525703317)) (lf 101717107974297) (lf 122610245001371) (lf 3260685)) (node (node (lf 8117414157133615939732) (lf 131956831289446) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 69823350956091) (lf 66527500755045) (lf 3408241)) (node (lf 8486285992611741450374) (lf 117111747322053) (lf 139104127639781) (lf 14362001415))) (node (node (node (lf 630801) (lf 11275075624) (lf 630801) (lf 630801)) (lf 132504104607913) (lf 1712209) (lf 1040443)) (node (node (lf 118209782161559) (lf 125357748158536) (lf 118209782161559) (lf 118209782161559)) (lf 9150449853405433594008) (lf 139103053717709) (lf 3211569)) (node (lf 53330676293661) (lf 140200686117023) (lf 66527500509225) (lf 3473789)) (node (lf 101716168319113) (lf 127007083520195) (lf 1957999) (lf 16912449543))) (node (node (node (lf 1302663) (lf 125356405981236) (lf 1302663) (lf 1302663)) (lf 1396149973103861798) (lf 120960574849172) (lf 17114718399)) (node (node (lf 720660063086346376) (lf 139652204838996) (lf 720660063086346376) (lf 720660063086346376)) (lf 68723570860085) (lf 140202699612319) (lf 3277119)) (node (lf 55528894341157) (lf 11806208975238779568176) (lf 136905372803241) (lf 14362386518)) (node (lf 129205167055019) (lf 128106595131529) (lf 140203907735759) (lf 13422362641))) (node (node (node (lf 1204243) (lf 128655075131446) (lf 1204243) (lf 1204243)) (lf 35737953558569) (lf 8120885321) (lf 1144052860462170304)) (node (node (lf 981871590655615122) (lf 138553095848026) (lf 981871590655615122) (lf 981871590655615122)) (lf 139100906021021) (lf 129757943210180) (lf 3473761)) (node (lf 1368103) (lf 1597507) (lf 1071986469458493610) (lf 1187847)) (node (lf 12684992677) (lf 129207314768067) (lf 16175194349) (lf 16107044881))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25f4363499d85be091a4cdc7430e152666180804e932f140c280841d0b5a013a4c4c1e10b0525a61ff81e1002904e620981f7009d03ae07589070c8218d4479890d027226244b480eb120e265c09c8641094a23ca4c4c997027203ac483864111e6129407589070c6a243417f87f10eca0bf402782f51152265c09c863b121e190447987a901f6184c30d866b0942242c482890907e617044c4801492d325a4328499781d6241c31d8659121d265620984a88d6706b438587430d65262607589070c6a243416b82fb0592262442e413981d6241c31a890d0c8223cc25b863b0271261e30e893a93031c0c4bec73b0e5525b605880af03111b5636a85e38e4a1c421f8c2cb095505360ab850481d7261c48680eb12fa04e6487861d12d903ae4c3890d01d6178c0ec87f10eca04e420884c1009d04e64c3890d12fa243c2f180eb0aea077c0f081d90fe21ea43b2865113020b2416282f505fe005402783f1081e01ac22f8659010602540a6813892fb261c48680eb0bc6077c0f081d90fe21ea43b2863d12fa23cc1ff83fd07ee0054035804f01f612f44c849938116092a4c3c0eb0bc6077c0f081d90fe21ea43b286330c6e243c47983ff07fa0fdc00a806b009e261c07d8349023a0b3a4c8c2cf131704dc252498781d6178c0ef81e10fe21ea43b286330c6e243c47983ff132600544bfc0fb09491c1e19a82ce88e711cc45e468f8d261c1a056c0ad04c10e3e0c3825e81d7178c0ef81d90fe21ea43b2898b01d6243c319863d121a23cc07c80f300d6259c0278579097610ec25040eb9316178c0ef81d90fe21ea43b280eb121a18dc47980f901e6264c4bf804f094203be20f857881d7178c4c5898703be07843f887a90eca2644328861b0b0a259c2cf85990cda19a448280ef021a03ac48189091152242c49f801500d6187c43c828312aa1cac347870309da0e2c1c4845f07760e3c46849919316195c3f887650222259c2bc498b930e262c25588f30c7a243c32d82ce9317178c0ef81d9131623cc31e890f0cc2261c167498b8fe21ea43b284a91326243c319890d131612f402749878bc6077c3f887a9059226444878987121a18dc47984ab1327137c26e806a930f264448787f10eca261c32b85789323178c16481d90fe21d94319863d121a23cc17f804f131712ec25446978976013a2f1c5e305a61ea43f88697121e262c4bf85830af6178c3b28987121a18dc47983fd00d626361a382d493171a5c48785e306920b524c3c2ff12cd26063f8876507fe0fd44798637121a0bfc17e804e8d2f178c3f887650c66243434b82d312fb18cc48682ff13011a5e2c0896705fe0b4a2f1c7f10f521d9434b810f0bc603e44b5897f121e18cc4c0890d12ce16024b5c57b0b06080c209804e8bc71a5c08787f10eca23cc2f1863712f91a5e3f887650d2e03ec07788f3059a18dc4b5890d12ce15ea4c2c38b08b91a5e3f887a90eca1a5c07c80f3059a25ac2bd858312ce0ff4486806b0c66261234bc98d12161d943d488f30c7a18dc487890d13160054166831b12d60d1419b857b10f222a42c285990b3e0a0c48489030a62254c394872b0d2e1a3c367870304be261c277498b93220b344b5898b0b052646479863d121e0d24166498d8eca1ea43f882cd025e25ac2bd85830826262c00a898d01e60ff4027806b0402263e10f8154931b23cc31e8637121e19a4486498b8fe21ea41ff83fb11e601ac31e8985868e243a4b5c12f0fe21ea43b2822300d617a421a890f0b0218cc31e890d11e603cc4b345e391e618dc486863d121e16043f887a90eca0b5c08782f505fa0bec454804f10ba0fd41f8898501ea00542bd85bf0ba6178c484890512d6262614685250c561ca439586970d1e1c2c363850d048e261e0bf815702a92616479863d121e1fc43d4806b130717ac2bd49818fe21d94319863d121a23cc17e83f7009d25fe2f585e900d51a9e353869b80821a2e345869a92fb259c486497b8b8214324bcc3ff0b0125de12f89758e5225ce3a186ce92e314c427749698c76243c07980fb01f21fc43d4876512d201ac26e84a107f20fbc00a804f03aa16d410085b1059a240c484831b068a0cdc43c88a912d60a0c4a987290d2e1b3c12f817f02a925a631d890f01e61fc43b2834712d2104c027896f83ee0b324b4c63b121e25a425084d912db19a449d496b8cd2242a4b4c63b121e03cc07d80f90fe21ea43b2896900d60d1c16681d103b6013c00a839908b125a63f887a90eca25a41fe843307f20fbc48384a50c6a18ec321890d121e224c07d80f3002a013c0ea82fd0cb60b324b4c7f10eca12a425084dd0876243c31f863b0c66224c483890d01e6259c32882c90afd259e2d385a5009d25961fe896389ba12824b0c2ef059d0e3e1c788bc92bf0eec344c3f907111386270893a831306240c5800100ae1a2439b86a692bb1a9c02b495b8d221cf24acc3850af1255e15480e492ab149431549538a6218aa4a8c0a108b9253e146886e929b21bc4a5c2951065252646a852511b1251e49d8459074625164a288e3091e22e24a2c47b08fe22f24a1c94110de0a34427494184fa0a0c429493f927e245c490851d125d24fe49f89110a4a245249fc51f0a62247a49ec8e508f6240a49dc93b127a233423d88d0927b121c23a88e29277236c47684711215) (q (ReplayFast.packedGroup 6 0x8ac22086bc952f0b5c1664a9585ae022c1244a9382a205ea4c9c61312d319dc36fc6df11bd1d0e0a982cc8ddf00cc07246c78ac624ea2bec6c70afa237a360c1f3059915f62be86c10cee1b7a363c57d08c619c449d46c188c624ea2bec8cd0afa188446a457d919a15f436386c08dbf18cc46e46c78ab6182442b8a9110e6185c46d827d0c561cac39d86c70dde2a22197c5c70b92015c36f832e8ddf00cc07180e501160dec1258157039d1b063608a931512236a367c1e105991b06469857d119a00cc0728a910a121e741bd83770d8215840e681cf029e069410c82cc8d831d6c01980e301ca044c1bb861711b60dec0a18a9110e60d6c3ce87e30eb21f9446c861d11be19f4360895304fa215c4b08093059a03fc4ea815103e61a5c00a804f0ca20ef41c9841907c51b062e283d3034e1cac3988a950e761c942c785910e061c8c3888a85139a05fc0c583b1038a055c278838b07020e441f186ef087e1c9c2fd86c1045515f6466857d0c2e236c548887301562a2430488570ab600cc30b88db04fa18ac39587290e761d0c36386cf04c605fc0e681cb06f6055c385c99301cd18260b889d48afb2a4c46d8a8911a62a5c46f8a910a1223343ce875b006602e44b488d9047e15840e781cd02ae05fc0a78015034a0ef410c822107ce0fa41c583130c1213c42be870111ae1d0c2e6870b0a1925a646680b915262a5c46f846d1536237417a82cd0f3a1f943ad863b0c7a235c46781d90d2e25a42504a9d828a039a54dc5f31533191c33e4a978c3a233254ac72b0e621cec39287030e461c4427785f90a1a055c113817f03892a4e30b88cc828f0494085814695231864547c62512752a3645b847911a12a2e23e88d09513206c24988d0950f0fec1c449d1874213fa39ac2d5059a043c4b546f38b0a17f22dcc5ad13a116de2db804d0b711af61dc86bd0e6a1bca542c5c50a192a0e29a8a0886a7012c02485ba86a30d4c032835087930f2421584390c212a0626084bf009d29fe025804d061d29f628f862b1352143a53dc25704a604640534a7984fe0c7412f4a7782ca14024e3c02d138d29d600e802108b929c60ae8a71144d29ce3de806a8d4b1cd43524a719356091a521c3850805276e28589db09d91cbe19b8686808f2874023872f148529be309880c948720243198a431019298628e84ec946f2874023872f896e1fc423887e48e0b1cbc3824a1d8fd228743f48a610c3a28da536c63310111bb62e68a1a8daf1bb436b4a6b8022021c5004a698f9202fc3ea4a678c5219f2508c32d063a28444064a6589261fc2531c2b706f9298602384b714bf29143f840478fe2011c4028a390fda18f430e880c94bb18843f44a5b8ac60fa2519c6170fd1011e02387ed0cd218f440640478086011c2624a179466285c3ea4a598aae268252bc48f0fe12956392872294a718542f84a518aa6256a527c58709dd25b6130896d04bd1aa63548056949b150427f4a4b811602ac06e4a49802203ec5004a47896e24ea522c4870fc9290e30987f1100a187451cc47b0fd128365068a390c262012520c7c901420ab40734a3994721fa451fc47b0fe128f624c86638cc615e24d0c07d00ee268251dc5f10af128e630e8a0d941a28de4048633101928d618d82d706f928ce03c807704ea09f414387d10f9202840734a0d941a017402c84b709c928c622b83e2945f17042854a2d89261f22503c3b1140d261604589849457026c12c4a1580f201dc13a8283052e28543ea4a29857a02841604a2782ba13ba4efc9df0d9d287e0ae84f0941b28343f88a1f0fc928962a185f0944716142764a2180fa01dc1e2854d07d1287e2438a1d8c2e201250dc1870a191b4e39786d28e1f1cbc3874a19817e0a940724a1780f201dc13a8291142b1f24509c0bf01c9284633687dc941f01e403b8275052e03943e44a0d8fca1fa450684751009283602e8059008e010c2738669098d282e1d883e2941308a42fc4a078b7e142a502c98109dd280e33488049403100c25546eb80f601dc28d8539039e1f3234ac6950dd527fe22285fc93fb173428649fb863a09824fcc38b08bd27de2c2865093eb061c28749f38cea20024f8c675101127be2c3853109d91a9e353805693db0b641b049eb82fe14324f4c28d05b2091a34cc69900810c4e1c2840f07590c461898049062126c618489b093cf106c1d349e588360eb234bc4bd0d2d278e182825493af028407046cd8d9a275c31549e1831a072a4efc7430e0127760ff825693b7266c38046df8d561c6c36f4737897e194236dc7370db527661d9850a93af1a5439949d585de094a4e9c2ab047e0df24e8c5ab009d1aee34a86ba8d6f1cbc35b49cf89a2195200bc019002e13c24adc3a309fd16c62d785b08d93256c36449cd8b8a142a4e5c5c50a3a14324e4c9c30d69271e10f806a8db31b6417549c58e761b1a4e1c73b0e0516c62d8804e8e5b0e7c22c46918d221cb24e0c13706ad26fe17a82ce937b0bec16749bb8e62178c28646b9874a013a349c6930d7126e626b83fd095526de2da804e8e731cec39c49a393461ae24dac3ff095526ce34a86cc93630c1c02749af8e5626b639d86c7049526ae34786ca8e831d0c3a049a993361ca24d3c5fb134b1cb4397872093471c9439849a187460faa37ac7270de9267e1d8850a92fb) (ReplayFast.packedGroup 6 0x2bc630c887295df0e8c2834aed87461162575c6250f190836106888295d3054c0f14ae78d6a06b2106c453151d06ce037807303650826104820d03592b960eb857a811f023c1244ae3801a00240164ae18b2e2b7256fc5a30a092b762a0850095b7163c22185f695b3057429c86cd8d9a091a56bc9c315ab057427a4ad384922b46045845a959f10cc3914acd9356092a38cc59500821c623fbc7f70f5e1a9a565c15d130b270c4e284f1130a092a564c48f119505660ac8246956b249c22288c288e72ad423988d0956b11c455a4ac78aa21402562c3a311951fb63f6800d0012002c3564ac38c7e1914480483195860a541468830958720dc147885295832b04142828f109d2b06418827d10651dee16c877a89ab18fc31e8890899b2b0426688f309aa238a266c4cd099e2382560c90f11e2132c4804abf83a615fa55dc42d086e0fa255bc1e10e692ab6051830304a92a8e55188330532204a551c287050a203a549c91b0a722132538c5b9009e0e942824a43843a08840aa4a2783c22a342bd4a0d951a15e24fac0690866160c3b681e293cf18e431a889893cb10dc2198388939b18dc31a88f8937f24b42c5891a933b04c407e49698b1613b23d8c7b1124e162c48a4823909a24944fa8886903310ec2f8806509cd1f16031805f09cd1f0630086070af11ef631c84958c662282248c4910f7a123c24a88208f7b22f424988188923242c4158491118d1ee61cf83e28f331e843cc47b58a6a14f448b403980ee00e23d8c5890b1a244a3d6c9030926208a3c2c87b0f0a213a3d0c7a111c6120c41047a988ba046c22c4781941a12d43c047a58c6e18e444847a188f6124c40e479d8e9e11ec3ad4799921623b423e882a8f2b217442c847b10cd1e4602580fc8f1f15e43b685bc8f17141435ec1510d791e1e29e862a8f0b05744ce4781893212e43b6804e8efb095c12a81ff02ed1dee144877782ba091a3b9c31d04fe0d7a3b8c3ff07111db62bc81f70b051af60f9817489d313a435e85fc8ed3148c53847638a3a273200ac77300291d6e3af87a08eaf1d6c3ce47558eaa1e523a8c7510f1d1d4e3bd87a48e9f1d943cc474d8eee1e423a5c77d0f151d263b887868e771d5c3c247278e9e1e0238dc74b0e4d1c463b6871a8dfb1da437e46e18e9a1b82357c7530d5d1ab63b186ac8d570cc44df40298e921aaa00dc01b0051007e00f873a80d708443884039803600e201ac01b006900de00d8036801b0034035400b801601aa004c00900d500563dc80148f431e8400a479d8f3a00523cac79500291e3e3c780148f4b1f0400a47998f5200523c8c7bd00291e2e3e280148f0f1ed400a47858f3200523c0c78b00291c9e3c280148e371ec400a46fd8f5a0052370c78700291abe3c880148d5b1e9400a46ab8f020052030c0610029017e02f8014805f00bc00a402d805a0052014c0290029018e0318014805700ac00a40418dc2010202bc6fd00ad1a7e38d869e8d1b1c6c34640018e4e0002351c7270d5d015e35680568d3f1aac02b40418d46010234ec69d00811a3634f804080031a34000432f8b8a0cba0c4c02503110f2601783c8928f18a44a3494985761bba1dcc523144d02ce01180b2845b01cc1164391804e0ee200cc0190721111e03a84468e7707cc5494725855e2752388c07b0e2118261558608804300844f34451804227921e8c02f07a10f3601783cc879f00bc1e743cb805e0f2a1d5c021075500e60148038889f01f422840a580fa113a00ec01d0149029e00e80a681530074054424380f6090a0a5c079029500d60148034806f00a401b40c78056031a0d1c02d03450676016819c819300ac06443a780420e9a120c07b048105f600f817c829301e40a441a1805a06820d2c02d0349067e016819e875b00841d643a980420ea21d7c021075d05ee00f817a82ef007c0bb4179803e05e20bac01f02e9051e03c81468e47103c521431380420c4a388c1f104810a2e0a0828b06c115f608e84c7009a0c6215cc2b912d215f43ce87e506660cd40358aa311a11c0e1fe84a08afb23444b48aa705720cdc4b4867d11b60dac46c833110e6237c3ce87e506660cd4035835b034e1f8c3cd88d50c4e252455685c508c6234c2478abb10ae09f44aa872b0e621cec39287030e461c442be863b0b0a18f455b88d7119e076455ec3fd0b012aee3ce87e505720ccc19a806b066e237c1b689d502da2ada55cc44907c52ade3f2875b0c7618f446b88cf07fa1a5c26b84a092d30ae419b8968956b11e445b4ab387fa15e2551caa311b52ab615c833711be1e743f28333066a2ab40354ab187fa17942bc4aaf88f22332556c7e50eb618ec319863d11ae2374467859f07fa160432881d90d2d2a8e55188d111b61584225893b09260f0440d8aab80660fa2554c3fd08790ae65548aa705712aa630a82b8932700cc07342b98572264c46d89490ce619e436f4aa78c4224ea552c57509512a8e24788b6954318cc46f4a9f82620b3a546c59b0b3a013a542c1d905991a9635280568dff07dc0f2420f841e083412f46a180821bf4350468b8d2218aa15cc68b11b60ae435fc8b7091e234235ec7230e4a1bfa345c617119a0ae4546422b8456010434586be8afb2a140c586bd13990ae62be82b911b60adc5444a9b83be0b3235ec4ef09da17e42fb815f0702))) (q (q (ReplayFast.packedGroup 6 0x2ade0018ab680c3000c03047c580061f12506c00314191e06001878080bf000c02f402b800600aa031c00300c500be001802e9503000c54045b9800616e239ac0030e692a360018a8c94f7000c53d45b1800616c24d8c00313611a5e00186968273000c09c49978006265a027c003009d25ae001896a92cf000c4b34b7184f22dc25d9c40f08012eb608780fc975719dc3a68bab0c4a1e725d5c0030cda19dc3a6874f060a017c0318bad0ca22eac272874d176618843ce4bb3800600ac017846f0c4d28c608d8a3109852ec60f981e2975f08e40e24bad8cda1d2c0168ba8975712dc2438756974f07cc12c46cd822203fa0a0c27d0d9900b60a0802c8d5b1d5c186c4870e9d0506001859f0b32005401489670b4e161435687550c3e2eac3a8402d800600a44b3830d02821d342c2859f0b4e166400a86ad0eaa2eb437e874b174e1d444a9802d0b8a188c3884bad84ea0a5c12a809d0e3500b6001874b0b0a167c2d3802912ce166400a86ad0eaa1ca43a0802c974f000c3a585850b3e169c01489670b320054356805f00c209741ab863f174e1aba356c66d0d592eae00181410e9a166400a859f0dfa00a44b385850506254c39589c3061a14c43a784ef02ae096404e8b96828319a40a049ff84aa096415981768283000c30c87510052259c1868599002a16942d3859f0b0a017c030874b0d5a0d5c3aa83250282095408689bd17590506001830d002a1bf4017801b00c60ad4159871b0dc205dc114853504b2028c1d6874f014a0f8c0a0873b13fe1ba2356c74b0d5a19dc3a646ad8dfa14c45d586ad0e9d2eae39589c317562eb631f86ae97570c345d582ab02ee0964086836d13792eae37e89d502ae13ba356c62b090e09d45568756805b000c014863f0d5e0bec5d4859f0b4e259c01686550c7a132435680f305a615d434b84a6805b000c17d802d00560c6c19289bd0ea204341398259053a05da5d4c63b0e912e9e4de863d01e61ab2104c2e50c9106160c282090a192e962f38b8c974719d43a942e185c2057c126476985b21da25d0c3b114f929d62508765887615e23afc2fb04b1056622285fa800f0b840ac4005868e0b32001c003000e001453a875f000e00140018a750006001400387650c2e2e7e243874c973b077c16a446b88d60f8a5cdc22306ad26360ef898c811f0b8c04749ed84ee0c744f6475f8ebe11c43b24b9985d61a3436e4b9789261c6a1b3c25706ce09625cac61d0f392e4e3ce874c939f178c39889549377061c14289bb0f0d172e2e589ce820f0d8c083835e972316fc32a4b8f83260ce41394b8d83be15ea53aca750ead2e2e192825e971314e4502c15d140a18aa5c3c13702620b424ffca5513fd2e161d98a2e824f039c071812702912cb61f38b2d07d52e0e21984a8970304ac0a44b7f8b4616840274b7d814209525bdc30b061a013a5bcc0f309512dde1c183d096eb07dc1694b73859e07d416a4b718a3a0ee43b481870e020b944cd89730a1a098c12f8123065d2dbe2fb89a50c551bfe16782d304361bfa191c1710a01082e130820b06461a925b6c2a1053e1e625b5c0eb0c8a224a5b4c63916cf03ac4494b658fe2002c004874e96c70ab44ea4b61825a031a105c2610416098a35cc45b08ba047435c4999955a26625afc03307cd2d7629c862a96b7002c006802a95b30a3c56c4a4d874a29325acc679114525f64be8248811b14c44204001811a00025abc3d707060ea2527c53502ba293a5aac15d035d2d4e03a80730bf526de2d989b68df306cc0ae87f2888f111c02086f896a30a3c14488b082830a4c0a08362830306042864b4f88b22d361c2840f07511dce3b9863f10d52c16249885c863f0c7c58247738c721dca5a5c485121d27e6465890f08f22d223b9c63f127227e4487877311be11c45a4c61711e11dce4268677116a19d4499822905b22d244e286e50ee52d264268677116a0a2416c824901162d0456147738ee62d1e30c8886968b11e446549f98c7e243c49b89f91687121c46f4af98886102c2fb49f98c7e243c4268937051e24e44fc8679116a0b6456c891b0b522d0c39589c515f12d0e315848f0a36256c4654af9909a24dc14788b505b22be257bc90f167e2b224fcc63f126e213414789330a7a18ac39589c5138624e457b891b02ba092c04589f915852bde31f884d051e24cc29e862b0e5627144878af70c96123c46583a308ba022c0a6c14d04952bde31f8af7121d2c7e04f8b408103020405949f9896e27e458f4af995b2092457c891a968312dc22d4b3f896e2bb259ec09f08b52cee249890e8b27164c2fb4b398a0214142ab83a6966f18643e946c98d92092259ac61910e92cce312879e9663185c3f349cb82fe272a597c47111dd2cb621580a4965710c42014b1b96361282594c59709fd2c9e0fa857a964b141435e8580964715042d4850096432c4c22d4b1f851e2b6429c8ad513ef0b5c4fb4b1d88f623ba58dc13109512c6631287d2962f189443b4b158fa62c463128b1096270434042801c962311ec3f34b0f865a2c36296818712ee18aa585c62510f12c262cf8650960f121c4394b0582820d82581c7d1001200340058726960311ec4784aff822e039a57ec8d50b8a236257dc52309e12be60458ac5891e2b1422e4af7891e2bb44654af580161b82579c00b0e99) (ReplayFast.packedGroup 6 0x97c130817f0156071406e815713d21f4412886db8ca2161427746d78c3e1f5203ec80500fa297a2e5c99f07c501f6014880d00da19b413a88050e261f740ad872b138a28dc02187c900fa0b5c5f7845a80fb01b4014880d0cda201438987dd02b61cac4e1806d146e19440368585146e1c4c36b845880db201402187c900b6016402e880900da17cc2c68687008e2c0c03e8275056e2e243e6407d80ba016c02c8047160601b42f98687101216344028029101a1fc403d807900fa0cdc1be82d70b961cac3948739138a25cc32484b10fca28e402187c90c4a1f5450b86da8b97017402d8059008e2c0c03688050fe2254c24385ca80fb202431c87d8808f201402180470f9101b640280430f92011c400880900fa00a440687470b1619cc3ee805b00b2017458182e50052203440086730fba2014146871300861f243f8847b091e1fa43f085610c421f343fc815d028201b43ea474780fa00a440686730fba1c4c40280430f921fc402d805900ba11ec24780470fd21f845818a150ac228143e6471d83c215ea03ec71d0052203433987dd0e2620143f8807d00ee056c39589c3091e1f8436b83ea8e3b00a4406807d00f616142c58bdb0c211c4e4028029101a147c30d87f8808f1fc4243804717aa1f92375c0a104b11ba634786e38e6218aa170c00f015108b615880a11325010e1168801005220343f8866f008508b611685f305c21a1c0148a6e85c31fc4014880d0ce2010a116c029101a2994501404389262012014c22d100a1fc451680430e5225cc39589c500ba016c02c82e1160608b440280290fba1fc403c8077090e11ec02387e50fd2286450b87d50db60adc3e6815d15a2092a36dc07b00f201dc07280e701562fbc51a82608087017402d805905c22c0c11688050fe2124c3e48043090e18ac2e5c47b0fca285c3f4404385c208b440280290fba13ac022851b0a721f3415b80430dd50b86116880500521f7417085cb0fc91b5e1c584ec8b971fc403c807709262902170c22d17c22012126c9c309d908b601487dd0c6619dc404406d817e147c0ad872b138a270c03c807700da016c02c874700ba037c0728bd901160aa458182e10f9a05745c48afb049a102c17182e50e31060e0f5822c8087010c0bd40298fe2172c402847b030600a22e5c6190051060e31287e882b71fc4315847b141d041e14a8b5c80531fc43bf806d0e8e1f5419280290f9a09fc3fe82ed0ff2056c402853916ba1cc4394873314aa1d044b9869513d619545c5880109a2134c0c1822915062b6c35281070b23164434c42ed84fe148c0c3850d0e261b5c5c5415b94da00a43e6815b0a6a27ca0adca6d0cea20043fe80290f9a1f5419287f10452056c37486e314aa1d042fd8655088a133c3f08a210fd1056e01487cd04521ff45368a370c8e1f5413f83250fe21dfc036810706c60d7c09e82d70ca216142fc87210e3a18fc38286d30e8213bc5c585cb02b605740c182ed0db625723fec9770ff218541ad8653100a1a143ea80290f9a09fc29c8a6d146e016c02c805d0ffa2c0c0ae8b8913ee05023fec63f0c761f643fe82fb13e3166432849778faa29b401487cd04fe0c942e28187100219d4402897714b91fb63f2861717e500a652d8801005227c4402404380f601dc0e7814f039900a63f8847b0faa296c4008bf50b7e0a0c52e872912e61cac4e287e90c421fe42e687fd14da016402d805d0faa18f43f683250ca60d6c1ab85990af215ec1ff80430c7e09843ec80ab03c226f40148b0301122a54167404380b2010c5fc800f03c203f25fcc05b008a00a407d81e297ef0e1c1e54a5d8fe218ac28f847b14ba1fe25faca5b10021f543f8807d00ee2fd4402828313d61d14348862b0a36147c29b847b0ff21f841f483c50fd127ae3ea8283064a016c329805906b60d5c02e86330caa18ec31f863d101213243fe87d90fda28dc2cc84a1094a0ffc07d802903c22f3c2bd82cd1606174416b87f90a3e18ac0a0873102ae178c4f5815497eb296c40089f18c6627c252dc7d5064a1fc403e807717ea2fdc40286170c2a1fa43fc84cf0caa1d1438784790ec61f841d88a5a97ef17cc1ad86530c521a125fac7f10b8a1fe430a8621147220125f9c4710fd12fc60d281c497df022c12480a10fa12fb6172824884cb0a0c1324beb8c320d5a5f4c0a704b129a61ff84a0941f0a0c507829714d21fa20f6c1ed06bd2f9e32882d706bd2f9607d82d297c7162c2774be1890e1fc24d0c9a114892f7e16b824c97bb03ec2544bdb8ba61ff20cec74303392f6603c8077053e03925ebc0e701ca020c0644bd58142116a2d0c3e916ee0faa1cdc5a1073615e421c838897a70cc45e9810d12c12f4e14d825497a30c244b34bcf85f60b32376c86d11421bb444c4bcd83c216025e2c25704a604645e24bcb84a62f2617b82f9009d2f1e12b82530a02140c08c841d178b080c027498f8ae608044c787349307077c4c14bc385a6127c2c04bc1859e0b5408e81f5009d2efe15982b500692ef620f811d009d2eee22f84fd04b12ee63ea800b001200343a84bb792a626044f74b839706129238dc7c900160034004871a976b09dc12f4999871e239a001c00313312dee0018b7a96b7000c5ad49b7800626da5bfc00316fd1ae600186b895c7000c5714a71800629c2513c003144d)) (q (ReplayFast.packedGroup 6 0x124c38d4c27809e0fdc5064c258af6166c5468a1794be285a611c133025a0b52610c21f06ad26a6096808701910c5e025804d062d257628f850d135218aa195c487121d0ca6194832b12b9300e0058c02983f2e0c39184a8983b17542eb880c98370e4c1f2840d07112fde027830117ed27ee0b189fa9833106c1804c178286264a60ac9510142116c20d8a8115ea304e0b6825a9823151451a4c0f82620b541ae81f503c9303641f853d1211007622e87a90039302e11a81c4981302ec1394c0787fe15e2602c9850e55300e004800d0e9530061ff8a4097ff0034004800b0eb509060e681cb03f209025fec3a508b12fee1e0846e97f300e40714bf7813a09525fac48712052fce306860704090c061818301009d2fbe04f804e97c3129425080f307ee013a3e6c76d0f992a1617e8a8490df21bc40b8283102521be14b828710dd2f6e321864111212f660fa81e697a3058c12941dd83ba002a5e5c66d0ee52f2633588f08337066c0c7856a978f0b4c09780fe978b0bcc178804e978319445dfc2ff177b0bf40274bb185621e625c7c253145209620f7c0330f3107b60f781ec970b03fc027812f05fa2dfe0ea82cc96f7025422d48439086210429689109087147c29c8842805300a45e84b7180522ef25b0c029177d2d6e0148bc0965f00a45e54b0580522f1a57ac02916f526de01489b695e700a45bf46b980521ae2538c02914e1289e0148a26956f00a455b4a0d80522832005c029001500260148008801b00a40064a8180522a022dcc0290b711cd60148734951b00a454645b1805216c24d8c02913611a5e0148696827300a409c49978052265a01ac029006900de0148036809f00a4027496b805225aa4b3c02912cd1b3616982cd025e1b3234ec247049613c4084840b0d392ba628f815f09de07bc1234ae38a3e13b2509c2a914252b6e2cc857e95a300a425c84b5009d2a7e146895480070a7c0508002952b07fc0bd4a7b84020962539c029001a2bca537c02909ba137c5394a6d805205c41918503083a2f12532c879030e241252fc0291791000e0148b7d04ae000c0ff811d06292976101820104b5296e04e82ad04a9296601489670af5295e01482ff05fa0b1c027869707ee129a4d9c029001a2bd236cc11112ed0d7609b8a9e83d709e40c3852302ba13c43808709133625cc35d89b30a1a143c12f8263030a06b4123824b084e048c0f5835d02121a9436c4a4d896a12a2525c3250ca9291652289390c6e2402522c6330c7a23fa520c5810af208740f14a3f8052002c004800d0d5d25b6141896c947319c44358677146f18cc4344a3580520e8c57684ff0a061ea420f8201009d28ce0c3852f0a1d28b62188387080125de0968976944316244314a1d826e286609784a4942f03cc1694a1583b215ea508cb0510211fa62b087e8941f0a1c4274a05890e2172501c0b500bd27de4fb885693f706440e549f788e221724fac1ff0599263e01483ff07ee03cc07d804f131e01824f9c5cd05d927ae2088402938f09dc4fd4833912a057441a47858f0a20ca4ddc4ab0942044407e49a18092131a4cfc89b0b1a22524bbc08701f92036014800916b5202628585230a3a211a402c801095612840888417098d2006214840d01491ff618984ab0942044420d84c68ff3046418c47f78052002c00680090ea51fd61e887f187ce0fa420a83ac8fdb00cc0e747e980660732110c22101b91f96244881c81bb00a406e47e18b1a2dc2056c27b015917be014810d009d17b62f680690bdd0fb629689ba87370fb41cd47dd851e2e223b5c76b0fed1da61448768800f0a2400347d98b5629323eac43b13e91f462938b8485470a8c5c747cd84322ba23e4c43117ed1d1e0a88bb08e27021c5b0442b87ce10ac1f5470b8052002c004800d0e211b6e014800b001200343aa46d7812a02220adc029138d03760058ae280db2cbc46e40298fe200a43fa806d0fc203742ab815b100903763f880dd100a01b43f0802913421fd206ec7f100521fd403680dd0fc1056e51f87e9148a118c50e806d0fc200a457687f481bb29643f6407d801e05ac53d406d94ae01b4402407b85ca01e613b824680ef0b5c0a0406d8fe211e4519405d801e007202dc6590941011e05082b104ad01160b882ab04a5010e1928bb4805300a440686130052203436b807d00522034036866d0fba13ac022807b008e0c6c18e87d900861f4417d8bcf04a601660a88176808700a4406806d0cda1f7403d87cd100a0a0c03e871302b61cac4e280430f9201e403b815d0e15011e03d87cd00522034036866d0fba2014141807d0e26056c39489730e56271402187c900f201dc02d805900ba011c581815d04c2292c125407b80522034036866d0fba01ec0bf8805050601f4389815b0e5225cc02187c900f201dc13180ab01c901ee3a387d900fa201438984eb00f601dc02d805900ba07140ab80dd06361b6c581801f152e050236dc157100a1c4c014880d00da19b43ee815b0e56270c51b86da8eff0bec32840dd80ee01ec03e81c502ae1d1c3ec8029101a01b433687dd100a0a0c389815b0e5225cc39589c5138628dc02187c900f2098405580dd0116092c3e886db85f61b6a3a3c029101a01b433687dd100a0a0c03e871302b61ca44b9872b138a270c51b80430f9201ec03c80771422) (ReplayFast.packedGroup 6 0x18ec4574ccd91be20bc24689369997187c25284a1025e1c8c034834e98f301f460f80fb198e0b1c3288c7918e933261ca87d0998f1c8c1c28062998b23c4465847f126d20ce419885099872d144874cc1910e09f44354cbf85361df265ec2b104a932ee622845a99730db41b88cb781ce1e6265ac179040932ce31287c49963002400a4caf890a238a656c74d08ea2ffa4bdc18712f532ae4a7888304ee22c24a7c941129d32a646f8ca7921e329624389368f2312a400680090f220eb2651c773111932865d68650993b327464fc63f0c76226264ec8a10c8624b264dc62509cd31160428c449933279c44f864312552d2e46f8b4b1195325e46e84871219325646e847511dd324e461848b11ad324644f886911661dec4254c5f87b610541d74bf597ea234a03ec07d143a002c634862d18bd323e45582e510bd32360b3820498bf317c60f82c70ca201f450e800b068e0ccc3404c5f80fa28740058c6918bd322e48d892d1266221c644c27d176d321e4878c7f892620ba62fc06518be003c22d8c45183d1ec63d88c7f1231321662d849098f319842504c5f80fa004c62f8c7909f631f4641800b01f204dc251872307ee07841d3857b0a8a154c2f84c83843e32060ed815498fb0d1c1a4800a98f3317c03e8013075a0c4c1d5804d179a128409b800b02b6076c1a38c7d0ac631e263fc92b0b0e24c263ec13700160d1c19981db02b61a043bf815502fa15843424c7b90de18aa63cc15502fa1dfc63a4c778c76244a63ac1b91881319e41d81071149318e42681071169317e03e8c6307ae319c27d855718be1c8c634800b026e31a40058c73826611bc49d4c718f7a18fc44f4c6b913a2234246881498d3088c10d857a98bf317c635813718d131be426893710d60a3c4268925126e2c344434c6d89b224ea635c4a301da31a6005815b04360552633c013075a0c4c0258c5e98cb0cac46f4c6380260e9c025840f18bf317c630c137025e128a62fc00f01fa12a2629c8610ee61252622c10d01f929963b9888b111e11e444948618ee6227a3e8c9450903231c47684791215066e3b9889c80fb01f40cd8067001e2e0c07e810d08b50f36430885910c61f4442a431782aa187c0d1407d833601a40338013079a13ec03e83ef1672261c5478358854f038c0728113015109be2e083ec83cf299441f407d879a13ec0cd806900ce004c007896306b20d541378b39054e012c02680fd094e135c21d857903ce055413686770096155c2ac8039001e01f412980a901c61dcc445888f09022052137c19b12c609bc6228316989f26c4328436986020a6c129431780ce003c25380fd021e194433e426f80ce066c1e68013001e154c13783a680fb0c5c1b480e500f930fe249882c879b066c03480670026003c1d68313009603f41e68355187e129c21d85790cee1ef46204c3f8336019c189800f00260eb4137c04b01fa09ba514c36b0ca10f3626e84a684df3114253419b80d2066c5c182cb079a13ec2aa854104dd0f360cd8013079a15741d4840f12c6128426b8bcd17060b1c328855d187e28a24b4c4f112d2218c0ae88449453232c4788479121d0f361e68b83058e19446278433179a066c5148c5298bb2b043154c3f8c6630fa62dc2ad16f9313e0cd83cd17060b1c514801309420fbc21883fd075215242b0865105860e2c62786510d020cc43134c4f80ce003c237845b0c4a031c0508c210c6626fa514cb8301e6019c009896307de0ea41ef85610c3a0d140278337029228a2623c0df0f3128a622d8a2917ae2c4c0b38b2e879b066c00983cd0aba15441d543cd988a066c6238553189e18041e64c5985de1a0262ac63b12510a2e39986950c7603ac45788630516209a4dfc9bf1271314624388d4937f24dc426891b137e1f744354bd185662f420cdc62d0335308648c87bf100e248c425888503d621a23f0c80b0f86213448d892510d61f84443472f91be11c4478426f82aa09bc0d1451598a223c20dcc6330c6a24b20cdc72f00ce06e427d8c5517060e8c1d282cb058e03cc0aa804f0a2a066c6108205047215aa62acc450372313c49d4c51921e11c446f4c4f89f601a400986250942129431083ef05960e9c0aa855b034506e63978b8305960b1c62a801307de0ea4079804f18b20ff43288c4f0ace058410281b902a9313e2a78c4f18a224c449a892b123221a442585870fb9316603480670c4218942b3835702c2315e11c820498ab2e0c16386510e5e2f342508c5389ae3104628c633160124f649e89169603243c5808936989f059c28a8154989b24a4625c63b126d312632882f50d09311e18984a1188b135c49d4c4384a6096415880a6988324e461fc63b125530f646f8a8b8c76235a4f7ca4f1071206e47688e511d627bc474472f89ba30f4309872e88ef30fc23b8a8b103511de2388477104130fe47187e5119930f661e83ef178130f625382c70ca1145e1468b0c879b13ec00983a7081e1054253843d05960f3428b8154987330e44334c3b926222cc4958919051a2eda61cc84f10ca218c42f8941176d30de4948c358c6a24d2619c2ff009d30c6030805f00c629cc3108c2f88fe1d6a616c0f302320b4a615c11702360034004801b101a037c38d84930e9d06260c4825e985303cc30b84a509b600245b28a730012121c3ab845b013e)))) (q (q (ReplayFast.packedGroup 6 0x189c237827182662032134c3430662090c1388269098e15f4079811b09560b4c04483fd03c230ac3a6488186a2313462e87310bc625ec2438c3c8fab21fc2c48880879b106c597836786da1a121a8c3310d0909a634b8a5703b20812133c07d0836099c27d826918d20f343ea8a290ab2155c59c84570c320d4430b836714c91f5600988530faa04dc0064a2980fa0f341348c6914522a3c09b878106b210ec64d4a2980fa0f34134826718d200842a28553145231ce24c8579087617c2547c3cd04d2099c634807d14520e8c22b84b719c60d640998129151e155433e4a8f8072037c2484a2980420f5c5478c7306b10f36309861d04ce0f344c34a19850a2c32429c01107fe2862134c2691452214c30b81371a15214e1338853072e1f44133885304d204dc03e84fb09ae003410d821519321a5c3278204995b236c46384851215214e03e8d0710a52f0e464848f12192af631087d094531984134485384d204dc03e826709f6106c59c866119321a5c547835106b226c41b7821b040909a603e8cad04d1207612c8253053e029a333c11b023a0962134c07d1a0e09a2332c4b70d010f361d187d086d70f34432426984ce13ec03e841b00422ce41ef83d70ab6154c1b58269097a340c49d426984d2106c2638111127611bc09984ab06b201a43914269883609a408d84c68cbf055403042698c4a19fc134827106ce038c0cd8ca3091a11d440e436b88362ce44c34355853e095a19cc65f0879099e03e8665067204dc24c8c7904ce256419fc43b0019099e332807d0672126463c8137067e2b441a584b708ae126c687841b07520f7c1b584e706b20d543e2843b0afe02243a381f104ce09b467281c518a50dae3338780867f114400987d500190ce6687866500fa106c5ab8a2907be0f6c5e18457096e2b441ca833f06720dac4298d0d00ce0194099812f19fa2b941a648539a1a04cc689436b8c3219f21a5c1d7157a002a19ccad1096e15742b0833919720d4219cc3390bae1754340833b147e002c65f877286732aa457288530d020ce41b68a3f06d609543b9433f80fa19945148bc3072a12dc22b83db08362d5c1a5833f067a345a5c9cb930bd2002c1a74b9395522b941a7c00917250d2e25b834b0cbe2b44572834f10a704cc097834c869f31a41a742db85be0b6c429434d8112017a1a5c34d0696345e68b85e91a29345e5548d158fee18e451f4d138252311a688c885124624d4586884a9a1f1874332807d1a1e04dc24c8c790c4a0d62687c66500fa106c5ab862508de04cc686cc6906b1342e27380690c320d62684c30104a928a620d8b4d14520ea2332c07d0cca341e25b8c989a0b316c3cc4d0399f218942378723026601a41ac4cf988de25dc2554cf394de33a60068ccb801600243ce4cad80220e1450c4b1d963a2432614c067025e1c8c255466580fa0c4c22880110cca12ac3308c9c97870c4c2288a298022286633284aa8f232374477847512691996088812f01f901f603e8a290f2230a427d8c6914320e7450e83a30cca33ac031873b0c5a33c2332c66518d225fc5f084a500c60764163857b040a180c28985f08ccb19946794a2596120bf417f82c5009e103c2c04a19945230a4634879100fa32b450c813719d628941d08557072e2f0c6744a25943204dc3c88a29185231a46758cad00fa336c2bc843b001a1cec5128cf0943328a46148c6909f61e4403e8a6912fe128450c875700c600ac01783f7167229cc2378cca995b19943c88349145230a463484fb00fa29a44bf84a10eae018c1fb861d167232b2630ca5f04b130a66828c61143a1e446818cf919d628a403e8d07073e0e5403184e7178733ac031862506ae30a402781d905e22f0a683cb4d09520b2c2c04d058cc2340a3f0c7e11265340e50e8791145201f4534897f17c212840ec8b4d1a0615ec017802b08de01840318cfd19fd340e514879119e72f840ec8cf29a030a0c3154cf38cbe15ea630c791145201f41898c6117ba128467985790cce10ec00683ab0eae018c67e8a73090e2d9267ec55d0a9a17c2679c22312b201823c8c79119e60e7403e8a1d145231a467e87d5001228fc680863f0e9533c60048cf09a0333cc50e8a290f2201f41ce866119fb31a4252870301fa1abc08786510c721d4a512c551144933ce514879118d201f467981370faa00345c18557026e00240068c6d06b218946744cf394521e44634807d14d22e0c1eb855714321c0c0158cb388de33a2381c70300112e0e66d8cf3074d1e4667c807d14521e4450e8cfb1966002465d8b82996733e403e8a290f22287467e83591a020e546594d01969a12a407e8049148133fe3ce8a7299fb01f45148791143a198467dccbb094933e66348a2899ef24dc67ac63312691e461898c6118f21e443ea84a08f230c4c3c84cf3809a290263cc2230af128a663c8a2899e3018c3a6848f16c933be356874c99db25fc66384a099d700242198bdc99d31d343ab8ccb88ea1d6a514cccb14523262673c89d0c7224d2672c3011455338e31287d099c324dc66fc8cb091e243a376c8970dda20d266ecbff08ea1d5a66dc40f070a0e9a4ccc875133220ea4bdc909120a241c43c897b107d336618082589997332c64e4cd7906218aa665c661199533563ab874f08e21d6a669c63510c533463b988a0999f) (q (ReplayFast.packedGroup 6 0x305e0b081549763037c07182b702912e4e03285f090c3180c64c819b0ada15943fe83db07ae0e2c28d861d10c2115c5688ce70c3e2e9c5c98bb1163a339c3cc893d0f2a3434395862b04ea305c6554d0d9386343431c858d15c6225a5d8c16d1762095a686c63911352e9e2f581d30af5267e07b805e90c332640cd856d0c0615943fe839f08b61f1632b8d0c8adb153c5588d19169a0ea461c8579149a012c2f381310695066e64c86030716159c68c856d08ae2b4430d85670a36066c289857b03ea2e9a2b6cc990c0615b42b38d190c420e7c1c5851b1a36186c0cd845b0136028c28987c515ca013a0cdc8610ee6066c44a88351066214444d899f09ea0a3c4c087869a373264301856d0ace34641cf845b0a26343268ccab108a20eb4189804d0b022c6c0ee8a409a1705b41294d0399f224ea646c873090e21e219cc339183e32fc22d4b0f886a1c8a4a0c1f504b1180e301891f128219942b0840f075634445a049419282343c301891f0cf219443008d21073e2d0457a8119061e07d452c46038716146c6818d1b0c06106c1d486650a922c3c68c40c381861e62587c9410c02106c2288ad108ae15ec0f98cd88c07346c68189410716146c5878b1b07ee0c4c5a686650a92342c30185771a32116c051809b0602013c646805e9a1725045878b1b169a15241fb86650626340c1c5851b08b63464051809b1a1534663b9889d112a20d44198851112e0a3c68c4b0f961e19942b0840f0756349e688845a9a4b1ef449c4b0f9a06250458785d70baa31c46014b0f9282343c2a48d1b1a0634841cf857b08b634441fe8d231a26074c0f9800918061c2c51f86e10e9a1dcc1b48bd50ea22a8c5874d2383ba15ea690c3130af109ae0b3815504ae09ac0d14d1f83ae160268ec0ed01ee342e685804e9a37340c3404d198c56345e4c08afa9a27013c0f1809900c134462508cbf0951343e5a685690ba215e2681c6731282343c20d8d030cca187c19f894108362d5c1d483db14ae18742e9845115a22b9433284570f8215ec24e81d303e607d412c82db00be022405a879885b700244d98a3f14e62c0c37e82db15b1343e4a085d30af20fdc189845b0cb234362528cfb0bde0214685cae500bd341662282589a07152467ecb4d0f81339660f8b41197f04c46224cb9810a2d0265bc4a106720c4a532c63f113925065328c9c8913242c415848911b5213e4a08cab109d32d63b9889d1937222c247889298772f543cc4c39969a0ea420d84a0985705744344a658cd6326248fc4b708a1170e26e84df19e50d2e00480fc867f227c49a884b110a22cc142831d1a210ce62508cfb00ce1c8a165cb1d12690abe494826991ae121c483426789b21f4210ac2150b8a170c48e4215923e173449341c1855e095203ec62d04ce01f420d81c1070a0e0c19f8a6504d213ec1cb8c390d2e0bf410a800d1856113c19c868506de08141658c2909550ce61a5833898570704133833f14ca09a427d807d18721a5c17e8215001a0e5c1c28c29185530e60e08269073a099c19f8a65070a01f420d8c38842b086c10a82049873131c07984ab069631d2615c4ab05960b1c5f94c2989ae1f424acc4ab0222131a134c26703820cfc1348c29072a2af42b2433f870a16046348959059612ac09b833e9853317c13481c107060e141338a65154e30a42f6893b0d0a0ccc00684d7087930a61a3800d09ba0ce21a5c34709ba0032134c1c1070a099c03e834b15a20ebc0e0834b00fa0e0c1c2826704d212dc63a49f3891e21e21a7c87b04fa217a134c60b04d10d2e0e0838504ce01f41a58697069e0ebe0ec8580869f0d2c133807d0d2e106c1d785610a92317c0e08383070a0e2c33c82fd04d2146c4f9834f127527ce10d8215068208140ab8c29122e24dc49488491242220c4f988b09853319463b84f10d1e1cc461e8ccf020e2ce6243883e86970d2c3fe4aa9887a00321a5c26703820e141c18c5f04d204dc63a8c6912b217540064269868e0d2400684dd0bbe10f20e0c07d083609a425b81c1069619f4332c5550ac20ea21a5c269069619941d18abd0ad52a3e1ab8a65826e30a2332c07d04ce09a456881c1096e0d2c2b38c7503b2144c2bd434b80fa09a425b81c115a2099c1a584fb0cca0bc411e820503b231d21a5c07d04d212dc0e08ad108ae099c20d838b0a362d5c1d485490cca0ccc19a833105e208f41a58a651a090d2e1618c21151e07641a58cb4951f31344df8c5d18ee1cac4e1896894cb2b441788c6118b607cc169849b0e2611ba332c07d03821994134497b8b020ff4440c63318050d3e3128357026604dc23741c180fa09a425b8267066e07041a785550d0d0d3e133834500fa09a41a481c1074600e419b84b90292115c20d84fb18c20af40738490838301f41348267066e12e41a48149068a2b4425b845708360e2c1d483df0c3a0d3c0ff81f3110225ec0e08cb691031584440825505a60b044d480de869f1874630834e94af13742f48aa8869f0d2419b8345068e146c4408a2903b20d2c2bd85e9069d28a661c8cab186e1ec461d862b049b18d4395824d122525ee30d85669103158415e8cb684d301f4133851b08a2008427d83d70a8a156c2a9898704d10f3663481d90af616041fe85f084d3106c1e6888118d231cc134897b07fa0fc42c0497b98d2) (ReplayFast.packedGroup 6 0x25fc3a68727002a1b8437e8753051e12c43c3434d8332000c03e834d0a262ada1a6c0030c361504624819900062e9430d8ab100fa21f44e9840f093e0b3c16a81f5009e046452b813506992b5e31987f693a72f74651487d800615144bf8c310e75066643e800313a6152461c8b4d1636146c010854b17ba2b5c1d4804d02fa30a40cc4b7f9252244c431884510fe05740a04ad787161d3439386fd0dc20574541c28f0dd31ba427849d38006186c624867c8b87136403085c2915b1234413419997d20664005487d80062a9c60f83a501e6013c30d8c750e7f0bf432846c183aa05522c4c80b0f86246c426886b03d6221a0dac1b504491536615884a8963163456b872a88a322b4192887c828f078416a4021800601f401081470836115c56883ab94be1b0463041478c5a051a137c2ef18b5051e001802100fa116c5ea80a30136051c248839f14be013c16682cf03aa074407c874d00c6093e3108ce8828f008422d809b17aa1144001802100fa1dfc5ea845b0146026c1d584b1081e29340a3839f006e15a458d826f049e258c62c89d30d0112c652f804f059a0754228c74d172e1d3a1d5c3a3092109be1378565073e320452f8b7f009d09be28d84fb07460e945978a5f009e09d416681d903aa1d3439d87530e9e1c4400a8749088a17042c48b6e849f058c00581db031a08dc166824f03890086001807d04de106c228802114be13ec1eb8557059a0b3c12c82530cce03ec24d85ef014e03540ea8cb284df000c03e8caf17ba1dfc1c5851b04de0eb41d5804b199615742b1854d0962328c30e8cd489632f3468982d705de1ec467784ed0d1e270c39f871f0962212c4918931125622cc2e08a829a270b340a88082896318d432480eb0962235a677c9190c6a244a665c0030efe01f46578bdd19de2f344c38c74832f002c0cb8be899031d34030806300be328c30e8cca96c724a44578107108909be001877f09f609bc2a885570e4a1a0c30e812c84df13ec001807d195e2f743bf826f15ba15141d3804b16c61a1a5f4cc81001509be27d800300fa32bc5ee877f04de154c1d3804b16c6261c3404b6385de2d8c5f446098ba6309a137c0030efe01f46578bdd04de15ac30489870cfd33665e68063198f15e410e85f084df13ec2ad83a114be318416682cf01e617bc40e81d903aa1d3437087490e2200541378750995f103c1898a5f09f60b341678c6101f617bc0ec81d5198d328e030806300be295a635c923123224c442588b3110a314e2e282ec800718b40014bf99a22307c3918a3b80ce31124ccc21d14ea28ea239c893111a066e238888e825b11cc45c8caf1199020e12c8253056a029a001c19b09f604b400184b700420f5c2ad85531332020c55eca65126d020e25b808314f334e46514083897a1a5c25b841b06161a1449d8cd904a60ab4053808308de135c26d84990012087464e40038336000c253c5451579000e4cc812d0836066c27d851b1a7a154c2aa802108ae339c0018cd90ee6326a001c00318a50c7e3de889e8007096412b82d704ea18ac39986950f7a227c49c890d067e22cc001831f10590c1e6a6888c83bb061c53c412d933232740ee8ab10336151c2a089991a2619446a88685189e0c14183830906e6103c1d28a41094e1dcc007812d01522fe463541dd8336266468986511aa2354c2aa81dd074a353a6a9c6511aa213ec2b586010f8215ec66d81f514e204645a04d518742154c6a7c9b10d09353623a888e9a27344c64c4d4b8c7e224a6a4c8d5090e24126a2c933126e24b4492884d04de221a510c8df0916232a432c0870055128e5108864825b04d409684a29a731dcc69c4d139a92066c6a289991a7a154c6894d49833635141d28d3d0aa6180468e84a51a8f136c3e84d1394ea351c691845b1a2633c60048cf10e75351e2eb8a3f0c7e300a6a2c19b1a7a154c66d87c094eb0ff453a4d4383a6350611882048ecb0ff43b24d3f90d60a3445a429d853a094a69ec9990cf92e0e13e897c83bb336c1d38b830af2160410e804b001e077403385f09a7720642504d39890e224a32fc57b0442197c2f84d37894a12a426e87229a6b00dc15f81c49a6703b40274d318cae347268cc00901e226765d3804e9333066c4c387c58746180e30e87d0863b223c43a88a5063a26620f1c04901e201840f144a799b62e0c10e800a8337066c48f8603094e019c58d872307ee19444d886850336247c2538b1b06262d04033872307ee137c3e2497d92fa18aa253c4a70336247c3018d190aca26741cf8cfb189e19643424d2f810600aa4cec91f062626742504d19894e066c48f8ab11a3233ec310861b09cd34b6160877c894f066c48f8cb7094e3272695c63b10fd129e26e84d90e4634445a0893a83bb03f40ee843b094d344e10e83f71a4615ec0e98d12843b15e410e8580852309f414888129a5318fc44a419b8c06066c33e4d2182c2071252bc8810fed28f60e98d2900c1267622883ad0626012c02684a9133a003c5204861999629ba0cdc19b19cd15b6005879c833732644308a3d0c0632640cd856d0aca0f5c1ed8a570c3a218426f893b073e116c690804f0f322dec3ce81dd02c2002c694c18d02a9217e43d885f04fa092268dc0091a35348604f87989a371fdc385800b0dfa0054686c58d15c5218630188610cf9))) (q (q (ReplayFast.packedGroup 6 0x8dc5f947c58042016c20d855319b6213c4ac40218042184c427805b0f8a12dc25c8963000600441c284ab01fa019c6638c7492c7016c25b807d12c51f1602d84b718ea00842a8855d19f9008602d84b715a2106c03e87c5004215941ca800316e603ec64081d5059a2f14343402180421874664802100fa187c02d841b0f8a187422b84b900060ea45ad83df01f226a43398149188d1f163e2802180b612dc03e8021130215941ca897a9303016c25b8ad100fa0e740018c75047b253c1d7402180b612dc56884b9109e106c4c0823d16ae00841c28cf913070ebc63a46659186123c483423783a22aa2010c981109e016c20d823d0c4a12dc568807d0716146c00180210cca0b0c5ad80fb093a274c1d781d5059a0b5c11b423d9302016c25b8ad1109e106c03e84fb073a000c4c184ab01f6274c0ea823d0d01274e017802b08dd260e24e8b5a9303332402d84b700fa25ee001896398ea2b440ec8ad10b02253e24e8b72847b08f45e28204929b07d42c048bd978a0b42456c635115d213e316884e910318ec48341eb83d6220a427c05b0836213c24d807d110213645ad8c9c910324ec02d84b7109e220430e8c7491033324440484f9102016c24c821d109e24ec440805b093208743b2800d09be12dc33e805b09321f02440c05b0936106c03e8b5b000521f60ea82d4909f135c26d800c8b872f142e1804e8a970c64166405b8c5a016c1c2854b0941198e5d68d048a97016c1c280110cc6152c2548b1b19411afe1a686be8cc7016c1c284a901e6152c33f8c6d0cc51d0e42b815d107119fe32883991779198e02d83850152198c1c98399195a319431d8c928cc7016c1c284a901e6152c5de86508a97016c2a584d9199224ea2e1c1d11a81152e02d8385015231d2258c883064a22c21a6c487091622f20dac1d1036a08120ccc94d05060a1441b40a9963629d410e800c80b718b402d800300fa02a40cc85c3081e2efc42784b108a232020ccc199069a016c0548a750a96198c663454b80fa000c33f80a8869b000c02d8743069a199420784a9059218042bf434d8e8601f4001805b0152213c2a581990042146c1a6484f979a127c0a3434d8716170c2078bbf109e174c228857b069a0764179804e909f170c24f82d503b2013c17986808e87016c001807d0d9e1d0c332804b009a103c5ee8b1b0ca201843a980630c1222023a1c1990a9602a402d8003004201f428d8651071622b422886730699152e054805b0332000c03e8a750a9615542ad87430b86103c5df82670963170c24f814705aa07640ef804f0232328c2588cea8e87099c427454b89f602a402d800300fa152c584887d0aa6253c0f0874302a9253e13388ad8cfe274a43ec05b0a9629d40548199000601f42b583a318da213e663867f893e0b3a2a5c0a900b6000c03e854b0aa6170c2078cdb0b86127c16a81d9009e197e08c845a8b8712a416485808a9702a402d8199000601f42b583a307422efc53a8c6d198e127c16a81d9009e0bcc33f44b1826a0222228c4df01f6263467540a980b60664001802100fa0e2c25084a517c221f420783fd03b202a42288665059a076407c897f05e207fc32f80f91306002c539870b1606187c00a894f1a3626044aa44518152008402d800317c2076425280f909420ff40cc807d0716146c166897f05e207fc1a68ab71486002a1a6c74d0e4e1bf438886e119ae057468b41978ba615ea054c05b0006066427d80a90aaa156c25083fd094a03e45f081d90af608844bf8a3d182e197c539873b0c3a30ba054c05b000612841fe84a501f22f840ec857b044213ec43e897f03321b043a980a90aa6195c32f40a980c215ec2b585d312f5016e0cb834d000601f42288acf09522c6c258805b0ac2194416486010c1a152c0c6822480b712c40018451159e12a407981990152016c010851b0ad219441c582fd05ea013c1cf8ca918aa335c39589c30c76244c4318a1f1089152e614800a896302a463a44518152000c1a6807d06d6075416682fd0b8508de610863516fd065e00184b101530d3402d800300fa34dc07c80a9032e15845a68963001617840ed818d046e08920cbc34d03321964001807d06d607544fa854a8153000c1a6805b0332008403e851b0ace159430e8d3701f202a426e800b031a03cc49d839f009e058436040a987160dac30f81d5059a0bf41788a2880b7066400180210a3613ec1a6800f00b615542a980390a96213c33c865105ae0bf417f8a7106d62e0466d80a909522c6c164815502fe30a40cb82bd01ce333462a8c5d0e620a2c2f1845113fa22b446b484f833213ec1a6805b0aaa152c63a45c385e21a022a5c0030cb212841b5872303aa01a418b405b8006016c258cc4918e90dae25084a5081e03cc027405b80060d340cc802100fa016c69b80f30c3a187c27d851b081e1c8c027806903aa0c5c166855b05ae0bf41788cdb186e213c315872b0e6227142f18ad306d50d360018ced159e2f743a485c30c761d2a0ccc00300fa06645588ba5069a144c25881e1001603e416a45138a92152c68744b18332000c03e84b10a261944542857905fe103c027487d80061cfc5f044b183320d34258854f169a144c2bc44b18332186c1a68003004201f41c5851b0962144c4e9857b081e0c4c24f81d9009e116c08c82ce8963) (ReplayFast.packedGroup 6 0x12dc22f865101162f7a236c02108b11116303800285370ef40174077852a0a5c40740459146121c454403980ee11b430184f9008a167c01c850506ce33440b781650d2e29041fb8c4e808b11b427c8445060a011403b846d09f2111414d86791a89111603b890f126e1114668855b1591111603b893708da13e433c8933124a24b42e0890f0a3600e42c289b701e61aac6a28cc10ab62dbc22288ca8a2f026c22f44f98d0a01dc28b4367943e28ba03bc46d0c0601dc1b384f90b3e14145148a73113a1a1451e87729453180c23684f90b3e141403b8367145229ce0b2816f14821a5c1fb8a43989e1a12514c60308da13e42cf850500ee0d9c3428a29147b0c14517c1730d2e2c22514c59f0d7a16041fb8c4f096e29e250fc1ff0b3e05ac57a83f7148113e61b38c9c85370a6c182825309f228660b986970ca1282625b845893fb249c4838ab50bed0f5e0b9850486cf01dc2368039136e16cc27c80f307ae2cbc1b389bc87af11b401c89b701e601dc2cf85850a360f5c2ad89fd0d561a124fecc55042a18ec49388c310c621fc13e8b6f088a03aa1ebc46d007226dc07980770b3e161428d8c55042a0f5c35588310c561cc452a863b199e249c504884487af085462e87310bc618ec422887f1436247203bc46d0c0616a401c807707ae14140b9816b0d2e290458483f715e90f5e23685a9007218fc1eb407788da16a401c8603193a16a403b850492c718e4450446d88da258c69240b7816e00aa4fac93b12a21e624d0cb391071260e08884aa90e32154247885d04fa21e242ac85504fa21c24b7c85704fa21ca4b1c46d18e11bb605189628c0713dc001456b8c7e1bb2236c46d0cf912c6178896e88db181c01c4351896224da1a2cad1094908f61a48345068e002411e42c799d625fa145c659094908f618d834706922ee43858a73143226ca03ec5530c0600e6010807d007214144c08077087208f434b8b0905fe013c1fb8bdd19b108f60ff83cd047a2c2203bc5550c021af42bd4039851624dc03e80210a3614140ab898110d600e42ad816f198a1a5c312865100ee221a01cc28b00fa0084282898100721af46a28c490d2e07fc1a882cc854f0d0c1a0800a851701f4010850500720a2c0b782a6851701f40108505007215ac1458169054f1a5c624428b8a0a260435e817503fe2f943428ba90d7a05d40ff8be5079625ec19a8333001900e628b8c550aaa008403e850513021af433c85530072146c4c1800f02d2053c34b86510c16180430682d705fe013c21083ef13420c6c16384a5026e139c312846d057a1164153828b18f5268616a822501f2002a4c1c55500fa008428289810aa605d40ff8651096e1afa4c0c77f02e61a5a4bdc17503fe1af4166443987fe0e242bc8439198d258e568845e92bf241c23d88e892b30ef41c443f3894a128407983f3009d01f603e867c90fb24ac51789308f1703ec4bf8b73059e12ac568811d0822131a1e5c95f00c501f601085550aa631d43c8881d0796300c6a38791103a300c07c807d0a0a05cc0b584a509560fdc1ff804f16b61e2c3a5407d8f22207460180f910fa051c03e850490fb0c6c1a18c6e80fb1af403e817487970f2c63a855310f9253e1568bf690fb351c3c8881d10fa07840068cf090fb160424f8ad7026e0b521e5cc75103a1e442aa80210796213c07c887d0a0a05cc0b584a509562b441fb83ff16b6131c3a6878b82661e2a43ec791103a213c28280f90d7a160443e83f717c21af443e804f023a0b4a43ec1ff05a5213e0048a72879731d42a98021079614140b98be115a21afa3c5c11b01110f2e63a8553128a154c2aa80210f161e444bc857b079611bc6118c1c903b175c5c647c598d22a6a3c8c3fd0baa15e228bc55319c1144e14c882c8707003c07d897f01360e0c25a817318c113ee4a88490894f2dcc568444f83fe2b4221ec3f900190f6e02689a0870712ac2088a5f046f0b3c169821b03c906d6491884b126a22cc442851710d106760ff831880fb07fc168402180061854001861b0041016e00680f90955008602d8021096e2a9c00140218006008403e8c9d0a2619f203ec05b00fa0674568894f033a016c4c18ad0833b0674010c4a7000718b401089870042000c189805b0836213c1c184bd16ae340c01080030626016c20d83ad109e0e0c255869718be2d5c03e82fd075e03e411b85670bda10f4006822f036908de01080030626016c20d83ad109e0e0c25580f90d2e0bf462f8b5700fa08da0f5c7bb1006248442481eb122d08de300823705990e0e0108003033b213c3fe40038042067400183970706185c096438380420e0c49d43a795ea20721c1c05b033a000c1c283a7097a213c1c18cf887af226431d88a0874f067400183850042213c02d841b12b10c1e3c88639060d0676010884f00b6106c0ce83a70aae336c3348958874f06740108986833b18b43e284fb0042213c02d841b00fa258c34b84bd05fa1a142e183a707ae0f6c11e85ed12f60e5c524887d0ab60e5c27d862513a6067436043a799b60e9c22783af070617b4255843d01f200324b1c05b083601f44b1804f01e62d6a4bdc94f087921f64bd80f910fa017a4bdca73001633724b1c02100b6106c4d047c589f60084427805b0836154c66d83a7070612ac08880f9009e1f1417e860b0c02)) (q (ReplayFast.packedGroup 6 0x5b4027841d13e92ea61a980330556094c5d2c16d009e106420e841307c611a42504b9996ae2e3401c80010ace0aac5cc830504a52e6654e8b978556058c4f183050ca216944b385a7154a025c68883ff17552a960798aa503d52a7615583051a161a5a1b4c2ab060a00cc1b4865112ce027454e4369860a12ec34b864b02da08e42228d4306d228a40d24b8d80021a125bcc0a507c52d9e0b6804e96cb1db43bc4b63920a11ec4734b57800219f2084c10912092b4e4a88bd51832316a52ec18d181526fe00f81c48eef09f4130420d83c2055208ac113022a0952001c63311dd00060008b97000619e40008039126e000c426891b0a3622d414a862b0e56270c0c28a091719000e00089370006158466f4003800224dc10688a10eee243c3b980031951083601c856900022134106891b124a24dc28d8777171a2d9c43589bf051e1f7451e862b0b0a2f1439880210bc62b4c58084d709b62d5a3bbc0390002213449c891b126e22d463182950e56270c4e28185121e3194249882f12a221ac2d7c2e50eed08362d78679000224dc4878b650002243c5c6820d114216bc49b87730007000c5ea8c7e800700043b98ad1121e24dc249882f12a202841568a5d0005083600085af00722de41068b63137e2e5e2b08ce096c725fc5b18a69178a1d2c2cdc59b13e108365bc80010b5e00e449b8b9711be2b44487820d137e2d962b08ac8841b0bc42ce81d9041a2d941694b978002329a5bcc0010b5e24dc5c68b6784de321a510c17702a20d422d7c0010072246c3408b7916ce0b5c49b851b0b5e21ac69f8ad90c5625f4426872b0116270c0c2845f0ac228822d7c0010d022de45b38af50b5e008422c8b8d800232a25c0c4b716852de63408b790c0e19425bcc00116cf24dc25b8c6496cb127407d8d1f0e952d8e4bf8a690e96078436782d3025e03cc5acca8d14192d5e5068c030e96077c5f249ab89e226ac03c44f981e612a421984f9059d086e10d82ce96a307441664abf801a2d92558ca8d0bae2afa222c2ab02da0712000cab1000212dc2228458967318ec4614b0d8d2e12641d7474d956e173c3a6859d151a0ffc5688b789617217457dc27d16152b4e1ff8a0701e612e42544aa987ee2aa22e6c6331191000600085610b9a32b2558cab119e91f264bb87c908dd001e2ce8006956b07645f28a290e992ac600085610c662f0a554c60b084128363c88a0d00152a9e0098c008eab1d5436d8a0d8bae348a503c3ff0712281c5064a9b8c72224a53cc62b19c621c2520c56109f528a60b081d70409288e1ff876c942f18e444549f187ee2f32412c3f70da3046c02745cd80020fc62b086be86a307ac1fb8580841b0ffc3c8881d00b507ae50b804e800f0bdc11d81d902da0812000c607104a008450488250cf200e400088db1242001c49485cd122e212445882ed0419001e4128021000200e42b48a23000e12dc328845f023218fc02782fd1139001e41286790002299401c8569000220940108a230c8e0b0c003886706a207ac4b0813706821e4442743518002209401c85690042288c00388670586191c0f583f112c107ae4248b51122e057445888db1242220c1a881eb030e2ed436889c508aa092a003caf50d421a5c30081d915ca25e400345cf956e301c3a643f186860d0442783fd0baa0fc42bf43b78b9e0edc2854825800233d227cc333066a213a003cbe50e99000601c8001000e13e42cc882489f3001c01c8569000213e451e8a41096e1a844f88a28948300e400388258c6624623bccad117c1144e1ff8958800f000427c8007096e166423640078c0e001a205cad1064f028c22d4007800e2902084c4931049001e00084f9004200e42b48a3d0be6146c003835b18e218fc3198779100e212c19388690a9a0a3c3ee862b0e56270c4e28afb15d2092c123840b02122e62193c9510a260c9a2b7cbc50e29001e2b786330b2a1de4403884b116629e4434854d000d29e64a88c3e94e7297c38a4a418c66248a51ec59b07ee11341cf84b5084128be24988148e3301c4039836289f3352401c80010ad213e438c8bf493e32efc4f84a298ee6225238cc71913411d0e00489b28e3316640108a230c8e15bc2f9863f0c061f8c3ac888d1452215c3a18b59000f1f7414a81070e56270c4e28247000e2bec171840b0e3128a62cc8af50d421a5c30081d915b612741694a238b320fdc22684bb0841287e1fb844d0841258638a8a8518651a8657a8650864f1a84193831b161a2212407c08504b11a8618086a112c11c5e3f184750fcd1c5616786a1859a03cc134469d92f21d5a301c4870b2b18fc5b344f98c66325a1c6c7e3090e1fba193c30106622f4c166826983b2013a0f6c69717c1023e1fb8420800300e4000863b122609a40f688450a362d8c31582750532209c4a8808f16f907b639589c3030a25444138493120d061628d838b1446000a0c0c1f300b1023e180841d0005000601c85f30a3631d4323863b0ff61ecc3b78913123a218c42287dd02ba0a3c2c2862b00421cac4e284f911ae000433c88ae80030574147862b0e56270c27887dd08161cc42f18693030a1ccc34a89c50002173c0c0832703da165438b808f0d41060614786a50e2a2ba42ca400182ba0a3c315872b138613c41c687310bc627143ee8181000e1a74000824a89f3) (ReplayFast.packedGroup 6 0x77443d408f8c0e008402cc61d13e9001e303800680330d1c55b8060800f00043398006802f002451f8b0313661bf416f8ad8800f00040bc8267002e182c07380210002174c0038a69094a023c0f140078a36005c0bc8007000229e439885e30e5627142b4866b0c1a039c01085d309722b4425a8ae5032e07b402c89231166227c43482d9051a27a4503824902ae006468e808b05150166000866b002e05e402c848f15350a2e30f8089034a02d469a41ed8f2200240068018832f039c568800103a6065a0f1cd1d188a117a0bcc51b000e158466b872912e620c400b80010cd6187c30e833f063a11ec54d41098cb6000200bc0010cd6039c00b856104ce174c50a8778802f039c00380010a36335c41880170e562b445f089c508a202a44b284df0eaa283439386fd0dc216bc3a940a987fe02a2073c3f1000219cc000866b01ce000430e830681cf00043358007021200040bc80e701e60a2a0bcc57d0002174c3c88579047a104438a4109800219ac00083db002e0c442e98ae502f201345f981d30ba6187c32c8791067e29a42528d1d05b5005e00085d31429001e30380070042290400b410580921bb200bc007000215a451e81050ce6005a082c40b009d005e00080070ba62c9c30f857b03e62e3a003c607020a012400085d30af6001c553804b002e042450684df1a3a1292084c1e30211070e31c888e821331b4252410587e200042e98021002e15a450f804f15ca001c33587910af615e45d381f503e60ffc082801980321d4a082c80f0012137c25240198c721aba003c0170002174c003804b009203cc53981eb131a0d242bc81e1058e0ffc3564007802e039c003801881cf0084554804e8033005c01080010ba615a450f804f14be2b940ec846b0d3a00042e98ae503b20bdc23589790619005e000866b0d7e006446e83db0002158431c888d1442199c00b401980320d3202cca17119100e605c802a8033158400083db0ba6005c08d811d0af6016412c401787b61822000c001002e00e449b8b57121e2e3400c8ca511be12dc073886b020a116c22c838b083a2fe464585bb066212c2082c01716ae243c65288df096e11b2073cb57002e00e40008567121e2e3400c89370aca2ea463f4019802e243c49b8b570032259c25e848711be2cf463f4019971a2d5c000802101ce32a400bc039002e31dc00b8039122e1eb400b80390002159c2b28b57122e244448a85c50a3600cc00c8685020a259c0a281090e8a1a44315893d14260d3a084c5a70b4a042432a863f0636258444a4109899207b4694410580722d5c00b891712060414010848708b2234a082c4b7090e234a00ccb57007200042b2856706d21a1200bc01718aa005c0008b570032259c2d386850052299425e84f917c100665ab800100422e3400c80e7896e117c6248c4f07ee344200cc0e70912005e00b80e70211005e5ab81c301ce208400b85cb08b6006422c40418926209a00ccb13183d005e28d8039000215941e98b570386039c414858512ce04145088425002e18ac3d086250521005e2e2872b0e6210244e18a550bc6005c2778ae316a617dc57c876302be110402083810de21bdc00c84710721109600080e7084110262e2872b0e62270c52a85e3002e13bc5718b530bee1d8c0af8409084a111a414c0e7004220a422c85ca9053039c5ab8821896e172e544848d090e2082289c801014a10bc2bc446b83b22f92210c82909262422073c42101ce315210cc21902a60692073cb8d16ae11ac5de8967028a00e400085670aca0adc01980e7013e24ea235c0390002159c2b28b57171a0adc019846b007200042b284210ace2d5c5c682b700660084289899b0ca1144e28984bb0d2e26c411c8ab514c9108601c80010ace15945ab8b8d0842172c31d891c8b972d8c15b80330b9611ae2d28967097a051407380e5013e043423545cb920a00842e5845918a1266e17a89b106120fdc2548d1112ee038a2e5c4b718a1108601c80010ace15945ab81c3171a2eb42108b970b960adc0198a47133624ea2e5c2b70066172c58584871516266e22c839f030a16ec38082390402266c4e581c4972f000401c85670aca2d5c0e18bad08422e5c5dec021148e116449d4a47948e2d5a5cbc0210066172c585845915f52c2e25b8afb890e2a2a2e5c51b120e21742c38b9715f618aa210c039000215945ab8b8d084200e400085670aca2d5c5c682b70066172c58585a512ce051407380e5013e043449d846b9372029425484a5062611aa585c5cb0ca22d5a2e5c0390002159c5ab8b8d096e12ec34b84bd0b4e08e4514802112762eb401c80010ace159401981c30a36144c2e5862b161618944b74b0b890e2c2a2e5c72b0e62270c2f187630b960ec440080a5085a12ac67c80fb00c52eb600080390ace15945ab8b8d175a2ed631d8926975b2eb4210c9b1005212ec1fb8021084211246634bad92120adc0198bad0ca2259c0a280e7013e2e925d6c4b7174b121c46c4b9983fe07ec0e24b978b8a146c3958731138629542f185f7087e172e28d85c5030a172a54ec5a700d608bc52c8581086a17c20e1cb57007200042b381c3171a2a7462a82ab060a2e5c12941c396ae00e400085650ace2e341828b9917522a7432883530f420aac12981c317492ea618282ab153a19441a98ba904a6))))) (q (q (q (ReplayFast.packedGroup 6 0x17c404b80ef009d181e52f82f707ee183465180fb0c0e12ac3b28cc686a311cc1a88177030208040ff83cd05990d4623982b302da183465180fb0c0e0d44368876509ce331c1ae83f714bd181e2de860713291b4607d8be10f1612ac16283f70da20952306c3ff0c1a16f4303841d14d22c6c4f284e68c1b0ffc4cc8439043a31cc3fe45b385f616cc2e7c62f04a516ce2d9817704020f3454245b382da16ae34b877f0b4a267a2a8c5ab13a104b6309812d08ed141e0248173132d08de52f804f01e608da0f5cbdd0e9504b60f584730256141c2d5855109fe0e8409641eb825611cc0f586828a0f0ad42834571856629b2283ca5f165e09540b9809d009d07ae17d86690a3a18640f5864b097612f434b898101062cbc07d8be50c6226f40e88a8f0a0d07ae17d877f136e16cc2da80f303d626f437f81db0a4f262c1ab451d8b3e260427cc50500421402095c613025623c4001812b11e213e42398675119a167c28e864f0d2e07641d783cd093a0b4228ec59f161202a43ad8bbe82b3149c0ac450b96e60792095c12b01d611ca1dbc3b50a1504ae23888d50a3a04ac3a285711146234430683b68257235428e812b0ae317141dbc61311bd04ae28e86130ae20edc46a85291072173c45b85f311be11dc0958a8a8c1b133c52043b78c26228c46f870f0da6235442b87e30eb2186443983b70a160ed452345718be61a0a28ec8d90cea23743378aa089f31b5428e85710a3a183428e84f911c6121451484f911d6239c51f88f10b8a147450587e510760bb459a475b87ee27c43ad47e59172238c52d87e48eb72f743ad4a5b91e204ac466c63b11d113e623980eb08e21472095c563025613e228eca29147e233446a88d111a6237c46c85c5099e147445187e30eb229043a286d30e1e1d8c1db83b515e2291e1928277015d29065258af0947f19a4505ca29141526361a4831c8033006407d898c863b03e40a3806509be28cc18e460d8c1a2292519c3ff00b500662f581df00320ffc2c14a298cea15f43378660944b2afc2388bfe942f18cc442447388e624ea4fbc8010e99084e0e781cb0426069242cc12b08ed1b564fb885888e711cc30986d50c7e23c236ac6130daa11c450b4a1f8c7218fc49c4a178c2618fc46f4a1581e2047a095c0330ac62aec27381350256252239dc009001a002c39d4a1388e22432508c5c111ad282e3098682940f10640524a01847205bc3f649cb80662ec24d9c2891711111e07b84469337167c5124103801e040a4c7c4b713350c0e09b898e83130c0c52d40b185623052057c261016202bc0c4499f954a013a300c01b0c01111e2238d1882072e14081499b99ca28224c7c065181d260e2ba898e861b137418643ab809a0eaa4b0c45717f1251e25c8b3c90a7012455840198bd60062222c239088921064298a689063091465548298ca631c2410c3851765203e1018b708fdb0adc3f647a180e201cc1b246ed8b3e1402356c5970f21182e2cf84ff0dda140227cc60b0b3e13fc28083a102de1a5c27c460b8576186401986770d5a12ec25e86970c9e192c54e8a290a26182c1f583130b011ab625088010d591d5620985ba8ea705cc280474d88620fa2393c16f0a011bde30b847682e31bc40b881cf039608d40d246f182d62c12376ccdb0db308743a385808dab18fc48746ad86260f841c3843107a101b6036869d921a18cc487406d8c2e01b4330c6330a29190e042810d014d18b644b86391245078e00881e30955183623888a88c17007c0e9806b17e118260338b928c0f107c2de4601805e018c5bc45f7801632c22e7caaf11a116be0fc81fb04b115f6036890c8ae3240c23888e480fb18b403e456988621102236c27910cd110625086d9095501f6220807c88a329a44cf84a480fb01f444e84510c8624a2228c46d08a20002236c07d19cd0f5e2da81690a090d2e34b864b07ad078e21a840280fb01f41a581e3128d0d2e236800100fa32dc22c898680fb0d2c25b807c87f3019c00883f901fa12aa27ccb09094a07fc087804e894f195c2bd446d8002195c000834b08a311444c3429d82da0a72228c4b7094a33ec53484a101da0fdc4b38d1c888f17a45594087810e29ac25584110949110632b8000884b12e45688af315be07cc2bd440b87fa1db2204c3fd0f1d0fc65dc8d010db507d64b581f506290ece094813301c90e06449848711190da61558d0881df0fdc077434b8002187458e834b00010d3611c837c8697187454d863908f6223a133c033141501f60f1893a800f001c03e800104ce2484003889d0aa6231c2aa88490ce622c430e88ed0766187c44181dd0daa28ca03ec60700f90c761a4878b00bd0c462d685b901e60d12085c12502160d2a133c0010c3a001c2a9894483db10442554007800219ac0008267000e13640f6410994de17841a3874d011e1142003c00704ce04243c586070c02173c0038c36861b0ff416d898312c90c1e1fe8b6484cf0004335826685b72a343c8426799ce001e0008673000d07b649d80010cc2181c0108459011f126c25340078002023c1338561000219ac003851b0c3e0b6c66b87310bc607b431a892310d222144258a1b0ae21f7216dc92b10c60a2e45782e516fd099e0f187d083db18d448c41e38c3a00020cbc34b001a28020bcc43d0805039e48888411156) (q (ReplayFast.packedGroup 6 0xd43098058836f0d1c5a840af836e305a002c74b000900d65058613015e0e8c22c84b70c3e30dc32c80af0c36282c1d1845915a2117411e82c901f60254255880108620f841f1855b006908f650580af074611740458459049a2b4411e85850faa128c13e8503087f141428d8157079726bc315423d8cb207b40578a0b07461164309824d0c3612d456884ad146a0edc28d855b18ba08f439587390c920b5c1668a3303a20ed60068600859301a450583a30796140c0b481d50ab60c5a126c61b096e2b4450583a3125624c449185c1049a212c1f6861f110909362ad8502815f1964309824d125230d4309891710ce24a4497858710061dd450584b7094a19b450484a10e5a03cc1c5872305922efc211861d0c3e0b34476861b110620c418d893f124213b42e0870113b625cc1da80ae876f0d2407c8b72849b184c30f824d069f18743cc42678c3a33a2126c6130cb20edc25b82670b6e008430d893f08ae282c1ca838b0f6212d425c84ad09de0d3c21f80670c3a093401989cb135227dc255424d849a317221fc65903da10fa1a7c06900ca0d3c0f6873d00c2291c32444ef925624c448c886919122212133c267076e12dc32c801d0cb61e2a133c45d012a186c277861f0c26282c1db84b704ce24fc3d88ad1095a10fc30e83cb0f2a07542b68337128618ac3958739041222b22b6c2cd05e21a1a21fc3b7096a196430e805b09561dbc23583490879016e24e80f900b615b2133c93f0c3e24c4491892b0b8221a43d88267110a10fc13e8b6e89df186c30f8a0b076e12b425c84b5096e184c49f8069014a2b440e883470f6216dc133834f0e7a2a5c324434f8e0a1a44315834f1286170c2774267926221a4442892304ce09f44e745c382ae170a133c7b11452248c133887c8ecf21a40a08884876f196425088011416184c22c838b19da0dac39181d500d21874218861f0c3624fc1db85b700421d9c55587988ecf1ec462e83170e56055c4e184f319dd0ede30984a11416116467687230c3624fc30f861d08460dac0ea838b0e5a19b45df8943059a1944315831b0b0a1cac39887291386178c4b984ed1036244c48a87670fe61eac43d8911115625b42e083b694e7137c26e890d00161802536c3bf071129ae30984d918750dce1b9837717ad25061cf8a0882232b9403483fd0222018c2bf809b0e8e2502534ca69094212941fb80ed151a3472532c5d314c716743bc4a5b82e62b7a524cabf0e77123c39d473f896e169c39f4a4785ae28ca505c61d1415290611d816d039d078e07d81ed03c612ac214861103e207ec5f24a3f82d2140251bc9b7009e19440ff850085930b2409c865084b7028412d4a338016076c63e82cc9453246443487dd109514ee29d88be8a6714cc48b4a2189ee008250bc9c513ce324448c4a1381362652145ccd30c6a0a2a505c6130fa127ae0a18a628b1724a448b858b1269217e48c8c8f10bd267e172897c8f0b1e144364977983e1162220c441080611ac0258976932b318417b81f305a522e617288b89317044c5eb498196ee11ca486c4dd09be0032364c2e5041209dc3644905957e11e439d430789ba17a418348e38012003400d41138292044c466c11708b522e63648208916f0d145688b209153025422e4889921a20b423e88ee90b311f440a45e787fe26ea1fcc5e70b05044625584a102220fe241ac4170149142e032850a8ffb22cc19288848a17142c16a459d83b216742bd47fb8c2a025a0f6c0fb03da25fa3f2c1d505a507b60f68a488f6701a4033843d09410f964bf84a119da00bc00d880107c91e4621883e08ee318cc416476f96b612923b2c1f702560b4a3adc59710391d2e4bf81db03a20fcc03046ff83b22bcc2c046d58a0613fc209804e8a07140c10084fe8da3285c44346a78c8603e43c5814700bd190e03280671465183651b886a8c0f1dbc3d987fb0d4d173e3b387ab0fe61a9a2d9c1a50399166e0c981cc8437086c169447387d20f9c20a80a485db222441a889505da21b2120c0dd048111ae25589eb09490f3e13b826086bb12f434b89b70e4d04ae1018318812f185c04b867102550d4631a88e8825704ac04b88f10cee000a095c0970ce2025c33b86df025611c45b4412b812e19dc50940978c26025c47888cd012e23c40958473000619d428e85b30a3a19d41a840978c26025a163c97f07e61d2204bc097187a11c4440851482ef07cc2e7412d842a195204bc4730256025c0bb866f025905de0f083cf184a175400580f905a6166c52f412d8256025c2398619025a0f3c163412d86ba11cc0958097079e186433a812d19aa0ffc2358b1b07b605dc3338c270b7e181c46a88a311a6237c43982ed1071181e2388515120a22a4481887905da20fa1aec4730256025c1e7861906ba0b1e07d82c70b5611da163c0fb06ae002416382cf101e1e422d5c093016a02221aec4730256025c1e7861906ba33521e7c5d703be30921aec3ff0256025c239846b00ce2c6c02d835d14be106c3b88859079d11ae006835705b6012c53940978c26025a18ec019001631f418e43cd85f616ac2358a8500c2017c5f54097825a11cc09580970d060d460f0800f05f62f3c5e882d301e6259c04183cd1441025e239812b0c3216cc1a8860704a6096415a864305a60b3c0ec81df06ae1834033805f143a) (ReplayFast.packedGroup 6 0x116456886131416001400385030c3e001422c86130cd612b4016861d08ba022c0c289e7163900b632c8005006a19cc01640358c26001450580070622256a016c613069e00b432c8613141600140038087096a00d407e805a806b07b407d80350955016e32c80051416184c003802d010e187c25c84ad0cd6016c225861d07d60f840648033078601f40458185163a210c145405b801a213c005846b13a6016a07ec0f906922d6a043c4a1094a25fc07c843d006a002c201802f11c611343dc403588961e42016c613000a1964505806900ca19cc22c84b9005a187c01a8011010e11ac62280c3869e01f60a4807c806b00b422c84b900ca19643098a0b000a001c4dd86d50c26282c002800708b2019432c802d137612e407e80350c3619cc335804716be0d3a023c0c3022100b6002845915a208cc25686730bc2184c50580070cd6186c1a3861f03a21874112817f0a0606dc16b879908ba022c0c28943005a00cc49e804707cd061643389350b1622c441888b8808f0ec402341118b1604420a5c0330391001e2a480068223219c44e8917116224843b48848820b16e452840e78aa628d2061c84319ae285c395407d93960af4070404794fa2d8a016c84319ae1cac4e28b7f10be18d42a68766803b1f3c37c87ca800b00145058613003a0e8c1cf807d0cb200b404d8047057e039c082811101ee16ac06180888223002438185e902222b42082ca0b003a0e8c1cf807d005a001432c8047030a039e08285bc808f003c25b845101cd00b63098a0b003a196430d807d073e0e54002802d0296017c16381d702ce187418b80470f31052e00e807d0cb200b43098a0b000a0e540cf884f00162e52016c00514160e541cf802d033e0e8c03280190bd6018469185bd04060804331825908ae1292016c613096e19b43508af517aa259c01680a30c3e096412a81630581041610182011455039e04d84b70cda1a8457a8b7b029628544b3407d8c3a187c309801d049a186c1c58a0b0746079c002818d057e339c03e893f01ce17a44c081ef0209039e07381e70c2600740c6879914160e7c4a38b7b009e282c1cf83a3000a102c3c78009093a068605a86d681cf184c0738798830b111c5d3834481cf282c00e83a3000a17ac1cf81e70c2609343c7861f00d2029430d818d057e339c03e893f001e251c5bd80950b42013c24e803303a62e9c04481a118ba07f405582250e52061419e897301ce225215fc01901b5079e126818d096e32e425241858716339c49f879516c606142d08033057e31740f3872b08f6270c4758d0d11dd06160c2868f0e6218ac13e88850c7221b215fcce715820afc315893d0a620b2629c8846857f1cac39489c512e6098c3c28884849b13643098799000a13740c684df001217ac3c08b7a83ab18ac3958729138625cc276826310f50636002818d03aa067e183819e83ab184c1a7800514160074126861f03aa26340c6861b0c26187415f42c79a660d1215fc07d074624fc1c589810066339c082cc5d0e56270c08284f1106618e42a6424d8c3a09343098798849b1874505801d073e251c0278613074607540c6861b127e0e541c58005049a01f4163424d80320c7467f41d5941600740c6839f072a001425b84a503aa03b44b38d3083ab063425b84a5003a282c1cf800503aa01244a388b683ab013c39f80fc831b06340ea40af89be1374057800a831b184c002801d0716282c1d183950c36093415f893f09be137426c839f128e013c0c682c79302006c019800b0c3e339c5d38c5d0b0a1cac4e1862d15c604120c6ca0b003a0e7c4a3804f0c2600141c583a3072a186c12682bf09be137426c802107be159c2c2820103fa339c49f893d0f3a2d8c005818d15c6071434782750dc50afe26e84d900320c743ce8a6e849b184c26c801d0f32282c00283950c36137c26e84d9128e259c010865d1302348c00d4243901e29ea00ec61d003a184c4fa401d8c3a184c00e88a90f31036e183898d0011007606d801c820b225431c891881b7041422c8243000a186c25b84b515a2282c309845d049a01f451a819f0c3a036a0cfc06707fa26ea06dc93f00fa02942d083e101a600cc06d83b107a2004c1ff8841033e1db413985bf19ce31743988b63127a178c404424d800a282c183831d131a0ed2121c0050c3612d450580690032029403e824d00221874121424d800a01a40328019049a0072148c2bf038d093603e8a0b08ba0f8404a85e70c3a0f42121c3d107c1041622c810503ab184c26c879882f320c44a18866820b12d40028a0b08ba025453980af8bd61e0202cc291141e2042002c005193201640028961168101660028d0708b100d6218838708d5005615b86ee800b19645058613006a00141d183830c36041402c80af002a30da057ca0b07462b4425a82f7076e06dc1648a330769005632c8005006a282c1d1861f0c360e0c25084a508be03e400a804d05ee06dc1648178802b03e42f783ef082600540b58504802b0fcc163875100c21c4400a83e50b82156c1f6874280b312dc4db877e800b00d430980051252093461a4005806a19645058059072a0e7c25185b7000a2b4422b899518c203ec0b389d30f390016505839f14be33b41b5800503aa059c1668205165e0cdc0578242894700d4126c613096e08f65ea834e80b3))) (q (q (ReplayFast.packedGroup 6 0xdcc1bd8bd10b65084e05a8033056e038c050893a800302e405a8033056e038c05080011576158c27082ae800302d400a814300660adc0718093037a05c414d8033056e02d400a814302e206f41638001017d05c60b18a5d001502fe01982b7016a038c04980a10eae1d3c3108625017e158c5cf40bf82e21fc2000c1bd0026003415186210c3a185c27280010426306c5b340b9816a00540a18033056e038c04980a1058e0c1411e8bab017e08b405c804f02da08e43f683a70a9e158c10f82810cda1392116c3bd077606f6271800509cd02fe05f80b500660adc071809301420b1c11e8bab077a19dc49d40bf80660adc05a80e301260284163823d17560c1423780b9009e05b411c86c70fd902e61c983e707c615842248a07082e194205ac2b7006602d4116855b0ac60a041338ad301720b1c1458305047a00ac1de89e304a603440b681bd009e0df41c980bf057e0f8a10fc069085a06941f184450726013a05fc267017a02e405a822d0ac60a0416380ff017e0adc019861d059208d410f81c5088a058c027802b07260fd44ac42c9901a0d641e082ef05a607640f0804f00560e4c55c42c7856e0274160c14513250afe62f8389081a10a420242af8dbe33dc243869c8517099c11685630ac2187433e426784ce028422e8bd508360da2140c0050001099e363822c847b058c1828c42845b02d415b8033047a019c05e80bb028605c4116826700261fd2133c2b7047a050c4c9809d045a02f405a80bb0066019c2d0821302da0944027841708321944121c93b0ce21b7c34e8471049908f611e80b5056e00cc0508093013a03441218d2f04ce0f9c1dd83bd101a0324135c2350b35090e00981630de22784005824307821fc2133cd2f07260c04027823904d502d615b80330a9e09b405a880d0786099c04986230c42032205ac54f056e00cc4fd80b50266050c02f8993077e02741f483e7082a0c041a6804e84db065411a81cc84d709ac0e6837d04da0692135c06900ca08d40e6815b06f9099e15b803313260fa41f38145082a0c04609804e849b000c4784243805603240b1818f039508f615b8993056e08ce1bb8254844b155c51a41ef84fe061c3598a1a83db158c2b841e788fa20ba0f1c255165e028c100804e836f0e0444e41a181a611ba0cbc005189a065c0cf8afb0b29065e0028c75032e06842ca848f167e2ce20d0c197000a2bda0cbc197125200146254197800a31040cb81b703ce00140d08bb5126506860d08c770342085449f80050bda18ec483887f123a0fb4422847b11d2136c26b8109046a07b412282ab03c507b625b800510c609f44a9895d0e6205fc64e8a5506663124112858503ee27f44a085ba836f06dc0f3c19f0c760aba0dbc1b7121211ec31088ea836f06dc0d041e3896e00145048b41131e307c624841d0bde08044ea863b10c506de310863b12bd068625b8005110e24b448d81a119820a1c5ea882e83432edc1c58a08833f00146324197800a1a120c6c2811055061600685f682231c7c2fe410b82de265a084c00d0012002c3a440fd906e0a6440b40838cce020a06dc0f908d5030e3f680af829e0692046c1f303c9021e043892f05922452043c7b5011a212202dc05b125e245429b88c480b7016c29988c6800b184c002407d91aa228c43988d30a3e340202dc5310a7500160028986805b265c0b7804e80330a0c4a54017920e240c42e8a4f107d001602d8ad1000a00b42e984b9151a2b945118613141628f400b805f1a3a18740d08798802f00b400b801900fa0014335830d1a2901f6532800480b700b44b286130032005c00285d314d2099c4274019941600140168a3d003212e403e4019802e1294016801900ca32ea00bc4df09ba13643098cf3005a00140438a6b005a001400b805b010f2b4424c8852802f282c00b83950c26137c26e84d910c101f6546899c80b700145058017072a137c26c802d0c261e645bd894716b2018200bc4df09ba184c5058005000e00b42e9866b00b6116425c8ad1015e109424c8a8d1446214c2bf8a6f01ba1fdc471874703e2072400b405b89ba13643098005005a19ac0848019063a036c486879c805b0014339861f0c260d3c32c802d00b612e456884b5141601f41ca8457010e184c002866b0186176458785e10bbe12ac085822d13ce0cfa07bc8430c55030e016805b15a2282c03e84570c26001400380c30896090c2d7861081871964016805b09722b4425a8a0b00fa0e5422b80870c260014003846b0186019430d80f7024a017c116816704d62f6412c40c3872a110422b84b515a212e40a4819701be090c11983dd0c21021e3098a5f0c3e31844ca83b704aa05b40b380fb02920b0400d802b01bd01f601689510069016e309823d005b0014339802c808f00cc06f402d806a021c01684b900b625845058395074619643098005000e19ac30d861f008e00cc0618067089601f42b483e8818711ac220807d024a037a043c02d0672016e505802d073e184c0028659000e187c02d84b915a2115c07e80c30c3e0014335861d135203243b281e280b7196430f82c3141600b41d1838b0c26001433580070942129439184310c3603e4079844b0c3a26a43cc807d07d2022c0198c21186e250c421862b0e56270c4e2896910bd00b60028673005900d6309834e805b) (ReplayFast.packedGroup 6 0x17a07dc0fb00bd0216042805e80ff01fc02f4011802203fa007c00f01fd031e00780c689df00cc4ab44ed8ffa24e204cc05f0132116a273c00509c1138e002859f09be1382078c0f100bd138650f831e89bf138426f87fa89c300142cf85970cf9137e57980f30b462b44254857505a630b435c424182362a0425b809b03e6090226ec2d7001513660508354898b09e42918aca8947061c13c852316a9114632384508913032425b8b41013e002a227c0a1024d0ace15980a117aa32f4227825688ef05840e7446b88f21732214cb4d0e4610a4019874c88a3001434140eb823207fc128830e819311440028c75193a018c33b846b00c203ac3fd867508b22d041c58c1f011603cc07d80f91626052423b84890c2e0f3431d88e908f2230c4a48619019112262298489124e244c422815d0a6a13c41448acc8913114c31d884d1266246c144858702ba14d456684ec88ef0e944db8bc088d722bc31d88b488a7218c31d886a88a3099c3348445939a1114495426784ce24b43208900888f1dc441744458c8223fa060c5990af50226044805e80570304015444197b6226432288f8821b0bec3af82d3010a0434120443d8aa61542218c3af01ba10d4410442d813a2bfa212c1370379106619c8650882b16d43a9440d8ca61a0a201c597158d0fd61548c0887e717542eb800887e30a240ae89ac8593019c16443b984f20ee2148c56105210ee61dc89df071d0fbe2bd84350b010f7e1a08b9c879b23c46618563079a237c30b86190cea19dc1ef861507ca00cc4c580670692260422c43e58c2e08f21efc617057608f6417823d121d0f7633b88b487a3193c3968af4879b114c1dbc6170a290ed616982cd025e0d5a1a4c8350b410d1e1a4834700110e9e25c80968727026402f438385ea0b320eec925116a221c42681dd11410c561aa82550efa059c18a438183c20b4a00dc1610036305a1bdc3bf06f30e541f043778b9612221b9c33505990dbe19a80088557090c20e841f08b1090e1558aad0602090a1b4c621160103b607684a886cb17742ed800886b323bc241882c869f18fc32288f1000a2382148c14b05210a865688bd4849f008c01282630f1907962ad895a830b17d41b2408394222362030c2fb0cee19a433a8083001e00440c28509049e0794030809b0c2e09544ff82a116c218c4026845d14260ea407a8981059301a41ab40a7814e1952127c24f00c3185c03041858c2e061430a88e6830b0614030824f81060bec04d8a2b02e62a0422d406180c211da0c2c669049e020c33b806105f607940c281e7121d093e0418011001e19a433b87fb00c625fc5ee8517079a2b3a0f2c083001e0bec4de8085075627fa0c2c4770022003c04d8a2b04aa27fc150804d040207cc4ca82c701ea0d5c03484010afe220431d82c88107018404186f6814f18f42e288fa8107020c3bf80a7136e028c3af84fd08c1029e05380830efe19d40f281850b750796193896683c7028c4b3417788b2116c20e85ee814f020c3bf82fb009a18bc0f1408380c20bec32580630d9a020c0bb8a808107020c0a881f3014e046c3178254814f029c027825513fe106c31884fe80c712dc3fd406185f60ad412a809d16fa1fec049824104a605440f986770cd21864030806503ca259c02f804f00ce19d41fa8a530af1018607f821b06ae0b3a02fc06300c2017c004424185f62f1c5e74185883a1162084cabb08e502fe45f8587118500be2cf8b24803707c40e4400b92ce1942004c01b030a02fc004866f18050026319801b030a02fc006800b00122e8a00dc0bf0c2e2ffc48285f3017e002c0068009005e006c12780bf02121b6c338867714ad0426006800b001202fc08482250dfa185438585f306b609043a186190c260d3c5dc4241801a002c004801b0ac609021a7cc5318050426005800d00121d5c0848a24849f18c423941098c2e02fe427824f017e213c006800b00120a043ce89d30c3a139205fc84f1492213c005800d001200bc00d83e7157e1e7424389d30c421d5c38583a30c4a187405f40dd8092076452c40bf957e300c42784e5037a1cec427800d0016002437e851f177200bc06e862b07e20a1413e82870dc22c0c05f871a81bb213c006800b00121bf428f838b0e561ccc4e1869509da13c431d863f0b0a04243578ad702ae2ee400588e3109e003406e8009161a1dfc581827d02ba1b840e481cb044e0de436d832517cd0cfe22c8499071102be01982bb1316019c03285a10c1e1fa405781ce80d7291463a8ad10ba2167200fc01f00d6071219ec0a317750ce620d82590cce115c2614337901e047420d8385129a013a18ec80f0a0907ae05481ea862f19cc47d43118fd60014405430d8c6e221c0028876860f012426242c988fa209a163c2d3059a04bc5cd42bf90ee0c9445342af96e61fe416742a3916a21ac5f6893885372efc167428b913622543b1889684cf18ec31e88f88487342c027423d88fa23c211ac58f0b21087e33b893884270e7c2304171826a06f2061c033056e09b41b781cd0766037205cc04f136e274205ac2b70066030c0e64001816a005401982b701c6024c05080b90002084c0a18171048611bc1de89d28427000405a8bfb04260b1c019854f07860fa4224804f02da08e43f6421380d202d400a8143056e00cc10985630c32)) (q (ReplayFast.packedGroup 6 0x121c56987e2848b1f7c3f784791661061601e803f00a2014c02a803b048a173c28d81a700e601d430a86230c42200c3e987e7050a11fc3ef85490ffe18ac398873314aa1a4c34a8b530bfa00740d9858d02ae201c0c2825904ef11d424187e301421f1a0c2c07105ae0c140c287da848b150c401823d8a8a08d63ef848f0fdd082601b8b0083db2b440cf41eb87e619f20dcc1b911be00dc65341b98c8e29140dc87bd006e07ac33e8a8d097203cc179853683d715740f583f707fa2f142b6800883d72f340f541e789c611544ad406d81e614da01bc61700da0f3452281e70c2e23c41db890f00da00dc22c845b08f2232c1ca839f047a251c0f6804f04721a0a0f6c5630576251c019809508ee013a0f3c6170a2a0f94036855f121e185430b88f10c3202bc5a2410b9042116205ac68b0dcd00de00280e9123612b40368619110e00dc49987fb096e2b4449c890f0b1a042c159861510d624940f3870514c20e2c22e808b0d9222d411c8617016a23c20f3c00501d2246c01b893300da1fec0858615056621ac25b89390b1a2b4430c84ad0e7a082445a8239169222d4487806d08c602d65a280698ac600cc05a80690691042e00283e4806f1fec30a80370c320014036890f0abe185c47880af03cd00de00280e91236249430c806d15a212d433a8939110e232c30b852111e218bc01b886b0cf622d413b863512c624b42ce81d90b7e0b1c4ec83370e1a022c4e282a2806f157c1598037148103a607486190216001449b893901d219f43de81b90eb61ab460183430d4e023c0cf410b81d2166c31181ec81d3001407481ed0216166c49c41ed800a0a042d9806c8217042c07481ed046a025c0648ad109c605bc27c4235800a2a620f6c0050c8e01b433e410b800a03a4085893703da21ac28385ae83db0014074810b03da24da085c00500da042c04b41ed83da0914002823511be042c2818cd0846b001419541ed800a03a445a82e503da237c04b8ca683db00140748925110e2b4425c82350216265c465806d109a055c49b852f028103a600280e903da24dc48786850a82166c243806b11bd07b6002806d0ab207b43fd810b95a212e408541ed800a01b42ac835d0d0503a6002856906961644036855903da03a45a5434b8b460d2a2c8c005126e243c33e85410a0e2b445a14569800a15a403689370b22243c5c0867c8b2315a4002806d0b2224dc4878cd11686140e56884b90a0616b41788997073a28fc0f985ab81f60b4a2b4c0050a8e15a425b8ad1097218542d54569800a15a22d9c559050116be5688c648b5705bc4cb867c8b4728842cdc005096e237c487835d00da32922c8c54105010f6e1ed87b28adb03e438340ff87fe29b407f44b387c60fac1e2828085d30ba425986488abb0ccc10e83f70add087e10f84f88aaf2c6c0de84a0894726942fe44558a8a0a021f8c0a3136d0cde22d845d066e0ea21eec58d136503b608e811901da0ffc04443d9812a11721d0c0130ae10a2625b865084f307fc08c804e843f05940b7804f01e20d120d6c3d901bd01ee376859f0db213fc41083a1072e01a43a3857080db27e42b689f90b2221ac30a81ad116a01b433a855d12721864172891b124a2134291815d110e01ec4d586cb07161a4c2f184a3104600c41d883e680db06b445a806d12361854492884d0a4616444358933045209e45a341ad843e164433d855680db185404b88df124a21342c8886b00da24e433a893305122b0c33b88b50c322134114891b0a4621ac0ae88870b12061c0d686b508aa0fc2144c28907b901b6323806c8b23185430b823d054229140308ac303350ad60508b7d08ba0e7c52f42a1856a025c15080a113ba2df2262c45b08b2027c4b3867e83d707ac1d78ad084af028412b4279830e09e40ae84c515cd162e3e285f08ae315ec2c0843508010d061668343068200222b6c90f0c2e089439745698c4214522abc6390c2a18643f045518c4a221a2a6c09301110a2e39885e3104618fc145453b8ba215ea1b4c6290a3e0da449245378a6e086c25284a90866002229bc0f91321095e12b81730d72095220cca810616106219ec33d08332a0425b864b02e61064282433d8efe0cf44db401b8322006a138c22304e1113e158844e86f30ef41bc429f853e2df229ac09501c50d961de839516bd056e1b2815b0a3114ce22583e889eb136c26b8008892b1dcc0cd440d873e117211ac5ad14a1057e34c823502be13d218fc54f05010c3e428819b113a2e0c43641b7836e066e30a819a85db155c4ad419b85da066c44942ed8c260bb433a851685db125444f86771142224c44b889b0b8a186430b82ed111e216418f8669061d0c7e20686131141066e30b888f08f2222c112819a861f228426a8005012e1104299831f0043251c15d80c9091212dc5048b411a4e259c075830f004207ec37681cf00662d32299c0050cee0c7a220c2b3012d066e446861703350aae15584408a2f227c27080050f490c8e31f889309aa20a431f86530646327221cc4b714850c8e25b86290926349c5a0881507ee027c4b38a428557001464e40e985560c8a015c02b01d20222057c67b015d07ae00281ea81ff001421c409b800a2662035c06b09c1017e04d805e81d303a402f40f581ea017a062c0c500bd0246048805e812b025402f40938126) (ReplayFast.packedGroup 6 0x65e33c83050c8e0ab40cb84f50312259c34b8499046231e41be40d38cf2034a11ec28b0c55034e069864b031208d6336826681a700040fa8ad30cda0c1415686290ca2278c129809d0986105c20d841101a61884663826681a70f041f083e301a62fec11a86210acd08d60b589e5012508463148b5d127906261828189001507d63148025127506ae41d853d11d501ce19982cd04220df2037c06f110a18cc186406f860a01bc43c4071936e2862037cc5b160d009e5698027050a3232013c001134200960508c5b081a0c02011c0230f5e188401280710f75009601186150f5d008e01182350f1201cc3dd87a7090e124c3cd8ad30f05008e011879b00e608f2011c0730f761e4c037879f004a008c013824514fa1eac0fa872912e606ac3c68265064a18743e142458f261eec1418aea83eb01cc3dd862b0a3614ac0fa423d8f76121c3d3423580e61eec11a827d03561e3211ac06f0f3e1e9c11a872912e618941274235804e009403987bb14fa1eac3158487091e146c3cd81f5946a1e5a0d5c06f166506164b581e103e901ce03786170f3d01be03987c30c2601ba03acaef02de2a02039c0730c7a1e8a039c07300df01bc3dd4073800a1f0c03986fb0bc601d43db86750c661efa03ac025004e17142884073800a1f0c3d384cf0046009c23340718f3e01be23d87a680ab11c4467405381e20222028c7a50c8a23fa01dc06500ce0d041da40158286280c00a402186ea07340e781911529007601d8803003a184c405401d846a014401d8803003a1f2c02a806f0fd619dc06484b700a61f1c220848900422efc3268b41098a27c404a405380a61f9c23e87ee80df01bc31e880a80df00ec334880280ab0cac029c03b0c2e200a028c03b05e500fe20c845f074a2bd412c403d847e0adc3f4403b830a01cc02a805300a200fc038803b007a01bc1a5876b047a01d43ff81ab0dce0d8c3ed8679046b18cc40341ab846a00743e5823d00ea1ffc2b081850d2218ac28f87f3146a0e3203ac18500e601d40d5406f871a01bc11a41ab8b8a14944d3895480df06ac3e9823d064a1f6c0c2801d0f9601540298051007e00ec01e81f70b9e091440386790fde1ffc23d89530a621f9c398862114aa01bc3b542458c6608f6405861d066d07de2ad8a34836707dc0bb41858fde06143ed8283162906163f781850f9e09f458a417d84723482088c239031e3482037c07300ea17142fd401d8222200c14c8111100605f43f3805100a600f402a803b007e00743b5807300de0444401852d0c561cc434981b1030e2c620d5cb110fdd0446088880704ee0144029803d00aa00ec01f801d0ed6044440386750ffe17142948b530e421c3c50d8b3682230144029803d00aa00ec01f801d0ed604443ff85290c2e1f9c12287ff0fde06ac3198310835701cc0388075095e132c27485850b1a1fcc176823c82230a8c088827f166d044608887190c321f4c192866f101504460288053007a015401d803f003a1dac039806f0dce1adc08885230fe619bc40581b30c32055c3e98187035506ce0288053007a015401d803f080618ec30341118d6e0144029803d00aa00ec01f801d0ed601cc03781b1030e2cda05ac39508b1007601e8055007e014c01d8051003a181c0398075016a055c15985cf0c2a200c29c81b30ffe161c4b889c3022106ce0d988070566185440180b502ae00f401f805100a6015401d85cf0a720d2414a86790fb506ce01e803f00a2014c02a803b0566173c30a88030a7202d40ab801d0c0e2f8c38486bb03650ace15982f2854719ec3ed41b3854606ca159c2b30fbe14fc05a815705460d22159c6151006188415987e686571f8c3f384710fdd0ace23a8c110fc508f623887e2816b007405a835d100d02d630a8803016a1f3c14782b30a360d9c3ff803d00aa00fc029803b00a20074303823d06550ace15987ff06cf0a3c01e8055007e014c01d80511646173c0ae853906910ace147803d00aa00fc029803b00a20074303853d05660cae02a805300a200fc01d803d0b9e1be44e48a4e84ef19a440540b585e602d414a81850fb502d605a8277065502d605a851b0a7a14e429f87ff0fe61f7c280843d0b52318440386390fad02d600e835d100e096416b83050fb602d43d0435d807a015401f80530076014431a86068697188419bc7e702fb11ec3f7401d803a05f430a8803030b1fbc24384930fc62b4c3e3417d830a1f6c30a8803052a05f43f982b30ffe165c56e8157069214fc3ef862114a21c5a159c07300ea14f419b878702ae1cc42808a550de505f63ed8615100614e4159861b101500763e7801d0ffe00f401f805100a6015401d817d0b9e05741a5417d803a1ffc0be87cf030a01cc03a86150a02200c2c2828f0a7a128c3c3401d82fa007457087f2803b1f3c0d384eb0c2a200c29c828f06ba268c00e435d851e2d720bec7cf034e055c35e836702fa08041ae4367834e1af43e7818506ce0edc59487fe876f1f3c0ab834a86cf055c27e835d8a761ffc1a5c2f3051e0cde29e83370f0d0d263158337934606ca195c6210fcd01ee376832b082a167c27f86d900f6103c66d8a810d410cae28e836685e7185440142a3850a0a8a15dc4110b010ace14a807300e218ac399869506c60c94151c6230fa50a663f7829505320a3c3ed87c70f9e)))) (q (q (ReplayFast.packedGroup 6 0x36c0018009017613ba06dc0330552036c027842b072a06240c780b70a6906260e581f90399036e1cf844907d5026e0c981cd045e026c02740038c52251418f893b0f32251c01982a9000600241358148800725143148799000a23c449d8143000600cc15484b71682282458f8685073e0e542d8804f012a036c32841738552264a0b8c8cf090e23ca0b5c387078e331a0b4c9b118ad059637a809682bf2e1c27240758ab601d4576413581422a0432780fe8213013418340ff8562304a076c5e50b0503ae3258b3d12cd01d6325807481b7063c5cc409d81d61412047c4fb045a0cfa029c0db011e004c07c8053096e0c0c252405380a6001404e868081b7023c32183ff16362b440ec83af04062e1a06bc92910c609f443f409d811e004c06b83350139035e19a808f01f20ffc58d8a4d15a2076445e40d381c2037c0dd82bc811f03e404784a5096e0d140028b73066a014c34040c9926e246c4ae8924811f034c09b8135011e032458d40d380ce036c09b808f01f225da064c0f9059e2dcc1fb814701da013a04ec0f90a15024e07d84a880c32b04424846d110501563098053148a19d4309861700a6133404e80370c3218542ca84d50c7a018447b88e110b623ec2e280550cee229c15f8a4b08f21d1445d86d30e1e08941e788f508ca1d8a02ac0530c2600dc31e861711c201542ca4069812601a200ec01d02bd02be00e822a804700740118328815b0074011820a812f008c00e86a88127007401186a4810b008c00e869e80af008c00e805680e700743464071803a1a6a034c01d0d31018e011801d065d014e30b8615012e014c03186130192026c034803705420212034c4b70d42078c5a040638c2a025c029809b0192184c01b806300d2184c34186150c32185c04b805300e2158c0578093111101c60348615012e014c1128613006e186403884b700e6114463540738c2e185404b807115a2032430984b70ee6066c0ec83a700d200dc30c8a8d0b3a01cc40e897907e60b1c24e81a3184606743608089012a0216319888880e301a430a809700a6026c06482250c2600dc30c8071010a018e06b8615012e018c06940858c6631aa038c615012e116c03480c90c2619d43b9819b02120fcc07c8a1d055d01a630a809700a6032411286130cee01c40348773033602b433d8084815b032430a809700a6026c0388677044a184c034877303362f142b68715066600241fe831b013a00dc56883af0c1a1614319892312320ee4425406980e219dc30b8615012e014c04d80c9013a184c01b86190cf628e4126869d099e03fc568823900d2111c31f819b178a15b438a831b066602b400486d308161d145c840ff8c2619dc30a809700a60894064867b010a1382038c615012e014c04d824300e1026e25a872c80e3184c33b80530192138430a80970cf619dc11282ef0e4a02140e0818115a2115c169820102ce03fc07d40538192026c30b8615012e138c27c816515a202a453a855707ee013c03880a302d6014c0788171068901c630b8615012e026c271816515a229d42ab83f7015213e4038804f0c2605d424a877901e610940a341658136138c27c861302de05cc0f9816903fe25e42d584948213185404b8a630b3a1e0461380f30cbe14da04dc1090c261a7430b824d08d600da042c6170c2a025c3098165009a0fdc5268be10136155c40c8437083a262422f86890109059630986170c2a15bc1998335001210241fe8d3a8213185404b8675019212dc5048b4d013612a406cc5a702ed02763098037013a035e31f819a813b184c01b86190126221406b809d00c70bfc031806c81af186404988850c2600dc06b809d0cea1854064806312ce026a06bc6190126221430980370c2a027404b80c907ee034e39f804e813b18f443b40938c2618cc01b40738b0217fc2c14071843e05bc0b28171093e013c1c9808880df054415d83a080a3014428b4027828602f40704007800e01bc0fa861d1489001e3148027000e01c2013c2ad004e027418081f500de034c06c80d701260424004807309cd042656984d707b6253a06bc1f500de0014013809d0602034c56982ad00261bc41d683e101ae138206cc0bd09b611ba06bc56d00e613d4004844b1009034e00281f509c215b4069409d804e01bc3148005013a19f2049c0930072038204ec04d03ea0ab43148007089a139c177856d00e6034c27a83e108360daa013c06f0c5200140fa802700020ab40a2814300e2001c04e80d707620f141de810901b2024c37888430c561cc42f1882303121134259841d141a15aa0c4c301009e059c1294109855a08ca06bc007013a0ab406b844d07d2036411940d7828a2b4c1568301098e013c12a80d907ce141c1898d10813b050c06980d709ea0024225809c81af0bbc156833304360b340e881df03b608dc12a80fb01b2306a069c2ef077a0f04004833304360b340ed80fa813b1884237828101ae0fa2038c00514ce01be0fa802700020ab4314830501a6001433c806f028a278c06c80d10c420a0404e846f04a60ec403883710302210c166823c813b11a4084406f855a278c33c81f5060a01bc01382ad0c5202740cb825300e208c43288189094208043aa4231860a0ab41298001013a01c434b81f902ce0df4049831b077a18842378843015618ac394897304c1) (q (ReplayFast.packedGroup 6 0x1ba2001c6290f3224ec4a2800300361e545ea8007014211741c583a3073e007c47780311076008c0ab8c61038500c601982b1004b10b4227402391ca21d445282830a720074108401f91ca028422e838b15ea096465e81571076319c29c801d8e56270c278401b90ea09f400f801b1076239429c80e4803700c443a827d003e2394021802511d6254c39589c30a620e2c01980cb0036116c00e88e715c613c4033858d02ae05fc4778a8100460adc5d740438116006a012c561071621d413e801f11ca032c02188e70a3e18ac39589c309e2055c00d845b00ce05fc0a5823b0049019e13e851f0c561ca44b987310bc6143c4ae825f04c6083c213812301021a8c04b404388b6007600e802595022b44477863711c100762a7803310ea09f400f88e5009200740c482b7004623ac11d81c9040207cc29d88e9004a176431d88f0804b18441ea85188047229443a827d12a61ca439989730d2a009402380ab13520f3c4e3831b00450096452804902760524094812513da008e5b9888e803b0e5413e801f11ca05fc0c8801d11d6254c394897300d500760ca81910a9e00cc02180091406037c092808880370e541cf838b10ea09f400f88e501360074473801b11d614c45db8953004625f4474872b0e52013c4e1897309e2055c012845700ce05fc0c8806b84c602ac4e58015114a186c5c588f080cf00cc0e5814b056e07f4452899f05b223bc447891f0861009616b845b00160254477819105be1b04447401b90ea0074473827d003e026c0198395073e008c027802508b6006c04a4025873e21d413e8023009e0074473801f072a009448f88e10cd618f44784043878614ca012c109000a01aa011c947013e238422d84c1024d007613e801f01360e7c472851f003a010c027809f08b6130408b88ef1326267c15b88a4803b09f400f88e50a3e142404d8033073e0e2c3ae88eb1302019c211862b12fa1cac39482d7138627144c2897315d22b8c0ab85850b1e163447782890ca2238426084571502272c01280ab003a01c40398261015a1b7401182ea81370e2c472827d0c52146c2b0854f063e23ac47388e1176e25544be88e90e560b5c4e18ae30c6e16144778651150210c41a7888e804b0b8c16e88a5111e00940b4403190ea09f400f88e508ba022c04d803308b21ea40188b5f07d610ac20b804f014a010c28f88e7077e006c1ec4043847600cc13e862b12fa1cac39489c512e6092c0ab87ed039222940bf82e500862f24477409b907601be29c815d079500c628d845d0116116443a827d003e2394314862b12fa1cac4e2824b02ba20ec18f88e10c6e23bc540831f0a9e00c2012c1d9004900c647086270cae19b445282d9111e0374012c64111d1007e1d1845d0f52022c51a855b0aa620ec05d88ea800718a449d8799128a000c06d8795003e039c41d88e502ba14e41478c050c55007e47580031076009445282950c52251449d879901b61e543c3872b138a00c4083845d0f52116400f88e5013601bc59f8a8107ae0254008850502ae1af40ff89e905a6223a083c8eb000620ec01288a5052a18a44a2893b0f32036c3ca87870e5627144e181ab07160e8c1ca881b11ca007c1ee877b15aa116c477888f0b0a247c2188a8081b72f545b6825701422df41aa877d08ba04740b3839f009d0096314893b0f32251406d80250f29036e06d88e50c52000c0d5893b10760a3c072cb5d15961caa06dc6290f320a944758003107624ec4a283a304ae11743d4879501160a3c05dc7870e56271404d814c80df0e8c477863511d2079c084850500de05d204dc9b715e60d44477403191d6000c0d5883b0c5224ec3cc89450176026c1528143067603944eb827300621e540bf828f0f0e1cc434981b1035e089c0ab815d06fa23941d1831d15d9026e00181ab11d620ec314893b0f322514452829501360e8c6088aed11ce11743d4808b01421e5454f872b138a036c4cf88ee81b7028454089b707ae14140ab89e9111e0d0c4bd409b914a18a43cc80bb11d6000c41d893b128a239400f809b0f2a2f545b682b513ae2df408a864f0629026e083872b138a270c1ee8a4f0ef623bc474888f0686116c5428a80803f041c39589c5052a18a43cc893b011602843ca815d0495000e4a283d30c521e6449d82a90066026c2b0854f0ab623ac47388e5000604841d980bb07ea0394071817f031e050c0508095114a1e541bf828d12ba29f42e385c902ca0e42001c0db0c5224ec22e80db128a026c2ad856102e6000c470862912761e6400f8111024f18dc477411180660aa422c8a81024e04441ec412791c200443558645111d007e05088e100660524277863711de116425f8a81003e02dc32088e90b4e144c1f183bb145a0874004401f8552063c0b0801f02a9036e4a2809b0ac223ac2ad88e502e6000c314879900660aa449d838b073e0e5402780db014202543ca818f02c207140be81f103fa22941d0828d176e23a206dc2a901c6049c08880b6813705cc314893b0f32251404d80da82e718a43cc89451276027c466817281b700cc15480db0012064c0c4804f073e0fac20b8458813718a43cc894500660aa449d83b30176188c1fa80e501c6239c51a817f031e050c05088e5012a22943ca8395051a2e841f340038c521e644a28033055224ec4a3831f0136) (ReplayFast.packedGroup 6 0x7e17e81d9015d005654080ac801f015447e88f3003e229c05388ff002a216c14680970e5603441338487091e124c0018075119e22ec40f800f0d0a03ac52888f5130a057441e856106ca025401c80470112049408940af84760812031c65117fa2efa00ac05511fa05c402a88fd11e6018c05388ff015e2a0425f84c101a2005413383ab132a07644b3812f002215c2057c05511fa23cc5ea80fc807f117c01f83a509fa1a82053c05511fa191c0818a4480eb23cc02a88fd091e22ec24388cf0006041c03a409780aa23f400f88a7051a23cc243847b0c56233c470848f020e22ec03ac83d0c4201d40844081814232f2031c0a101f9014632882cd03b22a0200fc01f022223da00fc05511fa23cc06d801f11fe014433c805511fa020447980bd000203f2028c01f046a23fa00fc64700a2191c522831700aa23f447980db003e1714082401f80c6069c02a88fd0102216c00f89550e62178c52a872b138a1ce4292835b11e6025c05780b5014e0ba42c2858d11ea079406e40b585ce07a412340af8886164a053c05511fa14943b080af040e143204bc05511fa149447985f902b216142c688bb03ca23d2031c2c3107a039c02a88fd003e2554394897306b6061c12f82630246018c1f6408180aa23f40018b1704ba23cc02a88fd01c6001c07e403189820202007c0d1148a0154007801503c2029c018809711e9029e19883430d0a0fcc060403180aa044447b801500621ca43a087310bc60784480800f0636189c08588fb014e1a143b184c9066a009c00083b1018e11ba018c015022223dc02a88fd017a189443b8031012e23d428f862a812f003c2cf809713361162007c00f01a22912007c0b501a2044400788fb0217166404b85810af610d4085400f920217cc26a8ab70d9e051c30482ff001d02d606881e1002900c602a88fd05060a1c142827d114e207c41e885b060a058c01840ad816a02b208ac223026e10ec00441118c4202f2086c33306dd042647a851f11ed041e02a88fd0a7e14b429c88bb11ee304447a401f80aa23f400f883d050a039a00fc05511e623f406d88f300aa23f406e810700aa23cc47e801f01f9041e02a88fd10b609f443b86330c3e2402071c0e311e5041606889008207187400140fd8926207a076c6210005039e43b805511fa0396312800281c7015447e80dd891e22ea06dc487119d0346068861d11c1034602a88fd08f623ca05ec055000623f205dc05506ed02b622c845b073e0e4c02740a588b6116404f83a5146d01de03b80fc8137062c190825e80e30154490406d8afe0ff400440678836103c2504031855a096a011c023060a19dc6424027860a19b433b8679004e00c46248a8103b22a14086836d0482278a018c59f12ce169455680a304860db43af8181179d009e25b806d0015008e33b8679092200043e840159586019a000c66d0cee03ac00a8001150212fc25b864f0046009c65a402383b20ebc06e857107f618842c5401581d619b433b801518920bd454084bf096e025c0ec8023012a00e4166837106da0382011c395077a00c422e851302be06841f14015804619b400a8067912218f4450400181d619b433b865108b6312416b808b0002009c3128773061d009e15b8677004e194422c845b06ea26c41cc83a5081e02542c086d902a6071c3108564804f0adc00a866d0cee130454084bf012e193c11c802708ae0254018806700121394634821d069a28b4068846e80cf02f44f5813708de016e310816a80630f1c543402784720adc22e8027020200c41ce83850c4a160436c86210aca08640e3403180720222011c2c3002a2f2c15b80330042259c01180308087025401c80e28063002c39689b0804712fc04b85130046117407183950071008e04a83bd1461008604f8070802b12dc4a38d2700160fdc4d840018cee146c010808700b60adc0008014804319b433b859f0dda13fc1d2839d136210e42b88b0903e62a0200ac0330a3619dc49f826d0042008c1f5837b07d20e7c1e18009002a050c0c8817d17de264a011c02307aa0f0c5968a070e6d008e4008473085e03b43e685188037246c4968bb71265000e314894512761e64001847b00361e5403581a7051e019c606802312060e8c021845d0c561cac4e2808b013e26dc1d1814c8047000c23d8031000611ec314801b0f2a01ac49d806f01162d040114081897e2a0425b8bbf02061f92033c0670101025e25f8a81096e075c1d04081810218a43cc893b013e022c035801b0f2a000c23d894500de0414481406f851e01ba040c06b0c52006c3ca800308f624ec4a284610746240c0ae853907162a0a039cbb7121101c615b82c080d718a449d806708b218a43cc893b00d625141cf804f013e01c2035c00308f620fc035803080e3019c22d406b928a18a449d806715da1e64019806b063e28245a08395012a01c4214855715761282038c005009201344b381d715ca10e416d853b0c0a1682035c00308f6008a033c00308f618a449d8043096e008a021c00308f600c65b48b1c804b147c4be402396d623ca00dc00308f618a43cc893b128a006c41f801f80660ac4000802517a9006e314893b0f3225140d380db0c521e6449d80a108ba000c23d86290f32251400381a7033224ec050838b07460e7c481853916d22c7457a825902ae))) (q (q (ReplayFast.packedGroup 6 0x18f4057804712ce00a4048c14502460242010c03d04fa031c306803d04fa031c229887100c200f413e80db12ce008408fca0501dd02460798381023e0244085800e82cb19b400240f5822615e201ec0ad007a27cc07a4163818604a20a7c5bf14b102e618480b88087190408e403d807a058c0568059029e036c07386d1008600046954043815a010c43c40558c7601520a7c0030159010e24380ee807b036c03080ad00b209d42b0803d006608fc0e7814f10f200cc0568003090e21cc1b2804282c7040c05641618cda036a0afc0f3001d057613d806e82b30e1c59541558c3a003206bc0af01ae00dc320809482a7025432080ae82a318fc023414d873a13fa0a5c5470e4d0236091808c803f189400f41498c4a03120a3c0bb15da014a046c117009d0196032808d0075050e08a8111001104c60988100827f116c0a0813f08b105060948cbf001d04fe56787231476049a09ec0d7006d01a609f813d00d104ee27f85050ab61af2063c61d018d006600c80ad04fe030209bc0490dfd04ce24b84c28023125c008412f892e1012095c4970801040624b8100801f12a400741298942003a093c4a5001d03ee07d800e81e303c40074123897a003a090c49d001d03ce079800e81f303e4007411d896e003a08bc4bb001d045626d800e82270ff4007411189ae003a085c3ff001d030e1fb800e80fb153c061407980fa01e2016c555005900fe20c803e80770dcc01d410985f60cf2083c04d132904162ad8a0081fb12fc39640f590aa023a077c96f00f103a633280ae81cf330401b40e39936011a070cd3f006d01b63d6806c81bf039406d40dd8956003a06bc63b015d004e01c801280ab015406b40db80aa05e2030c05500c1021e02a808681a7015469640d180aa2af2067c055171d033602a87d08193015462440c780aa1e52062c0550f31030602a8848817f015448540bd80aa22c205bc0550d0902be02a8928815b015444140a980aa24ba053c0550cf9024e02a8934811f0154463407980aa236a03ac05510cd01be02a882a80db015448b406780aa24fa02dc05510de220c0c688b080a70154248401f80aa1202006c055127500160068445000a31d2009c091011100360068a450c3a0154006800f0c6e0b2a006c00509c2014c07c800d01f6078400985830e6a1c744c183fd021a0a9c1ab401380aa0014270805301f207aa006c055000a138402980f9001a07ac511400d80aa0ffc00284e100a603e4079804f001a12843bc8067083e03bc49d838907e6016a006c055000a138402980f3009e01bc1ff801301f2126c0548585083a279400681df07f2160c1408cf7022a088410b806d0c66007c46e808f08c20b34095817b14522c4c15b81c680db01541ff804f015210744f2800d03be160c08a80051272067c0dc808f0a95014e00284e100a60ffc05784a90c6600dc0f689b507fe029a029c055000a1384029821b059e0b4c1c081d90a6e2b440368009137224ea036c137026612ac412808880a7015400280530c661a0400281b880a70154029800509c224d404988b300da0a5c1468283105a21a44428079016e1532036c0050126014c270806d05ee297c17c83f7030a01d2049c053000a13841788bc507ee262403ac0ad012501b6029800509c201d41ef8079016e022408c82af02560b141a1806c816f015400284e100a601e449a80b7018a0d6203cc989028e0ff4153407580aa22cc434893505ae014c00284e109da221403a80bd030a1c7408e858509c6246405f815700f20504365851f0d1e248c279862107161ea464a40bf800a13840a38c830a4d02f602a80bd126a022405583cf0da61b9c1b080cf105a00e458e40bd80aa24d400284e112fa092436289c512e61b9412f877706be0d840bf80ab035204ec066884b105a038406f81bf041a022203ac119055e04ac162857a80a7015400284e10b7e02f41fb83fd0aee15cc16a82d318d20c6c0868271022a0b5c52f800900a604a41a18179094a047403a819d03f602fc044808b018218cc49a88dd0afa122c46486210be2069414881b48183001401b80e910d6246c1b4897c817f01540bc800509c20b84360817f017e18cc33080e90c42032205fc055126a237424680d3105902f62558055000a138408a82d503be13d40018cf6815f001427083ff136a12a405680a7814e288a056c055126a2b4464b40a7887607641d7820305a22e1c111800c80df03e407983ff09be1bfc10e804f0736002200fc055000a24e43018934803b154449c80a7126619e445a882f006e0a0c056891b003a21ac05a872b138a02bc045809f00de092c12485b1109a055c16b82890ca22a0400f8266816b00dc1b4862a815f117401b890f015e0e5456440af927220bc22d803108ba0e2c26084bf014e24cc00e80ad04ba0b0c01c83a90112188407a89251396162200ec0ad123619e401b8bd512a20bec04084b707160ce45498c6302ae0072056c037121e16a45288ac8814f01544178939006e17cc31280ad10d63304053891b121e1a1417a8ac50116027c4db865108ae10fc27f40ad80aa09bc34240a780aa21ac01b853109d617cc4178939014e12dc342800104cd029e01b845b08b2022c04f838b12fa137400d4097817e231204ac00501a102360a8808c80eb047418c40478336227201bc037126d) (ReplayFast.packedGroup 6 0x42c03f401989a2134c00c40398b32007c17d877f05a6048c08b8268806b1dcc0db4031827a0044632808700222bea00cc05700d21b0c00c4025822e058a00cc36303060d82008c0110032009401a8039074600c406b4039941600d6012803702a200d40128039006d00d6012813c8063167c09d84a6804b040c00c80b70b522944012863d19bd009600880250062047400c80b70b5219440018a7f006a04540a182ab07e615ec0e98060806b049c094810f0f9100c600c80b70b52294401a8ac90c7a00c201acb6b0063006405b85a9023a018a012c0110032304405b85a90fb215040a6802501c61dcc0a58a77005a2a0404c4025803215042d4814d16461f6460880110c462efc3288a810062052c0fc81f30c4225ec01d83c90592056a00cc0350032009404a8645008d00d60818018804b006430e8019019a000c0628153006a193c54081d901d601441f7834680330064012891b0022038443588a1116a0b6405a872b138a0924045845b0c8a0472012c02500320542012c63d0006004406f8019023a04fc22d808b064618fc2cc862110a22254328889705ae009200cc019006e243c323804909260072024c019041100e631e8048803318f401c8011023a012402584590032116a025c72d08b62efc04f805a8093047405b85990ca2003c5df40398072337c01b40398c7a00e408e845b08b22d340a04039819a191c024863d019a191c01c8049806e2cec00e4039819a04740338115028601f408e81df016e01bc2cc80c31781003e061800f003f015407c83f2802b11641cf80151626007a01ac72d01d62f02019c459014a0e9427b8bc0803f2efc03a8b750ca10056589801f02320bf402e8014803f002c1c080490029006658980708023004457a84bf009500460198103006a019400c80a104b20a7c019801f023a2a0426084bf016e059c22e8011072a000c01c8089026204042378125035900d601a804d023a00cc5b5863d18fd01360268018803f00643288599016d0066019810300660064323805f01960a7c040801f00e6047400186210c7a246c00e81dd12ea02d202fc05f003e01cc54080c50c4a01da039c05f08b501c60078acf024d017e038862500ca01c403980b70556115c08e80fd00620904067805f0ac20ef41bc844b025e0e22039c0a300b7016c328401f803e02da038c003006501965058071150201942d38419097e130408e80b700a6028414f801112a22d3436c86ea80232a140ec810700760b24008812b00dd01960388419150200cc00c80650cd6014c0508097019a25441c580730c4203dc39589c3091e024a032c071083212fc2608a81023a014c050895107520aac6308065020d01de12c816700ed021e483863b121d01de12c816d01a500fe1f8803e80e32f54029404d864e002a019c04b00662a04185829f0139012e5ea807700a60f440264033806602a406b804b015a02f405b809d17aa2a04260864f026a030404382290dd6186c0ab81f300e2053c0f7409d806601de01a80b6806719ac01b80d70b3200cc3bf8150809b194419385b08097106401f8109014626dc3508651074a027200fc5a908321a8401f8651009601341288a708033007c00c80fd00a501be1f98ada80b716c405b401f803212fc5ea4019803e006413a8af5053e095412980a3009e05b403b401f817a006400f805b01820a4c03784d901420a7c0ff8af51502084a02dc01900b62a045ea8148803f007c00c406580ca004202dc30b0539006602d80b10031025e18580fe803300640cc80bc8127230445f809715c501ce4838073120501d62dd8061809e2a0422d81190ca101661828c5a807b016401e82f5064500f631e8059023a194401e807506460184049812d18220d4c055810d0222000a055c11d0ca2029c0d98382814f003c09c82d081270474328800b0b4a03cc0af8433021a0a6a030c03d064601d431e811d0ca2018403e800b0b4a03cc14d407d8c7603a201ec63d023a194426484cf024e00f403e89b701e60c8a03ec11d00cf2d3c094403d823a1944093812901b2104c0ac85850c760c8c47480f315da188422c804f08de116c033838b072a080431280ab0e26219406a86c1056a00f40bf81d480eb18f408e81270caa0c8c079800b01da0852030c63d00b20c8c08681110199016632980b680ab03cc0148a2701f5008606d8059004100a60858578804300f40148037012a008431b80928053008432980a68043036c01080bf1362194406d80290cda039c019c63d023900a606d866d01ce036c05f8061005201d413a80f501b6018405f8123009e08e4329811b136200a40108075006600f413a805500fa0344077811f87de023a03ec0330a9e09b4063800900fa27aa07ac133028a03d208dc0db017e26c40308029004201d413a8105009e051432880f58236264a05fc03d017e036c010866d01920342077c219137d02fe06d866d01ce18f408b408f83b20ebc0868121117901d607a80e701de00f404780bf00ea036c011805481eb0584077ca0b014d031e2f280f4815f0004001406b8af21674061804e807b02bc01e827d018e183406d867900c2069c0358029007a09f406380db0002114a057c03d04fa047a03ac48501dd0086010802880b319e40024029807a01640ae80748043036c0b280db0042039c002863b0c7e)) (q (ReplayFast.packedGroup 5 0x4005802918c9002e000882f000f2cec000c0e50002005400580170012001c35f400b81ca004c00880190016003464684870c42003a00cc00b193e002400980110049004e440800b800218f40058011002a004c01a400b8b3e0024005808d022e0062009c0090d7e04142ad8012802318f408e80010022005409f811d0065004608e800900222c244d883a5018600ba009c08d0025005600a80ba8033023c0898136802f10640048305007e194200ac0010c7a04740a3401381722c22008c59f00120794011400181ca002400a8001000e1afc02c80088003000464f8001003200a400a400180222ed400a8009004e004400a89090012000c0008ba48023004463b8011002a002401680310a62002462e872b1386005c0158487002500ae00482f5005618f408e86510c7616143ee8862805b0054004802d0063001c13786be805b004401089530e521d042ca80090c7a009400482f5023a00f4328831b06a6029c2588176804b121c15c4011802a1654004863d004a00b40188487002100c64b380090192031c08b808f009d00b600482f50121009e00380270d7d00a60578008802b1084036801510f2124c40940158176005455189530e521d040148d4b007a0cb451740298052165431d8040805718ec4224029817618f4012c11d0015005600a80ba803f002c0048123022e259c02781d9023d002e00482f50ca2002c0af81130aea04341c1401580a6007c31e811d002a0c8a00fc00901fa090a00ac01508b5004e46988d710ae0ae44f7401190e6235457e863f07da223415c8838801300240088154801f235441c88d901060fb2004c009001e18f401b400f8022319431e8009806202dc0088013001e002400f80250ee600a402340258c4a00242cc855514ee182c37684ff087a1b640b78397005a044c09180f10ca2009413c802b037900a6072800f801e0344008800f005218fc6324029802206da00fc59900f6154c3e080c319b61a8452d8028802700e4009803702a2003e05b80310b32003c01880b70b32007c01d804518d22702022cbbf05a2076401486508077166400f8bbf004a07641694013802600e60088a908013166400f8009001f045c007400987be2efc16782d306860764004804f0226048c0af4025804a049c014c123009d004e0088c65008a004c00cc63f036d004e0088c8d18ca0c940088c650c0602dc018803901be166400f8011001a188463280bb0be61d6446888d310e6235403c88570e561ca44e189c50e8225cc04d8261071e2ba400c86550b7e00a438e801300d5006639986950992134426784d30032021420384930d622efc05980dd0702) (ReplayFast.packedGroup 2 0x140048679001219b4000813d000200dc31e801f02a10006004866d00023194000800900060c140038c5b105d000e00580cb0002191c632800d19a20074001400d8002243c00681f71591003607280010042003400d8c65125a0e2c0218458801b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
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
  intro h44 h58 h59 h61 h112 h122 h123 h128
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4008,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1102 70),(R Z1900 u69 69),(R u128 Z2890 128)⟩,⟨⟨(R u1 Z370 1),Z4073,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1381,(R u44 Z2232 44),(R u128 (R Z3313 u112 112) 128)⟩,⟨⟨(R Z630 u69 69),Z4139,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1518,(R (R Z2589 u113 113) u122 122),Z3775⟩,⟨Z902,(R u1 Z1644 1),(R (R Z2751 u113 113) u125 125),Z3942⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4024 u112 112),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1155 71),Z1952,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z463,Z4089,Z463,Z463⟩,Z1405,(R (R Z2323 u105 105) u125 125),Z3378⟩,⟨⟨Z686,Z4155,Z686,Z686⟩,Z1539,Z2650,Z3828⟩,⟨Z948,Z1731,Z2785,Z3960⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4041,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1213,Z2019,(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨Z512,Z4107,Z512,Z512⟩,Z1426,Z2374,Z3547⟩,⟨Z758,Z1571,Z2674,Z3880⟩,⟨Z992,Z1777,Z2807,Z3976⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4057,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R Z1345 u25 25) u59 59),(R (R Z2169 u108 108) u122 122),(R u128 Z3247 128)⟩,⟨⟨(R Z576 u108 108),Z4123,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1492,Z2425,Z3613⟩,⟨Z872,(R Z1610 u64 64),Z2692,Z3921⟩,⟨Z1048,(R Z1846 u108 108),Z2841,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4012,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1120 7),(R u6 Z1918 6),(R u128 Z2899 128)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4077,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1386,(R u44 Z2236 44),Z3319⟩,⟨⟨(R u6 Z650 6),(R Z4143 u112 112),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1523,Z2594,Z3783⟩,⟨Z913,(R (R Z1687 u105 105) u113 113),Z2755,Z3947⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4028,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1181,(R u71 Z1988 71),Z3052⟩,⟨⟨Z472,(R Z4094 u112 112),Z472,Z472⟩,Z1409,(R (R Z2327 u105 105) u125 125),Z3385⟩,⟨⟨(R u71 Z720 71),Z4159,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1545,Z2654,Z3858⟩,⟨Z958,Z1742,Z2790,(R Z3964 u112 112)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4045,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R Z1292 u25 25) u58 58),Z2038,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z526,Z4111,Z526,Z526⟩,Z1462,Z2382,Z3566⟩,⟨(R Z789 u112 112),Z1576,Z2679,Z3902⟩,⟨Z1000,Z1794,Z2813,Z3980⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4061,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u123 Z1355 123),(R u123 Z2213 123),(R u128 Z3291 128)⟩,⟨⟨Z607,Z4127,Z607,Z607⟩,Z1500,(R Z2459 u64 64),Z3617⟩,⟨Z878,Z1616,Z2697,Z3926⟩,⟨(R u6 Z1069 6),(R Z1850 u108 108),Z2846,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4016,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1139 71),(R u70 Z1940 70),Z2908⟩,⟨⟨Z448,Z4081,Z448,Z448⟩,Z1391,(R u44 Z2241 44),Z3333⟩,⟨⟨(R u70 Z668 70),Z4147,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1529,(R (R Z2620 u49 49) u59 59),Z3789⟩,⟨Z928,Z1715,Z2766,Z3952⟩⟩,⟨⟨⟨Z141,Z4032,Z141,Z141⟩,Z1191,(R u71 Z1997 71),(R u128 Z3096 128)⟩,⟨⟨Z493,Z4099,Z493,Z493⟩,Z1415,Z2341,Z3427⟩,⟨⟨(R u71 Z727 71),Z4163,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1561,Z2658,Z3862⟩,⟨Z976,Z1746,Z2794,Z3968⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4049,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1312,(R Z2063 u112 112),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z554,(R Z4115 u112 112),Z554,Z554⟩,(R Z1478 u125 125),Z2390,Z3574⟩,⟨(R u65 Z824 65),Z1582,Z2684,Z3910⟩,⟨Z1032,Z1798,Z2833,Z3984⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4065,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u123 Z1367 123),(R u44 Z2224 44),(R u128 Z3297 128)⟩,⟨⟨Z613,Z4131,Z613,Z613⟩,Z1509,(R (R Z2565 u49 49) u58 58),Z3641⟩,⟨Z886,(R u128 Z1623 128),(R u61 Z2702 61),Z3930⟩,⟨(R u70 Z1086 70),Z1881,Z2857,(R Z4000 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4020,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u71 Z1148 71),(R u70 Z1947 70),(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨Z454,Z4085,Z454,Z454⟩,Z1395,Z2304,Z3372⟩,⟨⟨(R u70 Z676 70),Z4151,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1533,(R Z2643 u113 113),Z3817⟩,⟨Z937,Z1724,Z2781,Z3956⟩⟩,⟨⟨⟨Z190,Z4037,Z190,Z190⟩,Z1200,(R u71 Z2003 71),(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨Z504,Z4103,Z504,Z504⟩,Z1419,Z2362,Z3512⟩,⟨⟨Z735,Z4167,Z735,Z735⟩,Z1565,Z2662,Z3874⟩,⟨Z984,Z1768,Z2801,Z3972⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4053,(R u71 Z301 71),(R u71 Z301 71)⟩,(R (R Z1320 u89 89) u122 122),(R (R (R Z2164 u105 105) u108 108) u122 122),(R u128 (R u123 Z3243 123) 128)⟩,⟨⟨Z564,Z4119,Z564,Z564⟩,Z1482,Z2420,Z3598⟩,⟨Z856,Z1586,Z2688,Z3917⟩,⟨Z1039,Z1829,Z2837,Z3988⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4069 u112 112),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1377,(R u44 Z2228 44),(R u128 Z3305 128)⟩,⟨⟨Z622,Z4135,Z622,Z622⟩,Z1513,Z2580,Z3696⟩,⟨Z895,(R u128 Z1631 128),(R (R Z2747 u113 113) u125 125),Z3935⟩,⟨(R u70 Z1095 70),Z1889,(R Z2881 u64 64),Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4009,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u70 Z1103 70),(R Z1901 u69 69),Z2892⟩,⟨⟨(R u65 Z396 65),Z4074,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1382,(R u44 Z2233 44),(R u128 (R Z3314 u112 112) 128)⟩,⟨⟨(R Z631 u69 69),(R Z4140 u112 112),(R Z631 u69 69),(R Z631 u69 69)⟩,Z1519,(R (R Z2591 u113 113) u122 122),Z3776⟩,⟨Z903,(R u65 Z1670 65),(R (R Z2752 u113 113) u125 125),Z3943⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4025,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1156 71),Z1958,(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z466,Z4091,Z466,Z466⟩,Z1406,(R Z2324 u105 105),Z3380⟩,⟨⟨(R u7 Z703 7),Z4156,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1540,Z2651,Z3829⟩,⟨Z949,Z1733,Z2786,Z3961⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4042,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1214,Z2025,(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨Z513,Z4108,Z513,Z513⟩,Z1428,(R Z2377 u112 112),Z3550⟩,⟨Z771,Z1572,Z2675,Z3881⟩,⟨Z993,Z1778,Z2808,Z3977⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4058,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R Z1346 u25 25) u59 59),Z2170,(R u123 Z3254 123)⟩,⟨⟨(R Z577 u108 108),(R Z4124 u112 112),(R Z577 u108 108),(R Z577 u108 108)⟩,Z1493,(R Z2430 u112 112),Z3614⟩,⟨Z873,(R Z1612 u64 64),Z2693,Z3922⟩,⟨(R Z1051 u69 69),(R Z1847 u108 108),Z2843,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4013,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1127 7),(R u6 Z1924 6),(R u128 Z2902 128)⟩,⟨⟨Z421,Z4078,Z421,Z421⟩,Z1387,(R u44 Z2237 44),Z3320⟩,⟨⟨(R u70 Z661 70),(R Z4144 u112 112),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1525,(R (R Z2615 u49 49) u59 59),Z3784⟩,⟨Z916,Z1693,Z2758,Z3948⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4029,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1184,(R u71 Z1991 71),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z474,Z4095,Z474,Z474⟩,Z1412,(R (R Z2328 u105 105) u125 125),Z3386⟩,⟨⟨(R u71 Z721 71),Z4160,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1546,Z2655,Z3859⟩,⟨Z972,Z1743,Z2791,Z3965⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4046,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R Z1293 u25 25) u58 58),Z2043,(R u128 Z3198 128)⟩,⟨⟨Z527,Z4112,Z527,Z527⟩,Z1468,Z2383,Z3568⟩,⟨(R Z790 u112 112),Z1578,Z2680,Z3904⟩,⟨Z1001,Z1795,Z2814,Z3981⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4062,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u123 Z1357 123),Z2214,(R u128 Z3292 128)⟩,⟨⟨Z609,Z4128,Z609,Z609⟩,Z1505,Z2541,Z3619⟩,⟨Z880,(R u128 Z1617 128),Z2698,Z3927⟩,⟨(R u6 Z1071 6),(R Z1851 u108 108),Z2847,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4017,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1142 71),(R u70 Z1941 70),(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z450,(R Z4082 u112 112),Z450,Z450⟩,Z1392,(R u44 Z2242 44),Z3335⟩,⟨⟨(R u70 Z670 70),Z4148,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1530,(R u123 Z2625 123),Z3792⟩,⟨Z929,Z1720,Z2767,Z3953⟩⟩,⟨⟨⟨Z187,Z4033,Z187,Z187⟩,Z1193,(R u71 Z1999 71),(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨Z496,Z4100,Z496,Z496⟩,Z1416,Z2345,Z3508⟩,⟨⟨(R u71 Z729 71),Z4164,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1562,Z2659,Z3864⟩,⟨Z977,Z1754,Z2796,Z3969⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4050,(R u7 Z286 7),(R u7 Z286 7)⟩,(R (R Z1317 u89 89) u122 122),Z2117,Z3211⟩,⟨⟨Z555,Z4116,Z555,Z555⟩,(R (R Z1479 u89 89) u125 125),Z2392,Z3575⟩,⟨(R u65 Z830 65),Z1583,Z2685,Z3912⟩,⟨Z1034,Z1799,Z2834,Z3985⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4066,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1369 u89 89),(R u44 Z2225 44),(R u128 Z3299 128)⟩,⟨⟨Z616,(R Z4132 u112 112),Z616,Z616⟩,Z1510,(R (R Z2566 u49 49) u58 58),Z3642⟩,⟨Z889,(R u128 Z1626 128),Z2729,Z3932⟩,⟨(R u70 Z1089 70),Z1883,Z2859,Z4001⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4021,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1150 71),(R u70 Z1949 70),(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z457,Z4086,Z457,Z457⟩,Z1402,Z2306,Z3373⟩,⟨⟨(R u70 Z677 70),Z4152,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1534,Z2647,Z3823⟩,⟨Z939,Z1725,Z2782,Z3957⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4038,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1202,(R u71 Z2004 71),(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨Z506,Z4104,Z506,Z506⟩,Z1421,Z2363,Z3515⟩,⟨Z739,Z1566,Z2664,Z3875⟩,⟨Z985,Z1773,Z2802,Z3973⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4054,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1321 u122 122),(R (R (R Z2166 u105 105) u108 108) u122 122),(R u128 (R u123 Z3244 123) 128)⟩,⟨⟨Z567,Z4120,Z567,Z567⟩,Z1485,Z2421,Z3599⟩,⟨Z858,Z1587,Z2689,Z3918⟩,⟨Z1041,Z1837,Z2838,Z3989⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4070,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1378,(R u44 Z2229 44),(R u128 Z3308 128)⟩,⟨⟨Z625,Z4136,Z625,Z625⟩,Z1514,Z2583,Z3721⟩,⟨Z896,(R u128 Z1633 128),(R (R Z2748 u113 113) u125 125),Z3936⟩,⟨(R u70 Z1097 70),Z1890,(R Z2884 u64 64),Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4010,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1105,(R Z1902 u69 69),(R u128 Z2893 128)⟩,⟨⟨(R u65 Z399 65),Z4075,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1384,(R u44 Z2234 44),(R u128 (R Z3315 u112 112) 128)⟩,⟨⟨Z633,(R Z4141 u112 112),Z633,Z633⟩,Z1520,(R (R Z2592 u113 113) u122 122),Z3778⟩,⟨Z905,(R u65 Z1673 65),Z2753,Z3944⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4026,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1158,(R u7 Z1965 7),(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z468,Z4092,Z468,Z468⟩,Z1407,(R (R Z2325 u105 105) u125 125),Z3382⟩,⟨⟨(R u71 Z714 71),Z4157,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1541,Z2652,Z3830⟩,⟨Z950,Z1736,Z2787,Z3962⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4043,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1269,Z2028,(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨Z516,Z4109,Z516,Z516⟩,Z1456,(R Z2379 u112 112),Z3563⟩,⟨Z777,Z1573,Z2676,Z3883⟩,⟨Z998,Z1780,Z2811,Z3978⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4059,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1347 u59 59),(R u44 Z2179 44),(R u123 Z3256 123)⟩,⟨⟨(R Z578 u108 108),Z4125,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1494,(R Z2432 u112 112),Z3615⟩,⟨Z875,(R Z1613 u64 64),Z2694,(R Z3924 u112 112)⟩,⟨(R Z1053 u69 69),Z1848,Z2844,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4014,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u7 Z1129 7),(R u70 Z1935 70),(R u128 Z2903 128)⟩,⟨⟨Z431,Z4079,Z431,Z431⟩,Z1388,(R u44 Z2239 44),Z3321⟩,⟨⟨(R u70 Z664 70),(R Z4145 u112 112),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1526,(R (R Z2616 u49 49) u59 59),Z3786⟩,⟨Z925,Z1701,Z2764,Z3949⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4030,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1186,(R u71 Z1993 71),(R u128 (R u123 Z3083 123) 128)⟩,⟨⟨Z484,Z4096,Z484,Z484⟩,Z1413,Z2329,Z3388⟩,⟨⟨(R u71 Z723 71),Z4161,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1547,Z2656,Z3860⟩,⟨Z973,Z1744,Z2792,Z3966⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4047,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1295 u58 58),Z2049,(R u128 Z3199 128)⟩,⟨⟨(R u44 Z534 44),Z4113,(R u44 Z534 44),(R u44 Z534 44)⟩,(R (R Z1476 u89 89) u125 125),Z2385,Z3570⟩,⟨(R Z791 u112 112),Z1579,Z2681,Z3906⟩,⟨Z1002,Z1796,Z2817,Z3982⟩⟩,⟨⟨⟨Z315,Z4063,Z315,Z315⟩,Z1365,(R u123 Z2215 123),(R u128 Z3294 128)⟩,⟨⟨Z610,Z4129,Z610,Z610⟩,Z1506,(R (R Z2562 u49 49) u58 58),Z3620⟩,⟨Z882,(R u128 Z1620 128),Z2699,Z3928⟩,⟨(R u6 Z1073 6),Z1879,Z2853,Z3998⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4018,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u71 Z1144 71),(R u70 Z1944 70),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z451,Z4083,Z451,Z451⟩,Z1393,(R u44 Z2243 44),Z3339⟩,⟨⟨(R u70 Z673 70),Z4149,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1531,(R u123 Z2629 123),Z3810⟩,⟨Z931,Z1721,Z2777,Z3954⟩⟩,⟨⟨⟨Z188,Z4034,Z188,Z188⟩,Z1194,(R u71 Z2000 71),(R u61 (R u57 Z3110 57) 61)⟩,⟨⟨Z501,Z4101,Z501,Z501⟩,Z1417,Z2360,Z3509⟩,⟨⟨(R u71 Z730 71),Z4165,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1563,Z2660,Z3866⟩,⟨Z981,Z1760,Z2797,Z3970⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4051,(R u7 Z287 7),(R u7 Z287 7)⟩,(R (R Z1318 u89 89) u122 122),(R u44 Z2132 44),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z556,Z4117,Z556,Z556⟩,(R (R Z1480 u89 89) u125 125),Z2394,Z3577⟩,⟨(R (R Z840 u89 89) u113 113),Z1584,Z2686,Z3914⟩,⟨Z1035,Z1826,Z2835,Z3986⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4067,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1375,(R u44 Z2226 44),(R u128 Z3301 128)⟩,⟨⟨Z618,Z4133,Z618,Z618⟩,Z1511,(R Z2567 u58 58),Z3645⟩,⟨Z892,(R u128 Z1628 128),Z2736,Z3933⟩,⟨(R u70 Z1091 70),Z1884,Z2863,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4022,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1152 71),(R u70 Z1950 70),(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨Z459,Z4087,Z459,Z459⟩,Z1403,Z2311,Z3375⟩,⟨⟨(R u70 Z679 70),Z4153,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1535,Z2648,Z3826⟩,⟨Z945,Z1727,Z2783,Z3958⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4039,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1204,Z2005,(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨Z507,(R Z4105 u112 112),Z507,Z507⟩,Z1423,Z2365,Z3545⟩,⟨Z749,Z1569,Z2665,Z3876⟩,⟨Z990,Z1774,Z2805,Z3974⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z4055 u112 112),(R u71 Z303 71),(R u71 Z303 71)⟩,Z1322,(R (R (R Z2167 u105 105) u108 108) u122 122),(R u128 Z3245 128)⟩,⟨⟨Z574,Z4121,Z574,Z574⟩,Z1487,Z2422,Z3602⟩,⟨Z860,Z1589,Z2690,Z3919⟩,⟨Z1043,Z1838,Z2839,Z3990⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4071,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1379,(R u44 Z2230 44),(R u128 (R Z3311 u112 112) 128)⟩,⟨⟨(R Z627 u69 69),Z4137,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1516,Z2586,Z3756⟩,⟨Z897,Z1634,(R Z2749 u113 113),Z3938⟩,⟨(R u70 Z1099 70),Z1892,(R Z2885 u64 64),Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4011,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1116 7),Z1905,(R u128 Z2896 128)⟩,⟨⟨(R u65 Z405 65),Z4076,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1385,(R u44 Z2235 44),(R u128 (R Z3316 u112 112) 128)⟩,⟨⟨(R u6 Z647 6),(R Z4142 u112 112),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1522,(R Z2593 u122 122),Z3780⟩,⟨Z907,(R u65 Z1679 65),Z2754,Z3946⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4027,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1163,(R u7 Z1977 7),(R u123 Z3050 123)⟩,⟨⟨Z469,Z4093,Z469,Z469⟩,Z1408,(R Z2326 u125 125),Z3384⟩,⟨⟨(R u71 Z717 71),Z4158,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1544,Z2653,Z3854⟩,⟨Z951,Z1741,Z2788,(R Z3963 u112 112)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4044,(R u70 Z273 70),(R u70 Z273 70)⟩,(R (R Z1291 u25 25) u58 58),Z2033,Z3158⟩,⟨⟨Z521,Z4110,Z521,Z521⟩,Z1457,(R Z2381 u112 112),Z3564⟩,⟨(R Z787 u112 112),Z1575,Z2677,Z3900⟩,⟨Z999,Z1783,Z2812,Z3979⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4060,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1354,(R (R Z2196 u41 41) u59 59),Z3257⟩,⟨⟨(R Z579 u108 108),Z4126,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1499,(R Z2433 u112 112),Z3616⟩,⟨Z876,Z1614,Z2695,Z3925⟩,⟨(R Z1054 u69 69),(R Z1849 u108 108),Z2845,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4015,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1130 7),(R u70 Z1938 70),(R u128 Z2905 128)⟩,⟨⟨Z440,Z4080,Z440,Z440⟩,Z1390,(R u44 Z2240 44),Z3331⟩,⟨⟨(R u70 Z667 70),(R Z4146 u112 112),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1528,(R (R Z2618 u49 49) u59 59),Z3787⟩,⟨Z926,Z1707,Z2765,Z3950⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4031,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1190,(R u71 Z1994 71),(R u128 (R u123 Z3085 123) 128)⟩,⟨⟨Z490,Z4097,Z490,Z490⟩,Z1414,Z2332,Z3425⟩,⟨⟨(R u71 Z726 71),Z4162,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1558,Z2657,Z3861⟩,⟨Z975,Z1745,Z2793,Z3967⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4048,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1307,(R Z2061 u112 112),(R u128 Z3200 128)⟩,⟨⟨(R u44 Z540 44),Z4114,(R u44 Z540 44),(R u44 Z540 44)⟩,(R (R Z1477 u89 89) u125 125),Z2388,Z3572⟩,⟨(R u65 Z821 65),Z1581,Z2683,Z3908⟩,⟨Z1003,Z1797,Z2823,Z3983⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4064,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u123 Z1366 123),(R (R Z2218 u105 105) u108 108),(R u128 Z3295 128)⟩,⟨⟨Z612,Z4130,Z612,Z612⟩,Z1508,(R (R Z2563 u49 49) u58 58),Z3635⟩,⟨Z884,(R u128 Z1622 128),Z2700,Z3929⟩,⟨(R u6 Z1077 6),Z1880,Z2854,(R Z3999 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4019,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u71 Z1146 71),(R u70 Z1946 70),(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z453,Z4084,Z453,Z453⟩,Z1394,Z2276,Z3341⟩,⟨⟨(R u70 Z674 70),Z4150,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1532,Z2630,Z3816⟩,⟨Z935,Z1722,Z2780,Z3955⟩⟩,⟨⟨⟨Z189,Z4035,Z189,Z189⟩,Z1196,(R u71 Z2002 71),(R u61 (R u57 Z3111 57) 61)⟩,⟨⟨Z503,Z4102,Z503,Z503⟩,Z1418,Z2361,Z3510⟩,⟨⟨(R u71 Z732 71),Z4166,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1564,Z2661,Z3868⟩,⟨Z982,Z1763,Z2800,Z3971⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4052,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R (R Z1319 u89 89) u122 122),Z2161,(R u128 (R u123 Z3242 123) 128)⟩,⟨⟨Z558,Z4118,Z558,Z558⟩,Z1481,Z2419,Z3579⟩,⟨Z845,Z1585,Z2687,Z3916⟩,⟨Z1037,Z1828,Z2836,Z3987⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4068,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1376,(R u44 Z2227 44),(R u128 Z3303 128)⟩,⟨⟨Z619,Z4134,Z619,Z619⟩,Z1512,Z2579,Z3651⟩,⟨Z894,(R u128 Z1629 128),Z2742,Z3934⟩,⟨(R u70 Z1093 70),Z1886,(R Z2880 u64 64),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4023,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1153 71),(R u70 Z1951 70),(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨Z460,Z4088,Z460,Z460⟩,Z1404,Z2317,Z3376⟩,⟨⟨Z682,Z4154,Z682,Z682⟩,Z1538,Z2649,Z3827⟩,⟨Z947,Z1730,Z2784,Z3959⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z4040 u112 112),(R u6 Z257 6),(R u6 Z257 6)⟩,Z1207,Z2011,(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨Z510,Z4106,Z510,Z510⟩,Z1424,Z2372,Z3546⟩,⟨Z755,Z1570,Z2667,Z3877⟩,⟨Z991,Z1775,Z2806,Z3975⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4056,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R Z1344 u25 25) u59 59),(R (R Z2168 u105 105) u122 122),(R u128 Z3246 128)⟩,⟨⟨(R Z575 u108 108),Z4122,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1488,Z2424,Z3610⟩,⟨Z863,(R Z1609 u64 64),Z2691,Z3920⟩,⟨Z1045,Z1841,Z2840,Z3991⟩⟩,⟨⟨⟨Z368,Z4072,Z368,Z368⟩,Z1380,(R u44 Z2231 44),(R u128 Z3312 128)⟩,⟨⟨(R Z628 u69 69),Z4138,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1517,(R (R Z2588 u113 113) u122 122),Z3761⟩,⟨Z898,Z1640,(R Z2750 u125 125),Z3940⟩,⟨(R u70 Z1100 70),Z1895,(R u128 Z2887 128),Z4007⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
