import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2228221 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16040681643) (lf 155653) (lf 155653)) (node (lf 55528894275619) (lf 3350935) (lf 55528894275619) (lf 55528894275619)) (node (lf 855786745484361882) (lf 131953878499386) (lf 855786745484361882) (lf 855786745484361882)) (lf 972894631594852500)) (node (node (lf 9961593105864873607174) (lf 7584194641) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 97318121808009) (lf 3424627) (lf 97318121808009) (lf 97318121808009)) (lf 855787295642878112) (lf 104576584825608357357961242)) (node (node (lf 47832447000599) (lf 68726792364093) (lf 47832447000599) (lf 47832447000599)) (node (lf 132503030849705) (lf 1187847) (lf 132503030849705) (lf 132503030849705)) (lf 127008023060679) (lf 1144036915261587614)) (node (node (lf 1946378261) (lf 3358995) (lf 1946378261) (lf 1946378261)) (node (lf 101717107859607) (lf 16912621692) (lf 101717107859607) (lf 101717107859607)) (lf 6375989319) (lf 128108608413863))) (node (node (node (lf 1089541) (lf 13429788193594314162220) (lf 1089541) (lf 1089541)) (node (lf 6641602578041397330052) (lf 3260747) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 103916399665309) (lf 14227865684) (lf 103916399665309) (lf 103916399665309)) (lf 122610110881943)) (node (node (lf 1187977) (lf 974947) (lf 1187977) (lf 1187977)) (node (lf 102816082649251) (lf 3441021) (lf 102816082649251) (lf 102816082649251)) (lf 13624729795) (lf 999919527894007962)) (node (node (lf 7896026205551489900678) (lf 17114710238) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12282405043) (lf 14228185172) (lf 12282405043) (lf 12282405043)) (lf 119311039013063) (lf 15504023779)) (node (node (lf 1302559) (lf 3195163) (lf 1302559) (lf 1302559)) (node (lf 66524279119913) (lf 138548666662936) (lf 66524279119913) (lf 66524279119913)) (lf 62128917192783) (lf 62129454243913))) (node (node (node (lf 1368199) (lf 139104127590573) (lf 1368199) (lf 1368199)) (node (lf 88859811084653856798556166) (lf 3539287) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 69823216705583) (lf 125358956118106) (lf 69823216705583) (lf 69823216705583)) (lf 66526963769431)) (node (node (lf 12013723795) (lf 8121147479) (lf 12013723795) (lf 12013723795)) (node (lf 11611234469) (lf 10201636888) (lf 11611234469) (lf 11611234469)) (lf 97926681115943859833552900) (lf 121510733455517)) (node (node (lf 119307817394327) (lf 3187075) (lf 119307817394327) (lf 119307817394327)) (node (lf 11363464596172608782356) (lf 16912539772) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 13893214411) (lf 13134550210374361710628)) (node (node (lf 12819095703) (lf 3457321) (lf 12819095703) (lf 12819095703)) (node (lf 101716973658265) (lf 100067638165556) (lf 101716973658265) (lf 101716973658265)) (lf 5839151171) (lf 136904835916005))) (node (node (node (lf 9887797121271134814212) (lf 140203907735759) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8486322024707295297670) (lf 3539301) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 105015911309471) (lf 139653278580836) (lf 105015911309471) (lf 105015911309471)) (lf 136903762043093)) (node (node (lf 99516339626131) (lf 136904835801273) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243495) (lf 14630821978) (lf 4228243495) (lf 4228243495)) (lf 1630279) (lf 52232909938767)) (node (node (lf 10404224882845128286226) (lf 3178761) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1499191) (lf 14228267092) (lf 1499191) (lf 1499191)) (lf 13758980293) (lf 1892455)) (node (node (lf 6644080675) (lf 3522869) (lf 6644080675) (lf 6644080675)) (node (lf 94905178115550791936065562) (lf 117659958689846) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 48933972254741) (lf 136905372803241)))) (node (node (node (node (lf 548883) (lf 130857723052202) (lf 548883) (lf 548883)) (node (lf 55528894341157) (lf 3162439) (lf 55528894341157) (lf 55528894341157)) (node (lf 68723570860085) (lf 116561655005256) (lf 68723570860085) (lf 68723570860085)) (lf 48934106488855)) (node (node (lf 1302663) (lf 132507192107185) (lf 1302663) (lf 1302663)) (node (lf 8560118009301034123428) (lf 3252619) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 104465954111648) (lf 122610379350219)) (node (node (lf 84023517546408279781031942) (lf 16980476092) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16174686381) (lf 10201653272) (lf 16174686381) (lf 16174686381)) (lf 7896134315035445444742) (lf 6510321745)) (node (node (lf 85837127663781805736280084) (lf 3277077) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 855785096552530070) (lf 98966247473176) (lf 855785096552530070) (lf 855785096552530070)) (lf 14027448519) (lf 1071984270166999238))) (node (node (node (lf 565253) (lf 16175177901) (lf 565253) (lf 565253)) (node (lf 8412526040113757855876) (lf 3342673) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12685058221) (lf 136353669906516) (lf 12685058221) (lf 12685058221)) (lf 122609976533143)) (node (node (lf 1204243) (lf 1007699) (lf 1204243) (lf 1204243)) (node (lf 837765199746654370) (lf 3408255) (lf 837765199746654370) (lf 837765199746654370)) (lf 15235375299) (lf 53332555816989)) (node (node (lf 31338296188951) (lf 140203706269886) (lf 31338296188951) (lf 31338296188951)) (node (lf 12550856883) (lf 14630838362) (lf 12550856883) (lf 12550856883)) (lf 128107132035269) (lf 1892579)) (node (node (lf 6375612447) (lf 3440927) (lf 6375612447) (lf 6375612447)) (node (lf 101717107974313) (lf 102265856147496) (lf 101717107974313) (lf 101717107974313)) (lf 114912858317001) (lf 57731273269289))) (node (node (node (lf 79791760605864921497911300) (lf 62129856897103) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 100616656707747) (lf 3490139) (lf 100616656707747) (lf 100616656707747)) (node (lf 11732696719070832476190) (lf 138553095848026) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 66526426882073)) (node (node (lf 1220629) (lf 8523800631) (lf 1220629) (lf 1220629)) (node (lf 12685025453) (lf 12080685108) (lf 12685025453) (lf 12685025453)) (lf 117111747289283) (lf 139103053717661)) (node (node (lf 119309428007061) (lf 3252619) (lf 119309428007061) (lf 119309428007061)) (node (lf 101716973740197) (lf 10201735192) (lf 101716973740197) (lf 101716973740197)) (lf 13893198019) (lf 128108474425541)) (node (node (lf 1318945) (lf 3195179) (lf 1318945) (lf 1318945)) (node (lf 16711622825) (lf 117659824472116) (lf 16711622825) (lf 16711622825)) (lf 14430150867) (lf 132506789404873))) (node (node (node (lf 1286277) (lf 16040911023) (lf 1286277) (lf 1286277)) (node (lf 89462576903014139050622984) (lf 3457383) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 140200551833775) (lf 139653412798566) (lf 140200551833775) (lf 140200551833775)) (lf 136903762043033)) (node (node (lf 117108525703317) (lf 136904768684216) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702695) (lf 15301910628) (lf 11879702695) (lf 11879702695)) (lf 56630151028807) (lf 69825364418591)) (node (node (lf 120407194837147) (lf 3178765) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638307680279) (lf 14630920282) (lf 34638307680279) (lf 34638307680279)) (lf 14832771277) (lf 57731273252903)) (node (node (lf 11476967587) (lf 3473719) (lf 11476967587) (lf 11476967587)) (node (lf 105016045559963) (lf 126456051843126) (lf 105016045559963) (lf 105016045559963)) (lf 12544182333624451366932) (lf 8855486620552901755048)))) (node (node (node (node (lf 1597573) (lf 68727060930661) (lf 1597573) (lf 1597573)) (node (lf 125905424130211) (lf 3375433) (lf 125905424130211) (lf 125905424130211)) (node (lf 68723570810909) (lf 125357748158536) (lf 68723570810909) (lf 68723570810909)) (lf 103366625961301253300994070)) (node (node (lf 1695903) (lf 132507057660081) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034107016) (lf 3473785) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5033730115) (lf 122610245066955)) (node (node (lf 100615985504407) (lf 139104060407996) (lf 100615985504407) (lf 100615985504407)) (node (lf 3691421747) (lf 12080701492) (lf 3691421747) (lf 3691421747)) (lf 8486466157489704943750) (lf 106389051217826615441096736)) (node (node (lf 14832345243) (lf 3277079) (lf 14832345243) (lf 14832345243)) (node (lf 1515577) (lf 116558433779736) (lf 1515577) (lf 1515577)) (lf 14966972619) (lf 1071984270166769830))) (node (node (node (lf 1613957) (lf 16980484301) (lf 1613957) (lf 1613957)) (node (lf 56627600613411) (lf 3473749) (lf 56627600613411) (lf 56627600613411)) (node (lf 16980091037) (lf 14362083414) (lf 16980091037) (lf 16980091037)) (lf 999917878962077846)) (node (node (lf 1812127763) (lf 679987) (lf 1812127763) (lf 1812127763)) (node (lf 7315234859) (lf 1105925) (lf 7315234859) (lf 7315234859)) (lf 55530236715075) (lf 68725718605901)) (node (node (lf 31338296188937) (lf 8523817073) (lf 31338296188937) (lf 31338296188937)) (node (lf 12550824083) (lf 15301927012) (lf 12550824083) (lf 12550824083)) (lf 8560226109437932765320) (lf 1859747)) (node (node (lf 86441664369572614550798358) (lf 3178789) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12416639129) (lf 119858042454056) (lf 12416639129) (lf 12416639129)) (lf 941365585509941392) (lf 66527500738633))) (node (node (node (lf 7379454313395251101828) (lf 13503584177088541343790) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005875314855) (lf 3490145) (lf 127005875314855) (lf 127005875314855)) (node (lf 12819325087) (lf 16107044960) (lf 12819325087) (lf 12819325087)) (lf 66526426865737)) (node (node (lf 29139004497941) (lf 2039929) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906349229) (lf 12483338298) (lf 15906349229) (lf 15906349229)) (lf 125907840344261) (lf 1135028616763637916)) (node (node (lf 7969822190145161576596) (lf 3326211) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 99517816152213) (lf 12080783412) (lf 99517816152213) (lf 99517816152213)) (lf 1679437) (lf 130307766132901)) (node (node (lf 10625756950164884652048) (lf 3211569) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 33539064487963) (lf 126455917625396) (lf 33539064487963) (lf 33539064487963)) (lf 14698602707) (lf 128108608430249))) (node (node (node (lf 1679517) (lf 140203773452463) (lf 1679517) (lf 1679517)) (node (lf 89464347826477860678582280) (lf 3342701) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 12819341489) (lf 138555109113976) (lf 12819341489) (lf 12819341489)) (lf 136903761928345)) (node (node (lf 7822122132367603810436) (lf 8389615707) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819226795) (lf 16107217008) (lf 12819226795) (lf 12819226795)) (lf 98530627489893313900199942) (lf 140202699612367)) (node (node (lf 120409073901723) (lf 3293453) (lf 120409073901723) (lf 120409073901723)) (node (lf 93696104730989123407855654) (lf 15302008932) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 15906611405) (lf 108203214755541699262988326)) (node (node (lf 12013854883) (lf 3391803) (lf 12013854883) (lf 12013854883)) (node (lf 105015911276715) (lf 139650191573046) (lf 105015911276715) (lf 105015911276715)) (lf 119311307530437) (lf 16040960227)))) (node (node (node (node (lf 1335443) (lf 68727060930605) (lf 1335443) (lf 1335443)) (node (lf 99517413531813) (lf 3539273) (lf 99517413531813) (lf 99517413531813)) (node (lf 12685107373) (lf 138551887888456) (lf 12685107373) (lf 12685107373)) (lf 103367511432038389123694614)) (node (node (lf 139273) (lf 1085498367919390896) (lf 139273) (lf 139273)) (node (lf 11745468587) (lf 3219847) (lf 11745468587) (lf 11745468587)) (lf 13356277955) (lf 8191345281055680184474)) (node (node (lf 118209782210711) (lf 8523735103) (lf 118209782210711) (lf 118209782210711)) (node (lf 3959873587) (lf 12483354682) (lf 3959873587) (lf 3959873587)) (lf 99135754527523827993837576) (lf 6778806307)) (node (node (lf 12684861589) (lf 3473689) (lf 12684861589) (lf 12684861589)) (node (lf 31339772715033) (lf 125354526933016) (lf 31339772715033) (lf 31339772715033)) (lf 16040845519) (lf 66527500755045))) (node (node (node (lf 319495) (lf 132507057823917) (lf 319495) (lf 319495)) (node (lf 56628003266595) (lf 3408215) (lf 56628003266595) (lf 56628003266595)) (node (lf 1564735) (lf 136353804124246) (lf 1564735) (lf 1564735)) (lf 48934106603593)) (node (node (lf 10403094675) (lf 1728691) (lf 10403094675) (lf 10403094675)) (node (lf 4094009381) (lf 1187845) (lf 4094009381) (lf 4094009381)) (lf 55531042054213) (lf 53332555767837)) (node (node (lf 84628054252200188107194376) (lf 8389599329) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 33538661834789) (lf 16107233392) (lf 33538661834789) (lf 33538661834789)) (lf 1663051) (lf 57731139018789)) (node (node (lf 14966595743) (lf 3260711) (lf 14966595743) (lf 14966595743)) (node (lf 136901614297241) (lf 131952670539816) (lf 136901614297241) (lf 136901614297241)) (lf 6107603027) (lf 66528037642281))) (node (node (node (lf 237573) (lf 16175194287) (lf 237573) (lf 237573)) (node (lf 127005875364007) (lf 3391845) (lf 127005875364007) (lf 127005875364007)) (node (lf 17114325175) (lf 126459138850916) (lf 17114325175) (lf 17114325175)) (lf 53332287234073)) (node (node (lf 83417800140907063963435012) (lf 8121032793) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228259887) (lf 14228168788) (lf 4228259887) (lf 4228259887)) (lf 8412634141899923931268) (lf 69825498701915)) (node (node (lf 1269787) (lf 3482023) (lf 1269787) (lf 1269787)) (node (lf 846777897163571348) (lf 12483436602) (lf 846777897163571348) (lf 846777897163571348)) (lf 7315529805) (lf 1062977070778040484)) (node (node (lf 725166411895472272) (lf 3391797) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 32439015923739) (lf 139650057355316) (lf 32439015923739) (lf 32439015923739)) (lf 14698569875) (lf 136904835899593))) (node (node (node (lf 385041) (lf 62129856946225) (lf 385041) (lf 385041)) (node (lf 128104447402149) (lf 3441009) (lf 128104447402149) (lf 128104447402149)) (lf 12819243169) (lf 1117012018962432152)) (node (node (lf 30238247673875) (lf 8255135803) (lf 30238247673875) (lf 30238247673875)) (node (lf 16040583343) (lf 16912523388) (lf 16040583343) (lf 16040583343)) (lf 118210990497987) (lf 1144036915530088654)) (node (node (lf 981886983952629915) (lf 3244303) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 101717107957927) (lf 16107315312) (lf 101717107957927) (lf 101717107957927)) (lf 5436465223) (lf 128108608643271)) (node (node (lf 8338730055520019054755) (lf 3277117) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 855787295844221098) (lf 119859250413626) (lf 855787295844221098) (lf 855787295844221098)) (lf 119311307415701) (lf 15906660523))))) (node (node (node (node (node (lf 286725) (lf 15235375275) (lf 286725) (lf 286725)) (node (lf 29140078370853) (lf 3547567) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548349) (lf 136351925076026) (lf 1548349) (lf 1548349)) (lf 990909030104334484)) (node (node (lf 1302673) (lf 62129722499121) (lf 1302673) (lf 1302673)) (node (lf 128104984289445) (lf 3473779) (lf 128104984289445) (lf 128104984289445)) (lf 104466222612656) (lf 104576584816600607743361050)) (node (node (lf 47832446984211) (lf 14020088513050138345532) (lf 47832446984211) (lf 47832446984211)) (node (lf 16174686383) (lf 1105937) (lf 16174686383) (lf 16174686383)) (lf 127007486173379) (lf 6510338141)) (node (node (lf 4093878293) (lf 3391763) (lf 4093878293) (lf 4093878293)) (node (lf 105015642841255) (lf 17046683665) (lf 105015642841255) (lf 105015642841255)) (lf 7449731143) (lf 131407143526599))) (node (node (node (lf 73733) (lf 16175177957) (lf 73733) (lf 73733)) (node (lf 8412490009117514285188) (lf 3342667) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 139100906021045) (lf 125358553464916) (lf 139100906021045) (lf 139100906021045)) (lf 119311441649815)) (node (node (lf 1319057) (lf 974931) (lf 1319057) (lf 1319057)) (node (lf 11745452195) (lf 3539325) (lf 11745452195) (lf 11745452195)) (lf 14161600707) (lf 1810525)) (node (node (lf 7896026205551422750854) (lf 17114710206) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12550840499) (lf 14362001415) (lf 12550840499) (lf 12550840499)) (lf 128107132035271) (lf 1876195)) (node (node (lf 2214846491) (lf 3244315) (lf 2214846491) (lf 2214846491)) (node (lf 66524279119897) (lf 139648178307096) (lf 66524279119897) (lf 66524279119897)) (lf 53331750395977) (lf 62129454243881))) (node (node (node (lf 1630343) (lf 9298240007367613317292) (lf 1630343) (lf 1630343)) (node (lf 88859811120682653817520134) (lf 3359067) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 69823216705567) (lf 126458467762266) (lf 69823216705567) (lf 69823216705567)) (lf 53332287348761)) (node (node (lf 14161207443) (lf 8121147447) (lf 14161207443) (lf 14161207443)) (node (lf 12684992683) (lf 11274616837) (lf 12684992683) (lf 12684992683)) (lf 112713432342723) (lf 139103053766861)) (node (node (lf 101715094462601) (lf 3195139) (lf 101715094462601) (lf 101715094462601)) (node (lf 11363446580124630417428) (lf 17046683655) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 13758980291) (lf 13134568224772871192612)) (node (node (lf 14966579351) (lf 3506473) (lf 14966579351) (lf 14966579351)) (node (lf 136901614280873) (lf 102266661453876) (lf 136901614280873) (lf 136901614280873)) (lf 5839151123) (lf 128108608659657))) (node (node (node (lf 1286289) (lf 140203907735727) (lf 1286289) (lf 1286289)) (node (lf 1384489) (lf 3359079) (lf 1384489) (lf 1384489)) (node (lf 140200551866551) (lf 131956831289446) (lf 140200551866551) (lf 140200551866551)) (lf 119311441764505)) (node (node (lf 117108525670547) (lf 16712007896) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449468967) (lf 786437) (lf 7449468967) (lf 7449468967)) (lf 47833655337027) (lf 69825364451415)) (node (node (lf 10404368998033204142098) (lf 3211529) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 34638441930775) (lf 14362001425) (lf 34638441930775) (lf 34638441930775)) (lf 14832738507) (lf 57731273482279)) (node (node (lf 2886000675) (lf 3359031) (lf 2886000675) (lf 2886000675)) (node (lf 94905178124557991190806554) (lf 119858981978166) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 51132995510293) (lf 132506789159081)))) (node (node (node (node (lf 9518817198302440767492) (lf 129757540335786) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88255274378863047984037892) (lf 3227975) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 68723570860077) (lf 117661166649416) (lf 68723570860077) (lf 68723570860077)) (lf 52232641470487)) (node (node (lf 1433735) (lf 132507192074417) (lf 1433735) (lf 1433735)) (node (lf 8560081976655523119240) (lf 3375481) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 103366442483872) (lf 122610379350171)) (node (node (lf 87421443301523) (lf 16980345020) (lf 87421443301523) (lf 87421443301523)) (node (lf 16174686377) (lf 11274616839) (lf 16174686377) (lf 16174686377)) (lf 8486430125394151096454) (lf 53332555735073)) (node (node (lf 10805813403) (lf 3162391) (lf 10805813403) (lf 10805813403)) (node (lf 828762948696850582) (lf 100065759117336) (lf 828762948696850582) (lf 828762948696850582)) (lf 14966989007) (lf 1071984270166999206))) (node (node (node (lf 1122437) (lf 16980484325) (lf 1122437) (lf 1122437)) (node (lf 1368103) (lf 3375445) (lf 1368103) (lf 1368103)) (node (lf 12685058205) (lf 138552693194836) (lf 12685058205) (lf 12685058205)) (lf 999917878962176198)) (node (node (lf 1543675923) (lf 1007667) (lf 1543675923) (lf 1543675923)) (node (lf 1417261) (lf 3441023) (lf 1417261) (lf 1417261)) (lf 8338874188302428700867) (lf 51133398294605)) (node (node (lf 48930482233367) (lf 8523849849) (lf 48930482233367) (lf 48930482233367)) (node (lf 12282388643) (lf 786439) (lf 12282388643) (lf 12282388643)) (lf 128107668906181) (lf 15504007363)) (node (node (lf 2080595991) (lf 3178785) (lf 2080595991) (lf 2080595991)) (node (lf 101717107974297) (lf 109962437656616) (lf 101717107974297) (lf 101717107974297)) (lf 132505178595533) (lf 66528037642341))) (node (node (node (lf 110512261243017) (lf 62129856897071) (lf 110512261243017) (lf 110512261243017)) (node (lf 127004935774371) (lf 3318163) (lf 127004935774371) (lf 127004935774371)) (node (lf 11732696719070564040734) (lf 139652607492186) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 53332287332425)) (node (node (lf 29138736029715) (lf 7986798679) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906250925) (lf 12214255621) (lf 15906250925) (lf 15906250925)) (lf 125907840311491) (lf 1135028616763703500)) (node (node (lf 119307817394313) (lf 3260675) (lf 119307817394313) (lf 119307817394313)) (node (lf 101716973740181) (lf 11274616849) (lf 101716973740181) (lf 101716973740181)) (lf 14698537163) (lf 128108474425509)) (node (node (lf 53328528793625) (lf 3260715) (lf 53328528793625) (lf 53328528793625)) (node (lf 16711622809) (lf 119858847760436) (lf 16711622809) (lf 16711622809)) (lf 14698586323) (lf 132506789404841))) (node (node (node (lf 1417349) (lf 17114718415) (lf 1417349) (lf 1417349)) (node (lf 89464347826477860678582308) (lf 3506535) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 140200551833759) (lf 136355548954736) (lf 140200551833759) (lf 140200551833759)) (lf 136903762026697)) (node (node (lf 117110136316053) (lf 136904768684216) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819243183) (lf 15435874309) (lf 12819243183) (lf 12819243183)) (lf 56630687899719) (lf 122610245099727)) (node (node (lf 102814874558611) (lf 3195149) (lf 102814874558611) (lf 102814874558611)) (node (lf 30239992635415) (lf 786449) (lf 30239992635415) (lf 30239992635415)) (lf 15906513101) (lf 108203214782563847118798918)) (node (node (lf 12013838499) (lf 3506487) (lf 12013838499) (lf 12013838499)) (node (lf 103916399648939) (lf 131953610063926) (lf 103916399648939) (lf 103916399648939)) (lf 12544200348022960848916) (lf 9150634525732254580904)))) (node (node (node (node (lf 1204359) (lf 62129722662989) (lf 1204359) (lf 1204359)) (node (lf 99517413499043) (lf 3408201) (lf 99517413499043) (lf 99517413499043)) (node (lf 11658900734477227884572) (lf 126457259802696) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 103367511432038939215151126)) (node (node (lf 1695919) (lf 1085498367919587536) (lf 1695919) (lf 1695919)) (node (lf 1400875) (lf 3506553) (lf 1400875) (lf 1400875)) (lf 5570601027) (lf 122610245001371)) (node (node (lf 118208171548823) (lf 2089087) (lf 118208171548823) (lf 118208171548823)) (node (lf 3959857203) (lf 12214255623) (lf 3959857203) (lf 3959857203)) (lf 1646665) (lf 1859683)) (node (node (lf 10805813397) (lf 3375385) (lf 10805813397) (lf 10805813397)) (node (lf 31339772813353) (lf 117657945423896) (lf 31339772813353) (lf 31339772813353)) (lf 16040714443) (lf 1071983720075411622))) (node (node (node (lf 1105927) (lf 16980484269) (lf 1105927) (lf 1105927)) (node (lf 30239724216359) (lf 3490133) (lf 30239724216359) (lf 30239724216359)) (node (lf 139100905971885) (lf 125358687682646) (lf 139100905971885) (lf 139100905971885)) (lf 999917328870719638)) (node (node (lf 3422773267) (lf 13651140118577370775602) (lf 3422773267) (lf 3422773267)) (node (lf 3288703013) (lf 1089543) (lf 3288703013) (lf 3288703013)) (lf 55531042021443) (lf 68725718605853)) (node (node (lf 84628054252200188107210772) (lf 8523817057) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 6863008549520194945170) (lf 15435874311) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 8560262138234951729288) (lf 1876069)) (node (node (lf 10805829787) (lf 3162407) (lf 10805829787) (lf 10805829787)) (node (lf 16711622839) (lf 11275075624) (lf 16711622839) (lf 16711622839)) (lf 1080978823360118928) (lf 66527500738601))) (node (node (node (lf 237585) (lf 16175194343) (lf 237585) (lf 237585)) (node (lf 100617059360931) (lf 3514795) (lf 100617059360931) (lf 100617059360931)) (node (lf 17114325179) (lf 16643981408) (lf 17114325179) (lf 17114325179)) (lf 48933972287513)) (node (node (lf 46731190542357) (lf 8121147497) (lf 46731190542357) (lf 46731190542357)) (node (lf 8707709976289488486564) (lf 13422362629) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125908377215173) (lf 1135028616360984732)) (node (node (lf 7969822186296669536392) (lf 3350935) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101716973625493) (lf 12214255633) (lf 101716973625493) (lf 101716973625493)) (lf 5167996997) (lf 128108474179749)) (node (node (lf 10805829789) (lf 3260721) (lf 10805829789) (lf 10805829789)) (node (lf 33539064422427) (lf 131953475846196) (lf 33539064422427) (lf 33539064422427)) (lf 14430134467) (lf 136905372803301))) (node (node (node (lf 1679533) (lf 9372026984762097385646) (lf 1679533) (lf 1679533)) (node (lf 89464347826477860678565896) (lf 3244399) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 12819341473) (lf 139654620758136) (lf 12819341473) (lf 12819341473)) (lf 1117012018962530504)) (node (node (lf 7822230220957683957892) (lf 8389615675) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040452267) (lf 16643981317) (lf 16040452267) (lf 16040452267)) (lf 98531217785703672605851654) (lf 140202699612319)) (node (node (lf 120409073868947) (lf 3326221) (lf 120409073868947) (lf 120409073868947)) (node (lf 93696104730989123407855638) (lf 15435874321) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 8707854109071898132676) (lf 108203214782563847118569510)) (node (node (lf 15235080355) (lf 3440955) (lf 15235080355) (lf 15235080355)) (node (lf 105015911276699) (lf 109963645616186) (lf 105015911276699) (lf 105015911276699)) (lf 121510330785941) (lf 16040960203)))) (node (node (node (node (lf 1597587) (lf 68726792429645) (lf 1597587) (lf 1597587)) (node (lf 125905692598437) (lf 3162443) (lf 125905692598437) (lf 125905692598437)) (node (lf 12685107357) (lf 139651399532616) (lf 12685107357) (lf 12685107357)) (lf 119311441748167)) (node (node (lf 270353) (lf 1085498367650955440) (lf 270353) (lf 270353)) (node (lf 102815948431523) (lf 3375485) (lf 102815948431523) (lf 102815948431523)) (lf 13624713411) (lf 999920078253867162)) (node (node (lf 6715326495144419672198) (lf 8523604031) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3691405347) (lf 13422362631) (lf 3691405347) (lf 3691405347)) (lf 99135754527527676485877768) (lf 6913024067)) (node (node (lf 14832345237) (lf 3490073) (lf 14832345237) (lf 14832345237)) (node (lf 66524279136297) (lf 126454038577176) (lf 66524279136297) (lf 66524279136297)) (lf 8781650092566125297862) (lf 57731273498697))) (node (node (node (lf 581639) (lf 139104396091597) (lf 581639) (lf 581639)) (node (lf 56628540137507) (lf 3424599) (lf 56628540137507) (lf 56628540137507)) (node (lf 34638576148527) (lf 138552827412566) (lf 34638576148527) (lf 34638576148527)) (lf 66526426882133)) (node (node (lf 12013707411) (lf 15168323762) (lf 12013707411) (lf 12013707411)) (node (lf 7315234853) (lf 1089553) (lf 7315234853) (lf 7315234853)) (lf 55531042086981) (lf 68725718556701)) (node (node (lf 88520954929301) (lf 8389533793) (lf 88520954929301) (lf 88520954929301)) (node (lf 31339638464533) (lf 16643981319) (lf 31339638464533) (lf 31339638464533)) (lf 1486230763086635074) (lf 59930162274341)) (node (node (lf 10671579287) (lf 3375401) (lf 10671579287) (lf 10671579287)) (node (lf 12416622761) (lf 136350717116456) (lf 12416622761) (lf 12416622761)) (lf 5704933443) (lf 62129453998121))) (node (node (node (lf 368645) (lf 140203907735783) (lf 368645) (lf 368645)) (node (lf 6715398561535624495238) (lf 3424613) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 17114325167) (lf 131956697071716) (lf 17114325167) (lf 17114325167)) (lf 66526963769369)) (node (node (lf 83418980732527781374738436) (lf 8121032761) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449485359) (lf 14362001413) (lf 7449485359) (lf 7449485359)) (lf 8412670170696942895236) (lf 53332690001999)) (node (node (lf 50031738724379) (lf 3514795) (lf 50031738724379) (lf 50031738724379)) (node (lf 828761849185206420) (lf 13422362641) (lf 828761849185206420) (lf 828761849185206420)) (lf 7315497029) (lf 1044961022799544484)) (node (node (lf 1335331) (lf 3424565) (lf 1335331) (lf 1335331)) (node (lf 67623924883483) (lf 102266795671606) (lf 67623924883483) (lf 67623924883483)) (lf 8043744303020015894674) (lf 136904835899561))) (node (node (node (lf 647185) (lf 62129856913457) (lf 647185) (lf 647185)) (node (lf 128104984289447) (lf 3482023) (lf 128104984289447) (lf 128104984289447)) (lf 12685090993) (lf 1117012018828214424)) (node (node (lf 47830433718291) (lf 2072701) (lf 47830433718291) (lf 47830433718291)) (node (lf 1450033) (lf 17046683653) (lf 1450033) (lf 1450033)) (lf 127007083520195) (lf 1004422578034032798)) (node (node (lf 981886983952621714) (lf 3260687) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 101717107957911) (lf 16643981329) (lf 101717107957911) (lf 101717107957911)) (lf 5302214727) (lf 128108608643239)) (node (node (lf 1351717) (lf 3244351) (lf 1351717) (lf 1351717)) (node (lf 855787295844221082) (lf 12483035194) (lf 855787295844221082) (lf 855787295844221082)) (lf 121510330671253) (lf 15906463915))))) (node (node (node (node (node (lf 548869) (lf 130857723248842) (lf 548869) (lf 548869)) (node (lf 55528357437477) (lf 3178821) (lf 55528357437477) (lf 55528357437477)) (node (lf 33539064504365) (lf 138550948364346) (lf 33539064504365) (lf 33539064504365)) (lf 990910679573102740)) (node (node (lf 1433745) (lf 111225344864161882050265136) (lf 1433745) (lf 1433745)) (node (lf 128104984289417) (lf 3506547) (lf 128104984289417) (lf 128104984289417)) (lf 104466222612640) (lf 104576584825607806998102042)) (node (node (lf 47832447049751) (lf 139104127525053) (lf 47832447049751) (lf 47832447049751)) (node (lf 11879686313) (lf 1187975) (lf 11879686313) (lf 11879686313)) (lf 127008023044291) (lf 6510338129)) (node (node (lf 6241361941) (lf 3178773) (lf 6241361941) (lf 6241361941)) (node (lf 105015642742935) (lf 17046839422) (lf 105015642742935) (lf 105015642742935)) (lf 100949364644900102929465414) (lf 127008828350631))) (node (node (node (lf 172037) (lf 16980517101) (lf 172037) (lf 172037)) (node (lf 8412526037914533249156) (lf 3359055) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 139100906021037) (lf 126458065109076) (lf 139100906021037) (lf 139100906021037)) (lf 122609976631495)) (node (node (lf 1450129) (lf 974899) (lf 1450129) (lf 1450129)) (node (lf 12550791339) (lf 3359103) (lf 12550791339) (lf 12550791339)) (lf 15235342531) (lf 53332555817045)) (node (node (lf 1253401) (lf 17114579134) (lf 1253401) (lf 1253401)) (node (lf 12148170915) (lf 14362402902) (lf 12148170915) (lf 12148170915)) (lf 128107668906183) (lf 15369789635)) (node (node (lf 2214846487) (lf 3277083) (lf 2214846487) (lf 2214846487)) (node (lf 66524279021593) (lf 98967321215016) (lf 66524279021593) (lf 66524279021593)) (lf 62128917192777) (lf 66527500755017))) (node (node (node (lf 40134926082057) (lf 1957999) (lf 40134926082057) (lf 40134926082057)) (node (lf 88859811120685952352403462) (lf 3391835) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 69823216672815) (lf 131956025983066) (lf 69823216672815) (lf 69823216672815)) (lf 66526426882121)) (node (node (lf 12013756563) (lf 8523800679) (lf 12013756563) (lf 12013756563)) (node (lf 15906218155) (lf 11275378728) (lf 15906218155) (lf 15906218155)) (lf 117111478853827) (lf 139103053766813)) (node (node (lf 119307817394325) (lf 3219847) (lf 119307817394325) (lf 119307817394325)) (node (lf 11363464594523139899412) (lf 17046757502) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14698520779) (lf 13134568226422339960868)) (node (node (lf 14966841503) (lf 3522857) (lf 14966841503) (lf 14966841503)) (node (lf 136901614280857) (lf 109963242962996) (lf 136901614280857) (lf 136901614280857)) (lf 6107586627) (lf 128108608659625))) (node (node (node (lf 1417361) (lf 17114718439) (lf 1417361) (lf 1417361)) (node (lf 22542605918217) (lf 3408231) (lf 22542605918217) (lf 22542605918217)) (node (lf 140200551866543) (lf 136354877866086) (lf 140200551866543) (lf 140200551866543)) (lf 136903762043081)) (node (node (lf 117110136283283) (lf 16712007864) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449600047) (lf 1089632) (lf 7449600047) (lf 7449600047)) (lf 56629748359235) (lf 52232909938719)) (node (node (lf 87421711769747) (lf 3227913) (lf 87421711769747) (lf 87421711769747)) (node (lf 31339772698647) (lf 14362484822) (lf 31339772698647) (lf 31339772698647)) (lf 15906480331) (lf 61029942616103)) (node (node (lf 3422871587) (lf 3408183) (lf 3422871587) (lf 3422871587)) (node (lf 105016045559987) (lf 12214599734) (lf 105016045559987) (lf 105016045559987)) (lf 12544200349672429731908) (lf 136904835670185)))) (node (node (node (node (lf 1204357) (lf 130857051963562) (lf 1204357) (lf 1204357)) (node (lf 95119098552483) (lf 3260743) (lf 95119098552483) (lf 95119098552483)) (node (lf 68723570860061) (lf 119860189937736) (lf 68723570860061) (lf 68723570860061)) (lf 47834326425623)) (node (node (lf 1695879) (lf 132507057856721) (lf 1695879) (lf 1695879)) (node (lf 8560118005452542083208) (lf 3408249) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1597507) (lf 121510733439179)) (node (node (lf 100615582834835) (lf 139104060407996) (lf 100615582834835) (lf 100615582834835)) (node (lf 8855234388183685070992) (lf 11275395112) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 8486466154191170060422) (lf 6510321697)) (node (node (lf 10537361557) (lf 3211543) (lf 10537361557) (lf 10537361557)) (node (lf 855785096552431766) (lf 102264782405656) (lf 855785096552431766) (lf 855785096552431766)) (lf 16040730831) (lf 8781695141208057757862))) (node (node (node (lf 1220741) (lf 15906676941) (lf 1220741) (lf 1220741)) (node (lf 25841275035683) (lf 3391829) (lf 25841275035683) (lf 25841275035683)) (node (lf 16980091061) (lf 139652204838996) (lf 16980091061) (lf 16980091061)) (lf 999917878962176150)) (node (node (lf 1812111379) (lf 811091) (lf 1812111379) (lf 1812111379)) (node (lf 3288703019) (lf 3506559) (lf 3288703019) (lf 3288703019)) (lf 1613893) (lf 68725718605909)) (node (node (lf 31337759301641) (lf 8523849841) (lf 31337759301641) (lf 31337759301641)) (node (lf 12282388627) (lf 1106016) (lf 12282388627) (lf 12282388627)) (lf 128106595131529) (lf 15504007331)) (node (node (lf 6375596059) (lf 3211553) (lf 6375596059) (lf 6375596059)) (node (lf 136901614297269) (lf 116559507521576) (lf 136901614297269) (lf 136901614297269)) (lf 132505178595529) (lf 62129454227529))) (node (node (node (lf 6198790635083801870468) (lf 69826438291535) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 100617059377319) (lf 3408225) (lf 100617059377319) (lf 100617059377319)) (node (lf 12819325111) (lf 15301640288) (lf 12819325111) (lf 12819325111)) (lf 66526963769429)) (node (node (lf 46730922074131) (lf 7986798647) (lf 46730922074131) (lf 46730922074131)) (node (lf 12684992677) (lf 12214902838) (lf 12684992677) (lf 12684992677)) (lf 125908377182403) (lf 995415378645057692)) (node (node (lf 6789122479188201341064) (lf 3285391) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103915996995749) (lf 11275477032) (lf 103915996995749) (lf 103915996995749)) (lf 14698504387) (lf 130307497681093)) (node (node (lf 53328528777241) (lf 3309867) (lf 53328528777241) (lf 53328528777241)) (node (lf 136901614182553) (lf 12080382004) (lf 136901614182553) (lf 136901614182553)) (lf 14295916739) (lf 136904835915977))) (node (node (node (lf 1679493) (lf 17114718383) (lf 1679493) (lf 1679493)) (node (lf 89464347790445215167578120) (lf 3539303) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 9371806279240076607646) (lf 138554572243056) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 119311307448473)) (node (node (lf 117110136348821) (lf 136904768684216) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040468655) (lf 15436128358) (lf 16040468655) (lf 16040468655)) (lf 56630687883331) (lf 140202699612375)) (node (node (lf 120409073885339) (lf 3244301) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638307581975) (lf 1187936) (lf 34638307581975) (lf 34638307581975)) (lf 14832738501) (lf 108203214782563847118798886)) (node (node (lf 15235063971) (lf 3522871) (lf 15235063971) (lf 15235063971)) (node (lf 103916399648923) (lf 136351656640566) (lf 103916399648923) (lf 103916399648923)) (lf 12544200349672429617172) (lf 9150666052579047833768)))) (node (node (node (node (lf 1335431) (lf 62129722662957) (lf 1335431) (lf 1335431)) (node (lf 125905692565667) (lf 3457353) (lf 125905692565667) (lf 125905692565667)) (node (lf 11658900734476825231388) (lf 131954818023496) (lf 11658900734476825231388) (lf 11658900734476825231388)) (lf 103367511405016791359471638)) (node (node (lf 927837191354318982) (lf 1085498367919587504) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 10994520702001000833058) (lf 3539321) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 6644342851) (lf 120410684874907)) (node (node (lf 118209782161559) (lf 8523800671) (lf 118209782161559) (lf 118209782161559)) (node (lf 3557187619) (lf 12214919222) (lf 3557187619) (lf 3557187619)) (lf 99135754527527676485877828) (lf 6913040483)) (node (node (lf 12684894365) (lf 3408153) (lf 12684894365) (lf 12684894365)) (node (lf 31339772813337) (lf 119856968712216) (lf 31339772813337) (lf 31339772813337)) (lf 14966972615) (lf 1908841))) (node (node (node (lf 73735) (lf 139104396091621) (lf 73735) (lf 73735)) (node (lf 56628003282983) (lf 3539285) (lf 56628003282983) (lf 56628003282983)) (node (lf 139100905971869) (lf 126458199326806) (lf 139100905971869) (lf 139100905971869)) (lf 1777753)) (node (node (lf 82814444134824463330082835) (lf 1859795) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4094042157) (lf 1106053) (lf 4094042157) (lf 4094042157)) (lf 46734412161093) (lf 53332555767885)) (node (node (lf 84628054252196339615170568) (lf 8523751521) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1482805) (lf 15436144742) (lf 1482805) (lf 1482805)) (lf 8560262142083443769480) (lf 59930162520133)) (node (node (lf 10805829783) (lf 3211559) (lf 10805829783) (lf 10805829783)) (node (lf 101717107875993) (lf 125355600674856) (lf 101717107875993) (lf 101717107875993)) (lf 1728595) (lf 57731139051561))) (node (node (node (lf 368657) (lf 17114734831) (lf 368657) (lf 368657)) (node (lf 127005338427555) (lf 3342691) (lf 127005338427555) (lf 127005338427555)) (node (lf 12819292335) (lf 16912449632) (lf 12819292335) (lf 12819292335)) (lf 66526426865689)) (node (node (lf 46732801155093) (lf 8121147481) (lf 46732801155093) (lf 46732801155093)) (node (lf 1433647) (lf 13422862408) (lf 1433647) (lf 1433647)) (lf 125908377247941) (lf 1826911)) (node (node (lf 7969822190145161576584) (lf 3416479) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 103915996881045) (lf 12215001142) (lf 103915996881045) (lf 103915996881045)) (lf 7315497035) (lf 130307497435301)) (node (node (lf 10805829785) (lf 3309873) (lf 10805829785) (lf 10805829785)) (node (lf 34638576050203) (lf 136351522422836) (lf 34638576050203) (lf 34638576050203)) (lf 14430134419) (lf 132506789388489))) (node (node (node (lf 918828892453732484) (lf 1974385) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 97318121824421) (lf 3285391) (lf 97318121824421) (lf 97318121824421)) (node (lf 12819308721) (lf 139654889193596) (lf 12819308721) (lf 12819308721)) (lf 977398781112287384)) (node (node (lf 7822230220957885309060) (lf 8523833435) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819226791) (lf 16644087928) (lf 12819226791) (lf 12819226791)) (lf 98531217821735768159698950) (lf 140202699579599)) (node (node (lf 837756402579759250) (lf 3162383) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 93696104703966975552176150) (lf 15436226662) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1695823) (lf 108203214782563297027211302)) (node (node (lf 12013887651) (lf 3522875) (lf 12013887651) (lf 12013887651)) (node (lf 105015911211163) (lf 116560715481146) (lf 105015911211163) (lf 105015911211163)) (lf 121510599237829) (lf 16040960171)))) (node (node (node (node (lf 1597603) (lf 68726792429613) (lf 1597603) (lf 1597603)) (node (lf 125906229469349) (lf 3195211) (lf 125906229469349) (lf 125906229469349)) (node (lf 16980091067) (lf 117661971955796) (lf 16980091067) (lf 16980091067)) (lf 119311441748119)) (node (node (lf 401425) (lf 1085497268139327664) (lf 401425) (lf 401425)) (node (lf 11611234467) (lf 3391869) (lf 11611234467) (lf 11611234467)) (lf 14161584323) (lf 999920078253801626)) (node (node (lf 7895918115861830975622) (lf 115457101795695841518534718) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3691405331) (lf 13422878792) (lf 3691405331) (lf 3691405331)) (lf 99135754527527676485861384) (lf 6913024035)) (node (node (lf 14832607389) (lf 3522841) (lf 14832607389) (lf 14832607389)) (node (lf 66524279136281) (lf 131951596797976) (lf 66524279136281) (lf 66524279136281)) (lf 1712209) (lf 57731273498665))) (node (node (node (lf 1122439) (lf 139104396091565) (lf 1122439) (lf 1122439)) (node (lf 56628540203047) (lf 3473751) (lf 56628540203047) (lf 56628540203047)) (node (lf 34638576148511) (lf 139652339056726) (lf 34638576148511) (lf 34638576148511)) (lf 48934106603545)) (node (node (lf 14161191059) (lf 8523817079) (lf 14161191059) (lf 14161191059)) (node (lf 7315365933) (lf 1187973) (lf 7315365933) (lf 7315365933)) (lf 97926090784102505085681668) (lf 121510733455565)) (node (node (lf 101715094462613) (lf 8121098337) (lf 101715094462613) (lf 101715094462613)) (node (lf 93089501971846011145191444) (lf 16644104312) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 1486237360156401730) (lf 13134568226422340206660)) (node (node (lf 12819095707) (lf 3408169) (lf 12819095707) (lf 12819095707)) (node (lf 12416622745) (lf 138549740404776) (lf 12416622745) (lf 12416622745)) (lf 5704933395) (lf 66527500509225))) (node (node (node (lf 630789) (lf 132507192058063) (lf 630789) (lf 630789)) (node (lf 8486285992611741450374) (lf 3457381) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17114325151) (lf 136354743648356) (lf 17114325151) (lf 17114325151)) (lf 66526426767385)) (node (node (lf 99516071190675) (lf 8120901689) (lf 99516071190675) (lf 99516071190675)) (node (lf 3154468903) (lf 14362386518) (lf 3154468903) (lf 3154468903)) (lf 8412670172895966150788) (lf 69825498701911)) (node (node (lf 50031738740763) (lf 3547567) (lf 50031738740763) (lf 50031738740763)) (node (lf 846776247694688404) (lf 13422960712) (lf 846776247694688404) (lf 846776247694688404)) (lf 7315628109) (lf 1062975421309026468)) (node (node (lf 2617548835) (lf 3473717) (lf 2617548835) (lf 2617548835)) (node (lf 94905178124558541550665770) (lf 109963377180726) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1744981) (lf 128108474212521))) (node (node (node (lf 647199) (lf 7584211025) (lf 647199) (lf 647199)) (node (lf 128105521160359) (lf 3359091) (lf 128105521160359) (lf 128105521160359)) (lf 12685090977) (lf 1794139)) (node (node (lf 30238650343447) (lf 8389501021) (lf 30238650343447) (lf 30238650343447)) (node (lf 11216124826914795126800) (lf 17046741118) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 118211393167559) (lf 1144036915530088606)) (node (node (lf 1286173) (lf 3293455) (lf 1286173) (lf 1286173)) (node (lf 105015777091751) (lf 16644186232) (lf 105015777091751) (lf 105015777091751)) (lf 6375989323) (lf 131407277777095)) (node (node (lf 29139809902627) (lf 3277119) (lf 29139809902627) (lf 29139809902627)) (node (lf 855787295844155546) (lf 125356808634426) (lf 855787295844155546) (lf 855787295844155546)) (lf 990910679573217476) (lf 16040878283))))) (node (node (node (node (node (lf 286739) (lf 130857723248810) (lf 286739) (lf 286739)) (node (lf 55528894308389) (lf 3342661) (lf 55528894308389) (lf 55528894308389)) (node (lf 33539064504349) (lf 139650460008506) (lf 33539064504349) (lf 33539064504349)) (lf 1761367)) (node (node (lf 1695889) (lf 132507192107241) (lf 1695889) (lf 1695889)) (node (lf 6789194545579406164104) (lf 3539315) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 104466222547104) (lf 122610379350227)) (node (node (lf 84022336846697872777953286) (lf 16980476124) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 132503030833321) (lf 10200743943) (lf 132503030833321) (lf 132503030833321)) (lf 127008023109831) (lf 6510338081)) (node (node (lf 6241624093) (lf 3227925) (lf 6241624093) (lf 6241624093)) (node (lf 855785096552530086) (lf 92369177608216) (lf 855785096552530086) (lf 855785096552530086)) (lf 14027448523) (lf 131407143297191))) (node (node (node (lf 303109) (lf 16175177933) (lf 303109) (lf 303109)) (node (lf 8412526040113556504708) (lf 3178833) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 139100906021021) (lf 131955623329876) (lf 139100906021021) (lf 139100906021021)) (lf 118211661586583)) (node (node (lf 1712273) (lf 1007715) (lf 1712273) (lf 1712273)) (node (lf 12550758563) (lf 3383707) (lf 12550758563) (lf 12550758563)) (lf 14161633475) (lf 68725987057755)) (node (node (lf 13745439023113) (lf 140203706269886) (lf 13745439023113) (lf 13745439023113)) (node (lf 12148170899) (lf 14630469639) (lf 12148170899) (lf 12148170899)) (lf 119311039013061) (lf 15369789603)) (node (node (lf 4228128799) (lf 3440925) (lf 4228128799) (lf 4228128799)) (node (lf 12416639157) (lf 100066832859176) (lf 12416639157) (lf 12416639157)) (lf 101553901350691461298487312) (lf 66527500754985))) (node (node (node (lf 79791760533807327459983364) (lf 69826572574823) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 96218610196643) (lf 3440987) (lf 96218610196643) (lf 96218610196643)) (node (lf 69823216672799) (lf 136354072559706) (lf 69823216672799) (lf 69823216672799)) (lf 48934106505241)) (node (node (lf 7748434236364146507923) (lf 8523800663) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879686309) (lf 12080021509) (lf 11879686309) (lf 11879686309)) (lf 125907571876035) (lf 139103053717709)) (node (node (lf 101715094446217) (lf 3227907) (lf 101715094446217) (lf 101715094446217)) (node (lf 11363464596172608667668) (lf 10200743953) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 120410416439491) (lf 130307766132963)) (node (node (lf 8191210140627843104918) (lf 3162411) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12416524441) (lf 116560312827956) (lf 12416524441) (lf 12416524441)) (lf 6107586579) (lf 136905372803303))) (node (node (node (lf 1679505) (lf 16040911055) (lf 1679505) (lf 1679505)) (node (lf 57727649128487) (lf 3424615) (lf 57727649128487) (lf 57727649128487)) (node (lf 140200551866527) (lf 138553901154406) (lf 140200551866527) (lf 140200551866527)) (lf 119311441666201)) (node (node (lf 99516339658901) (lf 16711876792) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702699) (lf 15301640197) (lf 11879702699) (lf 11879702699)) (lf 47834058006599) (lf 69825364418639)) (node (node (lf 102815008792731) (lf 3260681) (lf 102815008792731) (lf 102815008792731)) (node (lf 65424767508503) (lf 14630469649) (lf 65424767508503) (lf 65424767508503)) (lf 14027432133) (lf 65427989127207)) (node (node (lf 11208532131) (lf 3424567) (lf 11208532131) (lf 11208532131)) (node (lf 105016045559979) (lf 125356540198966) (lf 105016045559979) (lf 105016045559979)) (lf 12544200349672429731860) (lf 9150666052579048063144)))) (node (node (node (node (lf 1335429) (lf 1941613) (lf 1335429) (lf 1335429)) (node (lf 99517145063587) (lf 3342663) (lf 99517145063587) (lf 99517145063587)) (node (lf 68723570810925) (lf 13422559304) (lf 68723570810925) (lf 68723570810925)) (lf 103367511432038939215151174)) (node (node (lf 1433759) (lf 132507057856689) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034123400) (lf 3449251) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 4765294659) (lf 121510733373595)) (node (node (lf 118207768879251) (lf 139104060407996) (lf 118207768879251) (lf 118207768879251)) (node (lf 1466419) (lf 12080021511) (lf 1466419) (lf 1466419)) (lf 8486466157489772093574) (lf 6510223393)) (node (node (lf 12684861595) (lf 3227927) (lf 12684861595) (lf 12684861595)) (node (lf 855784546461073558) (lf 109961363914776) (lf 855784546461073558) (lf 855784546461073558)) (lf 13893198023) (lf 1044962122311188646))) (node (node (node (lf 1351813) (lf 15906676909) (lf 1351813) (lf 1351813)) (node (lf 30239321546787) (lf 3424597) (lf 30239321546787) (lf 30239321546787)) (node (lf 16980091053) (lf 119861129461846) (lf 16980091053) (lf 16980091053)) (lf 972895731106496662)) (node (node (lf 3422724115) (lf 811059) (lf 3422724115) (lf 3422724115)) (node (lf 3020251173) (lf 57349) (lf 3020251173) (lf 3020251173)) (lf 46734143692867) (lf 51133398294557)) (node (node (lf 48932092846103) (lf 8523849825) (lf 48932092846103) (lf 48932092846103)) (node (lf 12550824099) (lf 15301640199) (lf 12550824099) (lf 12550824099)) (lf 7969930299079227113608) (lf 1859779)) (node (node (lf 4228112407) (lf 3277089) (lf 4228112407) (lf 4228112407)) (node (lf 12416639145) (lf 117659019165736) (lf 12416639145) (lf 12416639145)) (lf 132505178579145) (lf 62129454227497))) (node (node (node (lf 7379382255801213173892) (lf 69826438291503) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005338443943) (lf 3440993) (lf 127005338443943) (lf 127005338443943)) (node (lf 12819325103) (lf 15435874400) (lf 12819325103) (lf 12819325103)) (lf 53332287332377)) (node (node (lf 46732801122323) (lf 7986667575) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906218149) (lf 12482723845) (lf 15906218149) (lf 15906218149)) (lf 117111747322053) (lf 1135028616763703452)) (node (node (lf 7969714099905612644488) (lf 3293443) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103915996995733) (lf 12080021521) (lf 103915996995733) (lf 103915996995733)) (lf 981897982156300482) (lf 130307766132933)) (node (node (lf 10625473221738958618640) (lf 3178801) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1531963) (lf 125356405981236) (lf 1531963) (lf 1531963)) (lf 14295916691) (lf 136904835915945))) (node (node (node (lf 1417373) (lf 140203773452495) (lf 1417373) (lf 1417373)) (node (lf 89464347826474012186542088) (lf 3244397) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 12819341497) (lf 139654083887216) (lf 12819341497) (lf 12819341497)) (lf 136903762026649)) (node (node (lf 6641530511650192507012) (lf 8523849851) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11745452199) (lf 16107044869) (lf 11745452199) (lf 11745452199)) (lf 56630687948871) (lf 122610245099679)) (node (node (lf 102815008776339) (lf 3260685) (lf 102815008776339) (lf 102815008776339)) (node (lf 65424633159703) (lf 15301640209) (lf 65424633159703) (lf 65424633159703)) (lf 15906480325) (lf 108202919607636519910162470)) (node (node (lf 11476983971) (lf 3359035) (lf 11476983971) (lf 11476983971)) (node (lf 103916399583387) (lf 138550679928886) (lf 103916399583387) (lf 103916399583387)) (lf 121510599237843) (lf 9150666052578913616040)))) (node (node (node (node (lf 1597575) (lf 68727060930637) (lf 1597575) (lf 1597575)) (node (lf 125906229436579) (lf 3490121) (lf 125906229436579) (lf 125906229436579)) (node (lf 12685107381) (lf 136352864600136) (lf 12685107381) (lf 12685107381)) (lf 103367511432038939215052822)) (node (node (lf 1187857) (lf 8892402629997261095088) (lf 1187857) (lf 1187857)) (node (lf 1342097980676988962) (lf 3187075) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 6644392003) (lf 999920078253867210)) (node (node (lf 118209782145171) (lf 8523735135) (lf 118209782145171) (lf 118209782145171)) (node (lf 3557187603) (lf 12482723847) (lf 3557187603) (lf 3557187603)) (lf 99135164195684672269221896) (lf 6778806339)) (node (node (lf 14832378013) (lf 3424537) (lf 14832378013) (lf 14832378013)) (node (lf 66524279136309) (lf 10201333784) (lf 66524279136309) (lf 66524279136309)) (lf 16040714439) (lf 62129454243941))) (node (node (node (lf 188423) (lf 132507057823949) (lf 188423) (lf 188423)) (node (lf 56628540153895) (lf 3359063) (lf 56628540153895) (lf 56628540153895)) (node (lf 9298010295745849426076) (lf 131955757547606) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 53332287348821)) (node (node (lf 10134659219) (lf 1859763) (lf 10134659219) (lf 10134659219)) (node (lf 7315267629) (lf 139269) (lf 7315267629) (lf 7315267629)) (lf 55530505183301) (lf 68725987057749)) (node (node (lf 84628054252200188107210760) (lf 8389599345) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 31339638579237) (lf 16107044871) (lf 31339638579237) (lf 31339638579237)) (lf 8560262142083443753096) (lf 59930162520101)) (node (node (lf 12819112095) (lf 3227943) (lf 12819112095) (lf 12819112095)) (node (lf 136901614297257) (lf 126455112319016) (lf 136901614297257) (lf 136901614297257)) (lf 5839167571) (lf 66528037642313))) (node (node (node (lf 630801) (lf 16175194319) (lf 630801) (lf 630801)) (node (lf 127005875298467) (lf 3375461) (lf 127005875298467) (lf 127005875298467)) (node (lf 12819292319) (lf 17046683744) (lf 12819292319) (lf 12819292319)) (lf 66526963769417)) (node (node (lf 46732801187861) (lf 8121147449) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719399) (lf 14227767301) (lf 3288719399) (lf 3288719399)) (lf 7822338331541218279556) (lf 53332690034775)) (node (node (lf 7969822190145161560200) (lf 3449251) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 846777897163571364) (lf 12482723857) (lf 846777897163571364) (lf 846777897163571364)) (lf 5436448837) (lf 1062977070778040516)) (node (node (lf 10805813401) (lf 3375413) (lf 10805813401) (lf 10805813401)) (node (lf 67624193450011) (lf 138550545711156) (lf 67624193450011) (lf 67624193450011)) (lf 14698569923) (lf 132506789388457))) (node (node (node (lf 253969) (lf 7584211053) (lf 253969) (lf 253969)) (node (lf 101716168335525) (lf 3408241) (lf 101716168335525) (lf 101716168335525)) (lf 12819308705) (lf 1117012018962530456)) (node (node (lf 1237015) (lf 8523833403) (lf 1237015) (lf 1237015)) (node (lf 16040452263) (lf 16912449541) (lf 16040452263) (lf 16040452263)) (lf 113812943986883) (lf 140202699579551)) (node (node (lf 981871590655615122) (lf 3211535) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 93696104730989123407757334) (lf 16107044881) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 5436465227) (lf 131407277777123)) (node (node (lf 15235113123) (lf 3178813) (lf 15235113123) (lf 15235113123)) (node (lf 102816351084699) (lf 117660227125306) (lf 102816351084699) (lf 102816351084699)) (lf 121510599237781) (lf 15906660555)))) (node (node (node (node (lf 873787397950718084) (lf 13429734148748914294828) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229502117) (lf 3244363) (lf 125906229502117) (lf 125906229502117)) (node (lf 103916399665325) (lf 119860995244116) (lf 103916399665325) (lf 103916399665325)) (lf 122610110881991)) (node (node (lf 663569) (lf 1007735) (lf 663569) (lf 663569)) (node (lf 12550774955) (lf 3416479) (lf 12550774955) (lf 12550774955)) (lf 15235326147) (lf 990912328639266970)) (node (node (lf 7896026202252887867526) (lf 140203773386943) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3959840787) (lf 14227767303) (lf 3959840787) (lf 3959840787)) (lf 128106595147973) (lf 13060754226330580041762)) (node (node (lf 8117414157133615939732) (lf 3162395) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 31339638497305) (lf 136349643374616) (lf 31339638497305) (lf 31339638497305)) (lf 53331750412361) (lf 66528037642343))) (node (node (node (lf 1237127) (lf 139104127590605) (lf 1237127) (lf 1237127)) (node (lf 88858040197222780681601030) (lf 3490135) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823216705591) (lf 14630518874) (lf 69823216705591) (lf 69823216705591)) (lf 53332287348809)) (node (node (lf 10403111059) (lf 8121147495) (lf 10403111059) (lf 10403111059)) (node (lf 11879686315) (lf 10200743941) (lf 11879686315) (lf 11879686315)) (lf 97926681079912863791333380) (lf 139103053766869)) (node (node (lf 119307280507029) (lf 3162371) (lf 119307280507029) (lf 119307280507029)) (node (lf 11363464596172608782372) (lf 16912449543) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 113813212455107) (lf 13134568226422340206628)) (node (node (lf 14966579355) (lf 3424553) (lf 14966579355) (lf 14966579355)) (node (lf 16711622837) (lf 139649252048936) (lf 16711622837) (lf 16711622837)) (lf 6107619411) (lf 132506789404901))) (node (node (node (lf 368669) (lf 132507192058031) (lf 368669) (lf 368669)) (node (lf 8486322024707362447494) (lf 3506533) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 105015911309487) (lf 138553766936676) (lf 105015911309487) (lf 105015911309487)) (lf 119311441764553)) (node (node (lf 117108257235091) (lf 13872496543862660726840) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243499) (lf 14630469637) (lf 4228243499) (lf 4228243499)) (lf 8412670172896167501956) (lf 53332690001951)) (node (node (lf 50031738707987) (lf 3383707) (lf 50031738707987) (lf 50031738707987)) (node (lf 846777897163456660) (lf 14227767313) (lf 846777897163456660) (lf 846777897163456660)) (lf 14027432139) (lf 1062977070777794724)) (node (node (lf 2885984291) (lf 3506485) (lf 2885984291) (lf 2885984291)) (node (lf 94905178124558541550665754) (lf 116560447045686) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 46734814781461) (lf 136905372803273))) (node (node (node (lf 647215) (lf 7584210993) (lf 647215) (lf 647215)) (node (lf 101716705222821) (lf 3391859) (lf 101716705222821) (lf 101716705222821)) (lf 12685025441) (lf 104576584825608357357961290)) (node (node (lf 47830836387863) (lf 8389500989) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879702697) (lf 139271) (lf 11879702697) (lf 11879702697)) (lf 127007486189767) (lf 1144036915530023070)) (node (node (lf 2214830107) (lf 3326223) (lf 2214830107) (lf 2214830107)) (node (lf 105015777091735) (lf 16912449553) (lf 105015777091735) (lf 105015777091735)) (lf 7449731147) (lf 131407277777063)) (node (node (lf 55528088969251) (lf 3309887) (lf 55528088969251) (lf 55528088969251)) (node (lf 846779546229620890) (lf 126456320278586) (lf 846779546229620890) (lf 846779546229620890)) (lf 990910679573217428) (lf 16040878251))))))
set_option maxRecDepth 524288 in
private def p2228221 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x284c4aa89d9067a2b1c0e882fd077e348a695c2fb0392016c02c8ab7004e00940018d1b142625544ec833d158e0a5c4e383bf128226ac4e781d11a460bf268dc0290046346a694c42d0915272e16e805b000626944a689cb052d349e19083ad071534963e388e29a4724ec690c48b085a2bda68fc42d121134764e789ab00b6016455b81d1127a0bf268dc5190af2147268cc5010f9a19943c788b50c5d322e28087cd0cca322a14ac05b00b2000c0008161052a269453a89ca9a2f0c4c204833e9a2b0c441c9823706861dc4689c9d71a232a9c5314d0f8ada01d2686c4b90e81342e38a873e9a1310a403a4cf58ac633d2683c5c90cc218b2682c75b0eb215bc41c80749a071d6c3ac856f09ad33ee2cb8cfa9a030a9c4064cff84961f3c3c74cfd90a6203267dc2f9012933e62a682a7003d33de55389ba99eb15944834cf390c22482678ca5919df2a7c5464ced820a040c64a4ceb972e03545e64ce986e21db4661c9e9197729ec5344cb18192179a486c90d1986315a486cce918aa243465882a5054e0a7c5b68b2d15ca23d465d8c3f0a9a152c2a28cb9003e025403a817306621b146754cc39962243440082a516da2cb46618cb1121a20044914ce9921a32c415282a7053e2db45968ae511de23c462b8c3f0a9a152c2a28cb9003e025403a8ce902e60cc4233819d07f5330e4908467198533ae1fd81c50d3533a64868cb1054a0a9c5b68b2d15ca23bc4788c57187e153466b801f198b05cc34d4cc38b220252486ccb1054e2cb45728cc5121a22e465c8c3f11ea315c661845307f5339e4ac8a5c99cb04041b94ce3846e0dc266ec4eb172e19c46074cdb8c26179c667cccf146d330e5728b2d19620a9c4868cb9187e330c47a8c5707ea248a661cae5165a32c4153890d197230fc4788c55198a337a486ccb1054a0a7c5b68b2d15ca330c4868c5711de23d462a8c3f02e205cc0b680951956328403a88050d86166434b490d998632c4152829f16da2cb4572890d18aa23c461f817102e605b466b8cb7195601d434b8571100924366588cc307ea248c66d8cb1198a1fd44864cdb99862db45728191194233144844cc399b6330c3508c3f11ea248462b4cdb9962331466186a1187e23c466f8c549987331465882a5054e0a7c6618c3f11ea23c462b8c5519ba337c66d4ce19246337e3fa890899bb1fe44844cdb924633661f888ba99872db45968ae50d3e335c62b88ef18aa330c3628074998b32c415282a716da2cb457283ef198a315c20e8c5511e230fc65c86a119af1bcc378809499ab25544ec834099a71ca445d4cd190aa248a667c95f145533363ae87570fb60882665c79511c5329e0058209194d331665883ef054e0a7c5b68b2d15ca23bc47a8c55187e109c03a8cc38d861a7c65cc5d90bae007a658cb6d15ca32c465c88b5116e0ffc6618cc518ae23bc47a8c55187e109c212869f198f1b0c03a4cc5998632c465c88b707fe100445a8b6d165a2b942338465196e02544048cc918aa23c461f86f10d41330e6588cb9116e0ffc2008b6d165a2b9465d8c5708ce119404a85410a96331265cccb116da2cb45728cb918ae332c65b880d198e0ffc1fe832f0662330c00f4cc7965a2db465c8c57199632dc406880719622b946648cc718aa23c461f854b012a119465e8400999732e462b8cb116da2cb4572846707fa100445c832f0662007c663880b199231544788c3f0de61a82664c4271941331e5b68ae50a9a150c662cc3f11e23154213842500e932e66588b6d165a2b9447788f518aa30fc65c854d19760ffc65ec32f0662007a65dc8ef18aa109c65e4cb99016328421386c507fe22e434f4cb196da2cb45728cb9031e32c40b88173195632fc65b8c5711de32f462a8ca1197532fe403880d05a2159403a4cb19972063c5b68ae5187e32fc4788cb099732db45728cb902e605ac61f88f118aa3306650890899732b945968cab19820cbc1f9801f197230fc66288f5037e249462b4cb996da2cb4572817102da32b42a68ca1101a31544778cb899832b945968cab16da0fe40de8cc1100e20342b28cc3003e33140b6854b00ea025416782f503f1331661f817711e206444858c5499872db4596854d0a9230fc04a88f508ca315a660c1bd16da2cb457282f9012a21ac2c98c57197623bc47a8c55187e05b46504cbf987e23c462a8cbb16da2b940c7842500ea158c61f88f1120e315265ecb6d15ca23bc47a8c55187e10942a2807499772db45968ae5101620243978731003e05cc0b78c3f11ea32e662b8cb790da21ac04a4cb592ee32ce030896b928a25aa658cca118a932be49f800a995b1cbc2a6880a99571cbc398801e9953002c653c061127e2a5c4b44ca59516328e55389e2994320cc4188074993f152c3788696993b0c8c20b83fa993722dc6414c998a0218aa64bc4b9181d325611d823d1927002c0408943153225da648c9770101323e53e8aa71515323624f849b1009322e29a85330ace16ca644c5d30baa007a643c24b0f1d321608a862e990709443c74c81899a18022d0c0eb0c01161627786db0b42161263fcc7f1862195c6054c7f8c8219146074c7d98fa3174632879718d531f663e8c590f3e316a63ec7990f56318a63ccc7918f630743208c2098f7193431d8c3098f330a461c863718a531de0ba800d00e9) (q (ReplayFast.packedGroup 6 0x257c4aa89ef13b20f741a18939082935ae0148023052a1f2c5698aef11be2a444ac8a151a5f1474510c5a515c50f4e56d805b156e000c55782dd07a628846974cf18052009c3a08cf111bd359e5478a7899df1bb43194a21958633bc56383bb05ba08ac02c8ab707b6359c51089411356074446f8a8d12aa29646b5893915ed35ae013842d1212203c4158d0b15cd359e561822b15722ac402c8ab70042000c557824115d626cc14a8941009e26ac14781d1061624f457743db87b6359c5754d6989d21daa6b3c029004e237c5468a9112aa256452c8a151a362b4c3ee8ae71acb1c543a04a2180b6000c51043db852a0f6c5694d35942a29ec5484a21938e0a5a03fc07f0f2a34d40808acb144235766968af294431e5411587b90f4e1ecc5778aeb14422b9a6abcab100423526196832b003d350e54489b69a6b01fc3ca822b15b6099c5798a25159634b61d988e49a3b1ea46a98ad2944b08ac1338af30f2a03dc11b8aeb1a322b4c3da87bb15ce2bbc510c7210897214c3c5433d9aa22392133c7a71a922baa03fc267045604ac09481ab01ee009c011807f02022b2c19e8af3089609cc4de895513b22884567832907660e2a510cd27141b358c563458586260d0a225cacb0456016455b8001155e0b5c2c2844b010225dc4a289a113f7058447c81628b0b08ac5658d5d05ae349c5638059004e00940018001155e161445288cb068609144eb89b512be25144f789a102c213d41ee458584562b2c6ae82d71a4e2b1c02c8ab700022abc225808112ee25144d08161062613d46a183dd0a7b257c4f7444b8aea2ae455883b3071a115c22a8094867b01fc0958129004e008c4608d5705ae01fc080812b025206ac55b8aaf1a6a06ac19e88c10896257c54588de88970b5c0d5805d00b6016455b80050002289451b8d4502c6267c4d28941129a26ac4e78a2103a20bf4424853d0b090cf616b8003155e091469689b280ff099c115812b025206ac07b8059004e008c0018001155e0cf45658109131626344c78991128225144a4894d134227ec4dc8a0d02c2058c47c807f15e6349c56383131ac6275c4ec895f12aa27bc4de827305ae13d468e824507ba23142254d638626358601380250685357e1d988e69a3b08ac6938ac7062613d46a1895f1a3a357621c83b3071913d617d81c909e9347617d81c913de0f7427ac4030766122a03fcadb0052009c0128023000a000c5578d1d114622fc575824500fe0b5c27a8273137a270c4aa895b145a285c2f485191ab72b5c6accad31a6f14046984d1d804e008c69b82351a3a355e13983d987b2270269ec4d30a6d34de56d822b0052009c011800500062abc5758245052a01fc16b8ad309ea09cc505c5190ecf272c4e1433d95b6099c115812b025206ac07b8ab70052008c0028aaf06d60dbc1b6823704662bac69e876715e63464569833d114e22a45058955142634da505c029004e00944ec8a2d14b20d0c2f48741158e2b5c57386610f820efc474433d85f6072402c8ab70052009c0128023000a0004557833d010225dc4bc894512922684505816109ea14645088a1312be25544f789d91aae0f7219ec2fb0392009c0128d1b1422284c4af895513de27646ac83dd067a2b3c5638417077e122a6acc2fb0392009c0128d578806122c6a8c3bf06862b1a695c7c111c51d9e07b81ab025204ac115823306de08dc69e8aeb15b60a545698767156e2abc69a49cb92b6285a3b3c36f025604a41edcd1b142a0f664ac8a9111bd0f564158908852b00a40138025139614045468d3112aa2b5c5168a590bd222b43a08d2a84cf08ac0958129035603dc013802505ba0a541ec83d307b6099c1ea8237159635443ca87630f521e9c3b4876715a62bcc6938ac7067a275c4af8a3714fa354c56d8d570c1622ca6abc60f0b6e2b5c6aac66b11c5354e33288e29aa32b2c0d5829507a60f64095812901ee009c012802304e626f44e0895512b22764548833d158e349c5798d4d917e237a69dc45915f50f5613381ab05ba0a541ed83d307b20f5402d8003155e34ec575822b025604a407b8027004a04041b78adb1a7a1e546a48af31a322b4c3da87bb15ce2bbc390878b108a216c57d8d4d154a257c4eb833d158e353e1df88e49a9b24746a5c70715c535263ca87b30f7a2b9c56987211a8314043c74d3d95b62bac55b8029004e008c0028aaf04e627044e1895912b62a4450b89cb15a634de68d8519010213d4691c9791512282a4e5cd191a81099e0d582dd052a0f4c1ec822b025604a407b805b00b22adc0018001155e099c4e581631a462b2c69b8adb1a7a232c6a1895f146e3514697c0811a5e25da6a3cad309d614626a2c8cb0b7e1b84277860e9a87009c01289d715160cf45638d271a83237c5794d3f874e34a269ec2dd00b6000c5578d3b848a34bc4da4d398c1e13843c78713116534de16e805b00060004557860702122634697c94513920a5a691c1ab05ba099c115812b025203dc08082371a4634bc5794d35810234b44ba4d338b7217a2698c5c90cbe18ba697c2dd00b6000c14b89c71a5b250468e4d2b95ce1c843e1878e99df009c012833d11be33bc4ec4d2395b62bac17d829507a60f640e4805b00b22adc0148027004a008c0028aaf1a322b4c695808112ea25e44a089491356273c50584f50a32) (ReplayFast.packedGroup 6 0x9401189d913be25544ad89bd146609bc2f487bd1ab5363619083a707111ede3db895f154a2ac401083d90f2a099c3dc87b30f7a095c5778ae715a6322439085010f1218cc422885b0daa247457d4d5d84a2016455b81d1075e24cc69dcd3b0719352e45f8d4b136e2b0a6a5c059156e352c1878313158e0ea41c481d108b226ca6a5c1c900b22adc0e883af12662bec22c838906422b1c69ccd8f0f3e2bbc690c30b091126de3d383d880ff01fc56188c300b22adc00087b712be278c1b8831902c2267c4a089ab07b21e543dc87a70f661ef45778aeb15ce2b4c390850103a21e2442d89b392662bea1ecc02700460f6413747b795722ac40148027004a008c4dd8a2b04de1e543dc87a70f661ef45778aeb15ce2b4c39085011a621e2456b885f10ba17a42dc80950b6a2b7c377863280ff07240ac8059156e000403f831106322b1c5678161133e25044d581d10776105c49e8d9f09150dbe211890880ff230c0e4837113c6257c4eb8a8b00fe0dbc57580211562092c644824f004e00941a18ac70776105457d892b12622bdc577842d0ec70c2c245441595722ac420a86f50dee025220acab9156218cc2838787012a1174493436f91be07243cf8aef06162b8c14ac027004a0d0c56389390776348203fc8df0f2a07245588027004a008403f8aeb06860f6c5638ae707761eac3d88aef15a60c2c280848b05121e3c1a6820f06aa22d439580c7003d01fe46f8795004e00943cf879915de2b9c1858414800704ac09481ab01ee01fc14a8101136e1d8c00188ab1152227c3ca8acb158608ac013802506de2b1c1a189d712be28dc6a5860f09c21da43db8aea8ec72b2c561822b0872182e1d7838c800703dc0d58129025601fc14a8101136e1e545658ac300062bcc121c3b711c9000e07b807f052a04045658ac300060c3c1158d5c800703dc0d58129025601fc14a8101136e23043ca8acb158608ac0d580f700b22adc013802500060004557836f158e0d0c4eb895f146e29f4552860b04862bac4d989b5128225144d589a102c616fc69c86d703a1182e46081ab15722ac402c800300022abc3b187650f3e22cc57785bf0c162b7c0b1891d13422bec4a289b5047e0b5466b89b990aa24824dbcacb0c0e2b0c11581c902b2049455c8ab1004e00944dc8af3076e349c1c5838d158e0c3c45c83291aae10e45678d8d068e27644aa8a131b422bac4db88f711f22bec56f846919ae368e2a686a09b43355c01480230f9e326c27084fb1b2b14645694d8d95720084201840915ee239c47289091216122c3f28571060a01d43648674936f016455b8027004a000c0008aaf068e275c4af89ef146e0f7416e823f136a26dc4a28949134225e40b18d45010126e65658ac3045623044dc830f1abb0ebc1c549e1909e02024dcc027004a0dbc6c68ac6929b25744f0429580fe2b0c115812b025206ac07b80590006000455782950f2a36545658109131a26441b78945129a2b1c4d089b902c2090c1898d931ab9365614a8adb00fe2b0c095812906d636546cd8af29b3f0c2c5774d9d87920c2c1474d9b8f2a35c26ccc85b1241365e43180949b2b1e54561822b1b262bac1ed8ae70f622b4c28087b78e521e3a1edc7950052009c01280230e421e3c3c584e10a022b4c3db8aef0616216c1ed8afb158e0d0c4ec8955142624ac28b8af70b3a20d444e4d938f2a08ac55c8029004e0094010879f0f322bbc573830b15c60f6c563834313be256c51989390e1a2bdc2f6883515ae241c484889d0d9215a46c8c42f00e90a5603f8ac3045604ac09481ab01ee016455b800300022abc14a8acb0212262c4c68991128225144a689ab134226e40b0824306de2b1c1898d8f15e60edc1c681d11a5a11643f08afb126a2bba6c7c027004a22fc6c6c8df151a362e54f89d906850dbe19083a907150a5603f8ac3025604a40d580f706d60dbc1b6829515e635c43f287db0fc21f3c5698ae715de2bac38a8d8515c536262f48d8792b628ca6c2c029004e008c2d28d838a3a284c4aa8d8194b21d026bfc029004e008c3a08a5714b2257c4aa8a7d142622cc28c85b51afb13843174d7b8bd235e652e8a7b146135de1a18d75946635ce52989de9ae30f244724d6b942634be54f8a2c9a370f0c4744cf199ce277214acadb158608ac0148027004a008c14a88a71152237c6788a8d15222b9c4aa895913b228b450a83430bd22b1c56b8d1b0fba1f5c5698d2f15dd346e2e4821d024a2ae4558802107760a34144804f05fe197c69884d309fa35b404a862d0bfa1d7c216842b0dde15c43684295824a0a5220ac343158e0f6e1dd821d05110f4e5538aa4852b2b6c561822b00b22adc013802500022abc1e98acf02c226844a2897707b60a5457588df047a35bc5468a9101022b9c4aa895913b228541a18d1b158e2b4c1dd84171ad90f6e1158ab7155e0f6c6b58081047a2baa1e9cadb158608ac55c8ab1004e009401083d3082a0a5457588df15162a344af895513de27641ee834308062b1c1dd8d6f15ce08746b6804f051935be38a8cf09adb2ac4010821d06ae22dc19383250eb6131c00f42958052008c14a8ad311be2a444ac8a150a3213843c787130e4233c45734415958608ac02d8059156e009c0128aaf07b635ac575823d010225d44a089ab13ee074446f8a8b151a))) (q (q (ReplayFast.packedGroup 6 0xfea6d3c329071136861378ac29b2b00a40128cf89b0b146456184eb04a22baa6b6c86b1241355e26a807499f316dc2f44c8b86420eb41c4497793ba09bc43dc9591381111645989d7154e29f203fc1c90356056407b8ab91562016455b802100022abc56d807f191610e41eb8acf02c226844a28977131a042443d8afb11de23d42228af715be020420e85d10aea0fec1fe8331054a33e404a86ef0d41322e03f8adb000604a40e4815901ee2ae45588c8b196e2bec47b88f5159e2b7c228844f0ba2025468ec6eb19c3152c3504cb795722ac422d845d012a1bd465b89209917227c43d8afb11ee23bc5678af7193a107456383fb1afe0ca4565487b90f62b7c47c88f1159e2bdc20e8ce107f926ce55c80211216242436386c90f6f210403a407f80fe10e456d812b025206ac07b80590052009c012802300022abc3db89b3159604241d98d8d131a0e245638945061e22e46ab8343134227644ef816312aa256c5098a331a662b5c33088e90c5e1e5427084f91b2926ce21c8003025604a40d58159024a03dc55c8ab100b6016455b8027004a008c0108001155e0da44d98aeb1a3a2bec21f8445159e058464e899f13422b1c4a089450686273c4bb89d9010225542ba89bd13c22b0c026826904de0bf443a87bb19162b4a68ec1c9004e0094011887b15be27845618d1d158e0d0c4ec89df12aa256c4de8a3304de34cc6d64d1d9b4e0efc47389bd0cc2255456b8a2d1a6527863e78d70936710e40ac805b00b22adc0138025004600044f08afb087e11145678161133e25044d589cf03a226cc5618c9d158e0d0c4ec8955137a09a449a82fc953b2b4c6b68ae693c307240138025004621ec5718adf13662b0c4f08ac7068627644aa89bd1a3a09ba4f0c02700460efc4738d1d0cc209bc56b89c51a66257451a49b383920f24244830b15de23943ca87e50fb62b4c57387151b091ede03f843915b6000c09581290356016455b8001155e2bcc3db8aeb153a04244c58941135607444f089b2953b2bcc4618a9d15860f643ca87b90f661ef45778ae715a61c84280878910b6363e57d8d3992662b8a54ecaf3087207244f08afb087e24c44958acf15de2bdc20e830b090d2786571893d15de26de42d89228f6f2bcc21c8003025604a40e480f7131e2b0c3db8acb075e36341c48ac7061e34e23dbc1290256000c579898f15860da43db498f917e26da3dbcaf30872072455c8029004e009401087b7158e0d0c6c789df0f3e1e644ad8aef15ce28cc1858ae30e1a24e424385ed15ee10c42178ad7106a01d44a4c6c7120d1ede57184390f6d21ee55c8ab10dda071c65b89288f6f0eec0e48489090a0c2c2168aef12762bda20aca9f153901fe56d807f15e6000c0958129035603dc02c8027004a008c0008aaf0f6e2b2c084898b131a263c4a08945129226ac4e789a112f205840b184151142228c452887b15d6278456183b31b562b1c1a189d913be25544ad89bd146609bc699879515ae322633088e893c30edc6d7487b8ec2231457d8da11b61105602d8059156e009c012802313c22b0c6dc8aeb03a2105457d86d919122b1c189834313ae27644af8955154a26f448e826904de21ec16d82fc9913105457d8ab915622adc013802300422abc6938d8d04b2095c22b8c89012a15d428380810c5e198456b8d33145628b44af8955154a26f448e82db04d110561d9845907120e3445c8259082936e6561812500b62adc013802500461d846d88afb15c61b646db8ac706260d0c4eb89d912be255455289bd123a09a4423884f05f936de1d98ab100420c846938d8d05ea097400c81e706ae0d6c21580f11b6b19844734db3875a239a6d8c1c915620ecc22c8389071a122419582e904b927861db89e115d636be12887cf0716355c2828c9a93c3016455b8027004a2abc6d08afb03a21b646d78ac706260d0c4eb895f154a247442689e09b5f2ae45588ab700422abc6938d8d049a092422b8c89012a15d4040884f123a2a944af8a2b1a662b5c68386610b2a18ba699c029004a34ca6d0c3b7039211641c6848904f623923dbc029004e009401187b71142228c45288cd15d636845618dab158e0d0c4ec89df12aa256c4de8a3304de17a46d6c79515ae369633088e29b4300a401380250f9e356c563834313be256c51985e915ae19841e488e88f6f35fc56387b7158636845758da506e222bc4588dab877e36ac3ca88e49b5700a40138025004609bc4de8955145a29642f4874115ae2b9c3308da98f8223a26d2c0270046278c4af89bb1b49369e01380231b4b09bc3ca8d4e9b4334740148027004a008c13789bb137a257c4aa89e314c628b41b888af11621dc42f484e115ae19846cfc5c90c5d34763ca8d1c8f6f35fc56387b715d6366e3e78d5a9aff009c012831106860dc46aecca313ad356e1e188e48f6f2b8c1e487b7061e22bc1888319158e2b3c20b8d9b06ae239410e87e50fc22b9c5698d8515dd1ede5718029004a0dc43db89e30cc2257c56b8a2b0e1a17b26a5c45319391ede013802506e2278c4af89d706862b1c68d8d9b0fca1f6c5698ae70e2a35fa03fcadb000604ac09481ab01ee01640008aaf00fe2b2c084898b131a25044a289ab134205846a58aeb004e00946ae8ac30f6e228c45e8afb08b236345638d5b114a0d0a6adc029004e) (ReplayFast.packedGroup 6 0x363e269875680b7379c02d405d9076227202dc159004a008c09c899512aa27646c78ac71ac60174567840300b637ac6d84dfb906a24226fcc83b1bb537d622c8d8c87a300140808acb0006372c07b83d1072237ec57d84591bea322c1c6895f158e298c1cf88e515861f3c6fc88cb15d537ee07b8003000a04045658dcb07a20e446fa895f14c637ec563839f158637f646388e513c21e543f287e10fb62bac5698aef15ce13ac42387150ed537ee46380f70642349c645845511ca37e46fd8aeb0f8e2bbc49a8ae29bf72ac43b0825d03ce0d5c2168af7125e2b8a6fcc795045609443f287db15d62b4c57384eb1bef1c543b84df5872204945088883158e0e7c5618df39be22392441ca57142226ec014802700460c846938c8b1b6608ac22a88e50f2a37c4561826d1a8e2bac3e687c10f8e2b4c5738aef0a3a220c3a24d47956200a401180210ec2097400c81e706ae0d6c21580f10cd6351a6f8c7950052008c4f087e51a8e2baa6f7cd9515ad0f460118025027226644ac89c1142a3614563805d132a25544ec80270766369c56783d10685369e2268da69bdb09443c54d858052009c0118d27075a08ac4728795133609bc6c28ad29bd70ca423183fa9bd301745634dcb82022b2c31a86491abe2bca2bbc74104cf29644de4005800606ac07b805900022abc1338361021226344a289a102c200142bb8dcb1bcf0e8c6d64dcb804a008c09c899512aa27646b18dad958e363e6c684591b1d368637a8a9d90de24824cfc5010f1116163ca87a50f322a722bbcdad00090da62c28ac680bb009c012802302720d1c14a8994800b2bcc02c81ab00022abc1338361021226344a289a102c6058450e8adb000603dc0148027004a0da44cf839111ce19845718ad70d4a16e42f68a2b145a28cc4af895512b6290c52689df000a2bec22c8c8b07120e34563830f073e0d144728ac3080609ec241400580ba001436c867f0e2215dc29d4d8b85ea02524cfc029004a008c09c899512aa27645168d63158e36cc3308ae315ae1a942f6436995e6099c1b1c6351abd099e56d800302b200940118acb04ce10e41b1836d06d2267c5798dad027226544aa89d91b162bec6cbca2115c5362e21c843f159e009c0128343193a2b1a510cab9156224f4577892512461bdc37a8d96933f00a401380250046267c09c8995133225544ac89d91382285419e8795133609bc5698ac30a3a1f845108aee933f009c01286350a2e2b1c6c18d8b1379016e02d8059000205844cf894113ef27dc2094d838c6a372c552c8e31337009c01187950fca368228bc3bf11cd0dae01380251a62238c47384e10a021e543f287d9077e2bac5618ae7158e1c5468a4295953e2762133c003024a03dc012802306ce360c115836506d6378409c8993132a26644cd895f12aa25644ad8aa513b228b450a8a930a2e2bec6f38af315c624e457b893d15de2ae4013802511be0d0c1338ac715860eec216830b0906242c14a845d032e07626f3cd1915a60cf46e28ae2867b009c012833c9b8b00a401187951b8a14746f2c5a515dd145e28b87659a722bca384c7a511bd0f6e46f82670f4a1ec45618aeb07b62b9a28bc22b005200940118d1915a635443308ae315ae24d42f68aef0e121c0c6e2851d0a2e24743b284e1108a1e445754d51804e00946a888e69a33199468c4de19b5a37345794ddf8052009c0128d070daa239c47183bf07921e546e28ac715862bbc11b8aeb0f822b9c1a189d713ba257c4ac8aa514ba247443b874486cf03dc0148027004a008c45188a5119a0d9c4618aeb15e6373c09c899512aa276451683430bd22b1c56b8dd3877e36d26e7cdd30c6a17243178ae30a02373a6c1c00302b200a401380231bbe37841c88399073a2b0c57988e513c21e543f287db0fc22bac5698ae715de2b8c2d287151b05378e5098a59953e29626f0c029004a008c09c8993132a257c4aa89e3145a0dc44588311063217a45638acf15ae37845798d391a962bea6f0c6611bb1377e31a812f1bb237766d68af29bb720f403a4dd9804e008c47388e3077e0f243ca8ac715860c4413783711baf328c4dd4dd594a6266a6e9cad70c9e2b8a6e8c7df11c5373631a8dcc9a3334644714dcf8cb22b4a6e6c8e31a32372e5698dc78cb22b8a68cc22b1a32371a6e4ca97133d37163e387e11b8a2baa6e3caeb0fca371611b8ac29a371f9468d4dad8cb62b8a094c6f5012901fe54c89a0800703dc094800300fe04046d64cd799ae11642268dc395f636f647b8ace99af2ae45588dbd15ee23c447988ef15be2b3c57d8329080224941c782ef19ad36f655c8ab11b7a2b3c47b88f915f62b7c491892510da335a6dec329083a0fea4fdc059000227ea6d6cacb03922b8c6d6845908aa113457d8acf12662bcc6de892f15ed370601480270046365447288e715ae1e54335826f15a62b0c28c84eb13c22baa6dfc8110f2e342a6dec3b3004e00944728279158e0c4c1a18795004e008c4ec8955137a09bc49a8ac31b771f8457742798766239455c8021085a0c8469383570916079c13c82c7061a1f4c1114dad9596009c01280231b762bcc1d98c8b07120e34563830f068627644aa89bd0912239417d827b1b5936ee5718db9926624f457d8cd115dd36c64958afa9b5f10b41d384849b5b09a45614dab8846)) (q (ReplayFast.packedGroup 6 0x1e543e387d307b72bac6d88ae687b325ec53a89fc800708ac3b9400180020404565800315e634e457d8ae308b236e219ec825120d04ae41e812988662422084c4eb0ed5016639188ba80032b6c0018af302520f6c565800115f611646cb400181ee04ac0018af315b604a41ed8acb0746016455b80250046000455788bd067a25544ca8139034a24cc084433d8052009c01289d9145a358c1a18acf061e22c46d3844d0bd20ebc1c78ad7158608ac19e83d887b7000c57983a30256009c012802311860c441a189d713b2257c4aa89e3132a2a3409c88df0256000c57988c30f2a2ae45588d3915f6365c21c845b08ba0dc404a822b144a0f6c5618ad31b2613f4575886f0f211d9641187588253000c5798129159603dc6d64109821207443b1c98b152e26aa19ec7a70f7a254a094c12b00062bcc563839d0ec62bec3b28af7085a242c351833d15c62bac56d8ab9156224f45108aef08b611740948d98867b10b44618029004a0cf446f8d6f151a2b9c4aa89b3145a255a4bfc3bb1a411d9649c8ae28ec7000c3b2458587761d8a19ec33d15860eec2c249539ab22baa441c323082e0d5a19ec237131d09e6040895312fd000e09580f7067a0404565800304f22b1c4cc8391110526665658279158e22ac0138025068627644ef895512b626f45098a330766369c6e08acf045623dc69d427999160eb46d384591b85000e19e812b00060e4413c8ac711070e7c56187438052009c4728df113c21e543ed8a1315d62b9c4aa87151b0109e607b833d02022b2c0018391024a2b8c645845915f6115c22a8321157224bc57b842d04f20d640c981d889eb10241ef436994c62a9c50840038046009409580f7067a040456580030766369c567836902721d0c56383b31b4e2b3c18988e50f2a009c01280230686275c4ec89df12be25544ad89ef137a284c5198dc11be608ac561838d04e610e427a83de8e870cf40808acb01ee04ac3a183b311ca1e5401180251b4e2b3c1b48139039204940138d8d1a4e0c84441845908aa08ac4af8afb04f2298c6fe8af7158609bc4e1895b142e351c57587c7125a2bba1b4c027004a26544cc895512b227644e08a151b0a0da24abc5ed15ad1d0e6af8aca86d722dc403433d825603dc56d836b14162b8c45588a90052009c01287430cc2199456b8ad30bd228b4519895512b6277c1a18ac7077e255c19e8cb715962bec6d38dbc8e8722ac6a889dd13be25644ad899b14661d0c56b436b95b604ac07b836b14171c343328ad315c60e44014802311ca1e545068ac7073e2b0c4f087e10fb6282c5754a0d872223943ca870d0cca2b4c3308ad715c604940148025004628342f68a2d12aa284c28e85a515de1f843e38ac31b6e0e645654a0d8d461adc4a28af694172bbc57385a51b62378c28e470d8722239a1b5cadb0256000c07b836b0cc219945718ad715a61c3421c89578e8628b4519895512b6277c19e8acb0766369c6458a0d159d1d0e55c8029004e009401085ed0d461adc57b890b120e100c2168431085e203c5638075068e20fc2f489dd15ce22b44ac8a5d0e850cf64ab88e5067a0efc5054957942626f4014802700461e546e2826f0a3a2b0c2d28dba8e1b2b8c3308ad70cca2b4c014802500461c344ab870f0bda28b4519895512b6284c4ef851d0f2a239419e83b3077e2b2c505c311158d255e01380250d461adc57b890b080610b420e8ac7159e0d1c18989db07be255c4f9470d805200940118139132a255451685ed0d461adc57b890b080610b46f4436b95b604ac07b8029004e009401185171abe2b1c565831119ae2bec464870d06da0dac56b834313b2277c4aa895b132a26f45098a3302722a942f68ad315c61c2c665851c86d7357c5658029004e008c2e4836b0c5e239c4718ad309c20f243ca8ac3141609ba66bc517158e357c56583110052009c0128cd715ae0d0c4ef895b146634cc2f48adf0b6a1bb43164cd78a2e2b1c6af8acb0622266c4ac89dd1aa11c3628b8ac71abe2b2c1888029004a008c4648dd91bbe354456b89d913be25544ad8995146604e42f6870d15c5266e47187950b9218bc27080290046270450a851915a6357c4cd8d19159527ee24c850a938b0c441a149bf875a23a2095cdcb025526860b9840092bb20dc03a4945885a242a095c12b1bb90f5e137836792ba2712097c823112d04ae56d812f0c6a145c5638d5f15960c44095836d1b0626f44aa89d91aa104ae31a80f7025e04ac1b38de11bb1016e54789be800b295c3a0400381ee056400280030202335c565400395b6000c5798ae312662bec65b8d968007016c0d5800513f626844a2898d155e00040848adb00060f5c45488a70052009c012839107320e545618ac70a2e239433086650f2a1f6c56b8ad315ce35fe6bd8d0c87af22ac4548029004a008c09c899512aa276451685e915ae19846a8405b9bba001407b81ab13f626844a28adb131a2abc0008109025e016c56383d71156009c012834313b225544de8dc715a60db44cd83d087af227c6e68d7e87a318d4471405b81ee001456d8dcf15d6371c569812f0c6a06ac4fd89a1128a263455780010212056402d843907ae3274567405b9a362b0c455889f046e0dc44f1895f13762a92002c003035603dc00281011596372c1e8805b15e536c601480271ac9) (ReplayFast.packedGroup 6 0x27aa253ce6d1176334c3918b7516c22d945b6863719b61b5435180a501462dc473d8b5d1cee3a045be88e1094d3a0635186d516c22d945b6863716ea2dc473d8b5d1cee336c05280a311a219dc73087e7078e129e244848b123e114c48284a69cff28e454f8a7e9cfb08dc5a64e7b919616dc27584b90c1e333c2f24e77814e028473b8e79894a127c2984e77814e02840438b0500ce2af428884dd0a6139ce7308b789cdf0c84732c7211175385644d889d10b620d45ba879916e1336e5b08b651cde2df431d8cdb0b6e1b5435180870106019c0318b6d0e021b4c7328b491c2a39cc5458a8d12be255451b8a2d1c3a393c5aa80d51bea2d4270ac0a501460e441ce8e149ce7230405380a50146237c3ca893d16f2226c44e891f120a121a732c63b118216dc05380a3014205540a783c7072203245a68e4f145628b44af8955146e2a3430788df09c21e543de8e649cdf239c66d8b6516c21b5435180a30142018c55e8391077e2d447378b49029e0ee41e680c901e62d545a6801b119e0c444718b6116ca029c0508087160a019c55e8e7316e21374103834313be256c5198e4f0c722d743e685110a5d39ce2db87d90f822d745ba863909d626ce4d98e4e9cdf0efc5a885b70c7a03547278e679456257c51b8e1d1ca135963ca84e1014e02842758b5d0fb214bc5b884ad040e359270ec8cf1ccd336e5b086d50d46020c5828b6d19b62df473788e71cee0ecc0904cdb96ca18dc07b85b7014e028c05088c119b6184c0648a371c3a257c5a88a2b151603542f28b49095a055c1e383911ce539de05180a100c62af473b810d077203cc0ab4e77814602840418b05024602dc1e581569ceb2e14738c865124539be05180a101062c147378e1d16fa36cc09083c502ad387607b8b650b6e029c05180a101062c14460863b0c2628dc4af8a2b151617942568e1d0242055c1c883c11ce538762568b650c7623047388327003604345a48e751c3a2d7425c8b7106b608745a683a51cd138765b288c1014e02840438b050a6e14bc3ca85111c3a237a73ac0a701420e441d48e7391be2d343ca87bd0a6e2d72738c0a30142020c582811d02460eac0ab4e6f81ee2d940418b05019202dc0918db316fa18ec66dc5b71182336a736c06700c61a1c3664e6b93362a2a734c7bd11bd399e08086129ccb14d45ae40bd80c62af405e80f29cab28ac467810112be28dc30944a99caa0d02253c907010e021403284a70951398e043808500ca248c4908909120e12a41f384a7855207d40fb84a7100912a604380671012201c34484a90a9d398605380a510aa397e41288989cbb12e42f24e5b8b6e179272cc8450ed5395e05280a1076e37f272ac99b13ad394e42289209ca30ecc5aa4e4f8b6e179a647c7991166323c6a64e4d84ae1e4a725c2570f1d39260808b489c23029405188cf118e2d547088b849c8f0eb419083569c8b13ac3b84e43887210fc243841d16b139061d3848a9c7f21143b64e3d896e1cf271dc4b109c6146271cc2370ee138de2dd85bd195138d61928327003d38ce3e388e49c6304dc6b3c9e3154e264a4cbcd67132d38be332866116ba12e45b049b5801626d44a1ca99128532d665a80809c5b04041ba436986d21452715c0a501460e5c70a4e2981a20d0267cc0d519f1389e1898b5892d325a40304e2588a6121a711c6350cca19c45b28b491c4316dc70fc0d50bcd38763e883a51699386e3d88e1989721cf2657cd7b0e7925064a08cae9c2f13ac3074e159c222d52709ca931b0e179a708c4590911383e06a83409c1b12e439e8d790bc934762e88d1c894f22ec2538de90d1a241a704c8a1040e3824705ccf10e7d382645280d5040e0e7c1a14e078936158426e4e0583ce0e041ad4e038b961a6a4a4ce011b2220ec4a44e01921624243648df89bff030408d4dfd84a20a3a6c8c4311b2137ce2b585670ead37c642f82550f1537be1d783869bd333d42a74de79242249422e8cfa9a33141c68c4de58ada135a6f1cc0f1bc319946184ddf8ada13726dccdb91bba2eac3d78c109bbb1eec3d68bb49bb7306c3da8c609b7336e462d4dc59b8220fc4208dc49bb32de449a8b849b9f1e54017803115aa1ea43da8dcd95da2ba46e5c7210eb5371e6e0883d1076371666380751b8710c44854dc1920e24242178cc69b7b0e7c02281389b7730f43308c2c9b7330543da8bb89b6f36dc60987b5176d36de3cd879d175536c62e886a10d2e18cc05f86c502e9331e3628cc69b5b116c43189269b3f21842d6889a9b2f11644924d95885a0d626c9c4ff0f1136163318d9e9b07214c3c44d818f921e2a6acc8c111be2b6c6ac4d6f832e15c46ed4d638616120a6acc63b1b29354618282909a8f083c69dc247051934e6124838a9a6729ec50a4d1990ba1e2266bc80f0ead332e12b838a996f13843c94adb9a5e2a32561c2cd00e92abe4ad8a5e954b0f144724a3b8e521e22512cd2f0bd928861c888e4941b2a9c54d49fd93fa2bca505c95f14c61dc24fec001157e282c56d83cb0052008c472879511ce18d43388a0d15a62b8c5168a3112aa25645098a5d13fa1472506c6350cde37ba505c001157e19a4473800107962afa4fec9531bc927be5538a5693832a3c51d49b3999e183a4cdcaa7146d26661e288e6931f0f144c5c66911cd255e6888a5692a7)))) (q (q (q (ReplayFast.packedGroup 6 0x24f45b64ee59dbe3b8e51b8b6c9dc30c9c45d4edf90aa2e1476d8edd9d8e2df276dc835014e029476cc7d311393b5e2e4862a9dab1c8410e87c50eb535ce5198d7306813b4e74083729d9f0e547674d29814a028c1df8d289da3006400e85da9d9f040446780d50622393c1b98ecb994628aa1b6c36d0ee539b61b98ced06e138ae1c88e2b1cda2d424bcc97901013b0e42a89269a7f0e741d18b551a7e2d4250dca97143614ea72fc865124128565b484a700c6019c5b686cd0da228543378b7d1d863b2a556c8451cbd28565b684a716923b345be866b0cc22d745b285bf0dae28545c288f51bb239dc5c288c70c6a029c0528b7509d6183c51f8a53155a397c5c280a7014a028c422891d104a10e444e88e1091139de4298e98942b19845b2866b16ba18d44908925108a21545bc85a51d9e39dc472886516ea232c275860f147a29ec50a8a690a361dac0228715169a1f6c5b84e77887219845b286351d6a114c5aa8b591c3a0c6451f8e771c913b3e3358b5d0f421eec5ba89e116993b365b684a71d8e3b2e5c2893d13722de2764c10116c9385605380a50f2a3852763c93316d93b0e3378ec29d8b211444c4ec392662df2760c835113129465298a509d7f172464c4ebd8a5e2d7275dc8b90a9a32b41fb86a09d730a9c2004eb7814602841e2866f1d5939264678391079639241b94eb5814a028c22c8eab8766122272cc0a50146122a708c0a7014a3aaa506c4631245129e75a8b81094e25665be893916d9255640788551131129e75a8b8112b225545b284a70d46029c05280a31cb2239c472866f0f2a2d245b6893b16f23844244848b0fc21f1c3e9891f08a611642018b4d16ea2dc444c8b5916aa0e6411b8715101e23cc18c8a0c9cb3256475a8b81014e029472c88e116da24ec5bc8eab90aa226a506c903141a3aaa75ac955094e021c04186bf0df539664aa8b651cb2233c7284e5991c61e541c8895916da24ec5bc83b30792145c1e587c70fbe1f4c5aa8b4d16a22d245ba8b5d16e20c4411b80450e2a081c72c826e99ef22cc1378cf714f925564aa8959970a25647438b809d67203c44c4eb190e62012757c32307f53ab607581569d4b11345ac4e87925e2db26bec0a3014204541dc815492b3129c04380830d7e1bfa4aac4a71d4a25644aa8b5516f22db44af8a178cc2357a4aac8c3119a2df45ba866112aa238c3e78b4c92b33a945bc806300ce1bb43688b6d094e25644afc93d16f9256e21c837092b317240438b0500c62af433088e711c625645a683cd0fca1f6c1e183b70f9e256c31789fb0a16180400d80ee92b7020c5828067157a046c00d80b709b218024acc66111c61e54473839116f22db42e48063157a25545ba895916e21f6428b8b5d16a216941d983cb16aa2d2411b83110cb201144ad826f03f6285c4af8a111d59285e5ba8087160a278c75583750e2603dc317882b13f61d724adc9bb1386257c4ad89e3142e0dd428d80f71af925665ba826311c61e5447387330fd2256428b8b51040e3a1c49189ef8e2a0e441d9846f16aa242411b8311101e3aac4f78ea09d0f2d441c880a50146247c1d9848716aa100c188833e9cb333dc7554a638806203c48449598f2a256428b8b5093b310e4491495993ba256452e89d712be298c38a80a70142081c7508741101e12b42978e6309c239624aac66111c61e54473839116f22db42e48063157a3a4c3e08b5d16e216941d9851707962d545a88b49040e0c4432c80451d0e27644aa8a131d5b147428d84ad09c2180431780b701dd3a1e05280a300ce2af419f8343080603242438601123e136424d8cd3003a3a1a751c0c91d453aae4f18a6306e21db421c8ea9908a248a753c0e506b93a9603180670dda39843684ea3895a1802750c2071a153a5e4f789e29c471e541c887e10fa60ecc5a68b7116aa081c11b833f1a261db2253c06700c6129c71186ed0d99388e71184a716c2029c0528b8516da3a5c5bc88251d161e54499889916fa214c3ef87e10fa62dd44848b5d169a2dc4201841d085a1c545ac8b5106263a341c8839f11ce19a45a44e9f840e1d0274ec7ff08013a6e05380a511353a6605380a50f8e226a74bcb85126a2db274ac7c110e5348e69180809d27029c05085010f9a199429a4e9181aa0d0a747c2370ed9279e54789e694cf2a3c5334e8d840e0cfc6788d0c9d17029c05288251139384e32a80d51c26237a744c72910093a162168e83904a2422736c0a501460e446944d3f814a028c69f4e2380ce018c36944a7810e020c253870099b724ac5be44a780ce018c25386d2946f24f45bc44a78106021c37d868916da336c73686d5094e28dc5be893d1ce528de5b08b6516da18dc2db86a3014602840418b0500c62af47118a3700320c9419580f316a22d54091814d16923a0c33a4a3791ca22dc5b286370b6e1a8c5828abd146e2dc4743886516ea39ec5ae85250ce214ac2558b491d0a007a743c8b7010a0194491880d07e20aa251bc795116e2d9405280a3010e2c140328abd0f821f643e98b750a1e2d745bc88cb09d616943078a3712be284428a84ad0956007c2458327120a3332711c3cb1c45399e0328abd03d60882711cb6116ca2db431b8b490cea388c1df8b509c4716dc7338e229d0b16dc193832d16a22d54741ce551c453a0651f8e7794a6) (ReplayFast.packedGroup 6 0x3cd65f088c717e13cce5ed88cf17ed3cc646088c317c13cbe63488c718693cb612b838e9e57172c35f890b1c063ca634b82d1031e33d403a4e4b8e5a392a793c1010c8e1852792c6c90d8e01d2791c6371cb53c861ad8357033203c278fc45702220e22681cd031e3b00c43ad4f1b8ad616c2706c7151c193c663f08d5a94ff29fc4594ce9846e33a26c5c0411b153c2e41288551e16242278bc86308ca248a78ac6f519e50c06180886311353c4e01680310c01397632585b91cb93c463328dd09e17398449089230dea1bdc7854f0f86260c445ed4f0d8b9219842ff4f0b88b610bc2188471012a2ad46fc8075120e3c262b488989e0f11ac778c6f712493ba61038e7f1d413b3e59e80949d7f07043194ebb831e1a7a745c26704dd25d654b89749cff33c419f4e73988e19ac60649578ed6255c39e4db1805a06646fc4d65916639fc3074a7b805a00c430144a793222e040978b7d094e2dd453d8b85126e248466dc85b16f129ee4c88b81025e336a4c8c12f14f62db24bdc081020e25ec53a899094f72df4499893d1ce62e12534c313067d28ce2f28d790e8128b6231838e825f3a2c5bc812f16ea3ba4767877906de3afc35f8b6d094e1a8c5168d2916a128b65b887970e2a2d842db86371196028c050808300c62af40338a33170a24946d88d651d761dac5328a69153e29ec5168a3d0bce185406480d51de1359626e8e070036127c2eb86a111762abe1f9817494671e5c38a85b70c6e029c05086dd108e39ec5ae8ef509c23aec29a84ad0fca17945a68a33155e359277ac8cb1de93bf6779860e9dd33a2c5b68dd91d9e3afc253882b1dd13b3e7458b790ef20dbc75f86bf16c216dc5b68637025e2dd446584a70d463bf44928db1087234a475a845316a22d545ac83131d9e2d2433883cb16ba23942d284eb1dfe1e845b887db169a08dc1c987731e03330c1b84eff8f2e12e428a8d6b0bc93bf65b68dd91d173afc730836f1d7e1afc5b08edb16e21de45b68637025e2dd43518b851d161b743ef8e7b16b93bbe55089029dd70c446724ecd8fbe3bba75eccab16d93aee05380a109c213ac75e4e358f2e1cf26d8c845108e24845c24a5d90462272097c4a71cbe04bc5b68a5d1d1637623c1cabd160a38d2097c12f16da2974394836f0ef2129c031806717021b4c2e588bb0f0635543948607160a021c284878910a61ff649d8b788f071ca403280670a9a1a8477e83f71d7633f4421412f94ba04bc5b6872906de02140328abd160a36c45c0882b0eb23c1c394878b0ffa1e0a6d8ca5d025e34f65bc893b16d904be05380a510a604ba65ec66b1a7928be5478a2e99730fdc45d4cab92762e0252ec7c7094e3c245b64a5b9af21cf24f1c32911751ff60f38cb88fef2a3c52d477986de129c0418abd160a2d942e88ecd16fa3afc77586690ef218cc3fb88bb1b6237fa3fbc4a706de2d942e88ebf1d9a2df43bc86330e522dd445b871301ee3bac3328b5d0cd22d2431a86bf16c22af458286a319561c8c08b80bf016e2dc45aa86a11c5e1e6c78088cd0ffa1fdc4f18d0d03f629745a8831101aa0e541b98ecb0bd929762538ecd16fa3bac5b680a7014a0d6c470889d124237624f1ca5714ba2a9c53d89e3146217b42f280d511622d441b983911b291de65b28ecd16fa3bac3328b05010e1de425287290a151de675f836f16ca17442538085157a2c1404388bb0ef21a8477e83f307ee32f477f8505101a32b441288728ef3129c5b28ebf1d9a2df4775866516da2c1404384a10a161de4784ce5f1bb13c1e4328dd89dd7129c1b78b651d9a2df475f8b6d0ba218ac3168083160a021c47388e31dd6376469287df0a160ecc1e5801b02353bae47385d10c5a020c582892512420dfc1e5846f1bfe24243f888ba9d7f129c5c08b6d127624bc5bc89b917093a7e38a879d1d3d3a6e32f8ebe93db280c4f6478391762014403854d03ea3baa3bcc36f0ba202140328abd160a14143bc88bb197a2094429880703ea0aa23bcc7790f063a6a782c93917013c0e40184009e0322dc1b78abd160a10e47808b85087e2d6420e83fb02e632aa780c4391dff129c4924efd8106018c77dc0c502e9352655e8b051a9136c62e88633022e0ca41958db10a9a007a77cc3211175386638a88111c313bde25c85ec942b0f1c240436f96da0dbc5be8a15146d3bd6307876b1de732ec51e4eef814e028458280870a6a14dc26285109c4724cc5c24a1586de2df47798b6d126627be7308b8486df3bcc1b78a15094e388c5c288e30f2a2484473892516e221945ba8eb51a520f245aa8b51169a23344f74e518f2a1f847774e23942a3bcc5b6893516f234945ba88c5155a388a721c0a5014610e47218e510911388e7798d2916a20dbc5b88a15014e02945ba8715104a242444e8403083a2d641898e2311cd2ab605380a51559390e05280a31c853bce03180670da13bc607b814f16913b7e05380a5101e214c44b436f80c6019c1b786d09d831f043c54d3d8fb234f21b7c36f16fa3b7c5b68ec1146d34f605380a11a793b0605380a51d810dbe76f836e9ddf39f43b64eed89d63b962d2851486df02140328abd010e019c4158723100e20142a7801d09360aa41b78ccc9dbf28542538085010e3b7c7728b7d10563ba469588729dd732f41544ee99212239c23789249dcf)) (q (ReplayFast.packedGroup 6 0x30e43218b9e96732f345e4864117a92cd60388174966300bc016835e965b010c02087929653290c3b8860d8c1a0dd2592c80515f2210a570c1e915c12c861038d16963b039458cc35b06b20b341114b1589b217f2588c66b161b1f344744b098a9a12aa582c66b16071f644744af9900a0b144064ae18582088255ac2051a152ac63ce8ee8954f18e473d401f95e2007a54fcadd153d2a6656c8a98952f2b3454b4a8f95f22a3a544cae515112a1e57a8a86950b2bf45424a8395aa2a0a540cac9150129fe5608a7e94fb2bb453e4a7595d229d252acac514a9294e5688a5294972b845254095957a0252524cabd1491291655d8a44807b00ac01e4033956600ca500c021140101460158050809b00ac026404f8056013a023c099008d012604c8048808f00d40234049806a012204acab50129005e00b8094802b005404a40138026025200fcb39003d2a7e592801e95332c8400f4a97962a007a547cb41003d2a26596801e950f2cf400f4a85968a007a541cb1d003d2a06588801e94ff2c2400f4a7d966a007a53acb31003d2956586801e94a72c6400f4a4b9652007a524cb05003d2916581801e8117022c00f40898112007a021c043003d0106020801e807b00f400f40338066007a500cab1003d0236046801e807f00fc00f406194020182005ca01001502065258080929f292c4a7495194ea25424a5ca751295274e53a89d292cf29d44b349479512251a4c3ca89130d25965448964943b2a6450e49c9953227224e3ca97138d2606547898094872a7c53f40b5953e02d251fca9f148927c654f89f092fb2a9c4be496f954e25ba501caa7148527d650189f4933b280c4ce49a994a629224d3ca53147d22ce54388b293072a144594981950222ca4beca7d116525ce54188b28e3f295438f41b1935206c20c4c9a7031102d64c180b492df260405a408192fa0202030c97300c125b64b6806092a325bc030400b92a2002a4a7c94f0015252e4a5800a928f251c0054d018e623402736c8cd1cd91d0e1e487429a2b233468a43d9908e0f6279fc8cb1e7d3a363da8e8c9ca3233472849578e2a255a706c79b1c1933b601b8cec992b00e464a4d6f814635ba70cc7a11c31384e1d18e129bcf010c6f3420b804e082a793c8cf1e4d3b363358ecc9c0b0cac7024f65879a3d9279dc7971e753cb61958f2c9e3f0ec478f4dab864636aa750c79d1d4137c63968df09ab318ec6ac42fd813a0bf267ec72919f9073e04d81ce83a3026c0e840db804a036a083c037020d090601c8240847f00e411f424580720912278c03b09e113ce01d84f2897f00a425f44bd805212f2260c029098133fe3968cfe808f008c02345a7813e169a024c0230091036601280d89e931f647a44f5b877e220a7aac3bb1eb53c6e0538f1a9afb19a46be49fb808627ea6f2c0311bc9395e3e78e569bbf00c46ef4dff807e37fa288c0430a21142602185088a1b010c286450f8086143a285c0430a15136e01884da80a300f402845b1814e16c22d9c0a70b6503be01680ee81e300b407840f3805a03ca186c0a50619013601e804c809f00f402741d98146076267dc04319f5046e01f811a823b00fc08e4121807e048208fc03f023d097e020825e84b7010412d4123807e048a26bc03109ad03d601680f4845300bc11442618082098212ec04104b9137601884dc89b300c426c44df8062137a113c02f044d088e0178222844b00bc1124221805e0882703c0a31ea926c60188e06927f1f6c474420b8e2a1c6c38e800b041624fc54b89b09f67192470e4fb1809605527d7c54b0d2d3eb62a5880a9f4716a42974f778a0e1e4a7a9cf7708a630b47a983c9109230a27a9cfa31eee114c6168c2112663d4c6144fab87923d4a7d4c1d709153e9e2cc858b11353e9644a858d11393e8e7bb8453185a3e867ba8c269f3f152c394886710093e761e48f509f3706e44924f99898e372a7cbc04b02ad276e54789da8317062c2424f958dba3dea7c6c19107f53dde7bb8c2910923e327c9c5bf183935be4848d6f12153e46413882900e93e3e14f83f892eb25d40404f8d984230b47bb8c29127a33446134f8b8ada1d72172c2e505c60dc27c4c0d108220d020c2c185068125c60308a4b12e13e1e37185bf0c1d3e16456873c9efb1a9c60f4f7796c22b641e48f7718563df47c1cc2d1f0324bc6104f7d8792248c7be8855184d3dfe0dc84889efb2b645b08f77185624ec6104f7b8622233c080839506ea3a0430b4f79882a28e27bbc41d1212242c2418485059615c40cb807493a31c5461149439286002a4b5c06112d627421b5c36b07f13dd649a8c209ee710744844f718fca23927b2c7e51ec93dbe025814c9edb21943c54f6b83e207bc1fc4f698e461d627b3c10117213d9633888e89ec70b041fc4f6190ca24a2424c933184108ee466823b0e3a1db21ecc849109602041ec84489ebf0a9c1fc4f5d83f60cfa7adc21d11053d6637689289eaf174445d4f558366062c0ec4f3f9e7e1daa7a9c7e111c93d463ed88e49e9f24b46154f4d926a309a7a5c7e51e9319944754f4784f612227a2c7e511d53d0e2a484aa9e8316fc60f4f3f915a185279ec4d10ead257620083f9031e32fa41cc83912b9282654b8a089e771c5446288470ed93ce612883869e6f0c6421f83de9e6b3cd446488cf1879) (ReplayFast.packedGroup 6 0x2e4077511f831a180a81fc03b006a40fc58d4ca5994a402a0c2c313030944763e1899e830b101c0c25083a106324288dc4e10a3544660fe83429c530c4c2038e28a22f32ec3b944418886110464851158b3e139c28d5113903a2ad2829c31920a544462af85b0a21f2d440098017002a2a027bec6411879288e35b8f7c80c314ec511806115fe002a886c57f092e324a885c1ab0162058a0d3c1af034e04da884c7150f3a1d0216fc2df052d441e00a8a54a20b005454342af83be0abc14b40ab8156170c30951038fa634b2880c0c91e1900060128023000204d287fcb1f20822c1a87ec4d30ebd43ee08a8152a1f3277c6ea8134a1ef134c2fe50f594d228240fe8ca8a1e7170c0588612a1e3035c1a250ef8ba219a483850ed8b7a033c2f350eb997625ca874c7151d19439e47387d90ce943965e9884717a1438e35190e18806242a86fc90b1212210466350dd8972146286dc7c9133d436638c8717128542f636e909a8e17277c6ea8d8713ba34cc67380d50c9e011425c90bd1b7a1c2c28e50d78e42412c2828d02a1ab07bc15450d3808e09ba859c671216543462db8c3ca19f35cc72750cd9486284c532851b04ca1dc2865c97d14ae1cfa864c6692085431e195832d1509430e08a90c2a18b174486082570c661bac84950c38cce140431750c184ae141c84950bf8132027413950bd89721ed42f288ad1a1942ee16d82e304d542e624a8a429afb2d545a48d7d16c942de5668ac115aa42d63388d5ea15f12e43a250ad8cca40f2843d0a5210e42bc6504ef79212241c856842f0d46277c6638d87001a003c0088add159a0ecc47386350cd219945608a8301aa3bda859c7d911c542c63348ac0a15f1b146e150ad9212241c201842f025e0d0466390ab81aa42a656e898b1581429e5cc8c3313170f2c4c550a590562ba2851c82b120d4286338903ca13f199429b509d8fa6239284dc5b70c2542662db8980a12f0c4c20380d7068142560dc8486a127005c0098040a1171c84411908aa1231c8c417875ca11f011428e508d8e42422e3df8758a11320ac630508790562dc281cc2070e893ca648589071e521a6a795d0210d861b1481c4ebb8d7e241c41586bf1216241c16885cb14f63cac75d819900ea33d434f80b91fc13aee16885cb0d7e29ec2ff86030cd615bc26c807509363aea842c82b0eb9420e35c86b5196542061d08a09862628222efc343115a177c3a0420383fa080c71b507f99e20d0a83ec4b9145e17926bbc0d51aee387a83dc5bb0b7a25020a8c11502a1387e3278e1ea0f3171c4a34a718d923282410c82100c229c283bcb73166632d283ac2071d47296414a87411d460d0a839c5c90cc641c608a862ca0df1714521506d846a08c4649506b8eb61d5c1678220a0d320d444950679be616c2832c115071128262028203067d28165048a04a0c320ac8308f25120d418e1d98bdca0c321043918909059a0b0c3ae8807101613342c98de8a0bf1c8c415890712121d5c2b6905d833a1b3282dc25b003a079c6815059a0b2308431c8c0ea0b318dc31f8c08a0af13ac77a48ed879623b282ac39319c5414e21f8372a0a3165c284504f9c3a2faa826cad516ba40ea825c7210f821e22824c5cd099a12aa823c7950e7d411633790438772239a811c15f1951405e80b9022a08319bc816503f8b4a146a81ec7cd11c540ee81086c90d8e40e665090379b222422815ca3f0d0240ac33f5035989a30cc36b8c4096d32da400b8013002a292a819c4bf0016281a50dca1b140940c638a8865188540be1898a42a05b0f2c473502b8c1e184c50781ab1486058418a8947134540a61dc88e4a04f287c29d4a0f8e2a1c64507502591ee23e462550238af6283c29d87b5096e15543a25021920e242c2188ca0a03f0cac12e501d94862aa23b1ccf5095615bc2b68906834b06940ad815f039e1d8c0834a0f807615ec279800b141d406e35a84bb0bc9406629d9017928e287a80acbcb0dae2f22809cc21183e1b5c60e5011a0220e6c1d08bc0a0232e941cb8ba6a01f23dc47a8bf8a01b40348078c3f0dc630c2807c6d90dba30ba806cc57187a1b5c625500b86320dc214cc2991011402630084990c5d401e62986a7188d401637a86f7002d400e2c585950a6940067f284a50c5d2576153895c9fff03b421583589ffb040430b4ffb9ff62e9c1d28b8a9ff70e741cd8b869ff30e9402282729fef31843d98bbe9feb06e40ec4ff389aa1d727f8c2f305ee07e27f7c2550f253fb67c888049fd7024c2c88fe9901a2be41544fe78b2a16442554fe5808600fc3174fe38c8e38727f0c1bf02e93c760178f1c9fbf1694022851a9c7331845df8c6917e21c544668e389fbb023c3804fdb805e00b41ad4fd98e621bf619288ba8df31bf404886f89faf023404487009fab23cc4778c069fa7173439788ba9fa3070c08e4fcf915222ac3098fcd9d020dd2774c4c50a5d2cf67748b3c9f97070c0914fc98e561e223dcc7af0f7231727e3c35906be0c941114051814201427e2c00d001e0cca7e1cbe716422f02774cee9186219245cb4fc18e5e1cc400f4fbf9f763ef636885fc9f7718040cd85fc9f730c9c2e788ba9f6f045c1c44fb591e223cc5fc4ee98c82196c5c94e7b9512190454f4b4594961a9c5444b41893613245924b1d80320c9c58e4b3d98a6))) (q (q (ReplayFast.packedGroup 6 0x2abe5728add0022003c0068aaf0daa1b7457e89b9240531de2298924955f2b7457283e500d201b447d86d111721b4c789866b00220034007866f14fe485c56a8c7715d218d45578a7d09d61e6c38a88cb005600bc6968acd1ffa28f465d8771045608dc56283c905192abe557920ca4373dec5664aaf917222dc0348011001a21943c4850901221bc42c78929155e1a8290bcc770022003c00692170f8e480a90bc011001e003490787e9242e483290cc77101fe41b290bc9b90de21bcc90ac0952423218c904c45b124531de45b80310022003c006802f0eb629ee3e9920287cb2b9456e88b90022003c0068a7b15b231dc54783e524122ba48819202a413003c006801106422a0435b86370b6e34b43ca921114aa081c9048ad5097228cc2f2871514622bb467387c72072484e408801ea4230044007800d241f1f8490151fd8022003c00687c70fc21f7c53e8a5521d22b52866c4bb096632a21f2cadd159a233c45c8a7b15b20034007801118ee2a3c57286b70c6e47f420183e515920efc472920915aa4334550920b241b24bc57e50cd861e16dc35b832315a223cc9048ad50f2a18dc45b80310022003c006802f120624ec4078af10eba3c643e38ae914aa29f425c84eb0e2a2a9c51987052199482e3ca88cf0b6e0044007800d145e270453385e509722ba43e087db14fa29542758e17046e1b547298772a4130044007800d240f1f7c901c93b003d0f9657288b914f62b64006800f002231dc54791fd159a1adc56e833506660f944978afd124a480c36a83cb224a29fa901cacd117229ec56c8ae515ba00b4015800d124a248c36a8fcb0b324494560814d03aa47fe4368094a3fb2b3435b8add005a00ac008800f001a47ec5408333125e2bf4229892512461b547e58599224a2b041e5814d090607541768094a3f70efc59851258c6e16dc70e8ccf1c3d31de8fd88b914f6003c006801123fa2bf45728d2d1abe31dc33a90b78fbe41f649a801e98ef241c4078d5f076647f457e832915a223dc45c8a7b15b2003c006801106c22b9456e86dd0c6e16dc45b8abd00d601a403681250ce242dc8ff8c7724061a6c52586a520fa4294706920715da142404a88692249481e049800f1c1a2bb4902c8671fd141f60068011001e292c29c867f1056291c83e8ae8a40722e437c87012403164434f51ff805a00ac0ea8111029947f645c8a7b120e47ec6cb83b308b234b46af8923110e16648fe91ff0222050404a82ed091147fe016802b071a053417b81d5012947f61d9806b00d200347e88ff50cea0e3424487e505ee0c328fdc90b23f3003c006842d083a0cca8fbc86d124547d645c86611e2547ce7e2842d166147c655e8011001e0034467810106e627ac4d38e1d213616fc54c8ebb149547be4328aeca3db0f1421691eb9662242c0978cc69c2f232c70b51e9905e20b403a51e7846e1c6c1ba8103128d4796465861523c73bcc3b8514389d6191c0228f272286146a8f0c4a30b1214428efc4ed09de324a8eec433086a01d2687c909120e10cc21a8d0e958724244838759033a2b0a8edca4314ca1dc28ecc9ed1165475e75d86bf1216241c21284270ade01d28eac5b923a71a9470f51658b6e18f48b251d18b6e18f406a8d730bd1473e24c8510a39b29943b651cb8c7a388266accd513c947261fd82c30801471e3008c2ca38b0c443cb87151d4208dc52b8d1119461db41ba8371035e0f628cbc713116a465c39e51c3915e0cfa8e0c3ad07562cf28dfc90d11f22fea8dec4b90b7245ee8bd873ca37723cc8dcc90d17f546de5b6801500262a22653c201194d46d630388cb0ee208ac1c3838b08d604726c1c7291b0546ce38c8315148546c61d68386a35f10243568d75868235d42f351ad877a220a8d5c6f510de24a28d4c1bb02350b861b982e106e9469e2e084e30c29469612883b70519468e06583170681355e2ff8601033a355a684cfff1a11468602585329fd322dc7f4519f802a005c01f519d83f6345a8cdc30904414666317859513f5465e25685fca32b027c04c851d16b5464e2dc8680a3231cfc2ad8740a31f0c2444c518d8c76426a8c5c7ab176927f6012802313fa358487c8abea3132674520518785920c320a8c3b102a146166c38982a3071c6c52151818a3e126426c517f880629a28becd750bd145ee6738972a2f300d401c8b2f22ef081c13747b7907e1eda8bad0bf040e2dba8b8c72322e145ce2e485fea2e300bc0189084a2df00ec01b8614a2db2584023516b84e609bc16b82fca1e30c4c20390f0a2d312ec40990388e3f002c38f511d8e4244728b3c6ab0bc9459606a85e8a2c718fc27591618ed622b430751238656448a8afc2db05c609c28aec2372015456e38e82310ed9456624d91578ac213624b2c96512d945568a18514a2a716e42f2515189c645128a7c8b50c050b6616c8270a29b172c35f85fea29719c458151498ac21a7a8a3c7590eba1f6426b4e0f873e383a8a2c5c10c1d450e4cd8a10a28316dc3074b0d8ce22c3264cc665193144fe2c485b2a27b3f8434f513b8cd643da89ccf0d2242380a895d12b0d2d44de4118756a26b1d74899cae1101544be2ec832d11751aa6354912ea263165437f512f82b61a02896c0450a3144ae0df869ea2530cac893c7311175449612c8792a247094c1c35121831a) (ReplayFast.packedGroup 6 0x2b64303830f15762acc01084b92152035432991f9072a0e7c54b8ac50fc21f3c572801f14fa1c5490586a30d721ad4483890b101e100c39e8a5f14c2361c4a685e9068a16f42dd8ca6a417169432985ed146234bc6998a4d0a3a04c438889350daa365c57e51f994422b5400191f515b2181c854865301aa12e43ca800d001e00444808a8f061e2af4034806d20fe45f41038ac50f9e29f438a873d101e241c48486cd23f20d8477b517d897234341a188ad22f947f6008800f001a1f1c3f08a7d1d3e2952858caf1216e100c74150aba162239a83fc30f14be29846c3894d0682438c2f64e7f8cd229ee1e688e694430034007801112022a3c00186650fb21f943e688e715d2295453e820714422984750880f12120ecc8fc4a218722000c8fa8ad90c0e0c3c53d4901800647d456c8607061e0044007800d14421e54905890115061f643f287cd0fbe2ba452a8a7d003e081c4088d0b14c229ee4a690ab0685240600191f515b229ec57484b92446482c51087950c0e0c3c008800f001a239c73f90a9079203543298a552436081c480907f0e8939fe00191f515b229ec57484b9241628843ca830f0022003c00691fd003e204491287cf14aa081c73f9038a44b0044007800d003e000c8fa8ad914f62ba425c8513144229f43f48e19079a297c53f8d8701aa489253dcae50022003c0068a7b1441488e9058a21000647d456c830f0022003c00686350cca19a456a8a7f15ca035435b921b14f62ba2910c9230dee1bd422d8094a4370044007800d097217b45188a3519ce25341a18207158a1f843e7801f1c3229f2905d20b0e1943ee016802b21f5483e496801ea41728840018011001e00343348a7f15ca0e7c9078ac4944328840018d53116e3c74574800323ea2b6456a84b9241627744ef8ce71b0e486c9108ac5244a23a431a9222a44b000c8fa8ad90022003c00683cd14fe194c911c5ed0d6e2b92910c8b71e3a2ba400191f515b22b5425c800f04c6081c6e7903922121d04407881115da22b457885e910a618d4403878b11d20bbc1bc825aa437000c8fa921b15b1487638b87191951482e00191f515b2482c90dc0d51582483633488eca41722dc78e8ae9061e00ac008800f001a00bc1a18207158a0f241488ae50616480a8c4d189026943e687c8342a16f1f4c8fe8ae89c5b1e24557c78f10d2096a254c5b70c7a03542548e1c87cb233c67240039c5a239c7168add00062bf4572800d001e00445578a8f07ca1a8c85b907d15b2483445b88e524161f7c574921f15a942de31a8e2d00062bf456e8ae5001a003c0088aaf151e48341f286a30d7e19ac5258ad511ea16fc85b8a7d09d6385c51c8a3f0cfe14e449a8af111ca22dc3ca87d315d21c5477a884523db209440250b78022003c006921d11c938b656e800315fa231c572800d001e00445578a8f241a0f9418788b9116e42dc35f8f130cd619bc525863511c22b5453f88f50b7e3c741df8ae91502488451c8a41148627b438a8aed1c5a138428488670f1608ac1bc921a9c5b23841c8830f116e1e3c8f6822b1c5a2b32910c6350022003c0068e1d1c2e183c54b8aed09c247b289fc533227e14da85bcae515b216dc1c8920d0d460c3c45b8011001e00341e58a7f216e238478e8ae924420efc54083331aee0edc1038a54a4430044007800d06460ca45409125159942de5728ad9241a22dc008800f001a238c9058ae9243e42dc541521f8022003c0068aa715da48763e3907ca4170044036802f0e6642948a351fb95d220ac8a351eb8972081c519400395ba2b94006800f00222abc547920d07ca1a8c001832306522a0456691eb23f62b6489283cb158147ee8f5839115ba000c1948acd119e0f94006800f00222abc54791fb15ca483418788b9116e1afc789866b0cde292c31a88e115aa29fc2df8f1d020238745748a4113da0dd41b9822b0872248c42285990a121e3c53e84eb0e2a1e6c77a51eb95ba000c1948acd119e0f94006800f00222abc54791fb06462a04572920d061e239447387950c6a47ac53e920b0d7e19ac3378a4b15aa29fc2df84eb1c2e0e540808f7b148208dc4f68ac506e63d4421c8ae912461c544228ef4a41701a403686cd0de21bcc345809508ca248c20e91f385e60ff28f5c00d001e00445578a8f11ce18d44728add07ca47ec00183291f962b341918a8115ca4834351830f005a00ac3e387cd0f9e007c56a8a550b4a47ac56c86752416053452781c90e2147ae1c98635119e0044007800d0d7e19bc5258a7f0b7e040470e8a4113da0dcc21c8e70800747ac4918865000547b645b837911c21e3a001c00d001e00445578a8f23d6248c4228add07ca47ec572920d061e22e4034806d14fa232c8f686f30386292c36685bf1e2619ac31a866f15aa29fc70b8a4113da000c5668fc523e604041c883c306ea47fe11b8a54800718d456a8e17147a32ec27588cb23fe23941c68795000547fe56a84eb0c6a22dc008800f001a0edc4708a551e3a373c57487151de947b6008800d001e2abc54791fb23d6248c2cc91fea3d72b741f2800d001e00445578a8f23f62b94906830f00d610e40e2921d012a1bec23486bf159a3f148fc8ad923da47ac31b8a7f072247c290ec91f116e003c7f5521790d60252906c6d50dba2bf48fdc92508a611647e291f923f5)) (q (ReplayFast.packedGroup 6 0x16dc54f866515aa078c4f28d2f0bda12d425c820315d23e7456241e38b7a16ec18c8abb156600841b9837103ba41ec4a5894f12d226944e684b5221617b4515853d07c60b74157405fa3de003c0068011149623dc21f83191192000c4eb89df194614f46c3837306e2040407c8a9f0cca174456a88bb0e2625f402f840312161a8c2f684b92465017e2dd88f7156600841ef83dd03c60b744a5894f134a2734885805f052d2b2614a8b208ed308ec23bcafd125e2b9211dcacd000601ac0168011001e0034017823b23f211dc547876908a6116c22e82a9012a2d145648ed386b611bc1ae4b45801a004400786f114961bd456e85bf119e2d142c88ad111e60c642048feb10121c4c40789811ddd1da611d89228bdf27b41ba44778476248c8fc800d047648847e58acd08ee490457a800f002249145408395158249249218ac513c20e44015802f08b6098423c828688ef2b3411d91f924422b74467800d1f961b54008800f248a2a0418891f1150e1da42da89230872116c22e80950de2176c73d847714fe04047698e1c88ef00b40159217121617bc0a98477029d485e016802b08e611bc0a651f1801e0034008924515020c449108add0daa01a403689230872114c22d845d012a1bc457287911582410492486cd08e6242a3c8c64323e11da656691f904762764007800d0022491454088c306221b5400188bb12461c4c229845b08ba2b4404a86f50b2a1bc456e8a4b1cf623e42df88b3148635944f68a8d06e2237c11587950ed21e4457651f9847624828d7c5b9235d47be31b864f21513bc6082861284772b3490b923d04762b24008800f001a48d45438ae50022003c006924512722a3a6e6cca306e908ee008800f001a485c22e823b1de22a7a11dc011001e00345669217247a48d4543808f005600bc11d87951b9a2bc442d8a7d04c21e9c562830b051537363ca8031005e1eac3cf8dcc8477003c008800d246a2a1c30383970622230c22e806900da08ec8f791f90cf21b328fcc00f002200343038e7b11be2a2c00191f9151e241c485841d15a21fcc9258a4b11f225f438988baa4971bcc34b51ef88ba004400685db0cf31bcc492423b8022003c0069235150e230c1cb86071cf6237c545899b15ca0684422802d005619e42e58a4b0dae3ecc3098ac101ee07540a7823b15da216c8b1c93d003d19e64228f1323de08ee008800f001a2a1c46183970c0e39ec46f8a8b13362a4465d8ae51576008411d8679158219b456a916309d61b6c30a876b0ee61c6c676467995263754545899b1946003c008800d150e181c73d8ae5072e0c444618abb1566008409281011c3a19e417083750c2a1b6c289823723be25d40658961009204d291ac45d0022003c00689250daa1bdc0e181b915ca2b749248a7f0c86387451e8a41197627b408088cf108a00ac008800f001a00bc91f8a8106220e541ba822b24962b144f08f9d07920a3453e8ae90f2a1f9491a876b09d62b52925c23723dd4926016802b079605328d7c0d5235d48fe001802d005e48fa91ed217247a491e22e8924a47b0044007800d0de61bdc91e521790da485a922c003005a00bc216835ca483000c1c883972481490e0018391072649067ed8ac8a47f0efc1ad523d949616fc56e4901882e0fe2001c00f002200340018a871202007c91dc93d15c948e6176830ca46f18ec7274187830e060c72752358e2a47ba919c3d515d148c61f582a8a45721c404a51fb849a11541c64fc5854a201a480c011001e00349158afd12023f1419083bd159a29fc42a892112461b540e2843908b647ec04a86f5153d3f169158fc515f948be42990daa45334bc52187350bc924060078011001a24049148afc920324047e2ccd108a611647e2522d88b226da915c011001e0034914c003244f2a1c4998ae4a44b00ac0179224a42b07140df83fc966307040a6490192022bf4008800f001a000c5439215166148961858290a42b10b44958a8e920324044dc91f58dea1bdc90a490193722b744808321159a2cc4016802b001a1b547e591f523f62b040a684732447248c90ec86310c202528fdc011001e00340018a8711860c3c45c8031005a04041ce837313d6269c7d9918d0b7e2a6452586030d7e2a3c8fcc93915c947d636a8add0022003c0068003150e230c187802d00561bcc0dc8e7b149605342df8a7f1c3a04041ce8ed292030c84566832315a210e421f8cd115f9000e001890115920c8c1908ad1159a48748fa8439087e2bf4491892510c6218437b8094a3eb48748fd890115920c84566832315a2000c8fa8ad90022003c00688e511ce3c4478c87950fa61f1c31a866915aa29545748a7d14fe0e648fc521d92022b248fd8b310022003c006801f085a486e547920b92762b928fdc901077e2b228fcc045097241fe38a8237119a402c4f289e914b221ec6998cbb0e7a09c428e876d101e3b1617d859d1d893c761038abb156600848b4921d1a19288638b871912811c2e103870b068524060018a2111c60044006800f0cd229fc47291f515b222dc78e8ae90c6a19941c880d512022a3c56a84b920fe47e41e48ac4a3f32b5418782071b9e45f2510c00d001e00444808a8f000647d445b806d005e28848fd420395762acc0108343212e080a510ca2115aa1e54006800f00222404547800323ea) (ReplayFast.packedGroup 6 0x35ec7774f1d8b7e1b5c3074ef78dde18b270cc50b0c652b76022920a882310440688346959b248c49281c315990256010800308b2365c04a81c307110256010800308b2365c1c3892305ee0252568c5bf246901ae010806b001e003408e8385011e06d412e84890f8e0c3255ec02100060034036c3870716115c08e40698022003c006802b168a29f456e801e805f2b940188ae9001e0034008802f15021e5425c806914aa081c855806d14be29846c3894d0bca1a8c35b8a8f23de242a036c03115d212e43ca8011001e00348fe8eef2072007c06b80cf102a3c72034c03115d212e42ee8ae5001e0034008802f150200841b08abd00d201b40158b4514fa007c38a85a5242e386439e8a8f101e3dcc5688313120e1a8c3668ef70b6e13ac77f521780622ba425c800f001a00440178a8114be29846c389cb129a14542758a9f242e29fc06a85ed0bd21a8c35b88b1151e43841a04eef840e3bbc4578d0ca15700c457487b5001e0034008802f150222c42db870b21562a7a91ec4b10e2e1d0291ac6e30c25482e2728518a36b16fc36b861295bb00c457487970f222b7446587152456003c00680110042000c57292330cd62b54275920b151e253c52585bf0dae3bd43078847147a2bf465d91b4a467357c010522ba08a008290bc0210cd243ea566c00f159a485a04ac5990129489625c90bd8d6e396a7edc8c7217900be0018fda80570084015802f234b1f3c8d252218b6e185290fc937003d486e34b91f18b3220128e6c86b0de224a28b8c8650f253f2e1d881151b4d00c60188011001e0034017921b150e45c4547893715e23f2c008800f001a486c5439171151e24dc57891cd004224ac57e845923e1486e8b88011001e003490f921b003d487e8818020a43b0bd412e521785ee0972348c6910a9d47e6154880ca3e30084001800f1246249490e8863038609741c751ef880610745348ad0a39b00841d787d7244945f622c8922a14b035453f50858e4642127e5c7bf1b9515e62bc85a69c3712e470d88ad0bd1395636a89b89c4318f470e4e0b8fa6238a6b9c5b90d5a179a3c6c7290f192b36437922a8483350c12049f9854a20323b4c2a508ca1002273c6e709ce183a209c7cf11d10f8e152840084771b5c7d9420381aa18f46b98e20805b16e431e8e210dc63952010c021001a003c0088769151e10744fc8af512161a8c7b9802f1eb62a0411d8afd159a00c40168ae507c6080c53f8e0b0c02172456e86430825382e1ca8ae50d46203c188800300d20044007806d001a2b6436680d51f962a7c2e888e711c622ec1e487950e8e1c4c52a8ae91b9f081c705834287c72b9420e890b0d463dcc007800d002200bc7ad8a810622000c034806d0c6a0f8c54f90a90cc219941ca8ad90d9a2b5406a85d1117645f447283c914aa373c852870b81aa1c2a8bec713101e1e543a38ae90972296c2f643e38c6a107448586a3001e0034008802f1eb62a042098ac1079619bc3388ad907c62b52209c6dd062223240018011001e00341ca81011f962a644a78a4b11ea16fc3098a39148227b41b98a3f082544363278ae4a16f1f7c9074d67826a359c1ba50b1846e4732843c23709d63dea7e5c6dd22493c4e3ef88ea9ddf081c3da917c968b1f849124aed84b61e2a562c25b0f252aee056816093f308ec57e892b13f12ace464844701fa0dca4fcc02104762bf4008800f001a2a3c20e89311d062bc239cc9831166290c6c3894d151a17a41a1873911bd253e018802d0d7e15762e5860288271a0421c815907f5017e209895113f1008611d802100bd0abe2ae8744852f138c649405f95fa00340078011244d0086006800f00221da45478ad104762bf4566924515022b9402f82af072a0a5c54f802115321e4633082dd8b923c4a010c3950db223dc21f831911922aec55980210d4a16e470f8d7714560f4c6518a0312fa24741b9867f03c20b9407e80f922190abe11d8afd001a003c0088769151e2b9402f867d00d201b456090a90796080c338866f15aa2b6436686a511ca0b74483405f959a08ec57e800d001e00443b48a8f15ca49145408ad111ee0c644648abd14963aec56c91ef00be0e541c98ac121522b1436e85b713c23d9453e8ad509d635947ce871515d1017e006800f00221da45478acd04762bf45728abd14963aec56c924515022b4418c82af00be035456090a9079619c456a83e30806239485b907c8b771c546b243e39216242435188e505bb1b7490f90a4855f003c00680110ed22a3c9228a81157a3aec56c8acd04762bf45728ad10632238c49a90b0852f2b4421f83190dba1e42101c02d005600341e5898b02ae078e0a981d50245017e57291ef001e003400892451502292c18c8afd00be2b0485486710b6e2b540f189e51a5e0a542f390e30681078e2db8afd15ca1b741e591ef001e00340089245150223dc21f8319119200ac017837306e203dc115924903c6100c23f8341050e275c52a83d3133625f411b8935123a183c3898aed15e2211427090b70f11078e2db86dd23de242c48486a31c9e28ac4cd897d1c2e183c389908715da138490f878e80bf47bc007800d002249145408a4b11ee10fc18c88c90006017c1a0840312161a8c0f18e1f1456328c4be83730e2604047ab8a9e83c70c641a084050686425c008800f001a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15c40ce8074a0f3171483c5241864647d291fc90b120e109c6fc523b8b72194456c5235994210d44855233849e1e2a71ec81b1c7948c6918848503a601d2918c309090548ae27d878ea44f368490b920b24471bdc923521790e24822905cb55002a004c00b8a96a4030c2c44e51ff864e1ca41928b2d06420c8c7f48565093612843c4879304b63b548fec7cb1085386e3288e1aa3eb03ac1ac51e98e6e470a8f0c0e501da05da8eec5cb2402380a8ebcb49002a005c0098a7e8b770c4446785ba80db22e403651c58a6e478429951bd833203ba8cfd15d119e0dc41b9823702022e6a8aecc3517ee23348ae51718a563792348c22b0fb62dc43e78b750e2a1f844708795025e0294051808501060194031808700ce210c4858691108a1fcc3f88d291d6a10742448b5116aa09845ac8f0f123e233400c81f10eda05d445d8a650d3a16d45b4914591f2290a348c0670f9e0214043892112461164130801d03e21cc40f7880d0d2222ea886c0a501420a2c4708286a1bf123c8a24d0f810a020c04385b50b96183c36b8b688007000c68750c58006475a684c0031a11430600191dca177000c8cf47b780061eda854c00323d133060018cc0a077000c81d4ac380062b0a6abc0031aad3ca60018f28a14b000c86f4f2b80063caa6e0c0031b81424e00190c0a0fb000c849506180064312810c00320414006001906092bb000c4ae408b8006022a7ebc0031fad3fb60018fec8113000c044403f800600fa046c0030119010600180409fcb000c7f240438006010a596c00316593e4600190009adf000c6b74f2580063c9241cc00310713c860018f909c2b000c7904e01800638026fcc0031bf1252600189489b8b000c6e24d91800636426e3c0031b8d331e0018cc69a0b000c6824ccd8006333203ac00300e932fe0018cbe9943000c6504cc9800633226f4c8c111be24f470a8b789af706740c883fc994f0e4c8e24a71916e45c22c0c003149216044a4801e8b0337a4538866b0b022a1a538ca711216000c45c8a71194e35ec81b86031492066465050378ade13626f4c003194e292465088b914e217fc0cc890a9af720ac6534a718006329c5248a70994f241c3638a49194d2bd600188b915e9329e0019036968b15842a74afd858648c257ac6611fc92bc6161880a95d30b041544ae58ae2242256cca43151a237a56ac42d032e242a566c193090d2af60cb81d885bb10b416e4ab5832205da16ec90905ba2a1c412894f803e160649e8a8885bb000c5248ca1086a209400f882b14ea20c4419880f008200fc021808b007a02346938a9705ba242c3648cc703362a6426e85b3149637a42dc8477061e0c8c7f48a53108a219447c8a7d119a1c543cb91bd14862a0c53285310eda1f948ff447786b20d741e1822285bb209400f8a85126a2a220d4c7290f2501ae25d84b3194d008638a802b004201a403540958c2a160430940219a162ad4010406ba0da324413582b7196501a611a90bb0ed900c607f8613035204ca015c205004307fc65440118006010401f830f06220c4c54b8a2d14a5003e22c860a801b04040994003801e0034008800315fa489c0018afd00560084008800f001a34b43ef907d15c9000e0108011001e00340018031150e48ec9168af0805f1f346964003804200bc30380030022003c0068ae500622a1c91d809515e20ec41d78d9708b23f44491838f10c60972018cae500420044007800d0062215400f83b3159900c68be802080570034008800f08ee00ac54c894f14962b5401782dd00622ba40109245150201a41c883b307620ebc5438a7f14aa23043d888df040e01145488a8b10f6266c137822b15ca00bc46082dd0042000c49991b515fa03dc22c838e80d30034008800f00562a64034922b15b101a6007800d002200ac54c8ad9005e181c16e80210006003c03488e5157a2b940358acd07122bc43e3921c80572b540188ae90022003c006802b150e1ec401788c1097216dc23b82dd00422bd41c888df151a34bc2f49245076242945404af58022003c006802b15b32a1c04a8ae495832b6c2f4409592660252015c03115d212e401785b705ba0084008800f001a48fc540802b15820ee4814879515ca2b3457891fd0f8e295c52f8a7d1336272c2758e170e0a1452566c935012b025457e402b801e0034008923f150200c457484b9005e16dc16e80d50bd200ac52a839f1af500ae5188ce714563444010803115d212e40178011001e003401583b714fa239438a84eb11961e6c3f0873d0ed621dc00f479181aa35ea23bc00d001e0044547847715ca008422c800d001e00445478003127224ec57a8af107662d141c38acd071100be0108011001e003454f8ae524162bc40178a8f127224bc57a8afd076611648869222805f0034008800f153e482c5788ae5004200bc543893315fa47d46cb402f801e0034008924515022a7c9058af105ba00843c883b315b23c4469690a9168a2b54017839f14a9482e5728021127a24d457a8afd07660252886c0210006115c08c8388a1f71f8447542dd80420044007800d0c6a0b74560910d153e0ec487d510d8022003c006910d150e181c73d510d85ba2b0431a904300410b7616e910d15b10b7631a82dd0c6a0044007800d1cf648cc57a51ef8e5221a47e250ab914e1cfa6bdc7b50972) (ReplayFast.packedGroup 6 0x24ec771c907170132de65b8b7d1dbb1a6475a8b84996f390c5ae822b0ec2129c34c8b85024a2db469e80850106018c04387b11dba3b8c65b88b9061e0c846a4832d221e03bc3858b610c06219424c8792996f1a645c284591c862d7477180451dba1ec45b68659045634f41c780f71eda26545098137127a1c3c5bc851b10b632da7b6cee3010e0214041822b0d322e1422c8387074e443c1038edd1c862d743d88761094e296414a8f0116b23db4201841d238626dc5c0927b0e7d3db634c8e2517093c061038b2114d243845c04ee384561ccc05280a100ca2d3477183210656089c1d782869dc72d341158699170a11646f74edd87220e941d18b4d16a211641908f389d4b1384280861516c939f61cc839d169a27845be4e438456390a73bc8cf11862d947498b7c9c8734f434c8b851c862df43e68f6c9c8734f434c8b851dc6360642d8d809c4f03dc0808d3716c9375e0f582268d331a6476e4d0f8c0a17fc2e684d8955b0dd46eb826e8d332db434c89131cee376234cce4316ba2ab45b0812f0e6634f40338b750e2a1e6c95a86990036173c26c8603017622ea34ccb75118a3c045b28b6d0dba2d7431f84eb010a020c04380671cfa443c34c85b51172172c2e68d0f1dea4ab4524854f134e21144c18d011c4d39f65b68d2925611a663378f01010604745ba88c516ca2db436e8b5d0c7e13ac5a48913010e1c0409780a501460214032806300ce443c077860309b2007424d82271cfa0ecc6d3848916b205d475288f70d3235942df8b689cfb2dd40428b5504c23dec8868e7ca56b390c3998aad16c204bc0318067162a4ad426c85cd256617fa95ac6052567410428b80ee962b006c2e78b149e0304bc03180671e1a1984924898b0a2e1364766c01b01dd3a1e6af898b0235390e5568b6112262db47218dd91e223b32721caad16c235f6335903c955b2ab45ba8e771af92ab65568d7d9226476a556c087010a020c7438b811a52443c7218aad0e2a231448980a501463c04244848b1d4a100c20e8b5908da239447b836124b21e543ef8b4d16ba081c7468d0d073e295c6be85b712f93c061c883b307922d545a6926f06221e7478092ae955b2db455692b1925e2e02957c7150ed94ab669e80850106021c47a88bb0b962da2955c32123613b7e4088b790f8e3b7a7edc6371fb54aa60f38222955b211c5568b78a54f079c11352a58942142a951c5d511754a863e78261050d339646486dd0c8633947408ffca53f0c8c45d529d8b7e1b8c70b4b41899a2d0279fc4eb1e7d4a6e4398806a533028c050806302ae055405b80f2a03f0e2480f838ca52f208c5b85295933a04d2949c7c111c94a463e38d82a51f175c45d528d81fe1ba4309528b875e3ce2662c5d91989335e2568cd6a51303c41ae52878a9a1a5a641c7c519054a161ad80b71c2912962528510a50703740a6436f8d7e0dba940c17307fd49fe3bc864116d949f625c8b5ca4f720445bc52798462251a93bc8b7075e0e2282bc5b720ad49d624f84dca4e705cc34f4955814e02944aa4e49893e1362712c0a501463892653c8cd194d34f63918b711a7a2e047248b7d025e241c412872916ea1fc4398880f1216100c05280a1010a020c032808723b6248c6948eb5083a11bc887822716aa09847878287169a49c61c98ab0a3b737645b64e99893e40da72cc85b1d3139267248b8512622de469e8b8113220cf2724cee31a7a39845c04d3d8e5234f472489589cab290c4f28ce49c933a1c5c28b750e2602940518eb516aa23349378e4916a20efc28b8f19091612244728b4d082e10e43ca87d30fbe2d645b88b5d11e60c6472a8b490cde19a45b08b650b6e13ac8ed4e55863218d44668399008a0dc483f89e91c5e32ec7228b649c932dd447d80a50146019403183351c922d9472a8e592203122422984369cab3c445ae898b169223ec75a8b5524de0cd418883951caa2db432c8083010a021c3768b69119a04bc38980a501460f245a687a924e2121c4918403108a1db453282951c1e0d048808b60a4e33ad45aa8395062204bc05380a50872114c48f837116b2226c44c89e5235e1f4c470880f14b22d848cb8b709cab3ad45aa88cd0e260294051806500c6248449288450872114c1b8843713d2122c65d83c90eda1ea45a64e4996ea3ad45aa926f0c0e39242db8b611d9a41045ae8b4909d6191c72a8f7aa4df0294050822b046e2d341e487e1051d392675a8b55119a1c4c7248cd0a4db28e470e4e499d6a2d54188833511f60294051806500c610e42298b59086e23cc2458a4313ca3922752c31106263a945aa526b8186030445d526989c2360a88cc3152231499e0ab8155016e048a932c82b1701498e07585fea4c314d48e78536a4bf0e9c1ac525d861622528fec7c523f9496e2188ca0a4b31f84121525788460c8c1fc460d919e22c430650d39516328c46788ab06ea040c0808371035e229c5488cbb10f61db427582e523be25d40ff896121a5455e6469156a4ab0e2c90e8388a4a7006c0785251854e202a926c35b06ae0664926442186460d5c20fc41f084201d2927c3250e4e0d6c1ab87590eb606642b7924d85a201d290cc32f06622a5a8b0cd11133645843078617109a22b42e085c324314586688899b22c1492e3239056a493172433085fca48b17642eb8a96a487)) (q (ReplayFast.packedGroup 6 0x38345ba8e590ff902f634c8b851cc20b6c1a78d3d117602045a489550d22410405e469185b602045a483cb0d221a645c282db0e660d3c69e88bb01022d2405180a10106239c472814d0cd219c406187e902462d6622c8e708d231a645c282db025e241c1a78d3d117602045a480a30142020c1e688e711ca053433486910186048c538c459070d255669482da894f0b6c097880f12aa3b8a1a7c2db025e129c5ac834f14e2203c4878955170129c625382db01022d244cc84a7064a02146778b5906a234fc12d8b4d019202045a482db1d6e2d843c183230d322e1431a86690ce22d945ae85b70f6a12e42f48a3119ce1cf438a8b7510ca29c42508fe896b302045a482db094e0f141938cef01460284041814d02ae19a409144a799de2d5434c8b8505b604bc0408b490e6602140418065010e443c6a489071216203c2019041079610745b0929911ca2d64338879516ba12e46a68b4d1bae129a6a6c393040e40e46788a689a930b6c0408b490d322e141e584489a7f0b6c0408b49014a028404283cd25420a42677cedd05b5336e0f48222996f108c4874b158cda17fa4ffc0c906bd27be153880685b72df45b682db1e0926465b686350c9a190493f8b6116ca03ac8b949598ba233ba224c0a501460194031910109150b6e5be8b6d13de28da13ecd2f14b2112207cc01901e5025e1e0866d01d63e5a040c08116ea025c3ca879716022de204bc699170a2db40408b7504fa03e45c0893916fa29841b38a571946344438a893b16f22c0475a87e10fbe2d545a68b5d119a0e649378e51008a1dc4422858304e209bc27282db03fe025c4ff49558d322e14408895516f103e613e8ce7152202045ba8b6d01f22df432d87991a7e353207cc699170a2644483890b01f2100c407827d14c225340408b75010a020c043842d083a3ad48878b591e1e29a455881fb169a0f24253427d81022dd438a827d16f2256434c8b8512aa411c5804959962a2e0413e8b7916da02140418087160225648878207169a1f8454a495981022dd438a8b15170209f45bc8699170a255458087950e7a12b44ac8b6d19b62a5442a8d3d0106018c043812f249224847dc86fb1fc2172c65b869e99b7105c7124cb79a7a172c2a68783117532ae42a8b5188a6248a58ac27d13de2de24acc27d16f21a645c28e6112b127be34c89ee92b32d8413e8b7901022dd438a8699170a2e044ac895516021e543ef927d0e792c0634c8e1117092a5649c8b7c84fb3af40408b750f2e26447738b7d120e2514407808116ea1c540928699170a02140418087221e3a84685873d169a07ec2538a95076e09f254ac733014a02840318067051644343f28b5d09722d846878b1501dd09f65aa84ad01022dd438a8d3d014e028404280870456098413e801d03e2238c45d86351c5e16d45b28511020214c48f284eb16b9129e05280a111ca239c3488286839b006454a40f9810a020c0438eb5085a2d541ca910e81032db40408b7d01f22d7425381cc952b079c70a44499f0a17920e6c081039a03e45ae8699170a049439988650891020634c8b8510ca02024afc01d09b902060e68b6101f22d747498b650b6e1f344af8b5116da193c0408699170a34f43c48b0116aa39dc0808ea5134e39f44f58a9506e92c063e68ab9875a239254ac8a50f9a34f43c48b611d262d942db8b6d0c9e2d540808ea5148227b44ffc92308720dda4afcb6d039a2d8432780f916ba020434c8b851a7a21944af8b7d1d261f345b287890b6e27fc5a68e5716aa39dc73e810106220dd47408ea493ff1a645c288651a7a03e45ae895f16fa1f343c484e11cb22de47498b651cc607345b0839f040e1ebc70489ff06223ad45aa49ff8b6e03545b6864f0686275c4cd860f0daa24824afc699170a21940e68b6d01f22d74092873311a21124253c7c9146d112669e80a70142019c3c4899f09f619dc26e8536855b0c441ba41cd8d322e1443280f916ba1d8425381251a7a021403181cd003600742e684c509f63f4c3018789035203bc3e8832104b5073634c8b8510ca07345be80f916ba02040418087055a334c2e485cb0df62482156cb6d0cb60494041830f1a9237fc5aa8d371cee39f47138b6506ea27b454a8de91e09073607c8d7d16b903e607c86991ce903e634c8b85039a2de45b6845316b232ac34c8b85055a2df475a8b551cfa03e40408761094e021404180871a5227848878b4d008a081c4bb8f00855b2db451b81cd8d322e1472c8b7d16da398478240f98d322e143d887ad16fa39645bc40818d322e1469e822b1c862d7404087950f5a336c3c54081996e2d5473e8b6d1c862d7432c822b1a7a029c05290e10f261e2c270895f0f961f1c5a68b7d045e08cc02288c311be2a445498d331baa146c28c859f0b4612c404b81371d66020204bcb01012e2ae407e80f9192502065b686591186237c5498dd51516328c548887b151a27c452c80450d322c0404b8ab90396073464880811966250c4ff820501f20c747fc873f026a0dcc15a82ad114e02b41f0844892bf2db45bc895f16f22db47218b5d0b4a08ac69e8699170a43843c984e10f1632dc5aa8e7d0cb21d8425380850106021c3e78b4d008a146c5098295127639c45c084531a522d64780910e9cc71a645c2880f1dbe398c5c050e18d3221945c24f6d96da) (ReplayFast.packedGroup 6 0x2aea7fcc45d08b6443a56dcadb11bd3fbe407859d11253fae2c391109f9f24ec5e64fc3925e2f626f7c24d1bdd3ede4078e0c9f2324b45e94f858cca29727b6c24b05193d265218aa912393cde2a685089e0b12e431c88c70b6e1c54275879b1e0a28e45328e17122e1daa782ca591a5e1cf447e85e49e0316dc31c8e0c9ddf2f0c18c8bc09dd730045fe8ba917fe2d5c5ed8b17194d3b9e5fe820717513b967e18ba69dc71a8434b819102e93b7e76c862c9dbb01bc3694edb817e05d276cc063124a38bc4904ec98f5a12e43258ee49d8f1e6c3cb8c149d7b018c00990ba9d6f1c543b5879d0f2e2ee2511ca2318421ab461f4eb58b0e157c2d94eb393621a8434b81910ada1b4a752c6d71ac93a6670e8ba09d2716dc31b8d65116613bc27689ed1cd939f60e18e229cef11a48fb4e75924a248417c886b1ccf11747304e638c6e16dc3cb84eb097216948aa8e1699ab33541f24e6180c6005400b8013151d39662888e578a6614d42b384dc9ca31bd46b64e439276318a717c1c119f538ae1038d769c4f012c1484e2580960a3a711c2f7010f018c0434de980c61bdc80280150026482c020803f071d329e4088ca680570e7c01544a9862212a269ec7c11a792df61ca8b7c9bb30cb47db46cf80c6063403a46cb8d9601c43674dd78b7e40aa385c7b51ddd00ae3da870a804f009c015406b804e01aa6c9c03b23bd362e01c906c9a930c4c8d744a9872a12a269ed11d21ad2d0624f8b4099df233c7e74cbd8b9a40225c2caeb20ed2e06463928c96fb233c77544e7918e139a5bcc7af22d11aa647c86a8941f18fc88a4497892e283a5bac5991fd52dc64678ffc96db22d47c84b658f3a444a568c8c715a12d86460918c96bb1cb47f74b5591ee3cda5a6c73124a12d2643281a895fb0ebc8fd4ae98e4a4122538c2ef21a929762c792a48e9b1d3474c4a4983ea2bf251bc1e915d1271605f91a8932314cc2c485368893018c00a8013002e29f2097cd93017b018c0098017002a2cb2050c0631b15021e00a907c810b30ac63a8fdb1875020e110875c8103267451a40658772452a031c087010a020c031910f00ca2d740408b7101422df43ec80bd025e2d241ca8d2d16a904be05e839101022dc40328b5d0142452c5be40bd938a021c042808300c6443c0508b7d017a0ecc5aa831107962d240408b7100ca2d7465e8b610fb23b6c097840308de476c49288e30daa19942548b64825f02845be812f12150dbe20e890a817b02045b8806516ba02845be80a58fb22392051c6b71aed02860508b6d017a28da050c06516ba02045b8836f16d9018e52e8b7d00ca2d740408b7116da018c10b836f16f1018e031806516ba02045b88a49098e375c5b68a5d16fa02045b8806506de2d72031ca5d16fa018c0528b4d074a2d241cd8b550722028c050810d25050296031839100ca2d740408b71014a028410e87dd0521018e52e808116e201945ae8b6d16fa018c1b7c7d5146d019e1d38a7080c72df45b68e2316fa02045b88d3d1a92112403189451389018e0408b7100ca2d7426984ad00c6019c1b786d28f0710fc805449d8d6e3c8a224c06516ba02045b88b6d08922df465e8b610c6e193c5b28b49078a3d22224cb6d0cb626445a442db8032085c70a40a7865e22ea032ccef05b602045b880a7014a3b645b68dd9170a34f4224801d093a126c45d806519de34f44054065810a01941548afd1c49112616d808116e23e740978b850a26018c03384d70f062dd445c8e6716f21d3c483844911c217fc05d92b296f302045b88d3d19de1d625bacb8500ce144c26b82db1a7a2dd447185f111752dd616d8eb516aa021c0428083170a019c28984d70f06443c188808116e23e745a6904116920e645b68659095a34f43ca87d30f822de45ba85a5119a08dc8478a1119460dd43bc8ec88f0702045b883bf0a2e1e0c47285f90ea60d6a3bcc5c911750b6e5b68b7d05b62e047118b6d0cae2e142568e2b06de33bc483436f96da1a8c3bc836f1bd22d845468d2f1e45384630d88e29c132a9433a4b85970a375e0408b711a7a35266778756970b2e145be808116e234f46a4808116e21f4c5bc8751025e3db26a4ccef0eb92e165b68b85146d33be0408cef16e1343e1948463070d2e165b6808116e21f5c6878ec7170a352449c8d1f17013526687808116e234f43ae885515c2201a69fc321022a0eac1c54d29803203ba687c081252d33be16d926492b727b44ad892292ef01144bb8e909603212c8414a9586423854942801924a9297669489c585b62e024aac7d31a9d1ff676888ba8d3303541ca83408d2303ac1e0835a85b72db416d8a948c1b07c412d44a78c1a38721a7c5ef14d90b6e0408b7116da0b6c3e987fc85b72db43fe80bd81022dc405380a514b9020625382db01022d2434c8b8516da02140418087017a2e041a7910f0d22396458087e10fbe2dd45a68b5d1d42297c6c389550c6a19bc3348b61244a2d924aac2db069e02045a4895507964a624aac4a7010e0214041834f221e1a4458082db0fc22d3434c8b851cb22dd47508a61129a081c3ef812f01022d243998067208a343c4738b5501920e444e24691817a0b6c097873300ca019c5bc88431ed90d3e05e8b81094e1a645c282db01022d245b68eb713322d8431a86690ce21adc5b28b5d0b6e))) (q (q (ReplayFast.packedGroup 6 0x17945158a311406339c8c986a9127a057c63787bf18c2137c3a08551004d4c761d58321117e22f4460931d187a1134832531d87560c842318d0f071241940888c3504b2021c4378922a6370c9c1928a84a633449474884a90d6e1ae435a820900bd4c5e3cc839711bd4c562db88c71ac94c4e174830ca62315c498884870906065c1e58075058a381c1fe53118ae20b2c03a8d7b05ce2094186530f8792120c2428305032e01d2986c809100a07de0fb82a8a6170ec46d3530988ba248a982c90526094c1e0738358a60b0d640738df8a60709441c553018d5a1a0a97fc42b085201d297ecf0d249206642b78074a5f7172c701869702da151403a4e6d93ce260438d8e6ca5f322d497bc80d25eb2be453852f38bae176453e4aa5954a266433887e8a5e3198476b52ef884a3e3a976c8bf11862fa296ece0125ba4ba2975c66b1ba14ba6484890725cf1b1c86052e58f9a2392971c2110eb54b862b0880aa5bf242c48392dd90764302828c78b20a21e3a96dc5c925b340ec96bcc3b127230c296ac86d00290a8e1518014a5a31bec4944ff390e2248a2f9c5f3086610d47f945f391720d7496885f30f6e243a969c3ff037a05da968c8b901da0d72967c41b083201d2966c7c3025d4b2e48792c9884e109403a4ff3916a01d43db8ff2a3c347841ae52c7854e07e2962c44d070d4b0e2758d64a583328448752bfa57e1cbc3988a54a57f201440582f310ae441a58ac0df16294af695e8bb50f4e316295ec7990f662eda95dcc5f0f662ef292dcc530d4a311a031c06324b548c60319230a487018c921524d80c64932210c063084148d60319234a47f018c91f524f80c6493a001c0630005431603190c49a13018c68450c180c6430285dc06321751ede03187b6a153018c8544cc180c6330281dc06320752b0e0318ac29aaf018c6ab4f2980c63ca2852c06321493aee0318eba9e57018c7954dc180c63702849c063212541860319060a043018c810500180c640024aec06312b93fb60318fec802b018c00a401380c6004a00bc063002d401603190049e4b018c792483980c620e2790c0631e4136c60318db09c03018c7004df980c637e24a4c063129137160318dc49bcf018c6f34d9180c636426e3c0631b8d331e0318cc69a0b018c682404d80c60132027c063009d33ee0318cfa80eb018c03a4cbf80c632fa650c063194133260318cc8956b0ffc1fc81bd15694ae63cc82091a160af419f478d89fe1e3295bc063010e004c00b801500861e3295ac82510114ace03186c10d7a01d2958c5bf0dae385a331c5c90cc61802956c8b90b9a173c1ad820f007d4a960758195032e47d445c85fe848b22fc4618244a54310b41ac80b7023a0b7431584ab0bf2137c03880f0a5330ed4832510580c6005c8824ecf80c61bc43798ecea52f15bc2b88602a51b23346888ca3220222bc1ba528397ca08dc627527f8baa046a20fc063083d49f616882cf06bd49ee07383bd1f8d49be0318ca1100d441e0318017220d38be031838b0f1e38bc3c54edb83223b6a932d265126e24e4628526598a624ec6355251816e046a745ce8b221127de274859f0a350ad61c98237119a1e7438a82070e82295c5308d1119460d9c4a692af0ee20dc41ba806904d60cfc1a18583035e0ad40c1897513ed482645b878f1f920bdc12d51fb865a006469383ad016e2c628efc63f1c2d45ce35e869ea22b445463a88f11895445647788f518912b3e63688ef18dd229e03189451a3e20ac4828ca1106606440cd88a7064644541ff835d054e0eec11148a780c645cc4a29155201e301c68f882522d220ac5fe8ca10d92066c4828571101e229c44f8acf003a1cc41928fd906ba3b440fd81e9041e39445d4854f0f5e203439f884510da219452b91db17fe34448fd846b0eda08dc5ed4acfa2e625148aa900f180e2b3c64ac86d24112b3e0319173128a347c6508bfb22aa403c603882522d220ac0cd8833120a2b3c4918921038a476c2c88fe908ee24f46014acf80c645cc4a28d1f19421b245fa8bfb22aa403c60391df104a45a44158bfd17f2065c0cd8833120a203c35188a9108a21ac43291db17fe38345f98acf24462fda567cbfd17fe1e5c0d091df159e2d5c36b925108d6070464a525197fa2ffc3cb81a123be2b3c5ab89250386494464acbdb192a2e341de8f6f1f8d4946190838f06ba0d6413b825c992b229c4548ef509da13bc44f8e1d147228f46978cbb0bce1db40668c94a44b202c40282f3055147ee4928fd90dee3b428efc6350c9a193c60189991719476e03180150026005c5295173885a45ca8d4c805235220228d7c06310aa3fb4404892323531cc48c6c2f1055145ce03188f9128a45541e7890907aa330441288330336065c8b48c3f127a311c1df848b06be3f1c14188e4a2d3300447c8c44a2ab018c36186c52182330288ac06308463304485819b06b1444e03188351e7a2b0a87bc06309a643dc3ab875b1f7615c41678074a21b0f244735101846e1ea43b850fb879243ea870c58f0942153a86bc7cf0f1535063e88d40a1ab045c1c7508384223fc283ec331065e2a0283bc01b023941b643889289db706ec76d504987ea202a823c2f905e2201a815c7bf0f1540260b683fe9c4b1f8c7124ffd873a2f0255dc46b08d2443a4e3c9c712d106b6341867f035a) (ReplayFast.packedGroup 6 0x30f40b288b70656431c28286330c5e0de43c9878f1fe20e341d888d118ae24f449c8c6f20c231d21bcd0c70a0a22dc1bc838318ae24f449c8c6f18ea1d8c6c88d6f0909059645e88bf18d2230461e816504ae1cb4796845708aa005428386250c65059645e816506fa2e8c46b835317b222fc63488c1187a22944518a850e561414319862f0aee0e3c12c8c57127a31bc3398d370f9230b468c80170dde312c3528d7703f6081c7cc8c608ce722f462b893918ea234481d867a8aef230445e8c3d117e31a4282872b1746235c469835317b22344450845708aa3fc400b8fc90f263f9c2c8822b095a14ac33d8c1b15d2011463082070aee09ba1bec8bd117e31a498583b1180e0e241c5889f268505e6175889882cb22f445f8c69118230f40638165076219cc1c54165803222f445f8c69118230f40b290d5071606f4226846f08aa004c99792a10dd6315c0bc893903220df20b2c8bd118230f445f8c690ce639bc319862d263e14043c3878102ca234462b867b127a24e46378c751bf22254184847b1e4a2442737c25911a206fc009909318ae162c2cc862f127a24e46378c751cde37e4449906192921f2433d4e6f8322063c485467384b20e246d381bd20c205e40c8818f18ae24e41bec90b18e90d4e45f88bd118242ec61e8c691cde0d4c28393490c5236321a9c8bd2176230461e8353267a0df43398a85022e3632339d0bb117a22fc63488c1187a0d4c99e837d266239bc33983210e56471c0e1933f1d7a16442cc8fe70f263f241c093451632315c49c8c751b5e064c0ec534595d21d4c942533f98d209649a051c7917a42ec4608c3d06a64cf41be8d8c947714e433f437d917a19cc85d88c1187a39bc0e291c701420e1445f8c6904a20df41a98ff1064218bc51d88bd18ae22fc63488d10ef64cfc49e8c6ea67f1efc3e4867b163a2c6454285f91fcd471e45e90bb1cde0d4c7f888bf18d2230461e83210f261cac542811726993fc60e2859905f21ef6009801715090d4e73788bd117e42ec63488c1187a095c3968353264e4cc43148625a6721e4a1a9c8bd117e42ec634872d04ae39bc4608c3d0ce62e8c19088d1177e1ef499f8c1b0cba01147f884e10a0e187c3148625071e0e2c0e2801505e207e40fd821706a631849a28a5f1396146425684b9238d4d1645087411a1a12b48e34ff18e5a095c1908e4b0f26166499c8f2d03863af499a8ff1042e1fba99fc8bd2176230461e88bf18d21cb412b8e6f0a021e4c99c8f2d2677070c99b53398b32071417c80148f7b1e543de8e4b0a02306a950c1170baa18ca76bd341071539be99d88bd117e42ec63488c1187a19cc19093451cde2efc1d48251264e070408b91ab1a8238bc3e2842d26920d5c283820f0f262a142c985d3254139be45e90bb118230f445f8c690ce63b5c73783210b9217542e98a85074e0b6a76bc263117a42ec4608c3d117e31a499d93450ce64d2c4a288d1064230f49a29339116a17542e98a8504ae1e4c725804d1dae377c99f934d874e0e2a99fc2f903824cfc30e8ebd0fde163429753398c66045c99c4ed786424b6c76b8f250c6617dc219837f06b14d2e85d88bd118230f445f8c692676141c9a4c45701420c841d384551d7a0e2a9a2c32118ea24dc1d3845708aa31bc9a28507268f00549975345a67e18cc1c585d50ba64d0e12b8a84a67f045c1c2933523561e4a99dc8bd117e42ec63488c1187a0c8499d933f022e46ac45d8117235604642e98a8504ae4d0699b8792a67f3cb4319933d8baa174c542533b8642141499d838f1e5a1e149518a84a6770c8408b8627267346ac45d533790d2219c75e533590ba217c75e50bba17611ac6c681c31b2d4cce2a69224a6630c841d48f38a65f14142838013008542ee85d8df4a65b005c0098015153d4c9e19083a926054c7e12c90930c6542ee33988bf21761164627893918ce0e9c2168945157a1212966c19b01e115e628c85790a3942ee98f8117264642ec8d587930a0e18a496651ab8e5a1cac01f50bba63e045c1c28259235642ea992ce1501e201bc111531f8ce6230408e80c3117e30d41908cd2a63b0b1c18652cd9d7a11a4836467386420eac98f8673259a4c740889323264a42ec993808d04ae1cb43c9932b8b2a2482994c21706b54c9e98e81110ce60c841d5931f259a4c9485d93230e56140c3c9838512454c9612c8469070d4c8e43788711d794c7698f92cd07560c841c5867304ae01041c4846b01421cac98e8b75263e4c8c9665321843e49343ae52cd917e230461a931f07560c8422c90648ce74c7c1d58321117e2304086838b071211ac0508673186a175437a86330b2e2482339c3ab064204341c58389263e11ac050846901ba006498e88c111a209444379321264a22d496d8b19259a01443398152a64b0eac190810d07160e2423580a110de094406e8019018e248423586f11cde05e4037818f04460d7a991c32107560e2c1c4846b153a0282990c5d521261bd4319531fa63a0eac19088bf117a230461e8c69180e419469f811504b2094412b889f0082175406e90c3018e01440de814d20c2075c0bc489f917a22fc6348251177e09644608c3d022a2d0c5c188a31142227c246872b0a0a174c6c290c30c5e18cc6168c1b0c6a1b540e287bd18ae028483085991fce312c7e484ad0d4a)) (q (ReplayFast.packedGroup 6 0x22d448783e90d3d44f600e801926da22d43a484dd136201c489e8696a6db4ce49b693730fb21f549bbc90725294dd67ea88f718094dce99c89b126de005417c8804a6e323144648be8a6db007426d84d70e4e1d4c038856126da4dbe0e281bd0d394db600c8015014205d4178869f117207e299fc46b08d2005299cd33f0b961cc42a5880526721a5a9b5c18d02e947c62c891f086fb4d641be4e459e5e30f46348e4518353f0e7e18bcc89eb0c4c27a5369881235329b1c79303e222ea99fc54b267d05560a98155032603ca9afc0b526be30e29b0cc270b6e30da941d28317654d062e8862aa67f4d043a98727267e024400e801926c2451c038817523e21a729b0d33f26821c9c9b091f126c54d9e1d38356a6cb2fdc2db8bf4a6c7024400c869d02ea063c4879294a6c3024499f93410e4e007400c87d509ae01c403981750d3a16647f6535f816a232c6325341a67e02444d88019003a1374038817500e61a742cc91a89e5f4d047978c3ca6b34d749ac8c70a6bb24ac4998c54a6b70ef48fa437d86fa31ca9acc92f18a54d5e62f8b3f16fe319c5de8bef17ae0ad618882b4a6ab31d461d86dd18a94cd699a8c32a6a731bc61b86dd18a14d4639688baa69f318c2758c149e5f2314797534da68e31bc9a5c92f18a14d1e4969342a68b315c616863718794d0e49d8c56893b30f462b849d18594d064658f2ea67f152c5a6533d98721b746294f7d98ae3df463953358dba3132998c35706ba0f04078530ba6164cc45c8864318414cc631b863d172d4c2e6188c1d0c9e2e4a983d307119e233461a530797c2232c5f45303803a135c976c56116994a864d88b4ca52b49946368c71127a3152943c0b517da233c61c51c787220e5c1c5920a9fdb01d42a28feca0130c8c40388271e42107c8045119837602fc09150f998ce1ab462150db89d616dc28a89cb1305434e0388073086d431e27084eb252231a2861c55521e942ee3ea8d8ea127175c9434d23843a0eec1af4709816a0e8c38447bd802a1ef2455c455091113c618587cb051d0b9611b8a9119764abc2c18a8b194622ac869837506e20b9427881af1a45129e51c89e5094d418635f90a2a047396c2f285b9185d3fc626185310abe12aa7f3c07525fe4c1a7b6c20f1ed93e662b692fe9e8716fc36b86410c1d0c7e18f897c9e6322ec192832700853ba645b835a9d371ca4432899e848b1c841224e6f84320d7a6e7c93d17d5230e0758662917b1c843e2878a82b7056c81140b5918602d445e8bf125da397c46180b51e6222f45f892ed0dee1bd490b920a9a6f0bd412d4d19936214c245fc6f7117d326e69785e4917f1bd404340b5816a2d6445f48c18656022245fc8bf1b2e02d245fc0b5117e230461a86f50dee39dc2244c83822a26d61d8838c91af218c49146ab8d56319a46ac46908d6005a469c6011f7603ba44fc7d109f6326a3c6c2ff050d1aae49c8c4e8ce721bc3c6465f88d604441c642fb8a0a010a05ac8bd118230f445f8c69016a4cf412b88b90cbe0e3c0b288bd117e31a44608c3d016a4cf412b88b90cbe0e2c17d83b117450bee4688125118222f461e865f117e31a405a933d04ae22e41c788b50f26189431885c90cf6230445e8c3d117e31a405a933d04ae22d43c787c905f5197e45e88bf18d2230461e80b5267a095c45a81190c4e4d02312d3391fe10ed6711878e86a71c8464141658a0e115c22a9346826714143c940b5917a0bec45e80b506f903d622683fa816b22f40b28c2d016a032446b88d506a62f6445f8c69118230f445288a302661a8c0cd85e701e603d451a801b022e0cb4861894d068607ec3128c61040e2efc1da93028c4b1c843df8d02826722f40b28c2d016a032446b88d511a60d4c5ec88bf18d2230461e88a5114604cc5df86251222100c0cc834101e603d44ee89df0032430c6738d8718361c2c2f48c61095a1c843df906a82cb22f40b24625914a228440788351b9e3182258d03b18e905960b2837d98ea24e462b4379822e46aa0b2cc57127a252463740b5917a02d45df813382ca22f48638132848b1f140d4c2111a0504ce45e88bf18d2230461e8251048a046494584551d7a141c09981a8848b22f445f8c69075e4c0a0b2c8bd117e31a412888c1187a007439585050f2604cc3198ff10c1504ce08c9336816b235c46a88d306a622f45ec88bf18d2230461e826302ca03dc08a8119022e46ac5d1804d048a08ac1c2838104b2095c0439093150a04cc6308379185a03541be80b4870724dc637437d914612b426385e9183628d40229294816b098c45e8b4317060d4c5ec88bf18d22bec83584ab0f86151c60d8c4b016a278c6034379899a41ac3df82fb86f231ba099c8a1040e04cc52c8741095a3d0a099c995137a09bc135804505f6306c1be8c2d01aa04cc0e4848886fb3a6c32f858b1dd1091645e88c1187a059408a8ba3022e22fc63491ab023203dc46b88d511a62d0c1a98bd915f6228c1be8c6f266a1e4c3c590db09c2141c28286230f7e306c75e8a8518c2011416a81db040e1e446168383019618944de8a1304de146412284b113691896452857791423a8a1c1c8a521f10df645e8379927a315a05ac0d511ae235445288a3008a04d44ca8d2f052a179c2f48e291412446435584af12d225040af80b482cb22f445f8c691182) (ReplayFast.packedGroup 6 0x3062138749208e1d4c150856d0d1a189406091470b961b042fa92b31176116428b845d1f5a471a346c689123e2012060c2a10c4a03042138749208e1a342e584d30d7e4acc22c8abb1d2a1f5c94a51c786663bec67080129d2b109c3a487ed10aa2014403854b057e4e6255dc7491f3e1f146698865273a18343c946258bae1892346c0c118f2109c3a490470ea60a842b686a3095a1e546f287c30fba1f549af93c51d2a22e42ec868d100a21ac55d825f08ba3fe400a91c6957711ac55d933f1c46471e75e932d220a471c85b8a989d2b411c2b6845d1b8a1b4c0c886a10a963a529e3c9391cc14f169e288b90d1a4db440586d300ea0b0c1ea53c591763f64193894f150d4f0e45d8fd9064e0222060c4270e92411c15085d1117618949e185f5256618b40e080c11f5a00fa312c01b0a9a18929e1cde522e2147c9a053c1977e2f647078ba2a77731ac49a8c52a76b30ac2db8c3aa7530c941938fe4a6df0d741ab83ab01e14db60cd819d06b94b865fb81011719348e97f8d22a2930be449050b795b6396a294c3ab274d109e1508427038a1a249da8529191a3ebe2cc80168a530a842138689276a07147d792b31f5a1afc2b684d90a5245249bf86bf038a1bc485b5157a40639828a4c7df06fa247c8c74faf8ada377c93a801d16ea005a213c2a1084e3ebc35f914922ae4dfa7d6c29d002a1cc47d651578d7e1f7c1be51498542109c7d784c50d7e26e422e845b124221ac00a90b79cc2412600993bc9f5f26c46ef801b0bae189274ace61002646dc49c9104884f15b426f915909b2172c36086a10036109a66cd2ff06b105e617c8178966b31543208c3a8c4b1a840c88427837a05d2150c2a1166a18943a49047084e3a5426685cb26f233647d793b3011a0df43e987c110e641244034cd98b963ebc48f8cd9100d3ebe2e58e0307e60162213c90b084a109c1f392e100e93a56312936f1d2a1f641be4e959f5e2cd43128749208e4dbc9d793bb0b323a541be4fafa6de18943a48753166a424c7d78545275e451c3ea8382a0930fc402c4b15883e0d72312cb3526da172c312890f084a109c1f4914900e918969b7936d26f22cd48ab8b1527660a843ca8625098a2a1454790b706f918969bc93b30daa172c21c915927761a7c42285990c4a0fd400b8e6111de202c541837d0e261ca422488c5123a2aac533810927524cb258ad15726da4de42e58b350542024c17c846508be41249dd91590a56147c58a85ff24a234c43805157a6da4de42e58b350542424c6628e030d2e022c04683e922b2243c730936f150a24b400f87df22ad4dbe2298b34a6db2cd415089b126de49cc7d790492776247c2cc801727824db440583e7121d4f0626d808d06fa1f7c3e68872a777201440488b507ea1a7a824c2f9191a022a7d7c6970d3a22d48244b35920e2cd49dd84cd05424de43a490471f5e2dd40098a8f27820df43e9934ca7834eec9bc8b350e92411c15084cd1f5e2dd4009891f100e4e5c8db82a9057e22649014faf8b96411c70186971f5e05d42a5806f031e46344878807151e4f04542892b150e3a563e98e94a7833ebc34b854b10aa4ef600f893b236d4eee59a8749208e0a849dd81c516ea005c009921f0fb21f5400f93bd120e39829dec1c5002624dc882539f8ba24e7a9ddcb350e92411c1509093243e1f643ea93b91f5e241c9db4faf8bb23ebc00953b9837a02242ec869aa76f481c547521fa75e4edc26b5207a43e2a1a59ac9071669455e4959104966b4eec1508b3526f2172c9df92070036004c8ee859926d64ef48ab5207a7760a8459a9379240e172c9dc852b098a4e7c7eb53b9a2b21a7c0ba807100de39249125207a7760a8459a93790b96327c73082a1166a4de49dd85cb193e005c00993bf123e46dc8ab93b9240e2a1a9dcc017127246da8abd157277213629dfc5cb0d2e1a6c8ac936b277b14ac2ff53bb85422cd49bc85cb01260be49da8c8d22ae022c295851f0bfe4dac05b8e031a62116c3804b3593624dbc9da8b35270a1a5c5ba859924ea4ee603991a8966b26c459a80170d3e137445a93b780e648929dac2f9053246a29d9c0130b2249ce2ec92729d4f0c9c7534d0986420e9c6848356a76318cc3158669138944f605a913d18e50e0e1c18c7518e224c463653af8ac2126c26b515d97c245745d753ada30a396a942c321250a0e2a000c001157d4eae63a88c518cd4ea63308fe4a74f0c841ad53a59dce2f0a9d1cbf1072e2f629d0cc61180e2e8c5df839f16414e7e375801700263f929cec51f27371264284539991324e5e29485670b614e5611282d2958b1f3c56253938026007a9c8c64b18614e3e01f9254a71b24cc628538b864236529c4cc6f18ae24f463953878de21a5c9c2c5d70bb2023259ac01700262cd426e5383816a4e0c639537d816a31944628c7287070e0c9be8c72a6d702e49b55383918e30e29c0c5d70bb2022a9bfd34d18ea31b449a8c54a6fb24b463553398a3e126426d52a1a6e22fc44668c6885434ce41509379254200529bdcc63177230545f58b9d210e30da1c1c92b07054de60e281bd1c054a863989046a27b02d44648bec85434ce400e913d25421c9c3a99373054200540b881c50d3a151415384d7100e1f0c3ea887285430cbc17a82a103f14dce232846700294a86950913ca6db)))) (q (q (q (ReplayFast.packedGroup 6 0x142c90f89c50c5d3d6636a85cb225617fc0729263196e0c8c3ca8f590de222ec90f8713260e2d345418a75151e2a2453e8a7f153e2a5c32c84eb16e228e451e8a591976465c880801f0fc24afa7c7c0ed06463e3a944c323235b1d2445d50bd854232dc52d90bd0a5617e48d691592839471e191841726b546b63a984d516291fae3e587eaa17b296c2e585ff01ca0a8465b941b1d5f0a8452d85cb018217fc07692ed06463aba7c7c4cf1d5f107c7c7807494b70a840608a5b1bbe3abc6f24a5b854203048e38a5b0a56136c93984d700e21d4c8d6414986ba05241ab4a5b854203048e39273196e12b43ca928909b64ce4a0f87df0f9a2d34a0b9341153229f453a801f151e2a2454f8715102218dc52d90bca84339c41c1541f854232dc06091c7283b49cc5a6941b950e2a3c49c8a88a5ab2d345438a8f12562a12944c2a10ea63d6c944521f99160eb490f93d6a5130a8406091c725aa49cc3a987d509ae01c48d6c323082e46b4944541990aa3fb29b4c80527da21ca96ac2a1196e4a52757c7530646134420f8eaea38f0c8c2b089b1083e1d4c757c3f91d5e2c5414f86ce85430a8c8e382a09fc31f1c9bf4c9fa43e0472150cc9f26d2172c15182a125aa1f7c9e5915900e201cc2b694190cc21a5c34f912b1fc21c0400c809310ae506a7eec0931fb9339618c8ce4a8370aa440454198b964f4c2ff541781160234044920ea82b09641c353f987ca3a8c4f2537ba7e249529b4c2a30542327c26d87df26fd0a8e9b4906105454da664f87d325ab0a849bf4ebb982a30dc5e98b9d0c8e4dea758cba51d1e2f02672c39919c91dde9f6921b1d610a8e64f87d90f821f4c3a482a11bca0a8a150cc9f01823aec15087c10f9a456426c84db00e215b42e58efb11761ddc4914ebb993e3aec48389090ada377c66382cd0e92451a150c0c1193e12b43ca93f90b964b54a0a82a10a56147c3f2934111ce41041c883bf0766249477786d526d2317c62a8c67177a30ec5eb8bef282e2e829b4ceef26d23bae7758bc2a6d350649b48c62a8334da462d8bb918a230dc5e98beb173a505e38a8207046e190c7bd8ea3094d4da649d8c4d17662f345f2881126d10a862e5915909b24f3c03891730de61bc48fb82a0a82b172c3ef93cb124a4564038917312461bcc37888630541504e19083ad274e22ec0f68b18a5ab327c9fc85cb01821d243a984d51176249449186f30de25054a098d5f25aa4acc34493ed27ba004c19952d58b9617fc05d92d50665505628b83bf25fe17e41af541391c2249449186f30de221b4a048013002a0cca9fcc0c1193e4fe426e84db00e201cc29587df0fca145c492892321a61bcc91c8483090e0f2c0ec54118b6e18dc51953f9993e03043a487d9124a1bcc37893f8a7234164605939118394fee9fd8c3aa81f31b435b8c50a7b70d741ab83c501e13bee45c869f22563bea64fd3db1b8a327a9cbcd2f1cb5327e1be8c9f27b60304a0792b3252a21548c789270b164e5a7acd3411eb2165c2854eed98ce30ec6368c551dda3062a07cde50faa4a52a06c1111d79327e4838c9ea81716dc8755409810e3af41c654078b2a142a05fc0bf007d50166028bfb0d6e2fd290fc1c3243d4cf699e8c72a43f06ec34e50d1a1a230b264fcc9f06f9486e2a5921a87530c841d4835685474ebc26b921f100a202c9f6807100320a8c0488872a807313c0848c0e993f241c64f5401986a38745cd53f78e3643d216fc3e105be0f7a1b4c3690ee5327e64f86f30182249264fd29527ee172c64f939727b61d2442a93df100e226418483030551062e0c7818aa7ff2f7470b8be8a7ef4f6c06091cd27ed094e45c8253071d4ff66128c1d1842477c60453f7a7ee4a52566c19915994fee61886b718394fe69d7921f27da00529fbc7490faa21549ef921ea7eb0c645f653f3817a2d7459653dba38e4f6a9f8c0b7007d471e8e38906a7df0eec1ad42a382ea0a8c2cc869ca7db2014179880aa7d70e5c1d18b8aa7b74f6c94a520f8026398400a920f0f79465e408919699f330ec6158bd719f22e829f4c3c702a54f9e047887291830cb446053e584320d5a9edd3db238e0cf29f1c85506f94f6e9ed837ca7c318bc05b8fe4a7bf1cc41518806a7bb1cc414e880aa7a71a5c9e9869e8fd745643f588531d114f6e42a80c112454f6661d8c671c2e3062777cf0f1ddd4f5e1c48387007e094c75e53d5887e2f7a9e9c1bf26d54f466298b9f0c9e30a258ecc05087e2fba0f1c157163a078a9e7d15909b215b434b53cd840e2f5a8e3c6bf1bbd3ebe18188988543004c0ba40c181823ebc1504427877e0d62150c42701820a842b693cb279a1d243a987c1228e4acc22991c6a79b0a842b684272796030426e86bf08a64dfa9e2c5cb25e24f1431753cb8fa61f7c26c44278182109c7d7c49f0936175c4059047191a0fd435081c51f5d4f265f38397179d1a3614f880a884f0a8434686bf084e0df29e2c6eb1d794e7661d8bd717de2df45d0539990aa201a9a0c6ed26812c561918b148d1b0a84213868ca38f411c14f88071016152c439468d8d1a377a74ac1c11d79109e22980c1854215b421387490ea6411c06091c71d2a1f4c8a386bf26fd471e00e862516ea071400b51718d1220142cc88729f5b17d48b84e9581821a342134abb8d7e0df2346cdc506f9) (ReplayFast.packedGroup 6 0x4aca4e7c975139e0bf24d8c0731db91fae85e864d0fd50ad615a86328a170b341fe42b58e4a1c9c01f42a1877e2c62060c29b0a1603047b0829b05420ad42b685150d7e3f82150c29b0a1603047b082a0871f175c00b81710d410a866e0829b05420e3c1c142a185361efc1c1429b8a16030449282a1053626c415a856d09ba175c28591f10d421b1400d92751ebe05d4048936905420a6c4d882b50ada13742eb850b23e21a8400d86c51ebe05d40d99197198d3d7e150829b13620ad42b691f11ebe331a8f8c2b50ada0a8414d84dd0bae142c7594f5fa4ea1a32151c2c312110a6e14d82a30936175c00d850b056a15b406086a1032205d403a81b31ebe32b28cbc0c1191a32b444582c3090d0a6e28580c1124a0a6a7ebc0b518ca23345f6429b8ea61d24150850b056a15b414d87d9228e4ebc2eb86a103223f5a14dd1970e920a8415a80c125da331c14d91f0a5db465c1c1429b898e0a6a8f8d3af0d19465e15082b50ada1f549d7850b09ae175c35081910e923f5e34680749d0f2eb411b8bde8543142c060892505412aee10c835a8543142c15a8abb0d82172c74382a10036126c24f86a102ea02449b44e87856a2aec06092b31d0e0a7c6564abb95761f4c3ef91590b96142c35082b50ada39249e592b30182323465693ed10ae222c16180170366121a75cc71502112aee55d80c10a162492743c6bf25660a6c45b8731239205cca0b429b8d1a0a7c347854b0536472475c83fc997b010c01f863095772aec15a45158f821f3426f450b856a15b428a80c1197a1bc437989230a163a1c26e450b997a1bc437980c1056a142c491856d0a2a1d243a991471d0f21b400b4ddf98622f348e88b96997b0ad42b6850b0a2a1a246e0937e8d131f4c3ef84de8a2b142c15a856d018217d42fd86bf0d12145437686ef26fe4f2c00d8e8719791a263e087cd0f8e13648f8937e8a2b0ad495986c10bea142c345856d01821a244738fd70a2a41041e48ff50fd213141508687259e377a7ebd19727951a2615a86bf2566142c344856d01824dfc7eb83090fbe39242b0870103722bc42434687a59e0ff228ac2b525660304285868b0d0e1b543e091ad099a0a8414d83311512007c54f851514f93f5e15a868b0182133495982a1053647241988fd6a3e31bc43798ff3002d3eb6498938c950f0c849b7450b8a16127c00e82b50d12030465691f127da005c0dc8a87244a3d7e1618ddf857e121a543c6f3053e331c1be429b865e0a6c200450b856a03041508fad0a161a2434386a3095a1e547af8ddf116e0cc4194907d2432202c5438fe5250e0e5c14f8a9f25662a6463c90b69bbf1a2c3438401235a0a7c9598ddea5ab4e446028c1918ce30ec62a8bef185613ac36e831926294b2e9228bd6a57f121c91c8922a5371bac3778016a51319849e25279989a24ec62d5245983230ac5de8c5f18aa00ac5d0521f97ca1adc5ef521b8646105c1df920387f20b9c24151978de21bcc4918863002d42f6604865718410ad615a849f09360fba7c7cbc7040e2eb23f5c651181d1a4e2db8e168ac3162c2cc889887df175c895921b27da005a15ac0c105420ad41f789070d26331434b87eb124a0a84060856108323d62349c9070d2535665e98c51186e309c4e28beb224a2e72349c0c105423d7c3498d5912462a24547885524051a4e06082a11ebe0fbc8cb8f8f0d2642f28cbc7d30fbe45649398a8f150a24bc54445618ac24f2ca0b51739fca3f5a7c7c0c105423d7c7c790bda4e6505a7c7cf8f01820a847af83ef056a164478191590f9a3ae445d4f8f81820a847af83ef056a1d243e0921b1d7201627b1c3f71015145646584ad0f2a1d243ed87d900b2278c52a8a832432169431f84eb046e14545088d1113361dc445691de997332e440546938d260fec198941687df4ddc06082a1056a3d8c7c7869f07de202448393e29f1f15849674f639eb224447b18cc5150e2a3c4958ec315093d8e7ac8f6324e6506a7b1c69307fa2004491837c9ebf2d343498eae9e0722dc3498f029eb30cbc7af4eb986620fac045929a9d5f0cbc75c4d598de60cc40b9876927652c564318fae8fd71a5c34d856102da01d234ad27912d9136e0b88400871f1f243f543698b2a16643c942b585420f3c28580c1095a22d445c85cb0bb21a5458a836909b626c43ef87e5169a4fb45408041007e29d40198a45011a0224979801f14aa0e3c9058ca705690da62e58695162a17642e888b9116a0a8406084ad0f2a1f4c3ed87d9275e2d344028a9900822a0c01f92f3153e007c52a88450c720e3c27588cb151249142d2823706d12c563e087cd09b51a5648385cb0d2a26c42ec82a1252a2c5496a4cb7a79a2ef258ac5cb09ba01cc03888b52831296e6ac8ad6938b503c6134695920e1764a0d85cb05421a549814957a7fe2f8234ac2a109a24b2c3ea85d9276e0a840608b4d11721a5475c450b854203041918a5b0a1615b42fd92b3083e3d8c58a450b94b6172c1508323018212b43ca8cb7217a4a24285852b0bf21984470915909b24f3c1ad88bb24e644ac03981ed04462a0c0458a75151e023454f8fd70f9e1f8422488cb1246007c27588451022255a285c2a114b6172c1918cd314b6172c2ff80e524c60a8485e9289064603047c7915909b24f3c8b98f590a163abc7eb450b8dd6)) (q (ReplayFast.packedGroup 6 0x2e5c31a839f164227744eb8cbb22c2245ca0154559766172c46287950d3a41049418be5172e37dc21f9454a987198499954c187264404751cea314c93bce7798b70a8ab04041cc9454a8a73c9c080839928a62902a5fc9a7130552f61df92ff13fd52de1cf8e8ca95325f452b8d0ca82712e483f53d7838212124ffc4b91afe0c3c4be8a57145634344ff85e89aff12e41ac8357019207ec6bf4f0583ce0102684d4b50fa626e43f087df1a121c544978bb3181e30845fd8f0518623b6c9998fc3288619a42048e8d073e2e5a7afcbb3186230845f284eb0b6e52a2446c3bf0fc21f4c3ef8d5f06421a7433a88b50bb2175c78f850d27ae152c42b8f5f111a166a9ebc32126924f5a999c5d1296e18b234ec3ad0d393b6e2e883bf1fb21a7476d8a5d0d421a5c0c889b11e42088c9999225008602e47744edb8ba23f64759863327622c2476d869b27e215144d886d3033a3f1a684d4b50fa6327e4978c4c8d3b3f6419094131176495439793f082eb411468486bd0d3a327c0ba81bd191541fe022843f073241faa5dc6dd154d52e600d811aa7ab4f545fa54b78c56297476d54b5a7a6253e4a78921124a21ac84c494f93722484492886d10d6117400a8013002e253aa38c9271b5a51c473394b3802a004c00b8a891272441256dc63b15b648da794c5cb0d7e3ca2a58c83f0d86241aa57cbef12722f92a56cc0512722feaa55c39317a952a618c94a7a1d6440276dc6971db61a82a52c10129470e641ba546d81ae51b284cc45b08ba4412420d35f213230e210ac841042a1d72a50c0910036151c0ba86a0a93f2f945ef8bc11c3e2e2aa4ecbcf0e2a2f429e6d0931362153484993cd26655236391948ca9371b0495990a921220b0440354998a962be2a4bd0a9291d484e0098015242629d2a4ac3bb041e0d7a66cc3bb19b1521e9b0948717d5399e22d8e66a9230c1424053bfa77e5242a3ac467011250c62ec9430a7bf1c8c7af51af8e46215441191af28ea201c9ef918f162a0aa2a49d10f0812476a2d3c8f30b4d1576701855d037a4daaa48ce0326d61572a47c723208e5236403948b946e1d72938c319081249c2a44cf211ebd521e18c8a4296532a2c6518a9119762a3405a839b046e0c64594548587422c82a41cb73287e2d6aa3ec015002e29d274ac6ed1d2a51f2a40d48118213b763458edc9d2b1744a398f3f26de24944318e94a90331646118693186551fe5ff8bf717e64d9470b547d8ba21bb4a39936f124a218c70c947b8dda07040de86a11e7e3f82a3cc3c7091151de232895d011551d64dc86f10b6146be0388073235d0fbe397854d07dd155e0378556a8e71bb449051afa35e01d2a38c45d0de6249a584c5d7161151262339373002e004c54c51af8a8a46ba9e9d44927a64e22a37c403083a0d041898c06a8cb012c1e3866702a92a1614f9465195a2a12a36c0cf00d54f4ea248fad2775430635f85cb1216241c21190c10ade15949e9855ca8d31c54a34546b99421b14664890aa8d3342c035873c8cb7196c32a8c20a8cf22c47485465853e4a02a31ccc7060a120aa30c39717d540be47b902ea75316cc2975155a2aa251214dc5cb275a03ac2d0829b25651e3633388c30f1a13149d44f99925a31423c6c8c3275a3e649ad4247848e1e32a2fc193032a0d627a7cf4f184d517661b892d1875444644c91111011516e488848b03ae37e29d6c66d24c50a6e93e829aa0f730b461e90d127590c7e83d831f12815166413943aa8af0cbc1ff5095838a4252a2aca6d28a727b41bb54518d7e0cf2a27c5b717bd513641e842f1221512e00b91b685333c8442c8298a893371c1be45df94b20a542ef8a42944b1c2406a8a251519511e1dd8219050d51162e585fca8872fec1898bcca8830a4c1f0543f813e02645b184eb0a3550f6194844d28534b3ca144e378bda179406b8e3693ff07ec4ff5333803a1cbc99942d3841a0a74169543b8a8a2d32a1cca990d6e2a22a1bc72f0a9a3d7c7e2838ea86b05b435052198ba205cc19892191a3a100437782a500252576398832f12b950ce5a68f590a8a4b3aa18c331243150be42684ef0ed54bee95992faa85b004c883542987f60fe40b69428a37323dc8dc4b098e5e2c22a15c235109e4abaa14c29f00e9509e01d80390ee1336e1608cdaa84b12ec40d873c940f107448844bd940e12f2a11c0f70715507e27c8042a83b4d241c4532180e64c82a0dc0e50ab95066a0c821f198e242aa0cc2cd10561c8c10b90c10a8a4892a07c39124ea3fea8c1d18321e94f3635081912151168633685a0a6f70c843ae835b0e4a1c9c9bd524d8ea220b4926527581ce0d7a2d0c5cb0b413cfe31985250c590db632284eb06da3cfa514cbc7072e2f7a2abc5cb01da49d213cc2791452155a9e2c0cb1b15169e204831307b90b6611a82d88aaf146428d85570b4d4ece3a7829aa71b0e7c09a441988320b141fc40f5865203d29bbd2b31c054dbe3788cf2a6d330642758c3aa67316ac44c5303884a331a940c33125014bce2eb92ed8a9a12ac402859726d149d69598602a43305cc66291c907f61a84959819d0ac61b4a285cae10a1608828f8c3bd1fcd44160099104a32f005400b8013265a191454150bd865248627e2c8591f893f8652e86329c33005c75e8e189ebf152c42b8804936b11344da4edda392) (ReplayFast.packedGroup 6 0x39d42ac92790ab205d4a5a8a5d0fca0aec9bf866b1d4e20446848eeb11e637347778715296a1e5482088e7124a24841c884391ca621143518cc308122ac44818ba7170e2a844f38b7c99874c1c7778ba517823ac4661919e9d4f1c542e58795180230dc5dc8bd3040e0c4c6cb904111ce24945f58b9d072210e49fc4a5da806297473a4b018a1a166a52ec55924f22c04a5a82bb280605d4684930714ba3a8e49d8c3094bb1e5452e4e53a6f24efa52ec93b124a24848208be5181e2f3421c884514ba2e5a580d4b50576500c0ba85590f2a30dc62d8c1517a6365c5f588cb208224944908b9d0872211452ecb7d19863ae24accc9f18c10aeea5a94030576174479f85d128f50aee0ba8d092806156415d8e75220e52d43f28eeb260e3bbc3ca895910222974490884510221c543f293070f2a23cc5808dcd97922ebc9388be0960316dc5218a650eda2aee49d928294bb2fd45e38bad24e22f7a4acc715180223cc72990b0857715643ca895918be0aec6154959a806441c2ac907b28051d2e0098a748d37174434d869714ba4ec237ec2f504c1189662d884718c1155e04893e68a5b15c4421434b985a30f41018ba282eb25640ba93b30a5a0d2c0ba93b312b24acc10f90908a5b25640ba93b30aae156429645a18e4e1bf22aec21f1dd249f43ae452da76642a4770434b8aba24920bac55912b205d42d094b50fca0f0c1a585cb0c490d2ea5a85cb1fb20f0ca2a87e50ab2155c296834b151e007c49d8a888b4305d44ac94b507861f942e585590b4218968ac93cf01821a5c26488430bf649f22d0d4b50fca530c1e185cb0ab2155c1a5874b0a5b506c19380e515764aca1a5cb092942143a0bac17512b252d42ac87e90696515498385cb0f2a3f642d084ad0182133c262852d101e210c16882cf03c63a9c54f8a7514aa29fc5298a970e2a1cf41cc8101063208dc6e68a568b43172c7ec866b0b4217f4300804d0d7a0394580862512492c06021808d27510d2e4ac85590fd2172c1a580c1099e131442182d1059e3a9c3a5cfd9282d0d2e2ac94b50fd219ac2e5860101ca3f64a0b8fd30696239a0bac959296a0eb458093b30fb61d1c2e58321075a4c8495985fd0cde506c924855700ea1d2c10b875d0aca05d23a5c321075a4954798811c8e8f1d2c3a3937a960352d44ac85591d4624944908e7710d62c02798c321011e115c12e91b09d470c841d685cb1fb21a747e987e5279e505ca0d80e5256608649d34959a80639d4751872325e6500ca5a87d928fa174499993cd117619a479893c31bfe2562a3ed403296a3a8c3ec93b30ab24e4c490886d10d6143c584893b124a11748db53939bce24944908b0908ba116c435938f802a4e4a979d4b51d461f6c1d6832127661c8c9268ef926f617642eb8217271d0b6e19282da9dc31c8c3ae92f3043e085c912854b28fa4e04770808aa8fb21cca464fe780ea3f9c07381d711720c9c0a693c302453a8e751940328ab1744a5a94550fca51ee492892128f6394417c8e18a8ab1744a5a85590fd23cfe3328f3f1db218aaa05d3f11631500e2ac937e9ddb12e460d4b0188d6388c75e8d268577315461d86370b6e232c38a8c6d16fe2cfc57b8c19097213ac2d28e631dda3bfc36d86df1426284452c8d111a1a1cf475c82bb16013a8e7518559274339d49bf50b197722faca4390b0a48b308449d8c269d471564a5a8ea30fca4dfc83d9278a20f2494490845b08ba21ac877c01328f941ee492892108b611744358013002a4cb400b921328722a0c7808a989d4715647518edb98023b1649d8bfa9d47156493c88f30ab21fa4a5a871526fe34249838795077e379c4738925124214ac22d845d108a21ac584801324160054996910706323a3ca058a989a1315646cb937e99cb07ec06493a69593244c9bf488d98d21a564978c4e8ab315646338c4f137224bc6344559a96a26e43ef87e100a21f4c3ca8559177e306c6038c7518c21c5434a85cb2986315c7978c3d09d618fc4468bd90626081c564866f208a2fc471c83931d452b266308bbf040e301c204831309d62e8c9d08045073e2774558887b1a6632ec40782730a363b1475c488d987a3cbc5df869d17e2078c71c8319046e2e8c5368399020217ba34ad4b50fa626e42ac8c610fbe306c61684b90e2a31d460387e1177e1e5462b86b70d2a2f641898409040e00ac746941117460e4c61e90ef17e11a56a5a89b90ab230b463a8c570d6e1f7c60d864b0fa6318425c87151faa301c3f08edb111a3cbc5f8831920f51566a5a89b90fc21f4c3ef8795118a4dd45648c0515ee2cfc5bf8c1918be2ef438a8d090b96530c62a9355187613ac31f8ce517ae32dc1898d650b82170c2ac8ba10cde4114a608bee8ab313ac4628045073e458452b89bb13ae2844750826f141238a428d85590d2933962e58bbd180a1a748208bef163a33945d04d09a96a1f4c5648c5f0e2a231461594b50fa6317c3ef8c19180a26e49ba87e10f2a34245eb9403062616dc9228c3b0cd24ccaa01cbd7196e0c4ca544d09a96a1f4c4dc93750fc21f7c76d888d25a9078e07583c50cde078a564d4b50fa6327ca5a87df1a12530c46289b90fc21f4c3ca892f1766303c5fd8c3109d651547e1940325062f946fb839315922992a01c92f181e13ac5b58b2b15c61c5446290451abe))) (q (q (ReplayFast.packedGroup 6 0x31944a7871518ba514c6e29294a8a7371c38a8c5d27be0df442a9470929f33e463c8c531852300c9af817528a621d449a894f2711514e61c8c6b28c6514a02ec5af00b9518e6e38c6a8d73035c35c85e6a8a7314c18985b718e20df447984090d6e36b44be8e531b2e28ac54d89d7095a2fb48e58903173e203ca298d1703f61cec3af8c5ca8a70e441c98bbb06163e94882909903aa1222a23c0d70bcd50ae40a82091a150b963ce82e4a3cf1c748f3436d8f4a0db29f4c04b27d141ee2db907a944b19445124cd586223352770c0191dc11d1e3a48746a16f02d485b539f8dde4e7a482c9051ee5444e3ea9112a4f710ac93d4eb98f363ae2980c8c5285539a605a8e68a5fb16e498050d5a46e4bf2830c32d21a940068309000a6332194a3987291ce2368449086f701421e4c05e82f1101a411c2b290e080431e7401052d5872a4c62749c8cf1d250b9646682e49cdb233c736516191964582921d24325a9479e46791e68e7302d439c410991960422594c7a7165146be9ef91ae86db233c1b653e98cda4fa291dc0b5247541ee325907aa88b233ca294977873e25da745c79d1d153b861968ee08e8f1c843a34adb816a2b6a9b1d23728c5273e04e89cea407113c90150b78c7642da907c017241d4c5e3969362a623233498b4905920a4c426f4c6f51bd14a3611b928ca4f701bc93d4add8f522b728a1c7a92285484e00b9212a8731c8ca4d542f918e50ba90dc44f24353ae64658eb89d1f2334747542b8f3a50aaa07d40f20214ee60e293b88f23194c3c84e698ca239a2122c01d04891c2632e8708a60323c49805101919a4402904c01d2411417e800905e9c2702d4709429980de0a623c6c5c90f191a4e31c8692a83721b4a3b5419860a511a15ac8b50569500641e918e89eb23cc27a4f43816a3d0a97ec2d125f939363968e4ca1071c9c84152b18c7e4ac2829c8c920a5237e05a88de842b1c9c10a538b8d7e51129bac3a727154ca61929328a487244c9ba507d864641f25a2c49b168948de1689242834732cc4b48c9103462502713c3c71c4d3da606b86b9246d08e64158f688347212c11c876c82c7068c0b153df90464f7a9e6c0ad05bd4c86391882b0eae4c843ac4f858e4620aca0c87588c5b18b47c28632a09f4c2c9b08c37173a4d4c8274fe1a8022fa27b3cc5b17a62e7460a802b17713b6676c8c608b6322747d285b099f33cac67c4d5d9ece307267cc17511c651ec1d98d5d19f20f241df85d102ea199439193cd0d3622ec68189b103d60882431c921124a4dbc4318fe0a7f74fec3d487a117714fee60a87a317554e867f7821d249f0a4414682ff04c1467e711828e9df31c8c77c4fef842e493a67cc1751a9e05d46968cf89d97467c5c34cd581aa0e5466a4cf99fde4e847f78c3b1856315431b8bef17ae35740ba93fb18ea2c74391882304221d5c47684ad174233e47658b7ca7f724949b78e669fdf3fbc9bf8eef02ea249449088e508b611741c883cb10d6506a7f7ceef1aba05d4a1c834b9dde1c8c41187570eb212b40fd821111da524c1a58b8d17ea2feca02936517862f6c1ca8d7686973bbc7f793fb069630c27f7cfc3291a3e044978be51fde2e5aa49d0fb0616149c44e548d985a2f645f88fef174523b633888eca8fb27945be5439924a36b4472936f08ba0e441e5941ba926005c7fc932d002a004c8eb943904062a62108c21127531c8c41187570eb24ebc89953a7879a23aa9bdc72310461d5c3ac93af043e085c91242118e46208c3ab8759275e086c1089224a6434ebc8e8d3ed283543ae0cb81c6a1d334b45f74e758c7216dc46587151ce93fbe18c8409072a47423c8c39f0f2139d68758fee9abb357473a8d5d124221146cb90e928f60e441df83c91dd649e49bd893b1022313c5e6932117c94dee6318bd317d62ee438a88cd16421e746898e8ea64349c45d94fe18ba2199470c81bd03823f8435050e9937235727cccc551f32315a86dc2cd00e935760ba932128f60e441e483b307964a8497990db18aa31345fd8c57179a2ecc5f29283164210fc6ae900aa1b73bbc86d88e30cca43a286dd37b274e1adc9d44fef8b6e1c544b98ce709721e6c75c90db0e7a21147f7547b82ea2392a2ac0b9031a03c2658c30f116232c41ac541b946e202aa01cc07180a24bc5fd53f98e2a12e472953e797e22f745f094bb17cd4f3e2b88569113943a6965937b21d24efe4978c06a1d324bc9c98fc318c22efc8748c1aa7533bbc9bd93a706964d945e193a51aee2e329d3cc7518762c749d3434b9f8624bc9c98bf1177e0e4c1a553a79dde2bdc59f8b7f18be31d45f78bbd26aa2f5c38a937507263a4a9c9c4091f854dee8488c2aa6f323941e5867511c54cce7e18bd6a64305d46a752f3911a319a8dbc7a9176946c662a8c4d17f646ec60787151ebd441e9aa93d8a1633e0c6155091925e30b283dc4eb0b4a3bfa79fc3931aed3ba6473814d0ce93b8608b92549db32f6460d8bbf00562e8a0bacf2b02e93a9e3328d5e9ca746142f24e4397b2306c5df90d123d5373625c8a329a1324d4627417582ea15646318c67198724ec6274a5d9c86313a15dc393073e2e2a0bad4031cea15640ba940327664e4c49d89251242379c22d845d10d62c248db4109a1d604220bad4b5057605d468392f11db2500a0bac55926fe) (ReplayFast.packedGroup 6 0x1d2c8b290ef0ed33f9c19881730ed145960b88eaf226d1d2e232937308ce005c3a55137811e1bcca3a8fed8a9a0e3a7f3c86d054a506c3978fdd8a9a20324d8c6f1239a152c4358d01270a4e1c35089b10a5a0fd44044fcd88ca51227afc9b10a593d3e397928e9ceb51b419f49598a9650d4a4448d79e9e30b22aed2ff091510ae47988f718e907de0fb842b18e6314ca68837c885707dc795929508564dbc767909911ad10ae492936f21310d2e391913683ef33e4795834b042247dc0fb8f2b0e2633e438a842b12b2317c9bf83bf0ab9256610881f723ee10ac795937f042207dc8fb842b0e2a25544ac4cdd97e22efc5d194a9046e0e640808fcc8abb208c9ef87d30eae1c049bd84d1038a4bfc918442b8e2a3cac450871319f21bc437993bf2942145c67c86f10de60efc472842b0f2a5364a6586350daa49e47a887d92766014433a850f29921adc49d8beb177230549a78b09046e1a4c51c8a3d1a5e32ec7278773019221142ae8923292e01c47f3476fa91e248a215d2110fbe46bc33a41f799f2534c8fb8f2b0ede4dfc3b78f2b28061dbc67c81f70e0233743b78f2b29823cac67c876f1ebe3cbc36a85b71cea25547af88f30b6e1dbc7978f2b19f21b546a787e10fbe4e448d886b727ce0c646b284eb125e306a0fbcf5f0ede3cac1df8cf9038a070c0dc8c8b090a122421592ff08522554a608f2f19f21b542db81f71ceb315463a8bef248618dc47b94dd28a62e820fbc30b1e5e33e47ee86d51cea222c44785451fda07dc4044e7591e616dc475863522ca514c8d886b7125e4f9c6308c1b063239d28b2c8f3262a24bc8b2531597e253745d1516597ca53745cb4f5f8ede3cac8584cdda20634b46af92590fbe19d493d869d116a52223b7cf2b077e33e436a86f10de623948b2947729b20efc4728517277e532c98387950c6a16dc66e8f510fb21dbc4799307262a3d7c607531591e624ec98a476f9cce2fbc5de93d91832248c11b8a3d09d6211465d876ea62b4c1ca438beb177230549a78a65220133762db8635294223cc98a8be50632537466e8d64a62b23cc35b893b262953661df84592556253ca0453158b6e232c31a8c5b17d62a9ca6e8c150ce22e728b2c5170c6a33e437986f10daa371c8b2931529b248443ef8e61260e4cb4905949b11e616dc18c92c2a3ef33e45e694e317a647dc49a8bd8a3ef33e47fcc6f10de63fe48fb910ea9c7371c5eb8fc30de21bcc908910ea9c30f0c7b854df9df21a72a6ec319297e3872a6dc80f112953669d38ebd010e349a9d3c46911ad253e17b892284230844629894f274e31cc9ac94d19b8e24d463553a78de23b3c84c91f6a2af1f849d34f1b8fca238a176c847123908464a782ed1e5608441a5d4d125e5084679588ad0e2a3c6c9bf86d51b8e0844a29834b298108466e3833522ae1f4c108434b9b8e0cd4985915722061f4c1a58c7517422fbc58e8e1d29af3a045be54d587920c2c7d38701038a3dfa8abc95918bd3c6e38a86f10de64efc78d8f2b192a004c00b944b002a455a78dc6f30de21b546e39211262a004c00b932d002a39848d78a7f14ea102425491032415226e44d8f1b112946be0098017002a46bc53a42ed929e0bb4a69cc4f29a231a4795892f18cd534637886f3192a1122176c2ed129d533e49a8c36a99b30045fd86bb926a301a176c2ed0d76452e795937e85db1bc4379914b260e232c1d984591abe4cb44918e2305da0e1c1c68489065a05047e8514b8de61bc48a59477992a476a8a5c6bb0de21bcc9df86d528ee452ca65cc952659452e795914b29933254a25514b8b6e0f2c31b914b1cce239447389230f2a19c44228ef509d630628a5c6370b6e0f2c189840911e61adc4be8d6512762a6c9a789032296325490954778de61bc436a8f2b261651dca62cc31296b30ec49d8c36a8ef51dca50ce611cce47daa3bc5b7062610244798a43116628e44a6909b01ee51dc5cb944b1c3a383c5f28afd176551de18985b711e625f451586b7239624ec5ce53bf992a51ea35dc6bb1e5e232c9b786f324224cb235dcdc70d7630145fd93bf262b1bc4379921123b51aee19a8dc70daa0c4c35d93152942514c9c894c1062652d463a9477183152d62db831311e635942758c1b125e303aa50d3150796371c36a86f10de648440098ebd002e512c99680151cc200f431b85b711e605546b2867109d6526a98acdc718563e0c8b2c6f10de64844a3d46bb9b8e1b54a5090b1296a5304881930b06261b542db931516562dac5cb8c5718aa313406a88f7205e1024459897d14722534515909b068a45948e580fb0d7601aa98ad30b06261b54a628c7511ee4c542758c19298f1f7c69654c58b6e0c4c35b88f312fa24bc51594c3a3962e8aa5ad30b296a530661e8c31297724bc61d54b5a96a2e5c62a8be5081212a2a5ac313296a2bdc5bf8b3f18ea2e8458e8bef11ee0e5474954b58b6e0c4c4798a43125e28e4a54cba31c3a2fc2a50c6d50de21bcc908932d23ae51eca50920b07661164a0454a1895210246e38e60a8f7004c00b947aa937004c00b80151505438e25490e3224952361e68f50a8f7005454c42438fca090aa3bc4eb11ee4c52a39c6a3067951c68769468a8c715ac2d94253802a0cac99f82531175514e3ef88eca35f42cc8d745c18b8213b46b2494f99f2)) (q (ReplayFast.packedGroup 6 0x3cac0fb862d19f21bbc37585d10d3a1ddc8a58fab1316209c1df8fd91a9e145c3ca86350c3e2a2457388b7064e022c2a68b0927da15bc3444ae79e9e2b9c58c4a89951251ea573c8590606022c0708f211fea444417884889513476ca4d920b0f7a50b48eb8449282643ba413ceef15124b2c42c830311361e547e18f83104e2e5c9418bb3181e3134103897694fb2f647c88bd68eef18b40fb914b1f562c0c3e993a88d3b3cac0fb862d19f21bbc37585d1076629f43bb8fab13161a7448691db221e0c4c544490d860611544864a89a936512ca3d942d23ae443c01590ee8eef483c22a8dd92246505c7a7872f0a9a1ddc7af8efb150701c4037884294fb3cac4fcd10326fd209e7e18f83125e2fc41888ed88d372b9c5978b6f196919e6021803f0c6518b60fb862d1e22452a316cf2b0cf24a040fb85d10d36452c31689f9104e29f253fd1730cd21b4a53ed12713162a6452a8a8314ea29f454b8a7f0da608dc1cc84b9008a3d6c0fd8e8a904f1bbc3759219089e004a369ca9914aa2a0c53a8a97151229fc9188a808c5b07dc2e886d3224e18b2369c5d10da518b60fb862d0a8a209c8b8943700851a6e79581f719724dfa316c1f70ba218b434d4cc7872a3a4233cc1f71f5619e49bf46d3a43205cc228844f1a3a3862316c6d302da1a84316854d007d19e61e48dc1083a0dbc4c58cc726c60c1433c5281889a0ca41d981f7269e37642e889e303e63d3c20f4905920a0dba3a5c11507721d2c8325243849a0a3a581c5d10fa61c8c411937b11761d643328349160545966338c5f0e2a4592053c727014d27e6397854d253621644fc5231862200aa90dcc2b17424b2c5eb8c5f177a30648d7c8b10f21461608c8ebca2e317449d886a0a2cb1e6c6865127865e449a7e2cfc51812193c5c74fc58c9619645c84cb98ba21c8c9478823275e3f1465c86a10d3e4a6c6f2510790721d5a873c5350a66159c2d950bd8fb60f0c9d050b1876e3d1282bcc07185a315c5ec83131db13fe69fd8c63176e1eec6094f55876e3d4279ec3b71e95127e299849f1cad3c5e37586ef002a4e7a69cc0d51acd33761668228950b045469c44df8ade137a3a5c0a10715107e01f8041071507de46881f7083e1d2c2298f55270d24362448483032a07623a5c41f186230f48a58dc7297519e624584511579111e8c28e1e883f23440fb8f3d0e96111c1918f5b082e107c2298f1919b60fe220fc74b1b8e4bcc3a58dc721623cf433c8c4d0e2a3cf462688d103ee24342db8f2f088e3d6c3a5841f1f5628b41118db72722303c03994bc8cf3111c46881f70e963cf431b85b7077e0c8c20b8f5b1b8e107c51686791f56088c414892f150919e662f8679183128b63ef8d4e8cf31c543cd8d7e888f1d2c6e388751e7a23440fb844708a619e4908936f124a490c91884491cc21b5451690ef28961adc55391252936514c78b44478e96371c979874b1b8e42c43a590bd1e5e3cf46e3887511a207dc2db8cdd179a24345958c4d18ae31545f287150622290c4be89bd13ca299452b8fab17664a0c103879d07264c045b2826b06e250bc22389ce99bb16dc3a590bd1e5e3cf46e388d103ee0f3c31b8ff90d6e3eac82b871519ba1b745ec8bbf17e2081c3ce83930622390c6bb9453174533767d586b70c6e16dc5538fc3125e306ca29931519b9415e4978c609ff318dc2db8bd718be2bdc9aa87151ff2514c60c910709721e6c51c935720ae296418587e1108a536c39e50bd91a207dc194844d2852209ca1d83b307124d3c92c8d2d1abe3d3c12e87df0116043433a474b91a207dc3a58f5b082e0efc8a5845311ca486c241828326393fe65bf8bef1e7e2e827aac453083a0dbc3618eb3a61e2412715cbbf1c562e8a3a5cf3d11a207dc795914b08a624944d88769235e48c43a590bd0daa3fe47598017289651ec75e8a2d0d6e004c5539125007a526c8eb83cb0ce2055279fc3110b6e388451c829525a93cf679f83bf213a3cfc1df88d103ee0c8c20b83591eb6087c7aa8f3d0a2e114c95f814521cd40262a593850d3d3cfe6e288d103ee402443a87d31e7e114c33c9211248623949b7892524620f2c36a8a2d1cc2512c8eb86b722493cfe80488d11e7e07da824c3cb0ce93cfe88187d31b8a1c8c9ef928f10463f143ac916527522b84a298837098e4b3c94092ed20923cfca3d917115314126a25917115113cfe2db872310461d640fd90490d6e24bc5ec8bbf17460c4479f52ed9cc22a3c8b8c451286545963e9830b2926419c44e504997de24bc5f850099b8a23440fb8f3d08a61da491891cd1d66398400b90489e7b37149bf441f86461cc41538f3d2012215c00a817107fe516420f49b38b6e26ca79ec859054a4022759c769002a4dcc8b247778bae15343bb92ed27da45c47594837906e3cf2963c7230646085c9634d0580de087c68250e7a1ce23929dfc75d01821d629c3c769239a459499650bd8ed247348b28448945b021c00b8ebd241642f45164d6d8de235b29a7c329070d3f7e2758fdea62b0c445f84f17973a3c5c9b7923123ad4c0e256928f8fa60d2a921cbd31e2e4dbc88792318de6119c49250a5895a0d2a7e6d0a529624b2233ccf1726de3f3433c947aa36351ac8d851f7807600dc01c91e4a363241c9818908a35f26c43b48e611fcf119c8b2474b9362) (ReplayFast.packedGroup 6 0x4b8e9718c36a07b18d481e9390a7034db49ed4615934e18529bdc7210f7e1e22992c32306b1196e32d8b910c9a2e5a73acd2f052a39d42f2484b90964c929b9c1ef04b54dbe11b8270a6c7389c9abc1e704c14d065f5839717a54a064b68969128e4a0408182e0a65f1cb458c46db89de1b6a992c23d255d22f612888bca44300ec01b922116454a064ba89410206025236dc6db2281462e3dc8c6b2502316a3dcc7b923162eea64bcc21192e3132815c72120553bc65fa8bfb17fa3b245f94eb5989e1e7c62846df8dbe3bc268cceb51a314c562848792a5e71f043908f90a5db021c5a4497b806e25ea79bc7290f9e3d7a376c0c503ee1ca443686f30de21bb417a82f11b462d2440687cd1e6d29ce4a38a72886f120c24492cf25fe0b440cac195086d48269048c130f623162965c31925954b8e4678beaa5ab2fec31b8bf6a597233c6b252bf989e3084607869318614ade6108e4f186104be394812ea537313449c8c5ea34319b48d05289907242ea8bacb4f22ea2d2a940c7b3177149ce3ee92e29ffb4fac7fe8b88817702ec2c04fb1878e3ec2919cc6d17a6102460051b7a36e2ffa90cc4fb09553ca61c98bec818b48644dc92191e52031494a52318e46218a75ccc311d72313290cc0c50de21bcc81d8c951d9d170638d85c0860f0c1c10c8290a41f01440a652098f321e946084ecf9d9e473e9e3944aa37b34d428e51b797a2102463351598aca243a05ec6f10de602f2891c32f0b0128560ea8a14a18b0cbc9a850c186564d42836d1cf21cd3f3639190f69f83006c00e83331fa53b8e06f86009adb4564404874da2b21d344064a7b8cde29ea6aad0c5271533862e586bf2182242c86291bd0c052a063358f1a9343005c0098087002a2682062cd6d018a3f3464a80128a8f1f646aa40c5818a2a047e0872f0e6240ec547808d192a3f347ef40c59f9a031464a8d6d002903162e588bb1f9a151c0628c9500261bc467045479f9a172c83686f1011a151c63b8ee2a0db2a047e6903b192a005c9de8e609fbf24eca254ef3869e13ac4568f26953f190c3d18fde95033f3482085cb26de4bac9088fab002a50b475e80170026526c8eb804325122a7c3238769089213ac77988bb061e2a043e98a7520921c541a78a96a09311641d9901e869f13ac4658237073204041a79100950334b46a78a9706662a0411b8c770daa3dea3b4c7c70ed13bce38986472422004c00b80150e5221544dc844922fa1b542758a971de644027e6c6f3248d3d7e434923289af340c835822100e6135a6f8c251076e38bc79c4b5d97e630043dd8ba88a2b3d7c2508f90818307dc28a80c095db4c9458c487197ee2fd49b28bdb1c422e3212ac1f7076a095437984671ec11da642d92b68ddf114c7384255876a07dc37786ed0de209543e6887115da1da2438c01d002a14244388b5c8ed30ed437781f70de21da400b80871343010c5a44255876a1bbc37881f704aa2684576c769002529fe1e28b0c84ab1cb4197801526e621c412a49a1876a1bbc37881f70ed2005c39488268ddf07dc39481f7076a1bbc4d08865017926861da8a9d03ed1bbe232906c876b07dc39483b482871c8445a85010cca127c31788e90286013230fccf524e50ed61da81f722461f1c30f8171038a1bbc7578fcc8ddf0ed430f81f722461f1c37794d5038a05c404789e310a63abc5764689a092239230fc1f7076a448c3e391db0e021a242e8861e8d1337c400a461f83ee448c3e383b523b63e44380861f11d60ecc69585010d1214146d18d4f236e268453f51efa1a23f9a4d0c2f31341476e2ca85990f1147366378c610f5a306a28ac56f0a2946de380932f1f210bce17782f30f1546c66139361233f316c5ce8bb90f2230528b8cc2d298630f2414c29f1052201a1dac1f70e520ed289bc787112d25668b98c2a876b256489181f70f8e0ed489b9170a2e7315431b8c3a92b3448c1da81f70f8e45cc9c28958a2e707dc8b8c4511b4544de2a588671a0139362c9858f1c99448e8d8937e9f9b175c2ec88269b473e440508cfb0f150ed689191b1286207dc3e38729076a21743c485031f990ed60fb87c7076a0cbc4298254876b46c40fb87c70769209e02080430f1d0ed6a188827076a214c79080bd165a05b49c08da2a24707dc9bf911193c2241280ec699172d3fb65e7831117cd3f9e6168c1b17b22efc5d1879118c13f364ae808c876b50c441391ef002e005402183b527e53d9e27d920889b73d9c62842558f1609540f784db256d3e463c78e230f113d7e2c9858f0f113bee3c585970f1d3b7e27585ba936326c45d04e958622407271ac7151af238d270cc5b71c41268619889a09b6f36dc60891b718b13706167822699f300748354ccd985a30f45f88bd909522e8a65cc19309152c2602782909607513c5f04ae780e61594666469986221a624d8c92d1739218e3ad82cf0ead209e3bb817128623abc0444777811e02447f6469d879a24fa0fbc1f70ba218b4376869d0cca3b7c9a0469d83ee18b4376869d1d2a218c471469d83ee18b43768cf90d3a46c44d881f70c5a1bb467c91b10eee17443b48e188eef02447f3469d83ee18b43768cf90ba23f3405387690d3a44dc70c469d8ba201648e683f31a391a261e490fb06161f84334889b009e467a316c1f71e5618b4788937e8c5b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa3a123c10b0ce20f1c025824701ba004c6a382ff1fe20a3c71192950b5e225c2b78530848f042c3388ff100960f1c123810b0ce24a54124c3c700960c1c03a83c700960c2c2d78e250a62130c020410b807e0f1c025815302163ec406e81d50492148c297824709f2163428f858d0a5e00fc7d881d500960f1c0a980eb0fa23b3c9de80171cad147e28f92610a66439c2b3830700e91636124851f007e3ec402583c702a6037408585230a5e075412384f9008613ec250801715fa0bfc930924f051e086471182ef00ea15ac40444f98c6213e465e455d84320c14713452f9eca092401f804b078e054c06e8ff1252a0f1c025830b0b5a0a3c713853503ce13dc02045238492012c291851f2005148e01f8fb103aa012c1e3815301ba127c123941f00960f1c01f8fb103aa091c24f85230a5d091e1078247002914be124804b078e00fc0a980dd01d62db40208a8f1a8234fc29787e30fca481a297d3a11cad148e24f85d30c5d127e37d80bd0e010926085813b885a330204bc2f705de49ba01fc03f04921f941c780970f1a042c291842d128a043648485710d99042e1e380e703ae3e5a04bc249007e0f1c0258097021a0c84085849f01ce04ec291842d049a2a1c9f88219050601d424084c3269213dc7d145238492147e3f28ff0893f025c12487e50fc64dd494a410b807e0f1c07592ad0c0233642b693ac812f00fc1e3810b012e03ac95681d50c024eb4091856d2761042e12487e50fc600fc1e3804b0216499c091813b064e365494a438f817a4f4a085c2490fca44643f1849f007e0f1c0258091011e042c0e081d503863e5c073852f0a3e148c28884a10aba16341c78dab0d9516360ba86cb085a12122aec1c1069a15cc65092948a5f07041a687e50fc615749f884c30a5e15a42b59295085a243a2aec7e50fc6093494a44fd8b7216dc617424d841e0c9421693308493127c01f83c7009609240488113022207549d08097049a007472c424d849200fc1e381d51f2e012c24f80e70aba14cc04881130222493c2528351238a22ea124c49f007e0f1c025858d1f2e39bc68d824d1d7a13f480184f70b2e092400c8327021a3654130828f08f2249c1be424d807e39bc24f83c700960bfc713828f041e093498d810f09f2189c31486788b1b127c01f83c7009603ac06e80e7027616349f8855d0a6613dc27c8ebd02460bfc921458d803a083c7f78d3b002a092427e8e568abb4fc426192ff00ea0c149cf449f807e0f1c02587d11eda4ef42ae8ebd09fe39bc29a853301d603749f8858d098e127c6f6899f024515763e883c700963db401f810b038207540448f9709f6039c29a85330ace0d3697f949100e900fe1e3804b0ce20d343e88f6d0aba02442d4842d25fe00fc9d4455d80960f1c1a687d1277a04fc0a08ebd09fe4f1c97f855d06be09d43c788b719b14f1e1a687d1009600fc23653bd849e0bfc14753a98216022427d8531264716bc94a45a9827e0d343e883c700963db40a0835f271e3af408581c1011246ac24084fb04ea1e3a236c4ff025f16a4298403f827e0d3409787d1078e012c7b681410ce2130c01f8327254a04346ca846d06b148ae13a848a88db1f4420b8f61051e093c2364f6186164a52339c6731a4504be1a687d1027e0f1c097835f1c4e11c4738467389a23b52097c34d0fa20f1c0258f6d025e0bfc13a8672825f1f44147824f025e11740e18f6092ff311462891b5186d04be991812e8ce719cc75e810b011246ac915434d869a0f1c09f8667028225fc242845d08b2048c6cfc32706b125fe1a683c7028219c42168ff1252a0c2c6cf8e2512fe11740504ff18fc64a521a6c3c7027e19c41a6835f09bb10b41be434d878e19c409f866727523fc41be92ff1b2a4dd4193812303822854141834d09b94ea645b93a89fe319c41be820f277a00fc333813f078e012c2168d9526ea22e409181c1142a0a0c1a68ff0a77b04fc33883c7064e4ea66ca837c89bb199c107821d027e050433683c700964bfc9cf830b275214c426e801b27ae048a9d4c6670b6602449d4812327630c9c66c53a9864233629cfd38f051e12041c28260a71f024c04782ff051e02842404e6f878e012c7cb85350a66075c2b38d47a5fe39bc03a434d878e012c1a6810f09fa13e4089803f1a8e3af21a6c3c700960d341478e2703ce4e3c98d8f1f021a093475e84f704914c6e1308093011e4c6a9c7c327064209840478122869b0f1c0258d5b271e0c9c1908325249e048c1a681c103aa12129c7c30b078e36541c15387a8ba30f2124c03f0246083c124828c88db11b424452d1817a4b4298dc5110036048a952c10b1e7307547b74e2f9e72094471740af815e060c654506781da01bc1df89551ffe22e498d84cd0c063c949bf489d877e3ffa0abc0ed078a19bc95281568a4f1d5c7d2889d0a4e419a9c2c5b9189510861918359084203b416780749fd302f45fc423b8b7e08ea0fac0bd101a07d47f4918d0126023c9684fad8e4642a43ae821f042e48947b4c56300e93bb67d693889d9f1c843e28f908de330b47768c608ddb005c9c740c588c6249205ec0c50de207dc73888650e52248437680bc8de3325479592950de226e265ac5b7072e4c445468a8b14b234bc14a899b25723da480d86db0dbe32d2379c1d528f11bc637886f31d9d) (q (ReplayFast.packedGroup 6 0x41048eb4f418f7a3ce649a944a9d9f005400b80131d9e2a62771c5e106853b3e32e863511ce512c32783cb23ad39ee2e48fe48cbb441400a80170026010c75e8e7b2936465c328865d153236148eb4e7ba20a005400b801300863af4a258e7b0c9a34c454c4e79843a43ba737c835120d3966300856d1e19395e9ab82909c9f30b435b8c749c5f225c8a98c489be318a40e18f909bbb366c6ee893518c137764c78df11bba381649a8ba29be342b449a8c1a9bbb193c35285b91bba12e42d285e5146234cc8478935177d0de63e78321264e0de46f84aaf8e422abc8254dfb86a6141412887c50e423bec45e9061104e0cac7969083230937b62168dfa95e348dc0ce872f0eba15b424d8af100e936ae2e684cd0c0648dc3ae4d9f817a2f8c6228d8d90aa45f22becb67017a2e0a004c8f1001202b497e91930afa14ea69dc8f11a7534f636e86d71a772fc405e8be29a3724d45f84d1987522a7a13bd04b0a0a447439087c11a7a079c13b84d699cb01bc3684b6d8a562e6257ecc750db23122543c7c715712a066188c3b0d4e30ba05bcb19016e2bb253dc25504c128564ce813693f7308464b82490bc9263661885b718411c0686880bd09fb1c0427e8c1c912f306425c8c5e81e303c40cd8910907336947888d028e0313f47a046fd971a2fcc5fb8ba926ca511237dd37b10ba4bca33cc7c71a9d19ce04081388c4f15744fd809124a116a629f925082371984297811b0ab916369f280748abb19842e4855c8ad719842e48a811b4a239c53d87db0f9e0f0c1db852f023615768cc8d06823719842e4811b0a7f02440e189fb25e1046e928811b0bfe006c36384d88a5f172430088d3016e006c68394070c5d14ae08088cf0c8646d2291c66f0b9e3b8a28fc909121620cc79244f18cde239a261d2b1189511ce08a8154875328444cd92b0869b0cc4891430198c21c8c1ea908920423e2c6c841278622295c5308ca306ce2534156826f024e0d0a130ca23189231543528c2a84933f146078653172d06ae1cb83110f6248ea09dc7cf11c9041e1dc86d7064204ec63686a7020e3d9460a9045184e2a9c63187290f9e38ba083c107208a1cc419086070cfa1ff2083c733049204ec63686a711e20c841dc8361024a16fc36b8aef166e2c6406480eb01ba309c20f86371c9e12345158a030cfe1a0408388c704c231ba083ce4f1462339c515899b1366426c879857b0356041c4c68a1d21b2509429d413b93320c0419083b90dae181c33e87330ce219bc60a8c270d4a2a9c631872911763b4458c80e702750c0619086d71eca30544cc866f184e1a945538c6305e31ca43e78df084c30c841dc8733208637d422c813f2556381458c424d8cfa18d4338866f182a309c25c86a5204509263ca8db90ce226fa123cce50bd108666038bf717b62fec5e18f95171905260e1849e825f1c846f6835308ae33ea085cc2924b613f42f3409780960f1c9de830b09e2389c04381d5012e0b342454097809600fc18583c709e2389c125809703aa01d4379848b038206640a6409780e201cc2d7822709a220e489b8530807f0f1c025803f0a46025c3e893bd1eda052403a810b061613c4713812f010e07540a680dd049213ec782412f8b5e11b442e856f112d042e085866d0a46052403a803f012e012c1e387d1277a04bc19380dd254a004c3398f6f09fe11b468c856f04320a3c123841714e2202402580970fa20f1c9de812f01ba4a944338012848f0f1c09780dd1b3d086623f8358825f0864291814900ea025c1e3804b0fa23db40858671048e04bc27d93b6848f130c9db412f8432148c0a48075012e0f1c02587d11eda4ef40858671007e4edc0978f3902160514291814900ea012c04b87d10a6215ac3368ed51a320f1c395878f048e0d5491542478292025c1e3804b0fa23db444192248433148c0a48075012e0f1c02587d11eda4ef4239826101ba0b7427d84c30a61052604b87d10ab9025e291810b0cda0f1c0258247085a0c0404b852b0a4a05246a3807501ba051410c9419049a0d341d486fc829310b41e381491b2a525419382dd0a42158c8ac4149885a0f1c06e8145049a0b740a482ff09020be4178872f24dd052606e824d05ba051421683c70292147c1ab88b711721d8a28fc4f9012221cc03982830902114465085432619052606e824d05ba051421680170a7e148428f81488a4322dc45c84aa8a3f10b41e384f78506122a04bc2470a46042c33683c70096025c18282ff00ea098406e824d05ba11cc2618e790a62128c27b88ba89f3117424244f786420d449274261885a00fc1e3804b1b2a3dbca4a832703aa04bc16e4097848e148c1e3804b051e09849ba8d95060e22dc04b42618a46389c10c8075041e0f1c025828f048e10b408580dd028a3c149c78261025d11ce21685690ad6243a180c42d0a46042c33683c706161f8c6e38df928b648042b486cc825f130c00b84f7025d091e0858671007e091c2928521252a0c2c1be8df506020c1a130c27509f20982123c10b08e60514291851f048e024c3388ff11ec20c1c71383551c8111ce291851f048e024c0858671007e0f1c7b78ff11ec20c1c6c6832108e60d62291c03f078e039c0eb8f6e8a3f00fc02583c703aa0534047810b0ce23fc47b08e27060e0d5427cc45714290c1e1e3804b26c6) (ReplayFast.packedGroup 6 0x291401e8a01006636148eb803f078e443c0088397003e03240a2834306823f940fd82b9265a127c1438f43236a351423c84ed020633b4493820b1c7d007e00b801500260ccca4d803f221e00445488cbb1d7a021c007920b2896055488280b50cba2914500803314aa29d49f4867b28ca2a643f1932d196a212c00f4d859516266c5468d2f241602f45b4944b02aa441400a80170026010c75e8cbd84764cb46988a9923aa2b0688782dd239d2956545899b151a34bc75e8087001e482c05e8b69289605548828015002e004c02187dd0cf6475c0ec823b00e24cb4691910f1a62475454c467b8ec23af4043800f289605548828017002a004c183830b22c50cce545899b151a0a5469780bd16d2512c0aa91050cba005400b801300863af4958932d0cf6475c6c28a990d4a16e42f284b921de24f4376830b0fae0cca33dca8b133602f45b4944b25624cb42898a8d1a5e055432e8017002a004c0928a55153219ec35291d50b723f942f385e5221e22e406484b91cf24fba52ac155220a268681d91ce8ed31c2406a8ac08bb705548828015002e004c02180870f2a1eac3cf90ef08921c843c74333802e0054009803d010e0a3c145839107760ebc1e381fb221e482c8eb83111d21055600b80150026055400f8f41002a004c00b8ebd010e367488783330ed22a5a199c0150026005c0aa801f0bb632f419980bd20bd176e00b80150026176c52a83331ae1176e00b8015002629d40aa801f134211243cb8011083e4cb446585da8667107c99689a10892232c00a8013002e055400f8ebd010e1e546ce910f00221da4905833329361f943ec942d14ea176e11b8393040e176c547887f14b20a54531cea114c60cfa43fc9bd14ca09ac43f92ae8bb7005c00a801314ea26842248155003e291401992131ec10cce00a8013002e055400f8cbd010e3af43b48d9d017a2da44d08449083e4cb400a8013002e055400f903b2896127c54c85db0dae398c63b90ef066601626cec0150026005c0aa801f05ba32f67ef8e60934332f44d087bc997b005400b801302aa3ce400f4a8996921122369c8cb1dfa1dca20fca892416107ca25866923ae199400a8017002639ec54c8155003e24d449d87bd151e02f416e8b69221e16e43528311072a35dc0fd8cbd0792238411c86d2997b005400b801302aa007c20f944b12762a3c49a87bd0cd2475c73d8a991512482c16e910f017a2da48ea8a35129a1a64201890b121215c4366806f101e2af435285b90cca526c32e88e509160c343ed87cf14ea38342244a89a8960054009801702aa007c75e8087126a1ef43b4c3b30a4f11641c6441f802e004c00a8fe50ba22da473d8a9928961a942da8155003e262c28b88e71abe475c88783910792482c8ea83111aee50b451a8207129a43bc34c840312760f545474155883e482c32e8015002e004c01e8087056a055405e876916d2112446685271a9e443c1888a89265a36947858a991cc216e435688f11e22526c9fc90ef09ae262c38991d7088e512a544c1550a4e353c88780bd16d2107c9058015002e004c544949b25d6514ca258a9923ae1a9436b9124951305542938d4f221e107c9058769089223340438017002a004c01e82b5285a3bcc8eb8a4b87962392293c087002e0054009803d056a50b420f920b02aa1da42248237119a02f45b487950fbe1f4ca4d8a750a4e4cb42758df714d6269c958944a8a4f05543b48449002e005400987d314ea1c543ef949b0f2a107c90588cd017a2da432e8f0b1cf6398454c88f10b721ab425c8e531466004418c81fb221e3d6c5294155810e005c00a8013007a0ad4a16841f241619740aa910f077e38cc29387950fbe1f4ca4d8a7514964cb44c78e7b151241f45764a4b88921c543ca82370f7a232432e8017002a004c2758df714d6269c94e8a4b03ee41048eb834f11623c9a293c087002e0054009803d056a05546a7910e856b1f846ce4155866a1ef400a80170a4e3e2c1da8b69197a055499686e3056a43bc3e9872309ad0ad6996949b002a005c0098a990086512c3528aa71d9d055665e949b002a005c00987bd1f162a6429383b516d216e4a168335007a3af415a8a750f22475c1e5866902a90ad600a80170026010c15a4cbd8a4e1ef47c583b516d2005400b80131532107c905945328961bfc8eb86a5005a4cb43328cbc9de708dc1c9831102023bcc7cace8105593e2ea2592eb293641048eb8013002a005c73d932d285a107c905865d00861b748438ecfa5221122293c41f24161ef432e8015002e004c529843f0a4e39ec820932d23ae2df408089eb134e2b445258dc71d9d1d963e987648a4f005400b801314a6010c9488015002e004c54c841f24161ef421f942d07260c4419a88c9089207dc11b8b6906e216e44f2902f0e261c5487787d31046238c3ac919b0a4d107e75e8017002a021c0098d27221e0ecc8818da7083e0e3453a8a53061e11646968fab0f7a1e543ef87c7285a23dca4d8449040e1c544628f8b153234340fb8a5716d216e44be4f8b9d7a021c1d9838d08b21ef40098017002a107c2c08ecfa89624bc7304e7b8cc239ea15ac7d309ae1bfc15a465d8cba526c7678635002e00540098e7b265a18fca254f6d9942241a7b0d271194d197632e8ecf002e00540098ebd008634c4996944b0c86))) (q (q (ReplayFast.packedGroup 6 0x9d652283bb24fa1ca44158ca100c620c47928d9506be525421088b9064e160451b8603098a12643a6878f10ce09d471181d3033e06f42404a45a076294c3e287cb077649f4394852d108629142b788670c06004c7dc88b90b9a4fbc107808894a71f143e887cb077649f4394809310d2093c529852d108615bc30185cd0b924c52529d27d0e5220c47928d9511721e4c8c08602948b1f143e583bb24fa1ca4296884323fe15bc9f78603041e173c2e68b2c893b1bc424e416982d21a7a500c37d2712272642987cb104a49724d0c2510f96112a4a1cc2d177e2e8c5ec8fe7073e519a493c0d50ca6081c1c983111d2233c4385428f8fc219bc92c804f1cae0a3a460c80f10223dcc63a48bd8e2a1ccc62586a50b72177460d86f10c963834729880f1ee64452180c98b060118b61c98e8c86032fc4634860717460c046168dbb1b4a4bac87d851711ce1f4c60d8bbf17b214bc1c88c61008a08dc25682071d150c065f88319254231a462b85dd0c9e18b462590250b721a941808bd91e22255460d93f918c10c0635285b90c9e0c641ca8447003e352438a81fb060231d242fc5dd11f6315c7278313081223cc5a18afb187a1c049a2849d145628d4517899b14062534550890306fa4dfc42f8f2f03ee31a47298c4b201a1c6c6a2871d0cfe464c87989470aaa409a42fc31308120cd442889e1278121463e38a4a909f1c0461e9171199e52a23dec85f10ba004a375c6e318911a5e68e854b0dd6174434b819110ce1ca47cf8af92912328429646ed8e52217472f8cab0b220da497a8cfc88971ca422546cf98821ebc5d8467b857e0c3232ec3ab20c9176e3ea90f68b07079c12d448f94e220321a9c8bd1bf609441a98cfb03820e2c28288c088f31bdc37a800e88ef232c78e4449806e00e41568b1288470f1c69043b59392250c0af82de821316fc084436d88a6241200ac0151a9d0cce391882b120e1d5c2b68ac2863b11ac00942dd8ade17f2160c4b9171d09e61d68358828b17f42ff856f0d9d03ce211890b028a03cc05e820b8d7e0ed20a2c4231216005c1918019198201bc0cd847681e7108c484890b0ae2005c1918ab5058a3c9403a9381033607a423b40af8646108c1e2924106ae0d6412a80e701ba02bc1608075121215c448540af8646108c969925680d303b46504043a006439a00bc42307a900561df8d1f085a251400a842d1a3e0efc55287b70ea249d200ac015090a24940cb8ff4802b117422d8abd09160b2c186401380d21ef400a80170026010c00792ed089101a60aa80692209017e1a1833f03060af402f4087808a09e2007c155220a003c3de80699266512a019c0b5073608dc3c14011915e0c5418b89471b1625e4427876c801f003ca168155220a1e9c32e8017002a004c05e8b690066237c54680110b72268454c4033801e50b40aa91051d7a005c00a80870026082a008c155220a005c00a8013001e50b43d3865d1d7a021c0088a910416237a008c017002a004c0aa9105028a29d438a80b5017a2da416e8e6111e2290c008910f14b2244c007942d140200cc75e887b197602bc8848dbf06661c543d380b5073608dc747831d063601a46fb8583091e29cc42840af802e00540098155220a051453a8715016a02f45b482dd1cc223c45218011221e2964007942d16ca105469787a70cba2914500803303f607fc0578a9906da005c00980150632294c008910f061e02f4079841723c10db675e8017002a004c199cdf5152d02be47886ad1ae650942f284b30e7602bc48142dd852a296400b80150026051453a8155220a003ca1682dd221e0e84008820714c50b7600b801500260b7216cc82b0e4644d215cc39b016a2a2c6518237201610ec21e83191336351459491e712f108ee5458ca3016a08dc1cd8a9119761e9c3b688af06ea0dc40d7871b0ee6456c4cd887b06da04040818d93128245b416c4145802e00540098145047640ec547423b82aa52ca105c3910736149c54b414582aa441400a801700262a648e780bd16d216e4007942d02aa44143d380b50cba005c00a8013148a280401982dd221e512c1d0801111be24f43528a8d0dda34bc14a883521da1ae44848403083a3644529855111f2460a01ec715191d003e0aa91052896003c49987bc801f512c0aa9105002a005c009803d010e02f45b4800f0f2a176c376830b051e0a2c1c883bb078e07ec88791d70022007c54c8949239d007e35285b91aed003e75e8087001e482c0aa91050cba005c00a8013003e237c1cb8ac0803f021c00a80170026010c00f8a8881e7005c00a801300220c648878d4b14a5007e54682951d7a021c007920b02aa441400a8017002600f4199949b0416051411d803f078e075c00f910f019203cc0088397068617240fd849f050e11e4492423b91722a2c4cd8a8d1a5e3af4043800f241602f45b4944b02aa441400b80150026475c0ec823b00e2064c96d8cd915324754887420b8666526c545899b151a34bc75e8087001e482c05e8b69289605548828015002e004c021820b197a475a105cebd010e003c90580bd16d2512c0aa9105002e0054009803d007e3ec41e3814d221e199c33680c9072e4cb454c86a515b50516199949b1516266c5488cbb151a0a5475e8087001e482c05e8b692896098c0aa9105016a197400b80150026) (ReplayFast.packedGroup 6 0x4e6c67c4d2190ae21640094d1d98ae181c2ee8dc518961a9431b86d71a3a34826a2d1d10eb9348660d83d5083a301c2168dc5204a312c36b86370d4a181c2dc85dd1f3a1a2463492b1147234bc51f85e50cfe12b429c82d88d131f043448d2a9a3b1f648598d4f1a5a213c5ec4ce9a54231846348bf1177e221e1c98d1c8067208c412880f108a21643fa885710a6222442a8013037a06dc4438457254233a463a8c5f18ce00cc5eb8bef18ce317c0db843909160e4468e8bbd26ba0f246384d1d86223a8474b8ce280671c545f78c7519e230142c28bbd0f3a3a3c65d848b077e27a40198c7099e30c8c1ff4ce990aa214c412882310b2215c009888708ae4a840db8889108a203c21c8cf118c231a45f8871509160e4468e8c07063234842c28bbf0f3a33a2690cc0717e231a46308bd924e22efc1e4837c9a3b216442b806899e3215442988251046216442b8013110e115c9508695036e2224407843908a2122c6788eef1a3a327c1c88d2107924d62690c845101e348c3ce8d209a4724bc5d94d218e2a34847588409156134865328a6d052a27b46718ee49a3b0e445fe8bdb178624ac60183c907963b9c5d48b8d0f3a3a8411b812699e322240db848b077e4d62676c31923b2402a443c88706fa11bc4724cdf987e24bc6254cd9916a333e40385931015331e4338f768acb201c40685650a9d33167288012997b262c5cb8fab17663c446078bcd197a09546108c3f0b721e4265ec98b172e3eac5d98bcd073e081c7888c0f008a313c3308d5f0a5e4a0c2568e8a991f17542e9808896d30924788930a96630ebc6d3445f8ada18021f1c45f07c52cb696486c7247d054e33783c501d6054a561c6a518952b061e48f70909723344254ab586624a8a54ccc151cba316a54bca591a5e51c2547ccdf24292a26768935094eb2f346188b972396333c7104a739b4224947f98a538dee004a365c7e51aa5189612a86cb079210747b98571261e1b34229819709160c2c3128c4b187e255e49a8c44917b44945ca462584aa1b2c0798f5313c23dcc2b8841d261e10e4229844d25420f24366819709160c2c529880f0b72189462b8c51237e2f345f28847062222f448e8aab13021c541ea8c4c917b16e41e486a3201a3d2c4c58c0f04923d447068c4c8c4b095436580f31ea627847b98571083a4c3c229844d25420f24366819709160c2c52986250db240345f88bd91e960c4445e8f5104e918967a989570c9e049412a86a30d9603cc4f08f730ae21074987843908a6113495083c90d9a065c245830b14a629cc555862517e22f64188884f1e9622f47a88c608c4b16e495088f50c4a247449a871521ca2fac188844694e728bc8ea8a6397b2295649a8bd292af09543658f730ae21074987845307921b340cb848b0616255c7028b9c92af3d4c12a86a30d9627847b98571083a4c3c21c8453089a4a841e486cd032e122c1858a531eca262c9c8900d12ae2aac52a8a63154e4224312c8f5123a0f543124a63983624d460a4a55a99e30f24abc5b9254203cc12a89c112ae29545318bc50d262f22531c5b91ee60c444c088f5117a422252ac71507aa5202529cc4f18d224d46314a45a59e3aca413c6c103ed10661fd8419032201d23a9c41d06de3dcc4828831261d038e07180888e9b07dc6128c43005a1a8c1b790f88e8f10741fc46918622331a32dd093198a022230ec63d2312426a2ebc66911c2198416d87c106421d1c7708a951e624954044821f0ea6187431184ab0bb2175c955931309111766a2f81d88baf15249a4458d854e515a2c0c71b20dd003e22e845b001d15be2e785cd011222d426992728a2b18bc6f8862a89f342a43ac8757043e135403a448f8cb64f42210c01304b60da21a8c2cf04450bfe8ed8f90851b1ca4432848f16910a26394809310ce47e2143c7290aca43842c042818db2308213acc61189a1b64620420f88a20fe2034c451002501061dd842d008220c4650883303ae039c8f8835f292a0c8c19380890916121417f828305022cc4034408b85f61e4c04580a080830eec10789e1085a0eec020835f06b252541918945011215c46a381970b0a122c17f828300d213e4127ceed277631ca020c041259a48d2107c3271b2a038465040ed8bb2175c044408d97c61a945f2408b838a3afa034c729002614549024041808201a4418804100d215bc2b880ed07760234045824b041e1cb434881f9049e1fd486b878b0fa2013c14384712841093e3e5830b051103b607285cf0c05023602083bb06b20d5c072820f01170234044c0890115023602085cd19a501a61dd8fff25fe1632020c28d008202340348274811b1f443e2856f09b21f2c8fe8b4104ea1dfc075804f283101063e88327064a22e445b804100e615942b8860301d60d44027894501da14849e1808b811a022c00940ed87761e043be828705fe47fa020d2ff0fa20c9c19283bb04ea03b40758ca100ea013c1829419049e1e0402085210a92004c24581b7086d0a3613a8351064a22e40768ca101d6039439483bb104e10841468075060a0a4402784fb243216063f98788884315bc2628075009e3542146c7291ebe22e4039856523fe12ac90c8787009e0a3213ac729148a16047af8275252e10822c0c8b90b9e17349f7820f104d10861dd927d1a463364421885323fd)) (q (ReplayFast.packedGroup 6 0x4c322e3c38d076617747e38ebf0f8e1f842e389071cf617142b48faf203d171e6af8ebf0fbe177433a8df903ae3afc44783b30bba1f7c3f080511dd236c424545c58bba3f1c48489071cf611c4784438d9abe3afc3ef85dd0cea1f1c1d987e1071a215c088438d85f20bdc455814107190446009811108ae407a221cebf0fc20db47e392111f46004c43089230bba385467985911fbd0af65e88bb70f222e6a140cfc7207613f44c582bd0b720a0475f87df1f8e40ec78084fd1e161f1c3f08e971f5a3b2c07986531f210af675f8fc720763a5c77387e1057a3e3c1df842d1972242215ed03b1d7e1f843e38fc71e0e0a047438bdf15ae1f7c7808edf09fa1e544c58ecb0732011413789bd057a209468f8f7685033f1c81d84fd21923b2c75f87e11dbe1f7c78080450f8e3c1c74b8ee71e16390c45888a311521e544688d5f076618d4770890d01e23ddc70a839f13fa081c7e68b5f183e308414085c70b8a0af44de8a1315523f9413789f7116e0ca41958d8b17ea0aa4221891d108a209440342bd9f8e40ec5af8ebf0fc23b7c74b8ee7040e0e7c3e38f070fbe3c0445888ad0f2a21d447d8a59052a3a843a0833f068612dc15e80d110413f961cf8045132a26f4509826f13ee08aca118e609f9b22c42dc802b187d0a061408c1e9e0f310c2dc8c249e0330342dc8c089dcf31042dc8c229dbf2ec42dc8bac9d972e442dc8b949c2b01cc03786cd289903c69ba8321197203c470a4cd1916222b42df8c0d17622e545f1834f18852bae5f085bf17c5254e61e85bf18950a5e81d829709cf1a8c81042979d2e3afc3e387df1f8e256c6688fef09ce254c3f08795052e3b2c81044e7a7220dc42738c1b187a3f3463444e7a01e10fc76f4371a7aa30b214bd2a106220a5c5d6905518490a5e9c892a106220a5c69792292046403c3784297a7224a841888a131472520c95f8fe524420e4c671915d06e20dcc5758c1318d21b7c273860f046608bc08182969d973a5c75f87e10f8e1f7c7e3895b19a24a847f793910d4620944a98ee71d0639ec2018569199a3c1c21f8ecb07262eac5d78f01176d3b2e741840306223afc3ef87e100a21f1c8ae83730406433c07b80c91d960f2c0a68ff388fe075469088989fdf20947b9495392b63afc3ef87c70fc227944f58a591a5e269c4a9836f1ee64e449fe86a3101e3f942f28ea10972304a4a9c95b1d7e279452c895313d6269c4f48d33052a34bc3e38cd125421f7c3f087951d2e4084741939127fa4afc3518403290651fc7f290ed24421ae480d85e5199a40bc1c9849521e93f965d58baf1c2e2eda668cebf0fc20db49088cd108ba004c4308cf30b161644a008fdf904a46a24adcfc71d7e1f7c3e387e10f2a3a5c5e78fed176a2f9c6088c59046e0e4c4668fdf18c23c2c4a48c3309fa308c31c84eb0d261b4c520884512b53f7e74b8ebf0f8e316446687e1176a0e4c11b8fdf06e210e421f890517f93f7e74b8ebf0f8e31646268fc718821f7c60889e513d634bc4d392b1214e40ec8ea8c229f9b51cc5534fc79d7e1f1ca2881f69f632f045d38bdf17161e445ee4fad9f162f8a7d1c85526112cb65968e009f3f28e42954f919b6e312c6208c0d17622e545fc8c1f17c6504c6214f8b988230345d88bcb172a249c60f4f77979616e45e34f7199ce34327b0c43f07c93afe4128ebe9ebf081c00f4f419d2e3c2c82b4f3997521ed45f940c7818e022276fcbc317ee2ff45ff8bfb17f22fcc36b8ede9e0f2f1c9ea8f069e3b004c24f8dac9e0f3094611888717593bf65f493e717c93b9e5ff8bf31c1a2fd2772cc0706262f62715ce2b17b13b6662b8ed91859390e9c28c2c8e9b1d345cd4ccd977e31846168c69199a1e7438a94531c853b3e90786749d7f241c4848d9111ca11ec9e74e978fa60cca174c2f705d2225228ac6650f9a140464c85990a292436047890c906f1f5441b4daf86420e246d781b50bb137a645f83911d7e2e1c7fd839d06422ecc74b8933127a2efc5dc8d97242211646f44ebf917e2ecc49c893d177a2ee42168ebd92123ace6f6927b1bf122fe1c88ba520220e8c5c38bb31d2e24cc49e8115177e2ee42938d97242222fa20cc571246e1062758ce57124522ae18188aa9d2f2ecc499893d177e2ee46cb8459274e45f442d88610292407a0f2c71d148607943b842c185822e421e0c3c124e934fe69f8e96821b04344854e05885a408468f8cc110663812740ce511cee3c1c0094dbb9792405436e80bd17b118c608083991c3a3a0482942cd9b760b320f8c1f115110d5602190e70c5618c4048927e81e30d540784e979da21682748c1c5093d3a363ed8d5a997310b46fc883d111e32e47e34e7b920e41744844e7980de1b32110c7270441005e19283270111000e00b882b128a0f54001819d1f59038607080889cc30e7c09b813503964f1272bc599093d1d9639187649c7f064c710c48509160bac1864e0583360efca708fc6859b1c8c41583d5120e067403a82cd15e2451a6fdc7231016474457092c90c4a242a6f8c7290f824c8411c882b01e64b243ab890f275e18948994dbb9062241c16cccf50ada0b626d0d2b118410cc619880888c2b18544c14d9d940231a26c9c3a3072a31cc92c8bf09b0b19ac7e64d518e461d5c3ac91d115c2351e5a28593100d33e677d878f20a2) (ReplayFast.packedGroup 6 0x145628a899e92871f3c1db8f4b2182013c163d1a51bfa0b1c1134839876e104a3bdcb8d17f62f0ca029365088d1cb61d6832121822bb445d877b23f5046e192811a8e57122c24181b7157918b65e68c4d181e18b45f2461f8e561cb4044420b817a082c12a8d55121619bc964861f19c1186e1e6813a8bab0dbc7b984530ae2291217ac2f504bd0b060ed8c8f11720ee41608a8500a111ce0788c50858319a42e485d5077211ca0edc5c90baa174c2da88b503b62e5c6108c0f179a0b0462784cb17661e4462687c11a063c14708878e89970f2430d42c1991e174c2e4883903b63144265838d18ae23146108249179a2e5c06a91b90b6a4dfc1a68c21192e31342f48715145632bc4be880f1ee6510a0edc839071a172464781db0ba2174c2da88b51f8a298c1608c2d18962e8c60d8afb16862e0c637837123aa28ac518853d19ce34cc9bf894318d2132c4ab81a918c23834764942b1026203c46084e5121239ec6038ee5080633d4812815b2882202a4abc5c910720e3416085b526fe0d347f34943974627845df8fe7073e1f046968d0303f6110a160c5c910723d3441c82c10ba2255a160c5b5071a20e453182c1128626c61a6937e928724d48cf42c18d4a23d42e48fc50ba6323c2da83c903520b046c3861b26fe24d460a8c5b18c61c5470688c5052e203c7b98c008c37323c67f861b082506a63ed81a8907303c41c6933313621f4c47283910ba622d441c81fb220617442e480f104c216d44a18ba118aa30ac5f78a09862235da4a1c5d10b920e344d891030ba622d43e9883903f623941c889430c361754782878f1f562822221cc57185a110c6254a099f06337c504892f08872e8c2218bf09413313c5cb8c0f17662f9494187a9062225da4d8cfab01e20e342e485b51fce486c7e1892f1f062e5c607896b97661e44626495b97ea2e345f98ba90f222ff24a1cfab0ba21724078838d0b6a357c47188e70fa60e447f3921b1f5a250c497895a85833f1470f85e505822e624a1d21b12863f9a4adc8e30fa6349465e8c4c92873f0c4978f83172e2fec1248d4891d30c2416190948c432e846158621183122ae6228c15173a2f4c60086531a91222e4d88ba28c432f5c5de879118bd0dfe1bf88e68b8f2e8462a8e1f1855132e3ca87a127f63b1c0d48c10896f21ac4368012871b0e3437b86f5192a004a221c311003d0e36492845d08b633121b8cac318590d367ce90010693000c16640bb90563e7411c8371071a19842e488e900b20d240f580bb069a45346a8438d8e4620ac3ab823926424ebc079913286e31c8c415875704721334265849b264203cc6fd41a98e4e06a2140cb9b1886313c8e98bd0848b15ac3908281156a0dc40448245049635021b8c28101e615ac3ed86250e4200742e985051f9214543908df11056132c6f98ae70ae50a0639087db0ad60a048258cff191e145499042818fb614042b5932082832fe45fa8b8d23aa2f0a08dc321064e0bec71640f1a0763fbc078811b1abe18d40a082811f8e3afc3ef87c71d2e308c6048c1f184a2f1c38a8bf511f20c4c1b890c91842307446584eb1d490dc67e38141183e3fbc5fa88f901e23a5c6118ebf0fc23e3c5e387c7184a2eb43ef8c0916be2b5c08d8d5f05021e5443a8b9106e23d0433a4371873e01141898715118a40bc4be89bd14ca295c4eb827326021d045048e2905fa12dc4b540f182360ecc6af8fc71d7e1f8474b937525ba10b47238e152552349c8fd813f01e10af65c6865917f50a5e189898284eb13ac8f18e16823709d408d81411f8e3afc3ef87e11d2e262c8208c231812307c5d68bdf183a1c54275910114d6269c6d042758236050475f87c72082309208dc2751d7e1f1c08d814125ba309213ac11b25ba046c079814105023f1c75f87df0fc23a5c6118c09183e2eb45ef8b9117ea3a1c38a88cd073223e418c834f19da30747858370823705041408fc71d7e1f7c3e387e10f2a3a5c08d8275165a302460f8bad184a2f7c5c88bc71f1e3a1c38a88cd073e0114188826f155a26f46ae829514863c2c47a894284eb050475f87c704ea252461242759dde046c0a082811f8e3afc3ef87e10f2a1c544a48c09183e2eb45ef8b91178e2fd47c78e87119a0e7c02288f919ed046e0a08ebf0fbe1f1c3f08e97179e2ed46088c5918462f9c5cc811b119a3bcc61941419d0a110c75f87c702824a842ee82811f8e1f7c3f08e9704ea0af44c583cb201a4e441c68f731212241c77784030d46333477e900f052e2f449fc8bc4857b09d474281410bba0a0475f87df0f8e1f8474b8b69057a3ec42e38eef06220dbc7b98bc50d463eda2e3ce971d7e1f843e387df05023a1415e82750e2a139c2e342759d0a05042218fc71d2e09d44ad45c79d2e3afc3ef82811d0a110c3f085dd1fce05047e38fad11ea2da43e392a11306394c6c38c970b8e1b644ad42bd98b20af460945c587120e1c7e8801904b9050675f83b3071a241c6af85dd1f8e1f1c3f081412192243473d8cf50ad2171480f86210232188c0098abd0b36222c24445c59d7e0ecc1c684571a4217122e3c5dd09720b0460691d517890e3641d888f1b2235bc24541419f8e177470a83b31abe3afc3ef8675071a171c0a088ab0b8a20ec4478d91091522ae1d988ab1d7e1f844828485091236444478aa999ea)))) (q (q (q (ReplayFast.packedGroup 6 0x4d4a146c72915f20a32020c42d008224221bdc86526110c9e572894485f70bac98e429b81d625141de92e924fa3c92057c125015e045c820902d0c6a19a461b83cb182a07dc6228c510dae309c63186a5154e316c7a88c1503ee311436b8c2718c61a945538c5b05f60c9c14d42fb98c64fec6138c1503ee311435284eb08ee28e46978f23096a12bc4e08a4f147a32ec51f88cb0dae26cc2dc8b3715de464c0f28181015a25044d582fb00fa167c1b6c1cf0e210c9e45382cc85f728fc2dc91930cfe0794056901885b719bc47142c181d21b042ff429b98da23c456781e3817a31120abc0eb078a19bc02881571d5a054c0da829b131e048c0f1832709aa47d486d835a8537054c1e2866f1d5a06d429188c302450936188871507261e7483a420b846e0e4c3ce9176822f19c481641158d0219fc0c084911951041e14d81f68163147c2128cc91e4a241a057c11518de082c08b83b92526316c4c58c3708e602bc0839155188902be08b83b9161a4a4c30d8db91772262c08a935308e6316c60a9045184e12e461b863926c231bc05d8761166e2bbc5e98207015e300447b90211e561a8c6228e5b146628ac51887170e32266c5018ce70c26450433f91930162405a08bcbeb022a31bc08b820ba69631b208bc98b022a0f2c473935318a2186c5dc863511ca1e54972904126c2309c9498c6f017630dc0578c0111ee045a057cc5b182a12e47b9836f015e082c40786a317a6311454c8d792071045e600843f0e52408479586a3188a2a6451583d31336280c48e860f0cfe2114270853925ee1e4a08ac98b186e02f462285bf022e31b430d90a10796485c820836d0d1223944738c27207a45a46288c5b0dae1a941268a2b1336280c33f853902ca4b8c30784e10229059622c89230efe21bc32f940882870c4410390ca822f2d645f5898b25c602f462288f111f630dc2df83cb20824a4c6138c5124f2271431b8117133223ac5e987950f9a1f3c1888c1515322ee425c8a31146a0e4c1038e5319ce25348e188ff0e89045e8208c27131630dc6288637017a311436b88fb138a0f2c949927916b24b8c47885bf049a28ac4cd8a030c1e19fc2708539022b1ca44328c95169220343c481ef1589043e08791aa81df00742828aae817702d46358c6f118a231c4648c63186e2fac05d808b8772045404588b91996323a045c3b90cd241c4642850701de071404588b70e9503be6ec8628811719a4642850720e207143a58cfb06560cb404540bb98de23245f588c7186e23146318143016a31ac05d80ef03b60dec39087c102ca115c3c782ff058103be0778c6f11922fac4638c37118a318c05a8c6b06f2045c45a87210e5a2ae208bcc6f11922fac05d8457118e30dc4628c6302ca02d463583ad01de309c0a18c15173a194c08b87c105b61e3c17f8c8f05830e1498f4117816a31ac63788c7186e231463188c917d60de419083ad01de309c0a18c151146228462d8db91afe10b49bf40bb81de31bc4648beb118e30dc4628c63016a31ac05d83ad06420de49558dd904ae2bb43e08ab8817731bc4638c37016a31ac628811701de309c0a18c15173a194c4648beb118a318c45288a317a60dec06a82c10e421f045dc8e4b008a0e7c83584ad0bd228d44ce894d026a383c07b83b31b4e02ec919411798de23245f588c518c602d4635811705f626fc3c092aa85f7045c63782fb06f702d46358c6f118e30dc0a181db17a603bc61388c917d6231463188a31286467a17dc8c518c602d46958c6a822f31bc4628c63118e30dc28280ef184e23245f58143016a31ac451862318a23cb464582fb17a6376483082c111c21e1426b919e81df31bc4648beb118e30dc4628c63016a31ac33085c90a2a1f0408b837b20e64bc43c0837f2556234c8c080710ada03bc2ff437f98de231c61b80b518d60dec4648beb1a0e19841bf437b98de23146318515022e187c05a8c6b118e30dc2e4866111922fac1bd83690a0e18bc1c088e686f731bc4648beb118e30dc2e488c518c6145408b80b518d6174431486610c5e1a5c1bd88e68d2f31bc4638c37118a318c28a81170b92187c45d462985f618a479645d18c3e17240e2801305f243040454117816a31ac4628c63118e30dc2e4866111922fac08b862f0f020594830451598de231c61b80b51b4a31aa230c1c51b45050e05a8c6b08c231bc46288c71192318c61b8beb0f9a199428081431a62172408b861f0a2911862e88c631196118461b45d1816a31ac3e685d11a5a4b8a2e8c0b50ba231aa0a1c0b518d623240a190b117d517463e68e9a88c302d463590ad18c623347408bea828702d463588c5118e23246318c3717d61f3428081431c96323c28a42c1984e31bc1608b9d1ae2035432787950f9e1f943ed8c6303ee305462d8715118a311425c88f523aa16e46c38caf052e203c6008f7326fd0b067b28c270ba231142dc86a518de23d4334869d18b60cd454c8a2b1b0e1a5c6318715118a25f414b830f062230045f5929905823214838846122611a5e33484128ba319a434e81f70ba21a5c79b8012956b19c43358b9d23aa309a44dc7e1079243ec185866b051e024c44d4a85817a4dfa531cb97072a2f92113cdc1044e01cc2d842c78f9e0edc163499f97ca34f45f049578cde104e1e684128ba3174433481131ded) (ReplayFast.packedGroup 6 0x238c6d28acf17e619bc5fb8bc30e5a2e32567c9550ef52aee1e48f510ef52abe39280888ef72aec3bd8fab18022abc5fd4ac597ee232c11b92e106e9147e28f92e712892b0e0938ea095772ffc5fe8ba90f3a227c05e8bf90ef61c5455d86350cde19843358bfb171a2fdc5f985bf0dae21fc9258237108a45f45ed4abb9576357c5ed4abb8ef6239c1c88ba917fa2ffc11b8bfb15764bac5f990410a2e2e345e193a5008a1cb47458bf7157b12b42974abb8ef63004557c93b154740ec602477b8ef6227e44f8c0695334e9434849bf92fa28ac2f3489f97f624d4497889e8ef726fc5ff8bfd0e2a2a646028aa30ce219945fb88cb17f608146028bf5127630043ef8d2d1a9e3bbc3bd4aa38a2e357c78d8dd11dd52a665fa89bf17f62a645e1846b086e32545fb92d50daa2a8c08b8b8c95472ffc4658bf503ee2fe435291cb21c628ac5ed899b0766116412191b501ee407a54cce05137f07dc5fc8bfd17fe2fcc4df8c0117ea2fec4e28a4588d62fda4e2c6a520f526fe0fb8bf917ea03c460286ad17fa2fcc25c85b917fe26fc5c686530bca28ac4cd843708d61b54a3f49bf81e23014356898b17f62fdc36b8aa6913f227c60242cd879642741e58c01208224d46038f511276301400a82cc93331f6c3ac494f8402230c8d94205980a0f4c05e8fb480fb1eb440a8205215d00262dc88f10d0219fc004816100fa14ea4a1cbfb0dae3c445fb48e188b20ebc24145f38be6085c0bb42af855e17923e2c4b904f904be3e2812f2515235607b91b491a70c5c0678342918722a445688b10bbd227e0788c0085eb198424f425f85ea253c12f488782ee22ea43fc71504e919ce33985e690df31542d28c6c90db233c94041a3a84e068a08ac0250229212e31d8cb480232294008482f8f3641fa416c79710fd049e1cc81268ed3233ca6e46238c0e188a13ac8cb04e9042e63c810a8cab19543b445c1919617023c2c017281518a67ce92948ba7174c314428d90ca0a320d4c01d03511de618c8f608e9f2334443474b919a338a396c8cd1de51b6e31b86da8dbf233c36f46f7a07a31e2372c79728551a7664793e08583172c1604697948a0dba32ec79710950f8e19483e28b9f0c8432e459f90ca3a22265c8d11dd911ce44f80e4865b02f481841778b9a0cb2072c32b02ed0226072808882d705ac044416f82de022206fc0df0111037606e808882e705cc044432d8b9e022205cc0b9011105de19680888187030c04440a98152022200dc01b02ed05ee00d817a823f006c08f4019803205da1bcc01902f5047600c811c86a7022c1bc84cb07660d4c4a142b991f20ae2215c6e5020a2d82129cc4918aa1b5c61d41f59f3a0192091c93b188901b60578b9c80cb10ac09188e304a6048c036882b08e6019413089130b3e20bc411880f0e461e543ec8c9511ce10dc235830d07961b540fa870127223564201846f1246211434b8ea31f6a188c7bc890284a711ac12942499f8a09246104253905e20b441182528c5340143154123824611ae64a84371ca21bdc0aa412388d601b4032882f215220b441187230246094e64a830d04a5048e33a8c9503ae0f2c21b830d1c4212240cc845d1d9e004c091801916e911ae31a806d00ca244c2cf8473105e20b441588230e461f643388665009a1c0464a88e5061a0e4412984370daa07d4201846f124621aca31846b095a41ac298801d0a2111ae6ac8eef04c2118c2f28ddf145624ec4cd8bef1d3230ea231d245185510de64a8921124a21ac22e815483eb325484a80131cae2dd42c88ed103ea22ea129cc7716a24b3c84a8e5680db01b40a7c7d91a5901b67408d5f00ca20bc416882b104619d41dc8c9508b20c3421b4065a1521c8c0a780650ef21724330832b065a3eec2668af480cb053c39186290cde019445c85cf0b9a022434e8d2d11c211ac490892300da0474129859108c64be234ec86d10d64cfc69688e10b8a2492032c14f00ca20bc39189e3117644a419680890d3a21ac3f9850f15d11a760fa89230a922352314cd5f029d11ae235892280cb01943ec866b09a601348e28d848ba349ac08f414f8b3e11cc854882b1046151c2e880511ff218a449289230daa21144358e57029206e434b814f1d763a8c028872d19a21a72396c93b181d1a7634e8cc309d62aec369414f81d219bc0a7469d8c6a18fc3238b9701d2053a34bcc6718922fbc5de8c551876306427582370b7e18fc3694629a152174498385470b3e11cc417882b10461c8c21c904108a6325422e801310d6248436a85911d7607d440688bb052616d43148bd718ce2fbc5de8c3b17423bcc60c46299dde151c4078fb50c5218d415e88e711c60e443a78697179a2e243218bc88d2f169c20489f313ea276c55183411206032435186048c533a8c3118a3913e218a47e785a717fe2e345d4908717b518a65e285a717e5188e9838fe127fe184c70b8101171d187e7dc8fd30111174633085c91b4a1d3c7dd459f905a4bfc1df882f2152208c6a787db0ea238fc1af452398ea30145f78c3b177a18c45d042fb89160bec24245159c9e315a283d12f2252022223bc6b71c3d11ce05e842b9056208c9bf42bd857a2fca1e9c42b1faa30121c2c54d06630164197c32f06610e06226841d06de24241bfc571090a120c0cb82cb00e9078e30386d703c6)) (q (ReplayFast.packedGroup 6 0x2fba56cc5bf1fc51d263a486008cb70ca47a785cb13c644a432d817307c61a7c8ee801327723c0a077c7c101dd046e204869881831ca47ab80170236153428280c10a412b5e39988d11fee1e646ce4acf885a0bec1ab44338866087c6ab860106b2133400b443386b610cc1af400781b6001c9e6422189a61f6433585370a6616241104aaf84aa172c45d483f89d6191c5b84279864209e2219c8b71b56005a10acf25086608522fdc727155d08563648f250f6e087c10a835d116e005c266875c842b3c9410f86c90f6e17ec3ae8215155d020e039883f01052b1612a80309577311403691d517a5136692894b909b21802551c19907f90b1616283fc95331ac487a4a89864a2a2253fc8cf1ca9294e38a84b91b120a5a522c6d5086d256e15d8b8907322f024a9d05b19f110a6242848908520c3248ccb9501aa307a44fc7c7076624348248d9722fa21c62cc81488b8b0c8461e8c690f2a0ecc9558c8b0b8a08ac12e81e701ee3d6c8f2817512a521362b68e4885c71dc4171876a87570eac8fa47a1a08a0b6c3f081568deb1bd4529474b816a16fc3228ad88e0f1e741888207067e27744eb8cbb19463a3c48c874a883f484478a9223083d19ce4638f8685d70bac00942ff81aa19ca087c7070c5e18ac089810f05fd1c1e45a8c87191d11c697f847126711aee72989830972269c2c1d035290111e622a845700250ba6190941c85c30c8421483090bb23902132c85b16a1090642d87bf211a40ac1748582837709040dd8018848302fc0dd801a843321346b441a78f964972052c00f08f22492018c89f00622f6c5ac80a4812b0ecc475403184322fd405280310f9a2fcc3e08bfd0972003460081a7012a09046028f2b17f216e42f28a311a662fec778893509c2301c146846b086e39c42c88e908483003476d4095806202943e68bf304322fd43298639171a262c5fb40319a9e08645fa8a4b171a1aec5fb863d25c20d847999365034e02943b08b57162e2f0c77780d5072a472c5158a351946266c4ce894d055a0b8404a813500621a440ee897904ca090235dca4b171a0d840068c0104322fd405290ad17e6194c6a78bc30e0e2ea44938bfd01de1aec2d28bfa8e0f278405246bb814a1c8410c8d0303f6292c5c68bf3175201140068b5d17ea2f0c26b869103ce27743c78d332235003635d800d04321e843329365034e19c45c68bfb17ea02943e38d4f1786387c51a894d1a5a3eac54c8bda801b08643d0866526ca069c3388b8d17f62fd405287c71a9e2f0c70f8a35133a28ac4cd80d517ee18d4881929317b621c41c8870700191e863d0885101491e860788c05014a1f1c10c8bf517f619d46a78bc3125e301c05e885b17f216e43d0895b0e424a4c13b8ec08f431f1c6b845078e52141a15ec7c70895086681d8c051db602943d087210f8241045c682bd1786440c9758fab1a4a38cc6d28bdb1e6633e41c88bf725c208ac5fd82ad13d6269c2958bf9017a08623d0c2bd20822e340528bfd0f4230043e392eb1f5623946968da517e63ce45d493a507222f6c7778f33008a4b844abcaad128708ac22547a19d8a301237ec7cd0f150af605286fd057a255c53f8156857b0efc5c686fd17b6029458882bd11ce198497080a516222fcc09d8ba9008a1bf45ed839911ce19845fb8bfb1c663004a6680bd17f214ac520899d127604dc09a8c050392032421682fb06bd1bf682280a5064236cc33086fd02ee334a3bdc3ad06420e1c69381c120ed1bf61d6832104ae0e1c693835583820472166cfd90111069e0d38bf5014a2fec1aa8c0101e219e460286a717f202f416686fd0cc2086237ec35518021aee69280a4843302943e386350cde360c10c844a859b2fec1aa8c0101e230143538bf9014a19e43e381a717ea1a8c1668661011644e478b825908950b3605283551802069c5fa86bb0d462fec0788c050d4e0b345fc46bb8e520292166c5cb0f8e0b321ecc66f1d990d565fd86bb034e2fd45fd80bd17f21a9c55142cd8a0e424c2a691db2256127a10cc4e1045608620d3c5dd17f61a94a028f2b17f105063e09320814b1bf45c682cd10ea1dec0d387d9148a07dc5ff8b57162e2fec052839107660efc1e48bdb1dde05045d4804d119a28ac3d182371a22328c1ba8ac50e9603f4332835507b213843b940a58ef602940d346fd834e42cc3bd42cd834e3004a29877b2206069c7888bdb148a2fd45c68bfb03ee2fe40788c050d5a1dec0d389430fb22fdc8928d4f1785069e3bd81a71802440c52281f717f22fd43e98bfb059a2e344aa88e517863bbc1c8801f035307ec3b241a7948a1dec55d8bfb059a19d46af8bdb17fe2fcc55d8bf709d629145fa81f717f216e43bd8b8d009e3c9c0d38a390fb606a41e490bd052a493c5e181fb0d21069e5f98b8d175201145fb84eb17ea18e446587a116ae2c5c11b839925c24a3479386fd132628f40d383d9222d2aee5fd893508d6301a522c77b17fe2aec5d48a450766440c5fd8b0518020b345c68a1715ca2fca2d9c5cb1df1088626994630b66363c3af8073044129163bd8a45077e2c145f99041171a2b3c6008abb17522ffc5fd8ad70cc22b965fb86bb1a323fa256bc517148b2fec5678c010d7641043bd854717e62aec5d48bdb17862ffc5c6872d14892b3e5ed8abb17521dec5ff87d325d6) (ReplayFast.packedGroup 6 0x28c23b88a51dca0c44515825517e2266c62583b311aa369a0d2cbbf01a22f645d1839f001a1f34630820726fe40ec7958d2d0885034600680d10f9a353a08ec3211ece005a068c00d01a2199428b40d1801a0344a29811b9c0a4dfa068c3bf18c231a438a8bbf0f3a00345d180d117e20e6411b811b0cd63c4c6378e05268631d208dcc3d0202315c3218f2f077e31a4616870103ee0dc48f2900d094e33bc6978a430ed232c420b803081a30efc006832102364aac64580d1016f073405b411b877e115c08d90770239046e19083bf071649540e680d18cd6145a006cbbf1836046c0d28ba3001a2f641df80d118c2376c1398c690e2a2c3413c8a111a2239141158d2725561dec22b811d823a1e1213cc00d17b22efc60d811b034a03446ed8ba304e631a4586832118ae0efc15e889d18c21c5461e84eb008a18fc54f851b0a3231bc2ce84ad098634b448685c508f2115c790885708e20b8413c80750bee15042b942bd98c231a438a8c1b187a18fc61687010de210cc1238a3884e709cc33a851684e70efc7198bf681a30efc5d18c1b18ae09cc39087c11b52034433a4273987a31a43d48b0d220631bc68c8c4b0b6607da068d06709f100360d28ba302360cd400691ef0e0230b461e8c1b18ae347463a84771456266c3448432801b12c447d80d10e460cd45df8c1b034a2e8c0228c57023630f431f800d13964dfc86388230eca4a3c57084ad0a321ea4634822d90a6201a006c8fb13be4dfc0688723177e06945d1839f066a046c60d88230eca4a3c0fd8ae1099a135468b800d100e164c42985cb18d2278c3d48b0c81a32efc0d28ba3073e306c0228b8315f631846ed8207207631d49bf887501a2297c4e189df04e609bc208822b045a3a8415e8c68845b0b5c40d881d12e2275417e40d19836046c61e8bbf034a2e8c6308ddb040e40ec9bf90c718ea011462b863f1baa272c4d38a0f1c76146c28c84e30e6a207462b8c1b0b4631d41cf8045187a18fc5c18afb16861c3c38288ff027204dc5b880cb01a203fc5f8896d12d234b44a389750f8e0c54116833f1a263912271cc1b177e06945d1804518ae046c61e863f1bb6272c630903b26fe431c28d89a71baa31d41cf83350e1e1c1409b8b7101ee2fc469683b30f8e369c63480311dca4e4c55844c39a4a357c5868c68834b41040d2449d899a0cc20d2c11b034a3cd462b8c1b187a18fc0288c2d098603c428a849d0fa61a2463481f709d640348528b60893b03c463a8c3d1836127462b44c3985a315c60d8c3d0c7e31bc9bf85a507963474795902118c2312c806837120f639746348a2b1a5e1ca44cd8a4d21361c4407b81c91dd2066c3668cc1194201cc2b1841d085a03e491241a5823641143808c2d06c2049462b8c1b187a18fc5df8afb1686130c637937f0f76169468e8f2b1a5a31843788c4b201a0dc43f48e5d15ea28ac5188d2f0062266c5018d33149a409435491931d921c440ae81a502be138c0e7909b135622844a081ff2821130e61e8c1b18ae03c48818c75093b1274515899b10a210ce63481f709850f5e0758432860304f42ae411b9316306c62b8bbf174619641eb8c2d023603c47958c6f18960dc41a487bb0b4a31843788e5d1ad6423a08dc3d7185a2efc60d8ba318ae196463a85150c4e2fc418083350622035476c934d0fa626c401883d310be046c204872113be276c6c38aa10bda335c48149b198ea4d345d18bf1073209540d484428603189c1eb8c2d18ae306c5d18659177e2f642fd8e43222a4dfc1df8c1b12aa38cc6308ddb18d24a841808715001a105c4ff462787ae189c4fc86f08c4f0ecc1eb851518ea30b462b8c1b174619645df934d220631846ed8627005746bc0154627985a2f6471985fb18d22a547218bc28bf703040fb43d7942e17243308ba318362efc5f883990c4e2ffc2708c8518d208dc4d886011f7614bc2fd83d70fa6441a1ebcbbf18d21ea40228c570cb231bc2d280650a361d7450c81fb07ad32163138bf38cc234aa4d8c62709aa13343308bf313612ffe31389b10b92198431792f10386494430084d529722fce9e588e28c4f17243308bf30c4e4bc431781c324a23962313cbf318ae189c92486c718ea24ec6378bfd8cc234946e9852e8c4f19842b68f0d0c4e34945fb4bf397e613662e4866125e218bc0e184d897e72fcc5fbd03b26fd2fce2708bbf1bb631845f885c90cc2374c5ec8d2518d238e41268a6495ab2fc49508ad4978707ec38a8a329753203c4814b8d81be17fa586cbf1187a191c58688ad16d322c41a74b0d987a2fc408084eb046e3c9c8f28a41115e27b458641bd837a006242fc031177e2fc4634934d060230f4471885f05b619ac5d1872d1835217e31a803111f60cd49a68301081214540fb8c2d201a217c9818ccc8b27201c40585930a9d2b56188897c8cc71f642698c89028e198a07dc0ff01f6324a0dbc3bf085a120c24581b715aa07625b0d141272e28e25aec92108c2248a596cc3117ca30fc5e68a7f172d2c463ad81e720d52c3661e8bf11e6a529213bc2770f1521362e486611e1a21343004af5889a4442123ca591a5e091c3a04ae980da31146288ae9186d2bb60368c4518a230dc5e98ae997d6535c2954a7f8b7e0e541888a7e95cf3c9491b82cb0e552b3e1908daf159e115c2ec4ae58a56))) (q (q (ReplayFast.packedGroup 6 0x2ad42358c510a32078c75d457b91e6206440b893b16562b8c21b815b0daa1a0228ccea3186d13d63918f9d082a10244798903101e058c08484d503f20a54189833509ea077c68b81fb0eb21f4c3ec846b086e4c1c36a8a431d7616fc75144f58cde19a43809307148513560068fab269907e60b185190212102418981f910ea0a5447d83b31ea24a4c49d8bb309aa262c3308b971c1e118a26ac459086e39dc12fc923209221ac0a441f9821218d425f8a3f052a105469788f308120c4c19a910307663d44628806d15de2cdc622929317722aec3538c63073e49144818e292346198461b85bf03c619fc2e090c2830b232c52141099abe058c14a840911f60c4c19a83cf05be003405e88e711c60e441e587d30fb20d04084846319d624ec455410982c60b7c0068d2b11c61f4c52e829508120c4c47383910682032468b81fb1ac21f641e580bd097e27c420a88f3066a135408489030d46061478685ff260e16d445c81771486097c0fc871b052610dc1f086d5015a3aec49d8b2b187e2a645d944d5916a1d22084c80f02c60b7c0068d2b11c61f4c14a84090626239c1c883410192345c0fd87d90f2a0f2c05e89f111f61d7426a857b0da2065c0ce817d00de11ac14a840906260d046b08163001a02f425f89f111e61c3c21c84f515d202b443b893b102e2cac61f8c4f181e30c45d993f702111c3e243830d2472189e049808f25a115ee479840906260cd478685ff0b6a22e40bb825f03f20a4c1ee8439124a1b5475d893b11022f945d98c4f172e303c8a18c3085bf0f2449f41df866a256c5d38395170d058e16f8295081215ec4978163189a077c534862717661f8492c82db14c5189e1cf8393172e41145f241df83f6081c3828bb282c715ec4978ae316560b7c48989f1052a10243e991030a8e0b6c6d28be51e6a303c5cb8c3116aa10fc08083950c8e169c5be8d171c52468c0ef89eb03f637544d3870515a2469c5d98947008a268c0b181368af7244c9a642df92260a5420488fb05be07dc7c0857b125e4dfc626910325262f941e5901c8af7244c9a6829505be07dc4978e331f560e445908bb285bf15ec48984151a5e23cc20488fb04c2337c481892f1f064d345958ae30b721f1c313873305be231c6c18c310a02262c4fd4627989a1c84387457b9226337c2bd8f81122616e4496892f0c4e40bc389934d0e1f16e43568c4d082a10244798903101e0a5469787d30eae1d6425681fb0bca29a431a839111d5189e48988c501764a848818c588af715ec34a42df9036207425f89f1052a23cc2048313205e46cc38b873702b60b7c87889c68af7244c4798313118a1c545218cdf0b723e0a25fc4bf16be13cc5bd82950bd615ec3138d168e0b43ec3f083c9061619bc3358b088c4f07ec7d58b4b040e1d945b745eb96ee171649d8b6a8af741047d58b47073e2d2a279c93916d512fe20a88f308120c4c27989030af62dec05a892b126e15f42dc8a430b8a2dbc25f8b6f016a16e45218b7715fe01ec03c807700ae2adc02980551a5e1f543df8b5b170a19442c0871d21da207c4a38a6e8b8b02d414a922911ba47a225fc57b16f602d44798313082a13cc495857d0b72290c38984091206203c14a87590eae07ec2568a6911ba12fa2bdc4f31a5e0cd42bd8b670b722dac49d847715762d1c1e5945316b6397484e8b6e8af719f42be855b925e2daa279c6b716d512fe69785e5125616e42be4497817a2c9a249c4932171125624a867f2282154c24b857b097e2814279455592c2258c6e48cb30aaa156c0d685ea8b670c8492f459d817a16748a545a39c620ab22cec0bd1f56003209dc3b7027607da28ccf550019145605e837c898f02f41c784c7001913e647d837c89c7278400644c78fb60e3a261c00d177e0e8463944b190560f541999085120e2bc43ee8de4894f25444b689a5128e12440d6416981da06740cc81690a9a031a238d415281a0e22221c0df0c0110ce00e87310b25104607288ba87a74e1c371892d1891046e0d2811a8703445412a83d285fb2aec62841a5834a4dfa11cc7230eb21d5c57084d1098e164a0d2c7d9034a3714391823910562b843ab8d4710150b8653a8c2085af2ee45ce8beb0c6230da15ec7d91aa506963ec80f31f0a03cc051c7d90e4608e441591d10eae2d1426884c7012628dc2c9400d801a028c3ec833326fe003405181a517b209ce3ec8d4e834b03c463a80a3001a315c5df8dd12206514c78886350cd62fc415d8ba3187a30b428a831101aa4494867900d08122b12051c0a30962003405180d18cd637449a640a398c206946348715177e1e740688bd9040e003462b8b8315f62d0c61681f718960dc4721827318ea4dfca298ba3073e028c32791d5062e0c545198a31146a12ec2598ce7129a251c5b2841112d909ce0d281f71c8630b45df8c6101a22f64103800d01e20af463782e1088609cc338902505ae00c2170cbbf001a03445ec82bd034a07dc7218c5706e230b463090b5076638ac1c08ee485af03c463781a501a22f646308d5f0ea6230421c8ce8857b0e7c08b8ba284f311343a9427398d21c543ce820717e24a8456a8311046e177c0a189bb04d6299443c8e8e839b0cbc45d41a5801a42b40068117187a2efc63080d117b2081c0068c5717460e7c32181a501e24bac63a8c2d0e02) (ReplayFast.packedGroup 6 0x62425183a50736030c5a389b516a508063c0877d09c21f0c5ad87c116f61e543948371169e0a2410084e10132027c00b83210a0a2d4c5b1839b0c8a0d02144cb7b064a0a221b8c4e116f60e841b884158cae2daa148c93716fd0a263ca8291169e0e841b8828911750dc604c809f0683146c69a88de85231e5404c809f042e1684144851b1a662a4446f8391074a0e6c994924d168e2d4c07593bf1a7d0a26328864525b62d7a100c8bb191e128c284858f15f20a220c4c099013e4b1c191929f0c3e323c5af8b630c7639a469a851a826331243398c3a825b1ca4917406198ae1934616400d80c24434006406189c60184335866f009e00341e4812d06160ad444d82f7051d04b65fb8061801a2b040068f9d00c219a40068c611f5630f460d8c2d18ae0034637937f1e56278462589c518d1018660d8c2d0c6a315c0068afb16862e0c5d182911f3a3cac0788c610de2312c721837118de47344f08e5d0b4a40846348a2b146228d451786250e2a383477f84e509d2280c699894d180e28cc4078813102a14748128d1f12122f64772840301aa08041a0815b026204b44b7868303120182148c04f001a0f247a8800d26fe089e1e4830b0fc20ad478c829103ce089a1f0c58716890a4e08488fb26b10786003810909f1065638a8c32830b1c8c9cc4007817a04244f8829511e61024189800724ca07846298c4d032a0f843918855030a201c14983dd0872090476143e183c204240038c4d104649920cac40911f60cd41e781fb14d20e841cb83a3117e52bc5cb830b0436116447081950845078608480bd02c64994003841511e6102419a89390d4e3174481880f03c21c8c42a880715c209363eb925c83c3105420488f3021202f40b186a71206203c003893918ba499439181e110aa3b0c40282418b222d143ae4007817a04240038163988e24e461f400782c610544798409000e24e43538903101e215449181e193e2215408490991e2a09020c2c809052627641ee400791f6042414a8a590812314c0c28007041229a41cb88db295e342c22c8e710d55001e5718415081223cc0c289030d621acc25f896d130e25c44e689690d5a042462980b5165623ec0b189f1052a0c4c42a917d295e0e5c68b83410402001c83c91a309a9061647d810902c60a54629948517660c2c05a8ae3165612fc4f888f308120c4c407881d103621548be925d113252bc3f187cb1fd60e5c62788091a2e1604149820102b60f820b1d265021327c420a88f3081204240fc816303c2240c407824d127616742d38185024516762ce8c5a830b105420488f303c2240c407816313e20c4c2d3846b0a3209042df88650309169e47981e1082a058c2048903101e27c42cec85508d60902126c1630212105420488f303c2240c407817913e231344088c5110aa090433093191b4a3a042e48c4f0fc22f941268bb283c307840b186a302f204244f8829508120c4c19a83cf086e4104235859d25d621547d5892322fa4c2421c8fc103be127c2d390370682164414980c9229e20322cec8fb02c607e42358a8102f24104084829511e60c4c93c81230d4e16fc2ce818594ba1c540c2459d93c22d645d981df16410786351816302f207e408489f111e623ec18981e124f211ac540824110ca297438a88cb148616fc091c123187d13565108a428483167449041e1a5d626e442a8923087207142d38293101235b42c892491e39058e0bc816311f6078400688e30fc24dfa0bcc1f90212058c20a88f3081209040bc8c61001a312c61686ad1206204487d8c6e82f309040fc810913e20a5420a8d2f11e6102447d833504c2240c40784d50e0a26e442a8923087207142d38293100e2024397859102aa153c2af81788e0b49e440882fc89ab4914611885521f645f45d68bdf07262c82120c1f90212058c20a8d2f11e6102447d83cf04820984481880f09aa49144dc885508d64c24491849f0b1616448c791a889ab34bc0b1810903f209042358313081212fc0b181091a5e07e412088fb04c210544798903101e135431a89f1066a408c64b893b157626e442a859d924610e40e285a7093e0a4c2c8880889ab18d469783350ce2199438085e719d6035449d8b9d160e2e6442a87df1cea34b492e81de848318d46258c2d1c861ab462b8e1f0bca2e8c33886f083f3058c2ce41e182c60a5447d937f0cde2e8c0068d931a2e07ec382410982c61674084816311a20a5420a88f308120c4c0fc84d503c230fc5f1871b1206203c49d8f9d188a2ec43e982410726239462183410796107c48c8b95185e1cb4739471b83c207e45f181630212135446888fb04c219843378e7315022e547ce8bb10e5a310c2bdc7c10e4213d6738843708c3476c23041e191e604240fc829511f60c4c27a82610d4e1984335866f16562b8c5f28c31172e303c2df88cf072a290c68b871303f60784627872d176607d44cc41e18b7e23cc18988cf14860a541ca8d1703c207ec389840923460404084866b0cc218d439987610f82372c266905104560ab44f589a7234e1c7a27ac295082a23cc2048903101e1c8c27a92930f821c6a27ac29502121024479816309aa1054481880f1f3a1c8c39a81f90af613d239ac7d311ca1c6e3ac8391233915ee4568415081223cc48184bf147e34bc19a8a5d0e3a1c6c2bd8c51015e)) (q (ReplayFast.packedGroup 6 0x2e1404c809b0fbe514c7888d2d168e0aec5b1930716a6040411b85a2845b18d46e8807700f2015403d805300ae016c5c286351abe2d4c11b88cd169e0c441c9809d01322d6c3d4827113763444651837501ee08b45b1898b03b618bc47184e10fa637dc34d422d96a601dc03c805500f6014c02b805b170a1cb431c8b4720822d7a09fc13f145a255403b807900aa01ec029805700b62e1434d87150f3a09b45a9823716b608b4235828684db09b422c82878ab62e0a136c07700f2015403d805300ae016c5c291030d361c5469687df16b6357c31a879506420efc13192ab191608ac11685cf1ba602da116cb63287e232c2758a0b1421089626285fc84030e841cd8b4f06422d4a0e0c7b311bd016e02d820103822dfc6a781ef89e62dea0e0c20116fe17ac0e081ef21162dba0f7c22d044a2d3c02d872904c6112c17981ef04b608045bf805b089608ac11489bd097e2d5c194872904ca113407a8b8312562dec55783b31b4e09a60c581ba845b0894161805b089629c41f3822d136e2e0a116c2010ab62dfa112c853169e08045bf805b0e5201ec03c807700ae014c02a82910d3608b41128269128608a2134c9bd097e2d5c20d8cbe845b015402b807700f201ec029805b05221a6c1008b7f1b06112c67e84a104560cbc1148b5703c226f2112c05500ae01dc03c807b00a6016c148869b10a62d3c1008b7f0e5208941158229137a12fc5ab83ff19fa201c790816d050d08a6103809d013209a413683a1073e1ed45bd8b4728a62d6a112c05b089507065a7872904c601ec03c807700ae014c02a8ae103821a6c112822919ba07ac0f382cf069608b45bb434b84022dfc02d8729013a027c40887af126e2dec3c58efb108a21a4442815514ee04241078b568523208c14841c184c62b8402d841503820d2c5bb41c184c62b8420a820116fe016c394893716f62c443c58865038110561008b7f0eaa17ac148c7290459080602d820106662dba100c20116ee0a441c1c32516f50a4602d88e520763cac6968d4f07220f2c5af8b6b16ce2d4c5a78b4706223d7a10fc5631015080602d81898e52214c41288051126157c061cd911d05016e02d829116f5016e10f805b0722030c3948263074a0e6c1d08b4716a62d3c216937524f60c841ab8ca11e3e336c0c482010efa49ba148c21f04c61f1c5bb8291169e2dac39489350a3e45545c1843708d632544328b5906bb4c24544842085231f1c5bb8b6b00b60e4c5a98b5904b324d4006421f96fe2dac10f8b7b0f8e24ec5bb421f89e62dfa0e0c92d001904fe31a851680b7016c10f8b7b0f9a2d6c3e38b770b8a2dfc5b5864b20762d7a02dc21f16f61f345ad87c716ee015402b807700f201ec02980c30d361e54131805b22ea270c4e5919509722d7c2e28139a0762dfa02dc21f16f61f345ad87c716ee015402b807700f201ec02980c30d361e5404e809900b608ac13889c31396465425c8b5f0a3e04fa02dc21f16f61f345ad87c716ee015402b807700f201ec02980c30d361e54394809d0132027c09c89c300b6272c53c91950a3612e42708b5f0f26211444288110a3e2dfa09cc21f16f61f343e38b7700aa015c03b807900f6014c061869b0f2a098c85f81c104b207ec09c835c84b31f345ad87c716ee1e5412c8a130b8a2dfc144c9090a3e242c4078b5f0d461f1212cc01711722d6c3948099013e465428d84ad09c21e4c5a484ab001a1fcc496890916fd07063e38b77085a04fe2e28b7e82732d6c0fd813f0e52027404c809b013e03240e091950a3612e439d84e116be1e4c0ab8845168e22144cb81388383032404c809b14262864697899d02722d1c0758b5f09720e0a09fc0990136027c19092ab075a349c0e0835b01ee0804270851b1432267409b8b47027e357a10fc259152221ec10f42598f2a237c1928b770f9210545ad421f818623443ca8263013a02648ba8271217e08ac0fd821f04b2237c5488d3308462ddc3f7828905220d72144c01709f62d2414444238f2a1ca404c809f10a61f243c9911b16b50a46216829084b3234412c835b19a60ef45a3848f0c924b6a12cc6351172005c12c8b630c8a18ec5ad8b5f06e3131430042598e52108a10fc09d01321e54138822b217e030c131917500aa015c03b807900f6014c34d872904b222e400b83710c6a087c5b184238a0a1e4c315933b0c5d0dc606487950132026c46f8a8d152629646978dd502722d1c0758b5f06e2203c39d85ed0bd21a8c2dc83ef16cd09660648795217e0264061826322ea015402b807700f201ec029869b0e52026c12c88df151a2a4c52c8d2f1baa04e45a380eb16be0dc439d83838bd216d445d43719c362d6c3e4834196ee0c9649e8b6a84b3087c66992db16be19345b5421f8c9218ec5af80eb168d030e06187c316b61efc3e08b7b0f2a087c5a783a104b22d6c20a8b7a851324c45c1421f81861f045bd87c316b61efc3ca821f082a096210fc7c116f60e9410f8b4684b32dec04e8099013e237c548887b1a6609c485f851d045607ec2568b49210a0e0a10fc0c30f822dec1c8839b16a60c849268f1f04021dfc12b82590312004c1ad8359043e105c97f82a90a822022100c7291dad0626394877f04ae096406e80130a922012061c7c316b61f045bd87950e5213843c0820106e22d3c14484e1253e) (ReplayFast.packedGroup 6 0x54660e86a5186104fe7da88f9189104e66dd8bcc81f30a9c14f816f02ce150c03a409b904a03c468f8bd5027e03e409c809b121103e641289090132214c4128729100a069c02880f11776201c60b813f1a3e2f5481d8c2910ea10746c8842f086229c46e385430a82157c03d88990b721e4c181847b08fe1e4428482a900262e7c07c8113029904fe4128d1f01e2317448383d5066636443eb82d8827303c44128c17121203c481d8c290972319438a88251a3e2f5443a841d1806371c189807b0b7223e40a88139027e4df4185897d1776295c74f41519b2215a4810413f80a603c420e8c0310ea36446e3807b11f240ec61485b9104a347c5ea83130aa2100c632879b09721c545798b3b02722264639937d108a40bc4be88b314ca295c4fa82190ed61db43a084e503ba08240ad83b508820f7a04dcd91104a03c42d780a118ba0264632809b17761f8c90040a18e46444a04dc76101e236442d7813926fa31cc20e8c0310ea371c03d88f9207630a42dc83130136081c3ce80a1000b25f40024139885e364420e882510aa2c5455440a1840e026c28980f1207630a443a8d911b8e01ec2dc841d18060c4c2a88403118a23dc0508c3912fa275c19f8f291b2216bc078841d18060c4c201903b185220947078345173e03243338ff302a1028602980f1180623dc462879d040e1d841898c2915e621d447d86070b6e2104108897d205e27cc03d8a5713ae28e453286e301421cfc8788e0f068a4c04a1788210bc2033c158909b07ba06bc4bd40a180a608dc37188f5118a16e43ce83110726081c0a18983148625f46c389a7135226f44f289d71c32082c1358783067e0d0c02382b70306178c2aa409f8fc6497204dc0f10e2a319404cc7c9031101ee62280f1188d01e63758c3a80ef4e441308c3b04a62fbc61588cf112e2d8202dc7cf00af1ca4432878926562d7202ac6431ef501267d58c508047014c01189650091014e04c8b7b013e2dfc0788b7700a608a45c1405380b62d2c04c8b7b013e2dfc1e4809b00f601e403b805700a601547a888e511ce1a6c3ca87e50c6a2d6c0508b4f085a11ac1448a132905028602d8b4b01322dec04f8b7f079223943f2807700f2015403d805300ae3d4434d85d516ae239c31a87951e562d9c23588f900ee01e402a807b00a6015c04d8b850e2a2d8ca4188cb0b7e272c14b409f81322dec02d8b4b0b8a3eac5bb409b81322dec02d89e11695026602d8b4b00f601e403b805700a6015409c809f0d3602643ca87990f562dcc5bb809b1706216c6cc89b706164c247d380a081330d0402a805700ee01e403d8053013e1a6c09c805b16960c2c04d8b830afa02f45b5893904022dfc5af8e1502ae02642dc86a5169e2d6c70987e3168e4a9c713409f86822dac02d8b4b0fae24e45bf809f061620d49e78d91121104e602d8b4b027e2d6c15d813916be02645b7832516ee2dac49c8b7f013e0c2c41a93cf0b6104e61488b77126e04e215dc13f16b6016c5a5807b00f201dc02b805300aa0d043eb869b01322d7c148cb6b040324e44a48b7e8133194404c413f96d6026c2be813f00b62d2c49e893916ee2dfc0ab8949050e08045a7428786160f1c712426d88322422116c16b00e908061368b46813f24f449c8b771cde2dfa04cc13f0132027c25c87b1237a237a09fcb6b027e24f45bb41ef88b2365c49186f30b32395c7118c82827f2dac02d8b4b061604fc5a783a3072e2d1c5a989331706365c22c921112461bcc37a8e56827f2dac02d8b4b027e055e2168d6f0b0904fe49c8b7e825f11cc097409d86524b12040c321085a4d9a02dc08116f6016c04dc93316d5016e09f8b7702ae2dfc0408b7b00b60e4410083a1074a2d3c5a38945085a4c14484405b82ae2dfc09f8b77170625245af857d16d61a940408b7b0c9a01dc03c805500f6014c02b805b170a1e9c04e80990136027c46f8a91152621ec52882710e2208dc36a8d9716a5055e04081ee80cf0c84033413f87060206040822d170502060408b7f02ae2d7c02d81f716ce16e41438b5b01e2098c00a8b6b169e1a9409f834916dd08a649a8b6a82af2dac0408b7f01e22ddc0ab89350af9055e1438b5b00ee01e402a807b00a6015c02d8b8501022dfc0788b7704c608a40ab8b471a32374c5b141578cde36cc0ab4229969e0a445a3839f04510a461438b5b052218fc4c58b6285230a1c5ad807700f2015403d805300ae016c5c2808116fe03c45bb87a313162d8c1d4948284530a1c5ad807700f2015403d805300ae016c5c2808116fe03c45bb87a30132026c5a386591a322d8c330852f0452157450c80f714290a1e02d808116fe03c41318b6b045a2e0c2be8117002a2d1c5a7839f207609b604c809b16be16e4352864f05fd08b65b5808116fe03c449a8b76810302042f54229a32a2af4a41413f80ee01e402a807b00a6015c02d8b850e2a1e748f5864b16d5020603b807900aa01ec029805700b62e1404d813f169e08b41368b5b0f5208a48ca9483095a262c5fe8b4716be07dc06a8b671b7a02046b9422980ee01e402a807b00a6015c02d8b85027e2d3c116826d16b61ea45098a1903c20d9c5ab828716a60ecc881844d269e1a6c1158228850f01dc03c805500f6014c02b805b170a027404c839326dd09b603b807900aa01ec029805700b6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30659b8107165500d63088fdb0522125c5a1402b80062ccc4f08035160e000c59990ad163608045978b0b043619845958b1f00562c3c1df8e33166e4c640608ddd164d086e0018b33215a2c6c1008b2f0f6a00d45838517161e076c1cf9179137a296410d8b13076636d458f865301aa1c2a10dc20100062ccc8568b1b165e1ed401a8b07073e45e44dd8ca3137a081c01c80370622249c1ba8577163d00d60018b33215a2c6c1008b2f007200d401b808b0cd2263c5898b0f0622104c58583930f6a45e410389bd155a410452c88a11a1a2c7a100c201076608041c8800316661f043908039006a086c59f80f1048a2cdc58580ef165642b46958da5163618d468187bb03f640fc3b3826e84372c4c0018b330f820874587831104522d0c464821b11c508a610e820100062ccc3e087210452216c6d2827684532cac49d8b36843b0efc100421b84020e440018b330f8200e401a80370c6a19843348b1f160e359c06a821a8403000c9498b328007000c591821d040223142358b42840308740018b23040208a4597879b0f3a2c6c3658b0a8453000c591821d04021e546d28b1f007200d401b82bd11ca238c58d83910c6a19a43d48b0716163d547468b13161e0c4469c420180062c8c10e8761007200ec10087130e2a2cbc0fa82290ee6211415b8b43108e2cdc3e98765112a239413f895505110ade4918921208e1bd2144c2bd1b4a1d5c3ac93af15c22022100c21d00062c8ca138a6514da29641b3822905120adc585820122f20e7c9068b06856f0a24a138229165e29b44f68a6b139608740018b2305763d2c15b8b1a85770e441db8448856f000c591821d006a00ec15b4289a84e08a45978a6b1396000c591821d006a00ec58782890d960f0c58d82b79b6a239c58f863521b90a2610e8b0f284e08a45978a6514b229b40018b230ec22c2c1448b13075a36cc1588db50cca07ec58f8d0d16350a260018b23043a263c58389ed06ce00e401a803707320dd4137831903f60ada114ca6d13da0d9c0018b23043a1d8401c8035006e08a45878e8d16160a2413781fb05622c4c1ba8319056f3d6c01842b1931e0eb46da8a948513000c591821d131e2c1c7468b0b07220e6447288e716261f4c2eb422994da27b45358dd5043a08a458f8289162611241c883931ea22c2a144c21d00062c8c15e8b1b006a00dc8648f55160e2c2c06a8653271908a64f6821d00062c8c6da83910766112210ecb3b04322d0c10880031646069e42a81a684232cdc49e8b2a834f394400789228143105c1918c7724061bd2001c211164e16fc4658037007602841488619147234bc595822900062cbc3cb879b0f3a2cdc58d8b0b01e23c649758f65167e2c3c58f8477160d000e1088b270b7e232c01b803b01420a4430c8a4113da28e46978b2b0452000c0d38b0b0f461ea459b8b1b28a64bac5838b1f23aa086e6a78b0e834f23941c88f551ab6112458740a184522cec3cc8b2f0f3e2cdc41181a7167e08a43cc8b2f0f4e2c2c3d28b1b0f3e2cdc0508b4304222c9c00188cb04362c7c6c790fd0e260874587828900763d0c595428984222c9c0d38b3f11e202845a185bf119600e401d8a39147a290c0f08cbb06222c5c3ba8b13108a283210dc6070c7648843568a391a5e396c256875f043a2c3c8e581e1160e2c5c92e830b08a60a1c43086f31c45069e1148799165e1e9c58587a516361e7c59b80a11686000c4658607007200ec41a890722261c4c0d38b1f0c76488451e8cbb0eea2114490906912462254984858b05d5069e87e821b1e49028611481a716761e7c3d28799166e2c6c597892b01422cfa114c211164e16fc4658761007200dc01d822916760a2459f82910c3228e451e8a3f197637dc3b88773165e1c4c42281f511e22cac40286a714750a4636b8b2a851308a459d8211164e16fc0018039006e00ec1998b2f0e2a0f448f2422984222c9c2df80031196181c1148b1f0c7648848fb8a390e2a34bc597828906662cfa144c63b126e1ab459b90a51cb509ae49c8b3e84532cac49c893d167e252459b421992662caa108c211167602f45a18219167e24c46e38b368433084459d80bd12562d0a108c0bd04172d0c0d3cb2b126a2cdc083c0f1125e2cfa001c8cb007200dc01d879500062cec1088b2f1bee29ac4d38107166e1f7c58d81a7164e02f45a18b2b0c7e1b7430b41a780062cec0838b370fbe2c6c01d80390f2a232c1088b2f1bee29ac4d392b11655041e595803b00721e544658211165e37dc53589a71396069c587871500062cec3b08037041608648fb86190c861b5c5838b27078a041a10cc5bf164e02f449a8b428423000c59d8795119600e401d87d30fb22cdc58d8b2b0c7e082c5088d1113361dc4456916e834f000c59d8795119600e401d8b2f1bee29945358a6d14b2272c1b381a7166e08043f28b2b04172c6c31f903e8403069c3ca876116161fa48bc839f022e2c1a0d3cb2f0e2a1e543ef87e116362c2c8bc839f040e343487f40038402000c58788d1071e2c9c2df8795119600e401a8037007645bc8f281a7147a1c541d08d3319762cbc58587730fae1f7459b8b1b10fa146a001c00304031904595400391a20e3c59385bf0f2a00e401b803b23ca1c545978003167e24e459541dd916a06be39387250885069e46f8e6b22dd) (ReplayFast.packedGroup 6 0x157429f8dfe88d315ac078822108d2013227cc07319c913ce0db894505963c92274c72909d10f5e07583d7265205da274c8671019078e0f18c3689cb31045b68be689c704047ca852a8983127c0099149124911a633182208573287415c438598161ea461a4147828e013213fc98704fd0c76234831c85a31c8c6a242c5920e24243638d9082e3154c260416982d2172c3bb854d0e5e44ac959829f0d1a0b4490a416982e20cbc0b4937708a247220b4c32f0b9607140e18edd02d244aa053c0a7071d05a60b883fb23921514757816900e9029e2e580a725660e1489540a78b9612742e580a702e2138c8e488b70646218c3ed850b0eba0b4416244e3817a05c40e28e0324621f043e985572871137607681730d3d13561028fd712f9132e6298c39267a1b5c05e8c46897f40445dd94ab17d912ae188831917ae352c60244a7925e30c2251c66f092f24bc5cb423983ea08e223fc92f001911ee4978c4888ef0b944d2447381e223ec63187150825112e4238d088893417c3ed8348888327446124195832a30d2211cbc9178a0f745c44419835225da13bc2bb04ed10565d68b91183a30241eec7a907b9104e62d80f118bd0f7e1e28bbc87bb13ac11b81010c8e0e6479391e5148222bc2f743d38622077c1e98b8f17322e1c2758715294d0f4e188810107a61c544598a4313da28e41ba883f046e2eaa1e9cbb50e5a30421e2cc3b18322e843968bd6878708dc2758623171e1824a5143b5a70e1b8c1e98c4486ef348c5de405382020e641bb40038006014c25340fb8006014c07d41158006014c08a43a980a639821d2c00300a62a5a11dc00300a608ea008c053000600421cec00300a6433202fc05300bd021e0018053010d0e0e001805310d90dc602980031ce90d9e001805310950d6e0298f3e8347014c0d14355800640ca1a5c05310410c7e001831e868b014c00194688683000c4e7432580a6000c71b415b8006014c0ad43038006288217fc00300a639b2179c05300063a4a175c05300064582013c00300a6009a035c00300a601aa010c05300060082173c00300a6329a005c00300150b96001894a859f000c4a342bb8006250215cc00300a63242148c00300a625e2147c053000625d2144c05312a109fe029896c84ef014c4b4426b8006375a122c0531b1508ce4978be48447226c87d83c906162164335828e843f13ac31c89b2841f081c68a41ed882e083a0f4c1ed03d2087c219421d969a158c219421b87160d541c342199892317c60c8ba1185616e444b8653146508460df8e56840b4fd460141e791ca239c33287e8807300e40f38210827f04fc102421191a24a5409688d106fa069c355402b9e2a00aa105c95f044508060dd862e83cf079c05e821a83cf00fc01c878d023904a62168e21020e04a208ec42d077a047201cc03f077a082c05e8039006a10b408ec219021a24240eb810681cf08cc11e8bb680770b9c33d4035841600ec073826b1a5e00e405e803f077a144c4688261252a4b5c10e8211006a4a6c3d98a5b048a1aac3e4811d04020324997835b1632079c6c0420191a231e41008939256d0916029800304224a6c3d98a91197602d438a823704761dc442284ed05ca2ca45a894ac806b014c001803f04224b5c468929504c231e41de87d5006a1aac3d38a5b04ee312410082b9048909de029800325ae09844688c7902c624e415c92b7048b52b4064841726490876468929518f200fc122821c84d700ec01c803f11a22a3410e8c79252a091646f87d5006a1aac3d3821184222ef2114c8d111be1ee45dc81c118b508764688c792536237c0e092bb042324e45d9420b8416084410dcdc70995082e46884cb0072082c1be803f043337b493d810c842323441be420b91a2137201cc3bd0cda03ac8e380c10071043e336810e840330ec56d8c2a81cf039ca57410f81824d6a084c8ef1a75039e01f842d17ca24f475e8bea8077043c1cd8be5021200ec5f180bd040100ee087839b17ca373c33e803b26b6043c1cd83bd295e365470a80e7064e01d2084c10f073610b4a57403b821e0e6c01f803b17ca52bc084820192662fc201dc017117219b401d410f807e37a2084c0bd077a10b40868909281e075c75982fa820f122c1658e208183005c45c803b81d60dc201cd35b06b64bfc26786010c0a22d42b8856323a1000e0018b2a805736b4009400380562cec135903b000500d6390811d106e34148f8400380062d0c01582191675000e01a8b2300064c6459940378fa21404333810e806b02f45938b1f00562cec05a86070c76488451c8d2f006a2c4c01b839d072e0e6c5838b0f161600fc58d80391cb61a8c3568945167d00e60018b33095a12e476a8b2e806f181c0158b3b016a18ec9108a4113da000c5998039006e0ddc21c89b7042100d6595802b1676000c599893d245a2cda015c037007600ac59180c113362cac0838b1f0b6e18dc01a40c19456000c59980c116361f34595820b017a353c5938b0f1afa2c7c8ea90a1160d041e0018b33018235f458d40c19656041c5a189350181041e060851300562c8c0018b33006e00ec05e8b27165616fc148863f0c2228f4699903f0f76278458540c180562c8c0018b33006e00ec59b80f1167e2cac31f80c1168602f47198b270b7e0a443088a39077e09945878109162d)) (q (ReplayFast.packedGroup 6 0x31fc4688c79176603ac59e804b11f607a430280e900ea08341098c4f0fa24c8c29b421391f6012c46882131fe22642109c761003a23ec46885111fe24682106c1770bf907a6091814b0c8218d463f88d118f22ecc59e84cf00ea03a40eb83c71f2d048e0a586411766048c63f88d11fe207a403988d1167a31fc0258c790c6a083487091a107c214d2106c1230c6a31fc4688c79167a012c0a58641051605dc109820c8517048c039863518fe234463c8b3d00960a2c262872f227e4f8c57c428b8c6a31fc4688b3d009631e40a5864101d6048c146820d01be0a82106c06f00e6083439893dd15f23c84165913f21ce41b43c3828a854318d44688c7901d617fa146c04b132213145c6821380de1cc49ee8af91e4221ac7cc41e991a21454091c0eb085e242a075c8d1167a0f1c4688b3d18fe012c63c863501d6048c7928075099e15a47f885368247234463c838f207613e2075c0e9032e3e5a060c14b0c82234459e8c7f018200fc5d940c191a231e459e80eb0c6a31fc0608263042647041d5852902460f5c58c85cb051a181491b81e8851b234463c8c7f167a084c31a80c10756133c97f421391a22cf401c8c7e8297234496c8c78824718d493191c107ae030407591f50a522c64300819d0426133c03a407ba16a1fa481440518abe048c624807b187e052c5d88051188215541088bcb207640842358437192a307c3518c2f09fa1b541469237085e364467a930d0b3e0cb412f84e717c63034892811717290a362af84370daa11ac617812318924084351903b183e052c1328211179630fc484810d1066065c186810717c60f2c45e42119a3e13cc245412384ca048a0d9c4371a9e145c050866b0fd239c422e804105e905ee2c8828c811f02841df817b011e11740d9842882f74dac1bc817b002e0a82050c3bf1a9631dc050821116a109961328bcb01e231242af88750ad62e542b78c2f1b3e32ac42a80311246001c21c947c8adf11ac2af456b931601446209453181a410460f84b901e209840a58bb104ca2f2c103807b187e30bca0887151886155e3e3937884cb03c42af8051188219e46218d4f0fbe30341328b952082263c60f8261185e291455342658abe353c3ef8c0d0cf2310c0a58bb1024a0994617889f119633441ee8be284cb157c33c81a7188501ee3ca807b1a9e2f2a03dc05102961b3c622855f176231043da8c0d0f2a1e746219453172a38cc1c892eb215a13f4468807b04c2307c61f82071aee09946968f0e86131c541c9870684d301cc184829f08664e5207ac3b31b4e113413480f489cf192c8f5448b81e20efc2168129128a065c086414b8916139c0a5448b891609840a5453fa49214fc786414b8296307c245cfab024611ee81d8c48829701446208557172a30fc7b28c0d02962f2c6cd8f19131e310c2b58c44829701446208557172a3d9460684b9187e192c2b78c49079a0cd423d800d02461f848ab8227061648340a590230912122c51784530806434c550813f1206203c2d8447b987e11ec2b7c557172a3d9460688d100f630fc0288c410c3639fc621856ba0f630ba2abcac11f5631141e481250bba239c33a8c3f00cb11ac12c40519f3a2ec42af8c3f0ad630342ab8c430f5215dc391806508d630bc31f84eb04be2f8c2b78237179601440a9d309100a164424f40518daa0144422886b0da60524668815309f9097e2358c9508b2097a2bbc4370abd155e2bd855e88c31f0439084610f8234b46a78d2b0e423e7490b8a730aae254c12d860d162217c49a8456f889215ac606855f187e3e745d88c43046e23343d48065086e11ac36a8c2f0c7e1cb42758b952082307c13084fd16c21b4c256884516a21dba2b5c55f1f3a151c85982bd0fb22e546178d4f1a5a2f2c5f181df06660c4460f8c3f18920984101912508121b5463b80308abf2344623800d187e24bc49a807b1891156e1d992928aaf1c843e08cf90f1e1bd46f3455586de3dcc2b88697089e1144009844d17c610e440780f3179610740788449207633044198c410c4a06440cb8bb11c4216343a783cb04b6310c7c5872910ce1bf2224d00108911546290832e8a8b0c8c48040938126023c24f43459da24c5a186c45906fe0ebc387402792161a8c484880f20760f54660883318ba05f40cb802717aa0d7463e830d08a635ec3fa8922861b319438a80bd188e30a42dc8c53180623e41868459001e13547288344861b0c4c05e8c4711f216e424284870a8a39dc1d7830c8a8b319438a8bed1fae050c2238bbb078e2e7a1a2cc7914ae28ac876834486bb397c7388453213201062c885950519009e05e8c47207630a42dc890b198206440cd817d07aa31743518909101e31ac45385b31a9632540138c650e520104432931906ba397a21aced11fb1009e1028bed18521d8438a8797119a13548bd8a57145612cc25d8d0b03f60d7c1de83bb091e2e7c5dd85e7019a009a1acc5632352248a148c19b086a0d6211fc2911a8608fa0dbc0f1075a02040db8283159d05c62488553143605c229fc5a90ab9086e195821a8a6702247989076894b134c29985370b1212948e290f68a3f15b48c084d88a3b07d45a682d085730ae429d4509981a1b5c60744f3a08213ca0a3c4d3160a44ec3ec91c50c0a15bc0a34501a42a1bfa234c4690cc217242978da5235a) (ReplayFast.packedGroup 6 0x5ec0a58c5f03061c546368c190f5a2e8405e813f115211ac229825318763aa492541838306319a0c5d1870909060e0c1817b02962e8460c8c55017a01440c58a3d08d630ec5ac8ae48317016c5de804518da317c3d68c550cb221bc43d8d330a3613845a4822b036606265de8bd7196e0e7c137418398da30640bd814b18be1eb462a8ba10cb221bc05e8261185638bc44b8a311a66423c0c1417b98da306462a80bd20820f2c1308c2b0c960624633929318be38bc5188d331d92138421b88651ce22d440bd8e66831302f40289041185616e460c8c550c9609841e5886f18da1d844c588e704a630ec9ec8e631196270462f821f0c52293c0648711086e07d439181c902a616640a48ece8307016c5de414b974231b47ce8bbd1832315405e805103062f5c0a581888307315460c8ba11f3a2ef463680bd00a2060c0c4cc671a3211ac61d41839f3a2ef41cf833518aa02f402887210f82060c2308d2d18561a2463b80ef1dde340c0fd801e83073e745de8c1918da1eec437814b0f821c8462a80bd00a22fcc61d8cf90c7e2c4425690411742423c508899b0a5643a20a5c7c11a9d04de5ce8c51186e2fac5e9852b000e28e209ac1e318a103ae06780d704ed036e0fb85cb29bd032e5d98baf010f1b7436b800d017a0142029c0c101b64d1c006892f009223ec06080db201a4dfc006892f00a6353c7e180871862246c1bb80cb1afa514c12a8f83172e00c4a21839f2726080c66a8d2d243d032e0608053019634b44cf40cb8182036c006892f181e23ec1bb900d26fe014c6a78fc3010e30c4571836106220e4c06582551f0641643448031189a325c9c98b210f6a353431689df11fa206c40e87191b0e0c92065c8fb0182036c006837700a6353c7e1839306220d84806937f125e021c61886e90dce2b8c48a891b0b960b6c4718b970c6a01140808b7d13ca27a44f58295052621ec6ea89a71f1200c409b8135234e05a486281d101961ef44d582bb051e08bc0fe82d504de096c3da902b2669021e6188c4f03ee0b6c9758fab1a5a2e5c60783770e5a267a029c0c101b600344978c310dd21b9c48a891712364d1c47d937f201a1b543ca87c70fbe15643f087d3189e07dc60783771d7241042758a6b14da2e5c4e589ed0c8e021c11a8053133e50f403992fa81b72914060400f924a2484430800e818323ec36a926513720df2054c61514ca0d946fb409988ba1bca023c7a70476237a005cc0f1d72313a002c00511a231e4468903b2529001646880c1167203ac1d0814b0c8231fc59e8c790c6a001426285cd008e02a4626820701b61804064800b14c225341a384031c01002e07588d101822ce40a586410c6a31fc63c8b3d008e02a462682070f6600142468ae30a2631ec04c88af2322002a04ccc7f0296190446880c1167203ac002863518f22cf402380a9189a173426280db0c0203249c58c3f237e16fc10383a1016a0d0c4eb897d0e2a0264627400b915e0c5418b8741001612f206dc0db11a218d463f8c79008e001439785cd098a0df405e8855100a150c7de40db8c6a31fc4688c79000a17342628fba808f234463c80050b9a31fc26286351f763c82002c0eb11a2030459c814b0c822cf463f8c7b18f218d40c5800501b62cd40c18f212376036c91b880f0d460e8405a80e90d82064461f85bf008e2fec20489031542276c4c0833f16421c4c0fd8c4d09a61f543ad404784c60cbc0c48c4d0b1a011a0c4c4d30faa180445a875b15c20ffa0c1c8d118f2062c00280db01822ce40a58641167a0c44a21828b17c9036e3648df8800b23440608b390296190463c80050622510c5f2894911a20a2c59e40a989a6077485d4005831603ac46880c11672052c3208b3d18f231fc31a80b501521b1c79286bf042630fc0bb85bf237e110c25684d3189a1ecc10380db0e26001206dc2a30b2502a60c580eb11a2030459c814b0c822cf463d8c7918fe18d459a820d02ee011c62684d3035e176a023c0a902ee46ec43a8ae3024a144c3d98207008e27740c48ce70e261d042568442808f081c3d983a106860cfc0c1840f01b626144c4830313a6259c1448047103645ac133873e841b46ec1d08731217631341038189067e2c842018bfb0b1a3d645a681910d1e06f20c4c263016a23444eb818906fa313c05e87150419084e3638f250d7e0a74219418b91a2030459c814b0c822cf463c818b01d2037c1468f210e62084a146c31128862f9491f828b86fa0ec422c8d971b4e21c4491421381d623440608b390296190463f8c79167a062c07480df0426313410388d901920e8413180b50686275c651818905162f944838d8d06f90a2e1b0820704c6313c94187151a2a18241ba42138e4e4a220c5c8d101d6098c0a5864118f231fc31a860503d2134c626818b0e2a313c0c4c7c910a606241be86ed017a36042b28b59192a4dca0c5c0eb11a2030459c814b0c8231e463f86350c0a133c1318b3d04260c3c188944317ca0ec44a492cf089a0df46f589b7017a343c0c581bb1ed64952109c0eb11a2030459c814b0c8231e463f86350c0a134c62684ad040e1ecc3a08a57016a252459a837d237602f4106c97d0b7e30fa0f4c8b50bfd048e2df91bf148503ae0a586410c6a234463c8bb301d62cf40918b3503d218140748f6c8247048c0a586410c6a))) (q (q (ReplayFast.packedGroup 6 0x42cc60783cb23762b8c2ee80bd131623940288a2325264e4427e8c3100a61e546278e17119613ac10f8a39147a2d8451f8cbb095a12bc25a86810cfe079405681810a720b9416781150a3a1c8c0fa89a5143e0aac91283cf0011023e1708be4810b145c03cc46b0ce901de929806f1c7d015646693f8805b09245c78b9117323b2c5cb86a527f1004604781e301de004433c8bd700ee1f7c615805518be31d457b9453174242b461d93b518aa4d540fe8bbd21d218f4318835a802301dc0f187df039203bc615807922e630ec0fb808f18aa2bf4130855f0b72015462f8c670e2a4eac03b81e3070231d419a802d177a32dc3ce8a330966514c62a8c2b15ee2e842e380d5088e28ac4d98d11133613bc5c08010805b01e461d80ef03ee098462a8c2b011e157c2dc805518be319c38a93ab00ee0e0463a8f651742171c016844714562fbc189899b180a021407b8b3080f304bc03b866501de07dc1308c551856023c2af85b900aa317c63387152756078c3ef8381241a23ac5d083b300f2111a097c0770cca145c5eb40fb8e2a08dc3868311148620b203cc31117dd01de03b812f03c6432407d805501de30ac44b8c1918be023c63a8c3b00f2231c31c8261154e2d8463384e1252104be0778c2b011e03ec2af85b900ee015444b8c190702317c63a8ba1009e194c0978bd70c4203542f48a2b1a2204c49d58c6714a6301409d822b1e76089c636413b876e0272098c2f106560b1a097c08f00ee04bc543937e825f01dc1d68c1901de30ac5d08653011e03ec2af85b900aa225c62f8c7518ce1c543cd824714ca04c4097928504563cec78c8c6c825f03ec60c80ef18ce015462f879b0e2a04ba098c0fb183203bc633807700aa317c3cd83ad0e2a2a54097c1fb04c2086207dc0ef03ee023c02a8077027603ec90d83b91c664dfa07dc07701de07dc54381e280ef03bc03b81f7025e023c428937e80ef03ec097808f0cd24d540778c3b00aa317c60c8c2b04c201dc55384e118ce4a449bf412f80aa317c60c80ef18562fbc0fe8bbd1742249c5eb80fb0cea17ec62a805518be30640778c2b17de07f45de8ba1124e2f5c3da80fb0c6a225c0478c750abe09841df8e5d1462339c699908f10de19e46339165105e07ec4418c0481f740b45f78ba1221a306402a8c5f01de30ac28b8bbd124e2f5a077c0ef25d6078a077c055183204bc82080fb03c603bc29f866117fa147c471412f81f62fbc02a8c5f01de319c38a808f275641045d08c3b03fa2ef45b483dc81f731541b180fa81ff3c8414f817310120f8c2a5801281f703bc633808f2756078c8208ba100aa317c63a8af724b2357c69692eb07662ef4330879518324da461d9355008a0bac4c98a111c7627dc07f8a3d19764c046fb822b0462086c07d83a917ae349c3bd878481ff023c63a8af7177a30ec8208ba101de319c17589bb2756015462f860f0262185c2e180ff048a036c0c440ef80aa317c0fe8bbd01de1ed46be8c1881df03bc5f781e30f8e34b2077c1e30f8e353c5eb805518be081c188904117420e640478c751192078c3e392eb1b4a306461d80450202255a053c66b1e890156077812f011e015463381db26fe440c7d58d4f17de2ef447283cb078901567ce8bbd0ab62fbc39087c1011e01542af8c7501de30ec463812f18aa353c34482db17ae33e44ad8ba10456138a02ac08f26fe060c6338721028e076c16d8ba101de30ec0978c1918aa18fc047935518ea231c8818fab1a9e38cc5f78bd719f20e44080822b19de015415684e113ce412c37d8aab108a029c58e891c8307051c0ed82db01de04bc047937f22063eac6a7818283b7023c3e9937e828f07dc077812f0d1103be09781e30fa607f40a387210cf2080c0ed91031a4a03bc3308d0309ae07ac732420383c6051c3348d24828f078c3e9920d025e30640fe8bbd18ce1ea40f187d31742440c6a78bef1b4a2f5c11b8c2b06221062097c2bd028e078c33c8bd70a8e4ed4615812f17de30ec0478c5526aa25640fe94531742148c53d912483fb3eac0f1c08f26fd04be0478147220604bc0d241478fb234b48598bef1876023c5d08c5526aa078c33581f71856051c8928bd712aa4dfa0f1cdd105be06920a3c6a304c219ac0a341dd817a1ca4432878b0f1213fc27d856502970bbc9b9408f811e43a405e808f0296315447186650cd619c41298c3b04c230ac5d091250393353c5eb408f82961f945de87cd18ce07245f78237119a315405e805108d6094c61d808f11ce145c38683cb17ae138c5d0408f817a01442df814b0fca2ef43e68c6703922fbc11b88cd0fb2317c38a87df18aa18d4335867104c230ac5d091251c3204041cc8bd7147233bc04784ab148507260a581af8f9a1f940bdc25f086d052e62a8c1908d630ec31f80bd00a216fc129814b02f606bc7ce8f1918be072463393d926d21e6c38a88e524b2290477a83cd13da21144ec939c8393016c0d7c17b029606bc6cc89b71c66399c23a8fa6835f353c2358c6711ca34b41e5818387be2fba0bdcc55183211ac61d863f017a01442df825302961e543f087d30f8e2ef462f8c670e2a4da443f8ef5046e21148be8bee829711ac0d7817b0296317c0c1871518da30643d68c551742196405e805104a630ec9b485bf249621147548b5108b200c49658bee835f) (ReplayFast.packedGroup 6 0x280c55087130cfe21546558539100a46dc5d4402da60e00b4a298c12805b514c05e80510b7230445ee8ad300423eac5d540218c6e0e4c010400f97a22f3ca298aa71789000e000813b015e1f4c5254001816e016c9838053015a02f402888f10b72002435b85dd261600b40008bc117a22b1c5e48e19020228e45208d2f147e27b42f385e50cfe0334248855300061ccc7ce8ba507ba0e6411b835506360dd2001c0ad017a014400486b711e2014c2dc802d016e00045e08bc91c3228e451f867f0bba4c2c69785e50aa6179c06980cd14b22b1c02d8bd1260e23eca4e8bcf14861da449d831b1ab2000c7d58b651749000601685dd261602dc02d930700a602b405e805111e216e400486b701aa47545158a351a22266c501899d129a3f84340800f03be3524000803116a231dc4228e57034200ec70c89b30db643cc5d384ed048a02545f3879d255d00ee5f086990806425490a88550075025605e80510b72386407793fe801f02b405e8051005a00248ea8a2b133602dc7ce800f09ca30ca007c0ad017a0144016800923aa28ac4cd80530bba02dc35b88f1079216e402d930b1fc24c1c47d8715012a111c6ac8f0f0616003c5a884531efe395a016c0b700b64c1c05680bd00a223c42ee8b8b17362e241888143028e2b0401641479f3a050e5c48abf1726016c5cd80b717161774985930700a602b405e805111e216e400486b711f62e1c0ef8021173203bc33a8e0b029d045605e80510b722e2c5cd8abf17122e1c0ef802117320c445218d6513ca28e407783c280430c442e087150b76081c5218973116625f472984ef137a28e45328ce7129a28ac25d86df11a61ae4010405b80b6050c08a85dd028e014c05b800911f61f1c0a74143828e04542ee8d4f0a2e1f3433a405b80b617740a380b7015a02f44328729028604bc3c5414f9276356202dc05b0159051e98c80ac828702f4313878b04b618343fe41318796122424282c9247104be0f88d36822b21440988008816f02b45ac80b68117022c1dc8e5720521dfc32f40b7815a02dc09785dd022a357a09dc93b001104c649d80ae825f02b4004893b1b1a02ba08ac675048605ea05bce81015b11fc004408f978a03545c7407b815a06040b0404f8732081c504400991f6013c9bf807b009e23ec31480b7001201ec04780ef817a1f6411c408f801201ec3ec808f01dd02de004827300f5023e03d814f001101ee02780090bba23ec04787e50f9a3e6408a812f17ca0eb41908df500ce01ec05b412f822a1774004808f0f9a07dc02885b9189a313c38a804f11f63e643f291bb0a2e0efc05081e7154a18d46f0803100a61da45cb41158bba002404787cd03ee01442dc8c4d189e1c54511804f11f63e643f28bb30f2a314440891bb179a04545f288cd0285023e0278c51189a204400491bb0bba023c0fb8c4f00a2288c38a87970b7234b45f288cd1a9e2f340a1809517663d9478d8b972396378208ac04f18a2204400491bb179a04540978aa112061024098412f979a1fdc7508f3d176504562dc804f18a200248dd8c31119602548e58117172d025638a8811145628c4517897d19ce2a846df83391205023e0278c51189a204400491bb0bba023c0288a230b7202543328de10ce22e5c08a8be5025e2f348e58a2f1542240c204934702630314018412f8bba023c51180510b72002404a86650ce2045455c8be4822b014c6a78a74812b013c47d937f012a0024077c05b03b9023e03f804f80123c4402785dd03ee288c4c6805300121f7ca298d4f1a5a023a027c0090fbe0f442ee80ef00a226340298c3100121f7ca298d4f19d635cc515899b009d03be2ee898d00a630c400482550cf200c45e681791472514c985804f8fbe514c5cb8e1d1a5a2f92004c5dd009e0f2c08a80091c6607da004c5dd009e288c4c5812f001a04542ee8009192e313460793911862014c07788c70f8e49a45b0412f822a00246268c0f0bba11ac2ab80ee822b314403f892d18ae325421b85dd144600246268811181e1eb464b804f0796262c47293911862014c07787cf02ca09f4432872917ca28e498488cf2282108427083448013013c1e588fb001242749bf40ef8bba07dc6278a2301dd01fe47d8a84809f01fc628804f179a1774496808518ad01fe0278bcd077e17741248b97181e46ec571887512aa145c7198fab189a325c6db867503ee313c5d9805114461c5402285b913f628cc7068a2b146207ec0ff881b1a663d6c1588579034e2b740188a2725420c7a027c04f0bba09245cb8c0f066a04bc09d800d028e09940fb82550062510c2048179132a279403f8be5220604c46268115176622b4a5b407f866a17741328255288600c406a88c9072a1a645599053087e402c4eb822b0a7a0ad45aa8bb31b7a05fc88581d100fe26b20a3c12f172e03542ee82490b7235cc08a8a35220625345f281a90d2104ee09785dd017a01442dc81151c16107c33a412f972e035419a85dd049246ec097934d017a01445118d73145628d45178a03129a2a8409d803116a203142298c7717ca1b5434c8a750d02100c37a815923e503165a883b3018a02746d385991cf904ee62891bb11f6102418989031c1e20445d98629189904c61a98675107104be47d85b9150a014208ac04f172e303c113896a81df30c40298aa68013)) (q (ReplayFast.packedGroup 6 0x172c7e9865b0a0e1afc056934d0021003e062800e836b05dc3378b8c801f003c13c8010813b06d40ec400f813a0ca49a68fab001d02760d683b3013a095c0bb832919a506b613c8011018a06a60008f82834f2f346108bb3181e1e445cb41a19f1a04320c4c2fd184d060e153821d06dd060639787f902d60ffa0bfc5fd07b2180a0b8c031180505960068c7282c707ec84240e78e6227ba066c855019a248a028c0e7188630fc0288c47126624f40b28c4b188a04ce72f89b708ba1bb424f41198e52094466384792516182c0728119266e04ca073c16501cd043e2b1880481cf01446238c3f021e3124073816302e224cc6254171883a114c49289231cae42544448f7282c730fc0288c47127a31120a9c41d08a631dc4918a8f1cad039e0878c4901ce40ec60f40e7987e014462380e70cae058c6208153179624f40b893111266367c625417182c6310407384b91516266c5468d2f187e0144623865702ca30bc81187030d25039e0288c47187e24f40878c4900a2311c0a98bcb17f20c4c0b18c41187e053c60f864d02ca05c46258c2f181a1d8405a8adf188a367c4128855072e0d9c988809f0876039c65241799946402a0b8cc3f00a224cc62340a59ca23254052416580a2311c61f893d126631140158c4a82c7043c6248051188e30fc49e8c45214620d448481619b2233d40afc56d05a1056e41583d51b2233d426882d082a730fc0288c4702c624f46248e85188900ae01592110de900ae923802a829f01440b1847a828f3d6475781bf031e00620a1c4590a4e070c06c40e182ee0894070413b85f207142cc801281f30a9414f80f9002615042a4822c80d3113c034411d874e0c8423c84810bb206d4174410f80a2058a085c2e5135d04264928cf3063903fe63480bd188503d662080bd18c103860bb85fd0bfe133c0718074816705a41f7832f02e610048ee82a5002502360018bed207652ba01dc7231046215415b4003959603845c58003174e042c5f4808d01fe2f9c38a879d01ea2fc405e8be317ca043c5f781090d4e047431a86610cd62f84983899f15d62f7427592b110fe01146b28a39147a08c452c8a3f1a6638f433f86811c76283c29d80b3007504760878bef021203fc07a8bf117ca02f40858be917ce1c5404680e11716145c49d8beb25d6069c5ee8cab17c24c1c4cf8aeb0cb23bbc961410fa076023207ac23301e903fe0878bf101fe08cc5f7410f811a042c0708003009a043c5ee87d90cd6134c97584a5213e44fc2b49248821f03fc5f78be5017a2f8c35381090e6602342ee810b17d2000c5d380e1171601143d48659021e1f4c6d28be115d6267c27592b1147228f451f8d330cfe283c0b8912c821f000c5d3810b17d22f9405e8be301c22e2c5f58d1908d62f8207fc08d02162fa40708003009a2e9c5c580f117d62f940878bdd01fe02f45f18d1917c214fc10a8468821f03c4110866b09a608542f985fc81ff2f9407880fe811b02340018bdf00020d245f7408d82162fa45f38bdf00022fbc0788beb17ca03840fb8be3023a24d45f89307021e1c5404685b91c0a17545e0949f17b6361c47c8296823b2f7c0008bef01e22fac5f2846b1a35043e5f38bdf00022fbc078810b03ee2f8c2dc800301c21fa46a78fb08217043c0858bea821f2f9449a8bf106f6042c5f5811d17de043c5f2893517e213042ea804180822a7208ec93b17c9043e0858beb244e346c5f2410b81e21f1c5f7872917ca24bc27a8bf080072f940858bef1f56000a085d03b01c22f941e488e711ca1f9403c87e101ff346c5f540e1a0822b2c5ef800117de03c45f28beb079603845f388e711ca18d433886690f2a2f744cf8be1160612e47318be90c362e9c49a8bf11e5604742ea8be3011a408c5e08bdb145628c410391eb11f2280c673923d0e321a0403ec07d16f2056a07acbef01e22fac49a8be481c32f7c0008bef291a0d2206cceb11b2d034e8038c47187216fc26588f918a62bcc20684090816290c4c18bd51472361c4d4852b23be19fc3408b9f182e057c0878c2918f2042c81180d90aa609fa066c46708ca004c430882519e6164440483e7121102de1e38fa8815b0ca40b485cb224e348432d8fd3104e03fc959407799020cc202dc3dd18b100ee1678a1e802f0d7c1ab8077002d00b64ad81df1749003e1d9844d01ea0e241c3841b03763abc1f1825c800f0c4463180af173a316c5dc82070e2a11143484001800e0002004c53b03590006007800100b602dc05680bd00a223c40048053005a24ec01d4095886e07d439181531cae247c0ea8130807700c405e80510b7217746318c3717d602bc5ce86370ed2353c28b87150cea1f6462d402d80020284056400f800228b400085dd000e003c70587d31c11003e00380ad00023c6405e85dd1372215449181c51e3a003c790802d086a02845ba402d916e1cc4397835101c23b4a007c9b90b22215449188051012158439882bf01424632000c001000f11ac056400392762faa000c0091276000c00080b700b64c1c05680bd00a223c42dc80090d6e02bc0038be118662f240ca831112fa514c5158e5d1815001e00080af000602dc02d930700a602b405e805111e2002435b8637001e00b401d92b11472001c6558030807723c42dc86b711f62fa462c83111cba12e45158a2f1ca6) (ReplayFast.packedGroup 6 0x2fc070c32f1d3a073205fc5c9011201d40d68fd30646262c76640b981723f4c39785431ec5022606285c9224e1984019829f011217f478680bf018f22dc197849b0d19022601985c90cc203140638425053e01cc04491c9065e32b436840898066172433080c5018e109414f8073224e0fb404486d0818f0a7c1fc83fd116e0cbc3468cad09420802062c5c90cc2012401987f1021e1fd486a929f039a0ff406280751942031c070860113164482070c6610b921264315868b09f1031e33085c90bfa3c3424c91210c5e04f447340c580de35ec0a240498066003c4ae817700920a7c06288b7065e031c33080e1021e01d47dd84c5099a12644c584d8821f15c416e40e1900a32342a18fbb00e9034637c81c6818f012406283f707d60cbc191830f116e00cc4ae813b00a20a9414f8177001e000c81d8b510022003488a8f3500a61be406386350cd619bc2e880d1019217e476680710326071c0098549100a1544270850303ea2c947d58db701c22f2461a8c33175e065410740d1801e031445b803312ba05dc024829f02760cbc1f580c70cde17445a886f907ee0a940688603021e20142a1854900ea43ac0aa410f806625740bb80d10c06003c06288b700920a7c09d832f07d60c8c063866f0ba219ac31a8b510df240ec00880531e6a445400683f7061e01441528003101e1fec2b8855100ea13840cb81c70026140c0fa852d1f5636dc0708bc9186a30cc5c98baf046e081c56140e18b7e3594a4e83d30d290346019895d02ee012414f813b018a22dc19783eb018e19bc335863516a21be481d801100a6003c79a800d07ee0c3c02882a5000613242fa8b410936126464680751f56067c12d81d30f26004c2cd889109060e4425385bf0c46070c52089ed06ea24bc94140c7a07603442648b41191a031c03a85ff032e238c447848681a317f47df8571021d031e81d84c91682323403a8acd111e238a062c03312ba012409d82a5053e05dc0078fd3110e0164394880302d20fec06281b5018e17f42ff80e11c92159c9f8853f0a1a2d440dd86f90b36071c0aa40c781621984008803312ba012409d88870e52003c7e9816907f6100c389817700b2000c06880c7059a2d44006812103862f24a2e8c3518663eac0df41c38202128a090c6610c6a0712068c66100662574024813b110e1ca400786351fa603140da816907f6100c389817700b203dc09081c303910316019816907f6100c4ae88870e521c4c0bb80591fa6012409d829f033a3c9403a856d018a034406381ad0c0203dc0a48635039324a40e2c00d0022014c007930700a200cc0018c9d038a3eac7e188f10622037c61a8c33037f0c245d740df8b7e52fc30940d180920a9406281550066257409d829f1e4a00440b483fb033a01d42b688870e5205dc7e982cd27e2037c2fb8b510376071c37c80d10a5d06ee23e88e6818b00cc4ae804902760a7c792801102d20fec0ce8075110e200c3948fd3001e02440df93f10bee2d440dd8d07018a4d320ddc595037506fe0bb81bf018d05a6024803312ba221c394880302ee3f4c09d82a5053e05ac05c816f00ea004c0d681c90ada15a4300866b02d10726019895d110e1ca40bb8fd30172012414f816b00ea06b4152816f0026200c09d81e90c0619ac2b381698a1a166c49186f882770a9414f816925f64acc009859123ba13741fb8f4e809300cc4ae8049011222dc7ee832e81133f4c0b98400809300cc4ae8049011202fe7e980b9080102260448049006625740bb88b706460cbc406849b0bfa19bc7669121154502260198d7b017e022465086d081134b3c1b540498112012405fc5710ac62022024c033011235ec0244089806625740bb85ff0c0619ac24e8d6c809300cc4ae817700ea01240e6926f10522d043688602809300cc03a895d02ee22dc39192ef0da207a4301866b1ad900ce04483f30066221c39487131fa605cc028817700b205ac05f80b907ea0fa421c800f000640ec0348453084e44549508049039204ec9758fab1e4235b413488091ed2180a09dc00d002229f409d938683933c340d686d082770c442df88b3125a27b45be806c809340ec88a800d00a210e4422813b10ae341c1da938714fa24742df8e94806702241f98fd307ea449c39885cb037a01c42c9903b00d20124019886703ea2a0a024d1270b92003c22985cb207644540068011011206f41f9889d029e16d40ac84390006340429c900d0d0a291c4f3892d125e3f0c8208049172e30c418881df07c902260449127054e072466c8068839302242c68cc90022114c20d800d1e420712071c2a7246e0872056c46708ca0552044c177011202b421c800f2076114c008800d222a07240e680e30e2611bc2788db5125e2cb20e4c453001a40ec00880691fa61cbc2a483f1101a215c0e2c92f1f31038e007800308a602b481d801108a201a40bb8089065e0cc40e683ff0e261ca414f87f910061ffc07180c720820484068884c837f05dc0d681210cde117c0da41ad8cc23962071d11500a210e407193f101be01d40d6858b0b2a06fc2fb81ba837f15cc2fc81bb8d3a1be20d6cd07018a29f44458a7f270d031697585ab160102261918fd3082e109c2c68088815b172c89385cb00d240242a586bd25661a84967829f02760ffc45b9498801f0ca40d6800f017a)))) (q (q (q (ReplayFast.packedGroup 6 0x30c2077c1f7017e28e44e08d2f15560a04176818881d307dc02880bf001600c460e8441178e0c4c06f40e38486531c08d40e18032001c07080e3002200640d440e38f9a000c0068019001600c40788f2b022e278437b88e309fa403416b89351bc62e5c3188bb281c3000c003800d03ee13f40438071022e4c2c80680b101c211cc70290210d4624d453a40e183ee403427e800d001600c4001843f06323cd405f8a431e9228e4225904e816307dc27e80bf001600c460e8b9108821da2003c007010f03c40d48010800f3a9c85681f700a200349b880030cca443428b8fa1017e16e40038935179a2ecc626820701f6313a003c0bf000e2f4a038c0110002235a00cc019010e01c4006903b002224bc0584071a5d601c2043c019181611ac0068c0f125e41340084019810e303c6be866b25d6181c47383b307920efc1e58003260e013400c88e30f2a31446278bb3189a4a0c5e68b97040e049c81d8dbf002102c6975903b1f31021e04380b10cd6357a058d03b208203843038011010e02c4696889f08fd03867d580b1802224ec60a4087a082021c81d866b25d6002c018860700224dfc05e80510a2e24ec09b40a78e2a2e6a043c003014e233c00580310632021c4688bab01622e3c080839901c201442df91b50c6229040b289ed07ca0dd421c82371ce2304a070c0bd1e56022400640a79f560f240538c151276034206ec1e101a340ec00840c783c228e2011c101119e12a489280d50d6a101420380230c39031603b8c34817f002c01888d111f223dc02880bd02c902e649d8010816318fc05840b3817a0142058c643171d02b64738e810ce9028e00580a281430c8458c853324a90246224801080ef01142358baf044601c62358c31207652d2024c6610b9217fc92483010a7d0116522823704c6002c01880bd00a223341b0903b208211ac0088b93181630c41c28399008a012428c887510aa4c2449194cb087215d48ae89e513d2078443d8cbb179209c41378955056606541a0915f0ed9012618c81cb01fa10f40ae837513ce06c2019c4f705f5006e51c92b0803319ac3ec84a4801f014c56c8c308017002c0078003079e006400880011ea62eb401980491846006c5e382e7184e32ac7c1404980e201240064071801e000c01988cd0ec20064008800100163d4c12a80a108d632ac07784fd012a1052024c019002200040058f80806700640088001001630943778f8280370064008800100163d4c12a8323082e3d6c2138cdb19e20fe40f69455031a006c0de80dc80333dcc00c80f301e2002c12a8cc9194220cc024836f0d4618940cb8191006622ec0d083ff0b6a323c3fa8b5104aa003c006900d08722bb40018e21079624d4170403399420dbc0c8882b199203c400788b900ee1fd41fe82f9015a02c403880910b32165c01940718fea1fcc197800b04aa21cc28080708163002c03b8ca106de064466487f507fa02b417c8439061e065c3128833105602c443380688163095480684fd00a2003447a884501e603c4007800311a24c1c4398e21079615d47a4891d07224c2c0ca949d155627f417f874c815b21ac056407799420dbc005862500323324024832f120a0fc40348549101901c645c85051932137c2904049916e0602019c62b0c6619a46ff401980323324650858d03220dba00cc00b04aa060a005c0b1006601dc0bb8eaf0b963d640c78019012205640718147029e16d40388049002202cc21b80b9169a002c8208d2881733c849bf400b801a014c47888450a722d143428605148e19ac533934d125e214c947800a816701dc0198177054e151203bd127016601dc024816f096e3484058937e816701dc0198fd30e5e0fdc05c880b093602cc6bd911e816701dc7e983f70e5e02e4405849b0a86449c059832302fe02c436840b980ee3f4c1fb8033017235ec2b88ca11e42004403f86d081733f4c19180770172180c2fe818d07b102e626484cd017e01d416580c5017217fa062cfd300ee0fb4019866f1c0e121a05fc04900ee01bc0b38d210162210a03bc049006603847e9832300ee1fd41fe9237017e132434340bf8c0617f40cc83d880ef00cc02480e11fa6449c03b80bf018e180430180b10189031e26480c700e9031633580b3002201c47e980490bea1b442a185510b2e143c4328853269902fe019804901c201dc05ccfd30646410476640b3827632b2044c92f002101de019804901c21cbc8938071001e01dc0cc819b01d2064c1fe80b3121e174415288010112131426685f9017203140084089806601240708fd300e215447dd85970cd6143c009886501a101de019804901c201dc24d88011af6180a03bc033009203847e9872f00e2202c1f580770cd602242cf84b710d6143c29085f51f36067a044c071001e00cc02480e10e5e01dc33785d1224e202c09d8fd307d64fb437c8089121e067c0e980bf002102262fa81970aa2071c2cb815480ef449c019804901c21cbc405813b00de01c47dd85ff00ee131479281970022022405c80c58df2071c05fcd21269902e62cf885511ce238c1e487e8811301c4007902d023d01c60248033001e172489380c5011201c40b580e080e317243308fbb00e21cbc26284cd0936126426c93ed0c5e18ac16085d30226166437f4089818a172489380490066022403a81ad0172) (ReplayFast.packedGroup 6 0x2c018801b2082003c05e8f2b001a004449780490f8e38cc6968fc318622e5c1c8800303f227943bc4049801e3cac03f8010801f014400c80490f8e015c00c87c71a5a000c07880112082006c003800b006200347e1892f03c22e5c51c800e80930064024903b16b24dfa017c3b311a224d401781648093014481d80032082006c003800b006200449bf851900a604dc2df893b179a2e5c0f0864724d901060c58488805f34b422c8e5f12461dfc0a140238e56244200dc0d108d600643308d25269900660038019017a3cac0fb800d0022006c7d59041004600bc8818003125e2f346278c3100822eca017c0190036008c79580110092238c029802e8093006479580bd0036008c0fb90411f5600440068007001605d436a802f1abe000c4468fc3125e0ddc61880418e5a2e5a017c0070a2600640fb801b1f5636dc79580bd00464104008800d001600c431a888d1f8624bc1bb8ae318622e5c626839f164213ac17589d6804707dc82080070a2619845fe8db51b4a357c9d9851f0091006e00c80bd2295006600c802300362f1c017804108d6006400d80112122008a020c02f01e20194613402f801600c41898c25000e144c05f84fd183a4e448098e17119628e452181e10122110200dd03b11a201040b29041005e008c028800b0062004400d804f000601c45e88c35173607847cf4071805e008c468804102ca4104008801b009e4c1c0018fab00a2001c289800b006201dc2df92b1147207842118ba48037008c49d805100362972027cd2d24b2227a020d03b0112008a00dc007001600c45e98c3703c2006a017c02308d6003449780d080470064003851311a2008c3038c21189e1984017816500ee357c001402f8cc241046af800b0062000c21f8c4f118a1984a218bcd000e144c5cb852f072a157407b837301ba2792011c01900a2001c005803118422f346278c31207641042df8011172e014c0f086471472385a00cc051000e144c05f800b0bba00042dc80110032313ca218023272230c446584492042313435193f88047001c00080110032313c0058bcd0bba01442dc8513017e00c44c5824919d611ac00688c514a6008c62640198002004407885dd00a2001c00c802f18c60624515899b256211ac61b402f803200bc020846b0002004407885dd000e144c98383b308b234b46cb80ad028603643f4827b0131010601780070b4a006402886a5008210dc23586d5009e2f245e78aa717a1013e2ee910d000e144c33a8125079223943258051001600c4189804f032a1d0c03c909b00e203dc001852704f607ba03cc0070c961a942dc80bf001600c451c89c11a5e28fc52785e51cba43b435c91930e2212bc62c815d039e1c740854071832a001c32580510d4a16e42ee8513001600c42c1915121361b7c72e8719020628ac69782e5140629344d786a906d9013e003864b00a21a942ee85b90a2602fc35d4041805e0064000801101e2177400385130fd2238c5258078805f000400885dd004500660288001002217740068019002a008e7ce834880330034003864b0002004407885b9017e002c018893518c601b45e980d50176294a00ac001126a104a003c019000e3024000801101e2303c60a825908d6001c0118b8f002a006460480010022303c7958c0b0cea142487185171789008e005898b0046117426080410032001c60480010022262c011845d098215d47958c0b0a124e440058031002a0c64780805101e2305460780bf182600b46088f9d012900b62e088cf0d4a1c5406f8a431306394c0828a65135212ec32e82b90cfd008e00a80070032302400080111316302c46793910796292c005803106323cac0288c0f0d4a3c0407880bf124624942cc8e57029207542448131050a1f3c7ce814d182630440648715137d0056003800320c611646968d971246166400a898b011603640a48093028607547a3901e802b0064003800320c602b2003c007002a000c1d981af11c900560388007003200bc3f287cd0fbe029c01180150a2e2a9400886350002014c05840238032001c48980a70e0201c401787df0f9a1f9405f800b006200b403981172616008c522804f17922e24a4e8768809f4c2c4898701148a02c41b09307001600c418c80bd00a2013c5cb8b930d4a028a027c361260e031c6198c3102a2013a063c3611c3204048718a41250617ba011c019001600c45d98baf01962e1c5d28023175900b61b0802d0ce21c32053c46b000d01ce0398010805f23b46a9802e80e70004231402f948a244c3808d4f005e004447283c9261601cc1b0805720424c1c05886a314ea028c6198b93009e2eba051c361017e438c08a80a7173101ce48987011a9e02fc0058031179204e45e38bcd149618dc5c487690e2613d4a4e4071800e02f4489801921661f6415e8d2d1a9e1c04001802f01460042017d30b001600c40008053183a2e445e380c71c39001e00c80071f3a021c0d24007803203841218d2d000e00bc79780e303ee00343ef8071022e357c292900d01ca03a4039842f08624c4c04e921d003a3b440f9841081df002c018831314aa510a04ec3b307120274755407387664084395931300e639e2072c3b3116e22e407287631b2239ec086890b032e041a074d30b03ee13f402883b3070e0e2c21c80f701d203bc568897f126a)) (q (ReplayFast.packedGroup 6 0x100c069400f8002001c00a800d18ba00646328715017a01440158c390b7e132c42a917d250e314c0018cab040a006c5218983231e28e44d491df001e305c29c85ad053226e440488e90025006e0008007002a003462e801918ca1c5405e8051005630e42df885522fa4a1c0018205130626a400785391372024c986401590aa0334412833d121210bc1ac8d90801b32ac0008007000602d442a80bd00a245f401580050032003462a8c4f17ca30c46268bfb0e2a1e6418c85bf0246005451c8a8d181e03047d99311172e00d45e6400da95a0064015800510aa45f40038003016a02f4028800d011a4b5c355893925360c642df86d70e2a1da49658a4317424da4546803526222f5a006c019005621548be8007017a0144489870100363b0c21c92d70dae003200dc91300561c0400c800510aa45f40038003016a1b5496b86ab295e24e494d800d0e2a0c643b48af7185610ec9658ba106ce4da401c8bd6801b001400192d70d5652bc49c929b0e2a0c643b48af718564b2c5d082f326d200e40064019805604ca00bc7170e320e0a00ac7150b7e1d2c32284eb148602a2008c00117da30e46018769173d001e008800710aa208c0738723100a03e405e8453049a352c761850b0481004642a892100761c8c42a8823100a001c05e859101262d14a45400f800202f40288c390b7e132c0018c71200e19fa003c8230309000e0008003222a001c42a9294801b0e5c5eb40078006001c49191148017000494a4007800604fc229911480071454000c8d1000e144c0078001001a000c00c8165086e278423081b2800700040688003001a2972001c00d000e144c3b0800b04c600543f4834d1592004400385130016098c3b0800111a2059402280028023003400385130016098c3b080150fd2004446888cb002e059426380510b7e0f74001c17b0005005e00680070a26002c1318761002a1fa41a68ac8802b353c007400b80160046006806d0002410400d80b9172d002e005800d002a00340078001077e02f4028801b0b7e36d4a62400b824a1d840078001077e001c289800b002e353c03b8db500062ebc033832108b209ec44e809c8017005c006800f00360044017800b0e2a00c4746893b177100c600692788017001c2758647001e181c00d801100a6385c51e8cbb017e232c51c8d4f0f2a02f40288a3f005e1a9c33f81e5001600c4340815d24964b2c13a82e30afe08fa017c00f0c0e006c00880531a9e1e5400384eb0c8e02fc005803117663e74626871524964b2c75484590005006e81d80008033244c00bc00d002b2fdc000400d801e03c478c8015017a003400c801706ed006600a80bd0002001c289800d01e2004400787a1092d005e00b801b046e00640038015017a003c4aa80010016374c0068031087e0efc7198f2f017e0e641ee819519d9006e00a80bd001a03c4008800f077e38cc34a4019802a02f4006800f1e3203c41bb8015017a00040038513001a03c4008800f0f42125c45888ad002a02f40008007001a005c0078dd301e200441a784a6802f005400783bf1c663c6406d8002802b003c00080f10022374c0288015001a005c2df84a6802f003c1df8e33002a003407880110d2a00040078dd3002a00340788011094e0054006800f0a2e18d46a78795000203c40088dd300a60efc71980070a261e8478c8955002e000c050821b045621fc64f4017800e13ac000800f1ba60efc7198f2f001a145c31a80f10022014c4aa80bf001600c418c8d65125e1c54626401580a2003c1df8e330002001c28987a11e32353c4aa8dd3113e000c98380170b7e00545cc805b1769005e00080070a26003c3d08dd31a9e3c6444f8003077e38cc062401581e2004400580310002001c289800f0f42374c6a78f19113e000c18c83bf1c664c1c28b863500a600547f08b9b176e30d45208399020227b41b9885513b1005607880110002001c289800f0f42374c6a78f19113e000c28b863500a60efc71980bf001600c403b871509d64b2a000c00f077e001c00a801701e225546a78f190a2e38cc008898f0f2a18d40fb800100a613f46108c23183a309443f822b1d0e019c23f4017801e01cc2168d4f1e5600541df8211021a075c01983c0802b003c1df8019000200440788d4f085a00547ce80170ea2347a00ac0070a26003c28b867508d60064006801b002a313200dc00f003200040088d4f036e000c00688c91e5601442dc80070a261e542168249077e02fc4ff8715005e24d479580f1001e006c631402f9e56003c627801b93c2122a00cc01901e200447c1800f000e144c0424019801e001c28988d11f4202140b2400f800e144c007804f005e262c795805100322784024800d0036002c0778fa1028216e426d893500cb069c626402f8032013c4f08f2b0092003400d800f000e144c00580312722403427e86891b7200bc001843f15da3dd449a8064805f006402789e10036001c289800f0d1236e479584fd009240349c8800d1abe19d40578f75005e01966268bb3192e2f345718f2b00a2001c05f800b0062081c81086a31b9a408c38c8717145628c45018ce700fa464a027c04900364dfa024c0191cbe4c6402489e1017a003c39488651ce24c240978369098101265ac80188037006400780070a2638cc69283cb0cea107c043800f8032) (ReplayFast.packedGroup 6 0x4c229842d0522066c45b949516ea12dc49040439a3e251414d8ae6801301fc004804300ca015c002805500a22bbc5dc8c63186e2fac02388450171015619980fb005d014603f80f70012010c03280a900ae00140288a8d052a428c05d807f01ee0194054804300120f541998055005d019603f800921461a8c80080f7014a015c0328beb18a230dc6138135224a2e748008333017212dc25882830131019603f8009014a015c002800100860144546829500c902ee777845301f10196000900101ee0f540a984b108063bbc7ae4057871a01fa028c8df127a02ea021c07f0012219405c400980a2015c007807f0012365c22c89230b32211407b80a9014e02cc48980b51d0240ec73b80050e02032c114804d00b62a4465d80e301c23adc03284e1008646c2070cc4d184603845cc4065814e038c02d804d001e02d475b84e1008624f403240e3989e30945cd80e18d4a384a02bc07f16b20026070807f01ee014405480a720760e340a980091dde015c62d40e180fe014400ece5f242e02cc4328729261200741b4801280a301fc02880a5875e11646cb89230b323a0473b84b7204205240dc80c1071249dc2428a491016158c6c84075875e365c98c82510285014603f80f70002014462d8beb06220054006805798c61c5403f80b3122602d481d838d0e0200140a988df180245145464051a0760054004c93d000201fc07b80b31842313c2dc80a50011005603f8e5f2632485c43280570e52054c98487d10026165400a8b74801300146268be515c630848df8c310f560022025c3a70642012c02840558806364419f84d102c5012e025847908e101461d38321009611e408e94152639012e3948cdb199e012c1a8402d805a107402892c100aa0382016c41d01da039c6508075053e0c14169802c80a3107448792c100a2038c07287fb065e01a43a34017877a04a2004c8df1516266c2158a8d1a5e02bc0318ca3147e0a5452c8311016a290c4a78717002e082440a833f0686234c3a284050bc60b3c07589a3143e1b84004410d8b723e4a03dcd2f00f643b423b410b902612ec71a806281df11048a28bf481d734bc8768d2f0b72179425991b308ee01ea02ccc8f00b103a609687ea80f716e46978a3f0bce01ec8c940c9a5be04ac08340b99056241c1ea819d0e46201c40282c319ea01d2058c8df216e2a34351829522fe2442057c5b90d5e511a035c80f1bf21cfc39e817d00d502767098ba280e700941a140638b7212ec8b3405581d2163200acb4910ca092c00a87888097393427440498dae1b6461e4037982230cc9588c588003000400381170002026c04240018016000408b807f1b22009a016c02d199e0152016c8b70e5e03bc1ff4001822e0004085804900960e4481086a30d8e15a42b680b1005a1f4401b93bd0a6211b401d807d014600e42708013136607540648f6f0292397c03f402da0421b1c05880e70b72045c024806d009e043401983110036018c0b888f900fe056c05280b90076028c01c85bb09de00b2031c0631ee5012608b806d009202bc08b8935009d015614f868d00d203ac34340498092045c031807300363dcc02a4073822e027202ac0b3022e05c447c804900c60b14058806d0d4a011432585b9021a00cc18880550032428c0b080268093045c0398048812f025c04f4117821a0e5c07b811597b2044e4998bcc80c7018c00380010216018c04280b7861602da085c10d1ffa042c019406380fe002c0898063004d044e0868397268203dc4988bd882231edc2188026821b014c0868111000e2fc2088c053021f24cc5f24097850e1f8c18582f7060e217404b410d821a2f9205bc83b1bf2364405b405181d20142086c07f01ee24f4a3040a9866a0e84054410b872a00c2083c0ed01ce01d2080c909120e039c6c840f189da12cc5b0401d8296096c403880d003a20c42c880f081fb04249d386f481ef03dc0038bd281f73a040a9815a81f30c3c777841d04d903de5e6893d0065005e456801681bb0c4406e40f38cfa1b32078c67d0a9d014634f805081df05cc02840ed8d8a0142075c68f00a103a60b6805081cf1b0c02840e58a960142071c54d00a103860768050802f22bc00b40dd816a0d9a06dc3711ae9011e1cd804681b34c2c42740d388b20362068c8a31185032e1d88110804b009407540978fa2025a014c0290739031e22a8dee818b10b419340c1a46e0dfa05fc6a51cb902f656b81648127001c04940bb9d6a01b205cd3c9003102c65148034815f4e8c0b240ad9fee0592054c8bf00e1000e45380028003000425f40a78002462a051c0010995009e00080268143000426a409d80020d7204ac0010409024e0008a0081230004247408d80023f5a045c00122790226000937c810f00049c1408580020df203fc001049d01f6000928680f300049af407780023df2039c00124c901c60008bba80db0004629406780022bca02dc0010ced014e0008bec809f00046354049800231c2022c001182d00ee0008c388073000463c4035800230a2019c00117a900c60008b9e805f00043f6401b8002319200cc00118b9005600087ee801f00043f3400d800231f2003c001000e00540018855017a01440068c7118ba45f40158019187231942df8715001e203c5a8800118ca2fb49439007040a300c26a8a9b1206))) (q (q (ReplayFast.packedGroup 6 0x1fa001c0011d0a000a000d03b0002004c0068009000a005c04d801d0666056c0174017883a03340134009800200d4019806d001a01c4009805300ce006400280b30d4a16e400e838d02a6006c01d80a302e223e401040058002026c03f40018012008c00489490012005c00480070052009408680050012004c000800d11f601240158c61187a2bec5f88bd9177e02b461681c10622081c3528825151a2a2c85b80db15b600dc52c8d2f052a266c25d90df0972061c05583cf00be42ac135402b926600a601280050012004c000800d189a2b8c5d98c3117ca46fc5e68c210f6607041038311151a2a2c2ef8295129e266c38b91c3000e2094215840318ae00dc48886e3079e1a8c03d4025801200b4074802d004a00240158013000200340148c61177e30b40e086a50b7204b454686f1193500b60128009005600b44998060805b004c00080090056003495e887511f6237c5468a591a5e0a541ed802918c22fc45ec8bbf185a31a418880af00c63a8495c834a805324cc012c009005600345e688251ee60092009c0131d0a004c0148023801a0f54011833c8053004c7f78013129200f407e802d001a00e408a8025815200946308c57177e02b46038ee5185a018447c86a50b7207045468d2f052a46cc914827d015e43b48408028804b02a447a8933189a2ecc5fd94431842081c2dc80250fd604b4627871512fa295c4eb8ee32211009618980a9126623dc6268bb318421ecc10381c1151a2964697829501a246cc52183432102425c469871700520abc012403d805a004c4a48007104a00e47f78037821a0014006803718c230f457d8c5717b2130c6168bbf015a301c77286d7040e1a940e080b111f22b6c5468a8b0972035c0678a3f0bbe48a44cd83a5092900de4998bfb006e2f3201cc017002500de189800d0152001449988f7189a2ecc618898d18421ecc10381c101622a3424984bb052a46cc8408072805b026c009c013002201fa009c0130006003403f90a3004e008e16c8d90802b428c00180271b2215b46cb845912461664006805502921c8479680828027000c0068071003201fc0088033040e003e6cb845912461664059891300da00340388e77207639c41c680cb0e0200d40a980310d4a05c41cf83131aed0036009800d00fa021c03a8078801b003401b800f001a004c00a800718790056006800f002a008c00989491d0a001c0498825185a2f646308c5718d21a9402480d9154e025c60d4023802a003c00680b3019203d45f88001016600344a48c2d01922f6462b8afb002601dc0b28093005a02f407f8c0711be0374545823d087605e200ac00f001a0c2c00983af004630f4007800d007216fc00a4023821211647bf80d2802b0c2c04d89491d0a001c01f8c2d17b2318462b8d210d4a02f422b86f30139003e00a800f001a27244998c4e801f00344a489c9104a3a1401180150616004c0028039021a00f47a98a07008e1f8c02e8fa501e6065c007403d91ea0004777803d008500e600b800c8047003401c88250046040201fc82500720c2c44c809f1fd647b495a88b70e623a0c063842f055100e61d7841d089a358a011c8f5002a004c006800513423a1401c803f0a2624cc0118c20807f23d400a8013001a001441289a11d0a00e41d7830b007e3e949008479090636442d78023181100fe3f18933181d00e64a4800c802b026c006c003001a01340b290a30222009c6c8841d0ac6057a006c003001a013405281648023000c2168026801b000c0298019002a006c38a800d002600ec033804f008a01340b280b32076054c2df806d014600e401a8171012a042c35288f9259603c400880a11486037c277803f14ae28ac5328105020600cc37280af03450136489807e808b000c00d803b009e011481d803500da028c731401380260144026808880a3004c05293190119013608c808a8027015c0ab8013006f1f5c1994013a076004a011d2090099004e011801300ae00ac04d80370fd6482402d805118ae2f646308c1b185a31a435280bf0b721c546e68d2f151a237c00083371f964fe447c8c0680a3015c009802300b600dc04d80511091016e05b810080a348243f588f5008e3f2c026c933189a16e45e68c4f181e510c5fd871514a648ec4b9833b1ee1011e47a8933189a2f346278c0f17ca1c540d5402380ae008c01bc30b0fc6017406140238026015c015802302ca2f646308c1b185a1bc45d18c6924121c2432a8a250746035438a8a8d0b7a1a8c023402380ae2094080801300ae026c412830b006e0ebc011841d1092044c2dc88f52412024407180e112662fec6078ceb14a500de42492090122000446f8a8d1a5e23d42dc804d14863fb401b8bcd017e2f12026d49d01c61c54070404794b20a54035946f1221010e4998c4c806f23d4000810f0b720c440d5808f0e71005e080883d1bf2041c6e140139392015a007c41d00d2121a001c009002601fc4a280c5016640ec0798197002e015c02d89130e020244026842d00de38841c881911a96066c9ba8d1f101e1a8c05a882b003a000c0538229001e2a345458a591336010c18788af26da07ec105913f0e7e00dc62640439a5e016c04880ef148617940ca84ad227e188c36b8c96802701fc00480c5128a02cc1dd804301e601fc00489451a3e0eec060845b08ba) (ReplayFast.packedGroup 2 0x1c400c8207000a000405a8089001e0232002c001016a00140188003001a002498c921700fa0ec422c80d303aa0102004c00300fd001600080b5000a40ec01a4005800202d4019800d00e200641038001016a00cc0068071073e000c452806d003e02cc03f4003800202d404d400180060004216809b004e)) (q (ReplayFast.packedGroup 1 0x85c02c40098002000c0028011011600340408089085a012a002c001000a02241c68078800b0024002800300024c6400a807c800b000405a8033001a) (ReplayFast.packedGroup 0 0xc00380010015000e04280018002000c00280110116021c19080810012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2228221 : (runProg 6 (evenMask 217) (s2228221,get4 s2228221 0) p2228221).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1332 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1342 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1448 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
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
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h64 h96 h112 h117 h122 h123 h125
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2228221 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u117 Z2742 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z854,Z3613,Z854,Z854⟩,⟨(R Z1480 u125 125),Z4086,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R Z2167 u122 122)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u64 Z2873 64),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z989,Z3837,Z989,Z989⟩,(R u96 Z1634 96),Z2299⟩,⟨⟨Z484,Z3178,Z484,Z484⟩,⟨Z1196,Z3940,Z1196,Z1196⟩,Z1780,(R Z2433 u112 112)⟩,⟨⟨(R u6 Z638 6),Z3401,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1356,Z4012,Z1356,Z1356⟩,(R u7 Z1976 7),Z2630⟩⟩,⟨⟨⟨Z35,(R Z2777 u53 53),Z35,Z35⟩,⟨Z892,Z3666,Z892,Z892⟩,⟨Z1513,(R Z4115 u112 112),Z1513,Z1513⟩,Z2203⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u57 Z2920 57),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1041,Z3876,Z1041,Z1041⟩,(R u65 Z1679 65),(R Z2328 u125 125)⟩,⟨⟨Z525,(R (R (R Z3258 u123 123) u125 125) u128 128),Z525,Z525⟩,⟨(R u121 Z1246 121),Z3958,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1830,(R u121 Z2516 121)⟩,⟨⟨Z686,Z3443,Z686,Z686⟩,⟨Z1390,Z4030,Z1390,Z1390⟩,Z2019,Z2653⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2797,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z921,Z3724,Z921,Z921⟩,⟨Z1549,Z4133,Z1549,Z1549⟩,Z2229⟩,⟨⟨(R u65 Z408 65),(R u57 Z3002 57),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1089 70),Z3904,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1718,Z2362⟩,⟨⟨Z560,Z3318,Z560,Z560⟩,⟨(R Z1292 u58 58),Z3976,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u117 Z1881 117),(R Z2565 u58 58)⟩,⟨⟨(R u71 Z729 71),Z3512,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1415,Z4048,Z1415,Z1415⟩,(R u57 Z2078 57),Z2675⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2840,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z950,Z3783,Z950,Z950⟩,⟨Z1572,Z4152,Z1572,Z1572⟩,Z2252⟩,⟨⟨Z453,Z3098,Z453,Z453⟩,⟨(R u7 Z1127 7),Z3922,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1746,Z2393⟩,⟨⟨(R Z601 u5 5),Z3351,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1322,Z3994,Z1322,Z1322⟩,(R u70 Z1938 70),Z2594⟩,⟨⟨(R u1 Z802 1),Z3570,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1453,Z4067,Z1453,Z1453⟩,Z2132,Z2691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R u117 Z2750 117) u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z863,Z3642,Z863,Z863⟩,⟨Z1488,Z4102,Z1488,Z1488⟩,Z2179⟩,⟨⟨(R u71 Z308 71),Z2889,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z999,Z3854,Z999,Z999⟩,(R (R u96 Z1638 96) u128 128),Z2304⟩,⟨⟨Z500,(R (R (R Z3206 u122 122) u125 125) u128 128),Z500,Z500⟩,⟨(R u96 Z1204 96),Z3944,(R u96 Z1204 96),(R u96 Z1204 96)⟩,Z1794,(R u64 Z2449 64)⟩,⟨⟨Z656,Z3417,Z656,Z656⟩,⟨(R Z1371 u123 123),Z4016,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u71 Z1991 71),(R Z2641 u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u117 Z2783 117),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z897,Z3696,Z897,Z897⟩,⟨(R u96 Z1518 96),Z4120,(R u96 Z1518 96),(R u96 Z1518 96)⟩,Z2214⟩,⟨⟨Z368,(R u57 Z2924 57),Z368,Z368⟩,⟨(R Z1051 u69 69),Z3882,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1685 65),Z2333⟩,⟨⟨Z533,(R (R Z3263 u123 123) u125 125),Z533,Z533⟩,⟨(R u121 Z1255 121),Z3962,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1837,(R u121 (R u117 Z2525 117) 121)⟩,⟨⟨(R u7 Z695 7),Z3463,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1403,Z4034,Z1403,Z1403⟩,Z2038,Z2657⟩⟩,⟨⟨⟨Z164,Z2812,Z164,Z164⟩,⟨Z926,Z3739,Z926,Z926⟩,⟨(R Z1558 u32 32),Z4138,(R Z1558 u32 32),(R Z1558 u32 32)⟩,Z2233⟩,⟨⟨Z421,(R u57 Z3012 57),Z421,Z421⟩,⟨(R u70 Z1097 70),Z3908,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1724,Z2374⟩,⟨⟨Z569,Z3322,Z569,Z569⟩,⟨Z1297,Z3980,Z1297,Z1297⟩,(R u117 Z1890 117),Z2570⟩,⟨⟨Z739,Z3519,Z739,Z739⟩,⟨(R u96 Z1419 96),Z4053,(R u96 Z1419 96),(R u96 Z1419 96)⟩,(R u121 Z2093 121),Z2679⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u117 Z2845 117),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z972,Z3789,Z972,Z972⟩,⟨Z1578,Z4157,Z1578,Z1578⟩,Z2259⟩,⟨⟨Z460,(R (R Z3102 u122 122) u123 123),Z460,Z460⟩,⟨(R u71 Z1142 71),Z3926,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1752,Z2401⟩,⟨⟨Z610,Z3372,Z610,Z610⟩,⟨Z1334,Z3998,Z1334,Z1334⟩,(R u70 Z1946 70),Z2604⟩,⟨⟨(R u65 Z824 65),Z3577,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1457,Z4071,Z1457,Z1457⟩,(R Z2141 u58 58),Z2696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2764,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z875,Z3652,Z875,Z875⟩,⟨Z1500,Z4106,Z1500,Z1500⟩,Z2192⟩,⟨⟨(R u71 Z312 71),Z2901,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1003,Z3862,Z1003,Z1003⟩,(R u1 Z1647 1),Z2313⟩,⟨⟨Z506,(R (R Z3210 u122 122) u128 128),Z506,Z506⟩,⟨(R u57 Z1220 57),Z3948,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1798,Z2457⟩,⟨⟨(R u70 Z668 70),Z3427,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1375,Z4021,Z1375,Z1375⟩,(R u71 Z1999 71),(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u117 Z2787 117),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z902,Z3712,Z902,Z902⟩,⟨(R u96 Z1523 96),(R Z4124 u112 112),(R u96 Z1523 96),(R u96 Z1523 96)⟩,(R Z2221 u123 123)⟩,⟨⟨(R u1 Z379 1),(R u57 Z2928 57),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1067 6),Z3896,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1696,Z2337⟩,⟨⟨Z544,(R u64 Z3269 64),Z544,Z544⟩,⟨(R u121 Z1261 121),Z3966,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1848,(R u121 (R u117 Z2532 117) 121)⟩,⟨⟨Z709,Z3488,Z709,Z709⟩,⟨(R u96 Z1407 96),Z4039,(R u96 Z1407 96),(R u96 Z1407 96)⟩,(R Z2059 u112 112),Z2661⟩⟩,⟨⟨⟨Z190,(R Z2830 u53 53),Z190,Z190⟩,⟨Z933,Z3762,Z933,Z933⟩,⟨(R u96 Z1563 96),(R Z4143 u112 112),(R u96 Z1563 96),(R u96 Z1563 96)⟩,Z2237⟩,⟨⟨Z433,Z3052,Z433,Z433⟩,⟨(R u70 Z1103 70),Z3912,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1731,(R Z2379 u112 112)⟩,⟨⟨Z576,Z3327,Z576,Z576⟩,⟨Z1303,Z3984,Z1303,Z1303⟩,Z1905,Z2580⟩,⟨⟨(R Z763 u32 32),Z3546,(R Z763 u32 32),(R Z763 u32 32)⟩,⟨Z1434,Z4057,Z1434,Z1434⟩,(R u121 Z2102 121),Z2683⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2850,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z976,Z3817,Z976,Z976⟩,⟨(R u96 Z1615 96),Z4165,(R u96 Z1615 96),(R u96 Z1615 96)⟩,Z2269⟩,⟨⟨Z469,(R u57 Z3111 57),Z469,Z469⟩,⟨(R u71 Z1150 71),Z3932,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1768,Z2422⟩,⟨⟨Z622,Z3378,Z622,Z622⟩,⟨Z1344,Z4002,Z1344,Z1344⟩,(R u70 Z1951 70),Z2618⟩,⟨⟨(R u65 Z832 65),Z3591,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1465,Z4076,Z1465,Z1465⟩,Z2145,(R u117 Z2727 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2768,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,Z3660,Z882,Z882⟩,⟨(R u96 Z1509 96),Z4111,(R u96 Z1509 96),(R u96 Z1509 96)⟩,Z2196⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z2909 u128 128),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u117 Z1034 117),Z3868,(R u117 Z1034 117),(R u117 Z1034 117)⟩,(R u65 Z1670 65),Z2324⟩,⟨⟨Z519,(R u64 Z3220 64),Z519,Z519⟩,⟨(R u57 Z1229 57),Z3952,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1823,(R u57 Z2497 57)⟩,⟨⟨(R u70 Z676 70),Z3436,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1383,Z4025,Z1383,Z1383⟩,(R u71 Z2004 71),Z2649⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2792,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z911,Z3718,Z911,Z911⟩,⟨Z1534,Z4129,Z1534,Z1534⟩,Z2225⟩,⟨⟨(R u65 Z399 65),(R u121 Z2944 121),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1074 6),Z3900,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1707,Z2342⟩,⟨⟨Z553,(R u64 Z3276 64),Z553,Z553⟩,⟨Z1274,Z3972,Z1274,Z1274⟩,Z1852,Z2557⟩,⟨⟨(R u71 Z721 71),Z3503,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1411,Z4044,Z1411,Z1411⟩,(R u57 Z2070 57),Z2665⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u117 Z2836 117),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z942,Z3776,Z942,Z942⟩,⟨(R u96 Z1567 96),Z4147,(R u96 Z1567 96),(R u96 Z1567 96)⟩,Z2241⟩,⟨⟨Z442,(R u64 Z3069 64),Z442,Z442⟩,⟨(R u7 Z1118 7),Z3918,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1742,Z2385⟩,⟨⟨Z580,Z3335,Z580,Z580⟩,⟨(R Z1318 u122 122),Z3988,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u6 Z1921 6),(R Z2589 u122 122)⟩,⟨⟨(R Z787 u112 112),Z3564,(R Z787 u112 112),(R Z787 u112 112)⟩,⟨Z1445,Z4062,Z1445,Z1445⟩,(R u121 Z2109 121),Z2687⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2863,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z981,Z3828,Z981,Z981⟩,(R u96 Z1621 96),(R Z2274 u112 112)⟩,⟨⟨Z477,(R u57 Z3124 57),Z477,Z477⟩,⟨(R u71 Z1156 71),Z3936,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1774,(R Z2429 u112 112)⟩,⟨⟨(R Z630 u69 69),Z3385,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1350,Z4008,Z1350,Z1350⟩,(R u7 Z1965 7),Z2623⟩,⟨⟨Z840,Z3602,Z840,Z840⟩,⟨(R Z1476 u125 125),Z4081,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2158,(R u117 Z2733 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u117 Z2745 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z856,Z3620,Z856,Z856⟩,⟨Z1481,Z4087,Z1481,Z1481⟩,(R Z2168 u122 122)⟩,⟨⟨(R u71 Z301 71),Z2875,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z990,Z3839,Z990,Z990⟩,(R (R u96 Z1635 96) u128 128),Z2301⟩,⟨⟨Z490,(R Z3183 u58 58),Z490,Z490⟩,⟨(R u96 Z1198 96),Z3941,(R u96 Z1198 96),(R u96 Z1198 96)⟩,Z1784,(R u64 Z2438 64)⟩,⟨⟨(R u6 Z650 6),Z3403,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1359,Z4013,Z1359,Z1359⟩,(R u7 Z1977 7),Z2632⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u117 Z2780 117),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z894,Z3670,Z894,Z894⟩,⟨Z1514,Z4116,Z1514,Z1514⟩,Z2205⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u57 Z2921 57),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u117 Z1043 117),Z3879,(R u117 Z1043 117),(R u117 Z1043 117)⟩,(R u65 Z1681 65),Z2329⟩,⟨⟨Z526,(R (R (R Z3259 u123 123) u125 125) u128 128),Z526,Z526⟩,⟨(R u121 Z1249 121),Z3959,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1831,(R u121 (R u117 Z2519 117) 121)⟩,⟨⟨(R u7 Z688 7),Z3445,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1391,Z4031,Z1391,Z1391⟩,Z2022,Z2654⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2805,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z922,Z3733,Z922,Z922⟩,⟨Z1550,Z4134,Z1550,Z1550⟩,Z2230⟩,⟨⟨(R u65 Z409 65),(R u57 Z3003 57),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1091 70),Z3905,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1720,Z2363⟩,⟨⟨Z561,Z3319,Z561,Z561⟩,⟨(R Z1293 u58 58),Z3977,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u117 Z1884 117),(R Z2566 u58 58)⟩,⟨⟨(R u71 Z730 71),Z3514,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1416,Z4049,Z1416,Z1416⟩,(R u57 Z2080 57),Z2676⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2841,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z951,Z3784,Z951,Z951⟩,⟨Z1573,Z4154,Z1573,Z1573⟩,Z2253⟩,⟨⟨Z454,(R (R (R Z3099 u122 122) u123 123) u128 128),Z454,Z454⟩,⟨(R u7 Z1129 7),(R Z3923 u112 112),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1748,Z2394⟩,⟨⟨(R Z602 u5 5),Z3352,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1328,Z3995,Z1328,Z1328⟩,(R u70 Z1940 70),Z2598⟩,⟨⟨(R u1 Z804 1),Z3572,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1454,Z4068,Z1454,Z1454⟩,Z2135,Z2692⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R u117 Z2751 117) u125 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z868,Z3645,Z868,Z868⟩,⟨Z1490,Z4103,Z1490,Z1490⟩,Z2183⟩,⟨⟨(R u71 Z309 71),Z2892,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1000,Z3858,Z1000,Z1000⟩,(R (R u96 Z1639 96) u128 128),Z2306⟩,⟨⟨Z501,(R (R (R Z3207 u122 122) u125 125) u128 128),Z501,Z501⟩,⟨(R u96 Z1207 96),Z3945,(R u96 Z1207 96),(R u96 Z1207 96)⟩,Z1795,Z2450⟩,⟨⟨(R u70 Z661 70),Z3422,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1372 u123 123),Z4017,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u71 Z1993 71),(R Z2642 u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u117 Z2784 117),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z898,Z3707,Z898,Z898⟩,⟨(R u96 Z1519 96),Z4121,(R u96 Z1519 96),(R u96 Z1519 96)⟩,(R Z2217 u123 123)⟩,⟨⟨(R u1 Z370 1),(R u57 Z2925 57),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1057,Z3883,Z1057,Z1057⟩,Z1687,Z2334⟩,⟨⟨Z534,(R u64 Z3265 64),Z534,Z534⟩,⟨(R u121 Z1257 121),(R Z3963 u112 112),(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1839,(R u121 Z2528 121)⟩,⟨⟨(R u7 Z697 7),Z3469,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1404,Z4036,Z1404,Z1404⟩,Z2040,Z2658⟩⟩,⟨⟨⟨Z187,Z2813,Z187,Z187⟩,⟨Z928,Z3756,Z928,Z928⟩,⟨(R Z1559 u32 32),Z4139,(R Z1559 u32 32),(R Z1559 u32 32)⟩,Z2234⟩,⟨⟨Z424,(R u57 Z3013 57),Z424,Z424⟩,⟨(R u70 Z1099 70),Z3909,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1725,(R Z2376 u112 112)⟩,⟨⟨Z571,Z3323,Z571,Z571⟩,⟨Z1298,Z3981,Z1298,Z1298⟩,(R u117 Z1892 117),Z2571⟩,⟨⟨Z746,Z3522,Z746,Z746⟩,⟨(R u96 Z1420 96),Z4054,(R u96 Z1420 96),(R u96 Z1420 96)⟩,(R u121 Z2096 121),Z2680⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u117 Z2846 117),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z973,Z3791,Z973,Z973⟩,⟨Z1579,Z4162,Z1579,Z1579⟩,Z2263⟩,⟨⟨Z463,(R (R Z3103 u123 123) u128 128),Z463,Z463⟩,⟨(R u71 Z1144 71),Z3927,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1754,Z2419⟩,⟨⟨Z612,Z3373,Z612,Z612⟩,⟨Z1336,(R Z3999 u112 112),Z1336,Z1336⟩,(R u70 Z1947 70),Z2615⟩,⟨⟨(R u65 Z826 65),Z3578,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1459,Z4073,Z1459,Z1459⟩,(R Z2142 u58 58),Z2697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2765,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z876,Z3653,Z876,Z876⟩,⟨(R Z1505 u32 32),Z4107,(R Z1505 u32 32),(R Z1505 u32 32)⟩,Z2193⟩,⟨⟨(R u71 Z313 71),(R Z2906 u128 128),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1004,Z3863,Z1004,Z1004⟩,(R u1 Z1649 1),Z2317⟩,⟨⟨Z507,Z3211,Z507,Z507⟩,⟨(R u57 Z1223 57),Z3949,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1799,Z2488⟩,⟨⟨(R u70 Z670 70),Z3432,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1377,Z4022,Z1377,Z1377⟩,(R u71 Z2000 71),(R Z2646 u123 123)⟩⟩,⟨⟨⟨Z88,(R u117 Z2788 117),Z88,Z88⟩,⟨Z903,Z3713,Z903,Z903⟩,⟨Z1525,Z4125,Z1525,Z1525⟩,(R Z2222 u123 123)⟩,⟨⟨(R u1 Z385 1),(R (R u57 Z2929 57) u58 58),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1069 6),Z3897,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1701,Z2339⟩,⟨⟨Z550,(R u64 Z3270 64),Z550,Z550⟩,⟨Z1263,Z3967,Z1263,Z1263⟩,Z1849,Z2541⟩,⟨⟨(R u71 Z714 71),Z3498,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u96 Z1408 96),(R Z4040 u112 112),(R u96 Z1408 96),(R u96 Z1408 96)⟩,(R Z2061 u112 112),Z2662⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u117 Z2833 117),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z935,Z3763,Z935,Z935⟩,⟨(R u96 Z1564 96),(R Z4144 u112 112),(R u96 Z1564 96),(R u96 Z1564 96)⟩,Z2238⟩,⟨⟨Z434,(R u64 Z3057 64),Z434,Z434⟩,⟨Z1105,Z3915,Z1105,Z1105⟩,Z1733,(R Z2381 u112 112)⟩,⟨⟨Z577,Z3328,Z577,Z577⟩,⟨Z1309,Z3985,Z1309,Z1309⟩,(R u6 Z1912 6),Z2583⟩,⟨⟨(R u96 Z768 96),Z3548,(R u96 Z768 96),(R u96 Z768 96)⟩,⟨Z1436,Z4059,Z1436,Z1436⟩,(R u121 Z2104 121),Z2684⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2857,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z977,Z3821,Z977,Z977⟩,⟨(R u96 Z1616 96),Z4166,(R u96 Z1616 96),(R u96 Z1616 96)⟩,(R Z2270 u112 112)⟩,⟨⟨Z472,(R u57 Z3112 57),Z472,Z472⟩,⟨(R u71 Z1152 71),Z3933,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1769,Z2424⟩,⟨⟨Z625,Z3380,Z625,Z625⟩,⟨Z1345,Z4003,Z1345,Z1345⟩,Z1952,Z2619⟩,⟨⟨(R u65 Z834 65),Z3593,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1466,Z4078,Z1466,Z1466⟩,Z2150,(R u117 Z2729 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2770,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z884,Z3661,Z884,Z884⟩,⟨(R u96 Z1510 96),Z4112,(R u96 Z1510 96),(R u96 Z1510 96)⟩,Z2198⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z2910 u128 128),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1035,Z3873,Z1035,Z1035⟩,(R u65 Z1673 65),(R Z2325 u125 125)⟩,⟨⟨Z521,(R u64 Z3221 64),Z521,Z521⟩,⟨(R u57 Z1231 57),Z3955,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1824,(R u57 Z2502 57)⟩,⟨⟨(R u70 Z677 70),Z3437,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1384,Z4026,Z1384,Z1384⟩,Z2005,Z2650⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2793,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z913,Z3719,Z913,Z913⟩,⟨Z1545,Z4130,Z1545,Z1545⟩,Z2226⟩,⟨⟨(R u65 Z402 65),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1076 6),Z3901,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1710,Z2348⟩,⟨⟨Z554,(R u64 Z3278 64),Z554,Z554⟩,⟨Z1283,Z3973,Z1283,Z1283⟩,(R (R Z1875 u5 5) u53 53),Z2560⟩,⟨⟨(R u71 Z723 71),Z3508,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u96 Z1412 96),Z4045,(R u96 Z1412 96),(R u96 Z1412 96)⟩,(R u57 Z2072 57),Z2666⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2837,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z945,Z3778,Z945,Z945⟩,⟨(R u96 Z1569 96),Z4149,(R u96 Z1569 96),(R u96 Z1569 96)⟩,Z2242⟩,⟨⟨Z443,(R u64 Z3070 64),Z443,Z443⟩,⟨(R u7 Z1120 7),Z3919,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1743,Z2387⟩,⟨⟨Z590,Z3337,Z590,Z590⟩,⟨(R Z1319 u122 122),Z3991,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u6 Z1924 6),(R Z2591 u122 122)⟩,⟨⟨Z792,Z3566,Z792,Z792⟩,⟨Z1448,Z4063,Z1448,Z1448⟩,Z2112,Z2688⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2866,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z984,Z3830,Z984,Z984⟩,(R u96 Z1624 96),(R Z2275 u112 112)⟩,⟨⟨Z478,Z3158,Z478,Z478⟩,⟨Z1163,Z3937,Z1163,Z1163⟩,Z1775,(R Z2430 u112 112)⟩,⟨⟨(R Z632 u69 69),Z3386,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1351,Z4009,Z1351,Z1351⟩,(R u7 Z1971 7),Z2624⟩,⟨⟨Z845,Z3609,Z845,Z845⟩,⟨(R Z1477 u125 125),(R Z4082 u112 112),(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2161,(R u117 Z2736 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R u117 Z2747 117) u125 125),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z858,Z3632,Z858,Z858⟩,⟨Z1486,Z4088,Z1486,Z1486⟩,(R Z2169 u122 122)⟩,⟨⟨(R u71 Z302 71),Z2882,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z996,Z3840,Z996,Z996⟩,(R (R u96 Z1636 96) u128 128),Z2302⟩,⟨⟨Z493,Z3204,Z493,Z493⟩,⟨(R u96 Z1200 96),Z3942,(R u96 Z1200 96),(R u96 Z1200 96)⟩,Z1786,(R u64 Z2443 64)⟩,⟨⟨(R u6 Z651 6),Z3412,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1365,Z4014,Z1365,Z1365⟩,Z1979,Z2636⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u117 Z2781 117),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z895,Z3680,Z895,Z895⟩,⟨Z1516,Z4117,Z1516,Z1516⟩,Z2207⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u57 Z2922 57),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u117 Z1045 117),Z3880,(R u117 Z1045 117),(R u117 Z1045 117)⟩,(R u65 Z1682 65),Z2330⟩,⟨⟨Z527,(R (R (R Z3260 u123 123) u125 125) u128 128),Z527,Z527⟩,⟨(R u121 Z1251 121),Z3960,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1833,(R u121 Z2522 121)⟩,⟨⟨(R u7 Z691 7),Z3446,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1395,Z4032,Z1395,Z1395⟩,Z2028,Z2655⟩⟩,⟨⟨⟨Z161,Z2806,Z161,Z161⟩,⟨Z924,Z3735,Z924,Z924⟩,⟨Z1552,Z4136,Z1552,Z1552⟩,Z2231⟩,⟨⟨(R u65 Z411 65),(R u57 Z3010 57),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1093 70),Z3906,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1721,Z2365⟩,⟨⟨Z566,Z3320,Z566,Z566⟩,⟨(R Z1294 u58 58),Z3978,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u117 Z1886 117),(R Z2567 u58 58)⟩,⟨⟨(R u71 Z732 71),Z3515,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1417,Z4051,Z1417,Z1417⟩,(R u57 Z2081 57),Z2677⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u117 Z2843 117),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z954,Z3786,Z954,Z954⟩,⟨Z1575,Z4155,Z1575,Z1575⟩,Z2257⟩,⟨⟨Z457,(R (R (R Z3100 u122 122) u123 123) u128 128),Z457,Z457⟩,⟨(R u7 Z1130 7),(R Z3924 u112 112),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1749,Z2395⟩,⟨⟨Z607,Z3353,Z607,Z607⟩,⟨Z1330,Z3996,Z1330,Z1330⟩,(R u70 Z1941 70),Z2601⟩,⟨⟨(R u1 Z806 1),Z3574,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1455,(R Z4069 u112 112),Z1455,Z1455⟩,(R Z2138 u58 58),Z2693⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u117 Z2752 117) u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z872,Z3647,Z872,Z872⟩,⟨Z1491,Z4104,Z1491,Z1491⟩,Z2185⟩,⟨⟨(R u71 Z310 71),Z2897,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1001,Z3859,Z1001,Z1001⟩,Z1640,Z2307⟩,⟨⟨Z503,(R (R Z3208 u125 125) u128 128),Z503,Z503⟩,⟨Z1212,Z3946,Z1212,Z1212⟩,Z1796,(R u64 Z2451 64)⟩,⟨⟨(R u70 Z664 70),Z3424,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1373 u123 123),Z4018,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z1994 71),Z2643⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u117 Z2785 117),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z899,Z3708,Z899,Z899⟩,⟨(R u96 Z1520 96),Z4122,(R u96 Z1520 96),(R u96 Z1520 96)⟩,(R Z2219 u123 123)⟩,⟨⟨(R u1 Z373 1),(R u57 Z2926 57),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1060 6),Z3885,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1693,Z2335⟩,⟨⟨Z535,(R u64 Z3266 64),Z535,Z535⟩,⟨(R u121 Z1258 121),(R Z3964 u112 112),(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1841,(R u121 Z2529 121)⟩,⟨⟨(R u7 Z701 7),Z3470,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1405,Z4037,Z1405,Z1405⟩,Z2043,Z2659⟩⟩,⟨⟨⟨Z188,Z2823,Z188,Z188⟩,⟨Z929,Z3759,Z929,Z929⟩,⟨(R u96 Z1561 96),(R Z4140 u112 112),(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2235⟩,⟨⟨Z425,(R u57 Z3014 57),Z425,Z425⟩,⟨(R u70 Z1100 70),Z3910,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1727,(R Z2377 u112 112)⟩,⟨⟨Z574,Z3324,Z574,Z574⟩,⟨Z1300,Z3982,Z1300,Z1300⟩,(R u117 Z1895 117),Z2573⟩,⟨⟨Z752,Z3524,Z752,Z752⟩,⟨Z1421,(R Z4055 u112 112),Z1421,Z1421⟩,(R u121 Z2098 121),Z2681⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u117 Z2847 117),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z974,Z3792,Z974,Z974⟩,⟨Z1586,Z4163,Z1586,Z1586⟩,Z2264⟩,⟨⟨Z466,(R (R Z3104 u122 122) u128 128),Z466,Z466⟩,⟨(R u71 Z1146 71),Z3928,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1760,Z2420⟩,⟨⟨Z616,Z3375,Z616,Z616⟩,⟨Z1339,(R Z4000 u112 112),Z1339,Z1339⟩,(R u70 Z1949 70),Z2616⟩,⟨⟨(R u65 Z828 65),Z3579,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1460,Z4074,Z1460,Z1460⟩,(R Z2143 u58 58),Z2698⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2766,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z878,Z3656,Z878,Z878⟩,⟨(R Z1507 u32 32),Z4109,(R Z1507 u32 32),(R Z1507 u32 32)⟩,Z2194⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z2907 u128 128),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1025 u5 5),Z3864,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1650 1),Z2320⟩,⟨⟨Z510,(R u64 Z3217 64),Z510,Z510⟩,⟨(R u57 Z1225 57),Z3950,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1820,(R u57 Z2490 57)⟩,⟨⟨(R u70 Z673 70),Z3433,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1378,Z4023,Z1378,Z1378⟩,(R u71 Z2002 71),Z2647⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2790,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z905,Z3715,Z905,Z905⟩,⟨Z1526,Z4126,Z1526,Z1526⟩,Z2223⟩,⟨⟨Z391,(R u121 Z2942 121),Z391,Z391⟩,⟨(R u6 Z1071 6),Z3898,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1704,Z2340⟩,⟨⟨Z551,(R u64 Z3272 64),Z551,Z551⟩,⟨Z1269,Z3968,Z1269,Z1269⟩,Z1850,Z2547⟩,⟨⟨(R u71 Z717 71),Z3500,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1409,Z4041,Z1409,Z1409⟩,Z2064,Z2663⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u117 Z2834 117),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z937,Z3774,Z937,Z937⟩,⟨(R u96 Z1565 96),(R Z4145 u112 112),(R u96 Z1565 96),(R u96 Z1565 96)⟩,Z2239⟩,⟨⟨Z437,(R u64 Z3058 64),Z437,Z437⟩,⟨Z1110,Z3916,Z1110,Z1110⟩,Z1736,Z2382⟩,⟨⟨Z578,Z3331,Z578,Z578⟩,⟨Z1312,Z3986,Z1312,Z1312⟩,(R u6 Z1915 6),Z2586⟩,⟨⟨(R u96 Z771 96),Z3550,(R u96 Z771 96),(R u96 Z771 96)⟩,⟨Z1442,Z4060,Z1442,Z1442⟩,(R u121 Z2106 121),Z2685⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2859,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z978,Z3823,Z978,Z978⟩,⟨(R u96 Z1618 96),Z4167,(R u96 Z1618 96),(R u96 Z1618 96)⟩,(R Z2271 u112 112)⟩,⟨⟨Z473,(R u57 Z3117 57),Z473,Z473⟩,⟨(R u71 Z1153 71),Z3934,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1772,Z2425⟩,⟨⟨(R Z627 u69 69),Z3382,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1346,Z4004,Z1346,Z1346⟩,Z1958,Z2620⟩,⟨⟨(R u65 Z835 65),Z3596,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1468,Z4079,Z1468,Z1468⟩,Z2154,(R u117 Z2730 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2771,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z886,Z3663,Z886,Z886⟩,⟨(R u96 Z1511 96),Z4113,(R u96 Z1511 96),(R u96 Z1511 96)⟩,Z2200⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z2911 u128 128),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u117 Z1037 117),Z3874,(R u117 Z1037 117),(R u117 Z1037 117)⟩,(R u65 Z1675 65),(R Z2326 u125 125)⟩,⟨⟨Z522,Z3237,Z522,Z522⟩,⟨(R u57 Z1232 57),Z3956,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1825,(R u57 Z2503 57)⟩,⟨⟨(R u70 Z679 70),Z3439,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1385,Z4028,Z1385,Z1385⟩,Z2011,Z2651⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2794,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z916,Z3721,Z916,Z916⟩,⟨Z1546,Z4131,Z1546,Z1546⟩,Z2227⟩,⟨⟨(R u65 Z403 65),(R u57 Z3000 57),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1077 6),Z3902,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1715,Z2360⟩,⟨⟨Z556,(R u64 Z3281 64),Z556,Z556⟩,⟨Z1290,Z3974,Z1290,Z1290⟩,(R (R Z1877 u5 5) u53 53),(R Z2562 u58 58)⟩,⟨⟨(R u71 Z726 71),Z3509,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u96 Z1413 96),Z4046,(R u96 Z1413 96),(R u96 Z1413 96)⟩,(R u57 Z2074 57),Z2667⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2838,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z947,Z3780,Z947,Z947⟩,⟨(R u96 Z1570 96),Z4150,(R u96 Z1570 96),(R u96 Z1570 96)⟩,Z2243⟩,⟨⟨Z450,(R u64 Z3071 64),Z450,Z450⟩,⟨(R u7 Z1122 7),Z3920,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1744,Z2388⟩,⟨⟨Z596,Z3339,Z596,Z596⟩,⟨(R Z1320 u122 122),Z3992,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u6 Z1925 6),(R Z2592 u122 122)⟩,⟨⟨(R u1 Z795 1),Z3568,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1450,Z4065,Z1450,Z1450⟩,Z2117,Z2689⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u64 Z2867 64),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z986,Z3833,Z986,Z986⟩,(R u96 Z1625 96),Z2276⟩,⟨⟨Z480,(R u64 Z3172 64),Z480,Z480⟩,⟨(R Z1187 u32 32),Z3938,(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1777,(R Z2431 u112 112)⟩,⟨⟨Z633,Z3388,Z633,Z633⟩,⟨Z1353,Z4010,Z1353,Z1353⟩,(R u7 Z1973 7),Z2626⟩,⟨⟨Z847,Z3610,Z847,Z847⟩,⟨(R Z1478 u125 125),Z4083,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R Z2164 u122 122),(R u117 Z2738 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R u117 Z2748 117) u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z860,Z3641,Z860,Z860⟩,⟨Z1487,Z4089,Z1487,Z1487⟩,Z2170⟩,⟨⟨(R u71 Z303 71),Z2886,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z998,Z3841,Z998,Z998⟩,(R (R u96 Z1637 96) u128 128),Z2303⟩,⟨⟨Z495,(R (R (R Z3205 u122 122) u125 125) u128 128),Z495,Z495⟩,⟨Z1202,Z3943,Z1202,Z1202⟩,Z1789,(R u64 Z2445 64)⟩,⟨⟨(R u6 Z653 6),Z3415,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1370 u123 123),Z4015,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u71 Z1988 71),Z2639⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u117 Z2782 117),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z896,Z3689,Z896,Z896⟩,⟨Z1517,Z4119,Z1517,Z1517⟩,Z2211⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u57 Z2923 57),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u117 Z1048 117),Z3881,(R u117 Z1048 117),(R u117 Z1048 117)⟩,(R u65 Z1684 65),Z2332⟩,⟨⟨Z529,(R (R Z3262 u123 123) u128 128),Z529,Z529⟩,⟨(R u121 Z1252 121),Z3961,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1836,(R u121 Z2523 121)⟩,⟨⟨(R u7 Z694 7),Z3454,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u96 Z1402 96),Z4033,(R u96 Z1402 96),(R u96 Z1402 96)⟩,Z2035,Z2656⟩⟩,⟨⟨⟨Z163,Z2811,Z163,Z163⟩,⟨Z925,Z3737,Z925,Z925⟩,⟨Z1553,Z4137,Z1553,Z1553⟩,Z2232⟩,⟨⟨Z417,(R u57 Z3011 57),Z417,Z417⟩,⟨(R u70 Z1095 70),Z3907,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1722,Z2372⟩,⟨⟨Z567,Z3321,Z567,Z567⟩,⟨(R Z1295 u58 58),Z3979,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1889,Z2568⟩,⟨⟨Z735,Z3517,Z735,Z735⟩,⟨(R u96 Z1418 96),Z4052,(R u96 Z1418 96),(R u96 Z1418 96)⟩,(R u57 Z2083 57),Z2678⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u117 Z2844 117),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z958,Z3787,Z958,Z958⟩,⟨Z1576,Z4156,Z1576,Z1576⟩,Z2258⟩,⟨⟨Z459,(R (R (R Z3101 u122 122) u123 123) u128 128),Z459,Z459⟩,⟨(R u71 Z1139 71),Z3925,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1751,Z2399⟩,⟨⟨Z609,Z3355,Z609,Z609⟩,⟨Z1332,Z3997,Z1332,Z1332⟩,(R u70 Z1944 70),Z2603⟩,⟨⟨(R u65 Z821 65),Z3575,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1456,Z4070,Z1456,Z1456⟩,(R Z2140 u58 58),Z2695⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2753,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z873,Z3651,Z873,Z873⟩,⟨Z1499,(R Z4105 u112 112),Z1499,Z1499⟩,Z2191⟩,⟨⟨(R u71 Z311 71),Z2898,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1002,Z3861,Z1002,Z1002⟩,(R u1 Z1644 1),Z2311⟩,⟨⟨Z504,(R (R Z3209 u122 122) u125 125),Z504,Z504⟩,⟨Z1216,Z3947,Z1216,Z1216⟩,Z1797,(R u64 Z2455 64)⟩,⟨⟨(R u70 Z667 70),Z3425,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1374 u123 123),Z4020,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u71 Z1997 71),(R Z2644 u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u117 Z2786 117),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z900,Z3710,Z900,Z900⟩,⟨(R u96 Z1522 96),Z4123,(R u96 Z1522 96),(R u96 Z1522 96)⟩,(R Z2220 u123 123)⟩,⟨⟨(R u1 Z376 1),(R u57 Z2927 57),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1063 6),Z3895,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1695,Z2336⟩,⟨⟨Z537,(R u64 Z3267 64),Z537,Z537⟩,⟨(R u121 Z1260 121),Z3965,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1847,(R u121 (R u117 Z2531 117) 121)⟩,⟨⟨(R u7 Z703 7),Z3472,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u96 Z1406 96),Z4038,(R u96 Z1406 96),(R u96 Z1406 96)⟩,Z2049,Z2660⟩⟩,⟨⟨⟨Z189,Z2824,Z189,Z189⟩,⟨Z931,Z3760,Z931,Z931⟩,⟨(R u96 Z1562 96),(R Z4141 u112 112),(R u96 Z1562 96),(R u96 Z1562 96)⟩,Z2236⟩,⟨⟨Z431,(R u57 Z3015 57),Z431,Z431⟩,⟨(R u70 Z1102 70),Z3911,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1730,(R Z2378 u112 112)⟩,⟨⟨Z575,Z3325,Z575,Z575⟩,⟨Z1301,Z3983,Z1301,Z1301⟩,(R Z1900 u69 69),Z2579⟩,⟨⟨(R Z760 u32 32),Z3545,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨Z1428,Z4056,Z1428,Z1428⟩,(R u121 Z2100 121),Z2682⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2849,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z975,Z3813,Z975,Z975⟩,⟨(R u96 Z1614 96),Z4164,(R u96 Z1614 96),(R u96 Z1614 96)⟩,Z2265⟩,⟨⟨Z468,(R u57 Z3106 57),Z468,Z468⟩,⟨(R u71 Z1148 71),Z3931,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1763,Z2421⟩,⟨⟨Z618,Z3376,Z618,Z618⟩,⟨Z1342,Z4001,Z1342,Z1342⟩,(R u70 Z1950 70),Z2617⟩,⟨⟨(R u65 Z830 65),Z3589,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1462,Z4075,Z1462,Z1462⟩,Z2144,Z2699⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2767,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z880,Z3658,Z880,Z880⟩,⟨(R u96 Z1508 96),Z4110,(R u96 Z1508 96),(R u96 Z1508 96)⟩,Z2195⟩,⟨⟨Z315,Z2908,Z315,Z315⟩,⟨(R (R Z1027 u5 5) u53 53),Z3866,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u1 Z1659 1),(R Z2323 u125 125)⟩,⟨⟨Z516,(R u64 Z3219 64),Z516,Z516⟩,⟨(R u57 Z1226 57),Z3951,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1821,(R u57 Z2496 57)⟩,⟨⟨(R u70 Z674 70),Z3434,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1379,(R Z4024 u112 112),Z1379,Z1379⟩,(R u71 Z2003 71),Z2648⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2791,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z907,Z3716,Z907,Z907⟩,⟨Z1532,Z4128,Z1532,Z1532⟩,Z2224⟩,⟨⟨(R u65 Z396 65),(R u121 Z2943 121),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1073 6),Z3899,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1705,Z2341⟩,⟨⟨Z552,(R u64 Z3275 64),Z552,Z552⟩,⟨Z1271,Z3971,Z1271,Z1271⟩,Z1851,Z2548⟩,⟨⟨(R u71 Z720 71),Z3501,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1410,Z4042,Z1410,Z1410⟩,(R u57 Z2067 57),Z2664⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u117 Z2835 117),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z939,Z3775,Z939,Z939⟩,⟨(R u96 Z1566 96),(R Z4146 u112 112),(R u96 Z1566 96),(R u96 Z1566 96)⟩,Z2240⟩,⟨⟨Z440,(R u64 Z3059 64),Z440,Z440⟩,⟨(R u7 Z1116 7),Z3917,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1741,Z2383⟩,⟨⟨Z579,Z3333,Z579,Z579⟩,⟨(R Z1317 u122 122),Z3987,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u6 Z1918 6),(R Z2588 u122 122)⟩,⟨⟨(R u96 Z777 96),Z3563,(R u96 Z777 96),(R u96 Z777 96)⟩,⟨Z1444,Z4061,Z1444,Z1444⟩,(R u121 Z2107 121),Z2686⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u64 Z2861 64),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z979,Z3827,Z979,Z979⟩,(R u96 Z1619 96),(R Z2272 u112 112)⟩,⟨⟨Z474,(R u57 Z3118 57),Z474,Z474⟩,⟨(R u71 Z1155 71),Z3935,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1773,Z2427⟩,⟨⟨(R Z628 u69 69),Z3384,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1347,Z4007,Z1347,Z1347⟩,(R u7 Z1962 7),Z2621⟩,⟨⟨(R u65 Z837 65),Z3598,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1471,Z4080,Z1471,Z1471⟩,Z2156,(R u117 Z2732 117)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z2776 u53 53),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z889,Z3665,Z889,Z889⟩,⟨Z1512,Z4114,Z1512,Z1512⟩,Z2201⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u57 Z2919 57),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u117 Z1039 117),Z3875,(R u117 Z1039 117),(R u117 Z1039 117)⟩,(R u65 Z1676 65),(R Z2327 u125 125)⟩,⟨⟨Z524,Z3257,Z524,Z524⟩,⟨(R u57 Z1235 57),Z3957,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1828,(R Z2511 u53 53)⟩,⟨⟨Z682,Z3441,Z682,Z682⟩,⟨Z1389,Z4029,Z1389,Z1389⟩,Z2016,Z2652⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2796,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z919,Z3722,Z919,Z919⟩,⟨Z1547,(R Z4132 u112 112),Z1547,Z1547⟩,Z2228⟩,⟨⟨(R u65 Z405 65),(R u57 Z3001 57),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1086 70),Z3903,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1716,Z2361⟩,⟨⟨Z557,Z3317,Z557,Z557⟩,⟨(R Z1291 u58 58),Z3975,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1879,(R Z2563 u58 58)⟩,⟨⟨(R u71 Z727 71),Z3510,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u96 Z1414 96),Z4047,(R u96 Z1414 96),(R u96 Z1414 96)⟩,(R u57 Z2076 57),Z2674⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2839,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z949,Z3782,Z949,Z949⟩,⟨Z1571,Z4151,Z1571,Z1571⟩,Z2251⟩,⟨⟨Z451,(R Z3076 u58 58),Z451,Z451⟩,⟨(R u7 Z1124 7),Z3921,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1745,Z2389⟩,⟨⟨Z599,Z3341,Z599,Z599⟩,⟨(R Z1321 u122 122),Z3993,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1935 70),(R Z2593 u122 122)⟩,⟨⟨(R u1 Z798 1),Z3569,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1451,Z4066,Z1451,Z1451⟩,Z2126,Z2690⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u64 Z2868 64),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z988,Z3835,Z988,Z988⟩,(R u96 Z1627 96),Z2297⟩,⟨⟨Z481,(R u64 Z3173 64),Z481,Z481⟩,⟨(R u96 Z1194 96),Z3939,(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1778,(R Z2432 u112 112)⟩,⟨⟨(R u6 Z635 6),Z3390,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1354,Z4011,Z1354,Z1354⟩,(R u7 Z1974 7),Z2627⟩,⟨⟨Z849,Z3611,Z849,Z849⟩,⟨(R Z1479 u125 125),Z4084,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R Z2166 u122 122),(R u117 Z2739 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2228221 ok2228221)
