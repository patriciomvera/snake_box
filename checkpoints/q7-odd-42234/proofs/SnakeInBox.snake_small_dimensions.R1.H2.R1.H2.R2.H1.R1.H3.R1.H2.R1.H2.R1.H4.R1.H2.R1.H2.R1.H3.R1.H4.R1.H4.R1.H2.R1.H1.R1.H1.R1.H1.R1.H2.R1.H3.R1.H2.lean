import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2312865 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 68727060930605) (lf 155653) (lf 155653)) (node (lf 106113677910169) (lf 139271) (lf 106113677910169) (lf 106113677910169)) (lf 279255615845777434) (lf 114912858317001)) (node (node (lf 647185) (lf 8892402629997261095088) (lf 647185) (lf 647185)) (node (lf 8486322024707295297670) (lf 1015825) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 105015911309471) (lf 123709622509721)) (node (node (lf 84023517546408279781031942) (lf 3260687) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1433647) (lf 126456320278586) (lf 1433647) (lf 1433647)) (lf 1630279) (lf 140202833862875)) (node (node (lf 120407194820755) (lf 3211601) (lf 120407194820755) (lf 120407194820755)) (lf 270246767524986916) (lf 113813212455107) (lf 486445941139456036))) (node (node (node (lf 1597603) (lf 13503584177088541540398) (lf 1597603) (lf 1597603)) (node (lf 2886000675) (lf 13422362631) (lf 2886000675) (lf 2886000675)) (lf 68723570860061) (lf 5839151123)) (node (node (lf 927837191354318982) (lf 69826438225983) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128104984289447) (lf 10201530392) (lf 128104984289447) (lf 128104984289447)) (lf 292768064666533920) (lf 423388398255423514)) (node (node (lf 1253401) (lf 3211553) (lf 1253401) (lf 1253401)) (node (lf 12819226795) (lf 119860189937736) (lf 12819226795) (lf 12819226795)) (lf 127007486189767) (lf 9371954918371161194654)) (node (node (lf 6241624093) (lf 3162479) (lf 6241624093) (lf 6241624093)) (lf 279253416822489110) (lf 6241755205) (lf 131407143297191))) (node (node (node (lf 1122439) (lf 17114718415) (lf 1122439) (lf 1122439)) (node (lf 88253503491431971867082756) (lf 1015815) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 105565801250972) (lf 52232641470487)) (node (node (lf 3422740499) (lf 141304358904001) (lf 3422740499) (lf 3422740499)) (node (lf 1342104577880981547) (lf 139649252048936) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 141300197695649) (lf 68725987057693)) (node (node (lf 84122774184073) (lf 3178801) (lf 84122774184073) (lf 84122774184073)) (node (lf 91882494649641645491191824) (lf 123159932829786) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 44535120437257) (lf 436899747296051232)) (node (node (lf 6375612447) (lf 10200743941) (lf 6375612447) (lf 6375612447)) (lf 35737953558553) (lf 5436465223) (lf 57731273269289))) (node (node (node (lf 368669) (lf 141303419363565) (lf 368669) (lf 368669)) (node (lf 88858040197222780681601030) (lf 13422362641) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 69823216672815) (lf 122060220711062)) (node (node (lf 10268876947) (lf 3326211) (lf 10268876947) (lf 10268876947)) (node (lf 4094042157) (lf 109963377180726) (lf 4094042157) (lf 4094042157)) (lf 6644392003) (lf 53332690034719)) (node (node (lf 7969822190145161560200) (lf 3350935) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3959857203) (lf 1015908) (lf 3959857203) (lf 3959857203)) (lf 114912455598217) (lf 9445746397715736690848)) (node (node (lf 14966841503) (lf 14630469637) (lf 14966841503) (lf 14966841503)) (lf 106115288719513) (lf 14966972615) (lf 131957033582760)))) (node (node (node (node (lf 286739) (lf 13429788193594314162220) (lf 286739) (lf 286739)) (node (lf 123705863938201) (lf 10200743943) (lf 123705863938201) (lf 123705863938201)) (lf 104466222637226) (lf 132506252353743)) (node (node (lf 647199) (lf 811091) (lf 647199) (lf 647199)) (node (lf 26940786663433) (lf 92369177608216) (lf 26940786663433) (lf 26940786663433)) (lf 140200551833775) (lf 14564270233)) (node (node (lf 100615985504407) (lf 3195157) (lf 100615985504407) (lf 100615985504407)) (node (lf 7449485359) (lf 139650460008506) (lf 7449485359) (lf 7449485359)) (lf 56630151028807) (lf 123710025162911)) (node (node (lf 981871590655615122) (lf 3342675) (lf 981871590655615122) (lf 981871590655615122)) (lf 270246767524872212) (lf 120410416439491) (lf 1892455))) (node (node (node (lf 172037) (lf 16175194343) (lf 172037) (lf 172037)) (node (lf 11208532131) (lf 14630469639) (lf 11208532131) (lf 11208532131)) (lf 68723839311917) (lf 1810649)) (node (node (lf 401425) (lf 69826371108926) (lf 401425) (lf 401425)) (node (lf 128104447385737) (lf 100066832859176) (lf 128104447385737) (lf 128104447385737)) (lf 141300197744829) (lf 122610245001371)) (node (node (lf 18143619768329) (lf 3195173) (lf 18143619768329) (lf 18143619768329)) (node (lf 16040583343) (lf 131954818023496) (lf 16040583343) (lf 16040583343)) (lf 127008023044291) (lf 1843297)) (node (node (lf 14832345243) (lf 3342703) (lf 14832345243) (lf 14832345243)) (lf 105015642742935) (lf 13758980293) (lf 127558852591782))) (node (node (node (lf 1122313) (lf 9372026984762097385646) (lf 1122313) (lf 1122313)) (node (lf 92370051022980) (lf 10200743953) (lf 92370051022980) (lf 92370051022980)) (lf 35738356244511) (lf 423386749323591702)) (node (node (lf 3025491222364862709779) (lf 141304291786944) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 12550774955) (lf 13422362676) (lf 12550774955) (lf 12550774955)) (lf 9445602264933595545760) (lf 15101305051)) (node (node (lf 119307817394327) (lf 3309875) (lf 119307817394327) (lf 119307817394327)) (node (lf 132503030849709) (lf 14630715482) (lf 132503030849709) (lf 132503030849709)) (lf 3246987285079943315464) (lf 123710025179297)) (node (node (lf 4228112407) (lf 425989) (lf 4228112407) (lf 4228112407)) (lf 35737953542185) (lf 7449731147) (lf 66527500738633))) (node (node (node (lf 1286289) (lf 141303419363537) (lf 1286289) (lf 1286289)) (node (lf 96218610196643) (lf 14630469649) (lf 96218610196643) (lf 96218610196643)) (lf 96114251527134608588390430) (lf 53332287348761)) (node (node (lf 1237015) (lf 3227913) (lf 1237015) (lf 1237015)) (node (lf 7315365933) (lf 12214632502) (lf 7315365933) (lf 7315365933)) (lf 13624729795) (lf 69825498701903)) (node (node (lf 50031738740763) (lf 3260741) (lf 50031738740763) (lf 50031738740763)) (node (lf 3691405347) (lf 15436054630) (lf 3691405347) (lf 3691405347)) (lf 128107132035209) (lf 6778806307)) (node (node (lf 53328528793625) (lf 819205) (lf 53328528793625) (lf 53328528793625)) (lf 105565532897432) (lf 1712209) (lf 15906463915)))) (node (node (node (node (lf 1204357) (lf 1957999) (lf 1204357) (lf 1204357)) (node (lf 8264866511433774596240) (lf 425991) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 104466155389082) (lf 132506252353737)) (node (node (lf 1433745) (lf 66527500640313) (lf 1433745) (lf 1433745)) (node (lf 3837174995301750325284) (lf 105563317338136) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 9371810785588483047582) (lf 52233044189267)) (node (node (lf 118208171532435) (lf 3211543) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228243495) (lf 123158187999296) (lf 4228243495) (lf 4228243495)) (lf 56630687948871) (lf 140202699612375)) (node (node (lf 1946378261) (lf 3277149) (lf 1946378261) (lf 1946378261)) (lf 34638307680295) (lf 981897982156300482) (lf 61029808136231))) (node (node (node (lf 1220741) (lf 140203907735783) (lf 1220741) (lf 1220741)) (node (lf 1351717) (lf 819207) (lf 1351717) (lf 1351717)) (lf 95507501207548606221221916) (lf 1810629)) (node (node (lf 1450129) (lf 140203773386943) (lf 1450129) (lf 1450129)) (node (lf 8560118009301034123428) (lf 117659019165736) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197744817) (lf 122060489179290)) (node (node (lf 18143619751945) (lf 3211559) (lf 18143619751945) (lf 18143619751945)) (node (lf 62125695688745) (lf 119861129461846) (lf 62125695688745) (lf 62125695688745)) (lf 8486466154191170060422) (lf 53332689952801)) (node (node (lf 12684861589) (lf 57349) (lf 12684861589) (lf 12684861589)) (lf 855785096552431766) (lf 14832771277) (lf 62129454243941))) (node (node (node (lf 79791760605864921497911300) (lf 62129856946225) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 30239321546787) (lf 426001) (lf 30239321546787) (lf 30239321546787)) (lf 69823350956087) (lf 122610110881991)) (node (node (lf 84672462880915) (lf 3162371) (lf 84672462880915) (lf 84672462880915)) (node (lf 12550758563) (lf 819252) (lf 12550758563) (lf 12550758563)) (lf 1597507) (lf 14832853149)) (node (node (lf 119307817394325) (lf 3195197) (lf 119307817394325) (lf 119307817394325)) (node (lf 106114751766697) (lf 126458870415456) (lf 106114751766697) (lf 106114751766697)) (lf 3837319128084159954952) (lf 141302345474257)) (node (node (lf 10805829783) (lf 12482723845) (lf 10805829783) (lf 10805829783)) (lf 66524279119913) (lf 4058707078566841499718) (lf 66528037642281))) (node (node (node (lf 1417349) (lf 141303419347153) (lf 1417349) (lf 1417349)) (node (lf 127005338443943) (lf 819217) (lf 127005338443943) (lf 127005338443943)) (lf 106115691405471) (lf 66526963769417)) (node (node (lf 47830836387863) (lf 3195149) (lf 47830836387863) (lf 47830836387863)) (node (lf 15906218155) (lf 12214829110) (lf 15906218155) (lf 15906218155)) (lf 55530505150531) (lf 52232909938719)) (node (node (lf 10404369013426501156891) (lf 3227975) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 92484965266054652776169490) (lf 139654083887216) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 8560262138234951729288) (lf 59930430972003)) (node (node (lf 53330676293661) (lf 16107044869) (lf 53330676293661) (lf 53330676293661)) (lf 34638710399019) (lf 62128917192783) (lf 130857723052202)))) (node (node (node (node (lf 1335431) (lf 69826572574799) (lf 1335431) (lf 1335431)) (node (lf 2617548835) (lf 12482723847) (lf 2617548835) (lf 2617548835)) (lf 33539064504365) (lf 8855446076609906933904)) (node (node (lf 1695879) (lf 8389361724) (lf 1695879) (lf 1695879)) (node (lf 101716168335525) (lf 123155503644696) (lf 101716168335525) (lf 101716168335525)) (lf 35738356260897) (lf 423388948615282762)) (node (node (lf 7895918115861830975622) (lf 3195163) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11879702695) (lf 12885884992) (lf 11879702695) (lf 11879702695)) (lf 113812943986883) (lf 140202699579599)) (node (node (lf 4093911069) (lf 3228003) (lf 4093911069) (lf 4093911069)) (lf 279253966913945638) (lf 7315497035) (lf 495453140528185382))) (node (node (node (lf 73735) (lf 140203907735727) (lf 73735) (lf 73735)) (node (lf 29140078370853) (lf 16107044871) (lf 29140078370853) (lf 29140078370853)) (lf 864795044787617948) (lf 120960776175764)) (node (node (lf 1812111379) (lf 1153061708313116862) (lf 1812111379) (lf 1812111379)) (node (lf 8560118009301034107016) (lf 126455112319016) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115557105825) (lf 53332555816989)) (node (node (lf 3246879172297385738248) (lf 3162411) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 62126769446957) (lf 131955757547606) (lf 62126769446957) (lf 62126769446957)) (lf 44535120453701) (lf 436900847076180048)) (node (node (lf 1302559) (lf 139269) (lf 1302559) (lf 1302559)) (lf 31339772813353) (lf 15906611405) (lf 66528037642343))) (node (node (node (lf 7379454313395251101828) (lf 508967238281003056) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 56628540153895) (lf 12482723857) (lf 56628540153895) (lf 56628540153895)) (lf 34638576148511) (lf 122060287959238)) (node (node (lf 29139004497941) (lf 3227907) (lf 29139004497941) (lf 29139004497941)) (node (lf 3020251173) (lf 1015860) (lf 3020251173) (lf 3020251173)) (lf 6644342851) (lf 1826911)) (node (node (lf 7969714099905612644488) (lf 3211583) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 7084346957107568115856) (lf 139653010145376) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 128107132035271) (lf 9445746397716005191888)) (node (node (lf 12819095707) (lf 13422362629) (lf 12819095707) (lf 12819095707)) (lf 66524816023577) (lf 16040730831) (lf 132506789404841))) (node (node (node (lf 1679533) (lf 141303419314353) (lf 1679533) (lf 1679533)) (node (lf 127005875298467) (lf 16107044881) (lf 127005875298467) (lf 127005875298467)) (lf 140200686117047) (lf 15101272279)) (node (node (lf 47832446984211) (lf 3326221) (lf 47832446984211) (lf 47832446984211)) (node (lf 12684992677) (lf 117660227125306) (lf 12684992677) (lf 12684992677)) (lf 13490495683) (lf 69825364418591)) (node (node (lf 102814874558611) (lf 3244363) (lf 102814874558611) (lf 102814874558611)) (lf 29140480991253) (lf 50032947060803) (lf 55531981545509)) (node (node (lf 87046201075363972919820304) (lf 1015813) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 279256166205636650) (lf 62128917192777) (lf 68727060930661))))) (node (node (node (node (node (lf 286725) (lf 68726792429645) (lf 286725) (lf 286725)) (node (lf 123705863954585) (lf 1187847) (lf 123705863954585) (lf 123705863954585)) (lf 105016045559979) (lf 123709085573325)) (node (node (lf 253959) (lf 9445818464107209818288) (lf 253959) (lf 253959)) (node (lf 1384489) (lf 1187964) (lf 1384489) (lf 1384489)) (lf 140200551866551) (lf 119311441666201)) (node (node (lf 87421443301523) (lf 3293455) (lf 87421443301523) (lf 87421443301523)) (node (lf 3288719403) (lf 131953878499386) (lf 3288719403) (lf 3288719403)) (lf 47833655337027) (lf 123710025195679)) (node (node (lf 120409073901723) (lf 3342673) (lf 120409073901723) (lf 120409073901723)) (lf 270246767524986900) (lf 13893214411) (lf 468429893160960036))) (node (node (node (lf 873787397950718084) (lf 13503521126143398363182) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3422871587) (lf 13422878792) (lf 3422871587) (lf 3422871587)) (lf 35738221977645) (lf 6107586627)) (node (node (lf 1187857) (lf 8523726942) (lf 1187857) (lf 1187857)) (node (lf 128105521160359) (lf 10201563160) (lf 128105521160359) (lf 128105521160359)) (lf 292768064398032928) (lf 122610379350219)) (node (node (lf 18143619768341) (lf 3244321) (lf 18143619768341) (lf 18143619768341)) (node (lf 16040452267) (lf 123158724870216) (lf 16040452267) (lf 16040452267)) (lf 127008023060679) (lf 9371954918371161129118)) (node (node (lf 10805813403) (lf 3211631) (lf 10805813403) (lf 10805813403)) (lf 105015777091751) (lf 7315497029) (lf 130857454854342))) (node (node (node (lf 1237127) (lf 17114718383) (lf 1237127) (lf 1237127)) (node (lf 88255274378863047984037892) (lf 1106044) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1564735) (lf 47834326425623)) (node (node (lf 5570224147) (lf 141304358772929) (lf 5570224147) (lf 5570224147)) (node (lf 102816082665643) (lf 12214255668) (lf 102816082665643) (lf 102816082665643)) (lf 141300197630113) (lf 12839366271999406604316)) (node (node (lf 101715094462613) (lf 3211569) (lf 101715094462613) (lf 101715094462613)) (node (lf 91882494649641645356941328) (lf 14630551642) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 48933166948361) (lf 141302345490653)) (node (node (lf 2080595991) (lf 10201636888) (lf 2080595991) (lf 2080595991)) (lf 66524816023607) (lf 6376005711) (lf 66528037642341))) (node (node (node (lf 630813) (lf 132507192107217) (lf 630813) (lf 630813)) (node (lf 88859811084653856798556166) (lf 13422960712) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823216672799) (lf 1777753)) (node (node (lf 10537312403) (lf 3350935) (lf 10537312403) (lf 10537312403)) (node (lf 7315267629) (lf 117659958689846) (lf 7315267629) (lf 7315267629)) (lf 3615931174303144902723) (lf 53332690001999)) (node (node (lf 1269787) (lf 3178821) (lf 1269787) (lf 1269787)) (node (lf 3557187619) (lf 17046683748) (lf 3557187619) (lf 3557187619)) (lf 128107668906181) (lf 9445746396616225063072)) (node (node (lf 8191210140627843104918) (lf 14630821978) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 101717107875993) (lf 16040714439) (lf 128108541313192)))) (node (node (node (node (lf 548883) (lf 16175177933) (lf 548883) (lf 548883)) (node (lf 123708011454621) (lf 10201653272) (lf 123708011454621) (lf 123708011454621)) (lf 104466222637210) (lf 123709085556937)) (node (node (lf 647215) (lf 811059) (lf 647215) (lf 647215)) (node (lf 57727649128487) (lf 10200973336) (lf 57727649128487) (lf 57727649128487)) (lf 140200551833759) (lf 123709622395033)) (node (node (lf 118208171548823) (lf 3227925) (lf 118208171548823) (lf 118208171548823)) (node (lf 3154468903) (lf 109964048269376) (lf 3154468903) (lf 3154468903)) (lf 56630687899719) (lf 140202833862863)) (node (node (lf 981886983952629915) (lf 3178845) (lf 981886983952629915) (lf 981886983952629915)) (lf 1499191) (lf 13893198019) (lf 57731273482279))) (node (node (node (lf 303109) (lf 17114734831) (lf 303109) (lf 303109)) (node (lf 11476967587) (lf 14630838362) (lf 11476967587) (lf 11476967587)) (lf 68723839311901) (lf 14832836757)) (node (node (lf 663569) (lf 141304358887647) (lf 663569) (lf 663569)) (node (lf 128105521225897) (lf 102265856147496) (lf 128105521225897) (lf 128105521225897)) (lf 106115691389089) (lf 122060556427466)) (node (node (lf 31337759301641) (lf 3227941) (lf 31337759301641) (lf 31337759301641)) (node (lf 8781505959783715651750) (lf 13422755912) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127008023109831) (lf 53332690051161)) (node (node (lf 10805813397) (lf 3252619) (lf 10805813397) (lf 10805813397)) (lf 104465954168998) (lf 14832738507) (lf 1071984270166769830))) (node (node (node (lf 40134926082057) (lf 1974385) (lf 40134926082057) (lf 40134926082057)) (node (lf 94569074278532) (lf 10201735192) (lf 94569074278532) (lf 94569074278532)) (lf 69823350956091) (lf 396364601467912214)) (node (node (lf 10134659219) (lf 141304291655872) (lf 10134659219) (lf 10134659219)) (node (lf 102816082649251) (lf 14362001460) (lf 102816082649251) (lf 102816082649251)) (lf 9445602264933595480224) (lf 123709890977997)) (node (node (lf 119309428007063) (lf 3211577) (lf 119309428007063) (lf 119309428007063)) (node (lf 106114751783081) (lf 14630748250) (lf 106114751783081) (lf 106114751783081)) (lf 3837283095438648967176) (lf 141302345490641)) (node (node (lf 6375596055) (lf 1089588) (lf 6375596055) (lf 6375596055)) (lf 35737953542169) (lf 6375989319) (lf 66527500738601))) (node (node (node (lf 1417361) (lf 132507191877809) (lf 1417361) (lf 1417361)) (node (lf 100616656707747) (lf 14630920282) (lf 100616656707747) (lf 100616656707747)) (lf 96114251522628260181950494) (lf 66526426882121)) (node (node (lf 30238247673875) (lf 3260681) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879686315) (lf 126456051843126) (lf 11879686315) (lf 11879686315)) (lf 111063963566275) (lf 69825498701855)) (node (node (lf 50031738707987) (lf 3342661) (lf 50031738707987) (lf 50031738707987)) (node (lf 3691405331) (lf 139653412798566) (lf 3691405331) (lf 3691405331)) (lf 8560262142083443769540) (lf 6913024067)) (node (node (lf 53330676293663) (lf 1089636) (lf 53330676293663) (lf 53330676293663)) (lf 101717040758936) (lf 53331750412365) (lf 16040681643)))) (node (node (node (node (lf 1335429) (lf 69826572574823) (lf 1335429) (lf 1335429)) (node (lf 8265006124671624773776) (lf 1105972) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1548349) (lf 8265082710607389065360)) (node (node (lf 1695889) (lf 68726792364093) (lf 1695889) (lf 1695889)) (node (lf 3837174991453258285064) (lf 109961363914776) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 9371806279240076607646) (lf 52233044189211)) (node (node (lf 118209782145171) (lf 3227927) (lf 118209782145171) (lf 118209782145171)) (node (lf 7449468967) (lf 12885721152) (lf 7449468967) (lf 7449468967)) (lf 98530627489893313900199942) (lf 122610245099679)) (node (node (lf 4093878299) (lf 3342685) (lf 4093878299) (lf 4093878299)) (lf 34638307680279) (lf 1679437) (lf 495453140528414790))) (node (node (node (lf 1351813) (lf 132507192058063) (lf 1351813) (lf 1351813)) (node (lf 29139809902627) (lf 1106020) (lf 29139809902627) (lf 29139809902627)) (lf 95509714830349899919622172) (lf 14832672917)) (node (node (lf 1712273) (lf 140754603065566) (lf 1712273) (lf 1712273)) (node (lf 8560081976655523119240) (lf 119858042454056) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197744801) (lf 1810525)) (node (node (lf 48932092846101) (lf 3227943) (lf 48932092846101) (lf 48932092846101)) (node (lf 62126769446959) (lf 123159664394326) (lf 62126769446959) (lf 62126769446959)) (lf 8486466157489772093574) (lf 53332555800657)) (node (node (lf 14832345237) (lf 1105925) (lf 14832345237) (lf 14832345237)) (lf 104465886920854) (lf 15906513101) (lf 66527500755045))) (node (node (node (lf 110512261243017) (lf 62129856913489) (lf 110512261243017) (lf 110512261243017)) (node (lf 56627600613411) (lf 1187892) (lf 56627600613411) (lf 56627600613411)) (lf 69823350956079) (lf 122610110881943)) (node (node (lf 1220629) (lf 3187075) (lf 1220629) (lf 1220629)) (node (lf 837765199746654370) (lf 15435874356) (lf 837765199746654370) (lf 837765199746654370)) (lf 4765294659) (lf 15101305037)) (node (node (lf 101715094446217) (lf 3277117) (lf 101715094446217) (lf 101715094446217)) (node (lf 132503030833321) (lf 131956428636256) (lf 132503030833321) (lf 132503030833321)) (lf 114912455614661) (lf 123709890896033)) (node (node (lf 12819112095) (lf 12483338298) (lf 12819112095) (lf 12819112095)) (lf 66524279119897) (lf 14027448523) (lf 62129453998121))) (node (node (node (lf 1679493) (lf 141303419347121) (lf 1679493) (lf 1679493)) (node (lf 127005875314855) (lf 1187940) (lf 127005875314855) (lf 127005875314855)) (lf 140200686117051) (lf 53332287234073)) (node (node (lf 47832447000599) (lf 3244301) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879686309) (lf 139650191573046) (lf 11879686309) (lf 11879686309)) (lf 55530505183301) (lf 69825364451407)) (node (node (lf 87421711769747) (lf 3342663) (lf 87421711769747) (lf 87421711769747)) (node (lf 33538930286643) (lf 1015928) (lf 33538930286643) (lf 33538930286643)) (lf 8560262142083443769480) (lf 57731139264549)) (node (node (lf 53330676293657) (lf 16107217008) (lf 53330676293657) (lf 53330676293657)) (lf 34638710399003) (lf 53331750395977) (lf 15839346858)))) (node (node (node (node (lf 1597575) (lf 69826572574767) (lf 1597575) (lf 1597575)) (node (lf 2885984291) (lf 12483354682) (lf 2885984291) (lf 2885984291)) (lf 33539064504349) (lf 8855446076609772716176)) (node (node (lf 1433759) (lf 68726725247036) (lf 1433759) (lf 1433759)) (node (lf 128104447402149) (lf 10201366552) (lf 128104447402149) (lf 128104447402149)) (lf 35738356228129) (lf 423388948615282714)) (node (node (lf 7896026202252887867526) (lf 3244315) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12819243183) (lf 12885917760) (lf 12819243183) (lf 12819243183)) (lf 118210990497987) (lf 140202699579551)) (node (node (lf 6241394717) (lf 3195245) (lf 6241394717) (lf 6241394717)) (lf 279253966913945622) (lf 5436448837) (lf 131407277777095))) (node (node (node (lf 188423) (lf 17114718439) (lf 188423) (lf 188423)) (node (lf 55528357437477) (lf 16107233392) (lf 55528357437477) (lf 55528357437477)) (lf 105565801365676) (lf 1761367)) (node (node (lf 3422724115) (lf 1153061708313116862) (lf 3422724115) (lf 3422724115)) (node (lf 1400875) (lf 131952670539816) (lf 1400875) (lf 1400875)) (lf 141300197728433) (lf 68725718605901)) (node (node (lf 3246879176145877778440) (lf 3195179) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 62126769446953) (lf 14362280022) (lf 62126769446953) (lf 62126769446953)) (lf 48933166964805) (lf 436900847076180000)) (node (node (lf 2214846491) (lf 1187845) (lf 2214846491) (lf 2214846491)) (lf 31339772813337) (lf 8707854109071898132676) (lf 62129454243913))) (node (node (node (lf 237585) (lf 508967238280806448) (lf 237585) (lf 237585)) (node (lf 56628003266595) (lf 12483436602) (lf 56628003266595) (lf 56628003266595)) (lf 69823216705591) (lf 122060287959190)) (node (node (lf 10182728842672787832836) (lf 3252619) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4094009387) (lf 17046683700) (lf 4094009387) (lf 4094009387)) (lf 5033746499) (lf 53332690034775)) (node (node (lf 7969822190145161576596) (lf 3244351) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8855234388183685070992) (lf 15435874404) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 128107668906183) (lf 8302034753247350751392)) (node (node (lf 14966579355) (lf 13422862408) (lf 14966579355) (lf 14966579355)) (lf 66524279021593) (lf 13893198023) (lf 128108608430249))) (node (node (node (lf 918828892453732484) (lf 141303419117745) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 127005875364007) (lf 16107315312) (lf 127005875364007) (lf 127005875364007)) (lf 140200686117039) (lf 14564384969)) (node (node (lf 47832447049751) (lf 3162383) (lf 47832447049751) (lf 47832447049751)) (node (lf 15906218149) (lf 119859250413626) (lf 15906218149) (lf 15906218149)) (lf 13758931139) (lf 105784551419033653416149022)) (node (node (lf 120407060603027) (lf 3260747) (lf 120407060603027) (lf 120407060603027)) (lf 33538930286629) (lf 50033081278531) (lf 59930430971941)) (node (node (lf 88521357631641) (lf 1089660) (lf 88521357631641) (lf 88521357631641)) (lf 279256166205636634) (lf 101553310987325458780586000) (lf 62129722662989))))) (node (node (node (node (node (lf 155655) (lf 68726792429613) (lf 155655) (lf 155655)) (node (lf 123708011454623) (lf 1105937) (lf 123708011454623) (lf 123708011454623)) (lf 103916399583387) (lf 123709085573321)) (node (node (lf 647175) (lf 9445818464106941382832) (lf 647175) (lf 647175)) (node (lf 26940786663461) (lf 17046683665) (lf 26940786663461) (lf 26940786663461)) (lf 140200551866543) (lf 15101272265)) (node (node (lf 100615582834835) (lf 3326223) (lf 100615582834835) (lf 100615582834835)) (node (lf 3288719399) (lf 12483231802) (lf 3288719399) (lf 3288719399)) (lf 56629748359235) (lf 123710025162959)) (node (node (lf 120409073868947) (lf 3162451) (lf 120409073868947) (lf 120409073868947)) (lf 252230719546621972) (lf 13758980291) (lf 486444291670442020))) (node (node (node (lf 1089541) (lf 13503584177088541343790) (lf 1089541) (lf 1089541)) (node (lf 6644097059) (lf 14362001415) (lf 6644097059) (lf 6644097059)) (lf 35738221977629) (lf 6107586579)) (node (node (lf 139273) (lf 8523726910) (lf 139273) (lf 139273)) (node (lf 128104447402121) (lf 139648178307096) (lf 128104447402121) (lf 128104447402121)) (lf 292766964886405152) (lf 122610379350171)) (node (node (lf 13745439023113) (lf 3277089) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819226791) (lf 13422592072) (lf 12819226791) (lf 12819226791)) (lf 118211393151171) (lf 9371954918370892693662)) (node (node (lf 10537361557) (lf 3285391) (lf 10537361557) (lf 10537361557)) (lf 105015777091735) (lf 7315628109) (lf 130857454854310))) (node (node (node (lf 1368199) (lf 140203773452495) (lf 1368199) (lf 1368199)) (node (lf 88255274414894044026257412) (lf 17046683655) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 35738356244535) (lf 52232641372183)) (node (node (lf 3422773267) (lf 141303419248833) (lf 3422773267) (lf 3422773267)) (node (lf 11745468587) (lf 12482723892) (lf 11745468587) (lf 11745468587)) (lf 7121298999747529801888) (lf 12839492372788972978204)) (node (node (lf 88520954929289) (lf 3244337) (lf 88520954929289) (lf 88520954929289)) (node (lf 97318524526761) (lf 126458467762266) (lf 97318524526761) (lf 97318524526761)) (lf 48933703852041) (lf 123710025179345)) (node (node (lf 4228112411) (lf 11274616837) (lf 4228112411) (lf 4228112411)) (lf 66524279136297) (lf 7449747535) (lf 62129454227529))) (node (node (node (lf 630829) (lf 141303419363561) (lf 630829) (lf 630829)) (node (lf 88859811120685952419553286) (lf 14362001425) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 96111964126363120197550110) (lf 53332287348809)) (node (node (lf 10537345173) (lf 3178761) (lf 10537345173) (lf 10537345173)) (node (lf 4094009381) (lf 119858981978166) (lf 4094009381) (lf 4094009381)) (lf 13356277955) (lf 69825498701911)) (node (node (lf 32437539397651) (lf 3195205) (lf 32437539397651) (lf 32437539397651)) (node (lf 3557187603) (lf 131956831289446) (lf 3557187603) (lf 3557187603)) (lf 128106595131529) (lf 6913040483)) (node (node (lf 1318945) (lf 15033171973) (lf 1318945) (lf 1318945)) (lf 106115288604825) (lf 16040845519) (lf 131957033337000)))) (node (node (node (node (lf 548899) (lf 16175177901) (lf 548899) (lf 548899)) (node (lf 123708011454617) (lf 11274616839) (lf 123708011454617) (lf 123708011454617)) (lf 855787295844155546) (lf 132505178579145)) (node (node (lf 9961593105864873607174) (lf 679987) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 26940786647049) (lf 100065759117336) (lf 26940786647049) (lf 26940786647049)) (lf 7084410014100092207262) (lf 1008925627905540248)) (node (node (lf 118209782161559) (lf 3277077) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228243499) (lf 117660629778496) (lf 4228243499) (lf 4228243499)) (lf 56630151012419) (lf 140202833862815)) (node (node (lf 1286173) (lf 3195229) (lf 1286173) (lf 1286173)) (lf 34638441930791) (lf 14698537163) (lf 61029808365639))) (node (node (node (lf 565253) (lf 16175194319) (lf 565253) (lf 565253)) (node (lf 11476983971) (lf 15033171975) (lf 11476983971) (lf 11476983971)) (lf 68723570810925) (lf 1777861)) (node (node (lf 1187977) (lf 141304358887615) (lf 1187977) (lf 1187977)) (node (lf 128104984289417) (lf 105564391079976) (lf 128104984289417) (lf 128104984289417)) (lf 141300197744825) (lf 122060556427418)) (node (node (lf 48929945346057) (lf 3309861) (lf 48929945346057) (lf 48929945346057)) (node (lf 1450033) (lf 13422788680) (lf 1450033) (lf 1450033)) (lf 7896134315035445444742) (lf 53332690051153)) (node (node (lf 12684894365) (lf 3187075) (lf 12684894365) (lf 12684894365)) (lf 104465954168982) (lf 15906480331) (lf 130857387475110))) (node (node (node (lf 79790579942186610048679940) (lf 62129856946281) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 94569275629700) (lf 11274616849) (lf 94569275629700) (lf 94569275629700)) (lf 35738356211759) (lf 423386749323493398)) (node (node (lf 10403094675) (lf 1157564758318907584) (lf 10403094675) (lf 10403094675)) (node (lf 11745452195) (lf 14630469684) (lf 11745452195) (lf 11745452195)) (lf 9445602264933327044768) (lf 123709890977949)) (node (node (lf 88520954912905) (lf 3277113) (lf 88520954912905) (lf 88520954912905)) (node (lf 132503030849705) (lf 139652607492186) (lf 132503030849705) (lf 132503030849705)) (lf 3837319124235667931144) (lf 123710025113761)) (node (node (lf 6375858207) (lf 12214255621) (lf 6375858207) (lf 6375858207)) (lf 66524816023605) (lf 7449731143) (lf 57731139051561))) (node (node (node (lf 1679505) (lf 141303419347177) (lf 1679505) (lf 1679505)) (node (lf 127004935774371) (lf 15033171985) (lf 127004935774371) (lf 127004935774371)) (lf 106115691405495) (lf 48934106505241)) (node (node (lf 47830433718291) (lf 3326217) (lf 47830433718291) (lf 47830433718291)) (node (lf 11611234469) (lf 131953610063926) (lf 11611234469) (lf 11611234469)) (lf 1613893) (lf 52232909938767)) (node (node (lf 10404224882845128286226) (lf 3162439) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3959840803) (lf 16107110512) (lf 3959840803) (lf 3959840803)) (lf 7969930299079227113608) (lf 6913024035)) (node (node (lf 35736342732825) (lf 15435874309) (lf 35736342732825) (lf 35736342732825)) (lf 105565532782744) (lf 53331750412361) (lf 15973843146)))) (node (node (node (node (lf 1597573) (lf 62129856897103) (lf 1597573) (lf 1597573)) (node (lf 8265006124671624741008) (lf 12214255623) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 35738222026805) (lf 8855378520966094717072)) (node (node (lf 1302663) (lf 8389492828) (lf 1302663) (lf 1302663)) (node (lf 3837174995301750325256) (lf 117657945423896) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 1581121) (lf 51133398278171)) (node (node (lf 118209782210711) (lf 3277079) (lf 118209782210711) (lf 118209782210711)) (node (lf 7449600047) (lf 126456722931776) (lf 7449600047) (lf 7449600047)) (lf 98531217785703672605851654) (lf 140202699612367)) (node (node (lf 6241361947) (lf 3318163) (lf 6241361947) (lf 6241361947)) (lf 30239992635415) (lf 5167996997) (lf 495453140528414758))) (node (node (node (lf 1613957) (lf 132507192058031) (lf 1613957) (lf 1613957)) (node (lf 55528088969251) (lf 15435874311) (lf 55528088969251) (lf 55528088969251)) (lf 106115557187757) (lf 1810581)) (node (node (lf 1204243) (lf 140754603065534) (lf 1204243) (lf 1204243)) (node (lf 8560118005452542083208) (lf 123156577386536) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115557171377) (lf 53332555817037)) (node (node (lf 31338296188937) (lf 3309863) (lf 31338296188937) (lf 31338296188937)) (node (lf 35737416605737) (lf 14362116182) (lf 35737416605737) (lf 35737416605737)) (lf 8486466157489704943750) (lf 53332555800609)) (node (node (lf 14832607389) (lf 1089543) (lf 14832607389) (lf 14832607389)) (lf 1515577) (lf 14832738501) (lf 57731273498697))) (node (node (node (lf 6198790635083801870468) (lf 62129856716849) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 30239724216359) (lf 12214255633) (lf 30239724216359) (lf 30239724216359)) (lf 69823350956063) (lf 119311441649815)) (node (node (lf 29138736029715) (lf 3195139) (lf 29138736029715) (lf 29138736029715)) (node (lf 1417261) (lf 16107044916) (lf 1417261) (lf 1417261)) (lf 5033730115) (lf 15101304989)) (node (node (lf 119309428007061) (lf 3309885) (lf 119309428007061) (lf 119309428007061)) (node (lf 132504104607917) (lf 15033368672) (lf 132504104607917) (lf 132504104607917)) (lf 128106595147973) (lf 123709622460577)) (node (node (lf 14966595743) (lf 12885426181) (lf 14966595743) (lf 14966595743)) (lf 35737953443865) (lf 14027448519) (lf 66527500509225))) (node (node (node (lf 1417373) (lf 132507057660081) (lf 1417373) (lf 1417373)) (node (lf 100617059360931) (lf 15435874321) (lf 100617059360931) (lf 100617059360931)) (lf 106115691372719) (lf 66526963769369)) (node (node (lf 30238650327059) (lf 3260685) (lf 30238650327059) (lf 30238650327059)) (node (lf 12685025453) (lf 105565599039546) (lf 12685025453) (lf 12685025453)) (lf 11953832472922519257092) (lf 69825364451359)) (node (node (lf 102815008792731) (lf 3162443) (lf 102815008792731) (lf 102815008792731)) (node (lf 31339638579237) (lf 17046683768) (lf 31339638579237) (lf 31339638579237)) (lf 8560262142083443753096) (lf 59930162520133)) (node (node (lf 87045020344130017658339344) (lf 983045) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 33539064487963) (lf 62127843418185) (lf 15973564586)))) (node (node (node (node (lf 1335443) (lf 69826438291535) (lf 1335443) (lf 1335443)) (node (lf 3422855203) (lf 12885426183) (lf 3422855203) (lf 3422855203)) (lf 68723570860085) (lf 6107619411)) (node (node (lf 1695903) (lf 68726725247036) (lf 1695903) (lf 1695903)) (node (lf 101716705222823) (lf 126454038577176) (lf 101716705222823) (lf 101716705222823)) (lf 35738356162593) (lf 423388948615217178)) (node (node (lf 7896026205551489900678) (lf 3277083) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16040468655) (lf 139650862661696) (lf 16040468655) (lf 16040468655)) (lf 127007083520195) (lf 9371954918371161194702)) (node (node (lf 4093878293) (lf 3309933) (lf 4093878293) (lf 4093878293)) (lf 252231819058266134) (lf 6241787981) (lf 131407277777063))) (node (node (node (lf 319495) (lf 16040911055) (lf 319495) (lf 319495)) (node (lf 55528894308389) (lf 983047) (lf 55528894308389) (lf 55528894308389)) (lf 105565801365660) (lf 48934106488855)) (node (node (lf 5570207763) (lf 140203706269886) (lf 5570207763) (lf 5570207763)) (node (lf 25841543503907) (lf 11275272232) (lf 25841543503907) (lf 25841543503907)) (lf 141300197728417) (lf 68725718605853)) (node (node (lf 3246879176145877762056) (lf 3244331) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 91880723694654925561987088) (lf 14362312790) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 40136939708425) (lf 436900847076114464)) (node (node (lf 2214846487) (lf 1089553) (lf 2214846487) (lf 2214846487)) (lf 66524279136309) (lf 1695823) (lf 66527500755017))) (node (node (node (lf 368657) (lf 508967238012370992) (lf 368657) (lf 368657)) (node (lf 56628540137507) (lf 12885426193) (lf 56628540137507) (lf 56628540137507)) (lf 69823216705583) (lf 118761685827734)) (node (node (lf 10182836931262867980292) (lf 3260675) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 7315234859) (lf 102266795671606) (lf 7315234859) (lf 7315234859)) (lf 5570617411) (lf 53332690034767)) (node (node (lf 7969822186296669536392) (lf 3277119) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8855301943827497320592) (lf 16107044964) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 128106595147913) (lf 9445746397716005191840)) (node (node (lf 12819095703) (lf 14362001413) (lf 12819095703) (lf 12819095703)) (lf 94300641436780481776779288) (lf 14966972619) (lf 132506789159081))) (node (node (node (lf 253969) (lf 9445818464107210014928) (lf 253969) (lf 253969)) (node (lf 6715398561535624495238) (lf 983057) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200686117023) (lf 14564384921)) (node (node (lf 84022336846697872777953286) (lf 3211535) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 15906349229) (lf 123157785346106) (lf 15906349229) (lf 15906349229)) (lf 13758963909) (lf 123710025195735)) (node (node (lf 120409073885339) (lf 3342667) (lf 120409073885339) (lf 120409073885339)) (lf 33538930286613) (lf 1486230763086635074) (lf 59930162274341)) (node (node (lf 106113677910173) (lf 17046683653) (lf 106113677910173) (lf 106113677910173)) (lf 279256166205571098) (lf 101553901283135817486237712) (lf 62129722662957))))) (node (node (node (node (node (lf 286727) (lf 13429734148748914294828) (lf 286727) (lf 286727)) (node (lf 106113677893785) (lf 1187975) (lf 106113677893785) (lf 106113677893785)) (lf 105015911211163) (lf 132505178595529)) (node (node (lf 385055) (lf 9445818463007429755056) (lf 385055) (lf 385055)) (node (lf 22542605918217) (lf 17046839422) (lf 22542605918217) (lf 22542605918217)) (lf 140200551866527) (lf 15101272217)) (node (node (lf 118207768879251) (lf 3178773) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228259887) (lf 12483264570) (lf 4228259887) (lf 4228259887)) (lf 47834058006599) (lf 140202833862871)) (node (node (lf 837756402579759250) (lf 3277139) (lf 837756402579759250) (lf 837756402579759250)) (lf 270245118056103956) (lf 14698520779) (lf 486445941139210276))) (node (node (node (lf 73733) (lf 13503584176538181550126) (lf 73733) (lf 73733)) (node (lf 3615787041520735256611) (lf 14362402902) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 68723839311925) (lf 12470404365078690807826)) (node (node (lf 270353) (lf 8523595838) (lf 270353) (lf 270353)) (node (lf 128105521160357) (lf 11274715176) (lf 128105521160357) (lf 128105521160357)) (lf 106115691421873) (lf 121510733373595)) (node (node (lf 31337759301653) (lf 3178789) (lf 31337759301653) (lf 31337759301653)) (node (lf 16040452263) (lf 126457259802696) (lf 16040452263) (lf 16040452263)) (lf 127007486173379) (lf 9371950412022486253726)) (node (node (lf 12684861595) (lf 3309935) (lf 12684861595) (lf 12684861595)) (lf 101717107859607) (lf 14027432139) (lf 1071984270166769830))) (node (node (node (lf 1630343) (lf 140203773452463) (lf 1630343) (lf 1630343)) (node (lf 95119098552483) (lf 17046757502) (lf 95119098552483) (lf 95119098552483)) (lf 35738356244527) (lf 423386749323591750)) (node (node (lf 5570256915) (lf 141304291786976) (lf 5570256915) (lf 5570256915)) (node (lf 11611234467) (lf 12885426228) (lf 11611234467) (lf 11611234467)) (lf 9445602264933595545776) (lf 12839492374438441746460)) (node (node (lf 101715631349911) (lf 3309873) (lf 101715631349911) (lf 101715631349911)) (node (lf 106114751783085) (lf 131956025983066) (lf 106114751783085) (lf 106114751783085)) (lf 3837319128084159971396) (lf 141302345490649)) (node (node (lf 6375596059) (lf 11275378728) (lf 6375596059) (lf 6375596059)) (lf 66524279136281) (lf 5302214727) (lf 62129454227497))) (node (node (node (lf 9887797121271134814212) (lf 132507192074449) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 88859811120685952352403462) (lf 14362484822) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 96114251527134608856825886) (lf 66526963769431)) (node (node (lf 702645114753925252) (lf 3211529) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 7315234853) (lf 123157516910646) (lf 7315234853) (lf 7315234853)) (lf 13624713411) (lf 53332690001951)) (node (node (lf 50031738724379) (lf 3227973) (lf 50031738724379) (lf 50031738724379)) (node (lf 3959873587) (lf 15436021862) (lf 3959873587) (lf 3959873587)) (lf 128107668971721) (lf 6778806339)) (node (node (lf 35736342749209) (lf 15033475168) (lf 35736342749209) (lf 35736342749209)) (lf 105565532897448) (lf 8781650092566125297862) (lf 16040960203)))) (node (node (node (node (lf 9518817198302440767492) (lf 131957301805228) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 7084274890716363292816) (lf 11275395112) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 103366643761306) (lf 132506252353741)) (node (node (lf 1302673) (lf 6577340466) (lf 1302673) (lf 1302673)) (node (lf 2066251531580122365960) (lf 102264782405656) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 9371810785588751483038) (lf 1794139)) (node (node (lf 100615985488019) (lf 3162391) (lf 100615985488019) (lf 100615985488019)) (node (lf 7449468971) (lf 119859653066816) (lf 7449468971) (lf 7449468971)) (lf 56630687883331) (lf 122610245099727)) (node (node (lf 2214830107) (lf 3244381) (lf 2214830107) (lf 2214830107)) (lf 34638441930775) (lf 14698504387) (lf 56631493189671))) (node (node (node (lf 1122437) (lf 16175194287) (lf 1122437) (lf 1122437)) (node (lf 93469629776035) (lf 15033491552) (lf 93469629776035) (lf 93469629776035)) (lf 68723570810909) (lf 1777813)) (node (node (lf 1319057) (lf 141304358756543) (lf 1319057) (lf 1319057)) (node (lf 6789194545579406164104) (lf 109962437656616) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691323553) (lf 120960977551514)) (node (node (lf 48932092846103) (lf 3162407) (lf 48932092846103) (lf 48932092846103)) (node (lf 35737416622121) (lf 139651399532616) (lf 35737416622121) (lf 35737416622121)) (lf 8486430125394151096454) (lf 53332690051105)) (node (node (lf 14832378013) (lf 3219847) (lf 14832378013) (lf 14832378013)) (lf 101167352037526) (lf 14027432133) (lf 1908841))) (node (node (node (lf 79791760533807327459983364) (lf 62129856946257) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1368103) (lf 11275477032) (lf 1368103) (lf 1368103)) (lf 35738356211743) (lf 423386199232135190)) (node (node (lf 10403111059) (lf 141303352131776) (lf 10403111059) (lf 10403111059)) (node (lf 12550791339) (lf 15033172020) (lf 12550791339) (lf 12550791339)) (lf 9445602263833815416992) (lf 14832853197)) (node (node (lf 101715631349909) (lf 3178813) (lf 101715631349909) (lf 101715631349909)) (node (lf 132504104607919) (lf 15033204832) (lf 132504104607919) (lf 132504104607919)) (lf 3837319128084159971336) (lf 141302345490593)) (node (node (lf 10805829787) (lf 12214902838) (lf 10805829787) (lf 10805829787)) (lf 31339638497305) (lf 7449862223) (lf 66528037642313))) (node (node (node (lf 1286277) (lf 132507057856721) (lf 1286277) (lf 1286277)) (node (lf 100617059377319) (lf 15033573472) (lf 100617059377319) (lf 100617059377319)) (lf 106115691405487) (lf 66526426882073)) (node (node (lf 30238650343447) (lf 3178765) (lf 30238650343447) (lf 30238650343447)) (node (lf 12684992683) (lf 12214796342) (lf 12684992683) (lf 12684992683)) (lf 55530236715075) (lf 69825364451415)) (node (node (lf 10404368998033204142098) (lf 3211591) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3959840787) (lf 16107143280) (lf 3959840787) (lf 3959840787)) (lf 8560226109437932765320) (lf 13060754226330580041762)) (node (node (lf 53328528777241) (lf 15436128358) (lf 53328528777241) (lf 53328528777241)) (lf 1531963) (lf 62127843434569) (lf 15973843114)))) (node (node (node (node (lf 1204359) (lf 62129856897071) (lf 1204359) (lf 1204359)) (node (lf 1335331) (lf 12214919222) (lf 1335331) (lf 1335331)) (lf 68723839311931) (lf 8855446076609906966672)) (node (node (lf 1433735) (lf 8389492796) (lf 1433735) (lf 1433735)) (node (lf 3837174995301750308872) (lf 119856968712216) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 35738356260913) (lf 52232909905947)) (node (node (lf 6715326495144419672198) (lf 3162395) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11879702699) (lf 131954281152576) (lf 11879702699) (lf 11879702699)) (lf 98531217821735768159698950) (lf 140202699612319)) (node (node (lf 2214830101) (lf 3342687) (lf 2214830101) (lf 2214830101)) (lf 34638307581975) (lf 6241755211) (lf 468430992672604198))) (node (node (node (lf 1105927) (lf 140203907735759) (lf 1105927) (lf 1105927)) (node (lf 55528894275619) (lf 15436144742) (lf 55528894275619) (lf 55528894275619)) (lf 106115557187741) (lf 1613973)) (node (node (lf 1543675923) (lf 140754602934462) (lf 1543675923) (lf 1543675923)) (node (lf 8560118009301034123400) (lf 11275108392) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197728441) (lf 68725987057755)) (node (node (lf 3246879176145877778452) (lf 3326247) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 62125695672361) (lf 126458199326806) (lf 62125695672361) (lf 62125695672361)) (lf 1646665) (lf 53332555735073)) (node (node (lf 8117414157133615939732) (lf 1106053) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35737953558581) (lf 15906480325) (lf 57731273498665))) (node (node (node (lf 7379382255801213173892) (lf 508967238281003088) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 56628003282983) (lf 12215001142) (lf 56628003282983) (lf 56628003282983)) (lf 34638576148527) (lf 122609976533143)) (node (node (lf 29139004465171) (lf 3219847) (lf 29139004465171) (lf 29139004465171)) (node (lf 3288703019) (lf 983092) (lf 3288703019) (lf 3288703019)) (lf 5570601027) (lf 1008927827197264028)) (node (node (lf 6789122479188201341064) (lf 3162431) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 132504104607913) (lf 15033401440) (lf 132504104607913) (lf 132504104607913)) (lf 119311039013063) (lf 141302345441441)) (node (node (lf 10671579287) (lf 12885991488) (lf 10671579287) (lf 10671579287)) (lf 66524816023593) (lf 14966989007) (lf 132506789404873))) (node (node (node (lf 1679517) (lf 141303419314385) (lf 1679517) (lf 1679517)) (node (lf 127005338427555) (lf 15436226662) (lf 127005338427555) (lf 127005338427555)) (lf 106115691372703) (lf 66526426767385)) (node (node (lf 47830836371475) (lf 3293453) (lf 47830836371475) (lf 47830836371475)) (node (lf 15906250925) (lf 109963645616186) (lf 15906250925) (lf 15906250925)) (lf 11953940561512599404548) (lf 69825364418639)) (node (node (lf 120407194837147) (lf 3195211) (lf 120407194837147) (lf 120407194837147)) (node (lf 33538661834789) (lf 17046683772) (lf 33538661834789) (lf 33538661834789)) (lf 1663051) (lf 59930162520101)) (node (node (lf 87046200935750735069642768) (lf 1089656) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 2287666513556575436826) (lf 62128917192781) (lf 1941613)))) (node (node (node (node (lf 1597587) (lf 69826438291503) (lf 1597587) (lf 1597587)) (node (lf 6644080675) (lf 12886007872) (lf 6644080675) (lf 6644080675)) (lf 68723570860077) (lf 5839151171)) (node (node (lf 1695919) (lf 2089087) (lf 1695919) (lf 1695919)) (node (lf 97318121824393) (lf 131951596797976) (lf 97318121824393) (lf 97318121824393)) (lf 292768064666533936) (lf 414381199000682522)) (node (node (lf 7896026205551422750854) (lf 3178785) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11745452199) (lf 117661166649416) (lf 11745452199) (lf 11745452199)) (lf 118211393167559) (lf 8265145767599913156766)) (node (node (lf 6241361941) (lf 3342701) (lf 6241361941) (lf 6241361941)) (lf 279253966913847318) (lf 7315529805) (lf 128108608413863))) (node (node (node (lf 581639) (lf 16040911023) (lf 581639) (lf 581639)) (node (lf 55528894341157) (lf 1106040) (lf 55528894341157) (lf 55528894341157)) (lf 103916332482716) (lf 52232641470535)) (node (node (lf 1812127763) (lf 141304358904033) (lf 1812127763) (lf 1812127763)) (node (lf 1342097980676988962) (lf 11275305000) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 141300197695665) (lf 68725987057741)) (node (node (lf 88520954929301) (lf 3309867) (lf 88520954929301) (lf 88520954929301)) (node (lf 91882494582086001678942224) (lf 139652339056726) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 44535120453641) (lf 436900846807679008)) (node (node (lf 4228128799) (lf 1187973) (lf 4228128799) (lf 4228128799)) (lf 35737953558569) (lf 5436465227) (lf 66527500754985))) (node (node (node (lf 630801) (lf 508966138500743216) (lf 630801) (lf 630801)) (node (lf 56628540203047) (lf 12886089792) (lf 56628540203047) (lf 56628540203047)) (lf 69823216705567) (lf 999917878962077846)) (node (node (lf 10182836931263069331460) (lf 3293443) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 3288703013) (lf 105565330604086) (lf 3288703013) (lf 3288703013)) (lf 6644359235) (lf 69825498701915)) (node (node (lf 7969822190145161576584) (lf 3309887) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3691421747) (lf 983140) (lf 3691421747) (lf 3691421747)) (lf 128107132035269) (lf 9445746397716005126304)) (node (node (lf 14966579351) (lf 14362386518) (lf 14966579351) (lf 14966579351)) (lf 106115288719529) (lf 16040714443) (lf 131957033582792))) (node (node (node (lf 385041) (lf 9445818464107210014896) (lf 385041) (lf 385041)) (node (lf 8486285992611741450374) (lf 1187960) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 105015911309487) (lf 123709622509769)) (node (node (lf 84023517438318590189256710) (lf 3244303) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8707709976289488486564) (lf 12483067962) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 918844288368394372) (lf 123710025195727)) (node (node (lf 102815008776339) (lf 3178833) (lf 102815008776339) (lf 102815008776339)) (lf 33538661720085) (lf 1486237360290627659) (lf 486445941139456068)) (node (node (lf 123705863954589) (lf 17046741118) (lf 123705863954589) (lf 123705863954589)) (lf 270248416591036442) (lf 101553901350691461298487312) (lf 68727060930637))))))
set_option maxRecDepth 524288 in
private def p2312865 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x11141cd4d2184b21e5a68fc28d027934761da8d1b873a34661af8a529a2f07b406c813691ab26bc46a4bb5976a023268ac5010c95344e079864a9a230b9416f84a49a1f17e442b4d0d86be0e6a685c1eb089e128a676c0b1015e0f341de8ced14bd342606c83829a0f07cc39f4d05882a1282681c3cd1a030d8420a838099ff1f6c3d14cfd84e60eca67dc8ef00cd33e61f28a4e99ef11cc2654cf5856e09cc52b4bb188861022469c8d3176133ce2218cf18826132a677c50b0c8d33b652b8ceb88f21332674c4271131339e45288a70b9e1bac672c08d1046240c4ca89a6887b26b44ba443b887a01d421d4ce387be338613982b699bf20d466ec2770f49336e1ef83aa995b14ac6564cd98a5233643d18661106a20cc08a80a099b3008429487a30f5220d413e4cd7906a221266ac83114ed334e1e78cd1809604f2667c65b0aae1982666c1d103ba132a665c5df0ba6221245dc47b107222ea664c8370c0e2212663c479116d33161f2820d02bd330e3458760998314843d14cbf8cfa197265ec523197720a43d14cb98fae1e9265bc24f052532d65fb89d098530ef46144cb38a3e1972658c26b075d32be382851f0cbd32b641987a2995720444514ca98fb22202653c5010f59329612783989947116c6234be7805a009c3de8be69943093c1d74c9f8dca326264ec8131145326e2138c02993311444534c1f86760a5a000c9f500020f4c4e44bf3811a119448089a512b9000600080f3139a27d40748bf3183d25464d78950983f27544e48bf713a231ec23683df076627141278c1f0f9627a264bc50b0f2531863fb8c1585761fba5f9c02b005227241c4842713f10006074800113ea27744e48c61139a30544ea83d317ee274463d846d07be0ecc4e2824f17e6307a60ac3d3005600a40138389027a126460a4c6193ea0f4c6144bf38f7e1f545f94c118b8631825f9cbf313d9265e01680270f9e3042482c99711c702344718904992b22a4649c4a310aa1cfa648c443188d31d620e83fa98bf17e439f4c538c3a1b6c34d4c5188860eb246dc1850d61000663a8000825f0614208400193ba04bc33180e913ea19d433b8c5113ca27644fe8c9113aa324c62989bb136603a44ee865b17c2178438480a10602148c4f686d90a0207244ea80011362317c4f88611192a040448989c911b6256c5fb8464992b0d3c1cb88a3102222143d787970eca27a2649c0e918a227f433a89e50cee276433188c513e2317e5f08c5f0a46204c4f64c9193ea03a44ee8c5113fa19dc4ec86631922314e0748c529923277407489b9000226c40e4845108a6040448988db17c2196c47f85230db202344f68c8f903a228a646c4270941322e37488a89913148c32e4c878eca223a642c81319071d943c94c818a1631fe3b2879698fb1d9440987b10f2931ee23683ac98f309cc3d24c778906102a63ac66f13e931ce40f88a498e31c64637c845116531b629187a298d70ed41d64c69849e0eca633c5bf0af9319619280a098c71ba439f8c618b8a228a62fcc310cb5317637e865a98b71c1c45b4c598a46197a62bc3670731314e3318c5118a531564a08917935a245a629c9fd1846229a628c67518422792627c029004e04f2626c8a70b9e2292625c7110d5924664d7891898931fe43d88bd8988f1b944534c4591460c542324c438886229a620c6470b9a228a61fc819114530f61ab84cc98771c2c61cc841116530de20b8898986b1c3c619c58d0d6130c636c88a2985f20c445a4c2d84e60eba615c6d9114d30a60158029184f0d7c1c24c258dbe229a611c6d90cb5308633c87070cb530560f98c1513c9307e01580270525305633c865b0db21c1c60a4c1d8cf2196a60dc41507f1306641588b2982f1b243564c15914e27f2609c9e9180e27b2608c5f90aa1303e5fa89c8981b14043304c0b90262292603c765180d30263ee89f10ff227a2603c02d00561e0a602c7110cc1300e35b8898980314243c94bff91a624e415f4bfd88860eca499c9ab12652fee41487a497f31f5c41887aa97ef0d845fac02b00520e125f9c9d917e3148c5f04bef8a22191c2e7879297db1c243b04beb8a461ea25f4c8ff12e326ac4b84be78a1615325f2c61d0dda14443234be38a021ea25f0c67b0cb92f7e461867f0e0e1d825eec361083a0e025edc76b0c3e223a5ecc7650f012f4e2f18bd297af0b443fa4bd590521fd25e9c32901412f462d682f100f52f3e2d686ae979b09643ca4bcb81f603e45cb4bc9890e1c6c45e4bc7830a1ab25e2c0f307352f0e12c8398978320ac45a4bbf890a10425dec7ef0fea0bf42d6807a97770c941174bb9846208ba5dbc8430fdd2ed647e8bb380ce235e46b88f0976323440074baf8b1e1fca5d6c00f00ce23444d688ee97571f0c3c04ba7974e23ea5d4c975174f26b44bf4ba58b1a1c543554ba388b622925d0c7f9173f109c44b4b9d8bc2195c3924b9b8a4619625ccc58909d52e5e12e825f172b003c04688d5135e23f25c9c8fd01192e4627387ec971f0f8c0af4b8d821a19725c5c2730f512e2656987b915a92e1e1e68ade970b2e145998671163d2e16333866b16452e0e570866b15c52e065bf8adf079a2b0a5bfc3bd07862b1a5becb7d16be2d9c3d88b6c96fb2df45ad87b916b92df63d987c316c92dee59a8667169d2de60c3801100f5) (ReplayFast.packedGroup 6 0x38c613c83b29c5f142c3264e2d81e61932715c6c11132066439d4e2988c6389e37c88a69c4b03cc336864a9c4714b42ea85e3110138862408bd29c3f1b8c39f8e1d8b82191a254c4b709520eaa70dc7b30f2d386623b8e1782120eb270ac5b30c25384e1b38445073131960228c649c2320e424288b49c1f0d3441c88849c1b122c45b4e0b86c20d7c56e4e098916381e38d88b69c0b28fc05048fb935a23ea701c6db0c8d38064188a7a9baf2a0c53986b31bae29ec3fc8895150537e645e88b308e6233a6ebca771bf22a1c5418a7f1b0e02bc05686b3106222f445984431182297c61b8a5b0906295c31a86290786294c213835f070612841cd81231bad37e66e88df91a1937fe3eb8dd49bf32a0c53f8a7311e2028c4dd86b30cce1b9444c88950e721cec69c8c4703320ba43fc880318220c54477c067104623bc4d0c9ad134137ce04680fd1202269448a4de7888622f26dbc361070136d624183b29b47093c3cb4d918676217a6c6c0b3015a14042858db69aeb1ec43bf4d738c8a153a478c8f114fd350e3b287b71ae923c64788a669a3319ec5cd4d0d8d9229ba478ca830d66343444c8413112a1fdc68c88f11ba2361c6c288cb1ae629dc6f98a531b52296c236840b0d4e18a453986590eca14046a14d738d66226420988951b1a29ec6b98a5b1b52294a6b9c7f71ba211b420586a71ae637526c2c6c91ba134666868a871506363453d80b3016202bc359889511321fdc20988831022229422184cb1b4523c66868a871506363453d86b314ae23c405980b1015e225444c87f70826220c40888a5088611446c24ce7816602c43fb8df891e3295c5418d9111e234345438d8d1ba21b245378a7b0d66225444c841319ce346452d4ce78f12280c051845b06ce2e8c1cc831319cd34663fb8dd11b0e375443287ed0c521a9c529840b0cb60d7c47ec4431b6923c652b8d0d150e2a0c6c68a7b1b0e1acc53b8d1908a2297c4628a6f1be6225444c8a7305d2104c52b845b14b6114452f846108c6110c50180a313761d944018de7103a228404688fd11f626bc4d688f112fe019c0cc873d0e7619c42fe4de7816202bc2628a570f2a1e4c12c8501149e19841f28de69a3334640748d871bfb18a432d4d1994ae364468c839a9bf70d7c1de839a9bf320a44414df781d219826fac8bf183134366c68a7b1056361c6c68a7b15061acc45e88b30886230452f8c371afa296c241862914ae196c52980e91a1937ce3d98a729be3292c0868a569bdf007c29481170cc1350e6a187ec9bdb093c66d4deb90221fba6f4c3e50989379e0478a07022e3796067840a9bc7110c2514dab9b560e126f0c5010cb1377e05980ad140e024c2b9857509f214d26eecdb50cb532163d88c849adb19946b64ddb918a297c53f8dd9879a294a6ebc0e902b2292a6eac0b301621fdc6e9c829110137466c380b30c5202bc034806d0dae1d845418a730d66294c6c58a7b118a33a452f4dcf84da1e926e6c04b052535966c88d6514ad3586221844b1ac1372e3328dc98a1617e42a34dc78a820a5a6e2c44b1149370e1cb87989b830e6c5e5839891ff23fc0464cd58f5e33526dfc82b117136f6285864a92eb019c47789ad12ea15f266ac8850f7a33526ddc83b116536e626d857c99eb0f6c67a8a4e9b6f15b45314db581d20e6a6d9c2d1082136c63fc877e9b5f1ac43f584109b5b20ac4674dab847a293a6d3c0e90c99367630e8d4c9b2f369c5274d8794a6361c6ce8a5f1b2e1acc5418da914b611cc05880af0e86356c2654d879b3a297c6cb86b31506294c6d48a5b08e6361c05880af0126023c38f86a3112a22643fb8413099622ac3f64da9883a22626d3cce314ed36763598a831b3a29ec6d28da1113936963fc8a729b3b365c3598d9d11822a0c6d1ca5f19d2294a6ccc0b3016236626cfc483116936763598d971b3e297c5418d9d1b43109c5294d9f950602cc0588a531b3e22c4239888314b61fdc20e889a9b3f2a0c05880af0996104c6cec0b3016222746cdc7f71056220a6ccc82b1109365e6c38093011e1c9436487269a431d946904d958886364e20984c49b230ef45294d8f8fee22526c3cd8d14f6361c5418a870db21acc05980b10126023c52988a3114e226444a8ce91022110c209841d0fee297c52d8883118a102c35287229b1b2a0c3598a731b171fe444a4d8988da296a6c3c70700d201b438886d69b0b132c52f4d838bf219c439c4d8186be0e026bfc5011a8535f605780ad076a0f0c1ec8a571496043433e815e9af7043465f4d798cea35426bbc23d17b135d611e87829ae721943f64d71910635be3fb877e97d32fa40464d6d8bf21ce26b5c23d070135a608683e102bd359605780ad076a0f4c6b24d6790221fb26b2ca4b1ac704340af4d618816296a6afc0af015a0ed41ec8d5d82be292a6adc4131131356611e83849aaf109c6aac23d0711354e19d82949aa307cc39d4d4f907622d26a6c0f30c91352e0af8d4981d219226a3c33b10b1351640888809a8720443c94d4183d21cfa67ac0b1015a0ed41e38cf49a7f09e43d64d3d84f21ea269dc0b1015a1ebc3e582b9149d34e637288a29a6f0d9c1cd4d358bf2217a699c50b0f2d34c605880ad04e60aba697c3df055d34b640887949a5713cc3bf4d2989de140c2a64d278c3e234a692c0f31a47)) (q (ReplayFast.packedGroup 6 0x19a45504eed806200d431c4e79959e2b2c3338ad6948f011c02287ac9487223c3cb8a3f8c860e7251dc7ed144e203a51bc23d17b928ce35186d1144e01ea50dca1b112928be1b083c91ad528ae2c784ea944f1fb417887f4944707cc1ea84a4943f0d9c22283bf1785286e57e86b715f5285e11d8bd894270d7c776402393e6008a507c9df1425282e4eb8a0e940f273c5054a0593f6281a4f1c9e7140926ce4fb89b2935f27fc4d749ad93b626b24d5c9cb135526964e189a4933727bc4cd499993d626624cac9c7132926364e9898c9313278c4c440a1937e02824c3c9bf130d26164de8984808300bc0204037936a00da4b0c02512c126de0198e7880b300bc02c4055805e015202bc02f00ad013e052804e809b02940264051814a0142027c039009d013601c804c80a300e402840a1936e028200dc01b0141006600c80a0802f005c05040239476008a509ca270045283e50f80229417285c0114a079486008a502ca2f004526ce51f8022935f291c01149ad9446008a4d5ca13004526965058022933728dc01149999466008a4caca0f0045263650d8022931328ac0114987940e008a4c2ca050045025e04b8022812b02540114047808e008a022c045004501060208022806f00dc01149619366008a04cc0990045010e021802280cf2584033400f92c2003a49bc961126d23b64b088ec811b265404648df932a237a47ac9a511e923864d288e091bb269446e497b934a25ea4b4c9a512d123ae4d288ea8edf26ac3b748d993562362495c9ab1255244e4d58912921726ac48548e9935623a24bbc9af1335255e4d7898c929326bc4bb493b935e24ea494c9af125124264d78908920326b44804939935a255a497c9ad1271243e4d6892e920726b4487476f93321dba313c9870c4d24064c2862691f32624313437192920dc2046c903011923d6480808c80cf23e403348f391e6019a470c8f500cd003e470800e91bf237c00748dd91ba003a46cc8d9001d34561e38d149c5f19ac7174cd9803633625e5c03b17952e5e01e8b969c47011c7114def803637ba468c02b11a1386e3b28e1a9a2f0f2c68b4e21808e388270cc3e11c3135de3db8d769177230445d4ced876a33b24cbc671132d2f9e3358be681ff00ec07f434181520d0219fc0a9067d0d0e054834283eb029c0fa41f9814e07e20fbc0a703ed036e01480da81bb00a406e433d81520cf2122c02b048909060158240848700ac12141018076040207ec03b01f9098e01e826284c300f41304265807a0992133c03d04cd144e01f85128a2f00fc28b4515807e145227ac02d09e913de01684f68bf702ac2fd404f804e013a026c0270099037e01480de8bff02ac2ff45fd815617f2028c02700a139e61768e789c2b02cc70a46198166186229ac0470a6914b6023852c8a63011c2984533808e14ca297c0470a5d016602080588c3702cc30d46138166184a30bc0b30c2d1856059861481cf00c4073435b81620d6a1acc0b106b1083e057820e842b02bc10a40558082015202bc04100ad0846057821097a7011c5e94b9d83be2e7208bc043022d04660218118823b010c08e411b8086046a13ec04504f9047e021811e86bb02c41ae424d80660932109c0af04250a06022828084ff011413f44ff806a13fa125c0330495092601982489c9f02bc7274d158cde03cc1cf839b049e223468a87aa91a31d943b5876d001e090c46889ad124d3bbe3378d4c9ddb222c1b482410f013bae0f983cb09413ba603c84409dcf014c0af4ee58baa1e8a771c52b0f593b862c687ec9dbf081c2674edd8bca175c4424edb90fe17644434ed9994a1e9276bc58d0d553b562c6883d0fd93a462c68e909da7014c2b94ed18b1a179a767c44311493b361dd8bc49d9711844524ec980a605825f1c24f17c539ee1278e7a9d8f076c2054ec581aa04da761c80b101a01ea760c19f113123ee47d808c9d7f160c3f64ebd8a16390275dc2e707013ae62a7855109a613da75bc6c11d6b10bc44c4eb3862a0c4c1cc4eb188c63abe37588a69d5b036421783829d570d7c1de8ea9885e2264753c19f070523de033899511ed3a963778ea38c3a191a750c87f0b662212738c35f01e639c274fc24f01d20e7274ec7f910ad37de6fb839c9d3713743c94e998416132a74bc5011cae228a74ac6fd0cb13a4e2918cfe91ab23540074e918d661aaa747c2cf06553a3619e88d780ce235c4a14e8b8eca1e4c44784dd0a253a2635f84d71d0f019c27a88f312cf26ac4b34e85860e0c141cc4e83859e1022740c413081139fe4098d3892cb26bc4b24e7d873a22343254e7b9022228432685010f4d39e6115824a9cef171442f4e75845a1022739c5010f4539c61dd839c9cdf392c2624e6d877a0e72735c83b117939a640888bc9ccf20443d14e6584ba1db43ca4e638c161d6a5d3cba70119398636f88a29cbf0b442044e5d89da1e0a72dc231070139661968413098d395e36c86589cab1c4445e4e53849e0aba728c6b71b15393e0e781a30421390672087929c9b17a42b64e4b8826225a724c7f9112d391e38286589c8b1adc44a4e438b1613aa720c8890c9538fe462861111092ef62088409034e2ef271ec33d1c77023447d894092db26b44b64e398f021e1c3b384f49c6f09cc1d54d478f8e351a71ac36708b60fea719c44b15bd) (ReplayFast.packedGroup 6 0x2ac280fc2bf07fd3fe63748ff893f727ec56c501d95aa204c569501b8fae31b280cc5230f59405e3b4876711a927ee4fd8b56a02b02fc0805013865a1332808c7370aa1403e11682d2984703a4611500d882a3baa805cb1d088a2bca804c5011975401e0868c898d063222802c2790a563fd2801c0a501520a5a800cc1507f13ffe184831305213ff61878bb489b313644474ffb8d5a058c1fd4f7187363acc7b880fe9ff3304439c4ff1858e1fba7d7c4151f0307ac25049fb86c23e043478a41150227e455f8b7716e60f440c78b61047a1f2c7f3841b083227ec36c86eb0dd21b9459e8ff111423f345b48d19165a3c845518fbf0cfa37745784f2190221f2c7a3804b06120a4c5c9824f17661eb427985f30a02152a4fdcb7307a22d8411e83610f960e147f384190836104c5bb818f16362a0c4fc89fb1502290445388a31e4a110c22f845d10222bc47e78b691f5e16f460885cd1ff23c8459e86671fc619340f2812309920f845514f219a323efc5968aa31e2e3c827fccb9d049e09e413d8291065a3fd47fbc1d509953fd600d801700892e761d98b9d0f593ebe5c9808d1766269c41187fb0bee1e1c42f85a1065a3ebc39e4ff380960a527f8c7cb167a27e45408a41114a2e8c22e8af1172623ec4718bb3128225cc7df8feb06822a8c7a38b2d1d1634645b44fef849e0a427f6c04b0aa1063e1e88a811482112c45288a70b9e1bac0c74feb8ff63fa62fb88569f9b08f43b28d77103e3f320c7c361089610540c74fe7847a36da7f2c23d0f0d3f8e4fc8a810e761cfc2ce806713261b120c7c38307f6127c77584a10172063c19780db121623fa7f0c76b1fbf1db45ca4fdd8a463f6e3eb8cba9fb3166c3a04fd787a23e961b08fa49fab1ad45d94fd390262e8a7e8c5f90ce61ce27e4c10d02b53e065ab8f8115b13f0631288d89f23112c4534f8196ee3e4455f8b7316c23f2411e83d106c21f2c1c0841908360e140698bf7145e229c451844308be11741f98811169629045408b1b1f023f04444869b0d421ad42e48bb49f831e043c187f709da1fb431c85771f813f3e11e87651aee323c7e6c7831726168c5d94f81950229041e883610702104c5fb86630cfa19ec5518b2d00963d1c19684cb03ca318c39f873b172623ec2f98f809f972024033899e9f931b7c5a5451789a6145a7e3ca75146a2ed27e2c341052d3f0e3ea8b249f831acc34e4fbf8cfa3ef6086865a9f77188c4474fb983ea1d027dbc25704a62e527dac5e911053ece35a8fb18be61ce27d7c1e509953eb668c8bf118da17940ef87229f570cec24f4fa987c23e9e08683ac9f4b10647d1c23907013e0648486b90e6e2ecc09d82391f013e8614b82950432099a7cfc33b144505a6312862302d22e527cec32f17693e6e19d83c9093d3e6622d839a9efb0f445fb88a70896117422f88a31112199c32386491ef200fc26f878d0b9a3df447f82330edd3e5e2ea86129f233e445b04f95866221727c8cf5916962d5c56c8b7313f22cf455f8b770c3a199c11e8a2f1f213e4e22f845d17693e4632386491efa229a7c7c0db11ba24327c6c8d706813e2e3fb8d769f131ebc3c04f8781d20eb27c2c16b17593e0e48588f29efb07247bc803f08ba228c2e688f511f624344928f810d361cec0b38f7c9f030d8435c86b519f610641c38db7016e0f3c06d4f7f8bf2153a7bec3f303ea0f3c6db4f7b817e1a825f4c03f08ba228c2e68be90a293de605580a70e7d25ee48e897b0af93dde3b2883b160129ae535801b002e00644c44f7586c2223a7b1cf6302d93dce0de80bf031e05b22e3c7650ed2171a7b8c91311fd3dbe0fa8f6d91c224922e3c03f0b8e3dae28a800f12e53da656686db15953d9e48f81f49ecb1a643b3857c9ec724645c94f618c3a19227afcf5f07ae0f345534f5f955a0f445634f5d9eba0f141e88ac29ebb2a9c1de8aa8945f10545174f599eb23d6c5a086ef16653d6e36f86e516613d665ac8b3f0db62d327abc2c50fe13d565aa86b716913d4e38c871b00353d462eb85e10ae53d3e2228417093d3d361688bbc9e9717dc2f88bb49e932ad43388aae9e8f0f6c02582969e8b2d8c3e58ac09e8707541084f4186460c9c1174f3f84ee1eb279ec2d11d861fba79dcec30fd93ce604f85dd0fea289c1694f378fae1e8a79ac5e10bba13aa799c0470086197208ec1df02393cc65478f25151918662eb86189e5f07cc39e4f278bc214d2719ce331e4d3cb6225845b15bd38ce4538f251c653cae0ed81869e53024c04787249e4f2bd464c8adc9e4b116c4534f238bf23c86025854e9a432d8c5608b6b1a422bca78fc5e510921c8604d87248e3b1c8404e871c9e3b026404a87249e37219443687ec9e33077c08c4f179e2e3c64338867715313c66591867515253c5e5aa8aa10ce62caa78ac4fd0ad93bfe27c856c9de33bfc7784f138f8e1f445af4f11815a0162787cabd160a2b5c51b8b5e9e1b2d3c33a8a9a9e172d3c35b8b429e13007418f82d300d6005a783cae9146e2b0a781ca9701e62b9277fceff166619bc54c4a1b94363c0c44a4a339b0e1b3c5194f0582260eb2781c897083a2b3c35b8acc9e030bac3f74eff8cce19d454a4efd93c6199c5074efb93121adc4f14ef989ce13ec51d4ef79b52225477ac7f915a13bce3d287ad0ab61f92778cb551676))) (q (q (ReplayFast.packedGroup 6 0x2cb468c8b690f7e3a2c5b045178096153c28b85509eff00fc01c8f7f1441430622d90bf84b2315a85ec0db070942ee1b090ba9bbb1b9436c8361157e2a8c59e83d11f7e19f46ee8af0a097412c1ff50b9a15e42e42ce8bb2a177106c75350b9914242bc42b90b78b4a2eca85ac5010a9d426620a83faa05f08cc1c25021857e08841494d0986c2106c6844a1b8156029c3a049fb93f6408456d902f159e2b3436f88a70896117422f84431e4a2b0c56b86b714a228444e483ef143622641748421213219d48525099958e294450889c9159e426454550b3857e1002858c41f112e0b741fc4f9590363e52857c45f08ba2e4a856c5ed0a0e153a855c73b0e7207d42cf8f6ca14f30442e6854ea13b201450b4f9986ce3e62849c475211940be8108ad713f60fbc56d8a5114222724567902f0cea424c79288a71c562b0c22f845d08962b1c85286b30d7e427456d88a31022229c2218acf0b7a318c64785cd103207945698ad5214e104c44b87f70fde0bbc21f81a70d5a42ac392809b03be38c416950ab8e26423413d8b9ca14f294c4e584cb069e0d5484690a7159619340748e3105a61fbc5ea8ec30b1e05dc04a90a981c606da853c713022a1aac3568e310b1e060404a50a5914e117422f8899112a1ce47fc841f2147167c5da5093954e1a3c5288a1113921b6437586e90dca2b2c84986bf0d82428445290a3172624645d9841f112e0b741fc83fd06de05ba851c3db103e428c56987d51a322b22850ca511422272422e909da1422e4a849c6e515961ba437586d9154e0f6c5288a111392226444a841f0842425484e88a52126428e184881f06262b4c14a8d1900962b2284ec6e90dd6294450889c908ba424e5c98bb310062b42817ca8b15ae294450889c9159e424c35f86c1213a3c944538ac30886117c22e844b158e0f847d38e79205e42865d9909f883e225c4028ad0a13b1b643728acb0cfa3efc5618f5d06ce377622d8ddca13703a432d509395162b5c5288a1113922b3c44c8895186e107c2108ac721263c944538ac30886117c22e909987c23ee484bcfa71cf142563e58ad0a1272a2c5288a1113922a9c36c86eb0dca2b2c7df8ac31eba0d9c22d8ba3212619c45648d1917862b4a849ceb31f7142462d38612a11b294c00b801b003226aa7dccff911f6412448f859f1f71421e3338b3ea04340844fd908d210e0f444fd9021211f3d546d45087a04227ec843908d956a422e83e8ab2a10f27ec843906aa1130fec34988a6a10f408484289fa9ecf3de47fc873b11f6065c7b35085a0fa420e20e8fe7168541f635b8da8a0434084560907d21030f445ba507f838602fc0b7507da04227ec83a8ac0a0f707240df813a8a9317b42838548a0f307343718b92a0ef1d943db8782a06f071481b5075883a3f9c5b15073861a0afa810c9fb20422ad483583d116a941c61b0841d1b52225c2d28fa51d5a41b636188e1132141ae20e8fe7169d41a62d286c313263e94033502193f64084834906b20da229a837c019132941b655e905d9eba0f4c82e8a88a0d7229c37486eb1d6e28344e28a4d1ffb10746d488970d7e0d846db83f9114a0b9c7fe50698e560ee41e883cf2086229a829ca7f1f7e3e9c389870f08ea3812826c0191365410e577904d15411cae395868f2086414c833c9f5189f30a44e6472b8d1e410c4538da90db21b94395872f20a6313c4ee8fbf13813e0e7c180daa0a70d8420e8da91d6e0fec45386bf0dd640da810c9fb20a6408455e4fb18d7e3ec2832c21b05b20afa810c45b1552110c3478ec5076a0f4c544902108b6112c22e845f20c710746d488970d7e3adc5548a8920ba28344e28a4d205e2ecc4028ab6a0c3173482fc64d0c8e030c07e505d8db21b947df8ab09d8b116c5548a0d138a2934225845d08be110c1b0841d20ba19d46d48eb7112e36dc1c186bf05ce03547628bb311c233ec47b88a317262474497899d103205bc40383ff046e0afa82ecaad141a27145268a8907c24174810c6672041417620e8da91d6e225c6db86bf05ce412282dc7f917b1415605b86210c9141265d990491725414e4fd902b079e0f441da905520a5416600480daa0af0d54443505588b62bbc550904d08962c6453e8a3d13ea117422f8443083a0fbc6d48eb7112e1afc3fb8fa7167619945958b5f100a1fe45d98b6d1726228c647881116ce1f5c43f87a50fde0c641aa827905a5414e4fd902b20830f441e79040a0a324845c981f5209f17b439f504188b62bbc550904d14fa28f44fa844b08ba117c20e8e2b205e36a444b86bf20822eca826c6d90dca3efc59d504b84660afa824c6e91ff2304435f8f6f0e7d40560148027000204e2762c45d08b6117c1b086e90dca1cbc47a8b93189e247448a8bb305ba0ffc0b790151d89411e086815ca08b304439e502ba056410e20e8fe714e140ae1b08bf50d1e40aa820c80516bd40ae6d486bf1d6e117422f8361083a36dc7d29037046623dc81583fea073112c22e845f207140fe6db8fa5207b08cc5d6503b8c4202fc32450399f4a2ecc5c986e9205d40de1b08fa50706238405c891d02dd40d67d28bb2a06700240068626a05f24848178b92a0631ba4817cc1103ea1cfa816c1bf0e7540ae49f82bea0530aec6f54c418dee3102813c5cd0c8d409637b8c8ea047200c5d650219f4e) (ReplayFast.packedGroup 6 0x207c5c988fb12ee250484b909f1f7e2a2a84fc7d50ce20f6c0258f47052a1e442a6854f0b361cb444c8895083e1df44035093871612545288a1115a6427c8498a8aa13f1f541ed804b213e43ae18483130529427e47d88ff128224cc84b8fa09f532b5c55388a51f522b0c7ae8c5704b234645694fa9902219ec32c865b0a36147c08981151356423413a834f08ea0b341954f8d90222292762c8a719b3212c24a8ad714a228444e48acf154e117c22d845d15863b1436c86e90dca228485788fb11fe2b2c494894112663e347d48a8b07b619d466c8ac90096425c7a38fa1052a439484f8765048a107c850c2e7112d427e02587930a0214143308fb701d20dbc09c80bd111d425e1a082e3212b107c44b4cd99f1a3364569867b0cb214043c9876515a1336652987d719b13e365298aa70f5e1f543df8ac915a633662918cd91a7a198408989aa9d8b117422f849515ae294450889c9159e2a9c76286711c563ec47c686711c563ec4451845f21924282762caa7212a228c22d8ac308ba117c221849515ae294450889c9159e3b141da83db1516425c71590a50d7e3e3684f90489d8b2b2422d8ac308ba117c221884b092a2b5c5288a11159e3e3454583e11d8a207447d88ff11ca2504489804f21d60a5414982df068143ae5458ac3049e1e441d8810d1cf2417c5654ec595162b2422d8ac3109629445088ad321de1f5c4088a53139616f43d282791d893e365288a11139219d471590a50d7e3e3440e909f1f253e364e48a51142219d471590a50d7e204422e884b15a61f5c8778c630b9a43ac63687a51596093c326812905260b7c7c650ef88ba117c67250ed9352208a875c6751022318c2e68c6d0f4a2b2c127864d02520a5284acaa7212a2b5a874c3d503e6128a873d07515b1424e08690930a561982849c3e11f4e11dc8494fa98886116c7d48ac2a1cb1db41298794a1c7139c870c5a909fd43564b28bb3047638e283ac18f158243545ba83d120e9437e2858546a1bb23a447950db83e6036a86cc73903821d0286bc5f70b46215a86ac18f16ed434e2819062a1a307c40cf873aa19f41547c7508f816e03fa845cfd5172542163b28b6aa1070c1c14a506b8b423f9281bc8f7127e10741b09036a0970cf442f503797ba40dc82550638c3e191a830c3371002216282ec02900560e1a829cfbf14c93d2e0558f4aa08323dc11e9039933a201a81acf79219a1cfa815c8890f053ff620e8da91d6e225c35f880519f53f8e0ae815f0356084a7eac3cf1a1240d27cdc4151f353db60f48bb49bbb175430b472ba19e1aaa0c7cddd031e2d54395907d16913a2e48580da8e57063c6d48ddd157a063c4fd88cb0e560ee45aa83cf2086228c40888a715de2a841da88c7083a1afc360905316763a2c3328b2b16be29f451e8a7f13ee27d444b87f7100a2ecc85785bd191e2d9c3eb87a50fde08b4762c27b1c323fd2745cddd031e2af439583b9079e2d548219041114d1cae5aa8abd0e56423a6eec18f1bba2ad41e8906a9bbb37744fd818f119612541e8905d07a60ef47ae83b5114e117422f844315123e9c558866720c537760c78ddd211628344e28a4d0d1e3b144538c4d0dd63adc7fe4ddd831e377436f90830e5740ac3954ddd914e40ac84245f18be215f26b6c5011af5334e39d8739037a07d42fb8f6c996f19942fc8d6d03361cfa0c7c18f16ad2e760258cd30276035408045978d36165c350418f831e2dca3c6c57d0d41063e0c78f2513f6290454089f9157e232c578878d15460f8465b8fbf167a199c81c8b9c996f2a8c7928af1157e229c22190d115463c9457888a708861a3c5ce8fa716792e761e88a811482229c225845d08be228c79286671fae37747f181f5123e240c83088fa8f1b2afc1e889f9150229040c788a708ba117c7eb8d09173a32dc5a58e8b165a1e3459e8d1916d23f3e5b08f218f7e3f3a745c6751146229c3ea804b1f663a2a65bcabf07a219d46848fd713f22a0452088a708ba117c45183610d1e3f8c65b8b3d16c208f43e58fcf070a2da40988d191e422cb265bcabf07a219d46848fd70d1e3f8c4fc8a811482228c40888a708ba117c1b08b61047a1f2c7e7838516d204c409182930c9a093c6534b9d957e0f4433a8d091fae063c7928af113f22a0452088a31022229c22e845f08860d8465b8b4b173a318c39d8fd5215d3c868538f20996f2afc1e886751a123f5c0c78f2515e2228c40888a708ba117c22183610d1e3f8c5cec3d113f22a045208b61047a1f2c7e7838516d204c465b8b9ca1a33e9c38e50cf83b61aba81cc3d1114e112c22e845f1bba40e435a873b1ff243360fa88f51249432e39f859d0e7543263ea804b214d431e13d87ac9efb03b446a861f111e137c3234be98aee1fb23c6c6751ef2229c22f88a306c2187444786471efa1d9c3c68be8a18b1e8c5ad4f67834a03340734e8ba14e3e4a6eec8a70896117422f8361083642ec7b38382831f063c5b94bf78cf6196a0c7c6e50dd21bac36c89fb1bba0f4c5fb8d0914822a0455f88c7167a3f5c425818f114a3a2c5b48d19165a2d8411e8f209d172afc5408a410dd21bac3df8fcd16c1063e55f8fd7031e2a0452086e90dd61174046894706823a2c3ea8f47218708f45b04e8b95021bac3748a4108ba23fc4b888a10dca2cf455f86d906c2)) (q (ReplayFast.packedGroup 6 0x106452089f916c208f43e583852006034c58d8597118a03547e490370de642bc7c990170f02168c3c14fc98eb218e42f4861109da2cb4790c6771fd90fc65408b9d048a0fc41e891008b2f2bc458d8aa3118a446a1f9c35511050fc652089f907e2228c1f9841908360f441b08f211f9242bc7c989090b2e189431180db205e23527e4c3d10b921a8434e88890d662d8411e838501a644b2790c3f11e42106422e845f0836238c4d488a310963f3c4114f2191460f44225845d08b60d8440e85cd1e422d8411e838501a62bc458d8b3d1f922a8a861cb3d21662a8a790c41906c20f4481b8b61047a1f2c1c280d3226644bc05b864e87e3228c1f883f30832106c22e845f10960d8479090c3215e3e4c47189a90b2e2224312862311aa08cc1138fb71045430e45183f30b921a8434e88890d66430c069837f22593c8620c841b07a2112c22e845b08be0d8486180d301aa0dfc5b08f212267212c81b8b610f9644bc44790170ed224c44a1913184ce0d04148512f9112397431c50c387a20d848618384a25b18e42768b610f961e0a81bc6c916952e765ce8f0f206d44ae83283f8a24b1f0c55b421f843e090a81bcabb083a225c3fc8ab6a0531f1c80fc7f910bd3c3e5ce8f0f224a449c20e836107a21f446d4889719b20e0488f87f70ffe08cc80f83f92052229280fd0bb06c2107482e88a1224233ec81b892f0d26407a834cda9083a225c2d283d121763e4c3799068a253169481cc8f720713c3e5ce9125114e3c3c1e89127883a39245af50ef8d9218e2787c3ef21de3c3a7e4c20d1f9143be51b88a314e243ba892c41d16da0f447f38b5ca1df20644098fa506c22fd422e845b083a1f446d4889721761ffc42888f31f2624cc01c8fa089bf137c469508b8d761af47c9416b82d6059c06d4fc987c23f22810c61d0cd6191c451850b0a0e43ba809c20d0eb924162aa84e509fd1bee48286fa9fab13a42ed852c973b2e7455f4d738e121c147fa4b9da042404c788908b06c2091424a8b6f16e62cb45ce83d10db235cc5518fd5041a2cf434090b30eba1d8457885b108b60e6c30a80e90baa197a891c039007a28c411e8292a24302ac054885ca23f1174878511da00608f4538511b841a0f842645119a02e223a6c3d119015e02cc6c38762a16708343408d68a027404c810d10916de42cc58d5013a0262dbc5b986d92042091288cc0af01661d8288bc03f0076192a88ac8e5009d444e2cd8f92a223013c887c29721ff0a4c1828340a02714dc845824516de29045408b7307a21f444538f251146110c22f845d15e2204c40c88ff172623a449990ff1546013c10683e120263e8287dc5fb00ce260a845c24521f6422c464510d8d023ef2881c66b20bd42ce2259106a1173c441b0849514822a045b98b6f165a0f447d28b9d1ae62a8c1068fd5167a1a046b48af108b60e6c62b8ba304a231340e58313011a3dc449f80bf21653f56551820d0db21bbc5a586870d921aac3ad858d0b0e18526b9c3d11f4a1f444fc8a8114821ca402586771a1235cc59e8fd52206229440d908aa21724940fc508b80961b6433c86590cb61404074854f027617d40e0908a9fab30442e5854e9ae734240258fa50df21bdc88188a5103623d45c989251faa07e42fa8d730275440e4508f930bea215c2d18fec973b2cb45b78b7313f22a0452084951e221ca44538f251146117c22e8af11022204c40c88f5172624544928b9d154608341f09103167a1a046b1510396d22a0422e8a4108be23d448a8b2d16e619ac82f8f7d8a021f943d14b9d8fa20f441b0804b0cee34247ea81f90bea04ec5ce854f1efa190c119888f044a0a4a87dc245220643ec464510987a20f2458c5107882a3eaa87ecb151a322c3287dc6d916e62dbc810c3d10fa243ec62688a51022204c40d8b6921fa2a8c3459021167a148c3d6865f049e043462b8af0a0433f5c1e88a8114821b6429b83610df21bbc47f8b93169623a449d804f0d921ab45b08163047a408420050fd8db243f468c8b3ca1fb0f443e889f9150229041b086f921fa2e4a87dc6d908b62bc487d8aa30d16441c7de8b3ca20f116c5788aa307c21a2c10688a108861f441e886d90dde2d2c364875b16c217a47f3885d08260cb426250fb9fae1f441e889f9150229041b08d09220e2da487d85cb190a2d82883c3d11a123f5c3e889f9150229041b0910721f742bc87d8f92a20f1b6437b8b3d220b19fc5cd5103914e112c58d88a308ba116c22f84430a6e29045408b7316de2bc41e887d11026206485788ff11d224cc87f8aa3009e08341f08fa1065a131420991019fce2d8287fc7d107a227e45408a4106c243f67ea90fb96c208f43fd83850f02035480b50f99f222b1a87bc6650a1643d63c990f39112191a28bc6730a2d43c640d88a4a1cf336484b8cfb213f1afc3ff8894a12f1b0421088989edb17e43398fd11f621cfc3608f6ca127259c4794fa9866e217a762ce2b1f6233ea66cc41f13f7200444b4245a1ce41d456d8a51142227245678aa713f62b5c46588c7092a212c66c8ec50db21bac37486e515963ea45648671114a424c5618f5d06ce0e6c62b8eb3216203a41288b9311f6250484b865b0cc21404122867d1515091649487d500963d1c075854d048a13bc46a50938dca2b2c37486eb0db212545288a112126) (q (ReplayFast.packedGroup 6 0x27ac1de8ffd125e0e041fc88a51d66419226fc4df238e472c239847b08fa02840098f38a39700440098015238e137c45a88c31182008c8e587170e2a02848ea82cf08221aa43fa51d58022004c00a8a0513a600540098011135627ac8e9c41d1c91472e0088013002a472c50251d19ab6102a8e7c2cf0141471e26f91c6895712ac3ae502d8dce40b28e6c0fb0c91471e0098011002a26fc038806f00e622f4459847308fa230c4608b79140a008c4f58d8b0d661ab477d44df89be272a8bbc8e112a610c226fc015002600448bb847d09be283c899871b116e230450280231076471c8e5cefb2393362c4f551c7802a004c00891c71b5226346d7c1831b5d471e04e80150d661ab40eb8eed0cc219ec29744df939e45dc8e384dea1571c5c355495d83061ab226fc63b002a004c00889b308fa06e424a91c91386137c45b86d90e1a1c5c77e8a050022005400989e7137a009477d8e2b1132225417490aa89bf080431d83bd06be11f444f8031005e005400980111186230445589e71dfa2814011895d0c92191c07480f902ae078c1f28163132a137c4c6818313123bec34d44df937a26d4012841d1b6e223c873823309bd257610083bd06be06e424a8031005e005400980110db61b8c4c4895d01d2055c0f183e5030626544e98a3713d525764de89b5004a41a44ae839aa3930054009801113660ef41af847d0372227c24a89bd136a009433780f320d20e6c8e488b7118623044f38a0500463534371895d91ea23ec4ae90e708cd472636c8eeea38f273c40891770372471c23e80150026004445b88c1004620ec4cd91c913d5471e00a801300221c5c38d91c6a3931ec444689b5002a004c01280111186279c50289b30ff226ac1de8d8b10ae1b048a088591d0a3d2a8bbc84322ed471e4c4861d13bd471600a801300221acc3558efa9f5f11247d74eaf88be3aba645c8191915470e2518199093d4706341865aa2d71d948b551bf903246f637488a2a3770ccc7598858a373118c5c951b78dee30fa8dac27123670d2c19551b1908e02828d7c41d112d46b62fc8740a35709bc23a83b0a3531fa420651a7847e108c1c051a59766468e5c991a188c23acc45251999ff2228c45389bd136a009445083151c56466439d513b937a005400980250022204441488a51146266c230913b0f66320a8cfc58d0141467616787eea33711441cc5199837e2ed28cbc479185d465610684cca30f00bc0199186a32718442ba51918f96463e11e8780a31b1c34050518b81d207940ab518983ca12828c3c357057146163b3876911a5460e038802f00660ad415c831906b946064cd8d43132945fe018802f208d45f60118539133545ee0b0815d03a2084a8bcc035005e01cc6eec5711bba15d28bbc841014145d63cb80f11f6d45ce3fc8022a2e31774357516f806200bc100810902ad45b642188b4a2d720ec4f7516983aa084a8b3c805085222727b5c88f0c9619241b2836309a6172c7b5516584b21dac1ce80f911b1458e2878511172945860be86aea2bf18442b9515d89ca14d28adc6690dc638b28acc0f31549455e20582ef082145560e7875aa2a70cec3e8885ca1ab17ec86a8980a2a310ac0f684a4a1f7225c44a842b0852167487d514f8f0245364458380a29707541075149890610228a3c59509e945165378019002e278a4bac88f0d361a7c27086f30b3225d28a1c6ad0d6206d42d5807aa28310b44028896a27f1da41b1888e8a731d943d888130a721e4a89dc03f227d14e640988a30b9614e401f88a5227607343d887650ff2448442b88fb11c625fc4b9877f0b96134c2cd85130dca17ea89fcbb3225d44f633c86588a73204c3d887650ff2215c29c877ea2770c4463e5139911e0e6c1cc876b01d603bc5cb5137883a0e0a89ac719108a22f2899c8c318b5045e0eb8116a25f172c896c1cd172541a61cd83110739417630f85030c9540de06a836507054086029857087e31acc36c875880b30fc420e8b9d048a0164834884b20413f2600c801b008501665ce824507de0fc47e4843b118a107422d84431b0e40dc7f3805915dd40de5ce824507de0fc47e4843b118a361c20e845b08862ba402cd03700b2417281bc3ef07e23f2421d8b9d206e091288dc20d02c141c63798c8e9f930fc420e8b9d109609147e4902120d31a1c82ecaa115363f9e1e88fe6a04310741b08729079e1a1433c8a3720ba3e945af8a3114e22c9459a9069204241c27e4c3f1083a112c7e491091fce2c4a7e4c3f1083a112c22d8443173a09144628fc9206f23146c3841d06c21ca409083cf00aa444c51b905d1f4a2d7c5188a71206e2c92889c121118a361c20e86111b52225c35987f70eb21d8c77686d904160814451881111060d3c1aa807b09fa3c5431c85e1002e039a7e4cfc91fce0ed41e884c9041a2a82880c6770cda2cea81bc67720d2228c6d490712192422a1f8cb9d109609141f88b731fae0f443438aa31a1227e45408a410cc6112c22e845b08be1a1433c8b2d167a1f5402590370a16141c47f808d1266251c1a08fa0a06f153c2a68c112225016610683e1099a0bd421f81b503621d8c0b0861100b1400e30787629f9f08341f081609f932c4c574911b15350fc61f88b728b2f032c07343f1973a09141f883d122021b641e8844b08b6110c1b084130836) (ReplayFast.packedGroup 6 0x5c44eb83b7137a26d422284150872198c34489db094207c40f58db70706315c1cd849f016e0a14145c28b1d0a036c483890d11f623ac02690ac887305c4038806f07de10e44eb8415139e111491689df12ea46244e1520582e2275c4e783b7002a004c00884a11a0a104c902516980de00c4017867d02b245a432d522d92ea270c0b889d7006a00c400a8013002219f431c922ba3e62812914c7d90f49489e6268f70a44b0d7c1db8d22a447437402652219256090a90fc5cb0f2548761af83b7073546c642291b0a4370c7c3f752198d02196a90bc93304c5485616787f4977f0b3c5df52138d661d728c4c3b7006200bc903918902b14846213849ea41f0d7c1db844f01f60e6a81ec23920794836385920b917e22ca145c32d049e00bc01987af05160acc4e352098dee141c3234d05876e11146825207939e18ec1af817113ae0edc00a8013002203a408f81d707360774222920588162632901c76711b1464e01a802f0fba464a900c975138605c44eb8015002600448ffc68723fb281477691f38d6633a24bac015002600444d9897513ce47cc35991fb13be19bc4e7897513ce47cc3598011002a004c0b889d7076e0d7c4d98a0523f6277c0798427206e0e04756839b20d20e7422782190d6647ec4ef89bd136a00d401880250c721a144f589db047e1f2482e88d511b22e4c479850723d547ee01a80310cf218e28fcc8a7189a1bea8fbc2cf082147d62138a04a3e70054009801102e2275c8e3cce9140925d60088013002a25d450250a38db63bba4bac015002600444d989cf02e2275c0f9872906be0edc4de89b500e201bc01284271d5a11041c08eeb1a22110c222844d089e2634204840b12ea1afc77d8bb3030647d45c9497583e619d44de89b5004a35e444e87410b86428a26fc6e3209d05c64fb89cb139e137c4ff91c7002a004c0088171132a25d44f551e788161ab420991dd8d6622624bac9752395476e2e486a092eb08f43e583bd06be0fbc24a89bd004a45041c28381085e46945d98cfb11e6250c48b896723ae25d406a816d23ce22248c887830ff2135c27a8f471d0a0d028ebc4630736072c45351a590063f9489dc5a1112925d61de823d06be0e04217838507de245c8d2897521df02e40b64975877a4504012835f070210bc4de8895100623cc4858d8b13e60054009801122761fdc2098385092a26d401a803121de279c06d80bd016e25d41cd90691312110c7dc87ed0816198c3538638a1df270c4de80350062005400980250022036c34380bd12ea43bc4c451a593860ef411e835f0f960e042178413070a450424a89bd136a00c4017802523ba224c8c88fe50ed21d9c2d088d3176602dc1cd9069088641245c984090816279c2de82cf041a1a1c05081d702b105c64e783bd238e0fbc26f89ff092a26f44da80350062009414191cb234a1acc8eb89db23b6279c35f86c10d6e19c431c89eb0f9245047588cfb122e05c48f989c3209219f42308c4713bd47ce4de89e70d82009435f89eb2282019c4798cfb17661acc01a80310c721adc4ed81210d1a18ec8f391f30012003447c51f386be26f44da802523ee02f446c84d709ba151c2a685ed024a47ca8fbc88912621adc1af89bd136a0e0c449877f09de2404075839d20d204dc5c982630e5e323a8f3c35f136a0094447913f0ece234c07580d50191476e8d284df13fe472c4e791db23ce27aa8fac5bd239d47ce8348b92a3cf475c4ed87c9077a0a0c1af8495005e00540098011006619e434389df134a03cc8f3839d073627cc127835705661f644cd87650a1638bc4508792a3e310b44fd51e78f9e0d7c1de91ed1d5a26f44da80250ff245048f388191d662e4c47d8bb3128247be2ce904aa3db118c077839aa3d713cc2ce8546a3cf1f3c4de89b5004a228c4528857039a11842f785f51769475e3598015002600448eb802323ce1a1477651e987ca446a8f3c6b3077a0d7c01a8031002a004c00889e70c7227ac33186890cf614e44d289df13de1b9407987db1146229c73dce7b0739475e35983bd06be00d4018802f002a004c008803306ae1f748c382b307ca093c4d2839d01e6283c8e4c67b0c7146e601a802f0c2219fc2ba51a5a396471c1f784df13fe273c01a802f002a004c008803323920d5c8d289e7118a46e44d687dd0c220acc71f856f064e1e8414051a5a39200540098011234a19c433a89ad13861f748eb51a5877a0d7c4de89b5004a226444a8eb71d623fe421689eb100646928e4c015002600448e48022a37327ac14183bd06be26f400a8013004a00443e48899112a450421787f7100633ec4798bb311d244ec441887f0bd21f644cd8765111e479c1c282370efa46e42a3854b0cee01328dcc9bd136a0094284850511a6030c1cd90692371479e3b2892f06be26d401280bd06fe1e0c27788d304ba089c1cc830d0581479609e85410bf9478e36f88a70d36110c8f0c1630815477e21988e112a5471e00a80130022471c50251d787ca461a8e5c0150026004450251c793a6471c4e784df13961ca44ff91cb23ad477633191db806a00c48ecc6b30c71475e20e845b06ce26f401288971b5242c484490bb23ab1694836511b806200bc88d51cb877a27da8e3c4df13fe274c4e78015002600444d58011002a004c22d89e7083a0d9c4de80251366))))) (q (q (q (ReplayFast.packedGroup 6 0x239402641ed8026004400a89ab13ae31440f6922b23f507b66288729002a004400989b31c9a26944f589ab13ae368c4de802513be2814213916b088612840f6828b13fe33a45cf924f2282496e401906c851727ac0b8848b09120284145884111662e8445f89f2a2d70054009801113d6277c4d2817124b627fc1d683ab1e32093c45b88bd117e20448b5883b16fa1e544cd525b8e52004c0088015135627ac0b889bd004a33a45cf91410d66200c776868513b6496c8368f871a2d496e4de89b5004a187492786bd2412114c92bc4551769493e37788a698a300540088013136639344d289ab13ae279c0f9924f140a368c0b8842718a21282927c9e7002a00440098e4d134a26ac4eb924f088628142138eeaa49f05c40088015002639344f391e9141e04544d28a051897004c00880151356275c038806f0882312c77d8ce89897109c4f38015002600447758c4b131a102416780a10b1a1c3c8e28ce8989701bc00883ef089630dc0c389ff0d66312a8f4c0e90026004400a89ab00e201bc31d81191e3207740eb92591312281422086ad08161acc6d489d29c9b004c00880151356275c0b88031005e39344f791e90d0e19f44f389df24ae055c074810924b22624502842724b60eac13d924f0141496e4f58da302e200bc00a8013002200cc22183a9093e0cb41578995145e2634623848313fd496630e86db0c91495e0b8806f0292084c0e983aca3d3004c0088015135647f44eb4e4d8026004400a89ab13ae47f44f587650f66004c00880151356275c6d189bd136a00c401780250d0e1a2433e89e713b6277c2858e1b0f26093c1898e4d02ae03a482e8e2f0c961b9c371862111fe23645028427240139360b8806f0292084c0e983b09b4700540098011136626ac6d183cd13ad368e00a8013002226cc1da89ab07a6270c1e889c713d600bc019925913361ecc3b28da324ae0abc12787971c9a1a2433e89db0a16277a726c9eb002a004c00889b324b2266c3d983b513560f444e38765005e00cc1e989c31b46495c157824f0f2e14048f489e702e200d4018816122fe3bb40f289df0d66142c3a08e4d1359495e018802f06ae130c92b8160a4b30ed400a8013002226cc4d583d1138e0f4c4e191e902e248e471b4da3802a004c00889b3076a26ac1e989c307a2271c4f5802f00661ecc3b292590d1219f492b89db13be0d5c2858da3055d49660088015002626cc1da89ab07a2271c1e989c323d2279c0b88031005e05848bf8eed03ca277c359873b0db21b9466389fea4af00540098011136627ac3b287b30f1200bc01986890cfa276c3ef89df0a16368c15a51e98d0e47a291cd25713cd46c600991b12471481e2c6882d0fd9460e0178033056a093c4f58171002a004c0088023230631f4903525782e245bc037801500260044221847908da11d44ff81870142229c62386df141e30d44c4525593e623045e05253821a1a0432e52518d16446a927c58d1132225c35987f7249b1aac2f287eca49706fc0e088a6a4931404923c83b0f59491618d835ca43709fc193921aa48722f443288b6a4830f8491fc10d18f548f6415923b890622f291cc32704fd48de1f0820d098948d60748c7aa46709fc1d9520f9182483a918c6b3112948b6102875aa41f11e445a520788f227fa902c663002a004c00889df1dfa19bc8f489c2a3eb0c448fa5201844608641c051f5860a127a8d6c5a50e7146364998944a317142c2fe518980de01cc36b86a50e2e1c545df80a09f471aa43f649cf8d521fc221cc82b11790a2e385918c82e3272c14589cf02e2275c21c89ff08a23e8a4bac45106be0edc652428b92ea276c0b889d7139e10e44ff8451051525d64ba86891385137e2fc885c8873004400a8013087226349008975138605c4038806f006200bc26f8fa3088646249188158a31305c491689df00e201bc22092069f47273c900897513860d7c0b889d7076e01bc018802f073603a48c481589c77108c7d1496988460e043d5c2df093d152613887aa89bf273c0b889d7245a277c90089e7002a004c00889b30cce0edc907897513860d7c4de89b50d12276c145844d2316137c004862101f20e74324864b0dc6142c90b88fe89bf199c4de89b51c76239c83c8b93009a17b428384df215a152439c864723ea1f242d0861f121a25a427b4e3b937a26d448491f509be38ec8d651f583e2126406d8382a35b242400a8013002246b406d91f5070546b60308425070612940cf91ad067d462e0b889d7139e004400a80130516113491689df2402279c4d98667241e25d44e189bd136a00c4017828307ce481483c8b930a0e137c8c5864ca40b05c414183e7002200540098439131a0a2c221920112ea270c038806f006200bc90280e902ae48c610981cf245f1104205520580220054009828b0886273c91689df2402279c4d9866702e2275c1db835f136a00941ce905d04b209444f788d50c42192436c88b7117a20c4467428b939e48044f38015002600444d9817113ae0edc4ba89c306be01bc018802f073603a4475828b05060f9c0ab918983ca084c0e981cf240923ae21281f109410a2e0b889d7002a004c00891f5245a277c4e7835f02e2275c1db920113ce199c1cd80f90732483c4ba89bd136a0e0c145849e8873273c91689df2402279c4ba89c306be) (ReplayFast.packedGroup 6 0x279a8bcc78902e226f44da8013004a192432380e922c60ecc180827ea2df27ac00a8013002200cc0b889b3092a26ac1f089a507be265411e87651b464644812916f20ee168c4de80251e3244d4078924b1c5e193409b850f09ea0364849516f802a004c008803302e2368c1ef83e1134a125437b86f91e3327ac00a8013002226cc3b289ab132a46443d98171071626f44da81ed226a3c643ca88a504ae2fca78cc8131e3144d64f58015002600449384f19937a26d440f8b9312ee27ac11e90770b4600947e68809137f10bc06c838883db227c00a8013002226cc4f587b3132a26ac4de89b5004a01646848fd71f9a2292019c1ed02e200540098011137e00cc4ff8479075a0eac78c89b3226a45bc45a88b703be46c28b7c24f02e211e44f58035005e0054009807300222304461916f133609fc70d809f0a0245f28b7d17913ce05c401a802f00e609ec8b788bd0f4221148bec6170add45be0748015002600440ef865322fa028289ac1ed02e200cc4ff8479002a004c0088f19075a03a41d5916f1182230c3f089e704f61e7445e81df014244d48bec71513be49644c4516f83da05c401989ff08f2004c4df8f19075645f44f987d722dd45f60b884790756212c3f0879d116945be13f832711693c664fb89eb002a004400981ed02e200cc4ff84791c6e266c4df916f00461ec43b283ab049e0eb470d85011e321e528b7c7dd230d3c66408817104de01c401a802f00e60044425880f117a077c05092610e3215b43448f18806727ac8e589bf03da0054009801122de00cc3ee87db22f9494629c8022a2df27dc00a8013002226544f5916f00461f1c8e587f9137e14dc4de80251b16225c0d089ab247345048d291911fca019c3b391e792d613d28b7c015002600444ca91cb137e07b424a8da313d605c4425916f0fae26cc4cd8765135628dc8c8898d0fee11b41d5824f04fe479c193831913ce23143088882a2df212c8e589bf03da12546d18171002a004c0089239136645bc4c6846d075626ac12791e724a2279a91cc84b239626fc0f684951b4627ac0b88015002600448b7898d08da31ec1d5824f13661f2c4d5823d23ce0a444f3832d2372231408c82050999479e4f587cb137a009411e91a522823adc14888f7128e0d041848307114945be8e589eb1b4628dc4e5403393d605c401780150026004401982b5230e09cc127802318fa266a711c1870d592de616987ee937f388c00a8013002207b40b8806f16f245bc33c89e7137e110c236847708f2061c4ff88a70db21b7c4c4917f8c521ab24dfd16f0cf200540088013217a05c403783ad07560454329821122fe281400a80130022460c20988990d663bec4df86aca30713242628879118d45fe0b8926d075545be0098011002a26ac0b88eed0d6628146d4898d08da31ec1d581150022004c00a8a051dda1acc0378899112a104c3fb840b0812062435286a7063e19643f685e3014142f68bf817096f307b40b8918322362de4074923907592de60f691832236279c0b8916f002a004c00889df1356388c4ed8b7913fe11e41d59259217a262288dc687223542f600a8013002226cc4ed90bd02e21b6438a8e2f014209ec4f750bd82e211e49364b79a0ba04846d189eb137a26d400a8013004a00448b58989140a45045bc8eed0d0e279c3728eb70c923b147d888e1111a1884469890d046e42f25bcc0110026005450289eb0d661b2444a89e710061b948cc49bf937e01bc038807316f200440098015140a104c2028899112e1acc3fb86ab0b1a028419387eea3a311b48e85183802a004c00889df1c4607b40b889a52306496c07481191e320ea40eb81d124c6281493689ff22d6479c4c4526d916e22f4460879d0fbd498e0098011002a26ac0f68da313d601c403789d3140a10fc51b84c50542271a8b5c61d22d5496e00a8013002226ac6d189eb03da05c44de802518f60eb44e9844308f234244ff924f188e28148a0841d1132496c8d7518382e200441d583af08ee0462711c9f713b607b44f58171005e0054009801100661f2471189c7056a09bc1399187049e266c0118c7d1c361d948c189ff0a161e541d68a0f1022045405087191179388e4e589db24c6368c4f587c903da00540098011047a49a493684f31c461e049379271a2822812711c9eb047a1fdc0088015002627ac4ed82830f9205c4711899b24e20eac1278e1b0a7a0a4a938c17108da11d423b847913a60284122882d118a3932711c9db02e200544148cbb0f4a093c1488293065a012c711917f138549be4f58171137a26d400a8013004a0044444888b0ed21d941c0838513de067465d8cfb0a02234c06a80b71386192c507917f8cfa45fa936c9eb047a3f9483b87f713de20a465d87a50a02093c2a382910bd20cb4440526393d6005400980110046498c935c7f9140949a627787670f05499e4da802506ca49961b188d2a4c70054009801113d61f246d189ab047a0a0c0f6878717b21e0427784f313de222c3b48381070a28140ce84130026004400a89ab004627ac0b889bd136a01c4012841d2282362c4c68cfb0d6611b463d88d31dda0eac06a827b13860d6c0a484c4a4c305c40388013013e175c2e988bd0fe2120c169525f82e2120423f80a0a4bb140470d516b8dde1922726c60910f9314660885fe8517)) (q (ReplayFast.packedGroup 6 0x2632017c23706c60e12012c479002b0f7c1d8401381e604da008c9cb004a00cc4fb83b50cc605c4018802f002a004c00883cd07a20f4c50589c71386411c90240338022004c00a8025140a198c77686b3112a00940088015002601bc502866313d605c43fc89f3006608f44e3919313b626cc3358677141e270c1f190bc8067009401989df006a01c44eb403580de05c400a8013002226cc33789c307c2446a019c011002a004c01286631dda281401989ff13d61fe44f987f700de1b240b88035005e01cc4d98071141642cc4d28677135a46e48c986110fae15b4889851f131a497c2c88f19239e1fca038c011002a004c012866323f901be0b88015002600444f389b31dfa19d44e190bd021a0f848b4403393d61fe44f9803317ba274a019c82b02e2120c45a88bd117e4622012c011002a004c4f58171006600944e189ab07c6265411e83e113ae26cc681898d03da27bc03783a324be20f43d685db238d01be0088015002627ac0b88033004a270c4d583e3132a08f41f089d71366340c4c681ed13de01c403789bd1b461fdc76a91350142060c9175135907e46726d1c0150026004489a49bd8022005400989eb02e200cc01289c313560f8c4ca823d07c2275c4d98da30f96340c4c681ed13de01bc03989bd0816062404e81090b220ecc1278291067627cc41491c78fda1fdc89acb9f140926f60b88033004a270c1f0807100de1102012c9cb226a00940088015002604844de8a04a38b20a43f6519f83ae04627b5c8630ebd26f624a81ed13de00cc5cf89eb02e21fe44f9882907da26d63ec8c78804b004400a801313d605c40f689ef0066368c4de89b5004a282c1ef89b3132a1f2c11e919f07120e0406c888b111a1e043c185a319f6499c93489ad23961fe44f988290fae406c3d289df049e3dac0928292a33f368c00a8013002200cc0b88a0b136627ac1ef89950f9608f44de8025238a0e1406c80d5233e22243c087830b46135c5d988f31286259c27a804b1e8e0a4c182926b0681467e00a80130022282c5028da3002a004c008803302e226cc4f583df132a1f2c11e81ed13de26f44da8025146e2634236919f0f021da43b391a51759467e0088015002627ac51b898d08261fdc44987f913e6102c204882902c60b3c3f685770d3e26240c1919ea38b104c00a8013002200cc0b88a0b136627ac1ef89950f9608f40f689ef137a0094445888d06c21e043c1898d0b4611b48e588930ff210bc4f9840b081233ec4148163059e499c93484d5135a1a7c79b89890a42060c05051b1884608fc1c44e038a16312e30e8e0283db004400a8013189626240f689d7238a279c4d591c7002a004c00886b71409312e8e289e7002a004c0088171006646c44d583e3134a07b44eb8a05084e3bac22191fb1896277c8f480150022004c019817123620f8c4d281ed13ae07cc4f589b30f661d9401a802f0766093c1518e1b0f2a1404408856f0bd21cfc36c86e5117a27fa625c9d70026004400a89ab13ce28142138eeb088605c4625867b022a1c4c32d51fb83da275c0098011002a05c401991b1135647144f383e3134a28142138eeb08861e248fd8c4b013a045492ac713245714bc33051fb93b607b44eb8013002200540b88033236226ac8e289e707c626944f589b3140a109c775844313be47a42858c691c3547164f58015002600440b88033236226cc3d989ab07c6269414181ed13ae1d946d1838b137a26d401291c523f63bb44ef868513b6142c70d879306262814213903724020984498893511aa187c82e8bef19de072c04651c5802a004c008922aa363004400a80132362279c4ca81ed13ae368c4f589bd004a28148e28121135608f46bb8427100620141c483811d6e47fe1b28f82a38b0fb401951b183da275c0198015002600444d591ff07d94666380920aa2fb0cd411d8290a2f339a43c9516f8856273e35e889883db27ac3b287890066368c0b8806f002a004c00883e107be26cc4d589a5132a46448b78a0f22f2273c4c481ed131a11b478c81890816281420988990d6647ec77d4f1982e2004c04d8115246507b64ff9071002a004c0088995135601640f68ccf8dea229a4e7d1cb00220054009916f141e368c019817113560f7c4ca89eb13661d948c8917913fe1fdc3c48539146e27cc4c6846d1e3245f4167882f199e273c208517d82e2004400a8013006626ac1ef899513d6368c51b898d08da45bc507878904fe45f48c3c1150765333e0b8846d07be0b3c417834f065621fc44183a7199e1f8a8bec17100220054009803313560f7c4ca89eb13661d948c8917913fe14e44f987f7240e028278cc17100220054009803313560f7c4ca89eb1366368c51b898d08da1d948c8916f141e45e44ff853913e60f844d2823d092a44d483b85a3118a12dc4f3840908160b3c0c180a10b7a1c3c2c68f19238a1bac8cc517982e211e44f580150026004450287f924a945be4f5801500260044019817113661d944d58da307be26548c8823d0f660f844d2863b22de27fc8be9179131145f60b8847913d60054009801122fa1c5c45b8a05118245ca8bec17108f200540098011132a27ac3b281190766093c8d88795052222d442888c113e545e60b8847913d61d9430e913f111e0d948be864901e245e28bec17108f21b6436d88b71186) (ReplayFast.packedGroup 6 0x377c32685011cce228a736c6b31ba21b2453786e51b05394e3d788cd14ee375c6ef88a3102219343248501111222347298a4f0122023c04987ad211a093c1398e6d14ad394e4668a731bae024404780931ca618e4069908d205b0f446ac4e5394e613b43c18d8d847a294a6aec8cd14ee280c05980ad137614dc5398dd71bbe36343d787db0fae293c53d8d5d0c9a192445185011112188430f88190ada1454276896f0f0608d446a4d5d919a29dc6c687db149e02bc05680e91ca60ed41ed8d5c9ca703a453b87d714f61f6c52787af1bae377c5398a03015e02b40518091011e26ec0498e5314960564069902d14ae03ec07c90e1200a228c40d88191726423401788d4a1c3034c048808f01264384846502d815a02bc0ac80d30fb6293c3d780b30122023c049902d0ada423427690e1847a4a32729c0e914ee375c6ef8a73016602b407980f101da295c8168e530ad940b63cf8c430765394e3eb8a7b0f5e13b44518a03014626ec40d88191726405c3bf87f9150536364668dd71bbe29cc53b863b140602cc05880ad014626ec2b985750a0213942768d8d0c8e1934444888d0c42187c07488a3114e204422183150392394c5258e2d14ae0ecc1398a4f0f961dfc3c187f7046a220446a8a7b10322e4a729c0af015a0244047809302b2057c06980e1211a450c1c28a57047a114452783e514bd377e05980af0db21b943ad8a6e9b1b02c405780ad0122023c04983b519ea292c0af81610196047c4c38279211a0adc1e88a4e9ae30ed40af8cf5149523366b88a73119a4a0c3598a6f205a2a0a6b8c66714de4a0c53948cd94e64a0c53786e514e64a0c53786670c76024c04787b30eca1e2405780ad014602444dd90e11496233472980d3211a35c4074815f076a00bc949850f0a1614446c68a6309da377c3c1823d149e0f8c9408bcb14ad35c69418a6f0cce1ecc3b280b3016219344518d8d1022204c2768d7114f5394e50180af015a028c048808f1376024c0ac863901d213b4324908d15061dfc3c186210c3e38ac4028803046e2eb2466c765251e1e0c529823114de1d943c4889f0c7602c40568237047a293c949850b14c6377c3ee8a7b119a31f41f28e52a527280c05189bb0c8e19343cb90f50c42187c189881d188e2364948c1c911fd4a3e44f80af015a028c4dd84ed200a3634326879721ea03a440e88cb02be2f2c1f08a56a5074a0c6c350e1824229cc44f863b0122023c0498a6f0e4a438494784ed1b1a191c30e8f670d5a29aa947c7b30eca280c05189bb0efe1e0c1738a831a7214e47158803204a311c40f80671766260c5c981c9249638bc945c5fd0e7d438653987b30eca02cc0588091011e024c31c84ed211a2a0c3bf87831a7214e43fb823d102229ec4418881149e3c6c3ee90e0a05b1b9450180a3137638ac44a8d39204a311c4028803103e40b45da4fa3913e18ec049808f015e02cc3ad87270d1e1b649458fa314a54a363c1888b07094a2e3378a4b0e5202c405780a30122023c4dd8093118a42345418a7b0ff245044538897112a110c209842f098a41b41f291a5149d4a0e9418a52a51315cc8ae8574a50f14d4942c4e90fd94a0e941863b1f472a0c6b0ca5f113e02cc057808f00d601a40498b9f19d211043fb86b30eb61b6439388a3114e20447d18d60a5072314541853914f54a0670d850b14c631f43ee8a7aa4ff105c56e527d86ae21fa51fc88d147d43865c890e0a4f70b443f9527991c626a293bc6e51146191c2e6851497771f9c17d8bbb177949d62428843117943c618390f0a4e7225444c87ff084233ea8bad0f50c8e193440e88890c3e18848ba52718eee201a937c66d19dd194635786ab019a194431c526d8b7206d403d4fc18c463f02935c36d111d3d8e3508699038a06547b15267923a05b2931c6110d0a1d62930c7d924bf09c43d2525b900634aa917c41d085a119449c8cfaa40b3ec439c873b0bda06645da51fd88fa22da8fdc84723d311ec45a51cf94ae006400b801b140d472e44c91c78e5e12828dcc8a5189a492c1848b92a3272264858889707f20fec62684a1093e16945d9830303762e4a8c4c7d9101d45c630888c50ec545a6016802b0f0d450e3d287a30a3a09e4023512d8eee453288dd1710d59269652580190036005c4d2511386be321a85ec35f076e0e62831cb37217e2be2823c339176940162699062802300448a14d73802235ca7e4c0111f913fd600890049e9b00447fa4f3d80223cf279dc0111e99025e00880969e3b004478e4f3380223cea519c01114650256008809480870044021409980220262022c01100893c660088f32808f00440234a478022291a5dec01117793b0e0088ec297a300445e8407b802201ea744c88f112a3adc7444eed8b6e13fa6d1c6ef1145285e3ed87a893ff1a240ac49f7816e234a4f9c5a90b2127be40887ac93d70bb416949db8022276a4f3c3bd1b01277e2e1912c93b720444098a471335275e20089d38442098a4e5c6f908aa22a24e3c6e50e71270e213889c937b004402280470f5e1ecc4cd83a390521e9a0f6cbef0a1e05c62bf84e280e71d94037803500e201ca050c64b0b96192201acbd9142e00d2039cfb717260a441718bb280e3095c7ff879480df08ec01ac235175900ce1ef846d1c6d00c6008804500860d7c1b08a071b6a))) (q (q (ReplayFast.packedGroup 6 0x229c40c881b1aa639b62318b93211a29cc8f88d8b1b4b1af435d8bb29aa7335452f88c3150e231453d8a7f015e36140598c3f14ce19e43ad86d91146204c53b88a70886206c40c808f0122024c94e8a6b015a295c8598a4b1aa64acc52783db009641ea6a9ca8319aa297c4618a87118a29ec50180a3137623ec73690b8987f335452f88c514f6230c5438a7f0a6e361450180a30122023c049863b0a061a1c3a38a4b187e1bdc37c86ef14d6354c45288111036204c5c98a770d56163c2968da514ae1eb43d1918984e61f926d2ca03137603cc1e3905d07360da41b588d49aa7023c048809319aa297c4618a87187e1bbc53586f90dee29fc281868714961d1c4628a7b0f9e361450180a3088622846a98a5b0d561ab46d280f3078e3b2c82e8b93030a280c048808f1376024c2c78987042e0b4446a8409082640dc8464da599aa297c4618a871506231453d90b921e2369442c50b99406028c5f94d5395062a1c53d8a03014626ec22e8cd911f649cc85c81a11b4a225a61fccd514be230c5438a7f0a061a1c5258747118a29ec5418a030146024404789bb0126228c4538c3f1036354c535861d256a353447d808d12be1194736ccd9211649ca6a9ccd511862a1c6c286ad0d56354c45188110122023c03580690fde39b4169801d030d39b60c292ae9aa73354462806b00da203a66acd85150602cc05880af0ebe1b6466a8701150e354c53d8e6d14be228c45388110886220c26587f71c9539b66a98a7b150602cc0578d850ebe33543808a870db202c445188111106361e3fb8daa9aa702cc0578d850ebe33543808a871b0e19e453f868514c61a1c52586d9011e01ac03487cf1146229c409844314ee39b452f83d91932112c52b8a5b1aa60ecc2208de5023139b654180b3015e36143af8cd50e022a1c6c3867914ce1b643438a4b0cc6229c221868f0d0a298c39480b1014626ec96084cd09960ed420988970ffe2004836819f033604f409b804b01e6293c1ef8a5699ab361c33c8a6714fe1a145318687149602cc0578d850ebe1b643318a030146024404789bb012629ac30e8cd514f61f3c6a6864919de191c8698a5701e203b453b85071cda093c1398a4f07b6012c149829506622e4c846823311a939b66c38679016602bc6c2875f0126023c393866314ce0244535861d0db2191c280868514c633bc9238a769aa7093c1398a4f0096354a66acd870cf2299c0478091012629ac30e8a83016602bc6c2875f0e4e29fc3428a630d0e292c36c8663140602c4051806b137601b466a91970c9233bc32390d314be03b453b850107b220c46738883110a1eb444a88972312093c0d086bb149e29cc0258e6ca32f35346778a57232e29da66ac0b301623352963c8a7258b072432452c39d9647c45da4ecf90223b3a960c0b1015e226467988a6a57f10a444b82e309494af61e1839ea08f0ccc82352bb90020ce442c52b98db222ca95bc57725613b2e40d8eca93f710a44fd52b581e21be432452b387be38da813c5cf204d464e50180a308a611545c94c1f9406028c4dd84170896464a1eac04b07aa307a958c7f70fd94abe45188110fde37c62c78df0a55b1fdc44b8a82a557105c44b52a98852127a953c5c30b9e215a952c45117894a8e2c786aaa543014409e529d816602bc94e875aa53f31e4527529d8dfa140c533529b8b1e06142048df185a2261a6afc3c31abe0f646f8529981de07a409d529783d21cea94ac2e3093d4a4e1d982a3075937460c2840e9a1b374447886671a194a3e3fc8a7aa50726ec05188f314064a0c12988d89d8310bc7608388a507280c05189bb11e633ec46c892f06c644661608226a1c326042fe502f8cd633ba804c1850d5d366e05980b11b3533de05880af19ed3a7e2668473087d36261af83611b12295a73ace7504f9394e31d838b1ca63a7c24a83e69d3f18ec1c58e53076a0244047809307ca423452f8e9f1f47109c5414e9f86be02c405780ad13ce0e0c11880d305663a7c0ac4f29884e0e0a729c0af015a023c7334ddf8fee2e7a466d0090c95140e05788cd14ee140c333866b14de298c6c38a731bae3e8c3d787c314f645c452f8a831baa36ae5cf8a529abb02c4056827307c60ada67cc363205d190e230881b1151140e72980e9119a02bc0568091011e024c5398dd71bbe229c281888d0c860e3c0798c991496297c0af815907ca034c6d5908c8c87394c28186430c3e18844468889119a29dc67c87af14e6375c6ef8d5d14c6229c4518315039202440478093211a3ca42e288190a8e29ec27687d90c72293c069902c9e53280c05189bb172623fc46a8913046e440c3c183d309da00bc6b8c0d30c71140e4668a7714e6375c6ef8d5d14c6394c45388a3062a20440e48a030146024404789bb012648243238b9311fe14042818d7114ae1eb48468273227e293c46c83d1047a02dc1b283849ae3280c4dd8d6181f20e4c88c4cf99aba233453b8e5301d235c444f863b015e02b4048808f00d2024c5398dd71bbe228c40887a30a0214b42748647003e1394446861d0c7229ac06980e70d564234541815f1e520e146b0823d19f139b603782929ae302bc0568d709ccf05840af80cb023d394e7298d5d14c602cc0588e670d6637443648e6d14de2a0c53d86e51146204444a87f71101399e72988cd14ee) (ReplayFast.packedGroup 6 0x198c33386711a1a299c5318d691aca295c1af8d5f07ca293c11e838501a618e42768a830f0e41dc3fc8a771fba29ea6afc0b1015e02b40af816101d2376c6ca839a992b29fc5d38a5f00d61ebc3e58a4f07ca325469d4d1f94fe2e9c52f80b1015a1ebc3e587b31b2d339e1708f6c983f0d7c7664ba79f3a307c4778a6f14fe339c53b8813174e198c333867514ce292c6be8c3f821a4a7a5d3c8ef14de29fc6738a77113e12547ce8811102629ec61f881f103a307c1c58a0301462e9c53386e50a06347c6af873f1fb2048434685370bfa25fc8c588fa9fb323bc5378ba714ce1b9453f8ce714ee307c1c58f9d103a207c4098a7b113e12544088c3f0a06347c6af873f1fb2462e22a8c469fb3280c05188ff11c6244c4c1918b20bd357e3d988ef14de280c05189bb03e207cc0f588ff11f6244c67d905f0f22142c53187dd149e0f5c8be4d1f91de29bc50180a3219607cc0f58a4b11fe244c82f850b0d12298a5d3c8ef14de29fc6738a770f661d946af8a4b03e64b243bf8ba70b423f625d3c8ef14de29fc6738a770f66357c52583d903e64b245ec8d111f3a207c40e88131406028c4dd8ba70dd6228404688fb094612844a38cfb067e067468f4ba791de29bc53f8ce714ee1ecc6af8a4b07b207cc9648bd91a223e7440f881d1406028c4dd8ba7258233ea5d3cce714ee1d944778a6f14fe1ecc964877f1abe292c1ec8f9d103e20744098a0301464a6c5d381f30e7e43448f252c991de339c53b8f9d102629ec4088495113e02cc05887f71bb14b0694d88faa55f0b8c17484a4a55b16942cf87409abf3e746738a77102629fc60f810d0cfa357c94fc765015e02b40518091011e26ec049815902be034c1f1908d2362293c11e919120ee0e242d18425084e3f2a94ec2e1067d339e4778495113e024404780931506232c8468b9f1742339c53d504f8dd2413a94dc8ef14de464e375915188aa229a85cc1a1176542d63d787cb253d325664a824a9f3b23bc5378d39114623bc53788a50896296c22188f1092a024404780930db21b7c53586ad0d564a6c035806908813e363b287949cdb1ff467d4dab8eca1edc5e64c1f94ae11444778495113e02cc0588a83183e36ac3fc8a7b1f1a376646588829b5736ac5414c1f9506295c60f8a4f077e11444778a6f1406028c4dd87f7112a225c7588c99189a068435f872f08523e742514c1f983e29fa64ac0b1015a0ae411482b699170ae415b82290495307e4778a6f14ae307c53d8c9510220f0c2288495113e280c05189bb191629dc3b287b3103a207c61f87dd14c62a0c92d8eb1193223ec8e58429085633ea6c2c08f00d2361400e82d1030d3616048806b130e06141694d678dbe32626a9c4e90a5d30fe47780b3016230fa645c495113e23bc05980b10fb230fe4658884983f0a0c52b845111de29bc50180a3137629fc1e187c3191630fc33a81f3183e128425182e1066623ec47f8b93124e24cc64a881310a2284c1cd919b01d6098c80b8cd584321e0264aca5708a2229261fca7f0f8611444528a4b11de29bc2288c8b0506280c051881b192a299c33e8c3f14c63ac464c86710bf223ec36c88e50cb2013485a4c9591de327c5374c3f9022204c7498a76983f114437581eb1929272e40d885c91df29fc4778a630d0a361405780b30eb6272c049808f150e4a743938a730db2335460f8a7b118a297c61f85010cae148c53b8e1b049e32644538bfd14ad30fe66a8c1f14f623bc53186851b0a02cc4e58093150e4a74056806d1dfe15cc2c88f1a983f23bc53186851b0a02bc059875b1396024c0478a87253a1c9c5398a830db202b4035806d109614e44078a770a463bfc45185911acd272e5418cd50122023c04988bf118629ec6a98a5e91df23bc52d89cb06c2294a4e5ca8314fe30fc6ec88ef14b6105c61b89cb150e112c60f8df1833612826edc0d30706294a46bc8d7067d23be4778a871397335445f8e6c91df29fc4778d85016602bc4e58a670cf230c43ad4d87884e0d7c1c149cb99aa227c61f84951192212c54188ef1b0a1ca450180a30122023c04985030cd61a1c3a38a4b07b2228c45289cb0dee1bbc2218453232623ec535895712821aac5e38ddb1b0e22642d286c300c245440cf819b19a20cfa6edcd8519aa1d1c5e386ab1506229422188971b0f104c6f8840891df33547368ddb150630fc6c38a8319aa39b453f8811255a22fc5438a73109630fc24a80b30162028c048808f1376024c44087ed255e198c34386791496299c85c8a770fb242345279141219208f48d28fff1d8223ba957cd85016602bc047806b00d2024c036875b253a1b642c888a7003e1104221818908154ab63e48a72a173335453f866b117e2a1c28187471b0a02440478093232e29ac3558bc70b1e42e44c351978c3a1bbc67750b98a1629fc3de8a830cd630fc39480a31376024c03682d117ae1fbc2c887f7255a1a3c44a842b085229cc8f5906c9cdb29ec5418c3f0122023c0498d53a11a2e845394c3f99aa36145418a03016602bc05680a30122023c4dd809314be230c4628a8714fe29ec61f86630cee19ac3ad929d1496299c36c8a6b2166295c45188a71d9620647364c3f9506335452f8a7f11862a1c4628a7b1b0a280c05980af0146024404789bb012630fc53386790eb64a7436c8a6b1146)) (q (ReplayFast.packedGroup 6 0x19cc1278121092a07cc09d80e907da0eba132ca4f049e140c543826514be11ae23c8cda84cb024c048808f211a140c5438cbd174e298c3e4838b11de29bc339824f0f12280c05189bb03e6338c1d980e9026e04ec68b80d519ea0c441328931126a243c49990171282256c68681cd08d6023420a8d030b9e172c2e184a51a22151c19f90d7176534363e488ef14de028c4dd873f21961504479823f0f0533d64778a6f03e63e8c2504ce391de29bc2218483201a296a65ec3b507b60f645278a5f08f238da5d3c24f174e295c64ac8ef14de140c54388f114fe19d465e8c9501d20ecc221848308f2296c52f900d14a532f62819247150d32563c48dd70a062a1c4778a6f0122023c035809300da1404291851d14ce193492c86d914d61ab4407883b1b0a1fba5d3cba70a062a1c12780f319292e9e2818a871972093c4778a6f174e223453f8675248e1404291864b14cd32e61dd8a52974f093c5d34c9594ce148c9234ba78736110c53f8503150e23bc5378675107622f43d686d90a02148c7168a6691e320c465c4503816202b4048808f012629fc84685030f5e1f2c3d987c91a3e32545278a7714c6295c5258cf506be23c41c0841313ae0e6c1ce844308b6093c52d82b3136e10224ebc0e901e62fc453348f18a0632545258d1f14ae29fc3e18a7b0f92298c3d98a770f96293c3d780b1015a08c469d82b3049e34740798cbd14cd140e0498091011e423453f8ba7014626ec2818a4b07a623c4527823d13ae222444691910f060e041c282e90b46135c06c806711ee25ac4a38a8309ea1fe402590ff1e8d275e4eb8a7701260244047908d11e2293c11e8a7f11de29bc50180a313762a0c75b9141234a44fc4798ce311160d948c888d90ff249a453d8dff14c5338e4dd80a314fe024c048808f211a23bc537850314960f4c54191411d6e23c452791a511e644fc11e8a03070a223c06a920293af2a0c4eb80930122023c84688f1149e35dc11e8a7f20ee168c3b28503149623bc53786751406028c4dd8eb7228214e489f888f19f6019c1b288d31306134c9348793103a3f342fe81e90dd61cfa4ebc0930122023c84688f1149e35dc11e8a7f20ee168c2818a4b07a61d9403888ef113e41d444684d707020e1417480d901aa4a0a478c0930122023c84688ef14de2e9c52f8a03014626ec4788eaf1a1a275c5418ffd1b1223ea4ebcba714be23bc5378a7f11e234342818a4b01260244047908d07a6342475783610506280c0518a7719c6295c22d8f2517460e6c62b86df1d662e4c47f8919126641fc4eb4ce3974e297c4778a6f14fe23c46868eaf01260244047908d06c2140c52583d3140602c405680a300d626ec1ef8ce31a621f6c3ec82310496298c53d838524d2085c88f80d5172934364778a6f016202b43748c8f1e4a228c53b8a571032338c3ec8a7a91e3024c048808f211a29fc2818a4b11de29bc33a8ba714be02c405780a31376296c5418eb7228223c4044808b0dd231346318ff9191e228c22186bf14ee20442e6881911ee29ec4af87d908ca3754716889714ce104c63684c50f4a298c12790a702523472478ca7f01260244047908d11de29bc2818a4b0cea0f4c54191411d6e0a0c5d38a5f1406028c4dd8d0d1afa200c03388f71766260c49a8d6514ae0f7c23688f11c6e104c53b912d1b122e4c0f486eb0e7e229c2fe8d93a0f6150429f87830f2e08dc1304d89903e22941888f8c9acb0f4c50180a31ac935f64778a6f1d6e0f4c50180a31376225c44a84130d7e23c45d98a571acb0d7c8f691a29a1b29fc0498091011e42344778a6f07a62a0c8a08eb7174e297c44f8a03016202bc05189bb10961fe46c588c7112e1afc2098bb311e2132c52b8d8923da3b2c5c948fd847e0b841c048f1816202bc1ef846d0989140e68680930122023c8468a7f11de29bc05880ad00d6140c33e868914ce298c37290d31aca23c41da83bd07a2295c5278d7d11fa085c3b4824b1a620abc53b824f1a6535f63109055207633bc0648a771abf03a461648fd91de29bc281867d14ce1b94686868914c6434c50189bb11a62a0c0498091011e42344778a6f014626ec8a08ec491e323bc53780930122023c8468d0d0a0619f453386e50d12298c8698d65024223c447e8d5f14ad35964778a6f0dca280c05189bb111a0d941b18c471146310432488d9062a4a426afc8ef14de1b940498091011e42345d38a5f113e02c40578d651abe293c83a823d14b60e042368d929acb024c048808f211a280c03589bb0462092c1c08385042e06748674d5f94fe02c40568d3105720abc53b824f250123f647880930122023c8468a7f174e297c05880af015a0d7c47e8231047a293c157824f07320e7422180e9098a055c2098dda91fb0d7c05880af015a279c1c2841301a6131447e815691e323bc53785030cfa299c3728a7f1a1a1a2453190d30242024c048808f211a2e9c52f8a03014626ec1f283e1149e295c11e835f13ce0e140ce905501b6241c48488d304a20e64230846320a1140e686812101260244047908d14fe23bc5378ba714be280c05780ad014626ec2818a6711e235a46b28a5706be357c1f28a4f047a279c1c280d3033a18e40ac84ed01d22a0c3c390690736450444984631f7134360498091011e423453f8ba714be23bc53780af015a) (q (ReplayFast.packedGroup 6 0xf34432806d149623bc53786630cce19c45338a630fba406c5278a77047a279c61f8a5699c72e7c846498785a21fba059c6730a062a1c05980b10fee20ac4404673912e140c54380691182368452f406b80d229fc0368a4b0a062a1c3d787b30f921f0c3e58a7714c629ec5278d5d1976230452b852314be299c3448e5280d329fc54186730122023c049908d00d22e7c52f40698a062a1c0498091011e42346768a8300da292c03483e5130e293a034c0b1015e01ac0348e9f099d261e3398503150e28dc4c3889694a709ac1d5495b888a34da339c503150e1fe46cd8a7a85271fe46bb406d80da29dc3b28503150e0a4c53d895b0ce6230453f87b30f021fdc41587ed14a6297c1ec88ef14de2a0c048808f00d601a40498441084e279c52b8ce917ba338c35b8a5b117a29ac68fc6a9081519ce2818a871b363e243394d1d91f6346e288915a92b72a0c1498a7b0a062a1c4778a6f0146024404789bb012629fc84683d3047a08fc75b895b1006366c5d988c11286297c0f9842719ef12842528307067d256e4ad8a7a992b12842528bb3060e250c19f4a03905623044ebc4731169256e8d78897173e296c2098a5f118233da339c5031b322a1a149c06d14ee1d9454187f90f621dfc82d88ef14de212c50180a30122023c0498a7f211a19d41498d77047e233c24a8eb70ce6256c86b85f70b42205c40a874110be07a471e429380da29dc4778a6f15061ec43b287f90efe416c048808f012642348a0823713ae270c35f895b09de0a4a4ebc8ef14de024c048808f211a2a0c0368a770f623adc3fc8d7722821d943bf8503150e297c339895b0b423bdc44e898794b6104c67b495b91de29bc541806d14ee1ec475b91410eca1fe43bf80a31376019c4b5895b0f26134c27a495b95061fe40368a771aee23bc53786750f620f4c75b89bb014645045d988e700a2019c4b58cfb121e416c11b87650efe280c40b881511f607a427a813b09a603bc13087968ce71fe44778a6f0f621d9405189bb24b617e469a8bb310ae250c40b833c852723bc5378a03014626ec1e58427206e3adc5d6426581e632e2056c88b0f0101b653f829314c609942818a870122023c049883b150642341e9867300da13b405689d714ad02b61e9829314c6280c05189bb192a09e485a8273130e293c05a823d1d821e0c3c391410ed21d9c811406d94fe024c048808f211a0f4c4778a6f1506140c543883b0cea0a4c5318265016602b403685010a46299c4eb8a57192a1e7c1398575149e18bc51b895b14b61c7c91d49d793ae32e61af839c92b71e943c48dd704e6450c5278a3714b62f1c0c286d91b4e0342036c6731506140c543883b012201ac049806d0f463cdc3d687db14f628ec40787f90b221fbc6c2900f045a09f444b841318ed19ce54188ef14de02cc0568091011e024c27c851d1dfe13ac2c7867b0aee29ac53386db0c3a1adc34c42d79c96133a149c8ef14de0a4c53d85f905ae19cc2818a8715061fe44ad8a5f119e07cc42b873f10224ae24adc5370526256c3f28a7b15061fe44778a6f0bf20b5c2818a871a1a295c42b885f061232e2686c479256532e61498a7b0ff223bc53785f905ae09943c48503197234344778a6f0ce6153c2e692991a39343665c88ef14de17e433987891a1a346a4adc29314f62a0c3fc806b00da203c4778a6f0bf20b5c29b87891bae140c543809310ae204468f87a285270b5c1328503150e048405880ad106229fc4ad88c114be2a0c1ec8293149e1f6463c8dd514ae32f4698823107d20ae2698ca03014626ec3c3878124d2225c279888b0ed210ac1ce8cfb01d6234a65ec429112d0a4e16b895b0a062a1c53f88c114be0f641328292974f243406e495b8a062a1c53f883105ae099405980b1110a1f6452783db0527012c6c6829285af1f2453f42658a062a1c1278ba714c609943d787c51c021e92132c26514ae32e44778a6f174e298c339824f12b61eb43d28501197a1f645278a7f04a20954025854f0a9a17b42f984ef1a620b5c09d4d319406028c4dd80ef01d62e5216bc8ef14de19cc02585031406028c4dd81f303d207bc5c9808d176623544af823b01d60dac7a3813907360b8416b80b907fe119a65ecba7049e140c543895b0f5a1e246eb809300da32f43fb8d1f8fda1fbc274852d0b221c446c286ac997b2e9c53188ef14de19cc53d85f9049e256c3d6850104ca295c65c854709e613bc3d287e505061e2450180a31376215c42f8313197a07bc66a826312622ecc46a82e1206e294a66ac76919a9347650180a319e932f6281878911de29bc5d38a630ce6099452b8a7b0bf2093c543895b0f5a140465c854f10ae0c4c686854709e632f452f80a313761cfc3a081370db24a9c0cf88bd104e11cc4d18a8314b642545d94d0d91de29bc50180a301de04a439f92a719eb49e44134cbd90be2a1c3c488ef14de028c4dd81f306721cfc3a086d9254e22f44138443134642e4250495b8a0620ec543426594fe09940498091011e256c52f824f0a062a1c23c83ab211a08f41418cbd174e298c3e4812119ea296c6868413096e45346178a83251e1e02686c503150e11e41d987891bae023c0348cf72292102c6f288c1031204643f287110d561fac3d24cf5946e2a0a4adcba714c6099402582830a062a1c65e88ef14de) (ReplayFast.packedGroup 6 0x9741205023a51e2b0c81188b323fe2b5456c844314a227245ff8ac7118611f423d8acf20a24232947cac3204622cc56b91ff15b22dfc461847d08e611ec567908d158a414656a928f1ded3456561902311662b5c8ff8ad515b2110c52889c91a2a230c23e847308f612b42598acf211a2b1494d90e7212e41441b38cd925323d741e283c715164a7c960867d0cb14a7e2808521159217e494f52c18f461eb412782a50742399c074862f02ad4a7e52889c92596488c2a7529986ce41442de8a511392284462b839b049e1eb4280852b0a422b2c5648bc501f617e496588fb0a9e23cc12a88e900993456561902311662b5c8ff8ad515b2110c52889c9119e2b1c5bf872917fe2b142438485211a16f482892990a6e4a7c280852b0bb62b2c335833925964b34960828306760f9c78884a303ca1f9468a8a8b0d0e399a966d2b125914b2e95c8ad0a58329444e48a1115a21fe4960433988520ce424f52c9885637c444e52c1a54a23cc07d892b14260e6a95cc5f509e6151a952ccfb11e623ec4958a1323754a7e56a87a30f5a093c1cc888b06d20dac4fd853715aa27245088ad10fca1fe43bf8781050613bc12088df12594a6682885bd14a2272456485210f461f6c5688aa70ff243ec6c8505195ae1ebc3e787a30a422b22811c32920a2408a933c20d0ec1408e56b91ff15b22dfc563832915aa110c52889c917fe2b14243902297ff105c1b38c372556336462b83fb07f216940ca8cfb23ea08845ff51ff90562b6422188b3117e23045678ac724ce121c24591fea4cf2b6445988bf11824a64933908ca5372b3c56b86630cea39e4338865b15161964564810b0a3e423294ccac7159e110c244848523ff2b0c5628367082e30dc1fd86b30d6e058c8ff5267a4ce2b42877c69f0d32071c87752679166230456388bf159e2b649338ac309062b1461b928f8d661adc5d28acca4cf027c45988c1117e2b3c2218ad707162dfc246928f24ce0e6412792470f4a176c78d5267911a499a947cad7116623045bf88bf159e110c947888d073603a40348e910fee1fbc3f6840705920b442c1858b00f626ac948c0e301a14a3e5698765116622fc567888f24cf01a41f78a5113920dac74887f7100620143f787ed059215dc2c6858300f62b340c686b70d3e238434c81c724cd3a4672288951d222b32941c83711654a063ee8886a4f311f423d908ca4c3044404a522f83ba0342901cac51e4a2b0a8ffc6ad159947961b3888ea357174c84851a3820602528cfc2050eb9462e1228ac4a2c714e456a514783be07841d6514385d60d623a6c0690e9a082c7618882a25f09bc66d40c5818a05b287fc1110302034286ac27b0f49433e0f087a50f4643362f08a5aa17301a40c2817d030616342c3858f211a01ec4d582cd215a1fbc1948f4105f2102285ac6f9114e072432750ad80d2163c2c3817d030a01ec5dd8096a13b229c4518699062a1724672507584ee08ba82dc50b0f6a320a828c47d204721048465011958a0d9c561500f96062bfc555829316013ff657f823d15553c1e7838aa89fb307742464fc78d621aac0d481869f733bd456a4fb796061fe457f4fa3819e061a7cec069116e37944594f6d912a3db47c4c7f915a233a45894f6d95aa33a458b4f4d80d2005c7e44f478eca3d1a6bac7651ae93d1e3c987b70f622aea79cc5d30b4e185a787c26f07553b3610982150356014c0ae4e9f80d20b3c5de4e75859239be0d884409ca712248b64c398e3230e271ec7191c77147c32c4e0180d2006400d8017140937fe8068aa29bcb07745e94ddb8fee486a6ebc0530571375602982b69b430c9c52b4d9b822a196a52bc06914ad3666034871b1ea6006400b91cf008a010c1d94d85884e36126c0c2831b012e7644f8b9c9b2f0f049524d9580d2069403d4d8d81564352669cf7919a53616217922e80b30a0c02c4d81913e3c3a037c02b00dd35f63df8bcc9acb00fc8b1418f913e063a6aec03d1f6d354e05390cc9a7727b47e34d37879238ea2e3c6652159138627085c69a63179479c4ced8faa3d1a660c7b72139319641a926093bf02ac4ef4c3f807e44ba543c3df23552a0e26a914694ff0c7c80749eb8bb6354a115c22b13d5045e067811694f715c42ea857494ef01a400c80170036266a539c0690032005c00d8a0a94df33045314a67819e467a531c069002e006c00c8a4694bf03840684a5b80d2319252bc0191e99293e22d8c569497109c4e5c3b71b0126ee925920491df1b7c35b87388ce70d9406d450381aa0e12059d0f1139502be24183aa81472ecc4ef40938dd2323a048c4512179023e17282e1052101a60348a7280db03a4035c66724b101a6035806900da292c2818a8711de024404780931506028c42587f9119e423405783b5095a0f941f084b7149e295c11e8a3706be296c6bb8e7514ee375c41d8fe5070a3bcc058c4ed1ae102be03488ef0146212c4678a830ff2140c54380b1015e02cc2398e6e8167024c048808f211a028c54187f9235e296a051ca830122023c049908d14f602cc3398503150e01a44608a5f14fe0f342138a67187e08f452787dd14c61df40358803100a01b44778a6f014626ec44c8eb711ee2ecc4a388e719ee01348084c3f9006201403680a313763b041c091ff0711299e2818a8700d229ec4608a5f14fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26ba9b3c1df26b94d962f281e1065200629b1c7ab066a0a5a9b0c1130cc14d7e1d787ad26bb20fc41e8f4ca6b720cc41a8f4ca6b3221443e82f706b14d5e49588f2a6ab1c6c08a87a10cc14d4e2c792d6a6a314a42958017008d4d3e13c8019108a3b8a9a6c1ad041d4d2e00d80170032283a9a4c27b1fea19829a3c8371b410d7615b82b505e60d729a2c84111794d0e03b81ab0c2a1d6a9a0c3db009604e26e6c3db1b994cfe24483aaa67b21144238f4ca677233c45953399e22057a7a9cf530cc14b2e38192caa66f20bc1a68880a66b0f94106815aa6670c641ad533187c231ea997c47d11694cb670888b5106e3d32908c87910da0bfa8dcc6ad0d5605f42c3807aa16f109c90884a1173e33a417191b9033642da909c427094233a40f29212a657289c53f5329a6522a441e18a8ca6530f641e38adea2971d8c8a58758a64f1f4442b53258daa3b0a991c33b21d14c8620b844b186e4aac250849f0d761af494a8bb323714c7e20e8361211236a2845cb3f114a2e8c2218ae319b62ac402c8aca9b4b447c6d2908b24e7206437988a2a117117c66c908b11f649ca6d2d11f19b2229c62686f511f62e4c6d29272a63b1af45da4bff888a2ffa98dc2cd00314c6643b875ca62f10dc21a807aa62b0b44117531388da0eaa988c8a5189a339294ac2e925291eae17287aaa61f0efc1b4825123354c3645a88b70646179400b530b905a20bc00b5309a6122adc3df8b5aa6131ecc3e58ab897772d843e58abe80d301a45dd526d80d249b2008c069002135ce0348d729f9301a47e44ff580d23fd279ec0691e793cee0348f3a9e6701a4799401980d2006200bc069002d006e034801a9ea701a47a94e2180d238825dec06917793b0e0348ec297a301a45e8405580d2015202bc06900ad2f4e0348bd280f701a403d530785d245da982c0690812102c164817d00f54c0e3d9823f17b20ba41c053018fae20cc97fc5210f4d4bf60348a57002e006c00c80470f4d4bee3b287b30efd358e1f18d62a5f301a436886cf00f536f63358dbca5ef0eac0a383b2a5eb0be412552e198421c1c33c8113022a22f432c85e31e9a4b841918411034e0622979c3e31f4d4bc61e59036a09b01a400d904c9c0b01a438a87171c094bbe5b88451162d4bb6968888b07394bae573825916a12ffe1e18bfea5d31d743b085b10c29316e034870718b622cc2438bd30cb14b9e48489209ed711145ff486190c23daa837c069003641ba6f2c069075e1ea46f287a4a5cb1ac460286ab25c706a47d152e1890a102419188bc9d8f078476352df8a1217b42a752dd80d21b4c36a807aa5b7199467752d98d9e1aba96bc7f30fda0c8c16952d580d2006400b801b13194b4e2228dc187863702968c2590f821e5a967c5db09d21642965c0690b0e01ec36681770d592fae3ed8beaa583044c1d95299908e22f27d1c1d71f453a463ae88710eb50ce656c833915b64a643fb88950d66110c45386d9215a3a4456792c11dae2b32960cad906722b6c94c87f7112a1acc22188a70db242b404e924f159619e432d86591c7614942ea8eed0eb21d6c31c84b3027e06ac107529986722b6c22188a70db2229440890ad0fda16342ed8acd249e1b7c565913d159d42e619483210fdd42b685c8ac906722b6c2218ad115b2229462688a710221b6494c908d06421fbc3fa87f70b5a225c44a92c1159e42b4347924f0b222b2c274913ca15b0ce456d8ad7088631344538a11139229443e488a5064220443f787f50fee225c44a92c10d66068418086d9159a1ab42c790ad02c62b1420f906d24b613cc44587670eca1da43c3840115a608c415f9075127e26ac05a88dea5831acc0d083010db229444e48a110dbe1bac35f8acd17261ab48568bb3083e2b1294cc33915b6110c45386d903ba076494c8acf0dca1b7c5658acd22fe196a94cc1d903ba0ce456d8443114e1b6460b8acd249e307456550b986722b6c22192991596493c56692c1159e4b2c36492cf03b2423419087ef06722b6c22192991596493c56692c1159e1b2496781d9211a0c0456c8c4d1422294445386f91726255c49d86d90d56058c56887f7112e22540d086c300ca168485c8ac5082e2b1c23a8ac306ce100415f90650ed21e12967c6ad06722b6c966c44318554b2e19c8ecf15b54b260be840ea5830ce46488adaa53f0b243f752998cf64a7c84681e125314a7e56b833915b6110c52889c914220c04194832506424064569929f159e1fbc3fb8ad10f662f6456c8897112a313445381a105ca1afc3758bb4a53f0c841948ad70fde2b443d980690fee0ce456d844315a22b643b2877f0a72225427688a715aa1acc31c86d90c223b0c0d5875aa5371ecc569529983ba196a659c10d196537563ee8dd4a51f0384083815aa4f30f1c56151ff83c241460ec86aca047231493e4f6d890611e45628ef5158d35266a483ae86730ce47b685dd11621fb438a8acd0e162b3c3fb8e4515b13db619c88b103c249e48468ac70642121456287ef0fee3bd69558ad89a2b122c244908c97132b243358aca86730ce423c8ac709062b148ff8ad915aa3bd49554339a3fe2b5456c844315ae29444e48a11158634545698b89251e408c5628473158e0ce456887650ff231243bf92c91eda1684479892b20a20e643cb836906d6134c46c505184b2) (ReplayFast.packedGroup 6 0x13b485f87ed24861c5c354863708760f9c6828e67036e04749dd80d11fe226aca308a0a9a0b0f9c0f2821502ba03a4a318b0515de2c646828ad6a8c7382c7ae946328cb2bfc55593fb20ee2c02a31cf07073611145898aad146e2b1a97bcff101293f26249945728be158c2af94330fba2e94415920f248622d438b8f1b0fde1aa431b843b25ee4eec7f882c52436005c7e483b2a5ef01d40db8a7f25ee0852a30c9951332263420b8fe71365517e415945da1c61fb2a2dcb3d16d233bc5965459888a2bc2808c8d31d89382e7059010a8af1f5c6a790e31e3551560ed93d4a8a728fc3cb5451952a19ac549544f906a51361a793d8a89709ec1d95449802e3f2452b83b2a88f2bdc3388afca88b2c1c22d8af0a887158c2af8758a88319e462e543f95fe112c589543d8302005a2dad0e309fe16d4355543b960e112c58d5439847a2b62a1bc34f110550d600b8186a8671c0445f86c90eb142fe5838b73157e2bc458d83c5088a42faa18caff162642645684dff960e2d5c58d8dff15b150be190831b05fd50b657483bd15a150ae16487f2a853297c0204db196c62dc46d88b76a84f1f7427f54258fe61fbc2c68811114a4da2a11cb3d15b22bc460f8aa2a8431c544208ed0a83f1c4432c541d880e1ac2a0dc1dd1e99506669c8af8a82f2c146d48ad6a82b0f145e148b1803e163c4585413848a2c22a08c6cd00f5503e57c80f3151d503659190df16a1502e1178096a4cf230c93344938c62124aa04c78316c14dae20e8417158d42fe5838af116d242fc55f536595fe30dc5894ffb86524daa767cb570cce2cf2458c6b1035207640c34493916247fc2498ecf2172500c9b284431ff613e4a024ffba1c63fea458d1ff09263b3c85c940326ca13b445887110e2a2e443f6874714b6438c9238a7713321d94700940913313b3e249936525462f1c8dc89990592502c3f78ecf135d502e9b28493178e4a8c04b809923fe38048dc82c90f5e4a8c04b91ff01320114023924714ee1d9427687ef105636c40114ffb8fe6101c35744ab9dae005a249d0b926ca47fc7fd862d0672124ca058d31002d124e249848f0d56163452d92d51e9a4da41d783df0956063aa05c6d926ca47fc7fd8443200213e445389aea003438c357818700ea4b5a7fdd0b926ca47fc2218ba525aa006c00b8e01067200c420e8ffb11624002a04c01b002e1ebc3c1877f0ff2008c3ee8995047a4232a03c36107054f9e5af8b7516e64f9c5b35405985626baa01c0170bba40229edcb0516ea4f6c55e53ffa7fe2c1a255c4ad095550065838b7727ff2afc6c08ad8a0c72b8c8318ab0a7fb2c1456b836107f5405680a89c0a1330d8484c448d813e12329fdcffd15894fe633c93f0a7ef2bcc1de8adaa7eb1c3c9f9c01b002e3c629f8c65b0cb23d340898525008d1d1e2aa93f08e8b1d143a38882a7e3139429653ef819e04629f6c24905fd4fae00b8022970f2e1c57783b716312e1e5bf8b86a7d308c415753d5819a4f529f3c53916d94f96589842715a14d969b291ff217200629f1c33b16254f86105807a85970b2c11753df890a121c00c53dd914e22949e5881327994f6e6c08ad6a7b3231444153658b1a1fb49b286aaa7af091458353d5834a061a9e9cb8516562cec3328b549a672cfc5b58d33165d31d61b08c74a5d74bac55a53d18ac6155432c4dd986b237629e7cb77167a1b945ab53c5a78a2cd29e6cb510dca2cda9e5cb7116721b945a953c996ca142c59453c796761b945aa4b7b96f62d7a843cb59210e2dd29e2c6e5169d4f0e1af8398a7830d7c5e153bf876a0ef41d791cea27316748364fe1a272223c2308fe0a77b2e5c1cc5251a4a226629ddc07b0b0e3cca9dcc1dd03ae10429dbc1d7019e047a9dac07700f210fa9d9c8c524cd4ec63d98f8ca75f115c22c8b92a6d300649b45003918a400a9d6c7f90f014eae1a593a988ea13329d3c3570fb20ada108c4c709960f8410853a5905a20bc7a64cc38c22330a9d1c61d0db6199c32353a18cb2196c295810b1e99488e0f881f324454e4e4a0833ca7070734953808d12be11a295bd2b70d313e160b38f849f570f5c7d55381864a09f29b0c71b26c14dfe68c8bf10e361c647a653618e32295a9a7c8c111694b0608283ec9e47122c38688bc9b332a8c5b78f2316ad345655a87d116a522b645687191a2a22bc4558d991ea709ec1d9937f0cae3cfa68ac8ad0e321c6c41d88b50912298a456cf53115a22cc4188d149ea700749b08f530912122c9a84f53a6c222f43d092c0915b22b445e93811c624e0c33048ad8912122c456934f26a2298c04c8f53220f0ea43d64d1598e2331c45b93931ebe110c24184890916345496a934f002e29cc4ca910700454e7e48b816ca73b04341f083b0a73719ec71d5399928e33da9cbc1f3084e2e8467b539584de0eca9c9c4890916006a9c8c26f07614e3e1f193889ea7006c2928f52a71b122c08783b2a5ff211497f538b84e62faa9c4c48b270f04241d85229906248a29c2c58f0fd94e0e2948046a703045499e537fa30e0ecc960933d26ee010a8c3c48b230d4df61f18f1102b14dee2958e2108fe12045315379822a11dc1d953778a521eb29bac3df18594dce236840aa6e309cc1ef87d926df3794959536d822a4d7277fcd190cf6175c77f536b8636220a9b4c0170036)) (q (ReplayFast.packedGroup 6 0x2bd29e3d3c716e95066a2f8dc528322bf28c1c7030d5a3f240e7886510ce1d7a155d1830556132a926c58d24990d1e1a382fea9734c6c11754b78086011400a54b595fa1b9457c54b395b60f3458e54b185ea10faa57d0bb20d9502e2c686ff0d5521263f78da128162122a56c703245952ae1ff94a987f2529e0e2816ea94b02dc2848505172d528e02b83e9055d528642e82e310ad41ce1ff907307f552760bb807aa937005c0bd8b78a933109c57a50df95c22b9c57185f921bd525e15084c4a0c72be45718b0d088a418a86fcae121be2baa604c7ef181251ee03a817b012e0b4aa34cf7914d94f8e5828abd16ce2c6450f8aeea2ab131c26583e51c9d3c7e9ab82409a0b4f8c55b456386ce2bba260ca631e7e291a25ec0cb00850bbe17786c9097a1c0c2da86ad0ac6157c8aa44bd9a0a0bbc78f84930f5e12f436c86ff09821f8484284ed29360c7ca4c8cdb1b62229ca348f9128e35274583546f8fda0c8c3f944c185de3c7c25e86fd0dfe1d1c68294710982005c00c92d526d22e744d544c1907e1fbc18f87ac897b34141778f1f0d92124c27687af0b6a510c35586ad0ac6157c464858d0b0e1d6c0d184c1097a130c03d8fa3286a0eb416287ef05fe204441f823128dd51ce1de83d3151951be6d888a5288a51cc57f8ba315d13c7e3648701174a16d435586ad0ac6157c2c3875b039e068c604d43516f3521403d42ef9a0a124c27687af28de51c460494971e3e027404d871303be075442494a316f251ec46386d90fde0bbc17584cb29412de604d8b78a9471b642768ff10fde29fc1d99498a94336c445394691f2252765628fb7173d3c7e682946f28e23024a4b949d1e3e3b84392549ba9361fbaa4ecd0528de51c43ef85550ac63024a4b865d0db213b43d7949d02265266a4c8db1293e204c5768f251605527e5808f2515d55276682946f28e23024a4b870f210a1b6427687af012e5184a4dc8112933228c6d85251848e0aba842c01724a136c65b190851b6149467008a77003249449b45493858a524c04b549798123414a3794710fbe157c2aa85650ac6124c2769421283e1c5c31b949728fe3812a4bd4850e2e210ca3087ed0fde22d404b824b0d5229fc18b88cf01a20abc66d83e5023952564218f56a92709a4117549195d25234568548f95da2b54a46c3bd070551fe00b947ea917518404b547f9c0229dc00c89992117008c3fc92fa98133414a3794710fbe15542b28563092613b43d784fd28fe4f9c31886370cb21aac356858d2116522c03d8fa3181250c4778547b96de2cf45b48b571cfe2ddaa3bc247045d3026249944918122c1c59e8b5715e2328c5bb543193fe05741f282129813061c00e84931a0a51dc1a28163118e1f7c2b284ed0f5e302411892f5054e131ca184c09a8ee0b143f78327068a302417f82af07ca10ea845c09b10923f22604c7af05aa058c3ef8283289251dc0c38e0b06020d1416280b50fde0bfc4088327082610eca3d8897007a3edc604908b07fe0fec11082bf127e24f446f893304c2098c1cb850f1c81522e0b188c702ee069c0bd81a3289251dc04b931b28c209a4117831d0462132ca188b6f16d22ddca228c0aa86351cc5b1943f286151fe318947ea9130b1c1175487960636a456a54859086520e16287eea903060404a54738f061e1c3b29472a8ff51bca388d050fbe15542af942109fa159414184930f5e1aac3568637117a22dc40888430fd6233ca3b81cf03ae05dc0c089ff00f6025416a8351048e0bfc1178413049e09aca3d947d96be3e345b3547ba8fa3e34a3d8b68a8fb28c45748b5b15a22a6c4f38795077a40dc468547b9f1a2c045b29479a3a62b4aa3bc4ab1c0251d6846801925aa26648e98022a8e71fe45b254718fb63b5487184ff0b6a1fb496c8077107e076ca1a48ab915639aaa37cd050fca1f842aa849309da1ebca38946f11573b546a787171156491c3f7831f14c551c668287e1092613b43d78e6b28df50041228aff27f63edc3c35449a8924fbe13783ab07660f8c9f7546d908e09c43d6546b95d214e45765469962a50fc58d94678a722c5a9f0c34b098d40068d78ace9b572bd42288adc9a0b18c46d58d0509da4004395858721c6509c2b187d727c250161029170a7c30914a3250019a0a124c9f0882f10ca4c2c4168da1274a00649b492d50766400450387dd048a116ca029442a7c336ac68284ed0fda161c87194270c5a157c3eb946527c20912a31c41d07fd4f86462917107e64f82a30d31b0fdd36ae3188daaa5af0b1c3f94dab9b56509c3ee807700f216a42da86af1e56007496b4dab9a0a124c8e2855f0fae36ac31b92f710222194a3086d90e06518aa30c5550ac61964a219460a5ef1cac2c3809b1f921ab40ef870301a24bdc6ec4fc982ee060497b807a9b573f24408882f261620b46d093a5003241bc53b8999076636ac8e74fc98fda1fbc2c68587263618dc90d843b258242fc7e48097062e0b14441807b119605ec356874f036d4b061d983ab2582010aa31c24511462c22a30c24515f22bf469c8b08a8bf2c745868d391621515e7e48e00a8ab01ec16980e3012d50ce35594550d5d471687191c50fc534163188d049f93005c83792d5209a42344cc936b1fcd34164158493269e3f24249945728be158c2aa941f0abe50cc3ee85651056) (ReplayFast.packedGroup 6 0x30fe1eb87af04ae1d94ac18c070fc61b640a685372b5622843c985012b5a330489d8c3f2b1a41dc11e8aceab5b1b64ab293ceab571b64452881126324a8c5e391b91fe226acad2d0b714094c6694f92f8841f4be416495a50fe1053634286c9182e498c98c940b254621b443288c50346073c177814d041e518431c80e1008d56a600b906eab4f1d948c883d7070234dc83b84250b463f2a2e0c5c10f255696353840eab47220c3f7831705ea0d62ad0d13b1982425c6478f93114d567e84b8f92ab3b25fc2fe559ba62e3a0aacccec32a2d565e417834f08de1d34265559583e619d495687410b364beaac9c811253d3ffe7ff88a5060e0c44148559190160bbcac34cbd900a32f2ac7c6590cb6147c28d811328c25432ac6c6e90dd62e4c5d9958b8d8210ac44c425784ae207c7c655898b4a1dfaac3c80b0b0e1b2c2dd5585885637c444c513b900644ec97d5583807e00f43cb558194a255fe1e8911caafb161c2dd52a9866a4aa2abdc0671766260c5c985fd2af3492c39f4d6f8f5e13b46b782eeaaef2ecc2fe86c103e21cf2abac5cb0c7e13742895573918a08346615571839e068c107556f8c2219fc3ac556d8d92498a61fc8a30f26229461f84d32ad7259427a556991461e4c28086d92ac93f3640e8fccaacf11b420455658cf619620a6cc170c221a143649263263221b40e781a305de083c2b6814d0c715146a288ac4aac7041402155618ed61e4aaafc6610ab6196aaadc6fd2ab555760d486b09d7b0cf442e4dc38cd6142c6e18ebcaab7198c32c8fbd0cb627ac78b86ab0d621b347d1555995920ef4570555780962a92aa7c8e31306553a894c19f2251555620e836107f1554e47f91658eda4592aa8c3d107b62a2a841c2572105553e2a6854f0b3617faaa6c16327f9552e98b9372aa934c5c35795478fd2103aaa2c43505e2102293ad27516e9550e97c86aca807500c5e355418e2a4a0aa9fcb2d0a162cf2a9ec837110554ee85c81e1209954e628d84eaaa030614a808bc68023455c008840aaa6f1d7c2b3875caa6b2044618504d802e4132a99c0190036005c9a5866b135954c6a0891b8aa5f0ecc503552da1723a0aa08c6cb28214ece34093b2aa5742e4a93552993d61982a93c82f1d3d48ae00d8f4d2455541635992f911321cec16a9504a9f311bca7c5525885a22624ddc8a711460c5435992f911321cec16a89baaa47207c47d552191f625041a0551f84660d8c1298226aa3b162400d551b8d0254661069318aa2f0fcc03d5515988234ea9e0c9ab140e266c4d98995078a4f02a89c01b03061ac26f7c6590d0237baa88cb19084e2b5a796cf2d20155166a2c8b06aa1f20ac5c8550d808e010c32f550ba62e0b2472f82492a130d5498b82feaa0f4c5c2065505837e4812a81caeb1d6234ea177c63105dd1a96352950188220b2497c54ff8e1e1c4c00d54fd8dfe1c0c00d54fb88120c5c26354f9869e132aa7bc35707be131298cd3190eb553be1f683aca9b3169444b42ef85de139c424542789f21f921a3d46d0fc90b0e21a82c3068d49d65778451163146065898c9915d1347e137832a915708f455e45d78bae179444148498e564934a37801a89271e5c44492da85df22ac17784931092460468f84ed29b216a497b92751e82538a68fc8ab2302124c177884925ee13b468f900929c5347e24982ef1a3e21228c0c2ef29de4604a1385a929b14606a77849305de212497b88ab0fc6157c8c052f7a4f61aa46d9518189da53642d492f71e82460297bd4d90d52104416482cf0fd601ec21b81b123024bdca0154ef85de124c72f884905de124ca77882b1a3e1fb2a77c6d929de16a49825275a9b21aa46d986d908220b24167807b036253dc93a9402a9ef266c0118c9d135d53be80494ef0fd95366a6c86aea4eb077c0684f418e2e06145df9402909322ac177849309da1aac35691b90b5216341648f41284e10241648183178e0be4424818324ea53d6a3f904c9e830bbc8dc82c90d5a060c355858d1156124c2768409178e0be48c08f3b1e8200628c0c9ab23022662a79ca3516a22c541e6845511f634ec4a081f119ed53c6134832aa9cf09ac1d582a7045d50de41c88c1286d47160218045076a0ef41d88a0691570bbc2498ed5226a471445582d10032060c20851c58fae4712455c8ab05de539c3ed90e30b6a40243f686d929df32ac4d754e791560bbc89a84ed0f5e539c36c94ef030a500c0ef863701a153be01189af13b6228aa73cbc71356008c4ca899929ce2812455ced5092622ac41d85551caa14b2a76c5e10bca1eb2a75c2cb04ee0062a74c29b065550e6a1c8abea9cf1fe47f252efa5de2bb2a72cb1508a22baa8e2c7d92389538e4d9809701320254a3f54e19b122ed2165c2cb0031537e4d782cb26d15376593866b166d536e41593baa9b310143f94721813e1c82a6bc0970132025484254d58a722bfaa69c27b075553465538bcd1585403e8078ac4a99f2d6c55c8b15145e2b4aa66c7f92555532e5178ad8a99322649b58ac5298f33a457a4dc996d22cf45b78b571b922cb2a4cd36b29322b12a62c1091e99530e37e86aaa98335743cb54519b8a2b1a0a1c3ab02860eca880d451220219bc58f54af8336129280ad015295d52fe5818b9d15a952f60678042a017402c58454bb9602112c58a545f88a2))) (q (q (ReplayFast.packedGroup 6 0x83426754a38b1e289a917caf7186e2c2a1c8c6d907223766406942887231b640a092f707222d84a148ad1245e1acc5e386ad0d5637644cc52338b0e49ea917c079059233a444c8b13082654246e8824713310e4636c92f702821f743d7839128520b249178b6915a648cc3598bc70d5a1aac4cd8dd9830616346ec523380f233a444c8b15082654246e88247133548be36c9429059248bc7f8923328ed48be36c942906a60b2403c82d525ee55240c295011ba21ac421a82f90b1a232c30988831ff64c2c917848101c20a04a51554993c626ac01b8961130a281437486eb2276509675b94e087231b6497b87dd0f5e1a3c39486c9182e502c5e391b903060b546ec899b006e25844d589ad130a28141c8954914150e46364940b1bb2025c1a982c905de0e4446284352a120a9c2638443284955263b28b9f079a33a4401906d2b0a22840e684530f26325c2e586faa99f110c208522faa0248bc00b52f78b1e481ca959512a59305f435852339022093c9d84dd9aa5600621c8c60f2b0d05060a083910fee19ce55e8b5f16ce35dc56b439182822af45af87e315ae08f41c886731bb22c14a6782449bb319cc3f18141157a2d7c56b823d07225602339c7e302822af45af8ad7047a2dcc58c9511145e4b2458295490ce64e943908dd90e4a07840ef92f724653766465858d105a181c2eb87f105d637629d2d3a52a024e14416882f209a50760c18010a70b3cec9c289b2a74b120423f904d0b1a20b4a0e87f08ce719ec9d287130e1e19caaa4c6c9029a502c3818673aa5641321c8cc3f16e60bbc36c814d048a4f1c582867b07224e94ac793170ce6397caa4558f95ae544496453a5aabe04549d2958eaa93159c4d99539830a540461a84110e260b3c00b550ba4961cf2a67c8a7299e016458254cf8c22564498b95af114d4b2658c89cb15dd35060338bb3130635027e2c81d0a221e4a6a0cb930bfa3502768d00509e919ce237847120990e4641686070a3e3b42107c48108fe41320a0c7e3187e0e440a087f7101a3b0c5b092f915a22e7c8d78b1325922bfa0a0c391156e2d6c5188a710fc6212c5b08141169e2b4412283d115fe3adc10788a32b02323c453881f162611545c98b9f084e33a448489770d7e201c11c83351a6e0e245118672841f0e440a0824515fe1f8c61f86d91f8a083c40888a50886542ca14d2f923713f161c88ab715a20f440a0824515fe2d3c5b08a3114e227a458995ab173e33a4229872f0d7e4abcac645678b1e54e21c8c7e3187e212c1c885670fee2034436886f1d864be47e2824528522da45698b01173e4b2458a54298fc6091497c87f70f5e1d94a3292c928515196562919115554b260be95489f8b1fdc34287630416068c0d581ad0d5e18e43f484ed2592519497d94ce8acf0e443f18c3f05de05047e28ab916d209145698b01047a0f444518811114e56042218b15119636bc2138389260a034c31c85672b453f163d7884b0fc630fc1c8814128523f1412295811555569e2369304ab03229c22195b29f8b1ebc3f1839102823f12ab4d24115893f16122884b187e50a424a85372b02229c22195a72b664fec56293d707a2095c3b29583180e44ec66095691d6e048447b8fc511e556ce61f95a0ab4f2bf4ad0d317260955de33a8a48aad3330489d8c8f2b422a3c33a8e2b2af550a6a1489c5141a293455f8ab5155a3d7c4518aa7103a207c85b913b08aa32f475b8bb4a8531d9429b82451ebe228c40e881f180e5604ac1942916222b1c58d823d1d6e46948a0957b11ee23cc33a8fc5928e23a40278fc4a853229c221876508aa2e4c47d890912ee25fca148b57160e2b64a1c919120ee569c2d18365260a20242098061066a46c451180daa85344ec6608bb32aee10ac5678899283308f4943c19f071136be35992f911320b24740414185de1f8c30886850d920534a0586390dfa1c0ca9a928728c21fb42b6858f0d5201540a0942887231f8c61f86d9029a0e449e6867b1b5e203497c95431b2a4f4431c4daf8fc630fc1c886d9029a50646d78245160136be36c8c3f041e2044416882f114a29dc2218daea8331f8c61f839116d21b640a68b5115722c541eb9419160252ec20b91caa8331f8c61f839116d21ebc55c8b15197a0f5c36c814d16a227b451a8a752b56114cac691a515a530fe40585870c1a13f436785ba87231f8c36c814d07221fdc40692f923721ebc5ec824527f50e463f186d9029a1ebc61f8abf156a506437586e9149a28346c4808d11fe257c4b88391048a2aaa1c8c4950eca14dc1f7820f10223e34452879308ca55d41c8888ea833293450689c5155a3f3689d8cbd1b12563261fc7650fc61b640a685370f5e1a3c603958304ae30fc24a94191f9a22848728793179a1404ad68cc1227655a453686e52aca2992ab4c5cb039a023447f895f12e21194aba959f111e1bec1b78d649f9b1d94ac18c07114a09149eb9581158a2bf46608eb70dd63f32a0cd317041e2044ad788a4841f4c5c36c820f23720d541648ff127d9083e98b820e987f1ebc12b87652b06301c3f186d9029a30fc58d8b1114ba330489d86e90dd62e4c5d98eb7158d30fe3b287e30db205343d78c3f2b662284ab49418ab670f5c3b29583180e56c412293d7216e2b12ad8c0a70152128a61fc7af2b0230faad7c4432609) (ReplayFast.packedGroup 6 0x2b7439f83df1f4e2a3c1e98d92a4072bf4a918ace9e6351a445382830f5e1a3ca5d943b0eca301cac18c8f22764a4487c952322822bd422a930a9e2f19c4a238f171f223c945888ae707ca56aa1cbc6530556229c22188a31022567c0a087dd0d923cc41c89203072e50ecac89444a407110ca4f959129750e5e39488a70886228c408828310961ebc3478765180e560cadb8c8f25225644901952315f22b742858e2f072e31fa948d13b191e228c453831521f2548c8a092d915e943e687c8ac48e8b0d4c3a24f31914e110c45188110fba19ac33b8f3115f23e447928b0d2b222e0a798d55b0dfa3cc4a8d8e328ca756cc15581410f5e194c5b487651ade36bc45188a71022110c79d8a05030a5404a9c915708161c8497c940322aa077c94884409b5f163c6bf817d0da21aba329d5b32b3e0aac0a087dd0506212c3d788a3114e204422183152b6a51a46d795af0ca6455494989ed15a62cdc5a894e5162a45047d88e2b1d8a0e2c21383cd08aa2ecc48194f3128617349cb9102a527228c40888a7088636bca348f3b062a212c3478765180e560c647913b25264504a7fd4ff1d8a23ec22a81c91c5e2c32a7fcb1125b30f34a735293888654145658185201238bc8ab858701d24a4403d46539146204445384431b5e3ceca9c8653133648562c792a3242a53fa329c8a7088654e445188111b5e51a479d831510961ebc3b28c072b06323c89d950522824a4c329915586ae5684405858725b216ec3f8840510ee4552949d5391e7639d403b8d7f1e31194e22182830d1e19f4adc8ec511f6118c22a8adf14164a4c32992a2ab732a6458883d329cd5416ac19469159e26aca82858f22c235faadacf3b0ce24f4ca9c89e30b1e1fd451382cf29fe50a2ad9d59f055605043ee86c92b5e2ee43d795b32b6a2da21c8c6c90dfa19e41c855b595b22a0452089f90d921ca442588a3114e323c408881f088639d433186790d0e1d5459e8aa31636142c71783d308aa191caa780c311fe434c092802f11b156ce3ee86c92b5e2ee4394828310961a3c45188a71022110c18a8e750cc619e434387552b6629d451a89ed15a62cdc54e8b1522820f4c6748b9f0b4a41b4a738ead111a3102ad9c8a3114e0c544088bb90e52212c3d78c8f2276301cadb95b3228256d2adbc0ab014a2994285854eab6b110c5dc87290d1e4c14209889711321fdc836818d253e01eaad9c7652b06110c1418a5115962a2c2858e2f18fe38b407481c9049e2b0c046954f002a251c0958129158e4c1465e841319ed56be17790e322c23b0aacfc2ab02821f74596959f15922bdc5938a61144227646479522ab3f05043ee8b2d164e0aac4258ac92b3e2c8c89d91411d6e27645308cfb1646288464788a3114e207c22188fb08c611545708b0b07be55ecad5d3d31f4e3c5aacfc7dd15922cb45938765177244ec6b791412b3d568e23695a0ab3f1b243948ac9165a298451089d90506212c3478c8f1146229c408881f088639d43438a9307a6539c585875586ae231498b84cb0eaa082cacc54e7884e539a73ac639260a2ef498b8e74ab230f7c1ab87dd1772231426684c704160814106807b2b32015c17c8609055e09bc52b552386c2107489d8da90c56229c8578f931276067c0ca8387046e41caa73cce908aa41b49ccc08d03364e62711c62b2b3d2ee6307959085570aac5b986d902822b5c5dc8b051c464be4aa192a30d56161c03d817702f626cc32894e18fee46ba711cb670db20b54406918316aa2c1453e8a3d13ea505c35f8e2297732b5c5b98a7d147a27d436c9429101a0d4c9d292f7177210d458c9275170e42daa41c6bf1006225284ac3111149388e37486eb212e567c67d952311492ee61648dd12b0e26ca315c80521290e46a6189eb0cb10aae1c8862b0fee0aac437cb6115fe46bc56842ab8c563b0c406886f10da1fdc1c886d902821ebc97c95430d564a8c0d3817702f6068c2c687e90ebe0aac5b48a051c022f641348bb885571ebc44b88951c4646bc9b590ad0555388e57e8ac50dd21bac35f9141261518ae1c886d90c56388ca4192f92a861aac2c3807b02ee05ec3288998a90718ac1c886d902821f743d7947b9c464be4aa186ab0b0e163403d817702f619444cd89ad012e51ec3b2922b0fde283c4088c96a6a7450467d4651a40e194400c4e2380424d4a3c8ca0b14e6194641794608c570e4436c884b05aa18ac4f48a7116c22bfc8c18b4f212e2b446d491af0d7e40e2315c07505aa0bbc1c886d902821f743d791831c462da45968b57279e1d9437286e90dd635fc56c9483140a02d43c881130cb619844f5852f105a194431594e101a11e4658383610ce22a0452089f915e251145d183bd07323dc440f8d090f222e5c5c984ef176617cc2a354e18d4e3ccaa41c2c71fe22044452844329ce51126bfc58f09d635fc7994e238db20e440a094e10d5a520c432c6ad25460d4c03a8079030e388c7e481d9039e091c163958710ca10ec26682a3045d538636c839123060b543d786b311322254401958f0dd21bac9858da908422b4c52889c914225382985c9d12615563e57e8da9159d4c2e5628a1914b25094580518380ea01e43648c172546460c9858186a9070604985d30b290612aa711c0951c45561e12382c705fd56069859482aa9301342a8550987ca)) (q (ReplayFast.packedGroup 6 0x3b14469825d15e60f7c23683b09b5f2d8c3b2870f0e264da42378daf105e54e479d89ae922b04d435387dd165e2d8c3d78b7716d61d945ba88db16b219c492d8283029a1b644fe8a85163a24545848e2b082e4aac40288f31766242c4a18adb29660d849cb8d93911e0e0c6abc0bd01b524563d7813516c6053436c86a70fba2cbc46d8b7516b219c45bb8b6b0eca2c744658d6f148a27f45428adb2966109c8a08daf122a2cfc69992db21a648043109010922b2cbc8a0876524b629144fe8a850e1e1c4c9b4834d105e0b3c48a87f71d861e0497d818d046208dc2778cfb11a6549c05a832529bd245644190910fe1236e09a86a716ee05345b18b75122a2c246ab86ff0e064da43ee8b2f16d61bf459f850b0cd61b64677864d111a03a45438adb27ee107446d8383154a034c34393349aaf04d448a8b0916ee2dac5ba8b63029a1b6435387dd165e1bf459f866b0e5227f4542868f163a105c44c8897100620148368cef033e223456d94b3070524563538135029a1bfc3819369069a1f745978b750dfa2cfc33586d916c62dac3b287af122a11bc5978b6b167e142c87a8d331022093c7474915826a053437f870326d22ddc58e8adb173e1fdca9546a7826a05343f18ac11b262c24353824516c62dac37f87030c224da448a8d569b271f8c29b813515822ddc0a686d916c62dac3b28b7513fa2a143d786a71ba22b6c11e83d1232230fc3fb8803100a4c5c17787831b5e364c59f9087200a3b047434d938e1e1c4c6c94dd18d4e04d43f1814d0dfe1c0c3089369122a2b045b18b6b1aaf35dc56d4915869e1fdc41793d88d4f1f8c29b813515822ddc0a686d916c62dac3b28b7513fa2a1442587af163a0f5c6b78cc10d4e2d6448a8aa50d122b6c213823d0712034c4aed1d919d1245633a8d7903e61afc360873f176626042fe88658b8a1702353cb7516c62b0458e83d716ee1a9c342863901a6355c56d46a78dfe1c0c9b486a30d9a1d54a08414d826a2d8c3d78b770d4e2c240a687dd15b646bc6d487f70d6651ec43286ab0d5a16340c0958126d1053609a814d0d4e504a0a6c1350d4e2c245bb814d16c62dd446286c92ada2cbc56d88db122a2a9246dc361083a1b245b58765148a27f454287af07a6223c6b7925b260640dc6848bdd070633ec11b80d311a618e430f8679167d1a9e09a814d0d4e2f1c6e892a3262e26bc40592328d4f04d40a692f9086a203416492f70d4e103a0a6c135029a10ec2099429101a4bdc46d91dd16ed1a9e353818525ae26ba46dcbc7135e2574328414d826a2ddc58e8b6316ea27f454288db1bb22c2420b92ab0fee200c40286ad02c605345ac909719f623cc5d9892f1216250c56d94b31fce0d841c1939720b241ca0a6c7af029a460ca3d436d80120db410d83f907fe11240b74dd9826a236c6e8cbc7254626bc1688e5f081e07640be8ec30ca1236e5bb8b1d0d6630dc5848dd925ee37443288d93135e163446d4dd18306550c164840e9b2719449b489af059e3742603c31711052ee60f08ff693770d3c417874c922b1a1ca8c490f803645123aacec3105e3d5a3a2d31708de132a390c3df14a63c14a5b4653882a0f3424f43978f06168c40442ab833633da0a0c8050f020b9444b4135826a194c582839702820aac5b98b5f16aa1ebc3ee8b2b16ce1d946478a7d147a27d4453925b1c45194e1cb8135055605043ee88a3114e204422185f3030a5404a9c91570e424be4a0195af2012077c2c38a5f0d1a39d22f9cf3b270a26cc4068ec30b1e4be48b04397828204d41558397160a228c4538f911e4a20442218b192b222bba1cbc1410fba04d45958b670d922ee43d782ab16be56bc56b86c90eca323c53e8a3d1146229c408881f088639d43aa8b1924ea115447a89910e522dcc347925b19d22e7c36187f7031a4e943a2807a826b0aac0a087dd10961ebc347813513d229c45188b5b164a2d841cb8b4f0ce238ac4538c8f1f62110c2f98aff287e3c948578f9315d2246420f889705ce0b743298b3525b638bc568888d20fe518a329c3df15fe3e9c54d8ad107a62f722f9c13516c20aac3d781410fba2c944258397169e19c4453844316b6228c40f8811146229c44f489bb1f62323c141868f2b5e2b442f98b3522aa4b6c58994ff111a109c1e68ebb173d17ce79d9539242a26621cbcb2516b628c453889e90e520e4459a866b0a1638bc87a88a7191e33bc869881f0392553c444888d0c4223d447f879711b224545e5821920be0494095838515a104d6329959f055605043ee87af1146229c18a8397026a4f4ca3485f3146a27b45b48b01166e2d447c88eaf212e18ac7d88d3b209217342e38c63025219322f9d3d328d2229c22187af121e17cca1d490f991e1d94ac18c07114e44ec9018e23158a2be48a08e2f03924c2a2f9d445167a142c7178c7f01d2093c00a4135872e194c15588a3114e0c54221959f02821f7442587af1e2e51a4798849506ae17cc51a89ed16d22c04a4f8b511d5e425c31583df1f6234ec8248c63214e079409a8131098a104ca038ad28be7212c7989469114e110c3d78765180e560c647890f15b22c1c5ab944506c20f7c7d38aa307a634249818f9309e617cc8d6877e921f323c3b29583180e51a445188a7062a110c141913b2406388c56291411d8a4c2c48784632496) (q (ReplayFast.packedGroup 6 0x122ca6490be93c7028c45f882b0f5e35ac3ee91550db21c5438b87110ca24f4ca3493191e8221244d68791133726ac4f1899b006e26644b08a0f140a142c96d83cd084e00c48a0876521a61e5c3108381043240428aac82b253e50a26b5c0a31ebe455497c91b91e8221245d287170f2219444d58999132a28142138d6aa333306438a8612a30701dc03c94da9093163c42451619406028a6b5c0311ad54556051882b253d436600b93c09417282c50250858e2222ca82cc47d0e2e22e2505c98d186e282a804d22f16593fde08380429f9b20ac8cc4f57902e3e3418288589e63205c42790d917253c5eab5896e9d7b2b3c33a8a8a9d772b141e98a8e9d1f0c7c11682809d1317643f84e81859e103a6d8c2f905ea0aba4d7cb15079a2b4a0a7c6170ad904d62b389af030a54e461a847108de4da2051c0a30f5e04d45b18b7116ee2dac3b2814f16b21f7c56d87f913fa2a1429b8db1189208fc1104dd9944e50a22b4c2d1045e093c135879515e64fdc408839908862ef2110c89706ee3a220a7c0a316c62dac5bb813516e231243d78db10e521fe44fe8a850d1e2b6c11f814e8357110c740414f912e225421785a120d9028e09a80a30ad22d745ad8813029e4f14451414f814615a45a7814f026a1f7c3f08ad116c22d745ad8813146229c44f4849505061ebc8f88eb7114646fc45286d90dd6110c6998ecb15d20f7c0d582209a6702347a589471d7915a6051813527ce1f7c29b87af0ad237646994e7596a2199c59b4dd99bb214e43fc8a7513da2d4456993cd166e228c45391bf112a3adc8a0866710361afc67d8d3b12da0724324864d0c3e14526eccb69279e3272699ca7913e228e45b78b6516a64f2c59c87650cce44ec71581411f8a3624abd4569826a028c463814f27ce1f7c2b487e08d4f2d5c33a8aa28ad31ebc2b48d331ba214e43fc8b5115a6228c8df86a7112a3adc8a0881b07be1afca814d339a6614e464285012b59374664e8b688d4f1a9c3878713112e229c53b841308864f822b4cb5315aa2d945b787af1ba22d943b28b6f147227c453c913b1ade450475b88a3114e323c7c988110ace110c2b48b029ba328e44f88a790dd21bac89d9141284934ce5b48b510ff21ba43758d8b0e5a1afc360885f10ae225c18482e11a75069629c8b52814704d40d28b5d16b6204c45181a5026a1f843ef814f16c22d6c5ae8813146229c44f487af0db234cc36486850d5a3d9c31c82ef0fee225405188969a67204c452844307ca1a2c029820d02c2057c36c86c91a66039403d8351098a1ab498b81d727a908867828a5329ad06960a7813527ce1f840d2822115a62da45b287f913da29d4394868f112a225c8a091af114e104c0d08b01088641b46d7c59326091a9e5b48895235e228c45386b31602204495184430ad108865b48b650e52125414187af0d1e088459b86f90dee1fe44f68a3514ea225444b81a10146206c47d894113161b0c03291ee844318ec5b48b650ff227b451a8a750e521ebc3478895112e4a9c35984130146206c45086fb15a6530c0e591af1bf6161c58095a715d5028e0d0885910ae229417090f10b3a028a0d2c1350d4e088409a86a716de053c3ef87e10db234cc34286c90eca35bc6428c7d0c7214041278c170cb206946ca8f6706a20f941068053055e057c4db82f9276e559c7d146a7829e04d49f387df0fc21a9c34286c90a7228e44f88a790eca35bc45188a7191e2044a05844315aa548c5818e751d3e182c69994ad29fa4212699c6850d9213f430586390eb6305c1068f668d4f1b6434286c90eca35bca0592a30c72305c35581a5019a3d9c2c394d707ca0834029807b02be091c0eb86a68ad33ceca9c94d683574f442b3414f826a4f9c3ef87af029e06ac5ae8b5b1626204c4518813169e2d845188a7113d24aec4528453213e56320d5c7af03562d945b48b1516a215a43fc8cbd112a228c8df88a70d7e1b0440d84551a7515a65a88b6913da28d453a87f9197a225439686bf10ae206cac641ab83562dbc4098c850a0256b445141ab8f5e14e453c89f114722c5c5a98ad5079a3f3489d90b7191e32f475b8d8924ad053e09a88c927ce1f7c3f0814f0db234cc0d58c9d16b906ae39482830d1e06ac110cc9d16dd06ae29c8a7913e228e458b8ad5079a228c40e881f227642dc65e94e6829f1a1436487af288654dc11087590c7217a42ac86050ad2305c06981ab019a039c32c81cf1b2a061c0a78d331b5e27a45388a3116ba2d845898ad1166a204c1e6842711460e0c37c90b711160d8c1b2879308a635926d7cdaf16de380440983452762215c12787f7055e0be4a964daf8a722c5c56a83cd084e0e0c1af921315da110ca244d3396ca2d6c5b48ad317422c5248ac3cd1515236e5478a91186e2a8a353d2a329264212110c6cb0c161d620a6cb390a722cf209ac14d0db204d45b18b6b0eca2dd452289fd150a1ebc3478b770d4e1f7459788db16b219c46b789151b5e2c247158adb06c245044478ec5122e24bc6e88b3f1a6638bc869862120fe234c11094629ba32b6c347870f0e264da41808dd1076a4fdc1e984751f4e2a926e8c361083a2f741c1823720ca02f483994a72aa936be5ba8b6316d61d945bb8b2f16b219c436c8a4513fa2a1456d8daf167e34cc96d8e2f21a6188412780e92282) (ReplayFast.packedGroup 6 0x5c00c9173133105968b081490fbe1f84051816511861b2460b86ab0b0e0a8421c8b6916c215743b28d6f23310a8636486ab2546305c3f387eb05de46649658181012a10ec123822f0542561a21ccc17087215760ec88bc88731a14364919905de157c2b288bd06721fdc407875b0886296c17b82fb03ca0abc1da91af191a2bd20b2d16102921f7c29b87e10506028c3d788cf092a10e42ae8b6f16d22d8458389f702ca1ab43558587117a20444218f8d1c02093c0dc817719b601ec57882d501ad05964fb8b6916c21ebc21c8b0716de125429b828325f20b54901881110863e34700824f0372035c66d8af081af2cf45ab8b610eca1e4c28785111fd63e345408a4113f20d9c732825f17962e5c69988fb0c4205944938963019213d406b82412811480e45e89f788f611f4700455d814605243f09161119e1ebc2ae89f721572d945ad947916013dde1a884c493ef1ebc45e8811108647bc7bb92a30d5a42ac0c081770b0e1f9c3f5809500f6085c123835105fe104c25b8a5328ee093c7058f8d0f2a27a45388a3116ba2bfc5a78ae915a250b4a48876b21ce27dc65c4f77917a210c7bb91ee975f2ebc29a4f778d66363c359889908264be41a887af05de561c7bb87eb05fe08c4a438c491dee2bfa7bbc8110d62060404a948709d63bdc2808aff1eee1e4a8f7c01b002e51d22aec8cf08f611f425884ad0036005c53b8a570032266402080230eca4fa49d644398cf6557c9e8941f0ace157421c8e551022210c7a6811103ae543435686b12a860b1c12386b30fce0d4417f8413096e36c4127889916d24ec45b0443988f610e47a651998d92305c3429183a7aa18e28b0c149014621042c69161147616e435551618b1a028c42087ec9f9b121ca80809498c31ab43af81cf034650d21fbd08d083a4b520a4c14907ee028c63085f39c0a20e424285f30d4a3d02630c0a324860fdc0518149090a121c8268c612a8137662c68a2f2aba2e926dfc58d1bb1318605183f702921214243904d10da481a0a4c3f7014605244608c611b7e381405188c1107222d2630c3f70292028c23e847b209a2304aa04c198c421b9c5cb4a2f9d86481a0a4c0a31f9a05223c8c6b30d5d05261fb8b05014620ac0a48c190f2222d243bc417255631841fc479187ee2c641fb80a30e2a2dcc95587f72a75052605183f716be21b44158b0516e62c6420b8c370d6621248b087910e2e22bc702865102922af45178ad6829321dc43682ef2afa1f7421d81488f231ab40b1879127f945863888e550d5a110caa64a43878a09641b38a42a2ab110c45c514594ea56dc53050d98032006c4cc506f972e1e5a82cc797072a223a808cb1b16ae2bc459e8ce3154535fe24488b49ad7122c70044398e2207740ec84390d61338e0f980128f23110c9214439aabe54a21fbc0a310560fdc436843914061e4262ac20b0ebd1e4605190590fee22cc38a91e90f223802604c3e509991e4696a91af211910e61fb8ec3087205f4051882b101a1fdc3689429174a1abc38b8f410b1e283c3c88e00941f121479d80968f23338c53944398f220fdc761818d014620ac43690850fee1ebc5d288b30db21c5c3808a0f0fba30245058439217d302657f8b010eca5192507d3d328d2278c4fc8a4116d22d8458d8b07165a2b64a2d8b3d0eca1e0497d83cd06c24c0c30f8621046e13cc5d649e393c6282e9b5889693c72b145cf8af48f230fdc3688ec28873394c70043f787ee4584051882b07ee230482c8651230610e44248ba511661c043c887dd13c6266c70049e3918247a24cdc01725aa4234837899910f310747f347918146230441587e323320d5c4414439814623048c1882b20b2194436486d12b3246643ee86071466416466388b9088611ec45890d887ef028c41587af07ee421421c8d6b0fba21e44248ba511661b6438b87011e8219449e989ad0f2226144cd487990561b2497c86cf23320d4c441443981460fdc21c887910921c5c32887010e2a1b648c1882b210a0bbc4f187dd28ae1944124843b1092025c505915529b5282e21d882b285e22d24f1c7e327a6184c441834d1c0251a45054879905628ca21cc0a318320fde17780a3105622fc43b89e30876283c3f183f70db21c5438b8711115e19449e9946908722124abe8149141638020a4c09710f201ec0bd80e30c7206dc346814901a121e643c9011058a53a2505d145002e4b54539908d14ee4d2c4d68037133225841e68bdd21a633bc8a08ec5046e188446944398e2e1c5435992f90d4652548d643f793c621dc17780a310560fdc9518ba50d5a55f460443f78f5e278c50780a3117e1f8c141843b05de20ac425868f0d661b4497c82d51fe210e48f7920316d22d8458d8b0715b22d5c3b28415079a0d846818d7f0462282c90880b50576490c0dc84430916127c25083f715e23a140f8816f18aa0cfa901c9e30d6653228f7d207235b005c00d8a0a88734be435989e3014610ec8088231087212245c094c916362c1c6808ad8941f028c4f1843b117e0bbc41587dd141e1c5438b8651049228cc4249457187e025c808807b22ab05ec0718639036e1a2410a5011858a4842507cc3f13c6028c4158a0f25462e943568c099f9219446044a0f8146490c97c80a313c610ec3ee882b1fe2092490882c50d6622c45059207002e))))) (q (q (q (ReplayFast.packedGroup 6 0x28ea774c0771dd1573e2ef85db1a7d573629384ea97a7571452d8bd30f492e662938b98ab97006c00c956aab93027c04e951d0d55571e568835f15d157163d48da10f45570e41e8a6eab83177c2ed87a2ab7f1e942f187a8ab7b17543b051b9ab4201e436591b8ab7756ac55155b9827e1d6aadbcb3f15e62b6c60f8aa4ab6b0aec19555b386b20bac17a8408ab5f0bec12555ad95fe2c045848b030a722c1aa74d4e9166d56ae54e8a9f0a722a6aa33d4671629569e92584a0ab3f2bccaccd46b15d5564623988b6a9ff0274a7f516395a62b6c56c916315a1562603b8075101d560619387f4aaf727a45188a71176955ae02380430cc1559e2379526aac3368474f555d869a556e13782b6aa9b11fca93554196223264573553b822a3d322d7c5730ae216bc30b545f87363e64a2f53f58e1e1c4c00c93f49e1f11fc7875539876e0efc55355378cb227ac3554cb1821a32c2a96c35f111d54a62418a52aa470dac46c5501941e00649ef9500979f203c9718bce9f9b1c5c7e644df8f76137a6daca571e9a36d48e75521a4762bb2a8fc50f2ac1546e07c8cb8aa3311346b24fe98ffe3fa20f7c1ef0e75544e2698782aa0b3804a81c4872a014e169c2950121b2283e5078185177d54060c18db329fd4e1624293df090e006c9c254ff81361c5c7e6858f2a25283e42182cf141e163c3fa54fd890a210c74f54fb914e228c22188111e754b262c692c9145d53ce2c782d1012953a60a68b34a8d751ac5785467a8ce2c4a6a6ca9b1a9a2ba29c8c3e32721539e02a9288a9cb221470ace1510fd537e96a916d88f645b2a6bc017003600644d654d5876e272c1c182371f1d531e2d986169f173e2c55554c38d16080c3ae54bb923624f483f90728b87173c2e1885a9da71a2c3088ed2a9371ff411f8bd8844300ac11040358f6e00d26e1c7bd1b8550c60299430a7bb227c9ee4ee183023b829dfcf4d277d4fd638993f4a447029c9114f5389123d4a9a0c677268137363ea8dcca10b1ca40c74c71907642146a78c7111661c6c52d87ad14c60c843fa90b90b5a4b3a9dec39b01f603e49de52a5a2d24a92039c7b700e542967bc90a49a833de46a052059ef248129cbc3cb272d00d68b480349b1b45a46c652778cce49da87dc0ab21f5432633b90c8a7d311449f4547f803651fa521c7bf148550c634494309c7345a471c414f8082053a770cee129354efe52b93be80b3227c02c4a13a2d2284a7abc7b11ead52b605495209bdf14a46f7549f88de53ea9f7c09b27dd4d0e36486aaa447009c9114f53908e3d4a0d9c1b326851d363a7874ca5db0964976406985a201a2a4ac7b31b1151d63b694748543006c15049bb8e9e26ea6ecc7151bb1095e3db82569dff147c77f537da6fa056a9d6c7c327594ae63e292b8a5cb1c4497252e189064b823aac0750ea9283e4218a0ea3df1c348f74f419e822f1aa31c76d2a3d4eae1b094629d2b19e474a48b191624a8a947c3df2755380e3328e0299671a0c6594ff58cfa4a3a67cc3d119f13cb613d8ff493e70fbc79644e789ce27ca936c2fd24d952465d98cfb172651d44694dd787ca375a7c0c4491f0151ee05380a9094951e637381eb0e7551d640b825b0f29519640b91f50f2915fe287857ea8af20545c9457f89c6191c371857e9153114c40f88a8a887321c589542f817241caa12c52f1809349e3108d26a83f204442e540982f60342a03c5730aea45742f1848d1179500e1b383c11a4906965ab8b4f16a206945ac53eb9dee521a9f4c3b7216d403658d900d15b1287e5818a1f16c94f865688aa71a8e2b1a9e8c443183d35ae6b588b2a74b250c19e4d6b908235aa9c2c01713314d963b28f7487730ee451b5335a97e2dc298cc32505014c2e5b7881316ed4bde5ae881316c54b8e2dc880e829f011c04c814ea5b300649f552d3a53e2c2286cc01721b14a7ea6a8b02a523196c32c89eb25214a4e1dc8ad6a5231aac97186b0a4af11f445e524388f622f24d9c76b11b1035e94880a301ae495c4208843209a2d7c0a487e116da2dcc3fc924325461ab4355818102ee161c3f389b300f60d447259586a487035c5af814924854a4606b8b1916be05245828b6d299a2dca92bc0d716be05245b68b730ff22c1405188bd24ae2e9435681d92556413423d8b18a4af2d7c921cb6d16e61fe49184a1f962e2bb450f8aba99c72bf457a8add15f2338c547448d813a1232919c489117948be04e801f0b12061c3585215a11a29cc68192d4a0a30aec82852138b425622908cad10eca2b4a901ca73088a473a8f7c8c323f946666d494c69dc321047705173a8224b2c355516184121d6a2b2d4c90aca22da828c163080110e6a30949b012d05962c68a2681af05243ef816501ae1b2460b94432a6e073c8cc40d788722c1c0a48b6f02ca1f8414187df0146414440888411ad62bc45b48b610eca2d5c5408a4113f214dc3d78feb1f1a1e4c2809161167a14442878d331796097c06b84591bf62b6206bcb611502290406b88fb0ffa258c27a92fa9ad722dc1948d6aa2c319eca0f505182ca22cc0514439814605240b288b711660ca442091ef08fa076435686b3087134ce1b392d2924f27a45388b5d15fe2c4c5ff8ae88fd7074c0ee815e8acb1acc828455fa5aa29cc15092aa88734d9444a88991f6e1fe420b8b168543) (ReplayFast.packedGroup 6 0x1cdc81f8c949f031a3c1808faf13b229845858b1f16462b2457b83cd082a0d844f18f811c56402468183830d7e0b9c82a88f711c224fc48e906502de4eaa7d7c82b0d1e1ef48a28faf13aa2c342858e2f19de41bc074888915be1e5c2448c689f5f1ef48a289e3060250347d8958f13ba289457c8acb212e340c1e682e71f5e2ecc5c985ed0a12151aac7c7f70f7a142c2a385e92992220499b88930e6e0cb47af84a4a81b45144f28b3315fa2b3cac7940d1a060f342ce90bb05ce41b2092c9f9150229045ab8b2d16362cf47008b0715b241bc3de850b1c5e0c041e6841506c20e0c7c080b70a8e15342f681251be5588634789ed146a29d458a8b27166e2d445698b69160236fc53b96110fee38ac32880971a06434c7d880b505ce33ec48b836d11a5587e42487f72c22278c97d8b60ac23278c5b453e38e021c5c38a87110db2283cafa93e2a94b1c54380922510560d1c38893d30a661c5c36c8a2b27c65292b03c6d125f21b3c3518ec30c2652ee3f882eb110152960a494a5165a535c4f187f72c0952969e98149294a57448a2853314561a3ca5d89e30fee1944b02890f25aa005c9a5908d21b2485484b8fb112c200dc67791412be15816a3787ef21220c5c44054bb93f229045ab8b1b167a516c5838b6115b238bc869888d0c42340c1e68415047e08dc1c188d921a252eaa52cad316d22c046df8a7716b646bc7f387f715721fb48489336a7c7283ca80890f002e535c53b934b14e642347008031130a258401b87bd0a160f34213838119de222444b879705ce0864b0352258e221c049e98347244a2cac7028b5516ce2cec5b68a0f0a161eec2fc8b050a9e233c72993e305062bbc1b38b19088a2dcc53e89f515ae36a45c386bf0d8233645d988e7073603cc0265225ac221c4438093d3068e1c5438b88cf294a5814b0f87bd0db213b49128dc91ca657d42af56118e221c049e983470e2a1c5c46794a52c0a587c29986d91456586c45a84432c21587e4ec8b29165a29845858af729ae2ffc7298ae0ac230ce4b0889e30abe58763fb90b8ac231ef48a289f914822d5c58d8b3d16de58445838dc92bce32dc1e686530b423ebc40a9046ac372044421855f2bcd58165b28b0114ee3fd47298aeaa94b1c0438b87150e221b6450795012bea243c00b94d714ee4d2c539908d1c0226144b0803700461ef42858e2f079a00c479485f91b0602dc0cf86bf21ea191c86988150e7e22240f59604a44b1ef48a28b811c16303c86f906f16662c3459c8af9159648942fc8faf088a10542a390bd294a0e0a837c7bd0a1638bc8698cef0a8e43d406180fb1112171483750dfa1be2bb2809c687202558663dc87bd1651582e2278b96ac0b27eca4855e9a1c618e26a2c5e91a89579e59e8b2d20b62d82ae8c7b30f7a2c92a58c3492c09460e41c88c1069e5392806c35305720bec4404ff593da29d458a8bff16d136fe569841d16d116d626494b109990d1e1a38c710b6a23046ec88bf0e2239ac6df88b1088620ec8c186b30da24be43678ec30c261fbc7f890b905d655ac53188810916074c3ec83e71fea236e46d94c916ae403458351839bb239ac458883b0d561ab4af3858703b221b421c8a628b6b0d1c3888e6b1b7e22c42da84e50d92510460b867903ba460a6dfc83b0e22577c6df8bc914c5487690e8af0a5332d8456c9191157d0d1e1a386c90e02305c5d292a31cd607642968a5b248d0d1e41d960b068e39ac45988b109ca376429692470f46296c19287d910da076424587ef2a860b1c13e44e589ca3cfe41d88b31cd64be40b29299119e11f453144e59cd620ec5d286ad2532076453143479076582c38a87172c1228cc1a3961318ca3cfc27295e89e7f20ec79f858f0a5a491c52d831f1a9e21b43f74f3fabca3c6c1908d4e868f1c5438b8f3f107628ccb04960b068e14b400f858f2ba21abc03b8f2a868f0d1cae256178f9e2c92af3c6ab2b82579a3e2c7c516bd58565b787c316c10a661a884c505320bfaaf3c6ad03b22f4a94cc847253222cc23d88ce89cb3c4400f95e70f461e94a1986af09ca09ec31c8187276e0f9c34681a302ad584e46091fa87732d7c5b98abd160a2bbc1dc8ad6a003400457e561196de2d5c6c18b2cac1f58345cf91af15e9583658390991635582e41d8a0f2c1236fc735848714c5582638a871714c5581e6938ec4abe738acaf94de9840237a2b02c6131101580e3e487cb155d580698b84089e0f3c1c56e55e98e2a1c5caf455ff83e62a6aafec59b0a8213d2afdc489289557e6139835ca9972afc5b094cb160d45768ae85aeabef299c1d955f58e2a1c5c00d55f39a4e33eaa7fd4ff141e42347e6c715108236fa619c017003601024d5ca0f1f9a26ac8468185186557c667d82371a4d480e90192d4abdf382c57c8add178a2a3a1a2c2c5068a0caa5d6d005175957b654d8ae915fe500c59a55eb953a2cdc580940315d530ce38a8c32a4bf20fc92f55e98a5a5712af3d5c109d25712af2c83f0fe948be35886ab035248ba79fc021003214b44238f3eabc7211c04b851d0f45578641d8a62abbf121494c55dd8b62185aaedc8450a4e1e8a66fccdf0031576658d845115e10c762f085e50f450c6618e83190f490c8e18f83230f49575e5688b3515d2307c54d55d5847a2abaae9c2c9101a1fbaae8ca470b1e)) (q (ReplayFast.packedGroup 6 0x157c700455d8fee583a298c9e325310a4e1a387df03760e4409286c925462e94a148a0f0a623d04a8089ab270a36d41648a5714ee535c619934b054226144b0802300621d941de8293175656a411882b328fe416c17a84ef102a102422193bc837706ec4cb8347029220ac092855d1caa22c45f3852f17b607746024be790562e942c686d125f24b9476185d529752f6e092882b1caa22c41a392910cfa14bc9158c050912045c8bf455d837620ac092855d1179171e95186ab0d5a161c0bb8ec31f9115760dd882b068e05244cb855d013a049422188b108fa074c0ec848b03ba1ab4aa18bdb0d6620347f88f1127820f9c46d80e102ad15760dd8dd9024a06ec2ae8997105622f4459844311620ce446085c7002e006496a8a73006221da2e3d0b90fee278a2aed3d3068e2da45968b3d0a16171c09281bb068e2da459687bd029220ac5b08c7f0aba093c04e8125068e2da441586b12a862f6c2c7880d1fe22afc04a8259271a2bc25edc6b12a86424440683531101171e09281bb068e2da44cb8b0716ae05245b08b2d0a161ef463f824f0b8e376470045c7965a1ef45208a8113f22b6445d8b1b1a0608c4a1c834d05660ac4024805707c634a42e38d3315e1265e09286e390561596ae994288a63283c7e6950489ef3954459847d119d0db607983c720d234720ddc1bb024a0d1c37184f725220db4420922b0c524a8c356852f03ae30121b6c4f7068e1b8c092929106da06ec72a847d245618a45d244f78dc60d1c9e9853110221594af384f716522b2457b91af0ff22c9227bd619228a20445ed8be709ee2ce482d8b5c89ef425c2fc89971dee215c35f87f909ed2f9e599905b169d13de59a8ad10a16547c27b4bdb902228ae57c905b15fd15961a3853110222c9c5a88b6516d21f3c2fc856510ad14c6371853106da04940dd92570c3126b6693888e8c334b54700908d054246ba298c125068e2e942c6922f0d9e14c430d94208acb1fe45ad436d8dc604941a388cf145621045ed836d116e22c40ee925486db0d1c09281bb0dc6233c5158841135a5864408868f27a645142b289d916522cb45858b2315922bdc80490e725761054681909706c21acc48b892f0d5a0db40b190728acb049437188cf17b615941a3812503761b8c4678a2b108226b4b0c881116362b644fc8b57167a2c1c6b58af106c243dc222861897b70d1c09281bb0dc6233c5158841135a3d3400d852f180a586a4d6ca771c1a26b2515c8cf024a22ca4d6cb6516023fd457546e3824a50a403c86e308e610d498246e383760d1c5159619135a204442095012a0653fc7a6801b1b6a005c5398031006e5094a6b890f27a645149a58c2921ee547c6e186e31b8128ae1a389ad1082540c53b49ad824a37e23ddc8fb21cd18669e99619228a2c6c5208b57167a372457886e31b8213bc5b041bb824a210c921812510864cea092c1250e021c541a381bb1c0a18645b68149230518660dd8b2b0e022d541a38b671c0a283c582871116762dcc53e89f527a62b5c1b08bdb0bf236a436086bf0f76142c27bc54719b246bc47987f912ce13da0ddc1250e221c041a387170e2a06ec41581491182483c8c194e5239e535c53b934b06ae1ef428595a904b231fc86c41bb8e221c049e98dbf2c32049438b87150db23e040dd95f5121e4b5400b94d700324d2c8468e011f62425c4c28961006e008c7178cef21a6489487b41bb90860c0409287110e024f4c6df8f81092a1c5c38a86d9068e1a3c8a29035037627645948b2315922bdc8739097083a0d846d491af122e1acc3fb884928c226b405a87ef057652aa144d4a707fd06ee36c87110e024f4c09284951b7e3e041809035068e451423d93e303760a2435993ea8377451481a93e309da18644ee8a2516662ce45658fb1212e17e466c873f0a8e2ecc2848b93037e06ec63a4619a28a2f9c2858e2f19de41bc0748889192a437a144c6d90e221c041a393d31b7e04947c09145092a0c0481a93e305122ce456591af0ff22cd2144c3470e221c542998a2b0db21c049e98dbf024a3e048a28495060240d49f188430c321c5c5f3850b1c5e33bc07488890f2e0a243fb94612afa025ca4287ef087251540684289a00246bc44b8fb1212e2b5420f85f91a6a153c1448e8ca7c72bf44e88a1915f22c0c5628fb10a1638bc87a8cef21a632dc912c5f9102a2224310873f23e206f4a48503594822d5c5968b3d16de43dc2858e2f196e17e440a854f0e7e06f40948d529f03125438087170e2a1c4436c8a0f2bea243c00b94d700324d2c6da80370f7a008c2858e2f01e617e407d90f5102a205c65b90349b7f1c4438093d3068e1c5c38a86d9164e2cdc5a88b6514ee360c3e785f90602283c4218b0116d238ac35f8cd921a61cfc4f68a7511e6259c5b48ad31b7e0d848d787f70ff213dc2a387ef0a0e0aec69d81bf07f1049638a8701244a20ac1a381251c0a17cc5b9871102922d9c5828f8115ad3ebe18b87ee9f030d845958b3b14fa28f44fa8b5f0eca1ed4447960524b61fdc761818d0f0208fcaf84c9598d21e5a092d4a509da1c54380922510560d1c0a4960710961c449e987170db24f8cb0f9621024a3e0448792d5002e535c00c934b14e642341fb898512c200dc3de850b1c5e0f341b08897070602dc71591ad1a06151c8698fb105ce) (ReplayFast.packedGroup 6 0x1d946b782a51467014c944490585fe0bbc40782f705e20cac127827104f60ee47ae836c897f1f2c55d436d9c160e747838af085df0bbc19187ee85ff296c5e989050f590a9697d8783054a50e411e82a98ff22b52152cabf0ff22aea149c125019613f427c84ed054a0aa45be82930c6218b431b84690d561ab4a7a81b92a06025430c91ff039e075c06b862f058e22f445b865b10221f9c467915d05fe0154a3b824f04d60db217fc15b1c3232541da84b7097e0bfc1188be710de403c5ee921129a121be5b09077157d0a4e7e682928c5f2db45af8b730ff2155230cd49d2a8513de68e92fb09550aa609284fd09f23cfc735883b174a47fc5e9890509810a9609280cb09f213b438887150e2e08bc318862d09ee18641528843068a0aa43f0805522b9186606584ed024a13e411784f70c6e18b438b87150e2218648ae804100324c6c42187ef0fee15545f392fb10dd186627e84f905de1f8440782fb00ea524c7a694308acf1c5c38a8619003115565b68b5f1aea2d9a27bc7170e2a283ca8093851c0a29dc8458e00895757ac58a422f8e2e1c5441d84c12c12291c2aa8cdc829f2d846418b688197032c0a78f3f0d9e4be409284690c5218d4117801f09ca035c25588410c2e005c2b590ff0a6912ae99d88bd02ca11f400b422f8196053c79f862908d21b3c3598125045e035c14986170ad6140431785672a1a006425584f68c5f053c31480cb1e7e1b3c234822f01ae049414986170ad6140497c86b30a6a528c255c811095513967e69503002d12ae5be8be70f261d945ae8aff1dee2d82132cb3d15462b6457883d304c90a4e04e858d1f8d08be0928fcd2a02540c64041bb87d20ac20c3c09b141e061a0a7c0cb0d5a11a40a781810955053e09280cb0d5a053c7b386390cf611a43558f390b0e4a8c5d281bb09ca035c5be85350ade0a4c0208019037205dc0ec807b117a091c1638811045e093c135947d06db382c5f387991f1a00fc5b08b5d13d229c45a78aff15362ba459a836d21cd06ee06586ad08d24a8c5d281831bf25404826890f1076008c4c28d32829f049435686ab1e72161c9518ba50d1206ec31c814f01ca54047d184e50cb6035c29a856a8197032c6b582a50c33210c519455d970e2e0456b42a58e2e1c5430c40cb9ad61c5c38a8619024a1c446b580cb0aba1c5c38a8843054a18bc00e801f1e4e2eb42448e5317b6233c1498c05298e486a5d6c711023a50245d64bdb84de394c23588ce975b3d0c05a88430e223bc45be87170db2049429b811d01a21aa4513946f14761fd421f87f70b260c8418b930d119e13141da8ce31c1628ac60794691b7e2f6c63080d9175a40048d78b0315fe1d948a08c4904424bea5d6cb6f14822d8459e949b25f62f6411b8bac9b7f382c56a8a11159e2a2c5628ad915962b0c8738bc508b20db2630c38317b636fc1c282e518c246bc2178a1915f22bfc67d8eef005e349a630ca4116c22c1c59e92fb005e106c5d6462f868a3cac15486af0fc2015479c8c610add0d1603b80751476203c2c7948a85533cac357858f0b0e025c03d824704d252e2152c8430e2204946b580cb0aba1c5c38a862f2866163c2c38f3918c215b42b5829305520a94a5c84bd012e265c071807b290a0d143fb8443067211ec6e4cdff1b832e1c8d795ee8abb1a2431c94330b1e3ce42ae4dbf95e246bc56e4bdb954646bc5474a2b96d22b4c8d78b00932f12249ca40e7a8e649e454540cb824a20ecb048dbf1ad61c5c38a871117b637043548587132e18e406980e701c6032c7a1807b290a0b143fb82fd05ee57ec5158ce395ae2c145e7d1af16e528ae778801308f61314195827107d5004e7058b810026338c89b901081cf039c5238075179e51824cbc62f1456034408e90c704f6265a6e0d4330fea18e418f83230fb63bca6dfc58f11612f6e34481bb0c722f6c072858f0b0e291c03d931b28c20bec83a4d6b8e2e1c5450795011c0a57d452b8017121e011c0118985248e34cea8094ff141e380453b81250a6e4e14150947f0eca31248a0822080272b3c5458ac31596004c5634d1dabda2c4a64ac3e51dcd320600d814e802707cc1e0801298c313a47934c298b42166c39c4c05824a0ecc2358a6705263ce43574be7a1562da25edd4330c7222c4515c097098209dc4cbc55b0f4922c628e84ea8abb3c9c2b5856d00a61f821a3cad50f862b42149c7e100aa15ba0ddc0e10d1218e2092c1bb0aba20ac092920a837706ec092855d16e620ac14983470b8e1acca0b4347837604942ae882b05260d1c06b88b10da24be43678ec31bb252c482648b1837604942ae8b7310560a4c582834701ae2e94826960529c22b5a3efc47b108622e22aec1bb16da0a4c5828b5f16e6474c56b44699086490c99d42938376283c7e69503209906ee09281bb1bea0a4a1c8cb2d167a32045b04293824a06ec3648ba50d56161c30a8c170526073c3ad8663068e0e445be91450d0e4a8c0c08095042e540c04d8c61118645cc16a81d90372058c394889f0d1e22f4408855d2156157c2348fb9141511a69b583611b5246bc9d58c7520e61694186893b202a25645bf83cd08d1157e5158af68abb579c5b4429383761b245d282930aba210c30c455d824a06ec36486ab182e0a4c951858702c62e9445988bd1186110c19c855d0872))) (q (q (ReplayFast.packedGroup 6 0x4e065882b024a05240a286d125f23b0c00988c10429004e0a292f9019620ac3688ec31fe2528c35980cf0026049408e822b012a22f422181d309163f6446d868901c20a92081c10314bd08ae09280cb0292004c0678145023a20ac97c86d11d8608ac7f886b3235908ae303858d297505165d280cf0026032c41585c7211a38043568163028a4b546f38c74828b004c08ec6e30195033e09280cb187e033c368811c819f283c04d80130d5a4a8c065882b246604940a481811176027c705814509da08bc5c0822b0cf6196472a865b0aa6110c192831b067203a40678881012e1fdca5c961104620bbc8d7839b15b90bbe5b087650f661e0a117c0130d5a4a8c065882b141e026c04f8125187e2b5c5828b73235e1fdc21c422b824a051427680cb00261ab4951882b246605240c088bb141e026c04f8c3f0c5a047421c88b3117a01d40bd87f710e20c9404b94072972093402984f68303026c04f8bd31cd50516507809b00261ab49ea92a3019620ac91988bb013e049461f89970c7219ec21c88bd0fee110c6e4833880270494065814910561c4438a87170026051470295f525fa4d2c7938180842b0d5443f418181960514415908d0196483c8e7812502924bf453b88c1030213b486c87650f664bec3c187f7047a49f4ad44181803230cc09285710d1226949e888b4828b032c460916c8027032c009814525f21a8c3aa4013824a004c27c84ed01961c5c38a87110db205244158e05211a4bf400b890f1c0200649a58a7721b200c44de8efd12c200dc4c2876525f61e0c4018805046e57cc44741458196060421d8125002613b438886d9029230fc41581451ca6382c115821501ca22d4221831b064242e486788850fea1fdc2f486a9036e07941178b0516e621dc58c422f845e2dec97d8e74845f28ac97d873f169d0856065882b024a30fc0a481450456394c0c0843b002613e438b8711042a0fa450f822f012e19443fb8d1d09561d941778e0f069a09a42b082b685df14c4339422b9d8601ec1a4887e828b032c0c0843b024a004c27c87170e2a30fc4158637023a051410a8a1f036e025c354931b0fe905160658125187e004c0c084f90e2e1c54415814515ae2c145b98b1906c208ac3288439012e297c0748105170e348c577422b8fee4aaa0a2c0cb024a30fc08e80751056249c0098637030210ec27c87170e2a1c4436c8149028a194444084390fde0bbc04b824b0bd215840db8a5f1e120794074810505662e041b692eb20c6061e333873e828b032c0928c3f023a01d44158927002618dc4578181087605243fb8187003a05ec50f80d104961abc0748145028e04143f482b917020cac127836c830f049427c80cb0e2e1c54415822f012e4c6ca7882ff148d0606092801309f213b438b87150e221b64065814910561a3c2f98a0f2a0213949c289ab1dfa36d497e890f1c024d2c53b8a7312c200dc4c2876500622dfc21392fb0706279c401880521a2415411b8cfb087a234c693857e80271c5c38a812501960524415890500261b4497c85670d463b0ca5187550fe2381452b8e01186608ac17582b31335004e48280cb0e2e1c544158013030257d484680171c02006496a8a73006222d422188768303004c06589050e2204940a4882b132e394c5e08443063637fc43f87f71b820ce2009c90501961c5c38a882b115e004cafa908d14ae005c7a68e0100324b54539803110ee0ecc90140138196049461f8013023b3b0c5bc40138e2e265c10a80cb1056049449388af120a10ec3888149143e046408e81871c160d141f48ef10876004c06981b70d521fd4a37831f0fee0604523c9e3217d287e0bd90a8932f032c09286890c720394761948529b5249e4398fae920b1c5c38a87110db2049406581490be6283ca8084e52bea243c5398c331dfa011c2b785710bd21a2468389a491e304ec524463180a627fa317c27325fd1556344902088d309c41f3c053056505263eb8148877335dc55e41878912061a1a2cad7160a2cec58c8aef15422e1c69242ff891209d419542a582b627fc02983e685270f8c029955c830f265ca774181856226dc195411d91e21f5c13b95e281af294488e8a4c819b0d3468f40cb81961c0436486ab0b0e049460b8ba50d0a035c0bd8f41019a060431c943509da210c15288bd0fee11ec24482ff0aaa584497d811c81af032c3808c17024a1b245d292a3030e1a1406b84ed0526540c8b9809523fe073c0eb82c71cd61d6c3ae8c2116fa18bc2f48561118618dc45e89ff10220ee41f683ad068a42fa1dcd477049e09ac5f38f8d1a390a4e52b8019008e491ca7140d781961c0460b81250d922e9495181870d0a18e40698f670526540c10191ef03b2075c3ad8e6b117a30842f48b7d01ae204429a857100a6054c1d690bf07720d1650f8e9d124d0a4e8468f4d14ae41347008019277e00c40208047248e15c479487e1198a29ca0c3c09b10860d140c3411d924e2d82065c0cb052604743188469174a50f435642a59dc25214aa1411d852602d409280cb09fa1c4438a87170c2e005c50788430c5a18dc51d86a901a203a4482811d020a2f6c3f094e6823b13b4317862d09fa185c36c8e0b023a04841528b6116ba27a45388b4f15a22bfc5bd942d083a46bc715838310021ffc7c142a589da18bc5be84ed17ce) (ReplayFast.packedGroup 6 0x6c00c8017130a01044b080371f6a26941f2908d00620ef477e80d302a20e141c18f1904620b949a5871f055e4e8c92c8be5095e130c28780f9179622e44688d2c9dfb008c77e94d69f6b473c0098a6b121e413400c801b002e011c7a68fb49f8f26947daca0f17c24d2a77ecf4d0542081ca184023802629ac150890f0032006c00b80471e9a380c9a58f3f002629ac150890f1c064d2c00d8019002e1aa436c8efd00463f447d7cefb14093bf60098a6b0542243c701934b0d521b641ab88c1002629ac48789951056380435b8e450e721fdc7da42a185424d2c33c82a11dfa4d2a731c6110fba15ca150c2a126d2578453b82a126d2006c00c8017211a00c40098a6b0c3a223c3b289989c83413400c801b002e011c52b87af0f721ea453b4d6197ca1ee430e8cef0a1636f43788e62854341344ca801b0032005c0208a571f8e535c1508a771f5e1ef428583571ac20adc1ef83e5211a473c4d280f31bf63904450864c9ac33f1ca6b82a114ee2654602919714d50a867e394d70e52006400d8017008e3d3452b87a926ea1f648e78023236e28146b08e2905413f1e00c801b002e011c0208a571f8e285c7d74fc78c221f7434285729f5f29dc00d8019002e008c409801b0032005c64e88a50db21bbc2218989296e473c5d18fae9f630d5c3ee8e3e9f5f46e44c642a1892a0a0c00d8019002e0a8444b8faf140e00cc1fb4fafa09a0a8444b801b0032005c4cc80231b1606843e48985006e3b2c5c988fb12ae250436180650bea412a1d1c7d907453586377861d132a006400d8017130a258401b8c41249e228c8b5844303920c54a5b8b93239e35844cc4f81a48e29da795c39d073e0dac1b495189e2711e41d84efd80324fca6a1c0e5041205624ffc60b1e29265600c80170036198c78c904d132a006400b801b0cc601047a6934b2a663bf433789a5211a350c795820d2b52057c4ff83e101a6473c1af8385047a43626a1ca730032006c00b8d43004626645d08e00932b265453983cd2119265633180190036005c0238f4d1e26265432e8f2b8cc6006c00c801700823d349a58efd0cde33144d24f13876a198c00c801b002e011c0208f4d07b626940af865d041a3bf26a1d04d0cc6006400d8017008e3d346a1865d1e25350e795904d0cc6006c00c80171a863c6477e4d438cc6006400d8017008e01046a18f431e3254ca7a1c6110ad9350e33180190036005c6a189a50cde3c649a54f418fee4bea6a1ca7709da006c00c8017211a3d04a9987dd1332350cad44f418032006c00b80471e9a32fa795d04d0032006c00b80471e9a3caca6b95330cee3cfe65f89a49e57413433180190036005c02380411e9a15cc3088be11df93c4e00c801b002e011c02095331dfa18443eb85729e131bbc64e4f078036006400b88a7188e1b64780d56b26953bde4f788a29de73ec47158ec52092432447d4ee79d9e2dca62cc67f18b1398e07c8bcb0f321e5c40b8fde99bf1b4c73141078216041c66f80429c2b335c18c88351c293b8632b81df2b8939be32c831d2b8a077c32e4c899912406c085935a9cdb22341e983829cab004c5728b0f168e3876415920e9c1b29a40098a849c0b1b9436d8af300262b9236bc0750dad37e665d8829259e1fb26fad3011e99379e221840a9bb32c445738a9928062bf26e0cb1b1b822bc26e4cb33167a1adc5984dc196ee4f3c64c4dbf99322b8a6d5cadf24fe2bc24f9d00b13e636aa6d6cc57281e0e7a6b7cae508a22c3a66bc31919ad35ae137846a9a67455c737840a9a4b2c7456d8af31b0e2dda334c0f30cd24962691c7fb1cd9347e2828509172907be35c81ee9a3b3ef41d783ad0e121c1452d4d0795f22b745628e71151d338e53f95809903077c38f4557856e0ad41a8824a8533014c1f28bdb06ae4e9c6eb8a570402320417d82ed05f20a643f58cbb0f42155c8064c8180a60d5c1f293a71bae09b41254c61940a26640118efb1b15159e1f280530ace0ada38fc71f00261c92619c2071d91302628c856c980b004c0514be78696556a5edc27106960ada5e0cb4716a6496459c4bada9d22cfa5d2ce3704e637925c0c3d306ca140a5bdc5d90bca1d825bcc65b02161aa252fc2fb00f50c1610c830505be098c8c6833c948f12548cc4a2b95f646bc5664a1f95ba46bc5614a0f8c3a428a4dec24f0f4d26ae0df81bd07350f061e08aa093372034780887e932f1fdc44b492780364b62482c16f20e515fe73584890afd236e9538e1d10ad21de87d8d908f8b0804604471786ae375a38ac8391afd1c46274852c8e034d548c346e382164702354c0172b9505962c68bd502ca3c6c53f87a48d4705bc10d83fe8ce722f46d688b689ef205c27b45f3845a09f22bfce6b1076122c53145679bae08a4140456195c60ef4565454995da0ef456a40a191e633ec46c80a101f241a2298c831118222ca27bc25f1f19028647d88d301f2028225fc4e516da12fc5ae44e59e26449455e44ab88722db45ae87c9165110e621c87c5165510e63e1961687d31d948f2436d8c960e543cb43498dce47321a2c92904810bfe421923285df295c92342a5807637ca117c4c7099a4c5c17e81ad087d08aeae88b27028b1f245ad4125882a3f9a08ec621111a0f0cb0593bc819f0cb4ada40cb8fb61522009c1250196004c38088bf2ad9)) (q (ReplayFast.packedGroup 6 0x10600b801b0032010450243f7878a4302020c3f700820d7c8464041a09a008cad487bf00624da41fb8259124e0f14020801b0032005c4c28961006e223ca0a91d70eda1dac23086a911fe243c46c4927991e20742e58798921f4d2c01195a9209a006c00b801904b20f141ce80471e9a03ac79f46a9a3ae459481288fe88b3222c1b1836511b2357447f881f0f290fde00d80170032281c020904d004656a40189369130a25847a68a57211a0f4422c888b08ae26341fb908500b24c7c63a8fa51b5246bc1c1819123a911667ba898d08af11b41d940a3911a22243df8bcd11425052020c889209a008cad487bf00624da400d8019002e26144b0845726964094310861f00821be431f94c080831e2401880170032006c22b934b0c3a2624051861f0c4241349b480232b5240944448047130a01044b08c9d114e249c22c94d7187e1aa448789991d5e3ac44c695a3140d266600d8019002e010402387890062115c9a5861d1312028c8269369193a249c4b08985004656a43df8889204a188430f88a708b2535c35488a3103e125401b808d11fe35744af88d913321a244d283db28a609142324999808e01042b884ed133208d483b46a98d0a457a22cc7bf0a1638bc3cb81c91ab9115e826803126d2265401195a9092a006400d8017008e26144b080371e9a3c645f08cbf2ad619e4a6b89a50db2243c02583db1146229c40f907b1de6330486c40319e9a006c00c8017002629ac018861d2696308422c8e0118c2280c22b44599e9a004c535904d0036006400b80310c3a4d2c610890f008e2f843c4922b0db232fc4d28a731f5e35e2018c01b0032005c4cc8765111e00c48464457802629ac00d8019002e3d3422b8a0708b230849a5861d14861aec354801b002e00644c68a73082e413401195a907ae004c535898512c200dc8469215006234b47d28233111e24bc3b58f8520e51aa60098a6b14861af435d801b002e00644c6904d004656a44c28961006e3d3452b86a91e2642341fb83e100623e945ee8383134a223c479823301aa26ca521c01b002e00644c68da9211911660098a6b121e0fdc60144578036005c00c898d209a26540098a6b0f12008cad48047130a258401b8f4d078a096462b845908ae290c9a58c2117c248ac4878efb29ae1b64601841f2409290e1e2825918ae115c22c836717ca554c5214a0f84b20f143df879511160e741cc81c90ed61e648728dc301e603e46b288d3222a420a354c3b5078a3c4c5034023a1b21aa45079369002629ac0118a73209a006c00c80171c0242344c28961006e0f34018896919d2109c5cf95850d760e0489688f311a308dc7e0888e8d5341347008a0f26d223449a58013004629cc00c801b002e011c7a68c21197e243c77d86a9134a1b646bc48d19c02283c9b4801314d61874221802314e60a0c826801b0032005c01b8f4d14ae36d44c69203082e4aac1d8908d076a0f8c90a8031134a0b9c44790372bc2234453b4db5804629cc50793691b6a1134227802314e6413450793691b6a0f0c4ca801314d6006400d8017008e261401b8a57248e29dc5f288fb1b71390634f8599112936e600b80190036008c5398a0f26d2004c535908d1a5b26144b08ce90062109c5cf86bd0d760e041738cfa941f008c539801b0032005c7a68a57004a283a531c61d0dde3d8c6dc8646941f006c00c8017006e25844c2904d004629cc700908d13b70f3485b42a180460a82261c2eb05650a866968a730036006400b8f4d14ae32644538bfd140d009622184512a5d008e826801b0032005c8468023077a283c5034023a11a008c9b4801b0032005c0128989141e473c2618a63131a0a8421a93170826380444b87f725f2161ca1486af0db2101445188110fe10a8684684c313b6008c9b488a300464da4150890f1a5b1b643728bf98d524d2a4edc2a1121e008c9b48a0f239e0d7c759801b002e00640128a63131a26248f68047130a01044b0803714ae2fe422189db124e0d5c1d18a770146380440e82b31d6e23ec1188381085a36bc67d49db80464da400c801b002e276a5fccbc52696229c36c86a894c70d7c8f6801b0032005c4c2803717463e6422d8d0918ae20447598c4d1726298c48c893b14ee41fc12e82db880238d416d82be8987423450791cf06be005c00c801b00823d3452b89a509860f942098381070608c406982af0972055a507c2a1121e008c9b4801b0032005c50794b68987006400d8017140a0a84487802326d2130c507c4431e0d130e01193690542243c846801b0032005c4c28037296e473c1af91d7098626341fb8a0f1746116c65183830172489a261c409211a006400d8017054200944c482c9098650a2507c01b0032005c4c683f71c69130e4d280190036005c0238f4d197e1c7a012c2a1121e008c9b48995092a006c00c8017006e1a3c36f8c250e46228c2218315296e473c1af91d7004a281436f86b71d6e05467fc8d530e75009682680190036005c5078f0080470a8482680190036005c0238a5700463904493802514ee1ecc86c402394ae006400d8017008e008c7c0402586ae2fe446087d910625392011c1510046535c7a68a57004a473c0098a6b0542243c82680190036005c0238fc71e9a1a2464a41518046535c7a68a57004a473c0098a6b0542243c141904d132a) (q (ReplayFast.packedGroup 6 0x2526fcd13b112e2264a4a88052639370e168840e98ab231462a4d738ed63eea020c47d08f60102261c247098651da6a6c51d0ad713e42b54d25953e19bc59c4ccb802e09dc98d883f065530fe384922c94e714a44e1c6590e0a235e32e8ee10cb123368808b3b154219b4595487b83a21d6a3c8c01704fa53b23abd35d0fda44d42c180168ea30c74ae2409981322d0a081c5ad259e040a3a7d16913d11d2e0ef8e66874720f441f801685a711c400b41658dde2cf2097cf59114504465ba8b3b22d62d2204cc7c3168d025e3ec83570561025604a8099012e005a081c7e70f45011608187f716ee011458491af15b501160818165008a04443ec882906ae2214405931716ee203476187f716b231847228b4d02fa04bc66587e923560a64206901b088656da097cb771c8a2d3497c86ae8223040c0228c6115e60a0c58e811116ee1fdc5ac8b6316ea0f0c761818d10962a144fe8adb06be270c8a08e850d7e235a088c1031d862ddc3fb804516b220a46308af316ea2c741e18e45169a05f40b287d905a6221409791ab022209c47408adb0376104c1af8e5a825f2ddc5ac8e45169a05f40978b1c85a7040c7618b770fee01145ac8c6115e62dd458e83c31c8a2d340be87d9069a0444097c2d30f222272088c82916ee3b0c40587f70fd204442c6858f02fa005c56d84271386127c35984430d5a3cec09787131e3904469678cba820705946308af30fb220a45ba927d10fa21fc58e832d07862ddc1d1811102050e8e58e8af31e9e2c22081c8290fb2059443f835300f62ddc6308af316ea49f458e83c3069a0cb443e804516b21fbc3f685d32356005c0ba83a30816104c0d881b5094a07cc5528689020618e4a7984e68747110c24f82d3884e2b6a14ec24f074505965bb804511960b4c4068ec30fee1f641ab81ff16b231844148c6517f61e8c136829d1c8a2d343a58a73259205923a5cb591c8a2d3400b874b0e2618623a5c52d09d24be40bb429d8fb220a43d1850117f6093c0228c6115e62dd45fe829c85a71f641ab81ff008a3184579882916ea220461f824f0f4614042ea8613053b0a6480d8aa51de22cfc1e380f31cf907fe414880b110204462d387ec808b1f644148b75053a0114088880b0c1e2202088cb75053a231458e87d9008a31940ff87f7022105de0bb86ae83ff20a444087510e96182400b85c71bf104466dc8b76808b318457987d910f621cc1a9834d008a1d3c3ab811100f607fc1048017154a32b476a8b3f169a187433780f3119904461a687d910522fec3d1829f0fda16a42c295c10aea005c29681d10cb501161a6835310520b4c03d80451d7e005a022c8290fb21e9404e835310520b4c9dd8b4d00f60d346308af30fb209b414f87ed0b5616a42c287a3008a198c3ad85751ae614b2022c045013a34946b98111183934962808b3f0a5a18742ba868b22b2192a169c3530fb220a403b82d31a9a1fb2169c34d002e3b5403b87d91bf10a766308af30fb220a45ba82d3065a0d5c1a9834d163a0f0c43a807b053a005c248860910fa1fdc5bb8f4f161234946e1831d0ebd370e104934d2ae2102a692d23116ed0a7641487d9053a1e9243ac80b0c1e21f214ecc6105a60d5c1a683530fb209b414e829f16ea2bcc58e83c3049e2ddc6e187f71d8621d40ff8adb1a4a270c59f86b31ae61d7a692caf315b6349465c80d301d203cc0ab8aa49b8720a43f6887d0b4e3532169c7d9105221fc75088850c12319400b82d3101a20a43fa8d4d9a9a32ea169c7d910522214304887f0fee3b0c6328017101a0b4c3d281ff16ee09b453f804502ea4b740718e4b036d0b4e41487d910fe3b0c44286090fee2ddc632801703fe2034750802105a62c746dccb9f15b536d64db82b285a7026c1698d9da62e11c42654d4da5964b3a696c20d0d163252630c273187f1f645fd4835906a20cc00b4c3d8a4651b49bf4c3595862a9c12c8e1a945f30d42c6870f0d5606a441e8ed5144e28bc9714c3b906623046dd8a030bba53b49958bd497fb148479b4bf98f962e4c4718bb31352200c89d8823112a2f862ce8d9094ef004c5984a73813e53b418e8a438fb209f2503c8a316e9281646191fa83770f9c0dd435b85d60d6a4d9c66f1b39269657c836715c526666118f98931b1a2c0298e62931308dc004802f070206747c14985963a004c587462f8912122c317801692c3014c7de810d1ac60754766490f807600f465c8a148983228c18a88a685df0f9461e40478cce1cea01bcc3b002d00c62458016804b353459a401b891a22d42f288b680331b7c7c8401780464da400c801b002e011c01882ef14ed008e00c801b002e3d3452b8023004a00da011c4c111461b645fc8019002e006c26088a514e6008c45186d90886368c4c495a100f250a2011c0232b52006c00c8017131a00dc02c908c806f006c00b8019006229dc0238037114919161c28381033a0ba48ef44c18032006c00b803114ee011c01bc811098100c600d8019002e3d3452b8645140e2ff40189369209a008cad4804114e60f5c00d8019002e00dc4c289612b4a4232354c04b2a9d191682680232b52010453983d70f7e00c49b480190036005c023898512c200dc7a6825908a24c3c1cf919b11160dac64c8927114a1e5c36c86450396207c9a58b930cbe2354282867b29ad) (ReplayFast.packedGroup 6 0x2be47df8d7b0a0232cc70c94c89967511c57e866715f2401c58092d315fe1d946598ac50e4626540a482931556464470d88990fee093ca4c90b9273937f657f8ac519d2362c57a8b031c320f8423c920f268e0eaa523caff158a2c1c57e8add13a2296444a8a471f6e200c57a88991bfa471470e8b08a38b19d461286df238213046c24dfd960e2bf45628675112a2bfc3fc8a4714b2450440189d11d6e2ecc7db87f715ba286457d8e55240e2c247fc91c117260c04a4a84c125aa2c0436c86e510522be42e381151bf94706375929692c30f8c3418960a373014c1f191ad8fb6497cafc5199806e394c8c6c70d116d461e80b87810efe08dc278518395d21f0c576517f838e07349fe51738cfe270a0b9c04302e60342723c6150baa391a8b2cb570bf22dba6b0c66b1ac1047630f811c826b004c09a515f911645922e0c7650b8122b61c588ac98bf19c462f5159907629ba3d8c7b1293513de3d884f68313004c970417990761fb204ac179012905ce0b9809482ff05fc04a411382260252070c0e1012906160c28094816b02d404a401f803e062208dc01f0235007600e81888233007408c411f803a047a89bcabf1b9a2cb21eacb6f157e2c6c1ea8b2ca24b210c4208994a23b4c2c4088e69116a1c1c4675115813e026c38f82fea227230c729870a971f014c5c7510196962d5c36d8b3c9cff2d1c5a68b451cfe2cc287fc1ad0346370a873d5d916ed437e81a8ac2a1b3008429a50d196ae2c6c0f98aa2a19f05d46d940379ca6122c01b50c190861c3285fcb7726162292855d25f1ef942a664e86e9223e1eea782cf0514a60252851c0e9192905ee0bd8094a123196c330867f0a5d420e98d95e49f0f0834345875a9efb570c00b45b98b72132426381af05ee01ea5e5c63b0e521b6c84193ca81f70f1450792ed25a203ec444888b22ca409c75988fe97832ca45b687290c76048453c8a3913e22f045b293c917952f0657683e116da199c394863b1efa2dc400984791f0e2f027bec6e507c22db4333909101d2228c32688111ef9424663d94bea11706640d08046a063130433390552062067c0cb8046a063036c483890b11f6248c8184df396524f245b68b650e5218ec0908a79147227c45e5ce03168e004c5b893cb0f7a199c394863b19de434c32688890c42323c3cb93dd09822f2c0e48df29a3b043468e508581d232e2841c013168d41d68718ef91dda1fb2837c61d26c90efe1df90b6a0c7021c044882297a70eb40af815d0fd60394109431d97a656fc18e83a9269141368898b64a09707c439f5035958e114456d4e0595ce381457150218a521e8a80ac487002d404638388b2a01f519c58d500bab762a92804c71925053fd68c38ff19082210c00b4beb84da2faa698c321218e1c44af2401b9a9e20ec6dd81e10e3e006c69885e11a7d3f7e571861d15c93f369278aca81a3034404a49bd8a0226f27e4c47d0995043e584836115b5010e08780429733179446b475794b228640464725916e11f400b45e7841a231426741058bce2a9c0828ab30e4a2aac55a907d157d1c962f38ab51eba3d7c23683b5154e0f4c5448fa71562199c0828ab3266203a492c41058bce2a9c1e98a891ebe3d741da8013048a2aac2368fc90bce004c7ae8f5f154e0914555846d020a2e64392937302fa3b0c3ab47259732179c0098f5d1ebe2a9c1228aab08da0ed41e98a891f4e104c98b8abf112e161c3fb80130d561abc39587250bca10143f84b998d9e3d7c7ae85e700260914ad18aaa835316e493681a8820b041455f47579cbe21248e241058bce2ad41da8f5d1ebe2a9c1e98a890eae004c5608fcd048a2aac7d38ab10dca2aec64e8ab929a6386499883ab002e041413c91c517323f7c35995c9284e0c727efcd8b156d1d5e5538fcd1f4e2ad45598ab10db6199c5538fcd0eae2afa7e4c10507591d5e35b873b113236a40f284131fb22aaa2f3caa71ebe0ed47ae83d31f9223144618ac1173a2aac7e68a89041a3f6421a9317086e386499883ab020a179c0c4941128160eacab080168bcf1044116831f04fe471400b935d0a4e160c30187570bce16dc79a4fd9898a3f4417584089fa34ccc1d54fc9951208345538fc91f9a133426482f526660eac7e6c47908da2b045ce8aaa9f932a241068cc71f921a1c96e8355099e13349368477002e18242eb87609f9308346638fc9002e11dc08484c9099a0bd47e6868b1e22055c0d89331087d3f36106917126713f2610686090d0e1d8a663c34f27511c2e66391ef0e153f1e3b6888f04461e5a385c70b002d382661c8e531c12005a7b4cacb1ed21b947ddc01315b53ed61ac88808e1b1c2c3864faf8bca1c7a386c70d002d3e962f081df002d3e0e1f1938681bb04ec09e80b701b93e06416882f002d3cfe0e981d1076517063d888150b82215a78ec7650ed2098a278c8d509e22eca78cc7ef0bbe1fca771c83d1dc53c4e3f787f50b5a1642783c8b3116a38440f080169e03191c32586db1e053bf61ef8c7a9df711fc8fb47c786761f1c1484ecd813a027c247449196522cb45928539164d103e2218e3683b3103c20481d9092125eeaee92888b7f51e439c816d0b7e25ea73ec487090a005a731c71b002d396e42080168353102caa281a900f5038e07180949c034c5c20547bb8dd61eea5e3d2a3178e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xe2c5238bed1c661b6432d80e91c16517a177c20d118a0bba5f6cb07006e2c045cc8ac515fe19fc96988c50c2232cc7c0820517d909d6583803716022c1456e8aff0f661d9413a849517322c2452c8a1925a652545628cb310223e0445188a50f2606e42e58bf2996718444628fb11f1621f25cdc3e11a3909d65cd8b03006e2c045cc8b0915ea2c144e88a59143209d436c86fd191e229c57d845515fe2c1ca4c8df884eb19fc01b8b01160a38ec32c865b0a36045408992d504ea32cc3d98afe996752e47c0823128c21fdc5ec8afe973737f457a4b998cf62e6438386590cb63e7445f8b03160e230c6598af4973319ec71e801315f62bf458386b715fe362c44c8b03293223040208e0729bd00de01b8e7118da148c5cc8b9a9ce319ec01b4c9f8a4645ca523cb05077a2b1201bd0bd006e291c24a8af90a6e327c5848e29160e25bc5848fb7112e06845828b031d962bfc3e189d114b22864562914119e20a0c683859d18222ed2683c85710be206419e8757128d33c657f8ac522822c1458187c315564fec8d29092993f327c01b8a47118a48cc3088205160e1a148b887610d664b740f0889906aa33c264fc037148e2bf457c8b05217a2c2424a8c9f16063ac4372838b14b2286469c8811158a382c3d28bfd077a093c7388d0720620a649fd8384993f2c2457c8afd0dca2c147588c9ea17b00dc5238af9140a42f457e4a059186281490151fb9182584c418932f14dd42f6582801310762bec3d185012745291e57a838b160e2b1457f8ba116062e7c3fb8bfb197620a43f687ef049e29fc85e807900264b3a01bcaf915ba19549178b07158a2bfc92b8af5006e291c5628b0515ea0f3445f91fb1611495e5838aff158a14dc582922d15564fec3e591a52282424c46292331052266c96e9404a1272bfc4e88a591f6e25bc44b8e390342424a92ac6d90ec1490e0e488a6a46718444628cd7106a29ba917c6850ca948b613992b307be3792915c24f17f5489e22781e7094548963e98d90a437082c7d1521581d2193a85ecadd15ea27cc85e520b95ba347432a478f91161e3c1ce5207841a0f8426652038e1a31bc8f792d499cf1f7470748dba04e236a64fcb090c862bfc3e186671096274452c8a19160e480c7db8e2b193e225c8df8c5f1a6a339c6a9520395fe199c42589d114b228645838fb71b1638ac44b86bf237e23ec4b18cfb05ca38e28fbc5cf23ed47fe2fc8d0f10be4a9c8fbc30911f5477e23c83df098d473e94a889690b7216442d87cf0bf500de8fb8b0115ba2c1457a80371612473c8ef91fb98c22b1457f8af515564fec8fd9499160d47ee71387cb13a2296450c83810712453444680d323221e0c27685a3160e276c674914108a61acc0cf8cfb0c7223ec3318c40a3ef2c1457a80371612477c32a872923ee1efc57f87651f8a389c12bc7bf05062b1452c8a1915fe4fec3b282571aee1e0c47d85a31316274452c8a19160e109c6748df90712067c36151f7960a2bd401b8b09239e477c562884b13a2296450c8b0715fe109c3b287b311324504a4a8fc51c4e4e648ea4e53903e394a8efc3cd1589475689d94951769473ea388af4a38b1ff4211823f229a2eaa713c4551c4d417e40d8e5388a622926fecb0719672b145d08afe806f2b74729865515ba1c3401b88b68e2b195456e87150e1a22dc459848b106e4b52523cba1160525be7db8894925f39445814655960a2c1c57e8add13a2296450c8ac515fe291c35986b70d7e1b0457d8013161224bc33a83d322822ecc67d88f311ce25bc4b38cb30caa2be43728c47098237f404481e901e241ec95a873f0c9a187c693853f2bfa08dc02890770a2937f64ac8675172611946edc1f318c532ce0098b0913a2296450c8443216e229c57a86d908ea11dc355858d25a919560908013161232cc6ed944b04f6195c68c86ab0d5a438c7b386390caa20fc3d646578db2195c77b4ddb9bb61c3c38992d49bb71aac3568ddb2a3a4b5429595cf022619826edc1150cc238c42949480996729644e88aff158a004c57e867522822ecc4a183d3161228645808539292a32cc3558ddb0b1a4b540dc80931725376e57f8ac515fa450404f809b1bb60eac1d98dfd05060f7c9cb8af49bfb1ab47d18075049a4a8ca5c81129bb72bfc5808765158a09d41378aab1bb64642659ca5913a22ecc0098b0914321b643878713114e323c6a080171726115483d8af5009644bc555492f960e2bf452386b715f6004c57f8ac515ba2a3c49786630cce511c57c810d200e3efc6bd8b01180a4fd4280876525a60a4c55591911c361fdc12790b9076524be56e8afd160e291c35b8afb00262c2454791cf0d821afc57f8ac513a2296450c892f084e225c40289db17661304451844308aa24445c98c8f0b9a2c0482f8af9021a3efc33e944b27e924be56e8afd160e291c35b8afb00262c2454791cf0d821afc57f8ac513a2296450c8af507c2450445384c119f6110c82483ab0392093c4978fa715f124be49784c122821924444888d1a4e08dc88c4a4795fe2b145838afd15ba274452c8a19148e2a3c6fe8b09196633a46c58af516064714580937115561f2c44c842d085e46945d98921239a1cec8e7c6d90dca3efc57c51cda49607d28e2cce922763adc8a0949520923876375924b0e7532ce6fe8afd0cce) (ReplayFast.packedGroup 6 0x2bfc8a0803715ee1f243b2870b23aa1c5456e913b0a7217bc39480671306314447988e9076a0f441e98ebb009a1a1c68e854f0cd62be23f0caff04ae2c043b28b05160e1954584888f006e2bdc3e48c7f049e2b1450c8a5913a2450438591d50e2a2b7496985ef0e5206e47c0913b0a72019c4c18c5111ee251c4798933121652544b780bd01b619dc2a3854f09de012c46c833f24023354a4c87f70fc226dc3f7496f870a00bc11e82608fc32bdc582837f017a036c0908ced00ae2aac1ab8d2e8e2b0ef41af91d68e17207460046558bde095c5808aff158a2c1c32a8add0e2a2c0c5d08c4915ea1c2c9fd465580262bec2f78aff04ae2c043b28b05006e2bdc3e48ac506be223c30e8af9184219e438380e90cb237ec280844322f117be57f825716021d94582803715ee1f245628b0713a2296450c8afd0caa0ef41af925b26063adc67d87e11612004c57d86b71ca23914a648b030fee17ba3f0d49523ae024c47d45ef918220ac45a88b30fda1774020425795fe2c1c12b85ef161253246c58b03118220c49978c3b29bd17be12b8b07006e2bdc44a889912de53243fb841310521fbc3f68a0515564fec2f78add0caa2e643d685db09d21f8429683b326f24c6c0894b99960a093c53f8dcd06aa2a3c1f085e6940b1f641ab927d110223148d545ef960a2c1c562835f077a475c52c8aff2282274412b8895100622642178cfb1432468447d8c110b7a23dc4a38ce90ff20d0448b88f3121625bc41487f70fda15dc3f7803715ee1f2455593fb19da0e1414880db049e02f43d6888f21de1404274877515f602d42a3858726360b1ca2387030c31095e582803715ee2bfc5628b0713a2296450c86b304ae2bec0098b09228217bc39486711d6e1afc32a8cfb077a0d7c8eb8757234223ec50286e915563bcc4514a05943229644e88b05160e2b140098b090e5219543ab835f077a475c57f91411d6e33ec01b8af70ce223ec82485bd0dd246fc4518b03102217346328e2d25aa2be438985c68eaf11444ed45ef960a2c1c12b8afb00262c2457f8ac513a2296450c8afd0eae12541e68ba113b617bc5818c6113e51d5e359825715f62bf45838aff160a2b1401b8af70f9229644e8940b22822bd43ab85ef140a2b747058b9904622e6c836842f1d4d2e6e5828b0700262c24359940b15ea1d5c2f78a051c162b748eb8aff158a450401b8af70f92164c2d2859d17364b5439587030c32163c356948104da52225cdc283060231946838b029733279c0d0889320da16843c34a058fc24aca2f7cb0715fe2b148a08b05006e2bdc3e489d114b22aac9fd85ef234a33ec21792868fc311d423b92d48eaf2b1458283b507a23aec1de8aab15ba38dc70c847525a9095e12b8b05158a1d5c1e883bd1556318456e475784ae20a452c8b070d7a274435d8aff158a450467d88f30d6e2bf4582803715ee1f2450c85ef0fb231845fd8add1c16093c136839d0eae08dc7e0888f230a02d407c902115f11d5e4f38385112602dc8c287808bdf1acc582803715ee2bfc3e48ac5160e274450c8aab27f649a42f7889307120e0405d92648bdf2c144e88a1923223f94445918509da0e145c080d3151e09d6343863884af2c1c35b8afd0d7a1aec3598b05006e2bdc57f87c9158a274452c8a1916063edc12b8aab04ea47c45d08897046e0dec1bb837f11e633ec57a8fc1111e46145028b090bde2b749ba92b301d2110c4538693019117be5628aff160e2e848f88b05006e2bdc3e489d114b228648eb8ecb1a0e17bc9614275960e2b1457f8b05006e2bdc3e48b031f6e095c55589d114b2286493487870f0247c45d084ed11161da44798af511b228145c08b09151e0f94343863901a60e141de8add24164acc57c8443249d095e58289d114b228641e8823d2322222c3b487671fca47c41c284ed11e6034c46c863917021a1c54740378a6e00dc12b8b010fb61f5c6788b0684af2b1401b825715561f745818aff0f12301457d827516122e6457c8b070c3a37f213ac0370fba4a7c5834257806e1e246028afb160a0f4413a838b0caa1ca43ab8715161241c43f08257148f1bd48a847e195ea2c1c58280370f5e0f443ab8aff0eca0a0c9fd878309da35dc3fb8789180a2bec13a838b0caa1c54584907100e218444e88a591432330434287e115f22e6c5478055137e3d0c8ea851f03724b547c0944c8fc318746d186ef249e223c40883650fda15dc7b14757806e0a0c3c487e084eb00dc14187890fc22c141e887af15ba382c5e18259197207241418a1910962bfc9fd876526064ec470d838100e20a442e68497295900de5628b07006e2c045828aff04ea291c3948e0725a6212c5848af913a2296450c9025292a32cc57a9499079a389c44c8df90eae238c12b8947132644ec3619141055532ce5238685006e2c0457f8e0725a6184458488c5196620447c088a3040a4952703caff04ea2be40098afb0c3a291c01b8b010eca2b14a968b070e2a2c0c6fecfb717d91c2e4618d6b0e152fb63b2888f18920ddc44b4715917e1c52523c27515f200dc58086550716291c584801315f6187457f87651c16223a13ac03716022e645848275148f2bfc5828afd0caa274452c8a19160e44eca4a8eb101262e4c5238bb31d6e2b12523cb0722822b1213ac03716022e64584867f04ea)) (q (ReplayFast.packedGroup 6 0x67409e45df8042177a17cc2f9036201ea0bdc17b2a8520be1ef8a87075a38f46758ea70cc10b1641787ef058a4eea853c3230fdd1fce1028d9c8bbf1fbc3f985df0b2140d6204848108fe005a77bc09f01361c9a5cacb711a1e2d62078c0f101da2e52646c09f01361c7caef41e788aa079c64647d38fa60cdc4008d349d2b2c3c35b8b1a8aa74c2c5b441178dfa19e4364875b1dee1bf460b86c90cf23a54a209537022e3e8c2a9901b81ca18e277bc6fd182e1b2433c8d9b0cb254dc9ea8df38aa618e26a5c82f0fdd0b2e04f82690595324621690a1229911ae1f0846b16722f066bd8fbf0bc233ac7d3446b88d62d1c0098b711782352c5a98df304e6324466d4d4b978211ac5a3801316e22ca45b6866b14f228e41f087290d0e352c0748cc500923bdc45184c1114e429c22181c90762553c13993c89def2db4b0c8c2d16c9352e5948b6d0cd638bc5b28d4b0a0219326a5c2731ded2f062358b4700262ca45b6866b07c20e2c55d8f1117822d4c106868702be058499a8ad501d2034c2368fd907a21924209888d070511ae5948b6d0cd60f841c5861d08d63c445e08b53041a1a1c6a5446b88d62db27e8c6871b5e2ce2235cb290c3a40bc5b28273256611ac221924f16e13cae67580171eee09bc6d84ce18fb633826d7c10d1b363efc5438705002d0bd623c83e1041a481c26482f51fa1365e7b38d3299cb215c42f82df06123a3260ec6db0dca2612606c01316392f363fc8b12924f036c004942e8bd71f6c63c45798a1619b4716439f8a162c2a191c3232286220212ac6b72a49052636e86b50bd61ce2008c01115b103be45988b5090a398a008caa715ae004456987bf158609645458ac72a7229444e48a1102922b340098adb21be4a0c4938e532b0a4aa41cf80ef17f22b420a4cac715ae096452889c902922b2c33780f30c3a192c92b8f2a82932b1c56b81490db2339464c8ada82932b5c0a480ef01d603a43df825904aa0e644458c0d0f2d09565638a51139228442219035089a22f440887991cca140468f865f159219fc3394149958e1efc12c839f073a110c81a888b19ca39a45e6401195ae2a2c5618ac72a722a9c52889c91422004456c81491596365c56d90df261e4c8464c8d67148e3134ac292a90db22b3c60e80e907360e7c446836b04aa23d45c9891d176623540b686bb0af21a7a6cbcac715162b5c0088ad9158654e40a48acb19ca0ce47354ce58db21c1c5678c5d8d6e35e20a4c66f01e6187432589b322d6140436c8adb0292110c735414981e605241cf4ba78e1a22da0a4c24f248d00465618ac72a722a9c566801115862a2c0798ad70cde004c56d928310222b1c86f8a51139228446cb930f073e222c446836b049e0c4c6208e290c962e4c47d850111aa1e9c269905d0f5e2b240a48ad515a20cec3bf91c31a45004656b8aa715862b1ca9c8acd00262b6c941881121be2a2c5288a1115960ce46728011159e3af49918ad520362e9c56440118dfa31740748117073600447054ba7809607cc874813b027a1284827832f01d603bc0ce88f5174d33965538ad7158e2b340098adb06722b2c56195392506204486f8789151629445088663250e2b2402587d526c636bc91381f321d204ec827832f01de3392913cacb0cf22b3a6d7cac7159a004c56d8a511392284419d93231032206c7d591c3244e1bec47d841319f636bc87c5287a03619fc56a9323159d4a0e44f90df11494a0635e88f2a4ff1c1c32c95bd25d149e640b9456a4cb0ca4a0d51e5916a22cc242870c9aff22cc6bf870ca02b479457048b7a02a22da92bc61d0de203c432446e39cc64e6c3718016a4ab558c0ae456b8a3615aa919c7052735366e3848d9aa45f1e5c1898792a43f1154ad3520b81c20572901c51b09f215526b4c68300a60a4c6b482011f7a3d4400b51798db61adc44c82e922f1398e38c8e62a2f3199c30e86492116011c50d888f0d3606f40608cfb07ea4e7a8a8c8c506ae45428b9d2dd24c545463089280a17b0f7c7874eb58d7a3ad2849c3f325b940c696e90129f9318744474fb78c1239327c5c8bf1c223bce38688b290d70814462886b0c1e3672753c5e10bb61aaa332c6651d4539c63ec82730f4d0516ae881449c9b2304a9e4e3d8e261c3c00b4e3b86aa4b72703c8c5106a393441a8017069e21fa6fec3e31a3937e632e865902161d42083c5290a56041a697c835110134760868c2c9a0f1a2c8b84cf18df24b1a675c47508ee005a45cc70d117132ce3eb860710f9275e460883113ad31464618cea978719e45cdc52b0cb12e661028fc88fc308fc3c34655991e207490f45ef9bca0eaa2e3c7db1809157e92581f884af2b145828add1c16523201bc037160e2b1412b8b010bde195496987e1031a10bc76188990d661af457d8849249a14bc74a855f10221fbc9dd82c525aa1c0c2e347e1960a00dc57b8aff0f92095c58087650caa2c24583870b158a450489d85ef13a2296450c88f323aa492c38a8add0fc21404282850b15f219e46bd865d151e3aec0748677026e04ec06a853d11b225be11b87828fc32c14562865516122c1c50c8a5913a2095c5808aff228200dc57b87c90eca1c2c8ea8715227623cc499949518fe25bc3f0836306ca098446c823d09de41da4b7cb05158a19545848b07143229644e882571602) (ReplayFast.packedGroup 6 0x2f345af8a3120720f44a1682dd020a31841ff8b5b01721db43b58f8e979b107444c819f235e1694014811706c245045e64bdd86c210741c380291b6e0c3408b8b6d235e22641e985a5033e3bcc5e6430d822e10741b091af113247c42d287f917ba1af41868db7070e00a447088f7121a24fc49383d316bd0c365ee841d088e212c8f88899235e169408b86bd005623dc49f830d0d2a24b43fc8361111e087c6c08b6297bb10742238899235e16948f88117224e2f740158bf505060f4412290bb0e5241b25fad12717ba46bc3fc841d113247c45fa819527560c3410d922112792fd601591af0ff2107444c85a523e2045c1b088e111ee280448e892d127e223c121830d018e086ca544bdd883a22648d785a523e2045c1b08db7070e0f4c014819f179b238447b890d127e249a5cac41d11321af48d785a5022e0d8460a929691a34194aaa444786c226e48aa91ef250e2f345fa841d113242ec08b91af0b4a2f741738067133e23cc394906d088e28e458b88d1100d111e20e915523de22649438bcd2176045c1b08bf5235e16945ee82e711ee24fc223830d883a0d841fd93ab061a4192223d15523de46bc4dc9287179a2f74173841d113242ec1b08bf50b4a045c470890d11ee24fc1c189270e5241b44968695111e087c5ca841d22aa47bc9438bcd235e2f74173889921760d845fa85a5022e238448688f7127e0e0c493892d043e1f443fc8bb312621dac5898bff06763e6c252844702623e825e6d1af079a2f3458b52979402223a943d155235e2db4926c7f916bd396e461916d1cb51f7e38388c30fbe493291cc8c310763a1a8f7c9b92472396e4618e8723de396a926c8c3187247bc00b52399372230c8b65155883a46bc3fb89b9117e0d8441587ef057648e48aa83f8a47326e445f91af10561c34b0e88b49f3b3e7432c5081898e4ed4117503f8eca2cd27d1c68715353b4645f8ed0982b1a547e0821b275526e6009841d11323c2c0098117083a0d844dc8fa3169227845a088791d6e46bc44c91410b4a2ecc47b88f3128624fc4858c1511823a541e68383272e249a60ac013137246bc41587f7116a110c60a95549f47004c4dc8117083a0d848d788992282300c2d28f550d7a28b44f2882b11e623447d18b1091a310741b083cd11a2340a7d1c9e5145a483c57383bd13ce234689688d0937310748d787f913713bce8a0880116b928061739357043d26e65a98c03168d26b6832808702dd1866121821f0ff228e44d68b38822f045c53e4187927a41ca08bc0a9014e107408b8a5d079a129208bc05f00b601fc040805d00fa55ec1b091af0ff229e420e88990d661fdc43c8a4d022e29b435b8a691c1a49340c382a11f0242e43f782bb063e0fe466d845b14a9061e53680a70156107439585870c32299437281868c33026c1f78e3d0c321ab403a81631f4638d44178a54822f1acc500808100fe01f402f89b900b601741f7872922a223145308ed10f922a1477988111f0220a41028d3b0eca223c81f8a690d86212438181171316305c5329481042e349a81fcc970d2a299471a86791b362952779c08100fe01f402f805b00ba49f43f785690fb20aec5348d3b07fe1d9434a888e9da347bc7c08e87a2da3bca6dcc7d924f933961e883bd07a6293452a8a4906ae11e4903421f8eee087a5cac3cf083a40dc51b8d09146240fa517c0131451136626b84d8913b1b2400981348e8b0f8c53347378e8a005a398d135002d1b9e8408ac08ad31f6460245578fb609cc9b7413d883641ca09acb711b722d8c5bb87f916ea1f0c24a8b59150a27f45228135165e17e45ca8adb0b3604f49d6919124b6339209ec7c30ff234d418487651b1647c435f8cfb11c23a344d09185124a08f44138b8101124a9c0fa8c5e826b14dc5b88db916c62ddc3fc8b750f862d6454289fd15b6166c09a90870ad248e4560413596ee2dc43fc8adb0b3614dc5ba87c3150a27f42ab823d158204d409e8b3e8b3710bc360889c827b27f454287c30ff214dc2ab823f050646bc5848e45169a125452287370efe28bc44e837f06f604f42cd8feb1852217c37391f706124e4a09ec231050614dc24a8a8513fa29144798ce511d2259c02884f5200a1b64373873128523d2c09e83511eae2a949438dd6945f1afc4798ce512ce1cb47684737846e08fc3fc91af16122a144fe8a451112222c3b287671b16225c5b586bf06f600cc57983490141155e3c08787112a225c3b386c10d7e10b4743413596ee2dc43fc8adb235e2c247228b4d16ea1f0c2b48557154a3adc39b878717b213b45b58beb02691cde1418b7715b614dc24a8a8513fa0f4c8a087f90f86362c44b86bf06fe23cc67288e90e6e4a822abcb7716e21fe456d91af161239145a6855716e915a65bb87f915b646bc5848e45169a2dd433a8aa50aaf014c1f2923f15e64fdc1af929701d232e4127855716d628bc68c87db1dc1155e5ba87c30f1231243b28c05046215a42ab529780a619ec3fc8adb235e2c247228b4d16ea1f0c5f8815d16d630146248765240608c42b480e0a5233b1c0f14f178e561c7c3554db996c62dc45bb8b1d0ff236e228acf170a2949ae3b4926aa50f1f6c5b54177836a06c40bb858f01a143a608683b304f643a400b5283a9a653141d652278d92060c38186aca1d31a046cd4ea78332))) (q (q (ReplayFast.packedGroup 6 0x61e276863882df1a148b84085888e0c340118b7116ea10741b08899212e065485d8b5907f60f4ca5993f708860b74552402382de021420e802311323d7c0c781871b6d05be042841d004622648d7811106c20fbc141816f032a42ec1fd93ab076a0f4c5c383cd0886086c5488a1d1f4e2c34150943e82df008c8d7841d1132169408882e70056045c1b088e114022474447813308be112c50e845d000e00243514133883a2264088955518ea086c0994085804646bc20e88990b4a0444173802b061a045c1b08b190896555463a821b032a23dc4ce8085111e04ce34a8006810b0b9c9384023861a001401181110056045c20e91af11320b9c2d280850266555410d9041235e107444c85a502220b9c015811711e628f41b08a01172a001c4474133822200ac8d7841d1132169417381170046001404288e1129a2434090849506c2116c02c8a0107ba364a042c30d16da10741b083ef031a1b040ca90bb16aa0fec1da88c5041a110c2da400580461254088841d06c246bc44c8085000a1b040ca90bb030e0fec9d583b5020a110c10d8357070e04cc5168fa716660a845a74005a35e107444c85a502220b9c015811706c2238447b891d127e0b640c782831402223c002845d000e002410d83f907fe117c0b74007822246bc173841d1132169408b802b11ee24fc470891d06c241cc063816f010e07144684005800a020c0038a2d1806241216cc18717fd0216011830d1472360422e8085061a2d4c51c83ef088e4cd48d7841d1132169408882e70056045c1b0906d033e0654a4793ab1fa2086c5ae82a185ce00ac3bb9073111e24fc310861f11bd02161868d81147211745a383ef088e4cd48d7841d11321694359811105ce008c090802b022e0d8475b88e111e623dc67d890d125624fc5ae82370c32249ca47810d105d008e186841d00462db451c8a9f1b0211741504023883a008c042818f05060b644248c03145a1172424c41d152e0a861e9903705410b6601191af0d1e02140c78283083a22642d2811105ce00ac08b836105b251cc1c190bb11c223dc500890d127e223c49380bd05410b6601191af0fee107444c86b3109202140c785690d1e0d5c2d2811105ce00ac118811706c20f7c158826b016a0a845048a9915363adc11b877711e62364447861f152a044c41742a1a35e107444c85a502220b9c015830d022e0d841e98ead11c223dc8369039123a24fc11b90731d5e05ba042c023235e107444c85a50d66044417387f7005608c4223811706c23d545aa868f11563adc47b893f010a2af45008357111e0b6457783df056209ac5af8237109241cc05a82a085b3044401591af083a22642d282e7022e238448e83ef1c6a031c0b7917f1e49021614182448047044460a8bf5182a2a840428bdd07de2af40118aef07760b62011c8c507be008a16ccc15154210741b090371d5a28f40428bdd0e520444015811715de38d422d955504360b6476a889b135a23cc836892b11b21a541218767111d26b620e8361022e04445ee8085182a2a84756903715de38d422d955504360b6476a889b02c61aec5a48edb123624f44d64edb947a00ac49588d904861d9c4478c170c3e1bf459d4ed5957a0d5c51e88c504621fdc93e915100ae0acc6d081b91daa200c5af4ed5805623844798a01123a2364447862302dd30560428bdd083a0fbc44c8187182a36de85d8bfe982b23141da9473004604125ffc361022e0444015841d113246bc2d28a01111e0b9c47b893f0e5241b422e8695000e41ca0c3c111235e0b9c20e88990b4a00ac186811717fd0216394811100560c3408b841d030e46bc44c85a505ce02145ffc87907a242ec81c4085810a2824544845d0ad22a5a22ec111235e0b9c20e88990b4a00ac08b8b952501021608891af05ce107444c85a50056045c1b083d31d5a117483688f3010a2e520c3c7af022200ac08b841d06c228f44558b4917fe2af43ee87d916be2cac5b3823f046e35cc3b2888f24b63f047c2818697ff04445fac23d16bd22ae2b488ab16bd2f76462860917ba1ca45ff809d022200ac1868117083a46bc44c87f70b4a0b9c5fa8b490d7a40e47c0823d11060d5c55e4bff8b7a0444015830d022e10748d788990b4a0b9c5fa845d14122a5c35e903911e608f45ca445d822246bc173841d113216943d7802b022e0d841e98ead20da422422f80591f2611745009583141a1f6469d4bf58fee3b546024bdd8c1223148d787f7105a21f20abc15702b61a2c7884bcd841a21842f3402386ae33ac2669081040a454401180572ab921863048edb110a3b749368860870f0f4408283bd15ce2b7c177947285bb0d5c099c8c5240d049e08980d082230d8420e83871132067c8d785a50fee2f740148db7088e045c5e680bd05ba036c1e983bb02660f2c09383cf147a2dd45af8aef16322af48a08c6116ce0a841fd93ab1f260aec5fa868f1eaa044433c8d9b1f021fba5fac09320d90a86470891d0d66058c34a906d02de2d2439481b910921ab488d86510e3e0a840898a8685bb107444c91af0b4a111c08b8361120e243448b88e122820b748588b6307fe117c34a816e979b0d8420e83871132067c8d785a5005236dc08b888f179a0f4c06a8a3d16be46149a94bcd86c2223c8d7841d070e22640cf85a517ba00a46db830d022e) (ReplayFast.packedGroup 6 0xa3c98b861915010a3e3699002822f074453080a50cee2924331807d00fe0174040805b00be34ec3de875314ca226c536800514aa02a4055811714f21ea452e820d105e0a3c542482f918649fa3d4c00514aa110c2288a850e0e308445e810b2249045e22180d7149a0bbc52e8451088a2a143518a58814b01f403f805d0102016c02f8d3b0f5229e40e88a610f7a02ac05285690a9e14043a98a65113629b40028a5501ae2934053957b022e1b643838679150a19740748c99114e04ec52e844305de29223d4c1d114c21ef42b4875314ca226c53680a9014e44844178811150a1c1c3ef88bd1bc629723a9c1d114c219ac31d80d7149a0294040807f00fa017c02d80ab00ba55ec3e491450a9e14043d487d914f227bc3a9489b87fe074453086711ef21b64538811794ca07445308569014a029c05587c90a9e140432c867d022e19821ffc667113507461ff8a7903a2204453887538f8644820e8c0d7149a074453a87db0f490ffe06b8a4d03a229d43ed8bfa86571f743088e0f0e1a3ec48a88357106e005c1028b9924da1d7a0e8c1d114ba22e453689051c1a2a1406b8a4d07fe1f742b480a9014e128c22187530cea199c5248a6500a61b8c1a688391b6a0caa3a9ca6d0ea62a02482c00514aa114446848b994ba0ffc2b58a808d4722fc7c58e11106e2e9a2b5c00514aa15a405480a709463d3c221845114b22a1445f8e1123190ffe05480ab14f21ee4540885f0ff229c20e8c0a9014e02ac3518a5903a229e43dc885d1022204c5428e0d08e622d445e88c307e31b645408a6d0d6e1cf20e8ca8101ae29344558a490d4629643c48569014a029c1ff80e90276198c45c8a6d118a3ec48a8861103a220443fb8a85112a0fc445143ff81ae29344558a49014e02ac2b58a6d11721cfc1ff86d917ee29922b5ca4901ae29343ee88c51f62184440889270cc619bc0e88a65150a15ac6578904924f29241ff8a650cfe32bc62d8a850ad6241645186d9212122ae1ab88aa8d471a8c54048f191a2297246fc05307ca08346968e6703be077481883510f8923462b495b09173035c52683570ce219d45308a4911570f946ea4745815202ac3a2482f815202ac3de828e8e8b204c3dc885c8b6b025403d43ff800a29542b480a5014e0ffa22ec1950995063e1d58745076500160028a5d14a215a42da8a80822f03a4478400580ba017c03e807f0102016cabd88ab150a045c5368a51000a11b4417400580ba017c03e807f0102016cabd80d7149a0f7c5288a8108ba00144628a78800b017402f807d00fe020402d957b01ae293422e800514f229641ab84c7099a104c98b8205112e183c3fb818e9157045c53680d7149a29444618d6b0e1a5644417ca59000e2a0208bca8101ae29341ef8a510ad20294053845d14f220bc5248675022e296491a813a905f029c05588b9105e2a14455873e91373de436d86e51c1915a644d8a81120a29e42b48a6d076a035c5268a5107a60ef45248a5511a2237c33186670ce22994530810d19622e34029851b2415237e3a988df1c1911763e1845c91bf237c8904905950229441de8a5507a629242b48a6d105e2a14455856914da29441e98a49077a29547bc88b981ae293433888b90fba298245cc0d7149a199c3388a651ad22982455c6d90dca414a417c0d7149a0d5c44f88c123be38342098c028ea71adc50d4569915615a44178a488ad31d4c06b8a4d14a20f3452e820d0ad229e446891211022237c54288c308f24a3c45c48df9022035c52680a50156204c53a82730f5a31e428087db0a9e2982468c7c314e115a61da8a51079a297406b8a4d010201fc03e805f00b601741ab88c505de179c672844308da33ac2098a8514b22f341b087d90ad255ec69d8a690eca3dd41fd8697114d1d4e3a9889b94ba0f3452847538cc6035c526875314ca226c5308677149236bc455489b913622ae52a83bd14a1226e3a98a6501ae29344178a4900a642ca417c3d314a11d4e4488663076a035c526863b0cde19ac5248a6100a608346968a5102c20ef40728a5502121d4c417889b25ba3cac3028c0891370834054808100fe01f402f805b015601740b7884994f20b74abd482f8ea612f4135882f00f6337c30589ff0aea1f6c793482f86a249423a9c4fd09f201ec25e86e786a209ac928428f9026217206bca7d01ae0f4452840d780fa01fc02e808100b6017c1478d3b14fa1efc14180d68d47001c528461994a2001c52c41d194fa19dc3378a6114ca1844610870727362f7c45d81d1132916d6213947a8af302a405588111052217453c445d815202ac80f43ff81e604ea147ca810152020403f807d00be016c055805d051e29e4814957a851f017402f807d00fe020402d957b14a20ffc127823d0152029414783d114f90ffe5fd8a5114fa1ebcabf42dda03e2a0216cc5290f5a19649b3865c854343c419e4289aac60342129d0e504a631fc2e68512832b08143a9818f9f024f62099c1330d7a1aec47b413391322254215880311ed044628580f3077632e4712905d0af2346c60c40858ba6139a003c44700462dd4003841d06c21b9c1c1811115823f5c43c802b061a045c8d791291131001e141808517fe02141418447004604440158117083a0d845ac8c03235e226417385a511c2280448e888f0266001c004821b0511)) (q (ReplayFast.packedGroup 6 0x1ca4efc03913bd00d600280390069286e01c915e943300147624a15800a3592508c039202d283601c8005215d282600280391f2527be002906c936300e40029048935b00e46a9499580723d2a4a6c039214924ae01c80051ee1249e01c800520f1003e01c800e91bb00e446e48d5807223520b4c039000a05a246cc03911b1234e01c88d2921f00e40028b9291ff00e400288fe91f7001401c88fa91c700e400288e291eb00e400288f4811b00e4002808c91c3001447048f7800a23da033c00500cd23ce00288f2920b00145d948f1800a33ea464c0051ab922e60028b9691372c4460e8b0c8f831f0464b47278bca1c9a3d4d6031f862ada2e7c82b1afd03ee00280390cd6142c07d45638ac62c122abc7f50bba3c4a2a6c7db2155056e100810b02b512ee460900911710b6e002803906ce2e8c792845b1f3246848eb85cf1ee2023405f893f05b50d6e18b835a82a300e42608e2b02a10cae55887d116710b7e15f813987f210040c9907e81071c143848016807f45ac1c7924e807b08346834039807a0ed401c8139143a28f41958a3514220f441de8a0d0aae285201ec03d0a9a283201ec03d142100ee5dc87608073284401f8039147204e450e803b141a0cac51a8a3d077a4dc450a403f807600f4506403b947a0f4451087d5224500e65108a11007e283401d8039141100fe51e8a41027228741958a35007a0ef450a8033061a286201eca410272287419588c9146900e651e8a41097628b409c8a1d041a1f3c01e803907a2001c50c8295121e0cb41f0933118a21ea4522403b800a28f43e784bb027200f401c8083007626c401f867707b64d046e682950a9e04ec16f85f5032e226a464c007143200cc48748bb8e0a2f0a45cc8bb002d15fe3e78d0e827328f409c8a150786243c50845698c3a192a09cca3d02720f3450841398afe28242b48a25027229140098a290c3a0cac51a8a3d007600fc325866b14421534506827307c61f6c31783aa8aff04e45228013145215a4512861d147a19bc88b45698272291451e857f145a22e450483d90ad122e61958a350cfa3efc7a9805c8aff04e4522832b146a1c1c5e1857e827304e445c8a0c8a9b153451e48b9947a0f5c2a6ca310f96448c5084139947a28c445c8a210f920cac51a813914120f8c3d48c2c8273284451e8a31117228843e483cd113e12541958a35007200ec01f85690cee28b42a6854f027204ec27685e901a607944788a250c9a3a9436c8a290d921d7c63088c891e319e431c91f314811ea651e8039007600fc0868a250cd615342a787a90c9a3a9427685e9145a1b6451486870d9223463ad813f0c7122e61958a3504e61f6c45c88d10a4223c44828a0907c637949414905944a28f401d803f02420f642b4866f14ce28b43268ea50db2305c51448f1917228941958a35147a00e401d803f19fa30b422183b507c628242b4866f249e28b451486850d92193409c813b0db2034c0f28df30eb523461958a350fb62e2a45cc32b271628d244dc8e1221521263839104897728f43e784ba905f1f6c29186831bf11ea601d803f0c9a49643728a2f14890c7618e8f2d0f4a4d741d94753916a22cc85c8e628ad70f8423c8fa68ad300e401d867503e604ea25dc5370ce23dfa247c70522190ffe2f4854e865728f419587b314610fc600286b71c8a226434c869b05d216640c99038865700f401f8c7f14610ca61b4952285bb1f5c66b41d99d9a123c1948d3083572cd454d8d1315d1035e7b48ace81570b44164817f02ea161403d40a98136027481a81d8814f08048d18c94810312ec15b82b904da4bd203fcf89112901f64db95af0fdd017e3fc8b4280bb398c9d04027800a009c86e805080b7001401380391769001653e805d00be01f403f808100b655ec00287c914c21ecc53a80a714da0ffc53285230f5e346433d86d91bf255dc7bc40a780ba017c03e807f0102016cabd80050f8629e43d98a750f92298406b8a4d1502029c52e8357118a0cac7d89151150a204441a87f7040a0742053ca8100ba017c03e807f0102016cabd80050f8615ac53c40a5918a132c44282050e8900160548a790ad2017402f807d00fe020402d957b014a093c0028a55014e34ec9d88811015629740d58a59149e315c5428443269d06ae2b480a5049e001452a81ab08860e641af8a508357017402f807d00fe020402d957b014a093c0538d3b276220440028f3b1d3e0a02055c569014a093c05380051d1e2954709947b11a206ac52c40a7815229e42b480a5049e001452a80a7015620a416e8a5d1c2624144688a59150a383422186a307e222f216ec0a5049e001452a856905ba29645278c57150a110c4608c2e85bb035c52687d906ae07fc65d8829014a09b413895d3262e01ec16e8a6d07fe29948109351012a11c40fe926125210b76462820b110a36743a240a980ba017c03e807f0102016cabd80a901560b7230cce8f0fdd15e622193c283a3225c67988a4822f182476e8758814b035c52680a9010201fc03e805f00b602ac02e80a5022e1ebc3ec8848822f29c405287a503a229843e48579014b045c47881d114c2029433b8a490cc601f403f805d0102016c02f8d3b0ea6299444d8a6d041a18643838c21105e499c45d810b0e8b182400b461981ae29341f2820d150a1d1453c83570bce) (q (ReplayFast.packedGroup 6 0x199c5c28ef10fba2d3c029821305f60bb4118866316a21d943d986d71cba014c2aa8a7b175d0f9e3318b851de206bc029863522f5084e3ee8353057106be07281af1d9101f67788b850cc6084c73c8b3d02422b8c599835f077a01f45588b3512ba1c5c11e89e7033a034c687842707ce185a38bcb35166e30bc12c8e248c2f2ce458687cb13ba1f5c5fd91fb049e2cfc1488fff29060d04261c8f7128d0f9e3e587f91fca13b48ec8d8a80fb2ccc571835f077a2cd40298d59167a01f406980e507ce1f6c2aa85750a3a17a4070826d09861e9403d88110c1a2ce43e18e9c87cf2cf47948b0d070a08c40e787dd0e2d073e59e8b3516722eb47288a7680fb2cf45998b350c72073c03e8b3929d2394444e8b3080fb2cd459e81cf166e1ecc02987dd0aaa29ec28085351c36320c010824f102201f41f341cf8c72014c59987db0aaa15d453d851d0b62185c14c81cf161a48a43d28b3f10221cbc4514d5996662cd427686371ab22ce459e830d0ff2394457c8d7516622cdc054854c9ab313b459a8d59166e30bc3d992fb0f0608c46f54e25877a1ecc1af879727620e6465c8eb30b9a07248478e23922623fa6f5c7f715c62cd459b83e7049e3a3c6f593b087cf2cf43ee8053077a277445583e7161a0cb42138757094a127c59f81e5088619cc3188f51190135663ee84f917f6073e138826d0fb6014c5f38017234605640e780d097cf148451bc6070ae525766ac8ab08657073c0eb815e84273bc45c28663042639e41958ab107a22cd459e87cb047a001c57c8733161a0f8470c846d26263e04a938f3b002e2ff413f4733884e0e248a680d30f0613b44ae432b9cf22ce41958b0d166a2e8459e432b9cf22cd477883e116662ce4109832b15620f445f3873316722cf46e48a370ff2004c57c889710be231c2368e5897cf362c59e4213970a2f9c3ee8213166a2ccc59c8b311ca22cf2707c5d31d111b9e1f1815d22f61b9cab14be79c1e3bc45c2866317ce3732707c2131de22e1433180e51b82081c73c8b0d167a37246744dcd80a60f8c6f1801704de0adc1a5831b028645ea5f3cef1170a014c1f186630fd6042467e8f8302ba2cdc127826b166a038427c925d0ae1084e7788b8500a60f8c3318dcd0b8e2f9c6f18213002e38360848b8e9bc7014c1f18de300f629ec27c82f304d637ceab1920a85e70ad417982b69bc713f4300857497cf09bc15b831b0755084e5c285c70cc63bc46e6805307c6378c00b8be70425378e7788013167e2774054820115f22c342258e7913b62cf26eacf5119021c7c0ea815e9b9b1b440728dc1034607ec356911b0e3d1cbe37289dd079a1ba437584272396114c397890e9b830f8c764472f879a33a435f86c10e5e4afc4824db78dbe1b647ad8a971f7e2b9216ec7d710620b749ac4db5834e3bea3f9d3d90c12183c3f980168bbf01e41aa82c90bbe4fb26d2d1a50c5222526c9c6c10651361640c890e9aff3a145404d69813e026c38f4d6591fe24cc130436d911a0db26b0c203234605626aec5171aa725c447f452f813a026c297802105010f561ea8aa29a83019c4b54d3183c2433238cc719273520de04f88371f691b5e03c86d69797120cafb8c7689132f2c59c41b38cb606cc2cb43a7874e0342018c4890061349e87c8ada9a4703940db4d1f83d629d207bc8fb01ee234a68dcb3d0cf22d5a689cac9235e2bda687c239085a279a683ca9d0cde2cda395ca9b0cde2cd2314c1a113dd05de87388a716ed02a69138183002605dc35695430d66455c16481dd090211c405484130c52196c44c8dc08d4b2dd45b193b116d505de0f081df0d4a1cac0c1840b22ae161c6d9817700f533ee2b1888e99eb2d5459d93c70db6004c5a44cf38d421a7451486b911e533967aa889899af3d7455e929315dd283e44583c5141e286c75988fe996341643254caf91b223fa63acb4519de2c8262dcacb0c3a2b32617d03f166d307646988f0865323ec4784133a62e131a01cc039065100160028132822300140884a01800a280260cc0052071305e0028f6e8eaf00e40028756982b001489c40f1807200140784c09807200148fc4bff8072001493c4bf9807200148ff4bf7807200148544bf5800a00e48c34bf3800a00e48fb4bdd807200145f94bc3800a00e48ea43bf800a00e41df4bb9800a348a278c005007213c24c4c00513111eee01c80050f752ed6002803920792ece01c80051a3d2e9e01c800517f1283e01c8005141d2e6600280391ac11166002803908b12e5e002803919e9276e002803913b5298e002803914c5191600286448d5300e400286a8972b001478f411d800a0472050c039000a02825c9c00527790a9600282a4971700e46934a8580725352540c0051d1929f60028fca94f3001401c93e894eb00e4002904694e3001401c8e2294db00e40028f3094d300148bb4221800a0882533c0392959299601c8d408df7001401c86fa94c3001401c958c94bb001401c954e94b300e4002938294ab001401c931094a3001401c93ae949b00e40028f849493001401c90b6948b00e48c24a41807200147f04a3d800a00e46d24a39800a3daa51ac005260d28c60028039254928be01c8005213928b601c80051ec528a601c8fc0944b00146c24a21800a00e48ba4a1d80724812037c039000a01ba039c0050072) (ReplayFast.packedGroup 6 0x397457244e19cb2198c33d80131fbe2b8c5738a8d15ca49640768ae715c62bbc9d18e050a6e13845744e5d9ca22bc272cce5b15d22b7c72c86a315da2bc45d08ac29cb32b74561800715e139363b28c7f245e3592720c6bb1c8113865738aef139a2bc435b8e450d32200c27091789c8713bc3bf494d9c561ce444a8899129a167c51a4e3591124adc44a4e2584be11341cc4e11889e26ac2504e0f8f72279c1c0914d06c6519413087949bd721445ff8ddd893e06fc2524219a5761e5447982192441197633f865c9ab3096495e4d4b885652ba5f0c7ff17c134f60fb84a497270f6c7f9465d8a461f5c69e8a7302261972186c30d147a2b3205bc3c306be0e0c4b48dfb1dd623cc05b8e8a94470f0c22891c71931249e5a886751cea19c454e8961164d0cbe5b38283261235646a5884b16b62da42d283c9047a1acc4f68427100a0e048a68389111a0d8c1b2878301a6067c27684f111e618e448588d90cc6036c27784d3164e2e4c33d8b51166e3bac5118647065e249a6accb5b1ab208f41e4914d23222d9a6acc42716d1352e5ad8b6517422da268ac06713261b1a421c8431cc5129e36d804688fb11ec23e8017094e49b47264d0f86be41a2619c08d128d2ebe3088685286e1c348b9876106aa08147db801697271a145ad823d0a6e0f4c4f69141234a1ccc4df8b81120a019c4788b15148a24c44a1896b0f0613d400684d906be2bac89891131ffe2daa5c2cde30526005a53dc3e51dbd29de1ab950885b7293c12882da90e7131443984c88f571ecc94a87ab17b125ee31088b892bb291c83888fa916f49a422c4711ab821c4244ec2cf299d21163f7914311051f16101810902bd0aa61548b128f43244436e86e1121e03fc83447559c22402473188b68b7f16542df47019ea6398a018c701006222f2380c845108e1c0400b4031806214ac88386608553391444c8ce905524f923a8c6df114e1304049869b038a2f72397c0b9032205b238bc6310e791b9e5618ce915bd1b5e0bf840a8ca34154522463d948e18d6260890e84d709ac98a46178c2e07da318cc1111f656720fcc1f90c2f23d4492460d89ea1e0a300c5fb00ce260a2f9c1e114b5171e96e8638863f0c7c2f945b189063cea244c48916a510ee23e87c487cf35cc5c940f7a5f63d5c61484f501ee258a162c1c917b905762928e4282b303847fb815c8153039405440b19a32148c389875080fb01f43338b4f00fa199c0ac8b5300ea0a0c68a8e790cc608f41628ecf0ff2362c81687870d6602c2162c07d0cce05645a98075050639e411e8d1511161e043fc8ece835f222c1b183650f06003c8f3415980ea39e403e86670cc62e147788b4f047a1f2c42583d113ca048429b8ecf0e6645048d28ec111ee24140ac417b9e6a005a0acc94711ce44420a3c7dd0c1a15d203ac0751d9d02a61f28c3280eb01d403e86670cc62e1455a81af1de2014c73c80a90c72039403d814702b22d443ed85750b66169c93d81fa82b32d3c02981590c02160c2dd8f150fee178c5eb900082b31e2401080530a6a155478a87dd1e72531c5a9927b0ff240020a3c63901ca01ec5a7824b01c2161427588b10a0214645a88f170f662d0430e8147049e31fa0a3c0d3169e2d440a38053056a1f740428b52828f0ed41f283e31622361c57340a980ea01f43338663170a2ad40d78e791de213f427c807b01ca02a40a3805302f60b140ac417b82f60b1687f81fb800e2bf20bdcdc11d924edc08f83e5036e0774867843a828f03940c68b4f00a62794090824b016a07ec2a68b510eca05ec573835f042652f40a38ec9036e0f942098b11111e187c542414780a6081c0a38b11056a2e843ee8b52842705640d180d082f70f8cab183ae81533bc403a8b8509fa01ec07284f900fa199c3318ab5169e014c73c80a903f615340bd83e324a905ee1408e8f013e35a4193817b1e2507ee07281fb234618c2097c2811d1e352a054c24f0cce09b41358b5115ce1ecc1af83bd073a18f463f407580fa199c55a807d0cce02a45a0861d1d9e2e145a78e7900ea1f743ed8b5316a202163fc8bec80eb02a403c8ef1170a014c3318075259e1554042857280eb01f433380a91682187403c8663170a2d3c77880531cf201d427c8ddd116220345a8942b0eca3dd401b40758cc62e14778805300fa199c162807501c204ba03ac07500f2091c96b8a271d860bdc6ee85af22ba1e84159412f8cc62e14778807d0cce06bc16280a900ea014c3738639144e2044109883b025e421a109cae71de2014c331915d06a61d54415856704262c42162c09d144e15344168841034902a60d78ef1170a014c33185c701523d4476b40a98cc62e1477881af0b8e004c8438ecf1cf201f43338f170b1e0f9c0d28353101a0b1407082472b0e19446eb80a908750b1640683530b8e01d402989e50dce2b9c16285670eae2c421f3c54d01520bb600380368427421c7ac8c98835f39e403e86671de206bc1f28b110d6633a476741af8d663bc45c2805300fa199c33181af042601ec76784fd0b6215d43ee8b4f1b162d4a109c3e70cc62e1477881af06a2084c17686170b8e1b5a30bc05312f6027c6f1856685db0d4403c80530fb62f6c6eb8ddd05da091c17d84f9014e005c2908e0f0ae5084e1f38ef1170a014c33187dd04262f9c14c421380fa))))) (q (q (q (ReplayFast.packedGroup 6 0x1114067488390c6173e45f85ce90c7055c5878b4710b72d2c76f8b428c0712142ef86d902ae2c3c0418707169a3e4425840cf86ce105c7098f4f07f2093c06744b19d3e2bea242c6d90886180c25884850e4f2bec37dcecf1599180e4538b4c8bbf54d48608b4c8b6b1884447415782ae396c5a6430d87c24a0a0abcb4b02ae0c3402f8b46895f426c09b4157861a2d1c0ab8811159a1254394889523e2225c21784ae861b055c1868863169616d435985df18aa3b0a2efc1570db2177c5a688390e19177e65581568b6b363c186c5b516960c345909151159a001c57d92dd086a177a2dac30d164223145a58157159a001c57d85b5175e05bc93182050e4d16d61868b210c2223140ab88110cfe3bcc6188758861b2d245a1815710221ca41868b4d11463c5c45281cd0f921d9482d94950caa1bea186c82b02ad08961af91a082af2b345a581571686001c57d830d044a102472f85b50fd908965668157044a2d1c5a58603061a4504462872913c21fdc7618897112a082c265835715661dbe8d286288ec302ac3f64603844a2d1c5a487c90f962c847d88ab2861b2d2c1128b47159a0c3430793171e290c36209830d0fee225c5a5430d882608945a38b4b04422314566872913c2220c1ab8ab31132001c57d93170b262d0c11e91411d8227ba112cb4b159a08945a6860323e20c32301c42f0967017c44b430d82ae27841868afb1e7612cc3fb87ed0fde180c44c84130b6b102c055c2cf059202ac00b85830b1616d2301c9e10ffe1ca44f745c3859e0b245a481b90e2a005c57285830b1616d4aa544b39692212c56684950e52225c44a84af1026206440d8b45096616743018ae50e2a02344a385c3067a026442f45c38b862d22301cb4900662acc2e1c7d1234a2d0a259c72913c218a2257cb4913c2228c45284b3120a12bc4c0808b21e2216a259cb491096167476644af839a23c448288fb1286277c2e19327054112b67418016844b2b3446191ef23ca2bea0abc15704422d2a0abcacd1696055c1128b470c120b4c78a422582ae3a1c5a68b4b13c2212c1868afb05a6174c3018a3a82af055c7438b4d095e1d845a3415796923a1c5a68b4b08862b3439489e1095a12cc4628b4718160c3457d88a5114e3134236881b15ca0d7c8eb8dfb073223fc4878c0901d2093c4998f0301f21904447822514221dbc13184d10506055c069838504624c54070476196922d2c2218acd0e5227841868afb114a229c236881b0db22b941af91d71bf63024781820d0d0e1d82257cb491d0e2d345a584af08862b3439493d90fee22543598a2b114a229c23686d915ca1d7c1af91d71bf63acc1068f0318110b4e23782d29d0f230c74344af895e17a418d8acd1d1e182400b84711e2a2d2a747cb43065a2d245a380991d1e217a257c32d16922b344f084af168e2d0c04c8b4b0ff228ac42c885f08da11cc2e28ae5169a362c8f8871506be3aac8d0859d065112be257831b09631c349668b4c895f0d5425784b125ba1d7a78bc82916893b5617282e119d939fe40189049c1b1fcc1058ec29b9b17e43fc8e9d1a6a0c2419e4b859c9e53da162c7650caa2f0a110c3b516922b341e683d1077a0f4c5598a971ea62d045728b0f159a2d2416285370d1202a46b58b85168e372c3ed8b4516863b543fc92fb275a08fc1104dcb8d1202a46b58dcc970b1a243ee8b849ad7080470642c595ca2c3c78b8b4116922c845728b0f000e2bec91f8b311ad62d1c6e58b4d1eb2311c0498e2f09820b126e5c46d118231ec70c932c9ad748fc598846d16922c843de87891096372c73f84ed1ad654a463d8e19002e558c79a93449ea72d241e68b0f077a2b941da83d115660f4c54b800715f611b471b8b4505de2d1c3dc8ed516863d2e3fc8f318f023cae1bd88969e531a1c10680530fb602a466f82f300f536be3438dae9e3f020c8864f17968a00cc78ac00715f53c061ab85e69de72d3445f87549dd71c344674edf8ff22e5e5cf8acc9353485c47f493799aa0da41cc444f8ff246ec4138b97134626a42278905126e0e645f08edd99aa098a76bced71db7109c5664ed7959a1d945a487b90f022d243b28b41085a10bc3dc89e11eae3b5c69a82209daf4644540925b04413b563b28b429d9f001c5a54ecd8132215a764c941067d3b163d98b429cab2d0c9348b210ece1e0c26987811662187c33186850d122d0478090050db23d6472a8b471d1f1fe45a54e5587162d24425882b1caa48ec6818afa9d1b45045a489e1229a0e241c08899112e4eb4069888d06be0d8c35985a5168e2b944f788f10e52234c74787831d1a134c59886470db248f47ac4e8f96921f2c3d98ab318c22d12746c78324d213b48e48b209d171db446c4e89885a42841c04e85802637960038acc87530ea46f2487b83be21ea73ac053056611a4136801701c2358272ece1d1ff22f7272cce1d02a104ae0958a5c8dcf528448244e18cc6138434386890cfa2b9c702868d95e2004c7ef8ae315c22b9457789cd0d6e3ecc39c85ed0ea61adc722889905d2422c60c806712fa3d948bc44e1951a3964270868d0dce2ba23a9c6b71b051b9e573801315ca1d4c36c86e71cba2bb2373cae700262b9441588b315e2230435b86e68ea72bbc0098ae51cea2bb44158af10d6e39146bc87f715be23043a94e758026) (ReplayFast.packedGroup 6 0x397c205840902fe0b3c535455788860b4c273cca51dc512ee3ca87990ed6144a02fc05f169512cea50833c80bf2b3478a80cf04422d245668b4113c2017c2598b4d1d6e024c5a1948322822f0c48286eb1d62492c4c088a715ca110c0e484bb0e7e17f47178b3124822a5c09d853f0096386c6f68ab28977033c5a08b490cea01f49208a968967017c5018b4686e32054536405f8966017c5a180cf06e1111e0758a40878b118463943719dae35d2166c349112a225c36082e501410b1e46082c71cc620e48f442c7918247f425d422da29248ec1678e6281eb096496883c50a0a234c1b580f50739008e5a582c700462bec2238acc80470b1c01182d127be11cc4208b0f0fde1fdc5cb402396922d0c0118b45169608b406782c7117a20ac5a387f925f63b5c44b42c79686008c5a28b4b169a2b345a480cf1682024c4f09141000e3adc57d8bc30dd653ea116c7271cbe36cc0ed81a70039008e010802310760dc47358d4f0aae08b416682c7248e1e94a768e6309ce14b43a381791e36156c2ef92e30c71139e011883b0042176c9678f130a5a139c2d5822d0f4a177c2ad863886e3180c011c0cf16822d341b88443169622944538c4d0dd608842218b49019e2d044f08acd1686008c8a089db1d6e520c57d8b0f120a11b44878ae506be3aca1b8cb4d06e22b945a580cf16821e244f0870b15f63cec72f94fb1d62204441484130dd222945a38897113211843ff88011b250dc67188b4b1bca2bec79d82d106e1220e0678b41169219c403e8d1916411c2e1b3845b0442033c5a089e11e4a1bac37491a10f7629522efc0d316922d0c01085bb10762b942ef8afb06ce180c7358557045a0b34a7687ad0f4a398c29687db156640b4566460390760084301855703c208b4a76931a8c07177c57d85bb0c06123476790ac8c07177c5a1853116962d1c3fc8a2a8bbf20ec01080cf1e762f5c168847327be155c3f78c6f2b8221b446745bb819e177c3808d690b762bec24186032566275c3858a9707c24cc418680af1f4a177413c95632bb6509c275470b819e2d045a5870b0d7e1b042dd8afb0c06275c5a38acd09064acc5598b4913c2218e5a1885ba28208f44788b81148a4eb2385c5bb15f6180c4eb8b471696362c5a1460396962c3c5668ce90bbe1b643808b311692033c03e8b0f159a2d2c21385bb15f6120c1108b4113c21b0435f860301d2077c324933d111a188430f88b507022ed444188ce8c07177c36c870116622d24067807d161e2b345a584270b762bec2418221076609cc5598b43047a355482a8e8c8b77033c2dd8b4a8bbf033c5a5860315f616ee4dc8acc86e34ee49ae40cf819e2d345668ecf15f60dc43518b46819f033c5a14307902646dc2858c970f321db46b2428b91f60a2c52e41d58cee33420abc7d50b3e168c79040cf83aa2b940ab8b0f0e5227845a58221197a033c5668ba1084e33a45cf8b470b4a31844f794191565033e5a58157161e2d2411080cf16421f2465e872913c22d143b2913b0e16525429c85bb0826226418389ef08aa067c48788fb12ae25042ef8d55159916ee5a58b450a722d1c5a48221019e2c843e494950eca1c2c89d8157161e32f437d8afb0e52278476d8899112e1acc18389ef0fee110c22a818d1a96397c2058409121e23ec19682c90156255c4a0807b0bbe183c14185bb0fc613ec440817f1f01121619d8fe5047a371c91241d59696055c0ea8b0e860f473cac294d913dd033e0ab8b0f169227841838371168e2d2c0678b4d1ade276c56640cf819e2d2c45f92630d66055c5878edb11310dc60ab885b161d0c1e242830716922d0c5a28b470f72055c587838b019e2d2c3fc85391eae2d342e08e8515f648ec4088ff11a8e4ec40dc8cd51ac90c1e5a180cf169608845a4815710960e2c2428b450d0a14dc587872913c21ecc3b28863112e226440288030d6627bc93195850336352c45f8307169a195422a844b11fe02344b3894719ee264c399878309ea002c006837109b1218e0ab8b4b1db62c3a242c48510c631844318b4b0fae18440ab8b0f10522e5c3fb90a6932708f45664603907648ea242cb4302ae2c3c24287d70c05121643180cf0c222d2c2428b4d117e20c443e917305ee221216ec611117e0b72301cb471dbe2d2a242c157161e2b940eacb4913c21d5c56640cf82ae2c3c36c860310c6033c5a681d513262d143eb86111dee121464c8ae50d0a35347ed85e11f4a005c71883b3075a33f40ed83a701c20fb24c9cb4316921b645a58157161e033c5a68603191e2cc471384c113261efc0ea82210d0a2b3411e87329327238c4c9808d128e2b344318b4b0442055c5878b4910961ca42138b430bbf226489d8cbd0d860cfc6a541d5969608845a48157161e033c5a6860316621b644f08b210cd6326471384c121a62b3421381d5168a31d43de850b191e22243108797119248046b241d582ae2c3c0678b4d16421b644318c9915ca07542ef888398c22aca0eac0cf169a1b640ab8b0f10c6180c5988c9915ca3e4457d88a30982389c77b8485152e1a1c44185bd002e07540ed81df1a664df2441c789109611122efcb49019e2d3436c8157161e218c3018b310f12228c2608e2710964324222c8e321d9033e5a5815710c62d24587888315ca0f0c38684850bbe033c3518afa819f)) (q (ReplayFast.packedGroup 6 0x2c422dacebf00f5156e838863c8a2f0f348d3450794fa202447581f1133a1154229904f011912c611e9191205a0e040ce8bb8819f1ce4825921311e1017e48290e08047008c5878acd169633a45a48023161e2b341e68b4b16862e845a386fb15f6109c02f889f019e232c5a089e10d821afc5118ae514922e7c65e919308a61fdc4788a6111f6228c40e8811168a113663091352ba61fb41ac884510fe1f5c8d543a7942a0d942da42a38b4629f2110c0c3125504062128d1725e204020aac10d1f7a1984294937b1f4e0ecc7188155074e05fc79642198896471c7c841ed8fa20a5a08dc51f002d017e02f8acc801f003c47c408b985213d202fcb4b00462c3c5a480cf16820f345a689e1084e017c67488970d821afc04587bd023647c45d085f911e624144998deb22a6383c50082188237033c5a08023161e017c21388970fee33a435f86c11d9e2bec5a3882b03da467408d41ed968e20ac5a480cf1682008c5878ce90d7e1b042138ecf15f6278491d8ae5016e110c339411b96921ef43c480cf168219c429b8023161e0f344f086d91cc62cc463a90d30a16222444686210f2e0e0490082e71839022e5a480cf1682008c58783cd0fee109c7678afb169a27845a285bb107605e489a8ae50aee0d7c52580b71c220b9c221844d11ee241433988b5121e269c36c8e63119e17b4598884b0a0e20842e8405f80462c3c7678afb16422e7c3fb8b4317422d1c415805f168a1f5c5fe8179226a3df43d184870a3a4b3c774855a80bf033c5a08b4900462c3c5908eb713c233a435f8b432282019c4be88f7128e23cc4b388f1079a2e845cf84271d9e2bec02f876501164e5c67b8a970e6a1a2439982370efa046c59894fd0dc5046e5c581ed111e02661b288d881172d0c5908b4900462c3c1e6823d20ee1ccc27a867b1ca9017e7628b4880472b345a580cf00be2d1404c8883000e2bec24a8b4113c2166c5a68eb709622d1c41486351072225c209842d11ee24144d380231d86211c2e18bd5059e022c48789b114aa28942de8c630242110c1c5855b002e07940ba81e310e6046c15183ea8117017c5a28099159a2d2c0678b490442001c57d859b09622d1c5a189e10c6a2d0475b8b4d1072225c21688f312e21c6c04584c11eb21b943968fdd16421f241128ae51b6e00cc28b45c3819e2d0402f8b4b168a0264566800715f6166c5a684b10c6a278475b8839112e10b447b89a7108e2d1c011880b11e625c438d8829259e170c04584c11eb21b943968fdd0cb21e8c590867d0f5e1f6454b85178a2e2aca423c6eb20c6228a2e1c0230fd2017c5a28099159a2d2c0038afb0b3612c45a68839112e104c5d88a5480472d2c110805f168a0264566800715f6166c5a68839112e104c01184b1168e20a43f687ef0156170c9b98ae506be46846f38a5490732b345a5883922822d0a41ccacd1696033c110805f168a0264441800715f6166c5a684b1168e20a43fb87ed0e36008c3f785c3015644d44498b410c6a3adc24a89e111e623dc4828c191266257c41c890f136229542de8c63206e110c2328a6b03ca3a340f1823d046e03a41318cb890732b345a580cf1692088402f8b450132001c57d859b09622d1c41487ed169a13047ac8fdd164228143e48ab30e3b08f47ff471b8c6a017c5a28099159a2d2c06782211106001c57d859b09622d1c4148b411d6e2d344f08e1d112a22647fc87f705d2104c3f687ef120a0b4448780ab26e6089457246359696033c5a09483168512c65a580cf1682427c02f8b45019e12c47ac8b41169a1bac5a58acd169247c48df8eb7000e2bec4f08905121e3b2c572803324822acc4318a9689632d2c56680cf1692088402f8b450132220c8f88b411d6e2d340038afb13c2228c26084b11d62492c57290cb0e7e317c01988f310a6215455988e912663e845a1885b009d12c60678b4b00be2d1404c8883169a130456691f116823adc4f084b1132a241435f87388b3711cc73544b1819e2d045a691bf0c69026625881e10372027436c80cf1696088402f8b45159a12545a08b4913c22d0c04c800715f6166c11e871b169a1c74a4188a71ffe450475b88a3108e23dc4088819128e257c1a084650522279c127841326ee156a38dcb431696033c566859b047a0a0c0038afb0962026c36c805f168a2d2438d89d710762cc403e8b4710724eb428090f28b372b345a5800715f62d0c258805f168a2acc2cd8b4d13ae2d1c3fc889708263b1a2cdcacd1696033c0038afb168612c40f0809d0db2017c5a2889f0e3a228c423881110322d1c1ab87d903fe408498b855a81332d0c0678b4b00be2d145668b4901321f24590800715f6275c7ee871c89631b64067859b09622d3439185bd1686211e02f8b45019e2d2c5a48acd1682278445388a3062a001c8a094831d6e2bec47b8905134e243c7588ae5006649045598a9710b6208a258cb4b159a001c02f8b450b36398c423847b0961166e0678b4b00be2d145a48acd092a2d044f0871d1ad23ebc38f85e10bba001c57d89d7168e2d0c04c883922821fe4141859b0a9a28ec59085930986373241cc05f168a11cc2dd8f3b04fa491a151c5290f5a408415194968e8f110c959472780ca08fc3628385175619444c5470b932a305c39f460393a604e22efc2731dc616ae67592b28ab7) (ReplayFast.packedGroup 6 0x13b4182856f00a60142298c4831f4a17841d983ad002e09fc1f18ec71c96014204ac4e7004a1fdc41580130046323429887a30a02025473e88bd0db215a603e8ea3167a391459940959056004c0128c8d0a62040c5eb87a30a02139c03e8ec30fee008caed80950ac622546e480e301a203a42b4456396ae4e8c59e453190561f644368d9f11663c1c45a81e10bba2f5c3c844e78fee0094009802307eb2d547228b7287cf179465680168743398c4578e82858f48ec1168db51cc5074e012801303a62dcc16387f71eaa2252163c1d316320b1c4158025072b2fa441c41d38026008c425839507420f9c4ea8b1316363a5429883f5162a1d943d984e70ac62c340e9889906ee0f045ec45639056356c11644e78f661d944ea80130046227c56f8b8706be226444a842f085a200c47888f3111e2684514825d1cca31fc2e68eb310490fd6298802507ce0e5441583f50db2226c91d8e6b15be2e1c2218e7d06be139a1fac53100260e841f38e95163627541ca83ef1056008c1fa888d0c3a18945868fdd161619c444c8413085e10b4722822d14321fdc39d8adf170e245c0bc89ab02da15dc34e43f580260e841f38e9507ea008a298c3e7158d0fd61fa87f702f212362bb869887eb391458d43e794060e521a4c07d189e0f9c5b48b5b15d62cdc1de835f111e44fc7228e2b04aa1d9c401834901410f9e03e8c4f07ce2d8459a8f0b1c8a38ac12a86990b3233bc5f2805f0e710f9e6278765111e0d7c5788ae3078f39141e0c80322f10e861ca802514062c421cac0251056004c01183c1241e0b1c1f383a116a22b9c5998b4f072a2bf21d0c3c107ce0094163807d1056483c0098023074227445838af915ba2c0457f861d0db61d944478e451c560d7c601880314690e861f382c71056483c0098023113e212c1fa888d0c3a18943118fdf13ba2cf459b8b350f66391484b8c0310060ba4478890512062684469825d1cca31fc2e68a51104a0e8462b8087078e03fa1fac3e7004a0b1c415920f0026008c1f483f51c0a1b6c1b3886287d32da457883e916c10fd6415801300461adc34d8e3518060fd444743e7858e2304012882b0a6230ec997871e878300940098b111d2a532458d4321a45e20920e9cfc91619009641588bf116a1a8c0128ed1117e173c415848d06422c540098023004a20ac45f90111da2173c2468321166e18745808aeb06ce2d9c5ad8b6913da110c20b83c307821c3400b81b903a60f9c44b9585100a200c44787670ed202821f3cb671a0e330ca6e43c1804a20ac45f8ed10b9e12341908b0116d2105c0128b69132e42e2190c0131b7607843868a5b0642491caf284e91e25009641588bf2022173c0098023110639f41e0882b0b9e22fc7688443110639f4012861107ce1ebc3d9888516c22bfc5748b13065a0f0c7a743e79056173c45f8ed10886220c73e80250c224044009802307ce27445838af915ba2bd457f861d07861d94ac2888f06d20dac2b1889522ce1fdc40188f110fa234c3ee850f155641646ac45638886220c73e8ed107ce20ac45f901115f2173c42a802487cf20ac2e788bf1da2110c4418e7d004a1844808856315c626941f394150d662ac49318ce70e19158e41585cf117e3b4422188831cfa00948088013004618742b188558d6623ac00980230c3a110c42a48eb8c2222fc34587630eb208243868ec31ff5158e2b1836711d6510a476c7dd146523ae1b38c370ddb321c5b0456395e236ac44c43fb8fba014c3459288804b404401243e7967a30dc58640258026008c2ae83c1004a57441f383fb0c3a2cf457c800718b50f9e3c4888b185e1d944f48b250cd62f941f343fb87f6070480a8af687f7269444741c18cd6142c6584025804a04845748aef15be36ac7ef8b8315ba2b8457187650942142c7e488eb1b7a386c0e0836f0dda47d4152439586ce0e521e0c56316762d7c1cac61d190d0096012932915de0f0458c402587f623341ca802515d22bbc4e68adf1b562b745468ae10eca5744250850b11d63f246de81c10252386c93586ed06de393469488c8872b2b8c1ca8b3487f7223430e8b3d15f22c3420b88990d2a0fea012c8cd072a27a40128aff166a1bb41b383e6872b1d944478cfb1b5a26941b383951b7a2bda475c88f202a33bc4d2488390564832431cc2f111d21567058c872bad214e00980231b921874a2d86b716a233bc59148398026008c59d861d19ea2dcc7aa86989063004c0038b050d4633920a1c1431b2d20865b9801300461b64731807d1ec22cf23b0c7610fdd1eee74f80168f2f22d477588bc8e6b353c7758e6a860b4a645b942bd917e1d7a12dcd79154503b65b98b3d00fa4f3c32340cd859e11fc066405196e60a0c4258aa316360f6459e866f13f2004c011861d0b9e2d5c86891011af21ae435a92570c92387c9d1873f01da14041828b6919de143c02f85fd1a2225fc4c0898311f6234c48488ed0eda096c15e822700a20d8c06e4305906239c2142c28506091c6e37487ba8e033f1c72646fb949a185a371c013004519ceaff8b128c6b07c468f461799e61ad434e40318e0200c22f6d1c3094631345238616803731c400d45e5859e44d408195e48b7f13542df45d9863e4e0420645d18bca17643ad42a99ca20aa2220c1b50881170e48b88f08b77391444b8acf084e))) (q (q (ReplayFast.packedGroup 6 0x1a6434d878303e216fa12dc4950b76226467493e515962b3c90883c08207125403e8013004637241e18be5020600d20a3c013004600940e9809500f205ac00d84951056227c42581471de20d241e3825b1b920f0c5f2810284b73bc4674825a878f014459e43499de20fa45aa4147802600940e98495028e2dcca888ce4828f004c011802503a6025403c816b00361254415884b00fa051c6e4861d17ca0f0c0818b5722020e8492c834900a61a2407483e317a5040e00980230c3a227c35b86bd0d763c2c081914113ca1ecc3b2913f130e23cc47880b511b2268417543c395b21adc56741478026008c01281d3012a01e40b5801b10560f0c02986890fda1f741e385a9028d0f1e2c892cf146d0f0e1d08ce915962b3c7018ac8874354fc2b1430393ca004c011861d071648ec45e8afd0886105c935836f07fa127c72683031429014600980230c3a44040288aa31dde2bc212dc3a116ae440412d43a1874227945a78b3315321ecc3b2861d113230dc44a842b08522bf440188f117de495c4c38917087a268405a816d05d615f434f43a18742277459a8c2f152a1ecc1ec81f31af22264aca86e10dba10ac21488f311e21d0448588fb00be037429f922e87431b6c6bc89c115361d941e3432183e21cea175c50f0642547a039c8d900e643940438824806b2f9430e8b5716c22afc35c86b5189649643b283d70a1e223c0608073006a072494a8a7c82d72d4428f8b6880f320ac0b582eb0eaa0fbc1f38079050618ec04a802503a6004c011884b078612542ae80130046139c1d08b510a3f326c56944e79586326c57343a1892a004c01185bb113e0e8444c86b70d7a1aec78589e5159e2014896835f000a23cc4d384e6874312540098023113e104c21393e5085610a44e4921110061ecc00288f3134e139c1b4803907422e5445e92691cfa1c6456444e78f66223c7128a2904ba399470d85cd10490f0e24a855d13f22d5c5b08b6915e22b643d9876506be223c6b993030c4a38942738425078629f435a95950b32168c3c182371452235448d89450f420cfc30b8d0b02d9139e312835f13ce08dc514894519ee07c40f98a8482d7212c01281d3012a01e41f382830026008c27389f9160e2d5c5b08b6915b20d8420a8765079a0e0c4478d732606340c31282371452234c49e8945120e41cc67b81f302d5139e24a810287cf074c24a8b732a2220c456b42eb80f220ac91d80cd1cc501e6415807905d63a7c298412596e62c1c5b08125157d0bae03c801b217101e604a882b1cc622f41f382eb002e077403c955f0fc501e641583e70036074c24a801309ce4b3c03c85a71f69139e415801b0fd90bae04a801b03a61254415851f0bb617543f187f111020bac41b43e79056398c45e83e70a6239f400d81d3092a20ac3f695d309cd14c601282c703a5139e2e9883687cf02543f18e632ac9025600d882b002602544c3913509ce2f24731935107ce48ec521924689cf006c0bc8577004a20e44158095003605e42988fd5248e44d44c384490fb209f491d824f0f5e0fbc2bb802503a6004c011807d09ce27e45ab8b61167a44045968abf0c3a0f5c34c86a122fa20847d986b9038640ec2e1816c8a63006c04a91351056261c0bc81d3092a004c5fe87d71e6e456428e8e7d259e3ba436b44e7804a01f400d882b012a261c3b0913502f215dc0e984950026008c22487d91faa491c13e923b18ee16ec36c84131132372435e86bb0d6e3c2c30e8f6113ca2c8c56788050d4202fc869913f1839112638887a2812b006c0bc882b0fde00940e98013012a29fc03c92cf19761f64163c4952996040e00980232932300c57e89b9159d025601281d3002648a404a8b73160a3d5461b4095892a004c01194cb293253246018f0b15fa2ad443c8ace8037074c24a80250026203404a82c7003621b40818bfb14fe2f521f4cb731eaa2a8467a8d50858f004c011802503a61fdc04a83e9058e2c1c5b08b3d16d218743b2888f06c22b621f4c0951d86203440587f7004a074c2248121031a004c01184e7058e27e45838b6115e20fa4312862306ce2b6420a8a8489cf043470480131f7e32fc73188af259e338c1d94449812a1fdc01281d30026008c29884490ad2139c58345698026008c01281d30fee02541634531858e2d5a224c82b088622f436c809503a6004c0118449160e2c1462e8a8e889320ac22188bd1cc60c0436c802503a61fdc761818d092a004c01184490a6227e45b98b6116d2434455186a70f661d941ec8d7917b21ad439f8d1111e2219447d45318026391401144e7892a4aac6ff42c7a556391457e40958fee074c0128013004615a404a875510da20ac76182c71792139c0c687f7004a074c009884b16ae2d84578853107ce2da2298c9f90c760fbc009802315b20f0e1e187b325f61d943c0835f232208dc11f888f1ae638943128a2911aa246c4a288f3067e1ad4aca85951a161e841c9c16d0d390256273802500fa3b0c0c687f703a6004c01180950a6215a44fc8b5716c22cf48808af116d24bec30e83c30eca1ecc6588bd9111e143c10e836b11a6496461483930f5623c22b4c4950b7514c604a84e7004a1fdc0e984951056004c011923b0db215a42dd81d3092a00943fb84e7105648ec2d891150a62367c438886d16c22da497d87652a7e) (ReplayFast.packedGroup 6 0xc6e5dd8b7286073d145ba42b79e1a2d7a159cf49157904160828abc852715747af826f076a4cfa0ecc55d1ebe2b1c1e98a91002605ac586826f00a6040c1da933f29660eac221831b056e3014927802282072b1c1e98a9100263d7c2ae83b502060764585410380a61a2c3e2810283b30ed42ae8f5f158e0f4c54881d9021230b20ecc55d1ebe0764563425b906a26d20ecc3b507a62a4468e853704b609cc0ec8af51c6e3c3c616935f277e38847ea852717ae558a0ecc3ef03b238da12dc273015e0a4a081c27300a60aca009cf5f0aba0ed400c83cd07a62c445488013162a040c12d8b0b0ce2347444d8d1d161a09cc61680e902124d74653864c84b7014c8d641d39b06317c36086bf23e2130492589b0820715747af8019079a0c0c009c019079a074c00981031619004e1ae8019079a2c4412d8b0b0f7a380c87b801300462074606410380320f341e98a9116223d7c2ae92f30206110c1f3401386ba00641e68b1104b62c2c3de83d30aba0e2c2858e2f1c064b6c01188890c42004c91794b324860a921cad2f30be6040a0e9c019079a096c3c483d315223d7c2ae83b503a6178429982931e1e4bcc1f4810285272bd40038b1a83a700641e68b1b06ba0a4c00c83cd1622096c585867107a6001c57a81d3296639643598e9529f62f1a1aec019079a0f4c548855d0db23efc44d429380320f3412d8b0b07a62a442ae8b1705260d7436c8fbe86db1aac011435d8aba00641e683d31522096c5858b1705262c442fc86710f7a3d7c62f81e506ba14042a780490cfa358a1aec019079a096c5858b11162e19c43de8c5f1ebe0a0c1e989d51b06066c1ae81bf05262a442ae83e702050d762fc81f51242248c474804d25be15444d68c29102e1b9a149cb110f7a2c3444d8e2f21ee32dc62f8817102a06f44d6425b8f1200641e683d315223d7c2ae83b512c2014c03e8b0d1136096c60280230c3a1924074868917a5096e7af855d00320f341e98a9112c20ed4149826f06ba03a40848f4d11362c3403e87891622096c1b6925913090d7600c83cd1ebe0f4c5488053076a0d7404e839486bb0a4c7af855d04de0d7452b436d993a2c5a1aec55d00320f340a3800706ba120457a435d98d61572149c019079a0f4c54883b50aba3d7c1d7835d0526258403e878902123d3412dc60711362c34344825a86bb014c17982b712c2226c586807d06ba491404f939101d2193428086890b5d00667af855d076a2b1c1ec8a8b07fa2b2c06b83a106da0f045648053081e52cc15989af0032327456a42b38fb630b4159955d1be9103e1fe801318b6157456583a101ae01f41da8d4887830ff456583a107810ff67af855d158e0f64545833925e50fa60f085e114ad0f9e7af855d04de043433093611c7a52cc612802287832b3c338855d076a18ec06b83c115a60f1e31d8f5f0aba0ed41e38d5f0c910f1e7af855d076a316c00994b3081e229a1e0c63b1c5e03a41d892db0886316c6238fba87432b3c31d80d71ebe15741278273135e0e8456487bd0a16124a1d0cf5f0aba09cc4d78ac707b22a2c31d80d700322b541d08c9d29650e8631d8013004615747af8ac707b22a2c0298acf00fa0ed492c80e9075a122c1cac6891fc50db62ae83cd07b22a2c08483b527120ec41e6855d0902349a1a4c6b100450c0e6308b14858f1ef428590f52206207440f8e2284b7014c3ee88ed0ae602742808da71fc5071e24083ac80331a2400d94b3158e15740e38ac5058e349c22580230db2493c00c8acb221a2b3a0e3c01b29662b1c7af80530fba0a0c2ae83b5038e2b3c4b08075159637547b48d39188e204424d873b0786159401141c7803652cc2ae8f5f0fba0a4c02983b502d61f143088ed3038e2b2c846900d0a32178412d8443249e54c401142c7802615747af87dd0526014c1da8d270db23ef406b87c51da642342ed9342856709cc67082f3248a38da12dc55d076a3cec6f941c7838e2b1c1ec8a8b0aba0ed47f8848b1c2d071e408855d1ebe2b1c1ec8a8b02d62b2ca5988a5114637146d184430db22b14011941d1f02458a0b5d10d010609bc081414795b22dcc1e68b1a820704341f183ae818b1ee43ca4095859e310c20840799ba22dba039c1130765014615983e500ad011e5438244806b464c26088fa804b1a6434f81c70189006e04a8079003600940e9882b0026008c44f884b008e1344a8787ed0aee13a41ca807d0206372430e80350d6e1af435d8f0b13ca2d443d98765111e2f940288ab507ae330400288f3134e01cc1b283c280a320ac01281d30036025403c8047072a01f424a84d12a1e1fb42bb8103002613a401a8f0b00461adc5a887b31b9218743b2888f13ca1aec35e858b050601440a38a9907b205ac350903b0b762b3c4028363183905ae0098dc900461adc54c925705062f9424a86d90d260c0c6ec8e7d11790146009802316a237245f287650c3a214c59186f10a160db438040358026372403e84950046212c4fc8b69074200d402881478fba1552081c0130046040c59e91010c3a1a62081cce9028e040c569414799d22b42081c01300461ecc609825a808f01e404a801b004a074c41580130046212c0b58147008e2dcc56b8f5519d1011e009802300fa4c241638c1307de261c05a810304b62d5c5b08b3d220250e402387650c3a)) (q (ReplayFast.packedGroup 6 0x2b64a668ac50386178c565806f010d178e38388bb0bc5070e1a18ac701820c2c5678ad9299a2b1441d85c1049e070c9238acb0e0e14ac2f1cbc92bbe005a2e0c7f915b1070e04381c30dc6187456b8343158e1f0c6a388db062616c6060878906862b1c4e486e3113e209c56c8005134d15be56b8343158e1f0c6c8833b061627243c382970a8221dc56c41c386862b1c4fd8ad8810f1b8c30e8ad706862b1c3e1830b01821e244e4889f10762b646c589fb299a1fe400286bb0d7a2b1446d89a700ce24144be8087104e243c74e86f121f6192486981c30f19021e56b87c306862b1c1858acf0602021c3868a3124762b0a037c6e30c3a2b5c1a18ac70f860c2c06087891392227c19d917d0f8e0a542e0883b15b215bc6c587f917c2278c44586bd10b2236c037844f016a16c456145c186862b1c18586e30ece15be30e8ad70f86272456c8d8b0ff22f8435e88db1b221dfc2a085e286170c2c1cf421da386087228cc5f90ce2317c28c904b03d615ba067c817102a1ecc5ff88fb12ca022c97d87fd109e033a2b7c8fb043b2ee469a40f58ce217e462f86910e810306568801b15aa2b643fc8ad706862b1c56987b3242227243718d8b17561adc35d86bd07863d5c3bf88970b825264214890511e223cc48785e309de0874514856f11a6223c07a80c1158636f40c48aca843b2b5c5698ad10f66006c56a8ad90ff248445d586e31b160f0c66a821d1c363f242808acb0e0e44f22f1c8f312ce21dc27a800d0add14265c8815c83e717e4338915310ae217419985e30a12146437088ff11d217bc31a81f321ae55222f7c741255a1ae453a45e38bf2217419994a122a619c42a7854721ae488c62f87410dc21b7435c805a8a3317e439f8fb30c6911ee07c88d48687396c1a1839e88d3039c1778cd6873f006c56a435399ae230c23d834b04950d0e567830b95a21b8c7288ad884970ed48ca80e6848f0f4c1f480071545076613c85ee828f21642cf885c823f2c3458c866300fa19bc3088a91131a014c2ba84fd02064b7403d8209093603946e0875b03be3e9408f834d049611a2081c98d0a42014c3088d4d06a639d417d8247110203846b0883481fb2b1c009855d1ebe0f4c54881d9002615747af8103158e0f4c54880fd076a18ec0a38b0b0fba014c4c6868b0c224a242f185191e4e403430d92dd22c1072e10486cb0eb5051e0098ac707a62a4407e855d2212040c58a8f5f028e19ac3de884b0e52006c58e81cb11121954917828b060f1be49218e2e839719ac3de8cef1b7a48240e5828b103e42543cc41478a02494c4c6839f161903f656383d31522040c58a855d0026051c58580fd0a02142c9298b0c81fb2b1c1e98a911ebe157400980fd03b305ac58640fd876a2b1c009855d16fe3d7c88483d302062c540a38b0b01fa0c0458b87b903b240bc6de86d903960bfc1838b1c81fb2c5c3dc8a911e3e2c3433581d9205e36f41a1801701fa1bdc5f2898481fb072c54880fd11ca01342a7830b192e1e643b6824f1aca4e3c18888a516390d0e07481cb0b7a03f4472804d0a9e0c2c65087988617072c36c88111026205c4278b1d14b20a9491d80bf2c1d03f6074890311f603f440b8365017e1e64127830b06220ec420088a515ea120c58e41d9911218743c986e310262c720a3cac707a62a447af855d0206004c1da814703b20d0c78f8b0c86871a2c02987c5002e1c3c3368343163919b638688410cd91c3e30e86b10e071b9c357c58d06d919b658a8b130eca0d0c58e923b1eea2bd21a1cb151626321458b42938d620db20a3c55d00262b1c1e98a910d160ed47af80530f8a040c28081470ada181400b82930685051e0818b15162613b458b8d75162e1fe40a34343a01e2c72150c2a10685094e3db8252822319b408846658db61992001c36300050096446802486431b04190469388da1a4a1d4c9870ec10e961d283a88d1f1a3c391401d8d1e007200fc68f003d1646347859083171a3c0c540238d5e008a356c6ad00451c06a408022830b061401145898b12008a367c6cf00451b46368802282fb05f401141838306008a37fc71300451bf638180228dcf1bfc01146cd8dfa008a365c6cd00451b2636580228d631b24011458d8b1a008a355c70f0045163e2c780228b0f161c0114253801a094a001c00313111a9e2498d988ac7158c5b94225877a089225bc68911bd06ae24581aa810312dc04046a3a2d22fd2349c3e11fb1198604f8e148c5f520c53840b181623eb230dc6891bc517ce4628bcc8bcb0fbc9f541e78796079a2eace470c35174e89b8b728b9f0f348e245c3986a2b5a132c26516e516fe1818d208b731f545c941d587b607522d3c7b317b114562698514870f1f5479040f1879a0e1a000c00101e10bd646182f489e300b427842998fb60a62234c7db08d115be0158b948ad3020c9fc456588ea44ba186cceb061902a634480a88ac31f5c5f345558fb648b21dbc3b71b0d15460158a008597026c1654533906632ca298d26d0b71147e3ed862e89cf1a1466f449f8d0a27fa24dc6871a85124e3538b7281570b44055448b8e562d7a10fc2e7043d051629b8144882f460c5774045803601121a3c34715ad103e2b08b3a87fb58545b943e99d762c121f3cebd15ad0f06aac8b2a875f50b45af43a1a7ee2dd21aed4dd16cd) (q (ReplayFast.packedGroup 6 0x13142388f81050211f60be8d2286a7157424a8aef15860f4c07383b50082335c1ab85e715ce029c1e0867115e20af410082071f020a0215ec6df0d6e3962140c3af15de029c1e080e7076a01042ae8cd706ae179c5738ac301e22bc4761867107a63adc24a9483139a45044828921239a413c15e828118850af61d78aef014e0f0407383b50082157466b83570bce2b9c56180f115e2001c56e867107a63adc24a9483139a45044828921239a413c478893905021cfc45384c10bd2119444081c90fb22bac717840f08120b24167807b09d2161c1b64281939a2bbc36c86eb06da2f0c5028aea81e30ebc57780a70782039c1da80410aba335c1ab85e715ce19c456189cd0d6603c40f28201209e1cec3a086eb0bd22bc48a088951d6e1fdc5e18f8119522baa078c3af15de029c1e080e7076a01042ae8cd706ae179c573867115860f4c4e68495098a110c5788c47189a387445280072906450444a8eb7081e26c44088add0fee2f0c180898708e22bac9a887d90f4501065778ac301ce335c2ae8413050215b457687d915d616bc57380f100820e8457891dd118a310c36c90128083039c2ae820d06a61c34020860908fa0af2140c41315de0ebc2ac8cd70aba0d5c5778ac301ce2bc42d78ae701e20834462886105a60a022d7caf108262b0c2ae80071132225c56e86b30d6e1fdc98b85870046060c2028f810fe115ce04188bb16f115b620982f3075d15661798548887f057c3a5875c85e7392457841b1a49626b2053c2f303622bbc0738cd7014e20bcacf40a795de039c0538e050aba10fc10082f30a9206c41d08cd7193a1d8221fc2f30362567c57780e7014e335c4178e05081e01f42ae843f0a02193434490a2887f2bbc0738cd7105e1f6c17980a700a60ed43448e67013a16ba21dc58d0fd90bce2ae8cd715de039c19383b50fba22ac0298357057208a45618c8b25ea26dc179432791561f741ab83270ace20cc14c42f39156014c1ab87dd057208a4806860705324c6457884090503001c56e424b8fba0d5c04f86071a5e159a0d8caef01ce335c2ae83b503620d5c3ee88ab118210ec6648da11d42296c117927c83632bbc0d880e68317062c06841b18dc62bbc0538ae70a922bc435b8d8b075d029e66b805315de15741da820d0d161e342b681610c66182c0538af31186092c264835103624c5c21f40a7913e029c577878d19ae0a0450b959e8503335c029868b076a15741068aef0ada182c0b0855905e6039403d40a799ae15741da8aef0f1a15b430280530d1633142b980170216029c28e90d90501029e66b80530aba1a2c577856d0c0a1e342b980170f3e1f6c136857109f2029a3cfcaef0f1a567a2b9c2712b3d15b6073878d19ae157434583b50f3e0e842b9856d04e256622b6c0530d163314106856d03be020c733456d8d16014c10681610ada567c28ec68b041a014c417826d0a3a029c73345738d16014c662946b15d61f6c5ed85731f4a3ca23cfc0e70aba0d4c38692668c671a2c1da8cd700a615741068cc503ba399c4178aeb0c662f7c3cf46338aba18143d0456d8d16014c7c386330ad91e86020879fa8d60e823c6c0e719ae15742349573131a34c445547618a9a2baa3afc17d00451d5630e86671b4613046789277204e354a395c3d102091c8e59d83d315291c4ea69953b07591c4669980d08e1f101c0c746f1830a1ab2365c017106a431a348c52909d519b636486cb00f518d61028834802b09cc00a45ef83061bf435645d38c121b9c3af45c588860bba2e0c3bb1541025e36c86ac80a30d5c02880968b6333d4453456f988200d22a2c6df1299147e0c1840a89d31bfc3558016889f0f3c550421199d608420c5c1db031510a651488f2875707c40f58328873f2b5c5c39109136a2af211dca9900d62a52037c5d3154500e6060830b159e01bc11d80391e460e7c3fb817909d2162c8638016873f00e41a1801b15b2030450588971eda2b142098735059e452201cc0870686006c56a8ad7154e1f44563833b073e00e442c439f95b2006c7dc4039810e0d0c561801b15aa2b5c55387d115b23d7c03784d101821e2456389c90dc6227c44a88971b221aec35e84290b8a23cc01c844f15a108ee41d80c0810f030441d801b15aa030403784d106862b1c4e486e3010e1eb4a36824f04e62b442ae8ac30b822b6444a86bb0d7a225c3cb8429088623cc01c8398810f006c56a80c100de0d0c56389c90a4e2b640438c790f4a1574561827114722b1473e8796810f2b5c03780c10a3a2b242948acb0cd60a0c00d8ad506862b1c3cf8ad1010e53341da855d015e2b12037c06f073d070e92f873480df2b4456b8343158e0c2c3e185c100de070c1d58aa727c236442e2856f0476147c4e490fb15b1147e2e28aa70a8a43ac2d843ab86862b1c03781c30b820c2c56780c105060eac56185ef0a3e308445d80e91cfa256c56245ef8b820d0c5638ad713921b8c565861d0cd62b643e18d8b112e1aec35e842900ce23dc4b5892d1c7209045098769111d147e1858acf01821c1c73543ab86162b3c0608ad704e63db41d583e3151619dc3378ac910922b2a0e1c0c106862b1c56b83b50aba3d7c1ec8e371516147c6fe8b8880df170456b8343158e030403783b50aba3d7c13980af1dea2b12037c343158e0c2c56780c11076) (ReplayFast.packedGroup 6 0x228a2b6c561053111a63d78041077a04fc36c80d70cfa0ebc1a387b308d112ce07080d088d3041c5694229827e08a4343855d041a335c02083bd010e2b6c56c88a3114a477436c84430eb611a42f485491d3a0eba114c041077a2b6402083bd19ae021c56d8acf17462b1404b82830aba125444c88a511461acc1e186d90e5a10743568ad50137060c7c083a880eb335c2ae835700820ef409f8283159e01d433883c10fba22ac0548c892406375c2b3822901363fdc070943087eb17e425984de85f7228c6a287388193157419c8468812f025c02083bd0aba04fc0648ad9076a1fdc44b84131d86081c19c8872812f04fc064801b0aba335c09f80c905f60e8404b8b55076a0d5c0bd804110163b0c10380e50b62229c36c86df0da257a41b641a788c2118c4d8409785f62d542ae8cd7027e03241ab8041012e23041d0867d076a202c76182070b6216ba04bc2fb16aa157466b813f01922dcc56b835700820ed400d880b1d860e841038a7b086e069c2d8926d160a229c83e809685f704fc0648ec3027e0ed42ae8cd701922b5c1ab85e716e610dc3b041079bf2041c32d42b981ca3b0a0bdc0530fba322c17d82b8827f010407385c115ad03262ae8cd701920fd42d986630ada05ec5b68ad7075e1fdc1da864309da2dcc9f385ad16aa231c0038895112e394458286b3082618e4a4f84e90cb2196c295813f02161a422d6c663076a16b2321c0c9095605ec56b83af0fee2dcc79587868c671c145cd45ad96e608342d645b38ada0fd41d080c902f62cac56b8cd70aba0ed42d9867d16da2d542fc8ad716e64f9c3218633002e20fc0038b050e170b4c74f4633813e14ac31986588d232dcc56b87f70f41190e04d810b0cb618ce47784e88b6708343408b7327ce16b645d866d0b664b8c4078c3f0b5a16dc00b86910c72420c07045b386a20bf43cf84c48adb05ec1fa83a100820ebc56b80c916762db43fb8b731c523b2c7958b6d236e12ac3fb878716e62cac3fb84f3228223ec4fa856d11e114ee40d833c871f2dcc5b689f5087e1aec35e86ef0c3a493c71491b70c860e3c47d916b0c9e23c429d87e0887f22545b943f582f61fdc2ae837d8dc6396c1fa437b9ca22db20b1d4fd1cc503260bd83b50aba335c064816316aa1b8c5b683af1ca22dca0b1c053041a230c34586330fbe4b8c21f40c999ae05ec2ae83b5019216cc9f340c999ae01041d7817b16aa014c29b8ad706be27d43fb8b7327ce1f6c4178b3b0192223c8a0889729063adc30f806706f625ac27a878481932cec5aa835f13ea0ed444487670ed239148a08895112e520c75b88f30d660df434488d91baa1ab407c8163019105ee09083af0fee01042ae849519ae0ed41de8549010e2b6c4e4817b15b2458c4178acb0b662b3c03e80d71b16229c36086bf071e1184231870b0c92225c1728889175516ce4178053041a1a2c6968e670fd6077c2d9926d1eee4b8a2d9c7db0eba1d6c040860b1eee203a0bdc3c100820ef44e48cd7010e2b6c1a38549075e1fdc141855d092a2b643de8acf0d0e0ed42ae8cd70a9201041de808715b62b6424a82830fee0ebc1a389c907821ef4567820d02f61f4445188a517461b642218ac50eb616cc40793171eed1f4693692e3114a110c7bb417b8782152466b8041077a021c56d881b15b227241a383af0fee0a0c2ae8495112a225c0d0834510be1fdc66b8041077a021c56d854915b2225c20988950d6620442ae849505060ebc1a389c90f7a2b3c10695890bd21f4416a8cd900f62b142d685b70fea2f5c34382cf0c721d6c0708ec702f51f462ce81a115b22b6c4e4849511c229a44c88a3d0d850d161708a810542496c27989430ed20d143c347bd8bf215fc42f881b1b161b0435f8a8105c2225a3d5d1af16091e8600b834b000e225c582841308de13121ddc04115ae0eec550855d041a001c44a8b050d6605d4691479f85a61d860038b048e97042c3418c948cdb16cc30a463386a20bf4a8442d78bf21f3c3948ad9118e217c19682d68b63110c22d84c5262e2c122d7c7290b6115668d587ec86e7319400b42f38892289c336836c85031ffc48240f18cda1c0a053c6e706d9010605383c115de2b0c073855d076a0ebc3e4804101e2152414083a10ab208342d78443098a0cb457887f922820bcc450885885e72bc43fc8aef0f92273442f85f505e613041be837b06e610bc512878111e207140e48889019229122d7c2810742229c36c8aef01e215241d78af10ff20a04acf8559074201040738ac30aba16bc0dc86f9081e46bc3408def15ba196432d8ff70a560b4c72f45af95de03c42a4828107422b0c05383c1075e2bc48a089cd19ae0a0c2ae8495114a206c62688fb1282243c3fc87c90542217c2fa89050adb10bc44b455995de03c42a482810742010405383c1075e1f2456183d3139a335c141855d076a2b9c2ac8af1114e1fe4a4191411d6e1bac5fc88f08ab3110c2fc86710f92125420e8d8318be07940cd81bf098a0cb442f885d0ffa1fec40d870a883b1bac37488a110ba5284878835398660a82140caf10dc62bbc078854900820ebc0738ac30aba0ed47288ae7041a230c264847305e6107456e40f181e2006c57940f1814e0f0457780e7076a01042ae8cd706ae179c573867115860f4c24a80f115e2001c56e82bd06a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c24238815b0cbe4ecc9da82f90a5e219c158451d807e0ed42ae8cd7027e025c03a832706562d9c5b983a115ae27d40208b55075e024ca418eb7078a3ac448784e7a2822412234c58f0fd911866418e650a02141446980b50b1e2e44275432996e627d475a86df2906024c12a8eb109820ca21ddc805047e1e02195c3570fb20cac1beccbb03fe3e5c6e9432b8fb20d5c17790230be620d4932870924310c9e66b855d00ea025c09f824b064e1864455420184021d2a03ac03f00ea0df45ba40818d1202a441787db00a608342738d2c80eb118435980810db200fc44f813f19ae01d42ae93e7105e2cec67a86ef1a5a4edc3564081807e2db403a813f19ae02044178468810300fc5b98b6d113e04fc66b807500a615741da832b041a1a2c6968e6703ba077c23086b329861d6c30583af27ce1fe43ed80811eee0eec03d4461807e2dcc5b6924d08c111a664e8b6688c300fc21f432b807e2dcc5b6889f027e335c03a8053012e15741da8b550d120ebc9f387f90fb62f6c6ea88950d661adc14f86ad0656005a21dcf1905a5103e2c682d28783161c011407580ea0df601f8b7316da15741d787f906f90ef61678bb6871b39941c6876b11b10e3673287950f26097c5d9429996e61d8456b4075807e2dcc5b6804115ae025c09f855d074201d414c881110262d9c25583af071a1a043198761071f1a0489a85ac871b2cac5b98b6d0ff22cec1c782ad0f550dce34085ac853312ac1d0803f16e62db40208ad7075e1fe442b8b730ff22cac4fa85f50532225c217890506973b2c45189df11490a668f88b72821751bc00b86fd06d901d61d0803f16da010456b813f0aba2d5403a810b0dd61ba414c8ecb121d0a662ae8097007e2b5c5b983a116aa010409f807502160a645b68b2b0bf227d41a586c10d7e241440084ab10ad0d2e01f8ad716e62d545b689f5112a1ffc40082b59d6e2412156d135130e1fb42c6858f0b0e0b4c00b93170dad0a6637586df0db22db440880c90fda16342c382991b522c141d482d31c010a664fa86b30d821afc3568905075220043d5410b96da2cac5aa85f916e627d475b873d0d7e042c8f8890482172db40438b548193206c6c240879d963ac46c288a280eb2d545b98eb716aa2db4090849500ea1bac3748ecb135901d65aa8b6d024212547658eb1114620644d6403f827e0484020855d092a335c1de808715b62b6415a83c1007e2b3c03a8acb01ae0a642a48d8318be229c360846108c646dc4d6407580820ef40858ac50aba032416982b5078200fc567867119ae021c56d8ad900ea025c09f8121092a0af414fc83d0875032602083bd007e335c04380750192104c09f855d076a0a7c2638de9118e1f646568372853f0ad41e08041077a00fc567867119ae021c56c80c9082615741da832d06ae152446387cf0bf2132442f81e511261d0201fc041077a042c56280750192104c66b8087027e15741da820d0d0e0e34262834b007e15cc207403f876a157466b813f0192104c1068041077a021c03a810b158a0ad41e0838d1eee4b74262834b15b619ac01f851f002e18ec343809d0ba2399c156829f0f4e14047ea85e11d4a0db21c6cadb08860b4c45d8acb114e1b6437783478d621aba15ac041077a042c5628cd700ea0324209813f0aba0ed402987db105e0e34567820d0d1634b41a38e67276e10344db82b504da14748d184f90ae10e362ae8cd7027e025c03a824b00820ef441787db00a6042c562808715b61ca47b480a90d1216a4451434780a620bc34587eb1ccd0a6603a855d008204fc1de8cd70192104c1ab80970fb20a641b983391bd10a664198ee51101092e14c809d0495042e0208cd7077a021c56d845b0216032420983b5027e157466b83570bce01d43ec8041077a021c56d88a70db2035c33e8106821701041b38cd7077a021c56d845b00ea025c09f8347159e229479288110db2042c565924f0d621ab482887ee82171a1c45d86590cb614a408594611fed0d1e2a48041077a2b6466b808715b62724765871b1e4901d666b8041077a021c56d8ad300ea152480e83af071a31f203ac041077a2b4c03a87b3075d01d602083bd15a60ebc66b8041077a021c56d80c908260ed409f855d06ae179c56789c9012e048424a807515b20af489d949501263ac447d8469068e20447c6838d871a2292234c8950b4e1b0417289b0868f272440288f1031a108456282298fda574c2c3807a819301041de89c919ae021c56d8229075e0324567834715a6207c40e8ad92276225c44c8eb1100a364a1a3c0c90b5e0ebc1a3822919ae01041de808715b6025c09f82830aba15b41e085b108d215222d8c041077a032466b855d027e025c11485af0ada204450287ec8adb021c56d8acf00a602a4344882f1596328c562856d0b5320443f787ed05923ce403d85a90ae9139e73381df03ba139c03d84b701023dda2d7c3af045201041de89c919ae021c56d85af0fb22b4c40e8ad90b62032456745b1912e226475888050d822f0a064c041077a03242d7c3af00820ef42a48e4915b116b60418b7888d3125456789c915b21fe43de4347845220443d78041077a025c09f8cd70aba0ebc1a387c90f660d5c44083c115a6181c14c422980820ef41148469075e0d1c3e4878d078111a61148cd700820ef40438adb08d2) (ReplayFast.packedGroup 6 0x513a06ec90511e62484485855f01b92696335861d249e368c6789209062a11124cec6110fae21f24cbc35f23ae3b2c4cac90f0192304474e44bb89be12ea4c9d02d0afa02e437a86a08c030ed401f86010e55092e5c2937282f715540bd824a93172a649208afc93131fdc4c2c829055914c6462820d198e3c7a08bc8c508da45447d8835707be336c2988477022e36824b7c46d160925ae7c08fb082f70d5c1f2817a92c310b444b495b8f66223c89f8365127921ce0c68eb5085e3b0c3668899013621ca49ec06711e2260c46985ff09de14142a348c98f66525432a91410a160a9430f862118fe22341838bc311f629744648ea911ca0f4c026492d8cde000c5c544dba27e52548a0913b000e1bbc75a924f11e22f0c51688d309b642d2495c61f0c420f4603388f112d6234c27a896e854b1ecca4a86552282223c89f8cf106be0d9450a8bc30c963934152823d07a226fa491c6ad0e8b05f4761809a8cff19fc308956f0ec626ec041426f918a0d5c1ef847700ae3e04137874527b107f6561803f0cfe184431d8adb0e521b34ab981cb21be3b0c4528c091022475c1148e0a83a323148a883571f621fdc76188111f0207f40e843bf95de2dd45b989f524ea0efc58c471d844a1c745544915961a241e3ab8ae29207096c55e48fd8d9a441246fc43711bd23e64ed8af484b723141ab83df08ee096a264c2d3002e0814264488391062ba2475cad71eea2c1223bc20508ee133246fc2d3099523760be950691831a142ba4725987245b47318724917f17e41af87c30afe217c75988fd150122d6244846a916740cc6b248af99d61c4a44dc7db1b951a0e6759282840304345438e6109d23efa08dc10d0d060804543811a8d071a0c5c64883a78a3c9243ccad516a62bb403e8b39074218744208eb118821e24112844490ef13a430348738d661ab2438c23d1fca30a471c46af95ce2a644d98b328c073f4c5278f9906ce116c30146078d5e181a436c65910cf27ac1b64865953e19d45a948639e4a503c73d8af890c31f6c058485594221dfa429d551020921262b28aba90832bb48268ad4907b310c9594641948a23c21fcd11f23ae116c7928ba31f32302406480f90c820fe20d9c8bb0cf234640d948398dc226ac39d4837849e4212419c16d0d4120c64088f8d049e3fd2417c25d223120b66b98e8b111d1b7611f8423139504be36e812e8bfb2ea42fe482b9c3a28ba3e8c451111e1d943e8482182e61c7a016c17d0d5a3a04274402b805a00a4015928d1391205e83389c88fe31ebc63c84be8fd708fc53e47e186c210548958d028fa3291c3d5d1a114a91e9e94d8ad08f431f64422479faae21ab200ec01d1b651e5658c83cb22122a840b58abc8f1b0f640b58f5e8d231b3432c45238a461a4441f80828e971b3432d46918a464db462c45238a46431c34847058cfe1ebc5be86c98a46270a251c7af18da2df2199c4a3253a12820a3c33323ea10940a346018fb62e920a3c1470c010f261e4823d227e099c3e34697844609822e0c8fb0962359466a85c1240115ce31f85728d2b1b9c00b40cb8a46032c348c08322091a2e1b18d648beb17d42d2885e8d0302641c0465f847a3fba305c83d0c32182a321cefb002d18ce53a8bb910b1186637e80168c03180442e460b907e20f4303c01703061ab22f9cb5b218a46243d645d184e61eb22d9c017059e11fc5de43f99422223a075c0d501d604da04cc3630131086e03e91971665059e20a83611ae6223c681838321320fe4312869702ce1a5410d8d7911ba24346ab413d86c228a4526893d027a23ca0f9c7650ce207cc40b85f90b6605441d587410e7e1ae4482812e83d73fc432c851b0dad033e323850f019e04fc0f58c9280ef162c03b45c1884a2ee22d9c7fb1a5516c60f886b9094d16be5f88d190a46401c08a8d3f19fe1a3c08980551dfd16a62c780768ae744fc1d3400b8016136c51645719b7e2c322b6c17d081515765a787c91645152611b8a28828b0514721452f813e1a3a28ec5870136008a247cacb0dde349a238cac90cee2a2a1ecc0fd07b2245221dc48103c50f361e680fc875f437c7e643a19b46228c36f8b328657223434f40a78b12029a193cc25249e2cca17ccf9d0cb50ac67b38638851f0834343828e855f11b410692070d0e3f3c14783551b2a552a0adc03d1c76481a087c38307123554087835f04622b041358af282a31d9440a8c00827f0734962412f8dc2243a04bc48f041e43a203bc4f9116101d60118bd1081900860108f3d17ae01dc2c84057855e0ac43ee8056808357340c2403f8aba335c09f809700ea0d5c0ad82f9007e04bc9e9403f85f20544371803f0aba2dcc0ad8cf516aa0e8459d8ad713ea04fc0908041092a0ebca418e2b2282069c62342f9807e157403a83b519ae04fc780820d02a20bbc5b98ad705f2231436493b50ba60b4a0a8c03f16e6056c66b855d00ea0d5c020803f012e04fc090849500360e841938b0506560544097c24b0fba22ac2b38269025d0cae03a8097027e335c2ae83b51e020bbc201843a82a32cec3778b5527a61adc7588150864f00fc0ad8b3b008201d400d83a10dde3c920adc07500360c9c66b855d00ea0d5c01f8ad7012e04fc1da8b7306561474780815b27b2183c17cd3170ec1056e34082ef1e020d5c7c0882d24ca)) (q (ReplayFast.packedGroup 6 0xab403d8a5502fa1d7c221828d8fd2541a111cad9112e104c44a8ad515a227243c48729118a1c0444591d7234220a40ff8a55133601ec2218e9882732b5406e828300022b4409c90df158e2b0c56d89c915b21e2423f8cbd075e326445280050cf21b6449a865b01d24af41cd83130446098a09cc0dd0fb20a0c0008ac315b62b4456c835702720a343e48ac9067222521a2cbf124c220d219cc6b307860b6e0b786351f610a3624a89c915b21e2444a83c30d761af4462889704220b543158ac5105209ee0ff888500f6095e304820b11bd08464828a6912620d9c22d8a4f234224dc131413981ba0d5c24a87d900022b0c56d8ad113922b643fb88031ba620a42f49023159e0f0c36f88991e4a1cf40cc8a3481bb00045618adb15a2272456c8aa70f9603743fc8d8b07fe225c0d08139197a364464c872d182904e656c8d8b154e1fe444b81a113922b6c1ff8ecb0f9603c439486bf237e3ac412288ff14d2259c17287d31c7103c60d087f90e02222c3b491d7132a246449d895112ae1b0c03282bf0862116c09c8f9881bb2b440008ac315b6272456c8ad501ba03c456390df197a32644528c4d2b0a1b64408818f112a225c359949903f31ab40be8ec30751063e40887890fee200c47889a110460c048d08e0b04521b4430340f181ba2b545688aa70f9600045618adb13922b643c4849501be225444b86b3082606840788245159e2b1435f8eb114d20b947ff8a551052110c1568ec302fa46a43af40f195b22b4444b84130f96225456a89c90f121ca446287011116475c8d0882914aa110c22d8ac5055a574c28f8ec301e2005c10594f881bf2b5456187890fee20a41568ac51c16116c8eb87aa81bb000456d878901ba2b1c1d790df002211fc52388bb06e60c0452a40dd95aa2b4455387cb00022b0c56d89c915b21e2424a80dd112a225c72286b307861aec35e856115922694565867901be0b54172862b011e0b841268787158a093c676931509da20a49bb8a8b01c218e206fc0df14d1037624a8ad1154e00045618adb13922b64402880301ba22640c78245159e28d436f8eb11c56066426086710e2d063e56a88290fee12544e48ad90f121ca4462899d1592269456588bb031e10840cc819d158a07541c78a8a831f28d406fc03505b5037656a87f7092a2a9c56189c915b21e24359889307861adc35e856111e62b2448589a5159622ec01a8a8b01be0b6c1c78256806b19dc02580dc80032b6c5688ad904f61fe46c586b3112e104c0d0800104e600d402094990672102c204818f059e21da020cad90ff2225c3e189c900662b1488f80410e3646fc31788a6808300cc562911f15b2107c24a828303421fe44e48c1510be15541a28ac8806b1f0c4e48ad9147a1aec5628033158e32f482f8a47120a2652000cad915a209ec6c587f9112e06843e18adb13922a9c1ff8001158e4f8465e8d9117c220644788c150e5a00d2000cad913922b4456d827b154e0ffc6c587f9112e0684209884b092a00044638245159e462c35f846d26e61024534818302fa0d6c16a83a300f608441568e5f015616dc020400195b227245688aa707fe362c3fc889703421f0c425872900022b243f281f900ca418440c81ec83f3362c0d087f90f8618a460a85a10bea3a743c3828d102239cc2a5400195b227241ff87c30ff2225c6c587290e021d9c3b48889034223f456591b70672000403281ec800346dc394849515b2362c0d084130ff21f0c4e48629182a16847ca885f0f0e0cb41469237151619bc0008cf103f204ea1ffcd8b0ff2225c0d09273147a394435d81ed14d223c419bd05f148e23ea0f6c7c305ca0cdc3c3885f03da15046c6427b95a22b5413d87cb18c22a9a13dcad518c20ffc5638ad515b62b643c4827b231611fc24b889708260ce43bc44978fee44d414f809b105242b400b8db31a6608a4234817288ff2b3c8c98ad907861b7c7308c25113213042228499208909ee1ff8ad515b62b4456c89af112a225c209949904f620a419c8e9f2ba6147c078801684f7068456c9499154e2b1c65e8ad513921e2435d8005120a24d424b8ac9134a2b2c33c88bb1b3620d400b827b08fe4ddc01092c0892f239c1c587890a6e1974565861d249e1bbc22984970c7a3e84620866f009d26be3948ad915b62b441ff8ac7197a2b544e487f7100620a44db829f215a26bc4f788992992104c04d840a935f2b640c69585045226ba191c6110fae0c8a4dbcac715aa2b6c3c48a470d962b244d28acb0cf222ec6cd8017060244d452a89af88962b12365c8290c221f5c85343ff95aa2b449b88aa70f962b5456d8ad907fe2b3c8c5846d0d96225c72284130ef31d1420546cb95b21fdc41482ad07520f0c8e843ff954e2b5456889c915b21e2439483ff112a225c35981a10ac22b2478886cb0e0226ac54584710ef21e1c67684f305c227ba4d5c8c507c208343438cc70ba61f1400b477983420b943bc8c151fd91c060d0878124260b944f746cb95920684394849513922b6435d89a5159642cc545847100963b5406e45618fae1a1401e940500aa20d42b08e3f0a5b0d3c00b43ff95aa231455387890fee20a44ce8ac91e220ffc31d89a508d20a7c856852d1a7e1b2c10280430dfa1c040f143ff95922b2c33c88bb2166366c3658a8b08e2005c280804b07fe) (ReplayFast.packedGroup 6 0x104c0e2861d088a164c9b98b350b7a05242c8831f0cc60b62108c7f716ba1e2496e80f1118a2c944d28b350cf222ec041919f002d010e000804316ee27f45608303047a3ad48a091a511ee23cc4a3896704222e7c8c888950f0e391471c910f11161acc2768b59009640b4126caa501a609d2108cb77158245044fe91a51d6a23cc11e8211163a109c3998ce9225a0e0435b878301322d642778685165d08465bb8ac116e220a43fb87ed0aee46948a089fd1d6a241447388f7128e23c411e8495221e023c597804f1fba03c45c08b3f16b229148bc408fa34a450475a88e1123a23cc003823d24d2012c04c8003205a0e04514889321dd010e0008043011e084425f87cb0f5209341118251973e2ab20c3c2d5047e46c496e914d01a6061c3c2424d9c8a2ad2111d2310ac108463c488950d661adc0038b9f112e104c0aa8ab515562ab455d88290f1223142b08aaf134a2ac433c88bb004207e432c865b0eb214a425e860f09fe18e20fcc8c52b2e020a0aac8950d7a45a435d914111e6259c47b8947126a23c44828b9f047a46440068fff1112291438a8c27121e02e437991db1145023e02180010f1227e45b7831b157e50e418287871112222c3b4876709da40b4414914f01a6104c0ce8211011e2c6c09287d10a2e574c57888f111e6234c4b380d51c722a8c29b89a51e222cf40fc81551af614ac763868e811f034c55f8495011e02ea108c5a10b2a13cc34c8b2d0dde075e7ee8b3c811f104c18d8abf16de1e2416a8419011e0b841268b07049e0a5c98a804903f22d5c36f8e61184a130422181d715e21c5422285c923c21a820ebc82926e61eb41d985012a4e075c9a8856283f32dbc3c4872925ba037431c8b2d134a346a05dc19d13f223dc478893f12aa234c21980b900b21004452830f057d010e00080430176200c0fc84bf0f961ea43b889c5155a3f7455888290fee45e40038a49156a2aac2218323177907e640188050f12001c75a802b11ee241447889471242245c0fc8427149233a452387570886114c35b890f0b7a1bcc45185c904222aa467b81f7024240dc1f6816d0e261a8430e8ab0842308f46aa83810e5e223435041f9900a200c75a88f312ce23dc4a38935155a0034112818e8177010c00089f916de0c6c55f9439163604941f78a470396067c09c80bb03e201a436f873d0e7613043388630833f2c6c94a819f21cd072e03185a30b4a16643c1928d11121da43b390ef0d3e246c05c88d8833f2c6c55f831b0fee0b5494a917d049a110c127931510521eb494292c08177291c4fc80df027210948968d5507021e0c05d8191032e22341b1832b09421a6c26a84530de632ba09cc9f914f9037e4fc80691a29010e3fb80010f12125406f8043005604e44028803000e3ad438e8905031e2aec5548aab10521c5489a898707522954487827d088616f460886f3002e067c55a86b71ff21cf433a8c16833f2aec3c480f1155e269455893770106081493081e2831f201475a880311ee251c1a088f312ce24d4482823d001a0a444f3871504a2224c4878a290de628ba09cc02b092a1e24a1c8af106be1c5409c824516ae191436f85a30b4a40ac517413995e2309c4f3819d05d21c541128abf16de1fdc3c480f114fa2cb42d1859f134a29541c38b3d288a2a8c45d838e81bf1fdc18d84bf0f961ea43b88803138a3f740788ab122f22ad2021c38b092a1fdc00087890056010c75a88051006001c47b88f3126a251c4af89a712ce003406f8ab50dbe30944238c4481bf2aec07880de801b08f47ff83410522099c00680030ed233b430640df918a20a43c48aab155e11b41d49135134a1fb49b9954b0fe62ac42c184b50e25010e015838b092a50e402180df048a2d5c58386df184a130472e8ee72482124a06fcabf16de1fdc3c480df01e22cb4788813914fa0b8c4d28ced218504e606c8389070a064c0cc888d0d36075437790c281b3034c06c8aa30d0e3f3a078c8c50fae1584308905725b9037e4628abf0fee168c2cf85990f0620a4444899d0d322cb478886ef070e430a06ec7d70c222302021d439157e2dbc01587f70b4a01a406e824516ae2c1c730881114fa261c1d4913505c61fb4aa582910b06161412780170086115a06ec0690b4a1acc3948561165a49a43638d15131e0ba43404069833e06841c440018f122b644e48ad115b6000456180dd0506037c3fc8d8b0d66225c09c80f1092a114464c9499114a1b64408836d0d5a181c2c3858f02fa06141d4806900f503c609c8d8b0ff2225c0d08ecb0f8603c43de86bf1d6208444ca82e512ca38e209ccd8b0ff2225c0d08ecb0f8649cc35d8139120a084452389948273362c35d8ecb0ff21f0c17282e117562164444888b0ece475c4ca88ff12922844499857d1e3a0e641ce88a11ef5037e06e800115b604e406f90df031d040e34286110fb2014c081898d0aea13f403d81cb093631947d2418f958e2b545618ad113922b64ac28cbd1932229462686d91022063c44a8a0b0d6607e456240df95aa1f641418ac315a22b641ab82230f92037c44a8ad5159205ec54587890d660b6c56783e71d623f7456580d71c5a34e426083138b9a1112111c49515aa2b0c56889c915b21e2406f8895112e1acc0d08223159e1afc758821105aa0b943158781158a222c41481ff2342))) (q (q (ReplayFast.packedGroup 6 0x33b45c080cb19aa3f948a788d909e60b8447940d9918a1ac410689ab2026174c57886d90dfa279c7928017082653e458340cb99da0b8c0ab8a7c8087010c57889e7033a309a021c6b1135603645518d5500963a9a014c001008600a45b08b6301962c4c1088c9b169d08465ae811f16ba2cd437781d798c24602065c04300522d743ec8b6316c21e241ab80cb169e1b7c1088fdd164a19c40c340cb8196047c59a40cb918a2d84083937115d21bbc44b841314ee26cc54d4029808600a40228b7081030f940548d2d00a602045ed81090c36005a039c8c5112a225c359841305b629dc466402980e6010c00080070196075c3ec8029119616ec3fb8c61105221f42f482391fba156211cc3a100fa0c9c45088ef2a81075e8a08eb513e22c0c58b8b9f1492291c3fb88030886114c9779135120a38dc487827307c616f437983b3002e228c08a85cd1672349475240298052047e33c87d914e620a465d925f1b9e4d4404192610cb500a600381d70f9200a44ec8c61033500a6630811f005227541db89cc83af001c3c4802b023e31840cd89a51229066e585875715c1047e3ec91411d6a1e2430886851a9a066c5cf8b0d023e04e20cdc7891006318447b88e1134e24740cd86d90dde241c87e419b91461304719857129f6418c411861d016a172441940cb80e600048a08eb5000e010c065819b13e22c0c5a980330d6e1b7ca418aed10f21304482871510c2243c59486711ff1066e06587d906ae066c3e481d71fba15740ea8e4483af0d5c9b887d9074201f419388a1030e1abc0bd8b2283370d5c9b887d90196450475a87890056066c7ee81d5112a225c72290010d76104c573890506be089438a890f0aae20a492f8f3b0b7a408419141d58fee0df20cdc3a100fa0c9c450818702722cca0c3ce450d6e1fdc17d40cba282001c06587af0f92061c58184ab00661c140cd41879d6a4dc41ab88c5020e225444b86b30d76104c16d89d91a262b8448282250e2a243c2de86f305a6228c265881104163b0c81140cba2823ad400387890056061c581803315da089438a8a550886066c45d867903aa225444b86b30d76104c482890f0de6228c40880cb20ea3a7c20585ad056107563fb8803226a241400b8083121e196432d86f30a5253ec930419b8f122ce44d28139165234941f28080830f1f641ab88c5020e225444b86b30d76104c16d89052a12061c45d867903361b6437986f50cb6243c6668301002d066e1ab87d91146229c40884432046373c05295af04e201420c3c8c50f12233409c8af91052574c13d41398c3a1bbc6d18c4119e2130422241078fb21fdc414902280e7010c000813903362c6c5b781d5167a01cc3e48fdd165901ce3ec810716ae359c6128e6115e2110c40882732042373c0394107948e1f6433c88bb14e60ba41878b2d0db21bcc083865b154603a433b8d17030e075c48786a3170240dc05a8231082a09b498a8b0683af0c041128017022a2bc20c3c423030d075630e86ef1b46493c408844321ce09cc73883b30a0248520cdcb6f0086066c3e48b2d03aa3ec417488111b462cf20cdcb6f00864dc45788001044a1c541af81390fb227e43c4819b16ae1b7c6128e611e4a110ca22881103ae2cf48108dcf016a08e459686711f660cac17286b90e7606640cb838286572dbc3ec88111b9e1e2411f914f088a104c92f85bd06471b5c00b42e58d462384478890f123a29142e4816d0f0208dc30b423983aa2dba0ebcc250dbe187433393a3134a3104005c00b0ea9066e1af8b6f02924c945b788c50e520d5c3ec878905b62cb44d28b3d1a3622ec5398eed0c72034c1c18c650826005c0418ccd0cb504e6021800103ae04e44658b570dbe2c6c3fb8b6f0fb23984408887d047230942f4819b0886439c7978e3707c62a8a09ccb1b16de04e43e48b2d05d22cf4377830e82731ca458d8b6f0fb21e24523823903360b9459e8d1b05d22cb418786d90cb2041c32d8501154603a433b8d170272168c2cf8546861f228c64c8811136a2bc20cdc5a503350ba63ec86850c2235345f5834501950b9630e86ef145d08e636e8c6115e1066e58d8b6f027210940cd84a118c2439a0ebcb6f0fee4dc4578814916ae1b7c1af8357092a1f644fc8e611022220479285e903aa2cb43388fb30e72191435c87ea83ab2d5c9b88af102f62a8c33481d682930d5c3ec88c52046221c408883510d62e8c58340438002010c5b08b63029207545cf8b128447018411c83351a6e0e24252836503ee4b9c06d41d596ba2d840ea87a904460a467228b4e8447088c5b041d5892a2adc5ae8b6113d21e24003889515fe1acc35b86bb0d7a2d3c44b8561082610b459288f7120a251c490855f134a2cd445d82911536012c0ea837f221d0a46462820d29f20dca0a4cb5d16c227a43c487f702921ebc3d48fdd042203c43088b1305ca0a442d28ce885cb374c5898ab705aa08e41ac8d01226a2bfa148ceb51831084659a86ef0c3a2d845a7807d0d6e20aa0a4cb5d16c220a43fb8ab713d2001c57f83a91d6a1fbc3f6814916264f946748a490d661adc35d8443169e30649578239066a0c8c69982970712438c31c81311f4505265b087f716ba20a40038aff0fda15dc3f78eb52ba60ea489a89e90f1208445a786b70dbe398412a8c2511321a741f884c11832) (ReplayFast.packedGroup 6 0x104c2168aff2a12225454d95d70c5203cc2218593073a147c265824f1c0e082c52f805080e7010c014800100e6032c0bd8b5303fe081c3c48007112a2c0c359803315da3ac41128a55088621dc41f82cf2369081e0ff8b5313e21fdc40288030bbe2bb41af8ea9000e23c45818eb1044a0ab447d8811237907fe5a989f1092a122403e8b391a72001c715914129062c0c45384c111e200cc5768eb1034e23ec2e68e2c82f701cc3ec835702f63f740ea81ff1fba18ec9b887d922822254a418eb70d66081c1af8eb1044a303c47888fb0dd2228c40890211b9e02d4522888f1202135c3bf87c9061e344a103c8950d660c3c50f41ff912a1acc187900082f74dc4039849500fa205c00391410292225444b86b3085e07fca4188f102f6081c7588225136223ec3748c4d1146110c2e6915b15f226144058ec30ebe05f4146420795c60284570417b80fa001c0a48897085e4dc440b88f108260a0c24a853702f6009c1038eb1044a26c447d86e9189a228c22185cd22b62be44c2856d1d85081e7028a8d114e130483d8a2483ff01cc03e80070292225c44a914126e2205c24a878915ce2ccc31482250b4207fc2ae8b230e0247ac4448501053a08420ffd37115ce0d7c3ec817b153203cc915839c829301f49b883570fb21fdc4c481ff053e374c57e8af9296a382c56e86131a72311c0bd886281970004014804300e60a0c5b78b5726e22bc406581491fba2cb43e482251d621e24172845b149e313449b89a8829300a4021800100e62dbc9b88af116ae3ac43fb8b6f0f1205244c28b068293089422d8a5481974dc457887d900fa4f3c7928b071146204403a80a5930a202c76193170da2081c23e4075967a2bc45518265137a38b2039c07302921ac40038b0300662bb41af91a10e2a450439489f1000e2c0c0658895112e18a42c984130f12295406c84432b12203c28f8e5f00ea0bc41d181850b1e1fd2039c14926e2041c08f86b105b601cc3e48b1f15c20d7c46283570fb2225c689841314ee2a4c5e284430996147c1058ec31c0d01ce35882db06ae1f6439484950f12225400391692282225c03984130e0218a4444888b0b421e1c1188051049e09c40528211044a130450f86d90c0d029657183991052110c0524211a2d233c46208a55121e2f74a8d885482931ac45b7937105b62bc40a487f7044a1c5408f8b2d0f922bc41af87d913f20a0c3c48b3d0cd608441278cd500a2098c1188931126a49a41c288d5011a1bdc82a421195e209942e28398808700a4000804316ba2adc108824515fe262411987a90faa3f745a78b6113d22cd49e2807d1a72225c216842f112a130435f82e111e223845c58621121a33e406d8a6518c61734091864c84672d845ae8989169e125444a86b30d7e1b0444b842d061e27a4470890d11ee251c4788b4f166a4f1403e84c106820b845c58621046633e406d910f0262318c6768a6485c333c4620957a84232adc5b089e90e521ac44628561164a001c57f80cb112a225c209842d085e18a460a85a1070e2a6c10690130ba653e430c40cb8fee0362021c495005200043c48043019612fc5b789f1266a2aec5a9823d22820b3475b8fff11e223dc47989a1128e259c423910f11f61ba44518811055a1fdc7f28e390a860b82065c043048a00a4000821105d2032c19182b30f961ea455a8c890cea2a22159c89522d2450444b8fdd059a10bc15989ef11e608f433889671c710c8e7ee87a9019622543598897085e10b424a878900560b3447b88f113de269c191878111162914423838501aa26c41808877006d0c8e7fe830f930a21dc4058ec308de0b3c46e42fbabaa38e2174c24500520b9658389851d861b44171d56710ed09ee4fc849506be0264578894524822a8c0258ced05c6443a108c043048a125401480010f1201f4108914104f6225444b81a101161f2401582cd0c5223c447b80a11342251c558823d221e3ffc42382e1809626c2166d483234a2ad2050c7c9112e22540d091410c5223c447986e521a6026405087810ca20e12050cd39188e0c5411b8b8b059a33c4512408b80fa225c44a81a1228202843e589c515622ad4045948311e225b4170878511121d9c93b42e1846e1dcc1bb8b8b111d028603e8897112a06848a0802b01422ac411e91a51a8238e2050c897112a06848a0808b0f0e3f943bf823706ee2ad444487672906311c69c8cf101420c54512408b8342168431488f30dca259c802808a84f701f48a084950f121fdc4018829055a2bf457c93fb296a2aac65a8e2b1a7213043e588f711e624d44a389a712ce443c4238823001a26c46318131184d0846021807d048a00a43c48b3d279e228c2608211060a2224678826d98821112108c811042108e64518811157e0c6c3c48211060a21c4444876712c625b493b4211960e1fdc1564043805200043588211118a158402186cd0cf2196432d875920261d74294860f041613fc2cb8638842300a43588729000212fc5b789f1266a2aec11e9141234a03643fb889502af01a44f740d9855a44d430540438d6215843d48043000e032c44a9141000e00ac4628729112e104c3148593234a2aac41495d300f6082c0be85d308fa53e49b983eb0991032e3fb8829055a00da021c02b0d6215847888abf28722cf459692690cd6010c06c8aa300de)) (q (ReplayFast.packedGroup 6 0x22ec89a838f0fde020c0d982c90b8d04fe539925f0106005c32d926105a24ee2071c45b1332229a06fc49513f21bbc335924f21a645ac221807301d20fbc00a944481bb00b45968b610052212c25592730e5200043c487e5173a2afca1c93ff24d203741ea8b1b02420cec2e7905f148e12143e385ed11fe1fec22889330006099a06ec9f90e5212540398b3d1a3622ec53988d705a602ec57889e70826102c2048e5f02fe0b3c9a840bb9b360c72039c61d0dde19ac6d1924f227e04fc260916b019211ec5ee402d8e5200a400085370d0a00b43ed80bb008601cc36493e5162627a40148001166a1bbc75a91f1112e46dc140863c80e7000401487290a6e02ec021802d0fb61a140408a9b0aaa2ba436480731669010e3e18042817700b43ed8685017603743648b3c81bb368c92788110bd6439a05dc02d0fb60204551855515e201cc64f8b3c80e71bbc4d940459452223a016c5370e5200a4425800109ca2e74939802d1d6a47c40218ab7008a341403f8b1327ca377435d905f2af5011657f89e923e23ad493985370e52011444a88970d76104c48289810bf6215c42f80c9065a1c5437a8ae9114e11b4291923703922cd4245916a808b27a43fb87ff226a23c448289810bf63e5447d81b90e2a0e8c00b8ae925620ea42c1954a808747c475a927317421fe46c591690d7623dc48288f3128e26044b385fb1c723a7442f823d0a7500b601484e524e614dc000878913f22d8455f9439005a417c19d8a4711fe0a5c47d890f11d224cc0278b81142212c4446835f079100b65b0802909ca000455f943910962e74342802d060a3f948a7888911161da43b384ed205a034c0ce86390d664b7416a84330176253c2ca891721dd00b64fc85370e521fec3fe864501be222c446835f035e1e0c57884d50a46059434c4029800200a40168b7716e2010c5ac8073165e001c75b8b09008a2ddc5b191410f9227f45b88ac1047a469493488f711e602644a38381084e2c7488780a52aad01ce0168b710a6e0114016804316b227f45b18b7116ee00a40008ac10606504c11e91411d6e469447989671c7226240a94043805a27f45b18b7116ee00a400087290d62010c59787c9000e45045848073008a1fdc5608da5112d010e0168b71008a00a4358802d16e22ddc0008561163a03745cf402d80520004021802d01c62d845ae8b1327ca066c5a7819f112e33a43fb821902f62bfa0cfd3c503ad066e5b093e500021ac444b87f7033d038e0168043005200040718b6f13e22c5c213819b16a6226435982191446225c5248b0315da1fdc2218273053e44d41d988771902181a0cdcb6f0002010c58b842700521ac4003889716061fdc2f7817d853e1cc2081c5ef0a99038e0168043005200043ec81d90206232c071817d18c220a40dd87f71d861b440cd866110ed066e03e88170336078ca418b9f01422c320ddc55910f905f60008c6113e6205c00388f881c73f7400381bb01c61fdc76188970da21d7c0be84132a8d038e2d488290a6608a41d489870da21ab40718c8101a1078e5888ae708a229220ddd4b518c238ca081c7d90d6207fc2f78835020601cc08f8ec308921d7a081c6b10bde20d43ec81030d0a18440f186e7002e09c41a6888118c206ec66e95ae83ff1f640ff8c61105227cc08f8c2b05e507fe08186850c2231844f98c2b03c71ac43cf875a83b300b43ec804300022c6c6308bfb12ea2bc20dbc183022a1bfc2408f3f03c5069e58d8b0728760d8420a8dc51f22194c90f830917e625044b4833e805b010c0148001005a2d845ae8b13173e069c0a9c8cb02a5069e5b087f70d62067e03980cb800e2bfa016c0430052000401684bf16de27c499a8abb162e08f42138b9f11321fdc40288030d6601a489a8733229a0e047ff89ef11e621dc3318783013229848028b38805b010c01480010f12032c465802d02a6067c7ee87a902920acc44a88970d7e1b04213842d22d22ab4478823d1ffe46444d08a45108e2e044d8419f80fa022c5cf889513aa2c3458886bf0141054e3fb88290fde1fb40a987d72356301c42241538fde266c43f831706b100b6014804301960914000831b28722c1c0a9819f229e104c0bd8ec30da200b20cfc0cb048a2c1c3fb817b905244d411486d110ed054e014804301962d5c58d91930f1201f459e93cf114613040a98305111209b20a9c001008600a406588cb048a2c1c03e8b3d279e054c59684c111462d5c58d919313f21e240cf84450a0e16947fc4153914620445ab8c4708862c6c55f831b0a6e054c3fb830510e222242b7896282a71f5c43f83192b6504960928b1a81971ca400080cb01ba05243e58250829322548b48b9f2282225c3b78aac81bb1ac43fb807305d9032e358800106362afca1c8b1b024a032c182914f0f0e222c20984ed205a01cc0698ec30c7205f40db87490d59032e58d8001024a1ac43fb807390520a7c2349135130e186437840518fae1a143088d4d01ba18e402a815303b20382021c0290002010c0398b6116ba1f641ab805101963f740ea91af15fe2254359830e81972d740288b4f26e22ba45b089e9092a1e2459a93c500fa220c69c8149112e3ac4715842d112a311c11284450d7e069c2e6915a80a3047c35882db16c2041c462872926e2571c57483570fb227a459a8897235e) (q (ReplayFast.packedGroup 6 0x217a040c00b0e520134141802d0052212c0008ba10f861fe46c5874f23e2225c380842f0c5230542c985a11d3a217c3c388111036206419682a1046228ec4a0858f0b1a23ec52281b90e2a02d400b94eb1996526423a8a1e80cb206c40c82a123ae30ca026c02d001600a4425800109ca2e748f8804d01022adc5a78aff1d6e46fc06e8b250bf23e5406c88950d7e0194abd40d98fee1ffc06c40dd969e16a404584c1114e53ec22181850816104c44c88970d7e1fdc06cd57b037205f2045c6d91a324f12040c04d000200a401684e523e2212c5ce800b17421fe46c582cd22d2225c3598629085e23cc482896701020bec33887bd0afe216c06486eb03a5020616687890a6e38e4045823d1ffa21dc5568075907e11bc74f40658bf219c43759578809b00b4005802900021ac439491f110962e7403289e915fe17bc1d1817d0fee2e7c44a8897162618a42c9804c80cb1ca427291f110962e743fc8d8b22d2052444b86290b2616748d288571556204406c804d9476203c2c682d32a8900b60058029109600043c489f916c20ff40168b57237e01341418075165a45940408b3d00ca2c6c82f9193011a23ec49a893f0176037457890e706be466c10e88a510a23b7206ec273036e3b8c1d185b280cb0a0c8df89f9092a177c578835f1d96475c04688f5126a251c48e8603160e037442f82a100c2019445f40dd892a1fdc3fe82ad0542507a040c671237e27e43728c47196e271c62f84c121a6492c04688fb11fe251c5dc809910be1c9c24e82a080eb2d5c3ed88610b522cf49e78ee7188e228c22188110bd6439c03a9445055a1a2402983e529f606a46ea86f0809b00a45b0802d16ae46fc005884b07fa27e40008245157e50e49ff804d165a1f948b286711f2a020459e806f0cfa39bc28092b90a9e037458d833b0b9e464c1d584a5084a016a06ecf9513f212549208af106be475c4f38c27121e067448286451f5101be5968abf00de2f8c35340818ce246fc4fc86e5196e271c62f924b11ea23ec4c88bb920d61b12026c02910964ffc005804d167a34645f884e90cae20fc1928e9e809b00a40058b610b5214dc42593ff28722afc016824516ae000433386e5188e53ec11c817708862c6c960824f0f8d00b6014800b1096000401680810a6e03748db804c81bb1ac43948b3d1a361b343a5836d0d5a161c87182b10baa2342026c53705061ac45b0884b07fa1e2431d804d1636417c713808d126a24fc05d85ef074605f43fb8edd01222bc413987ad1faa1fd43878022809b19ac31d853705061ac43948b6110960ff44fc878901ba2bc41af8ecb23ae0fe4046890f11f62c1c49a88e501b21fdc76e8cb901e603e40268a11175608dc69488d481bb1ac413980dd107a1b641b687e71faa1eb206ec29f0b550206016800b0d6200a40008b2d11fa2cf48db80811636417c713808d127e040c05dcb1b160e50ec3f040818fb623f435885550102508c0819444805b002c358872900522d8442583fd13f2000455f943927fe17bc0be87f7060a3f948a7802d1112222c3318d1b0d0e1a148168c4115462cb40ce80d509e607b4320402d957e2d841828fe5111613b46b8902c801700a40008789005a02ec06e819f13d22d3c35b86df1b062c944308b350742206c40c8a3d0015067e5d087c30ff2362c0cd86b70d7a279458891f120022414019899715cd0376272927303363ad48f8819f0ff245a472880dd11e2038c55a419f833627a45a789050d6e1b7c7308e450192213ca8540dd9ca2010a05dc02d0052212c00089f916c20ff45ab8e6124e61b7c408881b01760a0c06e8b2d1b06317c28c86b90d6a492c58d88fb177220f445f8af081bb1e2429b85eb1d262bc459e8ca3001502ee5ab86df13f2212c3c48245157e4ffca7d80bb165a360c8b28c5f0a321ae492589ad00e6357205dcb570f1214dc0058b3d1a322fc42d781df0a5e1e42005cc250dbe187400593a2805b00a4000802d24e603740038eb523e2066c05d81b313d22c9457f890511e2067c59a81d7066e2c4a0ebc67912860a0c42584ab092a00cc0a982a115d220441a5885c836702ec1418029109600b425580dd033600048f88eb5000e49cc3948ba10ff2010c8b4889700e6241420989430542216440880c903721c5437a88a7088606cc57a8b0d15be3cec45d9035059e15a20d9c1010cf2177c0a98adc82032be40198ae281770374014884b005a12ac00087e501762e8408040bb8052212c01687e501ba066c00091f11d6a49cc4f48b2511e2067c59a88bb0cf2235c05d8ae92b8e3b2c8eb88fa833f1874377866b09820b820cdc7ff02f71aec44a4101a3e23ad400392730e521fe46c5804322d21aec48288f1128601cc07182a11562216445d867911ae032405d87151551038e21e9169047a46447ff92691112222c522899311f501ce377866b21a601ca06ec029005a49cc394800116c22cb406e80e31636173c82f8a4711fe243c489817b167a346c08084511932308c6fd4101967a27e457882731bfa366c55183a30cee1eb40808501257224120bdc61d0dde19ac6d1924f0c8e204487385010ba1038e014884b005a2cb406e8b6124e61ca400080df167a346c45d85df15e2038c583813f02a620fc3cd8165810619620a9c8bb20ea054c33682d31d3e06a461f801682a7) (ReplayFast.packedGroup 6 0x291c59e86b10d9a026c356404d91c6267c4048423066a4abc8d8822302620a5a01dcad9157e2da4a1c90770b46212c0058b070fee27e424a864506be2bc4236803b0cf2366c7c089872a4e15a201dc88d16d21d9432a8abf20ee27e459e803b2a7e2cb485a88b680772cf41af8af1118a13b44fc85370d0a056c0d78055154613442698f430cde3a9429a8f27068d002e4fc800b1fae29f2016cb07092a27e413d81cb0c8900ae34287d70c22158407892dd05fa0bdc4428835040a00ea014c35f184e06741c040018052000441d86e316c200ac5a786b70072226444a800727ca1fdc9588aff0b3644d42bb86d91cc61a6430e8b34805700a45b08001007248e49f2802b16c248e49f2883b003600e43c48007112e2bfc3fb92b100ca178c89a8fd50e6a491c2f98443049e2ba4ae3839880572c4c00d8b5d16c22adc0038aff112e3eac3fb8443226a1cd2014c00100721b8c44f87890052212c3e1802b005a2e843fc8d8b0336001c8f88e511d6a225c35988f311e2104c4b3805d162240042cd84731076397c037828300660134573406f956a08f48c88fe51c7229142768537170202d479a87e515321e94810830d191a09f202ec8f10f86227c3c4923910762bd42f1805d155a01bc0268ade80df09cc05783e3179501963ed854d090e070a02ec23d23223f944458a4509da40b45c080d304ea2a42016c0290f8600ac425800100721b8c0168b5700ba0a0c037806518e230f401888cf165a2bc424a867106be0204280852b257227dc45f8e6b0d721b646c14081a48e51b41278e631bed019641d828316ae212c3718b3d1dce1b6c9d18501248e33fc0328273165a1a3424a8fb3196e22fa037c83b16ae1f0c42586e30fee1fec3fe81790fde15dc15d806f18e230f401888cf165a2bc424a91650ce20d7c04088890c4603d4045813d160e44d4731859a811708dc0178003044e04c412792490a9d02061af8671227e223c3b38777225a1dd461386450a8e067437d8a4d0b962414528840080df1fdc0bc857710762d5c3718b3d1dce020430e86db27461ddc280888f248e33fc1af82730d19017601680290f8600ac425800100721b8c55f94391076022c1828fe51112222c81680d3016222b457880cb1e221f9403787a520421e8c33e805d0a56060413b94fd1dc2084c0c540cb97e220dc80c40b196ae212c3c48b3d1dce1b6c9d188db1852140428a87a30a6e1f92045c039107650e442586e30fee05e43f78577010222b418f87a520321f92040cb570f862cf4773861d0db64e8c89f86990d421ae481d8bb9148a544c469402d8052212c0008039005a48e441d8b1b00ca02040458c210bc600c407494592439022e5968501107600e43718b3d1faa187433587f51d46192c15d86d901d239ac221808b160e48ec73e8bd7080e508c29384b281170d8460d4081907648e43ed85eb03862bc4221835f1db10196923946d049e09cc39a857915e100b64258039157e50e491c883b163604943e3824f248e1e943f285211cfa3a7c39a402980021b8c0148081005a022c5a98e4509562d4c4f886e310061dc441d84a322f22ce2016c081005a00a400080390dc6001c8a08eb5003600ac5818b530d6e391467487f710062c5c89a817911e2166c0198577122e1b647318aed0d3a009459c807d10720192040c02901020002045c01b0001020601c86e3000e006c581923910762c5c2f18427173e2ce489687f70c3a44d4447870d06be5482016c001005a006c25f402d805a00a400080390dc6001c8a08eb50056006c55d8b0316a6469435b8e4511e2226467487f71076245c2098b1702f244d44c383a90b3615dc63b86d91cc61e4434e8b3900fa06e4032d03b02d900b6000802d097e1ea491c82dc805b00a40008039000e00b45cf801b24722c5a016c7f7003648e441d8abb16062c5c1de87ef047a0ea43998a4b0e6a100c63b84e08053000400d8b6e8017106c7f340018f120004014800b16ee2d8c5d087c30ff2362c58e800723e2225c584842f005a16742d091a524263a7442f87871582222c184828500660cf45798941073232e449c81c908cd00b65bb8007161247c44fe87c3109604d46c586b317422c743fc878911e200b4560803315e601361af804d1afe2162026c8f7134e3acc5408e77104d00b64fe823d1fca4644276888b148a40b45c0824c801700a44258001001600b4026828300ca02044f48b4f01961ebc21c80b1011601f459a8d391022213471587f1112a47c420b86bf120a021a065cb4f13d2001c8f88eb715fe46fc06e8b250bf202cc06c8895173e34d435f8a8081030004014800b005a0134032828317421f0c3fc8d8b000e1d3c8f88897085e020406594830f7a23dc4828af71616251c01982a115c2217c3968086819747c43fc87c317420a0c8008b11182a00cc74e885f15ce206c40c82a10e2a30ca040c7f9112e10bc8f887c317420a0c29b87db10c201f4040948311ee23cc48288f1128e259c1508e3910be216411b872d10220324453808718f207245718b8b0c9102063fc8701182a2ccc4448e9d10be46dc678881b06a50196026802d001600a4000808100ca10e406586b10205019604089e900161ac4394804d050600b40148001000e47c457f85ef02fa1fdc44a8b9f112e2c4c2178033182a2ba4ae3885700ca))))) (q (q (q (ReplayFast.packedGroup 6 0x1ecc4fc8231046e022c47a88ff00ca2474514806309e6484c4478f75004a16643bf408b86ae231438a86f515e2229c0b583df04de110c405822e80cb08fc11b8b690eca27e447188ff133e28a4404888f028a026201dc8c50cfe4c948a8401196d21ecc3b28b771b1227e459e801116de154c6428c0b114607342b94011967a2da43b287b30caa36241418729109600443588035072254fc596814f0cd60c1c47188ff0516267c499803b1aca1a5c11b8cd50f06168c022d303101100ee71688a1183d00d63428fb1280a3e02008cb3d249e1bbc6d1861d088620441778fb1119a516a005c0110016000498487291826450401a8b6b15821d9411e91a5189200ec58e842719d21ccc1c080690cc619e4342888d13de2cfc5978be512b500ee5b58ac1047a31245b88d770fee41dc98491a5000e2c248a08c13092a23140228eb50076241459f89430cf2017488787e3165e023c29e8d9b0b7d0116358808b0bde1f8c047403b847a41dc624876500e246948a0861d1d6a223c478890511e600ec04c89a111ce250c2778825221e013c3378be4806b002c008800122824c246098729006a011429c8d8922762aec11e806528ce33a406c815680cb00043949309001600446098035008a14e455d80072b5a01945d680950d62038e366887706da0b3c23785872c01025633c8539157608f483b84ed0eca46443fb80072b5a45049848c131d6a0b140dc87150dea567ca7d9241049215a404a82c325ba0ac2032c23d22761d9432a8539000e56b48a08c130e5202c435880650cc63b0404d4065847a41dc276876523221fdc609863901a640b461383890076567c209881107524dca022d14116ca2ae43fc8d8b047a469403489ef11e249cc0718042806b00048a093091826001c01a804500ca03ec5558aad10e6109c90f82c481f719e48a08007047a35dc39987f715ea21cc16281b90e2a3e0456f8081930e54ac2b44065a2761d9432a8d89109645043948081047a019433186871d820b1404d8b0d03ce2a5204dc765119224ac1524081a2822ac45568e2719d22f0c47d8ec91a950196003823d1aee1ccc3fb8af5161a02c435885ef01361ab4a958694808b2c5455c832f19d100d68a0930918261ca44628081006a1d9432a913b01f63e0403287e3011e1fdc761889517b2225c0c689ef046e0ddc02288f281f719e48a081b9040a1c245e1875d1d6a1ac2047c8c51f0221f443f86090a5900d6040849510964c24609800715722c0411e8fff006a1ac4171408190964c2460980070e5202043b28655011e2aac55880b101162abc079c66b1191023e9848c13010244ec3b28655118a12544258007047a35dc3fb810315f203cc3f18b1f24d2023c35880fa811f08f48a08eb511e2241421e89430afa023c88740f3847a41dc89d9141000e14dc0798eb5058a23c447986f512da259c45382531506071451486a0820735dc3fb88c52612304c00380b10d6203cc3f1803701f717bc04d8f810d5a21fc373852c81e7022c01b40b18eca1874447836509b5020624a884b2282001c55c8b01166e08f48d28fff006a1ac42f7808b1f022c9c1ae92691d82028448288f30fee250c4858099130e11a41a0902d016a33b406d4035831e0552008c00b00024c248b189c915b648445698aa722763304a4a8081158a02c45658679006a2b1c00880d901bb1ac4366886c81b325748b788f080232b1c56d8655292a2a9c66089c901962b0c86f801129a23264ac281fd0dea2e9a065c6791b3648ccaa68016806b19e40008ad324224c24462805d006a1f8c2e194d10a02204443a931703f21962058cac515b61954a4a8aa7198227240588ac71c4e2f0c0c6842b2b0a3b0c44c84430d661af404d851d22ae01ea058cac50caa212c55389c90e5223140588f11159203ec285866b15860c1c15786a9151502c656289c90116493c30e888f01622b0c2e18e2906d60da450a40b18886231424a838b02b62f74545866f24ad022e46286b10bde498c0b786e71376005a040c00b15b60004908930915a61954a4a8aa7198244ec4e4916307de0fdc5618081006a2b1ca4c94510896487cac28ba6806b19e46cd8f81154e27243948001092a231403287e31e222b2443a90b3151600d40c68ec3042a01ea032c8c500c902061f7800b00022b4c553930915b6330489d92111392458c3948acb01022b1ca649499091e112c6f889ee81032a9c1fb8ac30caa52544258729010241dc276808b1e222b24285866b232e0c1c35886a913562a2a045c8c5154e0fdc56189c90d0a02c454580550cde3d0c2808ea514421ac436c926281030fdc5618655292a33044258729046a0204564850b0cd6386c183828714b90206462949522762724045888f01622a2c33792b501022f0c3be8421112d02c64629573259a056a045c61d0c3e188435888d524c628346154081911a0dbc6788a1511c6243c752897d02e2235202ec67f25ba1b4c406835500ba01be0ca8d9d1f01019633f932500bb1844849867e809b55cc01e815b25ba33ac40683550bad00ee3b287c12a3e06ba005c00116d21d945bb9439157e2b644fc9309060a41dc6c4865500162dbc6c085531e8e302c63e8d7d1146134c0e684590b822f72005cb69157e50e483b85a30eca19546c487f715b21ca4425800b160e00ec58d804d1c4e) (ReplayFast.packedGroup 6 0x51c012410b89064fbc5df409b96de2c6c01c8abf287204943e3886f049e09642768af12332120c057814307660fb40a581090c723fc43a188bc8093010c000800b0072004439488c30092026c38395910161038e2218dfa81631ecc0038c1316061ecc053409b8092002c4618043000200e400887b30dc61ca46099199010a18740538b38810b021442040498016000401c80110072230c02486e3190e18743ef8b3c80930d7c8cc8af08087006c005401196d2006c5b28ba11cb62c52005c7290002002c141801100922df48b18c130086029c5b880eb0136519a053c76522821fe46c58bed1892225c9098237034210a4314409b8086001cad6806f0d62038c5be80072b5a1ca460985390eca2eb4045842f1d563aa444c88972b3e223403487f7054a08c43318d250cd609ac1068491171e558c2c780a70215022e29c913b0eca450416288f111e6026c496888f216a143c04c406f96fa1d9432a80072b5a450460980b11d6a053403782c480871ca45be8c13000e56b48a0828316ca2dac5d087f91b16519c44b81a1008627bc3808c150b263a7442f8811054228ec4a0858f0b1a29141698f3b0169010e5b28d8b16fa1fe444b81a116d62e84a3380072b5a450460982830e5249cc021819b00e623dc4828b37128e0a8442c80c900df06e437a871529f6567c85e85688093004400587290002012403787b30eca304c0a0808b15b62c740038b9f19d22c2440186b3021e1d144f785ef0d5a3aac7c086e715e6033400b410f8f662e7c40180071612109c3b2814105063ad400288f3126a03cc59f86790e6608dc514888f06be0de4579810f1b3615a407dcf81019903ce3d987650c3a44fc447835f0132143c70d922f04c1022e425828301161ac40758ac7000e2bd42f787450d5a1b6437388a7113a005a075c7b31b1244ec3b2814101d6492c22a958509860cca075c7b30eca19546c482c5011a10ac4a382ab1131022e3d987650caa362489d8141028a03645638af501623ad45868bc303721bd438a8f8129f62b7c066856880df0124008800116d600045698b1513da1ca40039141173e33a458087f710061acc03789ef0bde06347c0822880df00045698b15000e2c045cf89ed1096022c59b867900de08ac3bd80cb14962baa037d14113da2e7c4018eb511c2247400289a711e62414213912d000e1ccc11b89db1452487c229888f1a760d9404c86f300dd022e8a08b9f10063ad4470891d000a269c4798905084e44b400386ef0c3a223c1b2809900df228c831816d0c7a15ec35040498022002c00088c506ae03ac0248adb00de1ac401a8b2f01162cfc0038b0920b617bc3a2881101f501be0248adb01d6002c00889fd0eca1ecc1ab8007161202ec55280f3167e19e401d8103165e496c33b811d077601ba08ecaa51d5a26fc1af823104de2bca037c76510961ca4479806f227e223c1b28099127a13bc282857b09c501be462806e81e71d943d98357118a0a0c30e866f111e44fc5f7925706be2bcc72683df0a1611dc4b58b2e809303ac3d9800b06ae231442580110e5200040e88c1302921ac40458049000e04743b28af901e62bda024c7b30eca050432a8d89227607441ab88c510961ca45648acb0a1619ac82d8e1b060e204412788fb058a29744bf818d009217fc761854727b213bc307860900f60554561897b038105561ef8ceb1b62131a0a4c7b30eca050432a8357118a05140a48eb501622f0c0dc86f50e2a3e04453844302aa00dc0818157a7b21fcc307959a82ab0d5c4628af915c60f7c0668e0d099905260a287b30eca19540e88ac9158a04c405d8acb08e22a2c081815502922f0a0aac6790d7a2264209819d033207e4257414986ae23140dc86f51f02229c3f98463019a2b0a0a2c1450842273a0a2c62b0f661d9432a913b1786282466741318cd6465a075c00b06ae2314008800115a6001c0758b010d6204762f787451f0203ee35680230e9a1b9c2c3873681d700440008b6b15a6002c07581d1045503ae0038b0101762a7475a914113da1254425872903a22c9c4d28677166e19e408180fb023a225435d88e111e22494522855f170203ac118826f15d50476401877711e22e0452240fb800e2c044f6925b01f623ca081c6791d861b54105843703f23a4207dc0bb13da0d5c46280fb111e01be5148237005e1e0c06984ed2a5618e43f986d300dd03ee4f6835f01322bac934823104dd02ee46280ba81bb19e42b28164817729dc147931681171ac43668867011502563b287b313f2238c47f899f0132223c9818a29046e0e5c5ec408b8cf21a42008c00116d21d943d98b7715b227e400582831b1219540088b1b01162dbc2a98c0b18fa228c0e684510d161702045cb1b15b227e4425806501162cf404a86b10d9a248c0d3409596361d943d986551b122b644fc8a4711fe0234514893f111e02ec1af836515e239345d980cb1659022e3b287b30caa3624713802480cb1d943d989f906c608dc017851707022f643c1819d054500963d98765074e386c726835f023a223a008cb6916ee004433c802516de154c74b8c84804b19e401d8b2d01ba212c5b487650f6619546c4802517b21e0c93487f70b4601140dc87150dea022c0478af1114e0a9c14d845f26262c1a022c9f911c623fc4cf8099008900964258b690eca)) (q (ReplayFast.packedGroup 6 0x3804079c6cf1016147206ac6b70ea1022e3d994952276001c3b2814115fa016c0458ea9111e0b1447b88f103721c5449f8f8115ce0b044c5846d018e2ad4021c3df019a3c140218016818f08f4a3190771702135c469408b8f66001c57e876502820d7c573808b085e3ad444c87450d663bec43b408b86be2b9c0038afd08da525489d87b3092a212c16288f311ee06e404c89471f0213441a08f3b02263bf41d9865f1569016e3b287b300fa2ccc04582a5111a3aa2013c00f001a1ecc3b2800502820004609849510962b6c567913b0caa5254013888d016218ec02d90970d822b1444c841303260664063874526e6370c56191d7121e23d406a892912ca40cc14182410f06135c27a86270ce202d44a680ed8b1e1b641a440d59586223455385c304b20e7426e80c30c4d031e36086df0c461a74715873d0afa19c42fe40b18f661d9432a913b159e050406b8e79159638ac162806724960c1c4c1928a804f00145678adb001a1ecc0008c13001e1254013805b212e1b0456288990826478c3a2840b1d020b4c274809b8b1a0d2202dcacf15b61ecc3b28141058a3abc562913b159e1ecc1628a691d62226456186b30786013e43b87451df5009e56787b30eca050406b8e79159638ac67882c4801b003c0008b6b000200144258ad3004a2d44013800d045619ec98480071602223402784c100b64684575405b87be11b472b851b1e09013e000800510962b4c012863b228227b45a894831d6e238401388f3001a1ebc9848357009e40cc00387cb120a268c498849504c6211c58089ed120a2564488888d1096295469d844308ca1d141ce80c301fe19d463181230816104c736404f8dbe28a40018675030d00364f6948322823adc4798967121623c448b89051346250c49888e1000e2c0431d84951096003455c804f00b6089457583df08da49047828a9d1dfa134433a80e90c4e02f481b813708260794a7b405ba28227b4a418eb7120a268c423914113da520c75b88e1000e24144d188f1122e013c8198931128623cc4858967001a098c4ac8911111a222452a8d3b08ca0e7406180ff0c4e19d426c8ff918c61dfc09188930705013e36f8e610c4a1adc26088230b92418c1c9400d911a222411e800d221e464481689e71ffe211c02d88931aae19d47fc4027800200144258ad3004a009c5a840498ace09a40ac4027804e4c244f6800729063adc8a08b0111e6013c4478771112a391435982e2804f27b424a884b000e520c75b91411602241447888f31346009c55c8049009e223c5228745108e023436c86e9069234ec2c382252a962baa046c8a329f6204405a858f0fea0d2416784e8809f27b41af809915d613441ef846d1e09012636f86b7108e28ba013d48322823adc4798967120a268c4a1893111ce23c411e800d221e3ffc613884706be223c52280d5136219c4027402593da2d449e6807d166e38aca419141098223cc478896700222224446861f171608dc0018381004a1f2453284f51ff2224c3c24025911a38ac8a0948311e22e2c11b83810c3a222447b89a7098224ac050884711262872008ccf12a29003e24a884b000a000456c8b6916ae2ddc3d987650caa362400880250c760114446808d07de009c0248af123ae23d43a2800f25f6135c31380bd01860e0c6fd84130886370c20680b5059e163c2748348801f1ecc3b286551b1222348eb88e3133e23d48198953121a4c0c4fc880900c6484c2cf8433070602f46ab800f0cea137495687391906025609188a11bf501261ef846d1e1e31ec7828a5309d204549f880170c5a0572013c7b3111a4c0c1418d890eca19545ab86df184a01249258eb103922bc41ef924126262a8c249824f027607bc865873f1c3614fc013408d96d21ecc022888d260636243b2865516ae2c1c75788f5011a247449f809515e251145278f99184a097416f409596d21ecc3b286551b122d5c757808d127e23d4022888d260618ec141884b071601248198e4d057e140426e8d7b0c4e2a8c24980bd018e030c81b81370802104c0f2844329ed01263118094808b2da43b28f75111e2c1c1af8af107be11b47828f0f262631ec12781152762005c408804382ba13b47a08b90804b2ddc3d98d890eca19545ab89f910962cf403e8c470016187430f8621004a2c1c3a2802d15e238a445c8a3f1c3500b624a838b1cba1acc1e0954a804b1ecc6c487650caa27e47578a0d11aa08dc2d387830b460112005c765111e44fc1b2800a80232ddc0008b690f6600146c487650caa2d5c56c89f9092a212c55f9439060a09149eb886f0fee168c322888d06be0d8c1b28af1001600443a2954b0d9e1472008c9f9092a168c3228365111a1b7c6128a2d09aa00b40d7400b96ee27e459e807d01da33c450a400580021ca400586e3007200443d980430092304c0128eb5014e02c48a08b17000a2e7c49a880311e6026c0798b390cf2062439985490109026e21387b3047a41dc39983810d0a02642778b28804b0004005803900221ecc021804918261d943718b6f013600943838679184219640748501190648bc88e8815088607746fd8af103120bfc9f88b072c1a085c0b48f74804b0a0c3d98b1b16de173c60987650dc61ca459e861d1eea223c89f8b0706be2bc4241810b0e1a1e5c7348ff120b603140a781b90a22) (q (ReplayFast.packedGroup 6 0x4c5c6e18ae92b8e00141e291d70ed61db448788d5016a03b4046400981e61d14aa5400580062d840008b5b15a22ba4ae38005085a225c17389e6800b2d844478093078a475c47a903311f6247c487892912123adcabd8a670d7e22542cf80050486309c05e80db0c4e19d426e8739255a02543c940058146096414a873d0e720e7409681f48007000400280090dc6000c5b48b510d6e362c00d8b648007002401c86e3000a00043d987650016304c0078b5716de1ec400188cf163607cc596800d039e01f42d893a30c3a1b6c287888f019e0d947f583d0801b1b8c704867b05f2210c0778b0728b2059a001c00b001e2dbc0028b570f6600046098765001200e43718003039e01f403593a31c0618745f286db01d2143c447913f01ee0d841af87fb160e2bc40d78efd2871000e37187b316de1ec46098765004a018c0068b0706c234244478d73000604f2006c6e30d72018c3d88765001a2bc41af84f70052223c6b982370c4a28a446a8979025e009c1c181930332185c633873c804f1ae4031819703221cf42f88616804b12543d98b6f0f62304c3b286e3004e0d844478625005e17dc3fd8f57004900be3d983611ae61d9444787b111e6241409e8967046e51d4001878309ea054407a81e9121d009e58384950f621d943d986e3001a2bc41af84f7111e189400885f70ff600968c886a3274a217a008c35f0eca23cc47b8a29127e08dc417400d8e4a11cc3b287b3001a12a412780c502c639a2007c7b3000200140058c13001200e400780a716a5003e01c86e30f663ad43b28141000e1adca418e451ca2521c44c88f311ee45e4209893f167200340428aed111a28a411b825d1cca0e64113831505810036418822c8017006c004c0050002002409a8b7d034a458c609800b16d22d94a41800722823adc3fc8d8b1ca246fcad688970d66104c0068877279a073c03e84c101420044444892a801b027c18082cf1a7640d438a8aea801700040048b7d000a304c8b181a5026a1d9432a8d890016403c8c988fb11fe24cc006930b16de228c7f588a5018a18cc36c93cf21ce11442e084251f7e1a5c7cf900a801b450475b8bc280170014004813500022df46c487650caa458c0d2849500164c2c5b788a3114a053c37588fb11c625044b9800d07de2f741af8d7d111e0fd4aba400d800a00040048b7d026a1d9432a8d89034a458c005930b11461bac47a86e5279e39845b780c5114a4f5cad68283008a116c459400b826a2df46c487650caa304c0d2913b000e450475b85392b5a0b1438a959f0016073c03e82a5060e24aa005cb7d0dd6229c60992412b5621948e08a6520f61acc35b804b109221da004c0050002212c006800916d22b4c5b5802516d22c5421389ed16a2520c44c832f0d82288c4ed8ab915d645048c9844308a6249c9798d3b1bb62a72004c00d000a00043d98c1300122ddc56d8b59163a001c75b948319d22c2435986b70e8a008c356858f0b1a002c2748017190207846d9871080172ddc0038b09084e3bec1678af30822110c05b40098f661d940048ad9159e2b1c0a091932b160b12004c7b31b121d9432a884b001e2d5c58d9193121e009c0048b3d0016187c310806511a9009e3d98d890eca19548c988fb1282243c4bb806100c610940f88cf7101235da004c7b31b121d9432a9193121e24240048423047e4c0c8d8914f06ca436c95740098f6636243b286552326243c484890524265654013800901b600ba013caa30c761ecc6c487650caa243c48488ff004e22346ab902d006e114445282211bf500de5788d6d1c99009e482888f06be0d9404c8af10d4613c46bd85990a02138a007c7b30eca195442581412276009c162924b001e01f402d86eb23261cfc586830700bd003e425800f004f3adc2178b11113203ac11e8068801f1ecc3b28141058a003c588845513b5003e3d98765028244ec033897d11ee24fc479890b058a1c5447880071b12195437591931146229c57a8adf1022110c0e282c129f6003c063811d155a1d14066840b22ae110443b400f800e2bd456f888f01aa02643a284d11a66049a006c0050002003c00687b30eca304c0a08027000e00dc5ac8b091d6e520c0219087167e23dc4d388f111e61ecc3b2884b00e218744958b8b0e8a03cc001954b02222bca038c88f17de0bac04c40438f66520c75b800716121d940a08c13011602240388ac10186010c57940c39d66097c35240718eca08f403840898eca1ecc0a08eb7290623dc4d3895f127e23cc47880070eca1ecc447863b12162c2442582c1018e2b040218af30112110c16983991bf616f412e80c3104a3a6c46c40898f66125404484670732097451480fe811325c43b2884b037202247c088251e761e4c73284dd0a2628a44698461016a3b0c2c786d10ebd010e2368efd022a3e04021408b86be2bcc23687b318261d9447988f7120a02644d384d10e422b0411e807109a21ecc045890f0a1a386c641824f10220ecc79d81128117212c0dc80891f02209479d86a5022631a201bc7b3000e1d940a080011826001489d865501163adc16280670dd625f445381c5021600dc087811d8c461adc2be869c821f229c22180fe818f223481680c71aad042e00287b30002304c3b28141000e022c75b82c50dd63ac44538443092a035401b80ff8e8a) (ReplayFast.packedGroup 6 0xa6456b8b1916ea2dcc4fa80690db21b7c3a291f30d5901a68c9809311520194487406786f62d7a032d14129060ad2027cf25114e1d1c5774029800600a456b8b5f009e0a6459d8cf516ea01945aa406388da4dcc72f8409030602ac0c282cf0746018c1b6406596e62db43fc8e45112a1acc44b8413228227d4a418eb7120a0fbc24a8087114e130445191b729f62bbc2218bdd10224dcc0dc8e9f030a181c031c01700c33be479a404f800600a459d8cf516ea2d545af8b73009e017c582805d80ba2dcc3fb898910521adc30e848d0fd9017e5ba8f25048a4dc4577404f95ae2dcc5b38299009e017644a8e450d66002a027cb73100620144fa8eb711e2013c57783c5012638a447d404f9d6e11b401dc3ef092a00ec07f402980062d7c01493e715ae2dcc5b687f916aa013c5828075112a3914359887680b709c441f846f059e46ca027cb7323a62db2025c00315ae01160038b7280873bf42b2953a80771b7c04984c1007500a60018b5f00522d9c5aa8b73008a00347228b5516e61adc4148fdd0fee010c4c391350752356c024d3730bb21eb4771937726a20b4c36b404580060a62021c3570fb20752014cb5515ae2dcc14c800d0052391201dc6df114e200c40286b700ce00144be890f1d62071408e875080532dcc3fb8b550d6e2dd43c4889908260ca4577846d24824dcc72f84091c9e0b3ca7b827f07664de40898f810a12005a006c0ff0e8a0b4c355809a800b201473f40038002000c4f48b6115a22d6c0028b5d16fa47c401486e303363ad447988e1120a24940068729006e2c4c9f28b9f1bd600ec59a861d2a3e02644478381105a1544978833b1bba34f201dc00100062d6c5b0800516ba2b448f889e916fa00a4371819b1d6a241401b8b13173e4f946f5800d000e2bfc33c8c210e0e062432c80e915d2571c280839d14961e4c12c8550806f0034014911300521b8c0018b6115a200045ad800516ba001c57f8473001a44cc59a861d118627a48f8819b1d6a23cc57495c7111e35cc4168a1b173203e455b8b250f1e12dc0d5400d80062d840028b5d00022df401486e3033627a45688b5b23e23ad4470891d000e2bfc5a7800d0d6e0aa444c8473082600ec5928037039e01ac2538f7318a500ee5b086b71132104c67489e923e2066c75a88f312ce24143a985f90ce21b8409783711d721d0426f81e5182e04a41968331098a343c55b83df15d100de72f867b0e3200dc42181ea806f2f24256402980062d84568800116b600145ae800715fe47c45be89e916c64bdc45186d900522d3c01b8b1300fe417c5cf86b30ffe036414989ef0c0e1ab42c78d4b00d206146828231059500de5ad8b5d16fa2d8c97b8029169e2d8445186d91816110c0038aff006e2cd4784802e806f2d6c5ae8b7d16c64bdc0148b4f18162d8445181cd0db2110c0038aff23e219e4017819b1d6a49ccabd83111bc21e62017c6b10526181c2c3959a8053302c5b088a3039a47c44f480931a723adc7f4957b11e643c418889710975001600d8004801b0a445b04005800600a459a800d162600143948b6116c6212c0008b5b15a227a46748b9f0b4a001c4ed90251c4e394c48788fb1292255c4bb891f100e018495782e70d8607dc5c0866f14c500a60018b6115a2001c57f800d162633a45b18b9f0b4a1fdc35980050cf24f9442589e910e630643ab82e715d20e246cd80cb01a63e04a2e8638804f45449928034801b000c5b08ad1000e00340138b350c3a2d8c377800500022d6c4f488a3103a207c9278131164a074455b802915d2571c7148a0f111d00a62218b35118a12541c5815b17ba122c6784027800a00040018b5b004e4c2401d95d0804f003400288c500062d845b1800116b62b444f480071d6a2bfc838805d164a009c37a800f15d2571c1e28d73121e23fc49480290c4a223c648957b0d76390444a80b9017e0e143c792ed043d00a645c838d11420e62007c1030cf2366c7c08987001d009e462805d164a040c5ad88a329f6229c4088443001e2ba4012832d069e0d5c1aa8083156e4b7480982590b722a6a012c8c502ad003e462805d020619e46cd8569011e03343f1400d800a000c56886b116c2001c57f800b8e8a03fc2078022800b000c5b08ad1169e00145898c9b00062d8400293e516262d3c5b1884b15a227a4005807d278a2cd46748897064234e435f821914461fdc60c82e710222bfc57492af0712261c23487450ce6034c144400b96262d3c5b08b6311321acc10c8a2315fe013c574400580062d3c5b08b6310962b444f48005278a2cd40038aff114e110c07f861d07e100160018b4f16c22d8c0008b5b000a1ebc98495d106ae003415b800b0dbe061a005c00316c62d840008b5b169e00143d793092ba200340498ad1000e2bfc54d87bf0c7627a400580091112222c3c58ae923da111c1ce400d8cf60d5c02983e51156372c90180488017000c5a78b6100022d6c568800715fe03cc3a28009262e2ba4ae3888f1d122d8475b8093078a475c48788f52af6242449490330d7e090c44a8c27017a036c33a92ad0246038c2054005892a000c5b08b63109600045ad8ad113d23adc04980051cc21b7c35b8e4504aa207c60c859f11de1cf433a81b0800b000c5b18b6100022d6c0498ad1000e2bfc31d8495109627a407987450012)))) (q (q (ReplayFast.packedGroup 6 0x3412340818016004c01f83b5178101d608a81c680e33f5c55f40579df6005c37e8203021210ea028c61107f5012e0038b08809311b4920824a806b1b7c35b8c2509823972005c01b001600143d7800300d62b5c5af8b73006a001c582804918c22af43e68b2b0c221a146a6882917f64354ae986cb04f229bc96e8ec300a218dc0b9404996ea01d458c403580d6000c5af80350096012201ac8c5157a00ac3e68b2a8017000c5ba8ad716e627d40058035163249d45244035800600145b3806b16be1ed459587b7157a45443fb8b73246200d2005c06b000600145af8b670f6a2cac3db8abd0f5e2b5c0228b0500162dcca888b1915ae2dd455e8685008a2c145b389f50106021459d86ef0116014c0438b9e80171a1408b400580062b5c5af8b7300162c64038800b00062c645ba8ad7000a015c57783bf157a1f64915809080af00143c4800316e62d7c56b8b7500162c64a88884b000e2c1403580571676020455e8b9f0fee20a404287ed2ba61b2c87192dd011a18e43318138811b034c6aa408198c2001202bc6791176025c6cd820f0e26005c63283ec800b000c0058b1916ea2b5c5b989f500ae000c5ba800b13ea2dcc5af8ad716325444003808116762d9c582806b010a1bbc5cf88990d7a0012045d1dd16e5021e30880850fee021c04e848110f6365c31c84f909fa164493d817f01a1021e3ee86110fee4cdc7c08017010e0634002c0050ab5022604484810212080c9be8d3303b60ea4434875a81133e0407d80170fda021c871901a810f574c2da40538c221f7402988ed0c363d448b040559676021430e8b750dde2d9c04480550d0e1a140434089a5ba281c406959280ab2cec042861d0dde2d9c0448aa100aa18448a58763034606b4621840a8113022404680fb01150236240810904064df43ae81db1a65022e7c080170c121d8c3ac82090bba3cca044c611131a498c2f088ec810b1ac42f787450e06190a040c00316e62b5c0058b19000e2c140358679010a366c5cf87f71f020202041c6791b363e0407d808327e2005c32c85db17ad021658c8b7516e627d402bca7915dd01260248b048043037423680430a4a1c82007c35707be33ac90380570762131c23b811925e9002e001800f16762dd40358ad716be2dcc4fa800b16da4f9c3fc8961004200f444b842f01122bbc21f86bb010902265b98b5f16da1fe40448abd047a225c20989f508da4dcc20482c906b602ac91b8aa10116164c51d807b02ea0e8a045c7f9112e10bc4b088f101161e042818a4481171fe4056408996e62d7c5b687f912c227d40198aef087e1aec35e8085920a01666d18e29019100f635885ef0e060e8c38580168043000c5b98b5f15ae2dd4007800b010a2db2008c6b10e0616aa005c003167601ac56b8b5f16e6212c462800b0f1200843778011007a2c14024802b1e220164577817b0c3a54b45b98897085e25844fa88f1148a03e430e86ef1b46130471483130c9d01663c488c510962cec15788cd0271012641488c506ae1f646dc888504ae3b0a01ecad71e4a229c57780591205004641488c516be2dcc3fb810701e22af411e8007160a44d43f687f31faa0cb44148fef0f59002e035800315ae2dcc01e8045160a002c0bd800316be2b5c5b3803d0772000c59d806b16be2b5c4628b67007a0114582800b0dde2dcc4b089f506ae0224761818d041610dc00884cf07be2bba005c6b1001500f60018b5f16ce1d9459d806b15ae2dcc3fb880510060084377861d009202244478abd047a2dcc4fa835f15de11b4045803d01323ad4479408b918a4b741aa843508b902260018b3b0c3a01ac05d9151010f2a8402ad26f165500f6268803d24d22caa01ec8c50d0a498c308816f280a00f4793820b1f02015424f9516809318743b288ea8043000c5b9806b15ae1ac40058760801f01ac0018b7515ae2d7c5b989f50092258400793e71176021c169805b157a225c2098e5f112a022401086790d761af4478918f148a02d453982d90f3a3a7c13e40898cf2366c2b483a31d3d016e45d867900b604fc04187db0cb21e6c0a9408796da2b5c5b98085a3a62c12010c8bb0cf21ac4366829311fa1d2c356858721c6185431c95b90561003e024806b0cf2000c56b88c500fe2f3c5828103001e22ec08f88290041003e5af8bcf160a2dcc4b08b67001e2bbc44a8b7313ea1aec35e8010809301ac33c800315ae2d7c5b987f70ff22db4462807f010a22ec08f8829000e2c14010d13500420ea4ae980830fe6012496e84b90eb90216035800316e62d7c3fc8b6d00fe200c4028ad7010a021c0078aef07de2d9c5af8b7313ea3ad4008c3c506be1d940084087a82e2dca042cb5f16ce1d945b987f916da200c40289f50d7a001c582800f15de0d7c1e280118022223a03fc8c50cf21ac4366800d0eba1ab490d865a80d700a4371800316aa2d7c5b9837b003600a60018b5f00522c6456b8b7300d601c65d08b6c804703cc3a28d3322ae102c03d81b50c0e008c2c7858d104101ae014800316e62c645ba8b5515ae2d7c4fa806b19ea01a45b38b3b19ea232c58c8b7516aa2dcc69c8c471f22204493a8b05173e1fdc226406b8052232c0018b5515ae01ac5b98007160a2c645b98fdd1bbe01c203acbfb12ea2bba038c829226a1fb40dd91ab0f4101ae0018b5f16ce) (ReplayFast.packedGroup 6 0x963869030803b2ca4581924108da11ac59c86d9232e00ba007c00915aa004c0058003007e444c004800b000600fc56a83d3153e011459c866b165202a43318d6b1a5a2d945ae8765112227c45b8800f0c3a41bc94f846d111e0dd489d81af09a20074ab1400f801e000c01f846d0cc6002456a83d3153e002c0228b390cd62ca43588d6b0049009e35888a30e0620443dd40258e06512402b400f80122b5400395ac8017003c56c800b00472a8c1e98002801f002c00780e70005003e0058023001e0d0c371800b0012125400183d3153e2a644e086b7004a3bc439186db1c5639144008cd3047500961a1800b048e0f7c78784790086398c9a2400f8012003c8b1402390a6000a007c009026a002c00183d32b55002e0078ad90016004e3958002801f002c0078cd70005003e005800f0686008c00981fa804711e41f09241015e445470c827f1fe23cea009c00f068611e437183e10ad6001c57c806d0759003e0058009048a04d4001872b15a62b5456292410025002e005800d807e000a005c3e50012002c371834308f2294c006800f1e1e4cc470c95631fe2005c03088bc801f003c5b48b07167a0d8430e86ec801f00240038aff125e2bf2006c47907ca3e9a005c009026a00340058acf15a62b54007801381ae3272007c00915aa27249208bf7158900360048135050612540068b2d02364f3c03c400d96d200245b787b916ae04d48b290bf083a01e2005c009026a0e2c0908495034a002c0068007006a56b49208bad27ba1b9469c94fb09823964408802d0d66060c0c2858f1df213ac1b685e10e3d00360048135034a154c03c8201279d002e03e867102361242004c00b00120034007800b001a00fc0048c611ebd00360068009001600fc12d81050026006eaa8844f15ad004e005803f0012003412d88c5076a0834663802b0d0e0a3c78881610f8a039441a801700f618241aa83f30ec649b42f3400d8012002c0068013001f20a41cf400d803600345ba800b001200fc9b8810515ae0f3c5508b5516e60e2c821805f160a490402e8b3a801b0024005803f26e21cac567830b0016002401f93710e562b3c56c810507b6214c24a8245158a2b6c920807d057a0292004c01b0012003c56b800b001a2a841e58b19079e2af400583b5118a00fc1ab847715ae2dcc7c08007160a11b4023880b00490036007800d001600fc0048ad70046442455e80510d0e2dcca888b19000e2c1402a808b1bbe0222011c009041a008c005803f076a1a1c0268f110fc61f140b082b9011d003e00583b5001201241ec88c5007e214c1ab8477001a00ec5658a8b15b62b6456989c915a248443d38141292a3f1401386ef0df21ac45e1818d1d861c0c047826f0536003a013c66f0e52002c42580271592142c183812b1c5d0126005806901fa0f5c7af812100762b6c0068acb15a60024394803f0716212c56887a700a22b24285866b060e012437b94950515014634380510fba186c36a805280d30024462800d00762b2c56d80690db21bbc358901280d300ec569800b0012048456d800d159600fc1c58049009a2b22024c66b00910136462804c8077002400583d30e560f34011803b1539011e23681328077002c1e9872b079a008c01f8a9b0eca1ecc1e98aa3076a2314395835708ee091c798846d0fee3e040124023918a0d5c005803f05de29dc1068ceb0c121a1c5bd876324da4f62004c00d00762dd45aa8b3b00122a8456b800b16ce00fc1e58b1916e6001c03a40098242003401d8cf516762d545b38b7515ae27d45b9800b007e2d7c3b2804716561ed42858c97102201940049109157a19940038b05019a002c01f88a729f6110c011400996aa002c01f838b092a0f741418245160a380c004406580ca252a023cb5f19ea2cec5aa8b7515ae27d45b9804700d22c62023cb5516ea2dcc005803f008e091403acb05092a0e2c004861d01a900ee006803b15a6212c56d8ad115b22724058403b80161cac1e9800d00fa004c01f8075008e2a5454c8aa515462a744e08a9b0dca1d943d988a71e62110c1238e2b007501d603a8b7716d62d645978b3f000e380c0048b0880eb0f4c1c5807500fa4f3c59e8b6900922cb203ac84b000e01d45808b37164e2694004407580fa12541c58075001200d410d8b2280eb01f457c94b515ee012618382c6808f1f746e5400d801600fc006804715ae1e54005803f076a14c456b8aa1079e2af45b9800b076a00fc2988021000e0fa2023c00d0016011c0248ad315b62b644e4800b076a00fc298885300fe2b44010814507d10126006800b076a00fc023853110a6008412340478f1a00fa022c03f0e5636bc1e6400d801a2d5456b800b007e0ed40238aa1079e0f2c55e8b1900920114040804300ea020a040cb730d6e505a022c721008a25ba024cad700162a841e58b19079e2af45b9803f000e2c14236804300921c843558589262e1b3c1b64047876a3efc6bd85e1008e451c34740479f7e35ec2f084e9008e44241ca8abc808f04349208047160900360058013092a0204006808513922b6c56c8acf07860f9c2a24085801602044298013007e0ed4123807508da010c39080839f02162c79984370091003600580130106272456d8ad115b248443d38acf15a60504042800d1589021684b8eaf0589020e040800b0026)) (q (ReplayFast.packedGroup 5 0x1c56580130002214c343800915aa0834005803f076a2b443fc80151e222b243f287c502be19ac07483a51b161acc44b916b082648dc18c8016802b2b440008853041a00244e4800b007e0ed400a8ac518f64c4c186869304f24c5cab184fd0b0222c200ac00b00020ed401f8015001218ac2f286bd0d761a0c2de8a09249d005635886830dce18147c34013801600cc562800915aa27245688a3d0082362a003c037007e003c000800b0e56001c00886ef1079001e005838b000e0402007c037076a00fc006c00b000222ec45740018016003c0068ad900262a8c00583d30001004e0058009001a2dbc5ab8ad913f212540908013165a19c400e86e308f200c459e86db24b2317c7d98cb701d206f460b9331160e0054038401d801a2d5c0048b6f00262cb43e791650242002c24a8135237e02cc00e8b3d279e32dc6238c5f037e26b200ec0091bfa4904a004013801a2b640058601006d0036005800d001f00fc000400d801a0d0c0058d0d0e560002006c009026a003401b803f001e035c0098853107a002a009c00d001e035c0048ad5159e272401b83b5026a125409080131592360c62f88a70d7e1b040f281bf182e200416b4013824200340078acb01ae2b3c4e48037007e01f400481350016125415e894d1a72229c26086b31022110c2aa824523162ef4016840500c5003e01b803f00161cac019824703f6002c01b803f0e5600cc1e980090c02003409a84950026001c4e8800e8027002445a400f80fa52d40e98af6801b00341228037007e1cacab48852801b002c01b85df007d002e0078ad90046003c56c8013001e00245b7800b15b2000c0228b3d001a00fc1f28b6922262ddc784801c801b003c583800f001a2cf41f2800b041a000c01f801f1186314494783510049007e5b48b6115b20d840048b6f0aa62ddc6438b690f72053c31f88a2801b002c6d7800c801f002c001803f0042003c8898b6a801f00840058003007e2b4c39583d3153a36bc59b89ed076a003c24a8b5b0ff2009c1f7801d003e2c9c8db8072803f11b4343820d1b8202a46b588970826397c9b9801f01c1009e010802715a5008601080c10012458a010c00f000600fc005802122262d8c3dc87651e95008600780030e5600d40158021102600246d194e88043000c01f8021001500ae001802f007e002c003802a805f227c01740358016000c01f80350e560ed400ec6b11e1e007201ac6e3005f002400392d28057444c5844027800e2c0200ec5ef002f1c0c00b400f80122b54009800915aa000c1e98a9f007e003c5b2800b16ba1a1c0038b03222611b45b8806f003a35ac01786d9004d) (q (ReplayFast.packedGroup 4 0x458c003c001000b0f34001400180120004002803f001e00340038d0d157a0bd400d400780020034002803f15ae2dcc008801b000e2af2008c009000a00fc006800f076a0004106801127b61a4c186931318f64c5c13c956309f61604ae6401180022dcc0068005007e001c56b400d801e001401f91130019003e0008b5500122db45b98b5f001e3944371400f8002001401f801116ea003c67a801300362af4019804f1609004e000800f16762dd40048b5f000a00fc0088b55076a2b5c24a8121002634e440880150fca4f6c3d1846d18f60c3479d85272ac500561c589f516e60a0c03283dc80270004002803f002200241da889b27b64c4c63d830d04f201dcab1400f80020044002803f0026006c007401380220024002803f000237f492093da802300045aa8b73001a1b8c0048066800b01ac72d8004801f177c55e4005801e00045b9800916da0014272802916ea003456b84ab0aaa2bbc5af91d3160a1fe402d8b3b087e1af435d89f516e6139c02c400f80022dcc0048b6d0052003456b8b5f23a600f4582400d8002002e00493e6800f00cc3b04001800e000491c800a800f00040058009000e2b645b78b77006e0ed401f86010e5600345968b3d16c246dc06f8010800f002c01b803f000e2b6c39580330095001e01b803f001e) (ReplayFast.packedGroup 2 0x300122db40008b1915ae00345b94003800a0024000800715b200e45638ad515b6000c1da803f00323d7c1ec91b91bfa2b24565866b078e1b643778ad10d6253345628f0f0c0d001600580c1000a00245b68b7300022c64006cba116bd0016000800b000a0302005c00b0012))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2312865 : (runProg 6 (evenMask 217) (s2312865,get4 s2312865 0) p2312865).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h42 h58 h59 h61 h64 h106 h117 h122 h188
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2312865 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2768,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z771,Z3939,Z771,Z771⟩,(R (R Z1454 u61 61) u157 157),Z2038⟩,⟨⟨(R u7 Z287 7),Z2908,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z950,(R Z4011 u126 126),Z950,Z950⟩,Z1572,Z2256⟩,⟨⟨Z500,Z3386,Z500,Z500⟩,⟨Z1110,Z4084,Z1110,Z1110⟩,Z1746,Z2411⟩,⟨⟨Z619,Z3690,Z619,Z619⟩,(R (R Z1291 u58 58) u154 154),Z1879,(R (R Z2563 u58 58) u178 178)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z2828 u53 53),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z804 1),Z3955,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1491,(R u57 Z2080 57)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3231,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z984,(R Z4029 u124 124),Z984,Z984⟩,(R (R Z1610 u64 64) u160 160),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z527,Z3470,Z527,Z527⟩,⟨(R u71 Z1150 71),Z4104,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1778,Z2431⟩,⟨⟨(R u6 Z653 6),Z3818,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1348 u59 59) u155 155),(R u6 Z1923 6),Z2639⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u117 Z2846 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z866,(R Z3975 u126 126),Z866,Z866⟩,(R (R Z1533 u90 90) u126 126),Z2183⟩,⟨⟨(R u1 Z382 1),Z3299,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4047,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1632,Z2345⟩,⟨⟨Z555,Z3545,Z555,Z555⟩,⟨Z1187,Z4132,Z1187,Z1187⟩,Z1812,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R u7 Z695 7),Z3903,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1381,(R u7 Z1965 7),Z2657⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2887,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z919,Z3991,Z919,Z919⟩,Z1552,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u106 Z451 106),Z3327,(R u106 Z451 106),(R u106 Z451 106)⟩,⟨(R u6 Z1071 6),Z4065,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1659 1),Z2386⟩,⟨⟨Z579,Z3613,Z579,Z579⟩,⟨(R u57 Z1223 57),(R (R Z4151 u114 114) u126 126),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1838,Z2486⟩,⟨⟨(R u71 Z732 71),Z3921,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1407,(R u71 Z2002 71),(R (R Z2695 u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z2777 u53 53),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z778,Z3943,Z778,Z778⟩,(R (R Z1476 u89 89) u125 125),Z2045⟩,⟨⟨(R u7 Z296 7),(R u57 Z2926 57),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z957,Z4015,Z957,Z957⟩,Z1578,(R u106 Z2264 106)⟩,⟨⟨Z506,Z3413,Z506,Z506⟩,⟨(R u7 Z1120 7),Z4089,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1752,Z2415⟩,⟨⟨(R Z628 u69 69),Z3706,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1295 u58 58) u154 154),Z1889,Z2594⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u117 Z2833 117),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u65 Z821 65),Z3961,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1496,(R u122 (R u106 Z2155 106) 122)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z993,Z4033,Z993,Z993⟩,Z1617,Z2317⟩,⟨⟨Z532,Z3489,Z532,Z532⟩,⟨(R u71 Z1156 71),Z4109,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1786,Z2435⟩,⟨⟨(R u70 Z668 70),Z3825,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1365,(R u70 Z1938 70),(R (R Z2644 u113 113) u123 123)⟩⟩,⟨⟨⟨Z141,Z2857,Z141,Z141⟩,⟨(R (R Z895 u90 90) u114 114),Z3979,(R (R Z895 u90 90) u114 114),(R (R Z895 u90 90) u114 114)⟩,Z1537,(R (R Z2193 u59 59) u171 171)⟩,⟨⟨(R Z391 u137 137),(R (R Z3312 u124 124) u126 126),(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u117 Z1039 117),(R Z4051 u90 90),(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1636,(R u106 Z2356 106)⟩,⟨⟨Z560,Z3560,Z560,Z560⟩,⟨Z1193,(R Z4137 u124 124),Z1193,Z1193⟩,(R Z1821 u164 164),Z2468⟩,⟨⟨(R u7 Z703 7),(R Z3907 u90 90),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1386,(R u7 Z1974 7),Z2661⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2893,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z925,Z3997,Z925,Z925⟩,Z1559,Z2230⟩,⟨⟨Z474,Z3353,Z474,Z474⟩,⟨(R u6 Z1077 6),(R Z4070 u114 114),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1679 65),Z2390⟩,⟨⟨Z596,Z3637,Z596,Z596⟩,⟨(R u57 Z1231 57),(R Z4156 u126 126),(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1844,(R u57 Z2497 57)⟩,⟨⟨Z746,(R Z3925 u114 114),Z746,Z746⟩,(R (R Z1424 u90 90) u124 124),Z2011,(R u117 Z2736 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2806,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z787,(R Z3947 u90 90),Z787,Z787⟩,(R (R Z1480 u89 89) u125 125),Z2054⟩,⟨⟨(R u71 Z302 71),Z3072,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z973 u148 148),Z4019,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1585,Z2277⟩,⟨⟨Z513,Z3424,Z513,Z513⟩,⟨(R u7 Z1127 7),Z4094,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1763,Z2420⟩,⟨⟨(R u6 Z638 6),Z3746,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1333,(R Z1900 u69 69),Z2613⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2837,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z845,(R Z3965 u114 114),Z845,Z845⟩,Z1502,(R u122 (R u106 Z2160 106) 122)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3257,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z999,Z4038,Z999,Z999⟩,Z1622,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z538,Z3500,Z538,Z538⟩,⟨Z1170,Z4123,Z1170,Z1170⟩,Z1796,Z2444⟩,⟨⟨(R u70 Z676 70),Z3895,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1373 u123 123),(R u70 Z1946 70),Z2648⟩⟩,⟨⟨⟨Z164,Z2863,Z164,Z164⟩,⟨Z900,(R Z3983 u90 90),Z900,Z900⟩,Z1541,Z2201⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3317,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u117 Z1048 117),(R (R Z4056 u90 90) u114 114),(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1640,(R u106 Z2362 106)⟩,⟨⟨Z566,Z3599,Z566,Z566⟩,⟨Z1200,Z4141,Z1200,Z1200⟩,(R Z1825 u164 164),Z2475⟩,⟨⟨(R u71 Z717 71),Z3911,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1390,(R Z1979 u167 167),Z2665⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2899,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z931,(R Z4001 u114 114),Z931,Z931⟩,Z1563,Z2240⟩,⟨⟨Z481,Z3373,Z481,Z481⟩,⟨(R u70 Z1093 70),(R Z4075 u126 126),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1699,Z2395⟩,⟨⟨(R Z604 u5 5),Z3645,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1237,Z4164,Z1237,Z1237⟩,Z1849,Z2542⟩,⟨⟨Z755,Z3931,Z755,Z755⟩,Z1430,Z2019,(R (R u117 Z2750 117) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2814,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z795 1),Z3951,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1486,Z2062⟩,⟨⟨(R u71 Z310 71),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z979,Z4024,Z979,Z979⟩,Z1590,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z522,Z3443,Z522,Z522⟩,⟨(R u71 Z1142 71),(R Z4099 u124 124),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1773,Z2425⟩,⟨⟨(R u6 Z647 6),Z3769,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1344 u59 59) u155 155),(R u6 Z1915 6),(R (R Z2619 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2841,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z856,Z3971,Z856,Z856⟩,(R Z1528 u90 90),(R u106 (R Z2165 u105 105) 106)⟩,⟨⟨(R u1 Z373 1),(R Z3261 u125 125),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1003,Z4042,Z1003,Z1003⟩,Z1627,Z2333⟩,⟨⟨(R Z551 u140 140),Z3517,(R Z551 u140 140),(R Z551 u140 140)⟩,⟨Z1178,Z4128,Z1178,Z1178⟩,Z1800,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z686,Z3899,Z686,Z686⟩,Z1377,(R u70 Z1951 70),Z2652⟩⟩,⟨⟨⟨Z190,(R (R Z2881 u64 64) u184 184),Z190,Z190⟩,⟨Z907,Z3987,Z907,Z907⟩,Z1546,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨Z433,Z3321,Z433,Z433⟩,⟨(R u6 Z1063 6),(R (R Z4061 u90 90) u126 126),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1650 1),Z2382⟩,⟨⟨Z575,Z3608,Z575,Z575⟩,⟨Z1210,Z4146,Z1210,Z1210⟩,Z1831,Z2482⟩,⟨⟨(R u71 Z726 71),Z3915,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1394,(R u71 Z1994 71),Z2680⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2903,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z939,Z4007,Z939,Z939⟩,Z1567,(R u106 Z2250 106)⟩,⟨⟨Z490,Z3380,Z490,Z490⟩,⟨(R u70 Z1100 70),Z4080,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u106 Z1721 106),Z2401⟩,⟨⟨Z612,Z3665,Z612,Z612⟩,Z1277,Z1857,Z2551⟩,⟨⟨Z763,(R Z3935 u126 126),Z763,Z763⟩,(R (R Z1450 u61 61) u157 157),Z2028,Z2764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2770,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z772,Z3940,Z772,Z772⟩,Z1456,Z2039⟩,⟨⟨(R u7 Z292 7),Z2909,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z951,(R Z4012 u126 126),Z951,Z951⟩,Z1573,Z2258⟩,⟨⟨Z501,Z3388,Z501,Z501⟩,⟨(R u7 Z1113 7),Z4086,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1748,Z2412⟩,⟨⟨Z622,Z3696,Z622,Z622⟩,(R (R Z1292 u58 58) u154 154),(R u117 Z1881 117),(R (R Z2565 u58 58) u178 178)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z2829 u53 53),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u1 Z806 1),Z3956,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1492,(R u57 Z2081 57)⟩,⟨⟨Z315,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z315,Z315⟩,⟨Z986,(R Z4030 u126 126),Z986,Z986⟩,(R (R Z1612 u64 64) u160 160),Z2304⟩,⟨⟨Z528,Z3471,Z528,Z528⟩,⟨(R u71 Z1152 71),Z4105,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1780,Z2432⟩,⟨⟨(R u70 Z661 70),Z3820,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1353,(R u6 Z1924 6),(R (R Z2641 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u117 Z2847 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z868,(R Z3976 u126 126),Z868,Z868⟩,Z1534,Z2185⟩,⟨⟨(R u1 Z383 1),Z3300,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1032,(R Z4048 u90 90),Z1032,Z1032⟩,Z1633,(R Z2351 u42 42)⟩,⟨⟨Z556,Z3546,Z556,Z556⟩,⟨Z1189,(R Z4133 u114 114),Z1189,Z1189⟩,Z1814,Z2464⟩,⟨⟨(R u7 Z697 7),Z3904,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1382,(R u7 Z1967 7),Z2658⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2888,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z921,Z3992,Z921,Z921⟩,Z1553,Z2223⟩,⟨⟨(R u106 Z454 106),Z3328,(R u106 Z454 106),(R u106 Z454 106)⟩,⟨(R u6 Z1073 6),Z4067,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1661 u161 161),Z2387⟩,⟨⟨Z580,Z3632,Z580,Z580⟩,⟨(R u57 Z1225 57),(R Z4152 u114 114),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1839,Z2487⟩,⟨⟨Z735,Z3922,Z735,Z735⟩,Z1409,(R u71 Z2003 71),(R (R Z2697 u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u117 Z2782 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z781,Z3944,Z781,Z781⟩,(R (R Z1477 u89 89) u125 125),Z2048⟩,⟨⟨(R u7 Z297 7),(R u57 Z2927 57),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z958,(R Z4016 u90 90),Z958,Z958⟩,Z1579,Z2267⟩,⟨⟨Z507,Z3415,Z507,Z507⟩,⟨(R u7 Z1122 7),Z4090,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1754,Z2416⟩,⟨⟨(R Z630 u69 69),Z3742,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1322,(R u117 Z1890 117),Z2598⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u117 Z2834 117),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u65 Z824 65),Z3962,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1497,(R u106 Z2156 106)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3245,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z995,Z4034,Z995,Z995⟩,Z1619,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z535,Z3491,Z535,Z535⟩,⟨Z1158,(R Z4110 u124 124),Z1158,Z1158⟩,Z1789,Z2436⟩,⟨⟨(R u70 Z670 70),Z3854,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1370 u89 89) u123 123),(R u70 Z1940 70),(R Z2645 u123 123)⟩⟩,⟨⟨⟨Z161,Z2859,Z161,Z161⟩,⟨(R (R Z896 u90 90) u114 114),Z3980,(R (R Z896 u90 90) u114 114),(R (R Z896 u90 90) u114 114)⟩,Z1538,(R (R Z2194 u59 59) u171 171)⟩,⟨⟨(R u65 Z396 65),(R (R Z3313 u124 124) u126 126),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1041,(R Z4053 u90 90),Z1041,Z1041⟩,Z1637,Z2357⟩,⟨⟨Z563,Z3582,Z563,Z563⟩,⟨Z1194,(R Z4138 u126 126),Z1194,Z1194⟩,(R Z1822 u164 164),Z2469⟩,⟨⟨(R u7 Z704 7),(R Z3908 u90 90),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1387,(R u7 Z1976 7),Z2662⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2895,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z926,Z3998,Z926,Z926⟩,Z1560,Z2231⟩,⟨⟨Z477,Z3355,Z477,Z477⟩,⟨(R u70 Z1086 70),Z4071,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R (R Z1687 u105 105) u113 113),Z2392⟩,⟨⟨Z599,Z3641,Z599,Z599⟩,⟨(R u57 Z1232 57),Z4157,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1846,(R u57 Z2502 57)⟩,⟨⟨Z749,(R Z3926 u114 114),Z749,Z749⟩,(R (R Z1425 u90 90) u124 124),Z2013,(R u117 Z2742 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2811,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z789,(R Z3948 u90 90),Z789,Z789⟩,Z1481,Z2059⟩,⟨⟨(R u71 Z303 71),Z3178,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z975 u148 148),Z4020,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1586,Z2280⟩,⟨⟨Z516,Z3425,Z516,Z516⟩,⟨(R u7 Z1129 7),(R Z4095 u114 114),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1768,Z2421⟩,⟨⟨(R u6 Z641 6),Z3749,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1334,Z1905,(R (R Z2615 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2838,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z847,(R Z3966 u114 114),Z847,Z847⟩,Z1505,(R u106 Z2161 106)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z3258 u123 123) u125 125),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1000,Z4039,Z1000,Z1000⟩,Z1623,Z2329⟩,⟨⟨Z543,Z3501,Z543,Z543⟩,⟨Z1172,Z4124,Z1172,Z1172⟩,Z1797,Z2446⟩,⟨⟨(R u70 Z677 70),Z3896,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1374 u89 89) u123 123),(R u70 Z1947 70),Z2649⟩⟩,⟨⟨⟨Z187,Z2865,Z187,Z187⟩,⟨Z902,(R Z3984 u90 90),Z902,Z902⟩,Z1543,Z2203⟩,⟨⟨Z421,Z3318,Z421,Z421⟩,⟨(R Z1051 u69 69),(R Z4057 u90 90),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1644 1),(R u106 Z2366 106)⟩,⟨⟨Z567,Z3602,Z567,Z567⟩,⟨Z1202,Z4143,Z1202,Z1202⟩,Z1826,Z2476⟩,⟨⟨(R u71 Z720 71),Z3912,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1391,(R u71 Z1988 71),Z2666⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2900,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z933,(R Z4002 u114 114),Z933,Z933⟩,Z1564,Z2241⟩,⟨⟨Z484,Z3375,Z484,Z484⟩,⟨(R u70 Z1095 70),Z4076,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1705,Z2396⟩,⟨⟨Z607,Z3651,Z607,Z607⟩,⟨Z1270,(R (R Z4165 u124 124) u126 126),Z1270,Z1270⟩,Z1850,Z2545⟩,⟨⟨Z758,Z3932,Z758,Z758⟩,Z1431,Z2022,(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2815,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z798 1),Z3952,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1487,Z2063⟩,⟨⟨(R u71 Z311 71),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z981,(R Z4025 u114 114),Z981,Z981⟩,Z1593,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z524,Z3445,Z524,Z524⟩,⟨(R u71 Z1144 71),(R Z4100 u126 126),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1774,Z2427⟩,⟨⟨(R u6 Z648 6),Z3811,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1345 u59 59) u155 155),(R u6 Z1918 6),Z2626⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u117 Z2843 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z858,Z3972,Z858,Z858⟩,(R (R Z1529 u90 90) u126 126),Z2170⟩,⟨⟨(R u1 Z376 1),(R Z3262 u123 123),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1004,Z4044,Z1004,Z1004⟩,Z1628,Z2337⟩,⟨⟨(R Z552 u140 140),Z3519,(R Z552 u140 140),(R Z552 u140 140)⟩,⟨Z1181,(R Z4129 u124 124),Z1181,Z1181⟩,Z1801,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R u7 Z688 7),Z3900,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1378,Z1952,Z2653⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z2883 u64 64) u184 184),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z911,Z3988,Z911,Z911⟩,Z1547,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R Z443 u42 42),Z3322,(R Z443 u42 42),(R Z443 u42 42)⟩,⟨(R u6 Z1065 6),(R Z4062 u90 90),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1653 1),Z2383⟩,⟨⟨Z576,Z3609,Z576,Z576⟩,⟨Z1212,(R Z4147 u114 114),Z1212,Z1212⟩,Z1833,Z2483⟩,⟨⟨(R u71 Z727 71),Z3916,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1395,(R u71 Z1997 71),Z2683⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2905,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z942,Z4008,Z942,Z942⟩,Z1569,(R u106 Z2251 106)⟩,⟨⟨Z493,Z3382,Z493,Z493⟩,⟨(R u70 Z1102 70),Z4081,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u106 Z1724 106),Z2404⟩,⟨⟨Z613,Z3666,Z613,Z613⟩,Z1280,Z1863,Z2554⟩,⟨⟨Z766,(R Z3936 u126 126),Z766,Z766⟩,(R (R Z1451 u61 61) u157 157),Z2033,Z2765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2771,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z775,Z3941,Z775,Z775⟩,Z1462,Z2042⟩,⟨⟨(R u7 Z294 7),Z2910,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z952,Z4013,Z952,Z952⟩,Z1575,(R u106 Z2260 106)⟩,⟨⟨Z503,Z3390,Z503,Z503⟩,⟨(R u7 Z1116 7),(R Z4087 u124 124),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1749,Z2413⟩,⟨⟨Z625,Z3697,Z625,Z625⟩,(R (R Z1293 u58 58) u154 154),(R u117 Z1884 117),(R (R Z2566 u58 58) u178 178)⟩⟩,⟨⟨⟨Z35,(R Z2830 u53 53),Z35,Z35⟩,⟨(R u1 Z808 1),Z3959,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1493,(R u57 Z2083 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z987,Z4031,Z987,Z987⟩,(R (R Z1613 u64 64) u160 160),Z2306⟩,⟨⟨Z529,Z3472,Z529,Z529⟩,⟨(R u71 Z1153 71),(R Z4106 u114 114),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1783,Z2433⟩,⟨⟨(R u70 Z664 70),Z3823,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1354,(R u6 Z1925 6),(R (R Z2642 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2849,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z870,Z3977,Z870,Z870⟩,Z1535,Z2188⟩,⟨⟨(R u1 Z385 1),Z3310,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u117 Z1034 117),(R Z4049 u90 90),(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1634,(R Z2354 u42 42)⟩,⟨⟨Z558,Z3547,Z558,Z558⟩,⟨Z1190,Z4134,Z1190,Z1190⟩,Z1817,Z2466⟩,⟨⟨(R u7 Z700 7),Z3905,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1384,(R u7 Z1968 7),Z2659⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2890,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z923,Z3995,Z923,Z923⟩,Z1555,Z2228⟩,⟨⟨(R u106 Z460 106),Z3351,(R u106 Z460 106),(R u106 Z460 106)⟩,⟨(R u6 Z1074 6),Z4068,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1670 65),Z2388⟩,⟨⟨Z586,Z3633,Z586,Z586⟩,⟨(R u57 Z1226 57),Z4154,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1841,(R u57 Z2490 57)⟩,⟨⟨Z739,Z3923,Z739,Z739⟩,Z1418,(R u71 Z2004 71),(R (R Z2699 u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u117 Z2783 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z784,Z3945,Z784,Z784⟩,(R Z1478 u125 125),Z2049⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u57 Z2928 57),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z963,Z4017,Z963,Z963⟩,Z1581,(R Z2274 u124 124)⟩,⟨⟨Z510,Z3417,Z510,Z510⟩,⟨(R u7 Z1124 7),Z4092,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1758,Z2418⟩,⟨⟨Z633,Z3743,Z633,Z633⟩,Z1327,(R u117 Z1892 117),Z2606⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u117 Z2835 117),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u65 Z830 65),Z3963,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1499,(R u122 (R u106 Z2157 106) 122)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3246,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z996,Z4035,Z996,Z996⟩,Z1620,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z536,Z3495,Z536,Z536⟩,⟨Z1163,(R Z4111 u126 126),Z1163,Z1163⟩,Z1794,Z2437⟩,⟨⟨(R u70 Z673 70),Z3866,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1371 u89 89) u123 123),(R u70 Z1941 70),(R (R Z2646 u113 113) u123 123)⟩⟩,⟨⟨⟨Z162,Z2860,Z162,Z162⟩,⟨(R (R Z897 u90 90) u114 114),Z3981,(R (R Z897 u90 90) u114 114),(R (R Z897 u90 90) u114 114)⟩,Z1539,(R (R Z2195 u59 59) u171 171)⟩,⟨⟨(R u65 Z399 65),(R Z3315 u124 124),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u117 Z1043 117),(R Z4054 u90 90),(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1638,Z2359⟩,⟨⟨Z564,Z3585,Z564,Z564⟩,⟨Z1196,Z4139,Z1196,Z1196⟩,(R Z1823 u164 164),Z2470⟩,⟨⟨(R u7 Z706 7),Z3909,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1388,(R u7 Z1977 7),Z2663⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2896,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z928,Z3999,Z928,Z928⟩,Z1561,Z2232⟩,⟨⟨Z478,Z3359,Z478,Z478⟩,⟨(R u70 Z1089 70),Z4073,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1693,Z2393⟩,⟨⟨(R Z601 u5 5),Z3642,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1234 57),(R Z4162 u124 124),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1847,(R u57 Z2503 57)⟩,⟨⟨Z751,Z3927,Z751,Z751⟩,(R (R Z1427 u90 90) u124 124),Z2016,(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2812,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z790,Z3949,Z790,Z790⟩,Z1482,Z2060⟩,⟨⟨(R u71 Z308 71),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z976 u148 148),Z4022,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1587,Z2283⟩,⟨⟨Z519,Z3427,Z519,Z519⟩,⟨(R u7 Z1130 7),Z4096,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1769,Z2422⟩,⟨⟨(R u6 Z642 6),Z3756,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1336,(R u6 Z1912 6),(R (R Z2616 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2839,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z849,Z3967,Z849,Z849⟩,Z1509,(R u122 (R u106 Z2162 106) 122)⟩,⟨⟨Z368,(R (R Z3259 u123 123) u125 125),Z368,Z368⟩,⟨Z1001,Z4040,Z1001,Z1001⟩,Z1624,Z2331⟩,⟨⟨Z544,Z3505,Z544,Z544⟩,⟨Z1174,(R Z4125 u114 114),Z1174,Z1174⟩,Z1798,Z2448⟩,⟨⟨(R u70 Z679 70),Z3897,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1375,(R u70 Z1949 70),Z2650⟩⟩,⟨⟨⟨Z188,Z2869,Z188,Z188⟩,⟨Z903,Z3985,Z903,Z903⟩,Z1544,Z2205⟩,⟨⟨Z424,Z3319,Z424,Z424⟩,⟨Z1057,(R Z4059 u90 90),Z1057,Z1057⟩,(R u1 Z1647 1),(R u106 Z2368 106)⟩,⟨⟨Z569,Z3603,Z569,Z569⟩,⟨Z1204,(R Z4144 u124 124),Z1204,Z1204⟩,Z1828,Z2479⟩,⟨⟨(R u71 Z721 71),Z3913,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1392,(R u71 Z1991 71),Z2667⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2901,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z935,Z4003,Z935,Z935⟩,Z1565,Z2242⟩,⟨⟨Z486,Z3376,Z486,Z486⟩,⟨(R u70 Z1097 70),Z4077,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1715 u42 42),Z2398⟩,⟨⟨Z609,Z3661,Z609,Z609⟩,⟨Z1271,(R Z4166 u124 124),Z1271,Z1271⟩,Z1851,Z2547⟩,⟨⟨Z760,(R Z3933 u124 124),Z760,Z760⟩,Z1434,Z2023,(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2823,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z800 1),Z3953,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1488,(R u57 Z2076 57)⟩,⟨⟨(R u71 Z312 71),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z982,Z4026,Z982,Z982⟩,Z1595,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z525,Z3446,Z525,Z525⟩,⟨(R u71 Z1146 71),Z4101,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1775,Z2429⟩,⟨⟨(R u6 Z650 6),Z3816,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1346 u59 59) u155 155),(R u6 Z1920 6),Z2627⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u117 Z2844 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z860,(R Z3973 u124 124),Z860,Z860⟩,(R (R Z1530 u90 90) u126 126),Z2179⟩,⟨⟨(R u1 Z377 1),(R (R Z3263 u123 123) u125 125),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1005,(R Z4045 u124 124),Z1005,Z1005⟩,Z1629,Z2339⟩,⟨⟨(R Z553 u140 140),Z3521,(R Z553 u140 140),(R Z553 u140 140)⟩,⟨Z1184,(R Z4130 u126 126),Z1184,Z1184⟩,Z1803,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u7 Z691 7),Z3901,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1379,Z1958,Z2655⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z2884 u64 64) u184 184),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z913,Z3989,Z913,Z913⟩,Z1549,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R Z446 u42 42),Z3323,(R Z446 u42 42),(R Z446 u42 42)⟩,⟨(R u6 Z1067 6),Z4063,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1655 1),Z2384⟩,⟨⟨Z577,Z3610,Z577,Z577⟩,⟨Z1213,(R Z4149 u114 114),Z1213,Z1213⟩,Z1835,Z2484⟩,⟨⟨(R u71 Z729 71),Z3919,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1400,(R u71 Z1999 71),Z2692⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2906,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z945,(R Z4009 u124 124),Z945,Z945⟩,Z1570,(R u106 Z2253 106)⟩,⟨⟨Z495,Z3384,Z495,Z495⟩,⟨(R u70 Z1103 70),Z4082,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u106 Z1730 106),Z2409⟩,⟨⟨Z616,Z3670,Z616,Z616⟩,Z1281,(R (R Z1875 u5 5) u53 53),Z2560⟩,⟨⟨Z768,Z3937,Z768,Z768⟩,(R (R Z1452 u61 61) u157 157),Z2034,Z2766⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z2776 u53 53),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z777,Z3942,Z777,Z777⟩,Z1468,Z2043⟩,⟨⟨(R u7 Z295 7),Z2911,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z954,Z4014,Z954,Z954⟩,Z1576,(R u106 Z2262 106)⟩,⟨⟨Z504,Z3412,Z504,Z504⟩,⟨(R u7 Z1118 7),(R Z4088 u126 126),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1751,Z2414⟩,⟨⟨(R Z627 u69 69),Z3703,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1294 u58 58) u154 154),(R u117 Z1886 117),(R (R Z2567 u58 58) u178 178)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z2832 u53 53),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z814 u145 145),Z3960,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1494,(R Z2086 u42 42)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z992,(R Z4032 u90 90),Z992,Z992⟩,Z1615,Z2311⟩,⟨⟨Z530,Z3488,Z530,Z530⟩,⟨(R u71 Z1155 71),Z4107,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1784,Z2434⟩,⟨⟨(R u70 Z667 70),Z3824,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1356,(R u70 Z1935 70),(R Z2643 u113 113)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2850,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z872,Z3978,Z872,Z872⟩,Z1536,(R (R Z2191 u59 59) u171 171)⟩,⟨⟨(R u1 Z386 1),(R (R Z3311 u124 124) u126 126),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u117 Z1037 117),(R Z4050 u90 90),(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1635,(R Z2355 u42 42)⟩,⟨⟨Z559,Z3550,Z559,Z559⟩,⟨Z1191,Z4136,Z1191,Z1191⟩,(R Z1820 u164 164),Z2467⟩,⟨⟨(R u7 Z701 7),Z3906,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1385,(R u7 Z1971 7),Z2660⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2891,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z924,Z3996,Z924,Z924⟩,Z1558,Z2229⟩,⟨⟨(R Z468 u90 90),Z3352,(R Z468 u90 90),(R Z468 u90 90)⟩,⟨(R u6 Z1076 6),Z4069,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1673 65),Z2389⟩,⟨⟨Z590,Z3635,Z590,Z590⟩,⟨(R u57 Z1229 57),(R Z4155 u124 124),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1842,(R u57 Z2496 57)⟩,⟨⟨Z745,Z3924,Z745,Z745⟩,(R (R Z1423 u90 90) u124 124),Z2005,(R u117 Z2729 117)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z2805 u114 114) u126 126),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z786,Z3946,Z786,Z786⟩,(R (R Z1479 u89 89) u125 125),Z2051⟩,⟨⟨(R u71 Z301 71),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z972 u148 148),Z4018,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1584,Z2276⟩,⟨⟨Z512,Z3422,Z512,Z512⟩,⟨(R u7 Z1126 7),Z4093,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1760,Z2419⟩,⟨⟨(R u6 Z635 6),Z3745,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1328,(R u117 Z1895 117),Z2610⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u117 Z2836 117),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R Z840 u89 89) u113 113),Z3964,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1500,(R u122 (R u106 Z2159 106) 122)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3247,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z998,Z4036,Z998,Z998⟩,Z1621,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z537,Z3498,Z537,Z537⟩,⟨Z1168,Z4112,Z1168,Z1168⟩,Z1795,Z2439⟩,⟨⟨(R u70 Z674 70),Z3868,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1372 u89 89) u123 123),(R u70 Z1944 70),Z2647⟩⟩,⟨⟨⟨Z163,Z2862,Z163,Z163⟩,⟨Z898,Z3982,Z898,Z898⟩,Z1540,(R (R Z2196 u59 59) u171 171)⟩,⟨⟨(R u65 Z405 65),(R (R Z3316 u124 124) u126 126),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u117 Z1045 117),(R Z4055 u90 90),(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1639,(R u106 Z2360 106)⟩,⟨⟨Z565,Z3598,Z565,Z565⟩,⟨Z1198,(R Z4140 u114 114),Z1198,Z1198⟩,(R Z1824 u164 164),Z2471⟩,⟨⟨(R u71 Z714 71),Z3910,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1389,(R u7 Z1978 7),Z2664⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2897,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z929,Z4000,Z929,Z929⟩,Z1562,Z2233⟩,⟨⟨Z480,Z3372,Z480,Z480⟩,⟨(R u70 Z1091 70),(R Z4074 u124 124),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1696,Z2394⟩,⟨⟨(R Z602 u5 5),Z3644,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 Z1235 57),(R Z4163 u126 126),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1848,(R Z2511 u53 53)⟩,⟨⟨Z752,Z3928,Z752,Z752⟩,Z1428,Z2017,(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2813,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z792,Z3950,Z792,Z792⟩,Z1485,Z2061⟩,⟨⟨(R u71 Z309 71),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z977 u148 148),Z4023,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1589,Z2289⟩,⟨⟨Z521,Z3441,Z521,Z521⟩,⟨(R u71 Z1139 71),Z4098,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1772,Z2424⟩,⟨⟨(R u6 Z644 6),Z3757,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1339,(R u6 Z1914 6),(R (R Z2618 u59 59) u179 179)⟩⟩,⟨⟨⟨Z88,Z2840,Z88,Z88⟩,⟨Z854,Z3968,Z854,Z854⟩,Z1510,(R u122 (R u106 Z2163 106) 122)⟩,⟨⟨(R u1 Z370 1),(R (R Z3260 u123 123) u125 125),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1002,(R Z4041 u114 114),Z1002,Z1002⟩,Z1626,Z2332⟩,⟨⟨(R Z550 u140 140),Z3506,(R Z550 u140 140),(R Z550 u140 140)⟩,⟨Z1176,Z4126,Z1176,Z1176⟩,Z1799,Z2450⟩,⟨⟨Z682,Z3898,Z682,Z682⟩,Z1376,(R u70 Z1950 70),Z2651⟩⟩,⟨⟨⟨Z189,(R (R Z2880 u64 64) u184 184),Z189,Z189⟩,⟨Z905,Z3986,Z905,Z905⟩,Z1545,Z2214⟩,⟨⟨Z427,Z3320,Z427,Z427⟩,⟨(R u6 Z1060 6),(R (R Z4060 u90 90) u124 124),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1649 1),(R Z2379 u126 126)⟩,⟨⟨Z574,Z3606,Z574,Z574⟩,⟨Z1207,(R Z4145 u126 126),Z1207,Z1207⟩,Z1830,Z2480⟩,⟨⟨(R u71 Z723 71),Z3914,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1393,(R u71 Z1993 71),Z2679⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2902,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z937,Z4004,Z937,Z937⟩,Z1566,Z2243⟩,⟨⟨Z487,Z3378,Z487,Z487⟩,⟨(R u70 Z1099 70),Z4078,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1718 u42 42),Z2399⟩,⟨⟨Z610,Z3663,Z610,Z610⟩,⟨Z1274,(R Z4167 u126 126),Z1274,Z1274⟩,Z1852,Z2548⟩,⟨⟨Z761,(R Z3934 u124 124),Z761,Z761⟩,(R Z1449 u157 157),Z2025,Z2753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2824,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z802 1),Z3954,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1490,(R u57 Z2078 57)⟩,⟨⟨(R u71 Z313 71),Z3211,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z983,Z4028,Z983,Z983⟩,(R (R Z1609 u64 64) u160 160),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z526,Z3469,Z526,Z526⟩,⟨(R u71 Z1148 71),Z4103,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1777,Z2430⟩,⟨⟨(R u6 Z651 6),Z3817,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1347 u59 59) u155 155),(R u6 Z1921 6),Z2630⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u117 Z2845 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z863,(R Z3974 u124 124),Z863,Z863⟩,(R (R Z1532 u90 90) u126 126),Z2181⟩,⟨⟨(R u1 Z379 1),Z3298,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R (R Z1027 u5 5) u53 53),(R Z4046 u126 126),(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1631,Z2343⟩,⟨⟨Z554,Z3524,Z554,Z554⟩,⟨Z1186,Z4131,Z1186,Z1186⟩,Z1806,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u7 Z694 7),Z3902,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1380,(R u7 Z1962 7),Z2656⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z2885 u64 64) u184 184),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z916,Z3990,Z916,Z916⟩,Z1550,(R Z2221 u123 123)⟩,⟨⟨(R Z447 u42 42),Z3325,(R Z447 u42 42),(R Z447 u42 42)⟩,⟨(R u6 Z1069 6),Z4064,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1656 1),Z2385⟩,⟨⟨Z578,Z3611,Z578,Z578⟩,⟨(R u57 Z1220 57),(R (R Z4150 u114 114) u124 124),(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1837,Z2485⟩,⟨⟨(R u71 Z730 71),Z3920,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1406,(R u71 Z2000 71),(R (R Z2694 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2907,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z947,(R Z4010 u124 124),Z947,Z947⟩,Z1571,Z2254⟩,⟨⟨Z496,Z3385,Z496,Z496⟩,⟨Z1105,(R Z4083 u114 114),Z1105,Z1105⟩,(R Z1742 u114 114),Z2410⟩,⟨⟨Z618,Z3689,Z618,Z618⟩,Z1286,(R (R Z1876 u5 5) u53 53),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z769,Z3938,Z769,Z769⟩,(R (R Z1453 u61 61) u157 157),Z2035,Z2767⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2312865 ok2312865)
