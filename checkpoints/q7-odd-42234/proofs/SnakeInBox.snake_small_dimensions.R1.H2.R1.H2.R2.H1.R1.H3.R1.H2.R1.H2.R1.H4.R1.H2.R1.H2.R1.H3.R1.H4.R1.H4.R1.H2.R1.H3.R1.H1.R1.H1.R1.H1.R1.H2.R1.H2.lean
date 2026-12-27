import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2449879 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1925339) (lf 286739) (lf 286739)) (node (lf 100616656707747) (lf 13422362641) (lf 100616656707747) (lf 100616656707747)) (lf 6644359235) (lf 121510733455565)) (node (node (lf 5570224147) (lf 3162383) (lf 5570224147) (lf 5570224147)) (node (lf 15906218149) (lf 126456051843126) (lf 15906218149) (lf 15906218149)) (lf 12101460473106039095304) (lf 9445746397716005126304)) (node (node (lf 14563877013) (lf 3408193) (lf 14563877013) (lf 14563877013)) (node (lf 12148056213) (lf 15705260138) (lf 12148056213) (lf 12148056213)) (lf 16040845519) (lf 9150666052579048063176)) (node (node (lf 53328528777241) (lf 3285391) (lf 53328528777241) (lf 53328528777241)) (lf 106115557187741) (lf 1777753) (lf 132507192058031))) (node (node (node (lf 303109) (lf 1153060608667254972) (lf 303109) (lf 303109)) (node (lf 10920688686960707141640) (lf 14630977560) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 97926681079912863791333380) (lf 53332690001999)) (node (node (lf 83418980732527781374738436) (lf 3522841) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11745452199) (lf 136351925076026) (lf 11745452199) (lf 11745452199)) (lf 8560262142083443769480) (lf 1603340847750594628)) (node (node (lf 837756402579759250) (lf 3539273) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16711606453) (lf 138553766936676) (lf 16711606453) (lf 16711606453)) (lf 132506252353743) (lf 1941613)) (node (node (lf 1335331) (lf 3408249) (lf 1335331) (lf 1335331)) (lf 35738356211759) (lf 66526426865689) (lf 1657386792662171728))) (node (node (node (lf 79790579942186610048679940) (lf 141304224751841) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 32438613270563) (lf 14631108648) (lf 32438613270563) (lf 32438613270563)) (lf 1630279) (lf 8265145767599913156766)) (node (node (lf 30238247673875) (lf 3408169) (lf 30238247673875) (lf 30238247673875)) (node (lf 91882494649641645491191824) (lf 117661166649416) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 6241755205) (lf 1612345298024710182)) (node (node (lf 14832378013) (lf 3424599) (lf 14832378013) (lf 14832378013)) (node (lf 16711491737) (lf 17047715964) (lf 16711491737) (lf 16711491737)) (lf 48933972369477) (lf 132507057873101)) (node (node (lf 55528894275619) (lf 10200743941) (lf 55528894275619) (lf 55528894275619)) (lf 140200551833775) (lf 136904298930389) (lf 132507057856721))) (node (node (node (lf 1433759) (lf 3219847) (lf 1433759) (lf 1433759)) (node (lf 3020251173) (lf 123157382692916) (lf 3020251173) (lf 3020251173)) (lf 118211393151171) (lf 12986944727638820388896)) (node (node (lf 118209782145171) (lf 3506485) (lf 118209782145171) (lf 118209782145171)) (node (lf 3557187603) (lf 131955623329876) (lf 3557187603) (lf 3557187603)) (lf 7449747535) (lf 136905372803303)) (node (node (lf 10805829787) (lf 3424613) (lf 10805829787) (lf 10805829787)) (lf 35738222026781) (lf 990910679573102740) (lf 1957999)) (node (node (lf 125905692598437) (lf 10200743943) (lf 125905692598437) (lf 125905692598437)) (lf 12953575601) (lf 14967070923) (lf 3080313)))) (node (node (node (node (lf 1204357) (lf 2072701) (lf 1204357) (lf 1204357)) (node (lf 127005338427555) (lf 1786001) (lf 127005338427555) (lf 127005338427555)) (lf 13624729795) (lf 139103053766813)) (node (node (lf 10403094675) (lf 3293455) (lf 10403094675) (lf 10403094675)) (node (lf 3288719403) (lf 138550679928886) (lf 3288719403) (lf 3288719403)) (lf 128106595147973) (lf 7181475939)) (node (node (lf 1269787) (lf 3522881) (lf 1269787) (lf 1269787)) (node (lf 11437260579116744491030) (lf 2080986) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 62127843434569) (lf 9150666052579047833768)) (node (node (lf 87046200935750735069642768) (lf 3441009) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115557138589) (lf 48934106603545) (lf 131407411994799))) (node (node (node (lf 1351813) (lf 17114718431) (lf 1351813) (lf 1351813)) (node (lf 1333091880732491784) (lf 128653061865496) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 117111747289283) (lf 123710025195727)) (node (node (lf 99516339626131) (lf 3211553) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040452263) (lf 116561118134336) (lf 16040452263) (lf 16040452263)) (lf 120410416455883) (lf 130307766132933)) (node (node (lf 6241361947) (lf 3211601) (lf 6241361947) (lf 6241361947)) (node (lf 12282306713) (lf 136354877866086) (lf 12282306713) (lf 12282306713)) (lf 132506252353737) (lf 62129722712109)) (node (node (lf 6644080675) (lf 3506553) (lf 6644080675) (lf 6644080675)) (lf 11732417495893935505438) (lf 66526426767385) (lf 1657386792527724592))) (node (node (node (lf 7379454313395251101828) (lf 141303956250849) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 96218878664867) (lf 128654135607336) (lf 96218878664867) (lf 96218878664867)) (lf 56630151028807) (lf 53332690051161)) (node (node (lf 47832447000599) (lf 3522857) (lf 47832447000599) (lf 47832447000599)) (node (lf 106114751766697) (lf 126457259802696) (lf 106114751766697) (lf 106114751766697)) (lf 13758980293) (lf 128108608413863)) (node (node (lf 8117414157133615939732) (lf 3178845) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1116998272785121432) (lf 12544200349672429731908) (lf 130307900350637)) (node (node (lf 55528894341157) (lf 14228168788) (lf 55528894341157) (lf 55528894341157)) (lf 9371810785588751548574) (lf 136903762026649) (lf 9445818464107210014928))) (node (node (node (lf 139273) (lf 3449251) (lf 139273) (lf 139273)) (node (lf 7315267629) (lf 131953475846196) (lf 7315267629) (lf 7315267629)) (lf 7896134315035445444742) (lf 123710025179345)) (node (node (lf 7896026202252887867526) (lf 3424567) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3959840803) (lf 14631485526) (lf 3959840803) (lf 3959840803)) (lf 6375989319) (lf 136904835915945)) (node (node (lf 10671579287) (lf 3359079) (lf 10671579287) (lf 10671579287)) (lf 68723570860085) (lf 12617996333166656897094) (lf 62129856897103)) (node (node (lf 8412490009117514285188) (lf 14362402902) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 141300197744801) (lf 1810525) (lf 141303956185305)))) (node (node (node (node (lf 1335431) (lf 208915598639164) (lf 1335431) (lf 1335431)) (node (lf 8486285992611741450374) (lf 92369177608216) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 55530236715075) (lf 139103322218653)) (node (node (lf 29138736029715) (lf 3227925) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228243499) (lf 116560715481146) (lf 4228243499) (lf 4228243499)) (lf 119311039013061) (lf 6913024067)) (node (node (lf 87421711769747) (lf 3227973) (lf 87421711769747) (lf 87421711769747)) (node (lf 1396149973036613654) (lf 131956428636256) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 62128917192781) (lf 59930565173291)) (node (node (lf 123705863954585) (lf 3359091) (lf 123705863954585) (lf 123705863954585)) (lf 9298023808194401697964) (lf 66526426882121) (lf 9372026984762366017742))) (node (node (node (lf 319495) (lf 141304359002361) (lf 319495) (lf 319495)) (node (lf 11342766217) (lf 17046896664) (lf 11342766217) (lf 11342766217)) (lf 125907840344261) (lf 140202833862871)) (node (node (lf 117108525703317) (lf 3457315) (lf 117108525703317) (lf 117108525703317)) (node (lf 35737416622121) (lf 125357211287616) (lf 35737416622121) (lf 35737416622121)) (lf 1053955576194228418) (lf 129757943210148)) (node (node (lf 4093878293) (lf 3375445) (lf 4093878293) (lf 4093878293)) (node (lf 12953493657) (lf 136355146301546) (lf 12953493657) (lf 12953493657)) (lf 8855446076609772716176) (lf 68727060930661)) (node (node (lf 11208532131) (lf 3375485) (lf 11208532131) (lf 11208532131)) (lf 140200686117051) (lf 119311441764505) (lf 132507192107185))) (node (node (node (lf 1679533) (lf 9482770506747171700960) (lf 1679533) (lf 1679533)) (node (lf 129204361715875) (lf 17047027752) (lf 129204361715875) (lf 129204361715875)) (lf 56630687948871) (lf 53332689952801)) (node (node (lf 84023517546408279781031942) (lf 3309867) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7084346957107568115856) (lf 138551887888456) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 14832771277) (lf 1071984270166769830)) (node (node (lf 4228128799) (lf 3375457) (lf 4228128799) (lf 4228128799)) (lf 11584834534455804051498) (lf 121510599237829) (lf 139104396091597)) (node (node (lf 88255274414894044227608580) (lf 15301640197) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 35738356260913) (lf 136903761928345) (lf 9445818464106941382832))) (node (node (node (lf 1187977) (lf 3383707) (lf 1187977) (lf 1187977)) (node (lf 11879686315) (lf 102266795671606) (lf 11879686315) (lf 11879686315)) (lf 44535120453701) (lf 141302345490593)) (node (node (lf 10330573011789929414664) (lf 3359035) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 29140480991253) (lf 128657222615126) (lf 29140480991253) (lf 29140480991253)) (lf 14027448519) (lf 132506789388457)) (node (node (lf 14966579351) (lf 3506535) (lf 14966579351) (lf 14966579351)) (lf 68723839311925) (lf 122610110881991) (lf 13503521126143666798638)) (node (node (lf 1368103) (lf 15435874311) (lf 1368103) (lf 1368103)) (lf 12953460897) (lf 68725987057693) (lf 140754200363224)))) (node (node (node (node (lf 1597603) (lf 17249050861) (lf 1597603) (lf 1597603)) (node (lf 26940786663461) (lf 105563317338136) (lf 26940786663461) (lf 26940786663461)) (lf 55530505183301) (lf 9298167940976811344028)) (node (node (lf 46731190542357) (lf 3408153) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702699) (lf 125356808634426) (lf 11879702699) (lf 11879702699)) (lf 8560262142083443769540) (lf 1876069)) (node (node (lf 120407060603027) (lf 3408201) (lf 120407060603027) (lf 120407060603027)) (node (lf 104465886920854) (lf 126459138850916) (lf 104465886920854) (lf 104465886920854)) (lf 101553901350691461298487312) (lf 13355929156955920744490)) (node (node (lf 123708011454617) (lf 3506547) (lf 123708011454617) (lf 123708011454617)) (lf 1564735) (lf 66526963769429) (lf 9372026984762097385646))) (node (node (node (lf 1368199) (lf 141304358904033) (lf 1368199) (lf 1368199)) (node (lf 11879653513) (lf 105564391079976) (lf 11879653513) (lf 11879653513)) (lf 8412634141899923931268) (lf 122610245099727)) (node (node (lf 7822122132367603810436) (lf 3326245) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 62125695672361) (lf 136352327729216) (lf 62125695672361) (lf 62125695672361)) (lf 5167996997) (lf 1892455)) (node (node (lf 10537361557) (lf 3490133) (lf 10537361557) (lf 10537361557)) (node (lf 16711590041) (lf 138554572243056) (lf 16711590041) (lf 16711590041)) (lf 5839151171) (lf 68726792429645)) (node (node (lf 1351717) (lf 3473789) (lf 1351717) (lf 1351717)) (lf 140200686117039) (lf 136903762043081) (lf 141303419363537))) (node (node (node (lf 9961593105864873607174) (lf 9482761497348356702400) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1053944578930204834) (lf 109963242962996) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 127007083520195) (lf 12986944728738600517712)) (node (node (lf 118208171548823) (lf 3375413) (lf 118208171548823) (lf 118208171548823)) (node (lf 8855301943827363070096) (lf 123159530176596) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 15906611405) (lf 132506789404901)) (node (node (lf 6375596059) (lf 3490145) (lf 6375596059) (lf 6375596059)) (lf 855787295844155546) (lf 990910679573102740) (lf 9298240007368016167116)) (node (node (lf 99517413499043) (lf 16644087928) (lf 99517413499043) (lf 99517413499043)) (lf 1441187619047702560) (lf 9150593986187708924056) (lf 679987))) (node (node (node (lf 1543675923) (lf 3244301) (lf 1543675923) (lf 1543675923)) (node (lf 11879686309) (lf 117659958689846) (lf 11879686309) (lf 11879686309)) (lf 12101460473106039095364) (lf 123709890896033)) (node (node (lf 10805780631) (lf 3277117) (lf 10805780631) (lf 10805780631)) (node (lf 11363464594523139899412) (lf 17047404630) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14966972619) (lf 136905372803273)) (node (node (lf 35736342749209) (lf 3457387) (lf 35736342749209) (lf 35736342749209)) (lf 68723570810909) (lf 122060287959190) (lf 132507192090831)) (node (node (lf 56628540153895) (lf 2080775) (lf 56628540153895) (lf 56628540153895)) (lf 5033730115) (lf 123709890978005) (lf 2072763))))) (node (node (node (node (node (lf 548883) (lf 1925307) (lf 548883) (lf 548883)) (node (lf 127004935774371) (lf 14227767313) (lf 127004935774371) (lf 127004935774371)) (lf 97322144410151951708749891) (lf 139103053766869)) (node (node (lf 5570256915) (lf 3211535) (lf 5570256915) (lf 5570256915)) (node (lf 15906349229) (lf 128655075131446) (lf 15906349229) (lf 15906349229)) (lf 12101460473106039078920) (lf 9445746397715736690848)) (node (node (lf 10805780617) (lf 3440961) (lf 10805780617) (lf 10805780617)) (node (lf 103366241058964) (lf 16107913328) (lf 103366241058964) (lf 103366241058964)) (lf 8781650092566125297862) (lf 9150666052579048063144)) (node (node (lf 53330676293661) (lf 3342703) (lf 53330676293661) (lf 53330676293661)) (lf 103916399665325) (lf 53332287348821) (lf 140203907735759))) (node (node (node (lf 565253) (lf 17249067247) (lf 565253) (lf 565253)) (node (lf 1333091880732508196) (lf 123155503644696) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 97926681115943859833552900) (lf 53332690001951)) (node (node (lf 83418980840616371454885892) (lf 3162395) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12819226795) (lf 138550948364346) (lf 12819226795) (lf 12819226795)) (lf 8560262142083443753096) (lf 1603340847750594596)) (node (node (lf 981871590655615122) (lf 3162443) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12953510057) (lf 17047519332) (lf 12953510057) (lf 12953510057)) (lf 123709085556937) (lf 62129722712165)) (node (node (lf 2617548835) (lf 3424633) (lf 2617548835) (lf 2617548835)) (lf 35738356211743) (lf 66526963769417) (lf 1657386792662171696))) (node (node (node (lf 79791760533807327459983364) (lf 141304224751809) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 58827831861283) (lf 123156577386536) (lf 58827831861283) (lf 58827831861283)) (lf 47833655337027) (lf 9371954918371161129118)) (node (node (lf 47830433718291) (lf 3424553) (lf 47830433718291) (lf 47830433718291)) (node (lf 97318524526761) (lf 14631370824) (lf 97318524526761) (lf 97318524526761)) (lf 7315497029) (lf 1612349146650951718)) (node (node (lf 12684861589) (lf 3473751) (lf 12684861589) (lf 12684861589)) (lf 864791196094234776) (lf 51132995625029) (lf 132507057873069)) (node (node (lf 29140078370853) (lf 12080685108) (lf 29140078370853) (lf 29140078370853)) (lf 140200551833759) (lf 123709622493337) (lf 141303419347121))) (node (node (node (lf 1695903) (lf 3227907) (lf 1695903) (lf 1695903)) (node (lf 7315234859) (lf 125356405981236) (lf 7315234859) (lf 7315234859)) (lf 127007486173379) (lf 123710025212121)) (node (node (lf 118209782210711) (lf 3522869) (lf 118209782210711) (lf 118209782210711)) (node (lf 3959873587) (lf 136353669906516) (lf 3959873587) (lf 3959873587)) (lf 5302214727) (lf 132506789404873)) (node (node (lf 10805829783) (lf 3457381) (lf 10805829783) (lf 10805829783)) (lf 68723839311931) (lf 1761367) (lf 62129856929895)) (node (node (lf 125906229469349) (lf 12080701492) (lf 125906229469349) (lf 125906229469349)) (lf 12953575585) (lf 14967070875) (lf 25233924184)))) (node (node (node (node (lf 1335429) (lf 68726792364093) (lf 1335429) (lf 1335429)) (node (lf 127005875298467) (lf 15435874321) (lf 127005875298467) (lf 127005875298467)) (lf 111063963566275) (lf 123709890928845)) (node (node (lf 10403111059) (lf 3326223) (lf 10403111059) (lf 10403111059)) (node (lf 3288719399) (lf 17047142454) (lf 3288719399) (lf 3288719399)) (lf 110514274869385) (lf 6778806339)) (node (node (lf 32437673631771) (lf 3547567) (lf 32437673631771) (lf 32437673631771)) (node (lf 1396149973036711974) (lf 125359358771296) (lf 1396149973036711974) (lf 1396149973036711974)) (lf 62128917192783) (lf 9150666052578913616040)) (node (node (lf 87046201075363972919820304) (lf 3457393) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 139101174472885) (lf 53332287348809) (lf 140203773485231))) (node (node (node (lf 1613957) (lf 17114718399) (lf 1613957) (lf 1613957)) (node (lf 11342766245) (lf 131951596797976) (lf 11342766245) (lf 11342766245)) (lf 125907840311491) (lf 140202833862875)) (node (node (lf 117108525670547) (lf 3277089) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040583343) (lf 117660629778496) (lf 16040583343) (lf 16040583343)) (lf 120410282221763) (lf 130307766132901)) (node (node (lf 2214830101) (lf 3244369) (lf 2214830101) (lf 2214830101)) (node (lf 16711606441) (lf 138553901154406) (lf 16711606441) (lf 16711606441)) (lf 8265082710607389065360) (lf 68726792478821)) (node (node (lf 2886000675) (lf 3539321) (lf 2886000675) (lf 2886000675)) (lf 11732412989545260630046) (lf 123709622509781) (lf 132507192107241))) (node (node (node (lf 9887797121271134814212) (lf 141303956250817) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129204361732267) (lf 131952670539816) (lf 129204361732267) (lf 129204361732267)) (lf 56630687899719) (lf 53332690051153)) (node (node (lf 47832446984211) (lf 3162411) (lf 47832446984211) (lf 47832446984211)) (node (lf 132503030833321) (lf 128656283091016) (lf 132503030833321) (lf 132503030833321)) (lf 14832738507) (lf 131407143297191)) (node (node (lf 1302559) (lf 3277149) (lf 1302559) (lf 1302559)) (lf 1531963) (lf 12544200349672429731860) (lf 139104396091621)) (node (node (lf 88253503491431971867082756) (lf 14362386518) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 9371810785588751483038) (lf 136904298930377) (lf 9445818464107210014896))) (node (node (node (lf 270353) (lf 3482023) (lf 270353) (lf 270353)) (node (lf 4094009381) (lf 136351522422836) (lf 4094009381) (lf 4094009381)) (lf 8486430125394151096454) (lf 123710025179297)) (node (node (lf 7896026205551489900678) (lf 3473719) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3959840787) (lf 123159664394326) (lf 3959840787) (lf 3959840787)) (lf 7449731143) (lf 128108608430249)) (node (node (lf 12819095707) (lf 3408231) (lf 12819095707) (lf 12819095707)) (lf 68723570860077) (lf 12617996333166656897046) (lf 62129856897071)) (node (node (lf 8412526037914533249156) (lf 1785863) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 12953559217) (lf 68725987057749) (lf 17249018089)))) (node (node (node (node (lf 1597575) (lf 1711436585126035516) (lf 1597575) (lf 1597575)) (node (lf 8486322021408760414342) (lf 98966247473176) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 46734412128323) (lf 139103053717709)) (node (node (lf 46730922074131) (lf 3277077) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228243495) (lf 117660227125306) (lf 4228243495) (lf 4228243495)) (lf 128107132035269) (lf 6913024035)) (node (node (lf 102815008792731) (lf 3342661) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819292327) (lf 136354475212896) (lf 12819292327) (lf 12819292327)) (lf 62128917192777) (lf 59930564976683)) (node (node (lf 123708011454623) (lf 3391859) (lf 123708011454623) (lf 123708011454623)) (lf 9298023808194401697948) (lf 48934106505241) (lf 9372026984762366017710))) (node (node (node (lf 581639) (lf 141304358969585) (lf 581639) (lf 581639)) (node (lf 15637749927) (lf 98967321215016) (lf 15637749927) (lf 15637749927)) (lf 125908377215173) (lf 123710025162911)) (node (node (lf 117110136316053) (lf 3178789) (lf 117110136316053) (lf 117110136316053)) (node (lf 62125695688745) (lf 126456722931776) (lf 62125695688745) (lf 62125695688745)) (lf 1053962173398221003) (lf 127558718357668)) (node (node (lf 6241361941) (lf 3391829) (lf 6241361941) (lf 6241361941)) (node (lf 16711688373) (lf 138554169589866) (lf 16711688373) (lf 16711688373)) (lf 5839167571) (lf 62129722662957)) (node (node (lf 11476967587) (lf 3391869) (lf 11476967587) (lf 11476967587)) (lf 106115691372719) (lf 123709622509769) (lf 141303419363561))) (node (node (node (lf 918828892453732484) (lf 9482770506747171700928) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 837765199746654370) (lf 100067638165556) (lf 837765199746654370) (lf 837765199746654370)) (lf 98530627489893313900199942) (lf 53332555800657)) (node (node (lf 87421443301523) (lf 3178801) (lf 87421443301523) (lf 87421443301523)) (node (lf 8855234388183685070992) (lf 17047289928) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 15906513101) (lf 127558852591782)) (node (node (lf 6375612447) (lf 3408225) (lf 6375612447) (lf 6375612447)) (lf 11584834534455804051482) (lf 119311307415701) (lf 139104396091565)) (node (node (lf 95119098552483) (lf 15301910628) (lf 95119098552483) (lf 95119098552483)) (lf 35738356162593) (lf 8265118743802991411352) (lf 9445818463007429755056))) (node (node (node (lf 1319057) (lf 3178761) (lf 1319057) (lf 1319057)) (node (lf 11611234469) (lf 105565330604086) (lf 11611234469) (lf 11611234469)) (lf 48933166964805) (lf 123709890961617)) (node (node (lf 10330573015638421454856) (lf 3391803) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1387141674136125476) (lf 131955757547606) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 14966989007) (lf 136904835899593)) (node (node (lf 14966841503) (lf 3539303) (lf 14966841503) (lf 14966841503)) (lf 68723839311917) (lf 119311441649815) (lf 13503516619794991923246)) (node (node (lf 30239321546787) (lf 15704580202) (lf 30239321546787) (lf 30239321546787)) (lf 9445602264933595480224) (lf 68725718556749) (lf 2089213)))) (node (node (node (node (lf 873787397950718084) (lf 17249050845) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 22542605918217) (lf 109961363914776) (lf 22542605918217) (lf 22542605918217)) (lf 55531042054213) (lf 9298167940976811278492)) (node (node (lf 46732801155093) (lf 3424537) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702695) (lf 126456320278586) (lf 11879702695) (lf 11879702695)) (lf 7969930299079227113608) (lf 59930162520133)) (node (node (lf 120409073885339) (lf 3424585) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953510069) (lf 128658162139236) (lf 12953510069) (lf 12953510069)) (lf 114912858317001) (lf 16040960235)) (node (node (lf 7084274890716363292816) (lf 3539315) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 35738356244535) (lf 53332287332377) (lf 9372022478413690945710))) (node (node (node (lf 1630343) (lf 141304358904001) (lf 1630343) (lf 1630343)) (node (lf 15637815465) (lf 109962437656616) (lf 15637815465) (lf 15637815465)) (lf 8412670170696942895236) (lf 122610245099679)) (node (node (lf 7822230220957683957892) (lf 3211559) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 62126769446957) (lf 138551351017536) (lf 62126769446957) (lf 62126769446957)) (lf 5436448837) (lf 61029808136231)) (node (node (lf 12684861595) (lf 3539285) (lf 12684861595) (lf 12684861595)) (node (lf 12953395353) (lf 17047617648) (lf 12953395353) (lf 12953395353)) (lf 5839151123) (lf 68726792429613)) (node (node (lf 24741763391523) (lf 3506557) (lf 24741763391523) (lf 24741763391523)) (lf 140200686117023) (lf 119311441666201) (lf 141303419363505))) (node (node (node (lf 1302663) (lf 3162371) (lf 1302663) (lf 1302663)) (node (lf 1053944579064422562) (lf 116560312827956) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 118211393167559) (lf 12986944728738600517664)) (node (node (lf 118209782161559) (lf 3391797) (lf 118209782161559) (lf 118209782161559)) (node (lf 3691421747) (lf 125358553464916) (lf 3691421747) (lf 3691421747)) (lf 8707854109071898132676) (lf 136904835916005)) (node (node (lf 4228112407) (lf 3514795) (lf 4228112407) (lf 4228112407)) (lf 1548349) (lf 120960776315028) (lf 9298240007368016167084)) (node (node (lf 125905692565667) (lf 16912523388) (lf 125905692565667) (lf 125905692565667)) (lf 1441187619047604256) (lf 14967087323) (lf 203416228479026))) (node (node (node (lf 1812111379) (lf 3260685) (lf 1812111379) (lf 1812111379)) (node (lf 12685025453) (lf 14631223350) (lf 12685025453) (lf 12685025453)) (lf 99135164195684672269221896) (lf 9445746397716005191888)) (node (node (lf 14563877015) (lf 3277119) (lf 14563877015) (lf 14563877015)) (node (lf 1387141674136010772) (lf 15034171488) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 16040714443) (lf 136905372803241)) (node (node (lf 53328528793625) (lf 3309933) (lf 53328528793625) (lf 53328528793625)) (lf 95507501207548606221221916) (lf 118761685827734) (lf 132507192090799)) (node (node (lf 56628540137507) (lf 2080903) (lf 56628540137507) (lf 56628540137507)) (lf 5570601027) (lf 123709890977997) (lf 2089195))))) (node (node (node (node (node (lf 548899) (lf 1794235) (lf 548899) (lf 548899)) (node (lf 127005338443943) (lf 14362001425) (lf 127005338443943) (lf 127005338443943)) (lf 13356277955) (lf 121510733455517)) (node (node (lf 82814444134824463330082835) (lf 3244303) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8707709976289488486564) (lf 131953610063926) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 114912455614661) (lf 9445746396616225063072)) (node (node (lf 14563942553) (lf 3473729) (lf 14563942553) (lf 14563942553)) (node (lf 1499191) (lf 16644784248) (lf 1499191) (lf 1499191)) (lf 1712209) (lf 8855486620552901755048)) (node (node (lf 53330676293657) (lf 3375473) (lf 53330676293657) (lf 53330676293657)) (lf 103916399665309) (lf 48934106603593) (lf 140203907735727))) (node (node (node (lf 1122437) (lf 17249067231) (lf 1122437) (lf 1122437)) (node (lf 1333088032240467976) (lf 125354526933016) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 117111478853827) (lf 1576312652513787934)) (node (node (lf 99516071190675) (lf 3277083) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040452267) (lf 17047175226) (lf 16040452267) (lf 16040452267)) (lf 1486230763086635074) (lf 1603336999258325028)) (node (node (lf 981886983952629915) (lf 3342667) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12953510041) (lf 128658296356966) (lf 12953510041) (lf 12953510041)) (lf 132505178579145) (lf 68727060930667)) (node (node (lf 2885984291) (lf 3449251) (lf 2885984291) (lf 2885984291)) (lf 34638576148527) (lf 53332287234073) (lf 13577312605488510795824))) (node (node (node (lf 6198790635083801870468) (lf 141304224686305) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10994520702001000833058) (lf 125355600674856) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 56629748359235) (lf 9371954918370892693662)) (node (node (lf 30238650343447) (lf 3457321) (lf 30238650343447) (lf 30238650343447)) (node (lf 106114751783085) (lf 123158724870216) (lf 106114751783085) (lf 106114751783085)) (lf 7315628109) (lf 131407277777095)) (node (node (lf 14832345237) (lf 3490135) (lf 14832345237) (lf 14832345237)) (lf 1116992775226982552) (lf 51132995624981) (lf 139104127639781)) (node (node (lf 55528357437477) (lf 12483338298) (lf 55528357437477) (lf 55528357437477)) (lf 7084410014100092207262) (lf 136903762026697) (lf 141303419314385))) (node (node (node (lf 1695919) (lf 3350935) (lf 1695919) (lf 1695919)) (node (lf 3288703013) (lf 126455917625396) (lf 3288703013) (lf 3288703013)) (lf 127008023044291) (lf 141302345490653)) (node (node (lf 6715326495144419672198) (lf 3359031) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3691405347) (lf 138552693194836) (lf 3691405347) (lf 3691405347)) (lf 6375989323) (lf 132506789404841)) (node (node (lf 12819112095) (lf 3506533) (lf 12819112095) (lf 12819112095)) (lf 33539064504365) (lf 47834326425623) (lf 62129856929871)) (node (node (lf 125906229502117) (lf 12483354682) (lf 125906229502117) (lf 125906229502117)) (lf 17248559295) (lf 14698504347) (lf 25233924184)))) (node (node (node (node (lf 1597573) (lf 208915598770268) (lf 1597573) (lf 1597573)) (node (lf 127005875364007) (lf 2080785) (lf 127005875364007) (lf 127005875364007)) (lf 1613893) (lf 139103322218709)) (node (node (lf 84672462880915) (lf 3522835) (lf 84672462880915) (lf 84672462880915)) (node (lf 4228259887) (lf 105565599039546) (lf 4228259887) (lf 4228259887)) (lf 119311039013063) (lf 6778806307)) (node (node (lf 1270031589472165906) (lf 3490115) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 1396149973036711958) (lf 126458870415456) (lf 1396149973036711958) (lf 1396149973036711958)) (lf 53331750395977) (lf 1925227)) (node (node (lf 106113677910173) (lf 3482023) (lf 106113677910173) (lf 106113677910173)) (lf 139100905971885) (lf 66526963769431) (lf 140203773452495))) (node (node (node (lf 73735) (lf 17114587327) (lf 73735) (lf 73735)) (node (lf 92919941079177) (lf 136349643374616) (lf 92919941079177) (lf 92919941079177)) (lf 125908377182403) (lf 123710025195679)) (node (node (lf 117110136283283) (lf 3293473) (lf 117110136283283) (lf 117110136283283)) (node (lf 8781505959783715651750) (lf 14631305280) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 129207314800843) (lf 128108474179749)) (node (node (lf 4093911069) (lf 3342673) (lf 4093911069) (lf 4093911069)) (node (lf 16711606425) (lf 17047535718) (lf 16711606425) (lf 16711606425)) (lf 8855378520966094717072) (lf 68726792478797)) (node (node (lf 6644129827) (lf 3187075) (lf 6644129827) (lf 6644129827)) (lf 106115691405487) (lf 119311441764553) (lf 141303419363565))) (node (node (node (lf 1417373) (lf 141303956119745) (lf 1417373) (lf 1417373)) (node (lf 102815948431523) (lf 136350717116456) (lf 102815948431523) (lf 102815948431523)) (lf 47834057990211) (lf 53332690051105)) (node (node (lf 47832447049751) (lf 3244331) (lf 47832447049751) (lf 47832447049751)) (node (lf 132504104607917) (lf 131954818023496) (lf 132504104607917) (lf 132504104607917)) (lf 15906480331) (lf 130857454854342)) (node (node (lf 2214846491) (lf 3162463) (lf 2214846491) (lf 2214846491)) (lf 34638710399019) (lf 12544182333624451366932) (lf 132507057823949)) (node (node (lf 88255274378863047984037892) (lf 1785861) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9371806279240076607646) (lf 123709622395033) (lf 8892402629997261095088))) (node (node (node (lf 401425) (lf 3514795) (lf 401425) (lf 401425)) (node (lf 7315234853) (lf 138550545711156) (lf 7315234853) (lf 7315234853)) (lf 8486466157489704943750) (lf 141302345490641)) (node (node (lf 1253401) (lf 3506487) (lf 1253401) (lf 1253401)) (node (lf 1482805) (lf 125358687682646) (lf 1482805) (lf 1482805)) (lf 7449862223) (lf 136905372803301)) (node (node (lf 14966579355) (lf 3424615) (lf 14966579355) (lf 14966579355)) (lf 68723570860061) (lf 12617969311018801217558) (lf 61030076833871)) (node (node (lf 8412526040113556504708) (lf 1785991) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12953559201) (lf 53332555767837) (lf 17249018073)))) (node (node (node (node (lf 1335443) (lf 1711436585126035516) (lf 1335443) (lf 1335443)) (node (lf 8486322024707362447494) (lf 100065759117336) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 55531042021443) (lf 139103053717661)) (node (node (lf 46732801122323) (lf 3227927) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449468967) (lf 14631256122) (lf 7449468967) (lf 7449468967)) (lf 128107668906181) (lf 7181459523)) (node (node (lf 120407194837147) (lf 3162439) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819292311) (lf 138553498501216) (lf 12819292311) (lf 12819292311)) (lf 101553310987325458780586000) (lf 13355938164705535475786)) (node (node (lf 123705863938201) (lf 3424627) (lf 123705863938201) (lf 123705863938201)) (lf 9298023808194401632412) (lf 66526426882073) (lf 8855513644349823500462))) (node (node (node (lf 1122439) (lf 141304358969569) (lf 1122439) (lf 1122439)) (node (lf 11879653541) (lf 100066832859176) (lf 11879653541) (lf 11879653541)) (lf 125908377247941) (lf 140202833862863)) (node (node (lf 117110136348821) (lf 3227941) (lf 117110136348821) (lf 117110136348821)) (node (lf 62126769446959) (lf 128655746220096) (lf 62126769446959) (lf 62126769446959)) (lf 1053962173263995074) (lf 129757741613220)) (node (node (lf 6241624093) (lf 3424597) (lf 6241624093) (lf 6241624093)) (node (lf 12148088985) (lf 17047568490) (lf 12148088985) (lf 12148088985)) (lf 5704933443) (lf 68727060930637)) (node (node (lf 11476983971) (lf 3416479) (lf 11476983971) (lf 11476983971)) (lf 106115691372703) (lf 136904298930391) (lf 132507192074449))) (node (node (node (lf 385055) (lf 9482770506747171569856) (lf 385055) (lf 385055)) (node (lf 1053937981860438178) (lf 102266661453876) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 98531217785703672605851654) (lf 53332555800609)) (node (node (lf 100615582834835) (lf 3211569) (lf 100615582834835) (lf 100615582834835)) (node (lf 8855301943827497320592) (lf 117661971955796) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 14832738501) (lf 1071984270166769830)) (node (node (lf 2080595991) (lf 3440993) (lf 2080595991) (lf 2080595991)) (lf 11584834534455803985946) (lf 121510330671253) (lf 139104127590605)) (node (node (lf 99517145063587) (lf 15435874309) (lf 99517145063587) (lf 99517145063587)) (lf 35738221944865) (lf 9150562459341049888920) (lf 811091))) (node (node (node (lf 1450129) (lf 3178765) (lf 1450129) (lf 1450129)) (node (lf 12684992683) (lf 109963377180726) (lf 12684992683) (lf 12684992683)) (lf 40136939708425) (lf 141302345474265)) (node (node (lf 10330573015638421438472) (lf 3440955) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1387141674136125460) (lf 136353804124246) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 16040730831) (lf 136904835899561)) (node (node (lf 8191210140627843104918) (lf 3359083) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723839311901) (lf 122609976533143) (lf 132507192090855)) (node (node (lf 56627600613411) (lf 16644104312) (lf 56627600613411) (lf 56627600613411)) (lf 1597507) (lf 68725718556701) (lf 2072811)))) (node (node (node (node (lf 73733) (lf 16980484285) (lf 73733) (lf 73733)) (node (lf 26940786663433) (lf 116558433779736) (lf 26940786663433) (lf 26940786663433)) (lf 55531042086981) (lf 9298167940976408625308)) (node (node (lf 46732801187861) (lf 3473689) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819243183) (lf 128655343566906) (lf 12819243183) (lf 12819243183)) (lf 8560226109437932765320) (lf 59930162520101)) (node (node (lf 102815008776339) (lf 3457353) (lf 102815008776339) (lf 102815008776339)) (node (lf 12282405033) (lf 131956697071716) (lf 12282405033) (lf 12282405033)) (lf 123709085573321) (lf 131407546245323)) (node (node (lf 8264866511433774596240) (lf 3252619) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 35738356244527) (lf 66526426865737) (lf 1974385))) (node (node (node (lf 1122313) (lf 141304358772929) (lf 1122313) (lf 1122313)) (node (lf 8560081976655523119240) (lf 116559507521576) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 8412670172895966150788) (lf 140202699579599)) (node (node (lf 7822230220957885309060) (lf 3309863) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 62126769446953) (lf 17047224384) (lf 62126769446953) (lf 62126769446953)) (lf 6241787981) (lf 1612349146651181126)) (node (node (lf 14832345243) (lf 3359063) (lf 14832345243) (lf 14832345243)) (node (lf 16711688361) (lf 138555109113976) (lf 16711688361) (lf 16711688361)) (lf 12470386349580669698066) (lf 110016382146554406048989228)) (node (node (lf 29139809902627) (lf 3539325) (lf 29139809902627) (lf 29139809902627)) (lf 105015911309487) (lf 136903762043033) (lf 132507191877809))) (node (node (node (lf 1433735) (lf 3187075) (lf 1433735) (lf 1433735)) (node (lf 1417261) (lf 117659824472116) (lf 1417261) (lf 1417261)) (lf 127007486189767) (lf 12986944728738600452128)) (node (node (lf 100615985488019) (lf 3424565) (lf 100615985488019) (lf 100615985488019)) (node (lf 3959857203) (lf 126458065109076) (lf 3959857203) (lf 3959857203)) (lf 5436465223) (lf 128108608659657)) (node (node (lf 6375596055) (lf 3375461) (lf 6375596055) (lf 6375596055)) (lf 35738222026805) (lf 118761551593620) (lf 9298240007368015970476)) (node (node (lf 125906229436579) (lf 2080773) (lf 125906229436579) (lf 125906229436579)) (lf 1441187618913386528) (lf 14832853195) (lf 2039929))) (node (node (node (lf 5570207763) (lf 3293453) (lf 5570207763) (lf 5570207763)) (node (lf 15906250925) (lf 123157516910646) (lf 15906250925) (lf 15906250925)) (lf 12101424440460528091144) (lf 8302034753247350751392)) (node (node (lf 10805780629) (lf 3350935) (lf 10805780629) (lf 10805780629)) (node (lf 12685058213) (lf 15302606948) (lf 12685058213) (lf 12685058213)) (lf 14966972615) (lf 132506789159081)) (node (node (lf 53330676293663) (lf 3342701) (lf 53330676293663) (lf 53330676293663)) (lf 106115557187765) (lf 999917878962077846) (lf 140203907735783)) (node (node (lf 56628540203047) (lf 10200743953) (lf 56628540203047) (lf 56628540203047)) (lf 6644342851) (lf 139103322218715) (lf 2089179))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1144052859522465978) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005875314855) (lf 1785873) (lf 127005875314855) (lf 127005875314855)) (lf 13624713411) (lf 139103053766861)) (node (node (lf 10134659219) (lf 3260687) (lf 10134659219) (lf 10134659219)) (node (lf 1433647) (lf 136351656640566) (lf 1433647) (lf 1433647)) (lf 119310502125765) (lf 6913040483)) (node (node (lf 7969714099905612644488) (lf 3506497) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 34638307581975) (lf 16913219708) (lf 34638307581975) (lf 34638307581975)) (lf 53331750412361) (lf 9150634525732254580904)) (node (node (lf 87045020344130017658339344) (lf 3408241) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115557138605) (lf 66526426882133) (lf 131407411994831))) (node (node (node (lf 1220741) (lf 141304358887647) (lf 1220741) (lf 1220741)) (node (lf 1333091880732508168) (lf 126454038577176) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 125907571876035) (lf 123710025195735)) (node (node (lf 117108257235091) (lf 3178785) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819226791) (lf 109964048269376) (lf 12819226791) (lf 12819226791)) (lf 1486246156383649867) (lf 1603340847750348836)) (node (node (lf 1946378261) (lf 3178833) (lf 1946378261) (lf 1946378261)) (node (lf 16711688375) (lf 131956831289446) (lf 16711688375) (lf 16711688375)) (lf 132506252353741) (lf 62129722712141)) (node (node (lf 3422855203) (lf 3473785) (lf 3422855203) (lf 3422855203)) (lf 34638576148511) (lf 66526963769369) (lf 1657386792661942320))) (node (node (node (lf 7379382255801213173892) (lf 141304224686273) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10994736874783114616866) (lf 126455112319016) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 47834058006599) (lf 1843297)) (node (node (lf 47830836387863) (lf 3506473) (lf 47830836387863) (lf 47830836387863)) (node (lf 132504104607919) (lf 125357748158536) (lf 132504104607919) (lf 132504104607919)) (lf 14027432139) (lf 131407277777063)) (node (node (lf 14832607389) (lf 3539287) (lf 14832607389) (lf 14832607389)) (lf 1116998272919339160) (lf 46734814781461) (lf 130307900350669)) (node (node (lf 55528894308389) (lf 14227767301) (lf 55528894308389) (lf 55528894308389)) (lf 9371810785588751548590) (lf 119311307448473) (lf 132506789224625))) (node (node (node (lf 927837191354318982) (lf 3416479) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4094042157) (lf 128654940913716) (lf 4094042157) (lf 4094042157)) (lf 127008023109831) (lf 123710025212065)) (node (node (lf 7895918115861830975622) (lf 3408183) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3691405331) (lf 17047388244) (lf 3691405331) (lf 3691405331)) (lf 7449731147) (lf 136904835915977)) (node (node (lf 14966595743) (lf 3539301) (lf 14966595743) (lf 14966595743)) (lf 33539064504349) (lf 52232641372183) (lf 62129856929839)) (node (node (lf 6641602578041397330052) (lf 14228185172) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691323553) (lf 999920078253801626) (lf 25233924184)))) (node (node (node (node (lf 1204359) (lf 208915598770236) (lf 1204359) (lf 1204359)) (node (lf 6715398561535624495238) (lf 2080913) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 46734143692867) (lf 123709890928797)) (node (node (lf 1220629) (lf 3178773) (lf 1220629) (lf 1220629)) (node (lf 7449485359) (lf 109963645616186) (lf 7449485359) (lf 7449485359)) (lf 128107132035271) (lf 7181492323)) (node (node (lf 1270046982769180699) (lf 3178821) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1396146124410372118) (lf 128657893703776) (lf 1396146124410372118) (lf 1396146124410372118)) (lf 62127843418185) (lf 61030211084331)) (node (node (lf 123705863954589) (lf 3506545) (lf 123705863954589) (lf 123705863954589)) (lf 139100905971869) (lf 53332287348761) (lf 140203773452463))) (node (node (node (lf 188423) (lf 1153061708313116862) (lf 188423) (lf 188423)) (node (lf 11879653543) (lf 138548666662936) (lf 11879653543) (lf 11879653543)) (lf 117111747322053) (lf 123710025162959)) (node (node (lf 99516339658901) (lf 3359011) (lf 99516339658901) (lf 99516339658901)) (node (lf 1450033) (lf 123158187999296) (lf 1450033) (lf 1450033)) (lf 981897982156300482) (lf 129757943210180)) (node (node (lf 6241394717) (lf 3162451) (lf 6241394717) (lf 6241394717)) (node (lf 12953493673) (lf 131957099724906) (lf 12953493673) (lf 12953493673)) (lf 8855446076609906966672) (lf 68726792478765)) (node (node (lf 87650737709102135901454371) (lf 3219847) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115691405471) (lf 136903762043093) (lf 132507192107217))) (node (node (node (lf 1679517) (lf 141303419248833) (lf 1679517) (lf 1679517)) (node (lf 129204227498147) (lf 138549740404776) (lf 129204227498147) (lf 129204227498147)) (lf 56630687883331) (lf 53332690018385)) (node (node (lf 84023517438318590189256710) (lf 3260715) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132504104607913) (lf 136352864600136) (lf 132504104607913) (lf 132504104607913)) (lf 14027432133) (lf 130857454854310)) (node (node (lf 2214846487) (lf 3318163) (lf 2214846487) (lf 2214846487)) (lf 33539064487979) (lf 12544200349672429617172) (lf 132507057823917)) (node (node (lf 88255274414894044026257412) (lf 1785989) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1581121) (lf 136904298930329) (lf 9445818464107209818288))) (node (node (node (lf 663569) (lf 3547567) (lf 663569) (lf 663569)) (node (lf 7315365933) (lf 17047126068) (lf 7315365933) (lf 7315365933)) (lf 1646665) (lf 123710025113761)) (node (node (lf 10330573015638421454868) (lf 3522871) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 33538661834789) (lf 126458199326806) (lf 33538661834789) (lf 33538661834789)) (lf 14027448523) (lf 132506789388489)) (node (node (lf 12819095703) (lf 3457383) (lf 12819095703) (lf 12819095703)) (lf 35738221977645) (lf 12617996333166656798742) (lf 61030076833839)) (node (node (lf 8412526040113757855876) (lf 15301927012) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 17248559293) (lf 68725987057741) (lf 16712016089)))) (node (node (node (node (lf 1597587) (lf 1711436585126035516) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 102264782405656) (lf 1384489) (lf 1384489)) (lf 46734412161093) (lf 9298167940976811344076)) (node (node (lf 29139004497941) (lf 3375385) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449600047) (lf 123157785346106) (lf 7449600047) (lf 7449600047)) (lf 128107668971721) (lf 7181459491)) (node (node (lf 102814874558611) (lf 3375433) (lf 102814874558611) (lf 102814874558611)) (node (lf 12282290327) (lf 17047486560) (lf 12282290327) (lf 12282290327)) (lf 101553901283135817486237712) (lf 13355938164705535475754)) (node (node (lf 123708011454621) (lf 3473779) (lf 123708011454621) (lf 123708011454621)) (lf 9298023808193998979228) (lf 53332287332425) (lf 9372026984762365821102))) (node (node (node (lf 1237127) (lf 141304358969537) (lf 1237127) (lf 1237127)) (node (lf 15637749925) (lf 102265856147496) (lf 15637749925) (lf 15637749925)) (lf 7822338331541218279556) (lf 140202833862815)) (node (node (lf 6641530511650192507012) (lf 3309861) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737416605737) (lf 131954281152576) (lf 35737416605737) (lf 35737416605737)) (lf 1679437) (lf 1062977070777794724)) (node (node (lf 10805813403) (lf 3473749) (lf 10805813403) (lf 10805813403)) (node (lf 16711590057) (lf 136355548954736) (lf 16711590057) (lf 16711590057)) (lf 5704933395) (lf 68727060930605)) (node (node (lf 93469629776035) (lf 3441021) (lf 93469629776035) (lf 93469629776035)) (lf 140200686117047) (lf 123709622509721) (lf 132507192074417))) (node (node (node (lf 647199) (lf 9482770506746634698944) (lf 647199) (lf 647199)) (node (lf 1053944579064430763) (lf 105565196386356) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 98531217821735768159698950) (lf 53332555735073)) (node (node (lf 118207768879251) (lf 3309873) (lf 118207768879251) (lf 118207768879251)) (node (lf 8855301943827497287824) (lf 14631469140) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 15906480325) (lf 130857387475110)) (node (node (lf 4228112411) (lf 3473761) (lf 4228112411) (lf 4228112411)) (lf 11584825526706189451290) (lf 120960776315076) (lf 139104127590573)) (node (node (lf 125905424130211) (lf 15704563818) (lf 125905424130211) (lf 125905424130211)) (lf 1441187619047702576) (lf 9150593986187843141784) (lf 811059))) (node (node (node (lf 1712273) (lf 3195149) (lf 1712273) (lf 1712273)) (node (lf 15906218155) (lf 116560447045686) (lf 15906218155) (lf 15906218155)) (lf 48933703852103) (lf 123709890961569)) (node (node (lf 10268893333) (lf 3522875) (lf 10268893333) (lf 10268893333)) (node (lf 1387137825643986964) (lf 138552827412566) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 13893198023) (lf 128108474212521)) (node (node (lf 1318945) (lf 3391851) (lf 1318945) (lf 1318945)) (lf 68723570810925) (lf 122060287959238) (lf 140203907735787)) (node (node (lf 56628003282983) (lf 16912539772) (lf 56628003282983) (lf 56628003282983)) (lf 4765294659) (lf 12839366271999003951132) (lf 2072795)))) (node (node (node (node (lf 172037) (lf 141304224653533) (lf 172037) (lf 172037)) (node (lf 26940786647049) (lf 117657945423896) (lf 26940786647049) (lf 26940786647049)) (lf 97926090784102505085681668) (lf 1826911)) (node (node (lf 83417800140907063963435012) (lf 3490073) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040468655) (lf 131953878499386) (lf 16040468655) (lf 16040468655)) (lf 8560262138234951729288) (lf 59930162274341)) (node (node (lf 120407194820755) (lf 3490121) (lf 120407194820755) (lf 120407194820755)) (node (lf 12282405017) (lf 136354743648356) (lf 12282405017) (lf 12282405017)) (lf 132505178595529) (lf 1071986469458493610)) (node (node (lf 8265006124671490523280) (lf 3375481) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 35738356244511) (lf 48933972287513) (lf 62129856946225))) (node (node (node (lf 40134926082057) (lf 141304224751857) (lf 40134926082057) (lf 40134926082057)) (node (lf 1400875) (lf 117659019165736) (lf 1400875) (lf 1400875)) (lf 8412670172896167501956) (lf 140202699579551)) (node (node (lf 1237015) (lf 3375401) (lf 1237015) (lf 1237015)) (node (lf 91880723694654925561987088) (lf 116561655005256) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 7315529805) (lf 1612349146651181094)) (node (node (lf 10805813397) (lf 3408215) (lf 10805813397) (lf 10805813397)) (node (lf 16711688345) (lf 17047683192) (lf 16711688345) (lf 16711688345)) (lf 1744981) (lf 132507057873125)) (node (node (lf 55528088969251) (lf 3383707) (lf 55528088969251) (lf 55528088969251)) (lf 105015911309471) (lf 123709622493385) (lf 141303419347177))) (node (node (node (lf 1695879) (lf 3195139) (lf 1695879) (lf 1695879)) (node (lf 3288703019) (lf 14631206964) (lf 3288703019) (lf 3288703019)) (lf 127008023060679) (lf 12986944728738332016672)) (node (node (lf 118208171532435) (lf 3473717) (lf 118208171532435) (lf 118208171532435)) (node (lf 3557187619) (lf 128657088397396) (lf 3557187619) (lf 3557187619)) (lf 6376005711) (lf 128108608659625)) (node (node (lf 6375858207) (lf 3391845) (lf 6375858207) (lf 6375858207)) (lf 35738222026797) (lf 120960574849172) (lf 9298226494919463764140)) (node (node (lf 99517413531813) (lf 2080901) (lf 99517413531813) (lf 99517413531813)) (lf 12953575613) (lf 14832853147) (lf 25233924184))) (node (node (node (lf 1812127763) (lf 3326221) (lf 1812127763) (lf 1812127763)) (node (lf 12684992677) (lf 125356540198966) (lf 12684992677) (lf 12684992677)) (lf 12101460469257547055112) (lf 9445746397716005191840)) (node (node (lf 10268876937) (lf 3375425) (lf 10268876937) (lf 10268876937)) (node (lf 12685058197) (lf 15436824678) (lf 12685058197) (lf 12685058197)) (lf 16040714439) (lf 136904835670185)) (node (node (lf 35736342732825) (lf 3162479) (lf 35736342732825) (lf 35736342732825)) (lf 106115557187757) (lf 122060220711062) (lf 132507192058063)) (node (node (lf 88859811084653856798556166) (lf 12080783412) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 5570617411) (lf 123709890977949) (lf 2089147))))))
set_option maxRecDepth 524288 in
private def p2449879 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbca690c9bf1309347e5a887e09a3b204468dcbf9136d34665f489529a2f1d8c34786bc9347168c4d185130b46196268ac2db05e5344e0478d0e90db21b44ac4d11815a0c0a609c5a71825343e206855c9a1b071c5c64d0b8e421a824d1c9a30fbd342622f86e70b721282683c5990fbd341604d82f69a0707e435f4d018b2e144c32c4cff83f21f6c35f8bdd97ba264a474c9a511d125b64d2896c99fb071c1798bc5171d324e64987e499f716843f2486d999a21b44c74cf9928a33de4ad88ec99eb24fc4da899299e7161c3ef4c13830a1f8c32d89a39826268a678c35b102133be0e38bb699db0af41134ceb9896267a674c0c90ad5339e15e87a299cb14cc2a44c5b98b62e3a671c5330a95338662d86a299bf2df43514b4d8fb62d343f24cdd84161b5a66dc20b0da5336634486a29213326420d896290df21bc4844869936e21a44b086a299af1a8466acb4f1975334e0648cd185c60c325a7cb4f12c1333e28987a0999b144c3d44ccb88961b02664c4190d41331e29c885a998b0324661c39b061933062f4840d0abd32fe0fc86c0997b14d429b8b6491cb23944df889699771cac4074cb985c61f6a65bc689196b1c8c3504cb38ada11d40784cb182fe025c07749af800e22ec42fc9af10bd220e4418058995f11042b64b5d8896144c3d08985137e2d72656c17d07460f6a655ca0f0ffa2822654c09705e92fce04d8bf296bf2d7c4b44ca786ba0f6243ac8750095329630f868099470dc4650cbd310212d465a889a2993f14cc64ec09b0a95326e2c087de9933106c3504c97813621764b186a090b7217442d4c95889615a2649c9a9179e152a648c86913461f8a647c3711021323604d82f499171a845a8896099131c94643c80d17a72f4c4d94c85978a1a8a491c9ad12450e4e20384c908790e461c9804d072130962938c249907134c26786ae99031e0410486ce98af119c62b4c7f822a179a63ec4d5086d31ee2328c790d9a15fc3c0877f01c6019a63cc01908ca1b343698781041d31de58585b515d931d626a843c98e71e043e84c71807e03d2637caf90b5e2b9a636c2db05ba31ae53887ff151531a60b1816f07e5181e304860698cf17343414c6588ba1b32631c77d0d9931862e38b4898bf1b8c3674c5d88be15ea62dcb7d0fbd31663e9829f0f9124ce499854c923b263448e4c578efe1b3246dc8db10ce31564d087e098a71c843574c51978e2682627c1f10d9d24f6219855c90e321c449e8568928326944a04c4d83f20892625c9bf1279312615e8228988f2e444ae4c45910e260447d4c438a0a1a02620c1e30de21ac261fc68f08961af24a6c1e30de21cfc358488b935a2532432c05910ca222a61ec36906a530ee289865e9873275461489d0986f30242414c359826246a619c7d90a9930c632b8482985f10142354c2d8e9a014a464c86f1191230e4d288c29857308c4084c29804600845db4c2788661aba612c74d0fa5301e3a88c0698472d3c46e4c21969e24d260fc6870d79307634386c09837081c3674c1992be230260bc45f0d9930561538066982721a44aa4c118dc21fc2607c901181b26d446d4c0b8c4e15e2604c91912bf26d44af4c078ea6014a602c9a9113f256c44f4c038df21fc2600c42f0aad2ffe47289bf11fd2ff643489a2914726b44514bfb934626944814bf990d2268c3f04bf78e622e325fac9a712de1afa5f9c5330a9923161b1881090d721ac4624bf18852155a5f7c75700a52fb64ee87fd13992fae4d08be9936a26ca5f3c867136620425f2c5b517c721343f84be18b5e15ea5efc5b90fe12f76433896a978316d45e04bdb8b562f025d3cba704492f6631d857e97af1d8436748e390de238a5eac5b5173124ce4998bd390ce2f464d087e2979f21b449c49638a9a24de4b1898d126d2f3617b8bcb92722f264ad88e0978f26d44994bc596e6237a5e1c74b0d612f063188578977f11043694bbd9722267a5ddc9a3134a26225dcc4490d792ede34386a4976b24744c689a691e321c44784ba7974e23125d9c021003e0bda5d8c45f173d2ebe5d488c6975b1b6c3f84bab935211fc5d4c86d123d2e9e43589a70fcd2e9642e88a302192e8e2e287f0974311442b484ed0d792e7e2d6857a973b1f945bdcb7b11b52e6e3708b9990921fc2467c8a51302233a5cbc2dd06d20bca5cac2db03f20bdc3608b9391b22e464df8968971f106c3524b8d8d0e1a8a5c5c4350aa60c0c1c4838700a52e262d78578970f1acc35884d70e9e014a5c2c6b30d62135c21b4b7f89fe2dfa5c1c6890e461c5a5c0c6890e561c524bac9b1137e25d25bfc2ab00cd2df64af8b7b936a26825bcc8eb12df26344b74b7783f607f45aacb55000d2dd60dc86b496e721ac4b14b7181920c325b7c1f906152db643388db05e92186430809510be001a5b5c6b50d5e1bd40f346078c0e014a441c88316d3012c43bc86110ed2d9e3b186be90b7216c0034b65800e012c42d89ad10e92d8e185899f16c326fc4724b5f90e2267c3ef4b5d92d21af25adc73116b30dc44074b5788be15da5aac05910be26bc4414b53910601625a8c80d169f21a44db4b4d932226fc4cf4b4b840e1b4a5a4c0b30ab92d1e5a38aeb0b462b025a3c58d0b222b125a2caed0b1a2c2a5a1cb43168a2b542c68ad8968b16642c38aea96872b8c57a85831625) (ReplayFast.packedGroup 6 0x2636171839b03f20c2c4c0cbff07ad256e0e28b8c8037272c00d494f939226324a2c9db130124be4ec895a921b277c4a7490b93ae251247ec9c3125d0a664e9890c80eb27144854067939e23f201ac29900e900960128034808b00940224047804a011a021c069008501060348040808700b40214041805a0102009c01300cd00460088066801f003c033401b93d2006a4c6c9e7003526064fb801a92b727d400d494f93f6006a4a2c9f3003524be4f1801a921b27bc00d490b93ca006a47ec9ed0035017602e801a80b7016c00d403b8076006a01cc0390035017e02f801a806f00dc00d404b91fa012a45cc8fd117101664a78058915b253c456487b930221ea431c98110c5001e4ce8006916b267445a4895933a2252448c99d112114f64d6853c919726b4465488d934a2232239c9b508e523ce4da88f2911326fc444487f937e21fa042c90b010923de48588f69143242c450440392b6100a458c95b128906be4c681ae8fb7266c3ed48af93321f6a446c9950fb522264c887da910f265c3ed453d925e14f2201c90d080506be45881ae90ff22bc0d74085911a021202cc88900b121ee4438058809721fc025487990f2012a431c87b0095001e4318006805700ac5c54c7b8b223642434c73110d1311e3438c4698f3004c63d4b77802631e2018c03116ed31d601d8d8a985f1a1c6bf4b7f8ec630fa067c02f019d0b0603682c0830f01ac0c3418b80d6062a0c4c06b0311028600f80a08147007c05141cf8042073a0e5c0210395074601081d0839b00840e640d1805e03420ffc03103fd114e019845288af00cc22b445580661152210c0230841107e011841e8a2b01bc28a4043803a010a020c01d0081146603785188a2f01bc28b409f803e027a03ac0751ba901de03b8d748a6300ec617452f805631f2236c02b18e911ae01d846c88d300ec234443b807611aa024c02b087500d601a80488a5b01dc298452b80ee14aa16cc0770a5d02de03b852c804f009c05b40b9804e02e205dc02701750b4e03a82d285a301d416842d780ea0b5a0cdc07505b101ce039819a808b00d4022419f80e6067a023c035008d0676039819c886f00ec5bf40e5806e0392073c03701cd03ae01b80ea81d300dc074421580720852107c039041d0b560158436817b009c05e41ef80ea0b52014c02903dd084e01c8212842300e4108443d805610f221cc02b087110fe015843e83db00a40f641e9805207a20f5c02903d5079e01481e69b5f009c6d74d6589923592657cd7d1af50e4e01583928dab0c4418681f10fb232bc36a4dd78b2a33a26eac27105a9374e0c283d8872f01441cb4dd18d0219ec0cc85d49b9f140427987d09b9b1f2c27a87d29b97116c2bb4979931a25e26e4c7251b8337043f14dc7845a12725dfc1f1177d371649184a491bb269446e4dc383c21ac24bbc9b512ed37064d989a08e831d043a180529103220402c4d9d88963672211c48109060fdc2114dbf8be20de44084297852e0a541854dbd812e0de417a4dbb82660bd26dcc7d9061d21f6025894f10f936de392880e988b0b6c064830f19f215ba46ac19707e521de622805890bf217c00342bf857e012c43b88d49b6b012c20f8879122326744884db3851a0a2c1854db1811e0bd26d7c089027202ea6d6c0c9143936ae00a808b06b2200c12a49b3936a26cc4074da98da607c41874da783f61a4c35f4da58e4a2b7a6cecd9d0d79368e1ad880e9b431cc46cc4d218f4225a669089689b3f18bc2bb4d9d8faa15b26cdc84f0a521f426ccc7a3101e365e5f48986985b10c4357475b8e9e30b23acc75900a21d6a48ac9ad1229365635186a70d16107a6c9c20b06310f260b7817317110f1e1e48061078d364622587df19d615ba6c7c9b712aa17c4408812d0cb5363606485930ad9362e23484f109fe1f326c4cb7b05e5361e30a861300a5361626e85689b07144c3b187250f4136062c18ce49aff1f845de86c09afb1ff44028aa49af72c246bcc7ff152935de54e836315692e165c2802b0d6535d6269852a93270b8c1cd830a88e7264c3ed447188e611c432c4d73981211fa60ac039182935c62dc8c029adf27b40334d6d8dda1ada6b5c2dd05b629c26b3c5af0ab534360e38d671a1935a60b7857e99eb1a1c3448b24997332e467a8ce8983330641124bdd88961f6c5ee86bc910326b44404d67978a0bca6b2c4070961358e58285c51585311e35e8c470d4135863ed8cf50ad125fe4d6897e9abf0b7417949378a9224dc3524d5d90661fc26adc72b10193566390880c9aaf0af43d44d558bd223126a9c9b710193546398841b19ef20346108548926b269449a486990d220324b0c9a512c1226e4d2889a923f33dc48f4d4f9096304248dc9a5123535362d68b5691df242c4774d4b85ba0d7467e4d498d0e1cc464c4d478836153a6a2c5690d7a350e4b789429a83262c4824d3f8db61b3a69ecceb0fcd34ee0458578931726344c54d398b1634de225851308f131463ef8c510a912f260f186df0d6524e649c8bc905e934d62258c1e99b31c8c66c4d338dde1f4a183c3070d85221644280589a631b64357495992b62562697c725101925d64ba8716985730ac1794d2d8e421ac2695c3691021219e43389b310192f9e5f389a09a531f843988b509a4f1a1c65f4d25972226c2691c9bd11c6)) (q (ReplayFast.packedGroup 6 0x3a5247acae706d238c459182dd05ea023c47a8d2b136e2ff46f487e291eb0da416e82f5011e0d945738e311646049c50689dd0bd217bc716855b0abe21e447a8581086622441a987e315a6376c03d89a902aa0534050889f007e03ca1ffc3fd15ce294458b82dd1c560da42008b3f1d4a26dc4d888dd123623c46af82f513362c8c74d8a311c6e3a3416e88dd05ea28c40488a511abe06f41b2891b141a27e44ee8e9710fa39fc1ab88d10522091c34a888d0a720ffc57c8e150de61bb44ec8b3a9c6f023c0dc8ae71c6e160463785c515a600fc2868e21081a120a710c481089638845964e378aba10342198ad30b4a38da752cae714a2100459f83691a5636fc40785ef0e26237c4708b7310d6247444f8ea50e5e3a9e4008b349d4b2b9c50689f913ba2da474d8a311862160463785c515a600fc74e8ea105263a8e14682269d432d4c74fc507088e120274ec15b02a203ca23dc507088e11ea677c15f0c422d4a618c5e90ab6155c677808f081a2b4c2d2803f18613a6e1968a8b07360cfc55e4cef8aae10347408d6f164633bc59647138bd228344fc89dd05ba357c1b282f5037a21f404788d11ace156c2af8af90b0217242e2840d14622b4c048803f1cfe14e422187131d2e0d5c74cc8f51236250423d864b0ad13a5e0ab8dda8e270a4412387110e26100c457440195ce0b741b48e31164610044db88dd17fa0bd43f1808f1bd316042d18de90ab910061b48e3116462b9c6958dbf101e17a42f7840111c626ac3f18e958b02168c7408ad288030da45738e3116460b7471688f5141a27e44ee8d5f06ca0bd40de887910fa023c44888d10ab6157c2c0840d08661f8c56989a1134e247474a80a11cfe00fc23f840107fe11ca74ac07b00fa0d5c23982910e21252e2fb88631295236e46d82f49d2700444974e9191e60d4a093c2dd06d2049a747c5a70fc5049e6df89b71362237447881269d1b36fc6118dbc9d1726ec4ac865a9c1717bc7054e89859a1f4a743c5070cbd3a160478d668e231c441234e8389062802740c4330aad39fe6af83651cfb06f45b24e7b885a155a6edc2dd06ca0bd4431807b114a04321fece2b162e29442f58d2b136e2ff446e8935141a27e44ee82dd06d2341c6af8e4306ca0bd44cd8b3f037206f404a809b164628c46ed8af90a663604446840d07fa1acc42d86f310ea105c5694e798b7a383273bc537012a152a73ac96f110d39ce2758568882722042098b529ce31a245334e6f813203d2736c6e3182d104e43a841310bd396e470889f179e237c48e8b730136166c01f841b1cb630c66188c709cd737ac2328b8484a706d41294e698fee2c22725c35d1c95399e2e88df09ccb14cc57c4e63957a0e6c5454e619272338a72fc0db0b75317672e820b0afe18e471f45bb8b76317272ec20b08ce38fa72dc41b0a9239663ea8b8e9caf0a3c14a8222882714d420985489cab106c3534e538b7235ba467c10d119e091a728c68915e1393e2e88d6e9c9b14d434a888c9c97026c6e98e49981e0bd2723c5330ad539161ae817d07b1390e16e8367013a0bd2720c16707e538fe009800f0071049e17a812706a538f601f82269c0b1acc35781b11c0938ee03d810c9c731d2435a4e378a1a38d601f84829c671b643584e31838e236c6af4e2f838e1a9a716c8dd17fa0bd43f1808f0b02156a715cb091c531fdc5a04e278eea1b326edc5bd0fe21b6c376832d067e2cb46ed8b3a86cb0b741b2454785ee1f542a386a49c4b06f40e18cbc9c472f1417b4bcd81362f3464e4e218db61aca70fc5350a6e216a70ecab10db62aca70dc5130b4a196264ec59b1939386610c8dd49c2f0fdc22b4e158b5e1fc2689c1c71a25384e4c88995146238461968a8a9a27257c60686a51a260bda707c5b11c1b036c2bc4e0b8a1a1962704c17707e5381e35986af1c0b0a040f34e03990614aa1b2c3651c03070c1794dff857a26426edca8b1bb62af26fec2bd0f4d37ee553832714e921c6438899e9bf310340dc86b29bef083c6fac01903622e126f9cdf315b216145624df38b06162c55f4df18de61fc26f7c2bd07ad37b627f84689bd71b6c3664de988662b4a6f3cad3057a33326f2c74b0d5d378e216840a9bc313c42954ddf912221e26eec7f5166935be37387f0941328246b74ddb86ba263615e898c9bb31fcc583499786ba265a6eac2e3061536462ae84050af5362e27984fd094114461cd836307ad142e288850b110535fe064856e9aeb2a0c3958a7e9a4f00fc1144c7d82ce06725c5c75b00a610d435a49fb854a0aa40db49f784121b5a4fac6e30d9927ce01d80370af527be0b880ea93db061432e49e793ce27a659a872b1645279e59a89db1645279667a872b0d41278e59a8b23157a0d8c65d49db8d121a824e5c9cb165e1cac58e49d994622c5c5288ad30b4a275e289803f0901274e5918a51165a349c54549cf939e274c2d185a91445274e56285a71435273e5898a2d0b4a2b3a038c42509350096038802493971c943988b1a939329fc4cd8a52938b28840648a7a938726d454a49bf8aba05142ab49b5901e0da452f49ad86d21cc44cd8c23101d26960278120933b00ec01c86d68acb11cc36082738aca0c3a0d9c1b304e5266e0e38b96933329fc1968a24932f0b740e382f2932b0e6c1eb4991830a0f72139c27303cd) (q (ReplayFast.packedGroup 6 0x10e43980429bd316fc6f44e198d1e11ca70bc515009624b2709c5b71c1937a63068e809bb7026c2a64b578b662d5a6b0c6bd0faa15a2507c5a51c2d2766327897b10ea17bc39a880c92f717c4389c36d102105ee28985a51c36382c32f85f102f51c4615c87a88ca325546c78e0b10e9193e1b5864d8e6e203a093c12714dd0a561478295044d1926136880e8acf06141ed456183f23752200c69303ea1afa10dc407099210e2093c1271c5629442008b3f04362c8c4d6899b1676238c42589bd08fb278c1fec8011611086e5288401167e0da45078b1713be086c46f88d911c2238c606891d11e2227c4ac89bd120234ac6df880f0bd22c242f5872115ce3ac456983fd0b0215842d28557146210b421a80a70162243402981db0d621bb459d87251d4d0ff62f48b170bd62b9c7588ad30e420da44048a51141e277c16e83fd146217247618557014e02c4206842d086a243402981db0d621bb436d885716762cb41e785130c9211e430f8441089615dc57c43fd8bd22c5c2f58ae71d622b4c2f7836914a228344fc89dd05ba00fc23e8c6f0ace27fc4c8839d073e0adc1fe45678bd22c5c2f58ae71d622b4c528803f01da2af4324884b0c9a2cec079856713b111f62f48b170bd62b9c7588ad31d8611f40478b3b18e2212c0c28abc8c932c5c2f58ae70e4217bc2f48a0d13ba2af44258b3b0e6e1c94431887d115623443248a310b923b0c2ab8e81014e10b4569890d0a26068432f818700aa054412383508c9311f43f487110d5d11f63888556843729442008b3f06d22c5c16e8b9704362b9c2f58c8d1a5628c44db89bd11d221bc19f832d1ac22af210dc36905ba0bd40478b97037229442008b3f162e23d4569897b0c3e19442c0864f0c9216942c5855d1a5628c457c840d136e383c5c488e9123615dc54580bf08820c3c10d847c8ca325ec5288401167e2e5c0dc836905ba23d4569853f141a27e44ee8b170e262af432885c918de28c431186211b7a06146ed85ef0a1a34ac68c86609bb73ae46ed8b53073a392a328cb9703720da416e82f5011e23d45698a51141a27e44ee8b171d861574695840d136e26f448d886f1c260ac410f847f090613a4328850d07b20e6c1cf8a8b16a63ae41968a308e27100459f8b9703720da416e82f5011e23d4569853f162e212c59d85131c3217246378a310c46188401f87131a5626dc48d87111c411c4e16e8dbd172e06e41b482f5011e23d45698a0d13f227742f485ef0abe3ae43888b5312322ea41598be9131e33343898de89c332c5c761855d1a5626dc48d87111dc125ee5288401167e2e5c0dc836905ba0bd404788f515a6202458b8edf157a215c3ce897b0b0216947618a311a5626dc4de832d11d221bc6b0ca8b1c260e6c70c497b94a2100459f8b9703720da416e82f511ea2b4c29f83650d3228344fc89dd162e3b142e48c6f146236f404881851d1617bc43e8e7f12f614e422185691ac224fc34a8be90e7a203a745ce8b1a553b16047836914a228344fc89dd162e3b0c6958ec5137626f4286850712b221bc76b865b1c262da40be82b116a53b7e2008b3f172e06e447a8ad3162e212c59d8edf0b4a3b8619f8a309dbf100459f8b9703720da416e82f5011e23d45698b170a2614fc50689f913ba3b142f485ef0be23b0c2e48c6f0abe28c43888091122e39fc6258ed891eb1bcc21986b288032c5c754840111e915862c08d670ac22be4219858b15a53b7676084789db71a540034ed988863b2276bc1830266196a76ac4331d493b4e047855e9d4b16b42ab4711881a10cc7528ad2835b06b43884ed18252252a767cbe911cd3b3635886b50de60b52611cc231a553b2e61182f49d9314e42b44eaf9712359c0438eae9d8f162c5614ec59a56346432c4ec38bd2156a285c06f0a153b0662589169d7f1b9c60b4ebd8a261e9a75dc5b916ad3ae6654836516d13ade1ae8dee82f705ec4414eb589461abc24f84d31d6713c416c4eb18b8a3a02757c5af1ace155c7468027080a179c02788011d5b13dc2584eab8e7e1aba754c5eb1a0e2fac6954ea58a2638d2750c8cb048d2f0e36c8bc29d3700fc23f4e9982da023274bc18710f622aa74ac20d0dad3a3609c8089004d392e16e835d1ba60d4c47989009c2f00fc2408e1709050d9e16e83669b771b7460b436786ce36ea654c2dd06ce32a271dc2dd1c95049e0938a6e9c6f0dac407826306a130c639d895a96c707e45b187e093ff0d8c6e948fd93fe003c009801111f9049e0938b08911f163457c43ff8bd62b5a1fecb691d41049e1fe8ae714a228344ee8b1705ba38ac1b483ff024e23d459f888f11be236447088e316e624745b088f1113e26f41a983511a56203c13185ef10c622940aa830d15160cb45188c310b021714569803f01e603c40bd8e3a82ab055403f810c911f2b9c47a8b3f024e28344ee82dd06d2357c17a899b164637a44db89b1137a23a448d88f110de0d4c4478e371ba6376c55e8155061a38b61938a8a911f01ec51880a1065a223c54588a3061a05540864de986d20b7417a808f024e28344fc89dd1a56203c2f485ef1ace156c2af8af90b0217242e2840d14622b4c048803f1cfe14e42218e9906ca21f44688d5f037a0b741a983511bb601540ac87111ac123d657383691c622c8c47a88e3137a26ac69587e30bd2) (ReplayFast.packedGroup 6 0x1cd41b688749ac32e446258d60a0230cdc19c804482370e0408d8148a01f0aac1e680630f2d40362d78556a01713640a38052a013179c4028161026e0482803c5290b7e19ea802c6e5200708143674cc98e723322800c5f91ea13eae2ce8faa9fff14a442786849ffb008c01086a69ff71b3c3668459041600ea7fcc04b12fa1cf27fbc69d1e513fd63f08b7d196d3fce16d830a9fe3060c2f6865a9fdf1d8c5334fed8ac20c2c18681f90192289a2b0caef0ac22a4a764c4950a5d0fde15d8882871f0fdc764400980120e3a788c0091e212fbe0048bee9e9f00247a74e5d8012397271fc0091c7d31760048c5c971700245c5405d8012017202dc00900b500de004803680bf002402f4039801200e24f9c00913e500ee004803a933b00244ce4d878012361a3adc0090eb51d060048740980f002460346078012181a5c3c009170d2dae0048b6a80a700240294feb97d211cc4068dbf07f617bc2f58db496bf2d7c5bf4fe989ae10e27f3c18517f53f9609d81209fc7096c1424fe1827e0fca7efc1410339362616d8d890fc12d96181833703d1129e1b8881688072e8422784a7080513a62b684e90ad5256e5c6895b16c9395e0fb8e570d7d3f76063856b02a603ba652c56b194a03ba7edc1770d013f660e28b65837e2d927ebc0c901dd3f5637c887692c7026c4b14c2398462e5a7e9c03f1c6a3eb423f4fd18e760dcc4074fcf8dca306a4b1c41b12c63b7a43bc5cb0fe10eae43b83aa9f9b14a47a44fc1807e3f027e5c35d05ba34327e4c0e306313b7e0e38edf0fae2e3a7e3c34b195d3f1629087c89f8706140774fc1888a11fa7dfc5eb1f221f6464e4fbd9a32323a648cc9112053eee2f58ce49f730a740f74fb781b616dc6054fb5857a0dc46cc4dc597d22402271c1930cf90a4e2718dc485170a4c14583d69f671b643594fb199f215b27d7c2e70a6e11ca7d6c4dd0a312fd65fa83029f57106c64c87d50a99391e01f88e711d623b45e3891d113e22c46728e3501e6391c2f48505194b05dc65246d591d2250436a4fa98bd219ea7d3c83f1821380615e8ebc86df0dbc70049af935e07fa130c26116c93e962f58d2a9f4716c42ae4fa18dca1b3a7cfc8b503993e764808be9191d3e6e2ce87e29f3317a433f4f9785b60e8c066830c9cfb070c73e4bfb8fc62fec1ec4ca78736329a7cac3711df53e461b8809b0bd63e42743c6211d0d32ce299858901363d0417a88d911c2312c44f8cb2993f1bec1a149398136162449c8c9e9f271fc437a83429f230bd446e89b7191d351e2cf8d469cb7026c72d4f8f8b6a15e2472c0f111ca0c3a7c6c1f9089631127c5cecb101d3e2610786d69f0f1ce471784c1101919361bb864c9f0b03141864f838fc633ac2b649df8be62032004c00913bd3e061ef83029eff0fe42524f7d91de0c3a7adcf5b11d923e6066856a86f7218c47c837a9ef7112c6c64f798b4632227bbc7e11eeb22244cf4bf586b63702006c1f917ea1f82005c38b06050026006800b00121ff40334cff8ec61a3c67f4f73853e0b4a722c39f1c89338e2c38ce29ee30f6c09683d69edf04ac6714f6d86d2370234dcbe90d3620327b5c7751cd91a6e5e384730d36152266fc1c719be1f82483cba9120d3da63668f678da61e041074f658d161a3442d4e5b838e396c17b4edf838e106c5c782f70faa3b7a7b1c9390a9d3d86345868d16c92f3e225803f0136162429988df11b2238448e8c4b179e227c2408c950a9631c4282861f0bd205dc7afc6810fd219f24cac2bd13293d764578f5b916236327acc1851eaf0dc43308d19102d3d5620e841516c93d4e44489b09ea316ac2ad4f4f8e921d1c0294f4d83f21a4418780cb000d1d7e027804d0ebd3d2e2b68d430d810f4e0fc80c9089600fc6c68943128e21ac45088ef044e03cc1e983109e931be42514f47889e11445aa438f871a0e3c0294f4591de1f6a6edc5330b12376a7a1c9b7101d3d062998589013624e42a6446b880a11aa79fcee516113cf62c786211afd3cee0648a309e73162464f4b6d96da239a4c6c36313193cde3d08bbb0fc13cd60f186b09e670dc40e38f2a9e63257c4c34ed78d123b5c66c4f2f86ea05fc1ee4f2d861a3c5c1d188809c2f203c406837506e612f470b4f2b92c223743518f298fae0bca0b3c16700e53c9e25c841e9e4b3b5c3504f2386ee1cec4074f218d1a0b7c2394f1980663c6278fc5af0aed3c665b48f189e3b25a43d14f1b82d2039278cc4e902be2d4a78bc30d05260c3a221c539088615b278ac09105c20bd25b3c68f16cd136e35586ad09b53c4e2178ea49e23004400980369e1f1dd43674f0d936e34aa785c8011e1335942f34f078af613f42984f058b52164c57a4f03886a34c2741c06f00d23a0a780c2cd07e53bfe04380269dfb0b343e74efb8b42026c5bdc7e316f60bd277cc5871c8d3bde0d28261048d3bd60d481cc9a7b161c2998d3d0ad53bce0dc8d2c9de322844a34e4d8c8e252a430ce4d0d2e2182438c7e10b0e14cc43848f791ee26f2777c7e116093bb65e788ae9dd7359c2ae860b1dd31224773c40508713b962fc855a9dc71a5c0034ee198162bf266cc1c719b13b7e5e5854c9be3172c6f84ed796e6221a762c1c704493a2e04785c30ab52fbe3aa8bee9cff106c65b4e4b829e062a710c60d0ab500be019802f0ad9)))) (q (q (ReplayFast.packedGroup 6 0x1c420590a5098e189c25944cb94a21f74569870b0b5230142168de3011e157c26585dd09f612ca8a1c4650dad45066a685ad09e601c289fc29d0f9d44f6084808ca277003c009890c9cdf05fc737513981c215fa3c3c7890f0e3c4289bc77f0f023c4289ac7d10f9209f416851338a0a1f42898c8b510f144be3be883b105d44b615e8d98a2571194233800f0075006e009800f0022006a894c57f08ce4282068c07901a10d861b0850aa24f169c648910c9f5b11fc7d68482a247448c0a290e90171448e89180b9224b014c21a8556a247013c09f80b70cf9301601f87e7180a03c2890c8a113792e9e01f8ba6a23f1b3c1068c64a23b13c4234511b8bae156a88ccbeb1189445e3c6878f1e2144565968a5114de2f2459142d385360b4a1c3c389070e014a7ccc371120626dc1ec8c8f02ee3e62889c32d065601120b3c68502ce19ea888ccd9178a266a887c1d70d65443615e85669bdb1b3c6f686d29d430e6c750425184a20042819c06513f61b5c36786dd08d1080610582010e110e063e2867e86ff0e041bf8052a0171b74632426f84de40ca655ccab201540466559010801332ac0044bef99562fba7a7ccab1e9d39766558e5c98bb32ac62e4b8b99562e2a008ccab0021003e655800e802732ac0094d879956361a3adccab0eb51d06655874098f332ac63c4c079956301a303ccab0c0d00ae655802a970f32ac5c3404599560112023ccab008d10de655843680a732ac0294f758a663dd4679510b83922e3413782f2a2131b8c3bf910788ba1b42882c73f0e3d185e3328616a20732ac302860100a544063f98e68a05b1a2481650ff85020c0a749ccab00263a4a87ec4fd0a02337287dccab1b0e1d7287ccb9116c232fc3eb830ea1ef0af411388c3120641fa268c67f0d06134405b4ea19d421f8280bccab202d43d66e2903aa1e717ac6ad50cba19627fa878c57921df021c0724c1998322eda876c4490a0e1202875c2a9041d3b7676e856ca1d332ac305860f00a5439e2c58c9480eb32ac008800f002601d2872ccab08663a0435786b3137e136414080529a87112c2c98b7f1a8615ba871c4f7081212ba870c6e90d9d437e0708318a15f05a485750dd827e01ca86dc72514cd436636c86cea1af1b7436745418a821a9286ac1f903f6072a869c1990d053a864d5886f133e2d844d088f317d20d8c17188c52076193c6ea835306a21314094872510ea0a2c0d58ea0a1a31a245a650cf85c63dd2866c0df00b511ae39085050f9108e62358cab04720112865cdc51189432629985851aa1431e05b867aa18b064c33f50c3824e2952860c27105a142fe2da8576988f106c62350bd841a1b3a85dccab0df214a42e5867b067e0cf40228f490942101423650b98836112c62350b794aa0b8c52950b59ea62032859ca99038e28da4e4c9c9146942c604d9080a15f022c09050ad94ae294c5098a5521570e6c4ff4f119956003c78850a98d0e1a827f7ca691fde2992853c3ff15f5429627784c705b1428e06c8578a06b39d468b4c0f932e303c75b4ca585b614cc064809b0b122dc447388ed178e227c458854b0bd232925b6cb6d16e1251665580110026003c4a25005855238fa735c0e30af138fe6558e3e93cb0ffc40643d38b260f4a3c9c6db1cd51e4638689e48c331e4403287928c2f185c02786189fb3168481a4f4780423f62019c0331e8d38960108e2498b7167462d4e9780d63a5a735cdbb1cd53a1e2c58e869e071d347814f278b2a1f9274fc58b1d3d11ee2c5847a9c431e0480243f98b563882131c3f91e4d06b613181ac84a70a84129505389ee414a78dc08b1e35319663290a19956003c00980111339427e053808c982b32ac60a4e3f802238fa650c5990bd6328284ec8a11275426e2cc8ca2a133103435b50978866157a84ac2e3061d424e2f58d80a1230dc468a508f81220bda846c72d1105422e0d886d29a43144c3b18d2116fd422600a8026a10f1d8c3d050858b461f7a841c5990bd6321a840c3691f1541fe1b18994a0fb40ec657507b86d2203a83cc26b04ce088a83bc27319d13df67be8972a0471a1c811507586c640ec6e289949e87071c7178bc51abd3cce1b88f331e8541ce00a80baa0e30e6c668506f97761f9a836c4511e7941ae398880ca0d30b6c187506785b626dc474830ea0cb106c831c5eb1915418634681a30d45405680a877298bf1df462f505f85b62dc282ec33f0666009a82dc017004d11ae7a4846b0941416660682fa84d309a413783dca0af038404650558d0e1afa829c4090875414609783d8a09f0dc416d82f49b471c846d1504d82b6220a433c867127d412e1ba90498bea2042823c5f3082e15221fbc2b507ed41162998c50a087026c17d4e7389da39ca820c7fd141140fe0ee8302989300fc624503d8e62321a81dc363101d40e626f84ed0f412d2e36f8b4aa06f0af41ee48a7914e062281acefb013630ca819c26907ad08ce1198318a0631f7c5be86a496bf16445af502f82f20f62816c72b0d45322e3988c8aa0571c9467b50299b8a0f62813cd830bd6261c5f48d2ea04b312c64a50238bd6106c6454c53881a314c40650218e421f3280fc0b30ab540761b18a70a0370b3c3e54c85838e32144cb42738fb209ca80cc1450a5e005c05c501787060e14029501590ca260a809c80d1022) (ReplayFast.packedGroup 6 0x29c45418a3506c646e27c6cb2714962b345428a2b1f1a2bca6a1c0c91a853c2e2b8846897c32b445998b2b15ee2d7c59c423782e605ac785402990021ff42068029046e2f8437f86f90fee47168e883b323a92f8615382a3036e00a43fe840d17c143f65918b351fea2cea5f0c1b923262c8c8e486a4846f00a41f38d650ffa01848e28019002a103421c843b009e133c09085e721fa08dc0dc87f700c200546be8b23166a2d04816872b16e626e481d907b157a29bc19c83b303aa03945f091a0846f06e43fb829d05561c0438387cf03aa2cfc11b862710aa0ecc8ec4237a3262c8c5698af90b2240c2014c2ab005212244fb402987ce35943fe82ab00c2471400c8015081a10e40278051099e43f409081b90bce1fdc4fb84690c4e15c42ad82370dc21ba401480b3186d46664e591d7164130de5918b3515a62d0458b8a5114622cec8168513007e169461b42378fee466411b870aa3b31fdc6be8b3f15162d0453783691b1146660dc829d05561b943e7802910aa0cc44e78b23166a1a248cc51c5900a47128ebcb330e462ce28c6cb41231a1f828eaca5116822cb459a8b3b1516279c0fc895d17222d9a8e2c3e7238a1ab487e88011ac947365288b2d167e2d8c54551c587ce47142448019081a10f41c991c3009e43f402880150242179c40087fd239947465288b4116462cb45528b35157a2cec15e876306c636828e6c011055647341e391d10dfe0ccc01451d1802227dc8e851d3909e1f3a8e8d19303722cfc5919031239f45c457351cd855627dc0dc83b32326278c3528b2293c71fdc5b989b91afa278c5a051cba0762af28e4cb73134e471e3f08b3ea38b006402482d50d5a132487ed0fd238705cc0b585e6a1fb004460a84ad854606da1f3c40d100a12b43fe83e7092a1224219880100c601941e683cb00c600542ad91a921fa0c6c8e18629064646928e1c57706460c9c38191bf109e401a8dfc7f7233543f666e90fd09f6179a8d4c13902410f9e031880500ca1ff41e683cb23521ab418d91bd07ce18a48df91c18dea46928dfd1bf0de2469a1f3c06300ca0f348de83cb002a0f9c19391be87cf019403183cb0de2469c290884f0d0240241f384fb0f9d2d1e5a38acf15ea162c5894eaf9d5e3c7a8dfc3230e1146f60328063002a200410581b721fa095c02681210bce13dc27d8cdca353018c40280650ffa0f341e58019002a103421c804f0992133c09085e710021fdc314850121fa46748ca4ccb95f22cb46658ad2a34b049c5524c3d85ba30f27a1c3691e8512b6402806500c6006420691a50d5a46a425484f7095a13bc27c8ecd05aa125437b86ef0ffa0f341e5831b0aee1fdc8ddd1b307d319ec1f4867ca3730af43b187251b3146de34786bea36b2cf459c8b33149e2a2459591ad8ec61a3c00651a9900a019403187fd079a0f2c1938805234a018c03287fd079a0f2c356840d235246b431c86291002080437b831b0fee46ce8c3812723572a4c2998a908403006416a8201235546b68d680630032005440085e70c32048402782d50912124c28151b1803200542f38121009e0b548d7c495091215da8d6c6ad00ca006440086dd04160b548d5c1b700a2095a8d4c8050ffa469400c86ef05aa133c0318015009e048403283cb0bce14048ce51a7824e35f28d2c80500ca018c3fe83cd07960c9c8d25189a3122b6a8d2c80500c60e4c00a8019087a013c090840d0ffa20043fb85e7234718e4314919aa3432b4c5288b3516822c8c57c8b2d151628c4225879103f2032487c895ca33f464c352879114ce071c524519d87ca0f843e7519b967e2d04447918d0fbd463e59f8b4115ce463c58b5199967e40c4591519785a221543e7519596822cec58b8ad3166a2cb44f38f311b05464e67a8b1b0d1e2c628c8d19315f146168c28b36a30f2d045a19187232246143ef89a1178e464e58b909315cd46165988ae3230a2c4a8c8cae1166e2c448c7c5eb18a146364d0895f13cd223e58b888f167d462e3ef8b3ea31317ac5854583a312160c50e858f15b1160e2c18589144546265758ad50b36287a8c3caeb15aa2bcc57891858bd640aa8c1ca75150a2a0c5408d8314f946065308a6d14d629a45338a5b14b245fe2f58f78a2fb17ac557517b899e0b528bcd0dd0cf945de3fe8b40a2eb1c8c8b9c6891e49318e3708c62a1a7112c2998479175222ba82ac84f21a52ef682a8bbd0fc145c62cc8587162e189c57c516f874a0e9c5a9516d8e2e25dc4b5516b83ee45a63b786bea2cf18cc317913b802244ea8b2c4cf09aa1a1281ac68f2069458e3988ce0a0ef24fc473907696f7157c2ab808f0b022dea8b0cce515d1457e68d8b5a98cf14a4633515d8b7e453a8adc2eb1111456636686d70dbe083a837c2bd20dd16c62d8901e90b320bc3f98858a2af02cc7d1506f8b4641bc66651558dbe1b3a8a9c2a7041d454606a8348a29f1b748724eb79b8a3ada4ebca4f145e2ce44eb8b14a1bf083418c90df0aea27da8a6c36920f6452e47b8352a2930da46db51478aba26fc0135145a14a437c1e0882b22561b5a883c78d220d3e863be8fa0a287119401d50dfa14a0c6486f9117228600da8a0c5a10b3a286a852c3c31f91378e1b883d88997061458b44c78dbe1b4a038c0e3017e0c9451886d30dae1e1c1918045099635342d684252282)) (q (ReplayFast.packedGroup 6 0xc5404651ed815a02ac1c8828500a5241e09d861f0ffa01c448386ed0db61bd437991ed1a8b2b9c6a291f395a6161457c4d45966a2b4c59d8af9165a112c299868f0ec635128f6c3c70c4e461e19091a4920f25143fe83cb054e0aac0328907230e482436b89e2a30f241c3fe813b005225141e583c700e2461c24a8489084e481c2bd5187928a0f2c0328627078e0c548c383292349461e1a485d90dbe14c42bd49078ffa04ec014894507960a741558065078e01c4483831f230d470e8e787dea30f25141e582ab054e019490486d70c8a0f1c2f1840d062a0c74748849509261bbc213885300ba059c8c0c0a901193a4659f87e1134e24745738ad314a228c457c8b2d22e2112c74d4907878e0e64313831f23c621543e7831d120e2aec58a8b3d149e28bc8938b38920f0f1c1cc840d062a0c744838495091215ea483c5d9139e15ec220890713af2b9c5528abd162e0d8c650413b928a1ff41e580651aca00a414e82a305560f1c03886ad073210342f387f7235204ec2ad853f085a10cc21a85810fde0174045811900a60974142835b07220c7418f89d70bae191c59f8b4106b61f9c6e089a1134e26ac5f4891d10de33c474184c517da252c09783d91579275e2c0840d200215fc8f98441120e1f9c4d3891d1d22275c568509f953a1c9454f490795722b3c5898a4d166e28b401f910d120e11fa748cdc1186f2cd43928b3a928b018c6b291c282771ff41e380710d5a00a41cc83cb00ca0aac1538d650bce04248d4813b002e022c08c894524121b5c61b8ecd064247043f787eb099e19ea61bc6ad081a278c181831f06b6472403982d5092a124c377867d168646148c387e70fb246ac74889a0928b1ab42bf857909121fbc16a843b23921b6436f830306923edc8c0812715222a8c5468aa1152e0dc4650413b879601946b285e723520a9c15586ad00ba40240908405084e10ac09d86d7060625144f186ed238202dc7af49e395ce2a9459a8af9165a29bc59f82dd0d1e3dd24a2c3c711fb0c542bf43938b6a469214cc29915462b9455d8b3d145e29b416e835d1df50a665738aa5157a29bc5188b3f05ba3e5211bc065078901c640287f7072608dc01487fd13c60a6403883cd201e019415391ff11fa189c90489450b821b5c19e91eb09261c124a2c40d23d923f611b8071079a019432291fb1ace23f41e680650c8a0a9c807840d232a359c8d485af0dd21b5c03a85752286427c5918a51186e071c5374075a03e156c87780ad228615ea038c237076601c44a28074a1671ba48ca407580e208dc03a840d242530268598a548e17302471a4075876601d4908407180e20c9c749849506461c2a749c2371216359427783e88e0316ac9054071876608dc20680712426482c24a85af0e0101c611b8071173e1b9c10d87ef12152e7e206919a921748142f34071876608dc9058d4d225616bc385857f2272081c788805f00e22cfa14cc9e30ffa08dc2068299109e242c1e6806505560a9c14e91ff0f9e189c2499201173e1bec19f91a0973f1ff48fd490b8532278c3fe82370766242c4a2c6292275242e1c989e305320c9c42787fd046e1034803821b0bce46a49068ee48533278c3fe823705320f3403282ab23c6467247ec489084a2e7c043805c8533278c3fe8393046e00a420683b3241e485403a86450a0213cc8ce40758b020ecc31c85af0026003c03a8945063623f414c8e9312160da43958dc0a42b4844909c3272335484631c8013001e27ca907c327046e10348cd83b3081a482c906c58123f1482e2bc85771e22118607084610075278e3fe840d13c5482624491fca40f038402e5205a352156a901cd7d157a29bc4f48c8514a148063719200846f018c11b51ff8ffa0e4c03280611aca179c8d491ff0ab548068fe86d6a3ff1fbc8fd51fd880a11a28fdc40d231947e659f91df8fbe26844af91dea3e7478c3e787e910a9478e24984cf0a5546fe1c88284872720141c941eb83d60a127c4c6e91f11272e2cb8aea934b07e45b347b3966a2cec8ef8af9165a2b4c4ae8b9116fd10f6679859d15810e4e3fb91e323b60f9c1c9840d0ffa47cc0b585e323ba125421e85030f661be437386188f67178c2bb87fd02d60f2c1e687b30c321bac8f5831b1682461409389cb1522420c54b443d8026003c4d2843c8f6715dc3fe83cb0dc647dc28187b30cf646fa8fbc79b233947ce3fe91e3072600a42f38173079a0f2c19391f2a3eb2c8c5738b3515a62d0459d8b170d1241928f9c7fd02e60f2c8ed840d2346004c0078049092a47ac4f991bf8ffa46fa8f8caf9167e47bc5be8cf2a3df2c8c59a8cb7167547b687e8b3ea3d70f948f651a9811246a28f2c53319fd46165a18ae3167a2bd42999184a3c70a9c15583e70ffa1fdc36b91d723ca478c1d991eaa3db0f8c34251eb881a0cf48ea51e9936e25848ef4cb596422ccc65a8b38a3cf2d3c81d51e5a3ae1fdc1f382a705561b5c3fe829d23b61be43e7884920472c8c5738ad316822cb44f49023162d478e20691e18ffa1fdc4f1c9e323bf279c5a051dd809210fc00b89a4a3b7124c267843ea3af10348eb51d9a01219f28ebc7fd0fee46368c68b3ea393013c028839487cf12242028048805320141f3823700220a8c60a80290d5a06da6a1cad116662cac57b8b39145e350c54451b994e6) (q (ReplayFast.packedGroup 6 0xf9a5f0cb31167a2c4c5678b29166e2f842eecd971b050f9654980c9142d0a760f586ad003613542978ec91d9a122424986dd0dee1bbc3fe87f705390a8e54891ab18a10a7614e82a287970f8c1f2868285470e648bd429d89aa17740a2861d00a60a7418d832501790a76429868302ca43741e582a705460a741428391014a06dc02e45dd8aee186426a840d1a7617fc029913f07660ed42ee519d8b42161c50f45dd8bba140c89d513f90a61a0c0b2807307960c7c151829d237d34ee30e91b3028f051c1814ca595ca2bdc5448a6d194a28ba0f5c80103d523de47b8350973f0da41b18a56963f2a644628ab083d7006c2ed81ea87cf0f2c42a82ab227d07ae3fe801b07ce180c2fc85e9081a2e7c0f586ff233a0ccc1efc321078d07ae5cf8b1f003613541f387fd0c06440c2fc85e9081a10e400c8d3b04b61bec8d182cd06660f7c0f551a3878e0c848cec127153a2a6455189458e5625127f3cb2324062d025cfc01b09aa3ba41f385510ffa15dc30185f9173d2c7e00d84d51dd20f9c2a887fd0aee180c88185f90bd2103403282ab054e0a748f18b1f084a1b5c8cd8fe71a76212c77e4fe7878e3f9c19587049fcf1fac3e74b1f80360f9c2fc84d51dd215443fe85770c06103421c919b0df21bfc3738b1f078e2d1619991a4963f0ecc8e843cd80ca0f3209dd199163e04ec4d087df168a1a845b989b9101a2c542c68af68277466409d4c8b8fbe26845f48811162a2aec7f38a2e963f2c7c59e8c8b166d0f9e3fb83e6a31b2b6c8228b1e87cf006c26a843f08da17a420687fd07ce05cc8c68013233a468a8c6d18d0df21bfc37391c4a39b47c457343e7881a006c26a83e7087e12543fe85e9233a15dc3fe85e9229227a44a24f7585c63dd28cec6f91a7734ec5a0514995ca2bdc59e8f1d8a66161c6284d3ba33225168f4880c8277257c5f4880d1969006e400801a81f7405c181401b900a006a038c2bd0ec61c9478e4029a3222d0200dc7f70276251403886ad00521ff400d842d086610d407d86ed0db60c9c1e6806500ba359405b843b175634ec8a486450b8247aa8a4cd670b5e021c2bd4d3b92161c062e091c081f701c400d8435085a1ff409d89450d5a00a407d8701079a01745d58d119a76471a5f0caa116622cf459b914914d51c06219894506361c045f08e928e030c6c1d98433085a25141cc8d110e0244f659f8e0f966a2b4c59d8b2d16be2be2380ce0f24161c0490389cf1682154c02f921501c244f2688c31b076610cc21689452376017c6888e92a27316049004e93967e3a465528b4115a629bc61b8af90b223db2688d12b227103ee03887fd07321bc436c80fb22f52eae1c38d1081f71ff403886f1027625141d980fb06362a9489d8629024d03ee3fe80710db21bc400d843302760e64907831b234e3a4c2c080fa8e1f2cfc5698a51165a2be4518844b0fc600fc5d540fb967e1f7c4d089a717d223cc4b78aa5166a2d045698a6f165a2be416e8369101e1a3c22586bd0e1e0d4200dc7fd027601c4356801b01f61bb436d86f51d220ccc8d286272299409e59a8b4115ce2b4c59d8b2d204e2c5a748c945079a01946b283990bce04248d48f811d2145365528b3515ce2cec5288a6f165a2be454582dd23c93a465528b4114de30dc16e914c9a7726845f48461954a47ec5a040fb8ffa006c4a283cd054e0aac032813b00e200a41cc80fb08c23a448ce8d3b0c4e45ec37b92169a7734ec37b83e8a33b1b7436f86d7080a11a48bfc62723493a4637886d922f534ee8e681271ad62952230c02900e204ec3fe801b01f625141e68065054e0aac2308d3b22fe12542498e9123d619128bfc32f0e113a4635684950912109c4f9857b010e3e0269dc7fd128a006c1e68065055604ec038840d0dde1bc4198919d23c6189c74844618db21b7436b84051e1611a42ba8c0b07d32d0459a8ae7167e2b4c59d917f162d03ee4a283cd00ca359415382ab0d5a0e642f3810923523e04230921b07d234ec37b85310afe15dc07d8f1a9a771c242448d3aa4371bc48bdcaa515160b8c8e64d3b8afe15dc78d85b7234d118636c921b0dae48048a185811a75006e09d832702760ecc3fe8945005211845f0831b22f62cfc00d894fa3ee2d0200dcb430c52004c007801b0b0e253a8fbd1ff0fbd46ee3cb90a0a2f701c409d87fd08c20c6c37786f10db225141d991a70c52004c8bd91f697c30ecc31c913a88c304ec1d987fd128a01c41cc831b08c2486c90e91bb0bce04241f4c3e90dee2cfc5f08b3f23fe485421e8abf0b222b521f4c40d0e1246cc24a849307d146ee2068d6509de486424a86f72375487637786f1234e213c6e884cf0a42004c16a521b8db21b7490bd1f3240148162c88587157d47ce8f98ae688c3251409d802906360ecc3fe8399240a483c8d7920708c2160490b81090bce4866264840705a9485e5a09215a3fe1f7c90a44618af211842bb521595422cc459b8a6b05ba1c948a6521381b6038401b85d9080a15da907c071128a04ec18d83b30ffa1bbc3789207234e148442783e30d01483685785e6a40f3c44298857ea40b251489588fca4032d048c591ff93422fa455291fb966a2cec8a48a6e8ac329e42b08a3e920f0e1c181413b8fee04ec4a287fd079600a414e82a3078e01c43568907085a10d402e91ed0bc6) (ReplayFast.packedGroup 6 0x475c00d87fd100200a4219870900c6359421a80b700c21e5c356840d10a60b5c05e8cdd1d0618ec2f38c7f023e05a4029805b0afe15e436485532406469a8d1c7df13422fa4841caa516822af461b903a9f930d6c59d8b3f166a37245a04cdd80c6337423486c91f9133760308cdd2402096c08f80dd23da0232014c0631aca00a436f86f7204e018c21d862d0bce05a42bf913c949b05a42f3402980c6359403086ad00520b5402884cf04ae29341f487090c5a138c2f3811f02d2016c0db86c90afe17548418b3e9ccb3994573508386623a42526c85307d202f631692410bcd00a605e80631aca0184356840d092a124c36e8431042a46d401484e310a248dc100863b168646143ef89a1178e4642100c5e718fe047c0b0805300b60fcc13881b6805346d42068853149a468c8fb8028817b018435680bd0dee080402d80dd046502f603086ad248a420c16a8201009e016c192811f01ba023418d80bca107125424984e306362b9c5a08b3f024e2a7454b8a9f0e4a420a922c0631aca018435692450402016c08f85e70c5a0fa2922c853081a125424491a3248618ec2bb524380524612337c66f07e53a0e7418b3ea4830584340423b84760fca91fc0b10ab53a0e5a38e8280532d0c014523d8ab61a1407e90dca4770d9c4a54e838fce269c48e8e8324732d044ee8aa516762af47508a8aa46f0d6c21986f708620e1c5738127167e2d046508a9689c718b427140298fbe26845e38028a46b0d44919c157021948c65478a971a6e2a6a917ca5914c234dc532522d95de33a4513519da33a2bd45718589145946768ce8ad50b2a2872915c35706a60a44123522986e22a32913c777105d48964d3896f197d15865498a7915560e6c2b04fe194ea325454041218242013c09b82d5166f1254249867c9653050c7f04a4d954229345948b37157226345435223a262072a910cab707362a1290ed21d14ed27de85089f71339487e0438036a43b0e6c554521b8bd62c3290bc1d3036d485654f8d2b14d1484e08f805a8277466409d520f8c4e15da905c8530d0205840394cb58a663c9209dcb43230a04ec3ef89a112be32d43509188a40f13ec6b2520383b206dc13a8302a40333744ce51f9967e473c8fc51fb860647241f783ed0d0947de31d91aea3af20048eb51a38c5a468a8f8c1931ffd47ae1b48356a3d315ec04389f2a2a30c648a88036a16f46a41814d6b9ad642da8f2c40d2389478e50f8591143547165698b3f15f216448fc51bf841a0c62589cb13145a166c57151b3881a462a4a2cb23166a25145a051a3892a124c33d518b95a62cfc58b85a323f142b68d7919aa13f179c33e8161121541162d58c0aa01f071c536446d8bf211b27dbc39b15612c7e58f88111ab635da7dad0ad14c1006e402801a96631bb437c843887bf2b8c5988acf166e2bd459e858507bd3e065918b1715ce16648184f6395ce2be48ce90449e232cd45698b1716762cfc7bc8b4099132cd459d8b3f19122d02728ce5115d93b2657b8a6d1512417c5174e0d82de3c42672ca830e4a2a12645c7250ec63ed200dc8010035253e78e8af8925f154476448f79a562d020f5cb9f11ee34aa00dc01b0bb607aa47eca6f0bbf323451843cd8bfe014a1c9c94f213e2032151cae50a662bda14ec627028e18720f5c1eb0d5a006c2f4840d053a005c00c8405084e10b43fe87f71c1a0a8c37a83cd07262d0457391f3166a2be459d83df8a6640aa1c9c3930aed0f360a38f8107bd0a8e3fb87fd0d5a17a420685df079a1c24151857f11fa05bc1e3833b01c90a8e59f892f0546322c4a7cd2b14d234bc53343cd9d2615fc0b7894f201e0f3460a86d6929f17a47498b41129e10342bb8fb70b0247dc5508a6b06d23d8a4a7ce93242615fa2efc5e9028e177c7c083c68bbf34ec47e85df15ca2b4457b894f1679177e67889b7126a2ff42ef8ae315ea2b3c2c28ce49a7734ec1814e0d853a006c3fb87fd03d610b421384050d5a13541cc840d0de21b643768e0d22f53bb65718af5159e16147764f819f02383e19880b89c1b0c542ff80530032005c2f48e0d11fa383a776cae315422cc457a8b2914d614cc672868f05ba3bb27b1cae3154228b4535809b05ba3d8a89fcfe310222a8c5728b3d14da28bc16e8efa9fc726dc5fe918a9c1f2cfc49782a3191620441ad8b9f059a0ecc7f142a395222a3c15185851525383659f84ad1a770c7c05c4c8b95ca2b4457b894f8b0a4112497c9b717fa177e8f987de895b0c0c1f3c7e113422fa46788b40862b18748d28147828a051a14ec1eb0d5a006c2f4829d0bf2155430187fd07ce0c5425683c71f024702256c433095a177637a86db024e2a745518a9715362a7c54785dd1a5d12b618d83de862b180c2fc855108660c5438484ad078e0cbc5f083cd087615dc70743cd80c60f32256c31d17c212b47068e0e895b2f844e7894e862b17e42aa86ad0dbe0c541e38f8123490c5630185510aaa10cc35684ad1d260c6c18a44ad8aee15e423386c902de038401b84ad1e210c5688185f9063e177c1818313062a273c0468275036e322c49743e78ffa006c14e855503d617e435686f10db21bb48d283e71f020f1a1f3c5f9234a0c6c2fc8603086615442aa83e70aee2d1c59f91a71917180c2fc85e907320c7c181835b19150f9e21d806309e2))))) (q (q (q (ReplayFast.packedGroup 6 0x26844d3803f174e0e9c1d28be910d62474876822709062d4c4bd82650a1a2da212ccb3f166a2cb45288ad315162be434785910896138a10ec10523ae035437886d90dde20043fe86ad043a103490c82d5009e154c5528b3f165a294454591a5042a0b8c12c919716c5154e31385e7215e302c2bf858108822cfc59a8b2d14a22a2c34784e3a44a1f9210ed1d701aa1bbc08287fd0db21bc4400812f954a2cd45968a511516399417181f90d1e138c44341058ffa475c06a86d90de21bbc01488010d5a006c082812f0a5a46943fe91d7100200a4082801b0d5a035437786d90de204bc296831b141a27744fc8aa5167e2cd45a08b2d14a22b4c58b8abd0b621a3c2d1836314621f7c6e08185007e26844d389a913561cb43978be9123a25bc44f886f12f643b48b580f3209a27fa097c2d5025e189c31c843b234a013c18f831b0bb247242bd80e11a7508565a08ae7162e45c42f587df13422f1c5f4854f0aa62042097c2d5009e48648d885e7215e15fc18c843b00ca0842082c7fd23ae035436c86f10dde20042068105025e085459f8b47154a2d045968a5115a62be458b89e3157a112c3ef83631342269c4d58be9123a21bc408847908fe195c10e83dc825f103437786d90de204bc5528b3f16822b4c57c8a6f06d20b742c888db1d161c3a097c6470a7e0c6c0974bd1a3c63c142ca8ac0976b170c80f412f941a27745528b3f166a2d045968a5115a62be455e859108960d8c4f187df1b8226844d389ab0e5a1cbc5f4891d10de204423f894b043a04bc1ee41058ffa475c06a86ef081a0414822423396662bc45878fbb15bd04168eb80d50dde0b5426792190ffa1b6401488010d5a10340828121954a2cfc59a8b2d23e6399453782dd1c322f42082c105011e46a42f3861f165a2b9c56991f315f239942a690251261041618f85d523f5035601488010ffa475c00d80d504660414090852d176a469436f8c5d17c1344627e843a98bb2a945a08ad3186e2c5c53783690b4637025dac503065e14b42068b3b167e29445698b170b62168c28985e59462178e3ef8bb51c6914b631385ab1216359427b85768243041411986ad05aa178c090832f1a21048609083e884b348642f390af0af20cc42ec41218e120b54028804f2432189c2f391a9215e04842bc857f002a16dc36486c52256096415685e50a5927de39287a28bcb0fac18145e3899e013c90c83e910a6189c2f3867b0b6e482a082c2330bc6041428182330bca103474145e58466140c59f8647081a14fc50689dd154a2d045288ad315f230dc74885910fc2370464489a706d60db4198891d129628c425e8e348bc708cc356840d167e2d0457391f3186e39947488dc11266154e1ad808f0605140e59f8a0d247108ce36e86f704032cec59f8b35165a29448d68a8a81ab00a440087fd23ae006c06a82010a061c2411980db063a14b65528b3f16822b4c61b8a3114de16a47b645038d5a006c28180e1006e46f46b291bb13f627dc2ba8573121646c2281d1bf18ba0c6212bcaa5167e2d045738abd15a630dc1b1859d1b81080621986f7235e189c10082158636469206ac7fd1002475c10a80d5020b1b7c89e40d5842a1ff4400825723ae006c35687fd100200a410a8105086a1c242a9852d0a06178c8de805f243e035488d45e39aca19148dd85e7041a40cc045c08b006d140e6c991bf05ae46ec12d805f063247b436486c7011a17942f185028aa71ff48eb801b0d5a20040148215020a10d43848fc90aa618a48de805f0116179c90384f7062e1b5a3e2d0db14d1154e42981050e1246ec05b820d247a16042a985c301ce00543e291509f93475c00d86ad0ffa20040148215020a10d43848d93237e0b5c8dd825b00be47b42ad85810b860d243e2cfc906050416082825786363a4a082c2d5081a214c8e48105168e468c8c2410585aa133c02792190e12041485785e70c5248248dd820d0dae0a940db921f06064542082d1bf237618a433d8681020a175210ac7fd1002475c2068495092610cc12b831b168247fc10a425790a6490c100867a842b2b9c59f8cf315f108065528b3f16822b9c55e9171186e0d8c6e0402990021ff48eb86ad0036018c0308d65149a00a437786d90de210ec5ec8257086a1f1410a917b04022d1c5968a51151607e44f142018c5a213c0c982010cfe0e1c2e18344a2f7475c01486f10db21ff440080631aca2934377843b17b21f148bd91979cc62a923e2c0610db21bc40318d65149a006c18c8211002a07c437787c5168e278a3e2c6d90dde18b480491b50f8a465c33f51b58c5a47648cbc58113c72cfc59a8b2d0fbe1a3c4d384e392de332a12bc0631aca293421d8bd900c2103416a8051099e095c2718215036e016c08f85e70c5a4112271c4e313c641165a39044a31f2a8c54b85eb15214116732918e93c7213c05e44e380c2014402780630f3647248cb862d0bce047c69d89e2805320040318d65149a1ff48eb801b005210cc27186df087633765ec913c949b05c452644e39002018c6b2801b23ae1ff40148433086a1ab43848cdd09c618ec2f38c7f023e05a4029805b0afe41143648851040209d40db44e388661ab420684e31d072d1c5528b3b167e2c5c5288ad3024e1f7c2898331134e28c448e8e3489c7018c2198435016e138c0158e9299bb) (ReplayFast.packedGroup 6 0xa62090cd3700921fdc3fe88010036103409082570dde42b212bc7f70ffa2004206918b080e1ff400c8801100a179c20280170d5a1b6437891a5092a0184526821117b2095a24acfe5216d048669b8017080e01248048381092a012469b8017080e0484400840500363a445268bd91f91335e3448cd69f931fdc7e44381870219f2748c5e7100a40242068fe51d2223da090c01b1a6e005c00c8407080a012440088050d5a109c21686d90de21ff43fb85e7201204842bf8577149a16dc7f291a906060a64748c84f07e61f1c34041218bce04840308a4d0422095e18c825882433f948d4812080931fdc4028d37081a1ff4400804904ae3a448d984250ffa20048fc4e9184ae20043fe840d0c4e3a4421291cc9d23403c12bc8010ffa109c21683e9085610b421386ad10021ff4206862704ae2cfc5738e6523e63a44499808f120d01264028d37204a10343fe8801009240ca812d0251a6e20143fe8801009246ca822cabf0b462b6281bc4c5101d409669b88050ffa2004024840d204a40ce21291f8a04b34dc3fe88050092403e31388011f931ff48f24049881a1ab4213842d0db21bc47e4804923493f2630f86271f92267c8e18b3e9f93312c5698af9165a39948f98c949f6f3edc54c4cd5954a2d0466a83631579048618181209f770dc467e4f8d85360a1221ec43d0fbd3b362ce8ac49d1714cc64a4cd596462cd466a8b409d0708240084df3849a06da6e8cb2d14a22b4c57c8a8b157a0f4c51849758e4a25d46db4b47a01e293a09dc13b168d364e4278dd09aef0dc46db4d3b965e2ad481b8a489a6f20140144b4382020c0a119c5eb15bd04ee5a1918502761f7c34489a1178e08ca66accd50f212d1e5a18b2115da46248c645e196822cb459d8a51157a085659a8c370ec644b2024c215167d00a63fb85dd0ffa00a42068049168e178437086e913c61b9c21c84d50dc21ba42068d3b0b9234da69dd01f1a6f2004385d19916462cec5288b1715a628c459a85130b4a1c2c4ed4d25949a039a2f0cb47005217743fe85e10df646941998c7d881a23da2f0cb470bba1ff420685e1100246525a3c0290bba1ff42068b470dc21ba462ec9e3066623da5a3c0290092170477285dd08da1ff42068b470df21bec59888490436013c267868518ba200407e8167064e46825a3c029009217042ee846d0ffa10342f0821b0872133c62e88010f65178601485dd0ffa103437f85e113c72c8c5528b411676294432b8a6e8593294453782c91579178601483330052177437f89e2809300a42ee80490dce1bfc37c87fd081a2d1c19385e0968f00a42ee80490dce1bfc37c89e38ffa20048e848f790024782380cb2316822cb459d8ae7162e1a1c83145e1900247522eec7f700521bd436d86ed0ffa23dc2f087010bb923966928d2e8bbb17e437685e90de620042ee470186660c844ce45e191ee10d401486f30dea1b6c37687fd13c62d1c380832711ca178427991a518bb189c84f48e58e02156c04786f30dea1b6c19f8d6b11c92f862f3867b09de3592566cacd15e629a451585931f19239657c8b2d14a22b4c5458a3103f200fc064859311c92d1e4f188f700521bd436d86ed0ffa1c044ce80290ffa23dc4f18801065a2d1a2f0d0530bc23c7a5a3d1c10ab610d437986ed1d1a2d1c27985e70c5a43743f58684968f35942f0806309de45e24f1c0290666278a279c0b700c613cc48549e380521ff437686db06421bd44cecb41125f2a945968b3b14a22af44c68a8a91ef00a437986f50d5a1ff4766852f2432013c267880111ee267419391a5125e1b6c37989cb8dea04ba4cec6f30dea1b6c4ce812f234a24be2da8627125d26763f791c10fd60cb40b348f7899e1bcc29786db0dda1ab419988f6925f48342bc48f7809e47240ce8303014a1fac3f78167204d195e3988f428afb2c645238ab3132e2992281c73120e9138e2a98ecf118912b65228ab1131a29fa244cacb134a28ea1f3cab307362a02164c7311f950a7615e8da0847737cc56089cb15a9087656e921b165506761818339017100a63fb87fd167e1ff48eb819d00521b7429785f90aaa1b7c49784d50d5a006c10e85e913c617e488186dd0db217a411d830304f609d42ed85790aee1b243628467055a480c4ce80df214108ee5a38b410fbe26845f4880101a906763fe802909aa475c356819d0dde1bc42978555167e17e410e85e90476049c3f08aa313422fa4296423b8bd212b210ec907234906763fe8b3f0ffa00a449785e923ae1ab400d840d053a14bc38486050aaa440c2fc8851043a122416483e704760cec0ce8c7d00c631a421d857c8913278c18e8502843b2d1c3ef84891342269c1978be9123a0874408921509c62a4c47b8a5c89132d1c3ef89a1134e2fa448e821d19e20c0c296429d925e13542f486ad081a122421986f70cae0a748bf857693c71f844d08be90a5a2d0214ec29d235d253e88c87e091b72a4478e8a928e1f2aa478e8aaa8caf253c573455383f2264a296c811173e29546478a8c89c748bc1b49230843b2cac57b8b39162a34dc5684105973e48a452a40d5902220346bb8725153e231455b40298fee1ff48eb840d100200a406a86ef0db21bc4082821d04b214b450689dd13f22a9459f8b41165a29445698a8b162e049c2d885a303f20b8c3ef8a3116c6)) (q (ReplayFast.packedGroup 6 0x20143fb8b2d167e2d0459a80cf167630dc5a182010dee2b4c23b832f210511de3b184768403200459a8b2d019e2cec3b187f7167e20145a18b41186e32bc528820111ee3222067c6ef15a61bc43ce8801166a1fdc5a08b3f195e1c0406788d314de236c644c31b1579236e4698a6f165a1a3c1b187e113422fa4462880f0bd21c8439786b50372236c57383010abd236e1b18a510fc226845f4880f118a13144d3891d165a27e44ee8a0d0b3a412c2f5804b10f224b418f8a31007e2e9c7d681f5081e150c46d800691a7234c3f04c5da28228742d48abe96eb2ff47cd48d391a6268223bc9b7137225b45fe898b1a2e1f7c23b87a09687346c23049cb8bea17cc43a48f786c644b246dc2eb08e5235e34886bc91a730345f4907b172e1c845ba43078b22112c1838d9c90ff4154518443f816a10fa121c865125a090a387c36905ba0d4228cc6931e990b060fb8ea284b3164401f80c70fca267c4d48c4b113e15bc0a980f2848711fc24084bb0a31033e5968b350d1e2b4c5288b3f13f2277450682591516158c17181f916c61f841d383a5073626844d3899f1c3221ac4b78b61236e32fc187876d088a02048b78059110a217c46b8895048621fc0dd80cf058238f2385c4b700a51c06354801a8c3b2ff464d45dd92de2d9a24bc783105d10fe881855e880f0f341efc681092e19fa1e6c5fb07990e062fc8556862b155c2af80b30bad096e44088d30581039e82285991d9901d62db804983320e02014c40d0092135400d80290db61ba421f85f90ffa20145a288f680531ff43fb801b00ea01242f48801100a00a4073801709aa17a420686ad0db21b74216825b1d260f7c0a3870f1c1e241a12dc4050aee160436c85e91911006e3fb8049003620043fe85e901cf10344a2401b8fee1ff412d86f5009213543858701100a177421384050032005c356807500360c54400840701ce0c9c4e544078bfe051c8e040e7933a014c30e8321072204bc20383190fd61fbc19680e700c619d60b184d0880f101c10843158fde15da12dc7f7100a1774213840500ea01243fe880104b644f42f485770b02322212dc7fd10021c2c40285dd084e1ab403a804900361bc420685e90cea236c00c84d5062a17fc029825b06b60e1c62e89b717fa1f84776425b859a213c1f982850cf2096c1528efc8ceb135400b84050aee2d0c2c085e9062a16dc33a835b070e44fa18ac4d5062919d62ff86770cea3c040294b438b023f8c5a085e90a5a33c40a38303168602e266eca3f15de2bc453c81f9236d317640891488e1f1c3c8a448dba2922cfc387c8db129e1c3a5eccad90a262afa5a7ce651ba12cde46e909090a7214c55e470b8ffa1c2a526d0f91361242e34786c08e17012430185e9081a1c2c400894490a70d8c552470b885a34da21fc6db0dce10fa380c6ed0df210fa279cb2d14a22cd455e8a8b154a269424acb790aa5124e5258b39163a2a7c53481c7184510a65478a3b159229d42a98aa6880f0a847c643e9870e0fca12bcb4f2059036e7b18b3e80eb176c024c01b081a34dc00b8019080e101402488010fee01d43fe80db0852124c12b83e90ffa47d2249c7fd100a40247af90bf0926133c05b91db00ca1b6c37a8211025e0c641968d248853036c20387fd0032201400b9009080a1034216842508521254859870509e6018c03087971f120c9c47b44f39216172438544958b8213cc33e40db880e1ff400c88050bce101437686f90df61b8406d91dd00c229341088bd9063204ba09dc49514d902f642480bc81b71bb420385e7081a23dc19f83331d1a1fbc2ad40758ffa201409d8d3710020124206807501b6095c8fa83e98dce1c0212bc4270db6409a06dc0750c3e103431380db04ae1bfc62e4257881a31743748d4481b701d421386270c3e1b6c6a2407587d2018403284050032005c206842d084a095c32285af0af6036c03a47c7867a215a06dc3410656039203ac5af0af60184382807501b61c2a03ac07513c5095e1f48065084a10a405b842d00c2103412b884d11ed095e2e082570d090fa633587090f8e214c1f486ff23e90fa68c383e890a71bd41f4832123811f1e335840500321034216842511ee42cc3848705064e3e22384c5010f2d19ae314862d002512565688ae5149e2c8458a8e5b145d08ce1198b0e87d3101400c840d1f12409c37991d4864b2b2c5248af114ce2b7c5148533053304844b1413b8fee0124400813b100a0a6437086ed081a1ff466a42998df61ff45a2413b9a6e200400d8049100a1ff437086270c5a1bec37c86ed002e103409d866b04ae23dc193812e84af005c2ad813f20ba03f4039413b90921bb409d91db0fde1a1209dc8490dda10342e0855b0d0a1f1c47b8b2920b904862c285891435012669b840d009220043fb812104ae0a642138425235e04ea14cc7fd0fee095c400840d2316095c3fe87f7100210b41f44257802e101c8048b37080e179c3fb87fd10022014202840d04ae0a645268bd923890a6620687f70ffa46a48ee90012389095e20387f70ffa006440088050bce005c80484050d5a10b421582570532018c0308a4d016e1e5c5ec86810cfa456442983250ba90a663fb86ad0ffa125414c91390aed0a663fb87fd1d25095e3fb87fd0bce095c5268cdc84af1c2424a913d0afe15dc2db80e50646) (q (ReplayFast.packedGroup 6 0x1a44349885f006633bc2b4401b8ffa006a352c785077220ba2b7c44b0acb154c5bc8cbe8ab30b8c1b48d0c8a8314ec31180308a47267c5b089a712de26840fc82e30ac901a65058069140108ce1198b32878b018c0328783078a20ba28bc2e306a5137658f918f231208cc395903b155243cc5574477832e1a0221fcb9f101d10f6026843e8807035c01b434b829e0622067c5a70b422b6200dc7f7238e033c00d8b2316762d043818ecd065e29bc398834b13410fee5f4880f05de3faa1a7c5e920790d2e5f482f1a0f632ba131c2f10d49036e2fd85230cf5006e3fb801a80eb265c024c7f91549006e024861f019e2c8c5968687167e27e44ee8a0d1682006c37e8ad300ea2c5c2d187df1342269c4cf8bfd17d23034479896f18963b3406d8aa51b1e0cbc537836905ba3c8c65d84730ca2228c465826315f2332c63d8ed90a76055442d81ab23d5098e53786390c7644ec14382dd06d22e5c17a81c11dee01f491592330e1d036e59f8b23165a1a1c5a08ad3162e168c3ef89a117d2267c62589a712de2ff430f89f913ba28341978a6f01b62be466590e71db214ec791865110b607ec1918a8a81b70d2c5698b2316821a1c59f8b170b461f7c4d0895f199225dc5f48bfd0c3e277450686390c7644ec143880313d22cd48c58f2319c2104432881c11196248c749407580361bf45698b410092187c0678b23167e2cb43138af90b22098c5738805154a3b343f285f90dfa2b4c596862715f2112c2c8861f133e312c2b7807514de036c19d8a3084c716447458ceb087901d657c8bb51462032418e8a8a80372d0402480cf16462cb43438b3f0e0e29442378805154a01d400d8b17024e0d3c29f8262869f2c5c5528b3f15ce17ac6838cbd17cd006e5918b2d0d0e189c314862d109e14a457c913b07f60d3c2df85f90d0a066451885950fca26844af801b11b50d3e57c8b2d13f227745068ae7239e39943f286871342269c4cf89a912be2fa4239896f189630c420e90a905d6100c20a881506da256a03ac805154a2d04067870708de2944024861f16462cb43438b3f13ba28343ce8abd17f21f841b18955136e26844d3899f135238c4408880f12be25bc6258a6f0e76006c23b8b17069e01d46308a3088ef189c46d8af9154a2cb44fc89dd141a2b9c8e78e6508050fee163872113d21dec8e940758b4e304c0c285ef0be201d432f434f8c3e1a1c4ee8a0d15ce473c20e85eb1fe2196403acb691252145c27084dc80931fdc0678b3f168220145528049162e01d437e8ad30b461f7c4d08be9069e29bc751907a869f01d41978eec80eb012458b80750a7e20145528b411dda033c5918b2d0d0e2cfc3838a51024e11bc131c477093628c474785a71342257c00d8c311d4a200458b8b4117d225ec4bb8b3f13ba28344f48b352336370440685ef10f22444131841f0e320fec1a784728937171c80f4477819e049c5a08b23167e17a41ef87df13422fa46ad8ea687bf2c5c59f85a7066228c2024c075100a2a945a08eed019e2c8c59f884f0bf211dc3838ad3065e29bc06d80491461036e16e83690bf22cb434389f913ba28342d487e51342257c6068473003633248858f1519522e5c17a88750382023c42d85590a7216ac57c4075900a2a945a08eed019e2cfc5738075162e17ac68389a117d234ac4088f5f14dd01d624d8ae7100a2a945a08eed019e2c8c5968687167e036c37e8ad30b3a106c1ef8a6f05ba150403a8af91a8a364a2a0caa514de0b741b48ae71df628c21efc0cf1dda2d044028aa509360cbc06dc84f15ce2c8c5968687167e27e44ee8a0d0e0e29441ef8529033219ec43f8a310b662be473287e51342269c4cf89a912be2f1c239896f1896107461882e90806036c671841501323d3443a44038d0e11cc17482eb12be10742fa887512463c0442d87910805126e5738805154a2d040678b23165a1a1c59f849b14de0da416e854114a21bf4569859d083620048ef449b8bd22b9c4028aa516823bb40678b3f09362c5c68389a117d220447afc32f197b2c5c5738b3f1a0e26845f4897b16462cb4343895f083a2774506836b10ea245440689a712de2f1c4cf859913f21c1c528846f197a3e0420a8f4d03ea0ba42008c1d0d3613ac29984529e9b387c8ad885a89373bb41978eed109e2b9c4028aa5019e2c8c5968687167e1c1c294887f1e9a066433b80450fca26844d3895f12de006c24d84410636274a7a6c683063616cc54587e11cca433a43fc5810b4221fa780c4150a8611cc17582e910b53bb63fb8ecd97f226dc5a08abd019e2014552903b1d4720044f44e93848a1c5c38c876d09492fe65fc8b3e9d231a945e28d149c8305cc7204e0f85ba22226e8c8ef062101262e180488a83071c179854711be23644d08b73111215043f24d458a0a434a1d6c37f075a0fca2a3c95f181a151c2394d37802a02e2502ca9705ba2982034c06f00d2281422584808e2717d438943818b020e042c08b49139d34961c7841e80d701ac03683da9a17049c54c44dd89ba1af265ec1bf0d3e153c6288131197933c605f80ee99371314350440780a6065c2034375935621bc4d08be906ea41444084b4386f2412246dc5bf0701006e2068d0b0035107620e87390d4104de0b0813700e5234e29485b30cf511de2fc90068403071c81640cf9002) (ReplayFast.packedGroup 6 0xf34039806300c208e43e987d10e861e6a686c6870276172c2e787fd0f7d342e299868708e6239c4b58b7108d629d24e3cadd138e0c9c199833d1002364a4e3ca91138e212456dc0db0fe1271e554836315b62b7432385cb0b6a173c4e383210656296c51e82dd1a1a2b9c39587fb15bd33f6299896299d7112c75147bf9cca2b4c57c8a311516112c3df4a1f8d0e286c50f85331cea11aa623cb9f0d0e280e16e8a3101360bd446c8e651111271e56e89c714062b6c5548a1d243a29dc55f8ad50d0e0d8c1718b7111ce257c5f488f31992231471b8ed106a504ee3fe813a97272c9c5348a8514961a1c4cd8b931a05302656d8a5b15c226b451e4bcf937a21bc85547b3955248744ff44e38c462d4a09dc13b165a2d0449b8b17154a138c164832b068235ac3d944e386420cdc2718ae6926f0ccc19e91a482772cb458b8b41027624dc57385eb0a5a26dc49a8abd14de46947df8bcd868228c249bc321066e2b9c55284e38bd62af454584e314a1236e4748cc28f672b9c30ccabd126e29ba09dc0db10960ccc19e8327067e1c0458b8d6b11b61fc43d985810b7204ec2f5861891b71ecc5a085eb11b511ae2998687110e2dcc20d8d3521a61a843b0846a8273022409c80b8970740b45914a4d96822af45188a6f13030b747c849379f2228c2497c801153923f61b48cfc91b735ac3d98127235629546048bcd142d1ece0938a9081b71fdc06d46198c32342a380c12715351866343812721862a4451b8a8f18122a5c50b841b1cb61f6449b40db8ffa2cb43fe80da8bc336946a4412f93023fca06dcb41125e186400d80db0dea04bc2f08701217e16d440084410af202fc5288a8b08c207e45264701925e006c8e080da8bc324bc00d80db0dea04bc4008327154a2e7c2f046198036036c380892f0c323b348e04619968224bc00d80db0dea1bcc09791a50c321ecc19f899c8f6735ac5378aa515ce1ecc57c4619925e006c06d86f5234a2b9c57c8a6f0c322a9437a86f3065a1ece1b488fd15a629445e78a308c330b7455240db8ffa006c06d892f025e186437f87b32349186600d80db0c322e242d7892f025e1c144008759005215740438341228d186600d80db125e04bc30c86ff0f661ff48d247b391b600a440087588c331ff45a0892f025e2a944009199164629bc83d89b712da2cec76c8af91a6a2b4a06dc7fd01b5101e0648cb281b7006c06d86ff025e186420390bf100211048cc8b2316763b645738c4715a5186600d80db0dfe04bc40087b2880f04bc00d80db0dfe200481342139dda2a9206dcceb1ba2006c780812f0e0a172c605892f0592213485f848f0d06064c0cc80e5002a084c06d840708b644ec162844110020f8c8c991990c322c8c1568e47047e3b6435e896b12be30344bb8b8d17062d1c6048a6713362922780cceb125e04bc400914c97c32a9459d8be116453bb65918a51135a29ba675c12f125e33ac164cb3b16822a941648b228f671ecc5914799853e1e62723cae114962c745428a2b14d2071c5cac09b172937468d2892f8ffa391c00d8dd10dea04bc5a08333125d374600d83370ffa3742256c4ad15313b663b18b349d9b17e42e085569d4707e43e04e93948629f44c68aae9c8f0c8400d4e3188362b4a13dc27904f60c0a24ac4951a051ece5738ad308361eca6e8c12f1002006c19991d09b4340ec5554be18e622b9c5698be11579352651e88f7155133561718a7497c3479c6a44b4986422a2a097c801025d256e54d82e315de161451380c91c8e3fb23f4cbff0aa51f066c680c91ba2251a3dfc2e31eb91e460d88038825f1ff459687fd168204bc3df80290036212442587e90ffa1bb437d86f917c2155c2ae85e9011e29445698aa516462cd44f48b17157a356c7e589b714de226c5a48a31007e16940c280f4825f1ff459687fd16821f0409787fd00361bb48c986fb0df22c8c59a89e919aa2be458b8aa515a64694190844b141a27e44ee8a511516274c3c882e312d625bc20c8411110e257c5f4853b12f6256a66acaa514a2464c78f844119aa27a45288fe714de0c9c2ac8a8a99ab0ccc1908abd0aca2a2a3e0c01b0dda04bc3e04be180361bb43e0c7fd0df2408a097c01b025e17e42e0867b0aae1f04014412f80361bb409787fd0df22b4c5918ae7083633523c8cda10f2104be00d86fb0dda1be45f0812f1536291c58c8b2515ba2b24595872b0666106c7a18a64825f006c193812f00361bb45f087fd0df61be457c8333217e11045a08b231b263684569841b233d36864ae8b9113a5364e5488adf14ee2b6c51e8a5b0e5615626c7c43b02de351600b80e4825f006c5f087fd025d2f862fc85c1067e156c19985571d1a2f82097c6fb0df204ba675c327003504be1938563025d15be5518ad1149e2aec2b78a88996b464c54d8b25196a2caa671c27904fe0fca65acb1915ba2bbc5648a810e56106c1718cb49997112c81a4cbd86c6339c6cb8812993703241874c7b85c60d8c81d839b2295304e15a876b1b412fe60f286b497cf2a7c51b8ce715192de627d84b0963f2c9c55b8a850aa6292a500caf116e228a2491cb0f030a28a2467caef0ec62bca11bc063046d21fe2288d16829b0f5c1ec8289029a233a3cac4c119351c1e27f84fb0816017a381c06300c21e520c4c8a903111bf63478e0e8d27)))) (q (q (ReplayFast.packedGroup 6 0x293616e91ea949718c47094a3789b243ea50fc20d1cb91a9641d86a494171f745e849f189fa3c2a4eac63122cd12e625c8f7e9393155480c49c7850632aa4ccc2dd0bd63d4c6954981873e05f45fd495b8ed22d4a3b7c76f03fa46da017c7f7005d24de82f8a8291fb48b454048db95aa2aa450e83d314ed101e5188a6f1c762af2090c7d31b9a14aa06dcdad15a900be06d802f080e16d43fe8be50fe2212446d83210241236e01780db080e16d43f888490ffa23f473c8801168229bc55282dd11b523f601784070b6a036c3f8884917ca1ff440088fd0682267247ecb411ad6236e5738a6f154a28c461b90b0880f101c3fe89368f7f1efc55244078ffa2d0420383210ffa2a9419b8339165a1efe55e8b171462465c5458a510fd227fa203c8db0f7e101a46dc40710661d0a203c0db005e101c3f847bf8ffa215a3a1c10306824692081c10315cd1bf65448553149d101e2de80690ffa040e55e8a6f16822a9458b8981146100be017833302050b2629d8cc6805f040c193802e843b087451382619a56308479c402f820600bc13091770e861ff42038aa514de036c5738d6b06d20cfc4268a8b059228c42068589013603243578e6119663d3c2f48ad3032e172c33f44078ffa101c19e914c880f1ff44008af90ffa0cfc42684068afb32fc508446d81362db2203cd6b154a2b9c537840714620da42e585291f5224e2164cae714de2a2c1098a3084c31ff455281030ffa0cf40934103a2ee098419087fd154a040c13087fd059220047328b2d15162cd484182e308d90b263fe80db05920ce41908337169d101e5968b350d1e1efa130c7fd154a1ff4130880114de39942038b2c895b1ac40dc8d14880f420c59a86fd1361098608187fd080e0cb44008af9165a2a945738533173e28c453782dd191a23641308888880f036c3fe82c915f22cb46b588490fe2173c40084ad151a2aa450c8aa714e6295c5cf8406895b35ac5528b9f15ce2a2c2998a3107a6239c6068e19191a299a164c84910ed040e8bb82c9020511b63478f5288d707745c242c98ffa2a9416483210ffa2b9c58b88010bd611ac4628abc88d710a41718a8a85931ff455287fd024e0d041644429936e399459a868f11190b265738a4d162d09863478b34847328641cd8a148277487456c8ad5155229dc50e89ff00f72ffc1e9402fa2ee04ec06d807b17ca1ff46be8b2300f604ec06d802f08d608e2017c07b027616d42bc80bf005e098441a82c916761cc45458abd20760b8c46d89b684c301ec09d85b515b501ee03d87fd164501ee6be807b0205084e17183691e81040e3fe8b2c80f701ec193868700f600bc199833d1ad61ff47328a6f0fb6084c471899b149501ee09d807b16322bb408185cb08d9040e09d8103106a2c8a081c02f163a2c6409d81030ffa0b22081cab1153229fc25682e31f6e0d0419b8a2514c62dc44748f9880f735f4034802f020615f44ea89f114162c9c5598aef15921cc4299841b0b0a432481d85f50be626dc4b0893511ba3954350854d0fae1a2c3468429207626c44788363073631ec1a8807b04c115f6081846d805e1ff45f04103805e11b40818b2715660cb4398903b137a21bc540907f0682291a236c02f02062c9c5598aef144e1cc41b1880f136e237447483d3085310a4540446b906a2cb2214c321065615f21e9c2e31989040e09d85cb005e040c56d883505930cac19082c8820704ec2e580db02062be414cc8350fe1040e343813b0b9601a40178adb106a040c090c3371339040e2998d6b111a26dc21f8731167501a63fe8ae6805f04ec06d8849138e040c19390bb06660cf419f8be51ad600bc54c8a7f15da298c5128ac701920da4659402f9ad601a40178a932356295451b8a1705322a3a034caef02420f4a017c687005e2b0452e88fd147d00be3438533024222242398a1f12ba236448b893f12d6342c20e8c29139201a40178ba108d645bc51d8eb914b10f4e5778a65148e289c67e8ac8820704ec42480db020608e62da87f0820704ec4e3884901b6040c190832b065a08e454c8a932356295451b8a170b12258c43b8a8e8473040c889832d06560c8409d89c7173e08e458c8aef14ca291c51385330b120b744b18f41159210342e58fcc8473040c1908b9f060a04ec4e3823913322bb4531853305ba323446c8d0d111108e6081813b06420cb44e387fd188e29ba081c13b138e036c11c8a9b153246ac5468a710d0e0f4c2e783390682040c52a8d6b146e3eec54743d3951a2a4c54d80db142e0f4c54785cb08d90f4e2c4841b08960f4c6c68a37127e0cdc5e38bf314a908e609d89c71092036c11c8b1915662a04577836307360b8c299842912b62dc45138103165a1fec65a495b91ce11cc4008cf488532bbc2e585cf1592289c20d8f4114ca0cdc4ad8a46847304ec4e380db08522ac453f8aed07360b8c2998c6704720d040818a45158e112c2b28d0da3261fec591423995da14cc6338a250b1203245b888e711da11cc45891930ada1fec2258239158d319e2e585cf158e28942258f5b16e110a609d8d0d08521d0e3fe8af888db1ff411c44298d0e271c42480db0a661d0c19c83411ad611cc473896b020610a42c2846a820721242948c670cf6040c7a484a1080a11b23a1c68701b635743df8239909214a4341867b0282) (ReplayFast.packedGroup 6 0x2b8279ac6df1e6940662ff83cd202707845c34cf78e5a1cbc43c49df8e6a277a5cfc1b91a4d29564b68d1690ff2e7c52a406f9342269c79b8be912de21fc037413b8276160c67b4c0998122a4259bcb37136d28f65728a9114ee2b8451e900f86c641fc6e28812a013004c76845e18bc22b927d8caab156a2dc43448f4481b72b545488a7701b63ec446d5003916215b25e7cbcf118925a64b48d02a0031b643664bf3819e28742cc8a2280d701ac5a949cb8c9e272c5f94ff39076489a7f5c6af1b263432771c8790d2a3b8a7b8c87910ea001c7f580cb1e2d01ae7b8806a9fe3081c8aa4feb9102216c06584e89fcf2a741cd8a829fc73f8c55a4fe5a1aa0c2a7f1caa71cfe2ac234dc2e30d3523e631188f880d701ac1fb8b6906be0f5a7a9c6db09f53b763748edc9c130d6c704413b952204ec57249b393662c52798cf3119992c6e1578b1a8dd71bac7a94fcd961e2c2c5308cd914852c465888ad89f93083462f4fbb938e43fa37bc6f7221d187630e89b69f6f1b746c94fb583ba1ad27d6c1851fad3e96599868916413e6622c840a9f1b299c5348db714d90d5e91983569b3b380c3e64031889603246c684431b3a1f543ec853b0ed21b045b883a300613e2628990869f03076c3584f7f858e26627bec6a900513d8e65d8a9c932b2a9c53a899514753d7e5308a69199a29627aec20522a93d6e22c84989ea708143684c0f9576293c5908aa3181e29b26c1c3711b053d262a88d9295d726dc5f4894120ee35fa4d9caeb14fa2a5c51183d306c626cc4734f399d9e0f4a03dc07b215538066b589b7137a23744378f391f6925a64b48e0097ff0c345ff8de29e872dc45ff89fe9e832acc50c8aab154e28e47768a729e730dc41794cfd8b8a33f2791c6f317453c2e776844b0faa3632780cf310f413bb622581f901923df465f4edd8f12400a768c46909f50b565c28e0703ce014416a4ecb90821fc275ccc8100213a8e7328e609d2713f428086cc9d170a7c14d86ce9cf319a433687f0854b0a8415286ce8cc7198c33287f09ceb2be45378a8b20be28c26f7cabd1676339c5284c6795ce319c57c4397809e0e5a315ca6f166a2c8c344862a982b106c344885c886f2af46f78a50807713ec60a84370d9d00e601c803b0da539865738ad314de294451889631645397636986cd05521e5a27dc6d3200a1b3227bc4fb09ee1b323a1c6cf09fe1b4a034c4f10d0500be3a180690c4e20140174e5b8d1e1c5a214c96113b504be5968b3b157a2a2c5378a5106e20af40fc812e80d31d0c3ee880500d210a258dc23f05590c961928b1a91ab23543ad4e4795ee2b945908ad114da293c517853312c538ee14081ec9c2f106c76e4dd18032381a6d6c2c5075936962e783410e0a1fc26cacd930d5e13340294d938d660a043574d8385b633d26a4c1e506051d0e3fe8743067a2d164028b4485f3026c17c4d0d89b21d723a1c8050e861fdc6a48d0d06722cb43df8b408dfb2a8c37e8aba9a930c843a1c8050fee1d0a69dc7d30f920a7c16842339022203c119872b2311186630c8a6e957f34ec55f859b143534ee2cb85a514392f9e3ad86ae85b3128424f84cf05b12c7e5f387a10a263a4c58a4a9f963e2a7a203caa5232e2b9c2038b169a6b2a5c56c8aaf144629841ae8c8c9a1b1fdc4028341066e040a588cb0b16222b1473f8b0e97c32a9c6c18ab48c330b6c30c46398c7218ec0088be08c13078435b46078c12181c5f78dc29a1716e467ec6ff0fe133d6765881099bb1fc465cc33f0ba5248e55a89231a75034e65c8b2c814b0294069808c998f1d346164cc5809e01343ae4cc3809a07945c34cb9957a2d0459d8b351516294461b8ed9134a25a46734cb58d6a00a43584cab86e237fa63dc3a1056a0f6a5e5c3710d621abc20681b921262f2c68a48d7889e235a62cc6ed1d55280e3d18d4107b9115627484548c572b9c58b8e6516822a2c4f485eb05b642d2214c02f0c562a94017862b18b22cb4017862b085200bc3158ae71cca2be430f8339064228c42c48a0298b300bc3158a6e980b17ac5e38be918a6424a501ca8b197228c2497c96d19b91c0651c89a514e512b66748cf907a5087681d917d101901a66028069095a08722c2cb230e8a2cd2256c62b165a18ac214c68f1d4d087660280690c562cb460280690c562a943fb8c0500d218ac5a0862d0c5218ac30f821d15ce0cfc1b48a02843b2b9c57c853305ba0bb45a08369115e222445889b111b2161421f913b0e422b4c10e8b3b0e6232345918a31065a1bcc2568a8a843b212437c852918b101a603487f708522bbc56e8a9b05da2cac3fe870106820872214c68f125e1ff434787d70fee2b9c400842916663e9458749998fa201de03b87ca80d31ff457c87fd154a01a43fe87f71682266458b4c679e7228c24ccc5331331311e5188ce9151530a63fe8e2889a7134c16c4c218ffa2a92602c02f0ffa2cfa3d2c4ed09be1e925fdc87510b6025417a4155914a0552399c73303922e321fdc02107f51a4e3ea869297e7193c80949818b1a26020f5c2ed03d511b616d846c97c318ec9084ba787822e9a5e8c5a9180901be0378e1684b73ff46ca41eb85ba07aa036c06d04b52e9e3c790de96db16a45d34b4f83f243e24b1c59f12c52c9e347916a95db0b748404adb85b6330a2c2c5851d15)) (q (ReplayFast.packedGroup 6 0x40240c780bd100e044c0a485e915a62d045458af91cca28c44338d8c817b17fc05e4c5f80721b8419b832116f2116419c87f116ee174c220833303e2083c36582a718e639e441787c1889a2b4c5458af91cca28c48cb87c0942f285c5478a9323561f0206fc8e91282029450b8a8f152646ac6c640a59cc6375201cc6e1066e037c05283210fe22de462f85c50b96121c6f2803898bf44742348c73041e1d0a01cc6e100720cdc052832116f21fc419c80df19860ccc2e98cc700a602a4243845d091a316435982fd18e6003c107811118be3c040b781631b56052480f880698e73a2c6394b799ece4002052c849106620fc3708039066e330c1998d9d00c2392402781111e0202940b7817101ba083c367877516f209541c28807203e31fa724cd9d00c2018c06f86e1066e330c3ad80530d5e10c42348e490da5367606f86e100720cdc66183331ec23e3c6ce875b00a61abc21891fd18ea417603282d09f1f1b3c3a18781001d3d86800877f1ea5367637080390152013c419883f01be0cdc36583210672083c0758065054a023408b8119095e441440340df8dc200e462b80df1b3a13ec007803b200a117c74582a51ec21d2c3ad873f0e9a41545ea899910661fb43708bd50152401450f833906663e3c78d8575070a201c82e901f8bd2407a850c3631025407e5a08abd1afa2c5c518919721950e161c283589f1f02342bc81190c853d863e687cb1092380a6cec33700c2392206fc6e100721b3c36987812256037c74c8f010eb63672780c11123013a663198f8e9b3b1b8422f8c57066e330c1998e031a761fb46ce4e61a13a03d2724c321041d26ce5858b1510022014587872b136536767198c5703ba0c0401c8d9109f6003c22f87811d1636726c8c0df1d3215e2687ca5915da2a3a653c6310cf527ce72c853100c643ba40fc2db1c9111260fc84490ed21b0a40dcaed24523e2a043c5af010e156c2ae84d50872005c2028d910c2703940b88576810f16bc309861f1e3e2e240439147004e101402784388c2710a45a0881b11ba26dc470895908520cf430989dd13f2283455e8b1716462b4c5188a6f15160dc42d281851ba6382c32f865b07460e8428385f111023f4443a481b88520cf404784708c27023c48188dd08e32af45378a8b209e2d02214c613103611c41a0861310620cac42083371086343c806840d0ff21fd455e8b17164628c45378a8b166a2a940c28ca70852240a304c04f00a2009c00a81ec88e311c430985af0c1210d4216881f1ace370c0f081d700a602ac4f94dc390321ac240fcd87103e370a688cd1121dd18262388613201a361c40f86089c930d747248ca688e3184c68786f50dfe1ba4420883108e2361c806840d0fea2cec58b8b2315a62cb459a85131db21c8c78090a888e320c442085af1cc215dc30f87f516762c5c5918ad3165a1a1c2898b351db21c8c3d08989131e25844b6895913b61af420684711e0f17a48064e6180a23ba440d900c9cb316bc72c46138b5e33f470a83410dea1ba419b832b189a184c72ccf071711184e2d786131a23018c0b885311e3d184e87780e50ab6005c30984389a1f1bec41f8e14989b15748a38087002e2e24688857a88532cec391842896eb28c416d830505da2374461896114a20d0c1a281c71a0a0bcc17b8ae7011e02440988b75167631344218b410e62343c7174c4d99b2071c50689f913ba407c6ee8b2d168235bc1bb873115a638bc35184191ec12dd6601884b15a6304401f8c4d16590126573804916ea2cfa024c46f15ce2c8c176896100922af419e8a51067e071c72c8e6098671fd45a04049809211bc7188ae7164623744b08c33068229440e38f29171d30ce46e89351462177c04d859f1865427e0178b0880930dc41ae8049168100c64b6894111d2164c01850939f02014a847c1f120d1421e5458b2d03f241a2840c8bd03ca014a795c1c70e623caa83bc6e70de62cb459181c717ed323646e8ae7191a0b7479dc44d15492d5629f85c91e7631ba222c44508922d5280fc1c719b22fdc6ee8b409807212c6014ac5962e169c80f888e8e7b2afc562859f14450b7e79082df0e7a418e34b8472a0bb179c63f81192142082401c505589ee12c224ec459084e1272616c05317de30b2033c0670ffa44ea829d177160d41463ff8b08a09b2bf46ad90498ff62c02822c5eb1681191626b849c8c8319043fe8644a06b14cc574451b88ba146c24e5033a07a2c12813d0a7160d159e158839d0acd4096170908ea0471b743574b4989ea140434148bd917a171421989be917b02d402688bd0ab6440c5844adb9d161f3245ecb49067228c429f8c6f01920ccc55e85c1162e06142c08ad3066e2944248c03f092122ee064849181e6225c5b083d3195d0a7e2b486af00ca0a7c24887c88ad31abc6e687d309231244701440786560cf45848805232e2af419b8a6f15162b9c1a08a31154a0d742368af914de2a2c16d8abd14622b9c4028aa506ba323446c8b6115b602fc6058406889b201458441ff83fe22ec45e885f00b214e4310844d0ad13e761b882bd1f3a0f5a538ca7120f6294a535caa115da29aa422c845200d05460a8814f0619407e2d88a309f632aac2c38aa89c632b9c7188b2295c329cc5588a1905c63ec2522d03b11ee26dc5248a451476258473f45e18bc2) (q (ReplayFast.packedGroup 6 0x324065803310b6010c16045f79292131443a85f704da410a033c2710479004e0fc82db01923c2c67c906880231714601400f8022004c00780668d2b14e434a8472982b157426a8d66980f133c26a8680979f411457340d781b2035c75c803680ef31cc745878100ed2df62ba817109f52de674984fb02e215ea394c7fd15851c46394871096cb02642a54aa38642037a54bcb0710622c2250bc009160d27a687a8510936737ac45dd0eb0da516ee2dd8e6d01b244da41fc7d905e9207633d86830f83050403947b38fca2df48164753940e1ff4506475195161aee3fe8a7a8cef359c2ae84350c35197615e8513007e0614330895512ae230c48d898b19da120435d8ebc892337ac2328dbb0db61e4c0d8822b05a909ee2e08ee4801302e400480bd81d22c5a004c80906720c8405c83330922187c05e80090ac6044e7e38a8b154a0b8c08940bd866e0c8405c86e1066620cc6ae877d105e318c3ff82370076018489a848d133214ac02882d080131d44248861f10120cdc190800900720ccc05e8abd1646294457c81851a9a2e2456980bf0b4a00fc079827b11311246808800900720ccc24887510cee2af45918af9030a19744a9827b97d2231413d465d8cb619742d285051a122b4a33bc751001200e437083330ffa41346ae85810ffa26ec4ac865b030a2ab2248c339092219da3a8c3390cef28c42b6c7fd144112461998491157a145e3fe8aac8923163c190800900721b840c2865b12a62fa44628c6b12a62fa44aa89410b1e20246bf8441101a389c1f2c611071b1ff425642fd97d2231479d427b954a08ce6ad8803166905165578a7d14460f4c54b4113a32e2c5c55e8a8b16822be45188f4315490026190833701721b84199811300121ff44198d5d0672385457d85810ffa1f746b18a7b14422ab45208ae9007e061445d40098bd2044c0048b0900720ccc63e855680130ccc05c85e90226002401c82330b5e17240a242338b8a17242c0853f157a2a2c5288c6f14622b4c5aa81850921063e00c8dec828b2abc4d98afa827300642028f68801300e437083331f4e20fc2e28139071a0bfc40e80091a76133c2af4139907e20843a98c070ea202d42af8b65003210e2089c0b901be1ff43f9902681d31ff457d40df9cd202f658480bd06660ce440280df16822a9455e8a8b179e28c206fc333100a02f405c80390672463c5a085eb01be2aa4480836317d2200411940df8bd61ecc50e40bd962e02e601c86e10666212419c8bd5066e1fc42c085cb0b8202e400b8019017a037c3fb87f518b2044c3908753103a2d94047818e81bf1b845ea884906420cdc05c8019028a3da422087f10b82172c2c0833900720ccc07487750d9e07c41078e8b0f961c84400880314f631648cb810901be04e450b89b711da22c46d0819d938a15b2074c6e117aa21241908337017200640a287f10b82172c01c8a8b1f8e03a20a2c8490dc21df4367820f054e31cc73c882e827739943fe8c5882132b445178a4f15122b9457b8383007e3634760847e817b02e4370884906420cdc00c8f6908820ce45ea87f10b82172c01c833305fa0c040f4827b05021f2c3e9877d0eea14143398821017a201462c858115ae2bf45748ac3138a385a05ec0bd01d229cc80e8a88817b03a405e40b98dc221243f885cb066e2f5419981090172422c370884906420cdc1998bd50fe2172c7b4810988d24474032813a81731b8419b832101723da2074ce311cca2cd45528b230c220b8c8b940bd94ee29fc5418a751512067420d8cd681731b8471388490fe2170419b832117aa0ce401c8333002a03a436686d30efa1dfc80281f1017a044c0a2862d100a0f1c05c830306b6472482a83e50212465c545813911ce2fa4479851715323d8c55143e58c5a179c33b8174833b35d454441399baa0f9418840b9827202e409f8174828b00e437088490fe217041998339066e00540898bd50b9616044038145011e12b40ce461193d22d02256cafd160e1cac5804395938a2ba21c1cad108362c820cecc59031f2bf456b8b01182a2b0a0a2c30301f60e0c0a2411382260c0c1c68009028b149c69d411385fe02e40a28820817b1df437088490fe217042c0832117aa0ce401c83330f5e02f43fc8c070c22063c340861f157a2a2c57c8e65146212b455240bd802a1d7c0ce82831f8e0e5201cc6e1007200640ee8e33022640043d687f1017a172c2e08b84817b044c800877d0dc200e4190801903ba38cc3d687c10e962e1c39083390d660ccc45e80bc8f8338546b88b8482271f0442481128f831b8401c81dd0d660cdc640801906661fc42438b851c2a4474234813b8efe44d2089c03903ba38cc3a587210dc20ce41908b87028e0ccc41987ed0f5a044c3c980b51acd044e0a38113016a156a089c6b3017b10345a08b1715ce399422685eb027500e6190803916f2119401c8b79080a02f437086af0f5a43640f888330882219c089833306721f025bcc6e1066e2de262cd03515ad219e213845917922de2089c0bd00721b846618f03085a014c3f689be817b00e4370833306420cdc3f88b79080a116423186b30d5e1d3405e85c11c0631cc89a877d210102f601c86e1066e0c845bc84050d661abc3ad874b0e420bf41808c5908c6102422c84410fe22ddc19c85d318be1b3c3be87810f5e) (ReplayFast.packedGroup 6 0x1ca54dcadd15362b2264fcc9f0fe1402659c8abb145e2c541608ad094b729a452d8a62a0071a3c5804c2198422a527fec2dd115d265e5128a111432265c5094d4b9baa2a5258cceed14b92a6e5328b191566291c6a58a9a9ff70e6c71c4fcb8666297a7ddc7d90faa2b0c5208a2114f63bb457f4fa791d625bc43588e712be1a1c0fc8cbf038e3b1423a8bb69a0b32fc5204ae19a0a29ea046c08d00b52a365708a8c9ce339c45314f8f94ba28fc7e58aaa9f0b0eec1f940dd954a0b74537403781ba00da682cad714be2bf45108ac31a0a29022b4c7f316110aa6154829b0f950a7e2b4829f0d6114062dc86e708be3aec28082749ebf0af43ce8f5e94b7296473f8a5a9ed345947744f6789a2013c0a090c6998f1bbc6634c5f8ffa290245dc42d0d690d8662f8a1c86bf0e741cf835f06c121b645d86cc8e4f21b4160406b873623ac474898b12063334656872700d53d165918f438ffa2bf2784ca6f1ba31ff452f4dc58b6a0a626d8cc030aed0b662dc86f31a12117c6dd84f505b111ae00c846a885710ac029429f853e336e13c82d098670b443e640a98152016a46fcc831a7518d631a88de9367381c1a18e4f13660b5423191fc923707c43a1490d90ae1ff456b48df8c6e003a3bdcf090aad1d2680188ae8c2b17045cc45859b8a0f72055c77b15a62a9416e86990e1a1fc40558a510c2a1c842c2873f1e9e1d245a08b3b137e0da483d840d136e237448d8db10ab643a458b88570a260cfc51885a51c69185661986b103722a9430a8a31184617a42ad80b1014e243230acaa506d21ac40dc80ab14a21fc43bd8ad305ba0bb417988df10d6049c424884d1676312455e40ab954a336c35786b1086a10b40dc81e103ae014c02d80ab0ab617a430a8c231681336e55282dd0d321c3439085851e9e2d041b4907b136e237458486050f2336c42ad477b8b8a439203cc0f301ea01e405147438e861b4c6f691fd1ba11b1e00c80150f221b1c35847798ef21dec0074cb999722eb23cbc01519b63fec27f87969e0b05940b183189c730b8c7a28dd49b2326dc4748e7497b70dc48214bab88ce3a4c78f490d8aae39ec21a8f4f212624320f7ce8b03dd2bd63f68406959f1f5457d8b03160e2b0c8328afc945b29a45098a6114ae0b0452c4a0b962e2af459d82c18a260b024fdc5c109f2156c73d87078156016a23bc84f08ed1bde40090e30e3d1aae1dd83b9001d074e21986f680cf074c0339216855b1164212849884a3003c10482510f120ab2309c20913f61b3a205c465070315dc3178274849b0144126901706b109d62bd8b7d0aed04965058af5145a164c56740fb97e6160407d8f030db2330c029914f18ba273a07dc275145a2fcc2c0914f139e2b3c62e8f0509f201440f2812501f6157435986b5070202b420540fb84ea28b42c08bf3229e2b3c7828125139e317427c81e5085a03ec7858f0d04ee09f414180ad0e0e016c5ed81b70416080c1a380e5107a31a207dcbf3085a09d45168581229e2b3c7828125139e317427c81e500a21b7c7be80fa824b16045f9914f139e317427c81e500a220044018f4f1c723cd409286b084eb2fcc2c08f430dba1b7c4e78a0b18ba13e402881e504ea20044018e39024b10b430980ad175636441a3812520ad184e02d824f0c2513e6874912484eb13e45f98f430dba282c4e786df00a2079435a8029085a03ee35583f9120e03ec1818807068e09d45ed8317036e4512355c05117e6273c2c080ad0aaa016c30981b504921aac23380b71ec7003c384c6330af2058c33e46ab8aee1b5c318870889f316045f98f430dba282c35486ab1e1a155c1c080ad146e1364205c2770c26016c8a1840b0aee13e42594613836e082c36486130af53d0e5f98581229e273c5058c5d1e163d3c78680ad0e0e18c45ed85772286119c0ee91230d6601442aa80b70cfa19ec0b1883d00e53c362ad8fbb146d3c2e35886af03ca10d40294c5d816a183c2ad47078b022fcc8a789cf0e0e016c0ee86b3086a317436686cf08ce082c1018209001e02dc1a38633120e064c2aa867c98bb27ec384879709fe15da383c019085a1c1a5f9cb13233a31742c085770c4e18c45828a210b422b9a589cbf316252de65bc857685031b7478041e9850207a2780ce9309f531768ce845f15c731745168ae30b3e2b3a72ec80d168127467fe89d08e0f450c36687071cb935a636787430f2d17662bf857908be176202ec1731ad1016e02d805c80bf1fec1fe405d80be01740074edf93422fa4765c80d160d3b062c085870b2a2b9c51890e9247d0dfe1bf83af07e53af610386e51e1d341604d859f038e0b6c6828bc51dbd39e629f8809162e2f3c8c889351e191e063c0877f001d1756340867f0a521752732d199138527d622e89f49cc72be4724c7fd15d1385e34487fb145137963fe8b028dd718f431f845f0dd6003a6d5ca9305c629e26d0c5bf1d01367617187a10f4614246d9916f1f0a2d4a6c5c77d1cd935d641c8631105d35c600b91468f831f0433d4cf98362083a66bc63f0c7a003a5dfc86b123a33b45df847e98fb16d47654c6b8786003a62fc41b1435300e6c582d892932cb4183c7fd15fd0b060c285a50cc1090e2f9872d1019010e01f82428067267c5b081f9134e25bc35f87d7061e0c2c0ad86910d861004625886b060e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6c40f34bbf807e21ac5df8df91891343e06180931a13153484e80f099d7117c9074c9d8de6309a5ccc6ed1731325e2698c2698ff20d46d245478382151c7904bff8b0e2a4a5eac513199e1ea481c828f11012e8e2dc8dc5178218c441a90bf235e123c2ae868302c643ba5c1c5b9066e01147298d090dce117c6d8866d217d151e3ea87d90a8d2d3e7a78f0a8437086c88b86cd1eba44aa59bc5ad21c92c7e7b983f295d7077402d4ad988be16cc1c0421b80c6086c8664ac5806e04440464abf816e13c46cf4a8f8c1643a433286671b5928163fe87f3204e1fec8cc8815136e24d42c08b030a9604ec5678afd0b7240ca4fdce610a9526ce62482c114850a8e3ce8b1e82130a8c0844611879e184210ec8090439265616d8bfe89bb202426e477b8ac61dea433c01910cd26365628b3e814b0c140524937940a34d2498c7fd080d21162d18c3a823b163c7d640ad8c1a211202dc0ad00b5045e08b805a8223044402d40e1823a016a05dc0e100b5029e053805a8113022402d4017802e02ea091c0170245005600a812281cb005407248fd8e4a23da055c803015521763fd8b089037200c54a48139006465a39ecabf0e7a2b62253ca5f160e29ec5568b37094d1f1e3ea8d028f77365c66647b9820a204a3bdc8fd1fc215ac64a80c9143519ae30789fa8c232bcc53c8af715de2a4c51f898d1555176e4ca8a8e8b132acc5558a19147229cc6758aa68a6719f43f68680843b463c81d821d155114b65e78b168a3b17ac64e45198f8e2eb208cc11900b502ae0558a6e8a0306e46c4448b8aaa35248814463884e3d6a161c7d5101a150c3504033934e267c019896f16c2312c5a78cbf019a1f543eb85191ce60a5c44242ad85b61a1c689427583f23b1212bc32d175a0d0436d8e670b920ce44d98df50e8508be6f28b3a8437119413a42138bd23a120b9c173007507be400811e83db1bfc59d8a6f20ee29420cfc8050f7d063e10985c1023e1bec5cc411f804e084c3fb8759023e1bfc01487fd0fee3b3458b91991852063c57c900d0bd220344dc898b166a2cec5968f8915a5047e3fb821323321ff419b833d065629bc54582db023e09ec0478b41100a206a08fc7f7004e1ff419e8213023e215c5d187fd0fee2be458b818fa3322cd46908b3a82eb17e43138341066e3aba08fc7c71c29009e19b8026810f2cd45918b4104ae32ea013c33d04260d0404385c5008e17042d786e90fee1ff408f818f16821fb40138175047a0abc55e8a3114de2c5c1188371030a16120bac2351c7607b40288120804f063c0238175047a06e40f6804d23321ff45a08ded0da6005c20280270abe17a440689b712c22e0c59a417583de1ff41618d68823f021c10981f1040e1d443fe87f714de2d041188b5520cd021e08f82130dd21fc4195833d066e0d043fb87fd04362d0442b877f02ea021c0cf86d30b1237b20cfc7fd03e2067c30f822f04632af4537861116b108be5188af915162c5c2c78aea833f1ff411785e9100a067c296422f8ab63a343bd4175823e1ba43f887f70ffa0cf410d88570f7205d411886cb094105d63748213023e1fc43fb87fd067a086c42b87b9055a1eec3c0832b06822d0419b86d308c620142808175091608bc11e85e9037214b47008abc8a0300548a39207085e122c033910318fe014a231c6e90426047c3f887f70ffa0cf442b87bb06562d0419b85db045f1ff42ab848b100a08f46b581b9157a29bc3088d228437047c10986e90fe20cac19e87f7066e0d043fe827b1d9a17e44248e8d240e179c4028627232e3644230411f84260cac19e87f7066e1ba43f883410ffa086c2998463001e140436786cd040608bc22c805b023e14742fc862d0ef514763fe87f10fee2d0442b8175090a1f343908805033e10fc552419fa32e36420bac05b023e1ff42ab855d137e487c0cf88050bb60f1c0ba446388ba1b4411884a10a3a147c42b421b8426021c299821a810f0cac19b83410ffa021c31385f91d5d086e10986e90fe20cac19e87f7066e0d043fe821b1682215c36786cd045e118c03184690b1347f46b844638ffa003c2318c75100a1c847f48d6b0aba023c40d8a6e843709ec76685f91d1a086c2f3866b1d2618b476842138682084a299c20521c114062808c1684270cf43fe8805005e0cdc10985330dd21fdc5ea810284270cdc3fe88050fee16241958ae714de2a945188b411c622be41098a8a8b131fdc19b85888c57172c5cd45898ffa201420385cb020514ce19b87fd0fee410c299832b203e18aa299d043067a1fdc8cc83370ffa20141c18a6f16462b9c518809b1a1e106c2cf809b0a662bb45494533813614cc6ed885d12621a245b0832b156a3f9c49b4383a3322c847d28ae5145e0a8c57b8a6d0706162464b5043867a0cdc3fe90430b6a101a821c7f70ffa20140814d2396b20dc4691501f8b96101a6f3cabd162e379c528501d96762c8c71891749daf2cd45378b3b16463b5c52850119d1608f2798c4650d9934865698d211659354615e87231e6233622cbcb3b16822b4c59185971aa1303e5ad83711e5626da1b0cabf193a15241b08a2492c728bc572896315a12d2603181930c661342531cc0f16711f0656e84f5969213d43e0487f95ba0594268429d94d221fc519829d14c5258e5368a4f12c62c8256ec4d11ece) (ReplayFast.packedGroup 6 0x30847a187fd06ba297a1ddc3830ffe3d0c3fe87fb0fe60eea14ec35d053a29b21aec35d14810eee61083270656464c1dd8a5e87972bbc5788af70e563e3a1ddcaad095a3214520438d8ffa1ffc4578c20853b295c7f7829c87070e0c06d82990dd2317a1c1c0db0fe62e6c6e887fd1e861fec3ff8c2106bb2c1c581911116010c961dc83bb001e18d406d85210795059675b8d7681b71fcc06d83330649036e19283210b0216d42e085cf0b9619a43ff85890ff60c9405c833702ca1fbc06d41098f1e1b5a06dc39902762a3411b87fd0076018406d882b0d99036e8cc8c21088211a406d810900322c0c1078bd7148905962c4832501721fec3ff86690b9617042da86db0fe60c84199877b046e00ec0b9894323fa05947f58532864b16243fd87ff184219a42e585cf0b8216d43fe835d076e0f041e1800f0f1a1fcc60d8aad064a0c4c69f432582761ff44b18325071a290457e8689190a297a1aeca7f0b121ffc6108669073216d42e0813b0b9e0e0c3be86e10d9e07c41ae8a15144a385c71c435d8ffa29ec334858907061b843be86cd088229fc3ff8d6b0ff630841cc85b50b8204ec2e585cf0b021ff4570833d155a036c2b6835d08da36aa2b6ca5d1ce203243a4438394fe1ffc6b585890ff616d42e0813b0b96173c2c086470fde28ac2b6838315822b545788a5d18ee394404d872312110e0e2c0813b1ad61fbc51588db0fe60e0a2b6c5cf0ad928ae5798a2b150a2cbc58e80c90d121d2253fc5890ff61ffc33483990b6a17042e585cf106a1ff436d87f314fe08dc1a18aa7128632946d588db16052a9e36d877d1f4237ac11591fd0d6529fe36d83b9067a23f24a1cc83016d16262da87fd0b122ba249fca1b154e296416e835d127122be16e8a5e8b1319a42c483c10786003c41a87fb076e1ffc2da85c10b960cac45785210f061fbc89a48af984204ec3fe8b03064229fa2c4c7ff184219a41cc85b50b8204ec2e585cf0ffa22bc473893f0d76250c19e8588928704ec4a18a3b14223dec523494398420b8c7f648af8ffa29ec3fe8aff0ffe308433483990b6a170409d85cb0b9e1fec17184730d1e383c5148947019223bc186458994420f4c82f8589066e295a334c7ff1b561fec2da85c10276172c3fe8c210cd2250c4578a7f9586297c16e8a7e95632b0c53fcaff19962c02457c9430fb619a46d587fb0b82172c2e785b5115e236e404879d18421ff43f78a7f14f6290419e8105155a236c5588a131e723e3246dcadf11b63b3c6db4ab1873611b45104a7f8ffa085c53f874311fa019403082091da23d4c2028e0694ff085c57048fd9bee1d0a457c7db0cd230843fd88350ffa1fbc1938aad115e29fc3b088fd160129fe85e81689287308433487db128624fc3fe87fb16022fa4392903b06662ab24a1c7fb0ffa2c0453f8be906421f6c3348c210e4a40ec4a1833314e5250e2e085cf0b9616d409d87fb1b5619a44a1832114fe257c61087db17d21c9481d82e308e61a241998ab3154e2aa450c8fe31c3a3634220877a94ff173c3fe8a2111ce36ac1908c210ff629fc54183d306662ad253fc8e71b5217042e785b5027636ac19089430fb619a461085cb0ffa1c9457f87ef0666236c53f877b0882363453d4a7f99aa29fc1e98ab099ab1a2420d8cd51e4936a62e58728928719a46108dab0ff616d42e0813b0b96173c3fe83211286383c6d4896b16fe2b0a707cacb14523dec5414da99c3233561718a7a928724fc4a1896f16022dfc66a8e188fb71ff46ec477b866e11ac43647498fb61d2447784411b5119a63fe8b030ff61ff458086690ffa1dec57f4669906a1df40b4882f0dc219a4639477b984236ac2da85c10276172c2e788350ffa1a3c3bd8321064e2ab452f82dd1c1e0d7446c82f51442026c56b48af865629023bdc68f027616043fe877b1f5a22bc3ed88b111de29ec7e28a111ef628ea7e2cc21067a2ab41e98a209f5b30846b582e3066e28d23bdc68f0d72308409d87fd14f607e417188af110e22c44b7877b0c3e20bc3b091b69c9307e47fd4dab8b6a39226d2cdab19fe29e2039c83505321c146d28f6709a20cf403946ff8b961bfc14c4c1b8dd2306a799c3270ea13c1e4af8be90d4220342068f06958f2b1c51d8aa71e6629627d2c5f11a3939ae3198e6a9f1305fc0998c709f0b40a44084f7380523b327adc33318993c863fe8b009d0b43a480347bd8326213c3de852706fd18de31b8e849e031dfc4fa4ec58bd234721c6c80907193abe3058d669cc3213c3c08fc51cc10f9640483e49d0b0eec8974e618f02003c16387ca9c77119423380e31d7202ea700c2e520c521ce2bd857701b23c0206bc46508ce035a1dac5cd1ffd0aa61d983b5001d05a631a882e82470b8c868408b8efa1b64719883b21b20aa467c4015811605a400a408b811605a4091448383263e12020c41b0b3a1f548188c99038e07240e08e1f10e621d426284bf0a9e120c04d80409bf31b7c00d43d187a201b26fac1b9185536b62dc8e5308be21346d68db09bdb0b646d6c33d008932e64258cb89b3f17045cd4d719f6e43a261ac2c1177e255a5f1c5c117c519ae3588f0b03ca077433543db874605e41ed424f986a386a0eccecd21d2201c0ec824f036d35262c98bbe9a6b1704199900d18ba059c690c4cf157d344e2e28d6e9893)) (q (ReplayFast.packedGroup 6 0x1c64de886f086d00ee2da834100e21fc419680730702102c23389430076029c33290e90af2036406d8402814f16d4205838108ce359c07c80b1014e18cc27c80db801e076c309403b80e216d41a0832d00e6102c1c084671286036c3f88c7d17ca009403482d5170a06cc0ed81b1033634fc07b87090076094440380f90ce215d408390731b5e050c1ac40f98b6a15e407c853281ef2e140ed86170a5e15e485186af0556094468640db8b6a189c60580f901ee14cc77283cd0a5e364a039cc7d17ca01ca05cc6db00e701a4039899c80e316d4034807118162c22039c80301a501c60348a6f00d20cfc11783410db60cb405f80710ff2191c076807316822af459689f9141a2b4c528908706e204bc15e88e711d623a41d183a1181a25bc481847108920f74440812b114d01ce36d8a73146a2a045448c8b10062a0a038c069133a1fd42794069906a036c0398b9905321bcc05c8071178203e4034407180e620d405c832d01b62e641178339067e0a6437986f5175a1ff410882370ffe0a7457f87fd0d1e1fcc2b782d714b201c451942d79916290214ec0b9067e145a11bc7fb1e4108463fd8af100e620d405c832d14f20ce452e80db05321bd451f8bad15de0cfc5558b99045e322c4d28af712e61fe44778560817320d406d807317320a64379823700d202e419383330ffe1fec1e786f5175a1ff410840698c6215dc03484d0846f1ffc05c87fb01b601cc1938333079e0a6437a86f3106a2eb45cc87fd07c6064c11b882f042215dc2bc84ff0ab10846574822f1ad6084457f4237906a036c03980b907da0fc40cb8177064e0ccc3ff8d6b0ff61fcc1e782990dea1bcc5d68b990ffa187c31886671a862b3414e84f90aae156c35486ad011e0a1411f82d71f7608445648a271502164c7eb8ef119d1084611b8acb1492084451442378ec608da16bcaf115de28fc53c868f119e1c948b689a4853b2b346b5813b15622bc45778da5147d08de3478fbb17ba28ec67f8dfa84232a0c0098a6681731fec03980db05321bcc41a8bad173202e431887ff042208dc38187c0842318c403980db05321bcc41a8b991cd642fc56e84f1103902e641a80db00e62eb43fe8aff0ffa2ab403980db05321bd43fe8a4100e6036c14c86f5106a2eb45cc80b915e22bcc46782bd08da322c52e89f7064224bc4c440b980e6036c14c86f30ffa2b0c1ae844b01723c8403980db17321ff42b287db042201c45348321150901c60388b7e8423322c58140b9906a036c0398bad0ffa400c57f40b78ed6256a039c0db106a1ff47a183250ec20f1414e807306660ce4190833704221fec3ff80b90f1e1e3461082d70c6a1fcc8cc87590fb60bfc05b8689165e292447b8ab485ff466461085e1155a30845228b02816f3d9c1c1805105fe02dc7d442ff85fe0c1a1c1c05321d219ec2678556860f29cc5428cbd14690bfe17182ff102a0d8c55642ff936e26e44b088e912f21a8c35081b9081a157417f8285047e1c5c55a8fe714010846039833706420ce4199829d078a3d0c3fe87ff0ea211a41834073853a0f1419287611e86036c41a87fd0ffe1fec3f98829053230841c1919300e61e143c186fb0f561ed43db800f0cf61a0c0c881930bd2327c1c883cb1e0a08440da81b1050a43a47238a9b15ae0f9485c893e80e70e0c41a80db05320c9441487fb053a31fc3828703067a13d4039435d8ffe308214ec29d06660d7214ec3c5064a1d847a180db106a1ff43fd87ff0fe63f546b786ff1842464c14e833906420e3455d8a891656125452742ab855638321e2c0db0c62154c6e5863101b615e42a986ff1b8a1b9c41a80db064a0f1431887611e860f9c007878b0fe6464c3ff9199217e3084220848f0cf61a0c2f480f9103a0ccc1938ba31ba215b42be8b471656293c5178b9515c915f61b48b93102a26dc4b68f2b183e291a2b6ca3515122a0c8888a848aa720d406d83251b8a0f1431885530f1e1e345e08675001d154e41a80db064a37141e28631217e13fc03983e78ff61c0a1e2c6310f0a1e0c3da800f0d06058c2bc432581b620d43ff832506660ce419083e70aa618c441790bf046e0f142bc80b91b1d15666a2843a8aa71ff4192832114f60c9419987fd155a1f6c3ff832506420f9c19983391e860cdc3fe8469060e02e43fd8c2107ca2c0c83a8a4088d3308417186b90d0e3d0452086870d7239247dd8ae887cf0c947a188350ffe036c199832105320cdc7ea86e706720f9c1c687f31656293c59c8a890ff61bf40fc8b330bba23aa1f3c83501b618c441790bf0af2123c0b7881c871b1ff4610838d07ce48843fd8aad073646e21c6caad101218441c68b0307771cc481d438d86c626dc4de88e910de2a7c1eb82bd146a334c50843258ffa0e0c57f835d01b60a641dd838d07061ffc6108f430ffa1a1c234833f067a1c1488083250ff635d42a98a7b0ada28fc57b83e50ab115b63438fbb1ffa221c44488b112de23642b68a3b13362b422b6c44b1b1a15f22a9ca5314b2284c58c8a3288d31ff452f8f4306ba20d406d829907761ffc3fe84690df60d0411b86310fe629ec5748b07140e27345818ac3155a28845ad8031136d11b63f98af6846f20bc11b887e88d33d0c1ae83bb0ffe30843fe8ac314f629045568fa70aa50d763f987fb0ffe1bfc06d82990df2) (q (ReplayFast.packedGroup 6 0x354453642a385321b6c12586e915f601e65209199160e0bb415185f10bde17ac19c8a07139a2ab45618afd1442144c6ab8185007e16944c4898711362fa47e88ddf00f10a8e55682bd067228843938ac2853308bc14e87fd05310a7676c8b2c85332bfc3b18b00849708bc125824d9e422cd2125c6e70ec6252210ccb3b1db22cb436d86e90431086e5698b3516760c9c00a8ae71cfe2dcc58489b9100a420a10cc32700e6066a10ac5ef0be2144c4b2895f12b2261c3888b6909c605ea0cdc32114dd00a60cd87fd16763b6459686e715a62cd43b3876516461a2408f8a510fee2d0450689dd13f21d640149199151601d47b9855f0aae2c5c047858116aa17242898a31007e03c444c889d112e226c4af8be9131624745b0895519921a8c407880d199a1c44240817b026a086478c831083371ff459d8ed9165a1b9c5918b350d12047c52887f7168246643ac85e9042a01d47b98d5b10d226e40e3898b14de0ccc6f340758ffa047c52887f7100a38c4610819b066601d210ac5e90ffa2cec76c8b2d0dce1fdc59191990eb2047c10a8e31128908562f487fd16763b6459686e7166a1a2452887f716823dcc6ad88691372071c4c58a6f0636379a108c7fd16821f844d08be9154a0eec398821120f62a2c53787fd191108463f0899f16c226845f4895f0ffa34a4327873113a2203c83d836d165a0b8c5fb87690d0e27e4506879516d221e48b788b51fc902ee36d86ae8173282c569408786ee192479440358b5e202404380351cf6487c2ad40878b5e15e42bd84fd017210cc21684351cb2011c36d8bad02e602ec2ad870700a6209442b8e99001e46fc04340bb8db6198c30d8857009a331466b88270d623d740f340b98b5e15e42ab89bf0172198c30d805109b22daa05cc5af0db61bcc6264035806a15744df905b243d00d62f4842d01763e4c01a80b9156a2adc472821481731bd478486db086620246478371136e26e44de896d131621bc58180b910ae248c8c1821b0ffe1c942448763054500d621680bb1f2610d425a84330bd2202401a861b10ae33141088b0304961c943ff86b118421ee40dc89bb18462564516424b94522c3c5658a671f7a0b0210dcb0d144e29945928ac90b4a144c0c287251ead084621680bb0bd22ad455b8725101a26e44c58210842b1a6470e86f50e0108462168435096a10cc7c98ab710120d0c01a8aaf10ae2f8410d8ab2806b10b421985e900d243a43078663006a3c7a0f5c7a10f52099414782be83b710cc37985c50946127c2788c9683b3112c2c98d7e83670a9486087cc825f04bc28b8854825f04bc28b8856825f20cc55e40fd8b7a2eb4412857881f316f45cd803a81b70b5c5804067808e039403185310db60d0c1018066806b110402390cd0176021c5a08abd14de2cec5968c8f006a26dc52a8b34810f1b6c8958e8b068608140f0823c806b3d3c4018c210722465c0f58c23047e06e438f828509fe1e1c3cc401581b616d400a80f9006a1994305860f17123c7c77f8ee70ab900d600a80f91082213406d804700d240347a8808f1d1a04bc2028439009e014430483972112487c72c8e992256021c3748edd040a466411e8fb9006a0d6407e8c20810f005407c884100d22134043412f81b600547a880f9108221342da8069217e15ec31990ef0656021a039cb41157a2c8c0398b3a81f3036c2da80f9217e15ec319812f01ee43bc757412f81f242fc319862f001e16d470a801501b601a4193832b0e0a04bc2f4860f0c1a06cc2ae840d1d2a1e244a241b3a0b642248f4412f81b616d48068f5121ba1a148b28abe81f316d470a801501b601a40d9808f025e0c9c1958e6b0e0a437423386c909a2003c2ba831907320ef461080f91ed2403207cc5e90c1a298c77084930e6203e20d9c5b51dd504be2da8e15002a036c034808f025e103420289c91dd227cc7f4804f22ca133c374816707da20844f1880316822c8c5378a5118da279c0e38e2283372d045918a6f0cae2cea097c08f0b6a385400a80db00d231347668557137e1ba423386c508ca182c874860d21120d0c257921f16922e240078a8f1842201c125871f0e4203f65a080f995da29ba00ac0db0b6a01a400a8e151a6a0c8419b860b21d2183438280f71dd21194364855d00b60c046f981d881ef16d485f857b0c66034e8778d450872157200ac5b501b6005485f857b0c6619947a8832121dd0056420833300d20c8419b8015133a200c034832110820cdc19980d2802b16d43f5840b08ce00548068f5108720c0402d84cf0c263d8a00ac5b508160cdc190884118ba0ccc06d80690bf2199430590e9171210e400a855d00b643c41e4824d184201d603a8b3a81b70ce403840b1957a294410a8b2c814f200c580407596822af45918a8b0a062942038c22f007601c40538341067e01a455e8b2315a629bc52881c715ce02c472a896711c601d2058c0690e463772053c8410b6a0fe430680fd0d0a3484806407180e200ec19f822f00d2029c3748a6f06562a2c16d8b41157a2c8c5698b2d06e21cc45ac8687136e3e2c4b08049011e1a842068fa2814f01a401d8087968208bc55e8b2314de01ce6078a5080e301a463e8b4100d200ec5f28c7d065a0d040388b23157a29bc5288371038e200c0434071845e30848cb8b41020a01c421f87311645) (ReplayFast.packedGroup 6 0xcb43fe8163025e28820b1c06b0a2e01d2097c7610532306c3fe8a41045e1694289829900521d8401f807881f300fc0c285a50a26227c5d4895901ea38d4160808f198101e636680f90d9d01d60358abd15a62c5c03c8a5100ea0cb4518803f064208bc5698a5100ce2be42c58513166a0a64014876114de35445918deb0e8603e622081f101f101d6569807914a201d40358abd00522a2c0978a310b921fc47348856825f08bc15e8b1700ce2be42c58185007e032458480f30fee22745a0898b186e333203ccad3162e019c57c858b068228c458487f700f20cdc53740759cd201d40358067053247d428c885704ae174a03acb1715a601ac0338299045e00a45288b090fee47d457c858b157a2f3c42b8c3504ae28c2035c067053208bc0148761079e01d411d833d025e2cd44fc8b1715ce294457c87670eca01ac56985131cd237ac5e78b41180a1104697891912a626dc2408d010cc224d401f86231ede3a5a035c02900ce01d4035812f906e337203ac33d00e9047e08f8b0880f32d041178b350eca1d9c0338af9162e28344ee89f905321d84584811f1bd63fc48aa8441151607c40648c4505b60c3c31188e711022fa403c407580520a6419f8067045e1d8403a8deb0d9e11040f88327066604bc3fe8afb0ffa0cfc5108837175a1ff419983270fba358c41b8bad0b021d843ff8c211bd60cfc3fe8a410a261ff43b086cf03e2110401f84811232245c4908be916c22324112822703721e7c35991fd09fa1fcc4178399136a3b22097cad3162e28c45288af9151629bc28985a5007e0324834891f090101e64ec8cae80eb01d451887fd05fd01d603c8075020b317c52840798e522b4a03ac07500f203f61998a6e81b32be464d8a8a80f31ff47e540759e8a02f48808067045e1d4c82981c7135a30843ff8b3513f2277457c87670eca1a2466c821510d1019e117802900ce01e4199833d00ea385441b884316462d045378a51135a32ba03ac29900ce0cfc01483271b5a01e419e833300ea2b8203cc067067e1d84014829900ce01e46f5844117ca36ec11780d91c2a20dc199833d15a62c5c5188a510b4a144c01f8481161224645f4880508c103663b080290532019c3678333092101e6367884306663854248406b9cd247d2033c105053200a43b0806b00ce1244367406780d6019c03491010ffa041481380d9049a0a641178761233201e407e812f14b6086c5888163159e0d8210dcbc7126a254c4db880d2011058e39e8ae5143a2aa45ec8f58825f1bac75d40fd81b2440403387fd00d20414035919900f2093414c822f005201147e682d708be16e46018eba80f3409c5b989b91d9501ae033806922021ff4082902701b208bc12687650ece0a640148761066e01ac8cc8b83025e2dcc03c89b9101a2c52035c337064201a43fe90271bd61e4c36781b919f20a9c03588250ae21fc2035c6cf03e21ffc6108dbb066e0c84034882f0fda03f42bc80bf00d504be19b810500ce01a43fe910101b208bc14c8b8300f22c42082c0291c2a019c082882517110416033829900521d8479887ff18421b3c0f88ebf1c2a440403487fd01b208bc12687650ece02fc18b8105243e080c035812f148229ec15e839b05c60c2447489030a22443458a406b944627f450c89c113c2286c50a8a1104720b8c15e806b061104162d78067053200a43b08f310ffe308475f86cf1c2a440403487fd01b209341178d670aba17a426a861b0872331435881b9045603f45178a19142a2844392900e81fb04bc07e8b1515a2293c2d28c3481fb1c941b190a1136e26ec4de88c312b221bc4d985da80cf440406c824d053200a43b08f31045e2d0451880fd0b6a041470a8c17002a37ac3678bab1286086c5c4831702c63b947a890e900ce00d4786866a80cf15747c08f0d00cd058e18b921f21de06c40b186b30aaa14ca10dc6650c6627547a88a1f040a082402d8342820b00a414c8761182e00a414c9101045e093406c8a3101fa16d42038a5115ce2d0461b8abd15a6167c0828bbf137241f2082c22f00520a64126910101b228c407e8b23043601d458440fd9682215c7298e150a5a34bc68c80b881f312045d78cec81b3093414c80290ec23cc4117832d1d7e0d0419c85bd01b21fdc63e82a30fe22c5c5378abd15a629446a88b231bd61b3c233849101f2018467c8dc281f3190c0078b890412100a06cc5bd06720d043b082991d7e0364537807301f2215c5d640d98ec20a6475f8341067209340148f31045e1ff403480fd15762abc51c872501b20aaa07ec0690ec20a6475f8341067209340148f31045e041458a8ad114da293c6a88b2101b337ac367846701fa03647418402820b01a41a0832d049a08bc392810514fa290c15e816593d20d72082c24d045e1c9403487fd06720d043b082991d7e0cb43ff8c21020a0ae45208725057a05941eb8d411ebd0ae6610839b146a29c453a82bd0f750a8e41887f0849735dc580421985721cdc666402984321fcc01442199cd200a614c86db04961ff410c802884972c0458382990dd229041258b0905460a6217fc33f14410a8e3ff8c210db62c0c57e91111f95092e12580691611092e58082990db64664374824b16060a8c16b8b1514862c2c5578c0f14c10b5e52082ab955a0aac5638afd1aa2297a155cb2115a2)))) (q (q (ReplayFast.packedGroup 6 0x182c0b3407390ee1be402440718de621dc424804880d7200c61040678c56012602f801480771b4c0da886c806b07e457f40159cd2051453780671372262c4db896d11ba24d459a8b3b00522d04392801515f200d4573803b00922dfc596806b067a2af41b8832b06822a2c16d85de80d71b6c2378af914de29443a181131c0a0cfc2068ddb146100ee07f814514de019c4db8961166a2cec569803b067a21345288df119b22c8a01dcad3006a005457c80ff0c8e05145378b4100ce26f443789b711d2237459a8b3b157a0dc46468a310076294415e8e11065a0f7423882db1f2e04ac0518188807700d480f80fe806b03fc0a28a6f16822cd459d872500ce26dc4b085c1006a2b4c01d8abd06e201ac1958a8b05b63e2c04780bc80d72d0459d85c100762af45288073191610cc7588d71165900ee19e884d14a241dc3f8403581fe170400a8af9028a29bc03389b712da2cd459d8b7f165a00d4426833f064e2eb419e8a8b16ea2c8a01ac01515f22cec59a8067136e25b45bf814516821c944dc898b128223a446e8029157a044c528832b14de0dc45458d1505b6294457c89dd13f20d045188e750b263c54064830f0742110c0d189ae802b03fc59a8b3b16821c940a280671372262c4db896d11ba2584014803b02060054038804700d602c46f786db02ea00d410181d7202235a2058c145007603fc59a8067136e258446e810300e229bc014896d002a01ac55e8b4106e216d459d8725137225e44748b2d189a396c72c80b1047e02fc0ba832b006a2a2c0eb908f036d01ae2da884d067a2eb4528806b1659040e5a0810303da2f92081cb3b14de2d042da8725157a0dc4081832b19fa2a2c2388d15011e06e46b3855d11ea19942068b231a9a42a45964103957a2d0459d8a5100e6322c8ae8b2c807703fc5a0814500ce26dc5848ae70b6a29bc46e802f100a33ac61080dd15a60da4024803b0bbd03fe59a8b3b16821c9403389b9131600a407f812f15a503fe0818a5102ca03fc08f4165820629440a28a6f00ce26dc49a852d0682319c57a8d0a820705145378b351676019c4db896d126a258466c8b2301fe14b45738b171682040c55e88571f7e399c518410396760c9c19f8a8b18ce26946f68b2c81ff3c8c07f8102828b00a459a80671372262c19b8a511cd22cec5a087250666044a097cb3b199e2c5a089cb3b19ce2af2081cf2310ae0cf402281da81ff0cfc42b40f9886603fc7d1407581f2263a033c0671c5501ae3478d031c59019e4048b09100a420c1998460805301ac014803785c632ba014c03700d21d84014822f0532019c59a87670eca05e40358075157a040c537833714a20c14089890320fe32ba089c069067228c44748c4f01b1040e0348af90e4a28344fc8d7706e20b6c4db8f8b11d2023c7cb8b53014602f613d8b08814727744fc813b15ce2184446407580ce00dc034806b060a2cd414c80290ec22f8c4268333027629bc16d8075067a37c476b4075827640746f5833d0d9e381447e806523f901ae01b806915160c9c01b8069151605e459a8067053208bc014819b00d22af454588091aee0dc44db89b900d60cac0398e11025e3234518406b80d22af457c8ad3065a0cac51880731a92294201bc0671cc601ac14c8179101200dc05e807506562a2c05188571a260d0419b861915cd028e19e803680eb00dc05e817901460a6403587fd00ea05e2051c7fd06560d0405140d5864e2af201bc03701aa1ff45a28abc81ab05e401b806b053201d65848aad0ffe20dc1998c211a26393c52f90a715ae09845104037820a05e411782bd006e040c03a8b0f14fa1c940b2407580ea0ce401b81030ffa05e4404822f0052035408987210e4a466467287c517962b7a089c03702061ff403a80d5067205e4117811302f2040c3fe89e5136e24d4853880900d60a64014876115fa435c702840d1b021ffc51e4113981e0ce452f40d582f208bc0358299025e0ce457e8c0f14bd01d601b81030ffa0f3c0bc880900d6019c14c822f0052044c29f834305da04bc8cc814501aa1d8458087670eca01d20a2c03701d2040a03ac2bd0be217bc3a989cd13d629ec51083950b1e01d4407837310ea22041d18cad0daa240a03ac58f136e26f444d88e910de01d41b98dfe81ab08bc06a8178822700dc08187fd02f208bc85380d58ffe0af41e78c2101aa0d8c4db89bd11d221bc0a28dff0a222852081c179079e202403580670052215c3f885d1022500de1e78179101201ac14c8029006e1ff442b8d130fe20c8440285d1020500de584806b053200a401b83c10786003c1899106806f0a64035876100520cb40bc822f079e20243ff86cd0d9e42f46328c2108b2082c01b83630642086c4178225025e39944db89bd12c223744378fcd1bfe265a112c17918420d8c01482990ec21b3c11783cf1012019c09d90a70b060e4c4868b01136e26f481588dd10de103449b8dff1c0a265a10dc4590ffe20940b68d130fe20234243808f1c0a281460441799852058e8808b06825f17148a740a3843629ea03ac0c910f221d444888811e5a05e417380a31fad01ae035822f00ce01d409787f30ffa29ec5748afb155a2c1c0b1821b9442085603d8cae82c72c043928afb1586144c1a083391482297c6ab8d97049504be03a87fd158601d43fe8afb00ea) (ReplayFast.packedGroup 6 0x2b4c01f8067162e01c457c858b141a27744fc88c1117e231c4358be916c2227c4ac8905023e0c9c55e818506e22d6405e8dbf1d0e378c4c8872d0e5e031c146888281770ff400a86ed22022d0459a8a51020628c41768ad3007e019c58b807115f2162c50689dd13f2044c4de8973124204ac5968f0301761d0c719840d085a07c40d881b908f6079c110825d04f2048463a884b1ec236fc55e814b16b20ac4846412b802a1bb459a803f15f2112c61f848108fe1d84282840d0f9a35b41578b9e82270ff400a86ed22022d04528810314620bb4569803f00ce2c5c0388af90b1628344fc88a111de21bc08f8327157a06141b881131bc6264414681271d3e042a08fca51020628c4176807115f22b4c545801301920b6c596891b061d044e48b8b9111c60ff400a91011682044c71981b9172e32ba089c86f114244045a08b3505da29445698103146200fc0338b1700e22be42c58a0d13f22cb40398c3f164e049c193876d02162af2028c2d100a21bda03acad3162e294455e80751bcd042e1b880bd1ba6031c06483aa80e301c4081c33901ff019c06cc44d234902ae6c18c8f06e20b6c615809d136e06f40e1893511ba2234823869117f501c6734807101b2019c0558a8b05b62b9c518809b0a5a03f65a0844d01ef30841b48cf481570c9c05540d994de01c4584802f10022a8c0a240ab80e228c455e80d900ce44042968a51162e06145738ad3007e1694055889901ea026c0cd40d980e2019c52880d922022d0458b8ae715161864071caa3213d03665188abd15a62cec00a87f501ab0af458b85a5168214b432e8727165a1cc459186db186902ae88082fd168101c65288ad3146200fc0338b170b4a28344ee89f90b5e01c4055857b1e3e02fc071861f064e2af40c280bd1132227444d8be9181a24744aa80b122022d0406a8e0b0cb62cb42f485f1201a359c206808f1f820c84537837105f63c5473e40d5a2022d047b083210dc2389c11840b1962e30ec59d40ab80e229445698a31007e019c58b85a5088202ac20680b11cb202fc23f8921114202f406a40d39a5629ba05ec18501e502c603885af08ce01243708e3b0af205cc18c820d0c722c22055c0490b5e1574047900d0bd201c45288ad3146200fc0338b170b4a4404069832116822af4537818501ea448464740718b5e01c405589bf00921bb45f340ab815602c405e89f31acd02ae03886990b5e019c5d680d9002a1fd4055833310ad036601c8d4f068502f60388435085a02c42208a510b5e019c4e480bd22022cc45a087f110960d0c01c88bd165a067c33b40bd8bd210345698a31007e2c5c2d2801510061fd423f8c211682246448e8be912ae34ac07e80b8816301c42d78067162e2b4c51885a514a23c7c2bd861f02e243bc6b3855d0bd210340588b3b0a26093c71a40b18b5e15ec78f817121de157421a8d671a8a019c8808b311ec22d043f88b2d10960d0c3df88bd202e122c33b40718b5e01c40588f1f0af605c48778c14816301c45288a3115a600fc03380b1017a40343008b0881a716bc6a78f5a817b11042d78b1715a628c42d2840d09aa11fc6b38921123a023c4f988a112ae03c407a80bf030a15e455e861f1a9e386c59d40b1888216bc58b8ad3146216942f4900d1ace10344f9808f08fe248445080f5030a2af46a7804880e3028c03885e91dce4032051c5af1e3e15ec0b880d280e3294451885af15a600fc0338b170b4a11040388b3b0a26120448b8921123a2e44450895713a6119421c855d011e03c405f85790c3e386a038c44114a22c8c54585af00e229bc1a18d4f165a274c156896a80e344045a08b2300ce0ccc0048b2d13a61efc4b58be90465019e528806715a601c459d910110922d0406c8d9f0b822cb4058832115160ce4518807306662e6455e8c5d16461a1c05180f70882274c2b2896b1842200c1f28f068147149c05140b180ce2b4c5288071167603646cf8b2d22022d0453786150dda2c8c0e380ff15f2112c0588a31065a2a2c05e89d3157a25ac606909081632cec6cf8b2d15f2112c30a86ed1646071c01f8593016235cc5db40ff94a229bc0388b3b01b218543768b23038e44045a08d9f165a17040338ad301fe28c4626803f081a30645db81f912ce2dcc54588e313720c9c4cd8abd18420dc440182fb07ca023c761881481ff03640388b3b1b3e2cb430a86ed16461a1c52881c700ce2b4c2e0910116820cfc1968abd15160dc41568e91118225ac13a847513a503660388b3b10920364608909e81b3427c528806715a6173c518803f0b6a04ec57c858115ce01c459d9101168228344ee89f90dc22a8c5378ea301361d0c06c8e05127624d420688a111c626dc6878d0901922a2c193820b157a0b541b88e6f17b60fd40dc8e7d1c6617cc390881481b32be453787431bb6103470240ab96461b6c05540bd951602f4569407395162be42c980730faa1f6477640bd867e0ccc518801314dd01ce57c8a8b0192112c0fc8d8d1e96251c3eb88ef01b101c63ce804880cf191c5288a0d13ba27e42378067165a01c45918073108221344248b41157a2cec00a870d10060af4398868718420d8c81d88f7182626dc4dc89b10ed225844c588f117ee30c435087a9037e12ec28a89271252232c4408b69048e0e7c085835481632c242068ecc8147)) (q (ReplayFast.packedGroup 6 0x25fc7b288ab038e1dcc81280572072061c422408796822cec06987310162471c4d3898b167e0214569812f162e33344d08be9161226a444f891d12be021c06a8563051e2cec28985a316821cc45848699079e28344ee91630d423324132840d0822455c51880c3154a25ec4ec82bf122a087c10884810d7213ac22b40c38372168c50689f906fa0c0c197831b011e2944545821f17a203d406081811e8d021e5a08b3b01a61cc48e38b3f010a2b4c58b85a31342257c04386a1081a0d3c18a408781a60354584408596822cec0698731162e02c48e389a117d22c2429f89a9113e267c62589a71316257c4d58b3f141a27744fc846f010e0bb41ef80db15f2038c3ea87d70d1a1a1c345903d101e17a42f885ef093628c407f86a704b6103448789130abe228c7b2804b011e030c1b580850ad6056408740ff84d6488c43a8f47122a030c22a8f8281c72be423787310a7e0f3c50689dd13f2458c350840d18c228c481e880f0bd217c42f7826b0abe21d443c8101011e24440df841f05920e3c7ee90390c96220415980fe81b72d0439885ad01aa1a84206834f0aad03563448ea6810f11bc29f8b3b0162034c8e389a7131626846068be912be2d043988b3f162e28344ee8a6f0206036c06a8a511c5e337c34580871f0e36d206dcb4116761cc45f48a6f08de14fc4af8b3f141a277407181c907fa036a081c3790be2205a080c5ef10f207ac488864b1a49038e67086a7101a203c34585f10bde0ddc6da40db92be2d0459d87310d32283459a91ef205a1a241fd40d5842e2d043988be914de2c244af83cf141a27744008b35101a36fc81685ef0ca607aa069cb4101722c5c06d80d315ce2d0459f8b511a0d034e5848b2301b603545a08b3f01a6038c300880d0c3a155a069c0d516822cfc59d8b17141a27e40698ad30b46144c7bc89a30fbe03fc35789a71352006c6fc898b12b21ae4528812f2072198415981532029034e0698c2681c703544008f110eba034c6c940db9646035458480e315a6034c357880101b62c2440084cd166a040c59180d50a5a17a40718ad31d4a2be458485570b022d0458b85ef167e2cec50689dd1afa040459687df0d1e26844d38be912ee25bc4ec871511ae0a4c68b41019646034c35988050abe2cfc35c8f990202085c57591a4820714b459180d50bd22c242ab80e315a6171c5188ea515f2034c2af8b3f16761d8461386b310020a7406d84cd1f323c9c4d08be9100a1b3c23081b100b504062ab8581222a3db46be40ff8fbe2eec3d440e3964614b406a85e90aae16042af8b41162e17bc2f885eb01620f3c59f8b3b141a277428987df1342269c5f4898b123a3334097828f101e099c15f88791222108c01f81011461036e3578d930eb9035659f8b3b162e103406a8b090a5a3df42198ad30b46144c3ef89a713162474097847908821d8440086cd053903565a08b3f1aa62c5c5fe80d50866421456940d597fa2c5c6838ae681632cec73480b115a6036c06a8b41157a2cfc3ef89a117d241f206acb41167e2c5c2c085a70b32223c5188ae701aa2c8c071849b0bd234a2071cabd22be29ba06ac0d51579036e73480b9168103562198e8122ae17a453783711a39034e36e801a816339a45a080b101730ff461b40b1967e2c5c2d18e690fbe26845f48b41157a02c45ac8a6e81632cfc58b85a316761f7c4d3898b08de379c19a80d316462cfc58b85a31cd22cec3ef89a7131611bc6f381e316822c246fc8ccd055e26a44ac899f16c22af450689dd13f2011c518823d030a02e40f8831d016217c42f78a8b20720fdc0ae815f0621034e58b8b3f0b4639a459d87df13422fa45a0846f0d322af428989a713161cc4097906f199a0ad415d80d31c62106420689a912b2227c50689dd13f22d64407903d14de04d41ea85e910ea02c418a855f17aa455c047815d01de28c2069c7310fbe269c48e89a117d2257c65b84790d4242a435384eb0d1a1dcc5ac81cb1172260a063c68d00eb0ba44444073825a04c407a406781a62a92024c27f0286014a009caad01b62bfa008c6f317bd002607f801116120ff40a28009185100460088b2d00ce0c8419c844d0f7e38aa008cb09002600bc008803990020052009c01314de0ccc0098a6f020628c40338ad314a22af4880804900722c2401788bd1002051437680718eb63c2a01cc0390db62cec00a80d5117a2d3a024c06722022d040098a6f020628c40388b23009201cc0048b3b0e6201d2039c071002629bc528810314622b4c596832100e5012658b8ae7027614b40718596802729445698103146200fc0338b1700e22be42c582ed00262b9c09d8ea30136012455e818513f602ee58487f70a59012684f8cb90091004e528810314622b4c01f8067162e01c457c858b07fa005459a91011682004c59183e5038e08044ae896512ce2d8444f88c911c608a4157810b10963ccc06482db16e203cc17983991c11004e1fe8015220229440818a3105da2b4c01f8067162e01c457c858b0dda031c05d87210eb6042c42583270fe22a2c08f8013019223b4596889f0e8603cc0788e0502ee023c584855102364692085cb4114a20bb401f8b170b1628344fc8abd030a0dc45ac89b7137626f444d895910de3a1c6f18991051a049c08540c787fa0054376910116822cd452881031462) (q (ReplayFast.packedGroup 6 0x14fc5f4836901ba204483d84c50c9a1d4c60682ed0202008406f8217024e0d9c72640df82022fa483d873106d220443268db711e6037a06ac0dd01aa2b9a06fc1030252293406f81a51f3e2332081c02117d241ec3988369102213143268db70ea623cc16e886310fa00bc45288b711a211cc0e680df0106040a06ac10100422fa41b48db70ea623cc60682dd1396228c46580df01aa0bd2081c1a5246903565f48b4306d2204483d88f305ba151404a8473021a055c06a410186d230346af40d58e1e30f406a81ac81ef3bdc38740df86d20b741a98a4d05223bda06ec2370ffa03741b48be91b6e2c0a06ec7fd0ea630345f4836905ba1e7483d8811098a08dc3978bb305ea0d9c67b804b12fa037406f89eb05ba2b5c2a2809501c73b6c23940df8e5e131416f854515ad0376058823717d241ec29f872f06d2204426286470ea6303416e8bb3247502c605887fd004e1d4c6068be906d2202416e907b10221c8426285e9204e2bf458289cd15f636fc11b872519ee1cbc5818891116a21d45cb82f5037238cc57f8e19011e2bec29f8b7b00fa1034219855b01422b0c2c080ed1d1e175c4d38563123a14f40028fc1039902c634c80b0804f009c00d80b197d241ec3fd83e4805f09b489880b0804f2c2400d802f0ffa009c004402f8ffa005c606836905ba00bc3c885c91462170458b853f18de00241958a8b00f60cf455e40db97d2036a00dcc0d17d2006c83d8ef3172d006e5f483690dda1bd436d80090036379406dcdb7209103661938a7a81ab015408640b18d3a3bd2043c4330b7e1572012c4c30982205200bc7fd010e005c01240878ffa021c00480170bd244045a080b115ce00bc06f8805126229bc55280d50b9e17442de8e311cf103563fe8a6f22022d0440280dd15ce28c404d80f6804f200401340b18ffa17e458b91011682021c00485e9067a2af41a08337146229bc0c28371100a465c7c24067842a2a2a012c1ef0011005e3fe801700ce0092043c7fd00cf0cac00440398e42347a012c7fd167e1fdc5a08805154a009453783690ffa1fdc7628b40804b1ff43fb8aa5167e2d0400b85e90636253c55e40178ffa005c00d80251c51006e3fe801b01b60022012c0250ffa019c01c87fd101217a459f80570fc20f344d081e117d2356465a40678ffa2cec2f48009167e1f844d08be91a5e3a9a012c7fd002e2cb454585e913f21e740338b3f004a29bc66183cd22062c5c57385991a0e26844d3899f178e2fa4435896f16c235646208cb50d5e29440dc840d03f2088c650854920f21f543ec8e570d7e1b045b1830f09d6056c1e840258ffa005c0338025167d019e3fe8009020e00ba012c02505da1ff4033808715ce041c8d340878ffa0bb401280e300cf17a43fe83cd0bf217ec42782cd0e9e2b9c3e587d31b9a14a433c8ad30b3a1f8c4d08be900ce1ef41d6800e804b1ff41768809002e17a455e8371004a2b9c0178b3f01b22c5c2ff87fd151614045c340258ffa2a2c3028107170e00240dc8d89167d005e3fe8a8b0bd2005c55e80d5167e009458b80b10db21fdc5a0808714de036416d837115ce18146fa8b8681b329bc5a0909b157900963fe8a8b002e035459f8abd0bd20f342fe85f9004a2d045738a6f05b63e5451880d915a617346758fb715f2103478e40d98b3a328a06ac7fd00121bd406a9019007103563fe8abd00121bd43038b4101b229bc1b882db0bd22c5c0808103020e2b9c49886191856174406a81b9170a1eb435984050d99041e88186052025040e3fe80d900121bd43038b410fe20d0430c8ae71e92440a080c7fd007103663fe80ce802f1ff400b87f7010e033e19b8008810f1ff459f8025162e17a45a080570db2330c8818ae71a0e26845e38be91ab232d43578f3503ba10348c88b7710da117c29740258bd21ff41e685fd0bf217fc0f28b4115ce32d439088010eb6005459f880d136e2ff43f18cf31f36160457c8ceb15a5005e3fe8a8b14de0b6c04387f70db203fc59f80170bf24064573802514a1005e3fe808701fe2cfc53787f70db2005c51885e901b2033c573809b162e2d0459f8d0713422f1c5f48c530a9d036604386d9220618145c381e101b1021e3fe801714622a2c53782db010e040430180ff00ad04063fe8a6f15160b6c00b8a310bd22b9c04d87f70ffa2d0440280f6810f1ff42fe85f91682021c59f80ff867a0022043c7fd15ce3bec1b48cae804b1ff45a085e913ba27e43a983cd109e0974166874f0f961f4c73087750f7a14a459a8aa515a60da42ce8f9b13422f1c5f48c0d1cee20545cb8e43010e1cb471240178ffa0cec0048017238e26845f480250fee015a012c7fd14de17a42fe8b411a5632ba00bc7fd0676002406180d9079a17e42ff884f0332364c166874f170e338c3e98e6102de14a433980250a5e005c08340d98ffa0362071cb171d5232ba06dc6f5003503563fe8ae7196a06e45378805184203741b48067136e237417c8bcc81871b6400d4087978e152423984c31dc50216880805796762d040698731238e26845f480570a5a397202bcb3b0162034c8e389a912b2269c4c589a1181a2fa44af8b410e622cfc1e78b17141a27744fc808515a6168c289812f010e29bc081805722c6337c66481ea80af1cc4666828f0b461a1c344903d0c9a17bc43a8863057e) (ReplayFast.packedGroup 6 0x226448089531ac631c44c88e450ace3a1c04b82b70252042c0c185ef0a1a3d5a055c06901162ab40089101160e1bb46ae8581139a0d047338339065a17242de8a411586297c53d8ad718b2409c12b80ab15fd0046045801104422eb42de825680232c0c3fd8b010fe62c1c3928caf01162ab40348afb005228841198a7b00f642ac57489050022262c6678ac2846701a457d808b155a061465787f3160e0d8c58187fb16021c94014832b14820af450142218ff62c0457f868f00d22bec0458aad0682399c5208ac304420cb453d40d995f61fcc6578b0701622404655408b81b2022c11d8fca811708dc561823300d20cf436d8333064e297c11c8b070ff608fc3ff8c210162261c123912f01161df463183e10e9a37843e8424796022bec58180290e4a333a11fc6db06662eb419e88291bd634fc4f884051c0908ee11987fb046e2b0c19e8a4115fe07e411c8b07046601a4580868f195e02c4473896b1baa46dc36083990ec200a4225882f0dda2ba466b863d1efd08e63f98232846f08cc7918e67002228845748333064e297c53d87f305b62b5c0348b07204e24e41b4835c84671f740048b0484630194030864084571b6402a4229a112157a068ce6d1a9a2ec4371877f16f902f60c280bd01a203d2113cd111cb1089627e90f08147135477480a28447359c806808f19e23962110c22f005225a20edc05b0ab503e607c81da824334ec090905d0a55087e1e08c6a843b271c2af421b816a2fe4029421184d607fe09a815683eb0f9440641ef967e2c8c5de8b2c83db20ec1db882e83071cbc396810a82fb060c0be8ba5021507ae57f8c951585037e094810a804f1d4c013401f81be1d4c00f41e78ea63fe2020c0df0ea601020f1c75303d502ae06f8753015502de06f8753016d00ce06f87530065078606f835e83b31d4c06f8e7c83af037c3a9844483971d4c06f8d9c838f037c3a98f54836b037c3a981fe83631d4c2fb404381be1d4c02140318ea600c20d6c0df0ea63dc20cfc7531395066e06f82c8831f1d4c15f418981be3d320c3c75306f505ee3a980df0d2501b606f806c82f31d4c06f916e82eb1d4c750417381be1d4c7a341678ea619420b2c75313b1056e06f875302f5056606f8e1e82af1d4c4a5414f81be1d4c209414781be142a0a2c0df0ea633ba098c0df10bd001e06f8006825f037c42d412d81be1d4c5a9412b81be1d4c44241298ea6037c440412781be1d4c432411f81be1d4c43d405981be1d4c02c411b8ea6218a089c75310f9012e3a9804a821f1d4c43c410d8ea62da2085c75310e9041e10e880c81cb1b8c56c405d95422a4c4388a90807700ec22f83310ffa18c431f87f30502362c07287fb00b9039601d8cd708be1e3c36b829b077218fc3188331176216b4877855b0aba3f7c217882507d101763ee8bf300b900ee01d87fb1b1600ec6a6845f066203946dd832f0f1e1b74369886d19f21b1c3598431120e34dc3f98cc481cb00ec3fe8b5706621f746a68bf30fe601768139199190e2c1a01dc32f16ae0cc43ee8d4d0bb20cc401d80e508be21b45ab86e30fba021201dc33108be15fc02e810708be3c6c371803b065e117c37186d3182e3dac78d80611a9a01144368c7919f2042c1c383eb07de149432287d28217018c1818d37009e051c25885e7100e211c63487b1104100ee1be832f00760d62083c7dd16ae0212081c7d51a09040641e86310cfd03fe0cc83b481fb390434140f78f02447a078c63d092d038e2d6893c81bf27ac3fe89f881ab1b8c63940cf94ee161c53c40c3a40a2b042ce8ad4805b266427887d0803b1d4c00e802d1105021e3b18f36810710942ab40558e7e015475540678e361b3a02ac77510021c7c26490e31c4d00be20081f5183a13ac2294021962e1664573401781e2053c07a401580a643a460040098042002400a901f002d0086004832b1516005c1a08a31002a00bc2da8af9019244045a08ae715a60cdc19e8a6f157a0b6c1b88cb2802b2c2400b85c100422c8c4008b990029008600b80090d3220040c74017802e0082017c4070011005e004834100120cdc58b8009005e0cf455e8a31030a29bc58480170ab6023c6be80090656207c545402f962e0024010853f0b9231bc51880ff157a44041958067168100860178009004238aa017c0cf14dd009e22580c916c2312c8348d8d08860764836854080430cac54582db101214b457383411462026c07e400186d20b741768c0d01ba000409382f5011e00846548e4314622b9c2e18f3e804b16a42f14021981a0da416e80dd00020bd40478027167e29444cd8b2305da049c06a8b3b020206e45f48b090042009401788150be612f457380871dca2b4c2c085c30bc900be39680df1669008606e8c0d004e0004528899b1646035459d8b0901860da408081b917d200846968814804304040108c0d01ba000452883650ea62c2417681270c8e0da416e82f5037a27e44a58095003e3a9a000c0e3042e0404010875311e62fa41b482dd20f6204413684c510c600bc45284730106015400081a506ad038e6068be906d20d9c4084083820223cc38781a500ab04045f4907b04da0da440884c50ea6008443e88d110f222d443188a511e60b740e68cbb2456020c086805502ae03da06fc73f1969007e00f85f30a8a038c43c40d581aa))))) (q (q (q (ReplayFast.packedGroup 6 0x2c0c0018afd0e6200445208cd916e626e417840138026297c0088a4122022c1c004800315fa1fec6578b0113362f14100401386662ab40098aff22022c1c004806915f6004452083390642288453d8caf0fd242aa009d101142d00468808013002201ac8134013812a0cdc195800314be2bf40098cfd1586006c57f868700f2169407680110bd2085c4e68a7b00b22c0c289803115d2009c00e895d130a236444b89170f2a34e42068ed305b63f5c17b81810d3e078a00ec1850a2629ec34385a501da27344e2802712ba254447f88970e661e54743865f18f632c407986230039016600d8aff14f6000c57e801319fa2b0c03c85a501da00444e691010df60cf45838e15155a17bc2f88ae9072a061401389951362254444b83a107463f44743801d01e5006e00980790dd20cf41958e15155a29ec574800922022c1c03d835c8027004c00d4031a01a089c6b34013812e0cac0188ae900f22c0c0098a7b05b6000c57e8011139a002441887fb160e2c041f2824b0bde17c46918689136e07240e0888d007b066c0854031802217a42148d67160e023c1958a7b067a2ab4827800911ba20cc3fd89b704962c0a008c07900220cf45564011807a2b5c0088341144233f456185a500621ba457f805916060cdc00182c1030a255444d809115d2022c00440918dd20d0467e85af189a088c19580a28117191c0458dd8806300f456b801119fa2b0c0018afd00b22c0c1a08a21066e297c10b89cd1c2a1fc457485810b820cf41958afb155a29ec1ca82c105b600244aa8961113623a44a08031023a3e5c78b906901221fec0da8b010e46418202cc03d15ae00441a08a2122021bec19e832b160e38543f88aad14f62ba42e0821515f5004604c8a9700f2004c323833714be000c00889bd10de26ec4ac89b912f226dc46e834114422c0c57e8731101227341e78371030a215c6e983dd0ff60ad415d832b160200a453d84a70d1225d45c082db21560e8c0e082451b7a051c46889ed09ca0162045c00315fa2bec58180090d0e1cc40458b5c813320cc004409790662c2201ec03d012b0d04510403d803600f42cd807995f601ae0348008807b058c04d803d0a961f6419e8cf506e22ab201ec935136e0cf46478aac8023000c57e906b1605000e008800300272ab441b8008800700443ee800900d220cc0018a5f00262b0c3798339007a01140358d6308663ad2035c011001220cc01e800314be004c5618339008a1bcc03488310fda01e4206806a80f32734008800910622c1c0348afb10662c0c0018a5f00262b0c19c8a21007a29048138ad70b360c8453d80950fda0af402281850de645842a4854f05b236c404c8aff0882040c4b5897112e62fa44ac886f00f2204204ac2bd030a24ec5e3886f12a637fc797807987b631ec3308373028d01ae6c986af094601ac641875c80d71abc251849f0e8e3aca01ec00300370cdc52f40138006297c19b800314be0ce45108a41007e004400488331606004c57f8831160e0c8453d81f921ee0d72009c00900d22bec0018a5f067228842d2801110662c0c28986db066e290401f882300f1000e008800910622c1c4198b0300d200f4510800315d2004c05580f913722b0c4c580968027004c008800910662c0c01e8a210682290415e801b14f60b6c4188b0706e201a457d89cd15ae409c6478c2b1b063e744db89b9137606e40de81c3013a02541d083a3126a262c4ac814f028e19643d287210fd61ac2009c00900d22bec0088831106600f4510801b14f62c1c581834114820af40098f9d073632ba009c3710caa16140554003803629ec008800910622c1c1b8806915f601ac4db88dd1a2a06e40099027000623d47634013802200244188b0706e2006c53d806b136e237468a81b9126a20cc581806915f60f3c0508ad71b02103435986f50db6017c00940a1802200244188b0706e2006c53d806b136e237468a81b91372262c419806911ea2b0c04bc7fb048d000e03589b711ba00f4510801b14f60b6c008800910622c1c0348afb139a17bc2f585f1068229041b7800280d700f4510801b14f600440048831160e0dc44198b0300d22bec4e68811049619345ac8dbf0bde409c2f58721068232745208ac30b16000c481907f00d5000e08d889305b60dc446e88e91282413c68a8f97014206f4001807d035900f600d8a7b05b600440048831160e0dc44198b0300d22bec4e680ed030a3e4456b809715d20e542c7899507420e8c01e88110c9a2d646df85ef028e1c840868c9d028a04b4561865f088e25544a08f3c807b00240348afb030a0b6c0088831160e0dc44198b03136e26f444d88dd11d221bc0798d15061e32ac1ee803d037207c452082af0dea08f204bc00900d22bec0088831160e006c53d82db1f222b5c1b88833160616bc04b8959015626dc46e904f1a2a023c0dc855b11ea17a41608ac281571fec125409786e226ec47088110426413a00dc01b002200244198b0300d20cac06c8a4081171fec014401b865a2882008c00901162ab40348afb002244043768b07015628840c28caf06c6006c5748e1515ae409c4088f85136e0e6c49a8a7b1f7e0c8452f401b81162ab40089101160e32bc1b1806915f602ac51081850dda35742c087fb16021f744e6807b14f60cac1908a4114be0b747c8801b15ae) (ReplayFast.packedGroup 6 0x24c2a6408b933e312c4d3898b1ce640e46c28f3680cf1ff40018b0518aa0d8c3fe80da809f0334186815f1a7901261d4811f11f500c636e8c2708661c8459b90e50b0217142e380311792074c02787451e9e019c0458707212e01241cc87fb0135012604580670dba309c018804f1e9e012439f874508662f2487285c70b8a16048ae8b370d661c8406988510179022e36e8c27009e1cfc2198f990e3a022a05ec1d30e0e425c0a0809b017a204a069c7fb009d019e02780310dba309c38d8ff0809f00c40e984330dba43942e2915d1f6e309c34c8067146e425c02780d50e0e1ffc61680d281ab1b74219803100ce1acc22c80d5045a131a045c0310dba10cc359845901aa08b4368404f80621b7461384331f6e019c51b909703a603640278cc50e0e1fdc0458f9881b31b74872843300622f246138fb700ce28dc84b808f0b8a16048ae87210d3230b406987fd160e03644db89c281b32ff43f18a6a817b08d41f9409b8bd2181476f809b1b222032033c6dd184e00c43ad804921ca17142198bc90e963c0c0e985c70b022cdc7db872100ce388405e80d901d211643838111158a425c0468d6b0bd2181405f89ef02de201c3be90d90d7644bc0f8830f11ce23bc5f489ab0f72026a074c0310dba10cc3598c272002131c3d78dc681b320140458f990e0e045c046816f06b102f63c0900a811713dc25940498286271c84b40318dba43942e385c508661acc024803103ba0d12018c04900621b7459b915d21ca17142e384331c0e309c3ad80b50abe0d1c045813d087a1cfc3a58fb700ce219c046880701d60ebc1c240498dba309c018875b086602f4024877d1f92381c80089f5001e02d422c8ac4817b1b7461380310e7e1d6c3a584331f6e012470380b5087a157c403813d00ce0e1418983bf0f024362033c2a504a9012636e8c2700621d6c87285c70b8a10cc35981dd041632041a490d92212003c154818d0f5a1ec4594821d07e500c636e90e50b8e01142e284331f6e1acc61380d500ce1d543a28bef1b0e157c05a8707009204fc3f980310f2e0d2440c8e8b07660fca018c6dd166e43942e28c2700ce2fbc2198fb71b0e157c05a86b303723c243fc8d6b0061019e36e90e50b8e011406a85c522ba10cc7db86b3184e019c0ee80bd0ff62d3c38d8851016a157c4e38141027a0234367831722a60b4c1f9834681ab457421986dd184e12747cc84ef09a502f636e84330d6607747db8c27146e33142af8d951f32016a033c6dd21ca171c2198fb70d66309c6248e0700ce28dc662822880cf1b740338c268063023c59f82f700622e72055c7750f99029e73987670259026e3f18b3c81171df486c9153041e08c48974047939a2b5c2f9810c808326ac437899f16c20e8c0a883d8802f2b5c04d8003160a30342ce8bc7002e152c2a6840f0bea147482389cd0082011c3eb81a91f2a0bd41bb810d021e1f8c45488b51352073444f8c711c962f42023cad70bea2f1c28e8c0d17d2273423981a705de0b8409781b1101d005e4bb8c0d139a2b5c0018b050136010457e87d50fb214d429b883f1b7a0bdc1bb80171606011c20b808b03b21bc45204047978e000c5828ad70b3a011c3f1408b8372273420684170d6e043c02587210e7e001c4928b01034a1c5c38c84e70971005e6068ad70136000c58287d905ee06e441f83771b7a14dc29a87d517d22f1c4e6804115fa16747cd89df134e26a402381d9021a043c4b7889f081a150c5208007101a068c39086b70dbe2bfc36086bf08ea005c05b4047933e2d846068003160a2b5c04d859d101227342a6854f0faa1f6429a8537107e17a481385f30bea3e5417b835b10160ddc55681d9021e290400381a3034a011c5818ad70be617d44e6804b124a269c4c5897703c614242528719012d011e606809b00062c1417b81b9139a010457e846f01da011c4278323059e1bc453d8c25047a0c2c05383990a420fcc0458193200901062ce841b0fca26845e3854d1a8e17d42ce87e51342269c4af891d0081029e167809b00022a546068bc712be000c582859d109e029c0558afd08363eac2a6880b107d02ae167884f0de21f4c3ad819708ee0dfc1d68dcf001d029e0018b05013625dc6068bc70b3a27346a3854f1cee152c57e8417081e1f543ec883f0de236f417b83770fa61f4408787210e7e1d840038b01034a1c5a050c0a102520a1c4d5886f0ac6131439789cd0bea046c4558069160a222c3928b0310160ffc40490270bd22c2431288390c6a34f405183d9051a0f72051c177069603b42ea40a195ae17d44e6818280ab01543ba81b2813b0d8c6bd4099863e297a04bd049161102562db8199020102462df90e91d01022e42786f1059e235480d407b974e335a03cc515009624b2035c06119f235a2013c03f0ace009c05e406980121ff4001402d859e1b9401686cc80b32cfc5698b2d1462294454581f916d900c63f980291bd22b4c2c88af88053398c2c680e90fba223a013c8950255007622e851f0941006e12180a680270dcc1348dc080231b8c3be80d52269000e0048dd900121fec0098b0300062bf4398800900d22bec0088a41160200a4344801b14be007455682bd19ce36644c4898706b6258444d8be9205a279419c832103723c1c5108a7b06062ba4047811c803b3f2c00dc0131602)) (q (ReplayFast.packedGroup 6 0xc5828b0710720044561806f001a2ab432389cd06c6231481d80910e4213141cc839b105e29ec3bb8c41063e2c045208a210e5e02640ab40ad80062c145838b09107201bc0068aad0c8e273434c87e113422fa48288a9506c6231481d8091095a0e64913409982fe04cc2d48c70812326844d5809117d221bc137880e812326841ba8be9206e055a008c01115fe191c056809115fa1a1c069856901322c1a069cb030fea0372048c0ad16062b5c06980910eae03765838067161102460488ad681a7024421986b50b7e00345568003160a06e40f28a5f1bd224f43f08b07011e26841b89058815b004457f8ad7015a2bf437784331d562c0434785290b7e1264220806f00062c143f089a712de1af43b08b09107203ec06e827d1d0902b60378ad7015a2c1c0018b05020234742f480d3200d0406323800d00de2b5c0568b0700222bfc3438099155a0d8c40d409980062c143f089a117d2257c34c89cd160207d48168cbb0f2a0842008cad700de00345568003160a00c46a68ae90132036c0568b0700223af42568101136e2ff47938329144104065ac831d14bd004600880db96062c248808b0700cf019c6bc4099801a2ab453d80990dc6036a04cc11d15ae01bc2948b0910721df43e48e8504fa1f42008c00d161214a441c801080df01bc58440838106076a037c003160a0034556809914f618d4080806f0fe62c1c65787e1135621bc4cf8b61134223cc1cd81128133026441c810315d201bc30f800d155a000c58287f30ffe1fec5838a9506c6035452f831d1482047c56b8c590b0e33cc4388dc1133e110439083e51896400406e81ea823f003455680d514be0d8c0018b05160202640818ae900de191c4e6853f0fc234744d089a90bd22fa444f8bb52076288439084c50e5e0f942ca80dd02ae3e24561409982062ba40018b05023a047c2ca8a2101322174580800d155a2c0c06a8a950ff22c1c6bb8beb0199047e08f8b0280cf00340338aac823f2c240018b05001a2ab43f987fb195e2c1c58083631b9104760068aad14f6036e58189cd2202036c58341178f9619b43e6411385c60d8c4c9851106a207c458d41038c622c22080c82d161103ee29486ef0fa101be3b0800d155a191c0018b05139a2c24318863515d21e143c7878b16062bfc58087f3160e1c945af806f0fc103d60008c5481bb14a437787c8803f297c00f8b08801b2c242b48b07001a297c00fc0cd134203746bc400d801a2c0c4278003160a2c2418d8a7b065e290400f8aff03f21f844d3899f12de2d8462580d901de187c3188ae9066228841ca8db91bad03be4178ff30ec246dc58040d987320ec46a5401f801a2c0c4278b090efa007c16383e102d1007e0068b03161218dc04a87fb16021df442781630c8e1f4437186d915862bf4344801e812b213c2908527001e0e1c35283b9058e19ba00fc003160a1f844d0895f15fa33245f489cd16020f940fa8cbb205a3264108400d961232bc18d8a7b02c61fec580872501b22bf40018b0505da0f3c32382e3001a1a3c34b8aff0fc2347c4d0899f13522fa45b0889f101e193c1ad8135065e0cc452080fb003e03bc0dc81cf060622dc04788ad012a021e0a8818a803f000c07d8a21026a0d6c0b18647139a05dc0cb8095011e0c0c0f28053096e07fc049801e801b0c6c53d82e302c61fec580872501b22bf40018b05079e191c4e68087001a2bfc3f08d1f1eee26844d48be9113e203c327835b065e0cc452080fb01de05dc0cb8095011e151418181ff03ca1c2a04aca210006025458240ef8f3a036457e831b00062c140b187e10ff62c0439289a117d2203c1ad8331065e267c5b089a710d6347c2f4883d01de0c0c07a87611052310c79b40f5944220f407a83e102020b140b440f5944229ec41e848307e643bc1cc83b9105a44a45b88ae881df288441e81e503ba03bc080848301ea0fca080ca41055e0b4c69390d7158503d653d839907720c34007915908ce0e52077c82b163d025607a80ef007e0e5401d8ac2810f0c6c0018b050fc226840018b0502c627341e787fb160229ec0068aff0fc20b8c3928be908e6203c406864f133e2d844d3891d01b22bf40b18003010e12f426085f315ae00c4198832f1586288407d8e351481021e2f4813514f60b8c06c8003160a0bb432389cd03fe042c08681130a8640d40ac88b7012a00ec0d181d114422b0c18580250a1205e2006c7250fc2021c3b189a1134e347c0068be9131625bc25e880f0c9e1e8c3b78135031d03660b182ed079e191c8248003160a1f844d08be912be267c4e68db71fea1a248168d5b026a09ac3ca8157021603640c3841505d20622039c5a70fc626a444f80731f4903e65f881da81db031409440e99976412206dc003160a05d465740d997d2257c39889cd1a5e1a243ca8473058607fa06acb0900062c143f089a10002376200bc003160a2ab45108cfb13422fa45e3853f0372035400b837116b22b0c7ec87210dde426206acaad0036158c0018b05144233ec4d08be92096269c4b7891d013a1a645f486470f3a06e40018b05139a20446e0872104da38cc085810d0226079c57f8915125222dc34781d1039e00140d381a308021b04239876d0a863f4c22940d390722c22066c0031ddd006e0018b0517a617cc462801b152902f61988a208137) (q (ReplayFast.packedGroup 6 0x11c386800d00761f9c4d0895f17d24404583801703ea10342f48ea5204d00ee0b18003160a010402387e7135225644cf8b61134e25bc00d86ef1482003457d880900762bfc3478d0303f22c243b080d9107620bc59b861f19ae409c32c82c7226500ee0018b05060a00ec5844047801a2bec0018b050b4e02f200dcb03003644040068afb00062c140058041139a2c1c39280cd1a3e26844d3899f13522c242f4902717d2262c5b0895919ae16c46db85770afe28842d680bf15861ffc6678ccd152a1d943b3826705c605940ad830d02be04a200dc00d15f6000c5828b0300820c1417683cf139a4404583801b0e4a03340f88d1f1342269c4cf8b090be217bc5f4898b12de2d846db8b6715fe00ec1028ac314820864667810d030e1d940bc8dd480372c0c0058041019a269c4b78b0902122bfc4d2807a80172c2488084410082002c22f8aff019a269c4b780728017006c2b8800b008e1104020870d001a2bec0018b051586168c3f189a712de019c0378aff00e7242c0fc807a80df2c1c0018b05001a2bec56185a30fc626845f4895f0f1e436400b81f5081a17a42ab902680cf2c1c0058003160a003457d85a30fc626a44ac89a7131626845f4861f050e273458187251b6e333c666876504ce0cc40ad8a208037002c14384410ac60f3c0068afb00062c144e687f30d4a2c1c58180cd0e4a26844d38d1f17d2262c48e896f0bd2409c2f885ef1a2e16c457f8a2108be32bc56181650c9e144c6678ccd122a063c3b28a0e801711040068afb00062c14005845b08be0cc457f8a210d1e169c3f389a712de345c35e8b0316121d8466b883b0d5620ba005c00b15fe1a3c56184410082003457d8003160a42144d3896f197e01ea005cac308ce2824005807b0342003457d8003160a168c22080410e1a27343f389a1134e2fa448e8331144200fc74d8481081a144c25d8b030ad22c1c039806715fa12b40fa87b3204e071400d810a80cf07747d9400b95861c341978a410662000c582844108ca003457d85a30fce269c435891d00164334510803f0902144c5818067011a05b40b580e1225e201a033c003001a433402d85d90c7e2c22005c003160a43340068afb0b460e2c1988a21007e3a6c24085131606211c033800b1786016c57e841b15ad019e0dc83011a4e0234157816b02c20fca023c4410082011c23384650d96117c36480671c7e01bc03dc32f148101be56181f100062c14020814b001a2bec2d183cf0fce26844d3899f12ee21ac48e8b610662288471e803f00de0abc240828f056636cc144850516061f5c810871680cf003457d8003160a2b0c2d181f1079e0a1c10282a104120a9c52087e7134e267c435891d16c2019c54a8dd5074e02f4037c5a316da38f401f82650902141c289806c80cf000c582837d06b20224181833103722db4510404783e2110457f890b12de269c0664041863629ea00dc95f00062c144e6868913b6337c206841114be04bc8ab82e7144211cc060807d17a1005e57e8b0107ca276a008ccaf001a1fcc5838003160a004403d80290fc626840588a5f06362fa4118831d002d00463f98003160a31540068b070022083410387ff152a2fa40588a5f0636005e0068b07155a231481d90270e421fec58084ad0e4a00c4581877d1e0638cc36c900103ca378461940118ffe2a540088b030efa1fcc0f690d9160e2ab457e8363019a26845f480e880231ffc54a8003160a004455687f306362c1c07a8a5e802303343ff8a95001a000c06a8a5f079e1e744d5886f002221641cc80ad001a2bec06a8a5f221a0c745204011935621bc4d3898b001a2bec0018b0501aa297c4e68761063a0c7c5208a211bfa449c0f08dfe801b058c584806700062c14008853f00de00345568b0302c62c2441c87ff0ff62a545808363002e2ba481a80cd0b0e26844d3899f135637045f4896f189621bc462801b07b20e641cf882f01421df457f868f1741006e5818163001a2ab40018011002e03344d08be9209614fc58487ff152a2c1446288390ff62c041b18ae90b0e37043978047115217a44cf8c4b206a01bc32380a309d23be40a980a0802f003455681631606006c53d8b090ffe2a541b1883900062c14008806f1496288467d89a113562fa443788c50bd2005c1cc821f07b214847ed401796060034001801b14f6058c0088b05155a2c2441c8a4b144233ec4d08be901322b0c3ff8a9506c616846e0872100822bf400b80d514be35d40788c410f0a29048208b6d03e24292020cb0900062c14006816300821f8c4d08be90d322ab43ff87fb152a0f9481d40418082297c001801b14f6004458285a1015b0c7c51040418006006c53d801100de2c1402085870b422ba47098a2080830034556816306e2000c5828011139a1f8c6518dc1134217d42f9873b12be30340858ff70a8e05645a682e1038e098c499401b9606000c582800d155a004405687e3133e2d844d088f317d2273458487f3160e412c7e3801b152a0d8c1cd82e320e238dc1a98041021601fc5d240998a522c2441c800d155a16cc7e38098815b000c5828011001a2ab42c085870b3a2ba45618529019a26845f48569160e2c247e388390133329c6aa8a948023004452f809181aa32ba008c0db00062c143f08b091af226a444f89a117d22c243f980ad15fa) (ReplayFast.packedGroup 6 0x1e205bc1fb1b4e0c3c06280b68087010c01f81f7052a1b0a0aec193109e14a431985b30d05035e0a1858101ae01ca08ec44f10e23e0c0ae8ba10c4903fe42786ef0a521cfc07f811d0326033c16680b30d01049e42780bf11a6049c05e875a824f213c05f88d3024e047207fc73f01fd006e00b801b02190006005800100110246880809082cb44045e74163a20233120b0d1012105057e880875e805b4404016415ba2021d62034c29703fa01a20abc7390bde347a0a8c273185d053639d880f04d61a8a07fc84f0ef21f243e58521029903f62df86e30a5203fc0a890e9050609f43e88781032603f2000c00b22022d0453787e11342000479d4153816219f409b809900be13dc6b2855682a3213c37180ff0a523a24874414f8a521b8c0d940ff8dc616fc07f91f1008a1e0400e8d9b029b0b1c0074057a202002c02b414b80be0f92089c05f03e9035e43980d70225040e081852f1a6101be198806e811331a47208088812710b406e40238126008a094c77521b100462768010800b14dc29a89a712de26844af810b02e624540ac8b8f000903c60788128828f03343cd41459eea2a920a1c5b308be038605f857680f3038403c87a6828326ac43783d9099628c209fcabd14622a2c55283d315f103e607c805280c7018c112413d8dba117c43641399b4e075c361413381623682098c29d16750366003892a8007033c04c80d90856000a097c0cf00fd04ae3c08fcf217a003c2908cdb0f9901d603a8188824f0b34059c0b3017a014a092c6d91cc1047e29080cd0d0104762948d328233036404c411588123ab2089c0bf0af104266b2809882071b6409c86ae81a7034c001809882030c6c43640918f02024489540f59a6e40fa049c5ed16c9008e049802281e31a3c145916881df1a3c3b68bb881d305e45b140e18f4612fc3d340df817e384a03bc195017a19f202ac6d900a900ce2258032809b013403b4003a426000a06ec1190005036e300800281b3045400140d58956000a069c63b0005033e3168002819b18a400140bf8c4e000a05ec5ff000502ce2fd8002816317e4001402f8952000a00cc01908ca21b2002c005005d015639f80548067164401940779d820022032c06500ed00562df80148047008c0e340ad8fc2002200ec6e30039028e36e846281431b7424e409d8efa436201ac0cf006900de7d880368133179c001409783560532048c7cd0f920b1c016406980d207ba02cc06900b1015e0348056811301a42ec405d80d20172042c069010901fe03485d480fb01a4092407b80d22fca039c06915c501be0348b1280cf01a44c6404980d244f2020c069139d00ee0348346806f01a455c403580d22a1a016c06910a9007e03485d6802707ec6d38c2f09d61dc2008c771024e260a006c6050005002e3fe80028013002459f400380062c140068afb00162ab44e68b090122297c01a8afd22022c1c01b801115fe03344d089a7135226ac5f4896f113e21bc65788c512f617a481385ef005a00ec059801f144202fc0c289ff0ff6004c1cc839d073e2c04085831902521a3c0f8876d0d7d00ee006910115f62c1c0058aad00062c140488a5f006a2bf4584803700222bfc06689a117d232bc46290270bd200b42f7897b135621bc4d3891d139a0c742af8a4108662b0c056818513fe159c01f8013073e43b406f4037995e010453d9101160e00d457e809114be000c582800d15f6002c55689cd06c6011c51080b300761f8c6e08037098a253a023c5a7192242aa020d101160e000c582800d15f6002c5568ad7204e341c4d08be9118a32ba01dc00d15f6000c58285810b4624f4561403785c60e6c4d0899f135623cc5b0886f20e20d441a983d907ae097c03f817c806b002c5569101160e02740018b0522022c1c3f089a117d21a64584880f0ff612b200fc00b155a003457d8003160a023c0598a210b4e3f0a005c1630016007a016c00d15f6000c58285a300523b54561400b812e000c582800d001600a4574870d05da0f3c57d89cd006a2bf43ef89a1133e257c5f48b61189615a458381f5197640b4016801b0be20cc40c3831b072a29ec1718695061e068c01b40358082058c1978034806f25ec00b810b05c6066c033403580062c140068afb003603344cf8c4b16c226845f48305001600a457489cd148200dc5618331072a00d47009051152a0b8c34a8066806b1f6462c830f006200d201bca41019a267c01d8047006e000c00680cd133e312c582800b00522bec57488f900362d844d08be9060a0f3c4e6869500ce0cc4510819d072a2dc42238f170091019e47c897b002e06b2023c00b15d227343ec85390a7604c41988003001a03344d4889f133e2d844d3891d060a2c140148ae915f628841ca8b71007e3c5c74f8e9d025900ee5b0830500160b940f9830f06620e52016c72f04d6370200dc5ef0e5a347a00bc72f06d63702005c00d15f62734020800b0036011c01d8ac322022c1c06689a1134e267c5fe896f16c22c24657883b05c6005c57f868f0ede38641978a411a0632fc0fc8b6f0eda0364077830f074e187c040812903ae059c12081bb035d005e0018b05001a2bec06689a117d225ec171883b133e2d844af8ac30e1a1df4800802d0dae2bf400b8a4103e21a248168cc90822048c187808102e500ee1978003160a)))) (q (q (ReplayFast.packedGroup 6 0x8401680050062034401487e313422fa401783e523962a92017c0010dc61dd475e8f0f1c4e42f41058459226a016c24684850ab9008600080050dc600840b4806f0fc626840178aa500662be458b8c0515cd00ce3f189a1162e2c8c5458ae702ca04ec34d402f80020084002816900de0cc4371845f1ed6009c6dd832f18ae331c36984fb10da0e1c36387ad0f620222013c7e313422fa405d81f48043000400280310662034401487e31342267c5f4897716c22fb45528a3115f2008406482e316e23c5c58b8b23074e25ec02f81f507ca2cd42f7880f0d12005c1a6810d0e2e1c64273812c804305a4545400580160012003c0c5153205340c340059c56001c002801b8fc226845f4801180be0582002c001000e0014008801b165a27745528abd15ce0084545919705c62d8c528894d166a009c67d83351461009e34782e306c626844cf837517d223cc70c8b6120760d4429a8dd5030606ac0c44021957a0d8c57389dd165a191c02f8b350d1e008409d8af919e6161c4d089a7133e37045f4896f18961c4c0c1888b023a01d2010cb35157a0d8c4ee80df1462168467d8dc11342269c4d5872117d225bc4378713118a060c0108ad3004e03bc0784027873e40ba010c5e901be02fc37785b30a5215dc33e845b026e0424357401b8022001c4eb401180021e7400380050022191c09980b1176a00bc03e87e3134e267c435891d12de2d845968ad314622be409f844b063a294401f82590902010c27084df1ac100460008007000a2cb45528abd162e0044545919705c6011c5b18a31066a2942008c001154a2af41b18b1713ba0c7452887e1129e269c4cf85e90be225bc033801115f2260402f8b35164e006c09684510c421db46b0401180022a944a785e900ce1f844d5886f1352227c4d3896f162e0c141b18563063e017c01c8a3102822cd4569839f01de009a003ce2b00222a945968b3b0fc226845f4800502d20084573871313ba193c4ef810f021a067c54582e3133e2d844d3896f13162f1c34c800715a600cc528844901d100ce59d89dd165a0f3c10b805f186e2cd409887a30ede063a003c0011222277423783311462168405b81591eee1a44210809b000d00860008085026602c45da802f00be0122008c001154a277459680050d321e741978a5102d22a2c171804115ce00440108af90276161c3f289a10066386456980ff1669008652881f905c61e744ee83cf024e2b4c7cd859d134e267c435891d12de2d845b79095074a0e9c0348a3116da38f4060803f04ca01b409c84eb09c21202008cae703f20b8c4ee8b17004202ec3f08b631a3a347c4d389a9074a0e9c1b6836b12de256402c81e7097e130c32c8c5100221f1a02cc7e1134e25bc00d890b02de46da020c001065e1e740318b2d14a22a2c0fc82e313ba2c5c3f08b63133e0e941d38b61189642540208af90052032c0bd852280832cb452887e1134e24744358b17151607e41e78069007228c4569804100b238f401f826521da01b2031c001109e02c402f80710eb6012c7da81dd086a2e2c0158387059a0a1412480630a42003c06790c480c7213c77e81470cf5012e03880630eb6020c0008435085a1ab40254083800202c435a855f0436016c29380d509b501c600080b1032e0e2405a81490abe40fc049406380e20002017c5ab017e00bc0588e7b0ab615dc031843a8097016c4834039800210cc76a80e301b6086c2f48038800b38ac00287e1004726845f4847d154900167158b23018a05a40028b2d13ba2be45528a8b0d0e0b8c3f089a1133e257c5f4847316c205340a881fb033622cc86a814b1719004e00085bf0105001659180051c56004c8cb80e1165a2b9c5528abd15161a1c1b182e30fc226844cf89ab06ea257c5f488f31f5e2d84437814d19760d441a980971ba9004e59180130c8e00140708b2d15ce27745528a8b0d0e008c3f087310e7226844d38b3b1f5e2474025806900e62b4c7188a3118b605ac52881bf1f8203647e9406986620002025c0bf109e16cc294815d0d060fc404f4013800203840378b230fc6267c5b089a712de26845f4895f000a03845968ae7010a2c5c4ee8aa515161a1c879879d12f6055c171814d0096042c03484731306004c0ac40059c562c8c59680050c8e03843f089a112be30e45738aa50296008e34387e11342257c20e8022813f1c841f287790f9d008e3f089a112be1a1c5f4814d133e347c40790a906da07fc20a810b058601d2002ce2b0fc226845f480e1000a46240894005818a04543f089a112be30e45f48bc7133e03842b18b2d15ce2c5c552802114a202ec6188687083a25ec08d80051126031c2398c9318a20bac011809e822b038419189d6805f16ac058855b005e155a070c0e11c5503e600081df03aa43a407c40e182ce16ac0588557081a1f844d0895f00be279a017c0bf1cd603848d4809900be3594017811482cf059c715816d0fc226844af8c39133e2d844d3896f17d22a945968a8b162e3d1452889d30d0e0b8c0ab897b1862340c5b7810d02df13ac0bc416d82da2a94000836302ce0f3c8cb87e1129e17a42d8814082db05ac55e40db81b63c4a0b5c32f0001059e715816b0fc226840b38aa482d72af40b4c31b0001059e5f4814b207503161768000804b1cd42878d1f0982009203cc12d0566) (ReplayFast.packedGroup 6 0x1b6402480151e06014c05a800d0abe156c21685810fc626845f4801903ba40fc6d18e3280330374046905501323a4c5be81711da1004e00587e113422fa44ee87e11352227c4cf8b61134e21ac4c5800f0036006400e81690e42203402f880f02d600840098aa506d604d432383cf166a29445698ae71516067c4ef801e804301a4039401380262cea00ec9dd0002004c00d800f000e001479a87e1133e2d840b489a117d20074406880f026a017c1e789a713162a941b58b3b1352227c43580190c8e29445698b3515ce2a2c2f9859d033e007e171811b021a22ac043801f00d228c200fc03f039603cc14a876501d9007600980b880370004009800b001e0cbc00d87211a3e1f844d08be9101e00640588bb517da191c29f8aa506d6008200dc001003202c45da8007001e004c197800b0fc22fb44d08be900e2191c29f8f0b003e006c00e8fb51a3e203c21a805304ba00860ff822f146229440128ad2803f00042af855b0d5a00aa00ec013001602e200dc00100b60c0445d401980ae004e003800f000a005400d80190002213c36c8049016611ac0b4801301861f8c4cf8c4b00390066000800f0036039c00280070db211ac00c87e313422fa400f80bb1019007e000800f0036039c00280070db211ac00c87e313422f1c39086af0042010200ec0010db211ac00c8049016605a40098af9027600743ad819700d201fc30f8c46803b1b643579219003d0066000816b0db220ec04e81690039004e0b586d9017e0064009801f013203743ad4021800205a436c86af243211ac0b58c57020200640818e0301a6024200fc6d90d5e01244278125019e064c0118c0700a50076107806100ca0254639401b800a003c00380011e060e1c36c804900a602d481f832f009600342af855b085a0cc406e801f011a15cc08040158db2012411582530251001e0058aa5000e017c1f287e113422fa48e54007801e017c00387e11342257c71889e68027213c00c90550a4e133434081931cc1001e0078013002a05ac02f83e50fca26844af89d117d20f3c6e08d1f000e04d41b5816916462cd457c8a8b020a279c8168123098206fc01e401580020cc403e40139a3600041e7805f07ca003c0fa880f0bd204d42d8816b0fc226844af800702d22c8c5698105166a28c454589e7205a1a24171840d09821044239855f02e6023c0408bd0800f0f944e881f5101e04d454e8a990d121e54003400f8016003c00d800b0002004c390800f08de001400a805f02b6058c1978169066201ec3f18dc11342269c4cf835b17d2262c5b08c4b101a2fb409a801d027a02143238aa515f2294459a8b3b02762b9c545836b011617cc171810d009e029c03c401d81ea000200ac013001e0014018805f02b5004e000801300be01a4007800502d2005436e832f20461ac4218842703ca077402980a901ba023409e806b01d50056591801515f22cd45738a8b0d12051200ac00500f6050c013401380be0014018800f010a16fc0588557081a43f2007c00b007200040108529005200740098015000a003c2dd85cd00661c84017875b0146065405780bd006a37041ad8149207e037201ac04d15f100be0178046806700043a080af032a1cfc39083c7000a01dc05e80cf019a1a143e1825103d22fd4017c037008a00bc81d400f805200140098033000a008401480150076004c00e85290dc616ec2e6800f006a01266618000806b0f940238037006a01142f4894e808f0f94021400f8042173400285bb0052005401d8013003a14a43718047198e014c03b80cf019a1e0456d800e808f0f9405980350087214c6e04035800a00dc01a80430cfa06443c087cd055e27a4022cbff1521010e30f80cf019a1e0400787cd05360abc36889e90882017201dc5290dc61dd40558e27029e3a2c0284015802a00e60148005002600ce03d87e3133e2d8400e8021028604fa00ac3350001004e0108029003a004c00a402f936e2ff40564015800202c45da803a802700140108029000214a437185bf066a02c40a98c5d0026033c07c801504061e040db82cb04ee045a00ec0010052008429480050dc600cc0178045003a01546618cc7014203dc78080530962008e05980cf02310076014800500420074017807b0045007601985bf005e011400e85bf0a521b8c05881530026033c75c4033863a0002017c31f000100a6000800500420cc4427802900f614a43f189a117d200cc1978045014200e4390880d0bd200043718cc3198e014c0cb80e5109e00a4017811f0f02003c16380fa807300043718cc3198e014c1c381971cc238cc0ee8301022202cc0a44033800200140108331109e00a403d87e313422fa402f80e503ea17a40b58045005e1b8c3c08e611b36057c16382cd00a6003c26b851a805f213c0c9812e8053000419780fc8043002c0028021006600bc01487e313422f1c5f481070e42010c01c402f8066008401780050dc6117c36981f10b7601ec54587e3133e2d840528aa4806700840198005006200e6014802380461f8a019c0d1000900be010802d000a00bc01980290fc626845e38be9020e1c8401c84dd008734c4020c40d232100e637187751d7a389c85e87cb0f920b4429282710ded00ce0178021005a0014371845f1cbe3dac03d87e313422fa426e810716961c8414f8b78805f)) (q (ReplayFast.packedGroup 2 0x3400286d908d6005402480130e423cd469892190032006c3f189a1133e23cc5b08003232e27745528b3515ce2af4545801706c61cb41718cd106a600745f48712803b046c0aa40038db201240598e331a62000c095401b81ae030a00cc02d11be0482006cd1b00be00340098160801b00040028007001e) (q (ReplayFast.packedGroup 1 0x247e3800b1c56002c00087e113422fa400980108003001c007800d000a1b6400980010006006c02140038026003c08380e717a500060008007001e) (ReplayFast.packedGroup 0 0x16)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2449879 : (runProg 6 (evenMask 217) (s2449879,get4 s2449879 0) p2449879).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h45 h52 h58 h59 h63 h64 h92 h122 h125
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u28 := (R u92 Z1375 92)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2449879 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u125 (R u121 Z3148 121) 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z926,Z3991,Z926,Z926⟩,(R u1 Z1656 1),Z2360⟩,⟨⟨(R u1 Z383 1),Z3382,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1102 70),Z4071,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1824 u52 52),Z2485⟩,⟨⟨(R u92 Z569 92),Z3615,(R u92 Z569 92),(R u92 Z569 92)⟩,⟨(R u92 Z1309 92),(R Z4135 u45 45),(R u92 Z1309 92),(R u92 Z1309 92)⟩,(R u71 Z2004 71),Z2694⟩,⟨⟨Z752,Z3823,Z752,Z752⟩,Z1510,Z2223,Z2839⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3210 u122 122),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z972 u28 28),(R Z4023 u45 45),(R Z972 u28 28),(R Z972 u28 28)⟩,Z1716,Z2387⟩,⟨⟨Z443,Z3439,Z443,Z443⟩,⟨(R u71 Z1148 71),Z4087,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1850,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R Z627 u69 69),Z3660,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u92 Z1405 92),Z4151,(R u92 Z1405 92),(R u92 Z1405 92)⟩,Z2045,Z2753⟩,⟨⟨Z792,Z3859,Z792,Z792⟩,Z1539,Z2239,(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨Z162,Z3302,Z162,Z162⟩,⟨Z1009,(R Z4039 u45 45),Z1009,Z1009⟩,Z1746,Z2430⟩,⟨⟨Z477,Z3509,Z477,Z477⟩,⟨Z1187,Z4103,Z1187,Z1187⟩,(R u6 Z1923 6),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u70 Z674 70),Z3719,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u92 Z1421 92),(R Z4167 u63 63),(R u92 Z1421 92),(R u92 Z1421 92)⟩,Z2119,Z2782⟩,⟨⟨Z854,Z3903,Z854,Z854⟩,Z1578,Z2261,Z2897⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3320,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1063 6),Z4055,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1783,(R Z2461 u64 64)⟩,⟨⟨Z516,Z3569,Z516,Z516⟩,⟨(R u57 Z1226 57),Z4119,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1968 7),Z2678⟩,⟨⟨(R u71 Z714 71),Z3778,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1484,(R Z2169 u122 122),Z2806⟩,⟨⟨Z884,Z3943,Z884,Z884⟩,(R u92 Z1618 92),(R u125 Z2316 125),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3158,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z937,(R Z3998 u45 45),Z937,Z937⟩,(R u65 Z1679 65),Z2365⟩,⟨⟨(R u65 Z399 65),Z3388,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1113 7),Z4075,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1828,(R u57 Z2493 57)⟩,⟨⟨Z580,Z3619,Z580,Z580⟩,⟨(R Z1343 u28 28),(R (R Z4139 u45 45) u63 63),(R Z1343 u28 28),(R Z1343 u28 28)⟩,Z2017,Z2698⟩,⟨⟨Z761,Z3828,Z761,Z761⟩,Z1519,Z2227,Z2845⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u125 Z3251 125),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R (R Z977 u28 28) u52 52),Z4027,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1724,Z2410⟩,⟨⟨Z453,Z3470,Z453,Z453⟩,⟨(R u71 Z1155 71),Z4091,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1880,Z2579⟩,⟨⟨(R u6 Z642 6),Z3690,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u92 Z1409 92),Z4155,(R u92 Z1409 92),(R u92 Z1409 92)⟩,Z2054,Z2757⟩,⟨⟨(R u1 Z802 1),Z3863,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1558 u63 63),Z2243,(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨Z190,Z3307,Z190,Z190⟩,⟨Z1031,Z4043,Z1031,Z1031⟩,Z1752,Z2436⟩,⟨⟨Z484,Z3515,Z484,Z484⟩,⟨Z1200,Z4107,Z1200,Z1200⟩,(R u70 Z1938 70),Z2630⟩,⟨⟨Z682,Z3742,Z682,Z682⟩,(R u92 Z1427 92),(R Z2138 u58 58),Z2786⟩,⟨⟨Z863,Z3918,Z863,Z863⟩,Z1583,Z2265,Z2906⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3333,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1073 6),Z4059,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1794,Z2466⟩,⟨⟨Z524,Z3575,Z524,Z524⟩,⟨(R u57 Z1234 57),(R Z4123 u45 45),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1976 7),Z2682⟩,⟨⟨(R u71 Z723 71),Z3784,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1488,(R Z2191 u59 59),Z2812⟩,⟨⟨Z894,Z3960,Z894,Z894⟩,Z1623,Z2329,Z3095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z947,Z4015,Z947,Z947⟩,Z1696,Z2371⟩,⟨⟨Z424,Z3415,Z424,Z424⟩,⟨(R u7 Z1124 7),Z4079,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1836,(R u57 Z2502 57)⟩,⟨⟨Z607,Z3635,Z607,Z607⟩,⟨(R (R Z1347 u28 28) u59 59),Z4143,(R (R Z1347 u28 28) u59 59),(R (R Z1347 u28 28) u59 59)⟩,Z2025,Z2707⟩,⟨⟨Z772,Z3833,Z772,Z772⟩,Z1529,Z2231,Z2853⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3291,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u92 Z985 92),(R Z4031 u63 63),(R u92 Z985 92),(R u92 Z985 92)⟩,Z1731,Z2414⟩,⟨⟨Z460,Z3483,Z460,Z460⟩,⟨Z1168,Z4095,Z1168,Z1168⟩,(R Z1901 u69 69),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u6 Z650 6),Z3707,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u92 Z1413 92),Z4159,(R u92 Z1413 92),(R u92 Z1413 92)⟩,Z2063,Z2764⟩,⟨⟨(R u65 Z821 65),Z3873,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1564,Z2253,Z2889⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3311,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1043,(R Z4047 u63 63),Z1043,Z1043⟩,Z1763,Z2444⟩,⟨⟨Z500,Z3524,Z500,Z500⟩,⟨Z1210,Z4111,Z1210,Z1210⟩,(R u70 Z1946 70),(R Z2643 u113 113)⟩,⟨⟨(R u7 Z694 7),Z3758,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1450 u61 61),Z2154,Z2793⟩,⟨⟨Z871,Z3925,Z871,Z871⟩,Z1589,Z2269,Z2910⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3341,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1086 70),Z4063,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1800,Z2471⟩,⟨⟨(R Z551 u28 28),Z3589,(R Z551 u28 28),(R Z551 u28 28)⟩,⟨Z1277,Z4127,Z1277,Z1277⟩,(R u71 Z1991 71),Z2686⟩,⟨⟨(R u71 Z730 71),Z3791,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1494,Z2201,(R Z2830 u63 63)⟩,⟨⟨Z898,Z3967,Z898,Z898⟩,(R u92 Z1630 92),Z2345,(R (R Z3099 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u125 Z3186 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z952,Z4019,Z952,Z952⟩,Z1705,Z2378⟩,⟨⟨Z434,Z3433,Z434,Z434⟩,⟨(R u71 Z1139 71),Z4083,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1846,Z2541⟩,⟨⟨Z613,Z3653,Z613,Z613⟩,⟨(R (R Z1374 u89 89) u123 123),Z4147,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z2035,(R Z2725 u61 61)⟩,⟨⟨Z784,Z3840,Z784,Z784⟩,Z1534,Z2235,Z2857⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3298,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u92 Z994 92),Z4035,(R u92 Z994 92),(R u92 Z994 92)⟩,Z1742,Z2419⟩,⟨⟨Z469,Z3496,Z469,Z469⟩,⟨Z1176,Z4099,Z1176,Z1176⟩,(R u6 Z1912 6),Z2594⟩,⟨⟨(R u70 Z664 70),Z3713,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u92 Z1417 92),Z4163,(R u92 Z1417 92),(R u92 Z1417 92)⟩,(R u57 Z2078 57),Z2770⟩,⟨⟨Z845,Z3877,Z845,Z845⟩,Z1569,Z2257,Z2893⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3316,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1055 u69 69),Z4051,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1775,(R Z2456 u64 64)⟩,⟨⟨Z507,Z3563,Z507,Z507⟩,⟨Z1215,Z4115,Z1215,Z1215⟩,(R u70 Z1951 70),Z2674⟩,⟨⟨(R u7 Z701 7),Z3762,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1475 u89 89),(R Z2165 u105 105),Z2800⟩,⟨⟨Z876,Z3934,Z876,Z876⟩,(R (R Z1610 u28 28) u64 64),Z2275,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3375,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1095 70),Z4067,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1820 u52 52),Z2476⟩,⟨⟨(R u92 Z559 92),Z3602,(R u92 Z559 92),(R u92 Z559 92)⟩,⟨(R Z1294 u58 58),(R Z4131 u63 63),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z1999 71),Z2690⟩,⟨⟨Z745,Z3806,Z745,Z745⟩,Z1500,(R (R Z2219 u105 105) u123 123),Z2835⟩,⟨⟨Z907,(R Z3977 u63 63),Z907,Z907⟩,(R u1 Z1647 1),Z2356,(R u125 (R u121 Z3138 121) 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u125 (R u121 Z3149 121) 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z928,Z3993,Z928,Z928⟩,Z1661,Z2361⟩,⟨⟨(R u1 Z386 1),Z3384,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1103 70),Z4072,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1825 u52 52),Z2486⟩,⟨⟨(R u92 Z570 92),Z3616,(R u92 Z570 92),(R u92 Z570 92)⟩,⟨(R (R Z1320 u89 89) u122 122),(R Z4136 u45 45),(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z2005,Z2695⟩,⟨⟨Z755,Z3825,Z755,Z755⟩,Z1512,Z2224,Z2840⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u125 Z3239 125),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R (R Z973 u28 28) u52 52),Z4024,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1718,Z2389⟩,⟨⟨Z446,Z3441,Z446,Z446⟩,⟨(R u71 Z1150 71),Z4088,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1851,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R Z628 u69 69),Z3661,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u92 Z1406 92),(R Z4152 u63 63),(R u92 Z1406 92),(R u92 Z1406 92)⟩,Z2048,Z2754⟩,⟨⟨(R u1 Z795 1),Z3860,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1540,Z2240,(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨Z163,Z3303,Z163,Z163⟩,⟨Z1022,Z4040,Z1022,Z1022⟩,Z1748,Z2432⟩,⟨⟨Z478,Z3510,Z478,Z478⟩,⟨Z1190,(R Z4104 u45 45),Z1190,Z1190⟩,(R u6 Z1924 6),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u70 Z676 70),Z3721,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u92 Z1422 92),Z2122,Z2783⟩,⟨⟨Z856,Z3908,Z856,Z856⟩,Z1579,Z2262,Z2900⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3321,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1067 6),Z4056,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1784,Z2462⟩,⟨⟨Z519,Z3570,Z519,Z519⟩,⟨(R u57 Z1229 57),Z4120,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u7 Z1971 7),Z2679⟩,⟨⟨(R u71 Z717 71),Z3780,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1485,Z2170,Z2807⟩,⟨⟨Z886,Z3948,Z886,Z886⟩,(R u92 Z1619 92),(R u125 Z2318 125),(R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3178,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z939,Z4003,Z939,Z939⟩,(R (R Z1687 u105 105) u113 113),Z2366⟩,⟨⟨(R u65 Z405 65),Z3390,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1116 7),(R Z4076 u63 63),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1829,(R u57 Z2496 57)⟩,⟨⟨Z583,Z3620,Z583,Z583⟩,⟨(R (R Z1344 u28 28) u59 59),Z4140,(R (R Z1344 u28 28) u59 59),(R (R Z1344 u28 28) u59 59)⟩,Z2019,Z2699⟩,⟨⟨Z763,Z3829,Z763,Z763⟩,Z1520,Z2228,Z2847⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u125 Z3252 125),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u92 Z979 92),Z4028,(R u92 Z979 92),(R u92 Z979 92)⟩,Z1725,Z2411⟩,⟨⟨Z454,Z3472,Z454,Z454⟩,⟨(R u71 Z1156 71),Z4092,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1883,Z2580⟩,⟨⟨(R u6 Z644 6),Z3691,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u92 Z1410 92),Z4156,(R u92 Z1410 92),(R u92 Z1410 92)⟩,Z2059,Z2758⟩,⟨⟨(R u1 Z804 1),Z3864,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1560 u63 63),Z2250,Z2886⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3308,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1034,Z4044,Z1034,Z1034⟩,Z1754,Z2437⟩,⟨⟨Z490,Z3517,Z490,Z490⟩,⟨Z1202,Z4108,Z1202,Z1202⟩,(R u70 Z1940 70),Z2639⟩,⟨⟨Z686,Z3746,Z686,Z686⟩,Z1428,(R Z2140 u58 58),Z2790⟩,⟨⟨Z866,Z3920,Z866,Z866⟩,Z1584,Z2266,Z2907⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3335,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1074 6),Z4060,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1795,Z2468⟩,⟨⟨Z525,Z3577,Z525,Z525⟩,⟨(R u57 Z1235 57),Z4124,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1977 7),Z2683⟩,⟨⟨(R u71 Z726 71),Z3786,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1490,(R Z2193 u59 59),Z2813⟩,⟨⟨Z895,(R Z3961 u45 45),Z895,Z895⟩,(R u92 Z1624 92),Z2341,(R u92 Z3096 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3182 u61 61) u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z948,Z4016,Z948,Z948⟩,Z1698,Z2372⟩,⟨⟨Z425,Z3417,Z425,Z425⟩,⟨(R u7 Z1127 7),Z4080,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1837,(R u57 Z2503 57)⟩,⟨⟨Z609,Z3641,Z609,Z609⟩,⟨(R u92 Z1353 92),Z4144,(R u92 Z1353 92),(R u92 Z1353 92)⟩,Z2028,Z2710⟩,⟨⟨Z775,Z3835,Z775,Z775⟩,Z1530,Z2232,Z2854⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3295,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u92 Z986 92),Z4032,(R u92 Z986 92),(R u92 Z986 92)⟩,Z1733,Z2415⟩,⟨⟨Z463,Z3488,Z463,Z463⟩,⟨Z1170,Z4096,Z1170,Z1170⟩,(R Z1902 u69 69),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u6 Z651 6),Z3708,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u92 Z1414 92),Z4160,(R u92 Z1414 92),(R u92 Z1414 92)⟩,(R u57 Z2067 57),Z2766⟩,⟨⟨(R u65 Z824 65),Z3874,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1565,Z2254,Z2890⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3312,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1051 u69 69),Z4048,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1768,Z2446⟩,⟨⟨Z501,Z3545,Z501,Z501⟩,⟨Z1212,(R Z4112 u63 63),Z1212,Z1212⟩,(R u70 Z1947 70),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u7 Z695 7),Z3759,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1451 u61 61),Z2158,Z2794⟩,⟨⟨Z872,Z3926,Z872,Z872⟩,Z1595,Z2271,Z2911⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3351,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1089 70),Z4064,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1801,Z2472⟩,⟨⟨(R Z552 u28 28),Z3591,(R Z552 u28 28),(R Z552 u28 28)⟩,⟨(R (R Z1291 u28 28) u58 58),Z4128,(R (R Z1291 u28 28) u58 58),(R (R Z1291 u28 28) u58 58)⟩,(R u71 Z1993 71),Z2687⟩,⟨⟨(R u71 Z732 71),Z3792,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1496,Z2205,(R Z2832 u63 63)⟩,⟨⟨Z900,Z3970,Z900,Z900⟩,Z1637,Z2346,(R u125 (R u121 Z3132 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u125 Z3187 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z954,Z4020,Z954,Z954⟩,Z1707,Z2379⟩,⟨⟨Z437,Z3434,Z437,Z437⟩,⟨(R u71 Z1142 71),Z4084,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1847,Z2547⟩,⟨⟨Z616,Z3654,Z616,Z616⟩,⟨(R u92 Z1402 92),Z4148,(R u92 Z1402 92),(R u92 Z1402 92)⟩,Z2038,(R u125 Z2728 125)⟩,⟨⟨Z786,Z3841,Z786,Z786⟩,Z1535,Z2236,Z2858⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3299,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u92 Z995 92),Z4036,(R u92 Z995 92),(R u92 Z995 92)⟩,Z1743,Z2421⟩,⟨⟨Z472,Z3500,Z472,Z472⟩,⟨Z1178,Z4100,Z1178,Z1178⟩,(R u6 Z1918 6),Z2613⟩,⟨⟨(R u70 Z667 70),Z3715,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u92 Z1418 92),(R Z4164 u63 63),(R u92 Z1418 92),(R u92 Z1418 92)⟩,(R u57 Z2080 57),Z2771⟩,⟨⟨Z846,Z3878,Z846,Z846⟩,Z1570,Z2258,Z2894⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3317,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1056 u69 69),Z4052,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1777,(R Z2458 u64 64)⟩,⟨⟨Z510,Z3564,Z510,Z510⟩,⟨(R u57 Z1220 57),Z4116,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1952,Z2675⟩,⟨⟨(R u7 Z703 7),Z3763,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1481,(R (R Z2166 u105 105) u122 122),Z2801⟩,⟨⟨Z878,Z3936,Z878,Z878⟩,(R (R Z1612 u28 28) u64 64),(R u125 Z2305 125),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3376,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1097 70),(R Z4068 u45 45),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1821,Z2482⟩,⟨⟨(R u92 Z563 92),Z3610,(R u92 Z563 92),(R u92 Z563 92)⟩,⟨(R (R Z1295 u28 28) u58 58),(R Z4132 u45 45),(R (R Z1295 u28 28) u58 58),(R (R Z1295 u28 28) u58 58)⟩,(R u71 Z2000 71),Z2691⟩,⟨⟨Z746,Z3816,Z746,Z746⟩,Z1502,(R (R Z2220 u105 105) u123 123),Z2836⟩,⟨⟨Z913,(R Z3978 u63 63),Z913,Z913⟩,(R u1 Z1649 1),Z2357,(R u125 (R u121 Z3142 121) 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u125 (R u121 Z3150 121) 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z931,Z3995,Z931,Z931⟩,(R u65 Z1670 65),Z2362⟩,⟨⟨Z391,Z3385,Z391,Z391⟩,⟨Z1105,Z4073,Z1105,Z1105⟩,Z1826,Z2487⟩,⟨⟨(R u92 Z572 92),Z3617,(R u92 Z572 92),(R u92 Z572 92)⟩,⟨Z1322,(R Z4137 u45 45),Z1322,Z1322⟩,Z2011,Z2696⟩,⟨⟨Z758,Z3826,Z758,Z758⟩,Z1513,Z2225,Z2841⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u125 Z3240 125),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R Z975 u28 28) u52 52),Z4025,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1721,(R (R Z2406 u45 45) u63 63)⟩,⟨⟨Z450,Z3446,Z450,Z450⟩,⟨(R u71 Z1152 71),(R Z4089 u63 63),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R (R Z1874 u5 5) u45 45),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R Z630 u69 69),Z3670,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u92 Z1407 92),Z4153,(R u92 Z1407 92),(R u92 Z1407 92)⟩,Z2049,Z2755⟩,⟨⟨(R u1 Z798 1),Z3861,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1545,Z2241,(R Z2883 u64 64)⟩⟩,⟨⟨⟨Z188,Z3304,Z188,Z188⟩,⟨(R Z1025 u5 5),Z4041,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1749,Z2433⟩,⟨⟨Z480,Z3512,Z480,Z480⟩,⟨Z1191,Z4105,Z1191,Z1191⟩,(R u6 Z1925 6),Z2626⟩,⟨⟨(R u70 Z677 70),Z3722,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u92 Z1425 92),Z2124,Z2784⟩,⟨⟨Z858,Z3912,Z858,Z858⟩,Z1581,Z2263,Z2902⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3328,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1069 6),Z4057,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1786,Z2464⟩,⟨⟨Z521,Z3572,Z521,Z521⟩,⟨(R u57 Z1231 57),Z4121,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u7 Z1973 7),Z2680⟩,⟨⟨(R u71 Z720 71),Z3782,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1486,Z2185,Z2809⟩,⟨⟨Z889,Z3952,Z889,Z889⟩,(R u92 Z1620 92),(R u125 Z2322 125),(R (R (R (R Z3076 u28 28) u52 52) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z942,(R Z4013 u63 63),Z942,Z942⟩,Z1693,Z2367⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3410,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1118 7),Z4077,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1830,(R u57 Z2497 57)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3629,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨(R (R Z1345 u28 28) u59 59),Z4141,(R (R Z1345 u28 28) u59 59),(R (R Z1345 u28 28) u59 59)⟩,Z2022,Z2700⟩,⟨⟨Z768,Z3830,Z768,Z768⟩,Z1525,Z2229,Z2849⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u125 Z3253 125),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z980,Z4029,Z980,Z980⟩,Z1727,Z2412⟩,⟨⟨Z457,Z3473,Z457,Z457⟩,⟨Z1158,(R Z4093 u45 45),Z1158,Z1158⟩,Z1892,Z2583⟩,⟨⟨(R u6 Z647 6),Z3696,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u92 Z1411 92),(R Z4157 u63 63),(R u92 Z1411 92),(R u92 Z1411 92)⟩,Z2060,Z2761⟩,⟨⟨(R u1 Z811 1),Z3866,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1562,Z2251,Z2887⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3309,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1035,Z4045,Z1035,Z1035⟩,Z1757,Z2439⟩,⟨⟨Z493,Z3521,Z493,Z493⟩,⟨Z1204,Z4109,Z1204,Z1204⟩,(R u70 Z1941 70),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u7 Z688 7),Z3750,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1430,(R Z2141 u58 58),Z2791⟩,⟨⟨Z868,(R Z3921 u45 45),Z868,Z868⟩,Z1586,Z2267,Z2908⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3337,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1076 6),Z4061,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1798,Z2469⟩,⟨⟨Z527,Z3578,Z527,Z527⟩,⟨Z1269,Z4125,Z1269,Z1269⟩,(R u7 Z1978 7),Z2684⟩,⟨⟨(R u71 Z727 71),Z3787,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1491,(R Z2194 u59 59),Z2818⟩,⟨⟨Z896,(R Z3962 u45 45),Z896,Z896⟩,(R u92 Z1625 92),Z2342,(R u92 Z3097 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3183 u58 58) u61 61),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z949,Z4017,Z949,Z949⟩,Z1701,Z2374⟩,⟨⟨Z431,Z3425,Z431,Z431⟩,⟨(R u7 Z1129 7),(R Z4081 u45 45),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1839,(R u57 Z2505 57)⟩,⟨⟨Z610,Z3642,Z610,Z610⟩,⟨(R u92 Z1354 92),Z4145,(R u92 Z1354 92),(R u92 Z1354 92)⟩,Z2033,(R Z2721 u61 61)⟩,⟨⟨Z778,Z3837,Z778,Z778⟩,Z1531,Z2233,Z2855⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3296,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u92 Z988 92),Z4033,(R u92 Z988 92),(R u92 Z988 92)⟩,Z1736,Z2416⟩,⟨⟨Z466,Z3491,Z466,Z466⟩,⟨Z1172,Z4097,Z1172,Z1172⟩,(R Z1903 u69 69),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u6 Z653 6),Z3710,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u92 Z1415 92),(R Z4161 u63 63),(R u92 Z1415 92),(R u92 Z1415 92)⟩,(R u57 Z2072 57),Z2767⟩,⟨⟨(R u65 Z830 65),Z3875,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1566,Z2255,Z2891⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3313,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1053 u69 69),Z4049,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1769,Z2448⟩,⟨⟨Z503,Z3546,Z503,Z503⟩,⟨Z1213,Z4113,Z1213,Z1213⟩,(R u70 Z1949 70),(R Z2645 u123 123)⟩,⟨⟨(R u7 Z697 7),Z3760,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1452 u61 61),Z2161,Z2796⟩,⟨⟨Z873,Z3927,Z873,Z873⟩,Z1601,Z2273,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3372,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1091 70),Z4065,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1803,Z2473⟩,⟨⟨(R Z553 u28 28),Z3593,(R Z553 u28 28),(R Z553 u28 28)⟩,⟨(R (R Z1292 u28 28) u58 58),Z4129,(R (R Z1292 u28 28) u58 58),(R (R Z1292 u28 28) u58 58)⟩,(R u71 Z1994 71),Z2688⟩,⟨⟨Z735,Z3801,Z735,Z735⟩,Z1497,Z2214,Z2833⟩,⟨⟨Z902,Z3974,Z902,Z902⟩,Z1640,Z2348,(R u125 (R u121 Z3136 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u125 Z3193 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z957,Z4021,Z957,Z957⟩,Z1710,Z2381⟩,⟨⟨Z440,Z3436,Z440,Z440⟩,⟨(R u71 Z1144 71),Z4085,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1848,Z2548⟩,⟨⟨Z618,Z3656,Z618,Z618⟩,⟨(R u92 Z1403 92),Z4149,(R u92 Z1403 92),(R u92 Z1403 92)⟩,Z2042,Z2729⟩,⟨⟨Z787,Z3854,Z787,Z787⟩,Z1536,Z2237,Z2859⟩⟩,⟨⟨⟨Z141,Z3300,Z141,Z141⟩,⟨Z1000,Z4037,Z1000,Z1000⟩,Z1744,Z2425⟩,⟨⟨Z473,Z3505,Z473,Z473⟩,⟨Z1181,(R Z4101 u63 63),Z1181,Z1181⟩,(R u6 Z1920 6),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u70 Z668 70),Z3716,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u92 Z1419 92),Z4165,(R u92 Z1419 92),(R u92 Z1419 92)⟩,(R Z2086 u45 45),Z2776⟩,⟨⟨Z847,Z3879,Z847,Z847⟩,Z1571,Z2259,Z2895⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3318,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1057,Z4053,Z1057,Z1057⟩,Z1778,(R Z2459 u64 64)⟩,⟨⟨Z512,Z3566,Z512,Z512⟩,⟨(R u57 Z1223 57),Z4117,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1965 7),Z2676⟩,⟨⟨(R u7 Z704 7),Z3775,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1482,(R (R Z2167 u105 105) u122 122),Z2803⟩,⟨⟨Z880,(R Z3937 u63 63),Z880,Z880⟩,(R (R Z1613 u28 28) u64 64),(R u125 Z2310 125),Z3052⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3378,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1099 70),Z4069,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1822 u52 52),Z2483⟩,⟨⟨(R u92 Z565 92),Z3613,(R u92 Z565 92),(R u92 Z565 92)⟩,⟨(R u92 Z1306 92),(R Z4133 u45 45),(R u92 Z1306 92),(R u92 Z1306 92)⟩,(R u71 Z2002 71),Z2692⟩,⟨⟨Z749,Z3817,Z749,Z749⟩,Z1508,(R Z2221 u123 123),Z2837⟩,⟨⟨Z916,Z3979,Z916,Z916⟩,(R u1 Z1650 1),Z2358,(R u125 (R u121 Z3143 121) 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u125 Z3155 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z933,(R Z3997 u45 45),Z933,Z933⟩,(R u65 Z1673 65),Z2363⟩,⟨⟨(R u65 Z396 65),Z3386,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1110,Z4074,Z1110,Z1110⟩,Z1827,(R u57 Z2490 57)⟩,⟨⟨Z575,Z3618,Z575,Z575⟩,⟨Z1339,(R Z4138 u45 45),Z1339,Z1339⟩,Z2016,Z2697⟩,⟨⟨Z760,Z3827,Z760,Z760⟩,Z1518,Z2226,Z2844⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3245,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R Z976 u28 28) u52 52),Z4026,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1722,Z2409⟩,⟨⟨Z451,Z3469,Z451,Z451⟩,⟨(R u71 Z1153 71),Z4090,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R (R Z1876 u5 5) u45 45),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u6 Z638 6),Z3689,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u92 Z1408 92),Z4154,(R u92 Z1408 92),(R u92 Z1408 92)⟩,Z2051,Z2756⟩,⟨⟨(R u1 Z800 1),Z3862,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1546,Z2242,(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨Z189,Z3305,Z189,Z189⟩,⟨(R Z1027 u5 5),Z4042,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1751,Z2435⟩,⟨⟨Z481,Z3514,Z481,Z481⟩,⟨Z1198,Z4106,Z1198,Z1198⟩,(R u70 Z1935 70),Z2627⟩,⟨⟨(R u70 Z679 70),Z3724,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u92 Z1426 92),Z2126,Z2785⟩,⟨⟨Z860,Z3917,Z860,Z860⟩,Z1582,Z2264,Z2904⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3331,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1071 6),Z4058,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1789,Z2465⟩,⟨⟨Z522,Z3574,Z522,Z522⟩,⟨(R u57 Z1232 57),(R Z4122 u63 63),(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u7 Z1974 7),Z2681⟩,⟨⟨(R u71 Z721 71),Z3783,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1487,Z2188,Z2810⟩,⟨⟨Z892,Z3958,Z892,Z892⟩,Z1621,(R Z2324 u105 105),(R (R (R (R Z3078 u28 28) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z945,(R Z4014 u63 63),Z945,Z945⟩,Z1695,Z2368⟩,⟨⟨Z421,Z3412,Z421,Z421⟩,⟨(R u7 Z1120 7),Z4078,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1831,(R u57 Z2499 57)⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3632,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,⟨(R (R Z1346 u28 28) u59 59),Z4142,(R (R Z1346 u28 28) u59 59),(R (R Z1346 u28 28) u59 59)⟩,Z2023,Z2704⟩,⟨⟨Z769,Z3831,Z769,Z769⟩,Z1526,Z2230,Z2850⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3262 u123 123),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u92 Z982 92),Z4030,(R u92 Z982 92),(R u92 Z982 92)⟩,Z1730,Z2413⟩,⟨⟨Z459,Z3477,Z459,Z459⟩,⟨Z1163,Z4094,Z1163,Z1163⟩,(R Z1900 u69 69),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u6 Z648 6),Z3697,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u92 Z1412 92),Z4158,(R u92 Z1412 92),(R u92 Z1412 92)⟩,Z2061,Z2762⟩,⟨⟨Z814,Z3868,Z814,Z814⟩,Z1563,Z2252,Z2888⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3310,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1037,Z4046,Z1037,Z1037⟩,Z1760,Z2440⟩,⟨⟨Z496,Z3522,Z496,Z496⟩,⟨Z1207,Z4110,Z1207,Z1207⟩,(R u70 Z1944 70),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u7 Z691 7),Z3756,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1433,(R Z2143 u58 58),Z2792⟩,⟨⟨Z870,(R Z3922 u45 45),Z870,Z870⟩,Z1587,Z2268,Z2909⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3339,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1077 6),(R Z4062 u63 63),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1799,Z2470⟩,⟨⟨(R Z550 u28 28),Z3579,(R Z550 u28 28),(R Z550 u28 28)⟩,⟨Z1274,Z4126,Z1274,Z1274⟩,(R u71 Z1988 71),Z2685⟩,⟨⟨(R u71 Z729 71),Z3789,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1492,(R Z2195 u59 59),Z2819⟩,⟨⟨Z897,Z3966,Z897,Z897⟩,(R u92 Z1626 92),Z2343,(R u92 Z3098 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3184 u58 58) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z951,Z4018,Z951,Z951⟩,Z1704,Z2376⟩,⟨⟨Z433,Z3432,Z433,Z433⟩,⟨(R u7 Z1130 7),Z4082,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1842,(R u57 Z2506 57)⟩,⟨⟨Z612,Z3652,Z612,Z612⟩,⟨(R u92 Z1356 92),(R Z4146 u63 63),(R u92 Z1356 92),(R u92 Z1356 92)⟩,Z2034,(R Z2722 u61 61)⟩,⟨⟨Z781,Z3839,Z781,Z781⟩,Z1533,Z2234,Z2856⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3297,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u92 Z992 92),Z4034,(R u92 Z992 92),(R u92 Z992 92)⟩,Z1741,Z2418⟩,⟨⟨Z468,Z3495,Z468,Z468⟩,⟨Z1174,Z4098,Z1174,Z1174⟩,Z1905,(R Z2593 u122 122)⟩,⟨⟨(R u70 Z661 70),Z3712,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u92 Z1416 92),Z4162,(R u92 Z1416 92),(R u92 Z1416 92)⟩,(R u57 Z2074 57),Z2768⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3876,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1567,Z2256,Z2892⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3314,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1054 u69 69),Z4050,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1772,Z2450⟩,⟨⟨Z504,Z3550,Z504,Z504⟩,⟨Z1214,(R Z4114 u45 45),Z1214,Z1214⟩,(R u70 Z1950 70),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 Z700 7),Z3761,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1453 u61 61),(R (R Z2164 u105 105) u122 122),Z2797⟩,⟨⟨Z875,Z3930,Z875,Z875⟩,(R (R Z1609 u28 28) u64 64),Z2274,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3373,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1093 70),Z4066,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1804,Z2474⟩,⟨⟨(R u92 Z556 92),Z3596,(R u92 Z556 92),(R u92 Z556 92)⟩,⟨(R (R Z1293 u28 28) u58 58),Z4130,(R (R Z1293 u28 28) u58 58),(R (R Z1293 u28 28) u58 58)⟩,(R u71 Z1997 71),Z2689⟩,⟨⟨Z739,Z3803,Z739,Z739⟩,Z1499,(R (R Z2217 u105 105) u123 123),Z2834⟩,⟨⟨Z905,Z3976,Z905,Z905⟩,(R u1 Z1644 1),(R Z2351 u45 45),(R u125 (R u121 Z3137 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3198,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z963,Z4022,Z963,Z963⟩,Z1715,Z2382⟩,⟨⟨Z442,Z3437,Z442,Z442⟩,⟨(R u71 Z1146 71),Z4086,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1849,Z2560⟩,⟨⟨Z619,Z3658,Z619,Z619⟩,⟨(R u92 Z1404 92),Z4150,(R u92 Z1404 92),(R u92 Z1404 92)⟩,Z2043,(R Z2749 u113 113)⟩,⟨⟨Z791,Z3858,Z791,Z791⟩,Z1537,Z2238,Z2863⟩⟩,⟨⟨⟨Z161,Z3301,Z161,Z161⟩,⟨Z1004,Z4038,Z1004,Z1004⟩,Z1745,Z2427⟩,⟨⟨Z474,Z3508,Z474,Z474⟩,⟨Z1184,Z4102,Z1184,Z1184⟩,(R u6 Z1921 6),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u70 Z670 70),Z3718,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u92 Z1420 92),(R Z4166 u63 63),(R u92 Z1420 92),(R u92 Z1420 92)⟩,Z2117,Z2780⟩,⟨⟨Z849,Z3881,Z849,Z849⟩,Z1572,Z2260,Z2896⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3319,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1060 6),(R Z4054 u45 45),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1780,(R Z2460 u64 64)⟩,⟨⟨Z513,Z3568,Z513,Z513⟩,⟨(R u57 Z1225 57),Z4118,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1967 7),Z2677⟩,⟨⟨(R u7 Z706 7),Z3776,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1483,(R (R Z2168 u105 105) u122 122),Z2804⟩,⟨⟨Z882,(R Z3938 u63 63),Z882,Z882⟩,(R u92 Z1614 92),(R u125 Z2312 125),(R (R (R (R Z3073 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3380,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1100 70),Z4070,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1823 u52 52),Z2484⟩,⟨⟨(R u92 Z567 92),Z3614,(R u92 Z567 92),(R u92 Z567 92)⟩,⟨(R u92 Z1307 92),(R Z4134 u45 45),(R u92 Z1307 92),(R u92 Z1307 92)⟩,(R u71 Z2003 71),Z2693⟩,⟨⟨Z751,Z3818,Z751,Z751⟩,Z1509,(R (R Z2222 u105 105) u123 123),Z2838⟩,⟨⟨Z921,Z3984,Z921,Z921⟩,(R u1 Z1655 1),Z2359,(R u125 (R u121 Z3144 121) 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2449879 ok2449879)
