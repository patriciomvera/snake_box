import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2444534 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3375401) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8560118005452542083208) (lf 15302311990) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5167980613) (lf 1013431976714764448)) (node (node (lf 1187857) (lf 3342687) (lf 1187857) (lf 1187857)) (node (lf 132503030849705) (lf 138554169589866) (lf 132503030849705) (lf 132503030849705)) (lf 1053962173398221003) (lf 129758144315562)) (node (node (lf 101715631349909) (lf 1867781) (lf 101715631349909) (lf 101715631349909)) (lf 66524816023593) (lf 1540282755446259734) (lf 1085498367919587536)) (node (node (lf 123705863954589) (lf 14630469649) (lf 123705863954589) (lf 123705863954589)) (lf 9298023808193998979228) (lf 8389402717) (lf 8523751521))) (node (node (node (lf 1122437) (lf 3359031) (lf 1122437) (lf 1122437)) (node (lf 129205167055019) (lf 139650460008506) (lf 129205167055019) (lf 129205167055019)) (lf 5839069255) (lf 1062977070777794724)) (node (node (lf 10134659219) (lf 3482023) (lf 10134659219) (lf 10134659219)) (lf 3691405331) (lf 14832738501) (lf 132507057823949)) (node (node (lf 10404368998033204142098) (lf 10200743943) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101716973658265) (lf 48934106505241) (lf 138555109966004)) (node (node (lf 6644129827) (lf 92369177608216) (lf 6644129827) (lf 6644129827)) (lf 106115691372719) (lf 1826911) (lf 3187075))) (node (node (node (lf 6198790635083801870468) (lf 3490115) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12685025453) (lf 131954818023496) (lf 12685025453) (lf 12685025453)) (lf 128106595147973) (lf 66528037642281)) (node (node (lf 810733704834072708) (lf 3375485) (lf 810733704834072708) (lf 810733704834072708)) (lf 30239992635415) (lf 16040714443) (lf 8523735147)) (node (node (lf 10537361557) (lf 14630469639) (lf 10537361557) (lf 10537361557)) (lf 103916399583387) (lf 136904298930377) (lf 8523833403)) (node (node (lf 8412526037914533249156) (lf 100066832859176) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1581121) (lf 140202833862875) (lf 3244301))) (node (node (node (lf 385041) (lf 3473749) (lf 385041) (lf 385041)) (node (lf 12819243183) (lf 136354072559706) (lf 12819243183) (lf 12819243183)) (lf 1663051) (lf 61030211084363)) (node (node (lf 118209782210711) (lf 1089553) (lf 118209782210711) (lf 118209782210711)) (lf 35737953558581) (lf 132506252353737) (lf 1144046262788145326)) (node (node (lf 6375596055) (lf 10200743953) (lf 6375596055) (lf 6375596055)) (lf 68723570810925) (lf 122610245001371) (lf 8523735103)) (node (node (lf 819750800968704134) (lf 109963242962996) (lf 819750800968704134) (lf 819750800968704134)) (lf 869299194036617376) (lf 9371954918370892693662) (lf 3490073)))) (node (node (node (node (lf 1204359) (lf 3195179) (lf 1204359) (lf 1204359)) (node (lf 32438747504683) (lf 138550679928886) (lf 32438747504683) (lf 32438747504683)) (lf 125907840311491) (lf 876643)) (node (node (lf 663569) (lf 3408231) (lf 663569) (lf 663569)) (node (lf 132504104607917) (lf 139654083887216) (lf 132504104607917) (lf 132504104607917)) (lf 7315497035) (lf 68726792478797)) (node (node (lf 6789122479188201341064) (lf 16107044869) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107974313) (lf 122060287959190) (lf 1085498367650955440)) (node (node (lf 106113677893785) (lf 1867793) (lf 106113677893785) (lf 106113677893785)) (lf 35738356211743) (lf 105181121531399715726917660) (lf 8389599329))) (node (node (node (lf 1105927) (lf 3506487) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 123158187999296) (lf 1417261) (lf 1417261)) (lf 118210990497987) (lf 1612349146718289990)) (node (node (lf 1220629) (lf 3473779) (lf 1220629) (lf 1220629)) (lf 33538661834773) (lf 1695823) (lf 139104127590605)) (node (node (lf 120407060603027) (lf 12080021511) (lf 120407060603027) (lf 120407060603027)) (lf 136902151184537) (lf 6510288921) (lf 8120901689)) (node (node (lf 11476983971) (lf 105563317338136) (lf 11476983971) (lf 11476983971)) (lf 140200686117023) (lf 69825498701911) (lf 3260675))) (node (node (node (lf 368657) (lf 3375433) (lf 368657) (lf 368657)) (node (lf 15906349229) (lf 119861129461846) (lf 15906349229) (lf 15906349229)) (lf 128106595147913) (lf 132506789388457)) (node (node (lf 30238650343447) (lf 3506557) (lf 30238650343447) (lf 30238650343447)) (lf 11437233557518980268054) (lf 8781650092566125297862) (lf 8523735087)) (node (node (lf 12684894365) (lf 1867783) (lf 12684894365) (lf 12684894365)) (lf 855787295844155546) (lf 1117012018962432152) (lf 2072701)) (node (node (lf 30239321546787) (lf 117659019165736) (lf 30239321546787) (lf 30239321546787)) (lf 106115691421873) (lf 123710025162911) (lf 3162383))) (node (node (node (lf 385055) (lf 3408215) (lf 385055) (lf 385055)) (node (lf 16040452267) (lf 128657893703776) (lf 16040452267) (lf 16040452267)) (lf 12175328513094859710530) (lf 59930564976683)) (node (node (lf 1253401) (lf 12080685108) (lf 1253401) (lf 1253401)) (lf 35737953558569) (lf 6241853461) (lf 7584211025)) (node (node (lf 12819112095) (lf 12080021521) (lf 12819112095) (lf 12819112095)) (lf 106115557187741) (lf 999920078253801626) (lf 17114710238)) (node (node (lf 57727112241189) (lf 15302295604) (lf 57727112241189) (lf 57727112241189)) (lf 5033730115) (lf 106389051217826615441096736) (lf 3277083)))) (node (node (node (node (lf 1597587) (lf 3309873) (lf 1597587) (lf 1597587)) (node (lf 10994520702001000833058) (lf 117660227125306) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1026930679425286276) (lf 7181459491)) (node (node (lf 1712273) (lf 3539303) (lf 1712273) (lf 1712273)) (lf 8855301943827497320592) (lf 7315497029) (lf 139104396091627)) (node (node (lf 7969822190145161576584) (lf 16912449541) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115288719513) (lf 1777753) (lf 811059)) (node (node (lf 7084274890716363292816) (lf 16107044881) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 69823216705567) (lf 139103053766861) (lf 8389402689))) (node (node (node (lf 581639) (lf 3440955) (lf 581639) (lf 581639)) (node (lf 3288703013) (lf 136352327729216) (lf 3288703013) (lf 3288703013)) (lf 963883583311200390) (lf 1612349146315407398)) (node (node (lf 29139004497941) (lf 3375481) (lf 29139004497941) (lf 29139004497941)) (lf 11363464594523139899412) (lf 7449731143) (lf 8855504637150434525356)) (node (node (lf 120409073868947) (lf 12482723847) (lf 120409073868947) (lf 120409073868947)) (lf 1531963) (lf 53332287234073) (lf 136904835801273)) (node (node (lf 29140078370853) (lf 123155503644696) (lf 29140078370853) (lf 29140078370853)) (lf 140200551866543) (lf 52232909938719) (lf 3449251))) (node (node (node (lf 1286289) (lf 3490121) (lf 1286289) (lf 1286289)) (node (lf 7449485359) (lf 131955757547606) (lf 7449485359) (lf 7449485359)) (lf 128106595131529) (lf 136905372803241)) (node (node (lf 47832447049751) (lf 3441023) (lf 47832447049751) (lf 47832447049751)) (lf 101717107859607) (lf 114912858317001) (lf 140203907735759)) (node (node (lf 14832607389) (lf 16107044871) (lf 14832607389) (lf 14832607389)) (lf 35738222026805) (lf 51133398212635) (lf 8389369917)) (node (node (lf 30239724199971) (lf 128654135607336) (lf 30239724199971) (lf 30239724199971)) (lf 106115557171377) (lf 140202699612375) (lf 3293455))) (node (node (node (lf 1695889) (lf 3539287) (lf 1695889) (lf 1695889)) (node (lf 8781505959783715651750) (lf 139653010145376) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 129206375243971) (lf 109412288176132714901618730)) (node (node (lf 84628054252200188107194376) (lf 12483338298) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 66524279136297) (lf 186923151294484) (lf 132507192107185)) (node (node (lf 14966579355) (lf 12482723857) (lf 14966579355) (lf 14966579355)) (lf 139100906021021) (lf 6510321755) (lf 140203706269886)) (node (node (lf 89464347826477860678565896) (lf 138550545711156) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 11880144576919061954627) (lf 123710025179297) (lf 3277089)))) (node (node (node (node (lf 73733) (lf 3424565) (lf 73733) (lf 73733)) (node (lf 102815948431523) (lf 128655343566906) (lf 102815948431523) (lf 102815948431523)) (lf 47833655337027) (lf 128108474179749)) (node (node (lf 3422724115) (lf 3457387) (lf 3422724115) (lf 3422724115)) (lf 3557187619) (lf 15906480331) (lf 130307900350637)) (node (node (lf 50031738724379) (lf 139271) (lf 50031738724379) (lf 50031738724379)) (lf 136901614297241) (lf 5973401625) (lf 2039989)) (node (node (lf 2885984291) (lf 16912449553) (lf 2885984291) (lf 2885984291)) (lf 106115691405495) (lf 1135030266232520908) (lf 7584096321))) (node (node (node (lf 1630343) (lf 3244351) (lf 1630343) (lf 1630343)) (node (lf 11611234469) (lf 119860189937736) (lf 11611234469) (lf 11611234469)) (lf 99135754527527676485877828) (lf 7584161833)) (node (node (lf 83417800140907063963435012) (lf 3506553) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 846777897163456660) (lf 14966989007) (lf 7584211051)) (node (node (lf 1946378261) (lf 13422362631) (lf 1946378261) (lf 1946378261)) (lf 94905178115550791936065562) (lf 123709622509721) (lf 8389615707)) (node (node (lf 125905692598437) (lf 136349643374616) (lf 125905692598437) (lf 125905692598437)) (lf 7084410014100092207262) (lf 105784551419033653416149022) (lf 3383707))) (node (node (node (lf 1679517) (lf 3342673) (lf 1679517) (lf 1679517)) (node (lf 7449468967) (lf 123159932829786) (lf 7449468967) (lf 7449468967)) (lf 8560226109437932765320) (lf 1117024664621449384)) (node (node (lf 100615985504407) (lf 1089543) (lf 100615985504407) (lf 100615985504407)) (lf 101167352037526) (lf 132506252353743) (lf 1144046262788374734)) (node (node (lf 6375612447) (lf 16912449543) (lf 6375612447) (lf 6375612447)) (lf 68723570860085) (lf 12765696389844702937114) (lf 139104127525053)) (node (node (lf 96218610196643) (lf 139649252048936) (lf 96218610196643) (lf 96218610196643)) (lf 7121298999747529801888) (lf 140202699579599) (lf 3227927))) (node (node (node (lf 1433759) (lf 3490139) (lf 1433759) (lf 1433759)) (node (lf 97318524526761) (lf 16913301628) (lf 97318524526761) (lf 97318524526761)) (lf 129207314800843) (lf 131407411765419)) (node (node (lf 101715631349911) (lf 14630469637) (lf 101715631349911) (lf 101715631349911)) (lf 66524816023605) (lf 1540282755513507910) (lf 132507057856721)) (node (node (lf 8191210140627843104918) (lf 13422362641) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139101174472877) (lf 8389369947) (lf 8523849793)) (node (node (lf 128104984289417) (lf 109963377180726) (lf 128104984289417) (lf 128104984289417)) (lf 111063963566275) (lf 123709890896033) (lf 3260709))))) (node (node (node (node (node (lf 1204357) (lf 3408169) (lf 1204357) (lf 1204357)) (node (lf 8560118009301034123400) (lf 128655075131446) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 11953832472922519257092) (lf 1013431976714698912)) (node (node (lf 139273) (lf 3440993) (lf 139273) (lf 139273)) (node (lf 132504104607919) (lf 139653681234026) (lf 132504104607919) (lf 132504104607919)) (lf 1679437) (lf 130857655943338)) (node (node (lf 119307817394325) (lf 1867909) (lf 119307817394325) (lf 119307817394325)) (lf 66524816023577) (lf 122610110881943) (lf 1085498367919587504)) (node (node (lf 106113677910169) (lf 14630920282) (lf 106113677910169) (lf 106113677910169)) (lf 1564735) (lf 6510321693) (lf 8523751489))) (node (node (node (lf 1220741) (lf 3408183) (lf 1220741) (lf 1220741)) (node (lf 129205167022243) (lf 109964048269376) (lf 129205167022243) (lf 129205167022243)) (lf 5839052867) (lf 7047241799)) (node (node (lf 10403094675) (lf 3359091) (lf 10403094675) (lf 10403094675)) (lf 92484965266054652776169490) (lf 15906480325) (lf 132507057823917)) (node (node (lf 102815008792731) (lf 10201653272) (lf 102815008792731) (lf 102815008792731)) (lf 136901614280857) (lf 66526426882073) (lf 2039929)) (node (node (lf 87650737709102135901454371) (lf 98966247473176) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115691372703) (lf 53332690034775) (lf 3195139))) (node (node (node (lf 7379382255801213173892) (lf 3178821) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15906250925) (lf 136352864600136) (lf 15906250925) (lf 15906250925)) (lf 119311039013063) (lf 66527500509225)) (node (node (lf 1237015) (lf 3391869) (lf 1237015) (lf 1237015)) (lf 34638307581975) (lf 14966972615) (lf 7449960527)) (node (node (lf 12684861595) (lf 14630838362) (lf 12684861595) (lf 12684861595)) (lf 105015911211163) (lf 123709622395033) (lf 8255266907)) (node (node (lf 8412526040113556504708) (lf 102265856147496) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4362592317) (lf 123710025195679) (lf 3260685))) (node (node (node (lf 647185) (lf 3490133) (lf 647185) (lf 647185)) (node (lf 16040468655) (lf 138553095848026) (lf 16040468655) (lf 16040468655)) (lf 58829979623499) (lf 61030211084331)) (node (node (lf 6715326495144419672198) (lf 1187973) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 31339772813353) (lf 8265082710607389065360) (lf 1144045712696787118)) (node (node (lf 6375858207) (lf 10201735192) (lf 6375858207) (lf 6375858207)) (lf 68723570810909) (lf 122060556427466) (lf 8523604031)) (node (node (lf 819750800901554310) (lf 117659824472116) (lf 819750800901554310) (lf 819750800901554310)) (lf 869298094524989600) (lf 9371950412022486253726) (lf 3522841)))) (node (node (node (node (lf 1335431) (lf 3244331) (lf 1335431) (lf 1335431)) (node (lf 58827831877675) (lf 139650191573046) (lf 58827831877675) (lf 58827831877675)) (lf 125907840344261) (lf 811075)) (node (node (lf 1187977) (lf 3424615) (lf 1187977) (lf 1187977)) (node (lf 132504104607913) (lf 138555109113976) (lf 132504104607913) (lf 132504104607913)) (lf 5436448837) (lf 68726792478765)) (node (node (lf 7969714099905612644488) (lf 16107217008) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101717107974297) (lf 118761685827734) (lf 1085497268139327664)) (node (node (lf 123705863938201) (lf 1867921) (lf 123705863938201) (lf 123705863938201)) (lf 69823350956087) (lf 123709890977997) (lf 8389599297))) (node (node (node (lf 73735) (lf 3522871) (lf 73735) (lf 73735)) (node (lf 3020251173) (lf 15302393920) (lf 3020251173) (lf 3020251173)) (lf 118211393167559) (lf 1612349146718289958)) (node (node (lf 29138736029715) (lf 3506547) (lf 29138736029715) (lf 29138736029715)) (lf 11363464596172608782372) (lf 6376005711) (lf 139104127590573)) (node (node (lf 120409073885339) (lf 12080701492) (lf 120409073885339) (lf 120409073885339)) (lf 136901614182553) (lf 8120901705) (lf 1693419987324829752)) (node (node (lf 93469629776035) (lf 109961363914776) (lf 93469629776035) (lf 93469629776035)) (lf 105015911309487) (lf 53332690001951) (lf 3326211))) (node (node (node (lf 630801) (lf 3408201) (lf 630801) (lf 630801)) (node (lf 8707709976289488486564) (lf 123159664394326) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 128107132035269) (lf 136904835899593)) (node (node (lf 47830836387863) (lf 3359103) (lf 47830836387863) (lf 47830836387863)) (lf 11437260579666835849238) (lf 1712209) (lf 140203907735787)) (node (node (lf 14832378013) (lf 1867911) (lf 14832378013) (lf 14832378013)) (lf 103366643761306) (lf 1117015867454455960) (lf 8389615725)) (node (node (lf 2751782947) (lf 119858042454056) (lf 2751782947) (lf 2751782947)) (lf 106115691421857) (lf 140202833862863) (lf 3211535))) (node (node (node (lf 9961593105864873607174) (lf 3424599) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12819226791) (lf 131956428636256) (lf 12819226791) (lf 12819226791)) (lf 120410416455883) (lf 61030076801067)) (node (node (lf 84628054252200188107210772) (lf 12214255621) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 35737953558553) (lf 186923151458372) (lf 7584194665)) (node (node (lf 14966595743) (lf 12080783412) (lf 14966595743) (lf 14966595743)) (lf 139101174472891) (lf 120960977551514) (lf 17114710206)) (node (node (lf 31338833174537) (lf 128654940913716) (lf 31338833174537) (lf 31338833174537)) (lf 6644342851) (lf 123710025212121) (lf 3178785)))) (node (node (node (node (lf 1597603) (lf 3309875) (lf 1597603) (lf 1597603)) (node (lf 10994736874783114616866) (lf 119859250413626) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1026932878448541828) (lf 15906709733)) (node (node (lf 1204243) (lf 3359083) (lf 1204243) (lf 1204243)) (lf 8855301943827497287824) (lf 14027432139) (lf 132507057873101)) (node (node (lf 7969822190145161560200) (lf 16912523388) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136902151184567) (lf 6510288983) (lf 203417839222834)) (node (node (lf 8264866511433774596240) (lf 16107315312) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 69823216672815) (lf 139103053766813) (lf 8121098337))) (node (node (node (lf 1122439) (lf 3506491) (lf 1122439) (lf 1122439)) (node (lf 4094009381) (lf 138551351017536) (lf 4094009381) (lf 4094009381)) (lf 1646665) (lf 1908841)) (node (node (lf 1946361877) (lf 3408249) (lf 1946361877) (lf 1946361877)) (lf 11363464596172608667668) (lf 7449862223) (lf 9298240007368015970476)) (node (node (lf 837756402579759250) (lf 12483354682) (lf 837756402579759250) (lf 837756402579759250)) (lf 33539064487979) (lf 66526426767385) (lf 136904768684216)) (node (node (lf 10773096719422698307588) (lf 15302066200) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 140200551866527) (lf 69825364451407) (lf 3482023))) (node (node (node (lf 1417361) (lf 3162443) (lf 1417361) (lf 1417361)) (node (lf 3154468903) (lf 136353804124246) (lf 3154468903) (lf 3154468903)) (lf 128107668971721) (lf 132506789159081)) (node (node (lf 84022336846697872777953286) (lf 3211649) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 105015642742935) (lf 123709085573325) (lf 140203907735727)) (node (node (lf 1302559) (lf 16107233392) (lf 1302559) (lf 1302559)) (lf 68723839311931) (lf 12765696389844770185290) (lf 14020088513050138345532)) (node (node (lf 3691307043) (lf 131952670539816) (lf 3691307043) (lf 3691307043)) (lf 106115557171361) (lf 122610245099679) (lf 3326223))) (node (node (node (lf 1302663) (lf 3359067) (lf 1302663) (lf 1302663)) (node (lf 1450033) (lf 15705342058) (lf 1450033) (lf 1450033)) (lf 129207314784459) (lf 131407546245323)) (node (node (lf 88520954929301) (lf 12885991488) (lf 88520954929301) (lf 88520954929301)) (lf 66524279136281) (lf 1761367) (lf 132507192074449)) (node (node (lf 12819095703) (lf 12483436602) (lf 12819095703) (lf 12819095703)) (lf 106115557138605) (lf 68725987057755) (lf 8523849849)) (node (node (lf 128105521160359) (lf 139650057355316) (lf 128105521160359) (lf 128105521160359)) (lf 13356277955) (lf 123710025113761) (lf 3522851)))) (node (node (node (node (lf 172037) (lf 3473717) (lf 172037) (lf 172037)) (node (lf 129205167038635) (lf 131953878499386) (lf 129205167038635) (lf 129205167038635)) (lf 4899528771) (lf 15906676901)) (node (node (lf 1812127763) (lf 3244397) (lf 1812127763) (lf 1812127763)) (lf 3557187603) (lf 14027432133) (lf 139104127639757)) (node (node (lf 50031738740763) (lf 1187847) (lf 50031738740763) (lf 50031738740763)) (lf 106115288703145) (lf 53332287348809) (lf 2072805)) (node (node (lf 2886000675) (lf 16912621692) (lf 2886000675) (lf 2886000675)) (lf 106115691405487) (lf 1135030266232520860) (lf 14167666970339759226944))) (node (node (node (lf 40134926082057) (lf 3350935) (lf 40134926082057) (lf 40134926082057)) (node (lf 12684992683) (lf 123158724870216) (lf 12684992683) (lf 12684992683)) (lf 99135754527523827993837576) (lf 8121032777)) (node (node (lf 99516071190675) (lf 3539321) (lf 99516071190675) (lf 99516071190675)) (lf 1499191) (lf 16040730831) (lf 8523751535)) (node (node (lf 4093878293) (lf 13422878792) (lf 4093878293) (lf 4093878293)) (lf 94905178124557991190806554) (lf 136903762043081) (lf 8389615675)) (node (node (lf 125906229469349) (lf 138548666662936) (lf 125906229469349) (lf 125906229469349)) (lf 9371810785588751483038) (lf 105785658228184424664121374) (lf 3178761))) (node (node (node (lf 1679533) (lf 3375445) (lf 1679533) (lf 1679533)) (node (lf 7449600047) (lf 15302606938) (lf 7449600047) (lf 7449600047)) (lf 8560262138234951729288) (lf 1080992018976014504)) (node (node (lf 118208171548823) (lf 1106053) (lf 118208171548823) (lf 118208171548823)) (lf 855785096552431766) (lf 123709085556937) (lf 1144046262788374702)) (node (node (lf 2080595991) (lf 16912539772) (lf 2080595991) (lf 2080595991)) (lf 35738221977629) (lf 122610379350219) (lf 139104060407996)) (node (node (lf 100616656707747) (lf 100067638165556) (lf 100616656707747) (lf 100616656707747)) (lf 869299194305118384) (lf 140202699579551) (lf 3375385))) (node (node (node (lf 1695903) (lf 3342685) (lf 1695903) (lf 1695903)) (node (lf 106114751783085) (lf 17047519358) (lf 106114751783085) (lf 106114751783085)) (lf 129207314768067) (lf 130857723322570)) (node (node (lf 119307817394327) (lf 14630821978) (lf 119307817394327) (lf 119307817394327)) (lf 31339638497305) (lf 1540282755513507862) (lf 132507057856689)) (node (node (lf 1318945) (lf 13422960712) (lf 1318945) (lf 1318945)) (lf 139101174472861) (lf 6241869853) (lf 8523817073)) (node (node (lf 6789194545579406164104) (lf 117659958689846) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1613893) (lf 123709622460577) (lf 3309861))))) (node (node (node (node (node (lf 1335429) (lf 3457321) (lf 1335429) (lf 1335429)) (node (lf 8560118009301034107016) (lf 131953610063926) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 112713432342723) (lf 1013431976446263456)) (node (node (lf 270353) (lf 3514795) (lf 270353) (lf 270353)) (node (lf 106114751766697) (lf 136355548954736) (lf 106114751766697) (lf 106114751766697)) (lf 5167996997) (lf 1941613)) (node (node (lf 101715094446217) (lf 15704342533) (lf 101715094446217) (lf 101715094446217)) (lf 66524279021593) (lf 122609976533143) (lf 8892402629997261095088)) (node (node (lf 123705863954585) (lf 15033171985) (lf 123705863954585) (lf 123705863954585)) (lf 35738356244535) (lf 8389369933) (lf 8523620417))) (node (node (node (lf 1351813) (lf 3424567) (lf 1351813) (lf 1351813)) (node (lf 837765199746654370) (lf 117660629778496) (lf 837765199746654370) (lf 837765199746654370)) (lf 5839118407) (lf 7047012391)) (node (node (lf 10403111059) (lf 3391859) (lf 10403111059) (lf 10403111059)) (lf 1482805) (lf 15906611405) (lf 139104396091597)) (node (node (lf 120407194837147) (lf 11274616839) (lf 120407194837147) (lf 120407194837147)) (lf 106115288604825) (lf 6510288969) (lf 8121032793)) (node (node (lf 11208532131) (lf 100065759117336) (lf 11208532131) (lf 11208532131)) (lf 140200686117047) (lf 69825498701915) (lf 3219847))) (node (node (node (lf 7379454313395251101828) (lf 3227973) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12684992677) (lf 138551887888456) (lf 12684992677) (lf 12684992677)) (lf 128107132035271) (lf 136905372803301)) (node (node (lf 30238247673875) (lf 3416479) (lf 30238247673875) (lf 30238247673875)) (lf 11437260579666835947558) (lf 16040714439) (lf 7449960495)) (node (node (lf 14832345243) (lf 15033171975) (lf 14832345243) (lf 14832345243)) (lf 104466222637226) (lf 136904298930329) (lf 8255266875)) (node (node (lf 8412526040113757855876) (lf 105564391079976) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 35738356162593) (lf 123710025162959) (lf 3293453))) (node (node (node (lf 253959) (lf 3539285) (lf 253959) (lf 253959)) (node (lf 11745452199) (lf 139652607492186) (lf 11745452199) (lf 11745452199)) (lf 58829979607107) (lf 59930565173323)) (node (node (lf 7895918115861830975622) (lf 10201636888) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 31339772813337) (lf 8855378520966094717072) (lf 1974385)) (node (node (lf 10805829787) (lf 11274616849) (lf 10805829787) (lf 10805829787)) (lf 106115557187765) (lf 999920078253801626) (lf 14093884496544365527102)) (node (node (lf 1384489) (lf 119858847760436) (lf 1384489) (lf 1384489)) (lf 1597507) (lf 1843297) (lf 3162395)))) (node (node (node (node (lf 1597575) (lf 3309867) (lf 1597575) (lf 1597575)) (node (lf 58827831894059) (lf 105565599039546) (lf 58827831894059) (lf 58827831894059)) (lf 918844288368394372) (lf 811043)) (node (node (lf 1319057) (lf 3457383) (lf 1319057) (lf 1319057)) (node (lf 7084346957107568115856) (lf 139654620758136) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 6241787981) (lf 13429734148749316948012)) (node (node (lf 7969822190145161576596) (lf 16643981317) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614297269) (lf 999917878962077846) (lf 1007715)) (node (node (lf 123708011454621) (lf 15704342545) (lf 123708011454621) (lf 123708011454621)) (lf 69823216705591) (lf 139103322218715) (lf 8389533793))) (node (node (node (lf 188423) (lf 3359035) (lf 188423) (lf 188423)) (node (lf 4094009387) (lf 128655746220096) (lf 4094009387) (lf 4094009387)) (lf 118211393151171) (lf 1612345847780524070)) (node (node (lf 1677893651) (lf 3539315) (lf 1677893651) (lf 1677893651)) (lf 11363464596172608782356) (lf 6375989323) (lf 9298240007368016167116)) (node (node (lf 102815008776339) (lf 12214255623) (lf 102815008776339) (lf 102815008776339)) (lf 9150418326558640242840) (lf 5973286937) (lf 16712016089)) (node (node (lf 1351717) (lf 117657945423896) (lf 1351717) (lf 1351717)) (lf 105015911309471) (lf 52232909938767) (lf 3350935))) (node (node (node (lf 630813) (lf 3424585) (lf 630813) (lf 630813)) (node (lf 1433647) (lf 15302574166) (lf 1433647) (lf 1433647)) (lf 114912455598217) (lf 128108474212521)) (node (node (lf 47832447000599) (lf 3383707) (lf 47832447000599) (lf 47832447000599)) (lf 11437260579116744491030) (lf 62128917192777) (lf 132507192090831)) (node (node (lf 12684861589) (lf 15704342535) (lf 12684861589) (lf 12684861589)) (lf 104466155389082) (lf 1794139) (lf 8389501021)) (node (node (lf 3154452519) (lf 123156577386536) (lf 3154452519) (lf 3154452519)) (lf 106115691389089) (lf 140202833862815) (lf 3244303))) (node (node (node (lf 1302673) (lf 3473751) (lf 1302673) (lf 1302673)) (node (lf 16040452263) (lf 136354475212896) (lf 16040452263) (lf 16040452263)) (lf 129206509478091) (lf 109412288176133265261609034)) (node (node (lf 84628054252196339615170568) (lf 12214902838) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 66524816023607) (lf 186923151458324) (lf 132507192107241)) (node (node (lf 10671579287) (lf 12214255633) (lf 10671579287) (lf 10671579287)) (lf 139100906021045) (lf 122060489179290) (lf 17114579134)) (node (node (lf 89464347826474012186542088) (lf 131953475846196) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 6644359235) (lf 123710025212113) (lf 3211553)))) (node (node (node (node (lf 873787397950718084) (lf 3375413) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 102816082665643) (lf 123157785346106) (lf 102816082665643) (lf 102816082665643)) (lf 1026932878649892996) (lf 15638241477)) (node (node (lf 1543675923) (lf 3391851) (lf 1543675923) (lf 1543675923)) (lf 3691421747) (lf 13758980293) (lf 132507057873069)) (node (node (lf 1269787) (lf 17046683653) (lf 1269787) (lf 1269787)) (lf 101717107875993) (lf 5973401673) (lf 2072825)) (node (node (lf 8265006124671624773776) (lf 16643981329) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 69823216672799) (lf 139103322218701) (lf 8121098305))) (node (node (node (lf 1237127) (lf 3522875) (lf 1237127) (lf 1237127)) (node (lf 7315234853) (lf 139650862661696) (lf 7315234853) (lf 7315234853)) (lf 40136939708425) (lf 8121098345)) (node (node (lf 3556974613) (lf 3449251) (lf 3556974613) (lf 3556974613)) (lf 103915996881045) (lf 14027448523) (lf 9298226494919463764140)) (node (node (lf 981871590655615122) (lf 12885426183) (lf 981871590655615122) (lf 981871590655615122)) (lf 94905178124558541550665770) (lf 123709622509769) (lf 8523849851)) (node (node (lf 99517145063587) (lf 128653061865496) (lf 99517145063587) (lf 99517145063587)) (lf 140200551833775) (lf 69825364418639) (lf 3514795))) (node (node (node (lf 1679505) (lf 3244363) (lf 1679505) (lf 1679505)) (node (lf 4228243499) (lf 138552827412566) (lf 4228243499) (lf 4228243499)) (lf 8560262142083443769540) (lf 136904835670185)) (node (node (lf 100615582834835) (lf 3277185) (lf 100615582834835) (lf 100615582834835)) (lf 104465954168998) (lf 123709085573321) (lf 140203773485263)) (node (node (lf 2214846491) (lf 16643981319) (lf 2214846491) (lf 2214846491)) (lf 33539064504365) (lf 12765696389844770185242) (lf 16980484317)) (node (node (lf 3691372583) (lf 136350717116456) (lf 3691372583) (lf 3691372583)) (lf 106115557105825) (lf 140202699612367) (lf 3178773))) (node (node (node (lf 1433735) (lf 3391835) (lf 1433735) (lf 1433735)) (node (lf 35737416622121) (lf 16107995248) (lf 35737416622121) (lf 35737416622121)) (lf 120410416439491) (lf 131407546245291)) (node (node (lf 84122774184073) (lf 13422862408) (lf 84122774184073) (lf 84122774184073)) (lf 35737953542185) (lf 48934106488855) (lf 132507192074417)) (node (node (lf 14966579351) (lf 12885426193) (lf 14966579351) (lf 14966579351)) (lf 106115557138589) (lf 53332555816989) (lf 8523849841)) (node (node (lf 128104984289445) (lf 102266795671606) (lf 128104984289445) (lf 128104984289445)) (lf 13624713411) (lf 123709890961617) (lf 3178789)))) (node (node (node (node (lf 303109) (lf 3506485) (lf 303109) (lf 303109)) (node (lf 102816082649251) (lf 136351925076026) (lf 102816082649251) (lf 102816082649251)) (lf 47834058006599) (lf 130307497435301)) (node (node (lf 3422740499) (lf 3342701) (lf 3422740499) (lf 3422740499)) (lf 3959873587) (lf 14832771277) (lf 139104127639725)) (node (node (lf 50031738707987) (lf 1105937) (lf 50031738707987) (lf 50031738707987)) (lf 106115288703129) (lf 53332287348761) (lf 2072757)) (node (node (lf 3422871587) (lf 17046683665) (lf 3422871587) (lf 3422871587)) (lf 106115691405471) (lf 1135028616763637916) (lf 14167666968140198969408))) (node (node (node (lf 79791760533807327459983364) (lf 3547567) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15906218155) (lf 15302459464) (lf 15906218155) (lf 15906218155)) (lf 99135754527527676485877768) (lf 8121032745)) (node (node (lf 99516339658901) (lf 3187075) (lf 99516339658901) (lf 99516339658901)) (lf 31339772796951) (lf 13893198023) (lf 7584211023)) (node (node (lf 6241624093) (lf 14362001415) (lf 6241624093) (lf 6241624093)) (lf 105016045559979) (lf 119311441666201) (lf 8523833451)) (node (node (lf 6641602578041397330052) (lf 139648178307096) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9371810785588483047582) (lf 123710025195735) (lf 3178765))) (node (node (node (lf 918828892453732484) (lf 3391829) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 11879702699) (lf 128657491050586) (lf 11879702699) (lf 11879702699)) (lf 8560262142083443769480) (lf 1117020815994978472)) (node (node (lf 118209782161559) (lf 139269) (lf 118209782161559) (lf 118209782161559)) (lf 104465886920854) (lf 132505178579145) (lf 1080995317913600174)) (node (node (lf 6375596059) (lf 17046683655) (lf 6375596059) (lf 6375596059)) (lf 68723839311925) (lf 122610379350171) (lf 2089087)) (node (node (lf 100617059377319) (lf 102266661453876) (lf 100617059377319) (lf 100617059377319)) (lf 869299194305118368) (lf 8265145767599913156766) (lf 3408153))) (node (node (node (lf 1695919) (lf 3277151) (lf 1695919) (lf 1695919)) (node (lf 132503030849709) (lf 131957099724906) (lf 132503030849709) (lf 132503030849709)) (lf 981897982156300482) (lf 130857723322538)) (node (node (lf 101715094462601) (lf 15033171973) (lf 101715094462601) (lf 101715094462601)) (lf 66524279119913) (lf 1540279456911376406) (lf 132507057660081)) (node (node (lf 87045020344130017658339344) (lf 14362001425) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 7084401006900703232156) (lf 68725718605901) (lf 8523817057)) (node (node (lf 8560118009301034123428) (lf 119858981978166) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 4899512387) (lf 1013431976714764496) (lf 3227943))))) (node (node (node (node (node (lf 1597573) (lf 3522857) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 136351656640566) (lf 1400875) (lf 1400875)) (lf 125907571876035) (lf 1013430876934635680)) (node (node (lf 401425) (lf 3359079) (lf 401425) (lf 401425)) (node (lf 132503030833321) (lf 138554572243056) (lf 132503030833321) (lf 132503030833321)) (lf 6241755211) (lf 68727060930667)) (node (node (lf 101715631349897) (lf 15704563818) (lf 101715631349897) (lf 101715631349897)) (lf 106115288719541) (lf 122060287959238) (lf 1085498367919390896)) (node (node (lf 123708011454623) (lf 15033573472) (lf 123708011454623) (lf 123708011454623)) (lf 69823350956091) (lf 8389369885) (lf 8389599345))) (node (node (node (lf 1613957) (lf 3473719) (lf 1613957) (lf 1613957)) (node (lf 1053937981860438178) (lf 119859653066816) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 113812943986883) (lf 6644359207)) (node (node (lf 84672462880915) (lf 3424627) (lf 84672462880915) (lf 84672462880915)) (lf 33538661834789) (lf 8707854109071898132676) (lf 139104396091565)) (node (node (lf 102814874558611) (lf 11275395112) (lf 102814874558611) (lf 102814874558611)) (lf 136902151184553) (lf 8120967257) (lf 8121032761)) (node (node (lf 11476967587) (lf 102264782405656) (lf 11476967587) (lf 11476967587)) (lf 140200686117039) (lf 53332690001999) (lf 3227907))) (node (node (node (lf 237585) (lf 3342661) (lf 237585) (lf 237585)) (node (lf 15906218149) (lf 139651399532616) (lf 15906218149) (lf 15906218149)) (lf 128107668906183) (lf 132506789388489)) (node (node (lf 47830433718291) (lf 3441021) (lf 47830433718291) (lf 47830433718291)) (lf 11437260579666835947542) (lf 16040845519) (lf 8523735119)) (node (node (lf 10805813397) (lf 15033491552) (lf 10805813397) (lf 10805813397)) (lf 104466222637210) (lf 136903761928345) (lf 8255135803)) (node (node (lf 1368103) (lf 109962437656616) (lf 1368103) (lf 1368103)) (lf 106115691421881) (lf 140202833862871) (lf 3326221))) (node (node (node (lf 385031) (lf 3359063) (lf 385031) (lf 385031)) (node (lf 12819226795) (lf 15302656096) (lf 12819226795) (lf 12819226795)) (lf 12175256455500821782594) (lf 59930565173291)) (node (node (lf 7896026205551422750854) (lf 11275378728) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 66524279136309) (lf 8855446076609906966672) (lf 7584211053)) (node (node (lf 10805829783) (lf 11275477032) (lf 10805829783) (lf 10805829783)) (lf 106115557187757) (lf 122060556427418) (lf 140203773386943)) (node (node (lf 31338833174565) (lf 123157382692916) (lf 31338833174565) (lf 31338833174565)) (lf 4765294659) (lf 6510338141) (lf 3244315)))) (node (node (node (node (lf 1335443) (lf 3178801) (lf 1335443) (lf 1335443)) (node (lf 58827831861283) (lf 109963645616186) (lf 58827831861283) (lf 58827831861283)) (lf 8412634141899923931268) (lf 7181459523)) (node (node (lf 1450129) (lf 3506535) (lf 1450129) (lf 1450129)) (node (lf 8855234388183685070992) (lf 139654889193596) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 6241755205) (lf 132507057873125)) (node (node (lf 7969822186296669536392) (lf 16644087928) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115288719529) (lf 122060220711062) (lf 1007667)) (node (node (lf 123708011454617) (lf 15704662122) (lf 123708011454617) (lf 123708011454617)) (lf 69823216705583) (lf 123709890977949) (lf 8389533761))) (node (node (node (lf 319495) (lf 3391803) (lf 319495) (lf 319495)) (node (lf 7315234859) (lf 131954281152576) (lf 7315234859) (lf 7315234859)) (lf 927851487757353094) (lf 1612349146718060582)) (node (node (lf 3556941843) (lf 3252619) (lf 3556941843) (lf 3556941843)) (lf 11363446580124630417428) (lf 6375989319) (lf 9298240007368016167084)) (node (node (lf 120409073901723) (lf 12214919222) (lf 120409073901723) (lf 120409073901723)) (lf 9150449853405299277976) (lf 8120901657) (lf 16712016057)) (node (node (lf 29139809902627) (lf 119856968712216) (lf 29139809902627) (lf 29139809902627)) (lf 140200551866551) (lf 69825364451415) (lf 3416479))) (node (node (node (lf 9887797121271134814212) (lf 3457353) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 4228259887) (lf 128657222615126) (lf 4228259887) (lf 4228259887)) (lf 128107668906181) (lf 136905372803273)) (node (node (lf 47832446984211) (lf 3408255) (lf 47832446984211) (lf 47832446984211)) (lf 105015777091735) (lf 101553901350691461298487312) (lf 132507192090799)) (node (node (lf 14832345237) (lf 15704580202) (lf 14832345237) (lf 14832345237)) (lf 1548349) (lf 52233044189259) (lf 8389500989)) (node (node (lf 3691323431) (lf 15302197288) (lf 3691323431) (lf 3691323431)) (lf 106115691323553) (lf 122610245099727) (lf 3260687))) (node (node (node (lf 1433745) (lf 3490135) (lf 1433745) (lf 1433745)) (node (lf 16040583343) (lf 138553498501216) (lf 16040583343) (lf 16040583343)) (lf 120410282221763) (lf 109412288176133265261609002)) (node (node (lf 84628054252200188107210760) (lf 12482723845) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 31339772715033) (lf 186922882859028) (lf 132507192107217)) (node (node (lf 12819095707) (lf 12215001142) (lf 12819095707) (lf 12819095707)) (lf 139100906021037) (lf 1810525) (lf 140203706269886)) (node (node (lf 89464347826477860678582280) (lf 136351522422836) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 6644392003) (lf 123710025212065) (lf 3244321)))) (node (node (node (node (lf 1089541) (lf 3391797) (lf 1089541) (lf 1089541)) (node (lf 129204361732267) (lf 15302344762) (lf 129204361732267) (lf 129204361732267)) (lf 1630279) (lf 15638241445)) (node (node (lf 1812111379) (lf 3441003) (lf 1812111379) (lf 1812111379)) (lf 3959857203) (lf 14832738507) (lf 130307900350669)) (node (node (lf 32437539397651) (lf 17046741118) (lf 32437539397651) (lf 32437539397651)) (lf 136901614297257) (lf 8120901719) (lf 2040037)) (node (node (lf 2617548835) (lf 16644186232) (lf 2617548835) (lf 2617548835)) (lf 96114251527134608856825886) (lf 139103322218653) (lf 8120967233))) (node (node (node (lf 1368199) (lf 3162431) (lf 1368199) (lf 1368199)) (node (lf 11879686315) (lf 117661166649416) (lf 11879686315) (lf 11879686315)) (lf 57730333745221) (lf 7584161865)) (node (node (lf 3557007381) (lf 3473785) (lf 3557007381) (lf 3557007381)) (lf 12685058197) (lf 14027448519) (lf 1957999)) (node (node (lf 1286173) (lf 12886007872) (lf 1286173) (lf 1286173)) (lf 94905178124558541550665754) (lf 136904298930391) (lf 8389615723)) (node (node (lf 99517413531813) (lf 131951596797976) (lf 99517413531813) (lf 99517413531813)) (lf 140200551833759) (lf 69825364418591) (lf 3547567))) (node (node (node (lf 1417373) (lf 3293515) (lf 1417373) (lf 1417373)) (node (lf 4228243495) (lf 139652339056726) (lf 4228243495) (lf 4228243495)) (lf 7969930299079227113608) (lf 1117024664621449416)) (node (node (lf 118207768879251) (lf 1105925) (lf 118207768879251) (lf 118207768879251)) (lf 104465954168982) (lf 132505178595529) (lf 140203773485231)) (node (node (lf 2214846487) (lf 16644104312) (lf 2214846487) (lf 2214846487)) (lf 33539064504349) (lf 12765696388745191309338) (lf 16980484285)) (node (node (lf 88858040197222780681601030) (lf 138549740404776) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115288670369) (lf 140202699612319) (lf 3277077))) (node (node (node (lf 1695879) (lf 3440987) (lf 1695879) (lf 1695879)) (node (lf 91882494649641645491191824) (lf 16644866168) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 129206509461699) (lf 130307900137643)) (node (node (lf 88520954929289) (lf 14362386518) (lf 88520954929289) (lf 88520954929289)) (lf 35737953542169) (lf 52232641372183) (lf 132507191877809)) (node (node (lf 14966841503) (lf 12886089792) (lf 14966841503) (lf 14966841503)) (lf 139101174472885) (lf 6241869901) (lf 8523849825)) (node (node (lf 101716705222793) (lf 105565330604086) (lf 101716705222793) (lf 101716705222793)) (lf 13624729795) (lf 123709890961569) (lf 3227941)))) (node (node (node (node (lf 565253) (lf 3522869) (lf 565253) (lf 565253)) (node (lf 129204361715875) (lf 138550948364346) (lf 129204361715875) (lf 129204361715875)) (lf 5302198343) (lf 15369543845)) (node (node (lf 3422773267) (lf 3285391) (lf 3422773267) (lf 3422773267)) (lf 3691405347) (lf 15906513101) (lf 139104396091621)) (node (node (lf 10404224882845128286226) (lf 1187975) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136902151184565) (lf 66526426882121) (lf 1876149)) (node (node (lf 3422904355) (lf 17046839422) (lf 3422904355) (lf 3422904355)) (lf 140200686117051) (lf 1135030266232406172) (lf 3162371))) (node (node (node (lf 110512261243017) (lf 3457347) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879686309) (lf 128656283091016) (lf 11879686309) (lf 11879686309)) (lf 114912455614661) (lf 7047028777)) (node (node (lf 702645114753925252) (lf 3219847) (lf 702645114753925252) (lf 702645114753925252)) (lf 31339772698647) (lf 14966972619) (lf 7584210991)) (node (node (lf 10805813403) (lf 14362402902) (lf 10805813403) (lf 10805813403)) (lf 105016045559963) (lf 136903762043033) (lf 8523833435)) (node (node (lf 8412490009117514285188) (lf 98967321215016) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9371806279240076607646) (lf 123710025195727) (lf 3195149))) (node (node (node (lf 253969) (lf 3424597) (lf 253969) (lf 253969)) (node (lf 11879702695) (lf 131956025983066) (lf 11879702695) (lf 11879702695)) (lf 8560262142083443753096) (lf 1925227)) (node (node (lf 118209782145171) (lf 1187845) (lf 118209782145171) (lf 118209782145171)) (lf 1515577) (lf 132506252353741) (lf 9372026984762365821102)) (node (node (lf 4228112407) (lf 17046757502) (lf 4228112407) (lf 4228112407)) (lf 68723839311917) (lf 121510733373595) (lf 8523735135)) (node (node (lf 783718705347707014) (lf 105565196386356) (lf 783718705347707014) (lf 783718705347707014)) (lf 869299194305052832) (lf 9371954918371161129118) (lf 3473689))) (node (node (node (lf 927837191354318982) (lf 3318163) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 106114751783081) (lf 136355146301546) (lf 106114751783081) (lf 106114751783081)) (lf 1053955576194228418) (lf 1071986469458493610)) (node (node (lf 88520954912905) (lf 15033475168) (lf 88520954912905) (lf 88520954912905)) (lf 66524279119897) (lf 12617996333166656798742) (lf 132506789224625)) (node (node (lf 87046201075363972919820304) (lf 14362484822) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 9298010295745849426076) (lf 68725718605853) (lf 8523817025)) (node (node (lf 8560081976655523119240) (lf 123157516910646) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5167947843) (lf 8302034753247350751392) (lf 3309863))))))
set_option maxRecDepth 524288 in
private def p2444534 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22844274b5b8b8a10ac2864b598f6a22e25abc6cb0ed121ae45a886a96ab1f2c27c4b53919a219a5a8c4210c512d3e18d8b1a969b0c6c58a47d391021eb603587ad0fa52d2e1ac83369693221c4668848900f1a8402e47b78f6e201a5a3c6a10e152cde3528b36963f0e9458f47b18f62217a5a2c39905ad2d0e0e382dc968309ac03f4b3f918a205a59ec63b0e552cee2de850896731384329828b0e112cde353805c966b22e43f0c8850fc12cce36086308fcb22f43f24b318a6e1422597c6230e550db61b68346965b1b44595c4d90e0d201645b8adb0c551ece3d9880496531c4c40a88cd11452c9e1b58346964b171c3b646ab8d560172591c8c511852aae1cf8aaa96431ebc4444b1f860e0b5a58ec53509c2181258dc28b07c12c662e9850e962f22cc3d7885d09dd2c5614583e2962711ec2b6481f8f6e207a588c28b04052c3e1bc805c961b1ed44314b0b855e218c584c88510392c1e462885c919723344654b05908622c2581c5d10a1d2c0620f862895ff213c45088b695fb136430147fd915e1ff2416c7b9105921463da885095f7240438b890c95f3109427c84b30c512bde304871295eb16b421284f895e714d42e3860495df2ba440b4aeb86ee0f8a56cc29706b20aaa421c8cd110d12161f4848508ce100c42988bd10852a9e2628aa695af088c3414893919a224a553c26f00fd0cf619e8a690e7a29c45538769067a29a439e8a71128e261c3a18a5915b20ec43b58aa7867a29a439b8a6f0e7a29c45538767128e261c3a18a5915b209a41a2836b14521b4c56b4aa7954e0cf4534873d14e21d0c52c8987128e2bbc5758af18982158a577c33d14d21cf43b68a7095d70ecc1d8807e954f0cf4534873714de1d0c52c8591130e23fc2c9805d06de251c5758345068e08540978aa700fd2bae19e8a690e8629644c3873d14e2251c1cf83b3076228a403f8ad915d52bb6368876895d71cdc537873d14e21da43688ad695d323144594ae781a2033c5524ae5936202d44f34ae3858a18ac56fc82715b722844464ac189821da219ec33d15b629c255fc3b30bb61dc219ecadf14de0cf455f82210446086c4c3894711fe1cfc5608a5908f611e4239801500fe0174098859315c12b6e55f833d0cf208844c3894715b62afc19e86790ed52b7e19e8abf0442088c10d8987128e23fc39a873914e2296423d847908e6005403f805d15be04c41d98151068d2b6e3b483b315b52b861a381770acd2b7e19e8abf0442088c4c3894711fe1cd439c8a7114b211ec56c801515bb04c42b34adb897e01fa569c0cd058d2b460e782c4959302d4562c4fb09da1f2e5688866867b2afc110821b130e251c47f8ac9067a29c439a873f14de2964097812b00fe1a6c02e867b0b22131c2b1433d95922afc110821b130e251c47f833d14de1ce452c812f02562b643e5805d0ac6129433d433d957e2b241a1876b158a2afc19e86750eb52b1655f8ac90686261c4a38ad3158a1f2a569c98711fe051434d867a95932b242b68a590e7e29c43b48947130e0cf4564856d14b21cfc53887cb07660d1a564c33d157e088410d8ac914b21cfc39c8a7114de2b3433d869114d62b6c1cf8ad314512b6e19e8346959b1d9c1a34ac9930e251c47f856b15b229c439a8a6f1592164c02e433d957e08844c3894706822b34538833d14de1ce452c856d15b3175c2ea807e867b2b345388abf067a0dac5148ad515af29ac569c71515a52b56365876a95a71e545364ad18f72216a566cabf0682086c4c388ff0e6a1cfc5378a5906e20174564c5910ad52b0e2c8805c957f2afc1a58947130e2b0c5388ac90f961a0c33e8abf11fe2b1c537873914b211e403f8acb87620d32564cac314e22afc1d9834c958f0dc434d4ac3957e261c47f873514de2b0c1a58ac18e6a29bc1b88ac095871a0434d837106952afe4c3894711fe2b1c0a18abf025e12643e58a710e6a2b04537869b0d01126633e86830492126402e4abf958e050c4c388ff14b22b0c39c8abe958f261c47f8ac90262049c52c83450e722b1c537869b0cf92b264c3894711fe2b2c097812b068a2b1c33e86830d3611e4537807f0e6a2b22565cacb14da296439f873914e229bc1a28ac7073e19f451486910f2a29aa565c8ff128e261c1a2816f158e19f4341849915960054566812b08f2017403f8247159f09ac0d54acd94b21ce438a8a6e9597261c4a3847b08ee296403f873f15930ec45384ac782de261c4a388ff04de01fc36a84c114e21a0439a873f14de2964095869a9587296439c8a6f0e7e29c4340898711fe0cfc0a1836f00ba11b45618ac582e21db2561ca590e7e29c44c3894700fe1b5c33e4ac1930e23fc39a873f14de29641b7847300b91f2e36b86d500fd1efe3e587a5809e1e943df4abf8d3629ba55ec6b90c552aee3d080af0f3f1e7c0004ab988f61a0255bc79514512ad605b8ab38002013c3cf88bd0f792ac646688208d371a7434d805c955f11e4556c5d50ac52aae1b2834695531dd43bd8a6f0e2a29b2553c73d0e8629c452c85d50ed213042b683430ed92a960e981d51547000403587a3117e1f2a550c7cb00d51ec63d888c6953f0fd433d4a9d85f227da54dc9f90a3e27ea54cca9713ee0be44ed4a9785ce0bb44ef4a9594ee18d453a4a9195222a4e293851714952a46529851314d9) (ReplayFast.packedGroup 6 0x1da42938bd9174a1da435b876d074a25bc3ac872b116e22c445088cd111a20843148bbd1193105c061850e902f266c4648beb13261404048808d0ade18143b485350d96205c4bd4beb97d61e1c4cd4bf3864a0f625f5cbe70b1a2faa5dec76d0eb20e0c1cf8bbc97e310845f7c4f90c522fb656d886c97d71e4c4c34be9882e13e2584c421099a10e2431c86316120ab2574c4eb10bb2ba442e4be780a201545d1859c97cb191c38542c3858618ba5d5c2c715ce0b123acc2df17561d644b547cd8f9a01aa5f1c42109f92b16048808f0c662b125f0c77d130d2f7e06184fa97bb0ebc3b54bbd977a25ca029c06f00a61dac1a686cb05ba2f6e0d4822697b31b2c304898e979f1ae45e5c6090c512f2614a82aa97630e0c3b54ba18dc219ea5c8c0b5055d2c860e7862a95d7073c389862b16422292564c8d1104b22d4412488b916a222a280cba30a01230e323898a910f0374188811090cf14bc05a88c30e551d66047808d05be0bb457589768a03140402a80510b3e16f42ce450180e201b4280899f0bc2178c2c68b8513361dcc4cb450180aa0144280859f0b821672280c501130e1d6444387151792265c3c989928f730b7c5d547b590de221441447af90d2231445245eb89f21f2c275450192fe16842b78091011617ac2808b850f6a265c4bb851717222b2445888b30f721ebc433885d09f213ac20b83fb08ae10844bd4ac98f162b244cd4b91811a022c16f83030222258a564c091011e1cac319879513262b16385869f13151ed63ac897f170a265c28b85010b4215bc047808d00aa0144564896317222ec42e08b550b3a1cac5e5896b016a2b1427680cd10c625bc3da83a5103a0f7c1a7836b17420ab25e5c6330122023c046837707c60f7c18d876712ce1c245e74bb180e201b44cf85e30b1a2e3a5c8c517011e023445888b30f721ebc433885d179a13b44b780b512d60c1c58f83e3133e0ddc5c7c77313351d664bf8b85132e145c28085a10ade01c4036805500a2261c2f0859f0f2e25dc564896316aa1d6445888b30f721ebc433885d179a13b44b780b5163e25aa5aac08f011a0b7c1798b8e8eb30244047808d0e5618cc3c989930e121c2c3b3875907bd2b2628b8091011a022c088810b064a0b7c054896709da216c42e87b90f5e219c45984f90e56105c31986431795247e28a84210f432d542764501818625fc2d0856f012202340458b9112d614044cb851709f62b1443380a9016a1ee44b1885b1162044c27582df07f61cac319845f0f4114062b785a1172225ac061897f0a02258c28c8ac88a0325ac046808b00a2238c28080d5063203040894501818625fc048808d011601b448f805511c625bc07382950022028408982df0656259c5d888290f6a21bc27d85010a2a105c4bd845d0c96104c22b4bd7860a2f425eac72b09f62f4e5a988b097a3190c3954bcf8c82264a5e6c0cd09f52f2e22e897a96b321bc5ac872a978f2f1c1564bc98122023c36586910e0d2f1e5a98814978b23244cb4bc391661caa5e0c47f0ad92efe36086288f631ec43a94bbd853a0b1a5ddc4210c592ee6360862a976f0c1c1f14bb5819a2ece1c282c68fb7208446687da9763073c1644baf8e8a0a743894bad863625aa21ac4fd086a03b23d1c8bf0f451efe3df806a9757023c04682f905ce2e3c4bb4ba981620ab25d3c0b509dd2e963cb8976910f221c5d1c71b13152e8614b8972973f1adc3b54b9d8e562e6e45188b08f7b1ef40274b938b42180a443c887130e266c5c987170f12265a5ccc39f07bd2e4e443898713360244047805500a61ad45c989970e5a1c2c3c68992972f02d42764b939336221c464c789130d221e4438b85132d221e4cd8b8d11922e4c048808d0c06266c28885c1130615e444389630a861e8631d897a8f3f1e843cf48c9972602440468603133623242bc89830b822e363b9899e919316842888b8d12fe14e44648962971b144446489630a8625ec4c5871f12d62e3445887b910ce2e5621084f89727266c288805500a215bc2cf85eb170a265c40b897b0a86258c44388c9919225ac5c8c71f13152e3e5c5896e91932e3405a88c3918622e2443c98f13361cdc048808f0c66262c38f896b110e1a14343870b1325221e44380b51192230e58684ec902f18ec4c78737102e262c28887170e3e265c4b5888711861ebc4598b8d811e023439582df05f20b9c3b9897712de267c5c5c3a507c1221e047808d0f1625dc3a98773069e0d644cf83df073e25ca40bc98f0122023c342868713261c2c288898f0122023c038806f0e5a265c4c5871f0c2619244b5870712ce182435b86e305fa1db439588b111661ee43d78887102e18ac31481cf084225bc4bf83a5075e14e44bb897312c60d4c5c4c297170f02d41564b858e2e262a5c1c20b041e15542a98119023a11942318ab290a722f44294b8187ea12542094b4789be2d1a587c37b161d2dfe18782d496fb06342cb860096f71da43b683a9154d2de6252805d0b2e1ad25bbca670a6e29325bac4a108252dce029805501221ad43854b7185f62dbe01d80f096db1424221850e9587164c5614b6b8ea62304451c7b911461c4a5b4c6d109ae1c225b3c3a50ed92d96192818f02212d8e2a1860495d32ba43954b15831e2c525b0c28b07b52d7e38582630e012d760ec8200909f)) (q (ReplayFast.packedGroup 6 0xb1a62dc60914e531663608a7298430e441c787be9773030c16b4b75823a2aca266c4cd0879260e5338a4d0b46296a439c983001a002400588728003100c0008846964f205c162495f852e2ff24adc83d11262e0c33748558f4e21524abc95706020be44df4957938a0bf44ef495392a60bc417e89da92a726fc17389c0929f1d0439f8a128b4b253c2d28a590b5e292a2d2c5a50b5229224a7ca7114ae168c532494b853a0b124a3ca6d0ae629824a1c5d90bb6003249fc4b90986117249dc93b13820c144d2493b85e60bc44d0493782d6064a499c26904da06aa497c223186e19f2495cc370cf5249e03e84bf0d0608f411249238e761cdc50c491d807200d42854913898610c2485c7390e6e2972483c609177123ee534857314b923d61c3838d13ed23c635c866c91d305c409948e391c629d2473c73b0e6a2882472c17501c919063208a76808b022c02248e38d0e29ca470c9af019a27f246dc0df05ad236639c873b1425235e43985731159233602c8132918b280418c89b2847b19ec11e8682802b242c00a48bf91ee22fa45ec8f3117922d647688b4915f244c45748ad91fe22b2455c90f115522a648b88a8914f241c45348a191ea228244fc8e9113d2216472888490ff240c43f487991ce21e243ac8f110e921ce47d887290df0e64593407f91c601fa41dc8e110dd00ce0108032805323640144017802e20ea012c02516e9011601080448083008402040438042010a00cc0830056006203fc8db00fd0036006807e8017002c03f4009801201fa00ac953002922fe49f8014917b24dc00a48b5925e0052457c95b002922b64a380149157255c00a48a992be0052453c94f0029228649d8014913f24ac00a48859246005243fc94b002921e6493801490eb24cc00a487392860052437c91d002901d603a801480e701cc00a40398072005201bc037002900ce0198014805300a400a483b91ae005203bc077002900d601a8014809f20ec027400190760002035c87f00d5215e43f88568f87227c3e147ab913e1eaa3d4c89f0f511fe644f87f88f4f22bc3d347f7915e1fda3ecc8af0fb1202645f8808906f22f441b47d1916a1f42420c8c510e920be462882e907b233443941a3907a068a41ac83d10691f8e41e87e28f8f22143e3483f910a21e2409c88510dd0fc645083f08e2722b438947f391561c4a3e8c8a70e251f3e454871287e320fc1f847c790820fc2151c8130545068e3f981a280d71f4403547c38f9e01aa027c7c7009d1f063e0804e8f571f0c02740018f5600023d4c7a900011e9e3d3800096d71cdc5b54b838e8a2e0a573c02d15cd2a960178aa480a70ebc029486785fe219a5bdc03916f52dce0478b72966718245994c1b86563082242c311180109de043827682fb02140be417f810a05fa0d9c01d0365034e01680d283af00bc0eb4403803e100a01ec01f0909006600c803c899f022426740b9803602e25bac2391835009e0138b74886300e4218442f807210ba208c02708210116019804489c7024427144e78122139a272c09109c902fe01180be8183008c060428f811e0a3a146c08f05190a4e047829295531e045544191811a0642020c0330081010e0198042832702340c94aa780722a9a071c03501c5039601a80e483c300dc0f040e7806a039a206c02708190a460478290838b00940e24195811a06520f1c03703c5077e01b81de8827009c209440f804e103a20ac0270829070e01281c2837f00940df41c1804a07020dec025037930460468c10983b008c60e4b8f892a2e3a5c0c0271701315e2918bcc870305442cf805b0701315601f811098a711e42b14c5189a2115a57bc6030bfa063c2a448a5918a229457b4c4f88f219ea626c18907c5312e26384b90e11312638184bb0e15311e1728ad29133228444c4c45807e044a621c1b90409310633b856a903322d440c4895918a225261fc13f07b930f62058620987705c41a34c3989be180a61bc6930d2a017261ac21b06891f263e4806a986711b433d4c31847a089a5e5c4211795096e12d825905891f16027887f0f8930be2d784f8985b053c2ff45fb8bf61c2a615c703093e1c22614c16b07c1309e0c683de8f471e8c0004845915e2112612c36903120f72611c0a90559308632a8c1f8a8e1cca60ec0a30282030260dc1a70385306601f8108982f06a41a24c158d6e1dc2609c223068930460b2813f0325303e32a8732900f13843844499869a0d140a1849889ef13dc16446af8d46201a356c6ad00b61aba606c29d071a0cda605c0cd0a4213f2604c269044d301e57782aa980b16542cb805c86fb016402d837c9807144c2754c018746036416b4bff85d20a741c282c497fb2314452871295c718245714bfb839e21343144b41806e2d025fcc6d307621daa5fbc28117eb1b4c3844beb876e1db25f0c297052a27d25dec3b70bb61db25d7c95700fd2e960b9850e8f5f2ebc3d78bcc8f9322f43e44b8f87ea11fa562c7130f5e13e2446c2970555217e1d782dc909b2b7c1624759869e1d4a02ac8b510bd01463ac89970e2a1404048808d00a2015442686050b3d21363ac899712fe014402a85370b3d208645a884c8eb325fc3ac899f10422e3a415c6090d822c82410c97f0eb2267c5f3858d17c1205e41e882a8eb32fac4c98be70a02205c2c68ac5130e) (ReplayFast.packedGroup 6 0x217e0018037006a0a5414b88b510be21d26c1c3a51b030c3c16d4d7f8ebe13e26b8cd7105ad240e2a08d2e8007000c4814d7d8ca21cca6bdc16d01c934c63778602922f10842d184f88043032c2d884fa800f1b543b440058b4613ea001c007000a000c38d8717115e22ac0108d5891ff158c263867a8043001c00280030e2e22ac38d88af00421e2c3c48773117a23fc48b83a51a6135e61d28b249aef02d46af4d75862203745a24d7381ba14e459d4d7184d6077a6b7c311031e0f626b6c1df05b935ae05580ec9ad30e943b54197833a065c15547b5858e1ed427e4d6785422ff26b2c3fd15652e4e0bd8b929ac71cdc4524d618a322f326afc57909d9356e3e08d378fee06ca593c1cf164d328e1108682990f09bc1de4acb84422b2a1c4c29505c20e2406882c691e706c4651435b86b6321a20ec5b5083a13e20b5c71b1a6d00860108007000a000c6af88ab11e6001c00280030f1605aa5cbc7430c121fca21ac519016a341c1568815103a2d4c3f0843490c702d428c8863172d1f6e07687db059134be327873299d719243104021800e0014001802102d5243e3bd80148043008448b8007000a000c6af807f8ee622aa011c54519d500866ad802300420e9c1d4807f0b9634bc4878d5f8e2e240a010c0210ed534be0018005000e34ba6aec6250e55356e01087689ab31e1c00a4d2b9a5620a26abc3cd0c01352606884fa91db04bc2b686790699008647680211a9135562108c0a91ef17343b648d7869e1d6a010c007000a000c01088ab07521db400380050006173447f878902d722bc011c71b120500861d48007000a000c3b685a10b9a175c2ed817502d623fc47b8021110a1c5438c88af113e235c68e40218046008419481089aa702d46794d5187521db26a4cd510da635226a2c6391a89354603f86d11a93240c00380050006352400a4d4f873e35361b583449a93001c00280031a92352e38d88ae9a931e1c38b890e9a8f0d941a24d458d7218245754d4384c60a3a6a0c56f09d9123628b84ec827b122c24684ea827704f409d84ec9a7f14f42844d3d864a24da668c18f0c02180c2a18cd09a7717043b64d3983ba0e8416d4d378f1622ba69ac17702e20d22699c5cb15d934c63b5876d0da61b442e6807e9a5f22bc3c488fe9a5b108401d8633016a146440d8815103a213c5a98b0d0fc210f45ca84ed16e2132c2d0856f02f6180a695c813181534a62108bce978f146405a8bc71799349e348867a9a4b10845fd4d23873e1db2690c7750029347e3c680149a3b144c5e687cb18e9346e217850e8d331a6434b805c9a33073c30582c9019e1e9a35ac05900ae1ad268bc4fd1a2b2fb43164d13884218fc01d862d169210f21e2c1cf019a108431f803b181621b443887b30fc6205c0f780ef078a0b2a688c64f08bd343e21184251545343640b87129a1715c463a4d098a322e9a683c519016a218c2774d0589c21172681c3f308613406270860699ff05141a54cfd8a322e5a108c34704760d320cdc2530336084267dc16b032133e61d78344867b0cf43a38a1499ef1cec19e8a1499eb261c0058009115903262b3856d02a2125c02e40c59562228c16382c50c1603140648aa499e70d642bc8c9099e305b40714257858e095c1644cef883213f255ec609157933b6005800d006933ae0c7811299d305341bf4ce782a20dfa672c4df0c0d338e0c78311022533861ef85f90e15337e14483de99bb0a243834aef95de0ab266dc51709f533660cc822b042531de05a80ec89d3063c63b40d3815e13a40694cd7918220f42a94c77862231da66acb0d0fe5334e0c78600970f0bdc5c34cd1896a1392667c44107e6103a3e9c7d30b7133363f6817e999717242e28c8280a3023404880510c051aae35486aa8873100421c45019996023404885010c0d221e0c78539110d332e04680910c091eee018802d09f900663dd80188ab315642a9811d023215dc5594c9f852e0d5c64f4cb7901a026c65b425184a209640f740d381a613ea664c1cf1295331e30681cb0c5533161fa8495081d330e30787a6849f093c0f74cc185f62e1a65fc2fb1752319c3d24cbd897a11fa3e1c7c30ac515d62ba81190aa91fc601d843a8f8705c42b5417d82fa1f0c3f84cbb818603b2266c0310056133449c4cb987ee12f42174cb784260cea65ac1af055d2ea614b8357175132ce1c8838f154132c60b585e098bb0a7462e4caf8926138a4b5c96b00120034005889e995b0c44634415b82b6026c0904879801621e2655c00b115532a605482b0994f1b0453f4ca5911a319c651c1af1565328604d84fa993f02dc1584c9d815e13b264dcadb0f9d12c625884f887ff1f2455087bd07fe1e8a64cc6470e05325e0d48224992b0ca429f848501ba142416b82d90b9e0e8400581de992728d41c28a0a9923218c2764c8f89d60fae1f58bfc87ff0ffc2754c8d8a76117a645c60f0fa1322614b8357190f02dc1564c8582d60f7a641c00d001200da640c03b03dd31fe25f8b8e98fb182c63dc60d154531e617e8c67852e319a585c0b5161631d263bc0dd021931d62948b9698e7130c24285de98e3190c51e4c6f81ba1422636c60f17f931ae0e681cb154531a606e82d698cf0d540d882aa98cb20c443b8b830669318e2898515147531863048bf098bf0e345684c5d871a))) (q (q (ReplayFast.packedGroup 6 0x37d61458c4a9b170a746c54def831e18126e6cdc513de37bc4f98de713e21e2c3c3878913be27b44f38dcd07520e9c699896a9be7194c3854bd585aa0b7416f80c317a937c613e87069b9b37bc4f9876d1b9a1daa6f7cdc513de37b63b98deb9bce27c26f4c28907c5379e38d89e89bcb0a745cd4de382ee180a6f0c03d0eaa33746024ddf807a1c0c380828909be3014587875a9bbb05cc053407180e207de01e81f7008132be25a8cae9bb70c4c6ecc17502ee0b5a6ebc72f07c1375601e85f3031a30dc3834dd383ba2dfa04fc09f023d374629b85069b9f2ff44678764959f00f423d8473025604c402e8acf00e9373626385cd0da625aa6e5c03d0c9e13842a08d2f0bfa0ca419380411b93344422e83f3004d371e327854108a9371638c871713d1370e4ee829d13b5370624b847e97670b845d94dbf8ada158c0a281329b7b141c6ddcbc50a1136d602b859e9b0f02940994bc5807a1db45e287689af700f40048cec9ae316042bc8a589aa7035c06081129a732e042b68563028a12842cf4d2999362f3a689c1dd05a9343e01e82210931340e18b834d0352077a5d5c513158a1c4c2128423102e2eaa679c175128533c61da8c82992f17640034c838dae1daa635c26f0db9311e2ec8c0d8856141a601c7150e2e29e25f8c295019a02d428c82e515a6208c4148b070fc2204c276856f17252f9e01e800b001a00244574bd988622f2622d845d0936104a5e3cb25007a14dc2e385090ed2141c5e2c173154d2dce01f820492df00fc101494384da1b6e01e896e8db300f42ed8943001600246cc8037006a0b722acc7470ab10ba629082e88b370a545b945998db201f436d43c58b3201642cd40d3816a034a174c2e907892efe0188d0e975b0a5c6794ba3805e31aa5ccc63b17e12e3614b8d52970b14846894b7385ca2f1a0bec08502f915d63a3857496ab1d0c6364927898e249a5a0c609177d267e31b8d2893371d046064997861e34e24c9c265192d263e0d38d8693170294678498787f611524bfc03d0016002400688bc92f702946bd497794121c545034973807a2d024b7c00b1905259e3f1886492c706b41fd862092b70c1c1d282d492370e344a548df81be35c2461c581180522061ae885785c22f2201ec98b0e2e00f45d1899a855f02ac15747b9875e0b523acc0110265184e29e845e8b7702d417282ac8a03069c0df446781ba2c7a199c2230cf90af60ed82d48547003c06040958d9602461cf876a807b00f45e2408f852a0b22046c3a516fd022e14a8c46810303946b840719a22340c22e406f838a06aa028c5af172900f65d1899b007a01444cf87730a0215144cb406d8b0a1004275405385da0b2a028c03d1746266c2808545132e01443c3899280a3014c028808f01221c1c309898a80a300f4280854312f6014421080530c6615144cb85110122023404586b717b22fbc31485a11112223c56d8603160e204c45b856f09fa1cac27680c305be02a4084405380a200f42808545132e150c4bd85111746266c048808f011a1c2c38486850d6e1b2c5ec898f084218ec39b8bef0c521684444888f15b6180c5838b23112a358c40988b70ade2f9c275866f0cda13f439584ed0ea6153420083fd033e0ccc2568467012a1ee415e8857054500f65d1899b170a265c3c3899312fe140427985491186258c5d1899b170a265c3b9899f0f1625dc5aa8787132614044bf84f30a9210cc28c8091011e023404588070e161adc3658bd90d0a263c5b9873700a6180c2b78be70a9a2d9c4b780cd00da00f44118869116613f439584170c7a189422c89670592187414a8bad040900f6583889509d619b4256803c80db1cdc5e687af10d225cc59187591731014e5d1899b170a265c3c389930ee6267c047850112fe13cc2a4878b12ee201c365898f0e6e0244385868517b21adc4b1851912360234040806f00da237c03885a10b82261c3b3887307be0d3c3a988c7118221ac41e895b179a13ec2aa897312de030c08a805289671eb444085ba896312cc258497f92fe2e346da8996971b2e8c4cd8051171936e623d856283e70b740f982d6930f01bc03680710b0215e44c385c110e52fc628f8bf09b6f04c42b54b99811e02345cc4db58a6e14026d9c29d193501464bf85c700a136c631e8daf8af2219a6d6cbfd10462b4a65ac299196936ae08981110142039a6d4c45d1a06117a6d3c28b0e0536961bd869a9ae335c416c4da384461a02567c673048e2b3c24c4da196a613e26cfc52117e13676252815100b9366e2958b9c92b71d0c4ad4d9992de002c004800d1169365e145870a9b2b364c519877f151d364e3b9878b14692276027889d0d1936464b1800b001a00244424d8f852a0b841624d8d93c227b44f1863708422fbc35c89ea999333245084d8b8e8e2ff2064c3e709f1000e00180c89997000c6654ced800633b2355c0030d551a6600186989907000c641492f800624ba03ac00300e924ae001892a80e7000c0394035800600d203bc00300ed00de0018036923b000c48e4039800600e2357c0030d5d30160018c048933000c24c4c37800630da5bcc00316f12cde0018b36961f000c5874ac380062b0a02ec00300b91a6e001869a958f000c5634d89828604ca6c3c239044936160a383de81d7032c27d815901d52e4e27d8b9301d5) (ReplayFast.packedGroup 6 0x3c26225849b08293b6624d87069c273b647098a8e9db33b647844f1b94560d744f44f13948a2a0452a8a8713763c4c5044ef19de239f63b98e7c9e27033427f4ef1951e1dec5434e1791c629e2370ce1700263bc478986191e2e3c6c005812f02ee15945c784730446103433e86470dc13c6e1358f19843a06aa78bc3b10766002a789cef11c2e004c2098b810822016c2b18177001625cc10e839b07623c4c32a864f1e2a1c740374f1594f63b64709ce13150d3b663ba8ed89e2705dc00583b107363654788c56b1e0f0cfc3ad4ed79dae3c1a778c6151de13c3e4738741143d3c3613782670cf93c2e2e08ec29de3004c2098b8100b23bc2784ca350f1e2a22783c735151d3bc67788f0582ee05bc2b24ef1801e3bc2781c3b7076a002a780c77514353bfe52b8bbb148d3bf653d8efb8eee299a77cc29716953bde4f189eb133e278270bc6151c2d051e0878111028e030277ac6090c553b6e4f68ba7136d385676d8e149de7113c22085069c2f385c03d8b81001e004c20980591de304cc2b54eef970215aa776ca73149a28f42108b409dd716fc77147358e6a1cf45404ee18baa2bb270bce1700263b84774c64f0c8a1042770c6151dc1365674f8d949dc3385c00984131702104402d849b0ca63b82773ca8b14de1e5c5194ee180fa15ac2b183430b7e17542638ee103560714772c71d1dc73b8c76fcedf15161df45374ee394e22a343c48a8e9dc307841cc8edc9da33b4476fc7730eee29b276ec28d0e0d3b4653887891519385e76887171c2d3b562108a409c2f3b44560801308262e04208805b0936110432a8ed50b7e15ac1a18edd038a1c7476d8e17150d3b7603e8edc9db73b6c544877714d53b760d581e107321c5476e8e159c2a2a1a76eced91db72aa43c68a709db32a243bc8a2e9daf1cd439b8a829da318547684ed59b4616642644ed394a616a45364ed19702158c2b585bf067e1d6c7614ecf8b02299a766ca87151e1dec5454ac18baa2b042b14ecb9702158a764ca8714661e645374ec78f1e1e345144ec59d8a144c28c89b09d8b292c29489ac9d8738745438a8b0f2629ba760c61508253afe24d840c98fb0b7c17382d91b31031606288a3072631f275ecaa5058924ae02e847312553aee0b9816d06993ae60b680a501cd3ade02c805b06fd3ad6293851714e216f452b4eb383760c6c15c4b3d85fe2cf2758c1cd0d8a18aa757c5c90b8a39e60058e789d5b126c25086069a5318246944eab84fe3aa61d083e09d4f21a45e64ea58e362a3a751c6cd0d9e35ea750c7070e02097411b864905193a7e6c98a310ef22a3274ec07900f61b7274dcb050e552d8e2708b629d3306dc15c4b7582322dd274bc5db0bb21b6a74ac0dd0a7214345928769076e2a9a749c0dd1d230c4416d4e8f8da61daa746c3b5076e0032745c5cb0ed13a2613f81fa9d0f14bc29589aa9d0b03841d182dc9d070e641a34e818fc632ec16e4e7f961e1d6a73ec787151139ee13087069cf3002400688a89cef131c0bb826f001539d606f850e9ce728d43ca8a889ce31c243808243051939be0068009001622fa736c79712fd39ae67a8009001639a63c980149a2728943cb8a4a86eb0dd40c942918406080411f829086130c246894b35966a03b2733c23f051d39961d787709c03170c7004e63864a063c086443984be0a3a09ec13d0871398636086091731397e5fc876b0da235ea72ec5790aad396e1ba837300b939662b38563025611cc02e4c3586de30d272bce5713520bb44d24e5786060bcc4fb4cfb8c0e33ec2fe4e558e8a1d0c5094e5381b205e2728c2070cf933264fd8cc91391393e1d488f69c9b1e2c5124e4b8082115a10fc21f001539261e587670c05391e1b4836700b9391614a8d629c870e6416a4e418d9a1b3c0044e3f8c7a273a6d2ca6d0ae2298201ec03d1b49367601e8d9c800700f40014ccb807a332a676c03d19d91aae01e86aa8d3300f434c4c95807a3252497c03d125d24ae01e892a801700f40054009807a0022006c03d00191abe01e86ae980b00f46024499807a126261bc03d186d2de601e8b78966f00f459b4b7b807a2dea587c03d161d2b0e01e8ac2808300f40204043807a010a553c03d154d017601e805c8d3700f434d4ac7807a2b1a71ece3b14f21c5453b4e3b8e361c5c5454e399b8a27bc38f8a769c6f147c5f14e35848a070a719c31518d132ae01e800d19552ebe01e85d50bae2eba718c5a10ed938be3b5894305b938b64218ab11afa38ae38882c89c531804302849d09c9389e5e78adf058d389601e85c7164a1da41d98aa70a0d388e283850f0a7a038a2b4c03d06e20dbc19f805d158611cc2b44879807a003443c4e21898215b458185631c3f05146c34e1d9c3a1e1c3c48a6a9c3b29b43c68a849c371e1c3c58a2e987705dc61d4e198022003c209805b0385385e2ea85bf1c2b2a3c3c08a6e9c271e0c5194e119c222a3c39c8a649c231cd439f8a629c1f1a0433d82690449383601e800b0012003443a4e0b945a1dfc53f4d959b2a2a2a704ca0d0efe28726bec1cf0c7e18b25f6c3271af913fe2108521133e2fb427f4e07897a0fdc23e4e058b1e159a701c01308ee089a700c03d08e601742c781250acd361e0b68d869bff05dc6fec16f0acd37ee095834a92df194c4b74df9807e36aa6fbc2f313b5)) (q (ReplayFast.packedGroup 6 0x17542eb8926867f00240994293870a28aa040c61507763e6c7ba876707e60fd404083c709421054784864f0caa0a4c2cc833f00ae1c542cf8e13073600341a1c5bf09910cfe561805d0b1e3852149c01307620e7c77582930ada05141a1833f00ba092c38c81c097f70a545fd4fa38c8a193c20740818c2a02027bbc26704c2092a7bac3f50d023c3454f83430ada05dc7ba4081878e128420a844f01023e6c1f983bb0ade0fec3198f770b1a2aa41d7839f1f3a2a4438e8dcd153a2ba47bd4f77877602047668f4b873e3df2775c3b10baa0032197ca0105ce27a2040cf9b07ea0eec1e38eeb15860204167c21b0d01020677583bb078e2b0c1b785930b1a128420a865308a2113c7848f9b07e60fd4009876701020e6c66e800d0e3a131c0e0856d06863dda040cfa31cf63d2c1de801300220eb40ca871d01820b3c19780809dd70f1c250841507763e6c1fa83f31e123e8c329844f0ade0fec3198eeb1a72141c6ca83991bde29dc49d8f8515d13dde1258e7b0dea13240064eeb87763e6c1fa83f31e123e8c0bb8eeb1eee00327d1c3b1076600342ea86d109911d9e0bb87669e973d2c1de817302ee14327a5c3ad0a0e173c0058f4a9f3f17447ce8aa70ed13b9e7cf8ee69f4329544f88a09011626ea7cfcf9f14621e445364f9f8f121e2c5144f9d8ba2141a7cdc3c71f3318540134f9782e635ea7cac32d07c53e4e3c48be69cd339a445643bb8c2a0eea3c0cf930f0229ac3c18a288f031e043c28a2e9f2729c4544879914693e464ec89f3198226f27c7c77f0ef628ba7c6c58f00b93e2e5298a430a2a287453f89ef09d6182414b8cd495df1dcc51089bd13e6291c05a82ff15de2cf2764c07b1d913bde77b89ec9f132a045228a55133e2a1a759ce5b1d653e1e1378768879b0f343024f858a5e145c4d64f7b94da2a143cc8a309c37386c7bd4f8394aa28244f88bf113753e063c389b710ce27b27bfca53140e27bc5f889b89efb3de45458f7b950a1e3c5184f799c3628cc3ca8a869eeb131c0064f639a3e2f9a79cc35906a6277a73dc26f1cf53c167828a6f0f0a28ca782c7790eee28a2764c07d077d37f67638ec8924f2f9c7b18bae8ecf01ec0b78b8f0ad90eee1e383fb17023c240138011124e1d9c2b687150c6637f40bb858d15863c1400683bb098e33745544f058b1a09bc1308707155137f60bb858d0ade17442ea800d1d1a0e9c38e8dcd0e2a2a4454e8c5395d229da3b3c3c7094210540138f0917021d9c62981771bfa3ce40064dfd9eee193c7954c53878e2e040138011124e15b23b3c011124e15b40bb87670baa17040068261074e1c1c7638a78924f05140b78132878f18541e346e18f222f9a1e3c6e1078e2e0434083430ad51b861e38f051e1a1b846298177124e00340048f750c96191c00a8dfd0e362f9a6fec17700121e1c6554c53878e3c1478686e11b723dd432586471bfa314c38d8f7898a7314c0044f79915e35644554f759eca3dd42064f05878e1b847824f63801a3d8a577c29715dd3dde130826f0e0e3b327b9ca0105e626ca782cb811e0a3dcc7bb89270ac53dde5c08f329eeb016c7074f7384de19ea7a7cadd1e9e158a7b8c009097e36da7b7c8a9117e229c73088a09edb2a04504882b13ad2fee1718bfa9ed7143c283853f13153da63b98a8114aa39845224f678b7a3b8a7b2c49507ea10327b1c78919e93d8666a84ea9ebf28744f78297066d3d76523851514ad3d6e5418a471512295c21086090d722fba1e3c615078d0ba617489a69eb32894511899f145d3d5e2728602859f042c16781129eab01f41dc4f538d821d927a8c79111593d3e5c783f500ed2b265408a0913e229544dd86c101162b243b24f4d94160b9c4f94f4b8b9e00347a4c00912393d1e08a8ef89e8728ac79ac77914f53cbe05280e49e231b045404ec79d8e28bc3c88a6a919b112c24d84e2878f2e041e38f11119a2e0478286e11e5e3cd47658f4314f6385453c85bf0eea3d1600480149e8700342df8e149e8314945254f3b915e34844544f358dc2233479a8f2f17023c143278411001a158c2df8f379dfa29e279acf2f17023c147658eeb1cf200245f38773195501fe457807f11513cbe5c08f05155a3c760068f15801221fa777c1cf157923361e38b8104de0e6c1d882610ad60cfc3ad88cc953b2a7450382e114612a7654b8a9c919b3c243838f14878f2e047828f09078e3cdc79a83bb1dde3c74466844f1e5e158c2638f3b0e2a2aa679e8aa9150a3cfe3be8a6a9e7b2a24538879315193cee38383c90eb53cd65c08f051e693cde5c08f051e6e3bbc78e88cd0ac63ce62df8eeb0c9e385279bcb811e6b2ab4799c56b119b003400488cd08253cc62108ac49e5b3bac0068009169739e403f8be6878f3c245c086e100f209bc13582610ad63c742288b4b1e5a1c1c38a83c69e5f1d6c1e58606878f196438e875b1c6a0f1c0fd4f2d80f22e042b5875916953c8679087410e7a2862790ca210e8a2a0a3acc75b0e3a0df40a1875908252d2e5c0856b0ac63c845a58f2b94f63ca653c8f278eea29d25a5c92307060ed41d385c11d863b2462d81151b8a285c5f08b4b106a1c4a792c78f1449248e4918a1f0e8a2a02791c29d1a893b367668e7d9cfa2a343ba8a849e4309bc1308f090e0d3c7e2958a3e9e3b104420a80111199) (q (ReplayFast.packedGroup 6 0x7d47608c7f0f8601bc3ad836f06d610447848653038a3c6403e84c71db901be0c98ec118fe15ac09587c30b4207d40ca88850c2a01fc0408ee31b2a16fc2de800b043a0a0c1a2836700ba126c383894300de194c220ca7b1ed229da0fac1950326221430a80810cb2195c2cc844b1d9a1d6c1b7836b1fce1e045c08e410b7e15ac005834103b209c40fa81aa832b22140c98b8f025e065422085d517f2002a220c0811f6106560c98b8f025604bc442800f0c2a01fc04083fb0c66196432b844f08a211047ce8fb10baa1704005821d1f72353c0ca80c119da3ae40858dcd153a3b6c7bd488583263d3c63f8db70f8622ac03a888511523cb43bf875b06d622f2442c1930c2a02047a78c7f1b6e01fc44f856b025601dc03a8033006a1f0c2d085d10b8222fc1dd875b1c5e0d3c1b58411018222d42cd8195089e22127f4c4b9098e1c1a7f3c5630ace1254095805c9d83158c24a8ec09fcb08640d54b498b3622d2584cb0916923e22499c76d0ed6175449986dc9fc734ec7614885821622127dfc21900b92ab6111834c80ff3e6403f844f0c2a104203fc7190e3a01fc5568ee29e33002c78c893304be1c1a556c0810326103c38e8db700fe3f8c5568fbf001608741a283651dcd3f8e45588af0f1222b27a0c71d1d8501fe30a841300b6064c38e8f09082202047a08653174201fc0df81a7068a0d946ca407f83260204207871d1b6e18542098f4108223c245d0807f00b23f8c6808365031e3bac1a280bf0b7e0ae41eb870704d21b8a7f1cba11b2901fe6d1807e9e83185438e8f0917423b3278ccf1900153bce365892a974317042fe440f8c2a2e020c9c40f0e2a18540c9840f0822193c70a8fe3081e1854208864f089e104c02c8b811e12009c0c980811e823bcc7758607031e3f9453d8ba11e1e16847938f3315913f961898fe49e83103c30a84110c9e3d027f2c2d71b0e15aa7f1c719081d3c4e3ba8f129e83064c7094ba19f7a23fc5d04d2d9a5a0d64660419383261c5420741938102103c69d86150826104402c805b0c9e19547a087190eda1dac75b85d71a860f6c1ef832903253d0669d8dfc98c7318c7a08a36881f18542074fe18a0e105c5a04bff839e2ffa584ca55150e29bc5848a449f6f3ce47db89dc9f033e045d34fdf8b7a158a7eeca8d150627645238a0b14ae1824178851f1eff10847bf4fdb8ee63db27bfcf7f0e553f662d08af69f97288454189d914160a740e786091f961f3a7ebc07d03bd3f5637f83e09edf002c0048f6e9fa728845468a83151e27645238f5d13e60a5c17e8fd19ac622cc5e84fcf8db635ec16d4ef38b7a3bca7e6c0a50069324e6498a209f972b6c77f4ed39da62a32720c5c31f9615925a5c6cf1c822d2a750cea10cf93f2e0b286029f930a141ef48ff88f223fa7e3c27b0495087e10f81aa9b0300d401b8d809f8b27cc17c8a349f8711e42df8562971f159c2b585d5171d3f065a88a3a956f2adc5354f85948226dc5028ed5181532963058ca484ab3e1452985191371084e19c833704aa084a7d3c73b1f4d3efe2eb80810ed93ede1ae8a0c9f5f1b2c3b74c3f828630fa7bfc8b715b635f2765c4211af9332650889fb144a0e146644e19972a27e26c2c14d1b0925de1ed83df064a3042493c29d140d103e013840f17021f0a3acc0cf177d103e3ac840e8143028401a4759804e104c5c0805900b615ac099800f1c1d103e20780270e92249c04086331d9638642e085bf0b7a3c845c7856b08223c24227865918b61c746768d6d1b9a181c3ac818f17fa22cc4bb8aaf1f5d25de50e89771efe2a3270cc40f004e3b2c49380810c66195c32c845108262e0402c856b155204cc2d0874907f617542e8833f0e3a33b470c8dcd0eb61d643b5834f04fe09b40fd82df064a3b6c4bb8fb714a53b6e548872b11662c1c76d8fbb8f26299a7dbc59b1371103e4938fb71f76103c7664fbd8cf609a43404aaf85ce0bfc4d2440f804e1704557840f0ac6159c227844b08e617fc0b2813f067e085c02e4fbb924e3b0a690c00917ce002c6908e78974f27c45d389ba842f1b5c10b867c9f6f249c0408fbb1d9933b67db8cec9f77009c7dccf0b1f613ede0ee82d505ba0c547974fb18ee23ec42b14fb58eea28127d9c27f07b53ec62608b8e924f009c4938413170201642b1856b0f8619ec72088e8871728341c589f49f57170c7714fa786b20ce25a5c00b16953ad610f867c9b8729545ca8a449adb2f846e14927924e3c8404086331f4e009c7658411089e112c3298c5b08262e0402c856b1b0e04540b88d6d0b7a181c3ad8759031e1c741a783d305ae3ad47d58a1d140e3dfe1c68f7e9f57254c7d588b31f5f3e143954fab905e285c4cd8a009adb3e9c0138ecb0822113c2098b810ad601644938c5b0ca611042d08f21010218cc6b68eb51f561c747d689ef121a25544ca8a1d13aa29b45038a5317c20b8c1c68baa9f5b1df45334fab9b0e142a75aca21151a27645058eb51f530a741788b9c9adb009c5c0856b08260164474800f02e2361c28585e100fa35b27d3c92714f629dc7d2c77314f13e6e291872a99db002467686db05b93dd6536852913712a5e54b8a9d13b53cce50f838d14113bae227844b0bf9103e662840f0942158a493c081004e1db47478b810bae175479947678da60f1e14187068777) (ReplayFast.packedGroup 6 0x128430a8415082600442278f09170203e469c856d0b1e34f2207c06f0942185420a88cd0caa0fd42098f091702333c07c80811a7215b42c7812f00ba0b3c2cc84c9081e0032466c61500de12842098011082a113c7848b8101f234e42b6858f1a7a020403784a10c2a104c07c8d3919622c942c7805d170215b420a844f1e1215bc1fd8633025e233432c8f7d1c8e37bc14283db04aa0b7c18d8a7710ba3e02466c8cd001a1b4c3b74cb180de128430a841301f234e42c78b810ada004420a844f1e1232c469ec13302ca1812658cecd196201bc250861501f234e42c7805d082a113c784856f01020fec3198d951c8e37bc144825518a70f6c16f8c52998b28c41ae89ee996301bc250861501f210542278ccf0a0d09f613e81de91eb23d46494b8f8b1e17dc66f805c9613272452789fb039e3bd255bc58d092929c62fc83de926f0a2472383df07b6063c19648e99dea18bc2108a3e919b1b443b7489f8c1218b2398c039006a1432396c2891c8e092a07cc06f094203e41fa80810e5a34ec30a84150caa1c542cf8dfd00ae052c0a88b088e5b01bc25080f907ea020424a858d0b1e17bc709805d0c2a104c204827b1bad125638a8e1487eb1914327841484f3391c1a44193941e271c4fc8bff144503e607c806f07ea16342c98ac303261284040871b0cb209e45368a850f3228c4142873084f31cb479e85d50bae003413c84950e632c3c1ef8d3d07b51cb63bd8f3e8dbf3dec24acab70f2e11063c98a2e84fb099424a40f980de0fd42c685931586064c1f984a10102110439686df04fa1e1438d80f9089e105207ccb0f07be0f6c49b80f90a151cb6220806f07ea163456184a101021e14587828907be3fa4658444180de0fd42c68ac3032617542eb88cd001a1b4c6f843f588820fd40c94441910a170403784a10bde064c2e180810c2a36542208e5b0e410fd677185d7113d07061ef878483273e64037c06f07ea064c38a85630e5a01bc1fa807f0326004404081c10e6234ec5c785d711d2362402b813f0c2a29c432a8dfd16130f7c6a1876a94e32e3c474805908291cc60e0872d00de064c0408e1507ea004430a8f091c2615ac4748a71027e1cc430346df8b9e174c0064451898e1b7a204c5bf0b8600320e0c72d00de0fd403f819301020fec319856b0f8604ac2288e151bfa17542e8800d081233140e0865518c62c246dbca670f1a29d268fcf591459070620480130381114603783f50ad604ac3e1872d0b4201fc0c98011010218cc69d85bf0b7a0034709840f0caa0c9c13f845107c20f6c0c7834f1b8a23944cb8f1319d9103e7098409002633140e0c1c1081e101432d4ced94a228142cd89b6998b0d9418f8619868a09741ed44098c321024207ce47081e0172396c72d0326193c322806f07ea004420a805911d215aa609c28307bd29c661f88e88e5b064c38a872c8f073c145478a710f2228d2396c1930c8a01bc1fa87c30f0629ec0c986450e5a3bec53c47838baa2fe4006472d83261c5403783f50b8616fc0068fbd0b7a02040c98d3b0c9e19142d086330e5a304c53d8c5b12662a04522878314a9304e2f985a10506063c38386b718b6304a4d6cc7f146e14b44d64c7f8a2a14644d54c13947a29346cf89b2959728f429689b28e5b1914784872d0c0d24ce3bc8a2a832701bc1fa81930ac51e06145830f07b1064e03783f50022064c3c0856b0f8636243ad48ff9ed229fc5218a530c121e0e36088bc8f0322140c9806f07ea0044040856b0f8623a46c4889f027e3b8c2208d9485270a4c50b44418b7e0f7c141800c832701bc1fa80810ad61f0c095807f03261854784875b06de0dac02e84050f02110445f8a8d150a1e0c51848bf9f1e39ca220c7850c66316c220865c8f0b22fc5468a310f0a29b245fc8bf0efe1df451448bf94e21e5c51a44418b4216fc2de800d05021c1c35b84411486294c45ec4210a2a2fba220c4411c161dfc5118e6114491e062ea800d1d1e195c202805d06de1d6a220ca471732295a0c9c06f07ea01fc2b5812b0f861e0444f8ee30b7a004c2d08193080a11020c9c8851e5a36541418193010222a672383448f03227c009861908121e0402e489f910a17542e0800d1dce23343b347819b2a3cb4723840e892b097c125441186ce103e10a8fc683eb14ac51d419585da0bc44e24193842a09a476c805c80ff1f0c47f8fbd001901be040806f0e2a01fc2b184951f461db470a8eeb0c2a331203fc19300de1c5403f8081032a31fc6db87c3081e34ec2ea81f5001608745fc8411068907d645788ad0f1a07d2207c06f0e2a103c30a8f2a8ac33c9c53d44519eba3d6a207cee900dd07d62078014832b02040c9845103ea34ec0ca876b115a22bc3658d1e83eb01bc77481f4882318544998245082219540e2440f8c8a21fa0fac081032611442078db71e7501be0c9808100de07d42b08ec1110a1c6c3c048859e163b322b0c75b1fc63b320facec10102064c037856103ea1e065c0844a83eb02040c9806f0ac21c6c0fa844b1b2a1254723456198261d6c2b08add115622bc3b98faf1151158660985611b6e1f0c45588af00ea1e2479685c1115915862b0834688a3368c2b08aac889715ac1a0868083eb23fc0c986cb0b8219f4466821b12560da475041958bae04c45658f7080df064c03f8615110a))))) (q (q (q (ReplayFast.packedGroup 6 0x13241c187630ec20f1c529851509160b7c17d89b9031e0f841ee828305120dfc5c781430b86394a245c421052e0d644ca8955121a368442d881510920ab464480af158a04f465243c7870627bc14b89d5132a2554486868f099216f46b980ab1372206c40e803b05f6213c56d87e1198e122c31781c70a5a10f42658e8505ba2e3c75183c6899f1eb442c84ce8917105c20f841b0a0e143c6598511018635ac3d1443b943a3b8c2f289ef052e2a2c1ac89d512aa243478784c90a9a281c0e7838d05c6252c4118827104a2cfc4178adb11a22b641568f5f066a06bc04b8207157219f435b8b4b0c5e1d940a98421083e106c2dc87a910f90e3e21088211032015414b8359132a255448682ad1912145409e80af194a1f42055cd73198226e2035c19b1e1e03e434784c90cbe191c32486e50c663b8c6e6877d0efe1dcc48889591332287c4eb8a45052e0bf4295872b116622dc4588b3f105e2b6c5588b5318ce334c0558a5500d61d7c6e1406b88422d4c6d08cc716a22f8c31787630b6e16d430581cd00d632dc5d140ab85fa1cac4598b3f18ce29144cc8959122216f46b989bb175202ac35b86c70d9219ec3f5847b1972054c2878e75195502ae01d84f305fa1cac45c87e11162232c45b8adb109e26644ac89110a9a02ac3b2838f02b21f4c20f84ab087905660b08158871f09340e68be70c5e038420b8b1881570bf439588b715b6331c4598b3f175200ec63388b90fc2213c1c783910fd6107c21d843d0c52122c3058cbf0f821e9c3f680ab02fe03c23f5c03b05fa1cac45c87e1116e1ecc3d6806b0f92216440887eb17f609dc0bf841b03de2dc40558ba299a728247998ad0999f0d6414b83349963183468c4cab9d6a00d2629c2fd060a268a127c1cd049d03e638f80f882b305640774bfb860a00ec39588b7109e133e21d843d0916133a593c1c705a92bbe2db8764909b270c17889f481f3066c32486470c66213477180f9151a28845478a4713e63f4c1ac852b1ae62bba07cc92301f22a2c50f8a8113ae29144f882970c120bf42958b9b17a103e63b98a7f13aa290c4f78a1d0d820a5c6b187dd111203e45e5841714a616f46b985070a1e26e428880c3007602d417d80ec909b35b44268a8d151e2a0c4ec8a471e9a14ac7e8484d9ada21344a98fdb0ee622444eb8a091e662c9a426cd6d14fe27544f78a07143a0b8c41581cf071a21320cdc19b1d9923fe7238e828337066c34786490c8e1a8c35086af025636547238bfb1d0616843198ee30b7a23fc7ee4bfb8256159c5cccb811dc52b76369828304e124de522842114a90eb6368870687570eb41d5800a83371c6c0cd8ecc925710a41fc48ed8ace158c095846f00b9185e0988add04220d1c2b68b8102a2125c2cf40038422000a2a5cb810431114e1b38c171fc9000e00183468433180c22986008337066c2648ab7043239e47d584c9156e39e4097854b11da159c1a3821102a224aa2a5c39d1b29086610c819b09922adc7d5800b1e5908660cd86470c92185c38f84c9156e2e3c097854b0ace15b42398ee31b2a2e041ce82188a97132455b8b8f025e15b465c854b174a24da5c7c0091955185e38f819b156e132432386491dc636543b98dcd13ae29145f382fd025e0e740c38179018614ac5e886171162036c5a98e3714a92e062c58f8c966b14e46f7454b89922adc396812f0ada32e4283850f01b6152a55bcf0d11992a7e65c850e926f2334396812f11da3814108892a919b1b3c687472d801a35ec68d44c988f21b3433d419b8c8e1924319819b0b4213245418a8d13b218247718d950b7e16f42e18e790506291c52b84210a3e2e545cc886d10261adc4278adb11721c1c77f872b099607ac21e467187323a4230ac39b18251326264819b0b42191c31988fe89933d9c0cd44758d822fba207c47500190fd602d8db483eb149c0fa419b9dc6191c324863307ea36540cd8af709be159c095840f00b9066e6ca83f51dae191c32483310c663f7c26484611972143c28380c30a221c7c6e6819b151a276452386151379066e30b890d12aa27545218a8b14fe26e4360860905f600ec05a80ed0fba1f7c583889515b619b433880f9120e331c3a6868b0336106c64e87a71015185e3b989d7148a26ec30ac2fd00762cf405a8b34899314e466943f58c8e1924319858b0b1e01746ca83f5081f1c7c6ca821907060e647ee88ff0ebe103c4f7844f8ee627c2207c40f0ee6254c54089d7148a282452a8609052a3492207c9d5148629fc5298a070c1210845fd42198512391c49b83df1ade061c10883451e5e086411c827d05b90fd638f858b0b1e0174323864907ea141c65c81c10c2e1cb21fac58b0b1e01741448e47171e17dc29c83991f2907062b681310432085401c842d010103e65a08a7e81030034097856c80df03e4040876d081e070403784a107ea2ada0e0c0f901021db430a8b8100de128420980f9081e15b42c6859315860044040844f026605940e086590f0a2c3c7e441c18c2a2e0403784a1082603e4207856d0022164c227813302ca01e403d858d158602042648a9f15721bd411d81c089933c243718cdd0f09113e30a806f094203e42078ac306de163420a844f199e15bc04083fb0c66141c1a28a91046e314c3c2440f8c2a03e4040840f1a7634e2207c40f00de) (ReplayFast.packedGroup 6 0x326c6be4f558c9229da7a7ca8b14fe2874491806b1c363b0c5428b67140e0a7478c8f4f1a8a275278ccf190ed13d3e529829d0c6634a42108a430c9a29da79fce2118d5387e2b18e1f0ad93cf606682ef0591215664e88549e670e9c1d48b8e9e5f130423f4bff945a280c5ff89d09e5b1da42c68563098231ac3b6421980f63d520b2c58d04321da436a86d702ca159a78cce2118d62c9211ec6d508f208f45c08562989f1b546274f13970238042b14e21898a3882478c60911e1375e53e8dd7140908f623c823c83e73f3c06c81f29e1705a40b981109e0b35b46b14eff863606d415c4e539ca62812779c3a707522f9a775c28507b13ba650f8a09053a228a76eca5519fa27c276dce490ed53b6636983a70edd3b0669c876d076e2e3a69cc3b50ed9138e5ff8adf1af90cfe1d9861700e50896365868f1a72138c33e8eb51d4233743b3822482cb059409f833e9baf18246f246ed8dda2bdc2b184df09b2375a376cb810b1e162c3518289165a1bb2667c73b199d0afe15f862c9d471d147294e918d223c32744cc3709913a165ff8a069c930edc1da8ee1171d17c63a285f08d271704349858d161e1da43b684df1c9139d61d38e8e9ce71db46f8c769075237c2729c29d17f9392e28b8a549c8332ac4bc4e15875e397c7174dfb875e1db26eac5d11bf63752705cd1914790b0631682c1114538162c6837c9bf7334c07c8ee10eda1b4c7cb4d19972a2932561cac30d4e34626f8c6d31bbb002c78e4bc180f601f436883b90edd1bb619f800d17810df677087690eda1bb4369875b0e3a0df42b18dff1baf103c23f4dd58ba2334c770876d0da636043964db59dc236d26e1c3b50ed536ee2888a911f3a17446dd4db58ed21db436983b717cd36062e8817302de36042b64d89939e28ac5ff8a009b0303e454f4d7f8b82163c6b7c18d0c0534f619283e089c72d5c2ea84e29a73016402d8ef29a332b0c2c8828709c61c1a03fc47b00fd2b761d38adc99a717443b44ca58752175c3b74ac781ae00d2035c06b14f601be037806b14ea1dec53b487b8d36164c563887a93bb277417f89a6988309940d481e292bf1d044af487b825631046fd41d983b23a222c4c04f10f61622642c58b09b617f2633ca510eea2952037c06b14f601ac0378a76980f05dc6424bd58cda1be63e888968d2716343ad86f90d262cda5bfcdfb02562d2613383468d27163463345f1852e228a2a5c2830d9e3752253c8170595112e41182c480df1df4035806f14cd102634884c9194a1d6c2b587c308963ef41bd833e80df334c2a585a11a3201ac319871d0b7a16fc2e18d6f1b9a1a4c204834f06d62c3c3ab84df00de129c2378d7f0be219747b7828b1cf61c1c4a18b7f1ada2d240c783d300862abc0fd81ad180e1caa5a4c28b19ca0f8419285488be316f426f806f094e11bc48985c30b7e168432985f119ca150c6bf84df00de129c237806b0c662d243838d3d07c2250c69c8bd514992d261a7828307920f44004800b1b2239bc7e78b488be317c40c78e4a9aff144412a818f19c9102668c8cd31ade1a4c2a585bd0e3a01ac319875b0df61be459b818d0c0e0f8c1ef851105be1cac45888cb081234e432e8b4b0a9134e63298543065910261c185c30b7e16841cc83a11e421024004800b0eca1b0445346938d261a4473f454b80d61df42a58a66994b1a442398e7e8a97334c68c806b1ade159c2b18d731a72316c2a58ca519721d6c1b58b0f06f6361c26f850f15ed152e6b98d390ace1c74319865309c208642a585fd031e061c35285110a6a1d6c797836b07a60f2c79082d71ada254c5ce4d738d4e0de43ad4d6f80d635ae3bf8a2a994b1be46528b369a731a4c348805d1a721d6a69ec4df00de129c3838e7b08d61b8a69cc1430acd34960068cf49a37391c1cd83de9a3301ac3be87731a3216345334d1980d629e2687c31b036e07ea669c06b1f49236e18782bd11b6360265bca15052e279a655c089010625f4210843c9043391c4104ca985160c6c72d83da8d27137c3494ca59702319e301813f0acd2fee2648be380161b3c75a4b4b864a2c660c783e2957311ec11e488b8c2e3774004487d825615b243cc12b0acd1b1e36384250c512166004887890430d1c1a2812b10b11a4e349806f1041152e02e818d0a95216610d805c90431a4c239858b094d2066018802f0c59140611c85009023063c5b147eb86d61d6a3d6c4e10a6a17f23b0c29517f916e64e78b211401122e21480388877137c02e43c78a56283a1c7c30106062682161c6c1143101ae38d806b1d99079e06a80348337182c31440f98a1e111c28440ab8a3e10841618be280d7066c035871f151e288439d8647148e19244ec8a8d12ba24544ce863313e60a5c1ac82fd0a561cac4598b07167e0ab464480af17fa01b4652406b8e3e066c78780f90d1e191c32480450c6601ac54589d5148627bc50e83591dc60a5c6ca843b078e02ac52984210a2a122c40c886b11160e3c17d89b9031e35fc16f842117c618bc06181e719520422245c9ef143a0a5c264883111a23d7c19a8115040e19f435b86f30d9e1d945c785a10746061c0bc860501b21522055c9ef143a0a5c52189d50b7a35cc05589b9102a207401d82fb0a5a20b43f08f5f016a0454076856d01862a7a1e3c9ef143a2a2c1ac89d50d1e)) (q (ReplayFast.packedGroup 6 0x35640c98db514f2059432a8d6d142e1cec53a89cf1402351467a8a729b6b29e40c98d67094e35b46ac81650c6629d450b8a3d140227a4526873b08420d646948a73047a28ac1708dfd1a7608643b486d7077205a471485451366033421a4db38f22299a6c0c78d1495359e6ac819316ce29e4652cca514e9356653c81930ac134b676e89ba9a27002c7a24bc58eda23a43b48d81192e09bc39640f98a7603e45e2850699eb08f4652c78f14552ffe3ba8a7a97731e3c5114ac388e6162c2b1423d8eda1da41d383a90daa37720c9c1650c8a064c5ab8a7b02ca191411e8a78894f1c640b2423d82ca191411e87791456059432786570ca2191451e8a17139e29342538719158627a44d982971a59129e3278645147a29342108651139e2804584838d039e129c4d94b3b95862c22253cc0b019a0bbc2538870964f204c3f94b098c9e19440228329031e151408886051b5605cc7ea4ac38626193c3288045031e151408881130c0203542c780c0847b05943228efa832705943228a7902ca191411e81931df927d65238777147508f60b28645047a064c161cf4314f1038e00880e2847b064c0b286510c8a193c31986570586293411e8a3d0626108462d8515177222b65938d16858718cc0b2864f0c8a19440c98657115a0b0c52646578a6e2cec2838cb91c3d0b0e11e83a10746377211ec4f318b6248c7e582c3047a271c51f8a0f13f236cc415423d96a2222411e8bfc8587195c16186c1084227447ac8a02915b059432288ad149a14dc59d8507097a387a4d3c2971b8922b60c981650c8a193c31984f318b629ec50b8eed1112257c6e24657947e1b0452342e998b229ea0cac58b08d6158a0c9c2e902ca1da4369876d1dc2375432886450c9e18cc0ca81931b6a3c8c1db8f031d1a00247a841938d6e293462d8923032608f611e8a1685d305943b486d31dc237543b68645032a0ba41db8f031d1a3c52174c6450de61b4c35b8c5b124619443278633077205a43028545149a064c11e89c3141e27d41748a0c847b0a7450041938f9e1c4c56d881716a2064a0cac3a91bb905960358195047a2d5c22081650cad11065ab8441150a29b43cc8a31109b1da43b686d51e6511065ab89a708821da43b686d70daa0ea40058009001a39a211fc23f048a0f7a11ec06b109a3b0c7be8195047a22b454bcf331fc522b60358195109a3b0c11e8f7d1fc621761d383a91de6002c004800d1ab121360ca8b5700d51a4e3b78ee71db23294779800b001200344568789171d0df628b885d091906560ca837d0d261c6c32c4693952e191c53b8195152e191c62d806b0d263754548837d0c662134561871d12ae35b43958b09142a1e5c5064b0991622ac44598bff0e8a2ff2561ced90e3a2bb43b6895307521cac6cc800b001200347068de50e8a229a54bc19506fa1c6c32e437d832a01ac1be86530c9a29dc79688ee934f1e543cb8a6a8883110451448ef9f7629d21bec19506fa195e38d865691d31da479f876c86fb192453b806b032a1a4c0fa837d109b34e47918aed0eda1e5c1db8e8d19e90df603581950d263754324884d1a2601ac0ca86930c92316c319837d17822b0c38e86b7152e1cac45b8adb1f822d443cb8a22909b2bb473946938d2638121e3ca550f12292a15fca090f1227fa0cac06b1d82375c7c08f191baa18cc15f864718b623a43c587891246065454889cd1ede3ea44ff419598b60f1c50c8a4f032a280a1e3cc5b109a28444fd8a25053a20445cd83c6909b316c58488ef12e2270c42689f5141a073c28b88110e56269c45988b7116203345fe8d6715b62ac45a98cdb1a2e0a7c75882cb02c62efa584cc5b140206566f283c71022065454dc5170e550f1e49d82550e550afe760863300d6375c6ea8f811e3223a43c48923078e29a450a8a4b057e27fa474c923143e2a047258a0913ae18247d443c79d821e2c0358dd71f023c6432e8dd50c660f1c5278f1f1406274451682f1039e1bb439586b7116e2b6c47443c780d63b046eb8f811e3237543198609153628444e1884d141e0f1c7bf89f495373b043c5806b1bae3e0478c8dd5124618cc54d8a25057e27da54dc5e500d63b046eb8f811e3219746ea86e5124618cc37686b70e3e254c6b68a9b146e2c242958e9a95370afc54d896d125a27e47c689c08ddb3b6465286ec9f1b108430487cf1146358c562884f15b622c44348eb10c5a1cac57c8e3703d6058426742bf8c120a7428b87cf1146358c56d88b110d21cac17882bf138d3e066da878b1e453dc63c48a689edf287c7b4c78914293c666eb86491e3229e2791cb671a721db477083b712fd3c66760878b1bae19245158dd700d619247708e729bf3137c2c58af6857f108415f8e369baf3b04491806b0c663b0c7be8f1916ce3d747a78f671bf2375c3c38a091e46275a6ebca51140a375c4e9851705e21caa7b3ca1b0f0e287a7a7ca7d0f0e2a026fcc6330c123d3c7b387871c96282477488b10e560b7c1798df913753d9e5288a051ca6145c459872b05be0bcc4db8df98a86063c6fc4f5d9d3a32927a7c6091e9e1e1c52a8a09148a0a742108d289e9f29445028e531daa145c4348889116613f415f872a9d83248c53f8ec11e9d3d6e17189ee9d833d544ea860914ee01ac6ea8a53143a191c52184211dc23b045038f59853a) (q (ReplayFast.packedGroup 6 0x16ec4dc818f0dce18042888543148636d431b8ac88dcf15bc5c087530dce1bac0c98b2114862754376c28503721e62349c071143a0a5c529873b17fa21a438988351146205442d835914ee1fe41ad80f90d261a3c5ab8a8d0dda1e744dc8811148636d4462c7630ace04546ac479d816a34244b182b08ddb2d5c546868f0992287414b8bfd10d21f3c56d88a310b62654486856f170233f414489b90e06204435b86cf14862e3c2108515083a054c31884eb193a12141fe8aa5140d1a4e1ad87f900e2287414b8a530e762ff443487d1112e1c4c41a88a3102a216c53b8955132a243453f8693151a1b04376879d1372063c40886010c06290c6fc851109b210846da841d09fa1d8c2db8d59199e045404d820f041a15943e6847f07ca1e9a3cec3590e760a5c05a8cfd19820ac43a685850b0e19bc115820f1ab51bb61ad87f900e2294c07c82a50ade163c5c08cfd0d5e0a244dc8c490e06063c40886e31f1609bc1fd83df048a1882349c35b0ff21b940388a1d052e294c39d87cf15b6228c40a885b06b229dc1e085e512aa2434152875d118a281c2dd89b90d2620442b78a431f161bb4210851507fa1adc3ce8631193a234c0e987a28d27063c4628a0714a61a4c3018a430dda12ec37b84211e660f846be832513a91fe63fc80711ba92ece2a181850c011fe603887f90c1229fc6ca8ba196ae3df2405c40b00b9056e3f3880b02b6084a42bc7bd0f821e7c3fb80af055a0ac417a81b28ff301c450e829715161cec3898835102e228c40a8a3106a215346ca8f7d118a281c54e8e85070a215c5d98d8f03a6333c6ac822b03661fe464487e902b52b265fe8869084213f40b087cf15b62be40c9862d04b212ca349c4e10a862e821adc07106b629dc349871b1d851a4e53b871b14ee182453f84c91dc61b2c349435b80e22a4450e80f906b62b243728dd79baa3b0a564ca53150a2b246eac71b14ed160e05b858309d92b26536829715163b8c39d83590b023b644518f6116ce216c460881507f6281c67e875313721a145648ad9035a188453b4ac985be0b8c4ea828b18922e3c799818307c10ffe05b84ec86b70a941ff8071143a1e145188a9114da2d5c1ad47358e6a2b22055c63b015507ce18481f298fb1a3c7504c659af631f246fc00f11bd18e631c8eee858f0b1c06880cf1d79222e3a18c64844b132411243218262222a0f9c32103e504f628a813c98fb1b6c63e4d218e3a379a584cb09079918661cd861895d3145c5744acf801a348233bc677159d1b662ec86d890f3073c716485d90ba3de22c9c59310f12f462958bd09b9318247584b3d8a662cf26e3c7391cb92ece14a8bb29b6b14545ca4d0f850a343a6cec2971f4d356639d8ef89aaf0c3c75544e98a7213a2695c5c71d29245e28d89169a5313846e34cb585fa32d247ac33111e92ffe2e08768953b0a9454e4bb58b8e3aba5b9c07d1c052a7e3ae8f0e931f09246ce49879dc23ccc3b64799864a2dca2d3c79915090ffe0388f7a87131b140ea8ef486b701c44f78a7f0c121d1414b8a530fa220c45fe88230be2205442d8351132a255448688c5153a281c1ad83850712363c5d98bab019e0cd40ea81d30b4e179c10583fe918b39243b644c98d1e1322038c71500e11ed615685f1102901c638b80708caf1da43b68ee10da614ea21ac417130d0cae2a2830c863f15141918732861b0cac399423d9f7a263c340407194f22a7c07c8071047a0c3418f8656861b08f454f8071178e384a11ec071153e03e4186831f047a2d9c2b0423d949a28f42108a750c6e285c39d8a01053a2ffc694823d14e50c7e53a831f17fd0f362a283290e650c7e2a0873306520c9c0208d3b16f635441d38d57079a116c26a800d004d0c360388ca485d70a741758bb480e32a7c3da82df00e20c4c6e5831f0652195c6b68a17140229344f489b3147a03341ac843480e31ed454f80f900e214dc284865709c2356430285fd0296059c0c84071942e1ed4038830d1e721cec18b82bb145623144f489cf052e330440a8db5114501c60388a1689c71b4c70640718e762a7c3da82df01f228ac5008a4d070a0a746958071065635644e78a3d0842138c6dac77918b62d5c53d407185be293469589b30a320334569882310522ff44098c5b09fa2d5c2108071147934ae2a08545147a26cc2108d2b15a535662708b630bfa041c6e4407189c218142fe814b1702064403d807900e21c2c38486950dc51ed650b8a9f01f21ccc2a28541008617943da8d590e3237142fd8359052e1cec2888b77136628f453d89cf08420bec6608863102a15bc4168da10ace1d8c7a345fb8516080c10281a51c6a070c1f182470bf5356669d8ee11be11ed654f80f91ab21ccc2a285410a2217945158b77140226cc51e80cd053a0a4c17584210f6935667a18d3b16ae1da477083b5076e02fa54fcc031ab236da29dc53b0e5a05bc0b98a9f0ad9359e3c88a2a9ab335643b486d316ae3b843b68c03017e0ea40a0cdb3145502fe004800d1b7e3cbc02c84970266159a051c0a3028202fa6acca6714f61c8c3bb8e3c99eb127467a859e893b129424e4cf582a2052c1f1449d893a1c2a64dc77714412f163bb8a7a82cb28f431f89ce81f3059438a81650e2e03e2253c6090327326c5a840f9832605946ac84a701f22f12253c4a71ace) (ReplayFast.packedGroup 6 0x20224ac2d71a060b721fac715092a1e0a1c0c47910fa3a22190c079025e159c2b6849707020fd42cf834b029e0c84403847f0026089a403c47b044601ca24ac7150e4605f45fc8c031dc2201c2eb8494900f2fe43b683b312fe1e4469247ff87c609841ee47d99f6a28223acc0d10eb11e162a28daa87231cec3a08a8e82fb01340be89ef1dca0e440be804d13de1c747618745930e3b845d78f331d1d1b1e102820104be078a1c8c17d009a27bc38e8ee6844b22246be417d809a3712069c29d164e2f32037c3b51d1d0136026835b143a05f42e185bf0b822e3c546806f044a034c3048a7714fe1c6c44281e985061a3c367870281a71704546874100de0a5c52987d1112e231c6ea85c1151a170c2df8b8f0b422a2c442835912be21a46da8a43052e1d044518815119e22241268955132a243414184e1100e1c2c35b86cf0d0a1d9453f87530cde0e341c885850b0e082c10787c50f8230843ff87d9084a1b1c0698631056207a40eb422586b601340be85c114ee1c6c6ca417d86b601340be860914ee29fc3a28225151a1c6c76f422594ee175c5d7871b1d861b5c141868f193208923a2c35b0b4f29dc38d8ee682fb0d6c5488a6d143a01342d3817d151a3b7c2f4c7491c7905f66ea8baf049a0f0414b8a5312aa168454583590e7616043e887f3158a221444188c7161a204c21286d30ea6160c67e84fb1db61a14503876701a2132c0be85e88b4f0d6c5368a53143a28c402687850f222a2c2d38baf14620a5c4aa8995121a16843698edb140e2a741c28bab0e8a29fc1c3ce911d1d0d6e026835b070e2074435c717142d20762e085bf0b86168445687150e221fe44b188d3054a21ac38b8043054a29e45268a3d13660d646da8869167e330440e89ce92c70a942b088d38e2e3ca2462c327181d22b638a85c10ff21c5c4998a78861b19441864387809a0d6c2e085bf0b8616841c38a21118a1c547068a11054a2a7c4698a0f084214545628d6d06260e8416b82d501860774456863f1385234e50f82a50ac23c02462ca210e2a22ae5068779143d0e1e38a8386914315046804387809a0d6c1c38e3c8ac321ac32788a0870f170c2df85c10b420e1c14b873b118a258c3f988131b6a15844698a408ac31cec14b83590a8222ac325856091570f34455873292c7295c3ba8a5091a71dd452348ab854a0c9c1898ced0eea22aa462c73b054a0e1c14b886b11a6191432788c51499234e39d82971142231438b8a4c918b31fc3f988130e2e382a455cb291f2122862a084e117da226e0208da890d70f340c783290a8a1bac32880451b56044c08880d51af6030414183a11b09207632885fb864e17ec5f64387870e295c512877914a90e1e709881d14662a3c53c8741070e257c43488cf1b6a1d9452286b71e22138463e481d8ff21de438b8a2a8ff31c5c53d46e18c9e13845af444d94562e1c4d9435b809a11341ad86978e2a1c5c79b435b8baa175c1ad86970e2a1b82386ca190a263832370c6090dc20e9c3b586d7150229f43c68a688dc300240068d2500163d8a34bc5d70baa39d4349c009001a002c38b887e892b25fc3708d24889b01341ad8693089a1252349c44d0d26286c38a8a150f1a287a349c44d0baa175c38a869314de1c5c6db469398060a5c1ac873b0b02228c46087530e2e37744718513874e320a226c715089a287c50a8c9b0baa175c73a8e0c889b0a9438a85a1052e1a4c28986eb18c61a5c14b870d151e1134522470d852e1cec562842113e91bae19485471a5d144e19487150b4217542eb8e75001235ec0068d251cde002c5f380330a261cec0a38ac50a8e108434646938e2a1a4c34b871714ce1c5c53c82970b021cec451877710b61b9e67e89bc8d2f295c525877714a91a4e76285a10baa175c73a8d251cde36443498d9906260e947e7469380160034004859b1a3a1ebc1ac856f114e10245f3468d8012003400588a0889b10843a08ac486b7056c60142178d1e3c320adc7170281026e2118ac4809b03e40388a1d052e0d6c3fc86930c1229dc53f871b15160d640268ecd16ce281c0ad809b042e1a5c6688562842f3b346278a9682b7294c4dc82550b760334172881515622d4c094c08f0c4e13f204dc58f17021a6410b8c4f1c9e2e3a026ca770c121c6c5458a7f0c1a182c3868a53143a25544ca890d0d1e2d5c546804d102a207458681291022290c28a809b00da04543738566825320b41ac8a53137233f42b78567022a25ec04d899b1ab2290c503838309c20b5c30183d70e15013653f8a770d1e287438d8a8b06b20a5c5298955132a24342268811148637e421085150dd601346dc8567081a045431081ad193e0ac405787a70136216c03687c104520174789812917f622aa04dc82d16a635643b18db4809b145453f8a770d1e1324372854d0e362a2c1ac829712aa2654486856f17021d4c11482890e061b3c5c78485140e013442d806d0dcd01364168b53133613f404d87a71136056c026868c8dd7145446388c100aa21ac416806d1b6a1b9c462444d937202d466082ad0562275416f81ad05161884102870b089a010a373c56f170213b464e822915691a4e0388a770e3601c453b87f906b6294c07c8a8b0d263b345428a1d052e1cec5fe88690f9e2b6c451881511820d642f28955132a15343ae8b67140e)))) (q (q (ReplayFast.packedGroup 6 0x16345788bfe8ab702fc2e0876d088316346ff440986a2322442b43bb8da61da21c3c0bf0b822ffc137876c87030e9c1ed417d9f0e2c9205fc00302fa02fc1c08ec307762d5a1c0c0bf088217542eb8baf100e0e0434884090d96156c33d417d817e233405f8513070e1b7a05fc0bf0ba21da43b6826f097a01c47108ee100060e7c36f40bf800602fc7618ee702fa11fc0378ee10e8905f605f8dbb17d60eec30b80f902fa179c567c71f1135179e15f8f6f078e3b9c7618acf0f122a044f8860905ce17c442d88b10e5618f431d89d7148a0a2c5b484531de631544dd8d2d0bce1eba62ac1831a792b3e5378a6913ce2b3c304835905ce17c4459872b102a18f44c38ad90b7627340d689b105161e6230bc3bb0c2d2fae05f8ee71cea3b0a1e3c3c714a511fe2eb8bea817f11fc62a8c7d18ce3b6405f4c7d98aa1c6c2ea85d718ce39d46ee4c6788fe05f438d88ee8703175c2ea83811cd5315623f817d0e36268e5338797145511fe38d847f1a4617542eb89a31bb911fe00186df18aa220c770847f0ed9315600186df0baa175c5fc8807971e39b4692447f8762201c5c787971a4904ce0048a9f1b7e0024099847e9887204c27e45278a5e149c4d84c1d81b634fa25ec17302de12f45814071801201c25f9c1cf03dd2dfe5408a870c6a3bd259dc799034a078a11cc239044d2b3e3048ace961300c401684fd12792b3e50a8ea313fd0a4e1498a008c8329d432089ce956b00442148e22953b06e402e45ab8b5635223acc8b311622ff45a9860d09f21d6466d4a9987b60f847238e5b049205241bf49a3874e0dac1a282690ed5261e31d8a3a919b144c773489b94ce1e2453c410187be04041ed474588a61d1225ec4bd0ad920866c48a168fb700fc6d447d9953a2a644f7472f955e37dc4d1472d837207f225ec4bd07ee2a7a373ce9d02de1dc2237c32518a904ce02c846f00e604ca34ac3f71225022e50082930115196e02084588caf0e9c36b876e8137182c04d46179a463b9a05fc7690da2354405f459b8c6a18ec5204599850a310a2b0c287036e081229dc63b1479114e7c98d24848f0a1c10282470e0910560c18bf2870317542eb800c86b7002400680328687175c6a8433f89421052190c237044d0846108834c81172934500808b13650b0e1e6854108ba231402041f98dce295a0e0c21b0d2a19f2038c00d00162f32012c9e9052a2802001c3210006170469d807107620ecc38b80251dc23772012c00318061c5c19085c100e2348c652400386421c8c6e2800306b616f403840038e2e1c6438a832103f216f429b8dd10a12000c16181c1181a372c6428d7b073600920e0c5bd0a12000c4c38cb90b162e0472381c1068a0e641cd8ab50e5a063c193c4b70c09000e0978173000507e638c8dc50e2a0c8416181f9070216842df85c3064e15042b0833f159e0d0c208872f0c320d3c723858b0c0e063c3ec43278e2e0c9c1cd8ddc864f1c5c38c8dc50e2a0c9c2fd8ddd119a2082193ca79067e29ec567865b18ce195c2cd834f068a0c9c110882087030b0c19087170e2a0e046e58f2a804b391c001861708a60d14097812b0b321ab40124381858607e438b87190e2a0c8444d804516762c2441083810a761a542298ab7073a1f6a410c1651dae29ec62c8c7c88a7114c4104b3b8e2e1c54795489b86420b0c38a87170e3217ec79541f986420e641898b4505aa2cec0fc85bf0b863f3a0fcc31307320c8444d81f9031e150c6428e4707b92cee132825f069a0f840c7897a83f30c4c1cc83210e2e1c64001889b183a0f340c78545167607e4089489b800625ec16b42c38e2e1c54161432b8ca20caa229c05b0b163962208c541118a0f3444d434389b617cc723878516fe0172012c02500ba114c2088f3b06862b3a3ecc7d918ce166c32b89ba957f321c55f83bc881f1824337434389aa109c2078342990728944fb8d61135131fe26c85bf0e120a241e78b810c051f6e6c88e6f0d1a25ac6cc8859019a146405a82e500760a540e787da98fb316c51e8a4d13d2280414a8192989f293451e8a011d96273a584cb090b861a622fdc6510bf60cac0214ac992f60d320e1c247038523b65c088ec957f098438447d994ae282c4f9859b13791e1613d8d1a8cb70f34194818f0a8a36ac0fcc65b03f20f82193c3271f651a66194818f0f091a5e10d86990d0116ee14a85ba8caf1dd44db453b970239621faca55148a18dc0c9433f8fb2282a190c3f50d2e17440388d230e2a1c6419f83210cae3e7c3b6433f8ba21c546de833f19a61db41d883af154e2b2429d433f80f62afc1d9833f1d390c8603d832095931304564498d84da1a0a3dfc905129a26343df4c0f920225244c487be97f712943594bcd807200d42874b5f85ca2e42140c281169307741014b2796920d2a146c70b0e02098c1464ac99ed615b255ac5070a1232e454b4aa588ba116c24d84e6953f15b46e08566952f262c2b649f5848a07124c3c5071972158a4b1ccd518e90fd61fa89630e2e1c8c0be86971cea3b844418ddc92c71c5c6db8c0291a71e3c53c42118422089a0cdc423033522b651f863f13a1220e2eb887d87661db21fac71507e92076018802d005e345a1fac3f51bf90cfe0978aad067d167e1d88f1707663c7219fc0790bae167c19f480787620ecc4bf459f88f6) (ReplayFast.packedGroup 6 0x35c06a86550ca6193407d8325007e028401a86ad03b63b0c76680e70b8e3c246f740358102036c06b80d50caa01ac07d81f3026a0374192803f078a10c413f826b03f6343c0da805d006a1014238892a886335ec1df842b06ca0d2c10d822300ba00d42028c50878b0e9c64b8d7a86db176428341db81f607cc04080dd01aa1954035864d007e004c21481db08ae101472d805d036e343c7bb81e283e70c9405e81891889076e78483f9092612d424040a181aa195404080db01ae194c07d8325007e0284073842908ae076c26d8ec283b703ec19281db188a06242ea41db864a02f4079862481cf00d40da81d91af610ac22b84b91819028606a86550ca6039c04080d50c9a3c2432a86531d9a2bcc7614081864a020406c80a1017a03cc38e81db03e6135426d8d7b074218920f9c0fb01aa020438e81db0caa194c7668def074a172c0f941db81aa03e632a86728143035432a865301f60c940508c4481cf063c761408181aa195432980fb064a00fc0408dab0143063c7a0406b817e01aa040c0d50caa3ae432980fb064a00fc03d807902e6060c0ba8c45017a0284222843107ee076c6f780e701020db41e240e781f2039c1e241db82e605d42ff8ec301cf0ddc1ee40a182e6189432a865301ce0284202845709b63d02073c1730c4a05d432a864d0ca6004c38e8ec309b6115c01385fe81ab03ec01f80d500f6036c38f80e700262f62073c0fb064a03540c18c4501b200fc0b986c7056a0f7206ac0fb064a00fc0738c450bae063c38c85691af610ac49f8427098a076c00780d50e3a078c10183cf0ede3b8a2b4c0fb0bae0c9401f827f0f32080c0da81dd0ad2035c21485051799039e07d8325007e02ec05e80f30e8a028430b845b084e10a46bd80e704fe2d223a2c013036a1c7c5ae800b03b610ac5e446178142101472d805d050a185a312ce5b1dd6017207dc5470a8603ec3128b4d1e811896312832501f6150c2a383770ce63b0c1458b6912de2d3c1d489728ce7194c76146258a86151c77246178bce080c1ec82d303c5179e03e807904fe080c4b983d88baf0c9401f8c4508ba116c0c4849b0bab396c74c805c8ad3078c03e80790ad1076e01a80e7036a076c10045c189461c2c76645698862004407344bd874e0f82157c2ff05360aba225c4bb098e1812220c2a51b8901c628480db00e10d6e17b835d0af2218a1a1c383031e34f2099c517144902fe00180bf0b8204cc0038343017e1704099884d0ed21db436b86cb171e0d6c7be4343826602fc2e08007017e1704099844106862d5c05f85c10cae393c0ca4343826602fc2e083431741110605f85c102660d0c372885d0ed90e1e3c38be6868702fc2e08bff0b1a2d5c1c3876d06860d6c00481950f2a25fc6df8ac30ce639fa1adc441017d0d0e43d85690eb506560068d1282670d0c09981951dc22a12125cd63089506561a1807b017e17043728195164a1da44748f9f098213146fd8616832b04cc372835b151602fc2e0819516ce386a0cac133068629fc372835b15161a1c39b86b90c1202fc2e08a071c3612f450e8195009a0a744f787d11a8a396c44b89d5081e081c5608b81036e0a14125871f0d5912f6372813306b6175c545435b817e1704796434382660e1c05f85c1171e0d0c25e8b24868704cc1c38b8f1106013471c4133817e17042ea8343026638843b441338baa02fc2e0834301f204cc1ad85e70c4a1b7e3a48f4e8bcf0d6c23f813286b7175405f85c1068603e42f3862506b604cc3c38a508bcf0d6c726813286b7175405f85c1068603e41ad85e70c4b1b4463f876e8bcf02fc2e0835b16ce17541a180f9032a04cc3a489230f0e3d9c50286091ca60a7441188691166179c17382f105e627b44e989b71cb62d2c56082851701179e28b80bf0b822d9c502872b152a18f42cd89d309aa35fc02e828503721e644db85d1819a0b2431284fc86b70d0c2f3813286870e1c05f85c106862c9425e8070868704cc1c3835b08fe0d0c2ad447f8f1628b21adc387017e174436f85d5017e170407c83870ba211fc099874912461da43b686b70dba0e0c28b88071c9e383436d800b1b320a741ad8d63104622cc42b82df05e21d1242bcad30e56364431d88110d19201e1c1897f141a27dc3048169053a2ff441188891166215c3938e571796201a42bcad30e5626a431d880796c6288a3a2cb1110b111fe05f85c116ce11fc4bf46df9cde393c5124617960614e454b45e79dc2386a2eac3870ba2175477081330baf02fc2e08d231c35175644180bf0b82348c4bf45d18f1604ca2c9c6890d161f022adc00d0012002c45343f58a2e293a099c387017e17040998b250ed212f40388aa709823e7c7108b030ada14e41d7898a826704cc540855b1246164c77080bf0b82065450f86091c962a1c7be86350d722d9c5048ee9053a22c45fe8d4507ea1cac44489d709aa0b9c1798abd1afe27c44dd81c700ba00fc68745938266156c50f8923070e02fc2e08a810c1229547258be708fe2824774829d11622ff441185930ba2393c51945d185da0bac39589bb0c7606145b18a448b273d747be455b82660e1c4418be71dc202fc2e08d231ef904ce2ad8387017e17042c98f2d1a66003400581328b27156c05f85c10eda16345ff85d10dba00342c98b371e0e2a7a2e8c0bf0b82)) (q (ReplayFast.packedGroup 6 0x172c003444d8b5e22f21c3c5af08e9095e1db8008849f228c40a8a2b06a2113210cc825104105f610c876b098e1db201cc5c702f9002e01d84ce80130024006800b007200cc2ea8e7884030bc40e7891a83871c4414c829b0f4e2e8c3e686c90c5506561cc82dc805300a442c8693171e35ec006800b0db60024180819512fd00ce006800b001200cc43f416b8e86229200cc8b11562073c17888b715b618f4315871105920b140af860b0c5e331c5a987b3015603340678bbf0f3e00641274033805221643498b8f02d625fc00486db001600346bd8033032b0b7c1788569116900ce3498b8f0e362f9c3c3819508a600a442c863d02d625fc24d872b116600cc38f896a8067002c0068009017e21cc24d8b071abe02a442085790e7200a442c8693171e18f40198d7b10be219c6b18d910ab6063c34786cb021619ec2a1853908c211f424984971fb2154a0b5c693171e0034005800902d500e60e188ae8053002c0068009005200e445741c38e3621fa01cc71b1bb900a600a897f0d261e2c5c74015802a34943498b8f00521df473c4029802a3494005800d001200cc36d80bf10e600a431985e1032a0a2c10181ff05be0c6c19281ad12d6364442f8571161500a66bd86db1b06366400a8693171e126c014872b05ce25ac38e8452805322cc59f80151a4a1a4c5c78ddd0f26065414586490b81005600a8e6f00521a343498b8f0c7600e40ca828b09360034005800900661b6c6ee864904060b7c39588b3167e1702094cb3d016a2c5a01cc0151cde003400580090bba2ed45e640298d262e3c005800d001200e40198d7b0a6a14345da890f002f1384329845c802b1a4c5c7849b001a002c004883b0066005c0148d7b0db6175c73c80bf1b0621cc6cc81c3002a0e1c4b5885f05ce08042f0872b116622dc4588b3f17fa2b6c5588b530c1618340948481035a1a3430b8d91019a315c15784fd04ae16c45df46178a862d92094c00d00160024094887e8bc31a4c31a8b8e840302fc439800d001600243a387390e8621d4457855b073e0dac3b58d4f186a19d4602875a8253175c73c81c3070e25ac3498b8f1af61b6c6c18d9905ce126c0058009001a005431a872b1166217c05f887302522ff439c8d4a82531a4c5c782e7093618d439588b116a62ac445b8adb001a002c004883b0066005c01486db0c161204346864d04020c946c880cd0251120657a8635172a108471b85b109010e1e0058009001a00543498b8f0e3a0e1a0e1c00d001600240e1864910fd070e14585d71cf235ec36d8d831b321a4c5c7800b001a002401c8033040607fc18d832512d6364406681c30bc21a320e1c4e108b21c2c30e81c28bc338dc5e98b3c8baf1a4c5c7849b001a002c00480330db6175c34685e10c761084145861704060b7c18783250e5636646c888b1019a2d4c27e46178bae1a343498b8f0c76126c006800b001201ac4398051102622e4395877318ca348445745d780160034004803900661b6c2f0828b09c2194c0ff84590e16187c2eb45e1801a002c00480150bbb1a4c3bd8b8e8baf128c20945d58d261dcc5c745c1801a002c00480330db6080c0ff82df06360c3c19281ad12d636646c88295172115a61d282da8ac3128c02d828c8a3b15c42d18d1c89a3150428e449b8016002400684b909a239bc28a868d0936192c43f449b8972002c006800909a239bc01980390a22145424d451d8c9e3412268c511001a002c7a444b9971e1444005800d0012145c48e8e6e89371a3438b8bc88917030c2844481819e2b9c317862d0d7e31ea22dc9f10f0e27b2223c1510b39111624d84a10c05110e56d8fe0886323443b244279b5201ec49f81918bfa18140a58190883f131422e44158a8223121e2c981017e26721c5c5a90b46282c05f89fc800b00144d942b5992623d41c541f391c229220edcd5f14f107662bc8a32836b1724598410f92ce03c2046c1dd01190016066851d0009040e50581cf011d04060d682b281f7106c20f8aa281f335c4531857114dd039e3088bfc81af264c4c640a182ea020201bcda509d900d638e80a10a86151c01a8037088e110c761828b1dc62c7c5fb80d4806f028407d810301f2039c01b807d0a86151c33980d701aa1e6415a8bb681f703e4073803700fa02842a18547006a0c9401f85d50ce6035c26880d508b22c7c2e040f9806a0c9405e81891831039e01a803f064a060c08480790142150c2a3867301ae1e6406a82b50746105206bc28b1d850356192803f1676080a01bc0a10a86151c192803f006e02ec00485d504fe19cc10189431d86137438284a308b100de05085430a8e19cc01f832501aa02842a185471d860c9401f856100ba0c9401f828b09ba25bc22c8405006d028601a8325007e043c5b281f308de02ec0c1871d0142035c06a80e701f603e46d4845b154a126c2b0805c81f700d401f871d16ca03e401a846f007e0c9408780bb01ae060c06a8039001a265c13f86c704060ad44b9810081cf1434214873081af306c38e8035007e0c9408780bb16ca19cc7618325007e0a2c26b82030f3211740d28427006d028638e8035007e2d9405080f9127d028601a846f030600fc192810f01762d9404080d5091600fc01a846f03062d9405040d5836a076400540a18a1602062ee80bf0bc100d638e808101b6) (q (ReplayFast.packedGroup 6 0x2a7c73a87310b821db243dc4bf10f514860b980e481971484210884b10d213f457a80cb099d284650789171421189e388862705912d760c7831107c1253e43988ab8e621db23e1c65317ed001e1bc80070e4f2e843934379943e0e4405f88d8800f2f241bc8a21000e2c7c5ae43799156001e5e680071442253c2c68fc30eb62c3c1bc84730f863ef470640078cbe001a5e6c65f0d222f3438a8a1d17b22884003ce4f000d2f663bd8a1a979b28343488a1b0f2a2f2638a8a1c963f252c365869115aa3c3449183b886eb0a2c1d28b1f16f22d3c0b3837496f30e94353c30f07b5005614584e10ca62ce438586910d3e1a9c59b8b791ade06342638c0707be09bc00a4bbd8626220c1d28dc304da0b525dacb67074a1dac6ed8874975f287c5d2c71b142d2e8605f8f20972f01bc6b4830f074a2d9c36882d702ea0052386c45319e224aa003c0070e1922ae45587151c112e3e0ae81631ebd2d9629c8c6e9677216c276410f821e13b2559c01b15651d6628b875888130a5c20444818a3e1202052c0bf01491b9e3888cb0806f2a4401b41298a5e04a21c3c609070d1b6639e86d88baf05c4373413196763b0a093c63d0bad01ce0938072825b04b403940df81be01ca05dc0bb00e5030609880728127024c03940118022030209ac0110269003e007813481cb003c0724b5f876e25ca5aeca0d0f2a286a5adc16b14f92d2631e89d296773b340a4ccf1110504fe0a4813f0f4521f611082708d27170443e86929663144c58d8c970bb61a4a58dc5130ed21db436a83a90d252c5e70c84fb172a03344d5445399e20edc2294b118f1e2942585c6d707660ec422946d78eda1dac36b887284c30f8c13083dc91cf1c5c76647c397021f0a1c8c39111ce287a581caad1cee2b5a2ffc18f0a8617fa578c53516b5097e16a825f1105052e25283dd07b6052c121805c84c30984733487985e222dc458801915b62ac45a988791afa03443888cb10962096c3e648df81ba0c640a3c04511be1c640a34aef8186023a112c4210c1205ac1124ae786520e9416a876d0ed61214263894295bf1ee41d7876d0ed617342e58942956715542a9813907d22aca561c71714e92b0638c89ec952f0e7c1ee438b93fe0e2c4fd426b84d602fc38a8ed692170ecc004437192162a5c540426b9216300a052c3af1bf61dac2638e9d0dba38bc1348cf9069a0dc4052813483c309ac0f04aa58b8e1da2550cc7513652a7e2ec8aec952f1d0c5314a358daa1b5c00444519d2e11424e1c5a116ad23d62108d151729239616b82d511ea23924dfc595161d264e6008008909b0e14426498d9bf60c641d782d702ea397a4bfc8570e0d25ae62d872717f9259e03d80790dc5252e699894b00de095a053c0a700e5252e747892b90e61db2491c76b02ee1da21ddc00901020eea127c9e9142e0a5c12748af87520f7a452ca21052e27ca393ce5514321d1c52e46d9871a3d4a1c7c3a90011028616f8727134224ec1c782f3138a22944e680a10efa1e4c4ec89d316ce39d41d286d8914b15a44578727071e271449d856905be0e9447489d30f0e275c1bb88a507b523a603788828e4f15a439389c50f1623a2393c5690e4e22be4ec877311d11c9e2b48923139a1c9c16f88af138224ac4e9878711d124ae0c784bd10e6252c1d4800909b21b44301892b0e0e263c1f1492b879224aa4a5c18f097a21cc5b189c7017e272c38e89d70e720f741f08faf0ede0d944e886b70dee270c3048def053a064c29c89c8897b0a0c25e492b831e0f741d383a91a660022491c78911d31c744eb456985be26fc4a9895705fe268447489cd01421df43c980dd13b2274c2b48b671cea3a5a48ec8750ed510e621c82d491c32384602490f829a030447ac00f03bd23a64df82ff1342255c4a982df115e27643b988cd919a275a470c3791bd1233638d89ce918b1d6c1e48fe8916b0a0c75448af831e229e1d288a507c1220e5b38e4f110522961d28b671c9e1dac2e58263001102864e6877d0f2627644e98b67074a35a436880a105ad225e0c785430c0d20ce3068bfd033a18b219dc33b1066155a441c5cb001121fe64b8cf1177a002243dc177010110fe21f8ebe90e7172c4394875898e0202147c3dd07c6098414748738b9a0022419c83f1065217e0ba800890b3310c3f948578d9a1b3c00447c39c021f0a426c29d1a1a252a41dc177001120961878b449043182453447cb93ce292c4d88cfd0f963582403c9af134a201c4da480994be281453e8807852a2e5a3d8c29516bd02b62968d5f09d601b405980ad1ac91e8e111834a8e8b182c5fe473187520e9c00445518d0e23c42a887528e0b26dc2918a508db714bc4db45278a4e3dd2364ce87137214b452146c79abe15e43d846bf82ea36aa346c39d001101de0bb8ba480eb061c6f183dc80e701cc03b8075001119d6723839d07bd19ce0c7854308dd1956194853f0e6518ae29f80dd0a1631cc28446258af2298230fc6030c0213842a4461799662bbc55043ef8e7220c443b88c7066e0cd42a9875303420fbc244822f16e908de11b828e86170c2c63445e18b8e1dba00bc543007e005a2eec0090b8a06422ebc82b15be08022eaca35017e289a2e0c5db0bb200222adc02d005e023c496449b864a2c6a109c8090f46047410944759c9e144c229c009000f) (ReplayFast.packedGroup 6 0x2ff414b886b17f209d64398dfa82b3034c6b340298a2a0c8c298843302ca1d2401489cf0842316c31688910f6e25244c4888f10a21f840698a2b11c61b9401d8b8502b207bc25582750f22002a191c4210866059462d862d111e204c6da424b817e3cd20a0c28b09c237ca069cc5b11c61d243a5814114ee1dcc44d8a7b049627a406980291c7e0c8c51e8d9b052a1022191c749028229dc3b98a7b1136238c191828310e6034c71f824b13d21d3440887b886471d240a08a7701a638fc12589e90ee629ec44d874d11c61a14596832310e600240c385e10e1619745b187b990ce26ca2f0c749028229dc44d868511c61dcc53d80d306462cb400483a9188638fc014824b13d21d2c62d854709c2285c51e82970bc21e8628f8b9c86471d9c36984e10cba1c0a069c749028229dc3b98a7b11361d2c62d88e30d0a0a2c19183a70ece3b6426f84e10b42171c2f98d1b147a29346ab849b142e147c50080d313650c8e34288e30e92050453b889b0ee629ec1458b2d049627a43a58c5b0012061c1d48c5507c226cc16f830f14020a5419184e1147a14cc39bc53b173917865928a4c8647092c4f4874911c60a2c0a08a7711361a143b98a7b165a00240c383a907c20c3c500829505be1d2c62d83230e16194c6cd8a3c84971d240a08a770ee629ec44d88e30d0a092c4e7828b0bc20e9c1d48b2d001117861458b4f1952061c26f8767075a0022125c749028229dc3b98a7b1136238c2048749028229dc0f28e3f00521dcc53d889b0e96316c471868504960a7450b839f164a29342f08adb116e2a6a2f0c2bb03ca313c59084e10d6e1d9c621424b839e29cc0f28e3f0e9200a462d824b149a2ff4411888911660b2431684f50e55092e0e78bfd049622241c18b210d6e17820a0c0991366000c52d874f0e961d34471844114ce1ddc53d871913d2050463a886b10b621940488bf9073e348c41e881f098e38c42aa85bb0012045450081750929195614a8b290b7519465fc85b990e61da22a3c1870dee137c33a41418e9217940a0889b14ed14963818c490dc505060018a5b11c605043278a3d0e9216e40148525171a14c604c89b282831e4451587490b7200a415285e5028226cc5e280bf14b6151c51e8531171905063a480291dfa195452680bf0282296a2dccbc511c6194414b868506621c9c05f8a5b0ae61e44515828b189239d40048c5b0752258c62a89b28a8f238c37589b30a522e320a0ca670ae627a41ac829711c605042a38a3d0dd6218c4d94547852e29cc48b816b10d11106539873711c6316c04c89b30006296c2bc871913d202d422080251146216c6af84f10a222b2c1fd8bed09c2010468844418e32238c1898441120617ec0b245198a3215e40668c0b10b221a414f8b07015911063a4800314b615e404c89b318b617944718313120628f45658bbd14f60ba42268b770e322fb44f48029139e02d45c6803b09da21ac4328b450fc632ea204c8e914010c8e3198d971c7d072e05a810e828f00ec08740998e46238c04c8147061a0c8a0a3c1cb1e86072c1748a7b0632000c52d809918b6238c5f686eb02ca28f40a3844d1499072e18c809911c60c340e54323939e1d240148a7714e6238c50085b9039e0ca41918a2b004a24cc53d824b07061e443b68e8f10e6299a0a3c09911c6037418681468133316c53986890d161cdc4c489490a22151429f854714ce3b3c5268003147a11042108a5b18fa32143d0886910da0264583884115b6230c2a98ab30cc2067431841cb839618cc60f816483971d240018a5b0af2316c4e7802914e61cdc47a81c70396102428885450a7e151c4c18c7d149a28f443488bd108219842a944098f7221ac4718c5b14e61a2434589891202252457387190e6628ac4f4864f05b20a5c2f88a3d018603746b18815149a21a4204851519dd23d6471800318b629cc47a8ae70e321ccc51589e90c9e263451e886b0f220a5c5338d63178e22245dd8a4c91eb14442a2853f0a8e260c52688f5147916e63a48a770006316c4e7802914e628040e78c5914f616e428885450a7e151c4c18a4d147a059447a45b98e321ccc01286331ac6092c4448383173e16e262cca0114ee316c4e78a730e6e238c62c89330dd6059459088890e322aee0128bfc888316a44c1830b817e29ea17acb3f0e6e0d6414b8c6d15760ab2073c29f01cd00a663f8a79139e110453b82f114020bd4639802906160e94649402998e6273c2208a7705e2280417a82df090a385c64a83a5193622d401486d11886226a64dc3a5031e32663b5887516cd325653c844114ee324e3b98a7a990f150c6804441888231fa642cc630fe6204c63e4c7f98e60bd470b89cf13d20bf453b82e314021bac51e80450c5605940018a5b14e6293428a8421070e2b9c53d4c7d9306382a315c887192a2b9c3154c7b87420e8c0044c678da21daa17ac9cf14560c0417a8c6698e726cc4e782fb060a319e6e28a7698cb396c1ee83db031a3146144805c988721cc3b74c19983205b40074c199f9a05b409a48af830e22ba600cdef0ece21ca5f3c6cb0ed61da433d84bf0e61138e4358a1d17ce28845d28a1f1ede3d9c3c58a0d1c9e138c5ffc76b17d71da42e5873089c71b442714be790d628743b98bae802b1d5c00a4bd9811a220a5e6c18f09352f262e38dbc9743)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa364ec8a8d151e3a7c766828916ba1c2c4de8f9109c214bc59f8a4711662f5a10cc0bf170206e438d8103151e39f474f828907320d9c6704103817e06e40818ea4837302fc3fc806a82071d2405f88e7017e040c38f89f2820702fc38b8a8d0e9208642b7854d078a0a347718b8105121a8c385870309c217b42fa86b7148e14ac31d872b11662c1c08189d9037218841fd84ea820722c45588a0b122a257400c81030916295a146c0bf00063a7a10cc71b0e3e02fc38b8a8d1f8a27cc0c2828d05160b7c0358f4d05fe26f4242821919ea0a2c5c0872d1b4e31244a1428d817e087e38b871b1d99086605f8717151a1c6c0e28b810d463b320e2c7231dc506163fc89d905fa2a32083c245029a0172082c57914b903f626d840b08bd035e3428752814f061c33a40598a82117c22e83f307dd009e32784e1014e158405380590a82193c39984e1004e22842fe8107030a062c49f84d100120fcc37086af0825009e05385410c9e1ccc02c831909c21c5409d8717004e0fcc00184d11c22111c07e81070a16181410c807d089639c2053c64f09c2150439980591a22041c30382b50e2e34a430284c301fa041418c831f0e2a04ec0018e111c0e111c2ce8057028a0a340e286b5043210a42e480a700122afc55680d7043d08662d085e300f230ec7388a7b0d6e086215ac05b094a0a3210cc2b5043210c202cc4e10c9e150402084d108be0fcc02c83ef8e2e104a1d8c0031c210d6e52589ff13ce0d6c4d8435f92f63a0a1adc2e5052a36b2193ca870d722a02191c3590b750c5e18b8b270ace15ac25f8008862f04bc570430d8b8a0022175c63d05c305ac5e14241874a0c440c78b5d07ba090421c426b84d63df2149c5a30b521752135c7491c2604ec76342638ed21dac1d885c084b3279c3cb89de82771c5c09d424f8b8e141c1938e28849709bc7cb41f382d22c920cfce8b1246370c004413b82761dac09d86d714e607cc05f8a5b033e1c643918bbd178e38f43b68025140229342bc84410b4221cc62d8bfd114639d413188691112230453a8d610c721d4c4d989cf069e2d2a116c187001104ee0f980bf14b6067c38c89e902760e0c1cf83a7074a0ea46b688731402002458d822d089613140c7850718b626cc52682e51b5908b65f581f3845a07cc1da88730ed208b40f983b5076e002451586d114ea1c5446941f3845a1db4439806f03e508b60f9822d04961944368859e845b07cc38a8a790e32009451580bf14b6067c4f4813b178e29342bc835b13660c344e7829310d61c5453c8f1b13d228ac50082e1004a24044a48989017e296c10c825918b6270c1f741f3994a300a0cfc26b0e8e2c2c003413b8bca0c5c38a824f033e0ed41db800910e61c341d2813b0a6e150405f871715da07cc43589a712d507ce4448d1f1f1213fc539899f14e9067e38b813b10d615042a280bf147a28044d98421053a302c434887112d6205c1758475145504ee09d824f076221cc3b483b3001212ec1d783830a6e151438a87191f0504ee12783b30762002443987690da21adc585826b075e0e7c29b85410a8a144405f872306460d7c444888f10a2204c20f8f251646107c44a8b0709561a1c6b188f1081e2ee40cf841f0d0e1eec31b84211c8213f457d809d03e6153c23284630ea61e9c09d822d0f81107e7c28a5086bf093c1d983b1001221cc3b486d109760ebc58583830a82151429b835f14a226dc5028bf10e323bda1afc5410a6e093c1cf83b30762002443987690da22c2c21343238a22107c68f84ff0a22107c68f826b06460d7c3c78a511daa29f452f89b712a224244c88a050c12146220fc88f10262c5c5888c82864709ac1918889111e2c8c420889510262c5c5248a4f14a215442bc85548647347c3c78ced1581093e29b85410a8a144436b8323049e1dac125876d1d3a21cc2e5826909ee1c6420f44ff8f1e290220fc76d0b42300c58b8869160e204c05f841f1012201c67e857903e6297427f8a3889ef2b2471744ab947e26d46aa8a02815b15e405644278f1e347a20fc9eb0c123632127c6d7049e1c5c5394409816a26ba127c3230c1215142a086d704d610242a287190e2e2ef412744098c12144420487191ad910263f988131c622c5a1aec1cf09ee18c2191c5e5062f1c5c5bb4259839e2132125cbf9125507de5fc865110e61b440b2c90b0ed900a60b28a77005214c2069c41f0dc500a60698a2b1e6a03a40148a3d11c6059453b864f01a628ac342879114ce13842a08bc70e161ccc0fb842682cb034c0acc78b145500a60698a2b00521e2c53b40998c5a096431440298052026438c8a0113d2034c515835d136609ac62d865481972fe454f8692805300a4065405980b2137c2508cfa805300a452680d3145614dc6d940cb8052293421988e301960c3446f40cb8e3227a40658a5b005229340698a2b13660bdc05a852d175a21ac3c8877914ce29ec2e38dfa8197034c1258a2a805300a4500842104d6316c0ac89cf1afa032c444415982b2299c0148a01084209ac62d88e3065626cc605886901971c643b089e8805337140698a2b1b6600a418b88e30a2a034c515832b000626cc52d82f70ef22e344358adf14f500a6135843301a628ac62d88e30dca273c0b28029005e073404c89b3007626240ac8a670ef229ec05f8a5b0196) (ReplayFast.packedGroup 6 0x2c1c39d8359052e035c503899b05c60ab40548139012e19740618c5d1052204c10984e11022150c32386931a020ad442f421383ca19740618955003a290c02281130a2214e45298cef00da23ca06bc0f909560ac402685130ee62a143a48ee303ca29dc0d781b1031e255400e83ef108220bc591873b06b20a5c1528331116a154452980d700d6191c53080451ac616bc30d8745042612a465984e91ab21d4c2a9848916e9035e1ac873b1646013407c85130ee62a143a484ab1dc607941588a77031e22d42a8801d07de0a5c15283310afe011406b861b831e22d463d800916ba0f7406c828919d204222bfc18f0e92150c3498d0118f62d741ee828919cd154644380451022191c34982058b920022026c4ab01f21d2476680f90e923b7c07c8359052e1dcc02689b9167e3302026c0f90ee626e4102804d0e920a9419889d50afe281c17285508aff0c3c31545518ee603e44dc8b3f06b22e22274c0f912aa0ac400e83ef105e1cec1ac82970afe15f427483371b3a08ac61044e98afa15fc07c82b107de1cec14b811d09d23d544ea44e992aa0074169c74511e5013602682058ee603e44dc8b3f06b20a5c53b864919822752026c77309b20ac40d680f9167e2c8c39d83590e920a5c1528331137202d46608323055a275450382df051608140fe870b00861a14116875305a61894578804c856312ac07c8b3f06b20a5c44682b10aa218a431b867f095603e414b873b06b22cfc44682b1015215443148a8d12aa1d247718e9f00360b7c1f7884116462c1c0c7861b13aa19741718a0709d222d406c8a53001212a45fe80d700d6191c53086251486358c2d785530ea61454305860d0912215423440d78e76294c5fe84d912aa2c8c583865705121a4c521851500da035c57b856f17021d4c530868506721c043668a7e81af13642df84c70c4a035a349c4d91022225c263856f01af035c380461b8e9212ac07c8ee31d3e063c33f82970e760d6459f888d056202a42a8862900360b7c1f7882f0516192424d86570706333c6ac8139012e08bc004897304de07f430d87028a6f006c2c285370f8108be0c7849b12aa2c8c583815302ee05cc4088e63148614445fe806d034208bc30587a6845f1f9c3e08121045e122a33fc4ab01f20d6459f888d0aa218a453b465d821204342a180448caf063c2ea8b188c6f02d44dc462b851631ec1f0822d030e05040048043050118a63a48ee31d3e0b7c15282fd05fe1dcc2b48f4d137a0a2c2f0c59f031e2c6463d85d50c9229ea2eac4d918921c24625898f1a6116a615282fd0ad20b9c4ff89f7179a2aba2cfc28b16b9158642b867c8aa312ac07c8e7c8a2712ac07c87490dca3b32255c0f90e9204147be843901f20a5c2898475095515062e386570aa1144e21c85130a822ffc72786d50011154664b894e8a8304142a086de8a2704142a087490a263d3a2a7c1510976180a2a0c35916461e1c39d85410ea6041405f857914bd150608283590f0e24244a880bf14be0a5c1f7873b0d120ce45fe453799862ff2298c4bd10e50ce639d86110d160ce223fc47f12a908b61ed8eb71531060676c86d1045a34c2082c73b052e04142988bfd0f160cc407c843916460d64342875303022ffc30482350d1e28aa298c29701f2358c53f868f14ed06062b780bf0d961b4436986ef10e6002430181810d5e25aa28cc955121a2a8a27fca610f16289a23fc78b1269041628c80f906b20a5c08282350d961cec4178530846b11fc53f410588721b9405f80f907de210459f8b23160e1cec1ac843111d2041453f8a5d120a280c3a982e7191216ec56c89b5046a063c44e831f091213ac2a98f1f0b422d8a21cc0f9105e1cec1ac82971c3a10e427f851914d21b2c298c67d040e2ec419a4519852e358a27fc43901f2299c05f8e1d16461cec1ac82970d0a1a3c3a98d6311f513de14586491b4e31243698d2518aa2b92268c6491b4d10e607c8789052e10e4255cd6314fd10e659183590e7603e405f84910ae61d4c34287890e923b9c21c8e1c867320bc5aa866706711246530878914b110e6365876b105e1b2c07c8f33153e10e2245c5790ea50ce65ba83388873122c3b440f98e2e10e453d80030e2e20bc591873b06b21d2409d80f90ea61a140148db70d961dac1c18e51199d122e3b5838302ee333c0408207097e19fa223cd8114a110e6001843908831c5c52d44398ef21dd43bb8ac306b20a5c38b8a6714562cfc58382a5087228041898903147a17ec4e78045198226cc2a2862b19c6293405485151abd10e62dd89b306521bac1958045139e008c1718c228863393c42b85130b71109e17e82e705fe25944b6896105160e945ae43ef96461cec1ac829707de1d4c342841f132a1dcc3c58787133a0f144ba899100c6018402f804b008e01245f3816b0f7d107e38b898887df15e44c083ef000626521f7c5790ee60f1218fc491091e1d4a15ac283031e2c641f0898f1cf50a1e02d80570b39086638f8a7a837f0ae40dcc71f037d040e38b80bf0e363b3415a8b81043202fc54681b90e362a3c08186a3050e364c624870b061e31ec2fc83e0856b1c6c146c0bf1dc5086638d80bf1dc602fc38d858f04321abc7664219817e2e040dc871b151e040c10c8a210e3e27cc4528359056a3b341448c4918f60a3215ac0bf1d3d)) (q (ReplayFast.packedGroup 6 0x25f211fc0d7020a25f40cc808712ca08fc044c97900d218ec2108088847f063c18785430c9a19cc01f8c450dda036407e805d029a053c2f3800909aa24fc2ff40d781ae041608289850f261df44c8899d1cea17045b34105810e259418781051332045c11f808712ca0af4171896900d2020c04282d705aa38cc06180df01c207746658961001203bc21687e10a0e22e429a8b3d12f108fe0828999047e045e1d28116863f066404389650c6a18ec4c889790d3e050211fc08712ca38cc11f42f5816a03c2171c71f131108fe297896081af145c4be406981ae25d4034823e81af01a44c280d70f26264207cc3a516ce1dac62a84c710ea250c74940d780d2261404389650516035c4b482ff05ce25844b6877d133a2d9c1d28e750ed631542e0887481af01a44c2871d0f122662034c2df010e259406b896d05ce0bcc176896912c225d40c780f905162f340348e5b06ee266408181178ee62672081c4df097a0ea443980090c0612941d640f993221e1c08b40d785be03e44b082ff060625a44ba81031322021c4b282e3133a0e9406b825f16f1040e474871d020504863248b4681f30b7c07c896905f225d40c7808712ca0bd44c8828b179a2c642138c7b133a13643b98999161e1a9447088c50c0503e60908975031e03e44c882f58ef6229c4ce40f9824225d40438965169a23a41bb8102810f021c20f8995020a03e2171c77b132108fe3cb8984810f021c4cc810580be01840248063008e012c38d8c0e810f107c4ca863d010e25a417e823f0e560c7c0828960847f021c4b4841f132a1e244c2878b12ea0b8c4c8899d0c7a22dc3d9823f11d225b2082c41f132a021c4b482fd0f1226143c5897505c626444ce805f00c218f448c88dd05ea0c444b681cf052a08fc4018801020a210c5588971011e0b141cf8397164a20e44be86e709ea18b217ac511083e26543c489850f1625d40c782e3132226740f284bd10e620446f78979008a136428f81110972036c4be4087883e26543c489850f1625d41718991133a18f4043808311d225b417881cf03de1ecc45b872b063e258418e82f4863f14bc4ca42f5883e26544ce82e313221e2c4ba8789130a23a44b682f10c7a021c0e7808303de1ecc45b872b031e12f443988110a5625e2171c41f132a084c4c441cb810602142b8852903950b4e05a852d16e10ac638b8c0e847f021c04182e317e508be4be8515195506f611f81bc84271e1c0d8c71b13310666031806100be012c0238049181d04863c581178e3a2662085cc3f1831040e4ce80f98ee6266206bc3770f0e2662044c083011210f457f872a80d7061c2fc897e80d30c7458c404d967e12ac0268069030a322406b8b3f06b20a5c255804d00d203e454689d9056231e43a48ee30a262a244ae801d07de21045918b070e7601ac0818bfd09160ce444e4103854a0c7c2be875309123e442a984eb0b4214ac4088a4680d7035c59f8359052e12ac026806901f229ec15287491dc6144c54482b1035a2c8c39d8a6500d6042c08185850ea5040e24181030d0a1a243108a8303d2132403f8009081a170c4088f9082170ac400e8b3f0956013403489d907de0d6414b8185055a257439d80af05a5035e07c84ab1d3d01a625580f901ae01a474f40d7895603e476840698956144c0268a89051603e454682a500d20b7c17f8f4d0bc226f2034c4ab009a2cfc1ac8297055a035c2558513009a2a2453d864906b20ac40d68b3f052e0ab40858a4701520a2c03481e5003a0fbc4178b07031e0c945e6865703fa0e0c4b98ccf02e60664115810d036614443fd806d0f89042e14586530f32035e05a89bc80d312ac289804d151203e44178b3f0e760d643a482971d3e3b8c1458069055a2ea409c89bd06860cda034c4ab0a26013454480f91d3e0a2c3a48ee3151a20bc15282df05fe3d344de859f070631ec6ac8657023201ac532404d895603e474f82b1003a06b428984ab01f20fbc4178b23160e1cec1ac8749054a0cc40268773150a3b8c0c7806913aa0a2c192849b16320e0c75b8ccf1ab2066411580d714ee06cc32487f50ff61e6408587c5063e1614278410b92aa04dc08b86af0f3e18841f2840c81af0ac441780f90a262a140c789d509360e0c6678d59035a00741f7873b06b20a5c53b8097027202a40c7849b064a0a2c324822f0cae25cc0fe40698e9212ac07c8ee30a261dcc4aa804d056200741f78841105e2cfc5918b070e760d6414b81b1035e035c16f8311055a281c4cd838d0272025c66782131486042c288853914a601b43d587c50f7a23cc3f4880d05ea0fac66c84e900d215e4090410b83ca0d64591884107de03e428982b1003a01343b9874909563b8c0d88b3f052e035c16f82ad015220bc1888a07133604e41c68ccf042601145218207012e2a1453b818f160e1cec085853714fe1a3c2a886250ea6158444e455194ee2a14347806b0cfa154442b456180da145452980db0ac114de0d781b112aa2c8c2bf85370ea515fe3338bfc8aa30794022810b148629dc0d68b2301b605d452986010ade1d4c342862107f613a6583851509d5084e53b818f150a255439d84e11022150c3238d010b4215bc3a986850e160a245c08a610aa62e0c244889c81af03e425582b1009a144c3b98a850e923b8c0f28a77031e0fbc4178b3f1646) (ReplayFast.packedGroup 6 0x66401a8723116608fc548872b0c7a081610289d6847f0c7401a8199010e22cc0d8823f0e5618d45a4423f9c961e1c118c51714a1086639186410e5508163c489cc810f021c0f7c7231dc9021e38e8723010e3b320f6c37d14a9021e0f7871d010e136c0f68897092e12942a1818f1d5a181402d82050e02115422585e312ce244c109c0131c1d08160f6831d03de1c7404384db112e063c2a18605092e12942b78e11039606643198647040a316c10980a9021a030c10c84e3053a343462e42058cf6215c37a817707c107b618e81ed0e3a021c26d818f0a86181444b84a50ade066401a836507ba0e7400484c70e0218cc32382050152084e1be8a570ee62952043c5431cb607bc0c78035063a3bc42708d01010e167438f80bd040907be39181ef10221c747664205857204342808eb9069507be18e87230b7e170c00481ed0e3a22120f6c543031e138415a8d0083970c7438e8a0903960afa0ccc19905e207b438e82be83db0664178871d14120c740e541b1831e06c20e5c18f0ee61e1c5058a05036314c44084199806a028207cc3e304860a3a043c543031e34046f782b507ba019c4398ec902ee178a042c18f063a180407c88970b8a136c0048e5b0ffd020e2e3860080cf13846f782b500cb17141024053831e321a018ced9001100be4748240805b1dac3b48f0d0b8100ae4a4871712aa020c49e802f006206644ae80870dca072c49080530782084c4a68609010a08fc496802b124a0c94145802d104e2b6c318862d0d6e18cc31d8da70e1230ac49c89490d3e135c3988a98805b24b4041893d005e00b42ad82c912520a740d889308057019c017802b00ca00b431e881911221edc40b81ef03da08c413b880f106e0b2c164829d072d08fe18883a518d10216041893d010a249417882fd125a119c4944085810624f411f892d05ce0214494423f81ba08fc5b34053926a25541668935039624844aa8087010624f40cc895d005e00b401885c71a5607dc4968931070a014c23f882712b22b6c15e41cb92aa021c0cc895d056224d43cb894503ee0b8c498892d070a072a171c955033225744a5808683972554158893503960b363cb8944839700b44aa819912ba021c0e5802f0596209c56d82b1010624f401885c703ee11fc4ac82bd8ed22c7c35b894d0c1218c2158c083127a06644ae808705620af473a85c0857b06643b6895c8563021c041893d0332257454f873084271b2c10941cb81d20bcc17f8303060a24b44948935124a06ee4748374810f06644ae8083127a254404389210f2a24d40dd8635010624f4016803107060e94398839f125a325c49882f3129a0a747134087833225744a88083127a021c49c853d039508fe4cb85c08397020c49e87930f2a251449a85c7164a1da40c7844b0e61021e4a8863503322574041893d0f262514695892d0396021c117c52b0e55021e017802d010d072e16f89510c6a020c49e819912ba00bc01882e705da24a449a81b112620a740e58bcf0c5e253435b8213992e1cc43b541cb92a206644ae8083127a00bc0168891102e0b341c181bb8f262c944a241b186ca348c30c85c081f317245d94087916e22c456d8ab11c562062041c9490e2e255404185170f75020e0d88955129218d44a880830d1e2534304871f042624a2041c0f912b206c44a4863d124a18ec49c863512a2072c4ae80871282020c0dd4213810e250407c89590e72072c4ae802f006221a44368bfd009a2b6c14a89310c6224b435b8bdc837713cc28b8b090af221a458384eb07f618840dd89290f1633f40268935124224c46d3828b073e02243688c551285072e0e5819912a906c60d8895503971c5c4a441b18a2e2074304894d129206c40e5871b12b1072e39187730f0e11fc4ae843112a106c64a2871b0f1225620ccc0f90ee62562043c08712b203e638d8948810f000c4aa80bf0ee62572041c9490106255431986450c96254449c8087128a146c07c884916a61eea043c08312aa192c49c864512a218cc017803102761fe435d862f111e204c04340f99272146c266408789e6145458440838a2e02144948633005e00ac01887bb010621b417e884f15b62524492862f0c9219344a889390dd210f2042c71f1291020e3958bd30f7501a6003806391b21d1c53140618a2e14ac51b405f8446086c096812308e20172025c6531b4d012609d87491a461db43b4826b07661b441dd404780be01840248063008e012c03482b1132901a6031806100be012c0238049181e01a4109899080d303e40438965033202144ce80d712f214ac38d8999078a19241458b47010601a4031806100be012c02380490c761cac45988b7160e213c6af822f0152150475981f71e0a1efa0ccc9750f1606c208bc26d01a902160428984820b063c1928bcd169612f42ea838e81f31dcc0d840d78ca613845fb88731672050414586d10012061c457898f0c0502261458088802b00540a04089864a25ba039c07300b9020e044808312ea1dfc3ca899d12962642044c98501061e5c4ba408385c625a4034808712ca020c4c287930efa26444ce83c5051603e40e58960810b1e240d8408381ae0b8c4b480690106021411f896101121cac45c87e105e90226043896503320224326830f0c6a0c7c4c8899905162d1c0a081171531022606b81050112))) (q (q (ReplayFast.packedGroup 6 0x11040ad83531a16216c5a9806f0e2e0014526415b8e2e26ca037c35b00de2ed40ad426b8eda376448e40918e9209aa037c2d90e2e0d6c05f84410e720d4c2c087491b8a21fc5508c5b10b6228c14b886b012201bc6fe42d986b60c6429f80dd18de31a416c85d916bd0dd63c88352812f025c09c811e86b70eec1a9409181220c4c6fd8e43168a131c679406f80de37ea1a9c71714cd0b2e0968346834b06940ef4205828630620dfc0af016e0eca074c277079501263a485a101d208140df826b0f061e445ab804914d221ac1a9860914d202fc38c87171ae232dc0148b6a840b03a410280030b4908162d08205088e08b63b687690da21cc2102c5a10eda03a42d0804910d60e941c5829d074e0ea40048383163602fc22085a314d21d2403186091ac6228c444885b040a103411686eb1ae23b1438c8ae509d908b63048a6b0c72273460d871906b5081658d8a69133e2bb456140e98e9216841e28e1d078e3b9c7718a930f1202fc52c8cf701d2104c2d08b67057e02fc549820505ce279c38f8982840b168476c820516ce0afc05f8a590b5a16c447e872b116e2b6c1ba8faf08ae08b453482c105420a7c1c482ca86eb0e0c1cf833d053a3dba1aec3a918a9081631e835d040a1cc4004828b18a90d7631989870c7a2da41458204867b22cc458874515620b1a116c5a116ce0afc76c876f08ae1adc3688bfd0012208c444818309360814178835c81d31e2419e874908a60afc1d283e51a463ebc22b86b71ede29a407489e7196e17c417f835905d62054156820505160c3c533822d09ed03a6074837512b608140e3863d060a2014395445381d223f41798453053a0a547b789e715560e7c1b28c110ede2d3435b820508bf18f400c872a88a70334179845308ae0e0c5698829102e204c45d8b2f09f9115e7d7882088a703341798bfd10b2208c4598d5d0591078e0f18c410d9e19f2053c70709b2137c053800882170c4c5a2839902163a0a037c3af0ed6131c0378e1502ea05c424a44498ed621ec33d443d8d1e192433d84b50e0110b603e80790101075e13d87fd03ad109e45a8008883f10841c34413935e168c4d8416782ce0b5a009c07b00f210bc00981e2809f013c423440d9472168c51d400594b600145004257876a095a202c1c712b50fbe53f89eb05ce280a1f5c0c10ad50f961d2876e87971a2c3448236878b29b45298ed30b4602fc53042e392a627547ad8a0684b71c444588ab105e20064171825b04f50b064588b53116e2b6c16084fc87771ddc3fc42b185621fa21d9c28d046d011e0238518805700ac0238878875b011c0158616872f011c01588f281f700ac02380fa815b00ac02380ac803300ac0238018871f011c01584808387011c01581c2801700ac023800a8703011c3ac43798056011c2594377808e164a163c047058d000601580008687011c2c44339808e00ac3e9432b808e00ac267431f8056011c5ba40c58056011c06242f5808e00ac5d542e380561b9a166c02b008e1562165c047177d0af60238cbe856f00ac0238cb2856b011c0158c20856300ac3d44293808e00ac445428f80561e9a146c02b0f3d09ee01580470f9909de023802b0f91098602387aa84bb011c3e2404f808e013a121c0470f8108fe02387a4846f011c3de41cb808e2e8a0e2c02b008e2e0a0dfca2905262892013c32b0dd6009a0dcc63f16a106c663889ce81ff150c32d40f796b22c5a07ac2d90a420b52079c6cb19e2114c6214087924e2872042c65308a900c618e80870062019c38e8723010a02fc7664085810e00c4391808480cf063c29e80671a01021638e818f0a7a00d418e8085050e019c766828f15e6136c72d406380c60de2018c0311cb6021c38e81bf0a7a0c7439182b703de08fc079811301ea0f2c0048e8f1dc503ce29e84dd01ea0024079828301ee142c284844917ea177a07ac723188e3b8a079c723001212f47714031837e1c74043853d063a1c8c0dc82b9006210ac07980ff01ea142411f81b10bb63b8a0d8c009097a177a079c7231d8603cc28481110306177c0048283070103ce39180db0a0a002476c8ee280630c740dc82b90062021c38e853d006a1c8c07985070a1603d40e281b107ba07840d582670b823b8a0e2c40508ae124c1fc41b98062016c01a81b9034e06940e5871d010e071411b85c0847f1c8c76142378e462b7476141ef8306036c08641cb810e1c7429e872303de141c60e842b00123b647614031810e00c40f7831d039617041d382370312017413d83da846f17041d3831d07b9072e29e8035063a141c60e8ab50a1210ac004871f1db20e9c20984e708be03dc1ec827b1a861dc2018c0870a7a00d439181cb030607bc11f8507046e10ac018423f8312017418e85c104f60e0211bc71f0cb103ce15c80f30a15072e043853d063a072c21584490222044c06d80bd0012017413d83e283971c74043853d063a1c8c7718ec30a0e12f42e041bf8e3a1c8c14641b181762b1c08640878e3a021a0ccc0bf063a0d94555839f047e30fc1ed8183051204d400780bb037d03e612e8236810f021c05f81cb006a0c740cc8acf031e150c0d8823f00d23d9c14e8bfd01f2396c1b984db1bde225c2e5898f092e21741f08d430cf618247a740f9817e0a3c13080f907ba0a1c7bb88730c0108fe1b28a968333) (ReplayFast.packedGroup 6 0xd2c1248680801b2ae4263821b059e09241a48d3504de0032034c12f10ae3b32019c0031dce000c05f80c715160aec37289bb14660c0c2f281f700d203cc540809909c20ca40ce87c30da200ca194c3b711ed0c663698008833b067c504409994aa148c3048a45126e18ec39588b711622b6c5a981a3013200840ce42d5874a09ae135876d05b20b5413685c085b31da46e185c0847302fc06341a7834e08e2161cc3300b90b064358a1c85671fe454642af88ca118c1d942938c4e13f2146c29b051d098e1b5839f1a461dac43a81711599031e52d8263018e0a4a0c8c30705a9058e0a1800e82bf057c0b18cda8303138429a8190818f110453080c7144e1e2c0c042058a662dba0dac2050699031e063844114c2297c3c38181836a298a063c2d9018e076c0c08a6283b71bbc37886a5166e2c3c2cb818d07be180c1378177098e00220c0c2d9018e1bc42208a610ee6299436986d110e600240c0898f115d031e2208a61055e28e40a089cb0c7a031c2b782c113ca076c0da8a63088229841578a3909c2150c60082c283b711045308867135d031e2208a61058227941578a390282272c17e84e1112e26bc15980c70a5e1caa063c2b3055e28e42708897036a298c0a089cb05822794459804d1426076c4d782c113ca102406341db836a298c220828d14c1031e2208a610a5e22e43f088b116a622dc56d88b3167e0b044f282fd05b21adc47c8a4903360df45c985850b0e031c1cb81da85670abc51c814105650abe1578a5a862730e473f42af8882298431d82af04c504861458120855f0c4c52e82af05b2110453083190e561dcc28f8a651492171c36888aa86330b6435b844114c20b044f288b3116e013456d8a1317962924146c77305190c4e16c844114c21c6c36582c314c50c3627086470e010b660da8a63088229843b982d886170c2c587859509be1a9430183d50e0d0c2e039830b166e1bf4613430b89be377c73f86ff14e101ce6f0875b1ade2cda02fc2210436017c004846d16e601ca179c39b0d190b665ff8a6485871dcc53242c18e3e296a15fc51f08420b0439542af85260abc16f844114c21e1c3b984ff14be299447489fd05e60bc44d789cb031e2f341458b4d0207040c72d42b39396110431e8a60855f2794149844114c20bfc4d782e713fa0bf44e582f9144e063c2208a610ee6355c4418a6485271104248428d82ca2992143c70d0149099e3b68aed04ad098e38d8a6284c30c2c52d41d790d22c1c59f8cfd0ea216ea0e8c3a107bd07161108008833b2d4c25888430c76108431688a3033a075c5eb8aff0015068e31d8bca82b71a3c0ad40cf8006281c3c38a088173000c15f8a068007000c60140379bae169c01b8a7f1e661b5453b868f0cf612fc11640378b4e3ccc6eb86e5153e182405f8a6114a6169c1d283c5073e28743a38087140e3ccc254838314da24346d28a9117fa1c4c3f987d1158a3d84434883f05260f9c27d85ab019615d40e280cf006e1f543eb8277051a09840e88233034500de2d383a5140e294c54880bf14c20f141cf8087143a1d1c5fe886909f6033c53687f3107e15d45868037070624346d287d105261ebc3ae83c104c602e446a83590f35098e5488da514c2294c1e2874714da24345fe87f30fa21ebc4348b0d107e0a4c27d8037019615d4067826106aa02e20f3c7531d3e02fc31241e19a6e090a0edc2ff016a2e4415782b305320a341b08236836b1c6c52d40838a72063c04141ab860a320209dc141179a1522065c4630aee154a037c3251899009e18384df09b231ec632402385162d2a002c8910a12205c5774003800a04ec3fc87790e2e28ac0018dc5000a009c065871702761fe43ba87490e32008c2fd8a748047316c220871902760ec453a80230356009414b806f10d506ae4d988a3016a216c56581da81bb27ac05a89b481971c5c38c80cb000a04ec3fc87790eea009c3a48a75036a28ac011c545000601141948023031e04440f081750356037418641b59b8a001409d87f9004e032c3a4877514ea000c22085e5147a2b2c4d989cf016a00ec17d81db171a216c432886b16a61f8c02880ed149a2ddc061850b0a1206d465c85c510ae328c00440cb8e32001409d87f90ef2009c06585fb1455078608986010c0a0a1c0a7843a835715141e6818f065204440d581e11e1605d41f086ff1bdd0786194818f084e1a620d5c545031e0ca4088802300f6136434c8def0c0e12fc261833f029e0fe415181e68217002426c85c5166903760c780dd05062c641f089f5029a078413381ab00b3004456340278e2e0014065810b0c9e138401384151b96098c02085c50b92016464642638c9e13846e582c30986104202cc0590012128c370410b800a04ec49987f88197001409d8f270ff101be189839902160b5c16a836706d230641a6826517b5001638c87171b6e3714002806f06b60d4c2c0826301960b620b2cbf9153e17040b240cb81962f82131c0bf08821ce462d8b3116ae1b2c2d085c104c600b43b582671f6e1a14341875308c2335a16cc35b017e110439c83530b021f4446380cb10d60d643a986850052056e365802c800b0d4c3c68717149a0dd40028ac30e2e01bc1ad80bf08820d4c6e2815b122e21a40128a2b087205ac435809514e5056e51e86eb145500166e2835b017e)) (q (ReplayFast.packedGroup 6 0x9f402688230d160d44194838515f6363c1dd860903a617c41488815016e0ddc44044518e3e058a08cc337066a046c08c8663041a08dc3b285b304ed0dde0d987f706ed100e210827d181621a438f8e4504210f161c183df07b6063c19641ff8046192414584d10086149413681fe845b08b416cc2a11c7908765b383a505b21144749404f869615c457d8265078a1f4410e8505013621dc45185090aaa216c21984ed080604e4027422d89f60acc19f84a5045914261e2827504ca318c79840e98232046c074422d881a08e41a58e3d0ae61a2471c86090e862bec1168ba10b42099410e8505158a026c451842110b6100c2c1884506ed141610e8f6089ff1924292870304de09a41a244fb82c61c6c1ba44f7839e3cf2274c2950582026419444e78e3e0842252c4a506520a5471c44dd8c6620aa252c1630e3e17a41088297058202641c8432187320d14721861907b6305c19040bb826a003c05d42af894a122400442a1867e1a1c18b40e78c121b0c580409f90821d0c073816b05420abc04f44d78a72093a1c7c8b10c162d4c421838e84b713542a18dee81a3034412d44cf874a319a266c6d107c910b619283e3029a0432148c2970f69096612c84090522252c216835a887b01945b2425f860e097a015c42100550cce366843c80bf0ccc02f40cb8e86032a131cba104c5132602b8696897315342f144b78a9a1672007c54d001d04d62a6813488fb153423e40c78ac6031a259c567018d030606080c68963157c0634125824a031a095c12b018d04be09780c68957164406344a58ba6031a251c5c3018d12662df80c6892f16f406344958b1e031a248c58d018d122e2c580c688f311e406344898b9e031a235c46b018d11ee23d80c688e711cc063409f8e1e027a22fc2f108bd00ae28f802a89030e9464c41ed83da09f21d6c31113250e5e3a083ac840b2dfc13e41ab8c8606aa0dfc3050409006e00d81be81ff0be42d4401f81fe115200ec01d072d000600f800088ff0e846e9426383ee098a143c1f7050d052e4c7814a88a309b4228447180b61e12098c131075d11b636d831688b7116c1084467930e0d2a099c1330681115e44d816288a7277416044499c9609f2223cf6f058111067b382c0887f3d3c19f432f865e058a21dcf4d05650fce1f9843e814302841a943b58ad20d4a148ca2f0c6a277c17f89a904b2255c20482df0e523de445f870d1a56067c51680a50e4e2e9451286b70c120a5c0c987cf0fe6288c56d8813007e2af40e38291076a34e416d85a117bd0a46148864d145510e62b280c684b3096417c8069085b1c6c51544278ada031a20ac9df0f16104e4f8827d05f228ca0f3c50f096e2db421740038006079a208c003194d00de0018036881b000c2d3413b800604ea1f7c00307dd102600187d885c7000c17143eb800619021e2c0030789021e0018086808f000c0234235800608d21f3c003171d04c60018130879b000c30f43c780061b221dec0030a4d0eee0018e848767000c79943b1800633121d7c0031ef90eae0018af68753000c766439180063b8a1c5c0031ebd0e260018aa884ab000c12a437580063b7a1b8c0031c390d6e0018d9486a7000c4ea434b800629b21a0c00314610cfe0018a7e865b000c19643298006281a18bc00315090c0e001872084fb000c54542758006290a132c00314a508760018a90842f000c2a44211800627ba0dac0031371056e0018a94813f154c2ab815d013d027627d809d19421fcc41f8554805b000c0ad802d042229da016c691036a1b2c3b4802d089108460da815b113506d60ad84311456056c0da8a790f16000c0ad8a76836b10c40fb8b1e834f194c3ed419d8ca600fc2a18da882c7000c53b415b82b61b2c56a82170b71056e365876902b61b2c3478448817f000c05f80c7078a003454589470aa503ce26d84588133000c04c8cf9075e03cc16e8265182e06740fb816303bd0676001809919f20ebc07982dd182e099411381a7186206d413e4099875e03cc16e8099035209941a082108133000c0ce80f3013206d64128f7c813306741d7834d01e60b7405f85d701323f5c1d78e2e833b03cc0ce816503ee0ebc16e81b503be09b42168e64836b0ebc1a680bf013205c46fd419d800607dc0b1c8251dcd03ce1d780bf01e606d41a240f381e60ebc05f816304d22f720b1c211044e015c60c40f3875e02fc0b1821d01e5058e75d809881e709d46fd81750b8221d45ee4099868a058c1a6406385360aba006c00d06e202fc76b400d8006003470880630d9628d404c8003001a384403186cb1ef902667278ec280bf19f402f867a80d3000c7734063801a01a4031876b1c210256621807f80063b0a031c003001a018c7a58e1080d300340318e110006194404a8ee6801b02fc1c8800d025e01fc060822300d21a0c24c83330cee11e417983ab077901a600180bf072201a4006407f817e0e44006812f00fe000c05f8ee31d9a23b442b81c080ff000c05f8391001a04ac2ae807f186e3b32006c0bf072202640798b1308f60032079c003017e026423d8b990ad5026600180bf072202641a5821b17320c5a04cc003017e0e4404c8d95000602fc72384731dc62b5c2c583ea8133000c05f8391013211e433c834d05e6365204cc56d000602fc1c8809916062e641f540998436) (q (ReplayFast.packedGroup 6 0xacc1418c4280f300a4342822d01ca31ec19f827d0c121a24345800d0b422bec03c800905062d743858703036a138401385ed0be61b4c13a8211001e355c45a83df05660b041a982df069e013431f8889119e039c3b282b501620a42072c4d9098e1c0203cc33f00f601e42e684a30b92259c159826509a20c341a982750c7e107c1d689ac815b18cc3238c6104e9021e26c8d6e801f08b401486850732003c05681191d060d1409580e500ba0a2410a80a70012131c04340e5873202b41a2811909be04d4004849908d6031a056c7eb01320e6472384df01de0d3409780ad12f6125c07280c701e611ac00440ad89be0b5c16e83d107a603cc07a8602801f1a143f5802901320acc2088163045a003c3f58099015a1924145847f0a4902b672384df0fd61c7c108827d036a0d4c17d80ad01ca03cc03286030bfa05ec288853504ea00ec05a8579021d03ce141826d0e0d039672384df0732390c16e83d319ca140c30140ad9c8e1fac04c82b3036a0cfc13285af015a0a0c5a386330c8e182407940ad8e3e08440da835305f6391c26f87eb013205b4301817b030e0f4c1ea80ad01ca2d120b6ce47073203d41e888e481eb137c3838fe90dc503be72384df06ce0e6409a822701de06a407a82dd07a603940ba8602826b0a0c134870681df0d9c11380650352180c1e98e42801f08b4014868502c61c7c1cc81b5067e3a0c1a2800f05120a0c1138c1706420b741eb816d12f600240328afc801f08441cc83df031a061c00780ee81e7367c13a40ef87320f6c187835305be0f7c0c3818d02f602b4077870709be017410a834904e204d40e382d10be61c0c265864704ea18245c281e704c903be03e894304d20b741a481351f9902b61a987eb04fa0e6405380090976131c62481df0bfa191c16e851104ea030c01d80ef0fba2c1c6bb402982c61c7c014409f8916125462880f2810f13040634029813e08b4043802902c61c6c13e82a104720acc2088329067e1a141088295016602b424584951c8e017414480f30c6619241a981cf078a2b8a079cc490e160bcc53840ad8652084414a802904720acc04f822d010e058c38d827d08220cfc150873d015a0e0c0798197036a182432a420f8c920eea0e9c12f094612ca0cbc23905661cf40c7815d032e002425181190c06137c723419780a609d40c782831a3633945a385390c66129c132415d89b2126430140f3805208e41598329015a0e541c983830422027c116808702c61c6c13e82a1067e2bec342834f06c60f2c13b84a901e6063c30a8009023304bc1a340f381e600240ff8187065a0f72079c23905060f6c27f832c815b1a141168087013e058c014871b04fa0a840598329042208e41598411067e1d3c05640b384220ca417182e50c920a2c0da8c4905e62f32056c2950e3609f4344868b04720acc39e80ad0b760ab40da818f00a609d40598295055a228c3898dcf10b6205c2d082c50c02065c3a6851100360ff427540b38c1e0cea056c23905661cf440a86091145027e0b1802904720acc71d8779068100a671e808706620ca4116833f15f61a1401482a10d1615e408c82b303a60d4c0ae80ad07961f9405980f3031a073c04f8889120e2ccc31f841704ea1384385801f0512202a079c33f010e00a4150868b02320acc0e980ad15f60f2c3f2815d082208b4342833f06520cc42bc82b306a602cc57d80f3039e027c72388890c2a241c31f8275061a1b8c263844b1022144429a81b504ca16bc75340b395f6137404f8888815b0464159815d08220a8411681d306a615e419f868b00521d243a1808706522bec34281370c12083c02e84df016603cc319864709ba2bac13a8889052a0a7c2268b07042209940568365036a18540328b3481e7137c19f860906a60acc3a18afb0e161c0414189670012131c2628445003e09d431f844d15d620ac132829f11122cd458380ad036902ce26f835302f6061c0c781b500820bbc05981470c8e102c186870b01e60a0c2628008841f04dc02d8289096e083c0bd818f036a0bbc0598147063f13845f24147836a09d41e38146841f346c33a8525014e00243798fe90c05057608c815c83ff19241458187168e19d20e9c2a10052192408c8087045a1a140ae828b02822d1c2928e470c2a07fc0c68a9c82bb1d241ad413987062f3208cc2a1010e07dc11640e999fa0842043c329045a0cfc57d86850e4e0b0404381d305b217a40b1827d023208e42bc860902d6228c3f98889102a20fc074813905161c7c596821107660c8c5e681b482730d4c0e78aeb0c6218cc31f841704ea1384186801f0ece1b441fd887300123d84408818715e60952074c6c30d8a19840748dc682330cfc2f4827d0d121a2c04382c10e4e0ca457d82b3071a04e42bc831f0e9e046209cc2c106520acc1c6833f0bd209f4344868b02c60b640e980870e4e08b42f28685082218246b18dcf11461f3c389874f0e9a2224467885b106a266c19a815d0cd2083c106813909e60ce425786311682073c1a981410e3e09d410883f107fa10dc00d84ec87e313c41f8801a8273168457d82650b6a0e5c11f813909da145412a881104e90eee26e8352870b0b940da437787ee32f219dc61100350c7e64587d10c22199c332831f0675046641888d10231074e228840904220b041a0833f0bd2) (ReplayFast.packedGroup 6 0xda067c40905c60b7c194872f065e033c502828b0c9203fc505835d021e1a7c3508a99074e002407a865713fd043e1458da718920c6207fc329021e1d7417180cf140a1024145832913b61cbc16f814713fe03fc0c780fb1631051e3be8328819f0cbc38d80ce826b047c08bc4790932031a088c473018d043e3b98a0881f72c3c1bd836b166e26fc26f8ec91cf620ec18940f594121e2419440f182221afc300405985460162044c0890ca60a2c08b40e9980a181a069c6a5166e2c3c03740b1854a0bf41da40ad9412026450f409d85e60d1a013c02705b101e612b8b2480b71db40cf86d104ad00a638d835a804f17a4013802880af16bc6da4029801e0d6a013c029129608b2010c05b00ae12da007c079045a00a434280ad00421d6c13e809d0c06180401384df09b214441088c7b07be0f74144828305be0c4402e8009036a003c1e682c101c22e340928178813b02b4342822d00421d6c0b180790052063c0da800f058202741d283a1079e149432480d31c71027671c833f0c12063c0da818d0eb609f402683590fba02742fe80b101ea0d4a058c191027502760c781b5031a05ec27084df04ea017416982890d4e0d4a010c0ad00f208b4014833f0d0a15bc0108491180a0a2404e80b102f6063c2fb85f9036a01cc07483db05be0c3c1838353042202d40a3864702c503a60c3860912961adc159838307322a9c1608d210e860a5c6e785af0a0e0992058c22d0042301414480290ade02b403c833f07be2edc1f1839918f6084418882c109b206d430280b50a2218242f88b3a813b1c2c62485f90161008613e8163015a01e411680290d0a008413a809d11d203a4078870b0a4a17e40e840f1856609d42b7827305160a241a98045023e18fc44381b5078e03c427340e9856615bc3198649008a221c0da83c701d209cc144811f1c7203c61a9827500760cfc304827d001a02d417d80d305820e646af810f10b621840bd88a30f660f740f882a701f503a6324835304ea011444381b500760f1c319833f09ce02d417d80d305820e641ef817b0bee03c422187de81a709f41ac8134813b0cfc304856f04ca1454069809d0c6619241a9816d0d6e1bd40dc8889160e03a41cc82c1009a139a074cb5d07b606d418380e882db0f9466e82b3083e047e245849500b9034e26f84d90bf231ec3c083df06a60a2437b863f00ba0f9424a841f0565027613284210a2a0cfc304856f0e161c0414582830d6e0d4c31f81b91112223c583881309d613f41fd80c30c42069404e84cd056605b420f8494813b31ec16e402182c601e41168029067e1a142708647061a2044385828301a6099412a802111d21b8a010c811036a1adc342814109c2182413e86890d1600342b78afb0952133426282b3003e05b41fd8137092a13ac1e5823f0b5e216c3f288cb16a620f43b28021013a155415b811e820311742628da881a7191c270870b050605044088041061a23a429a80d2815b01e411680290d0a02b40808163032e138432385350e160f54302419782a206441a78045110e06d40cb836706e60b0409a8210832f05440c88045110e0f1c0da835304ea18fc47482b3082226fc13e856f069e0cfc02e848b01f61c7c108837f016a390c6af81c710b6210c77a40fb807618fc57d82df060e084405a8d5f1922043c42d886505360a6442187e31b922d04076815701f506465b2830f0c92050409080430b320172080c191015a01e411680290d0a23a40cb810116ca0c3c14581a98282010c1408524832f0e841e485248203058c0568029195a003c080419182c602b41a7822d005219243238045110e06d400782c11c7204d61a9833f0c1203d2080c2c1036a0cfc3048353069e139c07ac0b505f60a42056c079045a1a1405684d901ea04040b140f58d0a08b403c80ad01ea00a426682b304ca0544208816d026a058a0b6c4d918921c041458289098a0d4c02e848b094216bc00f82750c7e22f209ac6330c92191c1a9827503721134444848b1c8e396c160895f042103d6304833e815b0cfc3048029045a23a41328079005208b434282b301ea08440138e5b02c6104408080ad0a2237bc12a41018c060eac1ea8be4815b0acc19f848b0b5e02b45a3870105061b8a07ac2b304ca0d3c03c822d067e1a1407a82c11c8e058c090841106a604d40da8255001e02d417d856f0916128467e85af10ca02b440f81010c4104d626f818f16c6180c13a863f089a122a07ac2a504ca0d3c0148c7b00f208b419f868506620a5c2f8885b102a03d40b18135036a063c1888b5d116a0a24004837f01b230fc0bc41358f3a330408cc64906a503d61a78b0f09be165430185fd031e04ec0da8cc106a501e603c816281e702d414840ef8eb630142f785ed1bc20a2426380b198f60f7a03cc71b045a00a4474822d005201e4319864701620e841418b5d078e08b413e80790c66191c3248353016203bc24b802907420a0c5ae81b50d0a046407980270bda084417d80f4823300a413e80790c66191c3248353016203bc116849704ea0e841418b5d036a00ec0c8821105f603d42b780b509da3a0443240f5842206d40078b8d058103be159841104ea0cfc30485a1117a0992058c33f0c1209d42d0822d10e601941598265082222f203cc22d00520cfc34280e518f601e435b86c10e06))))) (q (q (q (ReplayFast.packedGroup 6 0x29d204bcb07108213b404b8554822312ac088413f81ce1824210813f1b6a227c2d881ca83e315ec1ff41e783e2124459b875702562c9c0f384b280531c6c014816283f7124424b815109661eb465c81ab0a1e14e44c541ef93f2015c4fd4029805207ba0f8c49103a507be6b58a7a8357125c283406f83561a7403741e789320022097c5a117d101be24881510356125c259806f08f60dbc10d812f001203041a2826f1d69077e00d8343192106ae602849702a212cc239812b00b906462518008800f1d0400341438d36050a0a8c4970922031a09fc3fd08ca10643e3410793461032045c823011503ee14c828c806f00dc097885681e327ac4f089e30b5e3982067c2f904b102ce13981ab038e390c0ca83d106bd01be23c80c680b313644978ad7044604fc1b484bf19fe180a02ac1fb03fa194c02140378256068449780c080230044059823903bd004605982390022016413280f1006e01bc171840905be063c0a08b15179a09d41a780fb001a09f4067856f023e091411d851502a213ac02a88c70ea6009c3408f65020d05461fd810799d6058a067c40901e20b8c01b815100b2102407882df05c601bc58a818f016608e45e680fb04fa08440678e47058201344678ec9001a0e0c21d86b704de1d9400485a102de12ca067c48b1d6e057417940b380b238f4171840901e2016401b806f020e033c16080b30e920e42059c0f100b200dc20480b302c5033e02c801104ca1024171806f006e033c10880f10e72041c21d85af009a233c1c687650d6e0546268832e820f0a2c1ae810f0c92058a008c40901e22e840a882e3081203c401b806f05be06440ef8011065d004e29c8bcd162a0a2c42b86cd049617241ce81ef0a1a2cd475b810700261bcc0fe40118a722f340c7828b0c9213440f4865710ae092c03281ef0a1a10b4008842e83bf01642f48390834311ec33d419188760fbc02c80f10812003c0678211052a01bc3048191058206843a4804d06b20dd4467818f0a721b642d086010ade2daa0e8c4ad041a0ce20d2c0fb1799068602c8e3c8323016471e843b05c61024078828b006e01bc3a48375031e2f3429c82f30736112c053415185c610240788037026e01ba078c05900de0b8c20482df02a206440d082b300fe020e11c803f031e150c622808301e236ac0a784b70b9a136c6f740838a86063c6228083029e046a0d0c059032209f43ba8316823714f401f8d53023505b60b689bf112e136c587419f84360b3c17984b104f1054602c85e902a1064638d832e82a3016413a8317019e084414a840904fa0ea411c8371033e0fbc0a8819702d622220a8c19f07de01bc204805904fa0dc40c783a904ea0c5c10882e305be0b04026888903220f741f08eb7050a09fc02e809510e605447ab85cb097606820c8c05904fa0dc41d48409033e0fbc0378275062e06941d4805904fa0dc42048211009a22240cf83ef00de063c13a831703a2020c0c841d1842201344448275062e17d41278190834b0ecc2e5827d0422013444481a1966a06420cfc40900b209f41b884750751065e1cf8b250323267c13240718a7201c209ac479099204d20b9ce470595050e0a1867a82db2d2c3ad82851809053633d81c1028711cc02e407180ca01c209bc08900950476248875a808f051c0234113889e27ca07ac57902b900de01b832e81a70a2c069406f819e1cbc1c28210807b063c34d803d00de1d545be827f00ca03c2074c18f0d5a05b4358849f01d101d661286ae80b301640674037819e00dc02cc2e71b99011e29e803f02360474089800900b205342f340378d0a033c171840904220a5417281b5008e10ec03a869f0d5e1a3c006827d07de0dd4011834f131e050c09b8753006e16843af8579087211843048bd4806f01d434f827d008e10ec16f840905c600dc10880cf05ca1abc350868f001a0a2c0da818901ea126c17982c1009a233c2088764826f01d434f827d042200dc20482e3019e0b940da86af03120b7c14a804708761a84347800d051603d41f7849b05e60b0402688cf06ea04dc46388c100aa20b4667820b041a05cc3b2866b0fa105ce108804d119e21a420480cf05ca06d41718023131e014c13a8afb0b421d7c30085110a7201b4132841d047e0e5a03ac0470752033c10882e5036a00dc171840905be1aac354837b0322065c2cb8b4b04fe002403a81730ce613920cbc0470711064620480cf04220b940da86ab03120dec16f83dc823b036c08dc53d08dd011e38d8409006e0ecc17182df008e0a2c3508a98808f102401b83b3019e084417281b505c60b7c023807e81ff00fc3268612808f063c1f0814b04fe00244398bb30c06127c27240378d0a033c1718409095200dc07f82391b9a0b9c14a82e5036a1c6c006827d00fe172c0c7825b04ea05b42bc81910ede0e0c1cf82c106b21d4c46388c100aa20b419b8335023a046c10381971bde144427684eb00da1f441fe81a100360824023419789a612d434186b28323172c36a84bb17f6180a0b6c28504922d2a0a3c03f0c9a13542a18c45127e30b207fc21f006f033c171840905be0a2c324869f0d4200dc07f814704220d2c17286570369051e17184090516033c16f872f05ce195c4f340ff887617941ba40f587060e341ec8e47058100de16f8dcd0da20b9c54c870909b2) (ReplayFast.packedGroup 6 0x34e28b80d281670aec0128011000e26cc29780d2814b00a40c7853900e2019426c844b00e500f600389cf002a00a401e818f000e27a450080b1062223840298045147a221c2958bd1149a22c42d78b531a31012e1888066807b001c4e789b3002a00f4003816d0e7e27a450b852f052e034a01ec9b31402001c0b6804100520e6443789e9007a38fc270852f016a00a41b588670e5615bc45987eb160e076c59b84ef0616063409183fb0c2a0f7c00486fb0986116201ec52f00520e641b58007036228f4433872b0ade22dc3f587b303b62cdc185818d0c2a0f7c03280b2802b1c7438d81630e36029401e8011000e00a40258a93002a098c0168d6d0e4e034e71f8c5b1739012e0528087002900f638e871b007a058c0148101000e00541d28e8f1ad237343688e3f041900f60b18239002b3eb453d40078e361c7406981010052012c00a803d000e00440788a7b04c61c9c6b6813902c503c6014843114f5034e080804b007a252c53d404b800e1c745268101007a012c0a18029000e00440b18a9302a2098c6b6872701e2040402580f71b9a034c5338a010a3a26ca069c02901a604da0a8c03d14f5050e0168a7a81ef00f4130404b807a001c080802905160c3c53d802904ce0e946148480807b040400380290eba058c0258151002a050c38e803d02ce29342d78011135a14ec07b416780520dac0f3811c807b00f4393810100960544014801502c6001c38e80111ada04e20a1c17d005104e603080f198b61cda01ec04b0052040438e80110d22058c0038151002a00f429d872b11622d4c480808b03de03c4037c06f0fd613643668de081e31cfc4588ab1002235b4271891b149a07542d78380811700a43488491023a35cc045837b10ae050a025c04b0eba0ba40038a4d02c6012c08080070052054400a81670a76316c0d287270b5e1134507871d18b603c414b82150272373a0b3c02905160c3c0718015000e124423f800909b212641d5404b820200a4187828b0096215c1d1816707c1012e0f0869100520a2c383804b195e349a0d2c029061e0dac1cc8b6082fb063c0d28022800f1c7438d8101010e001c53d41519f5a058a003c1631f5a04040038029031e034c192853911c2339473f40078202021c0038a7a810f2e840144007800e04040148015051607ec187817d01c608642488151096632e4287847f0436361c0438008843307ec0808007005217a400a83c7042a00a4187821b0432114c14b89e8843700a41b58320843300a418780150bd214ec62d872b116e22c456d8a7313d2241c2f881c71c86285a10ac73f18b62ff445989b313d22cf451e41fb820200a400a80070bd214ec62d83c703f6004439f872b157622ca003c10100520054145843103c207ec0038a7a83c300a4348828b061e11fc071885716560022071c18707460f82003c0290bd214ec34883c700221cac45981e1000e215c383867b09be136423e8cb91cfe038c2fa850a800f0f1c2f480110e5622cc003807b00de35b45fe41e1967e2c1c008871113d226cc05a82ad1a82235a092c2f307bd041e3958867116615ec2bb8b3f0f6216ec11981e082031c6c074c1630e3a029638d81070052373407480b10202085462d80a50e4e04946bc8241174a0a5c12a8bfd11660862092c2150052041c08080a5074a1dac74e8b6701d208e443a821d077a3eec092421581d200a4083810116ce0e943b584c71b9a0fac11c814919e208361d68a67136615c44334101820229d20fecb25154a0e0c35b8ae2820307f40808517149907f608388ef03fa00a459285c7154a04045bd8c6b0a220db2074c029020e03a45ec8029061e0b52074ca75020e3eec0fe81010a222f240744101820e3eec0fe8c5b02b60044080823883fb11d401441cb85fe31da0cfc19f08f213220e2c56f096506ae4ff89b118ae292a0c2c52b148105f6014847f00c905b662983b480df00a41798c351a9a3014037403d805214440308255007e05b4192803c82d312440a88497035617f4249837681d31444014806101d20952083c71b020d049653e8a1b13da274c14b80b105d5025e0ab82bd199901be04b81c4800f1cfc03780068223061417f89bd031e355c21e4107820e29ea074c0e902d9041e3bd8a748117022c014409780520dac1ce875b068e048c34d408b894604442598e7f024a1a6a014c71b005101e637c866e80732c1c04b8c9d056100a6083816300521c746e680cf0072252c0ad81690e5601e4045416980521c746e680390e1a0a1c5d2829718b61c9c5cd4039805200e42888169005a2f240454169807214440148bc9007205a4393871d1ada316c2888dcd019e018412a808b09c22ff4411817d034e145c664417d9a6600a20b4c511005207dc712808b83fa04ca01cc029007200b40e540398e3a00a46e680cf18b6022c2e38b25154a00e41068d6d0e4e05f41dc8c6b02d22ff4459872b163a14ea106c0290116316c38e8dcd019e08e40b2815b02031cac459802517fa1d0c539408b98b61c740148dcd019e08e410681f71ada1c9c5fe88b301161cac3198e3f0a7600fc2a184e117ee04040d38c4300f60ee2106cc5b019e056c39588b1004a228c3a18a7d0f2a28b2104c5cb10e6095c18440798a2200a45928d2b00f200e41db83c709aa17720fec5170f2a29420e5ca2b0f2a)) (q (ReplayFast.packedGroup 6 0x2a43178c91038e00a463d82da80ef192414580e301dd004e71e821105820134467888910460d6414b85e500de13cc009833f001e1044304807703aa03cc0da80b5055a206c40a8899105a04e4093827d03a103ce24b818f0a7231bc3008329023e2b4448d820f05120d4c0e383250e5901de24b8e3d06b20e341948b6501e606d2009c49700de084416080e11c7a01344118359052e03dc03b8013036a02d41568815105a08ec08a84b30ade3242009c06f0d1e14e46378013065101de34784971c7a0d6414b838d06522d9403b81b50ade02d464840f780de1a3c71e8211009a208c14b8511078e31bc194838d00272b441a986491b4e0c9400940e19c7a0d6414b80b3067e003c30482150522231c05a812501ee06d2038c0d300e2038403085e50ee6079c6f5816d02d22ebc146863b0e5622cc45b88b1160e2cfc417895f109e2d4c09e8c890c1618346da8763022e0d541a1801b03d9045e644829703ce22340ef822b02a1038603880d3015e1794037877303ce37ac5d7825b052e02cc12281db0c1217c410d885b102a22c444c8c890e5618f446681410d0a1abc09c8127092a082c0298261090e0d0a059c64709c21a3c077831f030e128c144811f0c0501c60578ded00de034c06f80710ee605b45d781db0c1218ec29580b281bf125c3d681a3092a1aba038c0711bd901de24b8117018e32e423d850f01c22f8c06f407180de034c34781a30782125c2f2877303ce05b45d7863b0a561cac45988b7116222e459f884f15621f846448071008a233463c82010392221c0d782d30076072c06181570a1e05fc20b87ed0fe2100411f4071975e0a5c347864905160ccc0f480ef0e16061c03881af016a2e4415681ad069e18841ef83f300ed068e24b87ad063e0a2408f41a182da05a412281a303b5057631e863b138d05365238a57144218ec28f8113809a2f0a00ac28b0242391c27f86af031a057400a40ef8d1e03ba04ec037013a0da4723814d08e61b3c089409d8342027414182ae834300dc04e87a309120abc0f182f30d9e21f207ac037155a19f433d814d0342088423c836901e9027601b842708f20272158c8c1024907060e082c280f30e641a2400d801a01e201cc00d0071001e0038402809f00340274021800e0082009c0070025020e0038082854f001c25b42a5800e104a151c00708290a7e00682be817f001c05f4099800e026204ac007012900ce003803280070034001428f801a0cf2146c007126d07b600381ec850f00343d0427f800e0c9a13ec00d07cd04c6003813084f300346e74277801a20ca139c00708b5076600381d8840b001c1024271801a0e02137c007153109b60038fa08137003404d4267801a103a131c00d1ec109860038d2c832700340c9425b800e112205cc00701710966003844684af001c220424b800e10fa124c007075d09160038f108487001c1d4423b801a0e2a116c0071ed908a60038734844f001c5d34069800e01a2062c00d018901fe003807e8447003417a421f801a366a10ec00d1a89086e00687ce843300343f94215801a1f42106c00d114507ee0068bfc83df003456241e7800e24420f0c00d0aa90776006855283b7001c54041d5801a1d920e4c007141106c60038a32835f001c4dd41a5800e2a1a0c8c00714dd05f60038a8e82db001c5224169800e29520b3c00706fd054600683348287001c53c4139801a19ba093c00d0cd904960068752823b001c22b4113855e109a080c007052e0a5450f8a090e1a026207bc56f00a5029e38380a709be088445440ef90ae1c0438184d901dd02b60068007150222cc4588bfd0be20a5405640f585960022078c18d002903be141800881d3153c36e40d3800e0e4205bc297052a0b046ba8328815f001c1ad405585162ce418780e300aa07744a1806518190296003829709d1022e00686c6810f0d8c2c380b7192100de0958c37006d01ce0c788b5087901be003830280d7001c089403d8ee627ca014c56f01e900960068ac5086a3d8200ac3690249003600680078e361c740748007139e00a400a802501a610c42f4808700de138c34889e914f600f42b789bf180a01cc4338229051228044d9806b07be3c341df80a5180e2934408851715d20df451e872b08020ff4458801b1562072448d403d805200542188a7b01a601bc27185e901161a443ad8e7f007a0d3c2418511015e1caa069c5e9000e38fa057c511052e240445988b1160e2cfc4af8b5303e2223463c82ad1982090c0d780af13660a3c29c83ed185e2932039c029180a0a244df869100d60f7c06980ef074617d442b807280df00a4348806e81a700a4077860509b231ea01ec69100521d6c73f84df19ca17f40c3854b07aa3fa4004402582c6001c4e78025007a0982059c72b12be22ca01ec015004a021c01e816709c61c9c48089e914e6034c05981271401034e00a816709c6179400380290e920d3c587848301a622cc71f872a81a70a5c5838b3f18f2322415582ad035e0d0c647801a81671244014811d03b62cdc0c6815d18f60f7c18582830321021e00380b11a4100f624880290a2205a412a805300c1009600380251b9a02c400a802914e629ec3a1808704c6252c5268d6d01a5009600389cf007a0aec008873f005200540038a73004a049c50b836b0166063c30a80a5149a) (q (ReplayFast.packedGroup 6 0x2884452804d06b222cc03c8071148d01e60be807b09c2014452b85790a2e218c39589bd0c7a150c0d389d8804b00946f64051830e138401b40258026034c0c383c102a601ec00085e500de138c14b877303ce00940b6863b00a201c4295821f02d222cc30686090b922c1c0ed81f10d1e00f40d7853901b6180428680211972084c217403d80e222e43f088b3167e02d40948b91055a1004119823f04ba1fb43fd817f05a606ca012c77303ce061c2708647006e05a412d85af007a15bc012868f02820c3446686b70c7a117c1be8867039202a40d780d90622197201ec297007a0d541ab818709c200dc0b4825b0136079c0298d010c0601e40d781770cbe1a3c05a813b119a18f41be872b0aee22cc4588237167e21045a98853196a0b3457a8468807b061c270803704b605a432381e7007a15bc0128c9110c61a3c05481af02820c342a18811119a1adc0ba845f021a0c440e4403d830e138401b81690c8e014c680860300f206bc0bb868f1a0e04ec1fd804108b2188434a823c806f172429a86048027004c16080af00de034c0008211007a09d471e804d10d2208c1ac8297056615e402b82650096021c3248036810f0d4c0228c5f110e0ca2025ce3d036a0f1c5c6403d9c7a0d6414b86470af202bc01bc0ef067e009c00dc60916d5004e03780370ade004c01e8deb175e05b414b863b015e01c4295821f1166182c3068609160e2cfc0ed84eb09da1a3c42b840109a2006c63c88cc807b00f40098773012d004e01b856f0002034c03784e10c8e004c0258deb004a03bc0574025975e0a5c0be81690b5e096c03c81db0a861824012404b807a004c069806f0c8e00dc2b780010ee628844528a57009a0d644318517015e22cc4de872b102218f425c8df513b1004e069806f006e15bc02589f3144202bc0be83590c8e03bc5418609052217c405a88c1137a0494408868500260192025c0d300de00dc2b780010ee637ac5d780af052e191c27080ef03b618240b585f11112216c02587250c7a098c27688cd07f602d407f81ae8097076c4338b41035e105c0258017045900de0008037010e01ac04e814d02f902763b9816902da014631d851f16b20142043c0af00d600dc043817d012f2884523804d116601c2043c3c1006e000406985e500de1dcc0f38baf02da0a5c31d80710a56087c45988b1117218245838b3f15621f840ed81f101de192402288cd0402072444381af016a04a401d81bf0802025c0e54037815e00dc069806f0c8e0004077805300d601e612a807902fa28845c689bc80f3095427182970ee6079c0b481af048a076c2d780b50c1207bc148821504f210941ab835510ee032c15a403781a601bc05780158a6a138468085fd031a0194357801385060c7a007c1211c8e008a000c0af006e0acc108801301a601bc04e833f001e104400a860906a6021c132800104ea01142108515037218fc5f78889111e064c2d0889510260a5413384fd0652081c061807901c20d9c7238217023e137c2fe400186a6021c132809d067e18240078e3d08661384323809f036a0104000882310d2222406383290182116420b80c88183102c2038e4711fe01e40958fbf018103261cc809f04aa13f431880c31685031e14a84f68003182458388951ac6342467e812705320a6c24783e90001021e04e800f067e125c06f808704ea0f1c0da863f016a00ec06387dd111203b4415890701860ca40e38194818f02d43048b07112a049c2308d41018d00de00980d300de00dc4f980af02fa179404e8a83002a18244ec863d01ce295c28b872b116622dc45888b9160e358c56d8b530fc20a6414d8dc915f203245238db506f2058471b40c994ae05f42f28433013e26f40fc80b51a121614075800106f20322073c63d013a2a0c48a817d0bca1b9406f8087148e0f1c4de8071016a00ec45988b71172213c56d87e11b92039c16980ed02ae0cac13d841b01f6358a01bcded006e02ba059c4e1033900de03780d30026027401b80b30ee605b40d08b0500e103861cc818f062219c445a8109121e0f72059c01300de034c04e8015006e10cc04f82550ee606bc0b488cd048a076c05a863d0c1207b439588b3116e2c1c59f81fb15b6089c65a829b0336123c000409f9022063c02984990946047c2388008813b1a3c09a82f301ea215c0e9848b033e047a01bc01301a601bc24b80df006e021c1e380150ee6076c0d788cd02da2cf401d863d116e22e456d87e1168223240e540158242192400a8e47092a1abc04f4087892e063c59a85390c02137c26c811f1c8e0bcc66f4037892e1a3c01b809d11fe122c259401381a601bc00989f31442229405782b302fa01344598071148e191c1ac80df0166295c54185170c121cac10682910c7a205405a89d915b226f414581ad0f3101c631d822e8027034c03780711c7a2bec10882c1052e01344348889119e02bc07082750026099428a8421083a021c079833f001e10443048b33001a0834129820b10b60e5c036823e81e7099471e8211009a21a403780e104ea145421084fd018636d42d0841d1112208c3ee8359052e1d8c3af80f3036a085c431856f0c0205ec0c382d3023203ba079c2750a2a2bec079832915a20b1c1a9860b07fa19245e6826301de05bc0e240f3831e108428a8e3d062201dc1a9865d0c7e) (ReplayFast.packedGroup 6 0x22e40b58adb16a60a6c14a88eb13f627e409f89c0804b063c270854300a62044600898f0b9621cc3988c12803f00b448283f5149e280c4e88025052a18f4408872b0b4221cc126827080370054009800b00023734016823900de192406b81f70056007c00d402b85160412012c905149e280c51f88ad13a2147c015872a803f35b44d6816b104621a4459872b0c7628dc4fc85d113550056009800b00023734016823900de2a4c00a81690392076c0c882950ae2168c68e81af02d2168c0e481e70c120bac0f78223119a0a341c1864905160c9409b8089185609ba00ac001047200b46e680131ee2002c00a8a930f1227fc4e6801d852a0baa00ac06f000208e46e680150af21e2405c80490f95005600a839f0c920a2c192835d00ea043a00dc9b50a5e286406e8bac802b1924145832506ba043c3578189097a03540fa878904b2119c089400b8002373401682390132002c71e80a5067e009c16083590af2006a005c0010472004c01680991b9a01bc0058baf04b6076c14b82eb172e2332005c8e90015003e4d082eb1369002e1d2802d013208e4549800b001e191c395878904b218f44e68b8d051626c462a8b6901022d9a009cba10001003e459804d1ed1002e549800b0e561e24233400b916622c40268b5314222852000c0af003a0acc1088afb1c7a004c198800101a601bc00582650b5e15e40068275084214546da891f0bd621a443680b507fa210456d81b503ba003c23083530c7e107c13b833f00721a3c0a988570cf5003671e8579056609942d782110c8e00340da8255016a33f401e885b0d1e03bc41e8141030e078408a801e801b191c27082b30422014c408818f001e00541ce8171003e0cfc013841112ce1824380898f0019007e1ce86470d1e2ab40de86210816101c0b940159022014c2a1864709c2099415985af01de12e419f80270822039426186090d5e263c22a814507f6005446781d5070600360a583490622081c19482950019005671e8579160e2c8c0b584f105520492005c0d3003a0acc1088e3d002600042f2806f0dca005413a8579003e06d41e380b51abe216c4308865108620f43d9884f0fc600f43478ab7004a01940a9818703fe0e7402b860306a6008431f803b01da030c0bc8115024607846e3805d0b661184222800b1b46105c1fc812c807b38f46af885b11262bec19f802708221824045820d024e0d841b1829900c5009641e8afb1c7a1a3c077804110ae192425481c100b2017c33d835306d23a0c230847705a60ca46e3809302aa0a54062401f816e007c0b5833f0d1e2adc085839d00a1007e4448823002a09d405b8d75001e0ca41a98ad10c7e20ac1c1833f00a21a3c55b810a803b007405740178c8e13842a180b3002e00fc18a84c501fa091c02e818b028d0076009800101a6179403786e5004a24544f9801d14ae00f40a981ff13b218f400f8a47008a108428f872b116e22c401587b3109e2b6c5a98a0b15ea38dc061800b01c226f200fc17d09c2191c2bc851715d2219c39583fb137a22c400f881116a604ba01eca57122a05f401e8a470c76147c39588b311622c1c5a98e37018615e41be81f90152063c007865d13b20c440158a0a8017002c01d81cd04a218ba01ec17d0c8e03bc54185790c1200f44de81f910ce216c31e820d13b20a54090828b1416391c1cc86a6807b05f42bc864709c2295c408800f0972130c4ec801f0c7a0fec574401d804a27cc0be80130002034c0378015148e18ec00e839d00a236bc4de401d804a01bc069800100260054523863b13e605f42bc80710a56219c45989bd160e2cfc6ba818f001e042c0f8806d193a13ac50589d90c2a0ff414a834f003a0aaa012cded0002009404e80250782004c00080d30bca01bc025815303fe0e740288773035e079c0b688cd167a02d431d88b31172219c0948b3f0fc215ec1fe8cb5007a0b4a02bc39d030e137c2a38e4700be0f7447f832c80a317240c3853901b62cd4300817909be0514153404b804a0f04009800101a61794037877303ce05b431d80710a5622cc45b88b9160e2cfc56d87e103e2012c02181af016a04a41fe8051119a0b4c01d8cb50396055c01ec17f007a03ec3f740518c920a2c07781db02d6241c14a81c703920c3c101404b9aea003c085822d00fa010642b800905e60a0c07886af014d009606980130662000403784e10c8e1dcc0f3801502d2096c2d780250d1e03bc0a0830d02a6233435b863d0e5622cc45b88b1160e2b6c6d08cc70336105c01c801f0ade0fec0298226804b01bc00a81690b5e096c0f3824503b60094466863d05d61cac1c388b7116210942118adb11962d4c0e1815f03a900960908141001e0a2c72386af031a0f8c1ef830f070608a200ac0510c8e005401280570082019c0258e4707a2127202bc0150a6a191c270845d01fa10ac1538009050603c2025c811031e18540324025802a14d4090828b16720a9c0c6844b01e1004e0578025058238f4108804d10d20acc009800101a601e413a804b00ae0992025c1871c7a01344118297056617240258539166a036c043860109be0a2c21682a680f3061c1608e3d042201344118359052e01ec02882650af2218c0da8053102202cc010817502ee0d4c62f8329062219741ee814f02cd009605780130002034c012817d13e6)))) (q (q (ReplayFast.packedGroup 6 0x95401280608023001c016811d11d2316c11c88b3142e362c500400b80020a2c18d818f179a040c58a400780021c7c00140058e3e0002001cc930285000600082490006002c0088001000a084471e800704720524009801480170014003823900020c5c1088e3d0006005c005801306520a5400c833f1ac608744448353032e09d400e8579052a09940da825519fa033442d8ab116a60a4c106400b800e08e40028001042238f4160835900320a84005833e8033001c23a8002802f08e40008005042238f40068541002b0b04150833f06b2002e3048579002d001e0008242800b0004001800b03ce37ac0d28635048604040028169000e02c446680150392006412d872a8033073c45988b1003207ec55886bd01a20b2200ac00b000e23346f580b10002090c11c800502d2000c08081310482092c0d7852305d5001e00082430472002c0028169000637ac08081a50c6a079c0f2800700220724007816d003a06bc12d872b020e22cc30681fa801f18d428f801b071e1caa003c00b000a05a40008243034a18d46f5800302620c3c0078015031e06bc17f8f9a800b000c0008243001637ac0d286350b8e15041258609003e00440e480210e56144400388cd0c72073c00240078002002c0d28635003e004400182430a82092c30480210e5601bc003852f035d00860568dea800f00040c78539000e093a00fc001000635e4121400b8006002c00082730f0e26dc121823908da007c12b8013001a28145288295019a15e40eb8cfd10ce13f442d86230419007e17f8b8c801700043c38243047209cc001800b003e02c44e98241140a0a54010847516b500860e7800104e618f43c38a510486208c44488b3011e1cac27a889f08ea29f200fc001048608e43c3800b14a2000c0c7890904e60c9400a8011140a0a54118801d0b36290439588b3116e22c40268adb16a6095c57a8b95073e0a3c2d08c15015500761928082802b00041218131074a004c5c58d5707ba0a1404a88730029002e00087870486000c6958541001a00445028d6d0496002c4e9863d039e07f2005c00104e6000c121800d04ae01344598d2b002201bc3c383250016020c2cd872a802b03a40b3401382920262006c39f1649001e192818f000d002e000846d064a063c0c280078c9a011c08d400380fe00060008011000e00b46e6809900160a9406783b1067e009c16086090be2000a005c00b000e00044748010801701a4003800100220b7c16a40078002004416f80d30026084400381b505f60bdc1a98341051601bc03b81210c9206a4357826f031a31ec2ea83e2800f02bc003801304ca0acc1088e3d01a61794000801105be1b94005818f076a22d4037800d04ea011400e8b23009a0b041cc80e100ea0f7406c8015069e002401380290249007628a863f0842212c434888909f210742db875f0c5e07340f5832a802b000416f8011031e22d4005839901c20f7406c83690012215c0e0400d8002004416f80d300de004c1088e3d00a615bc00682c106b2005419f80270c12005e2f882b0802b191c4088dd901dd0036069806f0026001c006809e802701ac069800105fe02c4067800b137a000417f80b1019e004c005c28b000200445e68023031e31ec2ea864900dd001e069800b056602bc108800100220b7c03981b505f60d4c14580e300de192403b8121000e010c1e382810b3202d4032800900ba00f426c811f1add002e035800105be034c005801100e60bfc08880138ee606ba003c4e10a6a050400380550c3a0212005c0cf0545001e214842b18f6236a000c00b1c7a001c1d88001005a009c19f8dcd014a182410680039182000a005c00b0002004c0038dcd005a08e40378015036205a40ed81010c1205ac00d820d104605b440a84e104b60bac46687c310e6005c0d78033170e0f0c13640178c8e13842a1803f16c617f407e818b054d00560058007000237340168239002a095400e80990f1608d40ec8a2513ee26a43048cfd052a2c3410c40158002002c003802d002a005c3c58235144a27dc51186090c760a7a00bc001002607dc009854309c200540058001000e37340168239003e069c2e58bc0802b002c009800700023734016823900de026400f80170029007e3c58235026628344e2829705d500563c58235144a28345118609052e006a005c0011b9a001c00a81b1002605945d78351020200b40ed85c7047201bc30480ad0be20a440388815016a05b415581af0c8e1eb45b181ad0042062c00540158002004c0b285c7000e373411c8015003a0f1c270818103e600da00ec78b141a2e344d440158002004c2e385391b79004e0038068801f076c30480ac80171abc61e805c800f00046e6806f0016004c00782650652005411c802d067e02940b58823003a06d400380c704ea035c1a9401d805a0cfc11c802504ea08941a986490055005611c8e3d069615cc0168027067e0294304821510ee231c05f812508c60d84027400f8026002c0008dcd002a003c0b481c90472040401681db0c1205ac411801b02da035c01288cd018e06ba00dc63b050d003e00a8013001600046e6802d0472006c00f82550072182400e803b052a003c10c80b5161a15e4246403b934a36c44e0401d93f600744e44039936a36c44e8401f8472007c012806102ba1cac45988b71162) (ReplayFast.packedGroup 4 0x56400b4007801e001c00481590031001e0048249000200440098006802301a4004c0070012003c00a893b003e0044474801c8023003c0048015003e1e24008401d8f0e008200ac0050286003c0048007002a00bc05082f114010056004800f002a001c1d2800f05be09aa00ac78900290026000871f001e00740048f72803b001400dc143003a002e000800700161c7c08e40098002001c00481bb074a01fc104876c8013001c004801b00fd00260468485099e0022010c9b7060a274a00fc8cd060a06ba00cc1b105da072200bc1b10602233200ac9cd05e227fa008c9cd060a26c2007c019001e005c0b4800700222ebc00a8249035e148c0d28635003e0724066829d0e5622cc458802103f5007e00081a50c6a256c0a481c704fe3a6c10240178032003c0d78011175e005400382490002069431a82390a8209fc0ed852f0e560b8445b829d15b607242028204801f004400c8baf002a001c12481a503ce08e400b801b003e05b40e4800f02d10066000871f003100865588b530525007e0c784d6803b1e1c53a401b8002063c18e83a504be2e2a00cc787002229d200bc001006200d4017400f853a003a00ac07f0023004400281428023001400881588027082402d4011802238fc003853b01ae1e245334011800e0474008872b1742)) (q (ReplayFast.packedGroup 3 0x2c02481aa801b1e1c0058007005a0244098807f13a624241cf800f001a2814621870514a21adc22f4011992600441248c930022001c0fb80688023001c00580150022006c1cf80a30002006400b8013003a30243b5401d805a11d403f400f87360884000400b8016003c12440019a8e000200dcaab0001006677f8000802f0ae4000401586ca0002009c1b70001004618d8000801f003c00381f7001601a2007c0af0017000438f80070016006c1218001063a0d9411c8aab073e351c28080f905720f6405e81830175002e0a18001000e002c0cc8c9280130004145836515560e7c4bb400780021c7c0078009000e) (q (ReplayFast.packedGroup 1 0x60028143000e0044649800d0016024403f839f00022ffc3b684c704d21b72005c00b0022001c649800d013224ec0b282550e5622c45a981f70f12) (ReplayFast.packedGroup 0 0xa058c002814302b2000429d8e3f02b6001c00180d70011)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2444534 : (runProg 6 (evenMask 217) (s2444534,get4 s2444534 0) p2444534).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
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
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h41 h42 h50 h51 h58 h59 h64 h115 h122
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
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
  have good : Claims4 f s2444534 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3508,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1001,(R Z4070 u50 50),Z1001,Z1001⟩,(R u42 Z1704 42),(R Z2484 u128 128)⟩,⟨⟨Z315,Z3757,Z315,Z315⟩,⟨Z1196,Z4160,Z1196,Z1196⟩,(R Z1902 u69 69),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z565,(R Z3925 u50 50),Z565,Z565⟩,Z1393,(R (R Z2196 u41 41) u59 59),(R Z2906 u128 128)⟩,⟨⟨Z769,Z3997,Z769,Z769⟩,Z1533,(R u42 Z2341 42),(R u64 Z3272 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3572,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1045,Z4089,Z1045,Z1045⟩,(R u51 Z1754 51),(R Z2590 u113 113)⟩,⟨⟨(R u65 Z396 65),Z3830,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1232 57),(R u70 Z1949 70),Z2791⟩,⟨⟨(R Z602 u5 5),Z3943,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1415,Z2232,(R u122 (R Z2998 u106 106) 122)⟩,⟨⟨(R u1 Z811 1),Z4015,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1565,Z2382,Z3318⟩⟩,⟨⟨⟨Z188,Z3629,Z188,Z188⟩,⟨(R u70 Z1097 70),Z4109,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1828,Z2665⟩,⟨⟨(R Z472 u106 106),Z3873,(R Z472 u106 106),(R Z472 u106 106)⟩,Z1336,(R u71 Z2000 71),(R u51 Z2817 51)⟩,⟨⟨(R u70 Z664 70),Z3961,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1462,Z2266,(R u57 Z3118 57)⟩,⟨⟨Z895,Z4033,Z895,Z895⟩,Z1587,Z2411,Z3375⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3712,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u71 Z1144 71),Z4137,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1852,Z2703⟩,⟨⟨Z519,Z3901,Z519,Z519⟩,Z1376,Z2054,(R Z2857 u115 115)⟩,⟨⟨(R u7 Z704 7),Z3979,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1499,Z2317,(R u64 Z3220 64)⟩,⟨⟨(R Z949 u115 115),Z4051,(R Z949 u115 115),(R Z949 u115 115)⟩,(R Z1638 u128 128),Z2433,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3519,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1006,Z4075,Z1006,Z1006⟩,Z1725,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3786,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1204,Z4164,Z1204,Z1204⟩,(R u6 Z1915 6),Z2761⟩,⟨⟨Z574,Z3931,Z574,Z574⟩,Z1403,(R (R Z2219 u105 105) u123 123),(R Z2910 u128 128)⟩,⟨⟨Z777,(R Z4001 u50 50),Z777,Z777⟩,Z1540,Z2353,(R u64 Z3276 64)⟩⟩,⟨⟨⟨Z88,Z3578,Z88,Z88⟩,⟨Z1057,Z4094,Z1057,Z1057⟩,Z1774,(R (R u51 Z2615 51) u59 59)⟩,⟨⟨Z421,Z3839,Z421,Z421⟩,Z1275,Z1958,Z2796⟩,⟨⟨Z613,Z3947,Z613,Z613⟩,Z1420,(R u42 Z2236 42),(R u64 Z3071 64)⟩,⟨⟨(R u65 Z830 65),Z4019,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1570,Z2388,Z3323⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3652,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u70 Z1103 70),Z4123,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1835,Z2686⟩,⟨⟨Z480,Z3878,Z480,Z480⟩,(R Z1346 u59 59),Z2005,(R u51 Z2824 51)⟩,⟨⟨(R u70 Z673 70),(R Z3965 u50 50),(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1478 u125 125),(R Z2273 u106 106),Z3158⟩,⟨⟨Z900,Z4038,Z900,Z900⟩,Z1615,Z2415,Z3382⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3718,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u71 Z1152 71),Z4142,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1875 u5 5),Z2710⟩,⟨⟨Z527,Z3908,Z527,Z527⟩,Z1380,(R u42 Z2130 42),(R u64 Z2867 64)⟩,⟨⟨(R u71 Z720 71),Z3983,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1510,(R Z2326 u125 125),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z955,(R Z4056 u50 50),Z955,Z955⟩,(R u1 Z1647 1),Z2457,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3550,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1025 u5 5),Z4080,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1743 u106 106),(R u57 Z2506 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3792,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1213,(R u6 Z1924 6),Z2781⟩,⟨⟨Z578,Z3935,Z578,Z578⟩,Z1407,Z2223,(R u57 Z2927 57)⟩,⟨⟨Z786,Z4007,Z786,Z786⟩,Z1550,Z2363,(R u64 Z3280 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3593,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u6 Z1069 6),Z4099,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1798 u115 115),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨Z433,Z3858,Z433,Z433⟩,(R Z1294 u58 58),(R u7 Z1977 7),Z2802⟩,⟨⟨Z625,Z3951,Z625,Z625⟩,Z1428,Z2241,Z3098⟩,⟨⟨Z856,Z4024,Z856,Z856⟩,Z1575,Z2395,Z3333⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3658,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u7 Z1120 7),Z4128,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1841,Z2691⟩,⟨⟨Z493,Z3883,Z493,Z493⟩,Z1356,Z2038,Z2840⟩,⟨⟨(R u70 Z679 70),Z3971,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1482,Z2285,(R u64 Z3174 64)⟩,⟨⟨Z909,Z4043,Z909,Z909⟩,Z1624,Z2420,Z3388⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3724,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1158,Z4146,Z1158,Z1158⟩,Z1884,Z2726⟩,⟨⟨Z553,Z3912,Z553,Z553⟩,Z1384,(R (R u42 (R Z2142 u41 41) 42) u58 58),Z2889⟩,⟨⟨(R u71 Z727 71),Z3987,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1517,(R u42 Z2330 42),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z977,Z4061,Z977,Z977⟩,(R Z1661 u41 41),Z2468,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3566,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1035,Z4085,Z1035,Z1035⟩,Z1748,Z2583⟩,⟨⟨(R u1 Z376 1),Z3806,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 Z1225 57),(R u70 Z1941 70),Z2786⟩,⟨⟨Z590,Z3939,Z590,Z590⟩,Z1411,(R u42 Z2227 42),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R u1 Z798 1),Z4011,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1561,(R Z2376 u106 106),(R u64 Z3284 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3609,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u70 Z1089 70),Z4104,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1820,(R u51 Z2654 51)⟩,⟨⟨Z442,Z3863,Z442,Z442⟩,(R Z1316 u89 89),(R u71 Z1993 71),(R u51 Z2807 51)⟩,⟨⟨(R u6 Z638 6),Z3955,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1453,Z2256,(R u57 Z3111 57)⟩,⟨⟨Z884,Z4029,Z884,Z884⟩,Z1581,Z2404,Z3341⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3696,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u7 Z1129 7),Z4132,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1848,(R Z2695 u115 115)⟩,⟨⟨Z506,Z3897,Z506,Z506⟩,(R (R Z1372 u89 89) u123 123),Z2045,(R Z2853 u115 115)⟩,⟨⟨(R u7 Z695 7),Z3975,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1488,(R Z2302 u41 41),Z3204⟩,⟨⟨Z925,Z4047,Z925,Z925⟩,Z1634,Z2425,Z3425⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3739,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1190,(R Z4151 u50 50),Z1190,Z1190⟩,Z1892,Z2742⟩,⟨⟨Z559,Z3921,Z559,Z559⟩,Z1388,(R (R Z2191 u41 41) u59 59),Z2897⟩,⟨⟨Z735,Z3991,Z735,Z735⟩,Z1522,(R u42 Z2335 42),(R u64 Z3268 64)⟩,⟨⟨Z996,Z4065,Z996,Z996⟩,(R (R Z1687 u105 105) u113 113),Z2476,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3509,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1002,Z4072,Z1002,Z1002⟩,(R Z1716 u50 50),(R Z2485 u128 128)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3760,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1198,Z4161,Z1198,Z1198⟩,Z1905,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z566,(R Z3926 u50 50),Z566,Z566⟩,Z1394,Z2203,(R Z2907 u128 128)⟩,⟨⟨Z771,Z3998,Z771,Z771⟩,Z1534,(R u42 Z2342 42),(R u64 Z3273 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3574,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1048,Z4090,Z1048,Z1048⟩,(R u51 Z1760 51),(R u51 Z2597 51)⟩,⟨⟨(R u65 Z399 65),Z3833,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1237,(R u70 Z1950 70),Z2792⟩,⟨⟨Z609,Z3944,Z609,Z609⟩,Z1417,Z2233,Z3052⟩,⟨⟨Z814,Z4016,Z814,Z814⟩,Z1566,Z2383,Z3319⟩⟩,⟨⟨⟨Z189,Z3632,Z189,Z189⟩,⟨(R u70 Z1099 70),Z4110,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1830,Z2667⟩,⟨⟨Z474,Z3874,Z474,Z474⟩,Z1339,(R u71 Z2002 71),(R u51 Z2818 51)⟩,⟨⟨(R u70 Z667 70),Z3962,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1468,Z2267,(R u57 Z3122 57)⟩,⟨⟨Z896,Z4034,Z896,Z896⟩,(R u64 Z1591 64),Z2412,Z3376⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3713,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u71 Z1146 71),Z4138,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1860,Z2704⟩,⟨⟨Z521,Z3902,Z521,Z521⟩,Z1377,Z2059,(R Z2858 u115 115)⟩,⟨⟨(R u7 Z706 7),Z3980,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1500,(R (R Z2323 u105 105) u125 125),(R u64 Z3221 64)⟩,⟨⟨(R Z950 u115 115),Z4053,(R Z950 u115 115),(R Z950 u115 115)⟩,(R Z1639 u128 128),Z2434,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3521,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1013,Z4076,Z1013,Z1013⟩,Z1731,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3787,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1207,Z4165,Z1207,Z1207⟩,(R u6 Z1918 6),Z2762⟩,⟨⟨Z575,Z3932,Z575,Z575⟩,Z1404,(R (R Z2220 u105 105) u123 123),(R Z2911 u128 128)⟩,⟨⟨Z778,(R Z4002 u50 50),Z778,Z778⟩,Z1541,Z2357,(R u64 Z3277 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3579,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u6 Z1063 6),(R Z4095 u50 50),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1777,(R (R u51 Z2616 51) u59 59)⟩,⟨⟨Z424,Z3840,Z424,Z424⟩,(R Z1291 u58 58),(R u7 Z1967 7),Z2797⟩,⟨⟨Z616,Z3948,Z616,Z616⟩,Z1421,(R u42 Z2237 42),(R (R Z3076 u58 58) u59 59)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4020,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1571,Z2389,Z3327⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3653,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1105,Z4124,Z1105,Z1105⟩,Z1837,Z2687⟩,⟨⟨Z481,Z3880,Z481,Z481⟩,(R Z1347 u59 59),Z2011,Z2834⟩,⟨⟨(R u70 Z674 70),(R Z3966 u50 50),(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1479 u89 89) u125 125),(R Z2275 u106 106),(R u64 Z3160 64)⟩,⟨⟨(R u51 Z902 51),Z4039,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1616,Z2416,Z3384⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3719,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u71 Z1153 71),Z4143,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1880,Z2713⟩,⟨⟨Z550,Z3909,Z550,Z550⟩,Z1381,(R (R u42 (R Z2138 u41 41) 42) u58 58),(R u64 Z2870 64)⟩,⟨⟨(R u71 Z721 71),Z3984,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1511,(R (R Z2327 u105 105) u125 125),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z959,Z4058,Z959,Z959⟩,(R u1 Z1650 1),Z2462,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3560,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1027 u5 5),Z4081,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1744 u106 106),(R u122 Z2578 122)⟩,⟨⟨Z368,Z3801,Z368,Z368⟩,Z1214,(R u70 Z1935 70),Z2782⟩,⟨⟨Z579,Z3936,Z579,Z579⟩,Z1408,(R u42 Z2224 42),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨Z787,Z4008,Z787,Z787⟩,Z1552,Z2365,(R u64 Z3281 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3595,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u6 Z1074 6),Z4100,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1799,Z2647⟩,⟨⟨(R u42 Z434 42),Z3859,(R u42 Z434 42),(R u42 Z434 42)⟩,(R Z1295 u58 58),(R u7 Z1978 7),Z2803⟩,⟨⟨(R Z627 u69 69),Z3952,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1433,Z2243,(R (R Z3103 u123 123) u128 128)⟩,⟨⟨(R Z868 u50 50),(R Z4025 u50 50),(R Z868 u50 50),(R Z868 u50 50)⟩,Z1576,Z2396,Z3335⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3661,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u7 Z1122 7),Z4129,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1842,Z2692⟩,⟨⟨Z495,Z3888,Z495,Z495⟩,Z1365,Z2039,Z2841⟩,⟨⟨Z686,Z3972,Z686,Z686⟩,Z1485,(R Z2297 u41 41),(R Z3183 u58 58)⟩,⟨⟨(R u51 Z913 51),Z4044,(R u51 Z913 51),(R u51 Z913 51)⟩,Z1625,Z2421,Z3390⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3733,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1163,(R Z4148 u50 50),Z1163,Z1163⟩,Z1886,Z2729⟩,⟨⟨Z554,Z3914,Z554,Z554⟩,Z1385,Z2170,Z2891⟩,⟨⟨(R u71 Z729 71),Z3988,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1518,Z2332,(R u64 Z3265 64)⟩,⟨⟨Z986,Z4062,Z986,Z986⟩,(R u65 Z1670 65),Z2470,Z3486⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3568,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1039,Z4086,Z1039,Z1039⟩,(R u51 Z1749 51),(R u122 Z2585 122)⟩,⟨⟨(R u1 Z379 1),Z3813,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1226 57),(R u70 Z1944 70),Z2787⟩,⟨⟨Z596,Z3940,Z596,Z596⟩,Z1412,Z2228,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R u1 Z804 1),Z4012,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1562,(R Z2378 u106 106),(R u64 Z3286 64)⟩⟩,⟨⟨⟨Z161,Z3613,Z161,Z161⟩,⟨(R u70 Z1091 70),Z4105,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1823,(R u51 Z2655 51)⟩,⟨⟨Z450,Z3864,Z450,Z450⟩,Z1322,(R u71 Z1994 71),(R u51 Z2811 51)⟩,⟨⟨(R u6 Z650 6),Z3956,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1454,Z2257,(R u57 Z3112 57)⟩,⟨⟨Z886,Z4030,Z886,Z886⟩,Z1584,Z2406,Z3351⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3707,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u7 Z1130 7),(R Z4133 u50 50),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1849,(R Z2696 u115 115)⟩,⟨⟨Z507,Z3898,Z507,Z507⟩,(R Z1373 u123 123),Z2048,(R Z2854 u115 115)⟩,⟨⟨(R u7 Z697 7),Z3976,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1493,Z2304,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z926,Z4048,Z926,Z926⟩,(R Z1635 u128 128),Z2427,Z3432⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3749,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1191,(R Z4152 u50 50),Z1191,Z1191⟩,Z1895,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z560,Z3922,Z560,Z560⟩,Z1389,(R (R Z2193 u41 41) u59 59),Z2898⟩,⟨⟨Z739,Z3992,Z739,Z739⟩,Z1523,(R u42 Z2336 42),(R u64 Z3269 64)⟩,⟨⟨Z998,Z4067,Z998,Z998⟩,Z1693,Z2479,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3512,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1003,Z4073,Z1003,Z1003⟩,Z1720,(R Z2486 u128 128)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3763,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1200,Z4162,Z1200,Z1200⟩,(R u6 Z1912 6),Z2753⟩,⟨⟨Z567,Z3929,Z567,Z567⟩,Z1395,Z2214,Z2908⟩,⟨⟨Z772,Z3999,Z772,Z772⟩,Z1535,(R u42 Z2346 42),(R u64 Z3274 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3575,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1051 u69 69),Z4092,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u51 Z1763 51),(R u51 Z2604 51)⟩,⟨⟨(R u65 Z405 65),Z3835,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1269,(R u70 Z1951 70),Z2793⟩,⟨⟨Z610,Z3945,Z610,Z610⟩,Z1418,(R u42 Z2234 42),(R u64 Z3069 64)⟩,⟨⟨(R u65 Z821 65),Z4017,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1567,Z2385,Z3320⟩⟩,⟨⟨⟨Z190,Z3635,Z190,Z190⟩,⟨(R u70 Z1100 70),Z4111,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1831,Z2684⟩,⟨⟨Z477,Z3875,Z477,Z477⟩,(R Z1344 u59 59),(R u71 Z2003 71),(R u51 Z2819 51)⟩,⟨⟨(R u70 Z668 70),Z3963,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1476 u89 89) u125 125),Z2268,(R u57 Z3123 57)⟩,⟨⟨Z897,Z4035,Z897,Z897⟩,Z1595,Z2413,Z3378⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3715,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u71 Z1148 71),Z4139,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1869,Z2706⟩,⟨⟨Z522,Z3904,Z522,Z522⟩,Z1378,Z2060,Z2859⟩,⟨⟨(R u71 Z714 71),Z3981,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1508,(R Z2324 u105 105),(R Z3237 u59 59)⟩,⟨⟨Z951,Z4054,Z951,Z951⟩,Z1640,Z2435,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3524,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1019,Z4077,Z1019,Z1019⟩,(R Z1741 u106 106),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3789,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1210,Z4166,Z1210,Z1210⟩,(R u6 Z1920 6),(R Z2776 u50 50)⟩,⟨⟨Z576,Z3933,Z576,Z576⟩,Z1405,(R Z2221 u123 123),(R u57 Z2923 57)⟩,⟨⟨Z781,Z4005,Z781,Z781⟩,Z1547,Z2358,(R u64 Z3278 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3589,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u6 Z1065 6),Z4097,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1783,(R (R u51 Z2618 51) u59 59)⟩,⟨⟨(R u42 Z425 42),Z3841,(R u42 Z425 42),(R u42 Z425 42)⟩,(R Z1292 u58 58),(R u7 Z1973 7),Z2800⟩,⟨⟨Z618,Z3949,Z618,Z618⟩,Z1425,(R u42 Z2238 42),(R u122 Z3092 122)⟩,⟨⟨Z845,Z4022,Z845,Z845⟩,Z1572,Z2393,Z3328⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3654,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1110,(R Z4125 u50 50),Z1110,Z1110⟩,Z1838,Z2689⟩,⟨⟨Z484,Z3881,Z484,Z484⟩,(R Z1348 u59 59),Z2028,Z2835⟩,⟨⟨(R u70 Z676 70),Z3969,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1480 u89 89) u125 125),Z2276,(R u64 Z3172 64)⟩,⟨⟨(R u51 Z905 51),Z4040,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1619,Z2418,Z3385⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3721,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u71 Z1155 71),Z4144,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1881,Z2721⟩,⟨⟨Z551,Z3910,Z551,Z551⟩,Z1382,(R (R u42 (R Z2140 u41 41) 42) u58 58),Z2886⟩,⟨⟨(R u71 Z723 71),Z3985,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1514,(R (R Z2328 u105 105) u125 125),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z975,Z4059,Z975,Z975⟩,(R u1 Z1656 1),Z2463,Z3470⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3563,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1032,Z4082,Z1032,Z1032⟩,(R Z1745 u106 106),(R u122 Z2581 122)⟩,⟨⟨(R u1 Z370 1),Z3803,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1220 57),(R u70 Z1938 70),Z2783⟩,⟨⟨Z580,Z3937,Z580,Z580⟩,Z1409,(R u42 Z2225 42),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z789,Z4009,Z789,Z789⟩,Z1553,Z2369,(R u64 Z3282 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3596,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u6 Z1076 6),Z4101,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1803,(R u51 Z2652 51)⟩,⟨⟨(R u42 Z437 42),Z3861,(R u42 Z437 42),(R u42 Z437 42)⟩,Z1312,(R u71 Z1988 71),Z2804⟩,⟨⟨(R Z628 u69 69),Z3953,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1450,Z2254,(R u57 Z3106 57)⟩,⟨⟨Z873,Z4027,Z873,Z873⟩,Z1578,Z2399,Z3337⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3665,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u7 Z1124 7),Z4130,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1846,Z2693⟩,⟨⟨Z503,Z3890,Z503,Z503⟩,(R (R Z1370 u89 89) u123 123),Z2042,Z2846⟩,⟨⟨(R u7 Z688 7),Z3973,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1486,(R Z2299 u41 41),(R u122 Z3201 122)⟩,⟨⟨(R u51 Z916 51),Z4045,(R u51 Z916 51),(R u51 Z916 51)⟩,Z1627,Z2422,Z3412⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3735,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1168,(R Z4149 u50 50),Z1168,Z1168⟩,Z1889,Z2730⟩,⟨⟨Z555,Z3916,Z555,Z555⟩,Z1386,Z2179,Z2892⟩,⟨⟨(R u71 Z730 71),Z3989,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1519,Z2333,(R u64 Z3266 64)⟩,⟨⟨Z990,Z4063,Z990,Z990⟩,(R u65 Z1673 65),Z2472,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3569,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1041,Z4087,Z1041,Z1041⟩,Z1751,Z2586⟩,⟨⟨(R u1 Z382 1),Z3817,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u57 Z1229 57),(R u70 Z1946 70),Z2788⟩,⟨⟨Z599,Z3941,Z599,Z599⟩,Z1413,Z2230,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R u1 Z806 1),Z4013,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1563,(R Z2380 u106 106),(R u64 Z3289 64)⟩⟩,⟨⟨⟨Z163,Z3620,Z163,Z163⟩,⟨(R u70 Z1093 70),(R Z4106 u50 50),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1824,(R u51 Z2656 51)⟩,⟨⟨Z459,Z3866,Z459,Z459⟩,Z1325,(R u71 Z1997 71),(R u51 Z2812 51)⟩,⟨⟨(R u6 Z653 6),Z3959,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1456,Z2258,(R u57 Z3116 57)⟩,⟨⟨Z892,Z4031,Z892,Z892⟩,Z1585,Z2409,Z3372⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3708,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u71 Z1139 71),Z4135,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1850,(R Z2697 u115 115)⟩,⟨⟨Z510,Z3899,Z510,Z510⟩,(R (R Z1374 u89 89) u123 123),Z2049,(R Z2855 u115 115)⟩,⟨⟨(R u7 Z701 7),Z3977,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1494,Z2306,Z3211⟩,⟨⟨Z929,Z4049,Z929,Z929⟩,(R Z1636 u128 128),Z2430,Z3433⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3754,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1193,Z4158,Z1193,Z1193⟩,(R Z1900 u69 69),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z561,Z3923,Z561,Z561⟩,Z1390,(R (R Z2194 u41 41) u59 59),Z2901⟩,⟨⟨Z760,Z3995,Z760,Z760⟩,Z1528,Z2337,(R u64 Z3270 64)⟩,⟨⟨Z999,Z4068,Z999,Z999⟩,(R u42 Z1695 42),(R Z2482 u128 128),Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3515,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1004,Z4074,Z1004,Z1004⟩,Z1722,(R Z2487 u128 128)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3784,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1202,Z4163,Z1202,Z1202⟩,(R u6 Z1914 6),Z2755⟩,⟨⟨Z570,Z3930,Z570,Z570⟩,Z1402,(R (R Z2217 u105 105) u123 123),(R Z2909 u128 128)⟩,⟨⟨Z775,Z4000,Z775,Z775⟩,Z1538,(R u42 Z2348 42),(R u64 Z3275 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3577,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1053 u69 69),Z4093,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1773,(R u51 Z2610 51)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3837,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1274,Z1952,Z2794⟩,⟨⟨Z612,Z3946,Z612,Z612⟩,Z1419,(R u42 Z2235 42),(R u64 Z3070 64)⟩,⟨⟨(R u65 Z824 65),Z4018,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1569,Z2387,Z3321⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3641,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u70 Z1102 70),Z4112,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1833,Z2685⟩,⟨⟨Z478,Z3876,Z478,Z478⟩,(R Z1345 u59 59),(R u71 Z2004 71),(R u51 Z2823 51)⟩,⟨⟨(R u70 Z670 70),Z3964,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1477 u89 89) u125 125),Z2269,(R u57 Z3124 57)⟩,⟨⟨Z898,Z4036,Z898,Z898⟩,Z1614,Z2414,Z3380⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3716,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u71 Z1150 71),(R Z4140 u50 50),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1874 u5 5),Z2707⟩,⟨⟨Z526,Z3906,Z526,Z526⟩,Z1379,Z2061,(R u64 Z2861 64)⟩,⟨⟨(R u71 Z717 71),Z3982,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1509,(R (R Z2325 u105 105) u125 125),Z3257⟩,⟨⟨Z953,Z4055,Z953,Z953⟩,(R u1 Z1644 1),(R u64 Z2438 64),Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3545,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1022,Z4078,Z1022,Z1022⟩,Z1742,(R u57 Z2505 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3791,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1212,Z4167,Z1212,Z1212⟩,(R u6 Z1923 6),Z2780⟩,⟨⟨Z577,Z3934,Z577,Z577⟩,Z1406,(R (R Z2222 u105 105) u123 123),(R u57 Z2925 57)⟩,⟨⟨Z784,Z4006,Z784,Z784⟩,Z1549,Z2359,(R u64 Z3279 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3591,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u6 Z1067 6),Z4098,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1795 u115 115),(R (R u51 Z2619 51) u59 59)⟩,⟨⟨(R u42 Z431 42),Z3854,(R u42 Z431 42),(R u42 Z431 42)⟩,(R Z1293 u58 58),(R u7 Z1976 7),Z2801⟩,⟨⟨Z622,Z3950,Z622,Z622⟩,Z1427,(R u42 Z2239 42),(R u122 Z3093 122)⟩,⟨⟨Z847,Z4023,Z847,Z847⟩,Z1573,Z2394,Z3331⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3656,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u7 Z1118 7),Z4127,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1839,Z2690⟩,⟨⟨Z490,Z3882,Z490,Z490⟩,Z1354,Z2035,Z2836⟩,⟨⟨(R u70 Z677 70),Z3970,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1481,Z2278,(R u64 Z3173 64)⟩,⟨⟨(R u51 Z907 51),(R Z4041 u50 50),(R u51 Z907 51),(R u51 Z907 51)⟩,Z1621,Z2419,Z3386⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3722,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u71 Z1156 71),Z4145,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1883,Z2722⟩,⟨⟨Z552,Z3911,Z552,Z552⟩,Z1383,(R (R u42 (R Z2141 u41 41) 42) u58 58),Z2888⟩,⟨⟨(R u71 Z726 71),Z3986,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1516,Z2329,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z976,Z4060,Z976,Z976⟩,(R u1 Z1659 1),Z2465,Z3471⟩⟩⟩,⟨⟨⟨⟨Z35,Z3564,Z35,Z35⟩,⟨Z1034,(R Z4083 u50 50),Z1034,Z1034⟩,Z1746,(R u122 Z2582 122)⟩,⟨⟨(R u1 Z373 1),Z3805,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1223 57),(R u70 Z1940 70),Z2785⟩,⟨⟨Z586,Z3938,Z586,Z586⟩,Z1410,(R u42 Z2226 42),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨(R u1 Z795 1),Z4010,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1558,Z2371,(R u64 Z3283 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3606,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u70 Z1086 70),Z4103,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1813,(R u51 Z2653 51)⟩,⟨⟨(R u42 Z440 42),Z3862,(R u42 Z440 42),(R u42 Z440 42)⟩,(R u122 Z1314 122),(R u71 Z1991 71),Z2806⟩,⟨⟨Z633,Z3954,Z633,Z633⟩,Z1451,Z2255,(R u57 Z3110 57)⟩,⟨⟨Z882,Z4028,Z882,Z882⟩,Z1579,Z2401,Z3339⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3668,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u7 Z1127 7),Z4131,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1847,(R Z2694 u115 115)⟩,⟨⟨Z504,Z3896,Z504,Z504⟩,(R (R Z1371 u89 89) u123 123),Z2043,Z2847⟩,⟨⟨(R u7 Z691 7),Z3974,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1487,(R Z2301 u41 41),(R u122 Z3202 122)⟩,⟨⟨Z919,Z4046,Z919,Z919⟩,Z1630,Z2424,Z3417⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3737,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1187,(R Z4150 u50 50),Z1187,Z1187⟩,Z1890,Z2736⟩,⟨⟨Z558,Z3920,Z558,Z558⟩,Z1387,Z2188,Z2895⟩,⟨⟨(R u71 Z732 71),Z3990,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1520,(R u42 Z2334 42),(R u64 Z3267 64)⟩,⟨⟨Z994,Z4064,Z994,Z994⟩,(R u65 Z1679 65),Z2474,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3570,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1043,Z4088,Z1043,Z1043⟩,(R u51 Z1752 51),(R u122 Z2587 122)⟩,⟨⟨(R u1 Z385 1),Z3823,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u57 Z1231 57),(R u70 Z1947 70),Z2790⟩,⟨⟨(R Z601 u5 5),Z3942,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1414,Z2231,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R u1 Z809 1),Z4014,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1564,(R Z2381 u106 106),Z3317⟩⟩,⟨⟨⟨Z187,Z3627,Z187,Z187⟩,⟨(R u70 Z1095 70),Z4108,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1826,(R u51 Z2657 51)⟩,⟨⟨(R Z469 u106 106),Z3868,(R Z469 u106 106),(R Z469 u106 106)⟩,Z1330,(R u71 Z1999 71),(R u51 Z2813 51)⟩,⟨⟨(R u70 Z661 70),Z3960,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1457,Z2259,(R u57 Z3117 57)⟩,⟨⟨Z894,Z4032,Z894,Z894⟩,Z1586,Z2410,Z3373⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3710,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u71 Z1142 71),Z4136,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1851,Z2700⟩,⟨⟨Z516,Z3900,Z516,Z516⟩,Z1375,Z2051,Z2856⟩,⟨⟨(R u7 Z703 7),Z3978,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1496,Z2311,(R u64 Z3219 64)⟩,⟨⟨(R Z947 u115 115),Z4050,(R Z947 u115 115),(R Z947 u115 115)⟩,(R Z1637 u128 128),Z2432,Z3436⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3756,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1194,Z4159,Z1194,Z1194⟩,(R Z1901 u69 69),(R Z2750 u125 125)⟩,⟨⟨Z564,Z3924,Z564,Z564⟩,Z1391,(R Z2195 u59 59),Z2904⟩,⟨⟨Z763,Z3996,Z763,Z763⟩,Z1532,Z2339,(R u64 Z3271 64)⟩,⟨⟨Z1000,Z4069,Z1000,Z1000⟩,(R u42 Z1698 42),Z2483,Z3505⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2444534 ok2444534)
