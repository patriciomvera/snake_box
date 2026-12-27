import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2476676 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 4464643554372395663416) (lf 548899) (lf 548899)) (node (lf 97318121824421) (lf 119861129461846) (lf 97318121824421) (lf 97318121824421)) (lf 141300197744817) (lf 53332690018385)) (node (node (lf 1187977) (lf 141304224686273) (lf 1187977) (lf 1187977)) (lf 16040583343) (lf 15638077637) (lf 131407143297191)) (node (node (lf 6789122479188201341064) (lf 16643981317) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 855785096552431766) (lf 62128917192781) (lf 68726792478765)) (node (node (lf 106113677910169) (lf 16912449553) (lf 106113677910169) (lf 106113677910169)) (lf 106115557187741) (lf 14564384921) (lf 9372026984762097385646))) (node (node (node (lf 1122437) (lf 8523833451) (lf 1122437) (lf 1122437)) (node (lf 8560118009301034123428) (lf 139652607492186) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 14161584323) (lf 15504023779)) (node (node (lf 1220629) (lf 3195149) (lf 1220629) (lf 1220629)) (lf 132504104607917) (lf 58829979607107) (lf 66528037642281)) (node (node (lf 102815008776339) (lf 12885426183) (lf 102815008776339) (lf 102815008776339)) (lf 16711622839) (lf 1728707) (lf 139104396091621)) (node (node (lf 15235113123) (lf 138548666662936) (lf 15235113123) (lf 15235113123)) (lf 35738356244535) (lf 122610245001371) (lf 132507191877809))) (node (node (node (lf 237585) (lf 141304224522429) (lf 237585) (lf 237585)) (node (lf 1053937981860438178) (lf 136354877866086) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 15369543875) (lf 4280113054993776934948)) (node (node (lf 47830836371475) (lf 3211601) (lf 47830836371475) (lf 47830836371475)) (lf 12282388627) (lf 6241787981) (lf 15638241449)) (node (node (lf 14832345243) (lf 16643981319) (lf 14832345243) (lf 14832345243)) (lf 136901614182553) (lf 990910679371776148) (lf 62129856929871)) (node (node (lf 1368103) (lf 105565330604086) (lf 1368103) (lf 1368103)) (lf 140200686117051) (lf 14832853149) (lf 958515))) (node (node (node (lf 647185) (lf 141304358887615) (lf 647185) (lf 647185)) (lf 1433647) (lf 118211393151171) (lf 1062975421309026468)) (node (node (lf 7896026202252887867526) (lf 12482723845) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 103366442385556) (lf 6375989319) (lf 131407411962059)) (node (node (lf 12819112095) (lf 14362001425) (lf 12819112095) (lf 12819112095)) (lf 855787295844221082) (lf 122609976631447) (lf 132507192090831)) (node (node (lf 127005875298467) (lf 126456320278586) (lf 127005875298467) (lf 127005875298467)) (lf 9371810785588751483038) (lf 69825364451359) (lf 8389566565)))) (node (node (node (node (lf 1597573) (lf 141303956185273) (lf 1597573) (lf 1597573)) (node (lf 101716705222823) (lf 128657222615126) (lf 101716705222823) (lf 101716705222823)) (lf 141300197695665) (lf 436900847076180000)) (node (node (lf 1204243) (lf 1157564759124345024) (lf 1204243) (lf 1204243)) (lf 35737416605737) (lf 15637979273) (lf 1071984270166769830)) (node (node (lf 7969822190145161576584) (lf 17046683653) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35737953558553) (lf 132505178595533) (lf 68727060930605)) (node (node (lf 864779649745617040) (lf 92369177608216) (lf 864779649745617040) (lf 864779649745617040)) (lf 16980091067) (lf 16711884953) (lf 508967238281003056))) (node (node (node (lf 73735) (lf 8255266875) (lf 73735) (lf 73735)) (node (lf 8560118009301034107016) (lf 16107044960) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 15235342531) (lf 15772475619)) (node (node (lf 10537312403) (lf 3211535) (lf 10537312403) (lf 10537312403)) (lf 8855301943827497320592) (lf 120410282221763) (lf 128108608659625)) (node (node (lf 837756402579759250) (lf 14630469639) (lf 837756402579759250) (lf 837756402579759250)) (lf 101717107875993) (lf 14430134419) (lf 139104396091565)) (node (node (lf 55528357437477) (lf 105564391079976) (lf 55528357437477) (lf 55528357437477)) (lf 35738356211759) (lf 999920078253801626) (lf 141303419314385))) (node (node (node (lf 1286289) (lf 140754468700348) (lf 1286289) (lf 1286289)) (node (lf 4094042157) (lf 136355146301546) (lf 4094042157) (lf 4094042157)) (lf 15369609413) (lf 128108474425541)) (node (node (lf 87421443301523) (lf 3187075) (lf 87421443301523) (lf 87421443301523)) (lf 12416606357) (lf 15906480331) (lf 16712016041)) (node (node (lf 12684861589) (lf 17046683655) (lf 12684861589) (lf 12684861589)) (lf 4501284810151336230938) (lf 120960776175764) (lf 62129856897071)) (node (node (lf 56628540153895) (lf 125356540198966) (lf 56628540153895) (lf 56628540153895)) (lf 140200686117039) (lf 16980353181) (lf 974899))) (node (node (node (lf 1695889) (lf 140754603065534) (lf 1695889) (lf 1695889)) (lf 4228243495) (lf 8486466157489704943750) (lf 4353927054535982596134)) (node (node (lf 31338296188951) (lf 14630469637) (lf 31338296188951) (lf 31338296188951)) (lf 4353683833214512447510) (lf 14027448519) (lf 1071986469458690250)) (node (node (lf 14966579355) (lf 786449) (lf 14966579355) (lf 14966579355)) (lf 1548349) (lf 972895731106496662) (lf 132507192058031)) (node (node (lf 8486322021408760414342) (lf 138550948364346) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 35738356260913) (lf 122610245099679) (lf 8121147447)))) (node (node (node (node (lf 1335443) (lf 140754200232120) (lf 1335443) (lf 1335443)) (node (lf 97318121808009) (lf 139652339056726) (lf 97318121808009) (lf 97318121808009)) (lf 9445602264933595545760) (lf 1859683)) (node (node (lf 12013707411) (lf 3187075) (lf 12013707411) (lf 12013707411)) (lf 97318524526761) (lf 972891882010476680) (lf 66527500755045)) (node (node (lf 50031738740763) (lf 10200743943) (lf 50031738740763) (lf 50031738740763)) (lf 66524279136281) (lf 1728595) (lf 139104396091627)) (node (node (lf 11208532131) (lf 117657945423896) (lf 11208532131) (lf 11208532131)) (lf 12953559197) (lf 4501428942933745877018) (lf 508966138500743216))) (node (node (node (lf 1122439) (lf 563017031416119388) (lf 1122439) (lf 1122439)) (node (lf 102815948431523) (lf 126459138850916) (lf 102815948431523) (lf 102815948431523)) (lf 1613893) (lf 15772442787)) (node (node (lf 10537345173) (lf 3211569) (lf 10537345173) (lf 10537345173)) (lf 3691405347) (lf 129206509461699) (lf 16712016103)) (node (node (lf 981886983952621714) (lf 15301640199) (lf 981886983952621714) (lf 981886983952621714)) (lf 12953526425) (lf 14832787653) (lf 9298240007368016167084)) (node (node (lf 11611185315) (lf 125355600674856) (lf 11611185315) (lf 11611185315)) (lf 69823350956063) (lf 68725987057755) (lf 8892402629997261095088))) (node (node (node (lf 1417349) (lf 69826438225983) (lf 1417349) (lf 1417349)) (node (lf 15906218155) (lf 138554572243056) (lf 15906218155) (lf 15906218155)) (lf 12027664488512300269574) (lf 125909316706469)) (node (node (lf 118208171548823) (lf 1089553) (lf 118208171548823) (lf 118208171548823)) (lf 12685090965) (lf 14832738501) (lf 61030211084331)) (node (node (lf 1302559) (lf 11274616849) (lf 1302559) (lf 1302559)) (lf 103916399648939) (lf 4353854988144777773078) (lf 61030076833871)) (node (node (lf 96218610196643) (lf 136351656640566) (lf 96218610196643) (lf 96218610196643)) (lf 140200551866551) (lf 69825498701915) (lf 679987))) (node (node (node (lf 1433759) (lf 141304359002361) (lf 1433759) (lf 1433759)) (lf 11879702695) (lf 13356277897) (lf 128108608643271)) (node (node (lf 3246879172297385738248) (lf 15301640197) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 105015777091735) (lf 14966972619) (lf 1071985919098699946)) (node (node (lf 8191210140627843104918) (lf 15435874321) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860077) (lf 66526963769431) (lf 131407411994831)) (node (node (lf 26940786663461) (lf 12885688384) (lf 26940786663461) (lf 26940786663461)) (lf 292768064398032928) (lf 140202699579551) (lf 7986798679)))) (node (node (node (node (lf 1089541) (lf 8523849851) (lf 1089541) (lf 1089541)) (node (lf 101716705222793) (lf 128657491050586) (lf 101716705222793) (lf 101716705222793)) (lf 4765294659) (lf 6778806307)) (node (node (lf 14161207443) (lf 3326211) (lf 14161207443) (lf 14161207443)) (lf 132503030849705) (lf 1044953874766004360) (lf 66527500754985)) (node (node (lf 120407194837147) (lf 12214255623) (lf 120407194837147) (lf 120407194837147)) (lf 66524279021593) (lf 6107586627) (lf 130307900350669)) (node (node (lf 11476983971) (lf 126454038577176) (lf 11476983971) (lf 11476983971)) (lf 16980091053) (lf 122610379350171) (lf 132507192107185))) (node (node (node (lf 1122313) (lf 4612235521360850026556) (lf 1122313) (lf 1122313)) (node (lf 129204361715875) (lf 138553766936676) (lf 129204361715875) (lf 129204361715875)) (lf 1614019) (lf 64328745918501)) (node (node (lf 47830433718291) (lf 3162439) (lf 47830433718291) (lf 47830433718291)) (lf 1466531) (lf 1053955576194228418) (lf 16175145189)) (node (node (lf 3394471143134332141588) (lf 15704342535) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 16711622809) (lf 14832836757) (lf 9298240007367613317292)) (node (node (lf 125905692598437) (lf 136350717116456) (lf 125905692598437) (lf 125905692598437)) (lf 69823216672799) (lf 68725987057741) (lf 974965))) (node (node (node (lf 1679533) (lf 572024230268092478) (lf 1679533) (lf 1679533)) (node (lf 12684992677) (lf 139654889193596) (lf 12684992677) (lf 12684992677)) (lf 15503777987) (lf 130307497435301)) (node (node (lf 118209782145171) (lf 11274616837) (lf 118209782145171) (lf 118209782145171)) (lf 103366442500260) (lf 1695823) (lf 131407546245291)) (node (node (lf 6375858207) (lf 12482723857) (lf 6375858207) (lf 6375858207)) (lf 105015911276699) (lf 119311441748119) (lf 69826438291535)) (node (node (lf 127005338443943) (lf 117660227125306) (lf 127005338443943) (lf 127005338443943)) (lf 140200551833759) (lf 69825498701855) (lf 1728691))) (node (node (node (lf 139273) (lf 141304358969537) (lf 139273) (lf 139273)) (lf 12819226795) (lf 15638143175) (lf 128108608413863)) (node (node (lf 119307280507029) (lf 15704342533) (lf 119307280507029) (lf 119307280507029)) (lf 105015642742935) (lf 16040845519) (lf 68726792478821)) (node (node (lf 35736342732825) (lf 16107044881) (lf 35736342732825) (lf 35736342732825)) (lf 11658630518499585654812) (lf 1777879) (lf 140203773452495)) (node (node (lf 3837174995301750325284) (lf 131954281152576) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 106115691421857) (lf 1144036915530023070) (lf 66527500640313))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 545000433077911608) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 101716168335525) (lf 14362083414) (lf 101716168335525) (lf 101716168335525)) (lf 141300197744801) (lf 53332555735073)) (node (node (lf 1319057) (lf 141303956250817) (lf 1319057) (lf 1319057)) (lf 8781505959783715651750) (lf 14027366537) (lf 1071984270166999238)) (node (node (lf 7969714099905612644488) (lf 16644087928) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 855784546461073558) (lf 12396644407632502292496) (lf 68727060930661)) (node (node (lf 106113677893785) (lf 16912621692) (lf 106113677893785) (lf 106113677893785)) (lf 139101174472891) (lf 136903762043033) (lf 9372022478413690945710))) (node (node (node (lf 1220741) (lf 8523833435) (lf 1220741) (lf 1220741)) (node (lf 8560081976655523119240) (lf 15301640288) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 15235326147) (lf 15772459235)) (node (node (lf 86321931657363) (lf 3244301) (lf 86321931657363) (lf 86321931657363)) (lf 132504104607913) (lf 113813212455107) (lf 132506789404901)) (node (node (lf 120407194820755) (lf 12886007872) (lf 120407194820755) (lf 120407194820755)) (lf 106115288719529) (lf 1728659) (lf 132507057823949)) (node (node (lf 8338730055520019054755) (lf 139648178307096) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 35738356244527) (lf 120410684874907) (lf 141303419347177))) (node (node (node (lf 368657) (lf 139104127525053) (lf 368657) (lf 368657)) (node (lf 1053944579064430763) (lf 138553901154406) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1679557) (lf 4280131069392286416932)) (node (node (lf 47832446984211) (lf 3342673) (lf 47832446984211) (lf 47832446984211)) (lf 12550824099) (lf 14027432139) (lf 16712081641)) (node (node (lf 10805813397) (lf 16644104312) (lf 10805813397) (lf 10805813397)) (lf 9150449853405433495704) (lf 120960776290452) (lf 62129856929839)) (node (node (lf 30239321546787) (lf 117659958689846) (lf 30239321546787) (lf 30239321546787)) (lf 106115691372719) (lf 139103053766861) (lf 1007735))) (node (node (node (lf 9961593105864873607174) (lf 141304358756543) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288719399) (lf 127007486173379) (lf 1062977070777794724)) (node (node (lf 7896026205551489900678) (lf 12483338298) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1499191) (lf 7449731143) (lf 131407411962027)) (node (node (lf 14966595743) (lf 14362484822) (lf 14966595743) (lf 14966595743)) (lf 855787295844155546) (lf 122609976533143) (lf 132507192090799)) (node (node (lf 127005875364007) (lf 128655343566906) (lf 127005875364007) (lf 127005875364007)) (lf 9371810785588483047582) (lf 69825364418591) (lf 8523817079)))) (node (node (node (node (lf 1204359) (lf 141303956054201) (lf 1204359) (lf 1204359)) (node (lf 101716168335497) (lf 131955757547606) (lf 101716168335497) (lf 101716168335497)) (lf 141300197630113) (lf 436900847076114464)) (node (node (lf 1812127763) (lf 1157564758855909568) (lf 1812127763) (lf 1812127763)) (lf 62126769446957) (lf 15638143185) (lf 1071983720075411622)) (node (node (lf 7969822190145161560200) (lf 17046741118) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524816023607) (lf 16174948559) (lf 68726792429645)) (node (node (lf 864779649611399312) (lf 100065759117336) (lf 864779649611399312) (lf 864779649611399312)) (lf 139100906021037) (lf 16711884953) (lf 4169459615997977296944))) (node (node (node (lf 188423) (lf 8255135803) (lf 188423) (lf 188423)) (node (lf 96218878664867) (lf 16643981408) (lf 96218878664867) (lf 96218878664867)) (lf 14161633475) (lf 15504007363)) (node (node (lf 10537312403) (lf 3244303) (lf 10537312403) (lf 10537312403)) (lf 8855301943827497287824) (lf 129206375243971) (lf 136905372803303)) (node (node (lf 981871590655615122) (lf 14630838362) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614297257) (lf 14698569923) (lf 139104127590605)) (node (node (lf 95119098552483) (lf 117659019165736) (lf 95119098552483) (lf 95119098552483)) (lf 35738356211743) (lf 990912328639266970) (lf 141303419314353))) (node (node (node (lf 1417361) (lf 139104060407996) (lf 1417361) (lf 1417361)) (node (lf 11879686315) (lf 138554169589866) (lf 11879686315) (lf 11879686315)) (lf 1630279) (lf 128108474425509)) (node (node (lf 100615582834835) (lf 3219847) (lf 100615582834835) (lf 100615582834835)) (lf 12685041813) (lf 14027432133) (lf 9150666052579048063144)) (node (node (lf 14832345237) (lf 17046757502) (lf 14832345237) (lf 14832345237)) (lf 4501284809600976371738) (lf 1761367) (lf 69826572574799)) (node (node (lf 30239724199971) (lf 126456051843126) (lf 30239724199971) (lf 30239724199971)) (lf 140200686117023) (lf 1135028616763637916) (lf 1007715))) (node (node (node (lf 1302663) (lf 140754602934462) (lf 1302663) (lf 1302663)) (lf 7449468967) (lf 14027382981) (lf 4353900032388126785574)) (node (node (lf 48930482233367) (lf 14630821978) (lf 48930482233367) (lf 48930482233367)) (lf 4353710855362368028694) (lf 14966989007) (lf 1071986469458690218)) (node (node (lf 12819095703) (lf 1187936) (lf 12819095703) (lf 12819095703)) (lf 35738222026797) (lf 999917878962077846) (lf 140203907735759)) (node (node (lf 8486322024707362447494) (lf 139650460008506) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 35738222010417) (lf 140202699612367) (lf 8523800679)))) (node (node (node (node (lf 1597587) (lf 136904768684216) (lf 1597587) (lf 1597587)) (node (lf 128104984289445) (lf 14630518874) (lf 128104984289445) (lf 128104984289445)) (lf 9445602264933595480224) (lf 6913040483)) (node (node (lf 14161191059) (lf 3195139) (lf 14161191059) (lf 14161191059)) (lf 106114751783085) (lf 1044949476048404616) (lf 57731273498665)) (node (node (lf 50031738707987) (lf 10201653272) (lf 50031738707987) (lf 50031738707987)) (lf 35737953443865) (lf 6107619411) (lf 132507057873101)) (node (node (lf 11476967587) (lf 119856968712216) (lf 11476967587) (lf 11476967587)) (lf 16980123837) (lf 4501428942933745811482) (lf 132507192107241))) (node (node (node (lf 1237127) (lf 563017031416119356) (lf 1237127) (lf 1237127)) (node (lf 129204227498147) (lf 128658162139236) (lf 129204227498147) (lf 129204227498147)) (lf 55530505150531) (lf 8634112179769926238370)) (node (node (lf 1253525) (lf 3277117) (lf 1253525) (lf 1253525)) (lf 3691405331) (lf 129207314800843) (lf 136904835915945)) (node (node (lf 1286173) (lf 15301927012) (lf 1286173) (lf 1286173)) (lf 16711688377) (lf 14832787605) (lf 8855504637150434525356)) (node (node (lf 125905692565667) (lf 126455112319016) (lf 125905692565667) (lf 125905692565667)) (lf 69823216705591) (lf 53332555816989) (lf 9445818464107209818288))) (node (node (node (lf 1679493) (lf 572024230805094494) (lf 1679493) (lf 1679493)) (node (lf 11879686309) (lf 139654083887216) (lf 11879686309) (lf 11879686309)) (lf 12027736546106338197510) (lf 130307766132933)) (node (node (lf 118209782161559) (lf 1187973) (lf 118209782161559) (lf 118209782161559)) (lf 12416491669) (lf 15906480325) (lf 61030076604459)) (node (node (lf 4228128799) (lf 11275477032) (lf 4228128799) (lf 4228128799)) (lf 103916399648923) (lf 4353827965996922093590) (lf 61030076833839)) (node (node (lf 100616656707747) (lf 138550679928886) (lf 100616656707747) (lf 100616656707747)) (lf 140200551866543) (lf 69825498701911) (lf 4501537042519412064306))) (node (node (node (lf 1695903) (lf 141304359002353) (lf 1695903) (lf 1695903)) (lf 12819243183) (lf 14564335815) (lf 128108608643239)) (node (node (lf 3246879176145877778440) (lf 15301910628) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 101717107859607) (lf 16040714443) (lf 1941613)) (node (node (lf 1318945) (lf 15436226662) (lf 1318945) (lf 1318945)) (lf 68723570860061) (lf 53332287348761) (lf 131407411994799)) (node (node (lf 31338833174565) (lf 125357211287616) (lf 31338833174565) (lf 31338833174565)) (lf 292766964886405152) (lf 1144036915530088654) (lf 7986798647)))) (node (node (node (node (lf 73733) (lf 8389615723) (lf 73733) (lf 73733)) (node (lf 128105521225897) (lf 131956025983066) (lf 128105521225897) (lf 128105521225897)) (lf 5033746499) (lf 7181492323)) (node (node (lf 12013756563) (lf 3350935) (lf 12013756563) (lf 12013756563)) (lf 132504104607919) (lf 1663051) (lf 66528037642341)) (node (node (lf 102814874558611) (lf 12214919222) (lf 102814874558611) (lf 102814874558611)) (lf 12953526455) (lf 6107586579) (lf 130307900350637)) (node (node (lf 12013854883) (lf 128653061865496) (lf 12013854883) (lf 12013854883)) (lf 16980091037) (lf 121510733439179) (lf 141303419363561))) (node (node (node (lf 9739988966106397196292) (lf 563013732344234044) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 129205167055019) (lf 139653278580836) (lf 129205167055019) (lf 129205167055019)) (lf 15369543875) (lf 4280131071041755430980)) (node (node (lf 30238650343447) (lf 3211591) (lf 30238650343447) (lf 30238650343447)) (lf 1466515) (lf 1053962173398221003) (lf 132506789388457)) (node (node (lf 10805813403) (lf 15704580202) (lf 10805813403) (lf 10805813403)) (lf 106115288604825) (lf 14564237461) (lf 1957999)) (node (node (lf 15369314469) (lf 138549740404776) (lf 15369314469) (lf 15369314469)) (lf 106115691405495) (lf 68725987057693) (lf 1007733))) (node (node (node (lf 918828892453732484) (lf 572022031244836926) (lf 918828892453732484) (lf 918828892453732484)) (lf 15906218149) (lf 14430101703) (lf 1062977070778040516)) (node (node (lf 118209782210711) (lf 11275378728) (lf 118209782210711) (lf 118209782210711)) (lf 103366442500244) (lf 5436465223) (lf 130307900334283)) (node (node (lf 3468267126628559306774) (lf 12483436602) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 105015911211163) (lf 122610110881991) (lf 69826438291503)) (node (node (lf 127005875314855) (lf 119859250413626) (lf 127005875314855) (lf 127005875314855)) (lf 7084410014100092207262) (lf 52232909938767) (lf 15168323762))) (node (node (node (lf 270353) (lf 141304358904001) (lf 270353) (lf 270353)) (lf 16040452267) (lf 14564253833) (lf 131407143526599)) (node (node (lf 101715094462601) (lf 15704563818) (lf 101715094462601) (lf 101715094462601)) (lf 855785096552530086) (lf 8781650092566125297862) (lf 59930565189709)) (node (node (lf 53328528777241) (lf 16107315312) (lf 53328528777241) (lf 53328528777241)) (lf 11658900734477227884572) (lf 16711885015) (lf 140203773452463)) (node (node (lf 3837138962656239321096) (lf 136352327729216) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 141300197744829) (lf 1144036915261587614) (lf 545000433883349080))))) (node (node (node (node (node (lf 1204357) (lf 544999333566283832) (lf 1204357) (lf 1204357)) (node (lf 92919941079177) (lf 125358687682646) (lf 92919941079177) (lf 92919941079177)) (lf 141300197728441) (lf 436900847076180048)) (node (node (lf 1450129) (lf 1157564759124410608) (lf 1450129) (lf 1450129)) (lf 1450033) (lf 15638143173) (lf 1071984270166999206)) (node (node (lf 7969822190145161576596) (lf 16912449541) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1515577) (lf 12396716465226540220432) (lf 62129722662989)) (node (node (lf 725166411895472272) (lf 17046683665) (lf 725166411895472272) (lf 725166411895472272)) (lf 12685107373) (lf 2040025) (lf 1974385))) (node (node (node (lf 1351813) (lf 8523833403) (lf 1351813) (lf 1351813)) (node (lf 8560118005452542083208) (lf 15435874400) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13624729795) (lf 15369789635)) (node (node (lf 10268876947) (lf 3260685) (lf 10268876947) (lf 10268876947)) (lf 7084346957107568115856) (lf 120410416455883) (lf 136904835916005)) (node (node (lf 120409073901723) (lf 14362001415) (lf 120409073901723) (lf 120409073901723)) (lf 106115288719513) (lf 14698602707) (lf 132507057823917)) (node (node (lf 1351717) (lf 100066832859176) (lf 1351717) (lf 1351717)) (lf 35738356244511) (lf 999920078253867210) (lf 141303419347153))) (node (node (node (lf 630801) (lf 140754468831452) (lf 630801) (lf 630801)) (node (lf 1053944579064422562) (lf 139653412798566) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 15369609413) (lf 4280131071041755185188)) (node (node (lf 47832447049751) (lf 3285391) (lf 47832447049751) (lf 47832447049751)) (lf 12550824083) (lf 13758980293) (lf 136905372803241)) (node (node (lf 12684894365) (lf 16912449543) (lf 12684894365) (lf 12684894365)) (lf 1531963) (lf 118761350267028) (lf 69826572574823)) (node (node (lf 56627600613411) (lf 119858981978166) (lf 56627600613411) (lf 56627600613411)) (lf 106115691372703) (lf 139103053766813) (lf 974947))) (node (node (node (lf 1302673) (lf 140203773386943) (lf 1302673) (lf 1302673)) (lf 4228259887) (lf 127008023044291) (lf 1892455)) (node (node (lf 7896026205551422750854) (lf 12885991488) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 4353710855362368127014) (lf 7449862223) (lf 131407411765419)) (node (node (lf 10671579287) (lf 14630469649) (lf 10671579287) (lf 10671579287)) (lf 846779546229620890) (lf 999917878962176198) (lf 140203907735783)) (node (node (lf 6715398561535624495238) (lf 131953878499386) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9371806279240076607646) (lf 122610245099727) (lf 8121147495)))) (node (node (node (node (lf 1335431) (lf 140754200363224) (lf 1335431) (lf 1335431)) (node (lf 128105521160359) (lf 136353804124246) (lf 128105521160359) (lf 128105521160359)) (lf 7121298999747529801888) (lf 436900846807679008)) (node (node (lf 10134659219) (lf 1157563659344281792) (lf 10134659219) (lf 10134659219)) (lf 62126769446953) (lf 15638143113) (lf 1908841)) (node (node (lf 1269787) (lf 1105937) (lf 1269787) (lf 1269787)) (lf 31339772715033) (lf 16174948557) (lf 68726792429613)) (node (node (lf 1335331) (lf 102264782405656) (lf 1335331) (lf 1335331)) (lf 139100906021021) (lf 1794139) (lf 508967238280806448))) (node (node (node (lf 319495) (lf 2072701) (lf 319495) (lf 319495)) (node (lf 102816082665643) (lf 16912449632) (lf 102816082665643) (lf 102816082665643)) (lf 15235375299) (lf 15504007331)) (node (node (lf 1220755) (lf 3326223) (lf 1220755) (lf 1220755)) (lf 1466419) (lf 129207314784459) (lf 16175145191)) (node (node (lf 981886983952629915) (lf 786439) (lf 981886983952629915) (lf 981886983952629915)) (lf 136901614297241) (lf 14698569875) (lf 139104127590573)) (node (node (lf 11342749859) (lf 119858042454056) (lf 11342749859) (lf 11342749859)) (lf 69823350956087) (lf 999919527894007962) (lf 9445818464107210014928))) (node (node (node (lf 1679505) (lf 1153060608667254972) (lf 1679505) (lf 1679505)) (node (lf 11611234469) (lf 139653681234026) (lf 11611234469) (lf 11611234469)) (lf 56630687883331) (lf 130307497681093)) (node (node (lf 118207768879251) (lf 1105925) (lf 118207768879251) (lf 118207768879251)) (lf 12013838485) (lf 14832771277) (lf 1925227)) (node (node (lf 14832607389) (lf 10200743953) (lf 14832607389) (lf 14832607389)) (lf 105016045559979) (lf 52232775721031) (lf 69826572574767)) (node (node (lf 56628540137507) (lf 128655075131446) (lf 56628540137507) (lf 56628540137507)) (lf 105015911309487) (lf 1826911) (lf 1007699))) (node (node (node (lf 1433735) (lf 1153061708313116862) (lf 1433735) (lf 1433735)) (lf 7449600047) (lf 14564253893) (lf 4353927054535982366758)) (node (node (lf 48932092846103) (lf 786437) (lf 48932092846103) (lf 48932092846103)) (lf 105015777091763) (lf 16040730831) (lf 1071986469458493610)) (node (node (lf 14966579351) (lf 15301640209) (lf 14966579351) (lf 14966579351)) (lf 35738222026781) (lf 999917328870719638) (lf 140203907735727)) (node (node (lf 8486322024707295297670) (lf 117660629778496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 292768064666533936) (lf 140202699612319) (lf 8523800663)))) (node (node (node (node (lf 1597603) (lf 1153058409375531192) (lf 1597603) (lf 1597603)) (node (lf 101716168319113) (lf 125358956118106) (lf 101716168319113) (lf 101716168319113)) (lf 9445602264933327044768) (lf 7181475939)) (node (node (lf 10403111059) (lf 3219847) (lf 10403111059) (lf 10403111059)) (lf 132503030849709) (lf 1044953874094915720) (lf 66528037642343)) (node (node (lf 87421711769747) (lf 11274616839) (lf 87421711769747) (lf 87421711769747)) (lf 66524816023593) (lf 5839151171) (lf 132507057873069)) (node (node (lf 12013838499) (lf 10201333784) (lf 12013838499) (lf 12013838499)) (lf 139101174472877) (lf 4501428942383386017818) (lf 141303419363565))) (node (node (node (lf 1368199) (lf 563017031415988284) (lf 1368199) (lf 1368199)) (node (lf 129205167038635) (lf 131956697071716) (lf 129205167038635) (lf 129205167038635)) (lf 1459208065340948484) (lf 1876069)) (node (node (lf 1286293) (lf 3350935) (lf 1286293) (lf 1286293)) (lf 1499315) (lf 129207314768067) (lf 15638257833)) (node (node (lf 4093878299) (lf 15435874311) (lf 4093878299) (lf 4093878299)) (lf 12416524441) (lf 14161584277) (lf 9298240007368015970476)) (node (node (lf 15369281699) (lf 128654135607336) (lf 15369281699) (lf 15369281699)) (lf 69823216705583) (lf 68725718605901) (lf 9445818464106941382832))) (node (node (node (lf 1417373) (lf 572024230805094462) (lf 1417373) (lf 1417373)) (node (lf 12685025453) (lf 138555109113976) (lf 12685025453) (lf 12685025453)) (lf 13893165251) (lf 130307766132901)) (node (node (lf 100615985488019) (lf 10200743941) (lf 100615985488019) (lf 100615985488019)) (lf 12684927125) (lf 15906611405) (lf 131407546245347)) (node (node (lf 6375612447) (lf 12214255633) (lf 6375612447) (lf 6375612447)) (lf 103916399583387) (lf 4353854988144777674774) (lf 69826438324303)) (node (node (lf 127004935774371) (lf 139650191573046) (lf 127004935774371) (lf 127004935774371)) (lf 140200551866527) (lf 53332690001951) (lf 1859795))) (node (node (node (lf 1695919) (lf 141304359002305) (lf 1695919) (lf 1695919)) (lf 16040468655) (lf 15638077639) (lf 131407277777095)) (node (node (lf 84122774184073) (lf 15435874309) (lf 84122774184073) (lf 84122774184073)) (lf 105015642841255) (lf 14966972615) (lf 62129722712165)) (node (node (lf 35736342749209) (lf 15704342545) (lf 35736342749209) (lf 35736342749209)) (lf 68723839311917) (lf 66526426882073) (lf 140203773485263)) (node (node (lf 31339370061863) (lf 126456722931776) (lf 31339370061863) (lf 31339370061863)) (lf 106115691421881) (lf 1004422578034032798) (lf 7986667575)))) (node (node (node (node (lf 303109) (lf 8389615707) (lf 303109) (lf 303109)) (node (lf 128105521160329) (lf 136354072559706) (lf 128105521160329) (lf 128105521160329)) (lf 13356277955) (lf 6913024067)) (node (node (lf 14161240211) (lf 3178761) (lf 14161240211) (lf 14161240211)) (lf 106114751766697) (lf 58829979623499) (lf 62129454227497)) (node (node (lf 120407060603027) (lf 12482723847) (lf 120407060603027) (lf 120407060603027)) (lf 12416639145) (lf 1761491) (lf 139104127639757)) (node (node (lf 15235080355) (lf 131951596797976) (lf 15235080355) (lf 15235080355)) (lf 9298023808194401632412) (lf 121510733439131) (lf 132507192074417))) (node (node (node (lf 11342651529) (lf 141304224653533) (lf 11342651529) (lf 11342651529)) (node (lf 129205167022243) (lf 128658296356966) (lf 129205167022243) (lf 129205167022243)) (lf 13758931139) (lf 4280131071041755430948)) (node (node (lf 47830836387863) (lf 3342663) (lf 47830836387863) (lf 47830836387863)) (lf 12550856883) (lf 1053962173398212802) (lf 16712016101)) (node (node (lf 10537361557) (lf 16107044871) (lf 10537361557) (lf 10537361557)) (lf 136902151184553) (lf 14832672917) (lf 62129856929895)) (node (node (lf 15369347237) (lf 139649252048936) (lf 15369347237) (lf 15369347237)) (lf 106115691405487) (lf 14832853197) (lf 958563))) (node (node (node (lf 253969) (lf 4686022498755334094910) (lf 253969) (lf 253969)) (lf 15906349229) (lf 15503843527) (lf 1062977070778040484)) (node (node (lf 6715326495144419672198) (lf 12214255621) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101167016476820) (lf 6376005711) (lf 130307900334251)) (node (node (lf 10805829787) (lf 12885426193) (lf 10805829787) (lf 10805829787)) (lf 102816351084699) (lf 122610110881943) (lf 132507192090855)) (node (node (lf 100617059360931) (lf 12483035194) (lf 100617059360931) (lf 100617059360931)) (lf 9371810785588751548590) (lf 69825364451415) (lf 8389599349))) (node (node (node (lf 401425) (lf 141304224751857) (lf 401425) (lf 401425)) (lf 12819226791) (lf 15637995657) (lf 131407143526567)) (node (node (lf 119307817394325) (lf 16107044869) (lf 119307817394325) (lf 119307817394325)) (lf 855785096552530070) (lf 1712209) (lf 59930565189677)) (node (node (lf 53330676293661) (lf 16643981329) (lf 53330676293661) (lf 53330676293661)) (lf 12953559227) (lf 14564384921) (lf 8855513644349823500462)) (node (node (lf 3837174995301750325256) (lf 138551351017536) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 106115691389105) (lf 53332690051153) (lf 545000433883349048))))) (node (node (node (node (node (lf 1335429) (lf 141303956185305) (lf 1335429) (lf 1335429)) (node (lf 128104447402149) (lf 126458199326806) (lf 128104447402149) (lf 128104447402149)) (lf 141300197728433) (lf 3579091739248066953248)) (node (node (lf 1712273) (lf 1157564759124410560) (lf 1712273) (lf 1712273)) (lf 62126769446959) (lf 14564237449) (lf 1044962122311188646)) (node (node (lf 7969822186296669536392) (lf 16912523388) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953558569) (lf 14027448525) (lf 68727060930637)) (node (node (lf 864779649745649808) (lf 17046839422) (lf 864779649745649808) (lf 864779649745649808)) (lf 12685107357) (lf 1777817) (lf 508967238281003088))) (node (node (node (lf 1613957) (lf 8255266907) (lf 1613957) (lf 1613957)) (node (lf 8560118009301034123400) (lf 15704342624) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 14161600707) (lf 15369789603)) (node (node (lf 10268876947) (lf 3162383) (lf 10268876947) (lf 10268876947)) (lf 8855234388183685070992) (lf 129206509478091) (lf 15638257893)) (node (node (lf 120409073868947) (lf 14362402902) (lf 120409073868947) (lf 120409073868947)) (lf 136902151184567) (lf 14430134467) (lf 139104396091597)) (node (node (lf 55528088969251) (lf 102265856147496) (lf 55528088969251) (lf 55528088969251)) (lf 69823350956091) (lf 999920078253867162) (lf 141303419347121))) (node (node (node (lf 9887797121271134814212) (lf 140754468831420) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1417261) (lf 131957099724906) (lf 1417261) (lf 1417261)) (lf 1876165) (lf 130307766132963)) (node (node (lf 84022336846697872777953286) (lf 3252619) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12416606373) (lf 14832738507) (lf 16175145129)) (node (node (lf 14832378013) (lf 16912539772) (lf 14832378013) (lf 14832378013)) (lf 4501284810151336230954) (lf 120960373522580) (lf 62129856897103)) (node (node (lf 56628003282983) (lf 12214599734) (lf 56628003282983) (lf 56628003282983)) (lf 140200686117047) (lf 16980353229) (lf 974931))) (node (node (node (lf 1433745) (lf 140754603065566) (lf 1433745) (lf 1433745)) (lf 7449485359) (lf 127008023109831) (lf 4353927054535982596166)) (node (node (lf 1253401) (lf 14362386518) (lf 1253401) (lf 1253401)) (lf 4353710855362368126998) (lf 14027448523) (lf 129207851638955)) (node (node (lf 12819095707) (lf 14630920282) (lf 12819095707) (lf 12819095707)) (lf 855786745484361882) (lf 999917878962176150) (lf 132507192058063)) (node (node (lf 8486285992611741450374) (lf 136351925076026) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1581121) (lf 140202699612375) (lf 8121147479)))) (node (node (node (node (lf 1597575) (lf 140754200363192) (lf 1597575) (lf 1597575)) (node (lf 128104447402121) (lf 138552827412566) (lf 128104447402121) (lf 128104447402121)) (lf 9445602264933595545776) (lf 436899747296051232)) (node (node (lf 10403094675) (lf 3162371) (lf 10403094675) (lf 10403094675)) (lf 91880723694654925561987088) (lf 1044953874766020804) (lf 62129454243941)) (node (node (lf 50031738724379) (lf 1187975) (lf 50031738724379) (lf 50031738724379)) (lf 66524279136297) (lf 1080978823360118928) (lf 132507057873125)) (node (node (lf 2617548835) (lf 105563317338136) (lf 2617548835) (lf 2617548835)) (lf 12953559213) (lf 4501428942933745877066) (lf 508967238012370992))) (node (node (node (lf 581639) (lf 68727329366077) (lf 581639) (lf 581639)) (node (lf 129204361732267) (lf 17046683744) (lf 129204361732267) (lf 129204361732267)) (lf 8338874188302428700867) (lf 15772442819)) (node (node (lf 10537345173) (lf 3162391) (lf 10537345173) (lf 10537345173)) (lf 3959873587) (lf 120410416439491) (lf 132506789404841)) (node (node (lf 981886983818403986) (lf 1106016) (lf 981886983818403986) (lf 981886983818403986)) (lf 12953526441) (lf 14564352149) (lf 9298240007368016167116)) (node (node (lf 125905424130211) (lf 11275075624) (lf 125905424130211) (lf 125905424130211)) (lf 69823350956079) (lf 1810525) (lf 9445818464107210014896))) (node (node (node (lf 1286277) (lf 2089087) (lf 1286277) (lf 1286277)) (node (lf 12684992683) (lf 136355548954736) (lf 12684992683) (lf 12684992683)) (lf 56630687948871) (lf 130307497681061)) (node (node (lf 100615985504407) (lf 1106053) (lf 100615985504407) (lf 100615985504407)) (lf 12685090981) (lf 15906513101) (lf 61030211084363)) (node (node (lf 8117414157133615939732) (lf 10201735192) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105016045559963) (lf 4353854988144777773126) (lf 69826438324327)) (node (node (lf 56628540203047) (lf 131953610063926) (lf 56628540203047) (lf 56628540203047)) (lf 105015911309471) (lf 53332690034775) (lf 1007667))) (node (node (node (lf 1695879) (lf 140203706269886) (lf 1695879) (lf 1695879)) (lf 11879702699) (lf 15637995717) (lf 4353927053985891008550)) (node (node (lf 3246879176145877778452) (lf 1089632) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 105015777091751) (lf 13893198023) (lf 1062978719843958954)) (node (node (lf 14966841503) (lf 15302008932) (lf 14966841503) (lf 14966841503)) (lf 68723839311931) (lf 1777753) (lf 140203773485287)) (node (node (lf 1384489) (lf 119859653066816) (lf 1384489) (lf 1384489)) (lf 292768064666533920) (lf 140202699579599) (lf 8523800631)))) (node (node (node (node (lf 873787397950718084) (lf 1153058409375531192) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 128105521160357) (lf 126458467762266) (lf 128105521160357) (lf 128105521160357)) (lf 9445602263833815416992) (lf 6778806339)) (node (node (lf 12013723795) (lf 3227907) (lf 12013723795) (lf 12013723795)) (lf 106114751783081) (lf 1044953874766020744) (lf 62129454243881)) (node (node (lf 102815008792731) (lf 11275395112) (lf 102815008792731) (lf 102815008792731)) (lf 66524816023577) (lf 5839151123) (lf 139104127639781)) (node (node (lf 15235063971) (lf 125354526933016) (lf 15235063971) (lf 15235063971)) (lf 139101174472861) (lf 122610379350219) (lf 132507192107217))) (node (node (node (lf 1630343) (lf 563017030879117372) (lf 1630343) (lf 1630343)) (node (lf 102816082649251) (lf 136354743648356) (lf 102816082649251) (lf 102816082649251)) (lf 13758931139) (lf 59930430971941)) (node (node (lf 1237015) (lf 3227973) (lf 1237015) (lf 1237015)) (lf 1532083) (lf 981897982156300482) (lf 136905372803301)) (node (node (lf 4093911069) (lf 15436144742) (lf 4093911069) (lf 4093911069)) (lf 16711622825) (lf 14832836805) (lf 9298226494919463764140)) (node (node (lf 11611218085) (lf 131952670539816) (lf 11611218085) (lf 11611218085)) (lf 69823216705567) (lf 68725718605853) (lf 9445818463007429755056))) (node (node (node (lf 1679517) (lf 572024230804963390) (lf 1679517) (lf 1679517)) (node (lf 15906250925) (lf 139654620758136) (lf 15906250925) (lf 15906250925)) (lf 14430036163) (lf 128108474179749)) (node (node (lf 118208171532435) (lf 10201636888) (lf 118208171532435) (lf 118208171532435)) (lf 846777896962130068) (lf 8707854109071898132676) (lf 131407546245323)) (node (node (lf 2080595991) (lf 12215001142) (lf 2080595991) (lf 2080595991)) (lf 105015911276715) (lf 4353854987594686316566) (lf 69826438324271)) (node (node (lf 100617059377319) (lf 105565599039546) (lf 100617059377319) (lf 100617059377319)) (lf 140200551833775) (lf 69825498701903) (lf 1859763))) (node (node (node (lf 927837191354318982) (lf 141304358969585) (lf 927837191354318982) (lf 927837191354318982)) (lf 11745452199) (lf 14027382921) (lf 131407277777063)) (node (node (lf 101715094462613) (lf 15436128358) (lf 101715094462613) (lf 101715094462613)) (lf 105015642841239) (lf 16040714439) (lf 68727060930667)) (node (node (lf 53330676293663) (lf 15704662122) (lf 53330676293663) (lf 53330676293663)) (lf 68723839311901) (lf 66526963769369) (lf 140203773485231)) (node (node (lf 57727649128487) (lf 128655746220096) (lf 57727649128487) (lf 57727649128487)) (lf 106115691421873) (lf 1144036915530088606) (lf 2039929)))) (node (node (node (node (lf 565253) (lf 8389615675) (lf 565253) (lf 565253)) (node (lf 6789194545579406164104) (lf 138553095848026) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13624713411) (lf 6913024035)) (node (node (lf 7748434236364146507923) (lf 3178765) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030833321) (lf 58829979639883) (lf 66527500738601)) (node (node (lf 120409073885339) (lf 12483354682) (lf 120409073885339) (lf 120409073885339)) (lf 12416639129) (lf 1794259) (lf 139104127639725)) (node (node (lf 12013887651) (lf 136349643374616) (lf 12013887651) (lf 12013887651)) (lf 1564735) (lf 121510733373595) (lf 141303419363537))) (node (node (node (lf 6198790635083801870468) (lf 141304224653501) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 837765199746654370) (lf 131956831289446) (lf 837765199746654370) (lf 837765199746654370)) (lf 125907840311491) (lf 3984965149814424109092)) (node (node (lf 47832447000599) (lf 3178833) (lf 47832447000599) (lf 47832447000599)) (lf 12282388643) (lf 5436448837) (lf 136904835899561)) (node (node (lf 12684861595) (lf 16107233392) (lf 12684861595) (lf 12684861595)) (lf 136902151184537) (lf 120960776290500) (lf 69826572574827)) (node (node (lf 8412490009117514285188) (lf 102266795671606) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691405471) (lf 16980353243) (lf 958547))) (node (node (node (lf 385041) (lf 141304358887647) (lf 385041) (lf 385041)) (lf 8707709976289488486564) (lf 15503909063) (lf 1044961022799544484)) (node (node (lf 7895918115861830975622) (lf 12214902838) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 103366039732372) (lf 5302214727) (lf 130307900137643)) (node (node (lf 10805829783) (lf 12886089792) (lf 10805829783) (lf 10805829783)) (lf 855787295844221098) (lf 119311441649815) (lf 140203907735787)) (node (node (lf 127005338427555) (lf 125356808634426) (lf 127005338427555) (lf 127005338427555)) (lf 9371810785588751548574) (lf 52232909938719) (lf 8121131109))) (node (node (node (lf 663569) (lf 141304224751809) (lf 663569) (lf 663569)) (lf 16040452263) (lf 14564335813) (lf 127008828350631)) (node (node (lf 101715094446217) (lf 16107217008) (lf 101715094446217) (lf 101715094446217)) (lf 828762948696850582) (lf 62128917192783) (lf 68726792478797)) (node (node (lf 53330676293657) (lf 16644186232) (lf 53330676293657) (lf 53330676293657)) (lf 106115557187757) (lf 16711885015) (lf 9372026984762365821102)) (node (node (lf 3837174995301750308872) (lf 139650862661696) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 141300197744825) (lf 53332690051105) (lf 545000433883217976))))))
set_option maxRecDepth 524288 in
private def p2476676 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ba256ecacf15b60d7456e8af315b62b3c11a896b11de050457ac5c700b52b6e57c8acf15ba2b6c2d68a13104628bc40e8a2d15ea2bec41e886695f72be456e8adb0b5a284c4118a2f103a28b43dd86e9108e18a443a887310e221bc51289f1145228ac1e889c706162a2257cc92f12d62b7456d85ad1426208c5178acd07aa2bda57acaf510961b644374af586ae2bce4258af18dba1f6a56dcadd159e08ec11e823515b6284c411881d145e28b45798af515e22be4431884895f32b7457bc2b706c12bd636c885f108d2bce3eb86dd108e218c1b04af18dd220f44348aef86ae1f6a56dc96b125e23bc2d58aed145e20645168adb0b8a016a56ecacf047608f44b5892f11de0d5456e8a2f071228b440e8a1315a216b4576c5ed0bd601da575c6290fb52ba63af886895cf171c4224add959e0d5411e823512d624bc4778819104628b4509838d00b62b6e2e185ab15a314b42958016959f25ac4778acf15a21f543eb836515b62b745178819104628b4509838d071616ac56fc5c300b52b7656d8acf15a21f5c1b283670faa25ac49788ef07aa0f4c56680770dda2b94516881d142617ac2d64adb959e2b443eb836506ce25ac49788ef15a628bc1ea83d300ee129c2598ada95a32b3c4b5892f11de2b445178ae7159a1bc456e836506c60b0c1628adf002d2b76497896b15a228bc5738acd0de21bac56788ef15ca2b74516881d142612cc03b83d315aa0d9a573cad1145e2b3c4b5892f11de0f541b183670fb20b0c162801715ba1bbc5728a2d103a284c2f685ac95cb0e345594add92d623bc25a84ab15b7284c40e8a2d071a0e2c02d4ad1959e25ac49788ef1032208c5168a1315a212d4569836515ab0b0c162801695a72064516838d15a52b463778ab3071a17141b287d90b552b3e4b5892f11de2b3c09f8ad5024a049c5638ad9159a28bc40c8ad3145a2acc5684ad98dd61bc412e84c900b52b5656c8acf92d624bc4778acf024e0254162809d02360484509835f104620745178a2d07a60f04559807713e22b4427784f10ada211c5018ab990e621c455c4acf92d624bc4778ac715aa049408f8acf002e0b0c1af8adb0dd61bc455984b3145a01dc40c8adc95ab2b5451588ef125e2b1c3e18a13104620745178a2d15ca005c161835f15b60f441e086eb138e27c4388871706162b9a572cae511de24bc56382b706be2b6c56f86f095cf28a45428a2295cb284c4118a2f07aa2b8615b835e95ab23bc4978ac715ca0b0c1ac8017159e284c5708823103a05a45178ad514592b3e4b5892f11de049408f8ac9096a2acc3788a2d10322b3a572c8ef125e2b1c4b5835f02ce2b6c37586f109922b7c00b8ae1023e12cc02d807704b62b8e13e81a295c3284c0958823103a05045178a2d10e2212256fc96b125e12d42588a1300ee208c56ec3d3145d2b6e0b3896b125e23bc14080770eea13cc5178ad11032208c5168a13023e2aca56cca13103a2b5e1c48a2c95ab21c44354ad392d623bc40c8823145a284c1c584ad00b52b464b5892f11de1bbc376862f0c62005c09381211426208c567ca2f159b1ddc3ba8076915322a4450c047112b22544504acb8e7a19a2447c88f00052b2631784b50ddd2b1e3178631002d2b160018047111e232444f4ac38d3618f255ec821145e1f0c08f8127024a25ac49788ef157a01dc2f585a5095e13cc252801700b60b0c118872d0e520d7c5118a2907a20f044e389f1157e28ac560c87110cd2af64108a2f0f86047c4b588ef07a62af4264805b04a21cb4394835f144628a415e8849138e21d443889f114562afe1858a84957b208451785a50bce280c4248abb90ea21cc43889f1157328a4539ca7314552ade5398a02956b147c3e1896b125e23bc55a84b309e212bc2528a270b4e206c4108829145a28bc4ee8127023e005c02d82c307162124425887310e21cb412d8a291456288c5318a84956b147c4b588ef0b5616942f584f9145e2094410881913ba289c516811f1566212c1aa86ec95671c7c38e805a956312cc2f585a4955f0adc1be8360955b1a543fd4aab8fae2a1a554c7ef07662152553c45f0ac92a963f8866695471154550c4af085d2a7e0318893119622a254ec8a900c52a6e18587fc95330abc3e94a978846107c3744a958fd21fec3ff8695061627e2549c3290211201640287b910052a46225866a951f149c2948016951b07543434a8b81a615a2544c6950fca1ff2543c1db0d0d2a163ef8a838d361ff2540c0ad0a8929ee0da82bb059a005c220854494e724bc47787e714e61f5453d85210a46005c54087fd0d361a8451189af035e29fa540c7e70fbe288c0da8a7f100615bc2ba8995088e02cc330883d0a9129fe3468a7d888e197a53dc92f11de0c1418a8317135e26543ec85210a4602cc00b8a75835a0b72539c7e714f60c141858315062e271c4d78995056a1f6c53a8a7d0ff61f7c5398a2294fb15bc059854310820b6a53dca7b0d1a1a6c3508a75144629bc4d74a7b8fce1ff440187df144615bc2ba899514f3111c53bc0b30a8929d634a869b144a18845114a73837629c605982dc94df111c536c1bb0cbd29ae4e08a69862a2692533c56f14cb111c29f4a63860a0b62530ca5f146e29043478a4e94bf297c51886951469297e348869b147d297650285711445296e094800500b5) (ReplayFast.packedGroup 6 0x3176433886b07962b3a613c467184d316e00a84650d061a1c3b481e498a7012c02680870e6e1eda1cac3950e561cb46294c5991ee23cc62bc6210cbd31561ca87290e4e314e56f805b18a30e5c4244395908a211c1ca8ade989f15ec5084c4d8ace11cc2b64c4b82be05ac2094adf8b8a2b7a624c3c90eda21b2623c76b0a161ed2622c3c710d5310e1c982da988311743414c3f8faa151261ec31510092d862be8b6098770c543fe4c398d5a1a1261bc3a107dd30d6411885698670a8c2074c318876197a617c19105b130b60e982fe9857209442b4c298d1a1fea613c7670d05309634687fc984715bc4024c2183c20bfa60fc7e70ff930762e7860898371d943424c1987662e2a60bc25900b5305634f87fc98270eb442a4c118d421ff2607c339101d30362c588109817160c4094c09875a0b92603c75f156d301635e881297fb1fbc5fe4c03875a2e2a600c33910252ffe19c881097fb0eb442b4bfb83761aec32e4bf9874e215a5fbc72917eb0e644234beb87360e645f54bf38c461f6a5f8c7e30ff52fbe0dd86bb0c461c3c32e4bed8a7a0b7a5c1c32f17052d4e1978b5297d71c9c02d4be98d2a20125f3c2b706fa0b625f2c32f05461032456c3110fd21ffa44dc063113622b25f1c39f17152f861cf885697bf049c2d64bdd8642204a5edc7eb10ad2f661c4884a97af1c8c02d4bd58d321ff25e9c39310912f463f18856979f1d144294bcd82de09f41f04bcb851a0fc25e4c5d310b52f1e223865a978b1f9c3fd4b9f8e4e2e7a5e1c3c716ad2f063a28bbf8c26199a322c6130cd518fe31f87bd0c892ef6364880e96ff0eec5bf4bbb83b61a125dcc2bd07a20d825dbc5ef176b1de44334bb388be1a0a5d8c27d00ed2ebe2d88608975b1aac4064bab8896199a5d4c32110212e9e1b783ee974b005c056809e97470ccc4084ba18b9a214a5cfc72900b52e763a2885497370da41f74b998d862032337c74f0cdd2e5e15782e4972b173442b4b938d922d1a5c8c7e9170d2e3e0b783e2971b215c27288549717174c3f688569713128c2174b878fba1ffa5c2c40506c12e0e151841497030e241b04b7f857a0bf25bec7e70ffd2dee16a866096f3177442b4b778892016a5bac2b506420bf25b9c36f10692dc62f284b30b592dbe21e853e96db1cb402d4b6b8d660cf44074b698eca21a25b3c57b10252d962bd881096c70ccc4074b618a3a15a25afc57f10192d761e08aae96b7174442b4b598b9a159a5abc2b506360bf25aac1bb05b12d4e151841696a312d42d64b4f8546089a5a6c39500b52d2e15a831d05fd2d2643f8810968f0cdc4094b458fbe19025a1c5e70ad92d062d88834967f0b0415f8016967b21fc59dc327101d2ce643f8b37864e204259ac45f16512cce223849896631c5c4234b2f8b0a2032596c3331106203a595c45f0d0d2ca628e85790ad12c9e3b287b4964b0e4c20b4b23856a0c8417f4b2190ea2c7e1c98846963b134402d4b1b8c2618f258cc4490a760b7c1c88b17871e016a585c4c716152c5628e8b138af6159a588c65f0cba134c392805a959f13dc5674b0f8ef613dc03b4b05847a1bc2576c75d0de12b5e3f18854959f0a0403b4ab790ee219a55ac62d002d2a3e264825100b529ce5478a27104e206c5098a2d159e2b5c5398ab5151e289c4138a13103628b44108a2f159e2b5c4248873145221c45158875156e27c2539ca8f144e206c5168821145e29cc5678ad7109221cc5148871145621d44f888271426169c55bc525156d2af63128b04956b2af44254a73951e289c40d8a2d104228bc4b5882714262ad44978aed07a621a44398a2910e221d44f885e714e6280a586c73d14492ad65478a27104228bc55a881b145a2b3c42f8b0387122122580c1c90cd12ad65678a8f144e2084517881b145a209c509896b125e2ad44308b0109e616a41a78848956b2b3c5478a27104e284c55a8b02961713244224b098fb20d4c2d34b0395ae2c0a583c51f0b4d2b5e5478a2710362b5a582c627002d2c0e5478a27104e284c4b5892f16060d7c1b0827b024a01da581cacf151e289c40d8a2d104e284c3ec884b157a169a580c3d507a601da567ca8f144e206c51688270b7e284a566c62d0fb52aee31387da95731dac43988668187031406181cd039e2a7e54f8002951f2aec5178acf159a2a3c55c8a02951f1b94373823b047a25ac49788ef151e2b4c03b84ef096213c42b6801715fb025c3ed4ad387aa17c44374ad18a461f6a55dcafd145a2b34567823b047a08d44b5892f11de208c5698a13096a12cc2568ad1002e01dc02d8127058a171457f4ab995fa28b45678acd0dca08ec4b5892f15760f041ea89f100ee13c455c886695772b3c5668afd145a1b9455d886895fb2b34567823b047a08d44b5892f11de206440e8a2f142612d425984ad15a2005c03b805b15fa049c16283d5029a0d8257fc36102de169a57ecacd159e08ec11e896b125e23bc40c881d145e284c25a8aed002e2bee09385a6959b2b3c11e892f11de2b342908523002d2be605f82e695bb07241724adb817e1542566cacf047608d44b5892f11de2b6c5668a2f1032208c5168a13024a049c08f8077158e2acc02d86e90b8613e42d24acd95b62b3c11d823512d624bc4778add145a20745098125024e047c5768acd158e016c2d28af389aa)) (q (ReplayFast.packedGroup 6 0x1944111834305b9356e28e890f11a61f5c15d82b91aba29ec00b841f0cc12e96024804d0bce172c28e890f11a62e9431187db05760ae46ae8017084a2ca25d2c5e70a3a01a4032804d009212ec6ae8ba5025a0e246ad8863108d357628e890f11a61f5c15d82b9002e1104330842f0ab629ea5d2c90f11a61f6c55d86251749356e033804b056e0d7c55d82409a9314740338065121e012c02488d3056a1f6c55d86230c4a090400b80ad01b2027c09683d107120d7a6a1c08301020c14185831712ae253c0698d3f8afa0422652c049009a179c2e58087010a21cc65287b71a92350c69f86c312fe1f7c35c896e9ab3034c5b04d3f92be34fc3468d4d8d8e30ec4a94ca5809201342f385cb1a9a25fc65287e512e635463568b26994b012402685e70b9621cc67e86f30e4225bc6a6897f194a1f7c4b58087010602046a1895f1aa2320c4a78d578212042c2b1853d0921320e2bb8c82994b1f7c6548ca49aa30c14024804d0bce172c390896f1a9a25fc3ef8d51164e35564b98d538d221ff26a8c30512fe1f7c6124d4f81660d0a6a6c049009a179c2e588731a9715ec5cc4d4990e6021c04287b30eca25cc3f987e512ae25fc6a3c57b1751351668987da9a8701342f380490b9621cc04380850106350c69c87b310d2210c1cf83c70782105c4ab895b1a8a1ab44b94d45855e0c143638add12a5350e2f38049009a172c4398085010621941c984129a831b8c1b34d3f8d8625fa69ec58317fd34ee4ad8957057a0d8269cc087010a1ed441e87b09a6f021c042887d1a6b1aac3da4d3392ee33b64108cec9a631d143f5882110a534be379863a9a5b117c4b94d2b92e634a604380811a4f117c358857f092d349634686bd0d9225bc4a986131601348e14683ec9a432ff44ab4d1f8c261f4a68ec0830102034c19281089a371d1439f897312ee346631486e8964b0214041830506162c944af4d17929e345606981089a27004400986329a2305fc3044d0f8852108c2494ab5921e234c3158ab49a1b020c0408305062e04244a74d0b8f6a1edc3b2872112e63426348896e9a071a34043808501060e4c20b8413065e21944a987b51a052b6e3fa8ada9a0f0a340fe4d0588961242681c6a112f534060328049013a04aa67fc81107ea019c032838917520f6a67ec087010a1d7c38887b299f70a343c44cf992ee20840438085009a012c43e88530e6e1cec3d84cf78df218f267ac6c312f533ce0cb87da99e31cec3334cef810a02041958c6c99db1cfc4294ceb8b7e1692674c61519b71bd431e4cd58e76219a651cca30b0e253a651cca90ade33546518cdb198d339619b880e99bf1f844184cdb93061f844bb8615194a261c31e87e30fc21a3434f869112a625cc3ff8c89810a02041828311191132964bb86150c6a18f4346869b0d223292651cca30ade336c672897f19be21d4439895f12f60c5c673c69b1009337e6518cde99cb21c466f4ce383c21a2a670c1e10d0d336e6518cdb19bf14e44244cdd8d1a124a561c7df1585336e4c38ca30c6a15bc026804b19b61ccc29c884a99ab328c2b789770de61be437a898312f6334c4c38cd519b721f4440897f12be1f7c3f18c8299b312e42d64cd599461bcc4bb86f9108e260a669c873108d328e4bb856f0b0a25fc66a86f913060b541688cd31945335e439884499ab16144bf8ca90fbe25dc30a82d505a2334c31e4ca38fbe0e4c4af831719462002669c08501021a3434f822912a5334631987da999f0e9c5c54ccd8d1a18f2665c74f0ccd33262e98852911f1f844474ca99952331e2c2897e998b0abc1734cc386420ad416c4cc18afe258a65fc7df196b1f9465d4ca98ade32a44af87df034a328c65a897319771a443fd4cb58fbe32d4400830506160c5465d8956996b1f7c04280810d1a1a7c65a8952994718d43f187e5130e25cc65e88050d1a1a6c6514cbd8fd2255c3f28973060a0c5465dc953010a02040ed821e996f0e7c1d984130706256a658c74f0cd132a60d28cb112c632dc4a9869f19521f8c3f4898712ae2f0c069894f19730c644024cb7810a020465b87e50fd225cc4ab81db0646087a65bc7df010a02043fd868d196b08a4659c3050ffd32c63ef808501021f9c65489530ff61a346468228995f1cec3344ca98fbe1a7c3fd488f903632a228ac515111d20e637c8838995b020c0408065121e02cc16e810105760ad40724cab8862151a654c6f91065329e15c82bb002d32964b98ca3993225ea54cc829153132861b482d8993f1f7c30a86f511971a6c31d48939196224a64ec17f07e522a645480629937112c2a94c99810e0214026804b0eca2c9c39b87b0992f02fc1744c9590421d3c1d68ad682ef05dc1d583f099271f944004b27810e02144398b2699231ad4341489f913e011a640c5cd0ba23202647c369106932361828b7c99170f042094c89844e076c4ab4c878d6a321618c895299070c5c3ff4c818b4a259a448c39f06bd223e448888e98ff1a6c4bd4c7d878e105263dc6f710612dc62928b7098f30e9c42c4c778df218ea63ac19105e60b72573c88118e62d343938ae698e7212442385c9173d31c640c8834812f025c06e4c6f864631b60ed8226969b0e5c5a64c6b899e132c32d4c6983be1a1a633c76918cb077c3424c6386460bea630c78508be298262fcb0b096d) (ReplayFast.packedGroup 6 0xcc40854c6f98de25ca6b3c7e7010e02045be8a850ffa15bc6b8896e94f32f844c187dd18fa25ec5d285af00d201345b9895b14f220c441a86f30e061bdc1b4896f12ee0adc3118c8d1ace1ba425b85210fb5359e15b88650fb6340457b4c8d8a3e1f6a53cc5af17c2260c3ee8b7312b618e44b187e718fa25ec04180810096234c40e89670a3e16644b58c83129e161c53c883b06d202cc15b810b0a8a0b7c1b28335088e064c0df4a798b0e1c0c53c896e98fb2f844c18ba50c72258c63e887710f625ac4bf895f0ae232344ab8d5f86162e425b9c81f16e532365f08ba518fa21dc4bf887b12d618e44b1806500d217d428f857110be218c6af89830fba32326afc9830fba257c4b187e71906253c4c187dd12c615c40438085121e013402588d31a9a2df43d8831512a60ad465682fd0fb606ec0658ac70e6d31f65f08983174a18e44b185cd0b5e357c4af8c7d12ae359c4bf8d7f0d6e25bc3f08d7306d20c845d482b50a720b6a6b3c983010e02143ee8d750ebe25dc40d8d670fba35326bac7dd010e02143da8d4d8d1a1f9c6a64c7d8b5e18e44b18ba517c2357c4af89830b9a021c0428c7d12fe35d46bb87b49aeb260c3af8d77130625dc40d87dd1ae931f66bd873b0eca31f44b98d7d12a61b146bf4d7d8fea07246be8d7f901a15bc2c4894f1a2225aa6bec68d0cd135ee04380851af31b0c3da4d5f9306021c04280831abe105420b886507820da43d9895b0de6207c41b4d778d1a1fd43ee87fd061e1b1c4a94d5f860a0ccc1988d5e9ae7021c04288351076206c3798d6d92ee1d7c3d94d5f92fe253c699c7dd1a2f15d45be4c7d8eca1d7c4b9861b12ed2f8631c806900ca16fc2fa4ba58c7201a403285fa8c73345c6b6863916ca25fa31ccd6d1a2e34cc4ab8ba50c7231f44c189870b9a16bc3ee8d651ae62f842be895f1abe25aa6b6cd171a662e9431c8c7d1306261c2e685af060a35b44bf85791ae735dc4bd8a851ae625ba6bbc7dd184a20646bac087010a359a6b9c7dd010e02043fe8d718d1a2cca6b6c957103215ec4068d6d1ae225ba6b7c703106103de032890f01ee023406e4d6d8fc22064042808310ae2ff41cf895f191e104a68bcd3312ae18e44c38c7d130620645d285cd0b5e01a403285f90b2e345c4bf857b1ade1f844b78d731ada204a6b9c987103235c635b86a51aae25ea6b6c3331ad935be4c38983103235bc441897b1ae2202419e895700ce243c429885719da1cec3a283b312ee25cc4ad86290d0a2c140f24d71930e260c40c8813106225ec03480670de61c0c37b896f12ee1a9431187810dd135ae3468d6b102535be4ab8987103235b65fe895e9ad7220c19e897b12a61a5c6954d178c7225ac6998957174a31f44c187f70fba221c6b28d17170e1ff42b78577129e0cec4a98d69810e0204346869f0932111c4b74d179a66255c6b2863918fa260c5d28b870aee345c4a74d65810602041828311129e15f46b1c0b3021534ce31c898718fa260c40c8ba50a3a17342d78087010a01a4033890f11a634cc4bf87dd1ac625ec6b483051a86257c5f08d650ff61a3441a883106d21bcc3d882b505b61f6c0568ab5158e1e0a5f0c819010a020c5f084149ad3358c4bd863918fa260c699897f0fba261c40c8ba50b5e021c0428b870ffa1a346b28d678f6e1bcc4184d658ade34cc4bf863918fa221c4b58d1d0aee253a6b1c63918fa260c4c38819174a17346b18d57979e25ca699c639130e31f44c18ba50a3a173448788d30af60c8440988110d8625ec44482b50fb6355c1fd8b7501b22b1c6994d578d1a243c46982db05b202b40d2864b158e25bc4bb87e119d13526676874512ee2bac4b94ba58c72261c3f187eb1749351e409832711113296196810898fb01a403285bf0bf118e602680490bce172c31c8c7d12ae32944bf87e51ac625ca652c8711a8d31f63f487f3174b34ac4bf4639994a012402685e70b9625ac31c8ba512fe15e46a48c7d12ae345c4a7857706221ffa68bc579010e020c0408d5698fb020c0408c7d12be320c68b4c7d810a020c43a8c7c9ac715e428e80870102243c469845f166a124406c8439002e2ad46aec2bf0fb535261828d491ab9358639e861b0ccd357e641894e9abb32944bd8049009a179c2e58ba512fe021c04085790932111c542896e9a930c146528049009a179c2e58639174a30944bf4ba590e215ec4068ba51a071b244a94ba590e215ec406896b1a522e9435e896e974b2e944b94cf1839207e2657c2bd06bd2e963098871101a1a34408897b17fe0c845d1894f12ae257c0bf81c9051a2e946578868974b21c45d1895f10220c141cf83f09007112c6784639994a25ec024804d0bce172c4b5880312fe21c42bd8811101a0c1434686bd12de0cdc5ff83211746254c4a7895712be05fc695828d039207e41f88639073e1e2439d88689007012402685e70b9625ac04280830fee1f7c4b78d4912ae2e9443a8393082e0cc46818b25129e15dc4014ba58bce012402685cb1a92329428e806900ce019448788d3174a20f44218717097635743eb82b705760ae41ed801710d211043be8465085d357648788d30fb62aec312864f002e356e05682de974b179c024804d0b96352428e80850102019c48788d3174a15746ad87db1576188431281ed002e02b406685450c92))) (q (q (ReplayFast.packedGroup 6 0x21044398881130e257c2e88d2b1a9a258a695c967104636ac42b4d2595e225fc4b98dcb12d6259c692898715e225fc3f28a7b12de1a443ef8dcb12d618e43fe87fb1b1615c44b14d258fca208c2e888531a43021c042873b0e9e1ecc388897699ff0e241ed4cb78d221f7c3fe4af19b9625ac53d8cc70c7234ac578898710d620344338cb70f2633fc4234cb790ce21ac4088cb70e7625cc4068ba912ae34063f98d24996f25ec1cf804b009a1dbc399884706d20fd469d895e95e3372c4b589670ba2208c6958a7b198e2bc44bd8cb7175a25cc3f58852996f021c042873b0f6634dc38889730e9e25da578c9670ba2208c578895f10220c9c4ab87ef10ae02140418cb695e3259c2e8882315e20da46808d209a770c141f783ed02fe0a344a7834112a534064088305065a0cac4a7895302fe2f6e14683f295e31e144b385d11046012c02688470e662f6c1cf83ad074e34ec4ab895b1a020af4578835e97b735245ed89729a931ac44064d2b9b9629ec4b78cc70c7221c443e898712f635244b1851d0aca112c695868f0fd62f026a4cdcb12d621c44c3887f12be21f44bd88411a91346e39d8d1a9a931fb44b385d110462e2c6018853074e34ec4ab895b1a020af46a44c358ba230d26e5c049009a172a6e4c831010e021437986f90f621d744bb4dc783aa1a1253dc049009a29ec2e54dc58d1a2cca6e1c3fb05b1370639d88549b7f0e7c17d4dbd856e2fca6ddc6a50d0936e63ee8b729b6f1af45994db38e8a25ea6d1c32110260b6c16c85331b23192c3ed4d3b873e0eb41d38d3a9a5b021c040868d0d2a34b424b4a7b9b46364441e8a7b12fe331c4b38639010e0204469890f12d6111c248844b1b66258c6dac5130b9e15c42a74db3888e147422b85670a8a023400b8627157606543304da394f625fc6d18cc70c721f8c3f487e70fca261c4ab896312e621bc310851d0ace0bdc3ed4dab873e019402483ad074e255c4ad82bd06c204ac68080950acd364653d897f1b46331c4b386391b2225ec6d58b33810e02045994d91810e02146c84dab9b561a9c4b94dab92d6219c4c387450fca36a64118da494f7368c4b386391b5625ec6d48977104e29ec35289730e7a25ac6da88671b6536d64388db3930e36c63f58da494f7368c6d489771b5625ec663896711a6243c4068871107a261c4b585d11b6214c46d9862114f619726d9cd3112e536c60438081093136a6033804b00d2013438b86230dd61ba425b8015085635ec11f4da39b4636c466380870102019c0348da90e2e1df422386a7093136c603380690c4618843be4da99b5225cc2238daf8d4e196a6d4c0691b46019c332877d198e021c04088d3121e111c33084911b5236bc2138a7b94f61f6a6d7c8d3121e01a423480170a3a36b615d87da9b5301a40268015032612dc3774da38e76259c6d1875f0eba261c4b98da912d536ae3908087010a21f435b87b69b5317443f58da79046214a6d1c7210e76259c043808512ee209c6d186a30eca1edc4c3887d12fe25ac3f18da58ba2214a6d1c721010e021403380690f0621cc35c87b69b4314742b24d9f8c4206ec354865e9b3b0e9c42a40c385ce030c17248ab9156018a42ec39f10b93666351865a998f259c2c38d99198d366e3908cd29a17021c042868d1a1536664a7853712d615bc2bc89630a26173c3f380870102153c22584930d1a1fec40287df063225bc36089529b2f144c2a84d95856a1f6a6c9c74f10a5364639087b29b1f0ecc42b4d8d8fbe18f26c5cd651a86255c6c4895e99130c6464489529b1321d46224d878a26173c2a84abd809a012455e85ca9a13258c5d2c51d154d2af628f8d7b0a3e25ac4c18ba507a2255c1e0895f10c218e40438081157a2adc4bf87e906161f743ff87fd0ade15c434689630aca117c24c8973088e342255ec7d70a3e260c31c85af121e234c4bd8abd158e188c093896f0b5a1f8438186e706ca0da441d4abd8a3e18e42d78069009a2af46c2c013024e336255ec90f11a6361455e896e9b0b25dc37b881b19bd35fe28f8d7b856e1f6a5d2cba50c7201340248d7b10e6172c28f8d7f1b071d7c4374d7f95c2019c02582410342067c3ed4c7b903631ea6bdcba50c72019c032804b009221bc15b835f06c235ec0958d01002235fc3ed4d7b8b3a049c6bd87da9b031f6425a8ac906ba16b25d2c2b7108218e4034804d0092172c28f8ba510ee21bc3ed8d7b0026049c2d683670dca12e26bdc06900ce243c4698ab5158e1df25d2c84106fa260c1b4897f111a18e42d7886f0fba1d7c4bb8a79903620d231cc5af0b9a18e44b18a7912fe2e944af8d77129e25ac2b98d7a9aff1b8c1204d7d8b5e2dca6bbc083010235da6bdc083010218240bf894f1aef161419c8d629ae7069431e4d678a262b6a63ec58517fd2f8635e880c974b2e9453c897f0c72258c2e6887918de255c5f087bf174615bc2c48adb129d2f865d28a7912fe2f844c185af18fa0f044ad881f106a0da41998d7a98fb2e9453c897f10f202140418333082931be43c808501060f1c193841494f331f44bd8be1130618e44b187dd14f2257c6b98d77129e1f9c04280811ace1fec18883190d1a1a544ab8c6f12a535ee0428083081a218c20b4d7794f2257c041808101660cc46bac587021535ce04180810ade15d46b8c94f0166) (ReplayFast.packedGroup 6 0x15c02a87329c77147c2df88491c732c1c2d2825d027e2c2c02d4e3788ba1a1a1efc16b02de2c521eec3df00e20f722f1c5e310ad33863168ce09c6b0f3c5674e3384f6090257ac5c915e9085610b8215093138c620283fb05f532de3f28cb69c5f0f1406782fc9c5b1fcc30d87d29c57278c1b789f69c53009c32f4cff872633fa713c61b0cd138961578e2387420b92710c6c519c9387e1578e1d8fe62b7270dc7f30ccd2ec601a8bb09c331db41e988689c2f0a643b687b49c2b008c01385449c271adc3314e118a4a169a707c51d0af6150a706c4cd1089382e1ec85f110d538264a180769c0f05ac2b64e058a261f4a701c6130c2a28f254cc7f51531229e46488a69c03107c25c4dff8b0a28726fec02302922e7a5f5c8f317d537ee2e78df49a13008c013854697832f04552897f12de1f7c17a897f0fce34226e4c86f10ce0f044464d099a1225aa5e0c9731b92261c578896f154a25fc31c8087010a019c032868d0d361a7c4bd89530eca32643da886f0c5221ec34281db178137266e4896a9bf31f7c3fd4dc995e22a944bf897312de1f7c17a87e70b5e15c43fd8983103225fc3ef868d0d3637244bd4df787a20c0a552ca7b0b7e2a926fac7f10a9d2a962c28aa495ab21dc4064aa5954a25ec17a8ad50a96368e3618d3a974f206c5d34d6b9032332267cc81910612af61468790954b260c31c8ad512e62a9467c8745130e2af44ad806710f2019439d886f07b6257c024804b073a16142d78b730fc20ad46d1896e954b0bd456a8973130616146b5854b1be236dc4b786130e062a946828df3886218ea552cad512e6184c17a85850a962a946f8c68d1a75341604380811a0937be347863a9bcf0ad416d4cf98e761d14433898695ab29ec2df8ad4994f234c4878ca695ab36dc4b586b119f218a453d82f50c72234c48789830a3e1f6c6f78ad5167e256c4ab881f0b0a204c6f38c19130d37be314804b009a12d42d68dcb06ba360457687389bcf29ec67c86290a3e1f6c31c806700ca1dbc433886f157a21e417683da9b6f16146db4de586ba1f6a67cc6b10b0a25dc17a8a7b1bce260c40d880d1bca147c67c4ded8ae6344267cc96b10ee261c2e987ed1106257c5c58c0319f20e9c4ab862112b637ae15e87da9bcb25dc2c28de7130625ec37b881b05ea16bc6f28abd10f2256c4af8de986de20da6f2cde512d5379e17a896b101a21c443e8de5930e25ec6f1c5d30e7e20843f68852998305fc1f74ac7904a2aa217aca7b0b7e2b1c17a8cc112fd377e43c8810974f1be44184ac794f625ac17a897f0c72258c2928567158e019c032890f00d201346bb894f01ba025c04a8ba7130e1f6c6ee85ad0dc221bc433887917832af41ed4ba78a4a159c04a895700d201345d3839f0766377c4ad4ba78a4a159c04a856512ae260c5e08ba71bc3220c5d14ba792ae213c033806500d201344af83e302fe0c246ef8ba712b5377e6c283670fb6376e37385ac97831fbc4c1881910aa25ec29287451b9e25cc2328cc6958f260c4b182f512fe29ec29286390b5e15ec58a856501b22f046ed898714f6258c292863905ea25fc2b280650092234c4878069009a2ea415a8abd0fb604a4563842919b1376e427857b064235be40888130d8622225e0c57b18de0c9c4c3881110262064441897b17821ee43f58d6f12e52f062bd8bc11ad71f846ed4bc18af60c9c408888312f635ac63789871032204c6b7897b089625cc5e08ddb9b6e25ba6b7c6a51ade25ba17ac9630c720bd44c387e315e2260c3ee8ddb1bbe1fec6ec8973174b15e45d24ddf94f6149431c856f0ace034c4a7857712d5376e4ab89831aca377c17a89870fba1f8c31c8ddb0ffd377e4b9895705ea261c4c187dd0fc635946ec87fc9a8702b416d4b27997e25ca17aca7b0b7e260c3ee8a7b164e25ec292863912d60bd46a14ddd8026025466c42f5964e25ec3468dd912e61d9417a862917650bd664c862105e93766348896f0af2371217ac2f51931350e6ec87e90fca255c4b9876510de0f1c4af8d43100a376e2b78ba49bb31fec3fe856f0aee35942b38dd7929e034c4ab42f594f614943ed863900ce01943b286a310de219c342887b157a0bd41ed4b278af22c9a6abc7dd1aad375641088549ba71b9c1b24dd18dce0d9a6e7c7450e7e25cc31489769b9b06ec10f4dcb80ca01246d5c09b02512cfe469890f167d369e3108d949b171dbc4334d578ade34e63f287fa964f29ec29286391a5a2bc44c18b270ace034c4a78d3912e61f943ee896b1a9b15dc3fd4d398c7229ec2928aa6998f234c4878ca70fb52c9e4ab87e915e2260c3ee8d2d1aca1ff2578c5bf14f729ec4b7896b15e225fc3ef8b2712f61a6c66389631a4b1f9c684c5710ff5331e31c8cc71a122e944b94d098c72331c4b38a7b12de372c4b58af112fe2c9c4bd8d09130e362c3ef8a889a131a6c3ef88230fc617446ab8ba512c615c45f84b27998e18e46928d0915e225fc4b58a7b12de1f7c3f3857118522c9a695c8730eca219a593caf112fe372c4b589670b9e1f9c6928d39164e1cec6d389869a4b331c6928d2b1a77021c040890f00d2125c24c843908d134ae6e58d251a721cec578897f12e61f9453d896f0c261a4466386390a3a2eac2b24d2592e63494578897f0fca29ec4b787df1b9625ac66389670c72)) (q (ReplayFast.packedGroup 6 0x2862658c61b0fd632c27a1ca270b6228627a0cf311c8e3cac3f589ca9e7f0e9c1d989c09c8f215c7958e469e6b3cd479eca4d0df228ea79dcf2b139e3ce667689cc9e6f05a40944f35949a3cb451d4f33994625ba63bce0318ed3cc64eb8bfd137d3cbe46888c91e5b185431d4f019e02291c37c8a349c5300947144f2b8fde363a794c4f90f023c9e03885fa9e4b009401182dc9e4718c42fbc2b90fb517ce2fb80730be53c86037806b0bf53c7e40f881913d53c762908f1b8c5e1f6a78cc16d01bd3c5e3e685509e2b110c2484f138872124276ecee71db93c460b680e49e1f18ac3414b0d961a289a786c69d0d4228da785c2b90fb6065c16c4f0985b60b8415c81be9e0f0abc0e182e89e0b3c0c4d2830913113c0e189830713153c0637b870314653bfe28f85430a7e02d470081290b553bf65118577132d3bee51185b114293be64c980bf13893b9e7738a030aea265277bc62f0c62005a77acef30b9614fa779c545029614fa778c2bb15a13b4e03480650be918e631c85bd1da53bbe06c82fc9ddb207440f89da9dd70a9c12b8ee984961baa773c5710aee2642772c90f0ae2246a771c8b50b62243a770c41f087a3b5a768c01105763b4276fc68508f21a2a76eca2b141a15cc4cf4edb804a008c1704ed9806e00d43454ed78dd224ec39c4c1f8d42307a76ac68f13653b4e2cb85c11276016a768c0ad1d9f0b7416d8259037d3b362c28c5b8d62204a4a5c3a1060e0fb24a3c6230a3e11044a1c4b5085d24fe2c28c0492771ba412886f0926f1fcc497493382fe0c4c1f9492f855e0e841838adc925715cc56d492783522c6a491c62b18b519be3f5866e923f1f74727401791fe005a48dc8e7124d245e47289229227237c48d4907920e24ba487c8ef12552436481891e91d7242c48b48d191f6244a467c8d7121d233647b890c919323cc46648c791b62322462c8e3118d22d647588c480ef234c03b48af91a622d2452c8d1115d00c6010803080330064452403f804200fa00dc0790052006a03bc8cf00ed003e0078076801b003403b400b801601da00bc93f002d249e49380169247248c00b491b9236005a497c947002d24ae4978016923f250c00b49179296005a489c93b002d243e4898016921b24dc00b48cd9266005a464c917002d231e48f8016918b24ac00b48b5921e005a457c90d002d01b6036801680d701ac00b4037806e005a01ac035002d00c60188016914b233400b406f80de005a019c033002d000e45a80029133231444c4897918e225a451c8c9115d011e45180469133229402340039132000a44bc89700053b2e34a897b11fe1a3434c89b70376111c32f87d50c4a24fc3138017015a151c3eb82df029a198c12e84d500b52c163188b0481871fcc0614ec98fda1fea58cc02716313b1e3818cde98b7003c62d4d45813635126eec52d1bb936162968d8498bb00dc62e4c55910231521dcc7ef07713a463118e909ad71fb46b54beb8e422faa6d1c5851b4531d615f8c7498f3209463c4c53810a314a60cc825183119be30d866e9c9f1f8c3fe48158682205271fc68f1c9d38d601b8e349c5f0afc71f4d0b864a38ba5c0c2b7170131a64398d0a989321ec6244c678c5a319a587c62d18d12bb601b8b0e8a0718a457640c78056031a228c02f08a1114e0178452886b007c21a403b80fe140a00dc01b0075141603f85049d8b1af45b34ec386662f9a729c32f1ca533f64398cfc99df1acc67740978066025a234c03708d1143e043850e854f021415342a5810a0a92155c085055506260418188807f00c401f418b8106062a0c2c08303092b3e01b8ace81bb00cc06e40df8066037a071c03301c5038601980e083d700d40f541e5806a0792072c03301c90aa604282a8830f020c0c341e9806a07a20f6c03503d9079e01a81e6837f00940df4e578106395a700c4c51c013b060d681b704813afe2ba8ada9d7b0af47264ebb8966169275cc69b0ff53ade25986ee9d6b0e7c42a4eb388ce1a2a758c1b700b53abe38888469d5b13e427587b49d571ebc27687b69d5315dc4024ea7896618a43b886e89d4b12cc27d4ea390322b5a750c81910a93a7e01e810a9d3b17744294e9b8dbe16aa74cc13b08213a5e2bb87fe9d2b10ec2174e93888a198a748c7190dd2131432d4e8f82d20d82746c7130e2a016a745c6f30f11229e11a835e80c7229c0314e89894e1ba2743c25104813a1627e860c87730ee42ec88569d07144c2a74e818dee20ca73fc5d119d939f635f88129163206441948939126000a44ac5b118f50a3e1478047112a22c245bc8c7116d39ee11d835e9cf30e0c4234e778e761e2240ac6c90b16205273ac03d020139ce0cd819906bd39c63eb86230c4e09041af4e6f903a39b62d888309cd7162c4094e69849a0d7a0e6c7f3039a187c3344e678ba2364a732c23d06bd398e22b85689cc31b244094e5f8876196a72ec4570ac9396e2f3886e9cb314943ed4e5782ba04ec0c24e558d922d9a729c1bb17cd3946222865a97af0d9c1af813f15b11cc63928bd68e5f1cbc02c87309a8b02746a248b9919222e230bc63d0c7e185c21a4e4f8c261fac3a286689c9b076c17d4e4b8d3a33ea724caa910aa391e1d389c09c8b39143f787f5142139164e187ed13a9390e3f387e91385390652287ed140d38fe0f083029c7b) (q (ReplayFast.packedGroup 6 0x21141cc839b1639305e42388450cba053460b50fb823e16aa87cc41d08d143de1b0824f06cd43d657b836504f23a1a879c1bb0cb943c614686a10f1d434630887d521a218ea877c7db01220b0c01b417986ee05e41f950ed86420c7c76e50eb87a20d7a539ca7310562772874c1bb0e361c6416c82dd0292016a7f5c81f14e627726dfc96b001a002c48748bd87b2037a270c1c11b7d12fe3148fea84d3184c34787eb0e8a09a4333441986420bea134c8190e8a1fac42984e1005e215413481590d1e184c38187e121821e1c031889b117e22f431d84e1083212fc22885d3007509a61348e3ea1cf31742b250e586622f9a871c5ef21c31de443750df82ca03725bbc5430a8a05345bb4b179ef62c5a86ec03d09292b2e30d8aca9eaf1f5c7ab50db8886429286cc00d001e00ca86bc75d0d0943562238a650a921f6407f80f505f9434e01180270a914346218853e9b3311246cc50cf8542104a866c2a10f65432e34d89b0a1931c0c3c850c78e8a4302862c8251e562722861c85319da1d1451e50c180fe01f43c74b6d8e562db285fcced149142f628e8542a17700bc0158552a0cb188483250b9904a2fe44fc50b793ea2e944f650b58d56204a859c31320b542c63a688548e0f1c241b9889f0b721c1c41843738b760dcc41a5067857e419a384c3710e1220ca857c73b1d4542b6189817f07e142ae0e48b968c3f187c0e28668a1530e9c66043b78d4e0eda61fc5850d7a111c61f865ea14f111c852c51d0af214fa851c57d0a85428628f85bf0a85427e28f85bf14c942762c58c04a13713142d550998d7a197284bc51d0a3e3cc284ac4470a89424e2c288129eff01fc7bf50918d4a204a847c107211b04240a1818698570e9c615508b8d622eca844c32d18b5421e45d845098b7162c62d4ca581a6160c6524aa78afe2a9a842c4e90a1d420e225842ea1033f3c4d0507f8b0a299283ec4ef097141b683685a4a0f7111c35c90798e1e196a7f1c52d1fc541de5248615146d41d605b82e6a0e70afc838c6310fb541be2d9810f0b2141b60b485aaa0d718342608608a0d3078c345506783ba0bea832c6a71765418e38b884aa0c31c5c330505f80fe01ec307505d8a4a3f32493c70d124d3eee1578fbaa0b70e9c82b50598156053a82bc36f198141562b88a10a0a7111c62b50518a3a1512827c1470215413630986930c81412e007800b209300344635047801a2432822c6b90cb9410e3818b1aa0831d3c520503f8af6258481ec5d31f4d40ee2238662a073034c0835037888e151a81ac57116f9022e28b808b0aa140ce220853ea063070471f4ff18b7e2114424851f1fe238e2817c6290d1540b639d8ac6a0572124423872d15bd40a6310865ca04f1ab45d950258e9e289a811ca290e7e289a810c6230cb9407e0cc823ea03b0b9c42b80b716b1406e4ff83a113a9406615f82c111d5405e06990158b02117c2b4426783c2119c80141ff80f201f40ff41f984ce09ac0fc50138b02159a808c74513e9403e51a873f146540364fb873f13f1402e2bf8498a01318c411986eaa00f02fc4c4500582c6104a801c00f001600d2800c6230e3619827ffc6210d461972382c7050a021e1a7fecced12f53fee5198ff999da28d27f8c397169a2c2c26985ab1fe2151a7fbc585102138e64248e3910893e8e7cd85c30b8a3e8a7facab3108d3fce2788e009c7716fc424884504ba147c6848e3b1fde052402d8b0b0b563fc60478f369fdf147c2df8fed8b0a150a7f5c75d0d053fa639f8ac69fcf27c449b89c69fcb28943a28a289fc70b043ed4fe18e8a2b1a7efc0b701dd3f762e680b716293f6e28d88969fb317245594fd78af635227eac0d316693f4e4b8893511513f460bf80f29f9f14742be8fcd81a6159a7e5cba5166a2ecc27c816d0bf13f2606982fc9f8f0a344994fc5839232c27e1c9d5126e27fa5f0c57b17c13f063d68fbf89fa18127dec6bd165d3eee1d982e69f73188435286829d2b148474a43b78c422f1a1dac3b7076a22a27dbc7d705f93ed6481897f1f4a29227d9c6ab101d3ec62c48faf865a2042089c11315893e5e2c48f969f5b274c7d5c3271d993ea62c28d489f4f01fc03d860c9f4b3e6c2e485c71f472acc7d0cb4d108d3e7e5118a050b9e28524b3c967001e002c00688b49f3b20944158a209f372114424839715653e6615f81e69f2f0cfc4084453961610bc26984d11089000e01784df08a6000c45e4f9594121dbc5034f939c8e3e46412882313b53e3e4128e469e633cc47c78a130bba280a7c7c5d10ba62802798ca2f1422173c5104e479c8e3cc27c6c22f0dd93e2e51585b114393e262f785f1001d3e1e27584f5092d3e167a684290ad13e0e4d4869d13f13e0611e8bd69eff140427f88a89efb11fc24287b09ef702d41c882da9ef302fc2aa4f779eee269418c898a9eef0c4418789889eeb273437c89c89ee71fec3f187e913a93dc60b4812a9edf28bc2d88a209edb01a403285f89ed728ec34f89bc9ed3058c0c24f678e62016c7b2c4490cc13d8e13d827f03453d860ef868a9ebf28dc4478a489ebb08f474686ea9eb73a343744f5980ea13c47abc6f1127608fa7aac6ad0d053d4e40f881b13c53d4627a84f1085d3d3e035806f0be93d3601b80330ad13d2e0b680e29e9305fc3054f4789ea11a27a2c81d1036) (ReplayFast.packedGroup 6 0x39e476dd155120d39e63ee87fc963f01440138053004a455476d48e391be01dc3bb88fb00120014003877b119a1db402983c904f6014447986330e662c7c8a788e31cf224328a7c0770ef600243bb8075000e18cc8a7851f0a3a17d28a7c2ed0fb52c7e17685110fb5296e3f9830f182101de46f8051000e01dc3b584f909ee13cc3bc877503da090452d8b1f0012001c00288cd11f61cec0288053223e44a48a7915ba2aa1cd28acc3c122af0e0c1af515585da008c012915387260b7a8a8c2ed060a3c928a7c7f30c36009c0108009000e001401286630d1a4524483884710d60fdc1fa821f1602231a8a4c61b05da008c012881b2292240c8a5c33305b945263f987dd0fa544a60048007000a0abc8a483c11189447e3f988fb0c360024003800510ea21e44308907121a45243ee881b0fa52c7e47d8009000e001400b87bf0a222c7c43a8907223e31ea58fc04f000a2c7a873c3c110d53b6e39a86609c5b22d428988e694b701dc3ba88fb000e1de40048005119a1dac27984f709f2237c028804f00a623cc3998a5b120621e44718b1f90d6439c1e0812891c721e40048007000a21ac1e088e3055e20a471687e1163e241a52dc0770eea23ec0048007000a1dac00b88f30dea1de4466805300a21ccc46f824109e613e452d91291cf3452c46f8009000e00148a48edb103620a44838e79118945261768009000e00148a4514b85da0024003800510ea241c40d8edb22930abc462913986fa0d7a894c7df0012001c00287cd0a2221ac43a8907224b20c488fc009000e00142d785a51dc5296e03b877500a601443bc8009000e23cc47d8005119a13cc27b84f911be234c02783c110c2238c52d82af10523b6c873c51111a6002400380050b5a22d4289891b21ce44762b6857d01b93b6e3ef8e2c9b3b0c1410f4d098ade324a176c009000e00148948009000e0014892890d0fd20bb46ce4c5d90ea317209bc3f1026e0fb21a8c351047d0bb61768009000e00141829139122e0e4c76d42ed8012001c00289072232207c1768009000e0014892890d0fba342441843f983ae0f0c18042ed8012001c00282ed002e1f5c0138025223d0bb60048007000a4494486914b05da0fe488e8907110223948a491390ffd453648983a7057a231289cc009000e0014892890d061644a288ec82d229a0fe4176914b0012001c0029125121a221c8a491390ff60c1488e51498fb2009c0119148a29b00240038005224a2434176887b11ca0ad446f830b07f23672714c23b0dd534263ec87978b5e34221fcc009000e0014892890d0fd244a2176c009000e0014892890d07f21e5c71487e30fd2242c48982ed10d103ae0b980b7004600842b780eb0206235a714c3f9060a36763ec8027004636723cbc3f9060a00240038005224a24343ec802700461e5c48587e31b3b452489c4d53904a36723cbc3f9060a452c0048007000a449448687d7004e00943b288cd0fca1e5c3308d5311e51e5e0048005000e1d944669125121a1f948a587d70f261e5c71488f30d22200401380210ade12628a5c009000e0014892890d0fae009c01287dd0fbe241c47987210cc145262b78544a28b1d7481351398012001c0029125121a1f5c3ff88050fbe1a3471488f2a23b00240038005224a24343eb8021004a1a3471488f30d3e4472893c16f02d20d8a54cc04f0046008489643f980a2013c15b82b51db60fe44859127073a2a643ec80270046002400380050a8e16fc45a85d111dd449e1fc8009000e0014892890d056a237c3f48edb0fb200840128393120e1f7470a856f0ffe3dcc187868d223b236c15182289c3716bc41a4a998012001c0029125121a237c3f4911c87f32a640048007000a449448682b511be3b6c1b4804f004600841fc8e1b0bde17c447780770eda21a41e488e522260c2c66088d70202157489c4e1b87f20ad446f8009000e0014892890d0fb21f5c43588670e761d943b6876b0ebe233403b88fb02d6186c2b3856d089611e471488f30d22386a1fcca990012001c0029125121a0ad446f87e9055a008c01088e707f221ac433876d0ed601dc1e5816102d62394080830b15f2233a1fcc8e715320ad446f8edb009e008c01080051e22449c8a288d70202444c1fc8869228f1db43b58076a28b00240038005224a24343f482ad017e0c4417351278b9a239c0048007000a44944868023004217b40b18ee5116a04048934a99856a237c15b88e31db600240038005224a24341cf83a10766245c485839310d221ac48387650eda1dac3af87dd119a01dc47d85f10bda186c47388b50a262a627f0c6b31fc223328a1c68322831a1c3b481e4a27f1fcc172501d8fde407289ec01722770a348565139809e008c010810b020e03440c35137844a08a413882a8a26b07243f98668a2670a343a28788a2630a344a5512f8b0a1512896c10b020e057c0c3512b892a421424c5129856a244a893cd67119d44963ec85851c29448e43c886aa2431c0c00b511f8de61c0c33088f2a23b3e3c471511b89e216aa88cc2b71189445e18491158fea2be2889c163030d44462e98f8ea21f1f7418c8b7ca21b1c341ba883aa2171c6c38c805aa2130ce4883c0b305b5441602b80550e6d440e3f88552a2031b0c24c50ff884e13a4234444f889a113c54f50fd87320e6c02d4b1d908e))))) (q (q (q (ReplayFast.packedGroup 6 0x22bc7ec48e7800a22bc559839b11ce21c42e4884891df0b6c16f8337037d239e0028033006a2c8c48988af15660e6c38880170e3e1c5c035806d006223ac44883e3122e0aa41d688e711de0b6c16c813d037e2e041138fe1118923be00b8339066e233c463828d215a243a473c0050e22005c38b871f115e2acc448891711d60e6c036806f0fb20adc47388c5059223bc4248adf121e22d462f85d11eae1cec63c48ef907a202c2a148e7800a23ac01980351646244c1d68711002e1c7c03683e7055222bc559839b0e2e00c448788e7015e0b34467821f2276231a473c005006a00c478486c9044d2246002839b11d601ac01a803300da22444868b23066621fc42481470296104416d82b707c9224646487df0d3600143f187fb1122235e2b78ee50fb23d32448ce4f060a3dea40bc00500da234474388911ba907e60e381f90cd1069e0d481a71589013e19183bb1d79008e1918300804302fc077400981b60bf2003c6c5102d0016011856f0012001c00288fb1dca239c02780211205013e2b78009000e0014772804f120500862b7802111de15cc46b832d15310bb631487731c51008e01082ed22a2008c4798009000e0014190831d228d45b63b78868a2d721cc434516782ca037a8acc1650255451e48688c7223f1a7c402506181b60c0a828c269002d3c960f3827f22b13a5e208840d0f5622126fdc5130bba1542684c68d100932761e8886896f3208c5bc4c5990e621aa5f5c5131bf5013e0108b3710fe013a485c879101d23fe43f880e85db0bb479248f78b4a13e437441558eea17ac437415382a6055442b48e585f215b246fc2730551236e437879b10d5009e13e81e6804b0a3434b87888047009c481802105da008c012832105b901de0e08302804f0024003800500ee231c8a88d09004d234e40f8832804f009c0118009000e0014402856f20a23b921fac87b078e21a203bc02105da008c012831d05b90146311906080430bb446980230012001c002802511be4544010856f00a224343f4807711fe0fd447982df11ca236c74b8beb223d23960048005000e0fd44798051121a00842b791511a1220121fac009000e0014028890d0fbe237c3f480210ade45443ff40778012001c0028051121a00842b7915118b22012028d15100ee239417680230012001c002802505ba0b7c19b833906d2231c4678051002e0a3464e88ee80a30144485807711ca237c1d68009000a001c1768023004a0b7419c88cf05be0da48a883f480a300841768023004a0b74405807711ca237c0288009000e001447b839f074223144348e1910d6451c3af824102d20d9a47bc009000a001c1768023004a0b7419c88cf05be0da48a8807711ca0fd666088ee8043237c01087e90fe61fbc48188f712160fd447f887717590fd601088df0fd2240c0028009000e0bb4011802505ba0cdc4638339119e23bc16f836900ee3f1c4724021800a001c00488df00420abc4629167120e1f043e782ed0046009416f83f5191d45a62e68bfca2cf0bb4011802522cb0e2416f402180ee239446f82ed004600240038005004a00841d088c505be0e240274021a2a20082075c87d1759008603b88e505da008c0048007000a0094010890305ba0b7c477833906d23304467402191be0b9c172807711ca0bb4011802505be0da41f783ed01d6008440251638ebe22328b0c8230ba22ff28afc57d20a145763578684a2b708ec1b3515984ee1baa8aac28107c507de11d83d306cd008614281c10042009434681f70446236a8a7c73f1ba9452e0af80e4a1a71acc409405384f60d9a027c04f004e008c029854521a6147c2e5514991061b0c40b512983ca1a2a892c75500c5342601380250d1a1a646844edb8ade2e1a1fac009000e00141fa8ee29d2f009c01286bb0cc538b62df8e158a3e151a459c5d11046215c2c8839f021a0d8244cc899116530ce4408c3280ef0014003800900ee3b6a47dc51d1c29238e1d98797855e445203bc07711dd0fd628f879680ef01dc48588df0fde0bb40118009000e001401288e305ba243418283310fba3a5c467407785da008c012807705af0b741fa82de80ef0014003800922aa241c03b88df11f624343f491510fba38b443d82d7002d38b603b886891f721e443442d798b21ff2062c0c50aa101de46f807705ae0024003800511f624347168ee50fd20024003800522a2455488fcb87120d38b61e585f11c5a21aa1bcc89911660de2716c2ed0046009416e840505bd31663468027004a1a6c34a8c589a13315c47b4b1f8bda169247dc3cb0012001c002887910d617342f8816d02c623bc47388fb1256233a47dc02300420cfc08048e385da008c012914a85af237c03b88e30a221efc3e683cb00e201cc0048007000a21ac43a887b120e005c47d88cd03da0b5a47dc00900a61dbc47d84b90dee4492471c009000e00142f685f11c590b5e3df8009000e001443c890d14b6236c17680230042009419782d7080e087a03bc8df00ee01d43b6827b07921ddc3bd88e3163e00240028007119a005c88f890d22a21a5428887bf1a12385288fc023004a30fa58fc8fb0012001400388cd00a2014c88f8b1f0faa21ac8ad91290012001400388cd05da234c01380250cc6453c4819149120e456470a8e3b0af617d28a7c68d0fe60024003800522a2) (ReplayFast.packedGroup 6 0x40aa7b3c0051f45099e00282669ebb00148014f5b800a3fc27a7c0051ecd3d360028f9a9e4300147ae4ed9800a3e02036c00500d93a760028f209d1b00147ad4639800a18e2035c00500d500ce002803280df00140374035800a00d263cc0051e9900de002803698e7001476c4c55800a3e1257ac00515e91cc6002873097af00145eb4b9f800a3a325a6c00518e52c460028b9e95cf00145734395800a0e52584c00516992b960028c5495bf001456f4a8f800a2a3a56cc0051621016e002805a9567001456c4a99800a2aca479c00515c9235e0a6814106c5210e0028e9d119200d401b87d711ae1a1c46688430b0a24342b78cbe91af210c2c2890d0d1a23cc421c0051d3a23244218b090fb222bc29f84311e9e2e7c559801711ae23444248a99193e243254cc0050fb23d3448d87d710fe21c448b88eb121e2a642e98c7922313d3e3ec8843016a150a74ec8430fb23a7483f890c9d3b210c5848721002e45443ec8a6511e715bc4794cd390463a7246bc25d0fb21ccc22182cb0a8d210e0028b09115e20f44218c73002e235c002890f161220f4457884318e6005c2df8033006e2ca47a788b51236173c2e48ff511a2209c036806f0b0a3524466877d0fe22b0486188ea9613334c00b8b0911af24348a888d711e53ac62c3810296133734584891a9b9b00143ec8eb09613001458485c900d622bc2e38dcd030e245c487806f19a6143c2df88b50b5e00cc01b80310b9e40b42c281031bda233a7d0c5730c113736002887f1f412c2666980170fae21144258393122e2c2445a914d10e223ac4878a991b9a45de41185d110b145364258cd3002e24348a6856f22a223ca8b9c4c5096d0d461278350a2e309541545151800a1f5c01a80370d1a1a548bb514d8fb20b2c2a14b09800a01ac4258b09108a0e4c66980170fae4534438885f121a3b6446b88cd0d2a23ca8a6c0050fb201ac037888b0bf63ac62bd8f4c99a700140358033006e01bc4578ae7122e243c66988451096335c43e836911d624346e68eb1161217ec5b088cf19830c5c6604b098fb2169c5849147827e04a2758c005115e2b9c48b88eb1b9a1f8c4878c35116937361d6914c99a700142df88b5115e243c57382b7056a334c462891311d61fbc2e88f8e99a700146698cd707322bd2479c805060a23cc3fd87dd120e205c15a89170616244a479c0050fb21f5c01a8033006e1fa43f187e50fce244c47588cd12360c0434588650ad9235e00288d691cf1a8434d88c70376232240bc005006a00cc8b89151000a45c48a3887511d621fc6e68017072601ac0368913102e23141f288e722e645d475888f2a05b14f429c84909d63212c4758eb1205a1baa758c005121a005c036806f115e1f5c311862905b62324466878102961f7c3768a5b098e3ac44635175849a08fa54cc005153145ce0028dcd228e21d443f890d122623ac40b88c5072601ac03683e511ce212c8b887e3002e0b848ba9172a2ef1a1c4665175800a22bc57a853d0166400446788c906222a128b9c8eb002e23ce7f488d091cf45c48a3887511d621fc486839311ce0b640029171228e21d4475887f121a37341c9806d115e2244473825b05b623cc46481bb16da0a9c0a1840c902f45c48a3887511d621fc486890f1b9a005c1c982b717ce0b6c00282b70fc601ac45788171096052c8ba88d122e60e7c8bb8b8b10aa215c48d87450ba2233445a86291cb145de41185bf116945ce00282b717020d7c8b9812aa2eb0014457873f19da37542e8839f116a0d7c8b9c24d15bd205e15b8891102e1cfc4685171a28e243c43f890d1b9a005c182832f0662231c467916f8d423aa28a3c0051b9a0e4c036914722de0cbc1538257108d45be00291471b9a0e4c03688af17a6211c448825709aa0a9c02d8733029606ec17048f38fbe23ca8a3c393228e21228a8c2b505fd451e002839322a2105c45791471fea3734035884716da1354399825b05c202cc0c25151800a0e4c45791471b9a005c182833306362434489884716da23243f48a84a28f0014457805515ea2f4a7f0c393028e21226e6c3931102373439488469b9b22041c98dcd10913f660a184129b9b00144578af4958b051c0c24903828204aa47dc32f1b9923ce00b86350d361cbc727800511a2208439f8ad7073e1f8c01a8033060a0c0448983b3075a231448b82b70706205a473c891056e0ad44628913076623ec473839b10920adc46282b512260ecc3eb87e3112223444798005006a1e8c44087950d0a245c64a88cc91cf001444888d110421f8c4278035006e01b403788e70fae0adc15a88c512260ecc47d85c5121e22d42e88d93119a1a2c34387930efd23ee00287e311a222bc5cf88f3a29e005a473c0051086135445785c916da2e7c02d88c9002e096c3ef869b05b20c147274891800a22bc55988910b922b12448c00511f61c5c46488e7121a1f7c4578ab307361c4400b8035006e23cc4248891122e240c54488cd1d7b18a43b7868a98bf0c144024ac5800a22bc559839b11ce243447d87170e22005c4248891122e240c46488eb0fc62a12481c305062e0b6c05788ce912321d444848fb800a239c48688af15660e6c38880170e2e232415a89130fd223cc4248903112223ea54cc73b0e8a3b644664903856a244c3f4887511f72afc48b48f3800a)) (q (ReplayFast.packedGroup 6 0x3ff463b8b9912fe18844b987e51db53ff6182831912a6374e0dd86c1045131de2b78b9912fe25bc63b8b278c522c9a63bc82d18ee25bc5cc897f0fba18444bb8ca919ed31de4b78b9912fe021c04280810d1a1a6c348869f12f625cc4a986291ba6475462987b10cfa089c1978886966701940348b3318ee15e42fd4f6d8fae0c8c17e4c77973225fc59989870fc6173463b89771ffa31dc5998087010a019c0348f6d12de188435c91db0f053db663b8977173225fc3ee882d0096013431a86f90e6e43446abcb9912fe021c04280810d1a1a443d884970cf625ca63bc62912e62ccc4c3862312de09a44bd862f0c6222bc5cc897f1be2258c3ea8087010a3db429f8543011e02342d58b290db61b8423787b0966720b4025804d16661bcc8ea91d923b61cdc318862f0db622bc6ab91dd23a631da8eec7d500ca01a42fa85ab011e150a6abcb33105a47548ec897323b62e644bf896f0d22355a8edc0870102189435c864d092612642ad8f46a3b3012c02687350c461ce28eac04b009a18a431087369ba718a43108c9896672e644bf8b331ba625ec8ea86ad12e61f9435c87dd0faa021c042896b0a7e151c2c38f33129e1d7c64187b310f6257a8ebd10f129d230646085049ba71f546e9853e978b2f144b151d380ce019403485e712ce16c44b54dd38ade2e644bf87dd214a258c3f38dd312de188455689729ba72e644bf90a512c61f9c2b78d2d8fba3ae263bc62f0c6222bc5cc897f0fba1f5c3ea806700ca01a4418883b103a207c1b4896712b6049c6e985aa9667474c63b897b0af210c45cc897f0fba18446968c8112de19245994c77a3a6108c2188b9912fe1f743ea91d50d1a19244b7857908de1ab42a18569011a22bc3188c7712ed474e5cc897f12c6474c4b791d712f64754356897312d615c465f51d7973225fc21887dd0c221a6c64051d38c9247544bd862112e6258c3ea8a6723a5475604380850f62217c3db51d3973225fc3f387dd15592e662c28b98a3a3202c403822897332a943ea854323a21f54552853f0846150c5cc91cb8c6202b44574c818e0618ea5ccd1d312de472c4bd89730d1e1f54552853f08622e644bb8c81130e21c44c18d318fc231da640d1cb12f62a946408d30a3a71f54552907ea3971f54552853f1732021c042806700d221dc8e5896f0c42188c324864d0f05472e3ea8aa50a86472c8e8c0ad1569472e02687d5154a14fc21186350d862e6443b887d0a86021c0428067009601a405688af0c621cdc3c1c7830f61373e2fc856699031f54033806500d201342e691cb12c625ac2b285670ba2320421489670972169c3188095115d33fe1d6885a99031f546404cf5824e16aa5ccc80d0d7a20445cc897b154a33fc4c188450de633d44c38dcf23a133fe67a8987173225ec4b782691a9225ca67ac80d19fe33d26b6c087010a1bcc37c8d6c99ff203435e8cff130625ac408896f0e060ccc19b833912be254c4a7828d23a21cec434839f2159322e0428083191547464b78333066e257c725895299ff1e14408880d154a019c032804b009a212442286470e661b54434832119fd473e73981e495fb026457e4df1a39a37c28e2c0850102076c194822694f711044578523015a150c8508a7aa387042c084808d01c937c63f391cf12de1f7c6f8868d238937c66f891cf12de1f7c4b987e70ffe020c04083051912470a8e7cdf112e61a9c5994df19be247362b8896a9be3472c2a58df10fce32fc3fd896f0f7e37d42238d04a397174c4b54df18cca37c28e4c7df2389471e0598542a38b020c04087fd0ff60c142ba91c39ac6253a8e0c49721f212628dfc4250dd146f638c843f0dd213dc21751bb877646ec09e8aaea3770c6c16d51b985461eba8dbc397153146d6195880ea3670e2457051b185fe009c17e51af8fd637528d6c23d0ddd469616e82d9029246928d5c2b705b246a61c2838700b5469e15c862705ba0b6432e865f0292134c8d2c25d00b5468e34d8f7295c718c436b825b15c62f5a858c2c3058a244a132c265216146863598b46a33f0cdc19c803ea33b00fc2494f7186ce04fc7b851998a3a46628cdc6270cc146662bd853ea32f01d413b827d0de221bc26485e7096d465626a814d00b53f6e28c8fdaa3270adc883519188be2cd481386891e1e03343168034a31f0e2c423518d909221141c68b10a3172a641cd8848a3131abc8c3c1d90d09249e3f08926a30b1164343518390ea2edc8be917b230317c48bfc3cb10d545f643a877b079221a25b5c87916d545ee4ab800d0016003c48951798c4a189c4895151974a2cd40b680dca29b220488dc2a30f6d44663ee88350bff17fc1f74dcd85720aec6e6510b93fa27a471189d2a1ff0aec31482b918e60ad415b8f570992107c21286830d1607946cf86af0e71007e00f801d0c7d43f6342868308b2078401b50ef815a02d409550e98a3e446c58350d981323c62861c94f001a003c00588cea05b1f6417d82ff02d6037a815c49921fe1252173c86b1e320c0a172cc7f0fea0b9417381c9017e266263fca071c3e276258ecc6918fd0a2e14588a8800b001458e4b17800a2c5a801c00521f93fd600290d896db00145b64ff1800a442a7d2c0051fe93e8e0028fa49f3700148744c17800a305a5bbc00516ed3e1600290ee9c73001471c4f81800a) (q (ReplayFast.packedGroup 6 0x328e4bf87e30fbe2f2439d8049194632128f8c96b0aee3f544a74ca38f061a3434f8ca2a3db34a44bf51eb86422d9a5e4cbc90fc61fac3f6897f12e634a44b151e7837e0b626bcc6130cd12f265e483a712b601241cf82bd0f061f6c4b5806700ca01a48f589631af214948f351eb92d6019c03280690ba635ac4298983104620844b3897723ea08f48d951e79b4a259a6e5c51f12cd2f264b58bc91b960122708c2b5083135e63c1806700ca01a44128d789b971e0c033806500d221546a98d799046256c4b38d558a4a37aa69bc97f0fbe32164b587fd0ff615bc2b88c849a4306440df4cc7862a3052024c9570fde35544a983070092346c4b98cc71a41346e3f786130d262c02663c04912ae0eb43f7896b1a522f22024ccc712e60194033806912d6255c8b0896700921cec578884f07ce0f8c3c18d791a6e25ec39f89771a3620944ad91b3056e08f48fb4d7992ae1fbc6aa8953060e34864bf8c158fbe305268dc06500ce01a44b5916112ce300c5fe89630b9a372a663c9570fde012439d8d5512a60c1c3a2897b1a4221f46bc404992ae0eb41f3884f010e02144c188190092346c3818cc712f5346e0248983103235544a989570fde0eb41f38d1b12ee37944bd8855109e021c042873b0e9e1ec43d989730d56221a6f2c73f1c95346e032806700d225ac4ab898322c2259c02488191aaa254c31a87831bca25ec1348bc11c961cec68d86eb096a47b46018bfd12c617347084de592ae260c0248819075a0f9c4278087010a331e66387b10f661b0c4434049930620644ab8d5512a60c1c3f783ad0c6a012c02687390e6e331c0248d79a3d625fa024c957075a2064663806500ce1f8442783e707c6021c0428d7900ca019c034896b0de645844b3881900920ae46f288329b9714946e54de586d20dbc732895a998f1fbc6e04049a3ea1e546638aa50f06012400984b50b4a1bc42d58de51e6d331e3c18cc69aab255c31a896b0f06021c042808100ce01940258069009a479c4bd8d550e7647c44bf86c50f6a1ec443e8737066e089c8f981ed21fe45844b391f78fb647d6296852b115d47ce04280810452064411351f19aaa1cec8f3897b12ae1fbc8f7c30b23d547b6032804923da004411e8128a3db019c02588af024e08fa8f5c7df12d61e0c3fe87ff0d2215c44b9902712c535568f3897b23d625fc4ab830b0fbe1fbc1d6806700ca25ac3c1806915ae3a8c42d8dd51aa6208c4c185cd0ba625dc4ad896715e21c444b185250b4a169c25a8127115e08f4375875d1aa947ae8f3897b12ae1fbc1d68aa51baa21544bb8819130621f48f4c71110892f265e48962a3cf255c3f791e5157e25fa8f2c58517252be63f78af8990f321c64451e38fba1fea8f0c6f719f5477e034804d0a3e148c29084b7160a22ba770c4411dc1477611f87810dd5476e18b8b7ca3b31a844a951d59032215a8e9c30b05d50a2e143828a9f330bf47cc83009a6b021c04287651a69473639d8ad6a39706641b351c996460f8a81bc52b0fb53ff61918e4c95f714b457d4eff836a0b7a6e5c7830b4e1f6c15b8dca9baf207c6cec36f106513961ba83ec89bb137427287869acb0eb457c4d0d896a1692543c6a9150d190e30a864299472eec4a94c858616343418b8dd712c52cce3ef87fe964f22045e94ab5885211a247dc0a502011e0e599898315e21f5447d8423164e150c55a91cb0f052e66181820d05f92ad63ea8b3313062bc45938543173225fc3f287e712e6258c55a808d16691e0e4bb8b270f062e644bf896f010e020464289631946125c225845f12e61a446b2897b0e7a2efa6b2cb27010e020424b845f12e6112c3c1896f173225fc3488b331306184404380851996199c4c3873b10e61ed2651cc8512c61f54599898315e22c9c2a188fb08461a342378b290aca023455a88af032e06746518b2711f610c45cc897f0f0625bc3ef8b3313062bc4308806500d218ec379884b19ae17e41c48efe99471e0c4b78b9912fe0214040897b0d9636745424c858f0625bc5cc897f1666260c5938df1130e2c748e44b278f0623ec5cc897f12de1f7c2b784850af2161c4b1894f0fce37e4348897319122df253dd0a508d123ee59989830f062bc43ea854712de14fc6518b9912fe15bc59347839666260c3ea86250c4e22bc05687830c922bc42a3478394f623ec5cc897f0f06201253dcb9912fe189c59989830faa15bc63b8a7b0a7d23ee5cc897f0c4e189445780ad0c421f5c18288fb05ba253c0dd8c8498d3021c040844709251e0e31089730c462ccc4c18b9912fe021c042806700d21a544bd8c690e421e0a599cb331aca19943108bc09acb2ccc17a854b00d225cc6b2896f0c4a11a45cc897f18ee1f9c3ee80870102111c61484929acb2e644bf8b3318ee32fa6abc12706c931de8e682f496672e644bf87d5166631dc4b58d570ae215dc4b1894f14ca2e947e7896f12e6255c6b28cb69aaf31dc5cc897f0fba20b481b896f1ffa1a4434d897312f647546ab4ffd8faa31dc29f8b9912fe1f7481b896f084610c47fe86110c761be48e58976a06f2e644bf862112e61f946e2cdc50ff53ff663b8edb8faa150a63bc7d518ee189431388af1db6253c053903691f70214041808100ce0c1408080cb12ae07b4187830b12a623ec4af4edb98ee2e644bf80850102) (ReplayFast.packedGroup 6 0x257c5e28c3d987a254a63bc96b0ade15c463b8963016642f2629c0b305bd2d0e2928b42978b021c4a7833519162f141858957056a2cfc043894f0ff632fc3f3897312c6076c06982fe978b021c4a78c8b10092c6e58d897e964b074c17d4b1b963625ec024898715e22cfc043894f01062ccc424895f18a6254c19a8c8b19762c944ab8cbd1cea034c5e24cbd85aa32f43fd4cbb810e253c6458ce699530e846624c6f866a161c6374c8b866a020c2b78c6f81663a7a629cb3f010e253c18a8a89190a307c4b987e912c63f544ab4b1b963625cc0248d51130d2c6e3328b1a967f021c4a787df1aee25fa552cc5312f5190e02489870e0635b44bd40f792d6019c03280690b62372a043c0f712e6184c024898712d631bc4bd864313061f840438d0513061f8402489871ada333462940878c86260c0248987010e257c637897b10f603dc4b987e11ada314c346896b167e33ba31bc37d1915021e024898701ee25cc637897b0c86260c3f0808719521e0c31b8aa50fb532a64b5851d0a3e258c76987f1180e320c4bf4aa5856e375c4ad463781ee25cc637897b0092261c32189831ada21dc4bf87e512d615dc31b8ce894f71d7c30cc87b05eb0f0443440878c86260c65480870fc203dc4b9896b05ea2a942b987f1197625fa043c643130625dc37c87e118de25ec07b89730c2618d4043808100d218646948c530d1a29ec31d4d298c86260c3f08c6f12f603dc4b98049130e25ac682c87712fe33f62bb8cb4963701244c3887315e221143798cfd12e63414654858512fe1f7c3488b1a9a0b3414024898710e62bc442286f312e6184c043808115aa126469d897f086237643ef863a9a0b18d45788049130e33f430c8873108a1bcc4b98613010e0204034868d0d8625fc3ef8b1b0c7632a453dc43114f61242681c6c315a9314e02489870c6a021c04287b50ebe314a637c0f712e6184c32189830e061a3c3f0863b0862410c0d287850f06021c0408c6f1a06257c4468d050fb634a44a98d390d92126269cc08501024742694c2b5056e255c49b895a9a0b03dc4b9868f0c86260c38187e10c2618ec63787851a06223469480691a0a109c2344d0581ee25cc347864313061c0c3f090430c2618ec63787851a062234694896312be10c40d287f1010a020469c8953066e08a410f8807038234143354d3992d605fc0438081051a0c4c69c8809092534e63ec82d91a6b0da41f94d29954a10c48cc4d0398de03dc4b9864313061a3c3f0896b0092261c43c8cee98df03dc4b9864313061a3c3f0896b18de33be4bf85771a7133a63f087fa98df03dc4b986130c86260c381868f0fc218ec2188087010230dc4a98ff70642255c3f981c90b0a2a442484c37866e2ef259fc1a50fc2021404183331d86234e20b895b06d2234a321c049130e2bc4321897f16662cfc4af4bd388d2124a59fc96b02fe01244c38af110e2212459f83690712256c5e08c3712ad2f062c28ba8967f21c4182880f0726257c1898d02966721d45e9464381ee25cc4b582ad8aee32fa07bc6350cca2f0407b82ad18de078431a87830c323bc445746198a4210e467742ad8c3225fc4ab8049130e34a4674896b0aee2cca07bc049130e1dbc3c1806701ee005422c8f1d0d0640bc35a82b503c903de02489870ede190c31a878300ce0194034804d01ee2bac28e91df0a3e148c25b85f5115e1bc4433886f03322c9c6378ed710ea0f6a07bc2ad167e255c6748d2901ee0ba230cc6350cca2f0402489870f06021c04080670096013435886190b0a203424c849710e210e439c8d350ede1bac342901f23be3e142a14d358092261c3588585101a21c44c187e1010e020424c84310c3225ec4bb86151a02254c34e8c809a030cdc7664cef8a7e3ccc2a3461990ee34d20c7c619031e18f2643c3c718c5190e0e0864312ae31be637897f190e25ac3c18049130e2c9c4bd8d0118df1e0c0248987164e25ec6378cef0d62257c4a98685051a1a7439d876f12ee35c637a87888c8701244c386431a530c24186831112be254c5b5897e8c8707043214ce98fea1fa48f689628c871e0c0248987164e25ec4b58643034a33a4680cc8912fd33a63c18049130e2c9c4bd8087010a02042c286b1101a1264342822310e210c43b78953130625dc34e87e10e063cb2321c7830092261c593897b010e0204674897f0b0a1ac440684990d0a21c4218876f130625dc3f087030c8533a63c18049130e2c9c4bd896b191315dc6734c398d361f7c6744b278eca30e207bc0b7017e2cd44b1404981ee25fc3f187df0092257c0418081164e260c68087fb170e32fc346830512e632244a780b31ae934064b58083010215bc2bb8d70964f01244af8393109e0214041806700ca2c9c19891072326103415a83e4964f25ac07b897f129e15dc024895f15e21f8c3ef8b271d7225ea07bcaa50092257c2c28d2912e6368c4bd82690e8a260c43f8b3712ae34045af8e0f2332204407b846f165134064b985851a0234ea6d1c8831a96368a694c5850092257c4b58087010234a476686b112c60c9c19f84970ba61fb44ab894f089615cc7bc4ad1904a2152024c04915a2258c3c18ca38a3a36525e4c7830fb52b462a58ca317921cec0248db3056a1e0c3588ad121f936ce4b98da31b65328e4bf87df0fc6328c4b986911909)))) (q (q (ReplayFast.packedGroup 6 0x3a563638e94a3a300f48e141099eba04228e2c7e9153546f63b58866a35f035c03551ad82d6027a8c4cfbf0f6908660248219007d45d62d78cf8a2cf0324035513183ae318a888c44b1be9443e2d78ba6a21b078c3424ae3809212d4256811f024e016c571806ca1d7206442950df898e12e286ac16b07b542f62d685a5028204a2837c9e50e06277a821c0950251407e024886b1da6219a7fbc3091fab0e8482b4fd38092002c7fa4f8f8c263e3a6f7c6131bdd3e3e33386930d1e26da7c2c47108ee135a7bcc4e70986143a7b0c1d705f53d760c38189028600f40834f5986560d9c0cc81e69e7707046bc4f3387ae3c5a795c5ef0eea219a78bc77710d13bbe140877c9dc30124006800f0016241a769c16b159d3ae601e82289d2b00f41134e4984fe01326f8c0db0acd0136024804c9bb31be43818a090ebe282a6e9c0490be23e24006800b22f600d401983028e0f207c3834d9987ce36626e5c7eb1b2535b63178d6c9acb0c246b24d318d9a34c2684c68f1a1131063f58c409b8b0b047774db7809204f402d4db38e061e220d3c7e11901007600e81a69b471f9c5c3444f805e113a6ccc7ed2221364e4108d929aef15dc6884d75904a3cea6b6c4a3237935963f68d649ad3161c86a4d5188463b8269fc7f51e2d34ee47a8fd29a730d147c74d37904a392268ec7e310a530263f78c089a131f848214373903e0dca665c7e1221932ce3918d988e13207c3844cad8aea443a642c82b20dd000e20d800298ab13e47ac4c418c36332a5d8c7d518a9249e3498926974f1f845d34b798e9e46ba4c3c769231125fe3f68b7892f71fb46fd496f8c5a3d824b5c8251e55258e31891ac87f30c8c1fc495f857a43aa4abc6251d29254e13b901e86a3067c1a8494f832645d247dc09521bd22be24a84e909311e0e024800d0016003c46646378e06375a042c049001a002c0078916810731040344081812a459a034c0490016003c0068c7280cf029c04f406580922ec2026c00d1eb9012e196909c809325ac31b897f010a254c024831512bd012631b897f12d602144a98319129e0c14024896f1a3a012c0da8cac8097013431b897f12d602144a9830f12ae0ad4182804912de019c457843b00961a9c0f380651a12261a032c63712fe02144a98d1d12c625ac18c894f0b0e37c2025c04912de1e0c025865a809b18dc4bf896b010a254c18c894f061e255c18280830102032c47d404b9a6e18dc4bf808512a601a4024896f0096013464280650cb21cd44bd8cb29a6f18dc4bf896b010a254c1878957056a0c14024896f0f06012c02682d90cba0e4c64280650e6902164b58305009225bc04280811ba5347631b897f12d60c3c18c8957129e160468e4d29863634261e382fa95e30ecc5cb497b809225bc3c1865b0cbe32140dd91d912f5260e0bf802092d718dc034804912de1e0c4b589831a12111c6948af10cbe1f6416685469a1318dc4bf80691a1125ae69b89570c6e25fc3f48b8700d301244b7896b00d134de024896f1a6e15bc4b5897f18ef0c84602496b92d615dc63b894e9a6f0ad431b8d2992fe01244b784470f061f6c7788521115e06d4684865e9a0b0b0c3ed4cef8a3a1f6a674c881108d33362e885b10c09331639e8786997b0b343ed4cbb885612da659c805060a0c5418c830f12be253c4ab8393056a441a032c04912de1bcc38b8064994f0af41e882fa9933174c2aa4c8b856a034c18f82fe990b01244b786f30e420196032898298d320646014c3d903e20c2614c36f22612f26220854680cb01244b7806500d103de35f897680cb2f24032804912de06ec65380f712e702cc19a82dc81ef01244b780f712e61f944b587dd129e15dc6e2896b129e15dc5e48ca7009225bc03281bb01ee25cc3f287dd185214ec65982dc985325ac4a78577009225bc03281bb01ee25cc3f287dd0f0630a432f4bc9809225bc22080650f0606ec360865e954b0cbc16c49778b12256e1a0881291a71f7441840f780ca01244b784471b3d0196024896f12a6019434680f712e618dc4bf8d6918d2117c2b7858723ae258a07bc04912de1a64034cdb712fd019631b897f11a6019403482b5179101a63ee80f710610196024896f00ce0194034881b103a207c4bb896712b6147c15e8bf291a718dc4bf87dd12a6255c3f4830f0ff9190e0cd87da8c6f01246db896e810f21e47cb4049810e253c6bb897f00921fa44ab87e712c61f944b991f10c86317c043894f12fe01243f489570fce258c0698083010234fa024c049130e18dc552887511a52cfe2b88d869133064c0df437b91320dea552c637154a1e14446864312fe2cfc043894f18ee1fec043894f0092261c3f487e712ae258c5e2c0d317852c762c38542954b25ec02489870c6e21ec4af8b3f12fe190c5528c84963708f43754aa5954a01244c3863710f6257c321897f0fd21f943f3895712e6258c8f886af18792a9602489870c6e21ec4af864312fe021c4a78aa50fd21f943f3895712e6258c8e291f118792a9602489870c6e21ec469c95f1a6e190e31b897f010e253c02489870c6a1a34348869b0d3e25cc4bd8953238a326443d875f12ae257c3f491ee8c6f25fc02489870c6e1a3434d8b1d154918de4bf8b3f010e253c0248987010a020c58d89830c862f1431b833111a52f16043894f18ee) (ReplayFast.packedGroup 6 0x4a4294cc36502ce04aa94bc7d9016a0b7a1c0c38106fe016a94ac6a701054a463ea8661089214c4425928b871a0e2c02d4a7f8faa29fa7c2c7d500b63d965b68f649ee30e2c57a4e3590e64632576c2d91a9e0b7a25ed28b0fee147429185211236147c3ec87d51ee21a349498a0715da390c3ff856f22b21a143438e3509ee4a445028a85182a282c4d589870eba003450484bd035a068c1188f8506c2045c02d84430a1a126401e8edc9f0b14741b4888f141e0e345888af5108a016c7c2879f08861262948cf710d1a14749498a070faa45642908e3515da390c945852312361f6422383b70cbe064c0d7835f06ce26ac09f8c110e62282a8acc51d2526281c34685230a42246c3ea819103aa26ac34f8a7d140938d61cf851d15da390c7b89293140e1a3428f8a010faa1a14343873b159e0f54508882310a92bb628e8f712526281c34685230a42246c3ea81e119c21a1471a8f710d1a1474291852112364a4c5038ce10faa078434284f725161fdc28f87d91c5e2bb450887e30ffe4a440c9835f06ce04fc8ac52918a3a1f643ea8f6325214a4e346851d0a46148448d87d50d321a444d58a05035e29f2576c68d0a3a148c290891b0fb21f5471781e119c21a143b28aed1416059434d8367140a064c53e4f71a5161fdc28e85230a42246c28f87d90ffa20143f187e51c86284450383d11c5e07847b8928d25233f4c0678edca51b1f543bc886f09ea1a2a7b8c3d1046e47cc7b8895ea5171474946928b13854a3e1dd82faa51b0c1428e85230a42246c3ec928d05fe0bec81683bb016627b4934831513554a36182819103a62f9c4d5831513d94a2e182830b062227b44c8837d23254a261d3897ea50f26cc637899883870c1c15881c318114a16095805b02ce0e2c118835ea5070c143fe5281860a0b7293fc7610ec6002a93ec58d1dda2d0293dc0a7163949e693b89b10d3228c293bc6910d3e26ca8dbca390d3e26ea024c049236d46560249194a33f01248cf51a5809246928d5c04923554676024919ca31b01248c651a78092469a62ec04918b900160248004a00701248014ff580923fd25b6c04916d93fc60248ff09f4b01247d24fa380923e8a7cdc0491f35305e0248c1696ef01245bb4e39809238e27c0c0491f0138ee0248e3a9ecf01247b342678092099a7adc0491eb53d3e0248f4e9e9b01247a64f2180923c8276cc0491db13a360248e8c801b0124006400b8092002a007c049001d3e260248f8895eb012457a473180921cc271ac0491c692f5e0248bd6973f01245cf4dfd809237f25a6c04916992c460248b1095cf0124573439580920e52584c04916112b960248ae495bf012456f4b1980922c62576c04915d92a3e0248a8e95b3012456c403f809200fa567c049159d016e024805a956701245594a9980922a62479c04911e5240e1b2835f02ce240a5eac7e517a949d6356876724e71174344527180920134005800f001a00dc344526f8c261a4431d4d1586523452936c7110dd949ae02485c10b7a016a934c7d90a42148c16e81ad0065499e0598145028e441c3ec8542a4cb0c5c2ba8804a4c70c7c930c0b3162d33de30a8cf6a4bf04fc095525d86523f2292dc62d0c56243292cc6250c4e243292bc0492006211c92ac25b05bd411e024800f208d382602485eb0bda3822929c04924a617c42f7800aa4a701242f885ef001a3e24486525190d23924181524f80922bd439a524d8faa492e26984d50a8d492602481bb21e6197c26991a4a48f294c1d689f8a48b158c7a552438f721eec5ce52418fe6358291fc52901b946a602491a8962f012488382dd162e48f612c923b829a0e7291cc25d04b60b8291bc0af06623c22919c39f10dd412e024886910ce2edc0b783d7209548be0248a990dd5447688e8564a093012400790489da7012417f86871da61a125c8c56f0fba2ab44fa8b91140e2df418b858713312e462b787dd155a27d43c287f7105a48cc522922f111a2e4291ac317100948ce2b78aad0fc61ffc18b858113312e462b787dd155a27d46af89cb172221ac1ec83d70f0548be5c8856f0fba2ab44fa8d5f13961e143fb882d0be2179c3c18a17144a22342d88f33245d48c637b8dd6972317bc2b787dd155a27d46af89cb1f9e2e42917cc7b14792e462f7856f0fba2ab44fa87850fee20b44cc8317111a2e44435522d89e648ae29285ad16861694914c14120852ab63f28aac97231f741cf856f17222a244cc89cb13ea0f444f090571449489e912851d0acd489604680dca4470f4c1af827b10dd3a3e0b78e8ea4431a3434f86a10d3228e45288a430c421d945d9521f8fae1a1c787827f03c948762de85aaa4371f3490cc5d315b5485e90b8a59103a288290bc8191046287a90aca511032294a909ca052423173c6bb520f834a3632906c7cd15b5482e37786e904f608fa904c049001a002c00788c4a40f1ba43768631240b09e411f4bbd977a3c22901c0490b8617148018fa4a31701248c58844a403012443f8f66a3ff01242238a650cb6197c77984d504b6016a8fec5d3179d001e19e8883000d47ee2778425096d47e600a84b104812cae35a8b2aa3ef036418151f58026037a8f9c77b10dd410e0b29042a3db05bc8f651f18d461a128f7c6a70d0947b60b385a6a3bf047c1b251d988b615928ebc1e100dd)) (q (ReplayFast.packedGroup 6 0x1a349798a050c424bde34281e301054bce15a869f0d3626ac505831d03b649d49798fd2a5cf4b9c5b080df0132023400887e70fca281c97682b525f20f5c17882f91fa6369c27a92f6a5f32d843f3899125f227b497380df0132025404687e5140e4bb415a92fd141e280c2e68d770b5e16c450085eb0b56151c5758e00a5fb264418b88691b4e21cc5028a0b1912280a97ccb610fce1f945038991056a1fdc97c52fb84a60a9a973cb6101be023400887e70fca4b9c50352f9878e3ff44d5831919cd4b9e94f92e708ba3f4a973d2ed056a4b9c310886f05e20be497bcecf25d31ad434452e7a5da4a7c15a868b252a0bcc0ed8ecea5cb1fdc673cedd10092d8615a831f16c24b949738ce7019e4bb49798ff525d201bc0f0862d08ba1a2a97ac1b505b94bce0f192f187ae0bea976c7790ef63f4a974c2b525ce1f9c31592ec99cf4b9c9728b61063e0ad417f82fd25a2078c0f083d9006a0194315877919ce4ba2976c4bd0fb54236446886699cf1f9c5b092e7063e0ad417f81e325ca078401a82fd07b2019423192eb178627b496889ab062a18ac3bc908d0ade3d5494a8a0b19ce2812846cb6125ce0ad418f92d105fe07040f182fd07b24b940f0803500ca118c97587e7178627b4976908ca5df06f48d28660a5db1f9c4d583150c561de423186830d1a00e47aa8d0714154bae7c485270ad94b9e5b0831f056a1f943f38a071f920f5c1ec87830bde3f3a972cb61063e0ad43f287e70022032c0528bc305fe0bf41ec92e7140e46c4294809f25ca081416e52e7863e0ad406582ff05fa2d841ec806507ae029400881db0ef24b9c3ea92e9a52a3b3a973c0a501960ad418f82ff03b6004415a8da71d9d4b96080813b030d2d863f287e30fce28445228c8b03c22d84972803496c31f8c3f28a450fce2844069846516c14b962949016a5c729144de8d9f14754b861e8886ea5bf1d8c14c87b0a5bb0aec15c88eaa5b709c415352d98dda1ba40d0823ea24b1d5c89252d7879621a296ace1910d21dac7e952d3815e0b6a968c1db05fd4b3e3d587a304bd4b361c8838f00b54b2e70791990292134c02d52c98a3e4b1e58385a5023e12b402d52c58faa1bc4961c93b12a54b062b884bca57f220c6a5492b8a2624aa95ec32d065600fa95dc57b1b41229e1c588a6a5731b242c292b78656204a95ac7e50fd2272a959c31d056a4692958d2af131e0c2c4c552af862e0c444e052ad93360c5c4fb52ab9052209c4ed4a83969a2a0c9544d038b0a340a954c847108a171c80152a5849e090a94fc3d723e54a6e35888fea52705dc7bf5291835e197a8acc87f1f4540b63f088329cf31c643528fb90d0a47ec0cc86f09bb306b416c4bf190922114541c727200529fe1b490a894eb06d433044bd8a3a2fc45088a83141e29d448f8e791386148c290891b14fe282c3469293140e319c3ea91590d0a1d9c006875d14121f8c3ee84bd13b21f646ec8a050df230546eb89ab13da0f146314dd98a3a1f5434685210a46376448d4e798a3a4a4c50387d522b21a34342873b17e2284425e8ac713b137662238c1b836a197a53ac51d14ea270c29183051506283c3ee851f140212f43ec8dd9205a441c1b48c1a9bb3147453a89c3060a148c290891b0fb206440e982dd135602cc18c899094ff14745f88a111506283c3ee8a7f1c9e147473c4bf18a3a2fc46ec8a0b1cf329d494d89c294eb0c1428e85230a42246c3ec8311061e26444d580b314e937665f88305252214745418a0f0fba12f429185211236147c50087d90faa280c93e8e6f06d2376488382d9078e06b47bb4bf1a52214745418a0f0fba147c50084bd0a46148448d87d51cf2282c5f88a0324fa39bc1b48dd9078e390c3fe4dd98de621ec435886909f21db46ec800d140a058c0da84130f3a197273cca7f0a3a2a0c507929b1c8639e294dd2910a3a2a0c50787dd0a3e280425e85230a42246c94d8e6f14054a6e3ec8703140a280c93e8369063606d416c4a7f8a3a148c290891b0d361a8450289ab035e29fa948c51d13da2a0c50784bd13b20dbc3ee851f1402306e93e8a0297e314743ea868d2526456460d8a0696b708e40064a83a5361fdc28e87d9252228145ad8a0b0d364aa454189ed07260b7c05985331666284476e8bf095074aa428e9291140a2d6c505869b0fee148c290891b253e2a0c3f28e43140e078440292ab016640b416892a4a55714743ec90ed05b94a7e28e87d9253d2a0e28e929b252228145ad8a8314154aa628e85230a42246c3ec81b1035a2bd44d592a913da2ccc1c98a1125560c1418c910713214aae28e9291140a2d6c505869b2536393a954c51d0a46148448d81ad135606c457a9291140a2d6c505869b0fee0c5454288051c8615bc952900305aa4a9e2218548a54b14743ec8edd21da441a5adc51d0a3e280425e89d910562b9c4f68b5b0e4e2c442e49003109221cc7988a110fc62fe25adc51d0a46148448d8b5b25472bd429992a18fb206c41cc82de96b7147457389ed0a3e280425e89d91056335c50887e3074e2d6c501529f860a0c5c16e80b313214a4628e85230a424a4448d529d8ef621a294dc51d0a46148448d87df140a4a460da8f85a5220e641cd8f84a5231f6416f92970a662db442544bd8a3a148c290891b097a1f743ef8a0f140a0e240da929716da) (q (ReplayFast.packedGroup 6 0x4c4400781e30d0e1a9c97353118fc61f94522862b0fce284427c902720ca294c6448a3aa6131f8c3f28895148a1f9c59a8a1099cf1f8c5b08895260e4c243f28a4503b60bbc66d931119ce3c3c34188eb0c423b42673c7e3134628bc2bb8ce713794c263f18895260e336c988839f0fca29143f38a1116c2268c15a868b0d1218ac47580d920960bfc18d89ff26121ab4529531182de13e4140930d8016003c4754cdb8fc622543f38a110fca2914986862d03c24c1c15a87c50f72117c670868b0d4e1ab427c8a3b14a64c3c717816d1fa648847b18a4d034a336a987c4f902de0a04006530d8d1a117c6705309937a44ec5175307912a1f8c3f38a110fca2e94522530581b214a42b65303878a019415a831b07863f4c17f52f3801a3e22973d0e11ed62012960c5290a4e23aa910c7730ee23f4a7fac7670ed23f4a673c68d19712ebe3da87ad04ae0a9244ac2b50fca22541ec8baf01b617c45e1830319ce27d4340886e99cf22541ec8baf01b62f0c2f88b610fca1fdc673930f056a0f6406d82fd063a0c1418185f110de1a044cc8ff514491a062f880db07b201c4717868125d615b4294806a99cf22541ec8baf0be2316415a80db05fa0c743f287b919ce26cc4dd876515a6396c4d389ad06de49f44d74ce7912a2ebc06d85f10fca339c2b785670ad6117c9608a2499cf22541ec8baf0be21f949738ce724422892973c89507b22ebc2f882b501b60bf418e830300e24b843b281e7033a33ba673c89507b22ebc2f887e519ce48844f04ce78fca225403883d9175e0ad406d830305fa0c749798ce725cd4bce2928e5b0eca079c0ce8d94a5cf0f642f88a1724431d944374ce7975e22543dc931107b217c462c82b501b60bf4182922110092ebe44a83d916c21f943f387f71322281c87089ab175e283c76e8ce71416497e3b2916a99cf0c6498b4baf912a0f643f387e5140e43845b08baf13da2d5c0b68ce723af1d9443d886c99cf1f9c4c889ab06321fdc50586a119cd3e5625a920a975f1f9c44a83d90fca281c87089ab16c226443fb8f9523ae17342f68edd140628040bf8bae9f2b1f9c3f28a070e761d947ca8a0b0d4247828ebc895227b0f6443750e1856a0c747264f8988ca119c0058036912b43841eb83d1073e22545e18b610fca1f9c7c48999140e27d451289e10f060c5c98385ef178627d45128999157228fc89d89b31696074c22d92eb0ada14a44664f89a1c20f441cf889517862d843f38f89132227b4501904b135644ec505913d23ae2a0c507522b801e002c006891aa3af0c5c82b89d8a27b0c5c3f389d9073e218c6959057141d412e15a831d25a13e2687083d7112a3e2443088632096119c975856d0faa14a48eb868aa09749c403486710faa15b27c4c895178643841eb839f16c248ac5a58f8910ce2b3c3bc876525d636fc00580852092003489e90c29f13225415a90e124560bfc1828b4b17860f5c1e8839f16c221942f78f89209636fc0059209010a0034861913b20ae005c5418906a4572edc03250e1856a225417e831d060a0c0c5e18b610fca1f9c87085cd24be266450389f5136628942f785e7009a392450b827702fe15dc3f287b910d24bcc52192e724560d7a979c57710e64c0a92fc5cd0fee078c02687790bde17ac4c889ab1dba2804434925f10e64c5c505525f940627b450785b11aed438615a889505fa0c74182830317862d8492f81e321c20132133c1e304ce15b292fc7e50fee26645128ff524bd4b9e98889e0a4bf21ac437888d0ed639227fac577136631649814a5f86da3dfa44acb610fca1fdc97380d925e6266451285772612225452f89f5062e05fc7fa831d1366497c970930526074c5c51f525f8b9a15742b085e7142e48ac57b812b027a05042a1522b87122ebc5214ff581b20ad417d8ff50bde179c7e9827706ce497c4af4ff5856a0bec43592e1260a392413f888d25fe46cc1c482d903263b040f34a5f81b20ad418d8aaf06fa0bec72b835f1ce6103413b824b00663fd41208f8925fd22563f292f3261228945b0899925ce036415a8a5f060a0c5c18c82fb13ea26cc98992fd14863fd42f7922b112a28fa915c87b260a21b252fd30925e64b9c06c8b61056a1f9498689f506360bec52f887b260a21b42f78fd304e2103c20a8b558722061252fd2f30fca2d8498689f506360ad44cc8a250aee28fc981880514be1a845aa89b2912b1ee44378e4909ee13cc97f922b147a225450b53038fca4bcc51f8b6126124c344fa831b2626290c4cc8a250aee0da498189b3262f1a8440253038fca4bcc51f930925ce03643dc87c325fa3fd42f792ff26054c4e1c98b3310ea2b14208530d8fca4bcc5128b61133215dc0bf92e701b24c2498980b7147e0ad49868805063a4c5635089b2a6271f949828e5b142e27843dc886910e6290c988c36f24f94c3e446886aa61b28fc07788050142297c35082dd037626ca984c7e525e62d844cc80b7056a0e7c1e382f1144a27d40bf83170aee4c2416d930b814203ba984c9f5062e2e6a983d05714854c163b6876b1fe94c0e7408a3ca6033f4c1eb8e4910dd0aa6113822504a60aa297fc77510dd4bf615a831d1ec14bce97380d925da4bcc97c868b08ce158c94f8fd2a5f318b43158032a5e74b9c06c82f903c6438c7fa52e78fca1f9c50392ed25ce) (ReplayFast.packedGroup 6 0x4764679c84b05860e7c2a193bd054233cc12f53bd910e1ecc12993b9277602cc8d58edd18bd4eee5248b7914814ee652b8a5920aa4ede3e291e2a76b190451b5041a08229229d9ca330e9e28c29d7d0e9023e147c9d784a5090a1b1c1e8805b0782150c6a781b123554ec63ee8f72a75f17ac9bf53ad94ae28ec9d5c7c51bf14e7e15288870f654e4616193910a3e43a41a7811f06b61b24221939f00b54ea619b8dd8a74f0cdc16c539f99e64e7a9d2ca59141e174c516538ba71628129d1ca250ba6281a9d0ca531416174c514539f80ea097c76182aaa73b294c51f8cb1148d39063f58e40a737380c519861b14614e6652c8a4b1962290a9cbc819103629329c8c2c32722189c64653958fe239029c9ca0d0ba628aa9c8d0e9069e047c1ad851f0886016c1618acd0d9606ac12f821b23554e3e52e8a36a0ab28bc82a8a56a71b212c422838311154e2e2e98a22a71306743ed53878c5a34129c2ca5114aa292c64f8a38a7074e0c3fa87f3140d4e0e4e187f113954e063e289d10fea28329bfc51f0b494df639e8db2a6f70e3402d5379897a2992828d05111914dde15b86eb0e262e7c8efd1a923bd4dd60b5816506cd4dce13e83e2a6e3059404a80e4a6df1704707536d9b0e28829b5c7c50d2235e29b4c6b9178d34362958d0ca6cf06ec19782e0a6cb1cf430d86950ccd4d8e0e387530cd14c36006930ca6c31c0c6c6535f852e0f0c20a535d85461abc1135165856e4592649c7df19254d6e28f90e91c0216aa3f4d2dd05bd1f962df851f1f02211438b8b6d027e052487485ab1c02151a3e2c7e50fd21f12969c7610ec63f4a21bc4370926130c21752b580b64b349694e4389a24b323f1c76f10dd1f1672187e313aa4ad43e28ba50bde17c48bd53598fb60ae415d8036a6af1f5c16e531f8c42075498f53558c421a0c34586a903c94d469588804a69f12f498cc57d238d465e2be93430166150c2688af52006460e0db82e0a2d715942b3846701a23f4a3e2c7e90fca1f8c4ea8e43256a1dec3e281d925d11f163f187e90fca275495a877b22d6273c72187c51382460c4e991970e064d3a8cbc7e50fd21f8c4ea8e43256a1dec98c8e5b138a271c3e289c12306274c3dc8e6e8f8b1fa43f293190fc6275495a877b10d21fa43f2916b07ce1f8c4ea8e43256a1dec3fb888d0f8a27343149351107a117c75e8277232e1bc420f90a4a6a318a43bd86eb04ee117c34547c58fc61fa43f289d5256a1dec72187c5269f41944e447c58fd21f944d28315138e1fa43f2916b139e1bd43508e430f8a1ee431d8c8908624d0c4c5534998f627329a2c7031cdd4d0e059915ea6331f8c3f487e513aa4ad43bd916b139e390c1cf827d079227049a189a508be1a2c3ea934f2632271a9a1c27d0fc61fa43f289d5256a1dec9748e42822718843548684821f043c0895341862a348a974c45f25d14c9609f812ca63344ec4c580cd202945ae3f187e90fca275472192b50eca45ac4e0887b176e21a496b83c922f545ae3f187e90fca275495a87651c861ee49a09349263217c42f785e7268e271c03289c504ee45ac4e99343264a39ba9a1c5b10fca1fa44e492b50c524d4298cd3490fc61fa43f289d5256a1d9498c93430c5a079413e886ea6871fa43f28e430fc6275495a8765204d4c9637986eb1ee94c663f487e5256a1f8c4ea935526924d1472187650d5e075498c9343269e4c943415319a6921f9495a81d503b21abc9aa93451c8601347c48c270faa4c629aad3490fca1fa49a089c9256a390c3f189d50d3e26940ec9352a68f17c49a35353974a2cd42f885ef1fa546463569190a6a32e9c4e6534f8c5a18ac48953498fd21f9495a87e313aa1d949a4934d8d5a1a229a5c87315054d263f28e4308be4ad29a2c3e70fc61fa43f289d5256a1d947218305062a4ac44d286af268a1a1434487d50fae18b499280a5019a027c16e82db036e04fc9a48d2b10de0d3c1ce53498be2156c0c38104a68b1f943f48315134a0f9c95887e313aa390c95a81d903aa4d143ea87d70c5619fc48980a5019a027c2b68169268f17bc02653458fca1fa418a89a5256a07540ec86af07ce4ac472187e313aa1d943418f89264a17c4068852920254d0e29480d71846159a9a0c7e51c864ad43f187e913aa1d9483252958c424a5299fc2c1057e210a99ec6210d4e47fa99dc169057a0d9c747824f04814ce64d786a1145147de2f885ef23ee078c99c87d7057e4c94345533983c60c0c991856312dd47de160800b03c647da99bc03506054cd615f806aa66715e48ff516b8eda45aa8ecc57923b14cc62bc8da0a65f075c181532d87ae0f64007532b83ae0c0207cc54701f214fa555c6b508b22aaa994c00f08c24baa939c77924e54c9e1ec80cf060145763b2915ca64b119401b5323a0c20c0c8fb92ed25f24c44019506187b24182990cba514212a1e3108a86a63f1aa4343531d984615a298dc0db078a0c0a979c467078a0f0c979531998461592989c1db16554c46232868aa6130eec1b05307966a336e06c92f896c33b4c7fe4895974a15e42758f128fcf09cc3d947e58fca1f8c3f388951422291422f87e3112a1f9c5088cdb0fca29145b088eb01b22cd2973c1430309339e37a8e4a96c34c1c3f18895261205b43f28a450c562d844d18ce721c226f418c8a2f0aee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x241c4758819290e1adc352878106ae1baa577c51f2136219457786eaa137147c583835917e50e36831838b071a0d3402d84c50ddd0d5e1ab8bf29d470c2c5ea4c81a3520b7a5cacb430a3e2e54425838b071a0d3c84d805a972b3204a048b431d464344a40851f09ce0e7c24284392926246c47587ed120e20645ca5493a90231e2640d40916863a8c868948127a6139c21883d110c621942f385eb22f62a5c23780651d7a1e0c42288c90c261a3477087e1292624343618c80a927246c3fa868d2895434675194090a3e2d0c9e984e700ea0f4c1e69493090a11bc93d8543244a2ca42fd4ea3a8122d0c9e984e71a1a2bec9648b0700da23240378033006e08d41a7884b090a3b842b5891b21a223ac3f68ea30dd618a43c18269002e1b0ca4b90469d4723ac036806f1dc20e7c39d8ea2a1a3139c9e98b4315f63434036806f28122c1c1a7884b1dc200dc24292c9046a00d428f85a508621a3475e87830c26526c37088670fc21a3486886410e0606949678016a9373434036940900de00d401b8ebd0f06184c3f084310dd61d7c640cc81002d3a8ea4c8ea3208d526636186b10f01524e1408a9700d92d0e2238b42a90f002c82387c5290d515e292945a9d7714b475d800aa883059c035852d0b4d2d0ea4994090a3e52545a1800b288243a25a1d49309ce50245a1851f090a10e4a2d8e9c9687139c9e994092926147c558800f0016232403280371d7a1e0c7e98b4324561fc4a4a8863090a525c486881128ae0ccc1ed5497801e002c3468ee51bf1525628f94410b4d524e27393d30a3e0a0454b806d090a02b42a15491985627eaa47ca3714ae504e52a9413148152364e48311132d522e1408f8d240d5226222805aa90f2e5447554858fe650baa41cafb28ce1692a40c00b09e233d62968cf4a7a7111c9e9547f9c1e15ec0468568a8fb4b346adc2bb1ab54f1615a93c4a8f7292c4e98a431f8a26eaa3cc7c52802295aa3bc9e10e8a279263fc9c318fe26aaa3aca29144a289c4e3942f135d51ce96682dea8e31f143fe546fa2762942a36ca4d0dee294aa35ccf327c951a608182f10215510e52c87eb148550ee03a83daa7a7139c1cf851f281250ec9ad8127069e0d6442594670b4a4f4c1de83bb0782510ca0f8e9ca8874efc2e685e5261a45ec3f78856a7a7147ca1d84e726b6049ca3385a5069e212c1ac940908621a349e9944307c601b42118c8ca8871a341e9942b001e510aa25cee527854f4e1e683d10a3e4f4c3ed84231d3a15ec63c53d3a77e17341cf843127a617341cf85e5208e1f14a2554679c02107c03754658f921f141a489e6a8c70ad416e53ff99e64ffaa26c51f289a16a2a30d115141d517e18d8ece970f1f145c3545d91062cdaa2dc5e5001e002c63c54598ace36847e980d908c200daa2bc5431646471ca2ac0ad01bd514e056806ca8a311bc21c8b2901b201b2a27d35b289b4f5c2a1544ba7824fd2a24cc2b1475511e3fd8dd713f55116525874f1485510e77088d111921be43f08f2ca8834f5c9e8543f8fc218eaa1ec33505b550ee9ad816727ae147c9e8543998f23a72a1bc00b002d50d618a9048a8673b84a18c8d111921be4797542f83922b2aa16c2b5188550ae2f585a5285314ac296806ea7a750849e95427a84e209441089e2a84f27ac4148a4c993f28ec5268a53193e295aa10c7c52842295aa12c7c514821fac52b5423834a087a9ebc08f27ad50863f68a0ca83f108c3ed541d9ea627a44148a4aa83714ac296806ca8333c04419541780e201d4a02855d0bf5504e1348a4ea7ff4f949dc53fd80ae01641ce44e789ce502400693ff27fa139ca04800d26b60d3c08f827304f2504aa0ad3e113aa1fcc52254138886016ca08c1b104bd503e4048f0aa81b1f143ee93f0a817215c52b53fd89ce50249fe800ca81305bc0b38b06a80f0a344f9540587860bc4a01c88910214fce78093f3147150063e287ef13a14ff69fe93ff8c624f8a9fec0710a3e00449ad93d727a14fee161827d27f308dc0d153f787a60f5400653f5a77e215c79a53f394961bd452853f1a5621ff255fc7c5147627fc5298abf13a94fbe5188b7914653cd679a8a58a77f4e5c9df53ed9356331c4f653eb937a331c4ff53e9a7ca4f9e78f882513d14f9642b885527421d149d153e3850209e4375537d937a296451d8a45149a27fc529828d26f94efe9df8a58a7c31fac3f789caa7774eec52b53df82de059c2d453dd87b20f5c00644e789ce1214039851f002243a49eb8542a7b70afc9e280b527b306c402d53d7827a04a26aec6271ab94f563e287faa7a7215c9dc53d1890a150a321c6430d154f3e146873d279b1bdc3c44e418f8a390450653cb878e42329e4c5250ac94f1e584884aa78b4b349d7c31b05b14e562929391890a11bc2b24e418f8a1fc452044e7a7221b0c2734cf3a72a390450844e7a1d20d3c4259391073e1a349d784e70b9a1794278896327724efc67986af1c82215a9e1c7fb27831f749e04cf3a1d20d3c42584e709e2258c3469391275e17949dc93bf09d613e42e6835b0a3e0e7c67983bb1c8a215a9e0c7df14714efe40c882114954e7e1ff83fd0f6533ce42580750d1a4e7c02c84850d5a33ca9dec331220d33de3f08cf689cf4e44874834f275e047c1ad851f0d1a169425284b309e6139c24286ad00b6) (ReplayFast.packedGroup 6 0x32041268259056e06dc16d836506864dc47584ea58bd61dd475254c18ebe1baaa5ec5e72791320615b8c80a9774f8c11a86eb0dde12cc3c053cfa79e2952a56d42f13a14f3e52489b91482293c9e789faa94b1cf467d53f58b2e1ba427c8780a7d335ac4ec53ad90f22e8a273c52b09cd4e561878bd489cf004c25a84e687cb111c1f251c385720aec63c509b8296053416f502f863a518a7cbc2b918e5379e4ec80bf13192d0e966936695df0a04433439590ea0e5254bc31f28c50b5e15d82d687cb0d5c5778de702de165ca4583e5152e13e400743e595de0d5c6f38597291605bc9358eb70b7e14dc29e85c1168613442d784310d1a122424083e51f2e17ec1f08e9d09f21bb44a7947c9f2f16fc0b788650bd618e40058ee10c22529446443e582de3adc36186c71f2e17ec1f283e1288e517a7cbc16f10c621942f590cd21360f6a6f3cb4315de0d5c2378431090a1224240851f0b8214f42df926b08724e546f3902f275a3e5c039807102d6059ca4c900927d13e5e1ee926b0a3e0f94140900927ea0cfc7cb840323854eb628f93ad02d6059ca02cf2327d301ac9f2c2bb013d4f4e51b8a410c262e529d6c5bf073e1a341f293e30c2218a45ca8e45275a4ec651c8a2d141e15c46fc53ad9c8a3c7c9d893e520a940be9e9902f0d921ac49d6828129320f8475b84b3288e0c9c01385ad20860bfa9d6cea520124eb498183e0a75b4f8ca45806d280a5302817d48728422214346902f05020f8475b939f00163a9c25986cb0b5a0a741919043020e395c76e8417049e1bbc30887fb17294e7ea10890d119252f44834eb7846600343188eb6a05f50841cf868d1d4a531c03283c3205e061ca348edd27d24eb26f3d26b0b7e147c36186c71bce4e7c3b194bb07c94e7e1ee926b0a3e4024866939f0806042ca5693f5a9860f926f3cde70ec61d849fa83c5001a52ce15a945ea7eb4fd49e9d07327a5379e80493d327ea43349cf83fb1bcd4f4e0b5816700d60b0404f539586ae2bbc21c926b0b7e14f42408489090a2d0c23784310d1a4e549e983cb078e0f24a6486b129661dd400694b0a9934e04a638775001a5312a63cea520125316770800b121a52fe46494bd802e3b9469653d3a4d616fc28f93d3297e1b24a5e926b0b82147c8048867101252b40c383db0216530e9f1948b00da038ca60c7d70b3e027aa5fc5bf0a3e223443394bd85020f6ca5dc1670b5a52e637094b79de252d6791806aa7a71a341ec83d727a61ac4a59877527ba52c2a59cea5201252c6770800b0f06005c46494af8c26069a9e9c3d707b24f2c6ca87750dc24f4a9cac35715de12042448485168611bc2d7875f152e170429e85bf24d63a94804939510f643329cac75f156e1ab472086c721364e541ed90d502c2040c1a194ad9da201aa9cad4870d8e1ab41cf868d27c618c40368ed1060a4e52a55ca4314aa2f544dd549d93be2dcc4f953958ffa279c4dc8a412156274284dc39f07b20f5c9ee81871dc2002c9048dbf208e41240429469103e233c1b78315223235da5a1caef06ae11bc9ca816f0b2e1794a458fd316512bbe1ab853d0a6e426c577816f168652742fd807507c20f941938b3707f610e4a2382daa93b2d0c577816f06ae426c2df85370a7a147c268846f0bca15a47e9949d282e0f7421c8dcd066652a696682daa93b1b0c5a1c3570b7e50742d7843116864e16a4393f310624e125a1c68d08620e7c84d83570b7e2bbc2e694870d5a2d0a9fac3e1110e1f9e14087e695df2bbc1ab84d10a3e426c29e949d259a4fd4a53c31b1bcd527686883e0a7eb43441f2512984a6095416f4aef86ae147c03a8e0115de0d5c240846f0a3e14dc84d856524d616fc218868d091244a436186c90d624fd41ee8ba307ba09cc13c83fb07fe097c0d88ed100d94fd6679941d073e0f0c9f2937ca25309f414080710d1a4fd41ee912928421a349dc839f29361ab4866939f27764fbc20191c31dba37e29fad42104e609f414083c3110e1ecc894949aa1370d5c2df926b0a3e16bc218868d213605bc43188650bd611bc032848122524fd4a4e800f00163b8400688c90d8652960d38016a93b09e413983d707921ecc21c93f3283a1b24358949d0c66065c12f8369294720dca50c9e9293f274c4fe8a43126e26eaa4ec7db1de20ae403653f58bd6179c432886302de521c9fa94939dc250c6007800d001650c29fac27307ae1ecc9c0949aa2531844345939aa137147c1ab909b0026107c273509b8a3e43441ab926b0b7e14dc29e85c10862122423784812792426c9fa91290d62524c43c886709e616b46a28128a9270f6c0c39469288e1f6c3198d13033a037c5915447857e0b040375129a7921a34a2383c72702524ca4d861127361de435a9128a9374fcca438b950ff618ec52e5497945a15c450751298c8644a2a49c87b0ed64332a23c3db030e3654a34944727961de42798d1309cd511ea43868d0d5a511aa43d3c1146e1f8452a54479c823b743fd8a3713ce292452a86f9288d4fd68688e0127a7002c27350d180e6059c70085aca1370d5c2df85c10a3e01d40388281079238042d6812910ce351435886ad11192e5651b8a55034e293a5a1d42527e92bbe00984e78b5a0e360a0816702510d5e1cf84e727a62d0c5ca864927c60e34220851f28122bbc84d948100de)) (q (ReplayFast.packedGroup 6 0x2c5c93f906d090a12b42a180b5015a233a93fc6c724fd4ed64f389d112d6295a7b9d4871ee64ed293fc19f290e2c5c10b868d0d5a5094a6e876324fe1d8472492d3001a231c48687fd060a0c3c180917aa9bb2c5c2378485033e52542a18ea309664f942fd808d8ad2023463c53e58c622d6c3754bf9833e2c5ca6e853d24d61b1c24086ad284a2fe4a7394b929d201ac09185ad02da4f92a74c63104661bbaa73c88729cd2fe644394e70ec649fc3b0800d11d6241c48b88c7118a24344878bf927ce0dbc18a83a72231539e3d9824b04a6095437587d705bd537636394dca9c7046409188cf919e016aa70cd1b22f5537658b94dd29c252e483654e1962e1ab4242819f0886538c2a154dda9c22c5c35694dd0e761d8c93f8761001a41243c1904722f623240e4936aa9bb2c5c356819f284a1214221854329ba5252a70c19f162e1ab423784850d1a110c2a182b51d464cdca7094e30e761b9437094e9015a3a7405a94e700b553a615a8443090a1a342d38db7011e01aca73d425290e471c0d88edd034607043fd8a371af22902a72c9ff13da27c49f38cc8a9c750945be94dd8b9a5372a70cb17090a11bc0cf82b5266e150c75184b30bf652525fcc763261a48245fc8084a9bb02d4056805b201223ac48b88c517f34f9c5fc53378ad21f6c06c863100653a8e2d290990b55067e58b819f0ebe49ac29e8ea30c72165c3eb86ed049a4abe12782de9d47085c46d419f962e1d7c10b819f10f621a25bec5a7292a36dc04788cfa01201aa0cfc485266e1b1c58b86ad0ebe521c46787d70dd6067c2a18091119a245c463890d1d46244a467cb17266e121423794bd0fb618c4a438543238e02b476e88cf123624349578b7ca9ab4f5c16f5337856a085c58b88db090a11bca5e87db0c62150c8e380ad1e324cda58bc51f162d513e3ec830305f60c7c86c53b985fa0bec01981dd1fa52c5e58b85bf287e12149c2d35b214242660b493d69d6f521c3fe4b17a772521c84c821708621a34242848908de1ab436394251d6e4e1422194d5289e1ff48e380b3060a2c5c7688107057200ca75bc43108865374a7094e31d6e498c8e354e1a9c20c6c9dd54e38862538c75b8ed11d3a3c64180819105ba14f405a8f3726b5538e2f285e90ad237147e9906718f15386a1294dfa90e4a0aa6ed48708623cd2a6dd0430b554e16a6a9425290e4e14a2754d993d20ecc4e953b9a1324ee435686c709121214a4384310d1a536ca1f853d1e6a4e44a6c83312297042c768914b020d5366a27948729b1536e22184310d1a3adc966831b287e14f416d54d99dba3dcaa6ad4871e69533e9ed94cd815a00caa4cc9df074e27ca9dcd0990d5a1b1c9dc948728d2509ca4c943ea7731ab4221846f090a4264218868d279239049dc8eb7277650fc93194c2a98b27a41d389fca9873b749e154bb8e9e354a9ddc9e713f60e9c9dd54b193c60e9c4fb544f93ce27441d993baa133147c84c85bf19ad4266242848121321b1c10b84310d1a513c43d88db29261db4a55c29b0f65524e2f585ed290e524aa2dc00b0251513e356945b0bda521ca34941d289e52662d78bdea8b7521ca34943f0b5e516aa34ca551376274c18794aaa8b7521ca0e8bdea87f1694a4a943380e6380284cc2170d5a236c2f685eb1b2a1eae31981a1001a06743b688690f560a0a75bd487288e0afc160806d00d650ca715c3a113e52f7ea4e8835174e38aa32bc85507cb0f943a2873f14790f9651f874f148d085e21c821686af0ccc16d4217842e195c84c835709a2085c36183e508621a34237851f0b7e49ac24086b1046a3adca5d87d70c622f7c2cf91a906c92f7e3768281293213e45ef806e9d6f0f4c1ea8ea51d6e52c2a09c613287d426610b94130caf192432b9098a8270d5c268821707ca147c29e926b0d620adc64081b119a14ffe13c827304bd085e21c8216a70b3ddc3fe4b95946e292430a8b948fcf08d43774217888e0d5ca6185bf09a21f9c363888524d614f424283e5073e1a3423784890d6a4ffc1df83bb06fe0a74a099385046a52ec12f87d7042e0d9420b9371020e2b12a09c3bb29994ffe93594d5284a16fca4385c10a3e0f3c1e6945b030e51a476e93ff0ff6504c51b53ff9dba295c4ff8a1123b6268a9c2d3bf27fd1f9e22394c307ca533c1dd947906ae49ac1df83bd0fce16fc2d784310d96535c9c28ea71d6e5312a6bcba5166a17947e954cf888e533a868c16f21a1533e1ab83e5298616bc24285bf0fce533c28f84310d964e1431482ed07c61f6c16282c300d54e169df9384a9ab0adc8d48c81049a06c41b28125024e01b41f154cf8a3e0af4a6794d38c921f6aa67c2bd079a10c4346846f0d96533ca1087db0c2218a4a4d47e7888e1f9aa68cb7927451f9e1ab94c324d614f424283e509a21a3423786ad284a1f9c1dd837f056e3204a6693bd049a06c476e8365024e37e64648df912195336935837f056e32049de824d06ca166447d856a8fcf0d5c26886ad0902530c2df853d090a0f9434688870fce5332a67d45b07c605ac0b7856aa8b70f3c9e485e5001a516aa66d42524d6147c15b91a905b6320412681b106ca0494093859907c62324486945921da37e2a65cc7b14a9531e2f394bd159e219aa61c35707ca0f042e083d5030e0f44935853d090a13442378489297a) (q (ReplayFast.packedGroup 6 0x1214a5e86c90a3e10c4346952b090214f4a969383295e28fc51889f52a6b1c0ca99c7e11bad52bea579531936e27e449789cea95f52bca97c9b113e624dc4e4552d856a0c84a3187db032e3b3aa95c68d13be2784837941289031b24240846f090a147ca0285431d4a3c8c05694cd118e01b40358917119a2dd4a94c93722f5549e35e80669fcf3f9c4d755258fb216ac8368daaaa4724bc4e855219456295c5c58a0c98e30da4638551f96e627eaa8ec0cf1fa54eee57293baa67f4cfc3ed551b8e8a354aa8cc84510962c244455515904a30ac8088852a963215ca8a94b0aa2f01347e98300aa2b1d3ca874aa5a59a2a92a83c5cd1aeb35d4a8389e2a4871f745288a4329b2490aa89ca5314ae29144de8a5b13a9544604a8032a037406c4f5550f93c20e9c4fa550b82da542aa86d39314ad542e0b285a8aa13512c429550799da2792a82d3350fb5539652b87dd14b14fa6a728d5313d24fa44ee550393ce2b1c4e848f7896623da149c22f0526097aa80cf2300d953fe0198035004553f64ee85d313b1404680889f8a9f70ad418e82d8a9f304fc6d554f595b6266a5edc9f517b626caa78c11900b553b6005811d2993532402d4067888e019a74cc13f1d31530e3ee8bd498ff27644e189ed074231fa7ecc1491fb13e9e7d38968a8bf103c209833b1cad501e700927f0bd621b29facdab0fb54f4e4f389b9148227ec49b89d0a3fb27e41d089cea3bb501c4d84eb7855e27424b7c06912de31ca58bd0031095019e58b80669d4f3b749a84b9586863b3a033c51f00cd067e19782dc814f1ba413d86ee80cf2e540cf868d1d4e1ad42428eb727a65094a4791dd00e601c42f4816d02d21e048fe8e9d014e1f5c03394c2814f5094a4793f50a86029ca6151fd888618c480493f500b65094a4794ed0a8547760cf8b951d4e1ad42428eb727a610c434691dd1e5217ec25986e90c221f5c3188e9d23fa14f475151fda84a523c8fe85cd0a8616649e1809f20aa3b749c780cb034e517a8eec19f172a3a9c35a8eb727a6523ca128885290e4772a25d44b0e8a517e4e7945192d62792a25c9e112d6272a8eec6b50bca4144242846f0886085c34691dd0a86170493585970b3208bca7486ef00da51443eb809f019a517a8eec5e5289653c48ee54f38356087a828c00b20a1517ea2f87fca9e302b40db905100da0ae4a7850519dc21e0c0069051261953c611794f300d94776a25805b01620524055814323b9512e318808ca3bb4774036944b057e48942b4544ba66e512a8eec00d23b9512e03693e504ea104c9f853d3972a3a9c35a819f08de3adc2f684811d4a521c218868d27a653d43eb944b24d653249cf544b8d1a10c40cf8b951d4e1ad42428eb708de120475294bd27a653d43eb84431c8217b42a194f10122016ca64800d289553d65ca8ea70d6a1a342428eb708de120475294bd1c8217b4a7a926b191a165c31894f70016512aa7bc7771f1953d63468b951d4e1ad4242846f09023a94a5e8eb70bda110c72094870a8653c402d87fb1dba49ec772863116b606ac00694f383a2068a9cfc00b273d53c672094ed8162530a9cfcee10f06003446480170e0649ba75bc19f172a3a9c35a8eb7291e5094221846f090a1a345be853d24d63684a7682b905764e7a8fec9e914a2283c5218a2d14b220948fe54ed836e40bca7654ef8356068a5bec5a50966150ca4a8b7d293701c43c04eb7833e2e54240846f090a085ca5e8eb70b82526c93554eda90e06dc16e9473066a4fc2a75c83b106a207c83754c98eee08bc375549b9d4a21bc3bb949b0c621b842d6945b2973048c035549b90de1ddca4d533585824cd2a4dc7db296e0ad4a644eb7972a169424284430a865254a5c8b7c9d4f2e540cf82170d9612142378eb729363a9c3f1549b8d9618a4a088ef1273d3a9e3148ea722da17b442f8ebd0dd609dc0344eb78c523a9c2b28b350bd23f4c91086eb0d1608bc4a94b958a3e2e526fcc86f24fe16925cac19f283a521c218868d1bf23adc2428f35172a11bc3e286b527360f94a4d88530b9a4f22a73c1b705b1537e34693c2a9bb272413489cea92709a44fc545f860a3da4958829708293dce1f288529d6f10c4346846f090a1ad4a5e939b1c82526a6fcc19f086212142378df90d1a2e5436594111ee61f142b48c7901b2033475b4f73972a1f147b9939ea8230ae45665405a87e4d6c84c8542a4ff13cc7004f73a9be3b4275bcf771d6d37e60cf846f090a1b2c218868d297a37e42e08b950f8a526c30887db1ee61dec3bc94931c0216b46d5809b057201aa7b9cb950f8a526c30887db0c860aec6394df9a87e4d6c2a185ed27ad2fe651d87df14ad067e0cf8b178b7e212c467c44320051e764eb83ad137d067e28f9487162e085c218868d033e2fe43ce84d10a7a49ac36382a1259a233c6fc879b0826312c0ae94049bf34b34a71900900d60aec04f947d28be4ef406b81a5049a3b7437586111ee5233e26892cd0d5a49ac15086c7162e085c467879b0826103c1988ac4919f1344966942524d614f43469009119e12cc2cb859f24fe1bac3eb939128be4ef476e80e3013e37e293fd2cd045e0934005878305c22434463830517a9233e7c686ed1eae253ca39479d97f22c5c93f906d095a1214467879d0dca150c05a80ad259a016ca08806a919f) (ReplayFast.packedGroup 6 0x1b0492187dd2bca50943468a2d2bee57e62c38a76abef26842bb95baa4871b049214f9b8376188c7cd8660a487490caf294250d1a1fec3fe83052bce57baafac0cb006557be2b78a771db9551e15a866105ba18943139546a4871ae4af092432bca509434686c12bdd57ce32a8719234957c605782e08c3b187433355ef8ff61ff42b78f7714ef147c53b55ed8ada11e42b355eb861a0ba2af4c6231b2942ae1d9830f2155576628f80b52bb1579e15a85251b2a1894313864b2a8e4d5aaf2c65300cd578e42b88531e5e1d1473455e1984a191c6bf55df87ca2b5aaeec37f04a20d7a85fca4f217e295aaedc5af18f54c2615e9308aae755cc52b55b5a4d62c1aa40d48115f550aeada942aabaf17ac8de4c258d7230942df938caba30f3c1e6800cab9b16fc42555c7a726214aad4c1250019355e1628d56a86b2f640de8ade9aab14ac6aa4c25984a0adc28f8bf29aab12d421786e909ee1202612c6b9284a1a346128a5729ca0adc6aa86250c4e192c47587fd060a02b416e4d55a84a295c033868d0cc206eca898d5520aa1fea612d3bf0d725094ad495c7056e0f94ae8864b0c4e18943ea95cd184a0c145f391ab00b256b4037806b00da245c3609434ab9b1f74ad78906ab531ae49df94252b8e019c33081b5037a0adc35c95d72b9a14b4ad455cdab5a243493595ccabaf0f949df94251d6a575aaecd26b0a8d56b615b81272b5a2beaaebc51f036a06f415b95c52bae1f749358547120e169c2d284a91b6d575e0dd81b5056e571455181bd24d6169c2d2811f024a016c25488c7119a01b400b824114b60d7c48982cf2a2d575622b842eaba753342a255d1a4b23ad4ae255cf8a5657362d385a5023e12a402d55cb8b4a57262d78830ab8f17347b955c5824e56e457d4aa3954601baae1c1c11595570619892b4a08f002c82350b1857a42c2714c7631c5156fe9f18e7aab7b12cc3b086e8aaf70ef4abd55bb8ff620143ee89bb06322682ad7c2b70a3e00440938afb015a56b42de81bd19014c1698295aeab7343dc93555b784ee0c02adac4af00dd56ce257800eab63174c48755afab4a15b2ad6c5ad098e46a4ad5caf706ca09e412055a9a4b21f6c330852b036a2432ad3c31517a9569631286270065568e9c58a3aab4314ac00781250b59542ea858a3a9e7f3cfc80d559f93c627ac4f089d7192a26fa867d0cf00b556764d58a071412270c0e48e26aa3f547c4f3559b8f8a29043f989d0ab3306dc16e557799020adc1269576ab2f186c33554ef83a253baacac6f913e5564e01b80330ad55646a0a8a45137a2934a1789d4ab1f26dc51f89cf03924e72ac6ca510fc228d2ac5c38106c5562615b90f6ab0f104c404840cab0b27745b989f0aaf355e452a558394aa29245d38a36ab0308d49354aa5836e2a92abfccf31ee555f61af826f081d55ee14d8412a9ab451ca6a4f5f9ebe2952abcc88f146d38ae71589dea96352c44295577a3520d7aabac8572ad633b4797557393a20eb44fd557183ae0a0a535ca6b2adf0c2c18789a8aadb0794aab40678872019a3d9c4eb09f21ecaab5c9f717fa2732ab4c52b20da23dc053800eaacf21dc70c435d86ba1bba574c87715d137463eb85a11ba139961618e64842f0b0c10b556583a20a0aab1c9b30e9e26d2ab0cdcb1491557e118955ca9571db443d94aaaabb110c02d555b8b4a169c262811f00b555664e683ad13ed555e27a84f90d155556161862d27f2077c006554d8716212aa69c2310345491e528873f14b13cbe92389ce9cd327d41d689ca842f08f41b3406780ce085c15b8f2f09a214f493591a91cd23202797c48500ce147caa694d317b20adc218868d0a8602b4aaa86ab0fb62b3400b86291192241c38187e11e5d555628f854300ce085caaa53ef939227cc1d693eeaaab02d4a6982b7088646a402d835f0fb608c411a8632aa9b1214aa65553856e0df49de555193e61be44fb554f88923202aa6c06717b2147c10b868d0a8602d405694d3290e0adc21884432352016c1af8af7046208d41168125120e01bca1854d3856e534a61dca37136230ec4f95539949227dc66389b4aa4f14946ca53f9a7f20032240c6e9014e1e02033c067090216fc42288071096400c262851f1d464282a85d49927dd3f9e7f389dc8903019c35884809e4f542c06f448180ce1b0c2404e9d80ea3c9a57cc2af15f12df628f8ea30a85120674e844300ce1b24a93848106664b347688b7d0a7a49ac17081b1295f01b4037806b20a12df6242851f0a862df4a9e4e9d8902019ca9386c9090a22245d48fc32a96147c218868d2a723a74a57554b948628e452889bb13a61d1468d54af9f8654e4a0a93a3274252bc794c26913bd3a762e6939096fb110c242851f0a8602d402d80ad08de12045be8e9d1e46023274ece9d1e524022aa4c1e305f5551ea6691b0aa8b27241d993eeaa871d1433655418e8a304aa9fd47b14b154f628f8ea326b63804a9dc07327ad54e6a9c8a5913fa274c9f38bfcaa73505478f8e471f852be61868af8aa6f27dc4e68a3d126e26d27e1c9eb148a3f0c4de552b8b9a3d02240c0672a561ac4240552b80ce21c471d448180ce12149d69527042e019c361851f090a11bc36494bd090227a452189bb141e27f43f8952b0a7a54b449789d2aa57147ca0285431e4602b4483448188de)))) (q (q (ReplayFast.packedGroup 6 0x4f0c3fe8cfd153615bc2b88305133a273cb1dd62b207302cc01e9038ac7318c40d1551b94a227f4a8d89e8ac67050c0a282da9cbb39748e1562b941609a450741f3ac562b940f98a2f0a3e58ac0fa8a3b148a2fe452b96332c6a58de67e89a2ac6b161c8e3563383ea07cca128a570d1a49ac9e18a2f14ae15dc82a89a3268602cc1989631a472019ab17c7132b8958b642487a310954b3e11881b1259d534e16194d2ac5707d40f98a3b14ae509436393eaac530b0c1b2500582de4012b13c27906c15896116835ea3d316fc5a691e9108a2c446fe813f26b638526dfc00f1b7d588e5cf87631f1953fe19781b7043d37161918b251b8a53fa592c2bf1649588619a899eabfb0dc4afe41f38d8e07cab0fc2b505f558762dc870b19f14e4e38a9392ac1f583c2d6561b8a3e14fa458c385036e0adc16c43718e1a0dc4458561980de12e22a0c5412c2315bc9e155bd8c6256f4b08800c9f2b00543178f94ac231d8c9f248038c5e12d421788031d1958060d5823304bd57c631784b51275571e4f08b7313e957162568962a35b0b14ae291ad00154eee31784b52b7a38a4ad051df856e477c02d5393870a0a7c11a92d3836e097a67bd003109107ce9698cf70e522b7c38887a303e646349dd52d383e62954a1292d32c0633de0f98a41272629243a7882119ee019ca1285bf214a571a9c9ccf715ca07cca128cf7272627ecb0a81f319ee019cb009003162e211c56f879b046a40245649610a727019ca8685bf214933de0f9942514aa33dc969c68d25a6292452088192be24e4a969ca4114921d3c87544e1996213845bc5081abda036c96990809db318c41618ed89d2f0b14ae24cf783e629540fa8067146e29044dc94252c0a57e467b89e72c32509452a8c2b13f64b3440c885712d60e7c4e882b506363dec74b82db030a057c9ed807103ce0c02b0cc51f0b9a54342bc960d0a8a02b4b0bcf232b2533deb0288192c0e0e7c42b96052c0e33dc39d87610ec6346c82383cf13a1585661589e6ac270f3c1e69046ac23355c486560f92c6049c486454d96e6279a0f9c1f32c0607ccb02854d0b7e2c5a964d26b259115362a681f500ce509434695f91dfa4f0ab06c62f096a5752b05c711162d15360f9854d2c071c545cf93d1a4d6147caec80b527a11536b0189b30fbe50942a65603a84a07d40f996050d1a019cb0187df0a3e57e43fd87fd0ade57bc1828f770a8a3b4415a93db1e3a31e2b04c5771299580e3ef96092c0626bab04c7df2bf2331c3fd89f10aee263ab03c2b7235254e2b02c713095a143422185bd09ad580e67e95f9131156c603d807d07e133de2e691a9056e580c6868afb2592429480495b119ed580e93582352c061bb2824c00b2091136e26d8666ac07167c1b256018e2212b428685c309ad57fe28684d6a6f754e4453937aabfb0dcc1da553986c20d7c08f905ca7931c341ba88b0a7670c6c15a845b08ae4c0c6e293b8928718bc4a150818a4a4f242b3845b08ae03649f29592838f071c3ad8d78a0bb08d402d4cf7846a4024564891a987700bc016866a89cb12b426b4289851213920f9c1f5284a30ec0f98a33136a1a34a9c87fd060a0c3c18c89cd13360ad4afc95fd220d22661268898987707d4a1293c10fbe2b942df8a83276627cc3d18bd91aa6277a0f9c1f5284a07cc4d98a310a9b1a3466387fd13ea0c3c18c89cb2bfe26620f9c82103ea5094346874f187607cc429854d15ca26a43fe831713121fec2b7851f0b7e471a2a6c5cd278615bc620844b0a9a4f244d541f38e9e20843fe8315061e0c640f98ae51382263c42985cd0ff615bc82e89ed0ba627c20f9cd932786173418c8cb1188207cc2a68cf7141e4204a3d4c3b83ea5094346960115ca30eab00c1f513621a3451c891f062a0c3c18c89f31392265caffc2b5277a57e4afed2cd09a6019aafdc39f15ad57c63a78c4110a6112c2e685792791578606c8457006d577eaf787faaa274c0c17e52b380b24bba7c0d2b327fa53ea612c315062e2622580c39f2bbd07d60fa95e5184a1b047c081f52a2657844ea8a45149a186c5728a530e7a50943468b01137930963118717184a579e9218660ab3f02b470a5243abce567a7c0d5e503ea490c38b86230cc21ae47c083932b3f06f456f90629f031c5c7c0825915be567aaf3c2590e2e188c0da9003095a482a921d24303ea544caf0c2b506360e4c16c8655037a2b7c425551383ea5794a8986b903ea3e0480185c32b3f222c42252438d720f94af092432a053e064458f80a4871ae4af081f52bca490ca89cb6d0e5a5762a83c3052be23dda921c3e5284a541c42583932485541ea1285c315be400c0de8f810cc2222c3ea87d70c4a189ca3982d9102e1024047825f048a01d425c95070b594a0e4f28ac7139d490e69b959e983f0e9c5bc41f58d82544c92195e10d72539452b942503ea1a349418623056a5794af99547037a06d490584ad2bb2016a0fac9bd14b2294c522868d149a51b439e8cfb13fe0c6caf38a110e7a389c9e681f5183d544e36092430d725394a8955f78b5a05047f85243abee57ec31192430d725094af095271482293c3a293e72a1a214aafdc6c10d72490c52a95f72bc24f9ca1289b9149e292437b8a410e8a1a3467d89fb0636579c9c98f72abef490c52086b9149e1d14af09502a487) (ReplayFast.packedGroup 6 0x279c0f98a490ebe1ea4aec8869052607cc70489fb14820f5c4e8892f0d8e26e23d4c1f30526292428f8a41146e184c34687a300ce1ea42f68e092b7a581474d9081100653dc03685972b3d1ea60f982931492360c14989fb14921e8c0f980670f521d7c4f38a412ce649ac2739009121a1b1c4dc8ea5125e27441ec83d7208d59ceab484e5160e538c9eb8e14a98f0af496a429383e60a4c43d91e9290e531c3e2868d27861ff47739671860a591a96ac3d125aa4942b37c25b190159b6006800f11911eae15b81f310c617b42f587a300ce1ea428f87db0f5610b400795b909ae42048d4822d15c156e62cc95b8acd7385476782dd036249aab34c9f3144628144e48983132d59764fe8a2d13a6283c4c189a0852759748f48292accf516c0078cd8accb56cc25c566387ae21a2b21d643141d597e1ec8ee0852707ccb2e94c7290e0a4c3e2868d27861ff4b2f8ee7060a019c26980b324721cdaa63c51f0bce236cb308579298d59862f3816b2bd959760f9965d0bce21cc3d180672cbf1f1434693c32bf23b9ab2ec1f30a3e21cca4387a300ce1f1434693c30ffa15bcaf78a77297a1514af692b108b6115c46d93dd299959161e98ed900d95256a4a96038a3e169c9eb85469d4b147c0338ea5096611e42d6808f0a8957663af8866aad318bc25a95689bb71f540938ddb1aad4dc66e888da8527580c1494e9b80aa5762149c06703e60a4c3af87c50d1a3a6c43d8d4d23bf57bc9e15081a7a2016a74dc1f30526521c28f80672bf21f1434693c327e215bc77385e7210135362f3886695370f2c2f6886c928714ac4a1429390e6480a0fac0cd006507ce54d82930d1a50940fa81f30d9628bc9b88e9b14762fe452b91df1a9a268aa7fc2352cae2b244754e9ba6e20a4c0fa8a3b148a184c52b8a9b03e61b2c3468393065e16fc42586f31d3636329b8c1f31536364e4458d728ff72b6c4e84293953607d40f994250b7e0a4c5188d730ff6222c1c9884b1c7a28cc2df851f1b262de42e6937127150a4e54d81f5052616fc0f994250fbe29043fd8d7311160e4c4258e3d149216fc28f8d9316f21734a869371873e16948528a8f236650fa6b9c5bf0a3e212442283892006134c2648b1d9d4638523fdc5bf2316222c1c99370852707d4a12868d1ae628dc3fd942503ea35cc5188a3703e61b2c54d82931466591458e803d29fe4d3ab22d38b1b250a4e6b981f5284a28dc34682930ff73bf43fd4293953607d40f986cb05265912b2dca990b8a23cc42456598a4a169caf68095228d595e11a8d56acab170c9458846aca72094429564b824e01ba58ec1f32c9607d458e8a9b2ca6097471e805b09a616fc28f920f8b0e14fa58eca9b241e592cb298a990292147c58e565383e6222c90788451535594612c8255043d592e9078a9b03e6222c42455039532212a907c5bf153535ce54d81f503e61b2c346920f1482293c3a2964b07260cbc2df884b1ae62f9ca7d95029ae71bcc6b9564b83ea07cc365920f1482293c3a28a9b284a1a344fd96452c960e246a989e6ac97293c52486f5148235cca7d957316f135ce52086131ae559164459202a41f2a6c0fa81f30d96509434696450726592c8ef85bf109638f4b28832f241e2f9c16c82bb2a4a0ae4a3390a4a41f1bcc9cd868d241d477e9cd8393065e00f4a7f884b23be593e05982e0a69f152c9a754ff865e0e4c2e18adf036e0a74a7f93c505b20ae40f6827d04ee103c41e825eac972a6cb2283930b7e4dc64258a990e3e4f4274dc1a505b21f641c982d905c20ae474d51df8de6483a74dc39310961c7454c871f1cea02a475184b5102d39d608f8e9b23bd0a4e1978393007a0a4c425964b15320ad40578183029e042c73a858126e10a4e90183930b862b7c41e81b7053a53fc14993c52c0207b2b22ca9b03e6509434696451116593cb28cee70ff5593e2df88451092400c26995f8ac9b12942548468ac97212ca1e80af1531591654d81f30a4a222c90185bf0af242942a18849071254f2b1bc50f0921480e901918aac6324ec9644a9b953628bc0f981f514762914a4794872c6e2a6c0fa81f3291e1b2ca12868d066a58c482a93c2ac6314949a19635016658c267ed23924d52a6e0f981f5291e33f451a8a3114721d1440c8a9b2716347254dc52503ea33f454d81f3291e509434693c31c863bf267ec1f303ea523ca12868d19fa59149e1964904d258ac2b88a2cac9328942b88a06ac8f147cb1a80b32bf258c6b18926aac8b28a450596438ae24f0a67ec1f3153607d4a479487284a33f2b1eca2d0aee2682a25ca250aee266267ec5250d1a58f467e8e432896590ab1fc8b124d5512e13496409c8716049a18e430872470a67eca3f242a28a467e852510a6554c72182b5289558f6346963d2c7e5914b20ca252c822662b22c68d04d2590e51689a12c8315dc9e1563f947e28a467eccfd133958f62e685250b023974721563b84d228a2721d3432c6a390c9de503989fa1e1a5c8c23d03452a6e0f981f5291e521c36594250d1a2e4451a8a31147227cc3a288191a3a4e2c2bc93c30ffa2a6c77e8305207227225c8c68d2c7628fc52189f5144a4f0c3fe8b91153615dc2b883051396266481c8a06ac7758f451689fd0d1a4f0c3fe8a9b0ade15dc2b8830513a658ec4d0563d84d227e451482690d1a)) (q (ReplayFast.packedGroup 6 0x46c2b2fcdab288e015c25c55df8d824d426c8c1bb205d260e56f872d0b8a170c1ca913d2c62219cb3382ab108212bc4c194471b2150fe2df9602a6a3147c14994b726a2470c6ee9494a6a3122c0f9868d287e1f7c2df94952c6a594489e8efd26a150fe14994b709161f140f9868d1bba50fcb0895deacb3281c39e8a0aaca321d443356118b4e57b4b0890432cb25902b21d13d1a8a451c09496419c7a212aa1dc073287558c61eb886eac23598472d44af80e6004c25781290b59583e09f805a9eb721d47ad54b78a3e52daae5c68d28e152deae5848b1bba169425686d7162d37762df848a8dc352dc3708ddcabef57b4afb80d71fa557deb0680332bd93d9e43a8f66ab9752a42455593836e53eaa54c51f0b7e169ca4a8d0d0b4a04642568a9929c54b3e9fe84b8a45b13dc279842f00dd470e03980710ef937762d694e92971336627b922c891b02546ee85ad098e169a245c48b0526470cae5877d00e24b3ca0e848d2bca1f140f9868d2c0616f466c959309721894a548a2d141e15c4afc95baa9531f74a5455cba59e122c246807309e6564eaf287c50d1a147c2d693d70a8a15bc2c395baa387123424581f30eee1dd431195e50a3e52f48e194b71dc1470e24695e50c46470c34687dd09c952f628f94bd0e364004a91c24d159153b693594df837a40028e1c51f2c1a15e48e18ceea97b12d468695f71f291eae28f87ab24d656d470a85a5095a36da3d5c1b92001122e24687c5052607cc34693710f56274c5288a430916292c360942f1375122e24695e50c46251c2459602a59f1b0424647a98c461ea2846d3e529da01b27cdc32f1f351eae0f98293211a1eac246851f0fba07ccaf2868d259e1392a54c5af295249aa272c7c52bbd122e28f894714ca2c1c245847909c9251e2e0926b1fe2400412686ea89cb04647f8894709ca538a967ce5b259e57b23d5c1f310ce07cc24695e500e6580c93585c10b5e0a4c44680750f5621baa54c8310de6508e0de8660a79712cc49d47ab8fba10041fd87ab283a20c437981bd13051eae7f887aaa6e34f2c4374983a00219844c1825e8ffb508c435448da6e228b424694870f8a07cc346851f295252f4a5f93c30ffa15dc2b889a11c86283aa5fc86b0502597aa5ec51f145a1f148ec9642a9534dc4516848d0f8a07cc3468d4d2c851ff63e2868d0ffa59c49f8537183e60a4c246886b10ce508c14094870d1a147ca548eef26e2059c2d686d700ce477aa54c51f0eea13cca0e93f32b95508e14085252cc257b4567922d1fa54fd64ef836f13e54ec6559824f07394b56a4e8831106a41bc381836f13f14486005800d224223228e8c32f035a0b82773c32f295130f63818c3c95e712b457945418efa21ba246c293091a1cbc033851f23a21f140f9868d111a4b54773886f0efa01c42a08a2d0f8a1a34b218cd98b7a170428f857919b14b56149848d0e5e019c28f91d1290e1f1434692d50efa01c49d88541960e4f5c2a053b1a7e65074ae44cd9abda52f4821845719b14b56149888d03e64b541e5886ea3bf1f148ef52d5852612349f99495283a19b6a4395c8891b474414986cb0f8a07cc346888d0cda12349d84ee787920f2c770448d83e60a4c36591d1111a1a3496a848c963f0a74206448d8cda147c3e2868d10de1ddc9b88ee71a1a2c1c58f8469024604647bc84ad0dae1b94035805b00ce06ac14e825f080a1234107961109211236b28848d0a7d3b9e437877726e249ac2de829d0a1e4eec2b78ee7067600f40c0810b081a14f412e824f09222b2423453bb8f8a537a9b8c7c5001e002c00694bea5ab22341e483cb08020ffc007800b0f06013400688c90062005c309942326c119b628f868d0af257b49c894bd2c1a112c23e92cf1cb61cec3bb8fd301a2035c0b295930b5a56d411981ab0dae0a7412f84052ca207043e2866d2c814b3e1e496611fa5474614992cf0e5e019c03986cb03e61a3428f888d25aa474443784f30b4a16b42e093f4a3a301cc446851f0f8a21849e583ff080647649e1856f23a23b9a96ac51f00ea01cc68992d510de13cc85e52d59a26147c20083fb1b060e3493585ad2b6618cc0d0819704bd4b3e14984b303e61dd4039851f156216b42e08dab27ae223443783ff07f60b6a149c6b90525498e520959b2a4547a61ea8e9700d5478e3928731023e56d209dc15d0276516a8c7c4c70b59443e3e2868d23c538d615a92629b072c1c70a816727ad260e31382448f57188c9f187a98dd6253c330429383e61ea414988731c6a2b7c394918e85271ea414981f31b0638243d5887b1c311eae14981f30f52360c704910f07a6179c50685ed0bd60adc3d592d51306019c269873723525892887d10f0f463862887c23b0eda0f4c71493710dd9360e0f98d8311b5260e1498a49145627ec4e88a55146e443c70a95ef2bf20284363899f1e0a260a6c1c29303e61ea41e983d5208e360caeb4ea5896658c26c1c1f305261ea452a8a3707a60f5482387a30a3e360c524910f15f62c1c2d2942b023e0d3c25292cf00b5360e25993bb2c1d1ea60f987a9100721cc8f447a9852607cc3d4887b1006236c704892f8eda21a2401c2930f5207cc1e583c9208e21ecaeb47a9852607cc3d4959b1c82179c46d83d907ae411c29291d88f530a4c4f38a5513f60dbc51b888f0526) (q (ReplayFast.packedGroup 6 0xc843258d948f5310645218e39018616a44f08a3f14621f843818585275a528a2d4c5a901861064af28a250d7e38e45218a4513c2207c3d483e51ad62aa450389cb23320c8415a864b0b7a4bbc93547a98b52579474d8e390f5116a620c8a4314621f8471c8a3f0e06030c28f89e1103e16a42c2872f00ce572429f54a39bae27d2a4dd3832b3952568f08a08a85f219c3ba94bea827002c464540f94a21d1452c53cf946a1d1451d53b980e6526a9bec4d50e71106606186bd083147b631385f68f5357947f887a88833030c3648418a24701ac037806d2ccd3c9e6ef92cd0a720b82273d59f057602b4acc926a8833106428f80c31c72161479391ed2706139c39780671d3657e429f8545007e16bc2de80ad275a448c1b4937d2506503c435886728763bba9bec4af0a1e124455a84250fb616b41c68dab238621ba891d3f3283a528a273c51f0d1a3c8c273843100ce110c21c86f30e72097412d8d5b120e504c46444e78a3e3c8c2c295f90a7e151401f85bd015a4a0c273894310de112c39d91231f1e4acea9789dea50700dc03796369e4f030c71c84190d1a16a494183331e4d4a0e9be950b07ca552c13492829e4f030c28f8e390b0a16a439780670a8a02b429f85bd2bf200fc74d939b08325054346881111124b3478594af095e143c248844b2b1e199c6aac3e50e7a29322d4ce390a3e16a4033844308721ce412e825b1ab63c8ca5745a99c72030c2c295f90a3e1514056853f24d63c8ca57862f1e3a139c25a8d5505920b2c2d682571022395c20688888833147c0618321056a1064af286bf1d36192c959926b00b64664acf853f100e16242d4839d05b206d48d8803309523c9a2d4c51f056a0c84959926b0a7e1624acf91991d36016c9dc81b50cc213242d453b9856a0c848d893cf01bd192e32586472a8d106615a80c30642147c71c942f23da1f6c9dc872f1a26019c74d94370c6606740cb8b230832518c1ec80b301bd50de15a87db095e10b49968f6716e950be15a83210a3e4ee439780670b0a4ae4afc853f0a8a2ea476885bd11124f6c8d893cf01be4ecc95d53cf856a01c41e281e708314ee628f86c90cd94b3e49b89d2a4670034a1b5229aa6e278a901d5c316451ea631186611aaa06f40da920b09661ea4a0d8dad00d91ea63c087a8a3db030c3648525018615fcaf685651cba3d9c22d8457203e1f6c43c8809229618c4967940ea29753347674e819d0227aa89ecdd713fd423667d89fc9e53002cb364e819e52279272dd38b218938e636180c299b302cc19c858922952be61d98af893070ad498193b88cdb0c8479182b52a5a1f6c8d8862f299916a67d893c50b7a16a4793812902ce2dd231bc2b519622de40e0839f0831123600980dc8917147c2df8e388187030c36082930916293c31b8a490cda030caf28a4103e61a344dc89832386396c66c85252bda123492c95271d013d9e2d292290b59396e4dc8a4f1492295437b8a410e7a3904b0185bd24d633ec4fd81bd278a52b24c1c48b13720a4c5278637149219b452081f30d1a4f3c4c18e5b078e3a064e8959b285d260e5248a41149e39049b894ac8f57267c370c0bf2bd519b606186c101860a4c31b95e523da122c4dc851f0526030c0f9839513f618dc4f395e524c644f44c196028c6f030caf286230c6e1c5caf346378a3e122c06195e503e61eac6868ab10b4e169425686370eee411c09181190cd918de0f987ab0b4a12b42d38ab11a1a18dc24580c30c4642347f881190dc2411a3d5c0c32bca53b2370c3c910dd19b6486805b0366400231bc1f30916030caf286370eea1ddc82386230f5652f4a8293d28c6f030caf287ab09160a4c0f9937127a5030e2458a41052607cc34686cb018618dc74080c31eb607ca31bc0c303e63d9c33640c3852618dc06191c32466525231bc51f0c6d166e56f859b0e3e53a231bc6370916030c0f987770eea411c5208a370c26480c7918bab107a1b825d5cd0d2972169a370c1f300ce1dd43bb8f232bee3904823873b14821a3456f8bab0dc148ce2df863697572eac4a14637891627ec51b829313ce293c52a94870c6d030e24582930d9607cc34694a9018659445208e818a3e521c52a8a37149e292437a873d13ce20a43c48285246616bc2d38d091d020694197836905c24f5c1e5815d081948ce5278a4907d7521ca6540c38a3e07cc149848b13ce1a3452794a913f652dc9198a2b146e292437a8a410e7a20a44be8941120253e42d3810d0f0e1e2427f96112c86390450689d11ac20abc226834907d6030aa7cc48b0526293c4f394a913f616fca5bca3714921bd452a94871bad52a6a54866ca11b538c84690468cdb147c3364af395e63b5a58fc3c90796411a336c48b146e0a4c5278a550e06279ca4386cb03e619b42d385a5095a375c4fd92cd065e525484083cb02ba2c7a336c48b146e0a4c5278a550e06279c40f866ca6a31cb40d9866095772b7c41e94228917147c2458293296e4d44af28abb23db470ca1f4ddd89e612e255dc48b03e64d446ee95df157647b2940ce151d362db45bd884aa3db169c533868d10de47b49eb928129f236ac42586552a0e2012a98d531147d4a0634687db0c964a044024abbabbe122c6ee85a703e652dc9a88a670b4a1a3489e96312b66597c55d87db0c8e212c8a3809518be) (ReplayFast.packedGroup 6 0x5952b64c841251612b467a56c780ca0bfab62c033006a0bfab61c3ad1d415b060a28184ad7f3b0444c56bd94764f3c6b556bb8d2644d2a14c4b3285216aab5cc1bb274d5abe52c94452d5d18de34986369c4321dc71056b793fa292c4dd873d1c955ad64d8948514655ace34b94a4ad63355472556ad944628a451385a9135d595e9f78a3aac5f0f9442d5377856e18c411e965726ee1d84006812506ca58bc8d44ddb824e1f546ed96ad0b5933fe429881919fd5abe5218a3914b226ec68d89d281930294064809eacaf1d8c11d937699ff27f467f89d2a393566400693f72d05355e44c81bf04b2355a73ac2b7071239d4b2b88a7006a01b40358033239139d656f8bd90e3a39d2b56c4ad235147a62f691e8ad570e7c17556a98e4639428bcc6270c4a45e400b88d1118e521446656a780ae015439a56a58c460adc0da8b90ad470adcad681271e96570c168809ead4301540de8ad8ad3f46a402d811f2b855a762868492ad370ce4b4b56998d7e0cdc9245697856e46a48d582db037a02bc02d54358c461c5ca1a96958cc2019c32e4df7809a003c7e9917b216237dab49d59902aa5a0c04243a9a1ee0902143c3a9050e0fc267fca59274a33fab48c04b13a918763f8844d0c395a3e35b9078ad1b17b4b45c3d510d505ee0bd8608ad13344c7f15687957a1e1c39e89b4acab5954422568587aa5a0aa09d4132d063ca4accd599058a049c0fb5683824a085cb40541387a64fdc1ea800f28255a0603885ed2cf647a2b3fc3d307aa0212b3ec58b12b71b244ad567b896a5682accc777047656643179679896a1bc27acc2bd05fa3d64181567790ae214c1cf873b1db140de3179036aceb0cb4b39c58b0d86204ab38cdcb146558aeb158a04a9bb53744e9566d903e209452c5661a92627ca5e7cbcf149d1b860e486e0acbf21ecb2f95d71c122c7c497565f90f621acaeb8b1eaca30e9ca905611a4c626e2a0dd117133d419eb088a489e374bf415a82fd20ce452ca0d8f1aa0f3188c83c56439106590ab22c6c31659590e3618b3aa9eb53d44e6563b90e231f2667c825199d588e4d494851381586e4cb8adb1391584634786f529495836af4866ca5df4bbc4d052cf93fa4b3c4dd55e787ae579a995c3292655053e08e814eabfb1bcc3c855f794b2503c4294f1787923c5a8a4c33f0b164522af6c9a32bd72b6c4ea55e790ee24baaf0c9cf126e26daaefc8711f615726267850ea8d71f84afe541787ae505aa02c51f28094e7e9e0939ea603213ca35528581b64c02940c0112509192e324864a95772aec94053858b7e4e12a2bc5e928ad47de1eb91f6a67705bc99d5237872248da0e3c7eb038d521634b9484986b1f1461a5197866a465a6aac7851aa94b2e8ca92ca9fc30e1c7f04d4d8ede3534314916d176e219c2f8806904f21bc49f184c900ca47ec3455405a80a14faa32c7c328c950c63ee9430a73f003c9cf52038fd6480a73ace7500b555d64279574a35b049c8d653e9909e4fa273cc62d1cf155fe3f68bce8c2f007c30b551b8fd6546a941c03125053d4e427957e97bf3d4c5ef5285a50a04ba325c6210c95260e18d8982ab771f14add557d877a55f2ae1c2b72b554fc63e293f0a7db1f149f65385a70a551a9f5c7c527d5516628e9458a0a3003c82851db8ae2476a8fbc77b23ed190e3168642a67701c499d4ae38dbe2b8a92bc05924ad374e2f78dd2a46f015491b51a38fbe468a87ac2b721e944860079120928f188c4a34abb95761f921b8c7e106e14f263f093c8954750a455141c78d26071a8c6c5c5231955de02c9576aa7b14f4a9e544182de51029e1c7c527854fe616193f8912b116c44a53638c364d8a8cbc51d232d4d8634d9360a43f005490f521b8ae6486a696c7c51a5930463e28c109b330d146cc4c838f8a320a72ec7d91cb9567602a96229c87147472155998eee59126aac6651aa94f4602a93d0ab2314acb0653058faa4c12a3fc52328fd4ea615c93a89b6b1f146da52cb84ba4b2a93dc52324f5338e3168ce2a6bf14748ec51ef8c4247ba937c32326bd324e3488c92a49f1354927521d8a3e48728ddc7df24dd3eee3f78fba9fc30ad48dd4c158f8a3052663c7c5198d100e2018fe09e4318c479048018f8a2002ac7c7c50ffd2a163e28a849e7f0d1479f53518c4e4d42aa3c5bf2c3550b618d942ca5eb0ae497a51f980ea47e2659c62119654f9e42793e6a1b3158486c5173883e45ca8cac25d23293ae619d8eb8aa6f01ec03e83f2a0431c5c81042a9964a074c1eb82a895a31d143f58ad0aa4f4e84615550b948a564434b89bcaa0f132439955058afe159caf08564a9f30cb47354517837653ea28ac5170a29469e0da91a6a9db1d3c6ea549b940e282c4d586972935532e2e98dcaa97b029416d54b9814e52de4a786eea95b162c600509d86724272a54c497093243e427b94a3a87621baa4ed11713295186190880ea22f0e841579116a5df0c241d082af28c120e65118839144d3c9e5168a23144a58ec5174e39a93a28e220ccc6913ad030e06184190a3e38ec2df88070a862c1c29f813d00ce2a64a9e4de5aa622792554cd450f53004c2968ddd0b5916a637a8de488331ea406184192bca290c71c8a3f0d7e26cc2d4851f13c22aa44e58f27185227d2793c879066621ac6c185bd24d606f47934aa98d7e))))) (q (q (q (ReplayFast.packedGroup 6 0x188c8ff506fa33e12625e5c57b23ca3de401f900b1cba10c43ed8611179641bc4d98a3125671a740d3506fa5661a3c0d34bcb947e273c3f98de482ab05542c28cfd01860b9c43b97570a3e41fc22395d723fe16f42a280732876188cb8493d70f5221ba0aad1e50b0a33f406182e710ee21c4bab851f007e2f2ca548f790b4a16f4287943b02a933f68378a778b12147c8e380b3067233f42c4833914ee019c409506f85ce217c2f685eb0bce173443b88712eae147ca94906f0c4618e483f506fa70641bc4fa89d7131e27b44e086e123ca26a2370c2af0dc141be83787fd8ffa27a2837c51f20de5c64b5b89d9137e26344ef92090ae61f8405f85851e4634fc41885af28a55adeb8c96b71fee54cc4e4506fa5de41bc38197599446265c7fb89c8ae33280cb8ac9c7293a2772b5bd533132d5a363f08a04abaf147c2c2907f088e47fc2de8ab50a1e123aa94d75705ce21c443b85e70bd654a48f2803f0a3e161435e907f238216f42875529a3ca2f2a977c99d139e28a47fb89e497974fcc71d8bcb13ea27e4b1189f69c774fccb5b8a4297974e0c6f29229179626cc4f08c2913952f2e959873d0fc2392c6eb89a685cf30dc17347fda5de274a173c51f05ce5834173851f0ffa41c4acc96552d1a340cbab82b71e3a2fcc63e8bcb10d20554b49873b1dc2002c82494132242392c00b4bcbab325a3471d8bcb10cd38ee39d87752e312f2e1cf85eb2cfe430c0058dbf20923c140bf8bcb002d1ff6bab87fd05ce54a471d919f181a00fa3fecb5f0bce1ff4433552990d621a40aa85ed0eee02143c190492a52482271dc51f05ce3c8c71d8d032eae50ec2c2880d018617b443283db04f2575ca29c53f0a863544a2955d7a4d616f42cb86390a1e1bb43eb8ab50922465412d8bec89db250cacf806c85cf5d5c28f82e700e601d42f595d710d6219c56784ed09e616942d6926b2eb25c541ac834f06b61f6cbae975f866e22c2baec48b0e5e0aac12f81970c6631f401f85851e255ade52896b714715d6617385eb2ebd0b9e1738d030efa219c43485ed001e002c00688d12eb21e0c007800b001a005c39e97571ae616147de880d0d925c62bacd7571fa6019459183da85cf340c1735405932e27244ef911714094fd64cc8a0713c2445c4e5517997be20dc3f093f485cf0b9c434851f280a1f6c2c28811059245e2a02c3d32eb238ecb85872f0b0a20344089179280a0b4416993ff24d55d6628f975d0fb602442c2917885cf31f41735179901a147c85085452ec25d62173c51f1ae60b9c3ed85851f7a2034408872f00ce0b242a242e780e20a0472497631ae621ac2f387d705ce30dc55a851f007e45e439785850996019c24897410a7d5d8ebae8ef0aec3147c40695e50a895d7e0618b2eaebb3ef4689575b8b0a2e8abacc72f00cd5d5e2c293acaeab0f1c1938f98a30f1dcc8c35753ae361094b8e57518ee61bc2ba7c037006a01b4b9286890c521dfaba6c5ad0b4a0504257574b8672316aba4c77b00da5d1e22c8f0eae8b58cc0c3574387a647caba0c4cd0a1d5cfe3bc84630d055cf607d803eae770f8c1d4573980e201ac16283a898cf319c0064cff9c8a33fab9bc4f509f21a0a1d4c3a906cd09d613a82710d095cd613b827b0d095cce11a87150dd5403e8078a3a9b0b049c6c28afaae630cfc62d572f89661dc4582572d89e613bc671518f84620d926c2d18f1b095cae295852d2e495ca6b8e8065159e1a12b93c2810efd5c9601a80370d0d2a862318aa0ae4701d4039852b2b661692b90c459243d408e8118a2eae3f2bec2d29483006e00c47bc8492ae3b1a1c7248682ae3713cc2778682ae330f541e993f72cfe003c794800b1dc2412400b97178e06392a41dd3f310755c562d6812706b25c243ed522d89e65ba42d681272e1248b2b89c4ef091d524eb7f89a09827304ca495711a77e29644fe8c1313a55c3e52c8a3914a227f44dd85a914955c3625484d69e5f3cbc8ea5493a92627d2b85c6250c4e01b2b84c6250c4e01baacacf752ab20eb4aca5707854a092c12a835eae0b2bec11b822d2b9e01b2b81c623046a3fc43775701adfa196c264805aac5758ac50356ff9332267413489969e5f39a479783ad2dfd5986b3089f4adff09a44f956fd8cbe096c32d4c1387ca304ab7dc9d529ba272ab7cc07100e659eab7bc1bd05bd5b1e2bf96c72dae329c01f880920155a0e0398ad307aa5a0c8e15545aa8a277ab7ac6251b295bce02b80550e715bc613f86f0915323e449c897511515bbe478893112da22a2b76c4d50e695b1e069832d2d8e3f22a8bc3e12a2d5bae14c81d7044d4b3e96789e8a48b149415b87db20e200dc0938ddb0bd24914005809f05a2589ab74c6271a09589eb138364ab4b159c2b280cd08ae56946828c78ada327d4b6889c0adcf036c7e95071858641c2b6ed6e31cd2215ab67c5250aca159cb67845b2db95b9613b827d06bd5b8e6e5956a8997125c24a84cb0a1d5b864d389df1a3626fa605c33918152b461d38ad0adbf2c8c0328b74adbb23ec86fc5ad21be169ab6dc19d06055b666768a32adaf0cac7304f61857a0f347b056d5947e339c4d956d39392273437a89ceac5f58bc734962f1b965562b68c9a91f8a27dab67c5250aca159c21288fb0b595b362bf86c910195b2e0698c2cacb70964adf5655acb6) (ReplayFast.packedGroup 6 0x17b49c28ea708724d6c242846d00da2c3cb204ea78a3e00646b9978b10c658d4b4f8f5b0bce3c6470a8ea31d4e0ad418187db03ba10b401a578b8d1a2984ba4977b0bed3a9eb1a8ea6af1310947a3578788b210babc2c6110fb55e0e365919cad3f17b42f585e72d3e5e0645e800b001a3ca400b8ee52efb1f7cbbbc69b27a95a7e2f685eb07a60adcbbb91a927ee0d7c116969eaeef00642f3851f2c6a3b7415b9777290e110cacf977d2eff29849ea577d8fb65dee315862d00d95de64468868aeef2f641e985e70032147c3979635056e2ccc8d98b811dba020411b8277024e0c0c03687db256218acbbaca6110095d360b3886ea55f15bc9ea4f57a012147c03a84b32e9a01bc3768f57015a253c95757739a1a16942d384ad02322e7ca7157718c465bf2077c77509662c14077554d8b7e1c7caa6576f90ea3e8abb6c6ed04961ec2bb5c7831dc2005cbb4c7dd1559520618f82fca6f7217c43185bf0bda147cacc948120e222f442187db26f6374438e86ed0b560d544254725837a1c94331565f8032597ab10c9d124c6445cb1089b8aec3147c2df85a50b4e047cbb083d123655d961e89764a83b16fca0e85bd24d617042d7851f17be20d4b5081bd0c4e18941b497679ab6448abb2c2e3057a4b8487b876d0ed604946fb41b38c4e06cc32e5763ac06470ca94576186aa2a3c425575d90ea122ab9fca6127855ade65f8f28a7ef0b0c006823727ee0d7ab5aca43197e28e2b20cd45228e590479b56938a6e159ab43c12321bd5a0e182958ead031dbc43387e30c52006493585bf2796575c44683cb00d159fe310971b1c02196cb539700acf74ac4ac7564b94a21a6c51c563f8c5618b4035508d94a242344dd56238a3e169403a80711c02580aaebc77b23e6569643383c9111954a66c1886ea8572f7c52a54138bd617b40345387815a3bda550c62b1542003a9b1c2c310854a7693585bd0b7e1664116958b111945e65d38a54a0df18acb9f4d138a3e1884b74865b2dfa1f6c92795cf058a5c923fed71b0c5a50aa105ca49146e1be452a409b83b2044a00cc0190136179c5d2409b80321ac428f809b0c521dbc57586830d0a11640cd8ef10069026e10580191d9a1ac4bab929d01361de4752927305de21ba04dd29d0032147c2c2933d0d6220344388d0327e6082c766975720de10c421c953d21be4bbc2a185af26c6048c04d800b02861f6c3bd929f23e61844032868908e2040c68991e50ffa27f44f992b313511ff6a0e91790ff94d8e2c2851f0d625044a09529d8032147c2c286b1101a340c1058ecd0bd617b442f927120de10e494e806d0c5a2b340cd8684a53b161428f86b11d9a41bca9e85430b322f7477887d7013e5d2c7a5506f8b0a147c29f85bd0a1e41ba105c58500321ac46818ecd0a3e4e1c94e93632e8652a4039877908ba49cc04192e11e1e07943eb971f00de256c105812701c6125429e809ea953147c6c29413a82610e4a1bc031006e132aa09c51f0a7e16f4941850f08b2123a9b1d29d0a3e00649c385850d6220342f585ed10c6217c9389749058a049cadc935b0a7d4bbe7b384b921be015c821529d8032147c575876f0c5241c4acc82c501de31cc45e967aa50b076434450f9a2f648ac04290c3222e482277bc2b719020e1412683649d4b1de4a514d6190ee3eca689ca5125de27e267ec62b0fb52f2e3b28ab685cf0f5c94e4155857e2b3200cc51f003205542f38b1523b254149ee92851c21055600c82e710ee147c95c8bcb0cda05525edd0f909952f2e2c28c050d7a111c95e88af2bad2296040830282ab29dc00c851f056a0c843ed8d1302aa067401a842d114a075c2118e9b117a50dcb1f85a4917b17ac2f6800e914b079c13f802723623c64437415586420ad459188bd05f50066173887710e25d5c28f815500322f2c45285e70af65b3c4ad95a51c752296173887102aa00645e588772eae147c2c288a523ca38ea5e5c51f2b3241c467e80ef1dc100660aa82e710ee00642f3857b162a5a0c5e58a772d9d2f2e28f959920e203bc7e9401982aa0b9c43b851f00321614452c6bd088e47fcaeb85eb2e12049c2d68f792e2500660aa82e710ee5d5c28f801913f20a1c838969301de59fa143c9f513ee4794b1140ef8a3e3a9200cc2e710e20554bab887701de147c8388cfd2b324e0c15b8a7723ca1f6c78e8f051796504c6fb8783001644846df922b2186412477b88a5003215cc05f81c91c960bac3a482e907561f4415882b32a5103be53b93f30a3e0adc8f287db1e0a4d8c07788f5126a266451289cb146226cc0bf828d0d3a2f6c143817702f21e441ba8f7e81df3c149c194a92d6a00fc2c2868f01de18cc2148f1309fa5a1a077c68f007e06340cb964b135e26244d589b502fe15cc05f80ef1ac25a1c050844b09fa3c54640564b8392392c58687490e7a23e44ba899b141215cc05f82e905d61f4415983ab2a53113c88154a9934a5acc4e653639e0a4e6c9c18a3f12f223f44ce89cf141628d452389b7017e072434982e905d64d8c33582b307560ac42274ea58bd61dd42598ea50b5a18bcb254ddb8016003c0184143830e050c0a3854299fb01ccb404bcb8bd6376c037415594ee33f406182e710ee21c4bab851f02aa15ec58a8813016e3d9cb67830528a62f2c4f48a4313fa274c3f98ca8a8a7)) (q (ReplayFast.packedGroup 6 0x30600c82ab149228dc52786f5145625f44a089010a3e0d141308709290e29544148a6114821cf43c487870e0a31ec2d785bb0bfa180c2d390a5021a283472083950c3a2b2c1248263008e3dfc1bc818f112e03041f4815a8e130064afc899f145616fcbae90a51c5a5d844fd8a0d2bde0284bbf42ab8a3e0adcbc2826100320aac21c844314c61cbc9f980671b0a49ac29b853d0e123bdc6408a61024e06940d88d8d1191361622184390032147c2d284b909e63722531c2ab088646a421c82b704c2006428f85bf17b21694b1a94832ab6096c25c84f309de298c8ec86431dba5dd2155c2b72bf23a5c3978f5b24d616f440d82ab1b0a049c9c342ab856e0e148f48231036200341af825f235632041e082ab043214e410d88ae9b0b0adc7ad926b070a47a440d80191d2e09846c28a612bf2147c91691d923bd48b60078ee11b7e430c79480170aee34b28f4c3d32c493d6e74b801904c236145308ebfa14a477a74bc01904c2361453095f90b7e5d748529761256257bc4024d85856e006428f9743174a1f6caf7862d0c563a5c6e491e90ef23ca46c28ee11a5a005a74bc51f0b7e2f642d2959f09925862689ca95088e006428f9371057a0f443ed922d0efa3a5cb854d05801e4a0a551c4470a3e5c246828aa2952b111c3538d129053006452a8a4f0a3e5d0c6e48779208e0494aed85a690370f5409290f68e13006428f97431b9249fc3bc85ad2b5252a21cac81b2831098600c851f04c2111c3848a49149e2a544f38829072a16bc93585bf037a295437b8ebf24b2356c783c369106d3afe6ca96fd13a21b0435389b9290a29021cac4471d3600645248a4f0a3e3854acf83951d4649642728d951d4f5c0452089d10d8252144dc4a9580321c247048261088e147c75f82b72b3e2a52010c17f00411c2613084470bda17ac2f380190a3e1c2493585bf0b3257bcafc81bd1d4e1f5c78380ad0016356c04f91951e96198c1eb92fd0d1a56ea783c6250c4e1884b85976a9d7f16642de926b056e3bdc9c383852c4e14e475f4ea79d4e5bf275fc5ed0bd622f4006928288f311e44ab4a679b7e15c4915470984c2111c2f685eb0bce147c5328e1514ce161c74d959f072a1c247518f7909ca5e2475384932e02189cb858dda9d4f1a3436095ba9a631efc3ee8a0f13423afc4e9470984c2147c1ca85ed088e567c2f582b70a2a1c241be8e5327ee2a5445e8ee11bee1e0c82480170fba296a54ad70b0fb51c2628f8261056e14542f38a67072a29942c384472b3e3c6470a80a10bda17ac00c888d0e121f967708df70f061f7454a4709856e0f4c92892b1170e4ac4b2e45158c421f6a1cac5e70a3e29942c384472b3e3c6474d85ed0bd60e543f28abb16da218c3eb86270c4a5c2c5ec8035060643e2272c6a72cfd098600c84e5149238245278a370c2a0984218851524d616fc52a872f034e019c9598a6113721dec0ec81b705225554344451584c23fcc2218439086200642728a49146e38242f685e70b9a147cb1a935b1dba267c99c89e72a7a2df42368485051e2954698948714aa28345158a4f12fa2504480877b0c861a2494e81d9270227444dc80bf061a2b6c78385150e0d0a3e58b8e3d0e6636acb4142618032139451b8a491d4e17b474d95f9030a139400c899f0bce57bc5248a37149e1bd47048261141a28ac4be89010bd6147cacf853f1c2a5cfc5308a410e7a5c344f38ea31ef25e24bc181ef0e0a1e247ad8a55290e375c1b98709051d3d6e00c89e70bce28347048d731eb6218c4fd92fd222e2742b86c0191492293c520873d14c2385405085e72bf2567c78c899f1d3628dc37a8e0907a60adcbc0872f0f0e13f4b86836706be168426b91a8ae1b08b411b805b2e1a2432bc0c2b7003238241e985e7141a46cc599827713f60c0cbbfc17f13a200861848020ae7f1dec92d8edf0fb6019413881e3056e0b2416589d113ce1034b4fd11713f555562388222a67328dc2f685eb19ea047c486805b27ee4a2c12c8a552aaa34c65308d309d4f16bc2df917889cb17b42f585e72f020064753885f1ae6521c43285ed0bd6179c28f877b14c2139421c84431fe64ce42d58f9728e24f0c1828edd24c20aec15c8ee4a673351403682b90fb6065ca6a9081a3524fda272c0191d4e1dec530885f1ae6521c2f384e49f2f0adcadc4ea78bda17ac2f38ea70b7e3e5c45e800b2d3d3e5e00c8ea70b7e521c2cc85bd0bce147c8408f9700220aec056809f253a3d2c930830506620cd4ac79471271e4ce42b893eca53b0f5c97e8869296622327cbcea70b7e420400c94870e5e49ac7cb84392a7a019c03682b90362319416e8a61060a51c27cbcea70b7e0064a4385970bce147caf7977f2ef64a747cb87daad3f00347948ee1002e3b946964c65aef6319294ed77b2f0d420600c83d3253a21a2753c5ed0bd6179cbc085ed0bd6179c00c851f2c6a3a9c15d959f015a110c9ad8543023a0254236848500b65a0c8408edd2e7e521c76e868903b23ddcac75683962e400c92a508187ae2f0c44692509d4f5a7c7538019290e179c28f96351dba17b484084392a7a4d6c036914705725a0c16d50819d4e1cbc00c85e70a3e58d476e969f0a7e385475190812e7d59060d087daa103147cbbd87db1dbe0ae416582cd04e209dc01a974904be12a48404ea7ad3e) (q (ReplayFast.packedGroup 6 0x30400c851f0bce17ac2f681a700220aec056800b0eee053c94e87e524f63d2c04f85a1023a016c7c687fd84ba096c6ad47e5a4d6165c2fe8f8c829f02b42df976f162e400c93d8189029e2a620d3c5ed0bd6066c2218439088e10c40608019034e1f943fe939f1c111ff6060819b0872147ca8047e58a3e16fc58b8f2311211ea6a978a308e0b566427344e58182147cb4087e30c521dbc558940909c9190e34f89b689cb0194b94846f0d1503be28f80ef09c917dea7895b485574fd44fa41a78bda17ac314876f12de504c639846f18c9066e06080190a3e066c0d385af24d616f42df96812bf20aac00982bb015a15142b785790bee030cbb88a610bfa18e432187751ead190e28784692f0518e6a4381b71ab60da49e194eb14a917f68ca92548bef147cacc80ef23590aae0cd80c10a3e0aac2bc95912c2d0aae060819b034e5a042df926b0b5e0064af782ab01865dc4a438a6127aa293c4f38a37187a29521f5ca39177e290a155c5bf0b7a030400c959901de4724b4283eb05561e0c0078f29208e3b8429c8613002e4d840d28c8089cf03bcb42800a89cb01cc25990bc87d7030407791c92d0a3412164c0190eee569443741a78336030428f8ab11a1a16942d384ad1d36567c29f805b0ade069c16494b52c050b2606080190a3e0494aa69607056e411c1e08aeb0fc9069e03895990251066e06080190bce17ac2f681a70592066c93585bd0b2e143c27295f92bde139c45e804d001a002c01b8ebd07d5139eafc80c10b2e139493585eb0bce1ddca7b8639232a096c314862f156a356c1f544e5a4d6170431189471fe240043bb94b683370b240d385e70182006428f819b2c6a3a6cacf95ef1c2a3a8c25a84ad1ef25e2402d94df07d7030400c948714c25e0c1f593d51c110fae036822f0c620ae4a7743e98d824a4216bc3d7265d066e06086290ede504c16480c10ede18a428f853f1c2a2bac7518091096a01b40cd8ede8593069c2f685eb0bce030400c95992392382445e804d1dc2002c7728037002e1f7475e8aad0f05069e060851f0b7e38b40d38ea3095a3a6c54c8b16851f279c4fd826193a2506c50641a7a6f65952060c01904c203041f48a4f059210c4223844305ae28dc9cd8a61051e069c52a42c9803203041f48a49149e098416487a92ec616bc2df83ea8597395c20642c99d360fa406082610032147c16482b50fb6496c41485bf2b3d0b2600c8261174a0fa450695f9133e03044f38a49149e27442738a5509ca521caed801913ce57e44cf8ba5141a27442738a55149e147c2d285a72b3e360c70a8e5724b621ac43787db111a1cec15c82cb059224340ad840d08b236dc142829d279a1a3490f44e780325d74b4f43e98182098400c851f07d2111c221828f05ae190c16b844708860a3c28f85f70b82139c93f91c3155242f22fbc4470a3e16942d396231bf249fc0c78d4507b6219ca33914707fe3c2a16bc44708860a3c00c851f05ae4dc415a927f0fb616942e0882885af00642238443051e575c39780672a7a10e428f840b0b8214dc2fb8f790b3e49fc70085fd0c0621bc752927328ce125c16b820503c917de28f85ad0e0a048cb1f85f700d51c1628f85ad217a516c6d580111d4a49cc77381e4881716946fc927f1c0243441ed88670ffa4b341ff82bb05b50a3ea9e851f0b7e169c2d29433051d0fa606082610032147c74d870509ca0fa49b882b50fb620a42059689238616f485e842d1bb920a600c93710a3e575c3bc862b0cfa437c977830302ce516a272c51f09ca1ea60618e9b0a3e47b4bb1926b0b7a06f4b7e86630c4a4654bb344e589ca1a9c31091ed2f0e1c26778972487d30fa420585bd0032298438280c11d36098428f84e723862aa485e81290c0644748ef44e78032147c433886f111a0ffc1fd83c907963c2cb3384af00de18cc778440b803229843828ebe87d3006438294870e5e030474d95f904c2147caeb8ba52bde0fa493585bd09ce1de4b338709071e0f2c43588290b3e17f43d4824501c2563c0b88f7708164b4a414c5ad024658fcbc387db0572448a384c0190e0a09845d295ef290e57e4b3d44e78032575c74d851f10ce21bc44683cb07fe0fec5508f0b2246139c76843e98e0a030474d95f904c2006428f85a50b4e567cb018d831c2a14fc7bc8e572c7e21ac3ed888d05720b24165815b224610346db8459053a0fa2382c0c104c2147c2df85a7287e063c28f85bf00324294af7959f287e5d74afc963f15761f6c15a92b12b1e1f7ca0289f28c874dc4b4491c324fe42f230ec6a70c425bf2301c4ef084a437a2fec01509723774277864287d315bc2c393c3007e33720c7d1c32e99056e02b84a900d604a2060c2610032147c06084472b5e2a5474d815b1a260aac2d2818f1492293c92c8ea68557111c15b926b0b7a06f41c2881b23d22a8c64093f7001e14e4941418f84c203042238e9b02b6344c54a95af056e147c2d285a71c2a04940c78059070a47a45519664831f04946db84a50992063c131c1b52335063eae78913120e01b446680172e3e1f743608a5b2091056e2df8b6d17b1030615b82610032147cbc282ab1492293c51b80c10862056ca438a55105229840d3415b88860064515851f056e16fcbae85a52c6a556c4fd8e01133e5d84b4191d913a202845068edd0041) (ReplayFast.packedGroup 6 0x61c3b2927f0ed618cc7b393dd2db5061e060851f2c6221bc3d890d10a16599a0adc0d7004204a400c80c11006111ca4385af02b6035c01085c124d616f409484390a7a066c00c80c11006111ca4382930a3e061c3b2927f0eda1dac2d6813b18de5074a3441a7ac4227ea0c3c0d70042170493585bd025210e429e819b2946035c01085c124d616f409484390a7a066c00c80c10526147c0c390d110dd061e28f843925de437c29e85bd24d617040c38dab2cce3ac42fe829509061ec20cdc0c100320adc8d4976519023bdc40d82db036e06c40938187068600c40198eb08253008493585c10032030414981290e621c12094c19b2bf200842de926b0b82035c00c80c10526147c0d38d9502521d943b6876b2cce0f64435879f07b620a455a43db891e124c29c803f036e40ba094c2b50b7a1704060851f2c6221bc1ec966702525a2405692730ffa0bbcb3541298b82147c257850b2bf216f493590bd0252448c30184e50362124c29c902f007d069e00c80c11006521cafc80210b5e035c0adc4151dba056a0cdd5f9004249ac06b801901820a4c4019765082a066c8f187048337521c76e85af02b759ecac1402181ae006406082930a3e16942d38021088e3804039807502b654f40cd8df91a8a0f6ca339147056a36540cb82de833754f428f85a72c6a169470091d9010213bc03a927f0886111c2058ce3209649cc6fc82b505de3b3a0adc0190a3e58d406b85a5004238048ec8edd0182200c223948724fe110c15b94832ab64b848d481b105be0b6405081a68043147cb1a80d70b4e169400c80c10526200cacf8e9b0a7e3854852856f0142020454d87650eda1dac0108d8303365c04313862502b658620cdc19b056a3654181842d033a18ca010c1251bee430c0428dbf004248aa54dc0d72a52429474d959f0a3e035c2d385a50032030414982b7024a2a6cb8097090a2a189c312970b156a376cb4e96189537035c97082b71c2a028428f853f0ade429474d96350b4a006406082931006521c54d850b094a13bc249805b235200fca7381a7860a563c0d34a9b8a3e169c0929635003221bc1e9927121863ca48238dbf055a1e0a54ac87b24fe38042858c470f5a0a8439b4a63818221ec6248443088e10c4401851f0702597c1e091d710da501c3b585a50b5a49ac09282a11e523b84a18945f24ed25be8bf9666919b030443d851f1536580c2e0926b0b7a0a846239666912f142c3d84891ad0e599a414c5791be11ff60ed92728fcb180c2d645f78482257a272c50b2e2510562bc96ce829f161c86e40d78032030414985eb0bda035c005876d029e3fcc15d80ad0ffa49ac20a82950bfa21ec3d744158032030414980d70bd617b4005814f0eda3fcc3fe87e5082a16bc22385e7100617dc27247fd88864d6c67a8b7d023a016c14a87fd1ef917de06b80ad057600640608803029e111ca4384430bd617b4005876d0bce1734149851f2c6a16bc9358415052a17f493087b1060a13f42fb938f105245e4524482997be525a2fbd4870bed1f96060926b052a111c3b683d72d12078c344828308d61c9612887b08c7351c4ac7938f0d225922149c6ad05250a3e93c9470829f035c060814f0d720aecacf80ad24d617f4382414f818217ac2f680d700161db42f3851f0576567c05695f924d616642a2809f0bfa0a547a596890d5a078c14784730f61035e2f685eb0182200c00c80d70862111c21c814f1c120134770800d28623ca401b8691051e1e0a0a7c0d7088610e422385ed0bd6179c060880300321db403682b9210254f431c85af0b8249ac14a81b1045617f4a39814f00ce1ec48898f1109063ac4272cedd09c918e62f585ed088610e403690812a7a0ae47f984470bce030440180190a3e4d6cb1a8f1902463cdc8a38b7d29aa441416d847f035a52ac1a140d78bda17ac2f380c100323a6caf780d7117a013400680371bb60a3c14984930a1a016c39286388e0b06f433146398bd617b43c180192d6e3822147c7652699035e74d80c101ae5c2c398936881af3a6c2f695f9030a179c78c80192bde17ac2e680c11006147c14785af24d6165c14a80d70526105431c887b07920e3c2094639a90e139415a8d9507ae0bf416b8ab5060a00fc24984fd0bef563c3028a2a89cb521cb3d942a882b0f4c7cb428f9d3617b4afc818501823854147887b05360f2420a82d108250a3e70a95f90bce3c6400c95ef0182200c28f828f1d46066c6ca8123085a01b20cdd48703350a3e05083d3056e0a3c17e830305a20b2613b835e851f521cb3d81a7945628344fd89d10042267a0cdd67b051d053e1eb81dd0505048e1eb81dd057e0c0a077c329007a5baa06bd77b2f0e2c9c0ef806c81930a64ab840c18182006428f819b088e110c0d384e514c203bc15d80ad029e1c1406187e5059220a403981230bee169c064809f0b5e14dc06b8bdb1dba18e401f482980163aec3ba8f5724d50b260cd844301de03040d3814f05911f963fe8738829f004428f85bf1756053a077c19b034e20a4060843908861f9407784e5088e10c400c851f296a4e7c8234829818210e422187e501de111c28f80712b321ddc03693e505721ce412e825b29aa0b7c29e85a68fcb006428f85bf2eba2c5c80196351532224405a82b920e60b7c16d81ad0685069e0cd8443088e)))) (q (q (ReplayFast.packedGroup 6 0x1fa469287bb0b9a37e47b9464f8b7e147c1c98abb1096189432791ed1ab6205a692c5cd003251e46fc8d250d2a33b451e4d259a4a4f526fcc621157716fc28f83931576212c22484411fe64d6c32c8b6d28fa205c836811f057253523f4c5bf161e364c00c83930fd2212c31286270c9e356c4754df1955a2912692c56f213d1fa62df851f00320e4c55d884b08823fcc9ad8b6d0cb21fa408f8ea2961f173400c9479217e173400c9479161e29645258ced14a12c3e6c98b0f0b9a00646928a53148e372c51f4d258b9a0064a3c8d252db2349453080190b9a51e43ef8ced139a28f452d89b5065e3a5a692c5bf003229144ea8a3b1c122fe482a8aac961f364c28f85bf1be228d4692868d161e28d4692869f136e00645298a471042173474e8df89d4b0c44b1a899c9bf30064a3c8d7510ae0e7c1978be72d7e46ca692c7df1452273c2df8d25141651c4188934f133934963ef8d249be3173400c94791bf21a6c6f84b0f8bd2117c2bc94d7214a2c3c85084390119385e4e483112c6a265a6fcc5cd1b26385c6fc4e978b7e00649ea856f2a8e42849c2935b271a134c6db825b17cd385e00c94791e720064a3c8e17062235d467695531335385e00c94710f761f7c8078d1c9bf316fc00c89d514762fe46fc8e09950a0c449a789a29bf3006482a93d49be35b6451d4d938032222c6c98d7314a1364e2e6801928f2364c6eeca5919da292a6c9c0191b25376e184899e9b931c5477487ae9b7306f432e4dab801e48ca1edcfd3009a0f6a6c2c7772c6101a63f183d700d1360e35490f29a8b0f4443548d1801e002c00688d09a2726a418c898e9a0b0c145c34cddac964f0a632c77b10cd311e3e28666987b1a64400492f879224ba5e9c76d2cc504a60948a0a9757280c4e3949d13e12ac672589a68d031a048304aa9824a437a551c76b11192a6e31086a30d052a562c0856494d307548ae4a6381a2404a4b7cfe71449233635a8684917b21bc8b1886a8bd71d242f5489183320792034c7e30ede18a41ec806890531f145258a510d2a389a0f6ceb9032207b240dc76510f6219a401c0a51b211e861ec932d00165b12382ca250c8732fc51146398c5a3b3a301c24d048117b60dd833505b117ae0e78d788bcf1cec67d45d5856a1752089c1db02251756067948089db38ac4e444e789ca293c3218a3489cb3c3486589b8895f1a448e244838c4247c223fc9dd138e0e844f840c58baa031220ac629164d102e1858a6887eb0dac45043db969641221c6c6290d66461a14ad2cd081d0a4e4e18d5f141d069e4fe830b13a5062656d899e830f3e0c4f941298fea273a06bc39f22750306185880480431ad49424019818200843af8019052606242e0926b173e035c43d818681af062493580c100421d7c2e08b9f201257c406b96050a3e04a403594e3057602b404f819b82d621ba094c19b018200843af80190526062493585c1173e069c2d78129100602148238ee11b7248220cdc0c100421d7c00c8293031249ac2e08b9f034e4024af8812901ae5814b4284e70336376c01b853d0a7212520d3c50b09665db20c4c12901ae00640608293004258143af88030a3e2ac42d3977324e2411c77087830fba58d472b818910f60fd49668b5322f64e5482441898a3e008406b80c10ebe5dcc0948ab12c6a430c00c904710063b846df815b010904a606b801901820a4c01096050ebe200c28f80712b323124b18813b031217049358b9f025257c4ace82952b7a1f5c311859f0f6201b4a43838d015a027c0719261060a18e44f381a714190e362bc85650ace11acae9418981ae0304010875f2b3201c4b02851f1a1a169c9eb96030a860e3408e9500828715e42a1413b80e201d43f186292e51035e00c80c1052600843af85e70bd617b406b887b0276382445e800b001a3b940a185c124d62e7c0c3c2a10f5d050e060880300320a4c09d8ee10fba1d7c1fa917b0a3e58d445690c28277030443d96050ebe147c14d83c902761ed42e08fd91c2a11fc2a140d78bda17ac00c80c11006147c06b8e091fa636fc770800d010a376c0ad90c30166161c0a1810282b71f7464140d7804203040ad80212b32179c00c80c1052658143af88030a3e58d476e80d71e6604ec05a8e9b0a86111c23f846d290e1ed470b82711d7a59ec9e940d78bda147cb1a81890032179c76e802101820a4cb02875f1006218c7918187088e10e4a43806d057602b4778854308fe0e3406b811d06d216ac04f86db1e964b7c7be8f1b050a0c14ac78a2b13f6267c49989b8871b2e7c02d82951ef9061e28f8f232b32179c2a3959f09da3a8cba4978882b749ac2cb959c82772e7c02d82950f5d04a65cf94c881af047482c40218182200c00c851f0526035c0108c4910f604a422384390886298c9668a950b4a16b42e0926b0542311c448813b071a104a094c0d70182008443d8c4900320a4c28f8e9b2bf204a493585bd0542311c4b7838f056e0f0440d8ac5082504a606b80c1004221ec62295f9082a3a6c62480190526147c2d285a71cae04a44668d830eca056c96690ce82b71434264964d0f6e124c151803e825357e4060887b18920f041be812517ca475c43684132b6600fc3b587a117a5008606b801901820a4c28f80210b8249ac2de8129088e10e429e819b02b60ad46ca85fd2252) (ReplayFast.packedGroup 6 0x344248dcecd064203ac33d86ab165a45e448d8bad18e628144f98c691391246e4278339066e0c8433285cd212e17442e98ba5216e28045b989d9056e35ec56686290c56246c8ae83852d4531ce4278ecd06422eb4722881901d61aac5968ba718e5463e15b8011015a148c8ae85450a8623bc2688dad80aa172a639c85710a6391cab5839f0e760adc3148ed91e3a3bc46394bad9d9a0c844278585175a20648cf83390d5614746938ba508be2cd48a8850b0f3e1a240b6947f00ca17e47cb8daca2f33b3419b8321103203ac33d86ab165a418451151638c5235ea8aecd571ab536b6075867b0d562cb44188bdf0de612fc314875d237e36b21fac36d07e9451e52c85d1143d450e93a8fd2a17b42f44d051418fc239ba894d71513e142f64fe90bd13a5448e3ce89ff13aa28444d18f0522293dbe7b78a58a23b280c50785b1140103ae075911386423b3286ec16b1c21433e2788ace81d7479407550bd94b24e9490d8bfc81d716bc35590bd01d600646b0887715aa0ce45af856f217e433c4e389951426280c2898adb0b9a2f2a867c0190fee16c46ff50bf934242d651689d3143e3e0c50740eb8b5e42f43558b2d0b0a42d419c80eb217e26844fe89d3219e29641d68a0f24362e2a85fc5af0b0a03ac2d890dd217d43f63cf8496a1bf147ca33943900d6520ca2650bf81d61aac59690df0a3e150c29f90fd015a42fc6d69439290654f285fc62b217d43f628f9410a1bf28844e28a0118d227ba86ec5af0b0a1aac4918dcd1c1e14740568acd18f103ae85a83390d5619ec07590cf9c1e02b48a84917856e1f6c566862b122d432e1d691d4a17f10748a150bd90fa2fc284fc4fd1a4d36b635584bf0c523c8c6d68036a0c356144188ba70de6289c314875d05da1a1444886ea97572eac4ee501b86ca0d7c0b391549fff0e7c1af879da0363cfc3ce4f759eea274a79ecf3d14b12b6650a8a1f0df22862384c9c5075a27ba33dc70915361d94355867b234e0c8431081b51ffe1e546a58e45101a1c8438793bf0e761c8c56c865f165a14ec61f8c811a6d1c2638486210d5619ec0da865f19cb11b440647098cf606d47ff87230e1e1c8435591a70642188456c82b9165a21dc4058795277e419484d8e45016a30fc2a18c81212e391a33dc6210d561c24009906121fa339438487950cf5418638486ab087611646cf906099cb1c2431086ab28c233944079061083a109c62b82c70fb542064c88a031a2227b2830c62122822a6a384c6ab0c421c2282cc7ef1cbf0eb4175490f8fde215233dc6210d56397a075c0eb2e8e19ea075c0eb145a3fac5ee89c710262b54517833313e20eb47228dc08cf703ac5168bdd138e204c56a8a2f066627c41d68e4520c220340758813066627c45a38bdd15aa467c19c830521021f54316890f015a151482c8e45138e28b451783ad20c211ac22190810c5218b433d80370e6e02b4b379718a103271c4ca8a03017e28bc1d68e450d0a070417550619fd6370233dc7d70c5a19ec01b87b1015a44a4b8c81bf1901416624b849508861e7c34186892e321f5c31681e523525b92819c6c5168d3366b3e909d2c6a02cc19c851d0a92204c2448cd8a027485cafb4c8783ae321a804d1a908864d0a800c57b17253d2e9458f4b06c134de69b879d10a93f9e410882314313f66161918e9f2b539c02d4f83817e1fd42b98d869eb706f402d4f578e424da27a5c2c526c53ce626687d520fd05ee2d9817a9e6f462c425839311153c468ca92a89e1b3c3452885b1103a18d4ac682b5191e4422786cf0d148e0ad419685cf0c6a59f42c58bff10e221fc52989f910461fb47884f1ba21202cc42092a720053c4642b8c2b10a60e7c4f2873b1db2229c1c491e69e1b3c3452995df14a218d4ac686cd27e639ba786c8270d9a173c3f6974b1ee53ba64a996f0959f05b42fa4a878c422eec54383c5159d394602d8b6d1ca13b7e3eb87d9085d3afe2c380e483db0cec01e81ed044d0396072833b007a02cc0834ebb88ae11542fac5f50bf700642fd40e59c86039275cc1831d3d3a9e5278a4115962922072c0e5056a161c19d80b324d2151477384d12c6903962c3833b18de02cc93481810a8a58d407284d11d4d07ce00c81f29d6308043434ea785763b9a752d2cd2306016a74bd62b1421385e0d681d30449382622586449bf31bcc6c64daf8c4236ba61fc0b50b0a111c61f8ef3036a148429188ea9bbb0ccc7bd4d93816a0ce42c4926702151f461c9887f108d03163e882b30562154c062844e99bb0adc16d91ab016a096c02d4b4d969a1e544254b0f8fb240ca55dc85f10c205c23f4c6231fe219840de81b52416131c02d448baa463e5207ac01928f203d452c8a4b14a24fccb25873f19ba33b451686010f0d03d628f864f003216fc2d28f79091628a43f4856f0aee15c4aa390a1133a282c7008ba509de03d23f4ca350fbe16fc28f89cf1d4a563a245c64f1576147c2df85a509162c1c3f4856f2a8e428426284392a7a556c04793c726c6096caee83ff235503d62b581f301ea125a55dc0191576468c5194abb9576193c00c9479161d34969c58cec961f006428f85bf234633b49c58e17174a2fa45184abb8032468c51d47e98032222a327c5cd003251e485f87e91b262c3c3278a508fd3173400c94791bba2c3c6c9801928f2)) (q (ReplayFast.packedGroup 6 0xc482388c70c8e0f6c0189047118e191cac748c98c8e4f52463c031208e003c006800b0fba205c48347838062411c006800f001600dc026868d0d361a5479487830c421a1a462c031208e191c10f48b5843e3b82018c0311b7d11ce41184728063239c006800f001600dc01888b50f061ac446248b591ce0034007800b006e00c445a88c58b0a132a45ac585001e003400586bd0d92412433288b50032231c2fa88e7002e23144838871158221ac408877d073e0c148c585c91f463e9404283691a452316007800d001623244b38ee3103a448466f48b5801a002c00788e7002e4c3446287830e8a22d2462c6b12e9d22d6463922b261a1fb42e985f510a6003c006800b1032208c4108825120e22d446888c50a3e16fcaa692c6976317344b54b4f878e0c02463c00f0016003446348e7801e003400588c7001a003c0058037006236fc3619645010a239c8bd922b0bea16146818495261a0f8c2218b4f116a31e45d890de98f316fc6348ee09763147c58385432c0e4f5a5a7cdbf2c8a0214681930d11ce45848bd4a678b9e2b6a4c1c73b2269239e7e9804d1645231e2bd88e68c8f260c5a790c30c8e36ac8a488c69307231c5a790c306722d3c4c190c28c8f1e14463856f001a003c00580370062299c32388090995191e3c288c70ade003c006800b1f7a352432394af1762231c2b793ac97632ec486186471dc21e1453388c71f7a003c006800b0ade3524a5788c922423f4c01b8b2924561e0c3f88c3720920c1404296df22f6072405f8e4b0e765aac4344bb194ce0ce44634647976215bc4638d490f06003c006800b1f7a23243098c3720923f4c01b8b292456191c6df85f50ae62b04861873b1f6244d48bd4bb18ade231c6a48783186e4124007800d00163ef44648fd3006e2ca4915930d0e8a36fc2b990c31f625382533c785118e15bc007800d00163b3449f8a67010a377c40b905094cf299c8618b4f801a003c00580371fa62ca46df85732455299e1f389838ade003c006800b00623f4c847490d8f763472473c51d18f1231e823800d001e002c01b8fd316523b92323c56f001a003c005803700621a3448687830c8e411c34888e68c8f0034007800b006e3f4c594800d001e002c323890d0f06232434988c71b7e48acb3e85732185191e2b7800d001e002c01b868d0062191a486c68d0ade0034007800b006e00c402686891306243440690fd0d1a003c005800d286d260e005804d001a3f4c00780370ade1a345338bb10d0d239e7948647888e125210fc7dd170e0f6c10f808487b74f543468305001e00340058031009a0f6c3c18aad0d3236ac5a788c687b71a34182800f001a002c018804d07b6231c9ae822511ce005a1edc00f001a002c18789831225087e007800d00162e1c6af831507b6244a01ac447006e01ac037806d006236fc01a86b90e42125424985850af2161c2868ae7208e48ac8618085162e16bc2df921112cd00d6037806d00d6111c01b8031006a171c8df4035a2a218843ea8447231e210c01b806f006229942a38587006a143c2498647162d00d6019806b00de01b401880350e56212c40b8bd922e20b5416890f9043e46c28a8c06f00d601b4223918f245636fc8e4805700b21cac72883b70d821af43c19049208e205c042831522a14726037806b00da111c01b8031237f143c94184930ade16142c3868d0d82411c8618cb92091463e85285790b8e4a0a8a8c06b00de01b42b88805170e1a544838f571b5542f602a8235245d3abe4408eae8b2f14fc2cb842e9a4f22247eb4a81945a42f44e9851d231e2a048df86ab1a4e45442a151bf937627f44d08a59075a51bc516518f866e40cca014dcd8aca15a42f485e511f63f4c04b9626950328b485e857b0a3a463c540862317e637343f484411de52a062bd851d13a629643f797110d6e2a028c7ca430af61474b5792cf056e41c478e918f120e02b48d6c54509a2383a540d1ff0c4a189c2238a81120d463e2bd851d235241c48c789069a4f28b485e857b102626842d789fd066e00fc5d28d270b9a13f47a4519ba17a28b28a8c0ad22a2006456a857b217d45465968a2d22a242f685e8a0ea2f30ad4924510ba21627a415789d2a2bb158c0b6971ca2475cdcb8e816d0ad1329619c82b5194a3f240b09744a16f06ec32c803f0931427e80a902701a23fd2674c3930e4233a2830c4bd0a853fae1958e7c9f83148422085471aaf46543304c73865e22c2587c4eb2e45246e4b28019130923ae2e985cf13aa00644e247e98a3a3bc48f687db1af631e422087e9161d12fe4e589d5282a1d146d444738bba55fa075cecd066e0c84075867b0d562cb42398a231fd64182239c91b1d9a0ce419b8321060a19ec3558b2d08e617345e589ff1346275425f909702fe15cc05f854b1e622eb415b930b1af62b34314862b11d6355cad6805919012eb64ea89eb055e448a25fc4730b9a246c990447392363b348cf80eb0d562cb425f8473175a27fc508817f213e182a5d6c4bf01d619ec00c8877175a280450a8d4d174e28625d6c6ab01d62b542b7876510ee39bc3798fc0897f2eb4239cecd0672246c4d1801913261d943558ad510ee19ec4cb80eb174e39bc4cd86f3097e11cc3d64bad92363b3419086ab165a15cc5d689ff138200643fa80bf1b0e27ba5d6c57301d6) (q (ReplayFast.packedGroup 6 0x295c4c391930ffd261e01b87110e1e521c8bd89d50eba18a452b89ff06161ffe52b958f204e415201bc75d0d5e00dc3ff8a5922f6275452b91b913fe18a481390551abd1ffe3ae86af006e1ebc14f87ad0c521bac37484c300b6435c3418953231a47ea01bd17b13aa1abc3ae862914ae463c440871113fe1bac374830b130e435c341971b03aa109401b800b1ca242f402c8953058a1f6c96087fea17b1abc8c787110c521d7437586e921ae1a0c0ea89872e36002c72881c122f6275452b888113fe0c2c3e2805b217a38944f54e51884a00dc314805700aa04548fd89532e561714b6485a7058a3a3a3ffd05514ae1f147288bf90ffd464e1888ebf1345463e52c88870eba18a48bd89d514ae3afc81389a314220c4469950f58eba015c38987b1098643d28c0c1190b5545ee0ed86af21ad45c63b4876700154546365974109314486314876710f6362c53d84f12aae4b0c28150fd88ba3d5286bc62921ad43e600c8a00a1eb18a474650df932e1a744c450c394461a744d750b1942a1a744d650ab94721a744dd508f90264af47c350518bde17c422f802100154126903886ea08f0adc751501b863e3f22808c0b500b53f4e73789f09f9b1f74a384f5d8aee563a794c19103c93b9693596349dc70c744588af517b13b86412882b1da327fc00c89ee8ffb0f5c1ec87fd001539d64a986f09a2b00f47e680d31a2a058c7ae4dcf81a22cd26dfc0191b7e1bac374920500b247ea6dfc0190e321c6c8fd92050de1087e2f885ef043d2c769358b1c9b571e7480e426d90a609b442b4d5b8ae2182268ec6c1178d33d62ee8df499bf27544e18e4519a5305e422865b09a2305a5edc9b506562732489c3d90015239eb0d8a04919350ec43484f910d5231e1998b488c8f134c29f409587120adc489887f10e221f446380110c8e199446488e70a4602b404a82db11de0c848cf8809101601642a2938702422f6c652c07507c5191e4648647012b239c4638529122e244c438887f056e0e240568d5b0af640041ef952d11320f8c1b28075012a373a323c8c7122621f4438887f056e0e243238a0b13da284450388c9140a02b477882db0c520cdc50485a9135531e619082da8c8f2324323492b873e25fa464c8c712260adc1c48523015a356c16d81bd10162bd42a14647922621c448b8f31118e21f443f8783056e0e2432388e7119228bc51089a30a2615cc05682db064257aa48bc8c700260044489887110fe147c2df8afb19ea567c73a8ff291cf231c00882b707122e04047957711dd2326798801300220adc0568d5b05b623bc19b832100b2096c1268ef7203604841f18075096e1bb4b5688c91bc6286c4ce892b139d234689d89969193266c50c892b1399231e4648bd912260e244638b6d0e5602d466e9165101619642a448c791ce23245ec891310fa0adc1c489170b0a231c02d8733016a08f447748c792261e0c26984cf2a8e231c01f88d110121262598c0b51531245e48988e711922f6443e887110fe0adc1c491b306ca059c48b82db19ba43bc26989678b0a551a48bc2b706ca059c190919f1012202c80d83e326e601d4ae489030faa147434291c0920714fc2a184d31b6d239e4648bd90de6244c43e887110fe1e0c15b838900b2015438f82510e5a5d7c66e91b306ca216c323803f06422024405812511f6147caa383e30fb601d4bbd8bdb282a595c58a85cd2c5e294c4de96b114892326489887d10e221fc3c182b7071216fc4818af50b925d7c2e3824d046200fc16c82df17da2324190880b0a66239c3ed8073085258da489c3891092245c2df8912922f0e24423884909aa160c15b8011122e3e9402d90f5011e495a48bc055029623ba489c389108e212415b890304a22bd23c1c3890f05241e86990911131239e15b812b2c4e0f8c57b48c980de01b4035803090b70adc1c488c890b3216c3e188588f070ce48c9464790fe1e0c32389ee91a30adc1c482d905b63b4444c80b511934a648d948c7856e0e2419b93a929ce0b6c66e80ad016a1c7487a812b00e2059c12091b28f070e242df851f17b21e0c19b8cdd09a6161429f478390fe21f40c385850b7e2f6428f887f10e227fc1c490a12a8e02b405a84d3122e337454c83212da1191e43f89f110e227fc2e8882310fe21c44ff864710fa27e415b8ced10a6215c3c189f720220e7c3ed96770d622e0404e85212e4922d62bd845f0d622e9440bcf8709951e0e4fc8ced10a627dc31490108c8f1fbc3f589c1222627d22c1c2b70712211c4248b3116da1cb40a0909b036a570a23ec87106661f441c98b332c7611f4208886b028e3da223ec3cb07922b1420b8257054d0f6e43c8f171e56460401840858fc24d1200bcc0b0b063294069847d0ad500362e88c2a801700c48238647116a003c006800b002e205c0424017802e41240189047062a005c8248031208e003c006800b182a234210fc031208e005c824804d010a0c5434c8647100901364638017209200c48238699119100d63e290aa802f0034007800b002e3ca44628035120d005e01890470c8e22d401890470fbe0034007800b0c8e013400b878327a90136026934b26190136018904707b60214323800d001e002c10f8907009a0c2cac787df11a300d4794404d87b6213c7e9800f001a01340058913063a545c85882fe87b7) (ReplayFast.packedGroup 6 0x28ac8b08a56a86336546c28529289d50ae1d98dd4a83b1a5c89a541b821a1642a0cc28d07db0c4c1f64bbd90fe0e4c7a687d11f4a1c7c5de51378f7230aa705cf2b1e66382c0054d83851a0e9c85642298c420cdc0dd8d830452095c89b504f815e413a89bc1bb226d504e51789dd138e408c563523f902e132c2b2856b00e648faa04c46526b1501eb2c949aa80b2ea46f250658d4a419294dc3332535500e4e78adb14154fd63dc87bb2932215a9efcf8313414f1e00689e6a7530a943d8539f85720aec0355387a3b629229c2c0af063e0b6a9bdcbed1095388e3e087b91c454dce3dc8d52a0cb15fc832845f0ef2132a9b1c0b712f54d86438935d90d621a48e1934d89f217d28edc5d11b9540662e8860c9feb3d6c16c42a78822105c13982a6977b052c1998bbc9d6b17447a04ca5860a0fb25e6c7b91ba90b16162806a81972f3480c81db0d5e0c7482590e11d9a05ac7698a5717f23fd497c868901b2032c50889a3194a11740cf4ca593fe476c5174bcd8d5e076c31591848ec719442a347618ec21d8c0054017856a0cb47e48c8b179a005a56ec889101d136e347874709b61e1a3ccc073194910ce449843311411e4e3878713173e1c4439d87630db21d843ae87950dae1d7c005816702c24d343c987991472290c30989d3227a0f745a996bb13751e663af875d0e222e7c38786d70ec61d840058713269a1e4ca0a816102ce1e643ca86d9073e3ad452289d526ba0c149b083dd13d60abc5a98add13794d86388870f0ec61b643ae875f0ec2002c0b38b9f0e261b5c9a6913ca6bb105c1ee913d856e0d9275ac75f0eba1c4438787630ec2002c3c9873b1032505475a47938f2a1e4c89e942516be33ca89ec39f0e760f3c9ae913d079e3c7c39d839f10aa27aa89ec3cf073e1bcc39d87930f2a0f149ae9361227a0f3c78f873b1d694d7652c944327ce4d729b0d461290d4d363ca87930e761bcc1cf8369232a4f7c90b934d28c2521ca12883326bb215452c534da59a0e1c1ee53458d2251c299cc7d51f1b1bac27986ee9d671dc47594b13856e3e3458993218c5233ba7c6c2b700ea08ecb13835f079a0a0447d932105be0b6c997857b1f194cbe3ea85270a4a491637586f1099212da7c6c075056e41c43ed8569037e477c317924500b212dc7c65321856e589c11d835f079a23ec1e9808f0a3a15ec78e8b1520e250e2589c2b716260b6416d889906be0d940b3932100152c4e98682b706424cbc44c823d05be14a43ed862f00d6533404783612672002c0b78b12a67301cc1f185ef1e56202c2b3532f86be0d9494e816711f6002c2f787751e56202c2b3856b0faa13bc3785321811e04f4095851d0af617943369226a61b0adc761837d11320d7c8ec836507760ef400588fb0a3a15ec22d85688a5314a4293806a9df3219c4348e1902de002a2a9c54f0aa6173c77c530b86462dfa977c7d525bf46a416892d38a8613442a2515b879a456a967c589067e204a963cd512be249ac8cc52c3867e2d22960c07300ea0f82959cf83144117ae3f985eaa53b0d941af816707c54a661ea83d300154a462f8800a815702ac0354afb9a1a2bec0355013a026290a941c2b5152e0b6c76781b10739156619091a7037649fc15a91b117ba037c2ac8d94a4ff0ad419091b100e205ac0f38e10a4f7188462b865d09a6469293bd63303092d462958b50a4b708f4b14404d87960f2402643e98a46148403587d5088e0fa292cc45924ab10e4247524baa3e2952919c99d0aea282a916c00b03be2d6c3b98282a45718b40ef8f630d09487e2b4915d0ac94846353856f20a64cf2904c5430bfa493a8f8c65d0cb606f4a4450538a46148403581b520a5479e4d1873f13351e3e27e878ea3c755b400551df84b606fa75ed7372e3901b6354806c9ceb18a43b78e751d79381e7038a14908718a426491fb10851ce612d87389d6328ec51185d11429084e1098eb0a3b30efc1af51d78ee247463b9800a840f1a0c103868aa3930efc00551bf80ae01541c880af26ce1ce28c9c0712d7d463e52b8a0d12f628728c6c9a306222752296c52d0a5601aa87fc9cf217b0c444ce42959dfa0a52703c69b143533f60b78e06852b5234ac7406d8c424922024c32f009201bc26984c909aa33f4036839305b206b414a4b6390fe2d8a773c73f149d233650a8a191872286a036c04900de134c26a8cfd1b3e0cbc03681d5035a18b40d18e510e5e1b64466447b88f61a22728c6af0546088267ec0ad0a46151a14ac06b0c561484bc3419fa6064382036c19f00d701ac036419f8092148467e406f865e3dec9668f9480931f5c15c82bb0d6a5c9421c86b505760ae43eb97250fb2067c03786b50092367c39782a305760ae43eb97250fb20cbc96684592f0e1a0cba98795052901be35a804905760ae43eb97250fb20cbc57384391b3e3944399825b00dd39463ec87d7033d01be399829d0442076422c97870d065c6c3bf8019097501b6037806d00150a5620b81610529261e2ee896a8093012415c87d9015a18a4b92843908b25e1c421c6d70d05067e2649786809318a435a819f230e01249258842833f1f642918521033e06b4b924843865e48e45a18ee70e721d7487f4049865e48e40248af5188647443ec82bb10861ffe21c8546806f00dc388870f290e45ec4ea875d0c52))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x8fc31196990152194caf9880906661c64ae986230fb6232465d871b0ab221a443386f102de2d6a38dc6230eee1b640f58559036a068a329c6530666188cb4c909d047e02a438c870f0e3620eca1d8585007e33bc8e0483b8e1e1c64054823f0ca60ccc38d86232d32427401f87db10763ef44058f871016217c8e085f1265d20ee3119699213a00fc11f80a90fb621ac97f886f10161ddc36c91c1216e07ac0d185288ca7188cb4c909d007e08fc05487db0e321c3c8d2890b234e1964294871b0926109c2348f470ca51c6e28784eb0ca750ec97f45599de2575a11fc62301521f6cb4c871b0e320c84af991a5234e49fc8d880990ab201acb4d842b047e0f5c7749430847f08fc01887750de102a67f887190c46194c15b91a92d3620ec1908cc32be60b6c054855895bb17744e183ad13d920ee31186530e3246a456e8ddd2b663bc441d55d79e3a01aaad9cdbd0ca5377615b8623047a06d473293fb25392b7632982b71bba3fc2329c7172ba6485c7f887190e1e02d461f86531bba0ccc96687d9056a0b84a0a86591de615ec79895088ca7574c7f887170e1e194c15a83212be62b72329cc3f242e1e7444493010af614745af86531de54b764f08a1713ea00345124b19803256b438d8ff10b5e147cad98e9b016a4b7432c8b190a85574e7f884471d35030606089fc9fc73f8c839806aa30f461c041411d823a01aa78fd66d1e3e27a2adec3051a6556ce28f84b508822c72ad7d1d514ad56b67f8811f0e36147c93585ab096a56a61628bf2aa4f14f4b7b926a858b0b0c162408380161dc4041485b8092212a0a5c14b15ea16fc056824d10b553a642394bd89aa1044207814704ae016a66cc54b0b9e33649d053558c5224ec73a531fa63e4d52a02c3930092211a99cc7d705fe06748d840af815e50b2941c0b316660cc4954923915e94856059942ca1cb1884354804921e53ebe65f8a349e1b14842e38af50e3e53a41199339096d364e528881d242a336600c8a1a985f364c02d483b8a4201aa3c1c0b3152d03962d88cf8802f005c53b8a1a802f005c19f858b1bbe294c0728783139e5d2c51f8c051692294451485d112d63a0415b837d246e163441d8899297a0df489e91d9025520ee87294508f07005c19f858b2e96012c51a8faf2cfa0ad45148f0d1416034c6458fc923620fec6174017acfa162c94180170b5e336200bd09d002e20b4ac692830f06162c19c82b7213a20b488380b319b20da48d48ecf09aa131c4b1883aa0130adc8049106a507012c51a832d0f06005c416858b17ba4a0c505964714363c345145283857a0cb42c5901b07a235ba3c1c1292e96379400b882d009656342c589e517ba0ce44fc8b730b5e02cc94185490912364a00bc1292e962944a028a0b1a7a302c3c1887113ca005c5298a29104a549c2e685d10186286aa93d5e314a55016528854b13f204a43c189e5280a21c4a938a52a80b5d2c3c181290b162054a0248f3ab4a0e2c4798af51089569642485c91f494be61e084109fdf21c440640cd819a4be26e0cfef0ce203342b44bb38d6237045d94fd186263f42acfc16f2e5104a63e28a4f0252294c3f587ed0fde28fc50589cf0d62117c594851d01b23fbc5534129825228fc3f88a0b0f8a293c3f989cf0afe2ea45148129147e1fc4505851d0f8a293c3f989cf0afe5b5c00c8a1b0f7221c4528959f0d7a39bc33693f2ab3f1f145278129147e1fc450587f323d6273a094c7c5149e567c094857f234104a6acf87c5149e4ae4094559f8f8a293c2c28ecd2b3e22d4b9e8b34ab3f1f1452786b117ba04a2accc51f24d614fc2a1935b088636daac8cd930b125616059912cab0716146b75025944a4094517557fad1a283aab6c6c92ad955c651d87e114b155566e59555188155b648b801921260cf44448b2eaab715ec5af955790260cf444455558b9a112c95d4d438fae350c7f7554da2e21a22475c9c711d6270a1a0c34118b52a9e5538bb2aa83391442a4ac5882e103c0b08ac4aa7b277c9c58c2aaa5f0abc80e4fef8c5618b40354f0f80ae38f458b496788ca3c3a48bc967122e54f47f755298ba61832a8bd51700324efc04a9426aa2f545ca714c6590d62ed4632952387aa002aa71cf4529c6292aa8fc871186d545e04a92aa9fcf3f9c52688271441540613e81eaa9e31fccaa054ef8542093c80254ebacc227f2a49d493134546f62f791bca9c7209c50f54e18dee39b2997c52916b64cbaa6bc7750eee002aa6ad3dd08ce338aa64ca23144e1bd451454b78c5245b43b78d8b02de17d44648c5509ea338a78cc2fd05f63c6400881e69f33002c06783c51f311e869ee87a0a96b28045c58a1290fb1b0c43e54af93da52a64e189ab140e24dc4ec549d9422144c510549b940a27244cb8d67142952262e8896aa90327bc1d389da8f8f1f1c42b409f813e01aaa3fc72915e90356434816f10cd00ce06a8032a5574aac4f1882b143151f64e689f7144e458450c487d90fa2cba90fc27f04e21eba553c57f0d62117c55384f9243d51be43c82f4a8cf0adc1c4916506ca023c09e885aa8bf21ac1e5800aa8b71ae4b54544d99d248dc58844078f62101c3d64a5f936a1be44d843a5a69a21a21d1c73b1d410dae1d183a506d6297aa1fc533109550e615a93aea8571cfca1554378e2e4dec028543393f6) (ReplayFast.packedGroup 6 0xad417d8b2302d647d295bc321056a078495b55dba226001aa95c3131a0d055615a81550fb618ac03552b785f62c8c8bcc16b01bd40ce791806a9e7321c47d44f118d6214945534e21a73e1f6a63bc327127d2ac635e8bc6800f2ac4003858518ed37ce2e6860a9563001c5588585127e111c35e919f1bcf126424a84e92b92143c79c8bc69563340c55889a7137e27ac00386b713c207242c2893f088e467cb47849513c619be225866e95630cdc5584db1a43627ac00c8f8313b52ac649f800691c345e46c891a7018b18940354007818a001c71080070032276c4ef89e52bd630dc062c9dd000e340c4f289df000e00644ed95e3018a278400389e51562277c00c89db2bb61066ad28f1123150316bab800793ba4adc6f989d913be36c443e942713c227ac2e98007134e03142b9898d2c0a40ca062c9e1137e27644f585d310fa509c3f581c7018a452481940c5839227644708959131a379c18680c505d1001e2c289bf13b221f44f4800708314ade6d896451b6221f48bac3212b0540ce7a089ea9be7277c6d8887d284e27ac4f08df3137e40cc4d3869303921b0c2bd87eb101a220c322844b2a564aea819c57b206537ce2bd8db11be61b1495b4df393be36c443e89e90fc227844f58613134e1a4c74089e30df245d46f99198a2eb1be43f091749d0314743364db193d627844f28e8113d236c44ed89e10e8a585c28f92b92bdd585e4ee82c113ae27844df96e114ee40044c689d92437486c6014db193ba27ac41189e113ca1d146d84ab193ae278c39e89df0dea2ac2961c58b2585581619f91490b163a045a489e8aa3352e4b4a55058ba21fac78252abaa0a4aaaa13c9e91e3e006477648cb904a232c4ee4f37862e2a12465cf9127ce16fc28f882513ca213ca1387bb0fee58144658e2d1d4612b479b95d32eee277a79bc5bf2a31232e2df89e5284e1f2c3dd87f708623cdc37995d31196277ab02c5bf0fee15bc2bb8b7d2142263425680b115325462b01c1db0a460c0a949d39f05bd05e655e8179252557de2bf8b93007e1ac422f8bdd247d57be3368916abd721c4aed89dcabc721c4aedc08513d12e0e34f93d496ab0a8c43d83c71786575c5c1815f16a9575e1e38323081d3e167c281b5025d178e1d885e2ab6702144f25509997e277a543ca871ff9541600c9426a9ff0ca42c08d14a907272434d89cea8ef18ac31694cca88f3fc48f85443837a1114ae0543190e221a2a17c67303c2500e09787da8dc31fcc37053fb857a5b1a5d9c7ef176503163e480c4872b1b341ca4c139032304a6e6c5251b994e162b9860c89b7184c26d536190fa4d822cbc52b0b2d4d569f09508a66f4f84b6e5335803253fa994c0ad266d2c7628f8b1ca56731a4959447d90fa11f20c7c169031d452e9cf914aa64f1dbc9aa50478fb2411a6f4c81f1bd1480615f96caa3a70484b9c408d8a520232786c52d2905166e2cd8f0ca37f0ad49c24ee58a3e3b928adc7ed19a517ae34785ea954314ac550508d8a5254126c0cd810589406e15e915a9a330ad480d4aab8ede34622cdc59b0a59148e55580ac8583480448b412f8a420b02056c2bf025d01ae056806a8237046c0354115822a01aa090c12100d5036606c806a8147028c03540a5814a01aa093c12700d50246048806a813b02740354093812601aa160c52300d5023e047806a825f0b040354099813201aa044c08900d5004e009812e8257004c0954131802604c2070c01301c10046008812aa027004409840dd8022037206fc01101bd3e6618c94709007279c5b98a5484cf0ad428e901b01a6322c1ec83d726524d1c13391ed03ce200c0354bc988b616042b54b43835e1b0411045f18ad615a42f885ef265d060e54494710d3226da080c7c523a5030638b810113fa1c3c0548a55018229445218695030615bc2be92351341060e060851d03063fc2107d01314590406060870f0e2e02a45288a431fe21c6428e81010307111c77941018ade15f408040c18e2e283c0548a55018226843878a5114861a540c1926513f9060e38b870f0152283c52a80c1134215d45288a431fe21c64080ca550d2a56ec05a8b4281831c5c3878a510152295452186951fe2525c08080c1100a0c3c8df40c182021c5c0548a55292e1c3c5288a430d2a0302080c71713a602a43878717020222343798ff12ba628b4809942f0c4602c40c1873b10d20f441ec85f509e231543788193152d060e5288a5514861a546c8908c82031c5c0548a55292e283cae98a1f1fe2060c19280b1020229644bd80b70b0e0412080c0b103060f1c6c2810125fe002c0678d0b02e21f6499a8141179104066c283c7064a188c080877509ea13c44ab86f1288e1f6c17d8523033201aa080c3250bea2b3c7cc93271a160404102820f18624cd26c2c07500e217d46c251bfa37e26ea549c03d152542de50f8a2d0b9e283a809d443228e404a7c3c51314cd3c16429951528ed3bc600b899c9dd32e7450b4ddd943639bc514421f843e5a2c0184afd90f23c5c433886b0eea0f2c018483b945a27f40bf89a08e3721e459b465395fa038215dd403133902a605482b9057601ac3ec8ff1016a1104897423f9e0a263c4d4830d138102a605487190c465a6411f865323521c6c2ac8623036a5a9476c93fb03d51c6e3bb87750db200c41ea835e8ca7)) (q (ReplayFast.packedGroup 6 0xa5242ec0a5020d053e22b8439029d0a6e010876d24f20a6cb11832310ba4c0ca8992fd01b6231242ec76d1e02008493c82a30d1a0a6cb1186f30a161ec427c935e8edb0a6cb1188970fba4f542bb8e432c2d0a6e41688970ae24f0c416829b1e7a217441786912ce10a6e44b87dd00423c04379882d003221ec56c85b10536588c2b885cf27aa3efc7d9429b9e020a6c624887b112e1f7401086f3105a1db47d993d528e215dc1fb961705461b1c7e781ec8edb3c0414d887b105e142c026886a8537225c416801915b216c4780887b00421bcc5cb84fd181e588c52f829b0eda1ebc363911a981f17342b88604972f225c4168f0110f600843798fb32956297cb1185712785297e2f7929093c70fdc147482f8042586237cc3f728e110062ba8c92804320b46998f751e0210043b28f3d0fde1cec010820b0d56545c42988552b2a220c5af885d2c451006780882d0042082c37c8897110655442008f3d1a663dd44f19617061205fcaca80eb105e0fba4f1c82d0042082c78086ab29591be641680211f52082a200cf01105a008410586ab0de621dc3d688970812001c6b08c0f0802585a204c87718ca13ac77c4401860a3c04416802104161aac6998f75165a3f54aa84021912e0084aa8882d1a663dd46af8f010aee15c45cb96172c46373c8b840218042225c20085770ae2585c6e79622880320b46998f75170e0fdc1888ebf2c2d00864f18d331e021bcc416917114be3cf420086f90042231428595ef24ea1ec4b1484091e522f9a010cf0122e21bcc4f18897172e20b452f8f3d00422b6414d87b109fa33325cbcf010aee15c4b0b91912c45297e43d96051b8510064168d331eea225c010948915b1008669986f31e02278c00c84010df2297cb11882d1eea3cf41d991710f8a117c34481c100420fdc5cb4021a2e20a8c01087b10a16231252fc82d1e7a225c60c8f7488031bcc78089e322e2297c1de88c50a161004af74a5f8de63c044f191711a660adc1be8aaf06be047c633963700ea49d42858a5f239d58de00585f5053608b4b8287b1099a016a633d17112ce049c3168c2718cd278e780882d0d5e0fdc3468fcc8df3278c37c89deac6313d427785a4ac5f338c06c82f90c561a2a989c6af03b61a22699d3131a6556f634f8fcca62756f4b11882d26260fdc8448897105a58ac1054d33ab7a588c416931307ee585c8898d33041558ae2b88b86ab7b3c04728c6ad08be338459a80db1ca1100620087b0a6273c04379882d03b6148cb1595bd2c46036c989845f06061f5467e55bd9e0220b437984770656082c19495bd2c2d58ae23b83230656076c93a86ad001645c414c87af25d2221c2fa929e88ef076c93a85230d5a3934968816b001645c413996eb004211dc3d856299e020a8c37986c70f61586e2f485e50015586651886f91479446e41683f7204b49e47e64fb38d1a446c93c4e51a2e2259c06c4dc3a2e2231414d87ae81a306b472840cd951a15a42b280d1019a3af2546c7d5151a14a252fc2a30f61225eb158a2290bb152c2e98dc287ef4fcc18296192c36217452f8fb304160c3c7ba82b507ee342c8b8889716ae552417d800b03c257d431590fc912f4fcc1fb961910ba297c7d9820b061e3dd4b0d82b51a1645c43799303112e57ba6e1d62b2715225eb0d885d14be3ecc105830f1eea0fdc98193f32c320ad468591710de61004356889687ef217452f8fb304160c3c7ba82b52c36586418293f30de6409468c8c8b004e06446e18c8b1a32009c0c8962901a60ad4b1783f705b158be3d98bc8a04b21747d9820b24f2588c81293c2ac571be45135025860a5864b0d885d1f66082c52f830f1eea0ad43e285710f06441c1c78d2105f60e7c1e38f3d204a3a82b11ca090df228127d9d61b2c3245249f94ec991063eca42ec9bb2c3658649f9885d1eea0c3c8a4820a90bb586cb0c830527e60ad48a4820b10ba3b241fd91069d9346dc68c9497278521769f996192c36452410591b7290e588c79e885d2c523b22a89c2b52a2558a69818d1890bb588c9f996192c36452410591b70de658a442e8c8b1792070427c95ef2731217679e93f3149658ac42e5629a7e6588cb0c961b2292082c8db80d32c5158ae507807322e2290ca658a2c90bb283c9f9850b1e7a4efc182914904161f1452586f32bde1eb4521944503e62b642ee8cb1038221741805629a7e63cf48a4820b290e3b2650794971d91588e9f996192c36452410587c500320f1c5e18ad91a32588605b8a0f145a525c6c3561bac320c149f996211376586c4fe5621ac320c149f98a5f2c42586c4f9562194be586418293f30df227dcb0dc3152ce6082ab0cd61b14be585c18995512c323dd4b0d961714be0c64105964327e5586eb0c8f751376268418c820b27e60c4cb2189fcac3358644dd830d1341586652f830d2c2f266c37c8996ac0b21ec3b287ad09d6206aaf7c6ad0a161eb217ac87b0eca0bd2af5d5eb02ca0042af5d51102ca04aaaedc1b105bd434e76982fa8bc317841d888569a93036c9d94d478d62351c6a44fe38afe117c91f803f067a434a6d8c3e923fd0eae3148fe2800f001cba58db082eb0eac0ba83f09b6357ac19989d7233e576c4df80071b62279443e867b13d2277c3f080ea9b6326344ee80070f0a36c445a89d8abd73b3400355e38642) (ReplayFast.packedGroup 6 0x273c7c18a0b1216279415b830902fe0fbc1b48dfb0a221f6c59e8ddc9bf73bc44e787d10252294c47f89f9061228a40bf83ef06d2006450d8f8314161474778812914a6006450d8a292a2e1f444078a5111fe273c7c18a0b1216279415b87db0c2237ec3e987f3147e18846eed3f31bb937eeac68b3d8af603142a2865105bd242e4e78ff713f123fe199890a901f21c45974129901e3bc409488ff14a2245c40a8b3d139e411c9338a0b017e37ea933c80f11fe294448b8815109e1f4481185d1167a04a4a8b8b5f10fe55d2823c80f1de2005c1f2884f204615ccafb8a0aa01b00fc45a4b3d901e23fc5288917102a213c3e89023167a4034094904691ff0f9447f900d23cf0ccc7664c6980d63b3a47fc82d109e1f441f388ff109e0f9c416880f0fa215ec5059023111231a4a3089ce91ff2224406480f909e1f4447f880f1cd61624406833f1111203e39f880f144d2f6e315862d00d5203e42791e70fa2203c80683332125203e39f88ff109e1f441f38889101e26d4a3095592275203e42788ff07ce222439f87d103de2d7c4078a0924362f6a47fc7d10e7e245c47f829928f923fe39f87d110fe2cec427880d0ade23fc19f8917102a2d7c7988a090a2653d2823c095001a001a40aca1b0e7e28623e8c7d10d620f923e8c6b124ce411caa8958508fb21c423e833716661f4440a9440aaa3411c39d926710e2035456095510bea503ca1883e7012a50eaaa8c6b1281e499c39d904728622b044388dc314be001c1e4958520025644aa895e0ab231ac49339001208e1ceca188ac114be0f24ac28871073e28fc51289b31a7a44ec4cc558593f227dc39e89f4aaa31cf44da8937139954967788a1b1452282ca91cf83139d510657a919504ae2b12a07d04724ce21c45e054079f06274a9bdce6f14454dbe88a8a028bc71fb42f14ddd94a256346ee5351867256426aacd5514894a4606286498c921512933d2670d620f945298a292172006450d85b10d7a56349f995171061499e35e86b121720f949488a4d146600649338a18a5231af435890b907ca1cf45228a310032285c933c085161942e65218a510e7a292a823ca531aaa1ac4522415582aa54b2552c51f20e62a9415e8dd1206e49ac0938235070a0d92552c0190252294c28f89e5208e16fc93585bd24ce0eac0569291274242e4552866ca523147c82385bf24d6499c839857b01b24ca458a84f50bd25b7a933ca51003204a4529851f096a57c439d90eb0b9a4e847b38b14a08f147c83992671e3a18bc68684b52a4a3154836904726de17d2933c51f07564ae43364dd1857a40dc6e85255a81e290a8e8d3c128e1374628f8deb20e62bec093901b0b5643a400594411ba1473e3ae86ea806f18d43fb8f6b0d2200dc52240cb87ce29643ef863527aa32fc6af93eb0d3629144ea80cb14a52bfe57f96270b4e16ac278800a95ff049457f4c6d8d6a31b25bbcfb3037a2ddc2a282db223711049cf4fb385ba3ecc1704fc18fba1f7c4fe8cbd13e53b462e785d31da10bce59a845f092e0bcc3cf86889f7f085c76c972f024a474263cc2b518f13ece3eb8fc1273d32f665e8dcf95ea0e646e74cbd9f0a32f47bacb6d016a0e6c2a3865908824a4a65ecf851eea3cf40628cbd0cc1031631380c49eeb3e142a38f3d88922c5a6e7c5c915ea2db40de8dcf05be3c063eb939f1c2f11043304dcf95ea06f42e48b6d0a7a373a3b1c583056e1d8c57a883d037a4dec16f8dcf8cc24d440624763856e3e145ec8b6d0e5602d464087630fb5370e433886907a6297a699c3e510b1333609e95ea992b501c5044c01813a33425efcc29000d2eee4d88c2913e52b660e48e2494c71acc5dd49e393e6354c003482f8c560362084c9c9139a1f8408489c701d6272c68189d52aaa20ba462d52310d50a6e19b829a905f532c4e1429b8d86424a084c9c902120a6c4d286931d9a272a14dc109139a340c7668e5513aa272c4e1874f1ad6271a084c9c9066e1f844d2869301d6272a010c82d0212082c01096170b163c043618c0080433c04416810904161b0c2c28bdd105a04241058f011a063cf444b80e7105e00842e88ad90b9a1614b674021905a04241058f010d860a6c6818f3d2a2e008414c9336905f20b4084820b1e02340c44b829b2aa23cf4b118c691eea1b0c14cc58517b90426010882d0fba04244f1415b8a26177c05e8550821320b44178f3d05363c04363889702b615bc2bb85712c2e588c25e814f08aa0cd414c8071007a3a540e881f50211115652f935f14c6002a0adc15b053620b44178f3d00322b6444b85b10fba11541e88bde88ab0a6caa8882d1189056e64a829b2aa220b444b815b2c2e3c0422a88c59abe3dd222ac335007a1b1c0778e17056a175446282fd0a1657d422a8496992b225c0ad85872c2d056e14d815b2aa1319e19a9584981f16042948d14905f0a6caa8802118ce49e44178b87060a0c5cb0b8587181d20be4178c670d221fdc64a851d271d32562b78021105e1a4451992790fee0a6c77e938f192a0ca468a4c9585365544417882d192a3dd2637c45724a9319e14d95510fba20b448f93d5060a0fdc18b856f2c2e303e637803d0166499c8964b97863e441a10fc8772ace46f410f429b905a0a6c10596451e011db627e860a85370084417876d0d2249e43ee829b1d7e))) (q (q (ReplayFast.packedGroup 6 0x12425dec9bd14761b842bf88c7257e294c0948333148a1a4c5de85251e46184c3358d7908961cec2b492c722953396370857f118e296495f8a53148a28ec51789bd039227540bacd5502e92ef66ee8a588dc328ec51786e12292294c0948bbd14b255c43818a451bde39bc21895f914411b8651d89bd148a268c67289d50b0a28441998a2f2c8a231c4098a5302522964ab887031bba147c79186e10b9a030c964837d1d86477c99a46e19e4602fc2b98d3f0dc220cc418800706d216bc6bd82b706ae2bfc317808e9bbb05d45174ce5942228bc4d1857319e633945ba80b726da355628f96450cda04a2672c333078a35548fa8ce49aab0ad419982ff236206442c28cc307f62e8a672c0df229531ee0598b76989f2dcc0034b3b82ce004254fc2b70c624bbc03582de91db0adc2ac823d1566496a407c6eb0dde13cc25b47819ec61e02405c35f079e0f340054753971628023a8c3ad121d100e3848ee8825304a420187439f7a24fc199888888072934529812914b21bdc5178a3b2ae202145d38a210b5e147cab689bd0d3a161429f84311e5905d60428a20825304a40ba840323ca26f2201ca45149a035c9618a530d2e186c4ff8ce7147644d4b484175825229148f289bd02ea1d0c6278a4514a626f434b8a4d01ae100ca854743922e47944de8a21145e173c289858501ae28bc5298697149a3d24201cbdd0d7a35c451d4175850a294c146817513fd02f605e80b9153d05d643f83330726103c20b816108060612094c6b1122e04a40ba949d16ce467c45a4175a3ca0a644de89ff145e294c0ba809518161e7489d89a282eb28bc8238a108253245c43f8b3b259e2d7c4068a11293a3cc42b795ec81af1d4c09487d102ea284406b880f141d035e3a98175140604a4508875101ae1f4439d80191402282441695171cda55fca704175a3ca05d2195c7fd0656148c72641759bba035c0ba880b0e86408c15889f0901720b406b875102521f4439d86f328da1bdc9f989f71f7236bc43c8ce48e8705d406b81290e8600648f389fe8e8737740ba80d702521f443a18a21056227ba3a1c73b1f5239b43a18879228227ca3a1c82d2ae239ba158c8791f5105d66ee80d7025205d44de89af003226b42e785b1056226948448ded13110ac67c1974b131105d606b974b1016488c00c83e71bba20b406b875102521f4439d9517047e39b49f98175056231ec3f08741942a265c30acf8313910ac67a185b10e861d0450a87e11aa905d66ee882d0e761f4406b8e6d27e60f9c405823f244600643a8828d2a2e25a4476892d144e271c50989951446430c3a187410fea144c30a87e118f616dc3e981750c7618f415982b1153a06a42194d55851a16c42dd85b9123623a449489c510660dd444f817700c531ee3a88ddd1aaa4d249338c7b1335499e00c8f8318f62862914c07500e217d4ba152239bba0f9c416908f01ad202e6ee83e7105a035c405908f91123ea2405c0d70fa2202c1eb83d9001649cc1778ecc9017035c39d87d1211200fc3a9886910de488c4058acf0b0a423a405c7d706063edc33f880b102d488e39d86830d0a11640f080ad280547be3fe90e09bbb04a48f58ddd2226035a8f5c019122e29626eec75302521f446ee949d0a2616147f78a1e9bbb1f446ee880f0ea6035c0949023208f3cc4ba58f49934615ccaf64ac19582567ca184e6da3de37ee2c2933d088e04bc0c88c569bbb287c06b89d3145a5d2c9ef4d5598f6289a60ec321056a4adc4e6940297bf173c3064b3d89ea2b02586c06b05b527363eb862d0c5601ac31c490b91fe28ea47ec88916bd1d4e59e95f701af1d440948d5501ae42e43e8880e81af1d440948d550fa21d4c47f80d68ea71d4c3a8873d0fa223f4a56899a91fb0adc39d81290ea2355400c873d14322c343e880e70b0a47945ee8813007e27347c18a0915a633bc91f88fd25de116c911800a8ea71d4439e87530fa216148f28bdd24511d4e09487511aaa1f4447f40d7ab0a1d440948d55161a00644858a3d142e1d4c4cc80d702fe281c2b98c1c8ea71f44a5640d781ae561409487511aaa006439e86f7121637a428e8d7b13c1035e3e880d7066e2d9a06bc7d118161d4439e89b30ea656143a8873d0642035c5ef89ca8ea71f445b340d782521d446aa873b2b0a1cf44cc8b0d0ea6035c43747538ea21bdc0948d550032242ca8b8753106d23f647e8b3d8fa2302a47ec7d10e7615fc40983370bde2b4c01f881708524bbc47e93f70c65242e5868f430b621cf450b47538bde297c39d8dc310c61f5c3ea8ad300320da41b091e927ee43bc59e88ee8ea304a45298019143628a43e8880f14a216c477888ff13f205fc3a88bdd0ade1d4c60e8a0a8ea71f448f587518fa204a452988ff0e76203c5288019143628a42d88ef1139e242c4f28f8314162b4c3a8839f10de17342f7875291fb0adc5b3857b0a3a33bc9778b3c8ea70adc7788a2911fe27e40bf86091e9215bc27e881318de467c28e8cef25de22d49fb8b3d0c651d46778812914a6006450d8a292a2e1f44523880f14a216c447f89f9139e3e0c505890b13ca0adc184801712f223f449e8ddd0f821f2473686ff0e024fcc41a836906ee5ae444f803f136e419451f87510ea6072403180bb05d53776778812914a6006450d8a290fa2203c52888ff13f2) (ReplayFast.packedGroup 6 0xc5416c839312b940fe31088050d423d5c4bc4db9995a2574030805f00ba011402080432422331cb774cad9cda25a233ac369072654dc4ae44ff804220c2057c0af130219d427f8cad1b7225f43ee902192d24f54736c5770ae2499c4a64db9866623fc409856f12d240fc4c24cad995a39b44be4cad89fe19d405789810c5207bc350869f12f225b4387817928b645146dc95c112c232b44a644ff815e2604314895d09fe25f43ee8315204225b4608907b12f1408627f897d198e257227fc0af130201f4030805f00ba0114020807f00863e944bc8e6d09fe4324b7744ff815e260433a8fa509fd39b605789810cea3e944bc869d12da13fe736876f09fd3e96030805f00ba0114020804301d619ec3f096ee9c9f373c83140af815e25b433a871702ea162e6e78bd882eb40840ba9435248502be33a80af12fa45644ae8e4f060a0c4c409858b1299393e057897d22b225748e789790d3a01f403d809512b225a41f89537074e0da448d807d00fe57f403d807f1096211c2d788710252174430540afa39e25e434e87df23d62574727947106320c3c4a68955015e0e4c7d24e4fa3d625747278319061e253490a8954a447131c3774e4fa3d6257443a89850fbe473c4bc869d1c9d47ae8e78979062a2a128e7c67503de21f44be87df0d3e473c440895d062a51c28e7c6290eba1c4437586e90f5e1eb46e4826f09860a945848eae8ceb49849399223060a1a9c31481ef062a0c64187895d129a25541c9942d246e0ad416c8a991a1622648e791eb0cea48ba939d2230d4e49844b48315063225744a693bb0ae2499e7218960a447488c930c6b112f9488e021804500ba017c03080410d4e3054b77520f887215128f5c6290d16488417f51cf8c5219dc0f081e3014a002c25886e8806f00dc34d8a529b73188c6dc51819eee51c230fd39f00dd138e30f81c50c8a138c22851458c5245128a3c129097145069358afea2030cbc5f350e98c7a20cc0d28369274d04a68f28128a11312d4162506baa2215b282ac6232d29411e31194c0a0475cdcacf4f6f90d25d543ba8ace8c931f543244e7d867a39f27a4c629239d3d0e35791b89e6b00644944f2d856a322c0138fc89e1b0cf4730c5851cc13ba60db82b505ba3a8e78e806a9c27049c1b24a878d522a1a29bc53d0a6e2dda6f8c52d1e1a3fcc2d54d558d5e07ca07ac82d072650e4a8180f49a7f2e9459a816d01b912e60658a530972295c34d8635145e34fc9e144b9a9ca032c52b8a53145e28ec25c86f3076e29145568d3f8aee415472189a2963b04bc2bc9343214a1514779803f00d6016c22b8d3e963307d404f4a878a462a1a25cca3b0972111c5178a5929ca37c225cca3b088e53940658a5714a616bc7b7851f1c2a14fc6ee8d5516322c7461f87350fae1894313825d04a212e404783649aab147c29f856f1aa92c7602c8a3b088e16bc7b7851f0a7e161c8528ddd019613242678b1d0b4a37bc27a8e53233937be83685f50b4930fe32d96fd0e69032e52989ff187e37bc0658a3b088e2964a728a57170e2ab418a92e29be339bc4188a21272e377431195d30cb5032e5298c3f1bde27fc0658a569bdf295c517857720aa268c28e8def14764d0c2218439273e58d45428305201249826f7c4472685377635381f29aab0edc6f84cf39f0a373c9074ce5816a2db261fc88b187e28ec64fcf85088e373c2a380c5016a2db45bd884c987f222c20c863514ae28bc64f8431187e15dc82a9343134530fe52b977d14a52ef6296814d0292460425a809e975b5524a8e82fc95bb02942a24aa7802a18c440744b9825e14e4751808f21d212e2370c6e110a52a467938eb1152217448a38269142d2a4650d85d11451253e553845f19c214a2370c85515ba1c220fcc94f00ea45ca081c471020505d631190210e2e52e432d9173088a10ec03a894f101d04a60ba81f9025213fe31186bd0e861c5c5e341f982ea1af42c28447127e30fc8cf87310932384c2868f5a83530b143ed417582ea06a4ba595f710fa07e452c41a982ea444c0ba974b09fe06a4094891723d607e6ab880ea83535d2c27f86b102f218a46464179856a5c849cf417582ea05e415a82b71f8505e60ba81f91f8628ec5228175177a07e44ea89bd039227fc1838179035200fc2bf8693012a35bc37087258a3a4b7c58946e1aae215fc51d861302523cd43618431152212520d4c57f13fe0ce43708d6e82f305d44ff89bd03f227541838a4503922ef40bc81a90dc30254712800683530ce42c58d6e82f328440ba89ff137a07e44ea8307148a07245de8a3b145e24244a4803f134602fc27f85850dc229645d6817914a606a4286850b23525aaca9c835f06c256641168125001506a6361851f0b0a44048e08497088601d43cc963109ee46a4b83929d0e4a49aa0bcc3070d260a343818d091c9606a43a481788dc307e40ba80951f8513fe5088a2f1e6252747a441f982ea0c84ac186e1177a05d451d887d025219b42c289bd13fe21f45298a11064229145178985121225244088f1b0a3e425c09789a3144206342b9817f062605ec306906b09fe15cc309869317d6361c22680b9017a00740fc46e1864205d43704bbd82ea505467983210dc315fc6b7887d1d0204a20baca3b145e1b842bf92bf118e294c52c8ce5177a05d4a0a4d3f899a)) (q (ReplayFast.packedGroup 6 0x25445a0d201181d19d63dd8ad688a740f44b4807b00fe261448d845317be2582229c1ff12ba0c2c4aa8317129a087e68c8c8b07ae4d1c7e741ff843e25e433a8981195a07fc4aa831108a625320ffc07912a207fc9ea87df12da06ec3c8467580f225445a082b50ce92d0603c8951043e25e44b48e6d1a5a25b40dd8305276e1a3434a927b12e123fe52f934c915320645a0467592aa0c4475f894c843f01e44a88453129a0c444aa821f12e2105e0ed9275033d087e03c8951060a114c4a6831112aa105c4c089691cda1fdc030805f00ba01140208043043e16c44b28d5511c20ab4b774417854650b41c988811866105c1e292e688a701e475f895083ff01e44a8869b0d2a25b4543897083f725cc0d6812e815f0a740e994f280f307ec4be807912c202bc0fec57112d102be03c8961207a114a03cc1fb12fa01e418c894d061e2554682830500ba017c0218061008201140578d3b0d3207bc6458f2d032243244c087dd170501e6229805d00be010c0308041008a02bc69d81fb12fa1a6403c891f130101f615e928e80f325a433a805d00be010c0308041008a02bc69d807d00f207ec4be869903fa07244aa82b503fe069416c831f1d5225323c8c2b507264eba229c98508a625e43c8934b13011e460fd897d0fba017402f804300c2010402280af1a761a645c1478d856a34a2229c1fb12fa114c4c0891b0f1a25744b485b11cda417a3c6c1fb12fa114c4c087dd00ba017c0218061008201140578d3b062a2a22229c98512d2114c4ae81fb12fa2ccc73685af20bd114e0fd897d00ba017c0218061008201140578d3b0d3201f403c831503fa114c0fd897d062a017402f804300c2010402280af1a761a640ff81a50cea1e344b682b503f625f402e805f008601840208045015e34ec03f943711521cf4878478d83f6331c4be4051905a188c0608051286e1ba4262900283f707ec4c08791130a1e3439d9431073e21f406b887100fa1614bb795a5102225741b48ca48f1b07ec4c0805d00be010c0308041008a02bc69d887d0f1a25e23c8c05d00be010c0308041008a02bc69d81fb130221f44bc8697218d1e3634b90c083f702bc0fd878d12c225e4416805d00be010c0308041008a34ec4b4879112ca246c00c82690e8625b23c8c07b00fe16c42e7860a8f1b07ec4bc805d00be010c0308041008a02bc69d86970f1a431c4c2478d92d2213c48d85b1103a1e340fd897900ba017c0218061008201147628ec72ddd1e3602e805f008601840208045015e34ec0fd89790d2e01f403c8305064207f4229c1c912a907ee0fd895d00f601fc3619149257e23fc4b4894d12c226142e99384843f417c4b441fb83f60c141899673129907ee02e805f008601840208045015e34ec0f795372b620da41b7839f12b20adc0fd8955075a261410f887710d621a4747934c83f70adc6618e110322079c03a8277101502be22980af2e9625f2057c1fb056a255415b895918b601f403d80af1b7225723c5c44119e502be2298331182e07ec15a8955056e25640218061008a017c020805d015e22a40f78da313020e4c3c5839f07662614599887529d11e2e3e2807d00fe0e4c3c588470de651343c889788f1721d44408985229e25e2229c1fb056a255415b895900860184022805f0082017405788a908a61e2c4c0878d12fa1f146fd895d10ea22044c2942b12f137ee0fd82b712b20ad44aa8c5b00fa01ec6dcc3a107e11e3648b887f10e225944ae898512d21fbc006478b80860184022805f0082017405788a900fa01fc6dc8fa512f2035c37b878c88a7316c3c5897d1bf625e422989810fba3042229c78b129a3ca40fd82b512aa4e7c62d87d90fae114a794c97d0ed31da44a64607887214fa229c07900f601fc07980b7017e258423284530ada33dc2e685af0c0e25a26fdc78b1b722a0c4c04db992fa368e3ee8c1718b651c260bc1fb03de368a3c5cdb903f61f5c0218061008a017c020805d015e22a40f7807d00fe1e1406b8c170f16368e3468178982f1bcc37a86f712da26043528c1698b707ec15a895518b60c344a64c5b83f634144be830518b5341618782b512a91da62bb896883f707ec3b4897d0086011402e805f00c20104b77869f0fbe2e0ea388315204225723b4c043008a017402f8061008207ecb778b83034a1da40ff869d1b711da61828ecc83f707bc5c18d0503f61a9c3108f550d0e45c43b28769130a3ca46d1903f12c1368e06d8b2883f71a9c31081a503f625f46fd868683f725e435386210d4201f403c8687038207ea682cda312f202bc03e807f076e1bcc7ab8d0512f93d5e6d1897908ba2e0c0d286a100fa01e40ff81fb060a0c3c18a81c112aa257498182fa9b47368c33d897c9b470edc39886211eae2604223845f12c211645c1903f130a2c9c0c880ab025e1514814856f1b4540fe81f856f207b40f44b4503f8c423d5c4c0933d025e0644241873b1ad625a2814c305062a0b6c1c8895c9a0b035c3c64b83970625f40578d051b7325e443e8fa5130134160218061008a017c020805d11521e1406b807d00fe1e3486086f30dea1a34814896c9707010c022805d00be01840208d052dde40fc4c087dd1b722e0a682d03f130236e48878d0524f540fe8648db900860184022805f0082017481f96ef239f1f7c5c150c9860a) (q (ReplayFast.packedGroup 6 0x253449882b5058224944b089450cca00bc1a28c4112722fcc0ba85290f3606d4028497992f224b23e6c7cd127925e61608925129a24c44b0894512f224446c880a10aae25d44a08029005615dc07849799b220c7490085292dea02924bac92112820c5c18a8911232e24524a6c55712821f14016802f129925c61d6810092d3155ca38894092c3155c4a087dd105a0b044928969196e258449849699242250418b830b1222246468c8fcf10c6221a4b0c55712820b0425e94712b1e1a342b7895da3fe256622380c50a891f363e287cc92ab15bc3468699122a12f46dc464597aa24522abc95512921fac2ab893105822494016802f0c8a1a4c800891492ab155c498801910e221dc4948945125a021449e4557858224942ab87f312320c8476245578aae2454016802912aa252443b8879127a248434b909d2a5624424aac955101224fa4aac2c1124a15ec016802b16ce2f7418283331232397c49045578582400449241b9a07606e457a42c1858224a428987f1005600bc2ab85cf12590b063f8802b005e00644a482c1128224b42b88c9892a324c44a6c6910c891f36016802f0d2a550a160c019129224b42e9894d0fe200ac01785570aaa1f342b9891129f224644a89149067e0b0449e893f128a09a4498495192922ff4490494d8fe200b4017868d1236253435e8940929b19943fb81f31252144c015802f1152440a48dc645126122a62b8892c8ed31f54229c6270c4a2b721c6c2b503b6438418e904b1da651dc16d43419dda20ac50f41ff87aa0d841af8117153208d40fecaf5109501fe346865b14c101e611e82350242045c255805a80c301c4039880b2539017e50d887d143901161a086b30c521dbc02f8a63008a006403090b500c21acc3b78b6b0c52298c34281d5003201e44f78a13138a3fdc003812f1af501e6030876f16d618a4531804500f223ac4e089c7138616c46f6407980c22dac022807913e201ee7c189ec80f3011403d8a030a2601e4359876f0c52011450187f500c202fc64d868280f7018418486b316d618a41c680450b623e0c03c90810b9a1f8c1cf808307aa415c00340798ade4682030c6b30ede18a45318683008a00644c8899513161fd44c98513089646842b7855280bf1a0c59e8ac080bb01644a940458c521dbc845404394be45aa020c043129a01044be80792cfa2542021c04512c201ec03f804312d1011603c8951008225f419b807912a2010472a897c8087114c9c240418086011402e805f00c201040fe96ef03fe1a444b889690fbe316c4b0845f0d1a01e44a88579019a58243b441ff8086011402e805f00c201040fe96ef0fbe07fa0fec07912a207f445489750c463472454c8a912f2017402f804300c2010402289551a761a5448d81c10f8a2b2a4aac1fd076d07fe0ff947083fb22a44bc806100be01740228041008607f43b492111aaa34ea0fec07912a207f44ae832f03761f747d98ce5130107f648d81c103fa25540ff87c5130a38944ac498594fa25d438c898494fb1bcc454897900f22544030805f00ba0114020807f008626142698d9f1a763b2c662498580f225440dd891b190246ac062820d14f922a6454895d195a26145ac87dd1cda26025acc9691152257403c89510d7607f44aa81ff18b6258425e8c0f07422564b74958f00f225442b78577129a111c0a78adc915325a403c89510d7601ec03f88a9110226043ee8c5b12c212f42bc8447266629942a286270c4a16bca668b590c1522a603c895112d22ec44c087dd18b625844548c330e61312e08f8b06986715e422383e91de522a64b4807912a20a8c5d889810fba30cc62d89610d76246c75591b9243e1edc72488a9189625963ea852903221972454d3472c3640144c2896506d222a2625cc4d259a312a619c07912a21aec391850d0f6d2ec603c89510d761c848a68e0d1612211a4b6cdcf0a8e112422090032525246e0fe895500f22544030805f00ba0114020804312da25c44b48c332dde1f7c62d896116564ba422f87d50c5218b4315891b12f245c43b28cfd235e26148e9856d1762256262dc5710ed130ce4b4896d12e201e44a88621165625842b884531f4d25b603c89511866257462d86c712d232b44c28dfb0fba1f7c4c0896d1cdb21cc64f4dfb83fe01e44a8958f28e215bc2bb85710d2225344b084bd12da36e60a791ff088e189c56e4cad83fa25540ff83ad2b61316e03c8951195a260462d87df12da1b040dd844707d2373c32f8da3818a151a62dc9790d2a316c4ae4cad92f21a544ae87dd18b5305e1518c16986732b46aa897903fe30ccac74d5583fe2a22694c6c103760b643eb8d0598624e7a656c07912a21f743ef898112da0e4c652c6c126ce06ec22380c50cbd316e0fe91c512a930ce4b4807912a20a8c2bb894d182f0cec74a4c0f83fe56c25c1c11b00b5246e0ff8a848ed307fcac741fd83fa07fc402868d00f2254418e81fd03fe563c3ef88e112d9114e2e785d31235087e18e86c111c107f63b4821f03fa258210fc56f00f2254418e920112d214a47368d1483ff01e44a8830512d207fc4ae8317061625344aa82b5043e15bc2b8896103f6345210fc1ff12ba0c2c4aa8b83130a0c5c4a68453043e25825c1c96900f601fc5c1952912c12f7e4108856970707fc4ae830b12aa0c5c4a6830500f2) (ReplayFast.packedGroup 6 0xac0148921005f1cac584872d15ea2122015c029124201444a0802b005e245418c830f1222485448c402f8aaa00bc48880291242013449a8393009203cc8cb9553071a57344a48925123a24644c38928805f00a449080511282013449a831112320e4c1c6402b805624c2016c0511282013449a8571008500ae0288941005224845738a85127900a602889410f8a00b4015802912320c2c01781ef125a04041748ca9073e1f0448e8f5d122202cc1548945071246cc8b2876311310aa602889410f8a00a448c830b125a00b401582e90f823d744888101075a252402689350cd60aa449e89250eca4642335c05112821f74017802912320c2c608402f80a2250401489190616245401789110f9a01444a0802912320c2c3e2802d00561f04174402f80a225040148919061600bc4a2892d009a24d402182a980a258ac4a0402f8552252400c892900a225040179197125a36d449242a9805224640288941005a00ac4b84043819a2492014c0511282010c3ec8029062a0c5c48a81fb122100a60268935008604bc0f08051128212f43ea866b12920f9c0168029105e15d44888b27127a0aa448a86a11a0d0aa635a803d06520aa2417c04300a2250428884bd0f8a42ea021c043105e2492021c66b1292246c0288941125a010c64189108087013449a857d1f9e47dc021491b80a2250402689350fbe369c498466b925a01444a0882f097a249402689350cd615dc80b89108cd719ac48a8029005622d47e88910916b01444a0882f097a24940269017126920be02889410f8a24b42b882c08cd7087c498805112821f7c026893503b61ad4291866b105e117422c88b5123624441948bad2bea18b4769491b924a01444a083171a2d22d6026904b126920be02689350d6a076c02889410d0e338434486290c561cec49c8821105e57ecb01482f80a225040268935006657d48b889111e6e24f2335c04d126a1ad40ed8b3508be2cac670882e8b17342c8b892f68aaf18840bc945b2d4257022aac04d0d6a24d2079c8752809033635a845f0b020332028c051124201348f3893480a30144492804d126a155c48c892d01e65d2c48842c1805600bc2aa8d870ba60b02079c029005605fc184857301e5155e02689350d620144492802900564ae4a7c8915122224b42b98fd085833cd44a44051809a24d47eb804d126a01441608929122e18a478842c180a221fc4908871129221f4496804d126a208c2e886b116ce2ff448c92bd116901462bd8051126225143f0804d126a0b04075893c85831e1402689350582248443c83f98d625cc46a38fe28583014449889450e061e143f0892d07ce222400c8e6f12510146028804d126a1a94310894e80a32464028804d126a19ec8cf82c120ca2522160c05106662484182802d00564162028c04d126a15fc848404d809a0fe43f9891906420134160892500a22d921fcc04d00a20b0449283f90aae24c434996cd1229155e1608925009a01445f043f98582249402680511876184c5f08930809b01444a0804d0fba1f7c4a28c9f126101364a087c500a20b04492858b12920fe42ab89111236013449c861b0cd625444aa89150676246402882c1124a00b401582e9055e191448e49558f8a1a6461d4951988a25365e98a5e8cd70b044928ebf122a0c3c335491b8aae24444a082c1124a248448d830506160c5448c8b411229246e2ab8911128232dc49882c1124a563c4aa94708aaf25042c5894907f2155c3e6cf5d125901363af804c8aaf039c1888317063224644908b5512290fe649e83f91222155c55643f98b162524160892507f224540c18315061e2484335cbc512310fe649e8695058224942c0858b129251c4182866b1232034c4b485290ace34541fc8a5e8cd7471475f8920809b3cac02688688c8b0df415b90e72afa297a2c5c7cd0cd6246432289110622162a322c66b1232162c185830f12423afc48a458b8c8a00b465b89310cd624643e2802b05d60eb42c5466b92360b04492866b01a625443ec852912d2245434c8c3d129a0c1417f8bc905822494294802d196213c427c8939160a4b124b4c3292401254633582c1124a1604545845708b602b44a68915065249749818d14929b246c33582c1124a30f418283151f924c0c490491b8cd60b04492856f123612f46ac844708ae357456e491b8f8a00b401789508cd7244433589150632155c61e466b9222155c5568cbf2b1e24f449883170b17258449045578aee24b2028c92d129a24c42c580510aae25041608925097a15e45328e431b9e24444a285772ed1162e335855712821f14016802f123624f44ba84470b1606d40de805112c20b0458e89248b1701442c5896892eb1ae449e49698aae25040288881128a1f74335897508764e7c16c830512d125d632f86630fae189c312873101560b7a4b0c32f1a521aec0dd858a8cd701442ab89410d1a1a5434c8691127a245449881bb065e34a42c5d2cd02eb1c8c74940518aae25044908961128a014448c830b196e24c40ba868d0d2a1a6449e89150e4206ec81d41759242155c4a0805112320c2c3e2802d005e25a43de866a80a325844a289210aae25041608925005a00a44ba8979122a1a6402888731a0e24f2028c55712c225144a6893111161c84028858b123901462ab888b129225044bc89150d32))))) (q (q (q (ReplayFast.packedGroup 6 0x37c2fd836906fa0b4417f8afe8bf72a1c6bf851f1582151c035862d1e8e02cc4a380df03e6065c0d0819d00322b842fd807509d6124c01f8b4b22020f8a560d26b0b7a16641c28ef71fb201aa2fdc9470bf52a1e15b851f150e1f6a545ca8b14ad165e2b78ebb0b2d2a1e54385cd0a3e18ac31284231582151c29f80b30ade2b745a08b0f079a4bf45ac4b0f8a3e108c2a380b3085a16ac31581f3056e251c005961b161e0204687803f063a2d2c10282fd069e0b625d8c2b707760df418d943915c20bec13b96be9683292452080191b96295a56ec625290e18ac00c93bf15ba0da41be8aff967a00844194add8846147c560853f0ade151c0598625290e18ac00c9425150e173400a93bf15ba2d041208ae1073e2bfc5b58a3d17be29125b5ccbf05292bfe00c942528152b762118ac10c4a18ac0f98429150e251c56e8ae115fe2d0685280191d392bfe28f85470166251c00c800b07c62c3c639919c95bb07cc00c8251049608b4005961b161e13e43d8864f09720f947938d6b1d2d2b063128a87002a0adc4a380190b5e49ac2de8599070a3bdc89e9627016609348d58ac1065e53ecb9d4a87856e251c5438b4115ba2bfa5a0c2b72b9e5c8c1c2800b2e0a202a57fc2b7003216bc9358385172e2b0418e88b09583521c5b58a55236e26ec7cc89a0950f0adc28f941f056e2b0428f85a515ba00642de85af15fe10bc3158b4100de2a1c5b5d487277e13fa5acd2792b752d063159487277e13fc59ed48714aa27f4598c9d314722c9e2578a4295ff0adc28f84290fb52b7628f8acb8c4a1f6a560c2b70a3e2b2a4a3c51f00e204944a3801515820adc1d4816f0b5a2b2e21687da8fcb147cb0d87e525752b064a3851f2df212d4317906d24d608d43f3825d224d2aa61e783a8953b1f5c22c8f5495172954ab991d4950f29548db953e928f049454395b500320b1487b83bf128e08d41c28060950f251c162851f02de05b4adc8a8b20d9251e28f82c500e62aa40b7812506ce59048e943df9dce29220d9c51f07be06cc4a38a86951704941b090f7095a085c5de805a928f251cad68ac92b0255a24a3c01507be06cc0928071056e0ea21efc12500e2147cb7483df24d656d4836816f128e151c54384a9096a016c1208149224d2a1eb7495a923a5251e28f84412b524d6a1efc1250a3e0f7c22082c52b52434487b43df824a562400c8129024a147c1cf816f079e0f7c5838a871c8a1a9435b93b9128e545c32b41b3824a05bcada851f151606cc54381f302de0494ada8a8b0c3a06ce092816f2b6a05ac28f95e521a21104ad682c50366027a545c12502de2c1cada851f0a7a3774543c0732dfa5dc43128aa894fb1fac79d82fe94cf08f4b1c4a63a6ee46a411a8127227921b643d83c710d9261e5158a0d2a1a173c00c8a1c80532834480899f1dba00a48c749858a3e2bfa4c0c1cd089e2efa4bec9f32436288a4bcca13256627ba4bad3df145925c651a887d147102f6031889e808302fc18682ea805300a402080bc87eb01041fa436b80520daa219c041005210ca145c02900820a2a4aac041005251aa1bcc04106f1043e0148041021d2546014804122490dee020837a929f00a47ed401d8052010400e470780821c1a227c041089d0ed60208029076925260148f7e912700a444949458052010454e48ab805201044554063808200a4031489b8052010444d40478082011a450c0411141227e020889e928316fc58b8b31214124f618689b3136209a44db493993e23b444f6493586fa4762498c56f238e3b72496c9fd1376331c51c4929832e064c9118aa6924b102c7e6492392c6131c553492182ce404a488c2ff12220bea48ec2ff22f20bea03dc07b131d246e7788a0b14ce28a248cc169269924565918e1112230f6406f48b59d6e279a454d3dd05f520be363848e903f1bc42789244902b1ad431491868f9b18ac31691ae8e5b35d42e888148057390c01543418682509a335c699147d010e43d91bd00851606af58568820b02940fa81048aab160484f845f124615a431681f480570144015453790f60064198837d056e2d741e085371d3206040958011014a0b6a29bc37d25f113063fb880109ca26dc88f8a3480571fdc05983310b0e013462182a9259a110c2a2812f25ea521c01582e98fee563c60a938e8077130401d42c18b0e0aa602693bc80a300b49de8051061e271c1b4837d07260e3c4e987dd1dca49f44e240f3881a0da41ca402da73e1f642c3802c80a3161c015804da73e1f64016c0b3241d00ae75f83310b0e02ccaa993bd1886269c1b492cd1376207c22187dd1c361522014c051128200a4490802d005624641878311122a3afc488402b81e600b41828051128200ac4a287dd005224840268935116a244418c891500922a1c23b89312eee24f2079c051128203cc454892481e724b4014892100a225042bb8e43122100b649680f3122a01444a0802b128a1f74ac78577005a2442079c2a900a2250401589450fba1a7c49880f3206a24b2154c051128200ac7e68944820306f429b866080873124005402b809a24d401583b7125a00ac02889410f8a013449a80431252147c99e80f30ade0b02021c02b0e4224f438b8939005224840218875129201444a0892d0f8a39fa079c051128212f4492804d126a188435393328087) (ReplayFast.packedGroup 6 0x1852486c04909c923e61c48fe1285a4c241dd9439153243bc8c991b28da719341c482b70fbe28142fd80f50b1a1fdc24d86d311f22fe4511890d132e3e0c4e4895f17720f4404082fd06060c747398277025e3a1c57581e6921b0e2442482b7016650f4b1a9165025e22648d9913d10c22cec5828e3c91f31b4c1c488490fee213c44546d38712212415b87df140a16343df87290e4e2c444398711169a1e8c3d28cdd016a28ec52e85f319021b4c4cb897d13920c748ef88991a42065c40584fb1c6e112c67a8a308da71f7ca1e9635172e34843ea868527dd19363fb88f917f22ccc2fd80f50da62a0c67b84d30c9a02cc391464d8fbe2d2c3268a228da71f7c3fb88f917f22ccc07a887314462974326c7df146a27cc502858d0f7219344cb949b062e1b4a326c7f72c6a00b430081fb0c992426016943c91f31f7c2fd88f913be1ee43dd885712d65264a1689c891f31f7c3dc80b515322c447fd48bf8fbe28ec51987b91ff11e1e3ef93f48ceb03d43ef89df0f7200344f945fb81ea16343ef8b170bf6436c7cf45fb8fbe212c1c989f3162e2f6407a87f70f7217ec276949917f2335c5118a3521b6281433a8a5d0c021b4a391c5870a911b4e3fb8d87100a02dc530904b09c919d63ef8a230fee126c49896350886265c26b817f1d0917ee3ef884b072627cc5ec89df0f72512407a858d0fbe212c1c989f306d22c5c66b8a23146a17ec3ec812f0a3a2974300864f03f6526c18e81d31221193e3fb864d89ca2012300c7d9062e0c544cb81fb136117ee22187df0a8e02cc660899689bb18c437741019b2a3edc4378303063a19f40f340f58fbe126c3e087bb020203d426e80190a3e16fcae685ab06d204342fd8a3b17b20e4c4ef9499069117ee2df8475962e112423a44dd81ea04043ef849b142a137423acf851b9e151c05a80c523e219840de81b500b601ac26b847512ad137608080f50fbe28546e78f3c81eb04043ef80f5142a09966e78f851ee9056623886590a8d03d63ee87f70936147c2df85a50b5603d45b695d30e4204f43278e150c9a110499f40f58a3e126c2df85ab0b4a173400c87df0f7228ec07a8ae5162227cc08f8c2b13bd03d63ef80191476126c2df851f0b4a17343dc8a3501ea1c74b6c40f58fbe35cc00c8a3b0a3e126c2df85ab0b4a17343fb888b01ea096c02d8db7023e50b486289de81eb16fc3fb80f5016a3a6c8a98439273d04063ee8a1f093604040ac87dd0fbe28e4ae98a4b00321f043dd8265248e1b4c3988723016a3a6c2208659273e320416f89e906d20d1a132c7f7003219d4a7241b38fae03142fe41598202147c00c87dd0fbe28e43fb81b304ca49ac0ac93a5037a17ecb4a81f30c4a189c33185ad2a225a4a132d37f036704042e681598fee0064a7287b90f76215a080c7f7003253943ee87df14720e7c26e8159020206cca6294d906363dec13285bd24d606f49e242658a3e0994a6d8fb684cb37748f841b38a3e00e40d98f970c46029c47b800a82030e7c28f81010b4a49ac0de9577018a5a52080c39f298a536418d851f0b4a3d9c9358fb7020105663ee87f70032539426e815904c9137615b82b529b1099600c87dd0fbe28e4ae98a4b0fee53941328731248e2432132c057016a3a6c2208659273e320413241598fee0064a7287dd0fbe28e42e6815900ae170405a8e9b18961964132d473298905662e6839f0fee0064a72851f0fba1f7c51c87310b4a16b48ca952724d622149d2934304ae094472b8ae10826531201dc695007620843a287eb09ba214a01dc7dd10421a543a287eb02b233b49ea88310f0e180401d41598d2a099441087450fd622fc42987eb00c60564a76426590421d143f58265279923d60938df08bf71884b4a43df81ae0f7a260c6250c4e0292238d297016a25b21fec2bd1552002a139c1bb063a05d48d54223921223d43a788f880732a1c15b851f0032173456085fb26b6049c01c91a906fa0d54224822304e637ac1a782b7032e0c0c17d878325de15740404273a90e0da49df8273034618b457f4273a8f2521c0d682d50a862a2c2b78a6b2b1d088e2fd8a8715824d6c09382b70a3e4e2201cc273150e17ec560935b024e047c01c955f15c100e654385fb15824d6c093847115ba00e418e803f0032020411182b70a3e4c3c1e695d109ea13ac3ed888719c6065c0f982df175e14ec40b4273950e17ec560935b024e147c785422387760c6c739830080732a1c2fd8ac126b6049c15b851f159a00e2078c1ad220100e601c8a870bf62b049ad812708e20adc4a3851f003207cc3ed96e91e160684a438305065e2b841de83fd07fe002c75689310982523a01cca870bf62b049ad812708e22b7400c94210b9a0adc4a3851f161e01d411b8ae11ffe019413987db2dd23c2c0cb862d290e2cf4182834305be07cc11180a1007203c45a08b4b177a1a449f84bbd933215d45034b4b932e15d45024b41803256ba078d67b133e28344e880bf01e12c3e15b851f0032590494e4add856e0064aa980b3172e0b7c74e8193253911c65438ac10a3e4c64b0d8a870bf62b049ad8127046e2b8413983bd0bca251c03282b710160adc28f87db1e16065c316834305be07cc111853b08e237322fdca87158242946bf851f150e2b042a380c5290e01ac316819d016600649df82b7128e)) (q (ReplayFast.packedGroup 6 0x1a3452ec7e113921f043dd87e106660ce44cb89f311c228145af887714761474182857b075a4072470ca2312fa3e0c0948019142919263469092876f521c346829882171a3452e872d018e23844dc8a5d0d1a111c33a810b016a03145e38731149e1a5c6d38a408217031c470868d0c92161c4cf8a2b0af2261c2b784470cea29742a385af15520edc32d8a410c461a5c5248a4f0c1205fc4fd810b1b965392554c5af018e28ac8ca94a71a2227ea545c4470cea151c81d919505bd29763468a5d150f161c3244a8181660cd40dd8fb294bb031c47089d1133e031c34687bf0c9215e42b78a0d1227261c56d4911a22e279a47cc99d1416548c50d476d9332285c7c189ca81ff03fc01f429b8d1a031c24d8a5511f2290c14d8911122626ec34b8a51088e37845168a5d0a3e29948ff85450b5e1894313808f0b5a02942e6803f10761db424c4a5d888e41e452580c714aa28b46818a591486476c50f49138d1a204c521829b01ee3fac73e88f1088e0fa429f8ef3042a1d0c00c85ca842b111c26a84cd042a40ea488c0c70b0a295214dca390d1e1a4cac6829b137523e60638a5511f2161434691a117ba204c8558339066623c4ac648f9818e238452a48f195aa2a02470c68d117f161432448b38376468419b8d9f0a763eca451c51d01660c7c2be8b768f531aec396c31d11c119567ad93c482170ad418d8f7b0e621e346c894a725ea042c966812f0a8e32cc26694ab03cd042e2248441259a016c9cf96f681eb0f5c48940c782161f743ef80c71472111c51680f50c921a3432a86c10da602cc02682df232a1522369c9a10aee56ea324c4470cea151406291fe81eb031c3ee810b0fbe28e422380f50b1a15bc2bc8587216e1924698821f137656ec34686a10cea29442a380b50e6119d63ea8c1b025d192607a858d018e1f742bc90b7141e161c08585af0a72465432487dd145a20ec6ad4649818e529c6984615a26a274a26fc0b5018a508c02d43f38faa29d4097410b8fba031c3ef8a39076e290c0b989bb0d32111c085805909be06d458e8a0f07e602cc4d085752b750fce3ee87df147205cc22384df036a04bc1db8a4313761a641f9854489bf1f743ef8a39076e290c0b989bb0d32111c330903b018a4d5c32483051845042e3ee87df018e28e4223810b09be19842fdc7d7018a0b7a26fc7dd0fbe28e41db8a4302e626ec34c8447037a06d402d812f1de60fce2b785872b75042e3ee80c70fbe28e40b989bb088e46a4966810b0d724da481d87d5018a48f42a3417383761b0481d410b818e1f743ef8a39076e290c52892cd13fa46a44f4893713a64b344fe828d062a46a41b4934107e60e7c0b9883b1c6a02cc2c3831f1ad2042a063c0c708eb126c09941cb9b9e072a20dc58d0f721eec2e8872d10a504ce6e78c9f08ea373c41f8132839704cc42641598d7240ea0abc7bf09be37d2099cb6d1f0a02d40ac40c78bf61efc3ef86d3140a1ee40998a5d01ea16347cf85510a9e106c26f86150166039c51188b313e62bd412385c7200617242d7849b0f761644086808b1dee277c64280c7093a28cc0168a99155650f45cb87a8818f055c478810f2dde227c45180c70616072c71245fb8fbe1b4c07a858d1f3e17ec4598675147518563ef8133116627cc36980f50b1a3e7c2d78614916704cc3ef86d314ba03d45028a230b8e1fdc5738a351166265c7c188f9139122ce57381330fbe1b4c07a858d1f3e171c8018af50936554c05993bd06621f5c91c82e1108e52e443a88be8da704cc2e385fb0da6390c3ef8a350fee265c77e88b311f30ad403789b109ca32e2459c997146a1fdc4e48311100a29842728ba5166a01bc3c3c16d012d1b4e3ef85fb146a14740998af50b8e400c2e485af01ea16343fb89f304921734758837b0da61e1c059915f0afa15942b3841d03ea4e7caed47878fbe27cc4d88315146a1fdc1bd864c8da71f7c8cb89971dfa48d2124c7df13e6288c2c687f70cea2fe4369824886f70dec27246d38a3a02cc8af8455005a10e403891e919de0b7c0968197163119d63ef8a350fee1ee44278ced1116106451945fb8fbe04cc2e390030b5e03d42c6934b14763ac457385fa8c2b092451145fb8fbe288c07a87bf0f721e1c15b88b28493265c77e8d10826703d42c685fb0c2a04cc57387df16663ac43ef8b33147628d43dc8249139250b405a891084931f7c5998a3b0f721eec42b87df166628ec28e839f0766277c15b8b812bba15e448141338fbe18549a789970bf627cc36989c90266436c1248a231dfa19d41cf8e2b23660adc1288cef0dba1cca33ac7df146a0c5c3fb913b136220141bdc68d14c24d4c22f877b250909263ef89f30da6272447c87bb17fa28ea099c7df0da6272430a934f132e27cc18b85fb11e203d43ee8b110e224d2c0998a33144628ec24e817f0cea0eb41a283ef07e209241bd46d38c2a152c2fd86d3162202d42bc90608da71f7c4f990db0da61fdc4458cf692232a64b6c46d38a3a4d3c3fb934b21b61b4c67b8a5f0bde218c97e91f72b9200fc365857918de150c40b806b0ac6048a47cc7df13e618542e686d38fbe4d3c4cb831714463bf40bf85790fbe4d3c4cb851d0a86159c0508fde8c9b3bf4402461581ea16343ef8f9f0fbe28142fd80f50b1a193415b83890da64ef4511899711f2) (q (ReplayFast.packedGroup 6 0x126c09987bf0f760984086834905be50f48ef884b2b9a14ce2d7859114390d2606389d107421f043dd83690691098606387d5130e2834316862b00d61f5c3df87b9013e02dc13090030b8e24c42a84261816e1ee46a183051951038e06389d113f62834314862d0c5601ac3eb87d5133e098404f80e302d6474c4884261818e27ec316862b00d609844f38389023645946a18343036e2bd402d924d10950986063826085df14c4316862b00d618a43eb87d50cea106c0a1862d0c5601ac3eb87d50b8e16fc2e48af52006495c6a182df049a06dc299834301b2027c2a9812d2366202c4af82ef08ce553444545538c5a18ac06c87d70faa059c0b483030cfe15b2299c62b0c5a1f540fa90148837031c515849b02660e4c5739153285a310c19781bf1132477c92b95cd16420ffc50e8a572366106a298c6750a62154c29982b9093604cc3d58ad5162e01248ef4ad58cea1eac29885530a660b3416385c91d4a05e23d5c6750a621f642a98533059a0b1c9cf82b709361eac57a81b702f11eae80181330a8e2c5c67b841d24721a0c02d8b4d1e1e39d44454553a73e1f6424d843d2f0d14ce298939f230a19d4801853305c214c406381c10aa627ec19781788aa70c1415a89d1056e388c4f34533818e14c415a89d1056e279c9cf849b0166267c2a98a0d0a665a7a2a9c46508723b7a299c531273e1f6433a849b02f2012458b853d2f0d14c633a80c70fb604bc28f851d15ba14c480182df252e14cca1f805b04a2068c0ea81e115da2ccc56a453195ba14c406387db0a3a283428f812f0cea1f043dc85c70aa607040ea819903c226e4a3389d113ce2b942a480b30f552b9606389d10f7214bc8a982dd13f60c14712455380b21f6c0978add245614c428e851f018e126c33a81a315ca1c742a982430a5e4592572c8d10b8e4aa44258bd907264a94555888a8aa7171c2a480b30d0e112c02c8a0d0f7e1ee438e84cf048612641c4803f29f628ac76e855295bb14c43ed812f0cea06b40c881b10d0e2bd456e8549016602d416a803f00b650fc267849895bb112c063851d141a1efc3dc8adc8a63031c3ed849b0cea04cc51b8005086214c457281a508862c5c379863e95cb14d433a88cf05bd19d6a43862115ca1f6c223867495cb031c310849b0f7e1ee43ec939f12ae11042328a0d0896197c16382cd16ee2b762b789870a9d2b564e88a0d277a267c76e80bf231d2b3657a88412bb5042e2fe8af4800b001423a810a89cb4ffcb12437b88820bce09781a8830f17d40058aef10d50016085868d018e061c0028a0d05e6295c00c934b143a293c53084e506f647bc4e8890d1553031c506899f12e33e0c515490d81660cd42c3803d2c6a49a4083437b8b8e400c515838d06f62744426cf83133d0bce0858187018e001451b849b0f720bcc4fd884d137213943498a4f1482234448685af0b7e2bd44c389712c2a031c50e900309361efc3dd941b1fb23bdc097806b12fb18acbc34971800a031c0858187121a261c1798a2b109a1394527849b146e26e446890030d1a1a4c520817913f628343dd8bed113244dc4f38be323652436085849b018e061c42684e5149e28dc4dc88d120061a4c52082f313f61a343dc890d02f21ca458880b505be06fc690862d169a1a12486d5cd17b22874485d3c7145523462e38727088657fa426c0c70216061c1798005109a0e244f380c711a124263ec81fa91a327ec1d38a0d0f762e2c515484d818e042c0c382f313f60014506884d06f6031c506810b133e031c24d88d11456486c4e882b5063a539c16d8af5016a14ec58895ff00b523464688a2b243627440fec2b5063a539c0fe48d18e522c4457a80b50a8604bc0d69296909b061c4fd868d0f8229841c689d106f635944cf437b81662422179c10b030e031c002837b05e628721bdc393030e57345728a4f121a2982179c1870726283451b868d0b1a177417989b909ca1a4c5278a4102f24ef44cf8881072628343df8edd15b62744a16831b016a2c444268af505422b12179c1870726213c506868d1d7e267c179888114c23b741c6918f017e2742179c187280a2b9c53040058216061c0638005149e4d2c5fc8a370d1a15e41bd89b90d2629045d2845f166a05b48b88ebd2322273401f8a8315ce0bcc1a1437b8216031c527837b1505192651585cd0ba233ac50e437b818e293c28e8579057602d4588837b21b62c5a1bdc0c7232e267c527888113f64d2c28e87c10f762bd442081b729f62744ab9830920390aee2a1854515ea210421c81b72525001628e81870d1a1e142728c6106f629842bc8ba5166a05b475e9477102a1f5c2a18545241200142e3806f1115061e416868d10fa02545b1800705762d7c8008c0b10e2061c09495f7074e0edc4b88a2311a226c21dbc3b70d3a3b521dbc9b70d2628fa15dc585076e1a345b1887d0f7e3fbc4098b4717ba04a419c81870c920aec86f8ef08c9326ac34e8a0a857719245148cd90ae60aea324c69d2186486c4d243b78d1a2d8c4168971140a16147f78813168e2f7451d833921be0a6e4be89c882171a3414d87e10216521c1db89c90c920cdc5a38b671cd615bcabf89970fc2288ca4387bf11c2486448546498fc20edc4e49487136219241998339132e2aa451a8697146257dc560c8e12afd2aa6a438649076e) (ReplayFast.packedGroup 6 0x14bc2a380b3133e42947c18a0c8a5f031c51589d10a3a283429780b3109914be06383f30fb20b7c1b486f314aa1eec41b4479818e126c0998a550072000c52087bb056a3e2c23c8783088e17ec1f986f30a5e3c1c16f452f87e61bcc28e8edd018e261c50680050f7e02d429787311fe2293c524873d1bea112c10f803f207212422fdc261088e17ec2a34479836a04bc23c81b5025e098442d854688f319446ca4261893604cc0638039088e098423c8783133e0ad484d85af145607cc2e584d507e619843318627018a4d5c9488d91063615bc4fd817f163a23d64c3860890b704bc2fdc0c51b2911e60da81bd0376111c06380031482126c3df8b1d141a261c23c80b300d63b74888895688f306f406381bb036a111c58e8987141a28ac13082b50b5e031c09785450ade00e450e80031482126c3df87bb08f202dc5f5844b12ae506c04f4479818e00e450e87b91b0d0986223849b0266031c01c8a1d000629044e8826108f206f40da8b1d025e28ac50685e70a8a161c42645e7818e283424d87bf016601ac4cf8edd12ae02fc225910288f3031c52082611372072400287b908f202d406286611fe21cc47534479818e126c2f386610cbe465416f87d9273e11e42a245e78b5e29543dd87d70c460b7c5458a4906d21ae452786f7106d098636081730376197c8ca85fa83e701646d641b3816e32a201cc00303e60984a4380390b8249ac2de81bd0aa2179c3989195036630fc88d95268bcf06f481d4551aba6415201cc261290e031c00c8a57000607cc28f8a41093616942e680392ac2153e31195d32a3100e628f85a521f600e41a4c623288d0986063801914ae147c001849b0f721eec2df85a50b9a09845ec90fb15322c447b94261818e126c28f85bf0b4a173400c8a570f72279c130884b07265242130c51f0b7e126c06385a50b9a006452b800314821ee43dd82610e222f3a130c0c70a3e16fc24d85a50b9a006452b80032ac22902071c64910a5000e13086b1000502e637984dd27e5000e0718579018e179c4cf890101c615bc3328a0d069204bc0c689870f7e1ee42a8854f0172000a338c1ad205d0d26071849b069214ec5ed87db2f0e4e7a1a4c0c70936244409985e70ce20ad4a1687db13f618b431583490d6a0982338c0c7141a179c48880e304c2121471689708bcf161c07145318726216a098c2b5172d038e098804d01c5106e19a918281c72b5409885e7238e171c80182610a62106c9de87db1b82038a2f3c2610a622b5424d81330262031c05980050faa1f6409781fb254226e457a85490d5a110c527900300b62c5cae082df1e1e1bcc4fd81930bce1bc220dc0b3056a2b745cb41318a6209840638131141a1474338856908360ad466d87da8ce319c4a04441b95aa098424d81330a62031c0988a0d0a3a34fc5d28b350d6a05b491280971d9e1f6c1a18629083504c6298854b1dba04c42a58ad50a6209840638921056e0e24489942f11ea463c452c3d1114a2ee2489c0c70a6227442a5899f0f7e244a4b8c0c713a228744cf80c712e12486063853109362b541188a1d02621ee46c38a2a88df04bc0358542846316fc5be41318a96031c298899f09362b540998261016e02fc4e882b5285e412c18182ff063627ec1188a8308de059c09893d7214111be09989210faa04bc0d182d3059e06c457a962d1096152442484d308de1ccc993888a92431f6c316862b0aa701ac04f413182ce2484096813100ae154a541c0c70a6226e415a849b15aa04cc51b82610712584c89e83d1079e295c47a8a83149e16a45248acd8c5219d2541d0ef150658b42e385c9159a04ac2a948f58a3e16fcaa38deb15d618b431588f48463031c298831b13f626e424d8ad5026628dc130889904f22b941c4916507a202d452b823115ea58b4a818a4f0b522922118c38904a208c4a1f806b0c5637aa572c13311320ad457282df016a2bbc02d8251287e2bac3ed862d04892bbe02c85c72a06090a572c2d115bb400c2e392a695ab14c4488c2610d4e521a33fc0b30cfe31ea406c0b31b4e0c7c33fd2f5025d14c6358826184c214c433f891110262f748d0833306722b544068add2bee05e485f87db003218a4b874addabee2b063f089c91582265a406c51f0a3a55fc40690be95ab0ce41998bdd14ba23c2488c58504c120363f0899711c2272233fc8bf04c119d63b886f08a67212c12f8af48a630984a56826116c614cc298887d09361ee43dd867f0b0a57dc0bc8fef0cea1f6c0948f310c5255d23d5ccd9141519d604a85bf122e169433a86291e46315233fd1e504c119d62df8dee8a6714c423a826123ca0552298c2610f721eec3ea812f0a6207842c286851fde1cec094909710a514c613085850a3e09843dc8fef101a04a484b887f012a3e4a145c28b0f110bbe28e933284c319d429887d70c5a18ac314806b08360bbc06385310c5a18ac03587d7093619d409989fb01c6098429983498692154e4cf806b20060b7c0df96830b5e28ac4c38edd1a210d263ea85c7069114ce33a85310c5a18ac03587d5205e0e340db900315ea0d26221854684c318ac31687d7063e57d496889cc81c7031c4fd862d0c5601ac3eb849b02661efc3dd80e3130e09844f3838922ca50f444c91df06ca384c425810d0a650986063898713a218b4315806b0fae)))) (q (q (ReplayFast.packedGroup 6 0x25446392a91a7a2ea400386f3259625bc4248af5048e06e409c81c58f7254c20dcc7bd138227d489a89a8827306e409c8a312daa28f209cc1391466392c4da4139800a128424f849d19f623644c489a502fe04e20dcca1714325acc4d64133804a21f4099857b118e025448b8003000a04a43dc92dd000e15ec06b87bd0cce112c6d085cd2a2905ee2c28c7d005a3c6a099c025122e04ca07fc447127e41fc35e902b0a920fa407f41339e62000c43e81290f763d4a087c8711f7903569b0887110fa061c77780d4805f21d40178b20821702b418140398d82172401c40c78d82429c619803996da06e2012c0c70072287409994870216293c9a58a571456174457389fb0f7200941c49614804b031c01c8a1d0266521c0858a4f2696295c5158ae7004a043c0bd831d2b260b6c57a80b51622212a0bdc0c713f620fc52b410f943a17443dc82b7056a3e4a085c0250266521c0638039143a126c3c2810b1456043c954817b133e071457a88412b2627447c18a0d15ea06dc954884101c6171c2bc89110576143c29e826129ce33bc145806b034214cc10d821909310a2e2bc842918de08747894261a73e115c76f41c5818e04cca43810b021e2c844fd8a2b02f6267c0bf849b162e110c86d84d7130e3b74742417b8266521c08792a9004a24340adc0b315ea210420d410f821600940999487021e0cbc014cb3310ea00a2087c0250266521c08780b3066a48e40abcaf51219043e06389fb145600940999487007228740018a41120200144cf817f021e172457a91951532091c0db959304a229244e894670942127c24e83091f06279c09cc3a102f60db41f7410f818e27ec515899f02fe00940999487007228740018a41120200140ad843908864e7c80181570a9614742bc8cef0a86028405a806b1532016c0c6819703422924123959328ce128424f849d13a2279c087817b0b660db409c417b914222ec228924082af031c4cf89fb145628344c38edd1552274418e815705b5056e063899f13f628ac8528a0d130e3b7455489d102ae19c4097854682af1bcc05a8a99018e2904524873d093a00140ab89010f7205ec0ad828a8217031c0018a4114ae1d1401c8a1d0f721eec6d28a2a80534a0ca204025838a031c08589fb137204cca4380292696293c146802501c6000c520800509362c5c379878901c62c5c80187d50e761cf452486f11532226494b41c5818e04cca4380292696293c01287d50006290424d81c50e761cf4524871d0dd10716063810b13f626e4099948700524d2c527828d000a3a2c06389b90266521c014934b149e0094071810b13f6110c146800509361e3c26b4029818e042c4fd8a570266521c014838913ce0e9c012851d0f765482014c0c714ae042c4fd8133290e0094071851d025e06343ec89b9146e00e450e80031482001442586f3038e44cc52787111456292442684a1093e00a2085c133290e009407180c70a3a283401c8a1d000629045738a4f166611cc52b40e3a54604ba012c0c7137204cca438003148209843eb802515ce0e4c9de8a4f0216038c52b887516423ed4a20831b290a2742071c0c7290e2b9c52780031482126c3dc87bb0e8a038a085c0c70266521c0128ae7149e0e4c13089b91666212c52b847913a21e440cb91de804b031c4dc8133290e000c52089fb021617ec52b885b10961bcc0e28a4f0e8a00920e2c133290e216c42581c5162223d605a814290b7031c52b89fb0266521c01c8a1d0f720e2448545fb818e04cca43934b149e042c4fd8261137228dc0018a41145617ec83387d71372521c839862f00d63b3c18f899f10b60da47e3485b9096477c16f45fb8216031c13087d7137204cc0018a410bf61cf4b1a8a49068618c43178c688217031c4fd82610fae26e4099948700062904002849b0f7a171c57a900310b64d2c527810b13a22bb444c825b226a1cec39e86ed1491042e0638133290e28ac2e390030b5e09843eb800309362e5c4cf817f122623d4a4385c720061f5c5cb803f269615e40854913a90e171c80187d7172e00fc9a5856f1dba042e085853d22a224462f7935e8217171c8018af50fae0b7c92b810b0a8a06c444c843901b218cc2b3885f0dd9216e0638133290e28ac2e390030b5e27ec13087d7007228740018a410936295c324884d133e05fc304856f1dba45844e893870fae41cc317806b01b24ca404f856708b605a42fc484d972e20fe8b089d084c3365413041c5818e27ec52b8039143a28342ee8133146e521c0018a411262055c0e3883f038a2134388963514921284014484d8266521c0638a570f762f64b2889e6907f031c099948700062904002849b19622924468960a84c3031c0999487007228744e88261149e4d2c573943284c304cca43826115ea031c0018a411372274424d847914ae2ccc2fd873b0e7a292420c86e9107e2a64b1a80b506863c222fdc0c713a2000c52080050bcf1ef489a4479818e000c52081c9026638fc51b4261818e27444dc8133290e11e44fd8ae704c111e60638133290e27445158039143a458452b934b04c3031c0018a410392001424d87bd0f7244d4753873b127504ce063847913a209840018a41026606d40978447214a179c2a34133888e04ca297c51d214504ce01c80c7093604cc52a8f8b145611e44e88261143a) (ReplayFast.packedGroup 6 0x1fdc6ff47b987a221a427c95e7298e05b40b48f588a9f3514603854e8f1f188c35285fb8bf6362a338c3db1e2e0f1c7b745fba04645b22f3c0d7158d153e7998867026621aa246cedf05890f2e15b9138879301d403885f481bb21d442388490a9e21d406e83c92ede212442384d50e66095c802887522fa0f2c1e4934d10d20f1c00c8a1d141a144c4c39283133e3b743fd43c9976a0f221e5cbb724a60f2658f886a81bb21d494188751092211cbb785e7078e274400c8a1d133e03744c38a0d1dba359a06ec875108e2124bb7854f0bce0f2c1e383c924a6317428e856d012e03742468cd08bcf21d4a5e8a49149e290439e861b06360cbc4e8941d1371153e2e48b6c8a6b131c90388688a6729547c5858e89d30ecc240449d9f3611240374481861a3872228d027174a2cd4356876722b90fb61c981ca8517563409c8e3b0fc22eea118c9930b9e26520e2ca2d0fc2288a09cc9c90fc2274a099c1390eea03d205cc2bf123900961b382770751001605680d92361000e0e282310266009400185850516274c95c803f000a301422386bd064e126415d84fd0a3a46646ae85af211a28b441d8df2800b00940e281330516274c95c823100060c8415a8005025e500c8d88ecf229619b424e842308a1001601281c502660a2c4e9858517ba1b0c5d482b506424ae41188003000a3844591816b01be14743368f0b1c625c3c48888a8800b04cc01281c50516274c2c28bdd0d8656345d482b506424ae44dd80031486001424d8191033a066466194630fb602e40a4851f0a3a287cabf8473025221e44fe828d0f121cec06b8b0527610a2e0128585038a08c409980030fc211e44e4899723ca2ea45ee828b0d865634240849d025e13a45918b7503220e7c661836907f627cc8ee83ec89d3000c0128231093604cc0e284790fc227248f28481093a1484097858517ba1b0c01f82b506420f8400287b901be01cc0b5846905f607040c8819918ea14d424884e909ba133c8d244e994661f44713449d856a0c843ed952d26721274250c06b24fe47d224ec0df033a4372240c58517ba1b0c5d482b5064247943f087b90a3a19b43ed952d0fa24ce405a84810872110c9c8863300b63c2c9ed819d070a38444f18863025112068f2851d2a5a11468cc80db016a0ad428e87db23ca00fc2c28ba9064249dc22885cb03e6133458e84911e1606749d9845b24764fec6b744518b0a2f743618ba9003256642de8889071e4f6c9e2908d28ae094ca0b95868577111c24a849909d22ad481591fe838b009423c8025026607148f2828b93761f844d841c5826600940e2828b08a21f84b2282bb13e51146b2289fc8517071411881ef02660094001849b0f821ee4228828b134227f4521830d0392120464b8a0e89030b8c3dd851d0af60f6c09492550902243c98694d8851711440e2802500061f8414589f308fb188c0548ab085171f8422881ef05c608c409980250006126c3dd828b0a3a15ec1ed812908fa12049e7890f07664c3400344818c4602a437487db09024ee404b84f70ad111f62bd851d07c2188c05491ed0fd235ec02a920a851711441188133004a000c24d847d13320f84503862301521bbc512828b0a9e3e0c50b447d82660094001975b10f211e43f08f272d7a55fa228c02501ae00143de9135004a04cc001847907c107160998025000600140e2845101ae11f45218a3d23c228fa23ec005038a114401280d70bcd11e635e88be88eb1ef489a83e088a308c41718f030266009400184511a060f840e487c1181204a2228c02505771adc45f41c5804a000c0e282bb0c4602a435b8bc68577071411882e31e0604cc01280030f820f840e48e1d18120e7c5748128838b08c409980250006001424d87bd057656340e283e108a2260c37644518b0a07bc37984511472392c39d86f10faa1f5c317863100d6477c16f91950a8511461f381ef0fc2265c61488e1000e55fc9658b1287c328c43f08a42838b04cc15d8025038a07bc44c958d051a1f5c317863100d60b7c76783691296001c2c292ee838b04cc01283e703de0b8c001828b000e0714a4f42bb804a04cc001800509361ef431180a90dd21bbc39d81c5226a290a0e2c3e703de0b8c145800718520712145c2b7047a500a118c133004a000c002909d0461098607a886110c613ea118d67d067208c4b39958c84630ce42c48bff016629dc3de8785005a441c16e8ecf04b20644118854926fa24a413080d710f248ec6538e3b0fc228c44e49135136109863c28129111238c41be953f0fc25512118c3391cd6110c2448c2e826700940bd80250266456423a887d0006126c1188a2913f2025420c800710e204a41d382610e760aec3dc8de505164b1433642bb90fa1eec8008b8b14150a2e3dc8de50cda3844591812f0a3a45e2130c025026621f4118841910e204a404a800722b24dcc4fc4231804a04cc23a800304620e7c8ac80950832001c43881291e7e543ca4c90311c2108c6012813322b2000c24d87b90f7610644388129173a0254003887d0f721eec4fa8a25260200342bd8231142d086e3ea8fec82734ee41f041338436000c0128133027203549b08871012a2f04a1d421b804a11f409942198dea27ca0dcc8471ee2211209cc133004a21c423a8003200221f45b283050af6152c48b80d7000a)) (q (ReplayFast.packedGroup 6 0x37ac40988a9033a02e2454c51f0b9a22a458385ad2b6a131c29c8ef691530af404081270c5646c242ec187105a0064444812910ba4e8c44bc6ab01d703ac766485d803204a449c88eb075a061c416888910ba2de435b485d928e1734964876100b257c4531485b926e4e8a075c67b14ba03aa426ca25038a281a41fc9af038a26aa41cd5331f3d061e0c38b2e8d6f289c50481c58ba6173c0948019058d061e0e281870d861ada3c7c51f1b022fca35bc1290ba620b42a786b11d2d153e4168742830f071441685cd00320b1c40e85cf0b62061c35b8c072afe13fa0c3c939038a061c0038019058e16c42e785cd0f5637a437b870314123e7c3c786bf109e1a344d594a90a9e503ca4a418780320b1c2e785cd18ca281c43588671a8a0f5439d89c3030e1dac3ba87ab14121bdc30d868d105a44d473789ab0d7e55fa0e2c1c50d8620b435888390e863c9a41cca030d6228943f8868d0b9a21ac4338d4507aa061c3ba86c928e9071649c85cd000e071479880c30d561a949d08833aa6a288a0e2c939000e20cc0e28a249067006434685cd0d561acc3528a29135e3e7c1468cd51b650716416883308f20712419c939106628a433289390b9a48c4513854f11d624dc8f289ae906700641b785cd180e1adc513888f1f3d1fee198964e87ff0e4cbb78fa322b22b9c15b87fb10664e3457a8235114e519c1ff814b188520ce15b8fa30e2e2a6438e8f7b016a01bc1ff9165113246ca3fdc51f0b7e540c08f90fb21122612174cf9d1f2227aa083c0a503ea041a058c0b105d11fa65d2845f0bd23af23e8d50d27421a6cad147bd8646148c0ed8b608c6f171c57a85bf25164a047ec4501888e1da49b442338b8e2bd42df8233154d0ba619d8eb8828f0ca4afa82fe815f04bc2a1404d815e15c43fb8edd0ade01344d7803d066a3afc280890c809b1fdc76e80b30ade0134057857103de0ba48768b97152e051c33f8ecf06d2147c5118a130fbe29cc31b85490b5e465407189291072525a31bc0af0ae21fdc76e81ef05d2051c28f856f21da19fc511869f0a421f540598a97113206940268b970862110c80194970f7a18fa174c1ef0fee3b74059856f015e15c40158a6b0c6e0ba42a447bd8de6203c44b46378fee3b7401580b30ade013405785710c6e15143ea80e3025e525c3de8a23036a355c16f47bd83de29acade4637815e15c43fb8edd005607bc53582e9888e288c3ef82e8815f1fdc76e856f097a02bc8e3802b016615142238a0527da185e01e83350a03413c6334499941e28145058e97010a43e2057c7f7097a3b7405781478ade471c876867f009a02cc8838a971d9e15140a681b12ab902be05784bd0ade15143fb80b31db902be0a387f71dba00f42b784430872016c0598329020e44b405795f4828f1fdc76e856f016214040a3906083af00f419482270016075c112805b08861264266853e8bb3033c5494227807a0ca42ec805b115e10e411281d32bea2172112c22504a6089a2ecc4430a0e1262280c3291d3d0b1e1638a1523ca26b431b85d914361ef44f7828d0a02286406b8d708a03017c2808a1f10e21062280c05f2eae1f442ec882d1436284c8f289ad058e27bc14685010682185c4c98933215a0da41cf82b706be399444c8ea305bd185e416850106821f2c2ec8a1b058e285438187e10c6e18f40d282b7067229c2280c9ef23ca26b41638a150bb2286c3e887030fc218dc50987f711d233ec39d8abd0a0237fc419836f000e0adc78e87e106d20dd41bb8047116e185c0d282d905be2a7c05a806b11da2cec73247d18bb2286c1638a150e0618dc8f289ad01ae1ef467d89ee8f7b017c3de93ac8c8b0ccc43c8b5d21ce191448c946e8c6f0b1c8f290b114361766681805f80be284a201c13f2035017e094805f242e02547c8405f82520b1c50a87f70806017c50f87e1143603ac50b87eb0c6e001c8f289ad11d21f444f78c2b124e071c05ecb730bae17642dc85bb017918de2018a1b2c8a18da3e8c4032c8a286a38cc7e12c3918de09487f70806017c50f82c7142a1f8450d91e501d6285c31b8a190fa21c6433647d182521fdc201805f143e27bc1638a150fc2286c0758a170c6e28648f289c50b0a560c19c87251326486c5004637a3ca26b41638a150e9e18dc68d89c48e33285c3f590972cee04ba201c129058e28543c28403143e09a450b908f02520b1c50a8403143e09a48f38a16880704a4201887f22b228645d1857b0e31100e04a84028ea7035c67344038252001c20189c513de444c5688a16880704a417189ef08060eb44f791e5135a44ecba589928e33378c50042c79f7a0b1c4f7887f110621e43a142c79f7a1fdc163812910ee1af484e91e5007e37fc2238de686f75bf432d849906f631ac39a437b8cb6126424a8719210906be31186bf008a02a432e865b035e0dea337d2bd05750b1e3378a1b0d6e0b1c60583e7109e1f4490b82c70cde286c35b8a130ea653e4384466f8fa2213c1f38fbd0f0a2222201ca170fd6100a163c7d1109e0f9c7de88890cf6264c50b83e71f7a1f4442788890d6e287c3f489c50e1225e4500851d0af62d9c33787d7273e0b1c618466fa3ca26b40e487eb06260bac05b8bf30ad219bc50c47e98fee37fc5ee47d187ce284c04a8f9129021d4c28e8dcf20fd1f063f78b9c8f7b) (q (ReplayFast.packedGroup 6 0x83c7d68a0f0036017c0828974865b0cb44e98105134228b42b9801b14b21fb49068852865b2944516801b14b21fb4107832d0a3e378c4298a4b27ce18a46f5432da2b6017a107c01b041e006c2c2832d186e1b24aab42c9833a0b240f3432d9376006c0258a3914a2290c347861324aa0cb44548614865b006c52c804b14722944521868f020a292ca3d872f0b0a147c5d4832117ba480c444806727a22ec429f85450186410c93585bd27b63da41c793c509421f94129941708190416b3e801b020a3ec419688892cea0412196c10529f21ac4082858928ba53e43468fb1065a012c51c801b14b2290c92a82b50166441c7678e3118ea29f2082d74b295a012c00d8a590d86552a025c01b020a2f842bf83db1112006c082857f07b61af4229804b10762d9c95e8a2d0a3a111c5328d5d201616bc84684fd1be5114e08286bd003615fc1ed88f10a3a111c22991fe820b041400d867b0e8504160828c770b0a006c08286bd0cde35ba082d09d003604142c283db9bc21d0a082d19b00370064082801b07b6427485f40ff8b0a03fa00dc105003615fc243c51d12b90fae6c891b0820b340c0824299896e1bb2082c01b0532161400d8b47020a006c1f58a4313a61fcc51c8a510d1e00644dd803f217e0724704923e87d7006ca5643db80360a621d1c44b07d50cfe3f9868f177e073426d8893210d0ae63f98d1e82ef09dc4484105ae963ea443b801b145a006416389a12bee283c2c28bdd280d006e35886c90d86290c4dd8a510572274c00d94851495006e15c8019020a42fc3588a430d862944516868d0d7a28e436489bb0572274c19f89fd07b61d243a380e7060e0a340e4817700c6227400d8d06820b0e8c36489bb0d860cfc15c89d30d62290c35e8a390c261a342bf84870916260c082448b93a627f418381c90fe6442a082c01915a60adcba28105002a18c411e8ed9160a49143759501094e5bcc9ec81a2820b14a4082862f1af5121e36489bb0572274c19f89fd060e1b0c528828d0d62290c0e487f30d7a20ec8858d3516250f6e309913487471b2415c833f0d621af451c868d10120e8c4dd89d31486184ca5091350e76370a1d1c2b900320ce485f433f8572274c5168019058e0f6c50785851bbe0cfc9ef42b98d621b0c36482b910f20c9c5b283a30ce22bf21d1c3c710f24d7215cc6b114861af43618a510d9226ec4fe82b90d620e8c5e088090d921af43618d85049f006415a866d090e330c16e824f02920f446538b7503ce57ac10b44878cda1f5444c847d1c22218437886eb09921ce223ec19103cd093e3ea82b50032330c16e814927fa4ec41ce91a50eea093c65d86ee87470e8c36189fd0d62290c35e8a510d920ae44dd43a38d621b2435e8e8086eb0f4476c42b994964fccb59428590ee2da2118c01907a608ec46b86ed098e172a0f2c3c910dd061e03883d5075104ee31285271af5011615c8efe803f007cb22882d027604a43a180f3008904eebab801e808b01149c540f3803e173457e8f310252147c07995d30aa2188c3c7848b1c4103ce9c580f3000e213c798801f105a173428f813b0c521f6cb22939f056a12d468688eb1c8a16f41d983a31dad04ee4278f31003e17349d180c304d22cb49d040f3909e3cc400f85cd2592147c11a80f3274609a4b2293a081e718a40d484b50cea5d44ad0404586f609a49d1884f1e62007c6808045000e147c19989cd1af50116022837b04d24e8c427801f1f563912022c37b04d24e8c680883f0d3a1adc38187e1003e179c199804511d6453c142839f1c222dd40f0914b003e0ccc4278f3114ee47d40af80f2808b0dec06b8788803f17344038f31008a121c00f847d0083188c352876f0fc604ec7dc8dbb1d2247ec374893b0de239e490292e103c9007e4038f31030e21dc1bd82c7103a3e7c3f087031062011441f8807058e061c798887706f624e47cf869d0e06007c41685cd0b5e44742da85b709321cec437839f0082348c1828313046202cc73593510b1209ae24485488083201c16385db0bbe011441f8f3112720da41b783750452001c44f88eb056e018c3fa910904d6010224cc807008a20fc0c38f3110ee0decb8b8938808301041184487830e201c798887706f6011441f893901ae1adc37b84791c963e7a1bdc7ab14510cde22385850c420dea022c807008a3e7c19b893e872b04fcaf5422986d20dbc63c800707a22ee46668b74808b0e540d28045109a201c16381871e6221dc11485cf1a1228a21cac337100e0b1c40e81871e6221dc49c82290b9e28a41ca836906de0b6415b8006872b1c0c8164229900e280c0c38f3110ee011431a882d093101160c388071e6221dc1148f9f0fc20112114c1bb045101160c388071e62011435b8877127220b424381ad036e06ec9f98839000e0e5491482b706d23b0447795ab06be04f404783d50255121e19b8187100e3cc402286b710ee24e4416822927e620e40038395056e3282114c6b3168e08a42438c5686571acc1954807a3ca201c003885d11d6006449c8129030e20b4444883f112e216a42ed2b910ba1adc88988a98a3e583242ec939003204a44038007074e444ca6848078a3e21746f58187105a00644448947257222a440388090f46019c3558545267259d4a2a48afa3ea5332454c85d06422174a7c92b90a3e) (ReplayFast.packedGroup 6 0xad44548305062a0c5c489929f0f4226b44c9877912b2051c0d6878292b318ac99684630d1522a61638a1d150a22a24abc389058e287418e94fb19ba069438e88cc8c0f28540dd89ac80ef01dc9b54161825e181c0b0494b917e287a4a0cc15135924ce5428a1a925304bc303846e9243075c1638a1d123b1f7445d94708f7b1ef450f4919858e28743ef8f851429244e1638a1d06160c544e290e11359243e15e880b072b0e541b3490b998e26b2478d1c5138923a650d82c7143a1a8434a8e07135a285c3108b2a91bb417440748c9850205bc27c800a80f308ec11a80790016129c8fc8b82918b0ef48e448bf858e28743ee81d728e122ee1638a1d0d321a7c50b88a98bf6285244ec70b1141224e448891e8aaf0eec2ab48918f0a0b1c50e8e07058e287435090e5135921764b089ac90b70b1c50e87bd83ae2e1a2abcb571fc257ac557422787ce075c1638a1d0aae264c3de82271f99155e1638a1d03ae1f747ae8a1282bf0c6c15a9303081a49dc0af9512861f04bc5b7846e815f06b416a80ae83af0b1c50e81d7135a0c6418a830f138a155c3dec9ad058e287450a869f13de264c3ee80b30f0652cc0c88c8b0bb301349ea4557858e28740eb89ad0632264c182883e844f26b416385571439075e1638a13060a28740c089930aee0c5c18889ef138a087c50a81d71436176450b8691044d17660248476844f0b1c9db8a1c83af0b1c50e818113260c444e2821f142615dc41687851c0e4f0a0c0cebf01df161c30b890c8163161c058818101de00f40eb82270faa148428e84cb0f7a11a2077c5870d8e03ba0c0c1810bb1155e34686a10d32286c2ab8a16907f161c33f483b809a2e1a400c04d10010aa61638a1d0ade15dc154899290731b043118db08ee70e541af474d94260b1c50e804d0aee1b244c9474b9c0e17ec50b47419906264a392cc59157203d2383c02b13251a7650a8019147519d61618b908c3b14a42b645fb888e367c0bc443b8876188429187da897f12fc1b1454fa2e24a5225fd735048105e63538621087605e43ed44958d4e111c62b81b5087618743108bc7249e5a9c2a397012f0e01aa21dc6a720a50cde026958e85f30be476942b18d4e188422f852901b6036421d9753085d09d6197874082c304bc29f8543088602ac02d413985461d7487a806f153a187a084c2a3081e2d4c8dc816122e103ae9cf855881ab188c83d40838c5217ea031c06313aa03544e980830ce9035603189d523ca269404189c910fa21c44e780d51382106434e40d58b0a231a05ec8c901a9018e03180bd13a621f44e789c7109e12fc05e89d3122e1614aa38443128102f60418063139620b4a6e810913921f849f091e5134a20e44c588dd138e161436196451026270449381c702fe02f40038725056e270c4758f1d1f4216bc2d882c70a3e40cc2a140bd817a30aa041c06323ca20e401f86bd0b0a111c15d84950a3a115c4ac935880c71ac4031887d01d5018e41c95f704ea1e140318083066e3ce44e940838562018e03189d31c8a27544758095137e209494d8e4680c7275413a89c71386020c416854f139204e4381815111ba35ac072874b0e9a0b1c03189470e0e26fa2a7c2750f0a153a13ac83b139d03ae07589d28107479c41f883b066e274c4e0883b0d62216c314808300ea1dcc13a97352e525c74845922d245e1bc43758459079201544218adf0a5a04742d3485b939e47944d289c90d3b1a7406b96d319f520fe41d833713a61a962c28f8526790cde8f28839007e20b441f86a5066d20fe4168675211d20ee43e889713a520e6a568a77213a27144e486c302f6273c4e98085138d12fe25f89c48d8b1b144bb4675938e00644e289c91a0619d2404c9cb155a2dac4b089ce900f0ad457545018b0e14023f2c44919e50e961d28c448fc7000c2c747b38f662ae23dcc5790acd1eae1ea83d300161dac3888ab909e21bb41a688468f1f34ac3b28b69262613d407a4749984a344a3a3c9ad003226f23a0c1bb1a0a4922307ca250aee59243648998890f1ddc52f410f93ea42744cc810f144a006450b8a430b622894521860f0ade15cc50386bd090d183e512817f0c12183c2e6801f09fa1af42bd851d162a31bc84a91ff0c4e533239cc577170d03be11380ef00151b26a7f89690a511ade2bc93788c730ec45bc41eb8c5a18ac052863883d307a40f5950104fe3b62359c085146119ee49b898e8ceb02144e7467190ee19be70c91bd14be231230ac7411409179e3588fd70afe117c43b923e8bc347dc52f45dfa9aa119c29485dbac5e15b22a8c76f15d61f8ca6a852884530064163822913f202144f9452790ee1ee46a244db8ba243aa24cc9c7144a1fcc51489af0d2e51d21fcc57f07f1122e9b182fc87f30fe469344539c7e290a136c12106c104162f0826d1289012e0e98a668037012c00d81050b0a591436188f0865b0af46e889470a3e40dc2e0926b0ec241cc5cf8235024e1bb480d84b30015083eaf1914a8097161400d86c317b9006e00d820f00960cb4359955a865b012c10781052019017ea08806a8097083c02589bb0d663c34082801b111246d48cd404b8036083c84781ef00364e94507820f020a26840258a590fee0cb439d83df0c52017c28f8c1d13a60c3405f8fbb13d2251c0d484b51aa21bc411d8aa080bf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31e1638a1d004e031c1548709143e52d40a389db056e4d3c9a184d123521eac49089ac85530b1c50e802713de0aa44d683150f420c7c0a389db0bfe1f94b4b45ff855226b401389ef058e17fc50e42a9858e2874013874d0f7a0aa40dd8a15028e276c1c482c7143a1f7c013874d0d990aa60a389db056e25ca0a3c2c7143a009c4f78147143e0aa4182830b062a0c5c4e289ad1326194415a89728ca3009c1638a1d0ca2015c3a681bb142a1f7c9ea8cbf1c0e285c58884768d9b4f5465f868d071a285a328c2b5200646fc7ca42a9828e287c01389ef058e287450982a90aee264c0fd81812c6a26b46e785ff998e2852238c31f056a400c8df8ff485530b1c50e958f028e287c1638a1d100a09961638a1d0fbe285413289190d1a22ec4d681bb21e603144b641d7874e1f142ff8c2a828f009c4f780c7074e0b1c50e8a130f8a075c1b7911910ad031e51086cd142a031c50f8471028e0aa2238c47113b60adc328447183f627140638a1f03ae1b3450a82c7143a284c01389ef1fee264c0598471170d19460fd80c7143e1b3450a851505530aa450b4617818a1944aa745ed8af24252238c56f21290aa61638a1d1426009c42d88bf0ade15dc15486991326185c4d640c78d9a285444889db018e400c23884c18faa373c2248da287d7189c31084c12bea0c7c1f544718d9a285444889db018e400c395839b058e2874509802713de11c44c98577062e0b1c50e88050d1a47c2238c6cd142a22444ed80c70fca400a063ca211b36286c063939f0f16264c44989ad037611c45b6869e818f28846cd8a1b058e287401389ef018e264c2f689ad062a1a844028dcf0551031e6cd8a1b004e27bc44989ad037653ec4e29117018e2802449c02713de0b1c50e831722de284a448c6cd142a1ce61c487628d9b0b1c50e81fb0d9a287c0eb87391281217634888be8f5702cca1e473983f61b3450f81d7058e287450981810e72264a383c62d14d11b361638a1d0c6a28849a58e070fbe009c4f786cd0c22365447846cd858e287431a8a212696381c01389ef0e0e0c2c18a8317138a26b436689928e0f0b1c50e8a21269624ca366c783016606940db8b4515ea32aa0ffc147056a4d2c1c4895f17721b3444c916521de07fc0c746cd92ae3b8a34fc6251c2d181e3af88730f5621a22a7d17d14bd120e43a917d176a517a1f6c62903b63acc9818ffd004602b406d922126210aa650982c7143a01342b886b6804f0b1c50e82a9143e075c0138707170d0ac61be82b705be0b6c19781be844f18c431786e709e213bc835913c804f0aa415881471442009c50d82c7143a287c0eb8892804f0ac41548a1f004e28648bd822685630aa42a78a1e85530aa434f86068553009c50c83930552393c50a42a9804e28644b88a1b0562284c1c982a9058e468c50e42b1804e5dbc50c402789060ac44488a1b058e2874013804d0d9a22041f6869f138a217445689928d3f0ac44488a1b07261a341638a1d071a26b434f8ce914291b361638a1d004e01343de4483858e2874013804d09064eac50a4483858e2874013804d09061b344e2860787260ad430393bd13251b360138a01142622fc50f86cd13b630640178a208d9b22fc50f80271402284c2c18ae710ea286c6f18a20808721ec021892f14bd010e43d917f0085009e01382e30e0e1b341638a1d15ce1ef242ec2c700562872383ca13058e28742bb87068d9b286c366889105611b365098a1b004e252c1c982a90d9a284c4a5839305520b1c50e8a2110ea0fb49ea46cd909e1b321f6c2c7143a1f7c1f68a148d9b0b8c1638a1d100a468c1888a151b9e4d3c4c9454f917e0ac650b82c70a9e2872013c2c7143a1f144e288e903820ac422580270d9a285c42e95968d9b0c6c233846503c2078c7c480332a25009e158844b11d227141638a1d0f8a286c01381db26ca285a013c2b111d21b344e28027044e287a013c2c7143a1e441c981a5032223340de92db12ea4bcc0134975856a0c6c68c8b57081a036c93b42b1938a0ac46ac897485630b1c50e82b1142e153e42e869514350ac634688e9138a0b1c50e8ce103b622440f18529135a286c34f8a150a9e0ac467e8b5691d3271415a88e912ee257498d8a1b0d1a4c0c42e84672a9921761638a1d142e1a4434c885d142925de4e28c8b12eb181c4c9497187263aba474cc8b13261e14474860794260b1c50e857710b64f544028a1f0fbe0c64303879092bb0c6cb0f495992be4b8411d8a5e83f70b1c50e851d009a1ef41638a1d0a3a013448c895915ce07ec4f74959858e287428e8913809a1d2a31bc5c90c6d1d2e1638a1d14364f54556874a83f7563c3ec82c7143a0c5418b89ad03f6264a454c04d197d21b6732821702d2219609f801089070b1c3de8a1c830f05a40c34147858e287424185e1009a1ef40a3934b1151051e24185e1058e2874182886d135a076c48e89ef062e244c4c980f510ca0ad427a895919c6051a48ec3c710ea2d3c0b683a490db0b1c50e8315063227bc4c983c710ea0e9415a8d0a89070b1c50e848303b626b443681d7062a287c6c489ee90db21b469588a99152286a436c48303b626b41638a1d0f43247450f4483858e28743d08a1b0eca34ac4368483143e28549e081d7058e287460a958f0e9a26b23d0c7a10f1a27ba3d0c2c7143a) (ReplayFast.packedGroup 6 0x3cc07c851f006204bc436823d00821cec03e83cb035221ac67f8128835300c407c812f1cca46a411e83cb0a3e085c1a6813f0faa010403e81a9173e134c444876f0b0a152416a8675172607a20d4c03101f204bc049801b01e6147c0fd881d042e043428889630936165207cc09300821cec0189071035e0d4c16281a90236049c09086290dc6535c1af821b025201f49c18f310532171c07c4299a516172a10dd071035e0d4c10d81a8835f0104018835c81f343ac00d4093808200c428e9071012603e408d835881f314742bd829881270b2428e9071008200c4049805b01f206bc1aec35306b30b146a081a886a70adc78e41af811e3c7431784ab06b9024e164851d20e215ec0188235035e14fc70780930fae0b1420f87e6835f00c428e857b05920d641c5823500b206bc87b82c51592172a0d7c0310a3a15ec1648359071608d402c907106a606bc2e54359846a0d7c1b187d7058a1f9c56484250b010b2628e80410daa35ea14cc4391de5053626a864680830adc0188ed9008208d40a6858502c10536018829906c23b640978041046a053402d84d1225e00c476c8ea2853301040188ed9025e3c7411a811b011e016c14c84d1225d0a660188ed928063c7410dc08f043501060188ed9008206bc3eb9679058906be78e812706cd01060188ed900820adc049cf1d011e0d9a020c093008202a626a84c70dd90106018809311ae0102049c0311db204bc7f6404180623b64097805b008206a491797331aa2172c2a340418062016c3eb88a70b96086a018c07d01260d641ad81671e3a0104093808f2806046c05482c9043600c413c8a990b8e1e6414c403181260d6c02083591e3a023ca01807d02ce02a4164821b0236049c01885cb094e49343764031815201f4049835b06b23c74020812f024e023c08d8167059206bc00d94030c522fcc0318031025250545488f2e835f2e7c37681af075712dc8b984c70a8d06be3cc84f1156d02a604983590082500c3148f1d024e009c0978bf30236023c1cf9159078202a4b22812912fe3a5a054ce0f01f2172a020c09306b23c741ad90710c62147c59d8057101e01048ac88c5035e1e4c3b880a92de506be838851d00820f0428f9159242e024c0fd8511021a2c1424d8f310b290106049835b20e2147c1ac8f1d0c622cec02b880f02ce01f41649245103e1e6460382792de602a40d78040869b08f48ca892280630f541e9803084f321c447940f98af646b2049c2b71e3a03e41be835724b6024c81940f981f2009c04a801b103a0e7c03e82790faa04bc28e925b070e23b439d82c907aa55040944279856e3c7403e90711af636f4819809f02d609e416483ab046a0d3447743aba27a1bb4196d24d23510b26a6b915484f31b9c89e91a9098e13142a340f980fa006428f894720e203e41f18279227a0a168d484ad243903e628f88c5285212cc2de926b0b5a0e0411a88c906ca1f5c9e5407d857a03e400c851f128e04a403e8f1d1ba20eac8398bf30b7e49ac196812700363c9c87b901b10320e7c0058b7117163a5a03ec321257203e448b82bd0a3e1f6c00c85851d9a566402c9583077601f41c082c883cb0ea4af58055027e17da07cd2b90a4e0f4415e80f903ca0a1443894310cf22bd447984f9030e0e2c8f48030850b079409780f90a4e0f4415e81f3050a05347088b752bd60d9c13b81e715d60ea2142c3d1057a257c5dc81412bd60c0c13b81e715d609020f2c52707a20af4708885d16e903e629383d1057a03e40f28375047a535c9ba8b7483cb0af407c812f15d62fcc33640f98a4e0f4415e82852806216c07c80d90846466207cc12f03ca5444040842301f107961b390f7075238cc0f2485b8a4e0f445ba42858a4e0a141e882bd10b6224418181231ce63d6409f818f0021224629383d1057a384442ec199072a39ca42dc52707a2078470847e39ea604a2293c5270f7b025400d47a18c6219d2293c5570a4d1e2e28e82bd1e3a41c406c47639446289c51289af0e9b1a4caaa474b8f7e1f8a293c82d22e90d3e1a7809e850b0f4414285268cf321c46a24427884e19e404c83028e833a2402d47098c5e1b7408d83648d9b18bc0024659800e279a328c0c50bfd15c60948a56858f1f7cac7804d0aee03344d1426595ea058212fd5bf0dde1bac94e84f3101507fe14f825e818f0e24801871d2555009e06387bb058e2874509802713de07fc059874083ff099450f857115ea171c8018dcf142a031c1638a1d03fe0ba415b916505b606dc182894083ff099450f85711b9e285457a80c7058e2874013934b14361944955916503fe06dc5358a848ca3099450f934b018e1eec1638a1d1226099450f85710b922a6457a81fb14260b1c50e86510ade15dc2a2899308aa24448b994f68ca3099450f934b018e1eec3a54571818e1eec1638a1d1426009c4f7857114024d3c3a0457194260b1c50e857104ca287c06387bb0ca22f64174934b0e95194606387bb0e96099450f80c726961c447f345ff8a8e25b42248659162d09960fd8264855322844604265858e28741328a17018e3d147768dbd10ba2852132c0c71e8a18a477681fb1af5051e3188b1a818f0b1c50e8a13004e27bc06389930aee0c5c42d958f100a099450f40c7828e276c15b82c7143a009c4f780c707121d8c3d5890b1429)) (q (ReplayFast.packedGroup 6 0x55607b8031000e009c415974b0a96025400d85b115824b5207bc0970c525d2c2a582b5256e156204bd74b0a961fdc04b87ed0fea15c403192b7025e369cba5854b256e04bc1958154812f025404b856f0ae646844c7899b131204dc2fd8ef101ee265a04bc54b012e02dc0e192b7209604bc6d38c1c8387025c0138513012a07142a58031000e018c05f898f133604dc48d81c300361a94a4d8d0101ee26220e1c82b06de1bdc2d88836826f06a476640f78f0a1d4a04bc0271b0e0256018809501ce025c07b8137140503de0188097064203dc0e1896e842b2f6c3ed41c3812a039c07b803f0fee070c2b880970642179a0e1c031000e025c190806308fe27c40e18a29104a1fbc10a8d530062001c41280d70c522eca10ad4f11449070e04b89f101ee26bc018800703862894190893700c5070e04b81a990fa006c1908896826f0c848944097812e04a40d48031000e27c41d388251d9a4c0404b8136835300c400389f1012e04a47668a250fd606a40a9c87d0afe35ba04bc09513e203dc4d783130062001c04b8b6716ca1474346887710e228a400d836f0386348c0a9847f100e19b20e1cec5012f3b3449f8a03144a1fc40188007012a27c407b89af0626039c5118693012e006c56c80630386083c0ee8585102221dc1278152841f0ad476784a12361025e4388bc1012d070e5918915041d06a67f28d5282a728a451380d723c104de43e958281ef400495c80978062001c4f8809500c60c24157847f26dd02564ca974b01ee289404b80f7144a21f477889f10062025400340ff9a9a52da07bc99501ee03fcba58a2481ef265400d89f10062001c07b86c5144654d477840ff932a1994018896f017b53e42c4803126a202cc3c18c79247a09aa04bc9950cca00c4b3e95df12dd02565688128812700c40038063055e0b947dd900718fd01f60188871017901ee19e8b4880630254b228093012a21f400d801f012e01ec018951700fa27d407f80192dc604a207fc095004e025c4f8807b13ea00c44fb807d01264e0ca8b8d031cce04a204ac09700f600c403e8095050e27e204ac095003600c4a8b809300f6007c07f87e2821f064c30140fd81fa49da07fc09300f600c443c83c126b9025e07f87f7012e340c2b840ff81fe043c01881372ada070c34781a900f6380ca8b815300361f8415b90e88387024c03e9524835303fc31a803127e6054e09b87f70352547c2b84137806203fc31a8137012a4fca09bc07b01fe0edc01880d7021e380c03e80932706018ca3a8137226a26da09bc10f01fe392c04a801b04d202143a3410f81fe01ec0188a3d021e035cb6a87f7026e15c400c807b144a024c503807d0b0a256c3b6413780f6024c4268031021e545c7a9410f80f621f400d809300fa4e0c031884d144a043c8658128821f024c03d8a0700fa006443b8c7d0ed903fe1f3807b0fee025c2b880ff021e28c207fc7f7012e15c468183e70fee025c2b88019026e054c0e186bf012601ec2c280ff127e111c1f482151de9070e1f38153012601ec0e1803f03e3161435e82ba83870f9c84e8153812600c403e80631466281451a88e1132e52142c2895b136104de00c8093006201f403188710b0654945199485186e26c204bc07b00fa024c018951700c60eb404b801b01f321f4980409787ce01ec03e80930062545c00f9336812701ec018807d01f2025c338812904364fbc10d857b006203e404b86710252400403d951700fa018c13c89f501261a34605876322c2009c8b496ce8127400401880970ce204a403d822d2ac601f4031821b04f227d41838a3d0eaa1d5c734887d01f2088c00d87e10af6147401094152736545c80e81c305124cdc15985cd162a02dc175863d0c7607c41f8813702a6024a13cd0010062025c338812900f608b4ab1821b00fa5054a8b80630e9e07244fb9559060e0bac7ee956a845b086c01880970ce204a4800822d04f227dc3a689a884f3025c43e801b00f601f4338941502525b0c031422d812e21f400d821b00f601f43389415025239a4750421b812e220c6a580978f7a00c406b900101f201eca8b807d00c620b404b8019004e08b410d8a33146a26c451894e10d2e11d2116c07b006201f424c421b806203e401087e1012e00647378026812f00c407c809700f601f40318129282a304cb2b40978af6025407c86450436009caa98947006201f404b96cf2b321794b0d837f045a23141af40978a3a01f416280971cc5086e01880d700f6545c03e8129282a369479341af8572146428d833e81f304ec28e96e901f21474a6685ec81f303e4162851d0aa503e628e80f9011e17b207cc51d2dd101ee03e974b056e00c4a8b806300f61914761837d066604a47648d430fde035c646885310aa1734798839f162a15ec47d890706c501ee04a801b00fa01ec44b908e80f706bc04a80f90062035c00c8027003601f48f2974b00c617ecafb80210c2a07ec03d8e4b11f107ee4c48f83135506be04a80f90062035c00d91e5144e28a44f889af0dee0a342fd90c30f1106a643e80312a2e035c03e875100c503e63558765179621dcab38ef908122ebc6b087b509ea082434440f38c5208ec17688432ea1024e219894480831f5c384403180fa010439d809301f2147c0fd803122b209e40948e4510461b82018c0930036) (q (ReplayFast.packedGroup 6 0x14ac2d2806502f3206425c415580323c7c96480191e3e003c08f81250b3218bc02d956909a6165a007c00f00323c7c162815506ca496c11a852d2281055600c82851e3d029e18b89a2801f006478f84b50a562d442d5926b2be213e431782350fce09741b191270502003a032c0191e3e047c2cf8065024e18bc09980a71d1a2bca053c0191e3e0194093862f0b3e04940aa800f0502029c26a960682ab001c00c8f1f00ca049c0998a55024a1d84b258a390c5e167c08f87cb0f7613dc4a1843109a2016c69787e680cb167c00c8f1f024a047c52c82c3047a18c458284dd0ec213548ca95d314a2016ca9c8a3904b6534c0e080652e5e114a09bcc83134104ce092811f0a5612d431795ad2e06029c02d8d6d001504a602693c281af32fc52140c384760f3406440a59046165204bc00714aa02544d089fd062e345c50740958f524f02049c0070a3a151416d82df0846065c0db81f501b20d0a043c0070f562bb203dd34309a21eac4b99197235248f2033c0071f8227ea031c1db0a461884869401f8a3a37ac15e801f013e049c09085f90f71006e52c851d134615f400d89d5057a3f3c6ac80d31bd613d4214801f014a027c85081210bf1007e15e819d2ba20c0a00dc00714b2006c5298ae713fe268c2b8830b003e28ec5fc8031945e15c4a3893eb0d220b1c522401f8e42140200dc9a30f0a001caa980ca802f153c2414007803e005cb228585010e04a403d809523ca0ccc4638e430e862d9c01f868d000e006c0338e1116ea018c0e080db27664aec9ce8aa50061019e15a91e5003e390c01f858517464c0c1fd935f08b613ac1ab8b291e2a3c4ca674063803e1d143f5806716ea036c9d98ba1257500c62fc807509d611f478a93c48037007cb228095147e1614463801b0e8628c438183e1000e0ad4018801f06662d9c34691e51c8600fc2c28ba30c7a18ec0d28431278a330c85284cd07f612446a48b74806328c451f801b1e4e184472c8092800f007cb2280950b0a231c3a18e432926479428e812900ce00c40038063055e0ecc04b89b3061a407204bc1290062001c03183b300ce1f040948031000e018c1d982af003e591404a8585118e1d0c721949323ca12044db4095803e3f5c43f83f880f7007c8f380870b0a007cb22807b003e0f6c74b407b803e456459c807b1929021e2c293ad003d005e00b801f23ce161400f96450666007c6028ddf16923c9a00bc54b003e021c19396450b0a30147668b390e3604a404b80270186025400b40c38a96025c013801f0b0a2ce41938c051cc23b3438d8b37056a04a400d96452dfe083c2b980b90322330c1fd848a812f007c2c28327180a00c47308ecd166e0ad44098a770186083c1e48f19017206441fd8cc2812b006c6b587450d65024e0428026810f071400f80670062001c03187f5012a021c0494095803e47942c288c70b0a007cb22803f00c6152c04a81f1275a006c01880070252524c05f893d1f7502568f3801e8127363c09440678062001c3fb882b104a009c00c8570803f007c033407d8032009a033c47900fa479404b8a3113ea019ca8b8031000e024c00d83e100423672049c09700ce28f44fa887d01ae5b5203ec09300fa009a049c0672a2e025c01880070032245c28f812923ca1614ac183050642018c3ce952f012501f60339517012a01f42c28ba917ba1b0c099887100364fcc2d88229106d04ce03380972a2e02540189505025101f68f28031000e018c157858d012e019ca8b823f026626a446c89b1131226d41d0813701ae26dc37a815500fa44540d7407d80ce035c0318031000e0e843f980970fee2f342b88f8f00fa112c0d98b2882ab019c04b8031000e0a2c0aa413790fa340c09b413380c607243f9803100ce025c099879d09da340c1db80d71af104ce11f8031000e387c0314067803e025c01891e50b0a00fc03381f102f20c845d48bdd02f6083c36187d5017206440cc81dd28c6330c05a8ab302662dd406f93b910e2093a0bcc097003e479403380938062024c00c8027295e018c04a8031000e0aac0fd8f830cf5019e2c291e5003e00c4003851d02f205ec031823f00ce0abc43e8d0302523c7c6d5413780623c7c0948137012905ee0bc91e5012e19b20bcc5850d7a514a033c01f0b0a019c05ed39f1cba115c3c38b2880cf161428e8f2312523c748198545017a05e40f985fd0032019c47e4179806248ec47740bd8062025c04a84190b7e21c401382e90252505405e4093825200c43ce823f0125054e1668ea281f32aeca6b401f8672007c60688710166162419c8e6b26a200c40168489220e0b7491e8548817b1744782401f803e05ec05e401f82a600c40038129104a025c07c801b003e3d0207cc0310f3a025c0a980070252209407c4153867234f40a9817b111104de75a8026812f025c09b887d2e9657da04bc1370fee025c79c8570812f025c09b91e5135605e4ba5899082f327b404a887d141600c46c1800682ab006c04a85b10062313a09bd74b0d6204dcafb81a916cd04deba5801b012e0254018800713da2644766830506423f5403140f78fae07aa04bc137012e006409487ed0a3e00c404a81c50a96001c07b88071a7103de00c81290062035c48b93e8812f04dc04b88b302f1025e07b8063012e00c404a800702aa10644388c190251) (ReplayFast.packedGroup 6 0x194a061c00f0682485c01b94d70242003c90b80370eea0d04013881d0ede535c1ea806500a228e4060896322e629d2032c7d50c6218bc090835880a3001c061800f004e207490b80370ede290c52a875f1b261a541a094d707aa1eec02886d900ca0d7c9ba836702d201dc4e9817b03522002028c00f0682485c01b94d707aa014473280d702530b1413640d780a2030c03280d680a3030c02880070252003c90b80370ebe009c40e8a55150a364a094c007001e485c01b875f0ede18d4365834129ae0f54013881d02f6274c15e8b9902ca04a20bdc00702f62952061c0070c6a003c013881d242e00dc3b78a4314aa1d7c6c986950e761f0c1d14065801e0adc1a04051801e485c1a0803729ae0f5402882c500ca39941364065800e0144061800f06820b14013881d242e00dc3b78a4329ae0f5452a806500ee274c0bdc30b06fa27f2032c00700a2003c1a082c5004e207490b80370ede290c3ba94d714aa05ec0328121022e258c46e91730986069c24741a9800e003c90b8037004e20743b78a4314aa15ac0d3c56f19250196061800f0682485c01b94d707aa085c0448065090e1872032c007001e009c40e9217006e1dbc5218a550ebe364c34a94d702a21cec48287c300ca283a061c007001e0d041628027103a485c01b876f14862954a6b937502ca08f40949167235e26842008a0e80cb17ac4c04051801e0d0402886ef00ca035c1aa8129000e003c013881d242e00dc3b78a4314aa1d7c6c98695018505ee0078027103a485c01b876f14860d04a6b83d513a601dc0079217004e20744e9803729ae036c0bd4129800e003c013881d242e00dc3b78a4314aa1d7c6c9869506821cec3e183050252274c79d8ca68253001c0d48a5481af001c0078027103a485c01b876f14860d04a6b83d50eee29541b0816525d601dc4e980d706160c444fe802b1341035e007817a80ef001c39d807714a90196028800f068210e42464051801e485c01b834129ae0f543728ae10956003c8d48340806f003c1a08051006e18bc375823b00c900de0079217068200dc16281f700cb001c06b800f242e009c40e8a5514be01341a08129147201443dd93d5197e05ec8db964b14860c1453d8477034d00de06b800f00a201941a0921700f21f54317808f006e17bc52f823b07561bb203cc6eb00f21ba201bc0d702d217d4003800f004e207406b81291472014452a921709e22aac01b4133800e0bf418181e726162e6410487b11119035e003800f004e20740948a3914aa0d0490b92e113a604cc314886f14860f0434880d683530c2c5ae89fc8267003c099886f242d04ce003800f00a21ba41a086eb0476485c1ea800b004e207497089d314aa0f044fe830b09de0e7c032813302f7001c013881d14aa1eeca4b958e82671f3c3e1852920ea15b2094c00f00ca014431186e9068204a420f82c5025e2fca051c0a3013d04a6003800f004e207409489fd14aa485c1a0813325c2274c02886230f76196c34691c48267003c1a082b7001e485c1a080510c461bac11d8a5f0dd213c42fa83d522e604a4032807906c20e1cb8086b902f104a60078341242e014431186eb00ca1ba403c8b5c80a3003c013881d00a217ec06040c38f7651c2028c00f0682485c061805107a205e4007855706810146003800f004e207452a80c32c96274c094813302f606a41888051134106a6003800f004e207452a87bb100104ce0038133001e0d0490b8dc315a6002c11d83cb111904a6061800f004e20744e98133242e01d40948a5f10dd04a60618007001e009c40e8a552c9604a20bdc007001e009c40e80c313a62954b2580d78f76035a0bcc0072ef10556003888d22d904ce003800f004e207452a964b0682485c3dd83c101ad030e0038713173e003c013881d1472019452a8341242e04cc17182bd07a24b8443487a302aa290c0bc80c31ba622a20bcc2bd23522ee44af8959027a08ec16d81e7063e22920aac00f242e0d0497082bd05c618a488697371bee46a47474133800e003c013881d14aa0d0490b87bb13a604cc17a862913fa0c2cac79027292d04ce0078027103a28e4003800f004e207452a8a430d22274c1a092170f76186406bd1c513f901960078341160a051c26480652352496a032c007001e009c40e8341242e0dd44e98a551db20f044fe830b160a005411e8631248a13bc1e9881f028e1eec032870f0182364c98f8c1113750196003800f242e0d041e08b3b004e207452a89fd0f7628e4b7980650f46210c5934065800e003c013881d14aa485c8de8d8b006f013406b400f80323c7c0078125006e0b14093823d0c6201943788bd7028e2b8c25988c52ba20f8a032c00700323c7c00781250ec205e400780191e3e00dc09382c5024a047c03281332b5a258c2d181548267003c03280191e3e04943b08d93026600dc0938631058a047c2c687cb0352147c0aa86f30dae169498784f91f7e1e040d28ac282ab18c4ae288f700b6002cb2d8f628267001c2b8881914a900de00c8f1f001e163409981a902aa15c401b81af02f64f0a0d7c0070032055478f800f023e1664ab48b9f0971055640c800700323c7c007813314aa047c0329569173e592c00a8afb0f764f540aa80592be22324b0341a99472206434e417b800e006478f800f024a0554af88761096a)))) (q (q (ReplayFast.packedGroup 6 0x82c7378a2a80a700dc00c807507a2243c13d80fa806f019401b8c9d1a8a05b447f4037857a0f44067836106d2009406b82bd00320f44032805310ba329c0678361080a0da4182803703421f6c0618025063e04cc00580db097a037c4964133a51a01ca067c2bd00320f440328053006e064caf58057027a3202061c0c3019e2ee2061c3d1164a0ca486c8d4525c20c1415e801910ba318c01b81a1032600941b480c301b6035c25e80df012e045eb2591d081bf2e1c5a58575111e266a06bc0071ebd030e00380c2819f001c1e88b25065243646a292e1057a006442e8c63006e06840c9816501872a8c9fc40538752014c3b94065819e019204ecefd0d22183a03bca3900ee290a032c2bd07a20c0c0128019013a1cbc032819901860d9c0b492e10f2a3512032c09d057a0f4417e830303ce3a1c032835f0fb60b44196409d857a0f441818025013a1f6c0ce83a903ce19cc315867d23a6023c970927109d6035ca59817881af0bd4b8387b0813b001c15e83d105fa0c14181802500ca079c73983691ebe01ce0039487051d01961e880519c5e04ba012c3d1057a009418180511ce6257c5dc82771d0e043c03281e70c421f6c33084210139019601282bd07a20c0c0288e7312be09dc743810f173240ea028c2bd07a200941818051033209dc1aa83a880a3014412e80650e6a134cb7682bd07a20d9c01282fd00320b3c168924d0a8e197c09780d7031e030a028c065004a01cc02880d7857a0f4417e83030cee3274202817880a3001c0128065057a0f440398b9906ce0bf41818019031e030c0f3807500a101ce15e83d1004a0bf418e8065057a0f441b380250606035c03980df031e39242fa92e081bf0af41e8802505fa1884167865c80e70f4415e801900e601d406181e70ef21884b9b92e081af0af41e883670606006406f80c301ae01d487181e681bf0af40c7868115a5035e00382bd07a20bf4028c05124a1019615e83d106ce04fc01283030e62033c06f811701ae297c0c888db0cc625940324117804a04fc39882bd07a20bf4181812304fe09c429482cf0d721ec43318f7d08d615a206fc2bd07a20c0c06f80d704fe03ee1e492e081bf0af41e88367060600643138191018605a446d865c81af079c3b28a9b0d464b8427a933b24e1033e15e83d1063a0bf2032c56708da15b2012c3d1057a0064012839506bd009601283d1057a0064029827b25c20f2406c85610c4a37aa029c3a904820154af5402587a20af400c8037046e009201bd3750185009615e862719de001c15e83d1003221746538025006e4b846a280cf00a6390403240cf800e1d94976888d02ca2e12032c2bd00320f4442e8ca7060a02dc5c380070032009c50689871b2d014e003856f1dba0c9407d85fb05761e6c4464037857a00641e8885d194e05b452f831f01bd009600383d1057a00640138a550f8a00dc02992e1004a030c11b819914be5884181402587a20af40328303004a0af41e880650606014c970803714960064067827706be04fc095809d000e295415e82d713760f4418181e314861a640e087c50792035c225959681af001c15e83d105fa0c1498e8a54819f0af41e8806505fa014c64e92e1006e002c27a84eb019e0d7c09f840502f22a6c3988132819f014c9708037001613ac15e83d100ca327400c82411d0e0154099812b013a1452032c3d1057a00640f2801907a201d44878277194e014c970831f21b2365431280d90791014e01b83d1057a019406780d700a60ea206bc0192bd6015409f8e3312bd033e003873b14aa0f4415e8303038239243b587791052290a032c03707a20af400c80c30332019418140c386be21941b34065800e0af400c83d110ba329c01b92ed148609ec005876b09f2351403280c301be0c9444640c3800e2954528869501a61b4c5164089800e2232032c2bd00320f4442e831d194d00de1e882bd003201cc038803702da059448780cf01b64b84a5f83fd021e068442e8ca700ca470c870800714a20c1452a8a0f134215d498b89ba80cb1e543cd865c806f0f4415e8303006e4b8499d8169239500de00382bd07a20c0c0e08a550f8a292c39d803723a6074c71789bb14861a647134037800e0af41e882fd060601c403980150c4a061ca5f80370eca19dc220865b1d0e0d7c028c405111900de03982bd002a061ca5f83d105fa0c0c038877d03ce1e5443d88db0652080c04b8663083a4baa007c00f29c600649df400f801e009c40e9217068200dca6b876f07aa01940288a390182022406182bd002a0f5409d8d950baa108433081bb1e4a329c16788a48187001c044800f004e207490b80370ede0d04a6b83d500ca014451c80c10ebe364c5218a550f76274c06182b715ee0d7c08b823500b610fc33081bb14b626ea061c0890a42001c044800f004e20741a08037242e535c1ea806500a228e43b78a4314aa1d7c6c986950e761f2c8d4843f0956420c6234089801e009c40e9217006e1dbc1a094d707aa01940288a3901821ddc061821701ae05444e980890a5236f20a8c2c506060bf40f3820d04061972044c007001e009c40e8a0f0682485c01b94d707aa030c10b80890ede290c52a875f1b261a540a8873b120a1f2c3e186690cce07340e7844e81af003c1a09217006e535c1ea80c3042e01948b391af0066) (ReplayFast.packedGroup 6 0x49e49e14087a73e2e5c04388990dd61f5431881bf03e658d208ac007290e28945208a31190626640c08cc71365023e02081230ebe023c56981470af2244449482310015023e00380370246037c07f808f022a0594a438019031205ea0c9ca25148616c4ae34189831228946418181133106261f3869103024fc20bdc007290e28e44ef8efb16e504560038019024629547c5803701be521c08a854c82cb14747918019063a0ad478e80d92066027c17e82db02ce4c9208ac0070ebe048c0078037290e295400c8f8b0cde0adc08a886f12224a6209bc45b152904566478164811f01043af8019022a01d4038932f27ca04dc11d86eb0dda1f5c31781f7011e0eaa09bc007026e03fc06f8123006e05ec68c8189132a28ac5168317204906260038137006e048c06f80ff02f6062468c94871006001ca439279190630947e689a0831300dc09180df01fe05ec2d7811500ea01043af807127ca0ad478e857908dd05ee003948707ce05ec0c3ca6b051d05ee003961113cd04de08a8075008200641e993e3291618bc8b984b7098e429208ac00701fe048c06f83e7006e521c3af8a5f10de045422d929901ea51a409b868d124a05e600393d2826f1d7c52f886f022a116c005816b0082037c1f38019026e47ec02c84c3275104de3af886f2532010437486ed240e1f541258c4d0f6104563af8a5f10de010406f83e7022a051c09b816fa6be03d209bca5f10de4354594411594be14a42bc856481ff010407f875f028e18a47aa8459030d03fe0208aab0ebe18a43758019082a254c02c91fb1ea902ae52f852911ca21ba020c0df07ce006438a8041015603fc3d1884321ae254c281410b800e3b7452a8f8b133e261c68840ab8032009c01b812301be1bcc02080ab000e521c085804d026d042e003948702f102ae00380410e2a1c4c379812301be00dca43875f0032009c0558115021603cc52a410b803205bc2b7817b01a617c48fd86f112a6116c22b80f5021505ee00394870032009c0798007290e2cc20b7c007290e0064013813781e65ad208ac00700821bcc09180df006e521c00c8027022a05bc09b8a54822b001ca4380f314590326348944a81572e7c318862f01561d7c0648869073e219c705812301be0f9c02087d50c6218bc38986f3006e006408a81f50aba033c0bd800707ce521c2a18ef50b5e10c40c48a25190626620c4c18923763bf20c4c007290e32fc71c417b800e28ac52a89e720ae267a08ac62f0c621f5c3ea8b9f013e05040a140c98ebe2e7c3ea87d70c6218bc08a86db0f4a03242f7845b09f504568d7811502a302ac04f40c9800e1e9c36e862f0c621f5c3ea8715173e048c06f8037290e1d7c005816f14aa28e45218691019247144e940c987ae036406482831a4205420b7c00700821bcc09180df006e521c00c80f3004d054605582df027e027a079cdd71cde2772020cb9f01be00dc3af801902f605bc569866f02a21e8c3d387a5008203cc0c989112532002c0c48ed904761f5c317811b06cd06262b7875f15a6006494c800b10de08ec141881f0de207a4212841f105d03ce31480f28083001c0b7866f0f461d7c5cf815115a605ec09180df006e521c00c8a3913a6010425780f3148501065cf8713008105be3898b9f02de010631891a9008105be0bd804d0246037c01b816f03125ad40c9cd5f139232fc4e541898ebe0af41ba855882df05ec389812301be1d7c00c8027245205bc341844b03124a64938886f02d217340c991a91771064e02687c51d060a4a0c4c75f003248a40b78843160a41bc0c3c2c50ab105be3af86af0f4632744338ef910d205bc2788b0523c505ee00386f3024600dca43801902f3009c5158e6f14a903ce0798c270015059652f88631cf5054697089590806297a06fc007006e048ca43800f0032037c52a81510de6001c7c5883082a3001c09180df13f6010c3af887b02ca054486680650936142cace95d90dda53bc0054165800e048c06f8a7b13f50546003812301be27ec021875f10f6019424d95d907924b62091c71110e6181c3af8bf7108e462c29a900280f701ec9a740fb809a4eda06fc007006e521c06f8043009a03ec0918a25196a288a091c12301bd04cea8489e08247001c07d8043009a00dca438019004e5ad40918f9f0b9e32d4503412381f6010c026875f10f600dc00c80270b624f0c34692790546462207dc04310f61d7c40d912125ae17d206fc03701be27d407d803701be27d4314801913e21d7c013868d0d06112c8a28db513d903ee01b93c3228a013206fc00713fa27cca4380df0d2251c43488665060a27044f880fb131e15dc9db40fb8bb2034c6ac8fcf0d92115c52f81230009037e00389f30d22521c17193f128e20604ab740d78d224eda067c007256227446ed89fa8187001c4e88189141900de067803704761d7c38781470c461ba406183d5001612c417940c381861d7c38786230dd200648b984f125fd033e311875f0e1e1ba401b80190d7219740fc907881871ae483c4065800e00640138a0d0a26261c007853280a7003c41a40378e1e411a012c02507a20af400c803700e2014c181812304ee078c1af8367180204fc0954053806e01d401283d1057a00644878277046e329c029932300ca001c1829487063a0a3a032c007004a0064a43802714aa)) (q (ReplayFast.packedGroup 6 0xd5615a842700a2017437983550c5a0784a0882fb289e038c8f9884b17b20b3c95281a286ab014411b82b5084e0134870925f055604bc3ed8c5f06a50b9e50486f5140908de0288f851b4d025e4ca84b71321014602e82b5012e08dc5b4886b10d2109c9f987791b4e2b3c028423785ce03d41ec8779252a1bcc1aa93f2812f017411b80f5012e0eac1a093f287570f6443083d72529026605c809905fd02ae1eb80f508ce5354055868a812f218443180f5078e1f5431080f7012e119c2ed4097804226844fe93f30416283c04b82e524c903de316862b056a0c7cafa92d101ed08de02e82b521c2109c11b86210755109e2f090e310de47cc340800a846f017411b81e104710eae1058021041e0b9437c4239856a500a11bc2b50fb6513c4378765092a4fca034c1890dee059202ec6f3056a18a43b786eb00ba44341eb90690472109c575405d8de62aac3b786290032017464e83d100f22e0411b405d8c521dbc3758aab056a01f43ed83ab085612e407a8069094a0174a2744b98c522aac15a972d0ab108de04482371786297c86744b78f8a2cfa13dc873129a1c92122c27b048912d636086628817013440243cd94be036c06c856508c2002a183c40b02f60c1c0d740f78c4203da031c6ad056a0e6c17f82fb24ea044c0b586210c5651dc005914b05b60f3423b80630e4e4ff21cdc62d03c2434a031c31d22f6018c23b923900b61cdc1cd838c83b30764aa6427d991609f468c44b3863a3ba2000c6930001086e067821a82131abc08444af8c5e2a7a05ec57901790fc680b83f085f30164b414079828e01e217bcf8505f10bc6439878e82270bc417b403b8dee00ea04dc09b02250e2e312838a895b16342e544a98b1a17e2009c58d002500462c680108257163409544a78b1a12ea252c58d096d04b62c6812c894316342f940278b56009a24dc5a5004d12662d38026824f049c013411d823a009a246c5bd004d122e2e0802689031714013447f8b3e009a23cc5a1004d046608c8026823f047c0134125824a009a23ac59d004d11be2df802688d712a401344558b86009a229c5e9004d113e2598026889b1794013444b894a009a21fc4b5004d10d62568026886714b401344238a4a009a210c51f004d014e416805280030004271421b843659a2082c823020904261978108883f0cac47344158e322552204d2ab296110161149574817b00b405e440390e61eca09cc6c702710e961e383a488031fa47e543fb857a22921fcc6d302150fc6066855487d71ab42c543e18c4636fa14ac29501150f6e1148d3687a708a46ba43c3957e15c21dbc2291c8d028e29480a285f3373c2ff42f785ee0be21d5c5e10aa109ce35c827287471f7493e4061a3b20182089c113263d0e5602c8ef6857f0f0c898401d857e007209bc5ef026d0e2e9cf83ea8587152c35b404b8586012a1bfc6b523dd0dd6315931086cf0adc49a435d857a202a1acc51d08a90d5e2bc8c6e86ab1d9caf743538c4227321a6d19529790d0e43a928286831d9c87e433f8d6a1ff219ec32f1d490ca63149750815b0ca40564339ac7a042a199c7bb0e950cb628e85ec86572d2c04543278b8e436a192c2c30c6d0c862cd812e8613520c0bd42f3a92e042a175d64b02150ba6956818885cb46dc08542e39ed615c2069cefd0115031e063800e815b034c4b485290159089629186b525a20894b759142815b076c96883010fae02b42329311119215b2164c5ad004d08960ed852318da089446f8e4c83c71f5c31681e30c560b2216ec6250c4e036216bc165011e06bc34b826a859b034c99542c981b20c0a051c1f501450b1eb3d8b6b2b1e2024188899885770c6c17d42b992d605ea003c00720810ace00387d08557001c2734299800e261a149c0070c91037600380dc8517001cabc4289800e2e52065c00701950a1e0038930850b001c45a4281800e4ed203fc00700fd09e6003907684db001c925426b800e3a9a127c0071179082e003820a8497001cb09423f800e498a11bc00726e108c6003959a845b001cab94229800e5002111c00728f1086e003938e841f001ca43420d800e5092104c007291d07ee003942083f3001ca3241f7800e51a20f9c00717f107c60038aec83d7001c9c041e5800e39020e6c007271907160038edc8387001c6a741b3800e0d0a0d7c007137106a60038a2a834f001c48041a1800e27ea0ccc007111506260038a4882f7001c4e84165800e293a091c0071109045600388868217001c52a40ff800e283206fc007133d023e0038a408117001c51b4087800e1b2a020c00714c100de4f08cb713bd007606d8c20803303fc0478041024600dc3af8019004e007431786e90936021c026808b01be16c477d8cbf1449037e02696b48117003c00c802701be22a45128a070b9e022a06fc019004e3e7c502808b8a26163a043c62f0dd2126c032401d806e048c06f80ff011e01043af801d030200643af8123006e037c020808f01fe045400e808b010e001ca438643190632fc4cb408b800e28ac0c0810a810f001c0c08edc803b001c00c8027022a39041f39487001e05945158a55146e28344c389b91f16007476e8c8f010d00760038901011605ec6658189003a11345f5401d808e22dc00e8435209906260be860882f71c2c737408b8a26022c2c84165809a) (q (ReplayFast.packedGroup 6 0x37c6e781a9214e0eaa086d45b2d424ad2032c10d001a0b9c2b8808b005e04d4001804300c9056670280fe827721ec3eb86250c4e010c1d28bd303ce0c0a09ac2e70ae2043409a8043053104d6173857100fa043409a8513008603fa09ac2e70ae20434006808b005e042c0c486ff0e021bcc09a810d05ce010c2b8413580fa06a408585b10f0a209c0d38a7900ca164409a849f055214040e28604821b0624173857100fa209c006808b03521bcc0d0934b021616c409d80ff0532144c25c8b7314f2164432c8369021a0adc0ee815889730a64199413b85ce15c403e800d01164d2c085851d014612e432c96e9027601ac19640a3a686110405144b983521bcc25c87a9080512e60d080df092b3fdc0bd40a3a73e14742be9343238e1344256909b028206d4051442785b60b7c0dd81b2846f08dc213430380660c0a1d4c3a903510ec60fd83b087fb02ac24c42bd844608b46ea41f988460af46f596e903f2589c1fe80ab08b64c12238cac702f50b9e006808b0bf60b9c0858069001a022c0d48189011e1254379847088eb031419642e788ea0b9c379839310951256a6580fe88eb003404581890bf6023c23791db03510b9e173810b001a022c42781890de61ce46e792a90cb2066423a808f19662c5a23acc1f03410b9e006808b03521bcc03484750b5e16c4210844705cd11d6034800d01161bcc23a850101bd11d6034800d01161bcc23a8293034206a40bf8609065a0a6223ac0e7038a11c6149832c88d300342fd808a88a710846f544078376101a0f1c48103c5101e5fd86170cc5100e28e8579088e42941318ef31b9e2c7402c84ac87eb3e146e786511b290fc63f2847087b3300c07f43d7845a3a821d8c29919da15c21d7c69f00d50eae7c180fe831b1a34351818c8753378c07f4355a90a023a1a5c2991b950d1e3d4803f06361894062864b294e101c24984f708d10cfe6d396f500090bc618d8f7b0caa1124173c547052703149b4427f99da0592125c7c90f9e36920fcc12708ea2b2a0f1c45500b5077689e9627021d06367e2808e82fb01c4087806082df1ab41f840ab88a6113400540a5908e211422a8b08801b18d41d5820b15ce003202ec1690259003631a820b031201742b883ab0de6068400680a50cb20e9c055816796f2023a055c571034219641d3846f109610840c48821035202ac0a48111020214fc0b784992086059c02fc56d08ca017a0b7c5710b9a13c40b791710bea002c2ad83b717b641a20b7c571034219641d381a908a6059e5c580fe8223126c84c802682033fcc700953b093102ae2b881a10cb20e9c237884b06d210840c485470156009c08681f908420a4c32c83a717bd02ae2628b16814b11bc5ec400d834201742b881a90ba2029400683af10b10036052800d0cb206a402e85710ba2062441080ab09b2214c0fd820d044614746f5824b0c5618b40f191d3001502ae05281a900ba15c42e881a103121bf437d86f5020202ac0be81110762226c46181a90a0a182a088c1a922ee15c2055c5d10342069c05541018ba206840d385b3015722844a283b110b102960d4805d0ae217440c488210dfa1bec36780ab02021f1c05241018d9e15c40d485d1034220840d383b112a2227c2d9859281570624367805d0ae21d5c0038755001a19640d485d10342208437e86fb034e0434055839f076208b44a888ab113e16cc2c782bd034e1444289894f1bd603fc0c681e3075102ae0d485710ba2215c0fd82230a3a4c1c6f5400d835201742b885d10342062441086fb034e0e9c00688590f921d543ab86d1068e0d2c1fa81111289017631a83ab2696082a028c05100ba1bcc02093f307560134590810105ce05bc05583ab100a49940b3899682df1bcc9f98b2101560eac02082b5100a4f543ef92a90c0204c43c180b30fb6400c42081970a8e10f431941018756017402680511f5e28fa02ec05100ba010437982b5020209f40b782190756077413f92f1060a5324178899d147e28d42bb8c9285e30eac542864c83bb1bcc0b7821904fa0f5c97e803f010e0ad4437886910ea0774181855d0ac6205a0eec27d007e021c15a81dd0a521f6c319842905e215bc40b42f1875602ac612827b8082201210cc3d725fa01c403a82b500fa1ddc9f2932f0fb618bc06c8005060609dc8d986ed094a015c263812d10960b4404f416f87ae4bf403880750de64fcc3bb8e0b27ca02243c6831b0d9a3c92080c05d00a2297c379807702024d7c3be410194be04020b3c2e9062e1bd44ce410182de21ba055c9f9043227da03bca5f056a01f4705851d1e3a41cc81980d9013e04042b6816701ea0f4443084ef025a0154824405d80a20ad400c827b004201dc52f935f00b901de0288019004209ec10583d704fa4bf419c8b5880bb297c07a800b10de036c03b405180ba1bcc0288355078e03d41eb83d90ef20bc42018237009a02ac94a8a350fbe0cfc215c2ab27a902ae1aa805d00a203d43bc83d907ae02ac94a8403046e0134bbe8a32846f03d43bc85e10bbd02ae1bf86f500ba01441aa8403078e03d43bc839f046e27cc4d88a23062a44ec4cb80f70156013432744038de60f1c07a83d705e20624215816485e30bc4439840317ea0a92215c0f50ef20f641eb86f5252a022a1aac05100ba08dc92f8355075706240b286f50115) (ReplayFast.packedGroup 6 0x23c47d8b34838706240bd81a1075a08a42e68bde81d3147498c40578e42373c7c28b1705ee1944425805700b20b547a740b9860a070c15a80b901d2015c2e384290e92062c0f7847904564d2c3ed86510a0a07142428bdb0082144418b80670bb114464cb8cbf250d141619380e8899f0c3c035853b0abe2e22115c0e9099e0c9c11544fd8ec249b2267c0b908521d2407485c700ae070c1c48ee3085b0c1c424422b860a070c05c84290e920ad407485c708f21214115839f05fa015c05b9043085a04442258acf0931044e15a8e4d25a22f6c35a8112845708ac18b893913ae27fc7708bd0845726544c689a31322174c115442d838a10b418b898d13224a244d1442d8f8a24e46cb89ec885303a42e383f18166055a189c5d3074e08aa0abc4430e4503a605c81c3056a0c14801813105b60b6405a805b036e1d2205cc1c303420fc415a8305017202dc0748783026209640ab8d2105fd055e07481c302621e0c12c815681d306840e182b5060a037c18981af055e03a4801805b016a0b6a074c3050386068406f8313035e11e41578af5056a121418281c30342037c18981af08f20abc57a83f1017202dc82582b501d213dc425826180ae540c0c4808f0116132458884cf008210b43ed884905fa10a4130442d82ca1cf453e857081d3070c0d080df062606bc1578af5017202dc15a8305085a03a429d8c2d061d10b602b83050386068406f8313035e0fc405c80b720960ad46fe8a9904d7010405b82ff03820c9c076c1e504d503a60e181a101be0c4c0d782af15ea0c1423c8389017202dc07480ed056a14147db82ff03a601ac216811109ae13f40d490190ae2141c07a4505860a070c0d080df062606bc15a84790fb50fc61f880df062606bc6c881bb0a2e031405a8f65200502e60d081c3017206bc18980df098b1e0c05981310b0e09648018af5254d02e618281c3093e15c41578af5121a0ad423c8485016a016c19380ff01720714035897b08d6234408881991605127e1578af5056a11e424280b500b60c9c1578af506fe01f448680ff03ca06a40e28d86890b0b6c467854688f3147409789090173074c05c441b88d601aa1cbc849109602d4183cb1103310abe1cc959285230e6420d41c3819e06040e1425d81fe366432c422b904a2f4210ec29912720c2c47541c3860e29ac0d041ab8726127c425419b83c202e209ec2af0342023c1d0913e818f14742bc8327017a031c80181b705be02460488118818f1ccc063409192220c9c28788750a3a024404381c306ae01ac8018f0a81230c9c2bc8091200606dc05e835708ae3c4c10e82d882330c9c43985790a3a2e942b3856508ae533408c81ab0302400ca7d92272386066a08cc873174a010443a8119034205940c4800d011e52940d74119974a21cc2bc851d0ace159422b94cd00820c9c05990031e160c14a3887df0c99024642f8a5f0a3a0a4482881190456024208ecba526a61dec82841198a3a297c431885f2aca4144048c09119a1031e02d8af50a860524425407f8b8e01642fd8393066202cc2988f0880bf1f1461a842108de031c03f8b0907060e5c465885710aa2e2c2e6849b0932131421a90430a8e0f9402f851080ff30d4063846f109e1f14425807f10ae21645ef825d0f76232c08c8d33148e17ec71e900f0d360474462844d0bb10476237884b0842047423c813d22ae0b140efc43912f904f63e288570f7609449578902823b009c5478362823311bc42584212a061c7408f849109e210fc4628f4a80ff30d42e685d308de212c2108499093601fca81871f089e10fc36b8119023e04f408e89030016232c2a3814308da121498081df0d1101fe26487c500fe141432b8ba50a230dec8a78a088a0b20849988a0884bb30d423784211096126442787c510ae21645ef87bb1196047c5b69503201e0f94523869b174a1762063c46f0842213c3e281991092211412e85cd018e215a12ec8451092097424d84991616583a280c44f093513ee891856484431b1c11044f7a73e376403544f58fae18c43178b0c89df1f646ec812e89cf10d4377449d83763c0424e449f8092127c0d787d9061a504406f91df0ff5127e1828049220e06bc18680de80f301e455742ed86fa127c17688c50016049457b44e3823e1374790812689bb10fc31786e889b318b46e344d3907200e2266c0ff1ad606a223fc3651f1a11fa1b2c7d70c5e049c1b24329893e10d49058027093605a4194447f846a1f9c462847f2b15130e22788c489770bb431481470dd2113c21f8435118a002c1c08128893f18a43b8849e8653002c5ad83288973306407f440f918a103a24fc44f0dd1125e21a849a8923047c013430985560c241888181132e468c4ce44758af242949a1845f174a00fc24884cd09d6143a234c5fb060a0c6441f8998880f1a5c34a81ae87d3136c0d44039888e1b0401c8a6c82e70664424403982e600e41f4865087eb06240b2829919d905ce36083e9088e05cc53687d7018a151c2fe96ec85df11d417743a5aa925b9c17e4303800e354a173c12709310aa623e866082cf125c27b91c0826b06240b3857080ff109483e40658d76101a006c1890de6003404582e70ae201f4234808f0c360194034816502161cf422383f502f601fc09a85870ed101fe223808f1a3a01fc89a81ae826b))))) (q (q (q (ReplayFast.packedGroup 6 0x5a42544003818e11bc2d7805700ee02e40e282192b1e208c3df80030fbe4e2c2c741f194760b8c9d54197a2b6214c2e88a0282e70714141958e818f00c40b9805700ee02e4425822f169a58b439480c7056a0b7c16d831d23be34840cb868504ed031e06385430a8e10e4236939f05be0b6c0d981ad04061a2466840c78fb204bc06392968387009c7f98498806301dc05c80b504520c9c02d8057072e14f40189593007e052c0f88276829715e414480cb810e44aa018c05704520e5c2d7846f0a7a032c03b80b90296070c51d81f30061070e0f887c5038507c65ed8450829751fc05a832700b615e415b8325029613940f8806b0d8e115c1ab850b00163a3c6d040cb80ae02d4193805b00ee02e4065828900820984a3885d104910a262bc851d08be11d45ed86b509f509de93c8805051e1f7c06941c38386289c4f889dd183e2892117c849060e212a114c0770f8a02e40e28057045e16bc23782190452563c3ef953d00cd08a603b8057045e11bc1448af52b2607142e380e30a7208a405c832500d62014346827724f1086651789ff134608646bb422980ee02e4114422f816a08bc0e280770172563c3ef8067052307cc5118a05199e277a144c1c5016a01dc05c88052cf61a341418b6d018a47c2141c7df03e6265c14d8a0484ef49640ef850b094d08be2168bd88203108408881010a7d08a6155880480c30adc4538235072a01843cc812b094a13f20b8c46f09422bd42e48419033208bc0c58dcf045203841ee801302e108be31787611d1a48bc258822f001506de16f81b1036d09ae6e785c715ea0c94118426193e2288c4e387df238906de0db82de84630adc64081b7836e0a2210cc5cf0ba228420e5c84b0e22066420c41c38ba210220bfcc3512fe280a05dca3b197e291202bc1cb00ae066203bc1a101760ad40e1841900ee0da4801884108860fc40bf934b1e3a06a410c823101be09ac0b24219a066151a0bfd003064e03fc1c486590ae2333c0d44077817604c406f81c308320ad40d081a902fe098465e82770b5e0c8441e8aeb055e086403b4277856a4d2c0b2813101be06a442595030de61c7c05a82df05b6050c18e81af055634840df828d04ee3c8a130c0bb0262037c0d081a902fe070c20c857103321c4442582330b5e11bc2e483210ba20a0c00fc2b50af23c74819932901b2116c00f809f00ba159a0e1c0bb056a06840e185af15ea171c0718dcf03520e6409880df02fe098414887db046e0abe14c8282846f04c4ac9803f056a15e448882370a1e021c8958d0f0a7a576c31942918342070c05d8af5073209840b28dcf2b2606bc04581890b5215c2130c1c30352068405d8af5073204c406f817f08de16bc9a585710ba20984141c1c50c11098605d82b5038611bc57a839903524d2c130809308a109862b8818923b6023a0e7d0031f0a1cac22484c116f6151a0e1c0bb038602cc1488130838706a40d080df039e05941308369038609ae7e381ae838702e40d081a901be073c1308389038615c465e80bb20060ad418e837f04d6127a130c1cf02ca06a40d080df02fe02ec0d38173197a21244258119053207140ce865904c206bc306913b06d63f1a13bd13b073e513c73b886e84c302ec0e78173197a212c15a831d055e11e41bf82db093e13dc39980b704c106761fd895f07a239cc13b8e8682330ad4193891119de15e439980f51db624a412882570232067442f828314bd08c618e8478839f037c0d481a101724d2c2b881cf00ae4d2c2b881a101760ad44258b11016a0b7c16d831d1132050c07f81fb053230ac32c913d236624ac08f41438a3a050a0e7c369071242a432c415b85be031e16d81ad036502ee0e781650176106465e817b034202e411880c7064221040ad81af05560a340168c5315d60694678808e818f02cc063829182ae400a063c0b30116212c379802d0b0e243462985490556031a118c1cf017610640cc807d035205ec06f823115ea0c844208f8301fe02f4677825d09ea06dc0d9425d9e3a40cc16f4231839e02ec20c819900fa05ec118851d0af23c8c494423181be03fc0e2851305322b6a0f7c51d11e9073e05d817b03424d2c38881a90ae2073c0f780b303522f64297825c839f4d2c2b880bb03521c440bd81a10172037c0f781ce84531c44119841910822bd415b939303e2052c14441cf97b2212c0e1ca7f0cb102ee0e185712696003465e808b04522bd40718399017602cc14882ab005a161c6298545018f0694218863e817708a457a8399048e038c2d781a9038615c49a5816500fa062465e817b0172037c7c180ff0af202f4677835f0126023ca4281af018e04f42e680ba827b159c80f8564812715e40498b34817705ec0d08659074205940bf81a7011e08c409e81cf19520fbc30580bb06da25221afc91123d24a6452f93530a8108a60e18571269632f47878229016600b40ab82f900b508a60e18571035201f40bd80df075606a40d080df02fe02e41148b9b038615c465e822b909214742bc8929045606cc785422b8a3a4d2c2bc89292822031a114c1c30ae232f49a58f0f02f606841cf83a10cb20e2415b8bd906be0944193805a838705ec0d081a9038607be8b0846e81272f6c04941c383520624410817b03420f640e181a101d214740d4817b075a06248b08b790932) (ReplayFast.packedGroup 6 0x15bc40b9458803b07d43ef82ab0bb201440f882b500061e440fa889903864aac18d808d03c200744ae82ff27660e7c8e6962e811b01440fa803f00061e44a168393037e0164129815f08ce07f42b7808d0872052a0fec1f50fbe10aa0fac1f100a2000c3c8942d0f8a06b40fa8a231466013c6928a311466000c3c881ad0726564ca1682b50a520afc12081c315ea07f4a8391db022107d60f8800300a250b43c881ad0d36013c001879127360e4c0d28df903f9013e02790e12096067c0ed92ab073e51dca668463239a1a2a0f8c1f503e2034c4cb82030556085665c89b084070144001942d0726564c05a8af52a0507d6262805083e709f423e8c8a839b07349818bac83e31a6c3ef805103ba17620f7c003072602d4237950283bb000c3c8942d064e4f6c0a941cf86360ad40e6930302be552497d41cd8c5222647c6801523bd070e00183bb22ad0666870904b07da0f144574051800600ac0284125884602ac092405180a2066451a89b700be473a0ccc0511eee0aac32680511eee2a120bfc51d042904062378100824b140424c8125001505c60bf810180060e0c0b89503020210ca0bfc0030706120422a8a9900b608d414e960108fd05c600183831096540c248843f089e1b7c16288c522ad014602881b90099017e4ce8577145101460cc805108de05c400d857907a6504c475805f29f905c6028846f038502e621080b880a306640dc817f02e201420e5c30927a9070e0018393065e13d42779503016a3c8c3ff80ea82ff000c1c9832f09ea06e446587c5032e05fc39d885126aa1ad402485310dd217242e38f79067a187c29c92588373000c19381b7817a01ba0d1c6b50c5210020ccc00307fe31cc8808af5034a14c40e6804127361bcc6c6819880bf0ecc02f419d939e0deca284199a91a20120b8c3d30bba28240b889d8831701049ea417399da453c2e6839f09365774a8341718e7e05c2028c9cf217a01420b8cfe919bd014652989cf13ca0ecc028415b91f653341ca95c2827b2fc41c482b703722c4484d814103b904de3488996825b0c2c4ea4129948a04665448a52820718a435a81db0a46434a080c11f24b503e611e812881cf10cc17340e1841a0c0a065c34b0311031e39d8b35174a117c80b930701b6338c64884a901b200fc44a40b9887e077a050d16102f5026603a84a8812718bc25586e880ef10d4013806789c604943b04061808251c202ec97f097900c6b3d93f106561a6c91940138386151a001c0032006171c1f8800320060c9c0018013006207149a590030b8e073c03b80b9100a015e155837f008100c60019003064e07142e381cf071201dc05c8031038a563c3ef82908063019cac7401380264d2c00190030b8e073c1c4807701720c9c02b84ed150a00c202bc07d17560714028967b150a1efc50285cf083d01464f2899d139e1e5c5054031a3fa2792009c0032006171c0e780770172004a00dc4210202150a009c32702e5000e03b80b90006106400980b30b0e00b417b87ab003601f49a5803115ea171c071883d0a8a10e4028813706b21294a7b4031802602cc17b802d0f56006c9a582ab00ee02e49a7840a8037004c01687ab000602cc17b82df1132161c098841900ee02e4018846f15ea17242e380e3107a06640d8854500c210e47a49279081607d404f805d025a15ac0ae8102802702e403b80571b9e000c00982b501c62bac57a959304ed004e0018057083220f411985c90316373c2e38af508de01dc05c801b046206dc3eb939f017a004c0b881c501c24d2c07c922f0dd2093421282e10366324413d401b8006015c20c883d0466373c03b80a100d618bc00d8091817a33ba02bc00300ee02e4425950320c61c4405a8057056a0b6c18e814305564b9202bc0032a0602d4425871120c601dc05c809103de0a1c2a38439273e2bac13d40318396000a00ad72d1599000e03b80b900064d2c65e80150166161c016818118a600c457a80e30362151421c805119de024c31940518556102a018c02d01660fc442582f90e6500560018cbd269601f403b801500620ad402882df05b6069418e82ab00ae16bc57a85c701c61f6cbc282371b1a265c4f992131445015e0018cbd269600c400a82b505b60c74155807701722124425811925c900c600a8003197a4d2c03b80b90122015c57a85c704d606dc9cf8439006225f402080bd25c900c6018807c80af024442580570a8d02463ec815b025d015e22184390e664e7c0db4015800632f49a5807d00ee02e405a80150b5e2bd42e380e30a7a14e4063809900ae0104048813d0b9a0924a3840c7a6960ad4ac987db007e2f6c065409980fa2f6ca0887db00d60adc01881de802b000c65e934b1092212c00a811904550056001884b197a4d2c03b80b9038a015c0ce827b056a2f6c6ca812f002a078404c82d30346094412183c9253d015e0508cbd003601da018c4a709e213cca51401b838a59ec3ef821a800701dc416800301ce02cc0988587005a1eac6298057113200c42378af501c606c42a28439018e07c40fa8b3524f2098461a801b1f8507c6026817f03e1031e1cf91b30f3900c6001802d18a6015c3d58899026201dc9a79635009a10840f88fff02fd000e0188057018e11bc57a80e3000615e42a28439273e0b7c0db81b101b22ca42b3809f08b6)) (q (ReplayFast.packedGroup 6 0xc1e1e38ffc860735ac07f42ff8c42114a17cc57909a50bde211849685e7277cad989dc85d7074c5a142e788ae116c9818dc485cb569c0a542e38c360012004c3cf001100d601a81cc85a7569c4de42cd8916016a162c48b091a016a15cc5af00a50486090809e855f5ccc3a042a5877632ba127cf2b1b864a64243824e853b00641434159882a073a061d4cb031102c667c8e6f0b5e02c2051c0c30195001600281588007000c051429b800612b214bc00517a1064e00181928523000c19c4025800600920aac00302a9025600180948517000cb79428980060a2a143c00509fd0a0e00183f885030014469427f8006451a13ec00307ed09ee001923c84ef000c92a4271800642e2137c0050bc509b6001949284d7000ca754265800609b2130c00507b5096e00182f2849f000c127425780064e62128c00305d5082e001820a849b000cb7d424980064df2121c0031e4d08de00296768467001496a42318006546a117c0031f0108ae00284048453000cadd421b80064e9210cc0032889083e001820e8413000c1044215800651ea0fbc00303ed080e00193c283fb000ca6241fb80060b920fac005171907c600283b683df00141dc41ed800a1f4a0f1c00515ad07760028b8a83b3001442941d18006292a0e7c00510ad048e0018122822b000c08a41cd8006274a085c0030215070e00189fc8113000c04441b9800626820d5c00314a106660018a42832f000c5164195800629620c5c003141d05fe001839c82e7000c39b4171800628e20b1c005106d053e00288308297000c4dd4143800627a2083c70d113902c6210801d0162130c01340b180ee00741c0958b06c208d4162805b087e122c013403d8af20a8c01e833b182e02c40a7810680ef12343898076820f07b40e8810680e7000c039413d800620541ea8154823f1d9443d8f42822f000c60a89ba82031bcc01080e38c521d7435680dd8dd637243d7826f0549032e3578451174a117c59a87cd03b202aa017c6f3005e0082061c579000614748a28401174a2cd43e694771db615148b884a909a2142c25691050f6102fe00180050a96083c8a284510af22cd427f94770b5e4182052c0031472083c9bd408d8006083c19b40838006474203fc0411f99019e0018116809f0aaca3840178006005a017c75d0975007608f8b9f00cd005e107958e801f126c21f80e6800b003c001c003000a058c05f8223285a0ad40fd817f04190016001804f002e2b9c00281a90ae2007414c85d103de11bc0a1401d809e000c00b8ae7000a15c41ff8659003a0ae200bccbd002d006e7f48570802f013c0018393003a005c01780a508de10840028165109605ec0c485710296037c03f8017035e11bc32c801b15f215e407f407f856e05ca027c00315ce02fa017c04f031206a42b885d104fe00740bd802f0cb252240d4404f80062b9c002402f800625c4440813c8053038c51d401d80062b9c65e80bf000a005c0d48165000615c41c9879100520f7c0c48de31baa03fc1cf8975003a2572014c0050ae20ad400b80030f2222640e18659104a0e4c0b28195011e1d1401481dd01fd00a666481a8802f00a401781eb03f6005c0f2402f82c6000c002807f009e00bc2b8404f80fe00a4002804f0186062203fc005010601fc04685708187040407f407f800a01fc0478029019600a400280ff02ca01fc0478745053211cc0b896530cb1020e00280830ae202fe002800307260372041c00500fe023c041818900520d2a041c0050006020cbb785708107213c002807f011e00a407f8165053211cc0b8828080ff0014014807f011a15c41fa807f00060c8c081407f8052001414c80ff0006020c2b8807d01ba144c584807f038a030a041c005010606240d48029017e03fa080c1a9017f378c0b24083800a05ec00180830ae23afc01480ff0006071406f80bf031611bc08081ab1f7619620c5c02912f603fa0b1cae70005038e51189c92912277a052c003110202943948b1103c63142014c003072606e42bc8327285a564c9ed8264800b058c001800510ea327c1a18029060a09dc001802906362c845998af504b6095c071839310ea45f42419411200a478c3eb8bdb05bd058e0018005065e00a60018029164102360018d8910ea0f1c43484f9002e02348e1877d269a0b3414b926f2d82575a046c00310ea0c8c1e38d8910d213e47058f3329ae3d345678163069a0bf47b6841106a21bbc2638b08802f000c1918d89002e076c48e4083800621d435a8082800b32f40028a531476062c046419586360ad40e681ce8317000c3c881a5063650b41c98131016a30e452684f51532540c57a824d04a63e340af414b8ff64ef40ca91de811b001451d8a2f14a602340018393058102364d1918d1911001665e800480eb4c0c1d240519046065a027c6230e2e3472002c00300a248540028a350fbe017c215805100061e44a16800500be28d43ef81ad00ea013c0c5407580a2000c3c881ad000a50b402f8a350fbe06640c5400580a2000c1c9813103ea0aac00280d3042a265a00ec27125f500160f8805100061e440d287df003a00140268c39155a28f2002c00300a21e440f881f5056a22640e192ab003a2c0400281910575001602881f5003a021c01f800306361e4415a8393037e00148d8825301b6057c03a846103fa) (q (ReplayFast.packedGroup 6 0xac7bb40478ade00a42a584bd0fba0c1401586c7231a02f4037850d08860d5c85285450b5e31c427b400180ce01fc00086b905dd00060148143060a04cc15a87f90a961f743e2813f01a63dec4cc89a311aa26544c486130b62249c143837307461c6444f804706d222e4a1c81a511320004320894f086207b4852824b05361cec0544143863215dc4d74133856a390c1858f7b259a4f1402d825302be11349af407f856a15bc36382e700de1434221848e80cf01fc3ee806705ee4f52033c07f026500f6197806c805300a42fd803d02e2019c54281aa80cf00f401480670eca05c41078c152b1e052c2b7870704b6117c82885290ac9019e01485fb007a050c033418b8842201a0a1c0290bf608c401e8195031607f40a18029032a065c11c85d1044905be28e816e846300f40ca818b03fa050c014819504720734065821b12d5032e210845102de032c1184239832a394410d82968457227c1da89511ba9062e01e81710052062c02481168347066c0974177863605da0c5c03d032a050c0148197031617440d1822592d607320d1c31b006a394423b8353033608e20c5c195031607344b585cd174a086a0c5c4210636068c0bbc3531b29047e21094df09be0b342a340eb8092047a046c4230eba18a44038f2301d60dd44b3843f0d5e05dc281403d805217ec0c587dd009e00f40468280807b00f40c58029023a099a046c18b011a00f60c5803d044a08ac17987dd065108ae112803d03160f0c172803d044a062c0148ba50b9a08aa172c18b0fba0b9419283298302013a192c03d044a062c179c7dd00610b9601486290fba117c2bc851d2b9613ea140c18b007a1f740c0803082070c740814225831600f43ee8029015e013a089d2330e060caa057c2b5063a1ad40898e4d205e412c0ed8103071a4b04b93816b044a09ec23d80ae807b00f42fd8028807b062c3ee804f007a00a4130c11d1075023602b8fcc807b00f40c587dd005217ec024804e807b0234140818b005217ec010803d1076067615a930719dd00f6130827f1f9a067434d803c84c315e469f82611251068e15a819f00de112c2218507091a135a046c18b0fba00a42fd804f005217ec0d1808c850710843148059091a0ca204ec42101390a06014802b056a03dc14086a71b5e510c32e428183163afc133c2ab1f9909862d782808467076c18e8062846306cc1a940f381e63f4a0fbc5fb056a0604059831f07363b3a0c5c029030720ec05fc5fb017d00de01a86ad056a0c6c1cd85fb071a350ca1c8341037e094c0af4035856a03dc1f54029806a00a401b819903560a445f44129831601f201bc0370fba0186a38958f0d1a0bbc02640378fba00d40304029808a00d401481ab0332083c5444029806a00a401b87dd030604a2022c4470166161c84a8549025e0fcc8ca8044805307dc014802b04ce20ea0fbc0372049064e3c68bc3016631d4a59418b84660bcc2d88a29106627c201bc7dd006a2a040304035806a06640cb818b02961a6414180370d722a1a0c5c035032e00a40c9829103ee1aec0dc807d043e07341778f87031507de01a81930522005a0c9ca81006f00dc01ac83b1f9a1a34177803482531f74014819300f9046618f82b50f0604c405981b504f646c40978547088257d201ac029003200d4010807d144a16c414040a58086013201ac0290032008403e8fcd0d220292014c035023206640ca82310232065401a81fd005204a435c844720f208645e681d0825304640ca8035038600a409481f717de0864130412983321ea417241198fba0464192812885a71c3c31184dd273e1f6c21981b5208904663ee803500520c9452289eb13fe28bc08c89d51fee4e544d18a81137904664ff87dd0f520b4a01ac119032a0ce401a827706871f146d48196806b04640148961029606540a18199006a04640cc802912c2052c34c832304b6201219cc119067206ac0cc802917d2096c0eb8290867b048c210819903561a5402a865508921234611853e867300a408c833902850cee21195e8867306644b0814b032a0bc401a41198fba0c945228119064a00a44b089bd2986291219bc1bb09690c96192883a86630ad418d8f7b0caa1124398810d26d214341a3432789ae106c2a3410d86361ae415a838b02190bc618d82b508420bc2192c91f0d1a0bbc01442a78cd626da02ac31b056a01541c896330a2e0a9a161c2c309aa100a191c9610a3a0ad418d8f7b0caa1cc42248263067d0c8619781bb1f6602d47f8849c85e33dec3988655091a0bc217bc9e10d321a544d3896113c9075e198857d0cfd01fe4ee85771c86263201ece5b13bd00a6046820f006e00a41474037841e0bda014c07f005200dc041820f03025d643488a4506de28940eb8b72805301fc191832101061a34020803d0052083c3488a25133215dc1634323841e27d49a289f2864301fc0dbc1b70617123486d407f841e01fc17bc199268a05c215fc1c105770e7c15d41f3891a02ac17b407f841e01fc147413f83e61e0a04ec2b520e63c7403594b280ff01fc0c08083013a2e1a06cc31d056a147478e87db20e640cc27a80d90966027c09f817e80ff15e415a806f05ce0afc2218b291b42036c25484eb105e01fa156c9f513e627c4156898e857f15e415a82bf05ce02ac6d0424f8112093a184c0850115) (ReplayFast.packedGroup 6 0xcbc078806f056213d427b843d09565752014c001056e018c02781ab0052094405986a100f6052a014c045041e013c014802b03fa51c205bc2b70c521dbc0a385588077281c508803b141102ce0318041150202be06382a680f70cd4036404f808a01ec014802b14d61f74031804e815b12342458f5b190101ee022800100f602bc0318131070a02b402682ab276d02be07b89091bd502b63c188a3191602b40f081be81530adc21087da80f7011403d804d00c601049db407b808a00a43ee8001056e01ec09f8186814b18c41b240978846045415b8623003a38a406e825f01561b94164407f856e188c0f496a50ab100b601684331b79018e02280290056018c0b881fd022d018e015802900c629ac03f816f107501fe014807e80c70c7c0148001056e02cc3c190091d9e01340c88063015101fe1078186809702cc21085872c6a1514245848d0872016c64081b1024e0e52016c01d005900fe0d6804a805b08f492d863123521c4c273402b81de00a6aa9800180520c14015802d0e92033c00081bb1b22145c117814902fe095417583ae80030004016802b0052070c18b81b8800300a4015802d043600fc014802d00560004067874906fe035c0e9403f8ade00a4015802d019e1d241828001009a11e415a891101ea2c9497e83cd05f900b6014802b007e29ac016880d023100fe540802d830200b4014802b03fa00ac1078129000100b601481810002006413e802b03fa083c079807c805700a4015802d060a3ddc01f82b51ef6195405e8029005a00ac03f80011eee2f0c05b807d096e025c18c89aa810f1e341e382b51ef619543988cb3089204ec15440678bf60cc201fc029005a00ac0f680011eee2f0c04a803f060a01fc05280671a5a15bc02680db2766244403a80870995029603e85b10fba0a72015c045005a00040c9802a805b00b41908961007100b601680010052029407580ae814b00b401480a5015f3afc87f948d005200b410e800100fa02140cb40a5805a000401480a51d7e034c10e80d7291900b610f802d00023afc15a830716aa010402e402d80020ad41838ebf16aa0104014830508f20f1c5928c8717860f342b78202800300a401680010e920114014802d00021d2453580b3056a0c147678029005a0004535874902621e0c12c817f028a09ec05982b503fa0c142c38d630a9212241cd8136800300a40168109019e087c014802d0212033c00080af025b029c135831704d9042601680ee818f1a5498a4067933a0c644db405f8ee2113c49d402d80520004033802d00be031c02685fb04523b2c23489b2818f0c147bb82b51ef6195405ec2c30615017e0338029005a00041558229009a01fc0f682ab1eee025402883050f8a1474114805f0266050c1348999018e136a016c067000200a4182802c80bb0134101402d816600ac0228587058200b43c192cd071e34840ab844305f612342a2827f073e0172033c06721ca00a408480bd009a000410781ca8223012405c82830c3d02f608480670d6a117c5468579017a10045ed92d300dd0426033800104fe43841cf819f03b61ad422e81090d11019e000827f00520c143e28ebf00ce08740cb80cd03761b046528275259a1f543119357088a0f9419b84c909aa136c08840cd849a0c441364067843e3afc0008041048609b42bb8202800300a40fb8067025a033400041098e76078a066c02914d6033c06681f080cf04240fb8066821300040fb8029060a1f14015918d043a065c068c0d105461abc0248139044a4b34037861f1a86042422c8a9d08721e7c3438493048a08140ff901105c10896097850d08861ec439d84db091a0c9a110c7670a121ec210ec1cd062206e2068c1d501a107de0008029043a08cc11086a303ee1d22110c029043a0c1400082330e920ad40598ecf03c2018a10ec001043a00a420b8305006a05de0cd812f02ed0876728800080eb0ad403a409582960c640dc40018052000404a812d044200a409681f1843a07c2110c029019e29ac03d857d26864e7c20e8da10b9a07c2096c12d13fd086e4cb831713e5029e05389fe83a7266418b89f4812b0004014809503a607f60e183150295074e0008095026d037635c80dc826f00a43a4811903a600a409f8748821b0ab418b81371331025600080290f52025407782ad062e268c4c689950626264204ac2b500521f1406c807b055a0ba418b8999134652ec4c6400180020664014810d03720c640a5896102e21a4418881cd012a0a449ea410d800200ac0868ebf00560ad40ca813f05821e0c10d838f1a420aec14b41ed93620c644cb40d393320c444e540bb8f8a4752028c9bd0632268a000c0510002019e033802880030144000804d12c200ac0f640518002014419881d280a300040268961017600044b08051009a1c12028c2b500de00a41828f7b0002034c4b0804d0fba16c49ea868d0a1a0a1c15187c5173e1ec439d805081a70bc4069800103a7013405440d380520c14023c2b500de123423c82a30886151c06982d50442074c023806a81a711e415a806f091a110c2a384f7008f11ac08840018052011c03380470002258406981ed8fba0b1a0cbc9c706222652069c02b008f0004023832301531f7493c93d480ff26bc18c8994808f0ad4173857900de1434221882e800300a4000804700cf)))) (q (q (ReplayFast.packedGroup 6 0x5400881710d22066200ac0150022010400080330032009401e40338066005441d801100520432019c033002a004493c8041007600f61078011005259ec0648294807715e428e80110d1a000415b831d001222c47b0800b022a142c9af84f90f5a05340b94033802a004493c8041007600cc00a8029041e0134b3d40338022010493c8015007600049c9820f0d1a0adc18e803f08f2045401994fb05b602d40358b9f00b610e404984ab0a1a135c3db85390422059a019c0110d1a000415b91a908861c4c28687ad0ec200f40358033024100f600091a906d212ac15c84d6807700049c9851d009e41c4011c5790a3a00443468001056e058401191a900b60504779962715ee10e41f1816b02a1008e2bc851d088614342a2835700d5005600892790082083c346802900020adc63980f100de0ac4286806b06ae013401182c6802300442fd8059002a00a40dc81c3062e00ea00ac0590332000400a80111ca600f40a5805103a20094138861b226a073202cc06d00b2000400a802500525032036c001056e00443118cef01f5017615b83d11a8a32742ac94d702d2085a02cc029002200047298015019a01461e0837d056e188c7328558807b005443d801900020f041e58b5d002200a4010ce5706fa0adc209957b054239c408782df016a3d3a00ac0150bf6004200ac029002a06e401081c3062e0054014803b85222012010c015032a008413b83430042005400880011ca6065401d821500020304015805d024a07cc056853d023d00ee01480011ca6025419e4021802a00440008e530296066401081cd0392095c31180c126d100860108015002200041be819507763f84a5387310686031439d80790431008600880b7000100567e68305002200a400082b700b20204010806d1eee1d2400a803c80433f340088029017e3f340408059002200a400087c51ca601447bb83bb01ae008401d83e519a502060088029000203d4729808105fe3dda07ac011005202fe3a4821f019d0206000830500520adc1be8e5317ce0b6c7bb80c5077602fc98482a500420204adb810e80b33f3418280110052000415b80651eee1d247f0837d0e620a4c16d403d856e00f41be831b07763f84a53943900b22dfcaa481b525f65334120840d06c60574095403b8076282a06dc48d08d6126a06bc02900020adc1be8e5306363f84a538b5712ba0b6402c8655018a4b6c0da815f0a3a133c0918ac4812f0adc21180bf2dd2189416e8127013e09cc19f82d103f2589c1fe401d8e1e188c7148bef003a025c09280ab0592131c8d4405980b206f48d5406583761aec03281750e6202d464040bf884637aa05bc4210152185c06280ad0a8d01760008e5300fe0086000802b06fa00a4a1c831b07764c2423e80810601004600880290522080a008c05d0002008405f8011004a00a4a06800100ba008405f8011004a083c0149181014b0df415b832f09de350c3ed401180fa0adc31480b70ede15641458ed911da0f5400840718c520adc0d681d51721017602e820f0052000406b805d041e00a4052405d80ba036c05f8021041e00a400080f527e2147415b837d065e03c403791011a860b6c035843d08ca10bc10982070946131c462877f061e103403880fc81eb008405f8001056e0c7482590e11ec200241cf800b08ce58bc857827e81e7108415b837d065e03c403780bd09ee11ac0ef40eb88420c740098deb1a8612348d440dd8842000401494110152067459a830b0c5646a40ad401580020adc99086290052156411e81e1033600543d082cf06b9036e00082b700424c8402e40bf817e083c01480db0149004e2108d9528222f6c31581270025036e05f8021041e00a411993f0817f008406d8049005202fc114404980020df401482b70d5e0cbc078806f18e60a8c0248d430442231403184be81b70004010820f005204e406bc0832301034eb998079028e231415880b5055d02fe05f804c819b00947bb8fcc814b1d24a38407388420adc1be80a904ba226405240218052008410780730e920a3a063c2b7084201dc00e91a9227a226412e40b38a3a0adc03b801d2352589c89e8125046a0b32039c029004200040418f7700e5029e1be8367077e03e2041c37d054a2264a1c402b877a08ec1e5400f88420adc18e803f2b260b6c27a800f016a13dc747805b087a3d442fa402180420172011c001065e44041be802907764c24040802304020b2a010c001004200ac04180290002009410793f08107031c000402b856e33bc03e837d065e03c40218f7b16ba13d4319818f025500861078029004200ac096947080570084014800100560334041402ba2020eec059820112b900861078029004200ac9f8831d0052000415b9471014e0ba427081d28057008410780290002013c9f84021804200a400082a322020694015939b0166020c6c6948c81670df41dd8974804300a405987850042044c101402181661c0c51887850042083c0148001009e034c0668a8881a7000415b851d19de18bc3189033017a031e00c824e817b31cc15840b38042083c01480b3017a48cc10140bd8052000402790ff28e102ce010808300ba00a4000802b009e033a03dd39301e244040a982b080c7395c5f2404f8a3a0adc18e803f1bd61e2c31784f505fa40cc1a7402b8a3a00049c982b706fa) (ReplayFast.packedGroup 6 0x5ec111830d2912003c47180fe801f0004008817b0cb2022c1078003011a062438c801106e20dcc00a83b303ea07bc1154009800e0014001831b02ee000c18d83531945001e0088001035219642b8800501be001c0d08009019e416a004c2330005001e0008011000606a42b8832f082e088c0684005800200441078009002200040038571000a083c00181a9022a003c2d88cf90de6038c105400f809600040088659000a045400381a1041e000c0808dd6800f03bc002c001041e554c003800f0032010c13c81eb0009003e000800702f6554c32c8571006206a2003c03500070004008801f0342001c03e81a90b62003c00180450043000414c81a901be0714688400380020044003800f00fa06a42d8801f03420064006851d000600840168659056e01946bd81b3018a0b6c1b48162805b37a400840218002004400f81a10352001c03e85b1003200340128de90cb1005e03e81a90b6200640068016803f0004003801f00660794007896110f600640c4808f005a00dc142853716ba0f0401083ca806f0044000829900fa06a42d8833300020b8a016c31b010d007e0218006803b037c0e28ada800b000403e82850009005e107814e801f083c0008011000e002603e81a90b620064006814e800f00440008007001215c410683e88013002405b80010ae2196400781a1041a354c003c0010ae2002406a8006801f00042b8800f000e002432c82f108e1003e00080170e76003c2b880110002133200bc2d30011003e0088001001215c41068423001e005c00e8007012e0f5a00bc001001e068432c8041000219640048571067605ec56380090e760b4a007c001001225840d7857105e2075c0bd80df001e19640168189031a0bba007c001001225840d7830d011e07242b8820d15e100260008009001e005c047820d000203fc2b8915b0002083c0458571034200449e487590eb600dc0a7805306ee007a01bc011002a16dc2da88a1000203fc2ee8104803f0004008801501fe041c1378944801f0044000803b002e0684047808b0ae2003c0d780c7124e071c01f81a8801f00042b880170076002407f804b01be10840d0808b0352486c0bd831d1162007c01b8077059a003a00fc00101fe023c2d780c3001f108403b91a9001d00260008017034215c40d4800901420004008808b035200242d880370a3a00ec15b878b1e3a3c8c035809f0236007a004c0110002005c0d08009035e022c2b8808f038e249c0d4803b016600fe000808f0ae2062431c8001002215c40c4808f041e0a1c00880150b7616e445089450bae372a004c0010022005c0d081a90076022c2b880090b6200dc02780a08013000400b803b001208b405980010269002601d82b7063a00247b0800b01564d7a01dc0010022005c0d08659008215c40d4803b035e00fc85980de807f000432c857103520e9c01f8001035e04fc11f4041800203842b8403b800219640d0857103520e9c01d804101b200fa020c0010022037c0d084950cb100ee0008659034215c40d483a7007600fe0ee80fe8077000410780e90b5e099200bc0110002005c0458571041a06a42d88037007600040d485d12aa600a406f817b03b21cec1d580410af200fa020c5d1173e1c5405a8237056100fe28e807b06fa00ac069862f09ea12bc05388990016089c376403b802e00042b881a9011e083400884db000219642e887590002022c008801502b100de0008011174e062200bc001002e022c2b8808f005205ec01b81af0d2601cc7e28188806f000400b842106fa0adc2b8820d065e03c4880806f05b6123403b830f09ee05f407e80db17ca17341cf81ce8053554c1be83bb2612018c04140178002005c142817b0cb206a42b8808f005206bc27480df0063390c25c40298002005c0bd8659035215c40db84b8802f005c000808f011606bc34982b50ae2083404e8189000e35e415f8b78804710849de9635091a4b3200bc31b008d005600081a68023042c000c0110002005401f8250802b00fc0008029052200540dc81c3062e005a00ac0150bf60004008803b03f5000600a85fb004600441558029002a000401b81b306a6114401840378046004415580151ca200c6011802900021d2441d4001804600441558029002a00041be80371eee060a011c03f004600440208057002a00043ee8029014a04740184041802a17ec02080230fba00a4024804d00a200c400a802900020adc69f8b35174a23ec0b680992e7501460118011002a43841cf819d056602ec13f404d80920054014800101ba03ac0184049802200543468001056e0df4078832f220201bc05e812f1a8601ac091845903be10dc2518211081d010600a8023020600043ee8029056e4c840188001002a01c409782b700de02f4221806b095625f2011c023007f17ec00a40238002005401182f50052006401280cf04c1008e01d8015005208cc0678b87002a00ec11980110d1a00a402680a31a7e0a7c011403d856e589c57b8b8f093100ee00a8139009100ce1e48c48802b005400880010066066434a8699035601940a54033802a0044019803b007a00e4057403d80661f7400a8029000201943a4806080770054008868d0052000415b862306920e1c05a84270e5a41ec05740338fba0054008868d0052000472980af05de019c7bb8060802b)) (q (ReplayFast.packedGroup 5 0x5ec06f8007002e0682003c0090006108401180070c520df401582ed014e048c14591d700160614775805f089e104c12486f106b6009a011c0010032002400080110cb215c4107842101724e7c01480df004658d46be81a08053002400080b9273e4c8407f818b02f6001c57c81ae800f002400180070ede00a4354809b09b243940aa813d07c100a60008011000a0054003c007004317ec004401f80020062003c001000e006600f808a802f486c0d44007802e0064004810300e2002405c806b024e001c1ca82c4803300140088001002e068400c808a802f00240798111001300040018009002e008401c81ae80430004002818900420d540bd400980020084004802902f201fc00b4029802e188c3608a6e804b00040029419034100860108017056a0024223802900060044000807d035202242d8802d0cb20094311805c805b00040088de9034100a6000800300221bcc03483f317e500860028001011e15c43a280170012068410f81af080e0a343c480030002004422381a90de601a413194df163a0c0a00ed53503410066a9a8658802f000c0088001000a005410440098002023c00c801700120014000817b03121cf430d801d000600e200ec1af080e44d2004c0050002000c04780170012087c203878d038200640768bc305ba328a00cc0090032005c010800100fa05ec00080ff0a26011414c801c8043005c31180190121007e0d48005010a004200cc009056a0c6c3c680170c460c846ca851d1b0a079c8d395f3088e0fca00bc00500020044004801580fa003618481a8801300140088001011e15c43a2820d0352136c0028011000200240bd81a9011e15c43a28303000600042108209088e023c10682f9061615e419681af09be3bcc0e48ff105ad002600180010246082402a86550022000400281a9011e15c43a2830b06050016001800102c9000e00185fb0022000400b8004800f00041168223084215c400381270079001e0088421235247542e680db01cd00160008571000a037c00181a9001205ec00381a1243603fc8b080ca800f0004004817b0352001406f800d01fe3e0c0008011002a000c003820f035215c401780b103120f9c1a2808b0e3233e414485bb06f2091c21080a928222f6c158400d80220004003837d001206a4002820f000614748b1800d1cde004e28e91630152504459a862b02b5002600080110352001c002800300520684004800f0b620082007c421031602a4a08801317b618ac246848b024e0e5402d40099ca2000a003c001002219642b8800501be06a400381af001242cc0d040098002001c0d781a90cb215c400280df0012) (q (ReplayFast.packedGroup 3 0x17ec00080050022003403e800700060044000800b044615c41ef83e90002001c0018015001615c41ef82bd00120004007865906fa002c2b895530026000400283a90029003e0028001002a002c00d817a801700242fd8001001e083c2b880110016000407281a8801f00240078009000200442b88659002e10ec0d7801906360c7c0d080df074e0dbc0124019802e00246d3880d0a3a068a00bc01f0042004400280010116196400e8001000a00541d88009063601d42268ba4802b001c00081888017001c0088003000201a2003c0090bf600140008011002a000400c80090002008c15b85712642003c05c804b01fe) (ReplayFast.packedGroup 0 0x12))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476676 : (runProg 6 (evenMask 217) (s2476676,get4 s2476676 0) p2476676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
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
  intro h64 h90 h100 h106 h112 h122 h123 h125 h181
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u181 := posOk (f:=f) (i:=181) ((endpointIff z 52 (by decide)).mpr h181)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u36 := (R u100 Z1799 100)
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u205 := (R u181 Z3801 181)
  have u207 := (R u181 Z3803 181)
  have u211 := (R u181 Z3806 181)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3877 u212 212)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3462 u208 208)
  have u148 := (R Z3508 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3594 u212 212)
  have u160 := (R Z3614 u206 206)
  have u171 := (R Z3718 u208 208)
  have u173 := (R Z3738 u212 212)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3786 u208 208)
  have u184 := (R Z3826 u206 206)
  have good : Claims4 f s2476676 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z3076 u188 188),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z978,Z4123,Z978,Z978⟩,Z1622,Z2440⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3305,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1156 71),(R u100 Z1837 100),Z2639⟩,⟨⟨Z574,Z3933,Z574,Z574⟩,(R Z1373 u123 123),Z2025,Z2762⟩,⟨⟨Z771,Z4011,Z771,Z771⟩,Z1510,(R u100 Z2258 100),Z2857⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z3116 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z999,Z4139,Z999,Z999⟩,(R u65 Z1675 65),(R u121 Z2516 121)⟩,⟨⟨Z421,Z3373,Z421,Z421⟩,Z1204,Z1869,Z2665⟩,⟨⟨Z618,Z3953,Z618,Z618⟩,(R u90 Z1405 90),(R u121 (R u106 Z2098 106) 121),Z2790⟩,⟨⟨(R u65 Z837 65),Z4030,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1535,Z2317,Z2895⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3200,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1053 u69 69),Z4155,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u106 Z1727 106),(R Z2565 u178 178)⟩,⟨⟨Z487,Z3690,Z487,Z487⟩,(R u121 Z1258 121),(R u6 Z1920 6),(R u100 Z2689 100)⟩,⟨⟨(R u70 Z668 70),Z3973,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1421,(R u106 Z2165 106),Z2809⟩,⟨⟨Z898,Z4064,Z898,Z898⟩,Z1564,(R u106 Z2362 106),(R u57 Z2918 57)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3246,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1110,Z1783,(R Z2592 u122 122)⟩,⟨⟨Z524,Z3911,Z524,Z524⟩,(R (R u90 Z1321 90) u122 122),(R u7 Z1976 7),Z2738⟩,⟨⟨(R u71 Z720 71),Z3995,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1477 u125 125),Z2209,Z2835⟩,⟨⟨Z939,Z4084,Z939,Z939⟩,Z1584,Z2398,(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3096,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z982,Z4127,Z982,Z982⟩,Z1631,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z368,(R Z3314 u112 112),Z368,Z368⟩,Z1174,(R u100 Z1841 100),(R Z2645 u123 123)⟩,⟨⟨Z578,Z3937,Z578,Z578⟩,Z1381,Z2040,Z2768⟩,⟨⟨(R Z790 u112 112),Z4015,(R Z790 u112 112),(R Z790 u112 112)⟩,(R u90 Z1514 90),(R u106 Z2265 106),(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z3123 57),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1003,(R Z4143 u112 112),Z1003,Z1003⟩,(R u65 Z1682 65),(R u121 Z2525 121)⟩,⟨⟨(R u90 Z453 90),Z3384,(R u90 Z453 90),(R u90 Z453 90)⟩,Z1213,Z1883,Z2677⟩,⟨⟨(R Z627 u69 69),Z3961,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1409,(R u121 Z2106 121),Z2794⟩,⟨⟨Z858,Z4035,Z858,Z858⟩,Z1539,(R Z2326 u125 125),Z2902⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3207 u122 122) u125 125),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1071 6),Z4159,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u106 Z1736 106),Z2570⟩,⟨⟨Z501,Z3866,Z501,Z501⟩,(R u90 Z1298 90),(R u70 Z1941 70),(R u100 Z2693 100)⟩,⟨⟨(R u70 Z676 70),Z3977,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1451 u157 157),(R (R u106 Z2169 106) u122 122),Z2813⟩,⟨⟨Z907,Z4070,Z907,Z907⟩,Z1569,(R u106 Z2374 106),(R u57 Z2922 57)⟩⟩,⟨⟨⟨(R u71 Z303 71),(R (R Z3259 u123 123) u125 125),(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1127 7),Z1798,(R Z2616 u179 179)⟩,⟨⟨Z533,Z3921,Z533,Z533⟩,(R Z1346 u155 155),(R u71 Z1991 71),(R Z2747 u125 125)⟩,⟨⟨(R u71 Z727 71),(R Z3999 u112 112),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1481,(R Z2220 u123 123),Z2839⟩,⟨⟨Z948,Z4088,Z948,Z948⟩,Z1589,Z2421,(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3101 u122 122) u123 123),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z989,Z4131,Z989,Z989⟩,Z1636,Z2488⟩,⟨⟨(R u65 Z402 65),Z3318,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1190,(R u100 Z1847 100),Z2649⟩,⟨⟨Z596,Z3943,Z596,Z596⟩,Z1385,Z2064,Z2781⟩,⟨⟨(R u65 Z821 65),Z4022,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u90 Z1519 90),(R Z2299 u173 173),(R (R Z2885 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3179 u64 64) u190 190),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1035,Z4147,Z1035,Z1035⟩,Z1693,(R u121 Z2532 121)⟩,⟨⟨(R u106 Z460 106),Z3546,(R u106 Z460 106),(R u106 Z460 106)⟩,(R u57 Z1231 57),Z1890,(R u100 Z2681 100)⟩,⟨⟨(R Z632 u69 69),Z3965,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u90 Z1413 90),(R u106 Z2148 106),Z2801⟩,⟨⟨(R u90 Z876 90),Z4041,(R u90 Z876 90),(R u90 Z876 90)⟩,Z1544,Z2332,Z2908⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3231,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u70 Z1093 70),Z4163,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1768 u36 36),Z2577⟩,⟨⟨Z507,Z3901,Z507,Z507⟩,(R u90 Z1307 90),(R u70 Z1949 70),Z2704⟩,⟨⟨Z686,Z3981,Z686,Z686⟩,Z1459,(R Z2193 u171 171),Z2818⟩,⟨⟨Z925,Z4074,Z925,Z925⟩,Z1573,Z2385,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3291,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1142 71),(R u100 Z1829 100),Z2623⟩,⟨⟨(R Z551 u140 140),Z3925,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1354,(R u71 Z1999 71),(R Z2752 u125 125)⟩,⟨⟨Z735,Z4003,Z735,Z735⟩,Z1490,Z2229,Z2844⟩,⟨⟨Z952,(R Z4094 u112 112),Z952,Z952⟩,(R (R Z1612 u64 64) u160 160),Z2427,(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u57 Z3106 57),Z35,Z35⟩,⟨Z994,Z4135,Z994,Z994⟩,(R u1 Z1644 1),(R u57 Z2497 57)⟩,⟨⟨(R u65 Z409 65),Z3327,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1196,(R u100 Z1851 100),Z2656⟩,⟨⟨Z610,Z3949,Z610,Z610⟩,Z1395,(R u57 Z2081 57),Z2785⟩,⟨⟨(R u65 Z830 65),Z4026,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u90 Z1525 90),Z2306,Z2889⟩⟩,⟨⟨⟨Z141,(R Z3183 u190 190),Z141,Z141⟩,⟨Z1043,Z4151,Z1043,Z1043⟩,(R u106 (R u100 Z1721 100) 106),Z2559⟩,⟨⟨Z478,Z3642,Z478,Z478⟩,(R u121 (R u90 Z1251 90) 121),(R Z1901 u69 69),(R u100 Z2685 100)⟩,⟨⟨(R Z656 u142 142),Z3969,(R Z656 u142 142),(R Z656 u142 142)⟩,(R u90 Z1417 90),(R u106 Z2156 106),Z2805⟩,⟨⟨Z884,Z4045,Z884,Z884⟩,Z1553,Z2343,(R u57 Z2914 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3235 u64 64) u191 191),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1100 70),Z4167,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1775 100),Z2586⟩,⟨⟨Z516,Z3905,Z516,Z516⟩,(R (R u90 Z1317 90) u122 122),Z1958,Z2730⟩,⟨⟨(R u7 Z706 7),Z3987,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1466,Z2200,Z2823⟩,⟨⟨Z931,Z4080,Z931,Z931⟩,Z1579,Z2392,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3297,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1150 71),(R u100 Z1833 100),Z2630⟩,⟨⟨Z557,Z3929,Z557,Z557⟩,Z1365,(R u71 Z2004 71),Z2758⟩,⟨⟨Z751,Z4007,Z751,Z751⟩,(R Z1502 u26 26),(R u106 (R u100 Z2251 100) 106),Z2849⟩,⟨⟨(R Z973 u148 148),Z4098,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1616,(R Z2432 u112 112),Z3072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3077 u64 64) u188 188),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z979,(R Z4124 u112 112),Z979,Z979⟩,Z1623,Z2450⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3308,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1158,(R u100 Z1838 100),(R Z2641 u123 123)⟩,⟨⟨Z575,Z3934,Z575,Z575⟩,(R Z1374 u123 123),(R Z2033 u36 36),Z2764⟩,⟨⟨Z777,Z4012,Z777,Z777⟩,Z1511,Z2259,Z2858⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z3117 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1000,(R Z4140 u112 112),Z1000,Z1000⟩,(R u65 Z1676 65),(R u121 Z2519 121)⟩,⟨⟨Z448,Z3375,Z448,Z448⟩,Z1207,Z1879,Z2674⟩,⟨⟨Z619,Z3954,Z619,Z619⟩,Z1406,(R u121 (R u106 Z2100 106) 121),Z2791⟩,⟨⟨Z840,Z4031,Z840,Z840⟩,Z1536,Z2320,Z2896⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3204,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1054 u69 69),Z4156,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u106 (R u100 Z1730 100) 106),(R Z2566 u178 178)⟩,⟨⟨Z490,Z3696,Z490,Z490⟩,(R u121 Z1260 121),(R u70 Z1935 70),(R u100 Z2690 100)⟩,⟨⟨(R u70 Z670 70),Z3974,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1426,(R (R u106 Z2166 106) u122 122),Z2810⟩,⟨⟨Z900,Z4067,Z900,Z900⟩,Z1565,Z2363,(R u57 Z2919 57)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3247,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1116 7),Z1784,(R Z2593 u122 122)⟩,⟨⟨Z525,Z3912,Z525,Z525⟩,Z1322,(R u7 Z1977 7),Z2739⟩,⟨⟨(R u71 Z721 71),Z3996,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1478 u125 125),Z2214,Z2836⟩,⟨⟨Z942,Z4085,Z942,Z942⟩,Z1585,Z2401,(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3097,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z985,Z4128,Z985,Z985⟩,Z1633,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u1 Z379 1),(R Z3315 u112 112),(R u1 Z379 1),(R u1 Z379 1)⟩,Z1178,(R u100 Z1842 100),(R Z2646 u123 123)⟩,⟨⟨Z579,Z3938,Z579,Z579⟩,Z1382,(R u100 Z2043 100),Z2770⟩,⟨⟨(R Z791 u112 112),Z4017,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1516,(R u100 Z2269 100),(R Z2882 u184 184)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z3124 57),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1031,(R Z4144 u112 112),Z1031,Z1031⟩,(R u65 Z1684 65),(R u121 Z2528 121)⟩,⟨⟨(R u106 Z454 106),Z3385,(R u106 Z454 106),(R u106 Z454 106)⟩,Z1214,Z1884,Z2678⟩,⟨⟨(R Z628 u69 69),Z3962,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1410,(R u121 Z2107 121),Z2796⟩,⟨⟨Z872,Z4038,Z872,Z872⟩,Z1540,(R Z2327 u125 125),Z2903⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3209 u122 122) u125 125),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1086 70),Z4160,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1746,Z2571⟩,⟨⟨Z503,Z3868,Z503,Z503⟩,(R u90 Z1301 90),(R u70 Z1944 70),Z2695⟩,⟨⟨(R u70 Z677 70),Z3978,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1454 u157 157),Z2170,Z2814⟩,⟨⟨Z909,Z4071,Z909,Z909⟩,Z1570,(R Z2379 u112 112),(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u71 Z308 71),(R (R Z3260 u123 123) u125 125),(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1129 7),(R u100 Z1826 100),(R Z2618 u179 179)⟩,⟨⟨Z534,Z3922,Z534,Z534⟩,(R Z1347 u155 155),(R u71 Z1993 71),(R Z2748 u125 125)⟩,⟨⟨(R u71 Z729 71),(R Z4000 u112 112),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1483,(R Z2221 u123 123),Z2840⟩,⟨⟨Z949,Z4089,Z949,Z949⟩,Z1598,Z2422,(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3102 u122 122) u123 123),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z990,(R Z4132 u112 112),Z990,Z990⟩,Z1637,(R u57 Z2490 57)⟩,⟨⟨(R u65 Z403 65),Z3319,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1191,(R u100 Z1848 100),Z2651⟩,⟨⟨Z599,Z3944,Z599,Z599⟩,Z1392,(R u57 Z2076 57),Z2782⟩,⟨⟨(R u65 Z824 65),Z4023,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u90 Z1520 90),(R Z2300 u173 173),Z2886⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3180 u64 64) u190 190),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1037,Z4148,Z1037,Z1037⟩,Z1699,Z2537⟩,⟨⟨(R u106 (R u90 Z463 90) 106),Z3602,(R u106 (R u90 Z463 90) 106),(R u106 (R u90 Z463 90) 106)⟩,(R u57 Z1232 57),Z1892,Z2682⟩,⟨⟨Z633,Z3966,Z633,Z633⟩,(R u90 Z1414 90),(R u106 Z2150 106),Z2802⟩,⟨⟨Z878,Z4042,Z878,Z878⟩,Z1547,Z2333,Z2909⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z3232 u64 64) u191 191),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u70 Z1095 70),Z4164,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1769 u36 36),Z2579⟩,⟨⟨Z510,Z3902,Z510,Z510⟩,(R u90 Z1309 90),(R u70 Z1950 70),Z2716⟩,⟨⟨(R u7 Z694 7),Z3982,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1460,(R Z2194 u171 171),Z2819⟩,⟨⟨Z926,Z4075,Z926,Z926⟩,Z1575,Z2388,(R (R u57 Z2929 57) u185 185)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3292,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1144 71),(R u100 Z1830 100),Z2624⟩,⟨⟨(R Z552 u140 140),Z3926,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1356,(R u71 Z2000 71),Z2753⟩,⟨⟨Z739,Z4004,Z739,Z739⟩,Z1491,Z2230,Z2845⟩,⟨⟨Z953,Z4095,Z953,Z953⟩,(R (R Z1613 u64 64) u160 160),(R Z2429 u112 112),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z3110 57),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z995,Z4136,Z995,Z995⟩,(R u1 Z1653 1),(R u57 Z2499 57)⟩,⟨⟨(R u65 Z411 65),Z3328,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1198,Z1852,Z2658⟩,⟨⟨Z612,Z3950,Z612,Z612⟩,(R u90 Z1402 90),(R u57 Z2083 57),Z2786⟩,⟨⟨(R u65 Z832 65),Z4027,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u90 Z1526 90),Z2307,Z2890⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z3184 u64 64) u190 190),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1045,Z4152,Z1045,Z1045⟩,(R u100 Z1722 100),(R Z2562 u178 178)⟩,⟨⟨Z480,Z3644,Z480,Z480⟩,(R u121 (R u90 Z1252 90) 121),(R Z1902 u69 69),Z2686⟩,⟨⟨(R u70 Z661 70),Z3970,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1418,(R u106 Z2158 106),Z2806⟩,⟨⟨(R u90 Z886 90),Z4046,(R u90 Z886 90),(R u90 Z886 90)⟩,Z1561,Z2345,(R u57 Z2915 57)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3236 u64 64) u191 191),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1102 70),(R u100 Z1777 100),(R Z2588 u122 122)⟩,⟨⟨Z519,Z3906,Z519,Z519⟩,(R (R u90 Z1318 90) u122 122),(R u7 Z1965 7),Z2732⟩,⟨⟨(R Z709 u143 143),Z3988,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1468,Z2201,Z2824⟩,⟨⟨Z933,Z4081,Z933,Z933⟩,Z1581,Z2393,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3299,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1152 71),(R u100 Z1834 100),Z2632⟩,⟨⟨Z561,Z3930,Z561,Z561⟩,(R Z1370 u123 123),Z2005,Z2759⟩,⟨⟨Z752,Z4008,Z752,Z752⟩,(R Z1506 u26 26),(R u106 Z2252 106),Z2850⟩,⟨⟨(R Z974 u148 148),Z4099,(R Z974 u148 148),(R Z974 u148 148)⟩,Z1617,(R Z2433 u112 112),(R (R Z3073 u64 64) u188 188)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3078 u64 64) u188 188),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z980,Z4125,Z980,Z980⟩,Z1626,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3311 u112 112),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1163,(R u100 Z1839 100),(R Z2642 u123 123)⟩,⟨⟨Z576,Z3935,Z576,Z576⟩,Z1375,(R Z2034 u36 36),Z2765⟩,⟨⟨(R Z787 u112 112),Z4013,(R Z787 u112 112),(R Z787 u112 112)⟩,(R u90 Z1512 90),(R u106 (R u100 Z2263 100) 106),Z2859⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z3118 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1001,(R Z4141 u112 112),Z1001,Z1001⟩,(R u65 Z1679 65),(R u121 Z2522 121)⟩,⟨⟨(R u90 Z450 90),Z3376,(R u90 Z450 90),(R u90 Z450 90)⟩,Z1210,Z1880,Z2675⟩,⟨⟨Z622,Z3959,Z622,Z622⟩,Z1407,(R u121 Z2102 121),Z2792⟩,⟨⟨Z845,Z4033,Z845,Z845⟩,Z1537,(R Z2323 u125 125),Z2899⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3205 u122 122) u125 125),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1056 u69 69),Z4157,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u100 Z1731 100),(R Z2567 u178 178)⟩,⟨⟨Z493,Z3823,Z493,Z493⟩,(R u121 Z1261 121),(R u70 Z1938 70),Z2691⟩,⟨⟨(R u70 Z673 70),Z3975,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1428,(R (R u106 Z2167 106) u122 122),Z2811⟩,⟨⟨Z902,Z4068,Z902,Z902⟩,Z1566,Z2365,(R u57 Z2920 57)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3257,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1118 7),Z1786,Z2594⟩,⟨⟨Z526,Z3914,Z526,Z526⟩,(R Z1344 u155 155),(R u7 Z1978 7),Z2742⟩,⟨⟨(R u71 Z723 71),Z3997,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1479 u125 125),(R Z2217 u123 123),Z2837⟩,⟨⟨Z945,Z4086,Z945,Z945⟩,Z1586,Z2419,(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3099 u122 122) u123 123),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z986,Z4129,Z986,Z986⟩,Z1634,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u65 Z396 65),(R Z3316 u112 112),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1181,(R u100 Z1845 100),Z2647⟩,⟨⟨Z580,Z3941,Z580,Z580⟩,Z1383,(R u100 Z2049 100),Z2771⟩,⟨⟨Z792,Z4018,Z792,Z792⟩,Z1517,Z2276,(R (R Z2883 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3158,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1032,(R Z4145 u112 112),Z1032,Z1032⟩,(R u65 Z1685 65),(R u121 Z2529 121)⟩,⟨⟨(R u106 (R u90 Z457 90) 106),Z3390,(R u106 (R u90 Z457 90) 106),(R u106 (R u90 Z457 90) 106)⟩,Z1216,Z1886,(R u100 Z2679 100)⟩,⟨⟨(R Z630 u69 69),(R Z3963 u112 112),(R Z630 u69 69),(R Z630 u69 69)⟩,Z1411,(R u121 Z2109 121),Z2797⟩,⟨⟨(R u90 Z873 90),Z4039,(R u90 Z873 90),(R u90 Z873 90)⟩,Z1541,(R Z2328 u125 125),Z2906⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3210 u122 122),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1089 70),Z4161,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1760,Z2573⟩,⟨⟨Z504,Z3896,Z504,Z504⟩,(R u90 Z1303 90),(R u70 Z1946 70),Z2700⟩,⟨⟨(R u70 Z679 70),Z3979,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1456,Z2175,Z2815⟩,⟨⟨Z913,Z4072,Z913,Z913⟩,Z1571,Z2382,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z3262 u123 123),(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1130 7),(R u100 Z1827 100),(R Z2619 u179 179)⟩,⟨⟨Z537,(R Z3923 u112 112),Z537,Z537⟩,Z1349,(R u71 Z1994 71),(R Z2750 u125 125)⟩,⟨⟨(R u71 Z730 71),Z4001,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1484,(R Z2222 u123 123),Z2841⟩,⟨⟨Z950,Z4092,Z950,Z950⟩,(R (R Z1609 u64 64) u160 160),Z2424,(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3103 u123 123),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z991,Z4133,Z991,Z991⟩,Z1638,(R u57 Z2493 57)⟩,⟨⟨(R u65 Z405 65),Z3320,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1193,(R u100 Z1849 100),Z2652⟩,⟨⟨Z607,Z3945,Z607,Z607⟩,Z1393,(R u57 Z2078 57),Z2783⟩,⟨⟨(R u65 Z826 65),(R Z4024 u112 112),(R u65 Z826 65),(R u65 Z826 65)⟩,Z1522,(R Z2302 u173 173),Z2887⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3181 u64 64) u190 190),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1039,Z4149,Z1039,Z1039⟩,(R (R Z1715 u36 36) u42 42),Z2541⟩,⟨⟨(R u106 (R u90 Z466 90) 106),Z3613,(R u106 (R u90 Z466 90) 106),(R u106 (R u90 Z466 90) 106)⟩,(R u121 (R u90 Z1246 90) 121),Z1895,(R u100 Z2683 100)⟩,⟨⟨(R u6 Z641 6),Z3967,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u90 Z1415 90),(R u106 Z2152 106),Z2803⟩,⟨⟨(R u90 Z880 90),Z4043,(R u90 Z880 90),(R u90 Z880 90)⟩,Z1549,Z2337,Z2910⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3233 u64 64) u191 191),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1097 70),Z4165,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1773 100),Z2580⟩,⟨⟨Z512,Z3903,Z512,Z512⟩,(R u90 Z1312 90),(R u70 Z1951 70),Z2727⟩,⟨⟨(R u7 Z695 7),Z3985,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1462,(R Z2195 u171 171),Z2820⟩,⟨⟨Z928,Z4076,Z928,Z928⟩,Z1576,Z2389,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3294,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1146 71),(R u100 Z1831 100),Z2626⟩,⟨⟨Z555,Z3927,Z555,Z555⟩,Z1359,(R u71 Z2002 71),Z2754⟩,⟨⟨Z745,Z4005,Z745,Z745⟩,Z1496,Z2233,Z2846⟩,⟨⟨Z956,Z4096,Z956,Z956⟩,Z1614,(R Z2430 u112 112),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z3111 57),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z997,Z4137,Z997,Z997⟩,(R u65 Z1670 65),(R u57 Z2502 57)⟩,⟨⟨(R u65 Z412 65),Z3351,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1200,Z1860,Z2660⟩,⟨⟨Z613,Z3951,Z613,Z613⟩,(R u90 Z1403 90),(R u121 (R u106 Z2093 106) 121),Z2787⟩,⟨⟨(R u65 Z834 65),Z4028,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1531,Z2309,Z2892⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3198,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1048,Z4153,Z1048,Z1048⟩,(R u106 Z1724 106),(R Z2563 u178 178)⟩,⟨⟨Z481,Z3651,Z481,Z481⟩,(R u121 Z1255 121),(R Z1904 u69 69),(R u100 Z2687 100)⟩,⟨⟨(R u70 Z664 70),Z3971,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1419,(R u106 Z2161 106),Z2807⟩,⟨⟨(R u90 Z889 90),Z4047,(R u90 Z889 90),(R u90 Z889 90)⟩,Z1562,(R u106 Z2360 106),(R u57 Z2916 57)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3237 u191 191),(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1103 70),(R u100 Z1778 100),(R Z2589 u122 122)⟩,⟨⟨Z521,Z3909,Z521,Z521⟩,(R (R u90 Z1319 90) u122 122),(R u7 Z1967 7),Z2733⟩,⟨⟨(R u71 Z714 71),Z3989,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1471,Z2203,Z2833⟩,⟨⟨Z935,(R Z4082 u112 112),Z935,Z935⟩,Z1582,Z2394,(R u57 Z2947 57)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3301,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1153 71),(R u100 Z1835 100),Z2633⟩,⟨⟨Z566,Z3931,Z566,Z566⟩,(R Z1371 u123 123),Z2011,Z2760⟩,⟨⟨Z755,Z4009,Z755,Z755⟩,(R u90 Z1508 90),(R u106 Z2253 106),Z2855⟩,⟨⟨(R Z976 u148 148),Z4100,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1618,Z2437,(R (R Z3074 u64 64) u188 188)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3095,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z981,Z4126,Z981,Z981⟩,Z1628,(R Z2457 u176 176)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3313 u112 112),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1172,(R u100 Z1840 100),(R Z2644 u123 123)⟩,⟨⟨Z577,Z3936,Z577,Z577⟩,Z1380,(R u100 Z2038 100),Z2767⟩,⟨⟨(R Z789 u112 112),Z4014,(R Z789 u112 112),(R Z789 u112 112)⟩,(R u90 Z1513 90),(R u106 (R u100 Z2264 100) 106),(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z3122 57),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1002,(R Z4142 u112 112),Z1002,Z1002⟩,(R u65 Z1681 65),(R u121 Z2523 121)⟩,⟨⟨(R u106 Z451 106),Z3382,(R u106 Z451 106),(R u106 Z451 106)⟩,Z1212,Z1881,(R u100 Z2676 100)⟩,⟨⟨Z625,Z3960,Z625,Z625⟩,Z1408,(R u121 Z2104 121),Z2793⟩,⟨⟨Z849,Z4034,Z849,Z849⟩,Z1538,(R Z2325 u125 125),Z2900⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3206 u122 122) u125 125),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1057,Z4158,Z1057,Z1057⟩,(R u106 (R u100 Z1733 100) 106),Z2568⟩,⟨⟨Z495,Z3854,Z495,Z495⟩,(R u90 Z1297 90),(R u70 Z1940 70),(R u100 Z2692 100)⟩,⟨⟨(R u70 Z674 70),Z3976,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1450 u157 157),(R (R u106 Z2168 106) u122 122),Z2812⟩,⟨⟨Z905,(R Z4069 u112 112),Z905,Z905⟩,Z1567,(R u106 Z2372 106),(R u57 Z2921 57)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R (R Z3258 u123 123) u125 125),(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1120 7),Z1789,(R Z2615 u179 179)⟩,⟨⟨Z527,Z3920,Z527,Z527⟩,(R Z1345 u155 155),(R u71 Z1988 71),Z2745⟩,⟨⟨(R u71 Z726 71),Z3998,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1480 u125 125),(R Z2219 u123 123),Z2838⟩,⟨⟨Z947,Z4087,Z947,Z947⟩,Z1587,Z2420,(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3100 u122 122) u123 123),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z987,Z4130,Z987,Z987⟩,Z1635,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R u65 Z399 65),Z3317,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1184,(R u100 Z1846 100),Z2648⟩,⟨⟨Z590,Z3942,Z590,Z590⟩,Z1384,(R Z2061 u112 112),Z2780⟩,⟨⟨(R u1 Z795 1),Z4019,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u90 Z1518 90),(R Z2297 u173 173),(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3176,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1034,(R Z4146 u112 112),Z1034,Z1034⟩,Z1687,(R u121 Z2531 121)⟩,⟨⟨(R u90 Z459 90),Z3422,(R u90 Z459 90),(R u90 Z459 90)⟩,(R u57 Z1229 57),Z1889,Z2680⟩,⟨⟨(R Z631 u69 69),(R Z3964 u112 112),(R Z631 u69 69),(R Z631 u69 69)⟩,(R u90 Z1412 90),(R u106 Z2147 106),Z2800⟩,⟨⟨Z875,(R Z4040 u112 112),Z875,Z875⟩,Z1543,Z2329,Z2907⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3211,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u70 Z1091 70),Z4162,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1763,Z2574⟩,⟨⟨Z506,Z3898,Z506,Z506⟩,(R u90 Z1306 90),(R u70 Z1947 70),Z2703⟩,⟨⟨Z682,Z3980,Z682,Z682⟩,Z1457,(R Z2191 u171 171),Z2817⟩,⟨⟨Z916,Z4073,Z916,Z916⟩,Z1572,Z2383,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u71 Z310 71),(R (R Z3263 u123 123) u125 125),(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1139 71),(R u100 Z1828 100),(R Z2620 u179 179)⟩,⟨⟨(R Z550 u140 140),(R Z3924 u112 112),(R Z550 u140 140),(R Z550 u140 140)⟩,Z1353,(R u71 Z1997 71),(R Z2751 u125 125)⟩,⟨⟨(R u71 Z732 71),Z4002,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1485,Z2223,Z2843⟩,⟨⟨Z951,Z4093,Z951,Z951⟩,(R (R Z1610 u64 64) u160 160),Z2425,(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3104 u122 122),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z992,Z4134,Z992,Z992⟩,Z1639,(R u57 Z2496 57)⟩,⟨⟨(R u65 Z408 65),Z3321,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1194,(R u100 Z1850 100),Z2654⟩,⟨⟨Z609,Z3946,Z609,Z609⟩,Z1394,(R u57 Z2080 57),Z2784⟩,⟨⟨(R u65 Z828 65),Z4025,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1523,Z2304,Z2888⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3182 u64 64) u190 190),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1041,Z4150,Z1041,Z1041⟩,(R u100 Z1720 100),Z2554⟩,⟨⟨Z474,Z3635,Z474,Z474⟩,(R u121 (R u90 Z1249 90) 121),(R Z1900 u69 69),Z2684⟩,⟨⟨(R u6 Z647 6),Z3968,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u90 Z1416 90),(R u106 Z2154 106),Z2804⟩,⟨⟨(R u90 Z882 90),Z4044,(R u90 Z882 90),(R u90 Z882 90)⟩,Z1550,Z2339,Z2911⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3234 u64 64) u191 191),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1099 70),Z4166,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1774 100),Z2583⟩,⟨⟨Z513,Z3904,Z513,Z513⟩,(R u90 Z1316 90),Z1952,Z2729⟩,⟨⟨(R u7 Z697 7),Z3986,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1465,(R Z2196 u171 171),Z2821⟩,⟨⟨Z929,Z4077,Z929,Z929⟩,Z1578,Z2390,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3295,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1148 71),(R u100 Z1832 100),Z2627⟩,⟨⟨Z556,Z3928,Z556,Z556⟩,Z1360,(R u71 Z2003 71),Z2755⟩,⟨⟨Z749,Z4006,Z749,Z749⟩,Z1497,Z2242,Z2847⟩,⟨⟨Z958,Z4097,Z958,Z958⟩,Z1615,(R Z2431 u112 112),Z3052⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z3112 57),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z998,Z4138,Z998,Z998⟩,(R u65 Z1673 65),(R u57 Z2503 57)⟩,⟨⟨Z417,Z3372,Z417,Z417⟩,Z1202,Z1866,Z2662⟩,⟨⟨Z616,Z3952,Z616,Z616⟩,(R u90 Z1404 90),(R u121 (R u106 Z2096 106) 121),Z2788⟩,⟨⟨(R u65 Z835 65),Z4029,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1534,Z2311,Z2893⟩⟩,⟨⟨⟨Z188,Z3199,Z188,Z188⟩,⟨(R Z1051 u69 69),Z4154,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1725,(R Z2564 u178 178)⟩,⟨⟨Z484,Z3689,Z484,Z484⟩,(R u121 Z1257 121),(R u6 Z1918 6),Z2688⟩,⟨⟨(R u70 Z667 70),Z3972,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1420,(R (R u106 Z2164 106) u122 122),Z2808⟩,⟨⟨Z894,Z4063,Z894,Z894⟩,Z1563,(R u106 Z2361 106),(R u57 Z2917 57)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3245,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1105,(R u100 Z1780 100),(R Z2591 u122 122)⟩,⟨⟨Z522,Z3910,Z522,Z522⟩,(R (R u90 Z1320 90) u122 122),(R u7 Z1971 7),Z2736⟩,⟨⟨(R u71 Z717 71),Z3990,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1476 u125 125),Z2205,Z2834⟩,⟨⟨Z937,Z4083,Z937,Z937⟩,Z1583,Z2395,(R u57 Z2948 57)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3303,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1155 71),(R u100 Z1836 100),Z2636⟩,⟨⟨Z567,Z3932,Z567,Z567⟩,(R Z1372 u123 123),Z2019,Z2761⟩,⟨⟨Z758,Z4010,Z758,Z758⟩,Z1509,(R u100 Z2257 100),Z2856⟩,⟨⟨(R Z977 u148 148),Z4101,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1620,Z2439,(R (R Z3075 u64 64) u188 188)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476676 ok2476676)
