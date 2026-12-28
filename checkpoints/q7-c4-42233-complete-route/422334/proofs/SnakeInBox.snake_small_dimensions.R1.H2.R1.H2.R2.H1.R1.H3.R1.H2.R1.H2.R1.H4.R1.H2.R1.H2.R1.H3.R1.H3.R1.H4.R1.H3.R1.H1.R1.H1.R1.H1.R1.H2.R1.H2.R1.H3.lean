import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s1831565 : Store4 := (node (node (node (node (node (lf 1335443) (lf 16040714439) (lf 1335443) (lf 1335443)) (node (lf 2617548835) (lf 8302034753247350751392) (lf 2617548835) (lf 2617548835)) (node (lf 62126769446957) (lf 16175194287) (lf 62126769446957) (lf 62126769446957)) (node (lf 139100905971885) (lf 3424613) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 1695903) (lf 122060287918230) (lf 1695903) (lf 1695903)) (node (lf 99517413531813) (lf 57731139051561) (lf 99517413531813) (lf 99517413531813)) (node (lf 846777897163571348) (lf 208915598770236) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 11806208975238779568160) (lf 3506557) (lf 11806208975238779568160) (lf 11806208975238779568160))) (node (node (lf 1237139) (lf 1558297154291458122) (lf 1237139) (lf 1237139)) (node (lf 128104447402121) (lf 131407546245323) (lf 128104447402121) (lf 128104447402121)) (node (lf 12416622745) (lf 3178765) (lf 12416622745) (lf 12416622745)) (node (lf 125358017388738) (lf 119858847760436) (lf 125358017388738) (lf 125358017388738))) (node (node (lf 10805813397) (lf 139103053766813) (lf 10805813397) (lf 10805813397)) (node (lf 15906218155) (lf 139104127639781) (lf 15906218155) (lf 15906218155)) (node (lf 846779546229620890) (lf 3408193) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 981897982156300482) (lf 1785946) (lf 981897982156300482) (lf 981897982156300482)))) (node (node (node (lf 40134926082057) (lf 1080987069898670284) (lf 40134926082057) (lf 40134926082057)) (node (lf 12013838499) (lf 1603340847951945764) (lf 12013838499) (lf 12013838499)) (node (lf 1482931) (lf 1974385) (lf 1482931) (lf 1482931)) (node (lf 9298023808194401697948) (lf 3408241) (lf 9298023808194401697948) (lf 9298023808194401697948))) (node (node (lf 10134659219) (lf 1777753) (lf 10134659219) (lf 10134659219)) (node (lf 1026915284316102818) (lf 15638241449) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 12819161239) (lf 210014103650366) (lf 12819161239) (lf 12819161239)) (node (lf 7121298999747529801888) (lf 92369177608216) (lf 7121298999747529801888) (lf 7121298999747529801888))) (node (node (lf 7969822190145161576584) (lf 999920078253867162) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8560118009301034107016) (lf 130857655943338) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1515689) (lf 3211535) (lf 1515689) (lf 1515689)) (node (lf 1695943) (lf 138550545711156) (lf 1695943) (lf 1695943))) (node (node (lf 14832607389) (lf 15101321435) (lf 14832607389) (lf 14832607389)) (node (lf 15906218149) (lf 139104127639725) (lf 15906218149) (lf 15906218149)) (node (lf 35738222026781) (lf 3227973) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315628109) (lf 1966192) (lf 7315628109) (lf 7315628109)))) (node (node (node (lf 147339658756124) (lf 14698569923) (lf 147339658756124) (lf 147339658756124)) (node (lf 1351717) (lf 129757741613220) (lf 1351717) (lf 1351717)) (node (lf 1532083) (lf 13577312605488242360368) (lf 1532083) (lf 1532083)) (node (lf 12953575611) (lf 3539313) (lf 12953575611) (lf 12953575611))) (node (node (lf 10403111059) (lf 1777817) (lf 10403111059) (lf 10403111059)) (node (lf 11745435815) (lf 16175145189) (lf 11745435815) (lf 11745435815)) (node (lf 104465551376534) (lf 1974497) (lf 104465551376534) (lf 104465551376534)) (node (lf 13624713411) (lf 128653061865496) (lf 13624713411) (lf 13624713411))) (node (node (lf 120407194820755) (lf 1810525) (lf 120407194820755) (lf 120407194820755)) (node (lf 129204361715875) (lf 68726792478821) (lf 129204361715875) (lf 129204361715875)) (node (lf 12416622745) (lf 3424553) (lf 12416622745) (lf 12416622745)) (node (lf 128106595147913) (lf 131953878499386) (lf 128106595147913) (lf 128106595147913))) (node (node (lf 12819095707) (lf 14967070879) (lf 12819095707) (lf 12819095707)) (node (lf 11745452199) (lf 9298240007368015970476) (lf 11745452199) (lf 11745452199)) (node (lf 68723570860061) (lf 3375457) (lf 68723570860061) (lf 68723570860061)) (node (lf 14832738501) (lf 138553766936676) (lf 14832738501) (lf 14832738501)))) (node (node (node (lf 13691617436) (lf 14967054487) (lf 13691617436) (lf 13691617436)) (node (lf 99517145063587) (lf 15973531814) (lf 99517145063587) (lf 99517145063587)) (node (lf 1387141674337476644) (lf 1908921) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 12819325087) (lf 3391869) (lf 12819325087) (lf 12819325087))) (node (node (lf 85772108734610) (lf 1794139) (lf 85772108734610) (lf 85772108734610)) (node (lf 1433767) (lf 15638012073) (lf 1433767) (lf 1433767)) (node (lf 31339638497305) (lf 3219847) (lf 31339638497305) (lf 31339638497305)) (node (lf 1613893) (lf 128654135607336) (lf 1613893) (lf 1613893))) (node (node (lf 6241361947) (lf 123709890977997) (lf 6241361947) (lf 6241361947)) (node (lf 3020251173) (lf 110016382146554406048989228) (lf 3020251173) (lf 3020251173)) (node (lf 1414164371881812010) (lf 3391797) (lf 1414164371881812010) (lf 1414164371881812010)) (node (lf 120410282221763) (lf 131954281152576) (lf 120410282221763) (lf 120410282221763))) (node (node (lf 14966841503) (lf 12986944727638820388896) (lf 14966841503) (lf 14966841503)) (node (lf 16040452263) (lf 7584210991) (lf 16040452263) (lf 16040452263)) (node (lf 103916399665309) (lf 3490145) (lf 103916399665309) (lf 103916399665309)) (lf 16040730831)))) (node (node (node (node (lf 1597587) (lf 16040845519) (lf 1597587) (lf 1597587)) (node (lf 2885984291) (lf 1876069) (lf 2885984291) (lf 2885984291)) (node (lf 62126769446953) (lf 16040943823) (lf 62126769446953) (lf 62126769446953)) (node (lf 139100905971869) (lf 3391851) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 1695919) (lf 118761350283414) (lf 1695919) (lf 1695919)) (node (lf 125905692598437) (lf 62129453998121) (lf 125905692598437) (lf 125905692598437)) (node (lf 828761849185206420) (lf 208915598639164) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 11806208975238779502624) (lf 3539325) (lf 11806208975238779502624) (lf 11806208975238779502624))) (node (node (lf 1302679) (lf 1558297154291458074) (lf 1302679) (lf 1302679)) (node (lf 128104447385737) (lf 130857723322570) (lf 128104447385737) (lf 128104447385737)) (node (lf 1515701) (lf 3195149) (lf 1515701) (lf 1515701)) (node (lf 125358017413317) (lf 125356405981236) (lf 125358017413317) (lf 125358017413317))) (node (node (lf 12684894365) (lf 1135030266232406172) (lf 12684894365) (lf 12684894365)) (node (lf 11879686309) (lf 130307900350669) (lf 11879686309) (lf 11879686309)) (node (lf 1548349) (lf 3440961) (lf 1548349) (lf 1548349)) (node (lf 1053955576194228418) (lf 1835104) (lf 1053955576194228418) (lf 1053955576194228418)))) (node (node (node (lf 11275534473) (lf 1794259) (lf 11275534473) (lf 11275534473)) (node (lf 11476983971) (lf 129757943210180) (lf 11476983971) (lf 11476983971)) (node (lf 12550840499) (lf 13577312605488510992464) (lf 12550840499) (lf 12550840499)) (node (lf 9298023808194401632412) (lf 3441009) (lf 9298023808194401632412) (lf 9298023808194401632412))) (node (node (lf 10403094675) (lf 53332287234073) (lf 10403094675) (lf 10403094675)) (node (lf 1026919682631049378) (lf 1974505) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 104465954128038) (lf 2072817) (lf 104465954128038) (lf 104465954128038)) (node (lf 4765294659) (lf 98966247473176) (lf 4765294659) (lf 4765294659))) (node (node (lf 10404368998033204142098) (lf 999920078253801626) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1400875) (lf 1941613) (lf 1400875) (lf 1400875)) (node (lf 1515673) (lf 3227925) (lf 1515673) (lf 1515673)) (node (lf 1646665) (lf 1523770) (lf 1646665) (lf 1646665))) (node (node (lf 8117414157133615939732) (lf 123710025195727) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15906349229) (lf 139104127590605) (lf 15906349229) (lf 15906349229)) (node (lf 68723839311931) (lf 3424585) (lf 68723839311931) (lf 68723839311931)) (node (lf 13758980293) (lf 2064508) (lf 13758980293) (lf 13758980293)))) (node (node (node (lf 1417373) (lf 14698569875) (lf 1417373) (lf 1417373)) (node (lf 55528894308389) (lf 15973810374) (lf 55528894308389) (lf 55528894308389)) (node (lf 1466531) (lf 13577312604388730732592) (lf 1466531) (lf 1466531)) (node (lf 12953575599) (lf 3252619) (lf 12953575599) (lf 12953575599))) (node (node (lf 12013756563) (lf 15101272265) (lf 12013756563) (lf 12013756563)) (node (lf 1384615) (lf 15638241481) (lf 1384615) (lf 1384615)) (node (lf 1515577) (lf 1974465) (lf 1515577) (lf 1515577)) (node (lf 14161584323) (lf 98967321215016) (lf 14161584323) (lf 14161584323))) (node (node (lf 837756402579759250) (lf 68725987057755) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 129205167022243) (lf 68727060930661) (lf 129205167022243) (lf 129205167022243)) (node (lf 12953526441) (lf 3457321) (lf 12953526441) (lf 12953526441)) (node (lf 8560262138234951729288) (lf 138550948364346) (lf 8560262138234951729288) (lf 8560262138234951729288))) (node (node (lf 14966579355) (lf 12986944728738600517712) (lf 14966579355) (lf 14966579355)) (node (lf 12819226795) (lf 9298240007367613317292) (lf 12819226795) (lf 12819226795)) (node (lf 68723839311925) (lf 3408225) (lf 68723839311925) (lf 68723839311925)) (node (lf 15906480325) (lf 131957099724906) (lf 15906480325) (lf 15906480325)))) (node (node (node (lf 385055) (lf 14161600663) (lf 385055) (lf 385055)) (node (lf 125905424130211) (lf 1908841) (lf 125905424130211) (lf 125905424130211)) (node (lf 1387141674337476628) (lf 15571026104) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 864796144299262110) (lf 3416479) (lf 864796144299262110) (lf 864796144299262110))) (node (node (lf 98966516703378) (lf 52233044189259) (lf 98966516703378) (lf 98966516703378)) (node (lf 57727649128485) (lf 1925227) (lf 57727649128485) (lf 57727649128485)) (node (lf 35737953443865) (lf 3449251) (lf 35737953443865) (lf 35737953443865)) (node (lf 1459221259950268482) (lf 138549740404776) (lf 1459221259950268482) (lf 1459221259950268482))) (node (node (lf 10537361557) (lf 139103322218715) (lf 10537361557) (lf 10537361557)) (node (lf 7315234859) (lf 132507057873125) (lf 7315234859) (lf 7315234859)) (node (lf 1414164371881811994) (lf 3424565) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 120410416439491) (lf 138551351017536) (lf 120410416439491) (lf 120410416439491))) (node (node (lf 53330676293657) (lf 15101321433) (lf 53330676293657) (lf 53330676293657)) (node (lf 16040583343) (lf 16175194347) (lf 16040583343) (lf 16040583343)) (node (lf 139100906021045) (lf 3514795) (lf 139100906021045) (lf 139100906021045)) (lf 13893198023)))) (node (node (node (node (lf 1597603) (lf 62128917192777) (lf 1597603) (lf 1597603)) (node (lf 11208532131) (lf 59930162274341) (lf 11208532131) (lf 11208532131)) (node (lf 1080961229026328744) (lf 16040943791) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 7084401006900703232156) (lf 3309933) (lf 7084401006900703232156) (lf 7084401006900703232156))) (node (node (lf 13825851550) (lf 122060287819926) (lf 13825851550) (lf 13825851550)) (node (lf 125906229469349) (lf 1908965) (lf 125906229469349) (lf 125906229469349)) (node (lf 846776247694688404) (lf 16980484317) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 11806208974138999439392) (lf 3359103) (lf 11806208974138999439392) (lf 11806208974138999439392))) (node (node (lf 1253401) (lf 120410684874907) (lf 1253401) (lf 1253401)) (node (lf 8560118005452542083208) (lf 130857723322538) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12953526425) (lf 3244301) (lf 12953526425) (lf 12953526425)) (node (lf 1646791) (lf 128654940913716) (lf 1646791) (lf 1646791))) (node (node (lf 12684861589) (lf 6510338139) (lf 12684861589) (lf 12684861589)) (node (lf 12685025453) (lf 130307900350637) (lf 12685025453) (lf 12685025453)) (node (lf 35738222026805) (lf 3473729) (lf 35738222026805) (lf 35738222026805)) (node (lf 5167996997) (lf 1867876) (lf 5167996997) (lf 5167996997)))) (node (node (node (lf 13423018121) (lf 1728707) (lf 13423018121) (lf 13423018121)) (node (lf 12013854883) (lf 129757943210148) (lf 12013854883) (lf 12013854883)) (node (lf 12148170915) (lf 13577312605488510992432) (lf 12148170915) (lf 12148170915)) (node (lf 1564735) (lf 3457393) (lf 1564735) (lf 1564735))) (node (node (lf 12013707411) (lf 1843417) (lf 12013707411) (lf 12013707411)) (node (lf 11342766243) (lf 1908937) (lf 11342766243) (lf 11342766243)) (node (lf 104465954128022) (lf 2072801) (lf 104465954128022) (lf 104465954128022)) (node (lf 5033730115) (lf 105563317338136) (lf 5033730115) (lf 5033730115))) (node (node (lf 120407194837147) (lf 990912328639266970) (lf 120407194837147) (lf 120407194837147)) (node (lf 58827831894059) (lf 62129722712165) (lf 58827831894059) (lf 58827831894059)) (node (lf 12953526453) (lf 3162395) (lf 12953526453) (lf 12953526453)) (node (lf 99135754527527676485877768) (lf 123157785346106) (lf 99135754527527676485877768) (lf 99135754527527676485877768))) (node (node (lf 12819112095) (lf 123710025195679) (lf 12819112095) (lf 12819112095)) (node (lf 11879702695) (lf 139104127590573) (lf 11879702695) (lf 11879702695)) (node (lf 68723570860085) (lf 3391835) (lf 68723570860085) (lf 68723570860085)) (node (lf 15906480331) (lf 128658162139236) (lf 15906480331) (lf 15906480331)))) (node (node (node (lf 1679517) (lf 14564352199) (lf 1679517) (lf 1679517)) (node (lf 10773348923201055662114) (lf 15973810342) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1466515) (lf 1728691) (lf 1466515) (lf 1466515)) (node (lf 12953575583) (lf 3449251) (lf 12953575583) (lf 12953575583))) (node (node (lf 1243008891927830546) (lf 15101272217) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 11745419427) (lf 15638241449) (lf 11745419427) (lf 11745419427)) (node (lf 35737953542185) (lf 1843393) (lf 35737953542185) (lf 35737953542185)) (node (lf 13624729795) (lf 105564391079976) (lf 13624729795) (lf 13624729795))) (node (node (lf 981871590655615122) (lf 68725718605853) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 837765199746654370) (lf 68727060930637) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 12953526425) (lf 3522857) (lf 12953526425) (lf 12953526425)) (node (lf 8560262142083443769480) (lf 1572928) (lf 8560262142083443769480) (lf 8560262142083443769480))) (node (node (lf 12819095703) (lf 12986944728738600517664) (lf 12819095703) (lf 12819095703)) (node (lf 16040452267) (lf 1957999) (lf 16040452267) (lf 16040452267)) (node (lf 68723839311917) (lf 3440993) (lf 68723839311917) (lf 68723839311917)) (node (lf 15906611405) (lf 138554169589866) (lf 15906611405) (lf 15906611405)))) (node (node (node (lf 148439304618014) (lf 14966907031) (lf 148439304618014) (lf 148439304618014)) (node (lf 125905692565667) (lf 62129454227529) (lf 125905692565667) (lf 125905692565667)) (node (lf 1387141674136010772) (lf 2072701) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 1581121) (lf 3441021) (lf 1581121) (lf 1581121))) (node (node (lf 10671562903) (lf 52233044189211) (lf 10671562903) (lf 10671562903)) (node (lf 89464347826477860678582280) (lf 1630363545496281162) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 12953526453) (lf 3482023) (lf 12953526453) (lf 12953526453)) (node (lf 112163609419970) (lf 105565196386356) (lf 112163609419970) (lf 112163609419970))) (node (node (lf 12684861595) (lf 123709890977949) (lf 12684861595) (lf 12684861595)) (node (lf 7315365933) (lf 132507057873101) (lf 7315365933) (lf 7315365933)) (node (lf 855787295844221098) (lf 3391803) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 129207314800843) (lf 1638472) (lf 129207314800843) (lf 129207314800843))) (node (node (lf 1008894837821505688) (lf 15101321377) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 8781505959783715651750) (lf 132507192090831) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 106115557138605) (lf 3539297) (lf 106115557138605) (lf 106115557138605)) (lf 16040714443)))) (node (node (node (node (lf 13020446866) (lf 1080978823360118984) (lf 13020446866) (lf 13020446866)) (node (lf 11476967587) (lf 1603340847951945796) (lf 11476967587) (lf 11476967587)) (node (lf 1080969475564880044) (lf 1080995317913600174) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 9298023808194401697964) (lf 3375473) (lf 9298023808194401697964) (lf 9298023808194401697964))) (node (node (lf 1812111379) (lf 122059885166742) (lf 1812111379) (lf 1812111379)) (node (lf 810742502202319010) (lf 15638241481) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 846777897163456660) (lf 139104060407996) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 12953575613) (lf 3383707) (lf 12953575613) (lf 12953575613))) (node (node (lf 7969822186296669536392) (lf 999920078253867210) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8560118009301034123400) (lf 129758144315562) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1581241) (lf 3293453) (lf 1581241) (lf 1581241)) (node (lf 1630403) (lf 131953475846196) (lf 1630403) (lf 1630403))) (node (node (lf 14832345237) (lf 6376087583) (lf 14832345237) (lf 14832345237)) (node (lf 12684992677) (lf 139104127639757) (lf 12684992677) (lf 12684992677)) (node (lf 35738222026797) (lf 3522881) (lf 35738222026797) (lf 35738222026797)) (node (lf 6241787981) (lf 1917034) (lf 6241787981) (lf 6241787981)))) (node (node (node (lf 13423149193) (lf 1728659) (lf 13423149193) (lf 13423149193)) (node (lf 801734203301724323) (lf 127558718357668) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 12148170899) (lf 13577312605488510795824) (lf 12148170899) (lf 12148170899)) (node (lf 4362592315) (lf 3482023) (lf 4362592315) (lf 4362592315))) (node (node (lf 14161191059) (lf 1777865) (lf 14161191059) (lf 14161191059)) (node (lf 11342766243) (lf 1908905) (lf 11342766243) (lf 11342766243)) (node (lf 101167016493206) (lf 2072769) (lf 101167016493206) (lf 101167016493206)) (node (lf 13356277955) (lf 1245208) (lf 13356277955) (lf 13356277955))) (node (node (lf 120407060603027) (lf 999919527894007962) (lf 120407060603027) (lf 120407060603027)) (node (lf 10994736874783114616866) (lf 68727060930667) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 12416622761) (lf 3309861) (lf 12416622761) (lf 12416622761)) (node (lf 99135754527527676485861384) (lf 128655343566906) (lf 99135754527527676485861384) (lf 99135754527527676485861384))) (node (node (lf 10671579287) (lf 14967070927) (lf 10671579287) (lf 10671579287)) (node (lf 16040468655) (lf 8855504637150434525356) (lf 16040468655) (lf 16040468655)) (node (lf 68723570860077) (lf 3318163) (lf 68723570860077) (lf 68723570860077)) (node (lf 14027432133) (lf 131956697071716) (lf 14027432133) (lf 14027432133)))) (node (node (node (lf 1679533) (lf 14967054535) (lf 1679533) (lf 1679533)) (node (lf 10773348927599370608674) (lf 15570878630) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1482805) (lf 1720498) (lf 1482805) (lf 1482805)) (node (lf 12819325103) (lf 3187075) (lf 12819325103) (lf 12819325103))) (node (node (lf 99516071190675) (lf 14564270233) (lf 99516071190675) (lf 99516071190675)) (node (lf 1368227) (lf 16175145129) (lf 1368227) (lf 1368227)) (node (lf 35737953542169) (lf 138554573062336) (lf 35737953542169) (lf 35737953542169)) (node (lf 945866985711370435) (lf 1376296) (lf 945866985711370435) (lf 945866985711370435))) (node (node (lf 4093878299) (lf 68725987057693) (lf 4093878299) (lf 4093878299)) (node (lf 1053937981860438178) (lf 68727060930605) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 12416524441) (lf 3309867) (lf 12416524441) (lf 12416524441)) (node (lf 1663051) (lf 128655746220096) (lf 1663051) (lf 1663051))) (node (node (lf 14966579351) (lf 12986944728738332016672) (lf 14966579351) (lf 14966579351)) (node (lf 12819226791) (lf 7584211051) (lf 12819226791) (lf 12819226791)) (node (lf 106115557187765) (lf 3473761) (lf 106115557187765) (lf 106115557187765)) (node (lf 6375989323) (lf 138554572243056) (lf 6375989323) (lf 6375989323)))) (node (node (node (lf 1433759) (lf 122060287918278) (lf 1433759) (lf 1433759)) (node (lf 125906229436579) (lf 62129454227497) (lf 125906229436579) (lf 125906229436579)) (node (lf 846777897163571364) (lf 208915598770268) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 11806208975238779568176) (lf 3473789) (lf 11806208975238779568176) (lf 11806208975238779568176))) (node (node (lf 1253527) (lf 52232909840411) (lf 1253527) (lf 1253527)) (node (lf 89464347826477860678565896) (lf 1630363545496281130) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 12416622761) (lf 3547567) (lf 12416622761) (lf 12416622761)) (node (lf 125357748953282) (lf 1474612) (lf 125357748953282) (lf 125357748953282))) (node (node (lf 14832345243) (lf 139103053766861) (lf 14832345243) (lf 14832345243)) (node (lf 11611234469) (lf 132507057873069) (lf 11611234469) (lf 11611234469)) (node (lf 855787295844221082) (lf 3375425) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 129207314768067) (lf 128656283091016) (lf 129207314768067) (lf 129207314768067))) (node (node (lf 1008911880453079196) (lf 15101305049) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1450033) (lf 16175194319) (lf 1450033) (lf 1450033)) (node (lf 106115557138589) (lf 3391845) (lf 106115557138589) (lf 106115557138589)) (lf 14966972615)))))
set_option maxRecDepth 524288 in
private def p1831565 : Prog := (q (q (ReplayFast.packedGroup 6 0xdec166837e8357071c00341998392065e0cb81990049065600481aa832706540c940d583be035209fc109027e1182083c109027e12ea062c0c7018a038c08344df80ce00e2054c3d70072004c054410581c6041226ec10f021a001a25dc0b3025d05f60bf817d003112b616480e1093104c60cf83970231022e17182a509020a54098808b05910346068802483e705840388054814b05840ae80710975019605284ad051e07cc03244cd81d603a40934463834212cc266430b825e0a5c26e829483c3118c18540d5858e0b0c07a80d4826307ec0da81e081370abc14a4041808204c2047c09b011d05d603784de820305d4080819e89c303fc06342638026098a26fc03100a511ce23983e283130624127824700be07c413144dd80ea103226dc0f900490a1e166828688fb045423e449981e2126225ec08709791366000809f07ad135e132825304e502fe004813b017d0506084803f028204ba245c2a3091510ce0b6832086ef0a9418d42a1810e02a2142c17b064d09de1508009027601ec081820504ee0dd41bb835106d60e3405f8491050a10ca255c10909551356105845089a7083c18b44d18002014a267c2a3084f002409d8426899b05ac19044cb83be091a1fcc2a907f106ce0d983168993048c01483d6898f0644263805b02ed131e09e8120898b05ec085815c857b0b3415e44c180ce10bc001803880cb048c08f80650981130e0868123023e0a34147806503e613060758018874f0abc1d340b181620a52017c123005e0f5a25fc1eb03c112f606f80d48977017c02a44b9824204940a780a886770cec208422184e2088220ac2af082905160a2803f06a512de0818173061912d60cf832109670e641b044b182f60492188c103040a0c42257c2af0635060e17282e3003106060c08183003112b6052828c88bf024c2564287853e0bdc143837f88be0dfc1c444ad87020a22255c143025510560598149018903660488410819f020c06c80ce86f70a7c049837a85d70bac20a425785560c6a0b8c25702e20c8a0ddc1bb06d200420b7c16f05ae0c821bec33f06f90c3e048830e86770cec222445d85360c6a11bc23708b910fe01f8231087d0d2611783488953063c1ea44a7831e120e0b2848280e701cc12344a586da0b1a251c213022a0c5a250c18f070705941c1449f82260c5a24ec2a3092101ce039824c854f0a9c20f40db82de0c8406d81588343063c0b5807b0341126e1d0837904e9126604580d48327064c01244978226045400344958416124c113826f0049124e0e48024861f06e414840bb861602ec18744918012073a247c2fb05251236102822b04e5122e10282f70615122601f8220890f0a3c14580e9014d121601f812c834b040c0d243f387e608141ef42b185620a32241c103026a067a240c2a505250e6e0b2839a811f03d407c808e87db0fb41f982d107dd11fe086831687db0b3c16983ec88fb0104096447982da0b4c23c833b064111ee00a805286db021c1b644798126104223bc1230242039c054445d855a0c6a1cdc135012604621c9c1df036d038616180e10591069603d813b03490db606f80a686970e4c1a5435d87360db21a2c39b06b900461a2801088ab044c22e439583d611521c1c07b026e06821b7c1c905310d6e0ee830305850b7e1ca835a85bb0e6c1c141cd85ba0b7c00c41ab839a073c0d581ba868f00441b7834688eb0b3c190447384a60f82232c465061511c615a831a86d30e4c1b4446f84a60c7a236c32f07d511ae1058316819308cc00680c888d30ccc1f4443b87fa0c5a15cc2b90875119e15c831a861b0c34232c32108c70e641c44461816604aa22fc29f0871117605b813088b7005400982ee830b005400b818488b301e40cd43d78246047c0328038879f0f3c0b583d688af01d411344558362078a229c2d1063d0c4e081831288a3044418b4381872a0e021b5c39506d5113e0198052889b042418b444b854a0a521c7c17306450e361c7838c8893043c18b437b859a0a221bcc37b06f1111e167831e888b05b4191415f8216057a221c275064611061cc8372887f052c024443d838a0ab411781d4887708bc18d40bd820602f221cc103061910de0a48430886b02dc14c4367816e0a5a19fc33f06cd10ce102831286830d0400844178416105a0e0c18f065106260d881eb0381061e0c48013030d10c605980c6885f07c40de442d841a071c149822706020bfc215c043004910161308404815b02b40974429816e04ba213c103017d10960b6815a8847050c18d4355867e0d521a8c39506a103de03c80f703351086191833b86760d6a1a9c19106a5107e0e28292883b03dc012439786c20d661cd835886ff0e6c1bf434d872e0d321a9c11102590cf61a9819f067a0d9220dc109028604b220cc16b0645105e13781dd049d1056176801887330e6c1cc4413821204f409643a7829e0c6a1d2c3a7074910460b68118881f0a3c14681f30379103610084088817034c16442bf859a0afa057c0af055e0a5a204c0fb0049101e1098211000d101612f801888070b1416480eb068707b400c433980220ce41a142e983be0b1a173c2e905ce00620bbc10b02ee057a200c2d307ff05cc1904349838a087a00ec34900390cee19d839c87fb0834107800687f700fc11143f981660a5a04cc0990245) (q (ReplayFast.packedGroup 6 0x8c0cd40bf82060a8c18982cb017d03f611783f4818f0de4246407d87c60f840b784d680c3018403e40c5818a007c06340b5804a02d4068830501f901de1118077043d04360778342805f0c5401740e1834e04fa06fc2af08cd035e0fd83e2814b02c4012408783560a4c0db80f880ff06ac14c841d00f2115a02fc41703ba09bc105824700be0c0c1ad80e102be0b9c174407583ce0c4a034c4990591010619c804101660fe42068075025e071c24b4037822e059408c84e507c9006600c810b09a500661958037021605ec00c828500d2050c090803905fa116c0b080d3000e0834228406980d2006414282ed05c205ec01b82fd01ae050c086406982f6042c033c1430241006601b810b02f60c9426a80a500d2021c06f80070032019c03f8121063206cc14540198072006409084b903e20c64145407f8026019c25c4037821605ec0a88121023e00dc196832f00fd030e085817b034101fe261823102a201fc0a0803f0186074414e822283470cbc1ea41a183e613120b4c2d308dd02fe05f830f0921053603d822b04f10306261823100fe050401f80c103a2089204fc14f013d01de10e8077068502a6084814d0956104c05b80a880ff0544084843f090a01b403f408f855e0424185404187f2071c05982a904020ce4020800702261154047842a8173050c04fc2ab06660cc405c82570656027c1f184c3045e00340d0416782d2059a0d0c3d507d60f2c1d78419031e05ac0d0807b074604ec19f83b7034602cc270409f813e0cc426a821987c609941f0409f813e0cac1558257045202e4198833307c60f541f584c3075e01ec13a83730732106417f83cb0556123c10a84e881730aac21182310662050c195827302120aac21183a9043209c405c812e87530cc4128814302120cac13984d50666048c1058248815311dc01480a886030dac24842ff87ca114c1f3409f85fe0aac0a1809e85ff0c0417f81c709010bfe17f8301800e083c22442ff85560c0417f8025085a010c03c841a858300fc01d429d862a0834042811e84e711cc1f541d183a2003a131c2af061507ee0b7827283c707ec0f1412782fa049c00c408d811a0c541008295060a0b04039802481ab098c06a418b84de085c07c412583160f2a034c069024907861f583e907ca05bc1ee829d03c10e5617480d487070f8c1ea83bf07060eba19cc0b30975059e0b3833881630abc058416f89da0fa2080c16f0966040204ec09d0519039e1758019064e039c146428f83f60e5414584bd051d06d60da829281270f6c1dd83f107a60f24081809302ca04c20dec1350751031e01284db018d02c618280b0814f103c24380a7002e06f2185c0b302920c2c23044d983f606d41a140a9815211da0ffc305059103d61ea83b707ba0f9413b83ae80ff018403f40ef83fe080c14940ed81de03b414a40f181e203d414a437b86f60fc2266c0b7040105560aa8236898f0d0c20e840d052911c607d830681f30a5c14980f9060d0bde1f382f707d10d0e14b84db052507ee0fe81fb0525080614a8201052d0a3e0748343051503a614780e905150bc60ab847083eb07d417844bf807e052c25f848485a307541f141ef87ce0b441f241d587ba08ac1d741d383aa074c0f78208898705441c8446782ae0e421fac14908cd0dee1fa83c907b60fdc1bd83ba8147098420282eb0145031e07780c6815b00fc05644bf883a04ba25ec01500260bc2032c2b5029e0192148c291037e0a3224dc07b093509de115827680830454020449582f212f206bc10b01ad02e605c8494897b042426344938172124a0d8c1b1097d11e6170828c858f0b8414582c70519028e051828c872308c418d41a1883212cc0d0409f813e130a1aac35507210e4e04f840e858f07ac150c4e3097a0b1a0c5c3e5077e0fa423c83b682470bf4090812303160a8217ec02b00b600e2179c0e9099a047c016803885d307d417941cd842608440e6410d821a13620f0c1e1063d0216042800683b707f40f140538042000c0ed8053049d0a86073805d003106de10081fd036d098e06f82e884b3077c265825901a9073604f800682bf07340af406384220e4a030c06100c6048206ac00501a906060c0832684bb037c150412d832604b212cc24f00be060a0acc16d02b106de0db80068387096412e415f83ba0bf416140f3802e098a06bc15f02c203cc06b41bf837e07c40e144ed87c608141ee41c3854a070a275c37b077d0f4607a80f1053106fe1e882110362091c27583d10362084413682a5037d09b61378271004909ae135826d004913ae1e8821108a113a6085831689cb0efc04983b6889f05cc23a43d9817204aa1e8c2a509c90496092811f02a200e2126c315049a01cc22743cf86460c7c1e782cf07a210641ec40318062001a0d2c3af076e06941ea44e3858603d4163405180a2001a23fc2d30865111e23f84e284bb097400c4445888a0f1c22383c480d3019c034812483870ab40e1447b8422093a0f5c1eb036206f21f6c175049506fe126801f055a06fa190c3ed064106fe0df81c3000611ea0c5c015002e062a038c3ed07e20fd416683f68093082c126404780f201c4125403b808e0124030803a89cf053c08f44e5855a06fa265c211099512c608584b089c7043c00341278142049a25dc2a905290dfe049828886f7) (ReplayFast.packedGroup 6 0x4240964001892a04f40c8835302ee000c0378000800700c40378002801b023c006404182920102024c005000e0354146403f8372073a007c2ad0416003a01ec091099d00b61508290802b08bc15684228007000c02a400180020152005c01f011e02140a380410019001600284d505ca082c00581df04b2071c13683d103fd002e223846a800f128c24f8006800b0b841f584d507960b2c00580050739002e21983be800b00141d783bf073e0e3416f82db005a00541f482cb000a0a94251800b076e04e410581b30822127c0b7800701760bd4056401589aa0b94152803d01620094105846b04e2096424b400585c20b6c016800502aa0cda002c00509aa0b941528015007a131c01280f101da07fc05a81df014d00f60ee830300d20802016c2e5038613540c182e1007a084c027824908920c5c016833504fa061c035403d85ca070c01e80070996077c13582a501e207fa01ec03d05ca070c26a8183009a0a940468317048a00fc18184ad040100f6105803c807f009406881fe807b0b940e18269049100e62108118803f052c01f801f062a10a41fe401f829608c424483fb007211f400f403984620fec0e4848900f212fc2068113022a01fa015c17f0351007e0d5821d08a9005e0e2836707fa003a002c23105e20054002805f0149004e0ab8012802b082c118803d0441004e11a84ae800b037c002400f8056107a002c0050416003615781490572127c00684150862038c0554005855e027c1d3818b0026003c002824b09be11ec024400f813e0abc00f8017002a00e4024400580260bf40248211000a00a404f82af001e0624043404989ba02640034029845a0e9a00bc1d9003d004e0a783a709aa003c109810f002609ec13f833502460922009c0130002043c00b84b90052041a00bc00f013e038419b4013829e0e9c157809f09aa003c00b80a10026043c273817d01ca032419b403b84660032009c0a10026005c1eb8039003e049c126827f066d003e007804900670424235400f801e00ec12f825b04c2101419584d5054a0bb4145809d0146101c0058317006603bc07c81b3035e10ba019c407006606bc02980f88067101c0f180070066093a024c4d50796068c024832f0076096c007832b04a212a407e83dd02de0ebc1f1838306fa0532024c32f0076096c057800f8076096c007403b865a0124007c07302961354197823101be00fc060800f094600ea039c14b046d01760a484ae8093128c19780b309aa0124152805d05d609340738327051a0c5c0e6818480bb012415280b300ba133419580b300920174002807700160054152832d041211ac21e8089081d01761528007080e01cc12381c70219012619580b3019a116c193805d0091033605984d5049a11aa04cc14f013102ce19580d7003e0764059832709aa0cbc066818481af02cc15282af065a0cbc057818103b2033626e846a81670cac0f6801f055e0a94177845b01d60cb418c82f3065e02be26a805b07c9007e00f81b503c502b60e38292803f07f418381db003e136204dc33107d1022e03683fd062a052c04580ad001d022e118820f02960b02036c01d00da0f8a042c153012501b61fe820b00da0efc0ea8085003a0c5405982f505ee02bc1f0821901ae0dd41b9838106ba09040eb82c3081612b4165808b052a026c1f2829b06fe0eda059c21903aa02bc06b8371074a0ca40c68147016e04aa057c32f04e5024e1fe80af042a12ba042c3bf00da00741058093010a03140594085841600740368093019a01dc04240cd83aa09cc1ea821907d6035c220838e81670f741f283d5075e08641db827707d1021610680b3010a0a94207408580da024c1ee820f041a0ff40488085019a0a6c14b844b0402086c2388454819b0f541f483af05ee0edc0d38355084d024e00e83e280db0074105833307c60cac1df827303aa0f541d7821907d6126c1c7401d866a082c1fe80b7018a01b415582a5019a06340498197039204fc21a82f5065a01c41db801d01ee0dea00ec3c5077a0f1c1e0801d078503de14d83d502e60c8425b839d08be0fba066c3fd016e0c5418c812a81270ff405b831502420c64097821b0086102421a406d818a0ff405b822d04160834198832d06ce080414a821b08aa131c0cc80fb08e201b4061818d07aa024c092818d0126103c07b809105c6066c12883bf06760f2a049c3f707920eec04983d30206103c0b280910261031618a82628187030c1d681bd0755030e0618139026e0ed2061c3bd02760eca059c2a500ee0b841458479058e07ac00c84a480ef0cbc1fc80b3056a07242258467038a003419581490189016e1df83d507c60edc1e583af07360e5c250402b845e0ab40e28349040601da00ec2cd053e10e41c482dd057a0a1c0f28387074a0ca40fb82bf068a0e6411c82670476099411f8453005603340ad8167003900ae166829f08720e2c1c0828901220e2416e82bf019613ac1f5802b065a0f32015c10b02f612c40b0802b00b6030a0cdc45903360a040108206836f0bd420141a183420c6a0d9c22f056610f40e282a703f2074a0d8c0050725069e1518310834308b419b415f854604ec081816b031e0cf4213415185b60ac20a0c30106e903de145828d05420db40d881fd05890306084814b090a050407b80c0827f0c0c1b741218042))) (q (q (ReplayFast.packedGroup 5 0xfac1f383e104e60f8c10c801f002e0ebc1ee803907c6007c16883af00f6110c0b980b9077d00d600c83eb09aa0f841ea8335028a005c1d783e307ce0f7401a803987d20b3c003403586660f5200cc0170032022c2284017855a005a007c10909d20ff405b80d3027e003a018c173007100ae16a8074804b031400f800c800b1354002802b03d600fa001c2a5028e0ddc012800309aa082c024402d865a0faa015c0050059009e1698103096900860b18179036e0c3200dc01b0732008423f846880430e640b6832308660b2c1ac83e5054a0a340488119026600841bb401b87aa0d141cc83ff031e0b2c0ac80cb0036009c141804f03dd009e1cc83ff00360c241a2818f01b60e3c0f4842500b20d640138347070a0b6415d81ef05960152013c135076e006c09b8133056e0e441d7401b87320e3c1a2818f084a01641ff81e902b2036c1ac816d0056009c1a3801106820d3c1ab834b069a0fa4200801b023204dc01a401b810602541c78059031e0fa42278483019e0d7c00d82f9074a012c11e81c08057046c08e813501060fa41a38401069e0252011c45f0739003e0cb815c800f094c18f8265018e0e82001c021046208a400780410046000c003839d073e0dac1c6803100560fa2001c021004a08b418e8231045e010c152818b054a135401f828f01d212f40fa80030496121c0ba8455008e1342001c2a50286000c0d04043863a07bc17b81e0807f0a94145403183720fa401883dd09160eda018c3b907e60f7c24e83b080570c7416582cf00e20ee41f983df07620a9400482a3007e0a2a003c4d5079608b418e8231045e0c8c18f81630596001c1e7844500e2000c02682a509820a2a003c4d50416001a012c3e107d208a41178231045a008401183dd004a081413284d706e60e641ae8323063e05a406e82d50486090402b81ad037500961d7816f07d20edc03e82a30281001e116805100b6001c07980490729008e11683e2804308b40294003828e008c01080430005008e084814700c2008c0c983d90049008e084814709aa082c011826f0392089c2648105005600c40fe824b05fa05d40bf804c8057051c26a80a900560a9414783ec80a3082c02d8051060a09b4265800680b7082c0df8007038e018a028c20b052a02b414980b7042e124c028824880a70f8c1168473041608bc118800d089a0edc1d7847309aa0f2c1ee83bf00a605b409c82a500920f9c02d83e902de0bdc15182cf08c9016e19983d50942118c1b182cb05be015606c82b080a70edc1d783bf02720c7413984d507ca0494199805a809f0bec162400d80820032026c10900cd00c609482988007) (ReplayFast.packedGroup 4 0x16007800d0012001400083cb00260efc1ea8165003e009400b83af03aa030c0d283b707ba05bc1b1836506a20b7c1b5838d017e00da009c3e9001f001419583eb001a00041e583bf07aa006c0c7801f06c20e0a006c00d054a042400a81b108750036007832b07d2007c009814f01260032009c015001200cc1f0826501e9003e05c8005066d00261f18005800a002401483be801300141ea800900260eba004c02d00020f2c00d8361055e05ac0c78045026e067c07f805d007610da002c02d00020f2c1ea83b7000a0efc00d8361094e026a002c02d076e00041e583d502d6063c08b801507ba007c1d7813b00120cc41f4802702060404151815f07ca067c1b1836106ca0d441cc838d017a106423a802b01020f9c04b8005069e0f8412a83468003135400783d5028a005c000806d08a1003e018801907d608b41988111006a007400f83e9004a0edc0a1845d02060c5c0078377005e0f9412e82d30041007600f8017003a0c5a018c19d00320fac01a8025076e1354139803d077e04d41c783a3067e00c401c809109ca0fa40a883e4807b006405c833680730f541f18173003e069201ac02500320fac1db84d5022200d401c8331002e0f741f383e905ee007c16782a302060ebc21c84b7061a0e2c1df816306a2050c01e811e8073)) (q (ReplayFast.packedGroup 2 0x11b4004800d039605bc1f483af07c60b4400180010796002c1f0807d000e0dd41b982d305ae0b541b5839907ca05c4008810900ca0da41db82a30329002e0198003800a0cbc002800b00260fac1f483bf001a001400083cb076e0a8c007800307c9004e1998004801f11fc1698022801b005c1ee4009866a) (ReplayFast.packedGroup 0 0x7c0028333000a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1831565 : (runProg 5 (evenMask 217) (s1831565,get4 s1831565 0) p1831565).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h42 h59 h60 h63 h106 h113 h122 h123 h125 h128
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u51 := (R u63 (R u59 (R u57 Z3010 57) 59) 63)
  have u43 := (R u63 (R u59 (R u57 Z3011 57) 59) 63)
  have u27 := (R u63 (R u59 (R u57 Z3012 57) 59) 63)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3917 u42 42) u106 106)
  have u66 := (R (R Z3918 u42 42) u106 106)
  have u3 := (R (R Z3957 u42 42) u106 106)
  have u67 := (R (R Z3958 u42 42) u106 106)
  have u8 := (R (R Z3993 u42 42) u106 106)
  have u72 := (R (R Z3994 u42 42) u106 106)
  have u91 := (R (R (R Z4066 u27 27) u42 42) u106 106)
  have u107 := (R (R (R Z4113 u42 42) u43 43) u106 106)
  have u115 := (R (R (R Z4117 u42 42) u51 51) u106 106)
  have u124 := (R (R (R Z4120 u42 42) u60 60) u106 106)
  have good : Claims4 f s1831565 := ⟨⟨⟨⟨⟨(R u65 Z31 65),(R u71 Z2003 71),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z795 1),Z2483,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1178,(R u115 Z2839 115),Z1178,Z1178⟩,⟨Z1525,Z3778,Z1525,Z1525⟩⟩,⟨⟨(R u71 Z312 71),(R (R u107 Z2219 107) u123 123),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z882,Z2663,Z882,Z882⟩,⟨(R Z1318 u122 122),(R (R (R Z3180 u58 58) u61 61) u64 64),(R Z1318 u122 122),(R Z1318 u122 122)⟩,⟨(R Z1610 u64 64),Z3878,(R Z1610 u64 64),(R Z1610 u64 64)⟩⟩,⟨⟨(R u107 (R u91 Z516 91) 107),(R (R Z2297 u41 41) u61 61),(R u107 (R u91 Z516 91) 107),(R u107 (R u91 Z516 91) 107)⟩,⟨Z987,Z2729,Z987,Z987⟩,⟨(R u91 Z1404 91),Z3372,(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨(R (R Z1744 u66 66) u106 106),Z4054,(R (R Z1744 u66 66) u106 106),(R (R Z1744 u66 66) u106 106)⟩⟩,⟨⟨(R u70 Z670 70),Z2365,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u70 Z1093 70),Z2784,(R u70 Z1093 70),(R u70 Z1093 70)⟩,⟨(R Z1479 u125 125),Z3615,(R Z1479 u125 125),(R Z1479 u125 125)⟩,⟨(R Z1900 u69 69),(R (R Z4114 u42 42) u106 106),(R Z1900 u69 69),(R Z1900 u69 69)⟩⟩⟩,⟨⟨⟨Z161,(R Z2061 u72 72),Z161,Z161⟩,⟨(R u65 Z826 65),(R (R Z2563 u49 49) u58 58),(R u65 Z826 65),(R u65 Z826 65)⟩,⟨(R u121 (R u91 Z1246 91) 121),Z2859,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,⟨Z1530,Z3827,Z1530,Z1530⟩⟩,⟨⟨(R u65 Z396 65),Z2223,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z894 u66 66),(R u115 Z2677 115),(R Z894 u66 66),(R Z894 u66 66)⟩,⟨(R u91 Z1365 91),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R u91 Z1365 91),(R u91 Z1365 91)⟩,⟨Z1634,Z4015,Z1634,Z1634⟩⟩,⟨⟨Z578,(R Z2325 u125 125),Z578,Z578⟩,⟨Z1003,(R (R Z2752 u113 113) u125 125),Z1003,Z1003⟩,⟨(R u124 (R u91 Z1410 91) 124),Z3384,(R u124 (R u91 Z1410 91) 124),(R u124 (R u91 Z1410 91) 124)⟩,⟨(R u115 (R u107 Z1789 107) 115),Z4061,(R u115 (R u107 Z1789 107) 115),(R u115 (R u107 Z1789 107) 115)⟩⟩,⟨⟨(R u70 Z679 70),(R u107 Z2409 107),(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u70 Z1102 70),Z2788,(R u70 Z1102 70),(R u70 Z1102 70)⟩,⟨Z1484,Z3635,Z1484,Z1484⟩,⟨(R u6 Z1925 6),(R (R Z4119 u42 42) u106 106),(R u6 Z1925 6),(R u6 Z1925 6)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u121 Z2107 121),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z845,(R (R Z2592 u113 113) u122 122),Z845,Z845⟩,⟨(R u121 (R u91 Z1255 91) 121),(R Z2884 u64 64),(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,⟨(R u91 Z1561 91),Z3832,(R u91 Z1561 91),(R u91 Z1561 91)⟩⟩,⟨⟨(R u65 Z405 65),(R u124 (R u107 Z2259 107) 124),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u115 Z931 115),(R u124 Z2684 124),(R u115 Z931 115),(R u115 Z931 115)⟩,⟨(R (R u91 Z1374 91) u123 123),(R u128 (R u124 Z3307 124) 128),(R (R u91 Z1374 91) u123 123),(R (R u91 Z1374 91) u123 123)⟩,⟨(R u65 Z1673 65),Z4027,(R u65 Z1673 65),(R u65 Z1673 65)⟩⟩,⟨⟨Z619,Z2329,Z619,Z619⟩,⟨Z1043,Z2758,Z1043,Z1043⟩,⟨(R u124 Z1417 124),Z3510,(R u124 Z1417 124),(R u124 Z1417 124)⟩,⟨Z1835,Z4086,Z1835,Z1835⟩⟩,⟨⟨(R u71 Z726 71),(R u107 Z2421 107),(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u71 Z1148 71),Z2803,(R u71 Z1148 71),(R u71 Z1148 71)⟩,⟨Z1491,Z3758,Z1491,Z1491⟩,⟨(R u70 Z1949 70),Z4151,(R u70 Z1949 70),(R u70 Z1949 70)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u107 Z2203 107),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z873,(R (R u115 (R Z2646 u113 113) 115) u123 123),Z873,Z873⟩,⟨(R (R Z1291 u25 25) u58 58),(R u128 (R u124 Z3096 124) 128),(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,⟨(R u91 Z1572 91),Z3874,(R u91 Z1572 91),(R u91 Z1572 91)⟩⟩,⟨⟨(R (R Z469 u66 66) u106 106),Z2276,(R (R Z469 u66 66) u106 106),(R (R Z469 u66 66) u106 106)⟩,⟨(R u115 (R u91 Z942 91) 115),(R u124 Z2693 124),(R u115 (R u91 Z942 91) 115),(R u115 (R u91 Z942 91) 115)⟩,⟨Z1389,Z3320,Z1389,Z1389⟩,⟨Z1693,Z4043,Z1693,Z1693⟩⟩,⟨⟨(R u6 Z642 6),Z2357,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u6 Z1063 6),Z2776,(R u6 Z1063 6),(R u6 Z1063 6)⟩,⟨(R (R Z1450 u25 25) u61 61),Z3564,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,⟨Z1883,Z4098,Z1883,Z1883⟩⟩,⟨⟨(R u71 Z732 71),(R Z2461 u64 64),(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R u71 Z1155 71),(R u63 Z2815 63),(R u71 Z1155 71),(R u71 Z1155 71)⟩,⟨Z1513,Z3762,Z1513,Z1513⟩,(R u71 Z1994 71)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u71 Z2004 71),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z798 1),Z2541,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1181,(R u115 Z2844 115),Z1181,Z1181⟩,⟨Z1526,Z3803,Z1526,Z1526⟩⟩,⟨⟨(R u71 Z313 71),(R (R u107 Z2220 107) u123 123),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z884,Z2666,Z884,Z884⟩,⟨(R Z1319 u122 122),(R (R (R Z3181 u58 58) u61 61) u64 64),(R Z1319 u122 122),(R Z1319 u122 122)⟩,⟨(R Z1611 u64 64),Z3879,(R Z1611 u64 64),(R Z1611 u64 64)⟩⟩,⟨⟨(R u107 (R u91 Z519 91) 107),(R (R Z2299 u41 41) u61 61),(R u107 (R u91 Z519 91) 107),(R u107 (R u91 Z519 91) 107)⟩,⟨Z993,(R (R Z2747 u113 113) u125 125),Z993,Z993⟩,⟨(R u124 (R u91 Z1405 91) 124),Z3373,(R u124 (R u91 Z1405 91) 124),(R u124 (R u91 Z1405 91) 124)⟩,⟨(R (R Z1745 u66 66) u106 106),Z4056,(R (R Z1745 u66 66) u106 106),(R (R Z1745 u66 66) u106 106)⟩⟩,⟨⟨(R u70 Z673 70),(R Z2381 u106 106),(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u70 Z1095 70),Z2785,(R u70 Z1095 70),(R u70 Z1095 70)⟩,⟨Z1481,Z3616,Z1481,Z1481⟩,⟨(R Z1901 u69 69),(R (R Z4115 u42 42) u106 106),(R Z1901 u69 69),(R Z1901 u69 69)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u121 (R u107 Z2102 107) 121),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R u65 Z830 65),(R (R Z2588 u113 113) u122 122),(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R u121 Z1249 121),(R Z2880 u64 64),(R u121 Z1249 121),(R u121 Z1249 121)⟩,⟨Z1531,Z3828,Z1531,Z1531⟩⟩,⟨⟨(R u65 Z399 65),Z2241,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z896 u66 66),(R u124 (R u115 Z2678 115) 124),(R Z896 u66 66),(R Z896 u66 66)⟩,⟨(R (R u91 Z1370 91) u123 123),(R u128 (R u124 Z3301 124) 128),(R (R u91 Z1370 91) u123 123),(R (R u91 Z1370 91) u123 123)⟩,⟨(R u1 Z1644 1),Z4016,(R u1 Z1644 1),(R u1 Z1644 1)⟩⟩,⟨⟨(R Z602 u5 5),(R Z2326 u125 125),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1004,Z2753,Z1004,Z1004⟩,⟨(R u124 (R u91 Z1411 91) 124),Z3415,(R u124 (R u91 Z1411 91) 124),(R u124 (R u91 Z1411 91) 124)⟩,⟨Z1799,(R (R Z4079 u42 42) u106 106),Z1799,Z1799⟩⟩,⟨⟨Z682,Z2410,Z682,Z682⟩,⟨(R u70 Z1103 70),Z2796,(R u70 Z1103 70),(R u70 Z1103 70)⟩,⟨Z1485,Z3654,Z1485,Z1485⟩,⟨(R u70 Z1938 70),(R (R Z4121 u42 42) u106 106),(R u70 Z1938 70),(R u70 Z1938 70)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u121 Z2109 121),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z860,(R (R u115 (R Z2641 u113 113) 115) u123 123),Z860,Z860⟩,⟨(R u121 (R u91 Z1257 91) 121),(R Z2885 u64 64),(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,⟨(R u91 Z1565 91),Z3854,(R u91 Z1565 91),(R u91 Z1565 91)⟩⟩,⟨⟨(R u65 Z411 65),(R u124 Z2266 124),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u115 (R u91 Z933 91) 115),(R u124 Z2687 124),(R u115 (R u91 Z933 91) 115),(R u115 (R u91 Z933 91) 115)⟩,⟨Z1375,(R u128 (R u124 Z3308 124) 128),Z1375,Z1375⟩,⟨(R u65 Z1675 65),Z4032,(R u65 Z1675 65),(R u65 Z1675 65)⟩⟩,⟨⟨(R Z627 u69 69),Z2332,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1048,Z2764,Z1048,Z1048⟩,⟨(R u124 Z1419 124),Z3512,(R u124 Z1419 124),(R u124 Z1419 124)⟩,⟨Z1849,Z4088,Z1849,Z1849⟩⟩,⟨⟨(R u71 Z727 71),(R Z2456 u64 64),(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u71 Z1150 71),Z2805,(R u71 Z1150 71),(R u71 Z1150 71)⟩,⟨Z1494,Z3759,Z1494,Z1494⟩,⟨(R u70 Z1950 70),Z4158,(R u70 Z1950 70),(R u70 Z1950 70)⟩⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u107 Z2211 107),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z875,Z2647,Z875,Z875⟩,⟨(R (R Z1292 u25 25) u58 58),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,⟨(R Z1584 u127 127),Z3875,(R Z1584 u127 127),(R Z1584 u127 127)⟩⟩,⟨⟨(R (R Z472 u66 66) u106 106),Z2278,(R (R Z472 u66 66) u106 106),(R (R Z472 u66 66) u106 106)⟩,⟨Z964,Z2700,Z964,Z964⟩,⟨Z1392,Z3333,Z1392,Z1392⟩,⟨(R (R Z1718 u2 2) u42 42),Z4046,(R (R Z1718 u2 2) u42 42),(R (R Z1718 u2 2) u42 42)⟩⟩,⟨⟨(R u70 Z664 70),Z2358,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u6 Z1067 6),Z2780,(R u6 Z1067 6),(R u6 Z1067 6)⟩,⟨(R (R Z1451 u25 25) u61 61),Z3566,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,⟨Z1889,Z4100,Z1889,Z1889⟩⟩,⟨⟨Z758,(R u128 Z2467 128),Z758,Z758⟩,⟨(R u71 Z1156 71),(R u115 Z2833 115),(R u71 Z1156 71),(R u71 Z1156 71)⟩,⟨Z1514,Z3763,Z1514,Z1514⟩,(R u71 Z1997 71)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2028,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z821 65),Z2560,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R Z1212 u72 72),(R u115 Z2845 115),(R Z1212 u72 72),(R Z1212 u72 72)⟩,⟨Z1528,Z3816,Z1528,Z1528⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u107 Z2221 107) u123 123),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z886,(R u124 (R u115 Z2675 115) 124),Z886,Z886⟩,⟨(R Z1320 u122 122),(R u128 Z3198 128),(R Z1320 u122 122),(R Z1320 u122 122)⟩,⟨(R Z1613 u64 64),Z3880,(R Z1613 u64 64),(R Z1613 u64 64)⟩⟩,⟨⟨Z527,Z2320,Z527,Z527⟩,⟨Z1001,(R (R Z2748 u113 113) u125 125),Z1001,Z1001⟩,⟨(R u91 Z1407 91),Z3375,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u115 (R u107 Z1780 107) 115),Z4058,(R u115 (R u107 Z1780 107) 115),(R u115 (R u107 Z1780 107) 115)⟩⟩,⟨⟨(R u70 Z676 70),(R u63 Z2385 63),(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u70 Z1097 70),Z2786,(R u70 Z1097 70),(R u70 Z1097 70)⟩,⟨Z1482,Z3617,Z1482,Z1482⟩,⟨(R u6 Z1912 6),(R (R Z4116 u42 42) u106 106),(R u6 Z1912 6),(R u6 Z1912 6)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u121 (R u107 Z2104 107) 121),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R u65 Z832 65),(R (R Z2589 u113 113) u122 122),(R u65 Z832 65),(R u65 Z832 65)⟩,⟨(R u121 Z1251 121),(R Z2881 u64 64),(R u121 Z1251 121),(R u121 Z1251 121)⟩,⟨Z1534,Z3829,Z1534,Z1534⟩⟩,⟨⟨(R u65 Z402 65),(R u124 (R u107 Z2255 107) 124),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u91 Z926 91),(R u124 (R u115 Z2681 115) 124),(R u91 Z926 91),(R u91 Z926 91)⟩,⟨(R (R u91 Z1371 91) u123 123),(R u128 (R u124 Z3302 124) 128),(R (R u91 Z1371 91) u123 123),(R (R u91 Z1371 91) u123 123)⟩,⟨(R u1 Z1647 1),Z4019,(R u1 Z1647 1),(R u1 Z1647 1)⟩⟩,⟨⟨Z610,(R Z2327 u125 125),Z610,Z610⟩,⟨Z1019,Z2754,Z1019,Z1019⟩,⟨(R u124 Z1414 124),Z3441,(R u124 Z1414 124),(R u124 Z1414 124)⟩,⟨Z1824,Z4082,Z1824,Z1824⟩⟩,⟨⟨(R u71 Z720 71),Z2412,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u71 Z1142 71),Z2797,(R u71 Z1142 71),(R u71 Z1142 71)⟩,⟨Z1488,Z3735,Z1488,Z1488⟩,⟨(R u70 Z1941 70),Z4148,(R u70 Z1941 70),(R u70 Z1941 70)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u107 Z2198 107),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z868 u2 2),(R (R u115 (R Z2642 u113 113) 115) u123 123),(R Z868 u2 2),(R Z868 u2 2)⟩,⟨(R u121 (R u91 Z1258 91) 121),(R u121 Z2944 121),(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,⟨(R u91 Z1566 91),Z3861,(R u91 Z1566 91),(R u91 Z1566 91)⟩⟩,⟨⟨(R (R Z443 u2 2) u42 42),(R u124 Z2268 124),(R (R Z443 u2 2) u42 42),(R (R Z443 u2 2) u42 42)⟩,⟨(R u115 Z937 115),(R u124 Z2688 124),(R u115 Z937 115),(R u115 Z937 115)⟩,⟨Z1386,(R u128 (R u124 Z3309 124) 128),Z1386,Z1386⟩,⟨(R u65 Z1679 65),Z4035,(R u65 Z1679 65),(R u65 Z1679 65)⟩⟩,⟨⟨(R Z628 u69 69),Z2339,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1051 u69 69),Z2767,(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨(R u124 Z1420 124),Z3515,(R u124 Z1420 124),(R u124 Z1420 124)⟩,⟨Z1850,(R (R Z4091 u42 42) u106 106),Z1850,Z1850⟩⟩,⟨⟨(R u71 Z729 71),(R Z2458 u64 64),(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R u71 Z1152 71),Z2806,(R u71 Z1152 71),(R u71 Z1152 71)⟩,⟨Z1496,Z3760,Z1496,Z1496⟩,⟨(R u70 Z1951 70),Z4160,(R u70 Z1951 70),(R u70 Z1951 70)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u107 Z2214 107),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z878,Z2659,Z878,Z878⟩,⟨(R (R Z1294 u25 25) u58 58),Z3158,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,⟨Z1587,Z3876,Z1587,Z1587⟩⟩,⟨⟨(R u107 Z507 107),Z2280,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨Z976,(R (R Z2721 u49 49) u61 61),Z976,Z976⟩,⟨(R u91 Z1402 91),Z3335,(R u91 Z1402 91),(R u91 Z1402 91)⟩,⟨(R (R Z1741 u66 66) u106 106),Z4050,(R (R Z1741 u66 66) u106 106),(R (R Z1741 u66 66) u106 106)⟩⟩,⟨⟨(R u70 Z667 70),Z2359,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u6 Z1077 6),Z2782,(R u6 Z1077 6),(R u6 Z1077 6)⟩,⟨(R Z1476 u125 125),Z3591,(R Z1476 u125 125),(R Z1476 u125 125)⟩,⟨Z1892,(R (R Z4102 u42 42) u106 106),Z1892,Z1892⟩⟩,⟨⟨(R Z787 u72 72),(R u128 Z2471 128),(R Z787 u72 72),(R Z787 u72 72)⟩,⟨Z1158,Z2835,Z1158,Z1158⟩,⟨Z1518,Z3764,Z1518,Z1518⟩,(R u71 Z2000 71)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z2060 u72 72),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u65 Z824 65),(R (R Z2562 u49 49) u58 58),(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R Z1213 u72 72),(R Z2856 u127 127),(R Z1213 u72 72),(R Z1213 u72 72)⟩,⟨Z1529,Z3826,Z1529,Z1529⟩⟩,⟨⟨(R u1 Z373 1),(R (R u107 Z2222 107) u123 123),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z892 u66 66),(R u115 Z2676 115),(R Z892 u66 66),(R Z892 u66 66)⟩,⟨(R Z1321 u122 122),(R (R Z3209 u122 122) u125 125),(R Z1321 u122 122),(R Z1321 u122 122)⟩,⟨(R u128 Z1617 128),Z3881,(R u128 Z1617 128),(R u128 Z1617 128)⟩⟩,⟨⟨Z577,(R Z2323 u125 125),Z577,Z577⟩,⟨Z1002,(R (R Z2751 u113 113) u125 125),Z1002,Z1002⟩,⟨(R u124 (R u91 Z1408 91) 124),Z3378,(R u124 (R u91 Z1408 91) 124),(R u124 (R u91 Z1408 91) 124)⟩,⟨(R u115 (R u107 Z1786 107) 115),Z4059,(R u115 (R u107 Z1786 107) 115),(R u115 (R u107 Z1786 107) 115)⟩⟩,⟨⟨(R u70 Z677 70),(R u63 Z2398 63),(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u70 Z1100 70),Z2787,(R u70 Z1100 70),(R u70 Z1100 70)⟩,⟨Z1483,Z3619,Z1483,Z1483⟩,⟨(R u6 Z1920 6),(R (R Z4118 u42 42) u106 106),(R u6 Z1920 6),(R u6 Z1920 6)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u121 (R u107 Z2106 107) 121),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R Z840 u113 113),(R (R Z2591 u113 113) u122 122),(R Z840 u113 113),(R Z840 u113 113)⟩,⟨(R u121 Z1252 121),(R Z2883 u64 64),(R u121 Z1252 121),(R u121 Z1252 121)⟩,⟨(R u63 Z1538 63),Z3830,(R u63 Z1538 63),(R u63 Z1538 63)⟩⟩,⟨⟨(R u65 Z403 65),(R u124 (R u107 Z2257 107) 124),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u115 Z928 115),(R u124 (R u115 Z2682 115) 124),(R u115 Z928 115),(R u115 Z928 115)⟩,⟨(R (R u91 Z1372 91) u123 123),(R u128 (R u124 Z3303 124) 128),(R (R u91 Z1372 91) u123 123),(R (R u91 Z1372 91) u123 123)⟩,⟨(R u65 Z1670 65),(R (R Z4021 u42 42) u106 106),(R u65 Z1670 65),(R u65 Z1670 65)⟩⟩,⟨⟨Z613,(R Z2328 u125 125),Z613,Z613⟩,⟨(R Z1027 u5 5),Z2755,(R Z1027 u5 5),(R Z1027 u5 5)⟩,⟨(R u124 Z1416 124),Z3495,(R u124 Z1416 124),(R u124 Z1416 124)⟩,⟨Z1825,Z4085,Z1825,Z1825⟩⟩,⟨⟨(R u71 Z723 71),(R u107 Z2419 107),(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u71 Z1146 71),Z2802,(R u71 Z1146 71),(R u71 Z1146 71)⟩,⟨Z1490,Z3756,Z1490,Z1490⟩,⟨(R u70 Z1944 70),Z4149,(R u70 Z1944 70),(R u70 Z1944 70)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u107 Z2201 107),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z870 u2 2),(R (R u115 (R Z2644 u113 113) 115) u123 123),(R Z870 u2 2),(R Z870 u2 2)⟩,⟨Z1269,(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125),Z1269,Z1269⟩,⟨(R u91 Z1571 91),Z3866,(R u91 Z1571 91),(R u91 Z1571 91)⟩⟩,⟨⟨Z450,(R u124 Z2269 124),Z450,Z450⟩,⟨(R u115 (R u91 Z939 91) 115),(R u124 Z2691 124),(R u115 (R u91 Z939 91) 115),(R u115 (R u91 Z939 91) 115)⟩,⟨Z1387,(R u128 (R Z3314 u127 127) 128),Z1387,Z1387⟩,⟨(R Z1687 u113 113),(R (R Z4037 u42 42) u106 106),(R Z1687 u113 113),(R Z1687 u113 113)⟩⟩,⟨⟨(R u6 Z641 6),Z2345,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1053 u69 69),Z2768,(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨(R u124 Z1421 124),Z3524,(R u124 Z1421 124),(R u124 Z1421 124)⟩,⟨Z1852,Z4097,Z1852,Z1852⟩⟩,⟨⟨(R u71 Z730 71),(R Z2460 u64 64),(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u71 Z1153 71),(R u63 Z2808 63),(R u71 Z1153 71),(R u71 Z1153 71)⟩,⟨Z1508,Z3761,Z1508,Z1508⟩,⟨(R u7 Z1973 7),Z4163,(R u7 Z1973 7),(R u7 Z1973 7)⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R u107 Z2217 107) u123 123),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z880,Z2660,Z880,Z880⟩,⟨(R Z1317 u122 122),(R (R (R Z3179 u58 58) u61 61) u64 64),(R Z1317 u122 122),(R Z1317 u122 122)⟩,⟨(R Z1609 u64 64),Z3877,(R Z1609 u64 64),(R Z1609 u64 64)⟩⟩,⟨⟨(R u107 (R u91 Z510 91) 107),Z2291,(R u107 (R u91 Z510 91) 107),(R u107 (R u91 Z510 91) 107)⟩,⟨Z977,(R (R Z2722 u49 49) u61 61),Z977,Z977⟩,⟨(R u91 Z1403 91),Z3339,(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨(R (R Z1743 u66 66) u106 106),(R (R Z4052 u42 42) u106 106),(R (R Z1743 u66 66) u106 106),(R (R Z1743 u66 66) u106 106)⟩⟩,⟨⟨(R u70 Z668 70),Z2363,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u70 Z1089 70),Z2783,(R u70 Z1089 70),(R u70 Z1089 70)⟩,⟨(R Z1477 u125 125),Z3614,(R Z1477 u125 125),(R Z1477 u125 125)⟩,⟨Z1895,Z4108,Z1895,Z1895⟩⟩,⟨⟨(R Z789 u72 72),(R u128 Z2473 128),(R Z789 u72 72),(R Z789 u72 72)⟩,⟨Z1163,(R u115 Z2838 115),Z1163,Z1163⟩,⟨Z1519,Z3776,Z1519,Z1519⟩,(R u71 Z2002 71)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1831565 ok1831565)
