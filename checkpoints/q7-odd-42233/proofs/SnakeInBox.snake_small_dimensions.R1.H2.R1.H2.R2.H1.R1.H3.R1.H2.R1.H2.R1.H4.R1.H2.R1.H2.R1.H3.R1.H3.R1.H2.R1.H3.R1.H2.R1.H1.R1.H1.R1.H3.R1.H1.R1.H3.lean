import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2476895 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3375461) (lf 286739) (lf 286739)) (lf 11879686309) (lf 132506252353741) (lf 139104127639757)) (node (node (lf 1695919) (lf 14228168788) (lf 1695919) (lf 1695919)) (lf 105015642742935) (lf 16711885013) (lf 811059)) (node (node (lf 2214830101) (lf 15704662122) (lf 2214830101) (lf 2214830101)) (lf 104466222547104) (lf 9298167940976408625308) (lf 141304224751841)) (node (node (lf 88253503491431971867082756) (lf 119860995244116) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12175256455500821782594) (lf 15906676933) (lf 3522861))) (node (node (node (lf 565253) (lf 3408241) (lf 565253) (lf 565253)) (lf 16040468655) (lf 1794259) (lf 62129856929839)) (node (node (lf 5570256915) (lf 1187975) (lf 5570256915) (lf 5570256915)) (lf 1405189058061467672) (lf 122610379350219) (lf 8523833451)) (node (node (lf 8117414157133615939732) (lf 15301640216) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1613893) (lf 15101321375) (lf 3350935)) (node (node (lf 10846928735012546469894) (lf 128657893703776) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 6241755211) (lf 1974441) (lf 3440955))) (node (node (node (lf 756683911430455428) (lf 3473785) (lf 756683911430455428) (lf 756683911430455428)) (lf 16174686381) (lf 121510599237829) (lf 16040943823)) (node (node (lf 46732801155093) (lf 15033491552) (lf 46732801155093) (lf 46732801155093)) (lf 8389107757) (lf 68725718605901) (lf 140754468831420)) (node (node (lf 12819095703) (lf 138549740404776) (lf 12819095703) (lf 12819095703)) (lf 117111747322053) (lf 12986944728738600517712) (lf 3244303)) (node (node (lf 2751766537) (lf 139654083887216) (lf 2751766537) (lf 2751766537)) (lf 8707854109071898132676) (lf 61030076801099) (lf 3490121))) (node (node (node (lf 1679533) (lf 3506559) (lf 1679533) (lf 1679533)) (lf 1482805) (lf 122060287819926) (lf 132507192107217)) (node (node (lf 2214797333) (lf 11275477032) (lf 2214797333) (lf 2214797333)) (lf 69823216672815) (lf 139103053766869) (lf 141304358756543)) (node (node (lf 87650737709102135901454371) (lf 123157516910646) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1695943) (lf 9445746397715736690848) (lf 3178785)) (node (lf 128654538801323) (lf 16040714439) (lf 59930565189709) (lf 3277145)))) (node (node (node (node (lf 1335429) (lf 3506533) (lf 1335429) (lf 1335429)) (lf 15906218149) (lf 8855446076609906966672) (lf 139104396091565)) (node (node (lf 270353) (lf 15301640197) (lf 270353) (lf 270353)) (lf 104465886920854) (lf 123709622493385) (lf 1720498)) (node (node (lf 6241361941) (lf 16644186232) (lf 6241361941) (lf 6241361941)) (lf 140750240481440) (lf 53332690034719) (lf 17249050849)) (node (node (lf 125906229436579) (lf 131955623329876) (lf 125906229436579) (lf 125906229436579)) (lf 129206509478091) (lf 129757741613220) (lf 3309873))) (node (node (node (lf 1613957) (lf 3506545) (lf 1613957) (lf 1613957)) (lf 12819226791) (lf 14698569875) (lf 69826438324271)) (node (node (lf 12013707411) (lf 11275395112) (lf 12013707411) (lf 12013707411)) (lf 4094058523) (lf 999920078253867162) (lf 1007723)) (node (node (lf 6375612447) (lf 16912449560) (lf 6375612447) (lf 6375612447)) (lf 55531042021443) (lf 17114587355) (lf 3514795)) (node (node (lf 11745435815) (lf 139653010145376) (lf 11745435815) (lf 11745435815)) (lf 7315529805) (lf 16712081637) (lf 3178821))) (node (node (node (lf 630801) (lf 3375485) (lf 630801) (lf 630801)) (lf 434227) (lf 990910679573217476) (lf 17114718415)) (node (node (lf 99516339626131) (lf 15704580202) (lf 99516339626131) (lf 99516339626131)) (lf 12685058221) (lf 53332555767837) (lf 2089087)) (node (node (lf 53328528793625) (lf 116560312827956) (lf 53328528793625) (lf 53328528793625)) (lf 8412634141899923931268) (lf 12986944727638820388896) (lf 3522835)) (node (lf 1400875) (lf 6376005711) (lf 109412288167125515646877738) (lf 3260747))) (node (node (node (lf 647185) (lf 1187973) (lf 647185) (lf 647185)) (lf 99517816152213) (lf 66526963769429) (lf 16175177905)) (node (node (lf 6107144219) (lf 12215001142) (lf 6107144219) (lf 6107144219)) (lf 17114325175) (lf 123709890928845) (lf 140754602934462)) (node (node (lf 11476983971) (lf 136351656640566) (lf 11476983971) (lf 11476983971)) (lf 12101460473106039095304) (lf 6778806307) (lf 3424547)) (node (lf 3020251173) (lf 62127843434569) (lf 62129722662989) (lf 3490139)))) (node (node (node (node (lf 1597575) (lf 3441003) (lf 1597575) (lf 1597575)) (lf 3288719403) (lf 5704933443) (lf 9298240007368016167084)) (node (node (lf 1319057) (lf 16107044869) (lf 1319057) (lf 1319057)) (lf 8120623157) (lf 1794139) (lf 2039929)) (node (node (lf 12684861595) (lf 17046839422) (lf 12684861595) (lf 12684861595)) (lf 6644342851) (lf 69825364451359) (lf 17248952545)) (node (node (lf 6641602578041397330052) (lf 123159932829786) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 129207314800843) (lf 16040648871) (lf 3522869))) (node (node (node (lf 581639) (lf 3473779) (lf 581639) (lf 581639)) (lf 26941189365801) (lf 51132995624981) (lf 132507192090831)) (node (node (lf 12013756563) (lf 12214919222) (lf 12013756563) (lf 12013756563)) (lf 3422904347) (lf 1810525) (lf 1711436586065690716)) (node (node (lf 6375858207) (lf 109962437656616) (lf 6375858207) (lf 6375858207)) (lf 55531042086981) (lf 17114587343) (lf 3178765)) (node (node (lf 12282290339) (lf 138553766936676) (lf 12282290339) (lf 12282290339)) (lf 13758980293) (lf 15369576617) (lf 3162439))) (node (node (node (lf 9887797121271134814212) (lf 3473789) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 417827) (lf 14564352151) (lf 62129856946257)) (node (node (lf 954848892909928580) (lf 16644104312) (lf 954848892909928580) (lf 954848892909928580)) (lf 16980091037) (lf 68725718556701) (lf 69826438225983)) (node (node (lf 15100813471) (lf 128654940913716) (lf 15100813471) (lf 15100813471)) (lf 1630279) (lf 141302345490649) (lf 3227927)) (node (lf 7181017131) (lf 7449731143) (lf 129758144315562) (lf 3211601))) (node (node (node (lf 1302673) (lf 11275378728) (lf 1302673) (lf 1302673)) (lf 103366241173652) (lf 66526426865689) (lf 9445818464107209818288)) (node (node (lf 120407060603027) (lf 14228267092) (lf 120407060603027) (lf 120407060603027)) (lf 140200551833759) (lf 139103322218653) (lf 141304359002353)) (node (node (lf 1351717) (lf 119860189937736) (lf 1351717) (lf 1351717)) (lf 14027399365) (lf 59930162520133) (lf 3227943)) (node (lf 7315267629) (lf 62128917192781) (lf 68726792429645) (lf 3318163)))) (node (node (node (node (lf 873787397950718084) (lf 3285391) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449600047) (lf 1745107) (lf 9298240007367613317292)) (node (node (lf 1812111379) (lf 16912523388) (lf 1812111379) (lf 1812111379)) (lf 3557105689) (lf 104576584825608357357961290) (lf 8523849851)) (node (node (lf 14832378013) (lf 13422362648) (lf 14832378013) (lf 14832378013)) (lf 13356277955) (lf 123710025195727) (lf 3195139)) (node (node (lf 1368103) (lf 136354072559706) (lf 1368103) (lf 1368103)) (lf 1053962173398221003) (lf 1876169) (lf 3178809))) (node (node (node (lf 1630343) (lf 3375481) (lf 1630343) (lf 1630343)) (lf 11879702701) (lf 12544182333624451366932) (lf 16175194287)) (node (node (lf 46730922074131) (lf 14228185172) (lf 46730922074131) (lf 46730922074131)) (lf 11585104751532353863706) (lf 53332555816989) (lf 141304224653533)) (node (node (lf 14966595743) (lf 125355600674856) (lf 14966595743) (lf 14966595743)) (lf 117111478853827) (lf 53332690051161) (lf 3293453)) (node (node (lf 3288670247) (lf 138554169589866) (lf 3288670247) (lf 3288670247)) (lf 14832771277) (lf 1925227) (lf 3375433))) (node (node (node (lf 1286277) (lf 3383707) (lf 1286277) (lf 1286277)) (lf 12148170899) (lf 14966907031) (lf 13577312605488510795824)) (node (node (lf 10256632915856606773254) (lf 17046757502) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1564735) (lf 123709890977997) (lf 14093884496544365527102)) (node (node (lf 2885984291) (lf 139650057355316) (lf 2885984291) (lf 2885984291)) (lf 1646791) (lf 9445746397716005191888) (lf 3244315)) (node (lf 129204361732267) (lf 13893198023) (lf 68727060930667) (lf 3424597))) (node (node (node (lf 1433735) (lf 12214902838) (lf 1433735) (lf 1433735)) (lf 1499191) (lf 66526426767385) (lf 974899)) (node (node (lf 2214830107) (lf 15033573472) (lf 2214830107) (lf 2214830107)) (lf 17248542897) (lf 8265136760400524181660) (lf 17249067257)) (node (node (lf 29140078370853) (lf 131954818023496) (lf 29140078370853) (lf 29140078370853)) (lf 58829040083011) (lf 1603340847750594596) (lf 3195179)) (node (lf 90673421238059478307651620) (lf 101553901350691461298487312) (lf 132507057873101) (lf 3440993))))) (node (node (node (node (node (lf 548883) (lf 3391845) (lf 548883) (lf 548883)) (lf 12685025453) (lf 132506252353737) (lf 139104127639725)) (node (node (lf 927837191354318982) (lf 14630469637) (lf 927837191354318982) (lf 927837191354318982)) (lf 104465887019174) (lf 15101272265) (lf 679987)) (node (node (lf 4093911069) (lf 16107044881) (lf 4093911069) (lf 4093911069)) (lf 140750240579760) (lf 1826911) (lf 17249050873)) (node (node (lf 88255274378863047984037892) (lf 123159530176596) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12175328513094859710530) (lf 15906676901) (lf 3522863))) (node (node (node (lf 1122437) (lf 3441009) (lf 1122437) (lf 1122437)) (lf 11745452199) (lf 1728707) (lf 69826572574799)) (node (node (lf 82814444134824463330082835) (lf 196615) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4228358187) (lf 121510733373595) (lf 8523833435)) (node (node (lf 1302559) (lf 15704342552) (lf 1302559) (lf 1302559)) (lf 46734143692867) (lf 140202833862863) (lf 3416479)) (node (node (lf 10846928735012479320070) (lf 131956428636256) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 7315497035) (lf 2040009) (lf 3522875))) (node (node (node (lf 900799099506311300) (lf 3506553) (lf 900799099506311300) (lf 900799099506311300)) (lf 16174686377) (lf 121510599237781) (lf 16040943791)) (node (node (lf 46732801187861) (lf 15301640199) (lf 46732801187861) (lf 46732801187861)) (lf 8389107741) (lf 68725718605853) (lf 140754468700348)) (node (node (lf 14966579351) (lf 139649252048936) (lf 14966579351) (lf 14966579351)) (lf 125908377215173) (lf 12986944728738600517664) (lf 3260687)) (node (node (lf 10920688686960707141640) (lf 138555109113976) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1695823) (lf 61030076801067) (lf 3162443))) (node (node (node (lf 918828892453732484) (lf 3539327) (lf 918828892453732484) (lf 918828892453732484)) (lf 33538661834773) (lf 122059885166742) (lf 132507192107185)) (node (node (lf 84628054144109948558278664) (lf 12080021521) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 69823216672799) (lf 121510733455517) (lf 140203773386943)) (node (node (lf 11208532131) (lf 125356540198966) (lf 11208532131) (lf 11208532131)) (lf 1646665) (lf 9445746396616225063072) (lf 3211553)) (node (lf 128654538793122) (lf 16040845519) (lf 59930565189677) (lf 3359067)))) (node (node (node (node (lf 1597573) (lf 3539301) (lf 1597573) (lf 1597573)) (lf 15906349229) (lf 8855446076609772716176) (lf 139104127590605)) (node (node (lf 401425) (lf 15301910628) (lf 401425) (lf 401425)) (lf 855784546461073558) (lf 136904298930389) (lf 8523817079)) (node (node (lf 85837127663781805736280084) (lf 16912449553) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 140750106263712) (lf 69825498701903) (lf 141303956250849)) (node (node (lf 99517413531813) (lf 136353669906516) (lf 99517413531813) (lf 99517413531813)) (lf 129207314784459) (lf 1958087) (lf 3391797))) (node (node (node (lf 73735) (lf 3359091) (lf 73735) (lf 73735)) (lf 16040452263) (lf 1744981) (lf 13503521126143666798638)) (node (node (lf 14161191059) (lf 12080021511) (lf 14161191059) (lf 14161191059)) (lf 4228276267) (lf 999920078253801626) (lf 1007707)) (node (node (lf 4228112411) (lf 17046683672) (lf 4228112411) (lf 4228112411)) (lf 46734412161093) (lf 14967070879) (lf 3547567)) (node (node (lf 12282306727) (lf 128658162139236) (lf 12282306727) (lf 12282306727)) (lf 6241755205) (lf 16175112361) (lf 3195205))) (node (node (node (lf 368669) (lf 3391869) (lf 368669) (lf 368669)) (lf 3557187619) (lf 990910679573217428) (lf 17114718383)) (node (node (lf 117110136283283) (lf 16107044871) (lf 117110136283283) (lf 117110136283283)) (lf 12685058205) (lf 68725987057741) (lf 69826975227999)) (node (node (lf 53328528777241) (lf 119858847760436) (lf 53328528777241) (lf 53328528777241)) (lf 8412670170696942895236) (lf 123710025212121) (lf 3178773)) (node (lf 3154485291) (lf 7449747535) (lf 130857723322570) (lf 3293515))) (node (node (node (lf 385055) (lf 196613) (lf 385055) (lf 385055)) (lf 103915996881045) (lf 53332287332377) (lf 132507057660081)) (node (node (lf 6107160603) (lf 13422362641) (lf 6107160603) (lf 6107160603)) (lf 17114325167) (lf 139103322218709) (lf 1153061708313116862)) (node (node (lf 12013854883) (lf 138550679928886) (lf 12013854883) (lf 12013854883)) (lf 12101460473106039078920) (lf 7181459523) (lf 3457315)) (node (lf 7315234859) (lf 62128917192783) (lf 62129722662957) (lf 3277149)))) (node (node (node (node (lf 1335443) (lf 3457387) (lf 1335443) (lf 1335443)) (lf 7449485359) (lf 5704933395) (lf 8855504637150434525356)) (node (node (lf 1450129) (lf 16107217008) (lf 1450129) (lf 1450129)) (lf 3691323417) (lf 51133398278171) (lf 206716307161176)) (node (node (lf 14832345243) (lf 11274616856) (lf 14832345243) (lf 14832345243)) (lf 5033746499) (lf 12913153249393756454942) (lf 9482770506747171700960)) (node (node (lf 8412490009117514285188) (lf 125358956118106) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 129207314768067) (lf 15973531814) (lf 3359031))) (node (node (node (lf 1122439) (lf 3506547) (lf 1122439) (lf 1122439)) (lf 62125695688745) (lf 46734814781461) (lf 132507192090799)) (node (node (lf 7748434236364146507923) (lf 13422362631) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11585104751533025017898) (lf 53332555817045) (lf 1711436586065690684)) (node (node (lf 10805829787) (lf 116559507521576) (lf 10805829787) (lf 10805829787)) (lf 97926090784102505085681668) (lf 17114587295) (lf 3195149)) (node (node (lf 12282355879) (lf 139653278580836) (lf 12282355879) (lf 12282355879)) (lf 14832738507) (lf 16712081609) (lf 3211591))) (node (node (node (lf 1286289) (lf 3506557) (lf 1286289) (lf 1286289)) (lf 417811) (lf 14967054535) (lf 62129856716849)) (node (node (lf 1237015) (lf 16912449543) (lf 1237015) (lf 1237015)) (lf 139100905971885) (lf 105180088500219139439820828) (lf 14093884496544902529118)) (node (node (lf 15100813469) (lf 131953475846196) (lf 15100813469) (lf 15100813469)) (lf 1468216364241534982) (lf 141302345490593) (lf 3424537)) (node (lf 7181033515) (lf 7449862223) (lf 130857655943338) (lf 3342673))) (node (node (node (lf 1433745) (lf 12080021509) (lf 1433745) (lf 1433745)) (lf 99517749035156) (lf 66526963769417) (lf 1007735)) (node (node (lf 120407194820755) (lf 14630469649) (lf 120407194820755) (lf 120407194820755)) (lf 1144019320927797406) (lf 139103053717709) (lf 141304359002337)) (node (node (lf 29139809902627) (lf 123158724870216) (lf 29139809902627) (lf 29139809902627)) (lf 14564270277) (lf 59930162520101) (lf 3408169)) (node (lf 4094009381) (lf 62128917192777) (lf 68726792429613) (lf 3342687)))) (node (node (node (node (lf 73733) (lf 3309935) (lf 73733) (lf 73733)) (lf 91277957943850287122169894) (lf 14698586323) (lf 1957999)) (node (node (lf 3422724115) (lf 17046683653) (lf 3422724115) (lf 3422724115)) (lf 8120606761) (lf 104576584825608357357961242) (lf 8389615723)) (node (node (lf 12684861589) (lf 14227767320) (lf 12684861589) (lf 12684861589)) (lf 13624713411) (lf 140202833862875) (lf 3219847)) (node (node (lf 30239321546787) (lf 138553095848026) (lf 30239321546787) (lf 30239321546787)) (lf 1679437) (lf 1876137) (lf 3227961))) (node (node (node (lf 1122313) (lf 3408249) (lf 1122313) (lf 1122313)) (lf 11879702697) (lf 12544200348022960848916) (lf 140203907735759)) (node (node (lf 46731190509587) (lf 14630469639) (lf 46731190509587) (lf 46731190509587)) (lf 1548349) (lf 51133398294605) (lf 141304224522429)) (node (node (lf 10671579287) (lf 128654135607336) (lf 10671579287) (lf 10671579287)) (lf 125907571876035) (lf 53332690051153) (lf 3326221)) (node (node (lf 2751782921) (lf 139653681234026) (lf 2751782921) (lf 2751782921)) (lf 14832738501) (lf 61030211084331) (lf 3408201))) (node (node (node (lf 1679493) (lf 3408255) (lf 1679493) (lf 1679493)) (lf 12282388643) (lf 122060287918278) (lf 13577312605488510795824)) (node (node (lf 12282159251) (lf 196625) (lf 12282159251) (lf 12282159251)) (lf 8523341879) (lf 139103322218715) (lf 14093884494345342271550)) (node (node (lf 6644080675) (lf 109963377180726) (lf 6644080675) (lf 6644080675)) (lf 13893165251) (lf 8302034753247350751392) (lf 3277083)) (node (lf 129204227498147) (lf 14966972619) (lf 62129722712141) (lf 3473749))) (node (node (node (lf 1695879) (lf 13422362629) (lf 1695879) (lf 1695879)) (lf 93696104730988573316399126) (lf 12691900403601361141784) (lf 1007715)) (node (node (lf 1946378261) (lf 15301640209) (lf 1946378261) (lf 1946378261)) (lf 17248542881) (lf 9298167940976811344028) (lf 141304358904033)) (node (node (lf 55528357437477) (lf 136352864600136) (lf 55528357437477) (lf 55528357437477)) (lf 58829979623499) (lf 1603336999258325028) (lf 3244331)) (node (lf 11611234469) (lf 123709085573321) (lf 139104127639781) (lf 3473761))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3424613) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906250925) (lf 8265082710607389065360) (lf 139104396091621)) (node (node (lf 1187857) (lf 14630821978) (lf 1187857) (lf 1187857)) (lf 104465887019158) (lf 16711950553) (lf 13651140118577370775602)) (node (node (lf 6241394717) (lf 16107315312) (lf 6241394717) (lf 6241394717)) (lf 140750240579744) (lf 53332690034767) (lf 141304224686305)) (node (node (lf 99517145063587) (lf 125358553464916) (lf 99517145063587) (lf 99517145063587)) (lf 113813212455107) (lf 15369543845) (lf 3178801))) (node (node (node (lf 1220741) (lf 3457393) (lf 1220741) (lf 1220741)) (lf 12819226795) (lf 1728659) (lf 69826572574767)) (node (node (lf 10134659219) (lf 1105944) (lf 10134659219) (lf 10134659219)) (lf 4228358171) (lf 999920078253867210) (lf 1040507)) (node (node (lf 2214846491) (lf 16107044888) (lf 2214846491) (lf 2214846491)) (lf 55530236715075) (lf 140202833862815) (lf 3449251)) (node (node (lf 100616656707747) (lf 136354475212896) (lf 100616656707747) (lf 100616656707747)) (lf 5436448837) (lf 2039977) (lf 3350935))) (node (node (node (lf 237585) (lf 3187075) (lf 237585) (lf 237585)) (lf 8855234388183685070992) (lf 119311307415701) (lf 140203773485263)) (node (node (lf 83417800140907063963435012) (lf 15301927012) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 68723570810925) (lf 53332555767885) (lf 139104060407996)) (node (node (lf 14966841503) (lf 100067638165556) (lf 14966841503) (lf 14966841503)) (lf 125908377247941) (lf 12986944728738600452128) (lf 3293455)) (node (node (lf 11879653541) (lf 139654620758136) (lf 11879653541) (lf 11879653541)) (lf 5436465227) (lf 109412288176133265261609034) (lf 3195211))) (node (node (node (lf 253969) (lf 1106053) (lf 253969) (lf 253969)) (lf 11363464594523139899412) (lf 1777753) (lf 17248952559)) (node (node (lf 1269787) (lf 12080783412) (lf 1269787) (lf 1269787)) (lf 12819292335) (lf 139103053766861) (lf 140754603065566)) (node (node (lf 11476967587) (lf 128655075131446) (lf 11476967587) (lf 11476967587)) (lf 44535120437257) (lf 7181475939) (lf 3277089)) (node (lf 1417261) (lf 1712209) (lf 68726792478797) (lf 3391835)))) (node (node (node (node (lf 1204359) (lf 3359083) (lf 1204359) (lf 1204359)) (lf 8707709976289488486564) (lf 1728595) (lf 139104127590573)) (node (node (lf 663569) (lf 15704342533) (lf 663569) (lf 663569)) (lf 3691421737) (lf 136903762026697) (lf 8121147447)) (node (node (lf 10805813403) (lf 16912621692) (lf 10805813403) (lf 10805813403)) (lf 4765294659) (lf 69825498701855) (lf 17249018097)) (node (node (lf 125906229469349) (lf 138552693194836) (lf 125906229469349) (lf 125906229469349)) (lf 120410416439491) (lf 1958055) (lf 3424565))) (node (node (node (lf 188423) (lf 3391859) (lf 188423) (lf 188423)) (lf 16040583343) (lf 48933972369429) (lf 13503584176538449985582)) (node (node (lf 10403111059) (lf 12080701492) (lf 10403111059) (lf 10403111059)) (lf 4228276251) (lf 990912328639266970) (lf 2072701)) (node (node (lf 6375596059) (lf 98967321215016) (lf 6375596059) (lf 6375596059)) (lf 55530505183301) (lf 140202699612367) (lf 3383707)) (node (node (lf 100617059360931) (lf 131956697071716) (lf 100617059360931) (lf 100617059360931)) (lf 7315497029) (lf 16711983305) (lf 3227973))) (node (node (node (lf 630813) (lf 3416479) (lf 630813) (lf 630813)) (lf 450611) (lf 972894631594852500) (lf 9372026984762365821102)) (node (node (lf 117110136348821) (lf 16107233392) (lf 117110136348821) (lf 117110136348821)) (lf 16980091061) (lf 68725987057693) (lf 69826975227967)) (node (node (lf 10625473221738958618640) (lf 123157382692916) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 8412670172895966150788) (lf 141302345490653) (lf 3227925)) (node (lf 58827026571307) (lf 5302214727) (lf 130857723322538) (lf 3342667))) (node (node (node (lf 647199) (lf 1089560) (lf 647199) (lf 647199)) (lf 846776247694688404) (lf 66526426865737) (lf 17248952497)) (node (node (lf 6107127827) (lf 13422960712) (lf 6107127827) (lf 6107127827)) (lf 17114325151) (lf 123709890928797) (lf 140203706269886)) (node (node (lf 12013887651) (lf 139650191573046) (lf 12013887651) (lf 12013887651)) (lf 114912455614661) (lf 7181459491) (lf 3227941)) (node (lf 3288703013) (lf 53331750395977) (lf 68727060930637) (lf 3342685)))) (node (node (node (node (lf 1597587) (lf 3342701) (lf 1597587) (lf 1597587)) (lf 4228243499) (lf 6107586627) (lf 9298240007368015970476)) (node (node (lf 1712273) (lf 16643981317) (lf 1712273) (lf 1712273)) (lf 8120623145) (lf 52232909905995) (lf 17249018073)) (node (node (lf 10805813397) (lf 12080021528) (lf 10805813397) (lf 10805813397)) (lf 5570650179) (lf 12913288357932668928030) (lf 3162371)) (node (node (lf 8412526037914533249156) (lf 128657491050586) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 981897982156300482) (lf 1974501) (lf 3408183))) (node (node (node (lf 1237127) (lf 3539315) (lf 1237127) (lf 1237127)) (lf 62125695672361) (lf 12544200349672429731908) (lf 17114734831)) (node (node (lf 1220629) (lf 13422878792) (lf 1220629) (lf 1220629)) (lf 11585104751533025017882) (lf 53332555817037) (lf 1711436586065559612)) (node (node (lf 10805829783) (lf 119858042454056) (lf 10805829783) (lf 10805829783)) (lf 97926681079912863791333380) (lf 9371954918371161129118) (lf 3244301)) (node (node (lf 6715398561535624495238) (lf 131957099724906) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 15906480331) (lf 16712081577) (lf 3227975))) (node (node (node (lf 1417361) (lf 3539325) (lf 1417361) (lf 1417361)) (lf 12282405043) (lf 14564253847) (lf 1657386792662171728)) (node (node (lf 30238650343447) (lf 16912539772) (lf 30238650343447) (lf 30238650343447)) (lf 139100905971869) (lf 105181121517887267174711324) (lf 14093884496544902529086)) (node (node (lf 1008894837821505680) (lf 136351522422836) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 13490512067) (lf 141302345474265) (lf 3162395)) (node (lf 7181000739) (lf 14027448519) (lf 1941613) (lf 3375445))) (node (node (node (lf 1695889) (lf 12080685108) (lf 1695889) (lf 1695889)) (lf 846776247694688404) (lf 53332287234073) (lf 974947)) (node (node (lf 86871888846994) (lf 14630920282) (lf 86871888846994) (lf 86871888846994)) (lf 12819341473) (lf 139103053717661) (lf 17249067261)) (node (node (lf 55528088969251) (lf 125357748158536) (lf 55528088969251) (lf 55528088969251)) (lf 7969930299079227113608) (lf 55531981545509) (lf 3424553)) (node (lf 7315234853) (lf 101553310987325458780586000) (lf 110016382146554406048989228) (lf 3375457)))) (node (node (node (node (lf 172037) (lf 3342703) (lf 172037) (lf 172037)) (lf 11879702695) (lf 14295916739) (lf 69826572574827)) (node (node (lf 5570207763) (lf 17046741118) (lf 5570207763) (lf 5570207763)) (lf 8120606745) (lf 104576584816600607743361050) (lf 8389615707)) (node (node (lf 14832345237) (lf 14630469656) (lf 14832345237) (lf 14832345237)) (lf 13624729795) (lf 15101321423) (lf 3227907)) (node (node (lf 30239724216359) (lf 139652607492186) (lf 30239724216359) (lf 30239724216359)) (lf 5436448843) (lf 2040049) (lf 3359035))) (node (node (node (lf 40134926082057) (lf 3424633) (lf 40134926082057) (lf 40134926082057)) (lf 16174686383) (lf 12544200349672429617172) (lf 140203907735727)) (node (node (lf 46732801122323) (lf 14630838362) (lf 46732801122323) (lf 46732801122323)) (lf 4094074925) (lf 68725718605909) (lf 139104127525053)) (node (node (lf 12819095707) (lf 131952670539816) (lf 12819095707) (lf 12819095707)) (lf 117111747289283) (lf 53332690018385) (lf 3162383)) (node (node (lf 3288670245) (lf 136355548954736) (lf 3288670245) (lf 3288670245)) (lf 15906480325) (lf 59930565173323) (lf 3424585))) (node (node (node (lf 1417373) (lf 3441023) (lf 1417373) (lf 1417373)) (lf 12282388627) (lf 122060287918230) (lf 1657386792661942320)) (node (node (lf 12282224791) (lf 1187864) (lf 12282224791) (lf 12282224791)) (lf 8523341871) (lf 123709890977949) (lf 115457101795695841518534718)) (node (node (lf 2886000675) (lf 116560447045686) (lf 2886000675) (lf 2886000675)) (lf 13893165251) (lf 9445746397716005191840) (lf 3490077)) (node (lf 129204361715875) (lf 16040714443) (lf 62129722712109) (lf 3490133))) (node (node (node (lf 1433759) (lf 13422862408) (lf 1433759) (lf 1433759)) (lf 105015642841239) (lf 15101272277) (lf 1007699)) (node (node (lf 4093878299) (lf 15302008932) (lf 4093878299) (lf 4093878299)) (lf 12685025441) (lf 9298167940976811278492) (lf 17249067249)) (node (node (lf 55528894308389) (lf 138551887888456) (lf 55528894308389) (lf 55528894308389)) (lf 58829979639883) (lf 13134568224772871192612) (lf 3309867)) (node (lf 12684992683) (lf 132506252353743) (lf 130307900350669) (lf 3490145))))) (node (node (node (node (node (lf 1204357) (lf 3457381) (lf 1204357) (lf 1204357)) (lf 12684992677) (lf 8855378520966094717072) (lf 139104396091597)) (node (node (lf 139273) (lf 15033475168) (lf 139273) (lf 139273)) (lf 100617260679318) (lf 16711885001) (lf 1728691)) (node (node (lf 4093878293) (lf 16643981329) (lf 4093878293) (lf 4093878293)) (lf 1153025970829394080) (lf 69825498701915) (lf 17249050865)) (node (node (lf 99517413499043) (lf 128657088397396) (lf 99517413499043) (lf 99517413499043)) (lf 120410416455883) (lf 130307497435301) (lf 3211569))) (node (node (node (lf 1351813) (lf 3482023) (lf 1351813) (lf 1351813)) (lf 16040452267) (lf 14698569923) (lf 69826438324303)) (node (node (lf 10403094675) (lf 11274616839) (lf 10403094675) (lf 10403094675)) (lf 4094058539) (lf 8191345281055680184474) (lf 8255266907)) (node (node (lf 4228128799) (lf 16643981336) (lf 4228128799) (lf 4228128799)) (lf 46734412128323) (lf 14967070927) (lf 3482023)) (node (node (lf 100617059377319) (lf 138553498501216) (lf 100617059377319) (lf 100617059377319)) (lf 6241787981) (lf 1646761) (lf 3547567))) (node (node (node (lf 368657) (lf 3219847) (lf 368657) (lf 368657)) (lf 1466419) (lf 121510330671253) (lf 140203773485231)) (node (node (lf 83418980732527781374738436) (lf 15704342535) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 68723570810909) (lf 68725987057749) (lf 1153060608667254972)) (node (node (lf 1318945) (lf 109963242962996) (lf 1318945) (lf 1318945)) (lf 7822338331541218279556) (lf 12986944728738332016672) (lf 3326223)) (node (node (lf 792726454291169416) (lf 139654889193596) (lf 792726454291169416) (lf 792726454291169416)) (lf 5436465223) (lf 109412288176133265261609002) (lf 3244363))) (node (node (node (lf 385041) (lf 1187845) (lf 385041) (lf 385041)) (lf 103915996995733) (lf 53332287332425) (lf 17248952557)) (node (node (lf 1946378259) (lf 12214255633) (lf 1946378259) (lf 1946378259)) (lf 12819292319) (lf 139103053766813) (lf 140754603065534)) (node (node (lf 12013838499) (lf 131953610063926) (lf 12013838499) (lf 12013838499)) (lf 12101460469257547055112) (lf 6778806339) (lf 3391779)) (node (lf 3288703019) (lf 53331750412361) (lf 68727060930661) (lf 3440987)))) (node (node (node (node (lf 1335431) (lf 3391851) (lf 1335431) (lf 1335431)) (lf 1433647) (lf 6107603027) (lf 9298240007368016167116)) (node (node (lf 1187977) (lf 15704563818) (lf 1187977) (lf 1187977)) (lf 3691421721) (lf 1117015867454554312) (lf 8523800631)) (node (node (lf 10537361557) (lf 17046683665) (lf 10537361557) (lf 10537361557)) (lf 5033730115) (lf 69825364451407) (lf 17249018081)) (node (node (lf 125906229502117) (lf 139652204838996) (lf 125906229502117) (lf 125906229502117)) (lf 129206509461699) (lf 1630375) (lf 3473717))) (node (node (node (lf 319495) (lf 3424627) (lf 319495) (lf 319495)) (lf 1450033) (lf 51132995625029) (lf 16175194347)) (node (node (lf 12013723795) (lf 12214255623) (lf 12013723795) (lf 12013723795)) (lf 4228210715) (lf 999919527894007962) (lf 68726792364093)) (node (node (lf 6375596055) (lf 100066832859176) (lf 6375596055) (lf 6375596055)) (lf 55531042054213) (lf 140202699612319) (lf 3227913)) (node (node (lf 11745419427) (lf 136354743648356) (lf 11745419427) (lf 11745419427)) (lf 7315628109) (lf 16711983273) (lf 3342661))) (node (node (node (lf 630829) (lf 3441021) (lf 630829) (lf 630829)) (lf 3691405331) (lf 990909030104334484) (lf 1974385)) (node (node (lf 810733704834072708) (lf 16643981319) (lf 810733704834072708) (lf 810733704834072708)) (lf 16980091053) (lf 68725718556749) (lf 69826975096895)) (node (node (lf 10805829789) (lf 125356405981236) (lf 10805829789) (lf 10805829789)) (lf 8412670172896167501956) (lf 123710025212065) (lf 3277077)) (node (lf 3020251171) (lf 7449731147) (lf 1071986469458493610) (lf 3178833))) (node (node (node (lf 9961593105864873607174) (lf 11274616837) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 103366241173668) (lf 48933972287513) (lf 16174948529)) (node (node (lf 10404368998033204142098) (lf 14227767313) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 140200551833775) (lf 139103322218701) (lf 141304359002361)) (node (node (lf 801734203301724323) (lf 116561655005256) (lf 801734203301724323) (lf 801734203301724323)) (lf 13490512069) (lf 1876069) (lf 3309861)) (node (lf 4094042157) (lf 62127843418185) (lf 68727060930605) (lf 3277151)))) (node (node (node (node (lf 1597603) (lf 3162479) (lf 1597603) (lf 1597603)) (lf 7449468971) (lf 6107586579) (lf 9298226494919463764140)) (node (node (lf 1204243) (lf 16644087928) (lf 1204243) (lf 1204243)) (lf 8120623129) (lf 52232909905947) (lf 17181909208)) (node (node (lf 12684894365) (lf 12214255640) (lf 12684894365) (lf 12684894365)) (lf 6644392003) (lf 15101321435) (lf 3187075)) (node (node (lf 8412526040113556504708) (lf 131956025983066) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1053955576194228418) (lf 2040037) (lf 3424567))) (node (node (node (lf 1368199) (lf 3252619) (lf 1368199) (lf 1368199)) (lf 11215841098488869093392) (lf 12544200349672429731860) (lf 16175194319)) (node (node (lf 29138736029715) (lf 14227767303) (lf 29138736029715) (lf 29138736029715)) (lf 11585104750432842235930) (lf 68725987057755) (lf 14020088513050138345532)) (node (node (lf 12819112095) (lf 123156577386536) (lf 12819112095) (lf 12819112095)) (lf 97926681115943859833552900) (lf 1843297) (lf 3260685)) (node (node (lf 1384489) (lf 136355146301546) (lf 1384489) (lf 1384489)) (lf 14027432133) (lf 1117024664285675688) (lf 3342663))) (node (node (node (lf 1679505) (lf 3359103) (lf 1679505) (lf 1679505)) (lf 12148170915) (lf 14967005335) (lf 1657386792662171696)) (node (node (lf 30238650327059) (lf 17046683655) (lf 30238650327059) (lf 30238650327059)) (lf 1135011022027194524) (lf 123709890978005) (lf 14093884496544902398014)) (node (node (lf 1335331) (lf 138550545711156) (lf 1335331) (lf 1335331)) (lf 13893181639) (lf 123709890896033) (lf 3195163)) (node (lf 10994736874783114616866) (lf 14966989007) (lf 62129722712165) (lf 3391829))) (node (node (node (lf 1302663) (lf 12214255621) (lf 1302663) (lf 1302663)) (lf 103366241058964) (lf 66526963769369) (lf 974931)) (node (node (lf 1286173) (lf 15033171985) (lf 1286173) (lf 1286173)) (lf 17248542909) (lf 9298167940976811344076) (lf 141304358969569)) (node (node (lf 55528894275619) (lf 128656283091016) (lf 55528894275619) (lf 55528894275619)) (lf 1663051) (lf 1603340847750594628) (lf 3162411)) (node (lf 7315365933) (lf 101553901283135817486237712) (lf 139104396091627) (lf 3408225)))) (node (node (node (node (lf 303109) (lf 3375473) (lf 303109) (lf 303109)) (lf 12819243183) (lf 14295916691) (lf 62129856929871)) (node (node (lf 1812127763) (lf 1187847) (lf 1812127763) (lf 1812127763)) (lf 8120508441) (lf 122610379350227) (lf 1024123)) (node (node (lf 14832607389) (lf 15033171992) (lf 14832607389) (lf 14832607389)) (lf 945866985711370435) (lf 17114603743) (lf 3326211)) (node (node (lf 10846892702916925472774) (lf 125359358771296) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 5167996997) (lf 1974473) (lf 3391803))) (node (node (node (lf 79791760533807327459983364) (lf 3449251) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11879686313) (lf 121510330785941) (lf 17114718443)) (node (node (lf 46731190542357) (lf 15033171975) (lf 46731190542357) (lf 46731190542357)) (lf 8389107765) (lf 51133398294557) (lf 140754468831452)) (node (node (lf 14966579355) (lf 136350717116456) (lf 14966579355) (lf 14966579355)) (lf 125908377182403) (lf 53332689952801) (lf 3211535)) (node (node (lf 26940786647049) (lf 138554572243056) (lf 26940786647049) (lf 26940786647049)) (lf 15906611405) (lf 59930565173291) (lf 3457353))) (node (node (node (lf 1679517) (lf 3473791) (lf 1679517) (lf 1679517)) (lf 819754100241744018) (lf 118761350283414) (lf 1657386792527724592)) (node (node (lf 819742003734659206) (lf 11274616849) (lf 819742003734659206) (lf 819742003734659206)) (lf 8523341855) (lf 121510733455565) (lf 141304358887615)) (node (node (lf 6644129827) (lf 119858981978166) (lf 6644129827) (lf 6644129827)) (lf 1630403) (lf 9445746397716005126304) (lf 3522845)) (node (lf 95669055742114) (lf 14966972615) (lf 68726792478821) (lf 3178841))) (node (node (node (lf 1695903) (lf 14227767301) (lf 1695903) (lf 1695903)) (lf 100617327796375) (lf 14564368585) (lf 811091)) (node (node (lf 6241361947) (lf 15704342545) (lf 6241361947) (lf 6241361947)) (lf 17248526497) (lf 9298154428528259072156) (lf 17249067233)) (node (node (lf 55528894341157) (lf 139651399532616) (lf 55528894341157) (lf 55528894341157)) (lf 58829979607107) (lf 1603340847750348836) (lf 3457325)) (node (lf 15906218155) (lf 123709085556937) (lf 130307900350637) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p2476895 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x215c3968839166e2cee2ce8908966f11a43494b35953a2c8a598c9111652152c47c805700a613e421084a109622cc4474850311e22cd447685a312121a2c234869310721cb442b8b23166e2402591c6a116452cde488850300e60154344825b03be1a942e9861b0da52cd62338b2b0fea1fdc396872310ae1f5c4018b35166e242259ac68b16692cde59b89010d4218743698677086a0cbc59cc59711f92cde3528b3711fa0cbc21a86770cfe1b4c2bb861b0baa172a59bc07300aa17ec2e8868904b6077a598c91111e2140c59886a51221285e50b806e96631a3c598890908d21a4c5978838966b11a45958b3394ce1a4a598c68f0b4623b459587f5165f1cb442b87469657119c1f985408a97152c2a68b2b0d2e24223cbc83f0f2d2cae59588e5165b0a7446e4b2b8a9a2ca4508c09301222842594c05700a6140428b84fe964f1af41834a6794ce20f2592c32f08692c8e30e86d2964310a407a4b1f8aca175c30e8a87950e15e258ec6770d252a865508578963712044844b19954a242258bc1b10b251c9e21b87270fb52c5642b872d100215e2589c5650af12bbe1cb84ae900f1bc436047278e4e201c2bc4a3393a60cbc519408f92022bbc391808f12121694470817d11ca208404980910d2a0c2c18482cd121a177c2ce89051622187448882e911d20a4c46e4b11837a195a4e6c9cd10092c3e12a826e961b0fcc32a4b0587e6197a047c46515de1c8c41d8171011e2bb658288e0811f024c04786930d1a2bb2585c32d0aed2c2634d85df0d652c1e1af831e960b0a7c46e4aef95de237257ac4110826278a577caef11c22bd414f89089607095c12c8018960315942f083310aed2bfe029886904de09dc12c80d095eb200c480856515ea15dc2eb8afd8b3a241257dc48111e12be644f8867010a02e405f89e295df2bbc57bc5a512112bd6243848111da0cbc4784af38aca2bc62eb857695df05c4049808f15d62bb647481ab038d1c66423871895d70a5c46e473f8e7e01ba574c5d713a52b9e2d388ec95cb1cc402849cf939e20f2571c2bf0d692b860d5828295bf030421b4add8b4e0a7c47049d3865e15da399c9d30e652b6e15f86b28e2b1c5c38a4ad985d20c2256bc577139e201256ac577146210d2526c4211499206e037862b0e8a1fc440d4ad383a2075424d849901d203b41bf837b13c51f0e42287c295a30c6c1d8834c959f058c1394acd883612a2522c70715961f743038a4495971b0c36084f514e52b2605780de8fbb0b443ee4ac5958a2b1e277860b0d7d2b1652386bf0d8213c43ee4ac393ea0e52560c6e50dd20bb44fb4617877e018c2788616957f0eec1a34abd890a267a55dc3bb06992ae6048809511f212142b04ab59562182c3068ab4956f2ac43048607156b27ac0318ab385a21b0a558c6bf0d820b3c4f54aaf8902263a556c421095e129423180ad09ce03d24f5c4e713d52aae175863d0dd52aa617486e8954f0b341384aa58d161a4a551c51d0ab1297608c83bf14b92a864f98692953f20ec3494a9d90ba2a6e52b86928f7f209c3df4a998a3a0d5c2304a9783620a1a54aca2d10752a4e39688570db92a463588a8f94522122532c3c914c92a3611d830094ff008400e8a7e8e8f0b6c36b472180de1c843a34a8b857e0ad2544c3f30a8d2a1e53c86d294c710845314a8584ae1a22541ca6106d52a063eb884d0fed29fe263843c94fb0b343614a7b8b2e22223bac83f0ee929e6514880094ef28cc5044a758a161b6a539c60714b929c64e687d894df14c4536c6490dc929ae0d58a0e94d308a40414a678e4a1fe2532c3cb0da51e2e426878a94c7145c22e4a618f76297e426880294bb18240314a5b86b2118252cc4e90682112252bc72510791d56422875494ab1b5c1e986d48eaf211c3ab4a53859a0c12528c243061109ae1358588949f0d140314a4d8a4e0e442574a4b8a2e12a2524c33d0891291e3068062948b13cc35f4a438d6a290641d8a3f909a212a51ec4810d2d2856010801d142928ee28386d6947309541424a3785d20a2251ac41908fa147c22e47918a56118a395c72b0f211f7616780628e531ca43ee47018e021a5a519c4391463201c41387da945f1eec516c84d0fad28ae41c8a2990b2215a513c83d107e208a512c52908c5288e25b86b494431efc4138840943f097412d80188ee320dc3b8479d8e5a1e7250ec7030d2d286e1ac8a128f831ca43e04a198bf61b0250bc7410f6b20dc3da4a15881e10e2509c41908fe117a508c2cd0615283e12a8286941b0b343604a0b8776018a504c32f0af5281e2f685ef00a128161a2844504ea0b2c501c2c900c527d61d989f494031064240845c93ff1f0c42287a893ef0f844fb49fd8aca175c2e349fb8d161b524fcc5650bbe1712406c859101927de116808293eb0ed435f463b8c761bc437249f39006213441d49d593aa00124f8c0b5086d27be393880693db1c8c3eb843693d7139403149e98b9a174c10583b500c51cfe39f89e780a21c6e38d87328e2b1c5400249e5872617424f1c00500a21c5442287308f2721643c949e18c06180403149df872214b425249dd8d1e0b6c36a49db86b2116a4ecc32f12e5275e1c6831e93ab01bc38c88470e7d274e38d89d18e7e01ba4e7c6b1139b1c9442749cb8636172a4e4c025014e043c07a807100c5) (q (ReplayFast.packedGroup 6 0x14438d87868f5b20dc3d647ab908e1eaa5c6c0ab0d112e2e40f865697131a7425b86b0970f18fc3764b858c361bb2573c50715cd2e0e28186d297030d5422d4b7f8a521bb25bec4210d1104ce099810d02a92dee15d86b296f30d6c22d4b77871e0c7a5bac6b30c2328fc410460f8c1e01843084b738d3627f23d8c8450f612dc62bc857f0ace0cca5b7c24d05b60ad25b6c1b105152dae02f805d0c252da6252820b022227d40314b67909e1fe426686b50206150a597cb2f13b92d9627a84f300c52d8e27784f100c52d86139826f0236034256ac40f08ce2b52416c82d0d0929a601b8a6896bf0094014844c96bb119c2078b2496b71064240844a96b305042314b57802e20f239ec8450e792d5618d8396969f009408d8a7296970094014844e902f211440b4b418dde1b92594c69b0bbe1ac2581c6990d612ae62f3832f155b1ac453884348fb320fc3ec4a1f8d6227342bc4805907e2012401c4ff0a9601c443488a10842200c4848ab91652287c231868915922ab434a859d1605287e27f84210a961a2450f8b41095d287e2a584ff08422ae43448a1f01260244039807100aa01d402b831d072e162c5a786bd0d7215541798306965313fc210854b08b62d2c50f86888ea720fc3a94a1f96522d5450f4b4b8a9613fc2108b4b08b92d5618e84ae95732ae4401890900a6015c24084850a012d4e37c8696957313fc2a5842108ba2ae45a5c07111422b243444ab9900624242a58b4b0a6e1c3c55c4b4b9006242427f84210a96014c43480570a021204500845b01b62d4c067844d06322d2a5a9c4ff16a3108439647bd907e1ef256cc47f15b12d3e34485cd02da077a5a5ca1f0d112d2635086d4968301c40298b3f816203d250fc8691142287a594c07100a6097407a4aad8842118c06d825b155a0e4c00c4b0380e601d4344827f04fa164c374864c900713fc21088dd10060a7439688e495d71a644e74a9b8c3619523fec86911422c0c34446bb85e60c022aac63f0dc913fe2a580950122014c02b85550d7613e45a584fe8d771aec258854b11ea155427588f90ffa242454d890516522bac4884b298a0e1a2c3928ad911d92a6e3fe89090d7613ac47c855511ea152c59489110d461a2c2838b1b06b223b42398a9a96531bc45a04ae78d461a4c51586d2907b097c34447fd8ffa155434b47fd8e061aee2aa854b012a0244029805709fa158435d870f12111aee486854b012a1554048805300ae13f42b086bb11fa12c447a869d0e2224142f386b1109e20fc41e86ff12222374345829f0d26238423c8ae68d77155435d805300ae13f427f854b0b2e242420c80950122158422d845d06be2cb4472890910d2228440180db04aa00640d8818905060bdc13746bb8d762d22379c45d04fa1a2235dc6f30dea165c37986bb11ea12c43fe870911f11ff648886a31212141c59f46f38b2e2424379855511ea152c2588b290ffa2412598c61d165e2c8a594c09501262ca23fecb310b321ff44764b318d161b9448847fd812a02442b088f901261b9448886a30a0e1c5c3fe87ff10c22cc25a6c85f0cba215e41388248de71bcc2cb89088de71654482861b0aaa23d42a580950122014c02b86f31222215c27c8b4b8e12158254ac46d0d262a5421a48578d161a8c25884eb11f2141c369885710b21fd438b8b498b3223b2379c55500ae014c04880950a961bcc27c858b16351bce37985609637106422d45558a96014c02b8b1b0a6e155455c847d12122cf427f4b478bae2c4a3a0c74100dd273e4e78692968b1f5c593ca410d252c6e47a805300ae13e427e8b2716352d0e3028806964f2c9c488854b15d52d0631a86e4964f23e4232847f11da1a2c28386a315372a6c34580950126024425887f910ba1c5c36986d7120a186c16c8707164d2cfe345809301221c1c48287170ffa1ffc43086d705b20c0259ec8dd053a28444724b27964e19c2594c6050ce12bae57588e90dea2aa2571c7ff0ff92b6620c89da8faf1a6c2ec86b08e471be4049809115b1199634f86b48a9b1a7c571454b8a96153459e8a3d1211153639186650fae153428184b1167a2ca44844b2f8caa207e42b8859103d2ca6474870d1222243434c8b290d622cbc4244b299652241259ec72310052cee54786d2966723e423b88dc96631b5c16c83088e47199448887d70a9a152c20c850309621c8c396c2550d111c8e486869911ca1c8c42b872d10922b8a391c90d0d32024c048805500a61b5c16c82d70601153633287d71222152c28184b10ce61a2c48484810b4623b446e87230a9a1a5a391c8f908ea1674391484b947e1fda391c90d11f224141f985410fee1c8c42586b11653179c59c47d78a9601d403884e109d614d2332c05300ae147c29484fd0a96199448487d710072bac47447d78126024437a8ad88e63096c344472588e62ccc38bc3f308e61502332c6ef147918be06582748a97015c029854b0a3e14a427c454b965223c4281805700a6152c47c84f909422cc448287170bee025404986650c5e19c2332c5f70cca172a38bc9110e4a1c5c48047258d162cea38bc9110d4212c444f8867010a2cf436986d70432189c2ce890908d22cdc41d883d0e461c943eb88030ff2150c093806f0e7a1c5c39885950b3e23f4476856516020cbc50489d3087a07d40808050967b) (ReplayFast.packedGroup 6 0x303e2fd85cb0d7e1b044fa811f09f1303642d86d2981726d4482889317dd302630e8ac0980f21d44728bef12a22b0430e859512a5301620e833f063d300e5fd8b230b2a26f2600c3f317ff08cc32e4bfd85be0b7439f4bfb912e24245f789b697f32c8c5fbc59d12a52fd60a3830897e70fcc1b44bf1811a02242a34bef97ca13d42798bed93c21f7436048f591ea0044006800f0f492fae2b2863f130d2fa63c0880d159e171a5f3c6a50d5626725f2c6bf0d860b444f04be38e8e1e8c42d4be193ea0c7c1de83bb0d7d2f7e0a6871f0ec91f160a683830f8a1d925eec4c5066210d25edc38317b31c743e34bcd8ace2f325ebc8a311b6247c5e9891c97ab1d840a64bd3881e12cc2a0854314ca1cdc3b2814d01f2040424d84370fb21f9a5e8c8a710de237c34586d705be0b743498bcf896620ec4218a2d0f3e1e8c5718437093612642b385690a8202641e289d4979b15a44ea4bcb8f4e0e0a5e4cbc9052a0a6c4a24bc9925a0a444974bc7934a12dc4cc4bc58a6214cc0084bc387e20fac39f4bc1819a0b2c1384bbf977e24bc14f8916977f0a5c14a8912977b25942ef8962977724dc239893097731a4c345868d12d92ede4d484b7133904e609c8154976b0d142c44bb3844e08ac0b74bb1835e164a5b6c08107b62c7e2e981ff03bd2b9e1ef83db063d2b4e01c803508bd2b164d084b71329235646a89bb0bbe26ca4e4c74712ce2c8c4b248d9827e03d246ac9bb136623462b28576917322e44da85df13591d1e3478746919b009c01282729193107434448c5918a23242398479123d23264b98477123123164d2892708ea25ea460c33906e922f6138827704ae064a45cc5d90bce26aa45ac41b067e0e4c22785cb03fe12b42fe89c8914b1a7c45286b09163113408e8448915b096420f86889153036c14248a58d660afc4a684b71295213618d833d1099211e0098259108d228634f854d0d62179c4a7489984be00d401b8288911f12b4426888580be03d2432c027004a09da42cc039006e164a426c5cb03fe186241ac1651069211e065884584e609c41038192907f256c12d825d0fe120de1c9831e83ff172c0ff85d2906b07ec0c848338e122b1200cc893003120c64408832905f21e4418482d913220ba415c8871059209e44b882a9033227441347ff911e20623f8c87d0ffd1fa643a87f08fcb21b43f447e391161f923e5c8710fc51e9644287ca810721a4041403390d21e92011c0230065010e01180428037021c015801a8107219404140118022020a007c00f0105003600680828033233400c483391720062418c8b1003120be46a8018905b230400c482b91a20062413c8d90031206646480188fff22d400c47f1915a00623f4c8a500311f9646280188fc722a400c47cb917a00623d2c8a1003101e603c801880ef01dc00c40398072006201bc037003101ee03d8018806b00d400c40518f4a0142002c7a5000901be3f8806e8f931fc43e5473790321cda38fc8190e3d1f1640c87c88e3b20dc38e479b906e1e6a3b6c8370ed91d4641b87508e9b20dc3a6472f906e1cba3d3c8470f891de642387788eef21143bb4767907e1d9a3a1c83f0e851e8e426882c8e8b21343a2479f909a1f923c1c84d0f3d1d7e42c875e8f0321643f1421b8f4e086a0fcc7a703f1042e3d3810a81471e9c051477f8f4e1e8a39dc7ff0e751dae3ff87e88e93209c3a44161904e0582342c8350d091da641986848ecf20bc342475f90561a123aec8310d09086e3c1821a83f31e040fc47498efe07e20b0c76b02c11d163b381608e871da40b0410b8ebe042a39dc75d0215028e3a480a280df1d1403747378e8601ba028c73b00a11cd639a80508e3f1cdc02840058e3e001238ec71d00092b3e3548ad2940b1a8458f40298052281250fc5e7143d281e0488a0695831a2c5734ab780722b02555c707156d0b8e34782e293bb096c56743f584b62db211bc6fd15550536044814c818f0074063419f8d4a27720c1c08b046d060600f818081b3007c0c1402d805a0362017c02f033d068601781a0834700bc0d1435380620d4a19ac02106690cce0108332866f008419b403f811a0fd200dc01b007d0fe604683f887ef02341fb40c5803a0312564c69913f527e634d89f894231c0c5084abf80522afa55dc0291575102e01a8ac8869700a41a54409812a102a202c0950809101e04a8408848b025420340cf804a033a068c02501a101060498244806700cc02040438066010a0aac09102a927de01c89f681bf00d406f41b5806e06d21a3c029068d0d36014834c869300a41a4434f80520d3a0cbc027032d064e0138192832b009c0ca4191804e0642099c09102652d561d88b5495a300a45684baf872212925d6c3910ba12eae1b08592975317dc3604ba7872219042e54ba58842116a409c82710252e6e5148b228f1b20fc3c6480f909a203a52ec4010abd281e3608a5d0d851cce34c86230c4a281c171873317351cf639e806e940f1a641718b9d140d2e8e28f86e897430c040a38548973f0da41b5830d066d2e7626682c70d692e6e35986b1058e0b14265805085c70b8c5ccc50d0dad281e3998a068e7301443f88738972f19fc2bb4b958d362e4e2ec86b2972312dc4c04825904a209c3fd4b7596ea19525c7c153060d1e1e34c86b28e331c64002471b846e))) (q (q (ReplayFast.packedGroup 6 0x15d455a8aab127224f45028b9b97ce24ea2bac6d310be215c42e82490fb2229c438886f11c2237c55a8aab127224f40bb8bfb15ca1cd461387670ace15942ba871d127602f45f284b108751fb60d08bed0fda2e6a618c011001a00da615c7570ef2075c15b809901dd30462ff8588981f00f41b54b4b86be164a3f6c7ed1856250a3f6c7ed1696262a5fdc5e907e219525fcc14d0a892d2e14d89328fdb106c2708b4b0fda0a6c4848bfb16d22ad45558503135e26f40be8a048fdb138436186bf08362d2c47081f996d20b443ee89f5077a12b40fc844e89ab01443f684d497db28f4604893296d31b0c35f8b6909512f9e5f284e509ce2fb25e7c9e10d810ac61ed8b5483f3029c46c41a197ce06840fc8959129224b44a688731156238c4ab894b056225545e7894f166e25244a6894b0966103c283883b10721e7c514849b09321b5c36982ad0c361e8c60785c112a12f3e23484b3081e141c59b883b10721e7c514849b0dae03ac16e82ad179d0ac64a68949186225244a6894b0966141c158894f17f221845718c3297f325344a5850717f230443694c338b5a16a44a38b2b12a50ac6259840f0a0e238c45582b1086e1f54516878114521fdc24d849917f21b5c369854101d60f3c16e82ad073a1c843af87cd0ace0e0a618c46717b7168c4a342b18966103c28388e3115621cc5ed82b10dae0ab424d87e70d2e1f642438435065e251a158c25304a212cc207885d10b6217c43087d90f3e2b8c21a849b093215041948331065e0ac407482a9078a1c543e78ae507ee05ec2f582350e912f6e259840f0a0e238c455887317b61b5c36982df05ba1a5c2438915128e02e419784350faa1e043af84990ace15a41e789d497b712cc207885d10b621843ec87670f3e2b8c21a85670ad2159424d84990a820cc407683c517b52e0e30d8b8283f307e4616cc2d126d30be30e819e985b0a6448f41f983f22f42615c29b13892f464a18299125507e60d08be717a20a6c0fc44c5899213144f344338cfe10cc2bd41f983f208c614c892883f32f9c0fc8c2b04610fb601e832b07da0daa60fc311066908c6614823117af0a64493423197ce1b4c30d86d705ba0b7c1248c09081e12cc11882990d2e11944908bd7181e1fe43fb89230ece1e7c2e0849884631a5c232848705322f5c48c87f9065e1f6421a41f990c22b8c42d879f10ba1f641248c1f1316225446789071332103c25985070ece2b7c24d849901d203b40758377185a26bc0fc89b7181e17ec36086bf0ba2047c0fe822709f2077c1dd81650b1107e618b885b0f3e218c567856d06f60df42de87190e2a2b944e882bd02f208c40fc4c2d862e15942b48719000a1d8c3e6814d0a8a0e741e28382983f307c615c5071851307e60f8c2985322472613c41108261c52612c4c51669307e60f886115c61a5c24382991236248448c85a90966308e59589249843165c4904c1f90ba1f6414c869708ca121c48d8919081e12cc5924c1d87e611d42a04c098532246a5e8c249128224cc49a8507181224fc60e86d30c362f4449c8c0f12762c8c2ca893c97a3141c234840f17a1307642e8c1b94ae2cda604c9350a0e24cc259840f114e21bc46f8249181224ec60d87d50f0228a43af849b09321b5c36980ed01d60c5c16e861b079e303c3a089390ad21c7260dcc1b0d2d2b7e2358ade9837119421b80c11225304e2ce85a3127a2cac4984c09914e21bc46f82491812217442d87670f061e7c609856d159e126c24c80e901da03ac1bd837d0e3a1cd43a082bd05ba0aca604cb230b3a24f20d0c1a1126e253451e8c08834306844968a3d180f255425ac29f1229105e20b871c8343068425a829b180e28f44e14c07947a2fea3dac475007a1d041b4836b0f6a2cc61868352896b06844a088e110e22fbc49d41a1980e12d45f38c17127224d428381a1127e168c2ce8931127a1d162eb83f316610686453886f11be2f2413c8c1d15821a4c60d86290ee2068441d856504921e8c60984170e3a05dc0ea8744983b11dc4894c1b8a0e2b0434986290c4e20e43a08a2905be1b5a60cc3f30c3a195260bc29b053228f44934c0792b2301c51e89c49807168c4bf44b58b2e12d46014c098536269225ac4b50b2e3024283893512960a6c4cc4c098b2e3022609c56b082a1e8a605c14d0a9112d62cb84b5181327144ac8c078536250a25ac597096a300e49b89a50536253225ac597096a255c5cdc9410536270a25ac4b512aa252c603847712292cd61f68540965b097445444b5896a166446244b5966a12d42ca859918162cb442e8a570d262fea596c41916be300c5cd8449068a160459687dd0d8d2e6e25884ff0e4a305c4bb44b5896a2664349859510722e6c4cb44b58b2a166425a4b3588fe11946098595096a266459a8996896b12d449f8c09127912d62b7842b1836217442f88610f7a295c42b8ae30d262fc444a892712f626f401e83f30c3a150460c8655097212d43d785dd00a1306e14d8c029833150425a8b9e982711942b7842b0b2a302c60989b7111a265449d8977182a248c3498ac10e4a00f44208623096a1efc1b4836b173e0c341a987b10f51304e2fd8c130d7e13fc5b28441004e162260bc5fb18262d9435f4c15936a0fcc4bb4c138c1a1b0410381fd0b1217342e8833f07ba2b0a608c9510c36) (ReplayFast.packedGroup 6 0x279c4a98b350b6716cc4a34bfb898e2fb44a785ad128e16a44a983f3046a19725f6c17b1876251c57ac48713b515f645588e313a2131c43989e70f320c9c4a785a91736254a193c9d113ce1cf42358c13066202e41938c4f02ea15f23e2c2dd05be0b6426388e3115621cc35a86b105760b041618305028e2454235879913ce274428585430fea28a4369862317ed1e662f885ed129e16a44a9476183f21cf458887610752302a150cc3b065e17c40ba8af5086905de0bb8bd084070c5c2a18541029a0f143b087c50ada1c520bbc17703421a7c3568bed126e237c4538935096e1fac2a682d905be0b6c16e884f1092214c3ec878114522b8c5fd85070da6103c56f849904060f3c234873d0f320a825f6c17703420a645f6891f0d3e1fac48e4bed8532247c14c829b02ee068460b82dd05be0b6434f86ad188e2e442a6884f1092214c3c08a2915c6247428386d317da23bc45b8c5497db141c3ec82df0492103c3b3849909360f3c2e0831701d22fb43e2c4350a8615041d287c498ab2fb41014b91898e2e42623c2dd05be09244c58999178e233c483840f0a0e1534427884910a61d9c3c08a2915c6126424d86d3079e170418b80e90e421cdc3e68765070605341ce854497ab2fc40fc85430e7a04045ea47eb896e141c2a68a8f0dad134e269871f0fd530ae00787ca984f099404c80c697bf003c413417782ee2f7c5fdc933188a28f449f4b3589962cd25efc177188228f46044b69816a0992588c9e7140a2742555c29b124d17960bc826486f30b7416f8249057e142c368874113a21c744f38c2b06f217942b585c4940b142c0fc8a6509962f7c2a345bf8b7e075a2e1c36b11d510ce1a1844882ef2f440d0869f02ee10cc61645758492213c424878d0ece1e7415a82b302be170c0eb804b02f203bc05e82648867092415f84c70a9a21243ce8a29056a0acc36a86d7042e15d45f684c70a9a212451486d70a16143436a82bf04921e741598217056a213c3c687d9092229fc1b2843311be229c39b89d10eb603bc0618265086e056420844338fb20d9436b850b0a1a1b5410b878d0922092414c88db114610ca3f9c0c304c910ce39b89d10eb610ca2bac50b0a1a311c248857508d211ac4934575898e1534427878d0fb2092415f8a7f0536233c48389d10eae0d94219c0ef0186099421b817308210d9620980bd086d05de0d0869f0aea30b416e82db05be124415f84c70a9a213c42488530fb21d4c3c6879d14522b8c2198bed005b229c43788df0d2209240fc873d13a21d043cc87570ea20a840608adf04ca10f42098411005a05640bb82b7127203bc2d6814b126215241b280e288672fb414c84c70a9a214c57188491452213c3c687d9100a0b7416f8249057e29fc0fc88db114627442cb892102fa099405e8c4f08661d9a2bacc41126e24fc263854d1836213a101c5430da615040a383cb060a0c2439e82030ec20b5c07b814c83f3142c5b441a1834215d44ac887511ca255c3f9894909c21afc361841b03f11fce4ab86a5125a314c4aa8a0511ca21d45588aab17ce17544a989510c3a1b5442e885f100a215c58887f297eb254430e89528c1b1b0c360860d13d5281635288e3115623944398875129a24b416c82df156a2ac45558be70d2e253c2ea895312a2119430e8bfb0da6281442f886102f6215c5718b9b0cae13241178bf50a852fee43a88e51562140c6138bfa98a712d44964c51865e0d9a193c0bf01722b941938718989f15a42b387188fe7239443a8ab5129e2ac45f385d5162625422bac5751859144e39087f30a2531364d1861d134115d62ba8c4b84622502208c41108261c6204fc09f0059312639e89d10e821c7457284c5064d1fb60b481de8aeb1fb40d085750d4a1aa44dd8911113a2f9a2bac57517a1310e12d825d103115d62ba8c43188f24fc622c29d1225310e2ba8c4185362f5a61fc421187a06c42318527186130f60d88361186130ee19784350cfe2822609c73d13a22b94262833108790c9e208832708692da653285408aeb15d414c88dd049215d45b48299187a304c4368aab187530f636086bf059e30f261ac7f716552da66098299187e310c28188dd186a05f4620880114521b5416c886d13c2248c2b2875f081a2da435e89eb040a0c0a621c299187e1754369885d10be201442b8c4511ba310a622c29902fa06f432b8c3511fa16a44824c43986a31062ea8c130afe15e4197856510da27842d18976987f1b0435f82cf100630f643689ea9877249430e89e1124530e6197857e986f26b430e89aa986b24844368ab4984f304c35e830506060814334804100fa0552609c4e715652fee2108b689737195c32a823317851e6e0be85788eb310442b587668aeb238443885750a0610845b484b109ca1a5c2328487122624c40608ab515561d643ee8939127a1b0419783f30baa10f432a88570fb515d62ba875990e22384555893d0c3a2e6a2bac87111c20924369885b0f061d6416f857503ca0af44f582b303a22f9449d47598da6217c42b885b0f0621743c6887111c21a4412484910aea012c0f282bd13d61afc5fd8265017a030460982b7056603bc16d87590f360a82609c5d503ce074432b893b0bee24f25fdc87111c205fc55a89388aeb1b4c4308ae30aea13246094bed88ca1a5a2bac87111c2)) (q (ReplayFast.packedGroup 6 0x2994085876709321d2445283170b82013c5e5817680971a94369878d05ba0b7c4c48b230c4603e200dc8a30a76214c5718a7b0d4a212451486d30f3a213c3c6877505ba0b6c16f82bf04920134025804f02f20af40e08bd5123602f423382a102ee1c843a087430eae1f4c39787710a8a03bc00d83f7056e08d40e781a303850a8631189248383131c48d404d8a76214c5718a7b0d4a212451486d304920afc427878d0fbe1ef43ec877912360f2c02680c304ca07040b9817d05421eac45281768f571f643d584110ece307c21d42a18d4a119c1508437082205da1e5c6a50da6092415f878d0fbe0b7416f8b11140a1d240be8265017a10b43b38c4f0ec605dc0a683cb0a89281650287430a851d2645287490fc12c462338b3516211de6266877894f723bc2638bfa914b188c3f0c9ad0b5a25e23bcc4cb098e2ff431189888a770afc352854d0d66131c4c485e70a73165c4c2447b855208c404f847b0a0e30a4386841b05321de4492850b0a1a141c15f86a50492236c45185390a9a213c424878d0f3a28a415a82b30daa189430e806f0e6e1df43ad853b01de012c07d81d702e6099229dc00101320af40eb45398902228c46d850b0a1a0afc35282490962132c26685390a76112c05a87e10daa217442f878d10ae09940de865c8fc30afc35282490c4a27443f086b3109e2124429878d14522b8c3ef82bd16211f862f785e714f6279a3bcc48108361b4449288a30ef21534428885717da19541f985a312311f7e00e801f04c91de6435853b099a132c46d86d10a1605dc5fe877917ed1e3e045865c8ef308d42f7878f10ae196a23dc2310fbe0a6423d885b147e2fe42a6447b8532228c5f986a50da6188c36b82dd05be2c8c15482310fbe0a6421582bf0d222294427884910a61e343ce8ae317f22fec07cc73702ee1f843bc847b01f21d0a5fdc08d011215125fcc4b712392296352854d173a229426584b70bde220c4798bfc97e7027c15482990e1a24923efc2a9013e1c3411882990fbe216c51f89250d4a2fca5e1c08d17851f7e45186a50dae1b4c20d870d0d222494591862309022fcc427884910a61e343ce8ae311b60b7416f842b057e1a940bb873d0ef21f7c5fc84cd08f603e60258249020203e413282b702e6075a5fcc73d0fbe10ac3a18bf708f715142a183f308f52fde25884cb089621ac05a82bd13cd2fce15f86b317db179c61042318462027c154870312811d264e88737098a1d943a44bd78f021fd22f2c1490e7d08c611882a90e06027a15ec249057a179245acb5b0b522b32447c8b50726223c3a8c751094920d62c488350ba12f36214825d0d112cc61f98c0e94cb12e45324aab936e15944d743ef87de176c32a4a6581d2126a3e2c3691662303a3ccc3510ec300f41b34751827e12b23a4cbc317f11d0e0a687370ec916ce0d985928b53043c05380ce8afb2f5c49f43ed807a0da4598836a875300c40158bf311650e8e14d8c44864f17ec36242af86d223aa154c2a905320a7449f42ad8bf61622154caab12250a965e18c0a84070b0435981eb056506863128bfe82ef0b7c16e89d0813f05dc0d0869f12b2027c10142a194ca0f441b4409f813e28f44a4420382ee06ee629895481c71b5c16e82df0d6a1ac42a081f905820ea439f409f91c621cc4a6892d098e027c4a58507081e038c4aa81bb10ba216c4308a3f0f3e2b8c45286b5093612640fb83a3058603ac15480510e3e1d9c3e68765062e16f41c183c50a821514235814c8377252c207894d0a0e131c47188ab10e61b5c36982df05ba165c4a7810b114a1ad40fb879905860a9448a89e7093611ac4e887810fea07e2085c84f10921e0424d849901da0ab41e78bcd0ecd038e2078507098e22ac4398469053e038c42e885b10c21f6451f879f15c61ad424d8499058603b407582a904061d9a071c5070dae0b7416f846911c622ac5e987f7147e0fb204fc94d098e24b46298955122a11ac1498945013e217442d8861100a1f6451f8ae30d6a1ac43e285a905760b0416182a0813f314c4aa892d122a253423584c711c622ac43985b3109e21444298855100a1f643de8ae303f2027c36a86d70b2e140c286842117ee253c5f689d10e7a0c9c3e7804d017e052c21b843d0a9219fc208832f02ea0fdc2f38578813f131c23581f910ae1f6447188ab10e60b6416f82dd13a2027c6098c330a860b044a7814701c205ec2f98309086e08bc20881cf0e91027e45582df11c60b743a0875113a21d4c3ec8805052611ac26388730a061b442108bfb0afa0b0c05f814b086e042c33f868308220abc04f80e3038206ec3a145b3925a24544a6846b18a625543e285a90dad0fb616e82df08d2131c47188ab10e61ad435882c10586306c3fc885d0ec10c9e4a6850d098e24b42d9846b11c622ac4398bf713a20c9c4f3894f0b5a0fb44a342a190e6238c26385410752279c3e88543028e22ac18282e505ce30041e18c33129e228415083f6980323940068011001e1fa22d9c94d0a16143447188ab10e62fdc4e8879913cd16a64a6850b0a1a131c35886b505860b0447188ab10e61e644f389d117ee1b5442e885f100a1f6442b85b30b5a251c2d48c0112a516ce47188ab10e6253c45082a10b66254a5fbc62517ed304e263846b0a86052c2a088ab11c607e44e888731786) (ReplayFast.packedGroup 6 0x1ba423182ed081501665ea8875000e00240058865059a20b434f82bb162622042f28887098e1ad4424879d1452016c02c850104aa21e4343874716de140c28380e509521e925edc5670ad21c525eac00b0012001c5e9c7e5053216944384b9d86620ca44f14b6987b612b2589c68709022d7a1bcc47d06f105fe0bf8b12969b17fc2fe8062968f0b4c16a806294171b0435f82d305aa282a588ca5f10410cce1cf833295eb0cbc207854b8a9615da551c18d0bfe17f413782730236018a53dc8f9001e00344154a4f858a17cc3594a478ad2092c3d14a058a62280e32486ec93cb1bfc5d149db8276037a45ac44b089a047c52748a59782280a447c34100dd1fce007801100691fae427854c8fc30ff455147df89161a5a3e2c3210891170e04680870b851eae20085628f2b103c24d478f814a033a3c6c15903d2075a0adc15b01b11e1604f85e518811de614c89248eeb179c32a47718982130c5fe476990921e0424c47578efe2152394c7290ed11d4e2378c508e9b0dbc18c83488e031214380474989e21b0a154c2a90bca027a399c17d168d1cbe38786968cb712140e445e58e1e16fe2428696839f2f9427881ce8b5b2bcc2baca791645152e4f7875c8a8b215c32a453d811a1e3a29dc091012a200c2af447b8d4a0b74219c6250da910b63058a468393072404880950a96158a1f6c4eb06f3106422541cf97ca2f3c1678b628393024404a8560838301443e94173897610d20afc48313b5027e04f81730e1a05cc0e7815f12b21a9447188ab10e62534496809f12a6070428185070a1a142c4a5842115ea251c1f9837903921cf439083170f6e213c3de8915079711d41f641c98c4a08cc0e4437987e6141c4a584210a16143428186a511c622ac43982dd0e7a245423a803d062e213c3de836906a21a5422d431784620af457284cb0bda1ac215ec4cd05861ad20e0c1cf02be254c0b989590d4a238c439894d125a2f6c1f981c10dae217442d885f10c21ef451f885715c608c415e86a512a61b5c42d8a3f04622184571894d17b6238c45588730c4a188c48a831187e611d460e8b350a8e13342f241c182be2564496894d039e05cc4a98bdb07e61a94471887303821b4c42e885b10be21843de8a3f10ae2b8c11882bd8caa17b42f3891507e611d401e8c0f183a0da418684cd098e0a9619b87ad0e6907060af895905ba0b7c496894d039e05cc4a98bdb07e6238c45586230e421edc48a8475007a0a940e0884e854b1a9411882dd1156238c16f86230e7a21cc23a82a50f7a0a82152c6a50462188c1f988e3115621cc6078597129e228419684cd17f90a863fc8b67166a2b92118c2c1042f17bc35941e58a82212c35841cf82be027c4ab870302e507265a686d483831ef43e241a3863605e61d8834882e706ec0afc01b17a1042e207843481f30d0c037c41908fe1122027c41b09c2112a026c41b09c210ca017c15f0b7d006e00d8c2c805b0a6449b401b85521a94124809f04621ab415f801b11be229c0178933098e1534427884910a61f643a9878d0f3a28a4571802d0fd60ad415986d714aa1b5409682170a0627443ab89350842039449985a3095212bc49883b30a02119c07b836501dd00b635282df05b60b74386893d009a141c489846b00590136595804e805f006c11882a9013e0134017870d127900be35287eb126a106c453886f11be092403786d714aa1b54281850d0c4a120458d8a010e820d7c06987710d1202bc3e5815704b600bc497827b0e6628fc3ca406f90de237c15f824910ba216c3c68a3f0f0615345ce86b3056a0acc10184b1099617642f387350e3e1ce43b6875b0efa01bc077800101320364132406f80d6075c5ad815916d1013600d891300360aa404f870d127a0b6c49782dd05be229c43888e111be08c402685030a0e142c20c86d1126a1cf43c284811636280445a80db0962137c271854d00c6033c42881e5089a215c0c1836f0cba0fcc498404d927a0afc026854d10a62b8c60e804f8b4624c2026c93d05b624bc16e82df05b2229c43788df0d5a1a9425884cb099a12dc49a804d10b6217c51f88570d6617bc5fe8bc30e72188c3c481830cb9013620d893d10e21b4c591861b12761a2412e825b111e226200dc2310552027c23d801b0e1a1a943f582bf05320134286850b1812131c2a6884914521b5445188db049221243ce82b3042e0ad4427878d0fbe01bc39b89d10efa1d6c2ba8413082203bc0b987f2809b0afc35282490dae217442d88610f1a28fc3c18ae30fbe15345ce86b3056a0acc1018a7b0996131c5c885d503921cd44c4874d0bb2179c4c3898513ca17441c5804b02e2309a025c5890b5a0d1a00dc70d00360a640e0891b11b6228c283892504920afc2a6884f0f1a1f7c424879d10a2215c3ec86d10a160b7416f86a502ee1d043ab804b017a030c07782b7009a17bc11a81cf0cb6104438e853d0ece0c4421a404d84921534424879d0d4a0afc16f80c30a1605dc3ab8507017a03bc15b82dd0e6e1d94427878d0fbe214c571885110260de4152815f085a1d9a025c7df04ca06f40b9817d082210dc29e84670cba1f8200dc2bf053214ec4298ae314f6006c25b804b116e232c59585a31165012e352884914521b4c124884f0f1a1f7c4298ae30f021e7416e82df0d22012c5e9840f08ce)))) (q (q (q (ReplayFast.packedGroup 6 0x46c1058062903b1c8440e4c3d8d621ad42f682c315c91dae3b58860987708b4179807f0c9930c620c8481089130a61df811f00c5105e20a8416966b029422547418f3e1a8c24c87950dae0f3c095809904321d044e8871d189e09443d1448986820b543614403880612242ac4b0b8be22c2a1f3cb350a82150c1f381030e7d2fbe37a8a6f17ca2da45f4c53317cf0bb43744be58dea2f4e3258bcf85d61b9a5ccc6a717d12da6474800f001a00444174b6589ae0de25b1c25904ae216412a8b1f076a0c742c981b516c3166c2d0861896bf11b4614456388061c442b14b4f8042007c2bf4b4d88362da45664b4791ba003c008800d0fc9282e1b98abe815709cc05588cc800f001c50548a5800e2292569c007168d1fce00387f2885b001c2164acb800e2d32561c007179d2ad60038bee9547001c55148b5800e22d2306c0070c192ac60038be69537001c5584a73800e30f2522c007186127ae0038c3e80f3001c03c4077800e01da01ac00700692266003889880f7001c03d4037800e00da4f4c00715a500e6003803893c7001c5b249e1800e2d8a466c00716c1185e003861690db001c5394833800e29123efc00715691f7600388328d7b001c3ee4695800e27aa031c00700c5154600389e88683001c4f042678fbe0d0435e886d0d0e099c2468695105623343614267800e1f7c1a086bd10da1a1c01985510d86278c1b9844f169e046c4f0826693c71af42a886c3068221b4343882b119b2f4c227482b877a0d222a2c5451081154600388270fbe119443685d5006e00d401c866713c6006442088cd10ae15444158a130fe20fcc54d859286831f7c35e886d0d0e0d04533c581089d0d0600386bd10da182c466807b0bf60e5c019842d0d0e01dc087811b095a1b0c2a886f50a69099e10586870c262dac1a08267089d1af6003803500721af450987f08d7b001c43680330d721af4565801909d620ac25880070d0e00d401c846315a62e642818465104e1c5c53389e290db001c343803500722b0c00c8b5f096213ac4158b99104e21b44f1884315c6118c50985030e2e1fc25ccc0070d0e2e625afc6bf16be1b125e9c11b04cf099c06747df800e1f7a5ccc48115a52d7e00382cd05ee2262561c00700662912503c11101e9278e34980070d0e00dc01a80390d1a1a2c41788190512164c371846290db001c4364059800e00dc01a8a0f00b121660038858919b001c01a80390d0e118a445c1fb03bd180e003888a80b301643818827105e0a5c3f24059800e233430182cd00f200cc53e86c100b208141df804100c6184c08e818d04ed233616686c3000e0b341858033119a2f3c30180770d8210b41df8613041209dc0aa84eb01a12336166830b113b0b3408c86c2912f0454183489382320552301c0330e0e0b34301824304821b040038a730c0a22f408e86c28c07001c38382cd140e0c2a0e7c63f0b25016600381cf104e00cc4f082d50c061b0c37a80589117186c42c4603800e00cc4f0860300f201ec35c84f516c627ac418882b0f4a2b0c2348b1f0c362b0431f8818839f001c01989e105aa180c03c807b039e1bbc36189eb158618fc58f41cf800e00cc4f08059800e0b5440c8077006e00d403c8059104e283c38186c302320bcc1824059800e00cc0128037006a01640e78a0f105d0166003868b10561a4c02c886d88ca1f7e3438ad2839f001c01b8039107228a40cf80838c36164a02ccb37178220c2012c0070e12073a005c17b02ea278a004c70f0fbd001e012800b0012001c02c8083104e11c44364059800e002c004805890f318fc37348758de21b9a438c7070d811bee06e828a8cdb0c14180866d0e250fe620c868884db147c37d855480b71bc4374405990622d7c41388cd10e100960048007001600944278a5700b2016c44b4025804a225c041c009000e002c02dc8cd17a61fa2012c02500b3016443c86930d160fe202cc87900b2002c004800715c230ea013c1ab050d009641c802511262e6402d40259882222c43c8059004a002c0048007004e020c57087cb053609b2041ca2910f2002c004800705b20ba417282e7113a020c34586a50daa186c5d581ab187509b643a8be504da20b415d85e71865311e25283e30b95049e09381290dad31066208597112d31060058009000e166c61dcb990f9530ce34f86b29733016414d8b98882705442ad43f985d22272127c24f08261e8a1e3c3c707f130a619789d30cfe10e2613c4bd0d3a1ad260fc40f097a10da60dc4c70a99305e3b680d8982718745a44c0b8dae29542894c098c3a2dca5ffc1b50b250b16313873c842f0b1410b4bfb8836113a5afc48108322d7a5fcc4cf0d612fce187838090f321e4004800700162fca5fbc52f09492fce43688cd051e1fa2466c05911992fb62398b4497cb0164012802717ab0b3413a4b99919a21d2589c6a505be2e6255bc40f086d29d63118a74910f0d6424748818d4a1b5a02cc0090016001c02c8827110220bc12a887190e21fa2440c0090016001c02c8827052e21b243ec7090d8521c614e886c90d31a7c3584571947e1ac451687a30ae210d2432c14b0a91016e2d0887080b316745ea887510ca0aec12a8b1311021a1c434800b0012001c00c82cd105a1a7c2f28887098e1ad44298ae300b2227437c8697090e21f45958503156e) (ReplayFast.packedGroup 6 0x215c427880510a6177c2b2869b15ae2c042bc86550cae0ca40ac81e907d608445e189d10f4e104438c838101da02ec47c82c30a7e1cea40dca290f021b5c369849904320f3c40d4add83660a0a56dc3b3072d2ab625784a5022603d254fc05d0a0129a605680f4939700cc37489cb0dc92996019800d0fe529165c88983097a26420d3c1a705052896177864693ef14c432286e48c8f191c37349db8066003c008800d1059272e0a089f6939308ac401491181ba1172401c033100524365c886b0862f1a7c18b4785836e1e12154c6c90551006e130801a89f71064634417f8bc605fa27bc4f700be13ea3c2c6c90f09242634d8aac8017007c00542a984c20aa2101c69f0405006e364801a920b1a944e4474381121d0a480c68b0da523f62b289ca857b1a7c15e42318d3e08c247cc6ab14c923c62338c2491db0f8c5b648e98d3e2b6a472c56515d11d1e352874691c31a945b743ed88fa0fb2199c30f066500be0f5802e8fdb088c3f6488b82ca222a46ec0ad13b5227e019800d0022003c42c4867835624fa40ec03314d1200e0078a448ffb0a6c60047c5802606244664723816a10f2385c507096e1502067c013019d1aee345850b0c461b4a0d2c299180100ce0d280330b3623f20d2c1a515da2422316c16b0369069659c80338066237204ac1650325024e05a827681231084512408f834a0a0a02ac32f098e2b5a019c03300aa23a2039c81d0c5900ce019891100e61c8c4844073806601cc488408585d20a0a03ac0b5057609c2039c29f053a2384472807185d2015e12a8ae080ab0a4c14b8af711c1014e2b285d7154100ce385890911ba01d4039807100660a7460040338e1624243458aff153e015c4788033121a025447c807300e201d402984b711ea106c02a872d11d1015602a8033121a24042ef856500ae23c4038807300ea025447c8053096e23d420d84b114be1c2c4848aff0d162a842bb808f0f890156385890915fe1a2c34988391452015430d819e80ab025447c805711e201c403980750066243402984b711ea106c25880850ba601542564085812a23e4019890d00ae23c4038807300ea014c25b88f508361ff2029ca3f0e16242457f8033121a1a6435a82bb120a20e4514870b1212015c4788033121a1a64345809511f21b24049809100e601c4029807506020b6435d86d704e2200c28185070832032c47a80f50951015e38589090d16025447c8469153a025402b8053006610ac280890d11f2131c385890908d21a6434580930122021430d86d505b223b2042c70b1212025447c868b0d32227c042807300e2219c03a89051076210c51f8ae316062ca415e85d51202038c28388f508422ccc2e649058e162c62476c30105762c9c35a403381260244166830100660b3436480530d7609c45c680d08d7701cc038825505e500ce16686c9115a1aec019841915091aee049809100e601c446482550d751c2e57d86970b4623b43868905012a23e41f98703121a2b74401870b11e223742d2847511c230c41908c0f0f761ef452f88230afe2e0e0de8b0495f71c2c57d4a11802a033a385c09511f228444868add098e2c0c42788050fb21c2c04a88f908ce0cbc5afcb97086928462d288e100ea01cc0388a1118020a6446e4b3d898e2c0a599c09511f201cc03880750a06141c47a805509512bfe04a8b3295fb09541414add8bce2bf2426c5df0aca2c242bc82bb02e209ba27fc163032507262f58ae480ab01c40298af900e601540ef4095812a23b40e485a31211072604a88ed15ba237204ac1c90e1e242462e80948983130c26089e684370cfc426409583921bfc4888711120a1c3c484868b167a243434c8aa5107228a404884ff012a086c478847d0ab6140c36986d70c4a188c038807300ea319447a883b147e0b7c59e890d03921bfc48886990e22241444f808510ce1cf4118877118792be600980f48393086c478847d039113fe10d88f109ae13fa4e7c4d10d6922a6267832b0869158e2f389ce8437237459e890d012a0244039807100ea200c10d8909090a156c28b88f5097a103c2b18b388e17168c476465b94e2307a2b1cb3d121a196c37b89110d321c2c48285a311da11bc55c421b91ba11c445488fd043624443458563153d086e37f821a8ac728fc5168a5f08e2200c59e890d012a024c048868b0d32158c4768af90d2617542f38839120a28a4388855f170619c22b1cb3d121a1a64401809100e601c403a84830ac6319448288f50bce316257cc32f13a62d7c35986b10afe159c2b484cf03e62be2454c42b15fe23742388803167a243404a809100e601c403a82bb18d610ac45447fd87261ff2454c8dd053a0a7c14b88e511c223a40c682f704aa22a44664c6b8abe086c28b891111ea1a2c5938c2698d31a1c21280d104e92bfe46e829d053e2394470818d15fd0f4e1e483d30ca92cf63848b3c98cf0e4c2524b3d8cb62cf44844c65812a024428b855a91031a2c4404c6384e602944664c618292150a2bdc69313e615ea58ec7d914ae2c7421b4c5f8bbe15e262ec47911b9316e34585ac81c303842a14ad78bce2b5a556c5d91559316625e86b098af131c3eb453b87e60cbc32a8b110aed086e28f853a833b0b843128233033a086a62ac2d10681272e2eb85c482f3272c0bc4c41802a034261fc27304de)) (q (ReplayFast.packedGroup 6 0xec0e34cc38a3e1bfc3754cc187de2efa65dc68d07de1a2c175896c841f1a341f7868b12da1bf431a820f0dc932e600980de841f1a341f7868b12da167c4ad86fd0a06147c29985310a5225845b4895f08e6083c17585a110f224bc2ca83ef0d1a2594345896d17de25ac25b88af11ce21dc33b86750ce6258c5de8b291092214c3c08b9915c6126447c849b079e150c14f80eb0e85314e56c8a1b0a6614c45324b258cee2c923cdc6750f351bee12e825b04cd0fbe1f786fb18a61bec1d14b338a6614c459981b31972096c5e28592997306cc1458cb908b22ec2599c25d001a06cc5994ca5857e23a43ab82b49923096c03b4aff89662b7a43ac63d10e9226615f8b92907f11fc57f46fb907e32940d58c910df622640d58c910df632e417787f30b260bbc3f98cbb0c9232f4371801108c610644184c9184ba096c5e281ab0b2632f451b489999221b8241fcca507de1a342d381ab05d20a0c596825b107e0d7c44c4cbf8476071a5e2c35f007120fe12e8687035619d42cd81cf0b26168430d86490c9632f45e28463107e01dc3f187ff0032147c2eb853b14f532f606e8c8e997731dc298800c99731bec1458b33191e2d2c01a4cb788e211b448c46fb85e21bea65ac0dd05ce0a2a657c36105ce0b9465748c191822562659c03d173d3296345892b0d160fbc14e895891830a74495476d95b211fc1eb88c087df1a2c36f892b07de1db422c8a6b19451db634586df194a1b7c3b681ab0d1632b6651892a8edb1a2c36f83ef0eda164c0a283e3045a329e006801110311db61f781b10eda29ac02b8459194e164a3b6c1b107de09543488cad0eda1164143476d836209542c983e3194e0fd40a18a650eda2ecc0c485b6995b06c41f7825506b2164c1418ca787c60514116800e87df329c1f7836119610fbe36f868b07de0a7c4954c7781b6109423143ef8dbe1a2c12a8ca705ce32b44e08cb105ca0b644a181ab14d6036c2d385930b36186c65083dd13760fbc03d818518ea05bc11f81e087df1a2c4d985d712fe243c44d86790ce6005c211831f18ee0c845538af3138e20044f78a5f101a1e74428882113fa080c35983ef0cae074c161871a99630b9c40e825505ca29941434caf801e1fca656ccab08c60a1c212842303622062655c28119531db42c94ca78d161b7c652c92b00ae328e14f89429943190c3208a648edb18dc31c8a648dbf095436f82f101ba0a122c8c76d0e6901f629980dd05e201f41fa8591178a118c2128076993f18d45bf4afb8c6a1bf43754a0387262dba3f9c35f06c2003401c46e18362003c3248baa8dbf280c17787f3193e1b7c370889f06c22f14231842515f6164a64fc7f3140609541438a6f1039280e12a87f30516280c0d985311005280e12a87f3051606cc5018802993b047406843c786ce0f1c1b541a784aa069a3f9cc8f0fe6164c1b0845918fe299264dc063068a112264cc05f022a09142ad47f381b60a040d98a050fe5325e46680d100ba064a64aca3f1711324e1008040992306cc1778282991f19243258a64978b2f142118462991b11f44b04c8b84b2095c40c4c89843a0102162c6290589127625e849c990f0b2c1648062990b174c0ff87ec9907120458d4c8183fa078263fc2ef164d31f63818ab498f7061413749018d861afc3038ad28ee306242c442a790ba216c4078767054e171a260c68b0d5620ec41c8a3f145211ec26087710c46143c480477185be08c435587710e7a30f2260c839145211ec41d8a3f04621aac36b8a550a221cf44e884c1187907760ee800e976b192c373443f887e0b4c16a8bb4887f1a1c13a8c7b087e10b43624c7b8d0e033413a4c5586f61cfa5dac063085a2ed2511c69f144500ce0198c54985300cc6144c3f806630fa244c033091100960198024800f00cc00348a580662292569c03315a51fce01987f2885b00cc2164acb80662b2a561c03315852ad60198ab4954700cc55148b5806622d2306c0330c192ac60198ab0953700cc54d4a73806629ca4f5c03313d5003e019800e801b00cc0064011806600425e2c0331789278e01989e293c300cc4f046178066185a436c03310d920ce01988328fbf00cc3ef47dd80661f7235ec0330d791a560198694805300cc01440238066008a021c0330085018e01980628aa300cc2a8434180660d0263cc03309c6137c0314c5f8aca317a0cbc207032d31de052803508b60c7c222834f00be034263ac033038e169c0214c73841209d25efc03300222f7a638c3df07c62c5a30ac0330c2a14cc298800c8c2b00cc2998531001e2f1441345618066278c30a455d8aba15841dc824498df082c104827698db131c5944c6b81be118a615c033002230aa634c5d90fae1846308865498cb0f7462ec421095e02442528c59822629a2612c0a501bd2e5e01984e909da018a5c8c4df09592e365c689c70d3a26725c6c6990d46266a5b9c9990d4627125b7c5d10b96089c0ef4b6d8c7e172a5afc22503bd2ce612a8270872b00cc24486be81cf0f6418e83948147279c38c80bb01ce028a599c0db05152c9e32586ec94d304ec5344b19897a2c0a57fc35708b52bee0d8807a95ef0a5c4a2454f8a9e0c1a576c84f100a1f645af427b85b6093413d4ae9890a116a39dc2db0a7f1e8c42d86dc83d3131c594885110262dcc4fc88490f02) (ReplayFast.packedGroup 6 0x33b42024a6184aa09ca466c57f12ea26ac4cf8c19135915ee5308c0e880b0b9468b440388363434255427d85ca33f4676841b05b2344456c87f308ca12042db81a308c606ac255827d14d2164c0728bc10c36100c20286d510ba216c52b8a3f0d2626bc4db89c3137a25542eb88e8880b2714466892a880733f433c803b138610144aa437186e2145c44283710e2233b420181a30956336c5b2437199a6221467684a719560bcc040822d0452087c68583710ce21c346878ced05e608a4116857a9a330dbc19c8a13014a01e22bdc41b0642167c2d0844b0b260c6401c80cb118a15ea655c88519da129c1728cab1a2f345c1728527090200346588c01168e0a745ef4d17883634562938d138fe6299422f4cab99da106c1728caa9a23117458d8a6501b60d6c01c4cab8fe632ac2314d0f88a6164a686ccdb0895342e442841b01022d542524ca58cf200ec65289548af715ec66f809e99a714a46694405917232921b8c371076e1012669c885083612945aa83b106360f6466983488af726cc4dd85650af533de0068018910b129c67b888499c30954553488595a2335467088851a12149c2524ce195a23382684c427085201ea442c011001a22141a64d078a4e0042682c9b3131e26ec4bf89c7138226a42b280549a071c1c3384d018d4a1aa44dd4cff936626ec57989c099b7029c66d4cfd8d3e1aa44dc4cfb8492329267cc427085201e267bc229045a31c42c94af1936226e457889be99eb22e43594cf38076263459b89a699e325dc236898699df23544e34cc586960d3c00a888498e30dbc18c834a894f129c6628ced001e0894116841b0b9a31c45aa84a508a62ec2676c145027a2b32638c41b002631c41074ceb8bb223a2646c8b9191a26c2674c80114be28a441086d70d1e256c4b289611832259a541c9b3137625fc4e389a9128624ac4e08c5f07e600f423a8a8299cf22e42bf86b3057e253a672c96d0522256266fc03b0d1e25a2646c9b90bae26fa634cc69191933162538cc50b32337a671c22d044a173266fc4a7198a0dbc5688cd519bd338621084ac991b32344e34cdf801e08b45d84cdd8e2219c23eec7dd131d331600b834b068e161402f83b1198a33560a2813d09553316009800f103a03d411284ad0d0e05ba653c2f105de003a253cca7198a33541b9836f00fe020425382f298e3336c22544a7883601fc009844b19b62c5c63883dd094d336e08780f499ab01fc0408cc505e6329c20d8cd50b0a336612d808100fe004c5d381b102de31c40f0805d01ea129c66bc3d907ba2c5a66ac07f194e106c00b80130692017c1d880f50a4e129a662cca7083601fc29684a507b23312669c373174933264d88cc9137d2a2e1248a8a99932bcc4dc416b8b2605ac3444cc581220fe412d840a994f005c6538cc5070e16641a34cc5994e020403f8cc519920bca668c6bd0d89333e643826e999b005c0098421094e03d402f834719970dcc1b7845a9993096c2c28081002e2e9c2cc81b1068e05bc03081e0998b14b421084a498cf319c4c24ca780fe2b440098017069a017c07a85270955323634c86a1137115ee4ac89c5128626cc01d817d0af531a634c869b137524264de89b7131624244d24a9d953a1b5a633c4c7133d2fde4df89c7138626e462d89b0970b26144c789871312316c4c54909898e242258ec94d12ae25544a989511292251c269c4c717d90e9e1d384d284f71a3c13d49e589c62d6a466c29d052e25644b6825517811f76234851713511eae2138c668e931c243a487dc8d1b003c653468b8e221eaa228c03b0bce2a821f7c2d30c121b02107c41b169a2d5425641cd991609d201dc3ef0d1a00ea0abc3b7048900ee1078967039a25ac345896d007611444668b1d05da2e1c4b285d902ae257456c895b083219d43398b8513ca1bb45c487d71042186c4af84b1101e17141bb8bf6963b00ec345896d08a2055c58e895c970b2334107896700761a2c4b6845102ae257456c895b10a2215c4f28b1d92c2323451a86ff139527961f982ed170a1952466c68b12da00ec228815712ba2da41b0841908c6102c34444518a6214cc5b441578076055c1b08b690d1625b41768450915f1a2412b8259007111460ab835912b6083c4b3868b12da07344b586ed13ca186c31f896112ca131c1f98c68839b1a2c5f7896c82af1a2c4b68bef12d6114422d842112be12f42128461084600d40ab820f12ce19dc33a8673115e239c43b891701be11c409182ed0dda186c31f89650bb21f5c42788510fb2204c21b85c70b8a02e405f837d06f60dfc38c871513a207345724451841e259c345896d17de25ac21586750ce6119466289630bce245c228809108c6257c3438425097a1ac44278805163a15e40608171119a2512228c451041e259c345896d17de25ac662896308ca19dc33988dd19922ae44ad85a7177d332625884bd0952257a663c5930b3606d2662c68b12da00ec348842b198a0bb45b48a6f0b321bfc2474cc588562794661c599091d32361f7868b0d1a25b44b0851f191a2c6a660c25904ae2f1265dc18b04ed00ee65d868b0d1a0fbc4b6864b0076330c4b0403b87de33040d4868b0d1a25b4325859306a2083c4b3859b12c62fbc4b585e70476169c4ad8cbb16fe257c33a8673096e2e241f98473143e213c0b887bd06d2))) (q (q (ReplayFast.packedGroup 6 0x29a409f80b10b42349468b8847013d349614581b313d5348e4d2892708d6262a68acbbf19df24fc4b48293124d2ef65de82db12d52ef616d8bbc941725fc4e28cef135200ec4f78473141534364d989bb138e33bc4e68b28977b258c4b28bbd11a1298e23e8a629a13167c683c1a306920eec2524d0389c22aea674c00d01e9327e26b8aba974b1294675807f16a92bc61b9836f015d282e420869291db006c64f41798836320c0bc845e914b26bc4db85651149129e4ad847312c105e62938a64815f14a45d2401b82f2129c00d8ce311da165c05748ed802e08a44768145002102be210817919d2135c05740b38882282a057c0af0036129c6718179199e111c05982f303b61b8e2cd8d17013d02ce671872d0b362e9c059800d19a62f7a057c01b02f202bc25086e30b951f7e2a6895484fb09bc13b825901a108a6213827c83b71a24542825900ed02be00d8ce302f21084344827d0452110463c845d028202bc0ed803484fb00541c9827c84532afc5058af082db1c0c3ef401b80360c64114816c88a71374031401b894e165c25385951a0605e467484e102da051424f8527103a339c1168593115e006c2294d038a5205b200dc01b05ca149c0074ced84ae09644f4416d82f205b400a8427063609f261dc98f055225225a6c54d12a61f5c4a84a93924e0a644aa42f9823a047c13a416d894e05e4674816d19da165c17c46f380fe2d3217cc4d7088e16141dd859b05f230ec68b809f0c5e09cc12b885885f3110420d86f282db33a420d817918f2129c2c2868905d62a4c53682f905ee08340b681e299db16542534ce9894e05e4667c599157d2eb612a8cce81671cc405941db83b62eb40074cd584aa2112059c141027a01dc12e80b2894f33540a28179094e110420d83bb0e9a149c40e845f14ca08b43a6859299531d34654845e99ab05e4253844108360eec3a6845a969b02041794af186de2e92564c25b04ba01ea1b8cc8d06e12a4e5498b55001a09f613e84ae952701fc09e8b55095d22964d789c315ae26f240cc2411a05129e0bc8abb18e2129c114c1450452341a3f9ca93100108a6114822d0b25129e0bc83bb18e22aec1a78373084e116a1b8ca5f147e1ac4578427d822604f407a417982f21fcc1a28cd102f21fcc19f84a7068633b413e8ce30b0a0d1440c88ed001a1fc416c882d0d3e22942cb800d17be00ec1b848a58fe633b413e8179094e161419f83450a52206620d8ce305b22b342528b4d01ca03d41c8805d02222d7c36285cd105a186c34f8cd505e620644528c0115161e0c42d8ac90b2e209a66acb4d006a34223f9c27d19c6129c3f9814511da00442028373028a108468a47f384fa338c25387ab080a0dcc1b787f3169a2ebe01a8460969b10a45d7800c8fe704f403b84290951101644c87f3068d05e666a84a704fa1014676841b19d634340068b4d07c6336c67481789a1b3354253827d080a33b420d8d0d06e63452686c1a3095a03d402e8b6e9a1300e4048417982f2172a675c41b094a12a40d18cdb19d30dcc2254cd599c609f2541c963052e2482202cad119aa10145418d0911da1292541cad100220d343f9c06116dd101611685ca86e3206403d8503104e1b5c42e8a570d2611cc28b8a7a84fb0dc413e859704fa10141a28343067e33a45418585094e348c3f982f30452087c03c862f1a1a33e263bc9b7138626f467589548fe72a0c00d82e5067e2a0c673807b0fe631da691c59504f918be64382590c5d229612a88a504dd101613e85970809348635a84c7130e2e4c4c44cf99a2e2f246874b5b938e25645ad88e889a7134c4e344539a2e166c28b809e880b129c13e8ce9080a33e454182f3045208b42294d1d84ee336c25644538a06345c67e82d90b2a16642c9845308b2298c4628d1d138e270c6798d1f9456241268ecd1709a61b5c42e885f14ae215c5dc89b712f6346e4de89a51a33176460c44d39376263c4e2897f1382134c4d44cf995060bcc67c88849a2f00ec66f89c4880b09f42cb8ce9150609f4253801b0809339e326889e8037140c1728cfd05b2108428b85271a2a1a34008800d13b62f7c65884650fd20afc01d869319ce16ac00d440588421012655c2fb0ab12fd65fa8958880b09f425382e519d2101244cc3b106360d1a202ccfd1506161416c85950b361fcc63b8463174a101414084650956164c65580e50c362264652c9c7138625044ab803b0f09226665288990d26343e4e282a912a9226641d8839147e28a436a89bb138222644ac4ca5807632944db85d9137933a6253842119d1342e643827499d314a44424ce7907620e451f8a290d661b5c5ad4cd38076027a655c25518c60a1a5adc9bb0bb22702541c07f16aa3352484c677007624244e148858d1212a425280b1080b2d5418d807a84fb09f41b8c6c505ee1afa13ec88519da129c669837104fa0bcc685851719da09f4179841b080a2d6c68c82d9064212042818c8d19fa16946558a8319d2027c59ac6750d1e15dc4b14a839366250c541817d12b11016676827d05e6140c1148c3b1a1e33b413e82f308360c84202833900f22cd450d440597ee0bcc10f822919fa0b642db840519be1b5c42e885b100a28fc6558ce702e2343602181c69957112c61280cb16cb2f1422f4405935225fc4e28cff08e627cc5dc427d84fa) (ReplayFast.packedGroup 6 0x97c2d982210d7a0832295cad31721089e11382230b25134e25381d90166043428183bb09620c8428b8501023a047c336852918d2134c5c28c8d114a2fdc686803b0d62213c4248a5714522cdc62686d289a70c842c2833b1212166c13b809e894f07640598319021a140c2588321067e0ce422084e109ae33f425388a5007602bc46284d2894f043426b84e1088202cc19c833f03b20c6400b8015093e140c1dd8321015e14ac41e872d141633f44768d1716aa1a4c2d08bbb052a129a41ec83d08be1a2413f8ca889a732345058bf715d615d20ecc0b3021a12846a08c90821b02cc00a842706360c640868ba703b212ac26985970b462ef466244d38632320a1a5cc4b12ad07662948c430a0602cc18d8885021a005c00d8c910696145c2cb85a306420d3c02f80f30b4a01840c98cfd1a0a23646468add03b209bc15d84d291b3323455f89be89a7134c67a8905109e201459a434b8636109c00a88d883b332341a581d89923149c295801093cb14ac0bcc48102f123662568d2713ca2362623c961098e257255fc9b912fa26344d88abf134d1bee37d89a098871674086c0b3021a0c6c21384a4940f281c6924bbd988e1e42086c0b30636109c00a810d174f12b43a88a070d89242601d890912f6262c23389a48cdb19b40594b55907620e452f8a29177a1b5a578c96f08e6260a336c3190b42149c29580110c72164c0d98d14821b14a4059831b084e12b43a8801b002a23640868a070a2e19b255fc5650c3a14ea2bac9b7135e26f42eb89b7135e26f42ba88d093d711b44b948cd87ae0f8c3384885884e1d446218d410021209e591861d17150f7e1ef83e30b251f7e4df861d138d04ce09989888df7131c4c3434b86961a3c59a896b1a5a2512371c41b1a4e112a269c85d10b6217c4028a3f10ae23340b88b7b04dd115660c89aa86972414695885d100a2344154894e83b3250c4ac828d12d902ce05985970b46068c1a4834b00be0eec20d80f30d1104ce4df84c7134503ce34384ad0ea22cfa059c1d901e602cc2708cce816703cc1dd84b103b2161419085950b32166c55f844709ae02cc4e189bd12f624fc4d283f308aa1f7c42787bd118a303c49340b389a607640798599157e135c223841b0b3602cc1dd8585007604cc04f44d381e602cc00d80af0b162dfa22ac62f1a16095c413413399da342a079c1d915e204cc36280f30b2a166c26982cd19a6271404f8cdf16fa324422a44d382661c2435f44038df61a22099c1d90b2a2e9c0798af103b2006c4f584d308061b8c2018345190e19b4099820e8807145c23e840316aa0f6458d44d38b3216142cd8d17199a134c04f889908422214281890510ba216c42f8a57147e215c66c89b712f6346c4e14cd999fa33cc3498bbb19e2347414a82bb1726259a442c899084212ac4428cdb04e533361a3805f1132145c2558cdb167e09cc67c4ac98bb2195a442c257110927ae5d380f315e2076422ac4210b0a006c4f580db006a096c66c8b5519ce2ecc423845908aa100c66649eb9a0627ac6738ac90515350e15489529a570aa44a84d0387ea06cc03c825d05151e462108790988f050c6234ba781e62e9a668c13b08c5311e09d84aa974f01fc5aa8cd081e72bc40ec858501e616645d38d03068a166c20d8cf90c5e2a1441387cb052a20ba621c391188d2e4611c820c880b00d401b828881e734ac57881d90036166c079841b0e5a310a079cba7113210145c885d104b60fd40798143095534ae2cc81d89a0722645c88cd188421d42621c68904b60974621803b104d310e621825b04ba0aa43f44ccb856604ac07741f18cba07c432a4c71856e0ad410a81d6974b1a7c6954af195e2006c2948b8695e32bc420d801b17492bc62108af0912f046c44b4bb197e223da5c8c899080a35040074af18a521294665889883b310840ec41818b220602568c24d12d1211e44f8bb110b107665788d0303b201fc3a88b55071633421b7c0a500690766638884715a22e442db837306de0762638caf11a0631c4362820f02222cfc5be4c7195e2340c6384af188422bc26a0c5cb044e174269fc291053a245a699c19f12c52bc65788b911a6534f614889528a9b15344a94c9184ba324269dc5e711d12e462d38ba715a2068c1a48d070b962e4402f8643027e33a2699caf1108e16dc1b9836f15a207665d3845b143614ac5328ca10b9a164c0ec87ec95a32e9c55d834d15a201842e8875103ba2dba578c42115e134b64e688e898e30d341a58ad118e2017c1b98d2c974b14a45d24c9f8c9606a42c94ba58dda34c42524af195e22e941dd85a706912e9664f8ba5041e34cc09f83730692017c59f86889a73062c1374d378a2e2c6a697c8e91299327e2d3834a95e333f442383210b6e0dcc1b78af11a5e34cc25888a50076327c04f8cfd114a2a1422f89e91a6b036c5df4d33974a083c66e844a9a630f745aa4d2f8b6e0dbc1b98abb069a2b4402f8d2d895a29a422f4af1908e2bc42db4d2b857e0ada694c45f014a27a2079c13b01e60a2c0b480769a4f129466e84ac9a4b336c13a48478842211a0d6c285050600d40d68a649a130b6c4ae404f841e013c66ec13f19b5211e6848517108d29e631c823d19b923b64d789b7138625a42ef874714f22342423cd0911da006c2cf81a306920d2c02f8b9111b2)) (q (ReplayFast.packedGroup 6 0x177c4e14be78a522b621cbcc59072e2b6c02f8a6882f31be40bc852d8a5a29b20bcc6f917a614bc0078011001a00e40bc452f8df214bc5f34195832a006a64bcc971089352e32185d29a171594685405580aa258a1a7c3bb069d35261f98610832b0ef40ca4d2d9a5a26226a3c9790c3a25da61bcc3713653516116864c8ef31a843bc4d418c3a1a842eb85650ef317143bc8b4893af0d744eb4d378022003c01a4d338cfe2b5a696c61d130d313662689a89a4b045418544a78d32129a2a6c8a10a9934760608264834b2a7c0d28b469a37017c02e86188fd3223446388ff0e7d1f9644488c311f61cfa01ac039006a118a3e5c7cb0fca0a643f44d1181ba2992682cd0512de11ac48c4d0588ce11d448d4ce3933e268c4b988e513412b6e2578adb095132661ec84ae987b006c2c44bf18992052e0a5854297c703d46764ac78d3e1a944e34aa18d4a09345f1415d82ba09ea323c2eb0c8d2a3e5478746947700340088a3a8fe30034008800f0fe128ee00788309203204c3ae40c3818610da3a0c40f0e810a9e2ec82a68c1708c461e426b8c1609aa027c4e1009d22161778aa08c97192c2d9481b807628ea24ec40f09391c161c9888481cf18fc5d3887914de1b9429980e687df1c141f789e112011d263848749158e1af2073c81d0b26227c11285d319c60ed407340e397e2038a3a0c01d0e811046351881a87cf2fc41f340a38822028a5cdc53d17350a9e35482a6987b1a7c61e4239807608e25b8cb4f16e12cbe6348d0495e31a9459748ed807623b2027c04f15e12cce20c8d109543192c5994a95823a32623c2c03b15411db613087848d7300ec54a460b8d72182a1abc3570ed928ee3518a3a893b1a7424e4c5d8a523172029c03b00a5158e01d856297db00ec5f6472580761c925c0c687170131962928c64966b08fc59a48198c1220625d2c24917492bfe23e8d36845308a43d54a8b8d3e2a2a44ec40f15fd20fe20c883e8ac30efc2b042fb85f62272539c1b314e52cde01d8b368d2700ec3494af189c22bc25f9c39f17e530a61058c289a2b02646384d0d924a0a6449e4d0b8bae14ea67bc18d161d222e6a0888b0ba12d5e25484af07660e5c67b8b569a07015433f8ab8814f029c08780d099f7091c34189f104e133de00a842917f612ba306c4e50d2a2b4c10486c08c1718343058ad295631c0c55847298e5210d2054c20918de09bc05480d099e30a3414c891699db0efc30c4ceb9a6626ca26bc41b09ae122c2244ce9801e33da3e2c2570f89339e1b7884499b70cbc4bf46118c221ac25dec00d1779024e1978a77048e1d7c40087d51412024c21c4a77865e09c413780b502e229da0d6c255196206b2426ca5f147e213266cc32f18db31b44e688d099a705c462f4ccf802a037a305c60b09ca1afa666c28d12a931662528c59095d331617582ed02251ae634a86b9031e16225fdc3dd072d09ae5fd84a1085a09ac3624a61831a298265bc6a911f932a60c58b0e98cb1bfc5f343e187c2319262dc39103fd312e17486ec8f931f240c14c43830a09da615cceb17bd305634f8cfa9643017c1df8b2089a71a7c2694bf7959a2fec09e8cda97bf2b3466d8bfa96ab1aa45aa4bbd801e00443f14aef99d200445774bbb85de1b9a5d7c1530abd128602e84a0974f14a43724837884e20da5c9cd2717f51f263e48788972311dc238898284fb0b34270869509ce062c13e4b85822a045c1384b81970233b25aac2490ebd2c862528b2109552d16534846294f7004453d40138026034259ac18b038d2bc620d84488b8723bc19785c2811302340448548811f096c0474aeb899617c45814abf8be60b043c34aa3949e2b92049c1710125280e00b8a02953f00346154a9b95a61b12548cbb111de11a447b4a0b84aa0d5c1aa8cb1165a06b24e7c5d50af10b1e16389ce812b07ec04a49eb866217c42bb445382fa317a1a3c80f147e2ca422989f8854f216c153834693cb32dc48d847912dd2426658828491db02cc34948a5936a268460a8654907b067c4b347799026217a336c4d1099e2b922bac18d15461622250c41b019a1282269c2bf04920aca25ac29b0969129e54886d4894331e4227449f86aa0c7a229c4b106ee12921a3ca3f17250bfe2ac82ff0ab5044e0068bde821b136422940f580c22a7a059caf108d227aa00dc01b021a0eec089874d01660054213831b01e9044e089833f0165044e2cc801b021a0eec44c8347002a109c18c80f5895e044c534879101e90dc64c183f312dd097e2ab8306847300645a287fe83b300e45d741958b2e168c1a7401b832a168c00d8195021a0eec2cb834e8037006c19c80b2803704342708c7909c60654294851703b2128424f83bb0962006c19084a70e9a0d244f28015002e1a246a085a5047232346348d0d0272321c12f85b30c36134c04f867506e2208432a845515ae269c295c3f312f911564ba8455133d134e49e877912a504e609c8300894f165c0ca42278e062a6a0ecc59d032b0764294810d09a61a540598c910cda136c27384a70632005c00a849f0a060eec190852b069e169c113883d138a15d435e82391a2e08340ca80d119a920f66808503170a00ec41e883b1072297c5148cff120a1b4c30d85b2907b140c3498b370fba267c4d18c5b134114ae18c8017002a161434482270a56) (ReplayFast.packedGroup 6 0x2fcc0ac8bd8866726bc4db807d138a26f468b8503092210ac4d286a10c3a2c8c42d880f11fa217c42b85d70caa0fac1f983330b590e1e281807d1a2e12441c389c7137226fc29689b0870f145c03e8d170a020e5c4d1898900fa27042818386872f140c03e8d170a560e5c4d5899f130a0f6459143978a5601f42818d1709220e5c296c6a10c3a2c8c2d685650bae217442d885f104e201440788570af223f44fe8655037a07b41e28bf304221f22295c07d0a06345c46b890f12da26ec4d989a9131e1f740298565166e20ec4218a5f15c633fc580832901ee169c4a18d01049e24ac5f8800a8a03140c280807d1a2e241442e8a570d26119402745299452241228dcbff10b9140603e83e192da0a5c49543d994562cda1cbcd17130e26ec4d089b7070f347c59b40f7931e336c4d940ad977a262a03ec07d0a3603dc0568554868f0044674416b8bb22c045aa88d081ef01f428d80ad01ee0f8437240f7815a2c9c03e851b08422e8c1ec860a81eb0044006800f0ffd02c62f68bf8815b1bfc03e40918c7a2eea03ec52900fa024431f86f90dc9024603e859700fa14bc048409793120dc4308409180fa1be403e80b1164e14a453686e50b3a186c2d18ba680fb14a407a8097164e01f407b8113015a02440a08b8681ef1084058807f0c8a0e4452689df155a03c42808b210b9502b604b80b108422c9c2948b870c7e0d841ac889f02820e5a04bc3470a5614a41f08b7f08422c9c174809702d6331a04bc0b100fa262c07a89a5138626dc2948421068e14ac62e838700fe18d44de8c5710a62b8c4288813109e1f6440285d907c22dfc174837708b6119404882d90786131c34f8907119e22544d7856511fa31ac2e48621012e02b449381d503a212a428080f7189205242a4854307e204b462f8c6d182a2d540c0452b86c20d1e2948b2700fa044c1ec8b7f0c3602c44c580f508420d1c22d8c5d091e0ddc4db89a5138618d44de8c5710a2204c4fc8599135d0d1e2948b2700fa044c1ec8b7f0c3626dc4d280b1131603d44e184c70d3e18d41ac89bd12f617646a440f581ea14ac07a807d0a5233145c340f58a5203d41f086f50dc903d603e8529164e044c1ec866c80fb14a403e83e1189614a4210852d01ea01f41f08b27198e2a142cd8bc881eb14a403e83e10dca1bf41a3842101621e441c889df01ea33b42e5479180fa14a41f086e50dfa14b4210845b08ca02445bf82f7068e01fc46e8c25081612a425882710d2620ec51f8d3f169a255a296c36100f914ae1c8836118b9128e1408592868f01f437a852c82772e4448d8469123d02be07a8ced140501f62948b2700fa108430582ed170d01f62948b270842182c1ec8b7f015e32f403e8a36815f108429480b1027602bc661845a815f14a40578b270842182c1ec8be701620d1c57d803b06be0d644578b1d147614ac251829112cd14ae14889648947128c263829117da256a251c29112d504ee29480af164e108430583d917ce02c41a38afb19fa2dfc30d852b06b231743c88377027612a425884a317bd14ae646852b137e268c4da89ad19b225e2295cc8d0d2620ec4208a5f147e215c57b88a50caa315c295434781622574126834687b310840a0813d07b202425f3c5290cdb1bd4374460b801a34da0dac2310cda182a0b4c16903692f7601d856517cd28ee4b08291129908e600882388d3703bc15b4347816226344c38529164e28ec17686ed068e26142cd829512650d1e30d869b007602c45f5869310760d1c20687a28c6b18d437e86e494632f745188b0097cf1e8c5efc83b0d252e9e0068ba6977b25ec19789ae93b3260c4ec899e974f28ec53d8011001e1fc45de87ff1a160062593c529164d0e5e247845c815f10840588465016602bc22e8355072d221e443845c96af0e2c2e54239801a003c327823885af17ec61e411786060c24643820b022e0b5a5aac3290016317a57fc56516a90dc61b8898895ef338c4c144af82821bb21ecc3d9095d2bbe4a085e712792b6e6148c72955b01fc1c88aac94c734fc57b891487b30f6418e8ada8947323451f880f0d62353a058cbe701610cce19989ff17e50eae1d583a50a8108a64dc8565136105e60c78c1082cf1bd455a40b1816214a40b38c5b174e2e1a0b3c0b10a522e1c114841b1a0e3262058caff0b2a2bfc57786490a5202c42708cfd02f2298c63c84b10c36106c2c0858b18ba118c22d84a3197a11945ab818f0b1217545fd40b188361a2425284a91a62059c0588bdf178a3342577caff08361a242948bf709c6137c2cd8aee97ef2dfc2948ba78b022fda57fcaff0c6a1bf45d34aff9856298e294841b14c62bfc1b0835f072d30ae2948179083630ac25884e1191a33f46a6861b0b16116c2328bfa9a9b14a4593841b16fe312c176889f06c2118c20583f8985714a420d84a50952068c6a6858b19a230aa6a6c5291a9932665c38bf718b718fc5c38c7918b62c9c176889e97ff295c3494bfb97f61a4c4bd89a5137a35244e14bfb9076210451f88571aa12bbe593841b0dda0ba45ff862d15de2cfc64c859282cf005c0b38bfb076a16222c0c58100352ffe03f813d05e22b6c2578017063a2ffa6a8c6b1137e269c586897c964f0bac5934d4f937e26e447e89b09a9b2fdc37645458bae151434949d793ae004262cc9b7135e))))) (q (q (q (ReplayFast.packedGroup 6 0xcbc48c41a5819a0d02089c6db0ce61b6207ac4b3183a01665408b5c80331be432389f717d203d2008c5e71711003e16986c0801b0694008800f001a006416c82db080a20ba00cc0f502261c5400c89db0d2620e45148699007607e436a401980322a7c07a81130022003c00680590ff900d62fd8834803303d408980190d1a1c543498839145200d45b481f9033d00d601a8a7b01ea044c00c868d0022003c006840505b21a942fa41f98c36227a0ecc3410d8900e60fc87430a8500665328803146e2da403e88f5006a29ec0078011001a00e40e785a1003208e4416805903b108e607a81130e2a12dc11c41d981ea044c1488c00806b00d42d08346806b169c3f880f5022600ec38a8011001e00340d286c9154a180c41c859b14521f8c01a85030a2e1b4c35188f4806b193c07a81130022003c00681d9113e00d423e864d081a1084418802511ea0cbc4ed84bd0d71069607a811314ca200c3468a3716d20a5c5a340f5801e0034008859d00321c5401c88030e4e20c43a08487090a1fc45a38a7b07e606945b485970b4a1f8c3e58a9f065e0d9464b8c0f01ea1a1c3dc81cf0c1628a434685030e8d06965328803141e16940d2474196a60044006800f13d2108401c8a6508c21cbc29a472789021c9a38ac00d001e004423287150e4f10644f44715801e0044006883108ca1b8c34b870f14f611ac5a346e38022003c00681130dc610644188471168d1b8e232800f1a2518163838ba88beb00ec008800f001a1b5c40d85030f4a108401a44838906296a2eec98f098e271a2b8c5550216266a1ffc4b3081e168c68285a507fe222447d89751366248449c83f30d46141c01e8c1d0ff21fdc3fd87d90f7a1e7c42b8c0f06d212641958323079a0d4c3d987a7070630642ee89e70a5b02fc21b43ff8966103c2d18d050a5a0cbc1ff8435125628b42838c348a5b168c259840f1a0a24644bf887b116624c435185070ae2150c2a0814b02920a4c4ad85bd05b232bc2fa885d10b61f6451f8437016a14b22fac2550dae1b6433a861b0c4a194458b8bc3108a05ec05a87268b7b09542bdcafd147206c405245718a0e1a8c45988eb0966103c3fc87f70fea1f6451f8a29086a10dc19480b50a5a256c34787410da514b612a8ce104e225f415d8c2687ff11ac259840f065e0fcc21a87db145a1efc3fb8c0f12860eb62838b2a86cb0cbc23583f30af6239218dc25504ae102c5e2852c85f326044c8899b09aa2e34681426393020cbc4cd84d50d3e34cc55c424b859a181443841fd877609d417c844709f1041e614811f0b120eec18d806303fa1742062c41d067e113c6148588813723cc03e890e800728fc516869d081e309c358843503ee041c1d68ae50e3e01443a787af102a0d9400180c504c6092c1ff87a28007000c04d857106690d96516840f086a0eb434e879f065e0c8c2fa824b018a026c04c87a30b7a1272125ca2d086a0eb41b2824b0e2919b620785da8c8b271c283899a8c5f2edc4e340a5908a029464b45e98f7a303a2edc98313b2131421a45c98baa1e1a2adcc1f087215564be832f1361151e28f85588a5f2584283895e8a5b050c22d40158832117c22d8143002914ae2588c308a5334e40314015984a037c225801509e60d220e4c5e9039114060c78062829712e40a544d5948a266c4d384b313191316682897308de247a1ffcbdb0ad617d2125ca47049617d42b687a287b330dc67543878d0e0c7a199c42308bd09ae1df84f8841f0ffc1ba8abb0ab507c66438cbb00c5073616687030d8104962778ad2820b082403140b3890230c40d186e2809f2b2c2c4818f03122dbc1d98062809b01f468b83330166270c026898b0e92269402784670209013e03e89c5137a345c28189b716462184571885f10ae216c3c187490c3a25a402781058b3225ea027c9a5137a2714483889507e62cac2a3865503e212c426485d5098a1b143b182bb059a2554470828f024a0532026c9bd0a0626dc4e18749134a013c232842b00fa2714591886115c6217c42b861d1386241c44a8491020a0fcc4bd847f00990416082854081670ccc05989bf0e92268c0e6898908d2083c41c8692841f01f44e085031a2e14a20e6c0b3066626fc4b3820f1a7902ce28b850300fa345c0e680b3138e26e4591885d14ae33ca059c1cd066601f468b826b070e166405943878a06347c349426b8a0609ac03e859912fd09ae03e8d1706c602cc3498839145209ac48282cd06c602cc349884315c62a444208857137626a44c7872507e623c425884c90a8e1b142ea86550cbe187c310892b11ae226c0a4873d15ca08d4158c59b128509ae1b180b30d2620e45148d17120a33920e6c1cd12d60a5c49441cd866609ac0e641058caa151c082838684d7140c107807d1a2e0f644b089651646217452b869308e616644ad420f89c2106c166826b0d8a0d1419f82b1041e161c31780590ea2095c50343d980fa0e5c68b83d9052225421eccb2310ba0a4452b869308e616644a34397852e247a0e6c07d06663394270841b00fa0b3413586c5067e0ac42c38d2703990e1e2ed85dd09a90cce1c38517136e01f44e289bd135e1a8468b85031646216c2b28969119e225424889a50666262c127861d0d422c8c42d880f13fa23f442f885710ba20142eb85650caa16b42bc83eb0652) (q (ReplayFast.packedGroup 6 0x8141858303026e224a105c989131e0dc44ae8d2d15e105b62ce820b02da089c5b580f316f9082e113859d076a165c309820b0e061b0a300c60100fa340202ac6750d1e256c4b3805512d500b62d2802c8e4f2c442bc47158b4a24d237bc919053224c2379cd0515be10d40fc89208abb01fc0a885210ab91b6e4258c26868f1a741a346d9994e0d8458b45e98df217a2230c461131d1ae642d87bb07e629d43da46a986fa3152346c4ef0d7906960d289808cd325c4207896e8cb724d42078932802b116c22f80150286309422646339a12263a318c4b30e51186643a820700b5180635486ab132917d616d87f28bd32f4c53783fb05da00322e8c255050a294c09a831a846f0ba411b820715f508de28f8236855b024415645bf9276177c49c458b988a24b216bc03b05510ab61038aa883f307e448d411f8bf60ab416b811e8a4b18745784523859a104e38486c684d71b0c13586c080970b542094035806a012a1ddc35f115d0966166886d0c1219a469288bc83fb095c12c804c823f07f4362404f8a0e2c8a003c5fb072a2864003811f009d081e2918524822b1bdc2df4107822a0106182830b043e0102025c5fb14321afc08f8063040e041c02540358c021afc4fa83bb00691496292800c8ab717a43fc45338c6218cc0064529884a1a2227dc7690d6113b62e683dd0ba112be3208baa884b1094211804c88c312cc4ce40758ff21fdc3ec8a3f0ab601d461342f9932e0be44c9444592f22d744d6441396d61b021fdca6f0dd22ed41dec53300190e664128540871f2b8c60e434d931e260c4c083710e150cce32d8b1886133224184431b970a055217fc4b70ed22e22145c74712c109f63888bae841f148420941af972e326a0d6c05f08ca02ae20c80aa82cf0334276844a81571a24456816680bf0c6c2118425009a1f14232827d04d204ec18d805f084a108c34385a70156118454c8521001a211c4e4822d05162efa055c46504fa09a409d831b00be108c212804d0b4e02ac0d88bbe81bf24ac30e892281570c6c22b846504fa09a409d805f084610942d380230d0e02ac06f81ad07f60a0c1ba834d157632ac10740ab81ba2efa02fc425084601340d7848300be02ac2c98c65191d02ae0d8858d095e037a02fc425084601343e284250846013402f859302c602aa02fc687084a167c2d38023137a06bc30d805f0666270a02fc9af138a10845b989991316108c2f384bd1632184442783e5100a0dd4190834d157615fc02f82ff02e213ea199c2cd0e1229f43608c9d15b627820d7c4250846013421086870a06115c28e85210a3e00342cc884716e627140d7859f135e186c3218d45176626f44db828b02e2175c2b28d17150d0c6e09d826904fa119422f845b0286147428f831b001a037c0b385b30b3e190c6a28adc827704ec691431b84d2169c232827d08be036c67782690b4e119413e8d3508bd0bce104819282cf0c6c0b340ab8d0e02aa148c63f0bea073a13ec35904d32794493898b08de25ea133c507151d076e35889c6834b141c4c1414192e6141c4bf4117969e2222068c6410c860032064cbc50b26045c40e40a9838a0c2a03dc03300f606ac535805719c232bc03b80db0b3603442c986410b422daa03dc07b0b4a0b3401980c90b42169c2cd8141091e0a440d280a8819301ec1668259154e09bc064820900c606961df8a7c80f7169401987090b4e123c03d814104b210943444141859a05040b3826f030a01345e2833282cf1a1c12b8b6482830b3406f8141026a0c040e2826f0d0e0c6a03dc2cd04aa29ac587807701b6061403d84230d11053e2148427009904f64b38297124904e64438462822f05145ac40a996d602a430940798c3a26f2019c03307f101de6588056809b01dc03c40379782321c294403384aa16842d3859b006e0ef43a6804d00662dac0f88445002900ce0d28032809b169c2cd83bd069216843078b61043616340218b34806f169c12c82570d0e00dc03083b5077e113c1348043009a045c1c381db00f301ec03c800c822f166c2d0860f0b1e162c0e3823b16c5013612c82570d0e099c5e2831e806f166c2d285a70b42096412a82570d0e321c01b860f16d6184c3568267047e010c59a858f0b1a0e1c08b81390732013413e8b45159904e603f86f306020c0c3848154822f1a1c03e86f507322b9c3724037990e16942d385a104b2095c01980cd0682018c021823f166a06a42c78037106e0e1c1c7800d027a045c0a782ed170e319409c414f8d0e112423e8712822f0c2c09b8116827b110c27e81510602051458d403398de1a340a7861902ce0d0401989e319c209dc09081c5060204f417946198d1a166c2d08c6f19da186435c83bd0c82113c00688ad0d0e1074139818500ed1a362cd85a118de190c0d486d919da1a3430c46d998de18044f18aa70d0e164c3a6844e829f16842cd814f001a190435c8033154e310c12c8267071e2c7a35cc59b0b4231bc676861916c60ef4139844f030a107c20e8858829f31bc0a7834103e233b4346c3bd0ce71064227464d931612f44cc46398c7218dc006464786b2327c629460b8e121af418246038dfe2f4a1f3c21907cd17d63f685d2880b11cc349436598f22e4a10cc6d304321b5a1a3c3f3096e1842178c2f100190a4636184f1158508e61de844883f3) (ReplayFast.packedGroup 6 0x1ac405883c50ca207dc5fe811286cb0d9448d83711266156c1a643658d5a2e3420784350faa1f6c51687d914521efc3fb884f06ca1ad435881f707ce250c59889c087cf1e142838c1d1196224406483e687571ab4240859705f10cd628384990e1630741d5830f078a0cd44ff838287bb12144d183dd0bce165c55e43dd890a12041058937123e121c1ee88031322065440e48038d3e1ac442787d91306103c2edc5970bb50f76242869f0902082c358884f100a121c2cb8af685070954294420b8902121424384b1148a16941058803123e24dc40e828300fe03743e4428384aa0a0c3e58add00190a0e210852706c2118c14184a307ba12ac053c0a714d20b2c59c420b8b4a311c10584c7123e0a4c49b4825923e24dc40ec29912990e1e0fe8b7c84171ab40868c470d1e291404f859d1312065437d85d9041506565be81fd07260d7c0ca8386900712142408a45084216943968802902b0aec59c4803898e1ffe499891b053225223fec6a10c3a23f210fc2cd043e09ba062c0c5031e22d42268271067e07f2062c273018a09da32ac6550cbe07b4109871a8ff7031c0008d14819f303c1b4832106a222c4067844c85a7290c34940c5818a07f213ac9e305a613d44f1842d031e1fec13a81fd067e16223fdc9e3031e13d421684470b111fce4cb8925113a254a067ca11019e18c2361c063172e15641db8448806b19240064007800e00d20ddccf1122a0a4c4a240b392a61b0c05981ba8d87253c364884f0fb2295c36184650d2625542408487090a25244a3809f129a131c59246c3925a301c48a872f10a62b8c4288857109e20144a78953125a179c36488e3115621cc04f894d0b4619d44a38579161a05ec31286230d960c42059c94f0bce228425885e5129a12dc361894b0b4602ca3f8c6c906791fb62818c828a57297c51f85770d620c842954003897a000a3f1c51d107d14c6290891089af006c26b43bd8a620ef2372c2070dc916fe35685bf0b4222e23e5c2e505ce00323e4c255121116fe3e587c90b7e0a7c3eecc590b3a32323e5cc8d128224a414f859d18b11f2649185df12410c163888c87060a0c0c0a9824100c51ed620c851d08fa0d8422d47b38a061eaa3d7c4671a051e960fe86888f23272c64145eb83fa09d222cc5eb02f630e221fc43f03120972041c50308b2020c36941278a1a049c2a147858a1a3182001ca2d0006307a3abc8e90eae134a122c24507aa147458d4769934e0fcc4df40e38d32038a1ffc42b07fd1d463478aa08e9b07f467342918c7e0a423a0c473151118c62128d28884f095c318441f884e275a20ecab102d9097620e841e8197096c12e404d8196013206dc0db0099107e20f804c84bb09740264457850a037463f800c85031a1c14080dd08ae1d0464786ec8e83109417786e086cb24ac48c891f06ca308a262cd05098a260a318c18902dd177645688c900990d9648f85071239087e185821f060904362ee89a88053043403e89a90c6217fc56585fb0962177420d83650942033464585870052112a318c59700fa18c420d85ff06ca1d0468b810d013e17fc2fe85fb16c11d065e68731009918c62fd85ff0bfa18c42cb8955124e0a645b0893e8d8723a459e89488c6301f42fd810d0baa18c44ac8957129a252459e884f14ae2cda318c07d0bf61a44318859b19491a5614e89288c63175408688e9109e183652b869102761a4a2b0cb2d011e0132214c47b04662e2a078c0f10099043603e8597021a1084542859b0e6233e2154c2a912290d9620d8393067e0d92086c5ff021a10a402685170f5510a62ff810d159610a40788a4a83bb07746a5424d8492254c166856110fa09244a98247154e02d44de89a30c62262434a883b145a18342598997049a2d444b34695934626f43188b37131118c64d189bd0492254c1668247124a11dc55380cd0ac209bc0b886810d8a1754216878513591586123824912a60b344de85610c62278c69c8683924a0a7c49e4561954e0b3413787090ac118c64c482470492254c55384b1016a26f44d1860d0c5728b441d8b368c1b1a0c23484368ac30b3453e86c1023a1834216820906820efc30b856109f110be33f867d0d6210bc2bb429183fe0a42309c2cd00f61b0210fc21f1925086e0d1821b1056172a1fac6c309ea2b0a036c06b00da18aa1edc9b502da15943188996867b03246a14281952e1092064c281007626f406489890c2625e4492846f0b2e00ec4de89c10bca1a3c4b382550192262430989790cee19d44d68a7705760b344df8133067a29c4592433d93821a3c4b38255019226246138b7d132d0a0e12a85970af50a0601d89bd12a609fe2d28d0c8193270401d89bd0192320c2c7868f12ce1a545e2825b195e0a0a064c9c10d2a00ec4de85a5127a1064240868f12ce032403f808107c60f7c1b0851d07b62c5c22f804d050209fc492831f067a0a644a9831b190e2eb464983008193270434a803b137a1064240868f12ce03241fa845f01ba270434789670d2a00ec4de85a50192249449e800d03662bf414c895287eb2f1422c83f4819310640a2800d045a1cc40644695807626f420c84810d1e259c06d825d08be163c14346138076168c4de422789660cbc56a40f3901e28fc2ef884d16521714258837701e505b60b684e509b61a5411387030d7a))) (q (q (ReplayFast.packedGroup 6 0x7920e1c2a508320d7c0b6c0cb0d11006e00d885110ae213c40289bb1382037c2d289430b2e26cc0b689c7037b317c0de8ac882db17944dd89c10b2e26cc0b6899d0aca175c4d481e3044e25fc2438a1c81e7270458689a88037070c4c780090b2e26ec4e081c303c6271c4d4898f01be18044d9860f00222ca44ce84b1083616944a180f312fe123400d844881e715942ec8b0d10462084402873311a2256419084a101e505564748958826f1c0c1668303061604dc17d8154838717942158597038605b42d18b2e838726ec2f28597135226744d985651382175c1138c02833311bc0608a3281c308d42f78b0481bf066406f81c101c106660fb80e102da06642078d2d0383120450e4199932e18744ca40df83ee34b406f81990382070c49141c183ee34b406f819901c21b2412b8bf50d02165c61b85a31a8e180430e892508de070212bc1f71a5a037c12b41c383ee1b242cb8c370b4625dc2d2893b0d02037c070860108de0a645fa81c1859a024a06fc1f70d92165c61b85a301c205b406486cb0c3a26544bb80df01ea1c044d0419983ee34b43648597186e168c2d280e102da180412b8bf5038226d4463888d11fe265449d897712460cbc237819914be28b43d184590872159c2b480b90e3a10d405f84bb0e6906660fb85a51276168c4bb8923007a11bc3648597186e0cbc07089b50c361dcc3dd836b06ce194c1a8859303320a4c0e1896502e2098e1668b0e838307dc69686c90b2e30dc2d185a501c205b4300861d0aca22444818925132e24f44bc87a315ea11bc01e832f0f76178c2f083db0e520f1c25f81c084af16941308d0d03ee18742d28d2a845312cc22241f781c2186c0fb8b41043f2f941de41f781c21c044dd89c10b2e30dc2b285d70b4625fc070816d133a313411381e3955e28720bdc2550ba2087c173831a81c3165c0bd81e30b2e05ec03e8c3703ee1f7c64685a50b4618744928979127a08a422988d112a60cbc4c4833701c108a60fb861d0b2e05ec03e87df0c1e006c646880913de1f044288229160612c46188132845305ec0fb861d0842169449e85a312f2249401e859700fa30dc30784d70a2e2ba469683510ea507de114817b0b2e26e42d285a312ee183c00d8c8d0a6e07dc2588c310df507de4da807d1376189449d88ff118e18043588853147e2b8c06f8475183a1e1436886cb0d7105ee2cb8c8d0b4605ec4dc8923135626d44ca897703ee26ec11282298bca2682112c4b71606141c1c7885283ef2654300811516a62b144d086b1109e1f645ae8481130d05ee2cb8c8d0b4605ec4cd89b1045225f43ef8115134e089c106898c82f7165c64685a50b4618040bd811503ee21bc46f893d126a24c449c89370aca00441f984b710a2214c50f8ad710ae2b8c19689130caa11d443241f782f604542cb8c8d0b4618040fb867f0aca17044c98975135a23ec461899f05fe187c3108b8907e6142442787210f7a1edc1e5892083ef05ec08a85970b4607dc459897912e223ac4b989750022213c40287d916a6119448c8225090225ba112cc1f017202fc0b541f782f604542cb8c8d0b4607dc48f891d1242089c106891a83ef186c37c81150b2e07dc30f862104ae08944c98a3d04c50896112825788ca2d4a112c6f9011208945e983bc844b045437c86eb05d20a4c4b04089807a0fcc25b87d7109e214c3de8ae306d2303c1d48c1d01120c34112835283ef26b44cb81151346089c106898882f7165c2d285a30c0230dc2b282570c3a18a4313892512f224f44cb85e5120622444658c37191a313425b8b890a0e11d40fb833510a620140bd8ae316161e140a5873e84af165c61b8565191a168c2d286011382250c4bf85e5176e31345948a1f10a2215c5c142258a12285a106c48116a5078e0f185a302da183c00d8c310755078e03e89c10b4625fc61b89bb0aca16944a1816d138e3234307860109620eac26b8c79189a2ca41f98a1f10a2214c0b8817d10ae2b8c5fa8b05059208bc495826f041a11d412b81e3044a2e821d5c07d02da1794597433788361cb219acc8d136a27044df8c5f061f273458142a5925625b41498942828325844d48c4d033d03861498966800b1194002848712e212141d5400587ba082c2408485090e1194002836501c207e461040e188ca1204243848504160f7400286ad171a05044e089890a0e07dc3ec8c1f0fe602d459c82bb184e214c57180e083ef1fe4427885d0d6a1ac40fb83e6828311942408487090a082c1ee800506ca1ab45c6814104e7165c07b414187e6141c38587f90fee1fd43ec87bd147e1e7c51486b50d621f5c00881f70bda050433b84150cb6103c36983370c461ea43d883ca82830aec010849b093203f4187814111de0a920a0c3f3113a307c05a8b3911c624b4028803d0f9a0da41e68382800b1ab427b8b8d12f205044bf866912de24642ad80050ff21fdc3ec8a3f113a307c35a8947016a2052002c54107d60fc41f288eb10f622cc19088030fb2227460f8947016a02e412a8b3904e60aec6438171184e2124514878109320ddc1e085d5000a18745918675173100161878803100a0cd41c185790f9a15a400248038fce213c3eb80110669156e3568b8d06ca22cc4bc814110f623ac4bf866912de10d43ea8a2d0fb228a43c087f7109e2d9c24c85410d6a) (ReplayFast.packedGroup 6 0x36414d80d9005e09843568a3f02b6055c32788e90baa179c34f82bf0d6a12c405e8217172a1e0c05040d984c21ab451f815b02ae193c47485d50bce1a7c15f86b5096202f44d7859b1a1d02f601d8d17133231dc2108146800328fc34f82bf02b61ad42588b95021a1e0c3c5824903b6000444a89991316306c0da89a50eee108428b84a9124e03941038d1c8003076c51f815711d2179c34f8217057e2e5435a8783007600bc000898f0eda028605080ff174a081c0ac8c170ef5028600f8a3f11d2179c34f82bf0d6a0ebc10b8b95021a1e0c124871f0e7205b43ad876f0efa1e8c06c8207014202f2000c02f003e28fc47485e70d3e0afc35a83af042e2e54086878304920b1c0da87390eaa1ddc3b782070536036400080bd82b2332a035ca3f0d3e0b1c15f86b511d21e0c1248431017a1e8c077812b00d500be01d8a3f0d3e0afc0ab86ad0c9e1ad425888e9075e175410b8b95021a1e0c3c5824904c2099414d829d003a04242c5871f0e721d6c3a7877d0ff610c405e87a300d60b640178b5b133a33943828560805f0b7416f802f0d3501ae2698a8b00d600ba0edca3f0d3e0afc0ad81570d6a23a41d78217172a04343c1878b0492124461384c30c9a263c43f88b70e3e1ce439a803b0e9e1df43b681db04ca0a743fd41db947e1a7c15f86b5098623a41d7810d0f0609240fa81da840f1a7c15f8249056a2e9410a878c83b705b43d1415782b608cc10381db147e1a7c15f89bd0dfe01f428f827f136e176435b84b10c9a11f420c845b0a8e11241b683d502ad0a9625883790c9909fe37f863f03ed081e0ed827f0dfe0a7415282071246289469f42a58dfe2aa469f427f846628fc15f8b9504db0a744924257853616ac2c54233947e23a411985b90b2a16fa128c8cf112a27520fbc1f70dcd08ce0ad8233136e0a6c2d0893a846709b40ed41f785d61b920fac493082e05645d241db857e28fc0ed8a230d3e1ad403e815b178e0a7448f41db80fa28fc34f82bf0d6a056c5e381bf853a24720b6c1f50b22040a003c5a5000d01ae03580ee82cb165c4cf402d805a247a0adca3f02b634ec2ce827e82b7165c2d28939053224820aac91d05321c520a3c70502d90436086890711b60a64090c5a511bd043614e88da820715cc0ad40f38e122ad2062c44708820312060c3eb0a0a1502014c9c1138e00a42f380c1107628fc079810d0d3e076a079c9c7138200a42f380c11082215c4e2810312fe03cc4d48b05042611cc41d8a3f0f7e297c2b7890f1136048433d85630d66133426581ef0e3606dc2db4121842627041f98473138e179c487889b08a215dc58581ed064a0af418b871b0f6206fc1b483d106a5040e4e389c10052179c4d480c1107628fc5c4899d14be271408182510836271c2f3847f024215dc1908449096204a634f8562824311fc20d867b0ac612c450d806f08962a1419c836e820700a4060883b138e27042f38a3f02a903064e28257135102a612e847f00de11344588023009a018c1aa80c0805300a42cc89b2805327144d4897f08e6270420288410f7e0fcc3898029138e02a4190836b10862b8c4d985ef0bda243c44d81210d5e1c942a4812902061c7c3b2814d007a0ac2090c029135227044e2897f080a20ec51f81f713661c4c2c080a9935227144bf840510821efc1f984731366271c2f785ed0baa243c44d80a9098e133439a87ad0b362e7c0b28942815326a44e2897f080a210c571883b147e0fcc23989b3138e243c44d87250a92051c09481210d6a0aec081871f0eca05342c480a91945048634f89c6805326cc01489c7138a27044d4890f11ae16644bf847307e62fb4392869301e22104421859b10ae2b8c4a180f307a61524119812900e500a608689b3024212c4014806f12fd03c63498a270cbd00a64d9810d024212c4317841b089211944e389a9099613342638713138a2704487889b07e61a4c41d8841147e215c3df8b0501e6084c30d80f1005231a435981ef054a1c6a014c02916ad03c64e089c5138e26cc258841b08921194349884110ae2c141f984cb099a131c17d80290e0a03c217dc465138a1a4c42087bf107628fc4d989c7121e226c634859b0d66250c0f782a58e6a1eb45cf8165807a24aa090c2a50b0218ba078c9c708e61a4c4208857160a08bc4218ae3107628fc2588029187a17340b281fb16be018c44b80f1159a140c3a0814702422b1c5bd42a5938e2714152884f10d10a964d48a57054a0d0c202897e854b295c4d48b37131d09464e28251135109ce066842c84af1a4c128c4771255089e2b482510ebd07de5c6862f0d6a271a0f2c5f1061e27aa0f1c5e716062124514884f0fb21b4c36b82190c4604ac4e887a703c60e7c194838283c72b5c21d8099189d012e025826a83870b642de40078b46001a060c3b906e9006e42788050f35001e4bf85e51352250c49584750386263c060859d083a1c0c4e0801b133a118400383f3136603dc5ae8a2f181d03060e182730386179408689c7131e25fc49589a908ea03040f189588183030421e87d90fd5078e0e185e5021a271c4d4897f125611d40f1899d0b3a0d920f1c1950b3a006a0e1c92b054a070c64185030832120422f80dd0bca26a44bf84750d2e167438189c10036271c1f98ca10b2e2c5c2d989b301b632442f38ac70c5e)) (q (ReplayFast.packedGroup 6 0x104210ac02b008a2e62005c02b008a002a103c0450541080e0158045062107d60158c4e83d700ac5cd4177805601140bb41e3808a00ac5fe41df80561d0a071c02b01c5076e0158718835f00ac38e41a7805601144e841a5808a00ac39e41598056011439041578056011439b4147808a1ce2028c04500a104360228734821301144f34103808a2b92072c02b008a2b3a062c5bf0d61012e03e82cd0dea012a046c95d034a1d1a007c2cd008202340074039805608645b380388137011401584bd081e1a642f384fb0d62212451487811646078c24d408d8616081402040318a3a1484006402b8056039446788a3053e169c453402b821a00ac081803302ad00ae07288cf1166051c04d88bf0206106423e815911ae00c401588a30f7e11e44208aa4806322cc0a3815911ae040c07288cf011a234c04d88bf08320424455869909622e5c01888c30ac611e44514031831e03142c4402b82060394467802b0062112419088a308f20d9a0acc8b3013622fc0ac810308fa193c37f8a350a3e157464786eb05d600320a3c147119505b6000883a82b31ed408141478b42055a090c47d035d02360868147114e040c04688bf09d600cc291408d81ca233c090808d114d040e0a388a7020622dc07288cf114611c40a388a70d2621043df81590b4e22ca0acc0e5119e11b4015803118a1055e453814781ca0234467412b8a3e0d640af84830c96109406e86e08137039404d88ce8243039446785a10b4e232c04d88b2821b22ac084c0e5119e0a7445141038b36230a073c7f70a8103962d288a301ca168c4598597118600ac01888a7020611942428481117e22dc197829906ce22ac3dd859d14be232c47288c701ce06541ff88ba82071a5c072c70301ca1c3446540e58df2235c2d188a31166234c34c85971186179c327870f117e11d41d487bb0f7a28fc41186b1167a2c3425888b70c36037c10d8c3081b317641a3409b86c611cc2028a210751023614f88a281171a7c355899a810b17dc03ac5a10b3a24fc3838a0d152501a63d7895a80cb00444ba404580ca241c022812080cf09d42278345067e2b4c2f54065810a240c032806700d201d2043c18d04c50196032810911ed01a642b87bf00d214f2042c0450b42237a032c06700ca022c04688db053a238c0428087120619745ff8822810f021401d804511be1c441568087121e242c04d8693018f1a643888243107620e451f8a290daa0b64528830302a20aec29987870b5616fa04dc711008a237c156890f010e242c34c8243010a00ec349883b107228fc51486d505b20c1418184010576172433840878e22090c13182cd03160c2c4f0815310da148a042c0690f7e01d6420869280d3186c02288df010e02340d5859306a2169c1574065821a0194033c8e7052e236a032c06511b6119402288df053a11c447188ef0142106452c406588ca1a4402288df08460d54298845b11b6147414e86e30f96069c471404984aa0212023c40f00e90116022810311c60954095404581b2011c034804900ce0114032809b0fd203943f28565018e05c4045808d0b3a240c06f85d70e4e1962095c8db0526239a063c0c70206238a063c0c7120e026c09581470b3a240a0a3c64f01be14f2095c0c7120e011c034804900ce0114032809b0fd2208451f826f05760b34485859716121f92086c8eb08f2236a084c47711b5026e04d80c7120e009404d810311c6042447382550d1210841668c7d039a1c0c670826b023a1222084c29311b5040e14c88da8137011c024806500ce01a402280e50fca022c485810911ee031c483859d0b46240c47585e7160a20844148a3f15c60044479809b167a2c0c47784b108361a24081815b11c5040e08181fd0f662ec2084c90b01b2011c024806500ce01a402280e50fca022c046859d0b46240c2f3865f10461ef439788eb08ca122c2e1410391ee11d446d40ff81ba3282072c59701b3241c063c29f11b502f60ef83890b9d02de2c98ca1050d02860fe8036813b11c4495406b935211a44c7402f847e018a000c00102b600bc035829b053a1684489406b82b601ac06c817d0b2a26ba035c06b0142098412b815b124e02840ad80e480d71e2c12482bf04ca28fc34f86b50212028400e815b016e01ac218809d017a031c14e80e5853203662d0893e817b28fc34f82bf0d6a23a41d78157021a1e0c124874b0e9e1d5438f8a4f03d6080c4d982b705be124c07740b7947e23a42df85b90f16092415f82650d3e1ad408483af014200740ad810d0f06297c33a803b135e16842cf8a4f127e25ec38f873905321d3c3be8a090ff501ae3c58249057e099451f869f0d6a042447483af003a056c08687a300d60a7405b88cf135e2f6c551406b849228fc47485bf0b721e2c15f82650142056c130806b135e0a6c2d0858a80d728fc34f82bf0d6a042447483af003a04343c18249149e291c38f87390eb61d3c3be87fb18e212f403540a18002056c017c26d137900060ad810d0f061e2c51f869f057e092447486b5172a085c1d78001085600bc24884c30142099400e80b50e3e1ce43a7877d0ff60a741528bc6814328fc0ad88e90bce028401d89af0b3615f2050c02f0f0628fc15f8157172a1a7c10b86b511d20ebc08684c3003e1ce43be820709261dbc12487a3020606dc3b68bd0805f) (ReplayFast.packedGroup 6 0x16744b3800912c2169448b84810b2e2d4c50e814312c625b44b5835f0bce08940fe8b7d02f9038e34c87f9109e21745b380e282b706940da412792ba0a5c48d41199332041e14b891c81f70dec25d849881df210c57188391452049a064c40107fa1f2c18240af9032278204cc1af0f8d00162f28004804309dc137810703f90076010801d087501a63c08794800b17a40024065851e251a02ac6d906c210942518462808f002c2bc402d898e1b6c59540058b3a01540348255005a001c356842b158e131c2d285a3098a0264057817d000a165c34b8065008e15042de82d905ee1b5c0898b390192194405a8332815f10ac35685a3098a00b40038ac7098e065406f8597018a02bc2df885110a6032417d885715c6115443d891912ee1e140f4409980aa10ac35685a3098a01a42d2802d000e2b1c2638507023206542cb80c5109e03bc3ec8677013103be2df80df00aa00b400384c70856070c253409994fe10ac0ca80df0a1a142c2838255098e10d421b8321016a2ce415d8d21109228a43ce80990daa0b6451c8afd15ba03744ee841f01b5026633c86cf05660ad407d809901de1d6c3aa815703a6072c4bb88a9020501a600385a500d2213c3ec809f0cee056c2cb80b282b710ac2d1802d098e165c3794069805a131c2cb854c80ab165c016806902fa168c00385070d5a2b1c263859d00aa019436b820b02b6214c5718b2b05b6256a0adc01102b5082e283822912ce1f64128415b800e1ab456385070dae0b6c4b14065898e217442d88610fb228fc571822916560192057c0df16760312034c5a3005a001c356842b158e131c057815b041616740ca80df107a067c034420b815e082c2d1802d0d5a2b1c263859d04a6256c3d7896684a700b43568ac7098e0a3c49287af1231082e2d1802d000e1ab456384c7128a251c34787af013e16d44a9415b885600b400386ad158e131c42d8a3f02b603140ca89450a9a1a3c2da809e815f10ac2d1802d0d5a2b1c26389750416216c4308a3f02b62b8c062894f0b3a26b45958503015d082e4b1842b0d5a082c4a7828f1241082e00389630e8e140c2ce83d9015f02bc1c3402d8b46165c016416585b6129a016c59d005a25340b2817d0856094c0ca85a5126e268433b867f081a01f400389a3098a247c4b9869f133e276457b8ad70b5a202410585030f821e6422d4253885605940be802d129a06542ce89a30b2e267c2f38973085605940be807d000e00b44a684c513422bdc2b2880113de28cc5148851016a050440a878682cb16744d184bd081e10ac0b2884f0fb2176a0b2c4bd0d3e1ac42f38164841b0b0c0f141079882017408342058b2e0ffa0edca11105505de3808058822b1a942e285c706fa0dfc1bd81d303aa074408a875f0faa05dc08484bf0a5905de3528177034e144429f41158d4a094c15581db0dba14440d340e1881e066202cc5a312fa081408a820d01c2165c4d8859d0bca0162106c5a506961794102859d022a165c4e3819511b101664df898d134e135402c820c840b1694102830f069508164a08929052625aa0a1c4191636117c0a1820484472a14026420d934e263426a8645165505a61118168822b168c2ce8114840b32e4667874c822b08344be8597022a269c49484750ed201f426a898d0ae215543ed87bf181e16944a040af8b2e02bc3d541c186b62dda0dec2cd00f61b120bec0e1003203840de899b0dde05f45e983bd062105f607081bd13361bbc2ce81150b2e26040be82bb0d822dac135417d8b2e264c2ce89970b4a03840de899b0382252c49a89950e66202c395824902fa347448e41c1822a0734102800f009506f607080190b3a037c4ca8601132e165c4c985e701c204544c885a5126a0704486884f10a2201442b81bc83830834070c0e10bca26420aac6250851038600386a5065a168c4b8800702aa266c08c898107e6165c4c985e70b4a24d444184190902247401e847501c228fc2958b0304620af433a84b10996042416a844906420dac3dc87bd1452208c5898b0d0343188c0d340e188ea00f41f987bb0fee20841b48b0d01c206841a883d10fda080a0aac1190382260208cc5a5126a055417c895e801f167438182cd001e0e5408c826a85f30a4c48e41558a6e10ac0aa891d08d616742cb82f90b4625c20aac1550a6e05ea0aac15512950cd630d86e6865b16744cb42e185c210ca16ac1a1103e11ea138c6f517ca29bc30a8cc50dd1047608e82d504e104961ca812515850c962ba8345006d052e47c8bd702950c5e35e8412838b074c0e882a082f716741318703026e07140bd42058e060812188c79114010c3e20c872c840b04dc53e820513c50c36026844a861719042e942fb87e60e6458642f1859a21f2177c35f18090b7e22e8a950f1d0b1e2808bac858b0bbc17842b78286102a158c885077901e606f8078855f02043e58a8c80f301e44db41df8a16077a156cbc9127e33344b440398ff200e2128c85d0e8d01160228250805701141d340038056011400142a58056011460542a1808a00ac35441c9808a0722039c045005601ca14dc02b008a2e720c0c045030106d602281b482d700ac022816a84cb011438d4257808a00ac289423380562f6a10dc02b008a0b1210cc045005613020f4c045005607a2051c02b008a028a10bc02b008a)))) (q (q (q (ReplayFast.packedGroup 6 0x23400280590b3a001c00c804a800f179401e808d000a016420e80490b3a001c4d683ff133d001e01e85e5011a001402c817b0012001c347841d0092103c0328363059a131412180930aca025c1ff841d0b3a179401e800f1369025e20e85e5007a2684007c5a5001d02362ce85e5130601943488989011a055c03e80490032037c4c380d902ed023603283630bca0dc44c4803d012e016420e813702f608bc046885f10ae197c2ea81cc812f1794364806506c60dc44c4891b130621fc262809700920d3411287f90fee179c2f785ed0f7a28fc4c282bd021a16bc3d68cb31265025e4c4809710be215c2f28983007a01940ca8d19130d025e2f2806506c60dc44c48983007a090c0ca80df130e067c2ec80091832184412a859710422134633403d8bca167401e8065012e001c0f3841d0b4a012404f87f10cee165c41287ff0a0e0d8c2598b2b0ff21f645ae86f3129d079e2d2859d007a016400289891292025c61d8933003614e204bc03d0b4a025c00480cf00b200144a4828d1265025e37c807d05d2165c43c8335012e05de0678058812f167401e806506c6090c356809682331c9c586403d890200f450e8058819f087c08c403d89022d4c2cb859d0bca001c2d280b3185a001c2cb80650b3a17942d2809f016600043dd833d07e605dc00d892108ea00f200dcd3b0bce006a01ec4190902019401e80ce82ef01941f9800110421fdc356886f122624e43ba8aef0c4a1b2c36686230eae197c0f3820280cb168c129806504d6168c4b7800500b21074024859d12f205dc102897280cb09ac2d1896f000a01642ce8177003201942cb804a80cb168c48c806504d6168c4b7800500b20024174870307f509ae2d182530b4a24c4187891905260022129c9470b4a1bda121c6910d561a94024807d02ad08e603e8048844307f45c08355056e284a105c4b30759071622d82b708bd06fe2e381c50b89025e64684d5000a025a0c1c507192a30320b1c3bf0471055e00389c480cf113c03383450b0e2a6a04cc09907010126024820a82331bd45f28242818f06ac25787cb15c20a2406580dd19422d2a05bc1570fdd01260638049132a09444cb811904c602dc0b1828282fb086c0cf40918dfa18d41de863d179d0126048817d1332094c0244091830626444cb8049012206fc11080c7133a0ef437a82438dd20bb4536800c8443031c0c18991132e01240488221037f1b240df824284432674175822084a71684129424384f205f45dc899884431bd412182210dcd097e0c48427190209ba129c2951269090e16686f50605072e12a8a390602037418d404992be01240d581ca8093257c024899d0d4a05f44cc8afd0f960b6412a8287123a090c41c8a2913f6186c1b084a284a30b3430240b7809226740be899915fa1f2c16c8255196a247401d8243107228a4609899506c202da121c183132205f44cc84770d2508b6660845a82a7198433187110c0e21b435e84f102a60c1c2af8145845a05141f1800c846f1c4452e831684531c4411486bd09de1004303855f05fa19c2114c71103ee08a4436866b171d08a62008711062e19bc12f41f78e2202bc363827d10d9031e063899a837f28ac617402f8e121af4305830302a600ba0c1c17d1332060c0df41c38be2042201ac6ff03ee180c63280348307031c4cd818304c6046608c895e8307266c3a481478e12009450682f10412185a09acad914360de42908c24820f09543e58301063604d43e440c782fa26640c1817d1332041c1058255018e05f44cc81470386260401b822909d206ec0c2826f057630cc4278a57123a1a4c23c80770fc625c2114c147038611f44c040c7818e265c10581c31302179c2ec8993064a2652063c20b028e070c4c0817d133200ec3888229133a247414b829f12be24d412a80c9048616ac01b8993046e1194349883b018e213433885f9132908de12a803709d20324388868b0ab208dc17a808f0377097452481ba846f095401b8243060609bc3e58185119a097411c422982fa266411b8106838705f44cc81c30452264c48e829f0b3624d20adc47b02b508a6356808b041605f44cc891d053e08a44cb85a11269031e30d80c6845324d4130817d133200ec44185e70ac61a4c26784d1107620e452f8a3f046210bc11381811872169c4b841cb82fa060c4cc414782fa26640a38183926a0a7c48e414782fa2664083820b0306264c0c6817d133226440a3898108d21ab426a8a61161e02d415d869305a620ec33e89ec823305f408c4183932205f40a38981133211a4349883b147e072c2f385a1132d051e0be8999028e041e083895e828f08a44b8820b036e05f44c88999110609542d08997080a20ec4208a3f10ae00dc15e82310736051c3c481830b36264a0c1c3f30bce1dd45828213030508a6114859f132d08a60be89990416247414b895f04aa00dc1cd85b11326264423b869f06c610ac44186930bce158c41d84cd14be28fc11886b3021a0aec3d68b0f02e22dc2105c17d133206fe0df894a8397264434f890c812305f44cc84771239016e3788091077a016c31d82c4838705f44cc8471123906ee12e830c8073295c077803881eb07f42ee40098b3a259c48b800912ba00144b58177083a25844af85a317de256c4b6852f01ea165c4b140098b461694497895b0376) (ReplayFast.packedGroup 6 0x1dc42944173881e0cc40b942e985da0b4c13e832485c70d0c158805501961bb41af8cbd08c50b8625c8864816f02dc28a42b38c36008e50d8ad906b2037458b85a7066a036c011835683b70a6c15941a386220c942d481a30ce5046e0ed834102360fd20edcb6b03b50b4666b830a80df169c037427385a20d22122c3b70489019e139806685a30c6400a41bb8376018a162c6a506790ade14e8922854b036436481cd044a1cea111c03b103609e417d82a50d7a0b4435286d70a060c9418883b104450a96152888085670ce424f42a590360bec36282790a060c941888ad9054a0acc216810f14cd0ace17d827906220c945b581a30447088c22742a585f609e40ec8327021e068c227428f856a0c9212ec88b058a09da09fc68718f60972024c049064a04fc59f428d8536172a0eec23d051a2dbc0248325027e0772142c4670d46141c20784b316561fe43fb87f50fb21e7c514843509322c8c369828506560c8c1e78bca834318940d0428585c20b8c0d086d2847b190411e41f3825a069c15280ed092e07d43b3401f8aee15fc2b481f3003d03f61428a6301f907760ee800c81cf12dc64a80e683df0fcc1478473080a03c43128563107613342658a3f04ca07bc359428f880a289c586428594c6036211ec2b50b95053e11b814f056a0bdc1924039907228a428384b7007108ae14683248453103c23484b30c5610da037c47f00de0d6456c802306ea0ee41eb840682a3002451f833f0d62255a074c14f0e5901a625f80e900d210d2069c4b1156e0b4a03acadd02a1001603a800501a505466888284802f005c1af8425063d001611485d500ea1c4400286c704790016114822b00ea08f400281510aae18e40fb400580ea08f44f08241000a08a43888307051e1f2a11bc2b705d2018a114c22900ea1a3411e42298b2a08ac03a85d50fba08dc0a882f50c7208a2147c07507fa18dc057823d8b2a1f72115c075000a17542ca87dd0e2200c4172823d0456153c363422b8d7a100453c417d847a08ac3384005800a1f742ca834c81fb0a3c032400580ea0d3438882250c02001403e80d901be17541c6804b043e0acc1b5817d081e03f2159c091039905f616c82db0c32055a07ec76710ba1a143bf85e30bc204dc2ea835105720acc07e80eb0576040c403817d02ad0d461a8809102ad0d463b3885d06a10e363a4807486cb0a4c0a143518b76067a1a6c07501a70d441a58749012501d603a804b0b2a034a1a1c0550699034e0698157069608bc04940d380ea012c06f85d5000a01f41b28065001e0e3406985290ee206241908595069602fc049826301b230bc42e8bd50fb21c8a069c07501be001403e836500ca0e3402583430b2a01e412a81fd0b2a02fc06c82db0d92073434381430276304c42e885f10c21e5c42b8ae30722140c1af84630b32034c046827b07e606e432e439182762cac1c7c59901190e3609d85d50962131c04982cd0d890e1e0c4852886d3227402c436586860dc2147c28f00b10d0e03a82cf8b36012a002c0750096001404985950695001603a85d5068600120c8c36500c9001602586c5059a0b3c35e83450b12166c0c880170832100c002434380ea012c02c827500ca166c1b4433785fa0e1a054c41908fe0d0c0378771116209d40548061066d0e2e1fb854081c7141c071438986ee0c92034c0690fa90e1e17c806286ab09541aa40758baa15bc3ee807506a10de612a82d900ae15ea1b8c36502850db62d3814286d71b0435f82f90d790da614c814286cf16840a14365853201621adc4c90a590d5613e868886a71c1c506422394d2118c2d4835f04450b161928cdd009101561628649056201521a8c0df017e175c025434d8562281422b434b81be176405f433f853a0004494433d80762a72044c4750111005620c8014844311fc1104067887e019a07dc6a701f50cde24884fc866b124429a432d892213e2024c4ad00910c962528048862312a4024430d871a0122180c4df00910bfe271804885fb139c02442fb89c2012217cc4e500910bde28c804885db145c02442e989ba0122169c4db00910ade26c8048856b0e4402442ad8a4e012214dc39300910a361c58048829f053c024427d8842012213cc41b009100662658018837f1a9c0df42598cce0962138c69d05fd060e34e8182841b0b041064245848a102212dc5df18d906060f3890480cf09d403340fb881e03ea00fc01f0301008612d802084d712cc5ae426989e6223a129c58b028509362558048828b06ac013828901960d7c5a5814508c5090e26387ae800b0014156422f800a09c2014c005005108960028ad08273001409c4045800a011210fc00515550816002824c80bf001402f4203800a09a20d6c005035902b600280ac83cf001466f41cd800a345a0cac0051a1d05ee002886682ef00144624143800a24fa09dc005134904de002889481bf00144db40d9800a25a205fc0051379025e0028712812700144e1408d800a25ea045c005091d01f6002898a80cb00144aa4059800a249a025c005135d00f600285b68043037454b40198be2325417f87f7073a1502007c00502750026045807d158d001e2388435086e02fc14d4005807a001424084190b2e169418783bb0285001601e808d000a01642ce8703059a001c2d780210b060732003c5e5007a)) (q (ReplayFast.packedGroup 6 0x94009804b0042033c0ab800501be01e4350806700fa13ac23e83ed083203cc22482df01b20c8428185f511a1019e009821f01be00140258021019e055c03280bf0b4e023402c88e501c22004174880d06ee1ff2010c0cf002f166c00980bf0096055c010807901be04ec00b807d1a16014e2d3808c802f004c0258021043e06dc0ab80df0d4201e4002813b017e106402981e702f6169c0a2808d008604645868171104620840e38805101e08fc11d88d10b8a07841908377002e032c0b780da80a7004c0ab802101be169c20c8013009604ec05f808d0e8a140c283811a80430084009802f86e20192010c0c701f9004e067802f002626a4010805300ce263c09c8ce104c602d40c4822901d1019e02980670041014e01082cd005e004c4d489c1136604e46708263016a05c40af898f00d608a402989bb012a0b3465483370379057e131817119c20b344d480cd125611dc02989bb068207644f181fb040213b4083413f85f606f209cc01307c104760f68264810f0b3409f8a85037a1a2407a84f309ea0d7c0f884430389008646080138272004c0108263031203a409c815f004233840098263031e062405a808704aa00bc007811d034a2b041148d2c834b247c14f8936823b0b342fd832716de04741d9832c83270134177838502e71f2c03a4021804204c20afc0130b36019c098413980422efa033c275059a019c36240218b36004e01086830026057c1318ce1005e0614134813882bf09b4010c1730042030e490829f1271013e10e8c928043004c061804f04aa05cc300802f032606c40108afd050e00f450582d90f96128c1ef861b15b2057c4fd4193802605cc027826319c20b3401781930402041c1b081a508ca003c0bb8631067201ba0d2c013005e013c166826302e6064c10081cb05b2109406182550c0205c40298693067a268441c85031452118c11180a482e7030c009804f04c6338401781850273015c53580770356180416c836f06ba164c2d3861b02ee146c4fd40c38026013c13182cd005e09a404ac255012a1f2c0838add1925025604a84ed05a20bca027c2a9005e0a8c10b8139001e1a4c41c8a29107628b452f803b0c021aec23d8b13034e06943d3804f056e0a744358923018605ca027c03b12a2013c0b942b792360a744a442ab8a06141c13e845a8553248414e894e854700bc01d809f005e1a9409c8013035600bc20c85a7028a05dc34988391452088c16c85610076020c5a5861b1582046a145c2a3182509a60638012842f004c017803b018e027a09cc91f053a2532009c013177d005613e868903fa0a6c1af803d002e0dcc0e240138b4e00bc00a800f0d2620ec41c8a5f1452085c57b80fd0302140c283827d037a0bf417c81f11882004c1b78138842f085c07e801504a709f40de834f0d12091c0fe421781fa16e40178015001e1a4c10b84b10379085e41d8a2d10862b8c41c8a29001e00ec134881b0a0e18cc129821684d319b44c1425385161d1c38b895a848f09f414d8b0683b70d7c0e241a3924a11dc4d1414784f2076a00ac01501fa09a41108036828306042838140802b03f402181bd13c613d42798b3503e2110c2c7801482370bec0d1402f8e92051c017811b013a263a102c98908da25e20a3c749005e046c0a3805f007630ec23882a8828f00bc2d38202826312d4129411b81e600bc171805f01f901ee14a896c805f1d24012802f048e034c460402f80f6046c4a789ad1356091c384803b0d2620e45148c1305b20b5c5708561005e1a1c1af8be08237091c069c14704c501ee123811b040a14dc03d80d30d2620e4514883b101e00ec098840d081e0b4c18b825682631a4c41c8a291076203c0988257856e2542098c03b0c3a1a8460989fd05562f72069c693107228a441d880f0076261c69682f50a8a1ff46098b230792125409882dd04ad01ee349883b145a338413180b502e2014c4c380d30a462dac03d801305e50816123811b136a1594350898900760814136c26d12a508161788ce104c6103c05a8171040a1d7c40087d50af2034c2ea8522848f091c4b680fd0e120a543098942848f03f4123851b07b1091e08d82f1063a00ec5dc883b107228a418f840f05e21a8c01d82470aca259414b8922848f28b452f82cd0f46091c67d826f096205c44e78522863f261c3198c12863b259c07e8709052a184c49e42f185a60bc218bcb230ffa140c1c442f59072261c57f894882371d2407982f4820b11f41f6841909d6148c13180cd02c60412079c47d083214c41f684eb01e61ed43e5800d03662bf408d826914360c5c5b5878e82371ed43e5847d083214c400681b315fa13ac22483ed0e12046c35f42f58e920b8e13980fc85bf1ed423e841915b20b7a139c47d083213ac2918163089204d413942b19202171a140c0fd04270a041714073842601ca02ac05505622e1a0e7c63f16da166c2e68169039e166418e889905e9049609284f10729085e283840f0d4620e407782168633167c046431192ba11a44b0417f90862b8c41d8a2d096611a4135838a82e7203c52f8af317e61ff20afc60d10b9013e4a8804f1299030e061817302fe040a061c40f097e030a07fc15f01fe190c018430b86b2164a07fc15f01fe120a0afc359162e16cc212803102bd0c1e13e815e845b1a1c11642f583fa) (ReplayFast.packedGroup 6 0x20e452f8a3f00020014514811701d634bc4a984cb01d20834609413f8c3602ba09cc27d045504ce25a8190801300240f94069801201a201cc009007100160028150824b00240f7401980120062091c0051a35031600480c4823f00241134029800a00a208dc0090485020e0048082823300142aa40b1801202c208ac00517c504160048b748203001467640fb80121842079c005026503be0028cc881db001464640eb801233d2074c0090d7503960028b6281c3002456b40d38012081a067c0090eb102ee0048a548167002455c40af801227ea04cc0090931025e0028096812b00144b54093800a024a048c00512ad021e0028928810b00144c6407b80120ae2035c00913f9019e00485c680b700144a040538be6070a027c51f15b100560028009002a012c0498017017e179c03e806500a604ec26386b1109e1f6402783690471014e01a804f800a00540258093002e02fc2f38065009e014c427880500b5014e002801501fa012c0498017017e179c032804f109e2124402819500ce19fc029857680cf0024124875f018e087a02dc04b0cea1e6c2bb814300a7169c056404f800a34ec0494015856e0aa400b8015009e016c000883b00a623b202dc005002e005434a804f800a00244ab894d12a6131c2348562802b0adc01a8005009e016c00a89b112ea26cc236816d1549005602d804f01fa0e8c06382030029016e02780538b4e0e8a027c009000a005c4ab894f12b2254c2f3804f128e11b4552832f0ac620ec26784d114be28fc3c3801f036e02ca027c01712a6253c02784711229013e002800912ae158c25e8020808b01942d38370804b133c0f2400380761a4c001883a802f005c02c806505320d9a010c2ed060d005e2d08130802b002c2df829d124624642b289d313e61a4a005c0050d29002600480058016009400a8021039a09541318387002a002c0128021039a09541fc80450016009400a8021039a005c1318379059a013c04a8025001600ec025801500420734131817102ae19d40028079162a044a027c00b007604ec01280150042055c0e6850706a901160058025002a008406981cc804b005412580670029004e14980d88017004c3a4800a8027002c00a8013020a09ca009c013004a002c3848015024a00840ab807905e2037c353821f000a012c09b807d081e013c11282a50ebe1d9c2a582b10a22143c3ea8811065207540e981bf00be011425f80bb086d013e005801505e2004c03e840f004a0084384812502ae01e410f80df000a012c09b826302e215e458a880100b2203402f8114804b002c1f780148027002c00a8013002e2efc012804f02a6148a027c2cd00b60324172803103ed009602d80c90f9618dc0574015802a019400b8370802b005c098400b801620cc0098059001620cc009802501b2005c1b2400b809e0b34012801700d603640a1813b00fa002c03d8157002a02142fd8327017e12c4029833702f2063c190811f03fa0a3419d861b011a067c1f9846701a2217443082d502461f643de8ae3087a303c59585490202077a029c04f0016005403d806b010a02fc0ab807d0276009406c8285071d0056035804f001601ec0ab813b004a036400280df002a014c05f8c2f10be215c60c838e80f70b345a18020802b01ac03e840f027612cc30080df002e050c01280d9026e055c283807b017e050400a875110b6218c07680eb0ad615b43cf849901ca0df40ce804480f7165400540158d4212cc28387950ed62c8a005c06b00fa04ec00b8143004a036409b804f0096002c04280bf045e055c03d8017002901ee35284b3081e141c3a8874710b6217c3cf885711f2126c07680eb03ea08cc0d081c90cae08d40f5400b819e01ac10f80df000a012c03e813b002e050c01280d9026e055c350800b017e01e403d822505b614946178d4107d60fc442e885b162a1d641278175013101ee03586a100fa04ec012840f0a0e0a92005c6a100d601f409d80170286009406c813700a612cc2078507044a0a943b3875d0c52189c3f380fb11f2039424c849b06fe03b407580450016066c0b0406b802602440358595002501ae012804f00260944029864f002e01ac49c8937128624ec49789330a0e1594207875080d701ec14a86a312c22594188896312ba141c259840f166e2b0451880ef0c4e086c3e7817e809f01ac117804e80d7004c048804e80b7098c1668707002e2bf4181824109fd0096012805b0496009402d8067802e09641a9405b804a016c027c017013d0096027802504c606241414025802608bc012404f819e004c025801702ae0094166826302e2019c03c800501be087c58a8b4905b2072c0278afc80cf009400b8263059a0252012c013002e0652010c013045d005e2d0859b004200ec0258675017e009409d80cf002e07340ab8263018e169c03c8171000a04640464025804200ec02586770cea033c0e680c70b4e03cc0128005011a01f402c819900c9014e383836b0c1221b419b8ab2804316842cd8053002601ac06f8067027600841178157010e169c02580bf0e8a0232043c13b0a0e04fa029c01300d6001410f822f00ce04ec05f804b02ae01e403e853b00a501ae010806b018e021a035c5a70026031c06c807d00ce04ec010822f02ae02fc046828504a5019e01080258e12184a010c59b0042))) (q (q (ReplayFast.packedGroup 6 0x422049c003003e02140258031157e040a042c003026d007e0018092802f106423e8085002d0016002801e80031dc4000409d845a000204ac25f000102461638000811f2ce4000408781420002042c1670001017e02f8000806700cc000407780ee000203fcb35000101d6426800080e3321c00040658f8a000202ec0e50001016e631800080af30fc000404d97820002024c0cd000100ee12a8000803b09bc000400d84ee0002005c18f0001000e000800300161b7c5df400b8b36000400182390016021c0068127097a2a0c2d0813d00be04a2006c59b00162a0c00185a1027a021c11c8647006a05dc0a084b70251002e0008071000700040068bbf000606b401d825500161f1402d80750266166421283610a3a118c3498c6301b600740c7830d046e029c126403b80ea00345df8cad0006002c04b81a5001e04cc02e836105b21664162808b055500562fe80a880070004005800d00ea0054656805b0186017c01b80750d2620ec51f8a2d1072027c58c8abf142a179c0014037804200f2014c0a9056a00a4091810100fe053a014c641056a07fa00ac075001a002c01d802900b62efc0d2800f0d2620ec41c80d1147e203c51480e30152175404e8b3d053e24ca005c001001a2efc12a8bc100160b1c0308015002f10640904015801600346568001034a2efc12a8bc1058e016c00b81770d2600540484017809a005a005c00d177e01d400580278f6a04ca005cbbf195a016c0d2800b02ee06940618bbf00b632b401d800b0346041c2f382b30305006e0408641017900360008075007606dc00d8537001a009c1f08087024e04f402f859b15061a4c01b85e7025220ec420883906c6012426884cf14be215c51482c1022e11ec13281090cae03c43e88623007d00de002813d024e021c54186930bce04a441d804909a2133c52f801f065e02540fc4027801a006c03a8027000f000420c847d000e2e5c27482c91a72076c0504027801a006c0008125026a13a401b400d800201d42cd806500be169c349883b14be00340428119023e03ba006c00100ca017c2d38693107228a441d8a5f0002015c16c8255004e166c06380a5027e0032032c00100ee1ed400d40498d262904619401b8b36006a01cc0010066032401b81f105fe012200dc0af00ea00a40db85a702ee021c0a08a830d2620ec41c8a5f147e28a400d803900ca049c263812902790196000803301d100e652b803b00720a5c032401b80ea00a4575803b01da060408b82bd157e2c4c285808f003502be00080750052095402b802705b2169c0bb8693107228a4057861b014b32bc2514095852e256a03ac0750b422efa043c095052e021a03ac075005f000412a802f0b4204cc31b83610a3a165458b8425014901d62d08cad0b4201d402d4133800209540b94075800216840a2805f034a167c0458693002a01d416c8caf05560b1203ac00104aa01d457e8a39026606c406d41458b3e05dc2d08595034a016c0058cac80b7016c14f808680171a4c00580158076295c01c8015053e21ba0a0c39712c104ce13e82ad16f104c60008d110f9104961108000820f000412a800f002e2f046438bad00c6080408382ad107d047e063803c81fb09e4022408f8206078c10d8b48803b000441d8a3f145a027c25e840f184e007415d808f167202d460f8219040903e60e7800081a320ec516809f142a0342055c00108fa02aa041c63f010503de0008239012e09e412a8041058e0c040c9844e81eb06b400040a5814a03ce0008255050e28e423182e714e5006e2df89ab136a25dc09289a0801b03dc46a40078002106423e816700361ed42248043048a083c00681a9197d000e00380028107000420c8a850e5a173407a81691695012600081fd0536020c165804881d30004054827d01921a2464380a106be091c04184410389038e06280eb18ce03cc37d828b18110376187800081a3295c01d8029002a08644d140cb800209e40a387a4819309e4030830103b902a60008255047a05ca011ca1b01fe03740688022801709e4005409f90fe263c10c8988813b247c59e891a812309f4022408f80022ce405a809d183d020e000829b04b901fe03f82f715f20932032c96110ee005202ec00104aa0104163806115fa28e406e8c630636063418440418002095402e82cb170a33dc020404d800203e41df80a8808b1cb4000403189a20b0c332400788e200ec20784bd183e047c05c8006805f1c44000841908fa059c298802f0f960b9428e87e116661b0c2748187175900be00080c9083211f40b38afd060a01840b186c302fa00c200dc001031606145cb81ba802f0c044474015896e038a005c00104aa1cc4464804d19a900161308001803600d4002802f002e00140ab80fd00360194049801508fa10643da85310f9601d400680cb03660d7c144800108b6002c42d80828037001400d802f8b3600ba00dc281000a055c0498017017e012c2f3813b01fa019400d808d07e604cc0a180c700f20afc082401b800a0112005c1b3009602fc049801b1a76050c42780c7047631d44028cd301bd001607e8131000a166c0d5801508fa1ed420c85310f9600342b0808f04760d7c63a8b1b032e0abc2a98302800b00140058090800b03f4109803b013e005c014803b01fa169c063859b02ee095c07686931076) (ReplayFast.packedGroup 6 0x7a2007c0030012003c009c0350275003e000800d003e01a40038003001e01f402584bd018a213c40288e5011a1f64207805900be307c1ad80b902d60db2008c0010012000c034801f001a087c0258011009e0c8409d84b701c1003e00080090006001c00f8069000a0034042800f10a62b8c4288857109e2014310861f043e012c62f88d10642004402c808d006a2c2c09d817707e6022458282e1023900460048013009e01ba007c00300d2007c006804b002204ec01a8008801b08e4004400b8d92002600080130006001400f815700f2002406c81cd0016003403e84bd02c9003600f8005002600040018009039a055c03c800b030602ac09d400b80260004001801f00d200140038085001600240e680d902ae01e41128c2f05b6217442d885f094e1e5c51f885704622e54161800d00fa027c06784cf036a04343e1859b0286003c0468af102aa2b241f48381034e1de42b681af01ae06e413d400f803e00140018001002600240e6815700f2036416d84a7001a01f42638021027500360098001003e000c003808500d200140ab80790012036416d8c2f10b628fc5ca82c30462217c42b81cd094e002c2158599011a30640158af08017000400f8085000a01a400180070026087c0258009039a03640ab8079185e0b6c42d82a7094e350451f8315074203ac55f82c300a21f341c083c515e1002600480dd00ca0112004c0010006001c0428013000a007c0348009043e012c0ab8079026603741e1807d081e12f458c884f10a221244028813042a23940338cb70a22141c0e981d106f60a840ac82c30fa600fc08240098012003401d827d02660ab41b080f308b6019402d859901b6002c045830d046e0934534810f0222023a006c013000200ec026809100c20d1400b813301ee02040d88094801300240008003000a004c00f8069000e021403e821f0096055c03c827d02660ab41b0845b001a023404580ad11ca0094070880113de297c268880d10a220840338037157e2b240e981b704c900360008003002602140348007003e09f409982ad00b20d8422d84650096055c03c8021027607a462b84c710961e12004c0010006004c0348007003e012c01d815700f2009c099813b055a2b6404683f30eea01d441040078002000c06f40058002007c0098003069500060348003000e00042cc808d04fe04ec1f9863f0472084c00285d50bfa17fc2c180f50012140c5c382eb00ba015a004c0e7003d00160038001000a020c07c40018006000406c8003000a00bc0a140018002009c01d800702660194040851d084a03cc036858500b50006009800302ae025c00480130006007c034808d0276001c0208091002a12dc283800100fa003c207820b005a1fe415d87d913e2023a000c00701222b2c1a280010266018400d40098b32001e006800904fe01a400f80130006002402585e7047204ec0028055000e01f4207863f06b20c2c148816906ee17341388123076a140c0318551170e0824175862d0039001e0048055000d0026004800d8026001401e400980d2000c042801f02ae003403e804b0bce008c58c88490f0228a442780050286006406c81cd044a0b6c0148747033e055405d80090c3612741858377190900660018069010a007c03e804b0bce2c6442787d9100a12f42078005028603fc09d800f00b2141c199810b0032052c04d80b9065219d40234023801a000c00281430042014c009827d015204cc08a82ad051d00360018013000a00340a1811f00a500360658023000f10640928688800b166c00f80690006012c002800700fa169c046811b04fe04ea003c005000e147c1fc847d0139001e001801f00d200142d3808d009608e436480990b7204ec00883f3068e12dc428885300b205dc42b8ae30a922c14060814900e500162cd8003003e0014025800700fa103c25e8069003e000c03e85a7011a017c05940078026000c002804b02ae003406c85a70052001c09d402980d2007c1338010801b004c2d3811e800b000c2d38157005203640e68225006601f4056800d0006007c16d804b013206dc253819f099e134442e885b100a28fc0028786801b000c034801f011a012c03e811b027602b404c86250c460bb402c8203006220143ec8c390aee05c433f80b3087212c405a813900e20032018c00300d2007c04282db009602640db85b90f42213c42e80b1012600c455f878702b61d1c3bb800501aa04b4400807b0f2605740eb403384f200cc01c8043019201240438063051a163403f402980d2007c00185a7011a012c07e807d023604ec009802900ed0266034801f0006179c167406d81b604c421281c080d3004c00180be808b109402240138b2a000c2d081430026014e06c802f85260162009c01f0006014c009807d014212f4434884f0632000c3ec80a10096004c03e826b005e04ea029c003003e0214009859f015a02342d081430426055c02585f10be6177c03e80a1097a103c327802f026604ec1e1826b0a0e119c3ea87db145a1f6403480d314521e043df87f700a6078c3e18817022602642a1876300da0e0c0a683130ec102860018059014203642d08364814300bc001801f0472055c025801300fa04ec263859f011a02b4233825b01be02a42ea8aed1679004e2d080dd000601640098142813f007c04284cf09a2)) (q (ReplayFast.packedGroup 2 0xc0068009001e0004046800b868e004a000c001003e00340348005000e002c00480850006012c008807d097a0314427880518be003c4288857159207b4409806b0422087c070832901f60e9442a8849081e0d8c10a83d303aa005409d803f016e1f44097812b044a028a00ac007003e0214034800d0a12) (ReplayFast.packedGroup 1 0x340048003000a007c034800f011a002c0048003000e0034034801f0c42187c007808d0002166c0a180350276022402c400f8b320006002801f00d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476895 : (runProg 6 (evenMask 217) (s2476895,get4 s2476895 0) p2476895).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h28 h29 h52 h58 h64 h76 h96 h107 h113 h115 h116 h122 h125
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u93 := (R u29 Z1428 29)
  have u32 := (R u96 Z1587 96)
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u115 (R u107 Z3039 107) 115) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476895 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3775,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1095 70),Z2051,Z2787⟩,⟨⟨(R u71 Z313 71),Z3918,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1365,(R u107 Z2252 107),(R u57 Z2927 57)⟩,⟨⟨(R u6 Z644 6),Z4006,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u96 (R Z1634 u92 92) 96),Z2381,Z3302⟩,⟨⟨Z866,Z4114,Z866,Z866⟩,(R Z1874 u5 5),(R u116 Z2579 116),Z3534⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3827,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u71 Z1146 71),(R u121 (R u107 Z2102 107) 121),Z2810⟩,⟨⟨(R u1 Z386 1),Z3942,(R u1 Z386 1),(R u1 Z386 1)⟩,(R (R u28 Z1400 28) u32 32),Z2304,(R u57 Z3116 57)⟩,⟨⟨Z682,(R Z4025 u76 76),Z682,Z682⟩,Z1693,(R u107 Z2415 107),Z3328⟩,⟨⟨(R Z923 u51 51),Z4142,(R Z923 u51 51),(R Z923 u51 51)⟩,(R u6 Z1914 6),(R u116 (R u115 Z2680 115) 116),Z3593⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3862,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u96 Z1204 96),Z2154,(R u115 Z2844 115)⟩,⟨⟨Z437,Z3964,Z437,Z437⟩,(R u29 Z1490 29),Z2337,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u71 Z729 71),Z4046,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1730,(R Z2456 u64 64),Z3385⟩,⟨⟨(R u28 Z965 28),Z4164,(R u28 Z965 28),(R u28 Z965 28)⟩,Z1952,Z2712,Z3658⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3885,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1269,(R (R u107 Z2221 107) u123 123),Z2888⟩,⟨⟨(R u28 Z539 28),Z3982,(R u28 Z539 28),(R u28 Z539 28)⟩,Z1552,Z2361,Z3247⟩,⟨⟨Z814,Z4069,Z814,Z814⟩,(R u115 (R u107 Z1789 107) 115),Z2486,Z3469⟩,⟨(R (R Z1054 u69 69) u93 93),(R u71 Z2003 71),Z2759,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3782,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u70 Z1102 70),Z2061,Z2794⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3925,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1373 u92 92) u123 123),Z2260,(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u6 Z651 6),Z4010,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u96 (R Z1638 u92 92) 96),Z2386,(R u96 Z3306 96)⟩,⟨⟨Z880,Z4119,Z880,Z880⟩,Z1881,(R (R Z2592 u113 113) u122 122),Z3550⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3831,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1153 71),(R u121 Z2109 121),Z2821⟩,⟨⟨(R u65 Z402 65),Z3946,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u29 Z1434 29),(R Z2325 u125 125),(R u57 (R u29 Z3123 29) 57)⟩,⟨⟨(R u7 Z695 7),(R Z4030 u76 76),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1701,(R u107 Z2420 107),Z3337⟩,⟨⟨(R u115 Z931 115),Z4146,(R u115 Z931 115),(R u115 Z931 115)⟩,(R u6 Z1921 6),(R u116 Z2684 116),Z3632⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3873,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u57 (R u29 Z1223 29) 57),(R Z2164 u122 122),(R u115 Z2849 115)⟩,⟨⟨Z453,Z3970,Z453,Z453⟩,(R u96 Z1518 96),Z2342,Z3211⟩,⟨⟨Z746,Z4052,Z746,Z746⟩,Z1742,(R Z2461 u64 64),Z3410⟩,⟨Z1004,(R u7 Z1967 7),Z2725,Z3666⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3902,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1303,Z2235,(R u116 Z2898 116)⟩,⟨⟨(R u29 Z590 29),Z3986,(R u29 Z590 29),(R u29 Z590 29)⟩,(R u96 Z1567 96),Z2366,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u65 Z830 65),Z4074,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1824 u52 52),(R u57 Z2497 57),Z3481⟩,⟨(R u6 Z1063 6),Z2017,Z2765,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3805,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u7 Z1113 7),(R u57 Z2072 57),Z2801⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3931,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u28 Z1379 28),Z2276,Z3052⟩,⟨⟨(R u70 Z667 70),Z4014,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u1 Z1650 1),Z2398,(R u96 Z3310 96)⟩,⟨⟨Z892,Z4132,Z892,Z892⟩,Z1892,(R u115 Z2639 115),Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3839,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1164,Z2124,Z2835⟩,⟨⟨(R u65 Z411 65),Z3950,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u29 Z1445 29),Z2329,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u7 Z706 7),Z4036,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1710,(R u107 Z2425 107),Z3372⟩,⟨⟨(R u115 Z939 115),Z4151,(R u115 Z939 115),(R u115 Z939 115)⟩,(R u70 Z1938 70),(R u116 Z2689 116),Z3642⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3877,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u57 (R u29 Z1234 29) 57),(R u107 Z2200 107),Z2862⟩,⟨⟨(R Z469 u76 76),Z3974,(R Z469 u76 76),(R Z469 u76 76)⟩,(R u96 Z1523 96),Z2348,Z3231⟩,⟨⟨(R u96 Z775 96),Z4058,(R u96 Z775 96),(R u96 Z775 96)⟩,Z1746,Z2467,Z3425⟩,⟨(R u29 Z1013 29),(R u7 Z1977 7),(R (R Z2751 u113 113) u125 125),Z3690⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3906,(R u71 Z301 71),(R u71 Z301 71)⟩,(R (R Z1318 u92 92) u122 122),Z2239,Z2909⟩,⟨⟨Z613,Z3994,Z613,Z613⟩,Z1579,Z2371,Z3292⟩,⟨⟨Z845,Z4104,Z845,Z845⟩,(R u116 Z1837 116),Z2547,Z3501⟩,⟨(R u6 Z1073 6),Z2025,Z2770,Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3823,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1130 7),(R u121 (R u107 Z2093 107) 121),Z2805⟩,⟨⟨(R u1 Z373 1),Z3936,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u28 Z1389 28),Z2297,(R u57 Z3106 57)⟩,⟨⟨(R u70 Z674 70),(R Z4020 u76 76),(R u70 Z674 70),(R u70 Z674 70)⟩,(R u65 Z1670 65),Z2410,Z3319⟩,⟨⟨Z898,Z4137,Z898,Z898⟩,(R Z1902 u69 69),(R u116 (R u115 Z2676 115) 116),Z3581⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3858,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u96 Z1191 96),(R Z2141 u58 58),(R u115 Z2839 115)⟩,⟨⟨Z425,Z3958,Z425,Z425⟩,(R u29 Z1454 29),Z2333,Z3198⟩,⟨⟨(R u71 Z721 71),Z4041,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1721,Z2436,Z3378⟩,⟨⟨(R u28 Z956 28),Z4160,(R u28 Z956 28),(R u28 Z956 28)⟩,(R u70 Z1946 70),Z2700,Z3652⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3881,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u121 Z1252 121),(R u107 Z2214 107),(R Z2882 u52 52)⟩,⟨⟨(R Z500 u43 43),Z3978,(R Z500 u43 43),(R Z500 u43 43)⟩,Z1534,Z2357,(R Z3235 u64 64)⟩,⟨⟨(R u1 Z798 1),Z4062,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u115 (R u107 Z1780 107) 115),Z2482,Z3445⟩,⟨Z1034,(R u71 Z1997 71),Z2755,Z3710⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3910,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1322,Z2243,(R u57 Z2922 57)⟩,⟨⟨(R u6 Z635 6),Z4000,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u96 Z1622 96),Z2377,(R u96 Z3297 96)⟩,⟨⟨Z856,Z4109,Z856,Z856⟩,Z1858,(R (R Z2563 u52 52) u58 58),Z3519⟩,⟨Z1079,Z2035,Z2782,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3776,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1097 70),Z2054,Z2788⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3921,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R Z1370 u92 92) u123 123),(R u107 Z2254 107),(R u57 Z2928 57)⟩,⟨⟨(R u6 Z647 6),Z4007,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u96 (R Z1635 u92 92) 96),Z2382,(R u96 Z3303 96)⟩,⟨⟨Z868,Z4115,Z868,Z868⟩,(R Z1875 u5 5),(R u116 Z2580 116),Z3543⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3828,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1148 71),(R u121 (R u107 Z2104 107) 121),Z2814⟩,⟨⟨Z391,(R Z3943 u76 76),Z391,Z391⟩,(R u29 Z1430 29),Z2311,(R u57 Z3117 57)⟩,⟨⟨Z686,(R Z4027 u76 76),Z686,Z686⟩,Z1695,Z2416,Z3331⟩,⟨⟨(R Z924 u51 51),Z4143,(R Z924 u51 51),(R Z924 u51 51)⟩,(R u6 Z1915 6),(R u116 (R u115 Z2681 115) 116),Z3596⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3863,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u96 Z1207 96),Z2156,(R u115 Z2845 115)⟩,⟨⟨Z440,Z3965,Z440,Z440⟩,(R u29 Z1491 29),Z2339,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u71 Z730 71),Z4047,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1733,(R Z2458 u64 64),Z3386⟩,⟨⟨(R Z974 u52 52),Z4165,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1958,Z2713,Z3661⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3886,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1275,(R (R u107 Z2222 107) u123 123),Z2889⟩,⟨⟨Z549,Z3983,Z549,Z549⟩,Z1553,Z2362,Z3257⟩,⟨⟨(R u65 Z821 65),Z4070,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1799,Z2487,Z3470⟩,⟨(R (R Z1056 u69 69) u93 93),(R u71 Z2004 71),Z2760,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3783,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u70 Z1103 70),Z2063,Z2796⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3926,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1374 u123 123),Z2261,(R u57 Z3000 57)⟩,⟨⟨Z656,Z4011,Z656,Z656⟩,(R u96 (R Z1639 u92 92) 96),Z2390,Z3307⟩,⟨⟨Z882,Z4120,Z882,Z882⟩,Z1886,(R u116 (R u115 Z2626 115) 116),Z3564⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3833,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1155 71),Z2117,(R Z2829 u51 51)⟩,⟨⟨(R u65 Z403 65),Z3947,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u29 Z1439 29),(R Z2326 u125 125),(R u57 (R u29 Z3124 29) 57)⟩,⟨⟨(R u7 Z700 7),(R Z4031 u76 76),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1704,(R u107 Z2421 107),Z3339⟩,⟨⟨(R u115 Z933 115),Z4148,(R u115 Z933 115),(R u115 Z933 115)⟩,(R u6 Z1923 6),(R u116 Z2686 116),Z3633⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3874,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u57 Z1225 57),(R Z2166 u122 122),(R u115 Z2850 115)⟩,⟨⟨Z457,Z3971,Z457,Z457⟩,(R u96 Z1519 96),Z2343,Z3228⟩,⟨⟨Z752,Z4054,Z752,Z752⟩,Z1743,Z2462,Z3412⟩,⟨(R u29 Z1006 29),(R u7 Z1968 7),(R (R Z2747 u113 113) u125 125),Z3668⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z3903 u76 76),(R u7 Z295 7),(R u7 Z295 7)⟩,Z1312,Z2236,Z2901⟩,⟨⟨(R u29 Z596 29),Z3991,(R u29 Z596 29),(R u29 Z596 29)⟩,(R u96 Z1569 96),Z2367,(R Z3262 u123 123)⟩,⟨⟨(R u65 Z832 65),Z4075,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1825 u52 52),(R u57 Z2505 57),Z3483⟩,⟨(R u6 Z1067 6),Z2019,Z2766,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3806,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1120 7),(R u57 Z2074 57),Z2802⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3932,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u28 Z1383 28),Z2283,(R (R (R Z3073 u52 52) u58 58) u64 64)⟩,⟨⟨(R u70 Z668 70),(R Z4015 u76 76),(R u70 Z668 70),(R u70 Z668 70)⟩,(R u1 Z1653 1),(R Z2404 u43 43),Z3311⟩,⟨⟨Z894,Z4133,Z894,Z894⟩,Z1895,(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3572⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3840,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1170,Z2126,Z2836⟩,⟨⟨Z417,Z3955,Z417,Z417⟩,(R u29 Z1450 29),Z2330,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u71 Z714 71),Z4037,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1715,(R u107 Z2427 107),Z3373⟩,⟨⟨(R u115 Z942 115),Z4152,(R u115 Z942 115),(R u115 Z942 115)⟩,(R u70 Z1940 70),(R u116 Z2690 116),Z3644⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3878,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u57 (R u29 Z1235 29) 57),(R u107 Z2201 107),Z2869⟩,⟨⟨Z474,Z3975,Z474,Z474⟩,Z1525,Z2351,(R Z3232 u64 64)⟩,⟨⟨(R u96 Z781 96),Z4059,(R u96 Z781 96),(R u96 Z781 96)⟩,(R (R Z1772 u43 43) u51 51),Z2471,Z3434⟩,⟨(R u29 Z1019 29),(R u7 Z1978 7),(R (R Z2752 u113 113) u125 125),Z3696⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3907,(R u71 Z302 71),(R u71 Z302 71)⟩,(R (R Z1319 u92 92) u122 122),Z2240,(R u57 Z2919 57)⟩,⟨⟨Z619,Z3997,Z619,Z619⟩,(R Z1586 u93 93),Z2372,Z3293⟩,⟨⟨Z847,Z4105,Z847,Z847⟩,(R u116 Z1839 116),Z2548,Z3509⟩,⟨(R u6 Z1074 6),Z2028,Z2771,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3824,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1132,(R u121 Z2096 121),Z2806⟩,⟨⟨(R u1 Z376 1),Z3937,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u28 Z1390 28),Z2299,(R u57 Z3110 57)⟩,⟨⟨(R u70 Z676 70),(R Z4021 u76 76),(R u70 Z676 70),(R u70 Z676 70)⟩,(R u65 Z1673 65),Z2411,Z3320⟩,⟨⟨Z900,Z4138,Z900,Z900⟩,Z1905,(R u116 (R u115 Z2677 115) 116),Z3583⟩⟩,⟨⟨⟨Z141,Z3859,Z141,Z141⟩,(R u96 Z1194 96),(R Z2142 u58 58),Z2840⟩,⟨⟨Z428,Z3961,Z428,Z428⟩,Z1481,Z2334,Z3200⟩,⟨⟨(R u71 Z723 71),Z4043,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1722,Z2437,Z3380⟩,⟨⟨(R u28 Z959 28),Z4161,(R u28 Z959 28),(R u28 Z959 28)⟩,(R u70 Z1949 70),Z2704,Z3653⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3882,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u121 Z1257 121),(R (R u107 Z2217 107) u123 123),(R Z2883 u64 64)⟩,⟨⟨(R u107 Z516 107),(R Z3979 u76 76),(R u107 Z516 107),(R u107 Z516 107)⟩,(R u29 Z1547 29),Z2358,(R Z3236 u64 64)⟩,⟨⟨(R u1 Z802 1),Z4065,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u107 Z1783 107),Z2483,Z3446⟩,⟨Z1037,(R u71 Z1999 71),Z2756,Z3712⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3915,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1348,(R Z2247 u43 43),(R u57 Z2923 57)⟩,⟨⟨(R u6 Z638 6),Z4001,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u96 Z1623 96),Z2378,Z3298⟩,⟨⟨Z858,Z4110,Z858,Z858⟩,Z1860,(R (R Z2565 u52 52) u58 58),Z3521⟩,⟨(R u70 Z1089 70),Z2042,Z2784,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3778,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1099 70),Z2059,Z2790⟩,⟨⟨Z315,Z3922,Z315,Z315⟩,(R (R Z1371 u92 92) u123 123),(R u107 Z2255 107),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u6 Z648 6),Z4008,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u96 (R Z1636 u92 92) 96),Z2384,Z3304⟩,⟨⟨Z873,Z4116,Z873,Z873⟩,Z1879,(R u116 Z2583 116),Z3545⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3829,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1150 71),(R u121 (R u107 Z2106 107) 121),Z2815⟩,⟨⟨(R u65 Z396 65),(R Z3944 u76 76),(R u65 Z396 65),(R u65 Z396 65)⟩,(R u29 Z1431 29),(R Z2323 u125 125),(R u57 (R u29 Z3118 29) 57)⟩,⟨⟨(R u7 Z688 7),(R Z4028 u76 76),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1696,Z2418,Z3333⟩,⟨⟨Z926,Z4144,Z926,Z926⟩,(R u6 Z1918 6),(R u116 (R u115 Z2682 115) 116),Z3613⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3866,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1212,Z2158,Z2846⟩,⟨⟨Z442,Z3966,Z442,Z442⟩,Z1499,Z2340,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u71 Z732 71),Z4048,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1736,(R Z2459 u64 64),Z3388⟩,⟨⟨(R u116 Z990 116),Z4166,(R u116 Z990 116),(R u116 Z990 116)⟩,(R u7 Z1962 7),Z2721,Z3663⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3898,(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1294 u58 58),Z2223,(R u116 Z2890 116)⟩,⟨⟨Z580,Z3984,Z580,Z580⟩,(R u96 Z1565 96),Z2363,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u65 Z824 65),Z4072,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1812,(R u57 Z2493 57),Z3472⟩,⟨Z1057,Z2011,Z2761,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3801,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1105,Z2064,Z2797⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3929,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u28 Z1377 28),Z2263,(R u57 Z3003 57)⟩,⟨⟨(R u70 Z661 70),Z4012,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u1 Z1644 1),Z2392,(R u96 Z3308 96)⟩,⟨⟨Z886,Z4121,Z886,Z886⟩,Z1889,(R u116 (R u115 Z2627 115) 116),Z3566⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3835,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1156 71),Z2121,(R Z2832 u51 51)⟩,⟨⟨(R u65 Z405 65),Z3948,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u29 Z1440 29),(R Z2327 u125 125),Z3158⟩,⟨⟨(R u7 Z701 7),Z4032,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1705,Z2422,Z3341⟩,⟨⟨Z935,Z4149,Z935,Z935⟩,(R u6 Z1924 6),(R u116 Z2687 116),Z3635⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3875,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u57 (R u29 Z1229 29) 57),(R Z2167 u122 122),Z2856⟩,⟨⟨Z466,Z3972,Z466,Z466⟩,(R u96 Z1520 96),Z2345,Z3229⟩,⟨⟨(R Z760 u32 32),Z4055,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1744,Z2464,Z3415⟩,⟨Z1008,(R u7 Z1971 7),(R (R Z2748 u113 113) u125 125),Z3670⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z3904 u76 76),(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1316 u92 92),Z2237,(R u116 Z2903 116)⟩,⟨⟨(R u29 Z599 29),Z3992,(R u29 Z599 29),(R u29 Z599 29)⟩,(R u96 Z1570 96),Z2368,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u65 Z835 65),Z4076,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1826,(R u57 Z2506 57),Z3491⟩,⟨(R u6 Z1069 6),Z2022,Z2767,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3817,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1124 7),(R u57 Z2081 57),Z2803⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3933,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u28 Z1384 28),Z2287,(R u116 Z3095 116)⟩,⟨⟨(R u70 Z670 70),(R Z4016 u76 76),(R u70 Z670 70),(R u70 Z670 70)⟩,(R u1 Z1658 1),(R Z2407 u43 43),Z3317⟩,⟨⟨Z895,Z4135,Z895,Z895⟩,(R Z1900 u69 69),(R u116 (R u115 Z2674 115) 116),Z3574⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3841,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1176,(R Z2138 u58 58),(R u115 Z2837 115)⟩,⟨⟨Z421,Z3956,Z421,Z421⟩,(R u29 Z1451 29),Z2331,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u71 Z717 71),Z4039,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1716,Z2432,Z3375⟩,⟨⟨Z945,Z4158,Z945,Z945⟩,(R u70 Z1941 70),(R u116 Z2691 116),Z3645⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3879,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u121 Z1246 121),(R u107 Z2205 107),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z480,Z3976,Z480,Z480⟩,Z1526,Z2354,(R Z3233 u64 64)⟩,⟨⟨(R Z787 u76 76),Z4060,(R Z787 u76 76),(R Z787 u76 76)⟩,(R u107 Z1774 107),Z2473,Z3441⟩,⟨(R u29 Z1022 29),(R u71 Z1991 71),Z2753,Z3707⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3908,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1320 u122 122),Z2241,(R u57 Z2920 57)⟩,⟨⟨(R (R Z627 u69 69) u93 93),Z3998,(R (R Z627 u69 69) u93 93),(R (R Z627 u69 69) u93 93)⟩,(R u96 Z1616 96),Z2374,(R u96 Z3294 96)⟩,⟨⟨Z849,Z4106,Z849,Z849⟩,Z1847,Z2551,Z3510⟩,⟨(R u6 Z1076 6),Z2033,Z2776,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3825,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u71 Z1142 71),(R u121 Z2098 121),Z2808⟩,⟨⟨(R u1 Z377 1),Z3938,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u28 Z1391 28),Z2301,(R u57 Z3111 57)⟩,⟨⟨(R u70 Z677 70),(R Z4023 u76 76),(R u70 Z677 70),(R u70 Z677 70)⟩,(R u65 Z1679 65),(R u107 Z2413 107),Z3321⟩,⟨⟨Z903,Z4139,Z903,Z903⟩,(R u6 Z1909 6),(R u116 (R u115 Z2678 115) 116),Z3589⟩⟩,⟨⟨⟨Z161,Z3860,Z161,Z161⟩,(R u96 Z1198 96),(R Z2143 u58 58),Z2841⟩,⟨⟨Z431,Z3962,Z431,Z431⟩,(R u29 Z1486 29),Z2335,Z3204⟩,⟨⟨(R u71 Z726 71),Z4044,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1724,Z2440,Z3382⟩,⟨⟨(R u28 Z962 28),Z4162,(R u28 Z962 28),(R u28 Z962 28)⟩,(R u70 Z1950 70),Z2706,Z3654⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3883,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u121 Z1258 121),(R (R u107 Z2219 107) u123 123),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u107 Z519 107),(R Z3980 u76 76),(R u107 Z519 107),(R u107 Z519 107)⟩,(R u29 Z1549 29),Z2359,Z3237⟩,⟨⟨(R u1 Z804 1),Z4066,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u115 Z1784 115),Z2484,Z3456⟩,⟨Z1043,(R u71 Z2000 71),Z2757,Z3713⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3916,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1360,(R u107 Z2250 107),(R u57 Z2924 57)⟩,⟨⟨(R u6 Z641 6),Z4002,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u96 Z1627 96),Z2379,(R u96 Z3299 96)⟩,⟨⟨Z860,Z4111,Z860,Z860⟩,Z1866,(R Z2566 u58 58),Z3524⟩,⟨(R u70 Z1091 70),Z2045,Z2785,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3780,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u70 Z1100 70),Z2060,Z2793⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3924,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1372 u92 92) u123 123),(R u107 Z2257 107),(R u121 Z2944 121)⟩,⟨⟨(R u6 Z650 6),Z4009,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u96 Z1637 96),Z2385,(R u96 Z3305 96)⟩,⟨⟨Z876,Z4118,Z876,Z876⟩,Z1880,Z2586,Z3546⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3830,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1152 71),(R u121 Z2107 121),Z2820⟩,⟨⟨(R u65 Z399 65),Z3945,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u29 Z1433 29),Z2324,(R u57 Z3122 57)⟩,⟨⟨(R u7 Z694 7),(R Z4029 u76 76),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1698,(R u107 Z2419 107),Z3335⟩,⟨⟨Z929,Z4145,Z929,Z929⟩,(R u6 Z1920 6),(R u116 (R u115 Z2683 115) 116),Z3620⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3868,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1216,Z2161,Z2847⟩,⟨⟨Z443,Z3969,Z443,Z443⟩,Z1500,Z2341,(R Z3210 u122 122)⟩,⟨⟨Z739,Z4051,Z739,Z739⟩,Z1741,(R Z2460 u64 64),Z3390⟩,⟨⟨(R Z998 u92 92),Z4167,(R Z998 u92 92),(R Z998 u92 92)⟩,(R u7 Z1965 7),Z2722,Z3665⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3900,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1301,Z2234,(R u116 Z2896 116)⟩,⟨⟨(R u29 Z586 29),Z3985,(R u29 Z586 29),(R u29 Z586 29)⟩,(R u96 Z1566 96),Z2365,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u65 Z826 65),Z4073,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1823 u52 52),(R u57 Z2496 57),Z3479⟩,⟨(R u6 Z1060 6),Z2016,Z2764,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3803,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1110,(R u57 Z2070 57),Z2800⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3930,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u28 Z1378 28),(R Z2275 u76 76),(R u57 Z3012 57)⟩,⟨⟨(R u70 Z664 70),Z4013,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u1 Z1647 1),Z2396,(R u96 Z3309 96)⟩,⟨⟨Z889,Z4122,Z889,Z889⟩,Z1890,(R u116 (R u115 Z2630 115) 116),Z3568⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3837,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1163,Z2122,(R u115 Z2833 115)⟩,⟨⟨(R u65 Z408 65),Z3949,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u29 Z1442 29),(R Z2328 u125 125),Z3178⟩,⟨⟨(R u7 Z704 7),Z4033,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1707,Z2424,Z3353⟩,⟨⟨(R u115 Z937 115),Z4150,(R u115 Z937 115),(R u115 Z937 115)⟩,(R u6 Z1925 6),(R u116 Z2688 116),Z3641⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3876,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u57 Z1232 57),(R Z2168 u122 122),Z2859⟩,⟨⟨(R Z468 u76 76),Z3973,(R Z468 u76 76),(R Z468 u76 76)⟩,(R u96 Z1522 96),Z2346,Z3230⟩,⟨⟨(R u96 Z768 96),Z4056,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1745,Z2465,Z3417⟩,⟨(R u29 Z1009 29),(R u7 Z1974 7),(R Z2749 u113 113),Z3689⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3905,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R (R Z1317 u92 92) u122 122),Z2238,(R u116 Z2904 116)⟩,⟨⟨(R Z602 u5 5),Z3993,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1578,Z2369,Z3291⟩,⟨⟨(R Z840 u113 113),Z4102,(R Z840 u113 113),(R Z840 u113 113)⟩,(R u116 Z1828 116),Z2541,Z3495⟩,⟨(R u6 Z1071 6),Z2023,Z2768,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3818,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1126 7),(R u57 Z2083 57),Z2804⟩,⟨⟨Z368,Z3934,Z368,Z368⟩,(R u28 Z1385 28),Z2289,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨(R u70 Z673 70),(R Z4017 u76 76),(R u70 Z673 70),(R u70 Z673 70)⟩,(R u1 Z1659 1),(R u107 Z2409 107),Z3318⟩,⟨⟨Z896,Z4136,Z896,Z896⟩,(R Z1901 u69 69),(R u116 (R u115 Z2675 115) 116),Z3575⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3854,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1184 u32 32),(R Z2140 u58 58),(R u115 Z2838 115)⟩,⟨⟨Z424,Z3957,Z424,Z424⟩,(R u29 Z1453 29),Z2332,(R Z3183 u58 58)⟩,⟨⟨(R u71 Z720 71),Z4040,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1718,Z2435,Z3376⟩,⟨⟨Z951,Z4159,Z951,Z951⟩,(R u70 Z1944 70),(R u116 Z2699 116),Z3651⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3880,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u121 Z1251 121),(R u107 Z2209 107),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z486,Z3977,Z486,Z486⟩,(R Z1532 u93 93),Z2356,(R Z3234 u64 64)⟩,⟨⟨Z792,Z4061,Z792,Z792⟩,(R u107 Z1777 107),Z2476,Z3443⟩,⟨(R Z1027 u5 5),(R u71 Z1993 71),Z2754,Z3708⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3909,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R Z1321 u92 92) u122 122),Z2242,(R u57 Z2921 57)⟩,⟨⟨Z633,Z3999,Z633,Z633⟩,(R u96 Z1617 96),Z2376,Z3296⟩,⟨⟨Z854,Z4108,Z854,Z854⟩,Z1852,(R (R Z2562 u52 52) u58 58),Z3517⟩,⟨(R u6 Z1077 6),Z2034,Z2781,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3826,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u71 Z1144 71),(R u121 Z2100 121),Z2809⟩,⟨⟨(R u1 Z379 1),Z3940,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u28 Z1395 28),Z2303,(R u57 (R u29 Z3112 29) 57)⟩,⟨⟨(R u70 Z679 70),(R Z4024 u76 76),(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1687 u113 113),(R u107 Z2414 107),Z3327⟩,⟨⟨(R Z921 u51 51),Z4140,(R Z921 u51 51),(R Z921 u51 51)⟩,(R u6 Z1912 6),(R u116 (R u115 Z2679 115) 116),Z3591⟩⟩,⟨⟨⟨Z163,Z3861,Z163,Z163⟩,(R u96 Z1200 96),Z2150,(R u115 Z2843 115)⟩,⟨⟨Z434,Z3963,Z434,Z434⟩,(R u29 Z1488 29),Z2336,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u71 Z727 71),Z4045,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1727,Z2444,Z3384⟩,⟨⟨Z963,Z4163,Z963,Z963⟩,(R u70 Z1951 70),Z2707,Z3656⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3884,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1263 u93 93),(R (R u107 Z2220 107) u123 123),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R Z521 u76 76),Z3981,(R Z521 u76 76),(R Z521 u76 76)⟩,(R u29 Z1550 29),Z2360,Z3246⟩,⟨⟨(R u1 Z811 1),Z4068,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u115 (R u107 Z1786 107) 115),Z2485,Z3458⟩,⟨(R (R Z1051 u69 69) u93 93),(R u71 Z2002 71),Z2758,Z3725⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3917,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1362,(R u107 Z2251 107),(R u57 Z2926 57)⟩,⟨⟨(R u6 Z642 6),Z4005,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u96 Z1629 96),Z2380,(R u96 Z3300 96)⟩,⟨⟨Z863,Z4112,Z863,Z863⟩,Z1869,(R (R Z2567 u52 52) u58 58),Z3531⟩,⟨(R u70 Z1093 70),Z2048,Z2786,Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476895 ok2476895)
