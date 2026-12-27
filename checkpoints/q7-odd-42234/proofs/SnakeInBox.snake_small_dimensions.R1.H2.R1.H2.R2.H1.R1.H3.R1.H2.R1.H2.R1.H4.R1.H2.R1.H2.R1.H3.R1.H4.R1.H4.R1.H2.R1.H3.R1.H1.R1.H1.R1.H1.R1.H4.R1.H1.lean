import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2441008 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 141304224653501) (lf 286739) (lf 286739)) (node (lf 10994736874783114616866) (lf 139649252048936) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 112713432342723) (lf 69825498701855)) (node (node (lf 810733705035423890) (lf 3260685) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 62126769446953) (lf 126458065109076) (lf 62126769446953) (lf 62126769446953)) (lf 129206375243971) (lf 6778806341)) (node (node (lf 4093911069) (lf 3350935) (lf 4093911069) (lf 4093911069)) (lf 1116998273120665752) (lf 132506252353741) (lf 131407411765419)) (node (node (lf 2886000675) (lf 3342701) (lf 2886000675) (lf 2886000675)) (lf 11732696719620923834398) (lf 119311441764553) (lf 140203907735727))) (node (node (node (lf 630813) (lf 14093884496544365527102) (lf 630813) (lf 630813)) (node (lf 3020251173) (lf 1572928) (lf 3020251173) (lf 3020251173)) (lf 47833655337027) (lf 9371954918370892693662)) (node (node (lf 117658348617879) (lf 3375385) (lf 117658348617879) (lf 117658348617879)) (node (lf 3959857203) (lf 128657893703776) (lf 3959857203) (lf 3959857203)) (lf 7315628109) (lf 7449927779)) (node (node (lf 1302559) (lf 3391821) (lf 1302559) (lf 1302559)) (lf 35738222026805) (lf 51132995510293) (lf 68727060930637)) (node (node (lf 99517145063587) (lf 3473785) (lf 99517145063587) (lf 99517145063587)) (lf 35738356228129) (lf 136903761928345) (lf 141303419363565))) (node (node (node (lf 1543675923) (lf 141304224555201) (lf 1543675923) (lf 1543675923)) (node (lf 12684992677) (lf 123157785346106) (lf 12684992677) (lf 12684992677)) (lf 1035945575462789314) (lf 123710025212113)) (node (node (lf 101715094462601) (lf 3162407) (lf 101715094462601) (lf 101715094462601)) (node (lf 101716973625493) (lf 131957099724906) (lf 101716973625493) (lf 101716973625493)) (lf 7449747535) (lf 7584145449)) (node (node (lf 12819095707) (lf 3408215) (lf 12819095707) (lf 12819095707)) (lf 95509714830349899919622172) (lf 12617996333166656897094) (lf 132507057823949)) (node (node (lf 127004935774371) (lf 3473791) (lf 127004935774371) (lf 127004935774371)) (lf 141300197728433) (lf 53332555767885) (lf 1007667))) (node (node (node (lf 29139004497941) (lf 3326211) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702695) (lf 136352327729216) (lf 11879702695) (lf 11879702695)) (lf 114912455598217) (lf 9445746397716005191840)) (node (node (lf 87421711769747) (lf 3424565) (lf 87421711769747) (lf 87421711769747)) (lf 66524816023577) (lf 16040845519) (lf 1925227)) (node (node (lf 123705863954589) (lf 3490145) (lf 123705863954589) (lf 123705863954589)) (lf 139100905971869) (lf 66526963769431) (lf 69826572574799)) (node (node (lf 101716705222823) (lf 138548666662936) (lf 101716705222823) (lf 101716705222823)) (lf 6644359235) (lf 14832803997) (lf 16711884985)))) (node (node (node (node (lf 1335443) (lf 140754468831420) (lf 1335443) (lf 1335443)) (node (lf 102815948431523) (lf 109963242962996) (lf 102815948431523) (lf 102815948431523)) (lf 125907840311491) (lf 12913288357932668928030)) (node (node (lf 954862087519273109) (lf 3211535) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 106114751783085) (lf 138552693194836) (lf 106114751783085) (lf 106114751783085)) (lf 15772278987) (lf 55531981545509)) (node (node (lf 6241624093) (lf 3522881) (lf 6241624093) (lf 6241624093)) (lf 94905178124558541550600218) (lf 1080987069898670284) (lf 129758144315562)) (node (node (lf 11208532131) (lf 3482023) (lf 11208532131) (lf 11208532131)) (lf 140200686117039) (lf 136904298930391) (lf 140203773485263))) (node (node (node (lf 1679517) (lf 1153061708313116862) (lf 1679517) (lf 1679517)) (node (lf 7315267629) (lf 1835104) (lf 7315267629) (lf 7315267629)) (lf 56630687948871) (lf 53332690051105)) (node (node (lf 31338296188951) (lf 3522841) (lf 31338296188951) (lf 31338296188951)) (node (lf 3959840787) (lf 139653010145376) (lf 3959840787) (lf 3959840787)) (lf 14832738507) (lf 61029808365607)) (node (node (lf 6375612447) (lf 3178833) (lf 6375612447) (lf 6375612447)) (lf 33539064504349) (lf 12544200349672429617172) (lf 110016382146554406048989228)) (node (node (lf 125906229436579) (lf 3219847) (lf 125906229436579) (lf 125906229436579)) (lf 11806208975238779568160) (lf 9150562459341049888920) (lf 141303419347153))) (node (node (node (lf 3422740499) (lf 141303419248833) (lf 3422740499) (lf 3422740499)) (node (lf 1433647) (lf 131953878499386) (lf 1433647) (lf 1433647)) (lf 44535120453701) (lf 123710025179297)) (node (node (lf 119307280490633) (lf 3162411) (lf 119307280490633) (lf 119307280490633)) (node (lf 101167217803412) (lf 136355548954736) (lf 101167217803412) (lf 101167217803412)) (lf 7449731143) (lf 8121098341)) (node (node (lf 14966841503) (lf 3539287) (lf 14966841503) (lf 14966841503)) (lf 139101174472891) (lf 122610110881991) (lf 139104127590605)) (node (node (lf 126455112851618) (lf 1245208) (lf 126455112851618) (lf 126455112851618)) (lf 7121298999747529801888) (lf 68725987057693) (lf 1666398938913718322))) (node (node (node (lf 10182836931263069331474) (lf 3482023) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 12819226795) (lf 117661166649416) (lf 12819226795) (lf 12819226795)) (lf 972888033719779464) (lf 6913040483)) (node (node (lf 10537361555) (lf 3227961) (lf 10537361555) (lf 10537361555)) (lf 106115288703129) (lf 53331750412361) (lf 59930564976683)) (node (node (lf 106113677893785) (lf 3309923) (lf 106113677893785) (lf 106113677893785)) (lf 9298023808194401632412) (lf 66526426882073) (lf 69826438324271)) (node (node (lf 101716705222793) (lf 102265856147496) (lf 101716705222793) (lf 101716705222793)) (lf 13624729795) (lf 139103322218709) (lf 8389615675)))) (node (node (node (node (lf 40134926082057) (lf 2089087) (lf 40134926082057) (lf 40134926082057)) (node (lf 129204361715875) (lf 125356405981236) (lf 129204361715875) (lf 129204361715875)) (lf 125908377215173) (lf 15101321375)) (node (node (lf 1252017190694215698) (lf 3326223) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 132504104607919) (lf 126458199326806) (lf 132504104607919) (lf 132504104607919)) (lf 5167996997) (lf 13134568224772871192612)) (node (node (lf 14832345243) (lf 3227973) (lf 14832345243) (lf 14832345243)) (lf 103916399583387) (lf 5839151171) (lf 68727060930667)) (node (node (lf 1351717) (lf 3473779) (lf 1351717) (lf 1351717)) (lf 864796144299262110) (lf 136904298930389) (lf 8855513644349823500462))) (node (node (node (lf 647199) (lf 141304359002305) (lf 647199) (lf 647199)) (node (lf 90673421238059478307651620) (lf 1966192) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 118210990497987) (lf 53332555800657)) (node (node (lf 84628054252200188107210760) (lf 3277083) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 33538661834773) (lf 136354743648356) (lf 33538661834773) (lf 33538661834773)) (lf 15906513101) (lf 15503777959)) (node (node (lf 4228112407) (lf 3227987) (lf 4228112407) (lf 4228112407)) (lf 35738221977645) (lf 121510330671253) (lf 132507057873101)) (node (node (lf 125906229502117) (lf 3441021) (lf 125906229502117) (lf 125906229502117)) (lf 106115691389089) (lf 14832722075) (lf 1153054011731837136))) (node (node (node (lf 10403094675) (lf 9482770504547611443392) (lf 10403094675) (lf 10403094675)) (node (lf 7449485359) (lf 109964048269376) (lf 7449485359) (lf 7449485359)) (lf 5973286921) (lf 123709890961617)) (node (node (lf 6789122479188201341064) (lf 3309867) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35737953542185) (lf 139654620758136) (lf 35737953542185) (lf 35737953542185)) (lf 14027448519) (lf 8120999977)) (node (node (lf 53330676293663) (lf 3342685) (lf 53330676293663) (lf 53330676293663)) (lf 139100906021037) (lf 14430036119) (lf 8855504637150434525356)) (node (node (lf 3288670247) (lf 116558433779736) (lf 3288670247) (lf 3288670247)) (lf 9445602264933327044768) (lf 12839492374438441746460) (lf 2089191))) (node (node (node (lf 117108257235091) (lf 3178761) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040583343) (lf 128656283091016) (lf 16040583343) (lf 16040583343)) (lf 43435877294147) (lf 7181492323)) (node (node (lf 12550660251) (lf 3440955) (lf 12550660251) (lf 12550660251)) (lf 136901614280857) (lf 12396716465226540220488) (lf 109412288176133265261609002)) (node (node (lf 864779649745649816) (lf 3424615) (lf 864779649745649816) (lf 864779649745649816)) (lf 35738356244527) (lf 66526426865737) (lf 132507192090855)) (node (node (lf 828755251310133384) (lf 117659019165736) (lf 828755251310133384) (lf 828755251310133384)) (lf 46734412128323) (lf 139103053717709) (lf 2072701)))) (node (node (node (node (lf 11275534473) (lf 1720444884832075838) (lf 11275534473) (lf 11275534473)) (node (lf 1053937981860438178) (lf 136351522422836) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1026937276964839618) (lf 17114587351)) (node (node (lf 118208171548823) (lf 3277077) (lf 118208171548823) (lf 118208171548823)) (node (lf 132504104607913) (lf 138552827412566) (lf 132504104607913) (lf 132504104607913)) (lf 6241787981) (lf 15369535652)) (node (node (lf 12684861589) (lf 3342663) (lf 12684861589) (lf 12684861589)) (lf 855787295844155546) (lf 48933972369429) (lf 68726792478797)) (node (node (lf 55528894308389) (lf 3375481) (lf 55528894308389) (lf 55528894308389)) (lf 1144019321196232862) (lf 136903762026649) (lf 1974385))) (node (node (node (lf 1695903) (lf 141304224751841) (lf 1695903) (lf 1695903)) (node (lf 15906218155) (lf 105565599039546) (lf 15906218155) (lf 15906218155)) (lf 127008023060679) (lf 12986944728738600517664)) (node (node (lf 101715094462613) (lf 3293473) (lf 101715094462613) (lf 101715094462613)) (node (lf 11363446580124630417428) (lf 131956831289446) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 8707854109071898132676) (lf 6913040457)) (node (node (lf 10805829783) (lf 3424597) (lf 10805829783) (lf 10805829783)) (lf 68723839311901) (lf 118761551593620) (lf 130307900350637)) (node (node (lf 1368103) (lf 3359103) (lf 1368103) (lf 1368103)) (lf 141300197744801) (lf 14899970202) (lf 1153054011731607728))) (node (node (node (lf 29138736029715) (lf 3219847) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228243495) (lf 125357211287616) (lf 4228243495) (lf 4228243495)) (lf 110514274869385) (lf 123709622460577)) (node (node (lf 7969822190145161576584) (lf 3309873) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524279119913) (lf 14966972619) (lf 7583899689)) (node (node (lf 10625612834976808796184) (lf 3342687) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 139101174472885) (lf 48934106603593) (lf 1957999)) (node (node (lf 89462576903014139050622984) (lf 126454038577176) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 5033730115) (lf 16980386013) (lf 2039929))) (node (node (node (lf 99516339658901) (lf 3326217) (lf 99516339658901) (lf 99516339658901)) (node (lf 62126769446959) (lf 139651399532616) (lf 62126769446959) (lf 62126769446959)) (lf 113813212455107) (lf 7181459491)) (node (node (lf 2214830107) (lf 3277117) (lf 2214830107) (lf 2214830107)) (lf 136901614182553) (lf 132505178595529) (lf 109412288176132714901618730)) (node (node (lf 1008911880453062808) (lf 3457387) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 69823350956063) (lf 53332287234073) (lf 140203907735783)) (node (node (lf 32438613270563) (lf 128654135607336) (lf 32438613270563) (lf 32438613270563)) (lf 55531042086981) (lf 53332690001999) (lf 1711436586065559612))))) (node (node (node (node (node (lf 548883) (lf 141304224522429) (lf 548883) (lf 548883)) (node (lf 96218878664867) (lf 1474612) (lf 96218878664867) (lf 96218878664867)) (lf 117111478853827) (lf 69825364418639)) (node (node (lf 954848893111279762) (lf 3293453) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 11216124826914795126824) (lf 128657088397396) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 15772262603) (lf 6778806309)) (node (node (lf 6241394717) (lf 3375425) (lf 6241394717) (lf 6241394717)) (lf 1531963) (lf 132506252353737) (lf 130857723322570)) (node (node (lf 6644097059) (lf 3285391) (lf 6644097059) (lf 6644097059)) (lf 106115691405487) (lf 136903762043093) (lf 140203773485287))) (node (node (node (lf 630829) (lf 17249067231) (lf 630829) (lf 630829)) (node (lf 4094009387) (lf 1638472) (lf 4094009387) (lf 4094009387)) (lf 47834058006599) (lf 1843297)) (node (node (lf 117658348609682) (lf 3408153) (lf 117658348609682) (lf 117658348609682)) (node (lf 3557187619) (lf 131956428636256) (lf 3557187619) (lf 3557187619)) (lf 100344827939109294114947140) (lf 6913024071)) (node (node (lf 2214846491) (lf 3457357) (lf 2214846491) (lf 2214846491)) (lf 35738222026797) (lf 12544200349672429731908) (lf 68727060930605)) (node (node (lf 125905424130211) (lf 3506553) (lf 125905424130211) (lf 125905424130211)) (lf 35738222010401) (lf 9150593986187843240136) (lf 132507192107217))) (node (node (node (lf 1812111379) (lf 141303956250849) (lf 1812111379) (lf 1812111379)) (node (lf 15906218149) (lf 125356808634426) (lf 15906218149) (lf 15906218149)) (lf 1035945575865450695) (lf 141302345490653)) (node (node (lf 101715631349909) (lf 3227943) (lf 101715631349909) (lf 101715631349909)) (node (lf 103915996881045) (lf 136355146301546) (lf 103915996881045) (lf 103915996881045)) (lf 5302214727) (lf 8121016393)) (node (node (lf 14966579355) (lf 3424599) (lf 14966579355) (lf 14966579355)) (lf 106115557187765) (lf 12617996333166656897046) (lf 132507057823917)) (node (node (lf 127005338443943) (lf 3506559) (lf 127005338443943) (lf 127005338443943)) (lf 141300197728417) (lf 68725987057749) (lf 811091))) (node (node (node (lf 46731190542357) (lf 3350935) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819243183) (lf 138551351017536) (lf 12819243183) (lf 12819243183)) (lf 119311039013001) (lf 9445746397716005126304)) (node (node (lf 102815008792731) (lf 3473717) (lf 102815008792731) (lf 102815008792731)) (lf 66524279021593) (lf 8781650092566125297862) (lf 61030211084331)) (node (node (lf 106113677910169) (lf 3514795) (lf 106113677910169) (lf 106113677910169)) (lf 7084401006900703232156) (lf 53332287348761) (lf 69826572574767)) (node (node (lf 101716705222821) (lf 139648178307096) (lf 101716705222821) (lf 101716705222821)) (lf 97322144410151951708749891) (lf 16980353229) (lf 140754200232120)))) (node (node (node (node (lf 1597587) (lf 140754468700348) (lf 1597587) (lf 1597587)) (node (lf 129204227498147) (lf 116560312827956) (lf 129204227498147) (lf 129204227498147)) (lf 125908377182403) (lf 15101321431)) (node (node (lf 1237015) (lf 3244303) (lf 1237015) (lf 1237015)) (node (lf 132503030849709) (lf 139652204838996) (lf 132503030849709) (lf 132503030849709)) (lf 15772246211) (lf 7315693637)) (node (node (lf 10805813403) (lf 3547567) (lf 10805813403) (lf 10805813403)) (lf 94905178115550791936065562) (lf 5839167571) (lf 130857655943338)) (node (node (lf 11476967587) (lf 3359091) (lf 11476967587) (lf 11476967587)) (lf 140200686117023) (lf 123709622509721) (lf 140203773485231))) (node (node (node (lf 1679533) (lf 141304359002361) (lf 1679533) (lf 1679533)) (node (lf 4094009381) (lf 1867876) (lf 4094009381) (lf 4094009381)) (lf 12027736546106405347394) (lf 53332690018385)) (node (node (lf 31338296188949) (lf 3162395) (lf 31338296188949) (lf 31338296188949)) (node (lf 11289668610479358230546) (lf 126459138850916) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 15906480331) (lf 13208364209366475784230)) (node (node (lf 2080595991) (lf 3211601) (lf 2080595991) (lf 2080595991)) (lf 68723570860085) (lf 121510599237829) (lf 110016824881924623227781164)) (node (node (lf 99517413531813) (lf 3375485) (lf 99517413531813) (lf 99517413531813)) (lf 11806208975238511067168) (lf 9150593986187843141784) (lf 141303419347121))) (node (node (node (lf 5570224147) (lf 9482770506747171700960) (lf 5570224147) (lf 5570224147)) (node (lf 3288719403) (lf 136351925076026) (lf 3288719403) (lf 3288719403)) (lf 48933166964805) (lf 141302345490641)) (node (node (lf 119309428007061) (lf 3195179) (lf 119309428007061) (lf 119309428007061)) (node (lf 103366241058964) (lf 138554572243056) (lf 103366241058964) (lf 103366241058964)) (lf 7449862223) (lf 7584129097)) (node (node (lf 8191210140627843104918) (lf 3178845) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399665325) (lf 14967054551) (lf 139104127590573)) (node (node (lf 126455515512999) (lf 102264782405656) (lf 126455515512999) (lf 126455515512999)) (lf 9445602264933595545776) (lf 68725718556749) (lf 2089209))) (node (node (node (lf 10182981046451145187346) (lf 3514795) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 16040452267) (lf 123158724870216) (lf 16040452267) (lf 16040452267)) (lf 972891882211819656) (lf 7181475939)) (node (node (lf 12550643867) (lf 3277113) (lf 12550643867) (lf 12550643867)) (lf 136902151184565) (lf 62128917192783) (lf 61030076801067)) (node (node (lf 123705863938201) (lf 3342691) (lf 123705863938201) (lf 123705863938201)) (lf 9298010295745849426076) (lf 53332287332425) (lf 69826438291535)) (node (node (lf 6789194545579406164104) (lf 105564391079976) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 111063963566275) (lf 123709890928797) (lf 8523833451)))) (node (node (node (node (lf 145140366901257) (lf 69827243532351) (lf 145140366901257) (lf 145140366901257)) (node (lf 129205167055019) (lf 126455917625396) (lf 129205167055019) (lf 129205167055019)) (lf 125908377247941) (lf 123710025162959)) (node (node (lf 1252047977422446610) (lf 3178773) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 106114751766697) (lf 128657222615126) (lf 106114751766697) (lf 106114751766697)) (lf 6241755211) (lf 130307497435301)) (node (node (lf 10805813397) (lf 3342661) (lf 10805813397) (lf 10805813397)) (lf 105015911211163) (lf 5839151123) (lf 68726792478821)) (node (node (lf 29139809902627) (lf 3506547) (lf 29139809902627) (lf 29139809902627)) (lf 1144019871287689390) (lf 123709622493337) (lf 9372026984762365821102))) (node (node (node (lf 647215) (lf 141304358904033) (lf 647215) (lf 647215)) (node (lf 11879686315) (lf 2031736) (lf 11879686315) (lf 11879686315)) (lf 127007083520195) (lf 53332555800609)) (node (node (lf 84628054252200188107194376) (lf 3178785) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 33538661720085) (lf 138553766936676) (lf 33538661720085) (lf 33538661720085)) (lf 14832738501) (lf 130857387475110)) (node (node (lf 6375596055) (lf 3277139) (lf 6375596055) (lf 6375596055)) (lf 35738221977629) (lf 120960776315076) (lf 132507057873069)) (node (node (lf 810742502202319010) (lf 3473789) (lf 810742502202319010) (lf 810742502202319010)) (lf 141300197744825) (lf 14966939803) (lf 1153054011731837104))) (node (node (node (lf 10403111059) (lf 3162371) (lf 10403111059) (lf 10403111059)) (node (lf 3154468903) (lf 116561118134336) (lf 3154468903) (lf 3154468903)) (lf 99135164195684672269221896) (lf 141302345474257)) (node (node (lf 7969714099905612644488) (lf 3457325) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 35737953542169) (lf 139654889193596) (lf 35737953542169) (lf 35737953542169)) (lf 14966989007) (lf 6778593321)) (node (node (lf 53328528777241) (lf 3211615) (lf 53328528777241) (lf 53328528777241)) (lf 139100906021021) (lf 999917878962077846) (lf 9298240007368015970476)) (node (node (lf 3288670245) (lf 117657945423896) (lf 3288670245) (lf 3288670245)) (lf 9445602263833815416992) (lf 12839492372788570325020) (lf 2089175))) (node (node (node (lf 99516339626131) (lf 3211529) (lf 99516339626131) (lf 99516339626131)) (node (lf 8781505959783715651750) (lf 131954818023496) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 58829040083011) (lf 6913024067)) (node (node (lf 12550627475) (lf 3506491) (lf 12550627475) (lf 12550627475)) (lf 106115288604825) (lf 114912858317001) (lf 109411845445267746617638954)) (node (node (lf 1008894837821505688) (lf 3457383) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 35738356244511) (lf 48933972287513) (lf 140203907735787)) (node (node (lf 828759099802173576) (lf 123156577386536) (lf 828759099802173576) (lf 828759099802173576)) (lf 55531042021443) (lf 139103053717661) (lf 68727732019261)))) (node (node (node (node (lf 13423018121) (lf 1720444884831944766) (lf 13423018121) (lf 13423018121)) (node (lf 1053944579064430763) (lf 138550545711156) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1026937276964864197) (lf 14967038111)) (node (node (lf 118208171532435) (lf 3211543) (lf 118208171532435) (lf 118208171532435)) (node (lf 864788446912544936) (lf 139652339056726) (lf 864788446912544936) (lf 864788446912544936)) (lf 7315529805) (lf 129757741613220)) (node (node (lf 14832345237) (lf 3424585) (lf 14832345237) (lf 14832345237)) (lf 103366643761306) (lf 51132995624981) (lf 68726792478765)) (node (node (lf 55528894341157) (lf 3408249) (lf 55528894341157) (lf 55528894341157)) (lf 1581121) (lf 136904298930377) (lf 7584211053))) (node (node (node (lf 1695919) (lf 141304224751809) (lf 1695919) (lf 1695919)) (node (lf 11879686309) (lf 109963645616186) (lf 11879686309) (lf 11879686309)) (lf 127007486173379) (lf 12986944728738600452128)) (node (node (lf 119307280507029) (lf 3178789) (lf 119307280507029) (lf 119307280507029)) (node (lf 11363464594523139899412) (lf 136354877866086) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1695823) (lf 6913040425)) (node (node (lf 12819112095) (lf 3490133) (lf 12819112095) (lf 12819112095)) (lf 68723570810925) (lf 120960574849172) (lf 139104127639757)) (node (node (lf 1324083581899038754) (lf 3383707) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 106115557171361) (lf 14765605018) (lf 1153054011597390000))) (node (node (node (lf 46730922074131) (lf 3227907) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449468967) (lf 126456722931776) (lf 7449468967) (lf 7449468967)) (lf 119311039013063) (lf 141302345375905)) (node (node (lf 7969822190145161560200) (lf 3227955) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524279119897) (lf 16040714443) (lf 8120770601)) (node (node (lf 10625756950164884652056) (lf 3375457) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 139101174472877) (lf 66526426882133) (lf 62129856929895)) (node (node (lf 97318121824421) (lf 128653061865496) (lf 97318121824421) (lf 97318121824421)) (lf 6644342851) (lf 15101304989) (lf 206716306915384))) (node (node (node (lf 117108525703317) (lf 3178765) (lf 117108525703317) (lf 117108525703317)) (node (lf 35737416605737) (lf 117661971955796) (lf 35737416605737) (lf 35737416605737)) (lf 13893214411) (lf 106993846205060452603936802)) (node (node (lf 1946378261) (lf 3162431) (lf 1946378261) (lf 1946378261)) (lf 864792845361676440) (lf 132506252353743) (lf 131407546245323)) (node (node (lf 1335331) (lf 3539307) (lf 1335331) (lf 1335331)) (lf 69823216705583) (lf 66526963769369) (lf 132507192058063)) (node (node (lf 58827831877675) (lf 131952670539816) (lf 58827831877675) (lf 58827831877675)) (lf 11953868503918762827842) (lf 69825498701911) (lf 14020088513050138345532))))) (node (node (node (node (node (lf 548899) (lf 139104127525053) (lf 548899) (lf 548899)) (node (lf 102816082665643) (lf 102266661453876) (lf 102816082665643) (lf 102816082665643)) (lf 125907571876035) (lf 69825364418591)) (node (node (lf 954862087250813074) (lf 3326221) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11216124835161333678124) (lf 131955623329876) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 13893198019) (lf 59930162520133)) (node (node (lf 4093878293) (lf 3408193) (lf 4093878293) (lf 4093878293)) (lf 94905178124558541550665770) (lf 1008921229322191048) (lf 130857723322538)) (node (node (lf 3422904355) (lf 3309935) (lf 3422904355) (lf 3422904355)) (lf 106115691405471) (lf 119311441764505) (lf 131407411994831))) (node (node (node (lf 147339658756124) (lf 17249067199) (lf 147339658756124) (lf 147339658756124)) (node (lf 7315234859) (lf 1736788) (lf 7315234859) (lf 7315234859)) (lf 56630687899719) (lf 53332690051161)) (node (node (lf 1253401) (lf 3424537) (lf 1253401) (lf 1253401)) (node (lf 3557187603) (lf 136354475212896) (lf 3557187603) (lf 3557187603)) (lf 14027432139) (lf 7449927751)) (node (node (lf 2214846487) (lf 3457359) (lf 2214846487) (lf 2214846487)) (lf 68723839311931) (lf 12544200349672429731860) (lf 68726792429645)) (node (node (lf 99517413499043) (lf 3539321) (lf 99517413499043) (lf 99517413499043)) (lf 35738221944865) (lf 8265118743802991411352) (lf 141303419363505))) (node (node (node (lf 5570207763) (lf 141303956250817) (lf 5570207763) (lf 5570207763)) (node (lf 15906349229) (lf 126456320278586) (lf 15906349229) (lf 15906349229)) (lf 1035945575865442498) (lf 123710025179345)) (node (node (lf 119307817394325) (lf 3326247) (lf 119307817394325) (lf 119307817394325)) (node (lf 103366442524836) (lf 138554169589866) (lf 103366442524836) (lf 103366442524836)) (lf 6375989323) (lf 8121016361)) (node (node (lf 12819095703) (lf 3473751) (lf 12819095703) (lf 12819095703)) (lf 106115557187757) (lf 12617969311018801217558) (lf 139104396091597)) (node (node (lf 127005338427555) (lf 3539327) (lf 127005338427555) (lf 127005338427555)) (lf 106115288670369) (lf 53332555767837) (lf 811059))) (node (node (node (lf 46732801155093) (lf 3416479) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040468655) (lf 139650862661696) (lf 16040468655) (lf 16040468655)) (lf 972891882211819716) (lf 9445746397715736690848)) (node (node (lf 10671595675) (lf 3506485) (lf 10671595675) (lf 10671595675)) (lf 11511308769138242289688) (lf 1712209) (lf 59930565173323)) (node (node (lf 123705863954585) (lf 3195235) (lf 123705863954585) (lf 123705863954585)) (lf 9298023808194401697964) (lf 66526426882121) (lf 69826438324327)) (node (node (lf 97318121808009) (lf 98967321215016) (lf 97318121808009) (lf 97318121808009)) (lf 13356277955) (lf 16980353181) (lf 8523849851)))) (node (node (node (node (lf 1597603) (lf 139104060407996) (lf 1597603) (lf 1597603)) (node (lf 129205167038635) (lf 117659824472116) (lf 129205167038635) (lf 129205167038635)) (lf 117111747322053) (lf 15101321423)) (node (node (lf 47830433718291) (lf 3260687) (lf 47830433718291) (lf 47830433718291)) (node (lf 106114751783081) (lf 123159664394326) (lf 106114751783081) (lf 106114751783081)) (lf 1053955576194228418) (lf 6778560549)) (node (node (lf 10537361557) (lf 3391811) (lf 10537361557) (lf 10537361557)) (lf 94905178124557991190806554) (lf 5704933443) (lf 1941613)) (node (node (lf 11476983971) (lf 3391859) (lf 11476983971) (lf 11476983971)) (lf 140200551866543) (lf 119311441666201) (lf 9372026984762366017742))) (node (node (node (lf 13691617436) (lf 141304359002353) (lf 13691617436) (lf 13691617436)) (node (lf 7315234853) (lf 1884262) (lf 7315234853) (lf 7315234853)) (lf 12027736550504451858498) (lf 53332690018337)) (node (node (lf 48930482233365) (lf 3195163) (lf 48930482233365) (lf 48930482233365)) (node (lf 1482805) (lf 128658162139236) (lf 1482805) (lf 1482805)) (lf 14027432133) (lf 16040911015)) (node (node (lf 4228112411) (lf 3244369) (lf 4228112411) (lf 4228112411)) (lf 68723570860077) (lf 121510599237781) (lf 132507057873125)) (node (node (lf 125905692598437) (lf 3391869) (lf 125905692598437) (lf 125905692598437)) (lf 11806208974138999439392) (lf 14967087307) (lf 132507057660081))) (node (node (node (lf 5570256915) (lf 9482770506747171700928) (lf 5570256915) (lf 5570256915)) (node (lf 3288719399) (lf 138550948364346) (lf 3288719399) (lf 3288719399)) (lf 5436416071) (lf 123710025113761)) (node (node (lf 101715631349897) (lf 3244331) (lf 101715631349897) (lf 101715631349897)) (node (lf 846777897163456660) (lf 139654083887216) (lf 846777897163456660) (lf 846777897163456660)) (lf 100949364644900102929465414) (lf 7584129065)) (node (node (lf 1318945) (lf 3195229) (lf 1318945) (lf 1318945)) (lf 103916399665309) (lf 14564384919) (lf 9298240007368016167116)) (node (node (lf 126455515504802) (lf 105563317338136) (lf 126455515504802) (lf 126455515504802)) (lf 9445602264933595545760) (lf 68725718556701) (lf 2040039))) (node (node (node (lf 86321931657363) (lf 3547567) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819226791) (lf 125357748158536) (lf 12819226791) (lf 12819226791)) (lf 972891882211803272) (lf 6778806339)) (node (node (lf 102815008776339) (lf 3359035) (lf 102815008776339) (lf 102815008776339)) (lf 101716973658265) (lf 53331750395977) (lf 58830516477995)) (node (node (lf 123708011454621) (lf 3391845) (lf 123708011454621) (lf 123708011454621)) (lf 9298023808193998979228) (lf 66526963769429) (lf 69826438291503)) (node (node (lf 828759099802173604) (lf 109962437656616) (lf 828759099802173604) (lf 828759099802173604)) (lf 1613893) (lf 139103322218701) (lf 8523833403)))) (node (node (node (node (lf 145140367032329) (lf 69826438225983) (lf 145140367032329) (lf 145140367032329)) (node (lf 129205167022243) (lf 128654940913716) (lf 129205167022243) (lf 129205167022243)) (lf 954875284611965122) (lf 123710025162911)) (node (node (lf 87421443301523) (lf 3195157) (lf 87421443301523) (lf 87421443301523)) (node (lf 132503030833321) (lf 131955757547606) (lf 132503030833321) (lf 132503030833321)) (lf 7315497035) (lf 15839568068)) (node (node (lf 12684894365) (lf 3162439) (lf 12684894365) (lf 12684894365)) (lf 104466222637226) (lf 12470386349580669698066) (lf 59930565189709)) (node (node (lf 55528894275619) (lf 3539315) (lf 55528894275619) (lf 55528894275619)) (lf 1144019871287689374) (lf 136903762026697) (lf 9372026984762097385646))) (node (node (node (lf 148439304618014) (lf 141304358904001) (lf 148439304618014) (lf 148439304618014)) (node (lf 11611234469) (lf 2064508) (lf 11611234469) (lf 11611234469)) (lf 118211393167559) (lf 53332555735073)) (node (node (lf 88520954929301) (lf 3211553) (lf 88520954929301) (lf 88520954929301)) (node (lf 11363464596172608782372) (lf 139653278580836) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 15906480325) (lf 7584145509)) (node (node (lf 6375858207) (lf 3375445) (lf 6375858207) (lf 6375858207)) (lf 68723839311925) (lf 990910679573102740) (lf 139104127639781)) (node (node (lf 1026915284316102818) (lf 3506557) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 106115691323553) (lf 14899970250) (lf 1085498367919390896))) (node (node (node (lf 84672462880915) (lf 3187075) (lf 84672462880915) (lf 84672462880915)) (node (lf 4228243499) (lf 117660629778496) (lf 4228243499) (lf 4228243499)) (lf 114912455614661) (lf 123709890896033)) (node (node (lf 7969822190145161576596) (lf 3178801) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524816023605) (lf 16040730831) (lf 8121098313)) (node (node (lf 53330676293661) (lf 3277151) (lf 53330676293661) (lf 53330676293661)) (lf 106115557138605) (lf 1777753) (lf 9298226494919463764140)) (node (node (lf 3825541157) (lf 123155503644696) (lf 3825541157) (lf 3825541157)) (lf 1597507) (lf 15101305045) (lf 1892567))) (node (node (node (lf 117108525670547) (lf 3227913) (lf 117108525670547) (lf 117108525670547)) (node (lf 1450033) (lf 136352864600136) (lf 1450033) (lf 1450033)) (lf 1486230763086635074) (lf 6913024035)) (node (node (lf 837756402579759250) (lf 3522875) (lf 837756402579759250) (lf 837756402579759250)) (lf 136902151184553) (lf 132505178595533) (lf 109412288176133265261412394)) (node (node (lf 1008911880453079196) (lf 3309929) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 69823350956091) (lf 66526426865689) (lf 132507192090831)) (node (node (lf 828759099802157192) (lf 125355600674856) (lf 828759099802157192) (lf 828759099802157192)) (lf 46734412161093) (lf 9298167940976408625308) (lf 1711436586065690716)))) (node (node (node (node (lf 13423149193) (lf 14093884496544365527102) (lf 13423149193) (lf 13423149193)) (node (lf 1417261) (lf 139650057355316) (lf 1417261) (lf 1417261)) (lf 1630279) (lf 17114587343)) (node (node (lf 86871620378770) (lf 3227927) (lf 86871620378770) (lf 86871620378770)) (node (lf 1080961229026328744) (lf 125359358771296) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 6241755205) (lf 129757741613220)) (node (node (lf 14832607389) (lf 3162443) (lf 14832607389) (lf 14832607389)) (lf 104466155389082) (lf 46734814781461) (lf 68727060930661)) (node (node (lf 10773348923201055662114) (lf 3424633) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 35738356260921) (lf 123709622395033) (lf 7584211025))) (node (node (node (lf 13825851550) (lf 141304224686305) (lf 13825851550) (lf 13825851550)) (node (lf 12685025453) (lf 116560715481146) (lf 12685025453) (lf 12685025453)) (lf 963883583378350274) (lf 12986944728738332016672)) (node (node (lf 101715631349911) (lf 3227941) (lf 101715631349911) (lf 101715631349911)) (node (lf 11363464596172608667668) (lf 138553901154406) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5436465223) (lf 8121098343)) (node (node (lf 14966595743) (lf 3539285) (lf 14966595743) (lf 14966595743)) (lf 68723570810909) (lf 990910679573102740) (lf 139104127639725)) (node (node (lf 1324114368627269666) (lf 3408255) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 141300197728441) (lf 14899822746) (lf 1007715))) (node (node (node (lf 29139004465171) (lf 3260675) (lf 29139004465171) (lf 29139004465171)) (node (lf 7449600047) (lf 128655746220096) (lf 7449600047) (lf 7449600047)) (lf 119310502125705) (lf 9445746397716005191888)) (node (node (lf 1269787) (lf 3375413) (lf 1269787) (lf 1269787)) (lf 35737953443865) (lf 14966972615) (lf 13282196226605658701896)) (node (node (lf 10625756967207516225564) (lf 3408225) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 139101174472861) (lf 48934106603545) (lf 69826572574827)) (node (node (lf 101716168335525) (lf 131951596797976) (lf 101716168335525) (lf 101716168335525)) (lf 5033746499) (lf 14832804045) (lf 17249018073))) (node (node (node (lf 117110136316053) (lf 3195149) (lf 117110136316053) (lf 117110136316053)) (node (lf 62125695672361) (lf 123159530176596) (lf 62125695672361) (lf 62125695672361)) (lf 129206509478091) (lf 1876069)) (node (node (lf 6241361947) (lf 3277119) (lf 6241361947) (lf 6241361947)) (lf 1116998273120764072) (lf 123709085556937) (lf 131407546245291)) (node (node (lf 2885984291) (lf 3195245) (lf 2885984291) (lf 2885984291)) (lf 69823216705567) (lf 66526426767385) (lf 132507192058031)) (node (node (lf 58827831894059) (lf 136350717116456) (lf 58827831894059) (lf 58827831894059)) (lf 11953940561512800755778) (lf 53332690001951) (lf 1711436585126035516))))) (node (node (node (node (node (lf 141841429446674) (lf 140754468831452) (lf 141841429446674) (lf 141841429446674)) (node (lf 129204361732267) (lf 105565196386356) (lf 129204361732267) (lf 129204361732267)) (lf 117111747289283) (lf 12913153249393488019486)) (node (node (lf 954862087519248530) (lf 3162383) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 97318524526761) (lf 136353669906516) (lf 97318524526761) (lf 97318524526761)) (lf 129206509461699) (lf 59930162520101)) (node (node (lf 6241361941) (lf 3440961) (lf 6241361941) (lf 6241361941)) (lf 94905178124558541550665754) (lf 1080978823360118984) (lf 1071986469458493610)) (node (node (lf 6644129827) (lf 3457393) (lf 6644129827) (lf 6644129827)) (lf 140200686117051) (lf 123709622509769) (lf 131407411994799))) (node (node (node (lf 1417373) (lf 17114718399) (lf 1417373) (lf 1417373)) (node (lf 3288703013) (lf 1753174) (lf 3288703013) (lf 3288703013)) (lf 56630687883331) (lf 53332690051153)) (node (node (lf 18143619768341) (lf 3490073) (lf 18143619768341) (lf 18143619768341)) (node (lf 3959840803) (lf 138553498501216) (lf 3959840803) (lf 3959840803)) (lf 13758980293) (lf 61029808365639)) (node (node (lf 4228128799) (lf 3490127) (lf 4228128799) (lf 4228128799)) (lf 33539064504365) (lf 12544182333624451366932) (lf 68726792429613)) (node (node (lf 125905692565667) (lf 3187075) (lf 125905692565667) (lf 125905692565667)) (lf 11806208975238779568176) (lf 9150593986187843240088) (lf 132507191877809))) (node (node (node (lf 1812127763) (lf 141303956119745) (lf 1812127763) (lf 1812127763)) (node (lf 8707709976289488486564) (lf 128655343566906) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1646665) (lf 141302345490649)) (node (node (lf 101715094446217) (lf 3457321) (lf 101715094446217) (lf 101715094446217)) (node (lf 103366442524820) (lf 139653681234026) (lf 103366442524820) (lf 103366442524820)) (lf 6375989319) (lf 6912811049)) (node (node (lf 14966579351) (lf 3490135) (lf 14966579351) (lf 14966579351)) (lf 106115557187741) (lf 12617996333166656798742) (lf 139104396091565)) (node (node (lf 95668787273890) (lf 92369177608216) (lf 95668787273890) (lf 95668787273890)) (lf 141300197630113) (lf 68725987057741) (lf 679987))) (node (node (node (lf 46732801187861) (lf 3449251) (lf 46732801187861) (lf 46732801187861)) (node (lf 11745452199) (lf 116561655005256) (lf 11745452199) (lf 11745452199)) (lf 936859236700815496) (lf 9445746396616225063072)) (node (node (lf 102814874558611) (lf 3522869) (lf 102814874558611) (lf 102814874558611)) (lf 106115288703145) (lf 53331750412365) (lf 59930565173291)) (node (node (lf 123708011454623) (lf 3260771) (lf 123708011454623) (lf 123708011454623)) (lf 9298023808194401697948) (lf 48934106505241) (lf 69826438324303)) (node (node (lf 101716168319113) (lf 1376296) (lf 101716168319113) (lf 101716168319113)) (lf 13624713411) (lf 123709890928845) (lf 8389615723)))) (node (node (node (node (lf 13020446866) (lf 1153060608667254972) (lf 13020446866) (lf 13020446866)) (node (lf 102816082649251) (lf 123157382692916) (lf 102816082649251) (lf 102816082649251)) (lf 125907840344261) (lf 17114603743)) (node (node (lf 47830836387863) (lf 3293455) (lf 47830836387863) (lf 47830836387863)) (node (lf 132503030849705) (lf 125358687682646) (lf 132503030849705) (lf 132503030849705)) (lf 1679437) (lf 59930162274341)) (node (node (lf 12684861595) (lf 3178821) (lf 12684861595) (lf 12684861595)) (lf 105016045559979) (lf 5704933395) (lf 62129722712165)) (node (node (lf 93469629776035) (lf 3424627) (lf 93469629776035) (lf 93469629776035)) (lf 140200551866527) (lf 123709622493385) (lf 9372026984762366017710))) (node (node (node (lf 385055) (lf 141304359002337) (lf 385055) (lf 385055)) (node (lf 7315365933) (lf 1917034) (lf 7315365933) (lf 7315365933)) (lf 113812943986883) (lf 53332689952801)) (node (node (lf 84628054252200188107210772) (lf 3244315) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 33538661834789) (lf 131956697071716) (lf 33538661834789) (lf 33538661834789)) (lf 14832771277) (lf 131407143297191)) (node (node (lf 6375596059) (lf 3342673) (lf 6375596059) (lf 6375596059)) (lf 68723570860061) (lf 119311307415701) (lf 139104396091627)) (node (node (lf 125906229469349) (lf 3416479) (lf 125906229469349) (lf 125906229469349)) (lf 106115691389105) (lf 14967087259) (lf 141303419117745))) (node (node (node (lf 10134659219) (lf 9482770506747171569856) (lf 10134659219) (lf 10134659219)) (node (lf 4228259887) (lf 139650460008506) (lf 4228259887) (lf 4228259887)) (lf 5436416069) (lf 141302345490593)) (node (node (lf 119309428072601) (lf 3260715) (lf 119309428072601) (lf 119309428072601)) (node (lf 1515577) (lf 138555109113976) (lf 1515577) (lf 1515577)) (lf 14027448523) (lf 8121000009)) (node (node (lf 53328528793625) (lf 3277149) (lf 53328528793625) (lf 53328528793625)) (lf 139100906021045) (lf 14967038103) (lf 9298240007368016167084)) (node (node (lf 1384489) (lf 109961363914776) (lf 1384489) (lf 1384489)) (lf 9445602264933595480224) (lf 12839366271999003951132) (lf 2040023))) (node (node (node (lf 99516071190675) (lf 3383707) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040452263) (lf 126457259802696) (lf 16040452263) (lf 16040452263)) (lf 1663051) (lf 6778806307)) (node (node (lf 10671579283) (lf 3391803) (lf 10671579283) (lf 10671579283)) (lf 136901614280873) (lf 62128917192781) (lf 109412288176133265261609034)) (node (node (lf 123708011454617) (lf 3424613) (lf 123708011454617) (lf 123708011454617)) (lf 1564735) (lf 53332287332377) (lf 110620845065368920025317422)) (node (node (lf 792726454291169416) (lf 116559507521576) (lf 792726454291169416) (lf 792726454291169416)) (lf 46734143692867) (lf 139103322218653) (lf 8255266875)))) (node (node (node (node (lf 110512261243017) (lf 1720444884832075870) (lf 110512261243017) (lf 110512261243017)) (node (lf 837765199746654370) (lf 131953475846196) (lf 837765199746654370) (lf 837765199746654370)) (lf 1026932878649893058) (lf 14967038159)) (node (node (lf 118207768879251) (lf 3227925) (lf 118207768879251) (lf 118207768879251)) (node (lf 132504104607917) (lf 136353804124246) (lf 132504104607917) (lf 132504104607917)) (lf 5436448837) (lf 15839568036)) (node (node (lf 14832378013) (lf 3211591) (lf 14832378013) (lf 14832378013)) (lf 104466222637210) (lf 1744981) (lf 59930565189677)) (node (node (lf 29140078370853) (lf 3252619) (lf 29140078370853) (lf 29140078370853)) (lf 1144019871287591070) (lf 119311307448473) (lf 9372022478413690945710))) (node (node (node (lf 1433759) (lf 141304224751857) (lf 1433759) (lf 1433759)) (node (lf 12684992683) (lf 2080894) (lf 12684992683) (lf 12684992683)) (lf 127007486189767) (lf 12986944728738600517712)) (node (node (lf 84122774184073) (lf 3277089) (lf 84122774184073) (lf 84122774184073)) (node (lf 11363464596172608782356) (lf 128658296356966) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 15906611405) (lf 8121016421)) (node (node (lf 10805829787) (lf 3391829) (lf 10805829787) (lf 10805829787)) (lf 68723839311917) (lf 120960776315028) (lf 130307900350669)) (node (node (lf 1026919682631049378) (lf 3539325) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 141300197744817) (lf 122060556288154) (lf 9445818464107209818288))) (node (node (node (lf 1220629) (lf 3195139) (lf 1220629) (lf 1220629)) (node (lf 7449468971) (lf 123158187999296) (lf 7449468971) (lf 7449468971)) (lf 119310502125765) (lf 141302345441489)) (node (node (lf 7969822186296669536392) (lf 3260721) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 31339638497305) (lf 13893198023) (lf 8121098281)) (node (node (lf 53330676293657) (lf 3318163) (lf 53330676293657) (lf 53330676293657)) (lf 106115557138589) (lf 53332287348821) (lf 9298240007367613317292)) (node (node (lf 2751766537) (lf 125354526933016) (lf 2751766537) (lf 2751766537)) (lf 4765294659) (lf 15101305037) (lf 139654621610198))) (node (node (node (lf 117110136283283) (lf 3293449) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737416622121) (lf 138551887888456) (lf 35737416622121) (lf 35737416622121)) (lf 1486246156383649867) (lf 7181459523)) (node (node (lf 1286173) (lf 3244349) (lf 1286173) (lf 1286173)) (lf 136902151184537) (lf 123709085573321) (lf 109412288167125515646877738)) (node (node (lf 1008911880453079192) (lf 3391851) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 69823350956079) (lf 66526963769417) (lf 132507192090799)) (node (node (lf 1400875) (lf 126455112319016) (lf 1400875) (lf 1400875)) (lf 55531042054213) (lf 1826911) (lf 1711436586065690684)))) (node (node (node (node (lf 368669) (lf 1720444884026638398) (lf 368669) (lf 368669)) (node (lf 3288703019) (lf 1523770) (lf 3288703019) (lf 3288703019)) (lf 43435608825923) (lf 17114587295)) (node (node (lf 117657945956498) (lf 3277079) (lf 117657945956498) (lf 117657945956498)) (node (lf 1080969475564880044) (lf 126458870415456) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 7315497029) (lf 1892455)) (node (node (lf 8117414157133615939732) (lf 3342667) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1548349) (lf 51133264076821) (lf 62129722662989)) (node (node (lf 95119098552483) (lf 3449251) (lf 95119098552483) (lf 95119098552483)) (lf 35738356260897) (lf 136904298930329) (lf 13577312605488510795824))) (node (node (node (lf 1204243) (lf 141304224686273) (lf 1204243) (lf 1204243)) (node (lf 15906250925) (lf 117660227125306) (lf 15906250925) (lf 15906250925)) (lf 1035941177416278210) (lf 12986944727638820388896)) (node (node (lf 119307817394327) (lf 3309861) (lf 119307817394327) (lf 119307817394327)) (node (lf 103916265447573) (lf 139653412798566) (lf 103916265447573) (lf 103916265447573)) (lf 6376005711) (lf 7584145481)) (node (node (lf 10671579287) (lf 3359063) (lf 10671579287) (lf 10671579287)) (lf 95507501207548606221221916) (lf 1761367) (lf 139104396091621)) (node (node (lf 96218610196643) (lf 3441023) (lf 96218610196643) (lf 96218610196643)) (lf 106115557105825) (lf 1810525) (lf 1007699))) (node (node (node (lf 46732801122323) (lf 3285391) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702699) (lf 131954281152576) (lf 11879702699) (lf 11879702699)) (lf 119311039013061) (lf 8302034753247350751392)) (node (node (lf 1270031589472165906) (lf 3391797) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 66524816023593) (lf 16040714439) (lf 13282196226605524254760)) (node (node (lf 106113677910173) (lf 3440993) (lf 106113677910173) (lf 106113677910173)) (lf 139100905971885) (lf 53332287348809) (lf 69826572574823)) (node (node (lf 92919941079177) (lf 136349643374616) (lf 92919941079177) (lf 92919941079177)) (lf 5570617411) (lf 16980353237) (lf 17249018041))) (node (node (node (lf 117110136348821) (lf 3244301) (lf 117110136348821) (lf 117110136348821)) (node (lf 62126769446957) (lf 125358553464916) (lf 62126769446957) (lf 62126769446957)) (lf 13758980291) (lf 7315693667)) (node (node (lf 2214830101) (lf 3309887) (lf 2214830101) (lf 2214830101)) (lf 1116998273120764056) (lf 132505178579145) (lf 130307900137643)) (node (node (lf 6644080675) (lf 3309933) (lf 6644080675) (lf 6644080675)) (lf 11732417495893935505438) (lf 123709622509781) (lf 140203907735759)) (node (node (lf 10994520702001000833058) (lf 138549740404776) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 11953940565910847266882) (lf 69825498701903) (lf 141304224653533))))))
set_option maxRecDepth 524288 in
private def p2441008 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15ec4ce4c9785fa01f41804c878fd6321a64ac065057125c64cf8970992715d417087da926f25044d7898c90cb24dc432895d0c712cc6285842507ee150459d8522933b0b840ab87db0c722cc44ce4c91863e1fe2604cc091901323e0ab8638991b24fc4cc4c8b8eb21ed2644c50b0a45321e3ae8816990b16fc31b4c83863e2032640c50b0a4931fe0a7863c98fb17644054c7b891a16f263cc82d101131de416880698eb2e4c15e4909875221b6436890898e717ec40b47fb8a16170c2928be30ff531c62888854901f20f44074c6f8e1a2032636c50d0a1e2c6a599c7e70e261fda42bc9a910ad216642c83f316652c8e591803498d71be4378849508e931a63f387131615319e03082b6977301945dc4c6585aa0a8419082b498c717dc2dc487b90f60092630c33505aa219c3fc4c5f8a1631760328524963f0b6c3ed485590aa2c7a62dc36f063e0f3a62cc4250a81315662a89a298af26d462ac86b0a49219e4d88867133a1f6a629c3350ff1261603282b68edf00d43b7888f12ae261240ec375103924764d3891c86cf0f9c253841886cb0d9c0138364975720fc6288b8f0e8a2eaa628c80b101217cc5eb4c4f8cd219ac55d877115852f962808be4971f0d745c74c4d896212b434a4c4b89661052624c4b3083130e661c8c4913da1b345364c498db21b2c4fa4c478efa1ee2622ca8f0d6a2a4261ccc39155d310661e87490e963102621cc3d0e8e1d14620cb2f005a30fe1ae880a987b201c404835b165d30ee16b8011016530e653986d313f530de61a8a6f0da627da61ac6b90d7627b2597c5e5165d30ce26d84cf0f7130c63bf84f90f7130be179816f01b130b62ce866498570d641634c2985aa1f6a613c28d03e530963dd8c2384ca1ec2610c1bf03e1307e3868694983b104429e4c1b9712266a60cc2410059305e5c48528982b1fd4609cb83135530463af8b94981f140c3b887b0981b17ec5f08c0b96e615024a1c99f1285302659d8540927f26ec49f4c0785e21f8a602c241059123f601a837f111a260c47e4bfb86c20d7c5fd4b798a062de2601c5df101930060d78bff8e5a1a5a260c4bf09812ff621c846a973f0b9c5cf4bfb8e8a00b24aac3430589224617382990791218e01a88631121217e446885f12aa181a5fcc32b060d2fde49b89af12b92fd63e3852697e72384183886711e12fc61a7880c97df03cc18e4bed8e8200b25f5c35910152fa63b5881697cf104434a4be58e821eea5ebc74517ad2c0658088e097c72c0449c4be18bf6206a4adcb8312b52f7e136803c9663219c4af49b9966226e25eec8df12092f6e2ff8bd98c7a1306260881691bf26bc46f496d935e25b25ebc7470059229e4b188a697ab0c7c18b4bd38eca1aaa5e8c40d0a652f3e433899c979b2354455c9a711552f2e4ce899f120d2f260a48396978f206c2658818915b26a4456486f90de23725e2c5410992205a5e1c761102d21be43789b910352f0614c83d0977f0d3c18b4bbd835e1a5a5ddc41300592ee62858526918f0c943fc486990d2231a5dbc7c911ba26ec4c54bb58c2e2ece24485bc9763182c2dc4baf880e14ca5d6c74b00592eae2f888069753266c5d3c9af13592e965c188dc974717dc40d4ba1870e2c3a5cfc29907a52e765c982b49737122c2de4b998baa16e2473c86d11cd2e5e14c81f2972b21bc4dc88189727237c4328b9193361f6a5c7c35b005921ae435893a971b0ae449d8b8b92c623925c4c9af126d2e1e1738b85835e07b25c1c9bb13712e060d782c496ff26e443789990fb5230e4cb88c296fb0c14476c86f11d92dee418880696f310442364b75806a2dd44444b778e6a20225bac859115a037a5b9c943133e26fa5a5cb4b11bd2dc645888cf9306233a5b7c2a106560ad25b6c2cb16d70d5c1aa802c96af12a45ab4b6987b2124423a83fd123a269c4874b678d321a5c25a874300592d9634c8697096a10525b1c2150e152d8633587130ddd2d7e54f86bd15452d763ad8a9e96b712ac2dd4b598b6a2d5e255880696ab08145a9c0f100792d461028318969f0e3c1c6803c969b1ad45514b4b935e266a4b9c98912e52c16582800696930c4c2de4b4780ae14925a2c3ed0d292d0e18b8b41829216e259fc00f167b03cc2dc4b3b966224fa59cc4b70e052cde2f2802c966b187c30e803c9667215c0034b3190de24d258cc00703362c62597c5e300592cb61c6831c96570d4c5894b298e0a1c2c1228b27895600b2592c48300592c8e4448b21804a216443e4b1f90a6001a58ec48b0e112c6e0038b19804a214c4d3887a962b2c544434b1784720c5258ac9a712512c4e39e873b00592c46244861d0b692c3e1a18316961b1c74585c3350fed2c262178b07890a0faa582c03510ae26a44444b03911200d2580c86713612bfe1f3870295fb10445354afb80fa14e257ccad70fb52bde52d86bd14bd2bd635e8a2c95e71044578c1af0d312bbe50986bd142d2b865708ade95db0b545104ae195c206bc575ca2115d30b7c4f34ae795021af45424ae58aaa2b5c299841115c72b8c546857714d12b8e2b0856514d52b8616782c515bf288416a8a0295bb2b745588abb0d6a2b2256ecadd15561af45574add8d6e1b2455c4adb951e158454e4ad795ae2b6453d856114f92b662b6855b15192b5e5438a970aae2a9256ac10d0059) (ReplayFast.packedGroup 6 0x1c4c5154db793e615dc4f64db5956a1b445004db3827a05ca6d8c2151ab21c126d7cd590e0536b601d84d90e16258c10b4dab8fd21f9c5234da989ba13641f54da7828e02826d2c4dd0889368e50f8da19a06206a6cfcac70e262ad26ceca31190e28ba6cdc75b0ddd36660a180f4933f267c5608713155d3636270879516bb00dc3104b318fd21f9452745798af226364c685770afa27524c6ca6b0af6273a2bccaa513be15e453a4989931a26224ddc147014526be5ae8aa093531b3436b8ab0934f279c16e89c8933f1c4438e8aac932f2a742bd89d6932b28ac4be8a02931b2634546856913a9264e29c811b0a65264614e823f131f08cc382498d8ac215ec4e9498b8fd2329c3fa871d142126265528a970ac6277a4c1ca0f141a158450c49578316255a4bec19916dd25ae16482c7048206d24b4c48b090616b420b853292cf0a8416881990569259624583ea92c71c0c11c870a92af08d40d947fb8aae1fea4a6c5591661240612f8d8c804b240401240079202001a462c901118921e64808878806b255c01a48b992ae22e243bc95710ed236e4c188da9103260c44048619306218242ec98310b9235e4c188d6911f265c44742ab932e0aaa42dc99710b523a64cb88e8917b265c45e489d932e227244bc997112d21d64cb88748cf726a433d4947935225f2499c9a91299232e4d488ca912b26a444a48fb934e23ea464c9a7119123064d388c0924b267c4924923935e2632442c9af11090f8e4d783e291df26bc477490b9376248a47ac90b11e922a648588a8911b258c446493192c6251a266c9890999128e4c484a28463262411847c9932a1f22493c9930f9124964c787c89247262c3e4492193221f2233dc9650cf524364b5867a91b7259c33d48d392d219ea28ac9330a29223e4988514899b2494266488d924e1332251c9230945221649084a287c724341f142ab91b60aaa118c8d3046100d644780349103223401a4025910a009243fc87f004921864408024800f2184003485d90ba001a42dc85b000d2be657c8aa4988720fc6214ae58fb22b926cbc7ed10392f4e3388bd29b2b0be46954d2185f23482614c5611851364e3f28b0a9b231f9440c4b618fce2d82693c2351a4d34b641d8d2c9b1f0bac4aa4d0985ce342266ac4a719a922ee0d081ab0431214e33486730cea001c0ce8853134e22ea6c6c233053d362e0ab82d30751362608e85f51b0f00ac1b64d85802e03626c1c4890b693606331865d02de16a26bfc4890e0535f60b483d29af7138426987b89af31ecc26a87ba9aef1ad453f4d758d9e299a6b9c4890f0a1c0a6b8c01708d5256e665895b0c7925e64c48978935b26b43ed4d6f81d616e26b6c01701b535ae0d681f49ad32dfc6654d678dfe16ea6b2c2b511c3267c4704d4b835a1a5a4bbc9af12ed222608583cc90fb1f946a68767006a22244d4887d1a961c6c38c80249ac7103c34e4d618e6e1c0c2538694935b26b44cd4d5f82220c5a6aec143062d356e02c80ae9ab31cc4399802c9aaf2c4c4044d55841a0c526a9c1070ff1221e44380349aa308e410c4d4f829a18fa6a6c5c9067a1fe26a5c7f70fea0cf419d85c700493526300881a80c3018419e82b69a8f041c15b485f90be00d26a2c18b0629350e3ea8a80910700944ab88829a831f9c69fc7110fed34f632c87ba9a771ecc25887b89a7304f41e84d37974e250269ac16d079d34ce3f287f690af215c0034911932e2442698c213062934be02b82b69a5b0d244044d2b8b421f8a694c051021a021a693c18b036d349600b80d09a47063418a4d21802e168406c4d1f8ebe2a024d6c9af135a1fda68ec765102d346e2788b15962a00d268cc2150629345e20286949a2b04dc08581729a27059c078814a9a231ad45424d0f8d86299a686c8491a17140c3dc4d0986862e02683c40f0d292fb618e8315021e2ca23a7c74317d91d363a6802b0e9d24564d389149a0b2064681c3751441340601480270ea133fe2ef880b072b16e42da8245021e2d5c0164393872a00dc1c94cfd9362257c2e487f9020218e267dc605103533e64f98aa3155229041408375074d33de21e84d109be1ed267ac26b04312e763e08b9c99e717cc2f8802c8bdb17b42f7802c99e317e431e84bd0a8133be014802b06c533b62ab8c8899d7291c1928a5c99d312c4282498d931a1f22225c44b089218da673c1a30d2d339661b8aab14da1b1c4fa4ce3851e1e043dc4ce1847a0d8a66fc2a1143d33762c1853699b71ae45334cd98cd219ac55b4cd7821e16ea443c9a7110d33561f3848c99a704645eb49378f9224dc2a04cd1806a02444468983113d333e15082b4999b1f9c38987f499971f946394cc98fca1fd2663c7f5198b2f8c2914939933e24e24b7c99f12dd22964cf88a49237267c48d4cc38016014c63d4c1b8fd620624a2c9731289261e4c489869717306c291493b92762e2c15b4cc186ea206265fc75f084a302c40b4cbd86420a8415b488b911600d265dc44d0c6d32e61b783c8996f256c31c496192c6258265ac7e70e221fd2659c00b01e631ea658c1910d3132be16783c915c132b6205869499571c343da4ca98e1a1a5a653c7e906561fe2463c7e9118d32963ca87029947304c3fc4ca18fea327e6098816993b18e43fc8c9b974e257264cc07705950e7e1cf8638933b)) (q (ReplayFast.packedGroup 6 0x2204287889f012539ee1508ccf05720c7c032880b1cf20f2c11f8b2e9cf30bdc4e44e6b937e2384667831f0642202c4048e6f1cf626fc4708ccf063e2024190880b1cea39ba6eac9e7033237547388d049bab279c0cc8c390bf617fc30085f71cf6375261fc5e5187d37564df88e11c9a26f4477819703260a846ea837b06ea222c58183951cde202418f82b700be39ac72d4dd5937e23847268e791baa39bc1ca4e7990120c7c5108e23938a21b47114c3993ce0a8440b89bf138a23844368e1718720df44428e79199e0c7c40588090b7e39bc73a8df11cf731043e78a8e9cf30df440b81991ce239de4e2886d110a288261cc9e71872340c739ce751ce130e64f38817137e26f447789c510da39b44708e4d054230e418f8ccf056e0c1c0cc805f01be22c473982a110c217046f88d2b8f9e295261cc9e7102e26fc4de88ef138a21b473688e10542202c40485e51cde39cc15c80651cea2f5c6208c3913ae0bdc6954e758d9a1aec62187cd157139ce0cc8e71988228aa737c5e5165e2f5c3a58a5f0d9a2962736c8e11c9a0a841ba8321074e333c15b8307060a09dc13d819300be037c467c8af1162233c1008e6b90b639a6286867712492f760328d8b17ba0ada733cb131ccb082c3824471938a21b44de88ef137e23841908375199e221438f84709cc3310c4fd875d1cc1235e2858542910b0c840a883a88e3f0c9c150819b044227d41828c4106ea27aa238c9bf11c239344e2886d137a23bc1508375064237541d38307060a333c15b8033008605f406f88af116222f442d88d710c206741f982830b8211c438f84ef1109398e28589249cc337cc4fc4e4d85420ca403382b69bab271443689bd11de26fc47082a106ea0c841838305056e0e9c02180df04963752437c30310de1fb43f78a0115a62a2c56385df19ae201c56887350da22ad2437ce4d10de28d272fc13d079d37de6fb8a989cbb0adc07d8306892b1bc424a86f89cb722b446582010616396602180de9caf1ce434d4e4b8fb61b142b08abd0faa2a626fbc6c50faa2af267fc99b134a237c477886d1bed21be181886f14022a2c56885df1016201c1ca82450da22ad462087351c960d8a437ccff10de2a1a729c1590c7521be4f7886f0bf639166a18a7a9bf31b4453f4df785420dd41908e5299ff37dc67f82d905a229846208c4313522b2267fcdf70bbe201c7228dc70bee33fa6e3cdf70606206c1ba8dc71bf21b446208df518862ab46438aae9bf337e46218c871591371e2ef880b100e09141b18395021e04642dd853b09b2335439a872f1b8e2962722c5df10160c7c15089bf1c0e23847288a61199e31040cc8ab09bef177c405831f100e0a8418189fd072a37dc4df8e511ba20d745c78b57096a16ec722853a9bef177c1ca85f710360dd44f58df5188637dc4fc4e5191c22f3c15b87db00ae155429b4e4d9c9a28d2703c9c510da26f447789bf11c20a841ba83211c0d39361818e4d19ae2a2a726ce4d1ca227ba72ac25716e9394e15b8307074e362c1d4804301f209dc03588971115394643785fb1c131f3c53d439590160e54403486f854221bc53f8c4114a60dd419082d11c12206a727c0431c0921be4378a5318861b345424df39bd2178c2f28df29c9b0c0c66bc5df1016201c1228cff19ae1cd43a4802d1c97043c08c85bb0a76392626c8cd49c8f2f8471fce3f060d335e2ef880b100e091467f8cd7023200b45ab85bb1c8b01446cc4cd7848a177c29b853b0b2a12d420b802d07ce335a62acc550fb5390e4f98e418d8a1f5454f4e3f91ea271271ec5c50b822c8271dc2d91c2f0a8470b4d438d8a350a636c193032e31b271cc2d7171b01945c68c5c9c6f0fb434c4e358a1a143c42a4c5d8ade3172719c809101617cc5894e318db629b2716c6971c5a295a717c1590c7d38b60c88c649c571b1454f4e2989da18da713c14d079d38960c886969c47074c1d34e2185b21f6a70fc6990d2a090c0d94e1d8e7e1ec270dcc4d0a09386614083a69c2f0c9c0cb82b49be3155c28589bf138624e44a18df1124932c61f68cb09c2b385453e855914d538562ab855f14cd384e43689c49c2332fc53b4e0f8e7e1a5a706c28105a20e9a705c2f70fc538264df89bd138a2384477886d1c0f0adc1838d8b075203e402181231c0b037c0358897115d380e3388765124638064de88169bff1d643d84dfd8dae2b326fdc37d06f62c8a6fccdf5158537de64389fa9137215c44d80909beb37a42f985f11be72c4c5c788089be325842a0890f0c6d37be1fe8007800e244a487c3e1097a1494291805f0892125c4874ded8542248a6f5c85b115d37a6403880b06ba2c4a487c3fd121e245442a86750855379e1bd8cd09bcb248c4de4de382b2378643088b68987130c21580071231377e1508b8911be248c15c8ccf0cda19bc033805f064e215443d8ddd8b82376e1fc85229bb322d40ac4dd791660562437c37510de259a6eac8ad1605374e31c8bdb0b822c8a6e8cdd105be0b544f24dd193d60b645034dcf93ce0b6450149678642259a6e6c7ed1b45372e10387069b93134c26e846a9b8f27ac3668a5e9b8b08545f64dc38da227cc2b089f0829f2a9456489df0c7218dc0a9814f09d713bc2758b229b83117c3da4dbf80fe0d5c1634dbd93ce0b8c4e44dbb8a620f9c2dd4db9945e) (q (ReplayFast.packedGroup 6 0x2f12605c60318162fa21f8c9e71d1a0fc416b85c3194e0cac4d58b83136a25846e389b11286238449c82a11d1e066415d805f1d1617ec2858db50a853a3e74585fb0a1618dc2a0890f12150fc62e18ca7136a25844d58b831362238449c837b06fa0a841958ccf1c9a385c15b819300be0fc4746c5571d171f3c5134e7393ce39cc5144e8985b20a84195899b13322e9c46f88ef194e1fdc71d8ccf1c9a0adc250819300be146c43d887f10b6242c45588c90cee037c100830a9ce711c4711c5c3194e26c45e78dd514650fc61f88dc78bfe39ca1f8c88707e22c0a0a9c153140533e62758636935f285c3af8a129213202c404874b165d016e2b68887160638f402d8e6f18a9016e031805b07e321ec1f8885684f717ec46b415386060a840a98aa9154e27cc3f6827b14fa177c66b880b072a2a9418f85f705b2371c72889be84f72aa43f689f306063a2452b837506420b44484827b12ce333c54e8191135e20644e2886d1c1e33e24d7c6970e6a1cfc3e689af1545181e3b28aa084f70b4419083750fda0a8446e88e511be23b45c1886b120a0c1c182881910360ea41d3812f04ae132c07c827b110e2c0c43188b310f622b44ac815b01be181c032855d0a26320424e8526921327cc5548e8914ae0b441908375154a3a346328e2313e62aa47448a57154a1fb41ba82d106421b4454e85170606206440d8e8b15ae2be448489a50e7e21b467c4e8b9c862a92484c4cb06421f6c74589a502522422746caa50a2e239c4d28e4315f13a266208a9d18861b345514e7595461d74550415382a628d2738ce3d18ba39be286850f10ad39b602380929bcf063410b4db586fa379a61fc2b318c921be2b687db1336237c70b8e4d134625844cc8b830fda064c1598c3f06fa0dec40a828482a721bc0a987ed0fde2b1c5008db515a21f3455f8b770d762ad25bbcb770e6a201c34b8241165d36d63f687ef158e280416c856d0fb6266c46f8db514ca259c6328ab50322398639a86969b6b1fb46208db482a7054c51b4bdd86422f726e9c50b153530e649d8c808a3b1b6c53c41539872054c28e89fd1ba231044fa8c430d9227ea28ec153187211c616c8a3282a730e40a9851d14661b4473842858ada39d40ac8dd284b70a842b687db1336237c15c806500be385c72689a312c226645c189a110d223bc40c881b0c0217fc12d8471110e2c0c43888b311aa21ec4568e3d02b2037c31f830d09da13bc0c08013050a076212dc25104ae096c0ec830d01be1b6c457887500251a0629386811215377e35d8aba90bb1b4c53a471f9246149c1ed88d288e315b43ed899b171211c2159c56d0fb626645c1881b0bfe180440c899b11be39344778b8903260a8438f88ef1712065c0c981990542170471e8c6d11062c0c49187690eda095c46983db060a0acc293471f9d121c7c286852307b6248a38fc85d10b622c444580df1cd9147615089fd188215b44fa87db133625b446f871f0572377c3e1851d0d221c3461e471f8ada1f6c4cd88ef188227d438f81951cc230fa736c257061930fe2b687db1336237c726899917062e2440b88190c0217fc1bd8471910e222c581887b1c7a0fc4744885a82a730e42388c3f02a617dc30085ff1cde29842b68d05102a1b447368e8b8fb6266c46f8e4d11de0a844048807063e16fc18383051caa3a26287805f18a90fc628683f10a453a163688a329cdf30e423881530c0217fc1ba8c3f103239bc740c56d146539be7378e7f91ce269473dc7db146539be15083750642393415b805f14661f6c4cd88ef060e39541824153987e0a8440d837d06f60dd4530856d0fb6266c4d188df12c2393470b8dd31cea05640328153056e39bc18f880a9ceb22cc45a88871c7a39ce260863682a7019415c819302a530fe4df8bcf187e29846eac56d0fb530fe4df88e1138a21b41ba8321074e074c6674471854227f44f5856d06ea0c8423887db1032206c4cd86010bfe237c4778e4d056e0c1c182805f1ca930e64f38c3905a2288473989e6987330e46ea8c3d187e39d44f34dd593ce30e46ea82a11cf617dc2fd88151d0a39fc47889071d02202c18f8e87860e3a0e06e85b89d031794740832117ae3a0a742c3030eb22024403831f0bca333c1b188df047a08dc48287b30eb23a0c52f875d0e0a2972741c3a7050239da73dc9e71baa39ec4f38e7f137e3682740cbd7162639aa73fc8e1199e0c7c1908e6f101539ee1818809063e333c46e8e799706368a6eac1991cf237540cc8da10bee180473d8e6d9cda1d2c59783949cdb0e542f28bd71cd939ee0cc81910606202440385e506c639ec34b8a589cfb1d7c52d4e7b901208f418f88150bf61d6473d88df120a0e9c14087b31ced39ee404823d063e065c0c987590542393415b805f0f6639dc140875d0ec60e9c48288ef060e0c145b8c0df16e2080273bc7cf1529054e4048807063e16fc2b78065056e2394435896118ba14a431c86371c6a054c24b887a9bab066473c8dd506fa39da73ccc3d187f30fc6208c431cdb2c4c557875d155937564e2886d137a23bc4df81991cda29646ea87350e7e39ae52e875d14bd37560cc8e2514b130e64f38c390bee18042ff85fb1baa39ac40c836f06f634141508c3d1cf623944538c3d072a16fc4028b2f047e0f2c1e78e79029a15bc0328e39015e) (ReplayFast.packedGroup 6 0xdec1be82a1065617fc40a888b1606216c5908e5b08e61c6433b86ee81270cac15088e1056e0164030897d1c2e333c1bd837d194e1fdc2e3851510f6220c33f888712fe17fc049830b11ea271440b887d0ec21ca2049c8e100c2171c43d88870bfe2324430889f0326229433d8201124a21f4374851107be205c04989c1099a18d40eb80b08983238419582a1056e1f6435089b512c213042e480ff0c7217ec74545838b0616644e944c18d4226d44b089ab170623b44708e1706ea0dec1be86dd0bfe371c26085c71bc618f236ec32b11c2333c0c9897d05420adc70b8881006a2c0c44c88b712ea2c8472d806b02b2171c022863f124a13ac27686710db91a8619588e1199e064c15082b71c2e0dd41bd837d194e35343fb85c70a2a21ec5908861119222d444c815900d6011444389250bfe19ec18588f311ea25844e28bd88cf71b9c100438191e226c44df83ff11ba23944538381194e171c19587f71a9a0fc4228c81708a22fa4273c7cd145911461bd837d11022c0c45884e687e30dec1be82a10bfe17ec3148881160622c444f8b21044a0c2c06f8e6d1ab50e061ff88dd1362329c2e385bf06561fdc6a689bf11e20dd41bd837d07e211441c0881709cf329c2e3832b0fee35341bd837d05422c8443e82250e4e0c2c06f804d0002000c48586a10cf511461bd837d05420cac2fb85ff16062c841128e8306150ffe4d8845080270cac00989b111c2333c0c8897d179e39ec51983ff0dae03dc27346e58982346a318c4110d39139e5158b6714610ffe19589b111c2333c0c9897d05420adc70b89b512c226ac5c188ed13660dec1be83ff0b8e189428a8b2110f6205c1858b031192128e3b3820087ff15ec1ba837b06fa0ffc59088b5160605642ff84c10c750ffe2bd837506f60df4150832b07fe205c21684e70ece18ec72d8dd8885b220458188991cb601ac0228043124a1bac18543ff8aee15ec1bd837d05420cac2ff862b1102218c58188991226396c03587190006011402183ff124a0c2c37684a2883f1d9436e401386f60df4150832b194e35343fb85bf0b8e004c470891b12862f3c6678e17056e25f40c98b211106218402b89171132107c2aa86250c62114c2bd806b00060114492842d1605114e29b8a86885b15842bb86c5085a234c43e86e5102e22344e1441f8542385c430889906560adc02b8b2112fa0dec1be87db150e2ac458185ff0a6e14ec1f6841114ea13a44348059002219fc20f845290d32a1c03589df008a01042c28543152d004e00988690af628ca434ce7f08a326fc4788ca70b8e35341bd837d05420cac6678e170a2a064c590888306162c0c46885ff040221f440b4013994e171c2df8d4d08a2004c4ef89d10da2275c0de85550d5226320dec37506f60df40de4451994e171c19587f71a9a11442b08a328d531044299467f999e385c0c98b1a88a317ec478837506f60df415083f107022c8470b822511ba0c2c49f80df03b3144c02385428027329c2e385bf1a9a0dd41bd837d00262a5c3688a8f15ca06f63ed899b11be385c5908b030bfe0e020c1c40b0a65004e4df88f1194e171c19587f71a9a0dec1be82a103b21144312881710fa004c18582251642220c58188d112fe1d841008729030e2edc4be4013902e0dec1be82a10656145447188dd10d2242c33f81970e4e08a40c180df0002000c3548be911a6243443b88c5037a004a354c0351116234c43a86a90025060e45788b110ea230c4408be90026060c0de467f9642220c581897f0ec219fc39445158542385c15b8861008622c406f4451994e16fc150832b08a1076665385bf06560a840ec8451946628943ed85851336237c697853683b326fc4788ca70b8e0cac3fb8d4d06f60df41508625102e21f40ec830b044a220c43088d104020004002851483b30dec1be804d01be22bc45888751186223c4408861000a2fa40cb8e17045206f44718869002707642288012870326fc4af88b507022c0a47fcb931c750fc64df895f116222ac44088b30bfe0e0626081590c7904d6150815306560c0c59883f1155228042e18ca7136226ac4da8939128623b44b08e7305b20b4416b8ad10f9e2a6c2ab850b19da32046da892507b6019c09a8307060a061c42d88af01be17f40918638826b155c1c081351173049c31c43818aae32040338ced07b636d428582a10702095418580df115e22ac44e885b1166024433781590a8a243c31f4381870223fc45c803502b233c2739c5c3194e26c45e788e112720cac6ea8ccf12fa2b440c88ab50f9e2a6c71b8cec87e3054c1818b3107e239cc5144ca985420cac12b830511e223d447089b7199e25f43fb819119522a72720c2a1136226ac470892511da0c1c18281870dd6080400f819701be017c15d4b7d9c2e08945be88dc8dc727cc150832b154a0b6457c899b13322e9c4778b830fee0c1440c870d0dc607dc3ac870515412be655289f30a2e390457c4e7385420cac2e18ca7135623b45c18307060a206440d82571ce6170c65389ab17062f847454e8f80ce0aea739c5ff0c02170c65389b1179e39cc4fe8e819b9e3752739ce811ce53a361508e4d056e017c06f4e738b86329c4d888e112720a841958b03115a36d406f8067057614940c98e6e9b6b143c02f852487e30c0c0a98b311ce60fc45144bc58c06)))) (q (q (ReplayFast.packedGroup 6 0x8c440d414f806227cc16c8a7d0fda06f45728e211336237c477825b10322f1c1f88321029d0fc615082b7060e0c1402f812f1ca9096e4f9823186ea053a0dece4315b1053e52b883f0dae2a8a02dc031029e06f44f387ed10360dd412d805b17b1065e39a880c80b70b5c3f6881b06ea0dec1be8817054215bc2e285c100ca016c5678a61107e2b24643876115862c0c71e8327032e09f470b88e311ba239443583f10f3608c21f8c75903ee07e43828e6f0e6a1a04558405b80ca15bc16b87ed10360dec1be881705422c7c47f899b1712237c15c81990326016c4418be90ece31b438f425b8fda206c1ba825b17b10a161948d4684b7171451987ed10360dd41bd837d0ada23fc14241bd93ce18942ff86010fda06f416b825b15122a1c5db8e2085671284590425b85ae17fc30085f70b7e1fb415082b3159e16e406e825b10322f74530883f15921d8c5818e3d064e2fcc70b425b856617042e282d70c4a189c2ff87ed102a24344c68e3d107e0c9c70b8ac911c62374472827d130e23b445383f10f3d06f65128a330c4a17fc47f8e3d121a096a0a7c031037a28cc4f38a250ada053c43741bd93ce06f45128a33056717fc300805b06f60aca0dec5fb037a391454341bd946615b457281bd04b70b642b68e211336237c3f68c3f04b506f616c8e21134625845e785ff0c021fb41bd83751a0628d441f8887037a28c445984ef1c5d053e3f6881b06ea0dec1be82d7029e2a245438a530af62c7c47f883f1336268c54288df12c2319c67c414f85ae1fb440d837506f60df440b82a119522b3c530883f15921d8448688ad029e0c9c0cb8e171c7223742878e6f11da07e4185801f01bd053e16b856f00ca02940a7895f127223847388d0583260ae2654c56f0fda2c7c02d89a312c2371a5dbccff176d319e150832918cd2f761508bdc856701942b782d70fda0a8458f899b11be0acc15c405b80ca15bc16b82a1163e23fc4cd8b8911be0ae40c9805a97b32a245438bb794a620fc5bec6d715092bf60fb870490df1fb440d837506f60df447f8ae5050b38844d189610509096e16c87ed10de096a572c2d90fb62d2c72648ff85b223fa4cac4eb1c5d263640a89518fda341248dc9e1139a20fc4ee4917865a1fdc1128304921b0df41bd8b0291e715ec3ed40318062280a46dc075023d234e40d837b06fa1fe43fa86371b8e0cb424d8b22918b0c1418482a901bd227e2cb86a8911f2f9c504488d894a1412434c15707511bb63ea8a128dd31b1450946dd9b8e18e444380ff1bad18d608b80da808f04ac02380de806300c451b40b18262049c0584515825a1452018c031145111ce150832b08e626c44d588e111da2e0c15b83071032206c5e380fb008632a40978b7488e70a841958ca70fee128423983df01fa041c18382b70947238447843df8b9e054e430894e826b29f4150832b0da22a7409a89b111c22f3c15b87db00ae155436d8afd0a7104d653e832b0da22a741508ca70fee16fc72888f10126041c15b88e7134a1f6c2aa86db0d5229aa049c4a105420cac2e7894b12a2253c45580251c2e089438d88dd0616037c0008003009a1b1446d890a806304d40a9809313ce0a8419583031662289401882d905ae128c40d89bf137a23844a188ef060e0c145d381f701ba0a8419583031662329c6a687f70b7e171c1128a3307be14dc29987cd0f9e36ec4e4805700e216e42dd82bb001e13640c88621031e00dc0e543df8aaa160c43f8861112e22c41ef44a38bf63a2c5194031944a0a8419584ed0c6a004627682a10656329c3fb85bf0b8e11cc251881b137e26f44e188a511c223bc4b08ccf056e0c1c182819300ae010c29b8555164221fc44185151256225c468802f006204ac091806b04021c4400844a3894613b6150832b09d919fe150832b0c6a19fa350c57b163d19fe150832b194e1fdc2e384730946206c4df89bd1386229447088ef12c2333c15b8307060a2c8443f88830326010c28a892b112e234401780310256048c03582010e2228cc2bd80108c6b26c44d588e111da2e0c15b83071036010c30080df115e225c260806a802318f4058801109e10f7e0ec806b01be0aec09581930a8e150c1ef885a89db35344d889ab11c223b472e44cd9a9a2c0403044c18bfe1804150832b094626c44d588e111da2e0c15b8307060a206402c8e54894717fc30082a10656329c3fb85c708e62c844418b0312fe128c40c89bf137a23844778515060d128e150832b0ed2095c3b183050e5223c4470897c88e70a845be4451950e0b6422887db08e3350c56b445185420cac4cd8999174e237c4778b83194e3534183881b0b8e180428a40938126279a216c9b512c218e2048c5c71c51012e2a3854100960242049c1350606054c5988093085a289416b82cf139216643f1442d82a60c0c598813508e2024a20fc881085a2264000806a87ff0a5c3dd4381832e0aea0eac1d50575024e009809307020cac15088e1056e015c2aa8a250a72265474584110abe288a1c0c8f1136226fc1ff8ca711ba189422840938702130419582a111c20adc02c8061199e064c4be8e170fb20dec1be8093136626ac4da897911da2e0c4b081d7102e107c28a887b061623242518886883f205c1bd837d05420cac2e38dc70c6e00d458184eb09da25d420f8e5a83af) (q (ReplayFast.packedGroup 6 0x25843f689ab1706205c4d888e106ea0dec1be8231003e008c19385150dba28942b5858310c61c7c497863b0f3a13c22c1c761146114562e18a24846313b44da89610fda26ac5c1881705420cac4d888e111da1454118858300ce07522c1c7ed102e0dd41bd837d11c6233c51842318fda205c1ba837b06fa2a146438761121a220446588b704622f743ce863a8a2b172428a441f89da26d44b089ab170626c447088ed16de385c0c9832b0542238415b8583083e019c704441f8fda205c150832b06f60df420f805f11c6243472d8e6910ad238e3b584e6883f0dec1be87ed083d160e19582a111c20adc2c180671449160e3f6881706ea0dec1be85150dba155c20fca850ec2107a28ac5c70b8637ec3b08a8489db329c2e188e3150913061bd837d06561fb415082d7099a13044d889ab11c223b45c18b6f056e385c40b819300ca2a1464387611cb62432260c7ed05420b5c266837b0656329c3fb85c70b862a1438887231bf6220c3b088d1102e26fc4de88e111de2dbc28a8b708023017419587ed0542145c65485830c02340c2608cff09da00444d889ab11c223b415b8e4f060d33fe1688a2089831fb415082d7099a13022c1c5170fda340c2c1881a99f314442a04ca9802600c44228c6f9462238e36084e68dc724346fd86e304fa1c8c47189870f3d31b602c819303ad30fe6538c9b0c6d2fce15b8ca700ae16fc29b4bdd803e0a8407f80f905762dc61858193040113ae1698bdc80bb279c009803100ba13ac51a4af98d6a2aca442c50b0a8113ae41d883715f226fc4de89c511de21b444284eb1441233e58188811c7a22dc118488591c21fb41508a8514be0dd419082d1110a0e9c15b8ccf060e0c1470b82770086064c4678e8c95f31fb41508af917b218042fd8d2b06ea0c84168828110320e9c3b1875d120e241447088ef1c2e0adc6678307060a010c07d819316e12f663f68da095f31fb452f837517c239da44ac7cf15211b8e16b8c671c2e2c82275c37508e70c84706438186ea206a02eca3509d6004c28b87ed006220ec41b85df00ba206444a838080bb00c4009883b0a2e1fb4181875900ba11cc2c1c895144111ce2ef881b17c217dc2c185b50b7214dc29984a707ce053c03d807115aa03d401c800f1cce335202ec5df0062004c41b883b0702177c28b87ed112a017440d80dd18c50e062398a5e864f0a84193838089d700c40098a3506ea20ec41b8a5f0bbe11ce36c86cd14a22964228c5950d510ca626b848c826b13ac2da4013802628ca02dc72d0d29004e02d87ed002627cc16c813514fa2be4371837d06f63a2209ac51705b21fb4239837d0269004e6e789e700b619fc3f683290026114233fc5c31baa2ea465340138fda388c009432980b6145c3f6801309da145c3f680130cfd016e018805b137e23841948aa713e62a9436886d7153a2a8c39f883f1c5911c64ab87088653016c194847114652ede3ea8ad688e326fc5e784711d0227ba238ce210ada11c20acc6390c6e04940ac84ef1bc126361ba891b8642362a44fc7d514590ca602d89bf179e0ca44ff8acf05b2392a194c05b00620ca451948958fda0b4470343298bbe145c4df8bcf0fda1a8419489c7112a27c42c28dcf1c0e1f6c4f58db7107e1aa43ea8adc912b1a844e38c2913d620fc4fd86d50d9227b444f89f4865326fc5e786a10bbe145c3f682a105b238847038e510aaa15dc18f86d10dae14dc2998329101a246c03d841117ae2aba02dca29146628d402d89e689d7050c2dd405b8dae016a118c4eb1ca5016e018805b04611c7e0ac830d910222da118c7ed0462206a142c63d093218e20a7c10d00a2020202dc05b1465017615083211b160c1c477890480b717ec38f805d05b615ec3ed899b11be23bc2fd85f700b61fb415080310606053c4f885df050a16e42c080dd13da22541838321061922561ba830d93d620fc36a89fa829f017416d857b0fb6266c02d87ed006223fc4c6881905b6237c47785f70fda0a8418185df050a16e406e830d060e0c7c190880d04ae17dc2ef85b50b7217ec2ff8601112a2c0c0a788cb152a1d74549820109162c4c0bd8ae581d2003a44ac5810dae22524c6c57b05b61f6c4cd88df00620b6c2fb82a106060a141ba85fb131a295441f8ad98dae2a524c6c5810dae0dd444ac6db065121be510883f14610ca6528883f14e501762fd805b00ba0ca438fcdf713fd1a063628abc8653155401889e70bee1fb416c86d704620a8418185df050a16e429b88dd01ba04344768307063e20345eb8a30850b177c29985370b7216d402b810d00a203d41f384a7056e00e418f848d04b72c4c406405d80b628d402e803113ce0b64710899b11be06f447788ff0bee16fc2dc80dd0bfe180428b87ed054233fc12d8819060e0c3418f8257101a2c0c44a88cb029e28c43ae82010002064c03582b884b71b5c118ca31107e340a0dec2a1050901760188a350bee177c2dc85b501ba279c16c8e211336237c4d1896112ee23bc47f85ff0c02145c3f682a119fe017440c8307061a0c7c1948257101a220445b89951462053e41f873f0da2296202ec5ff0c021fb41bd8815121a220445b8a21119611bc150883f146226541948ccf056e0c2c0c9805700ba080429d8857094e19dc3778b8f18dd016e3f6803100b62a9c4f98aa5029e) (ReplayFast.packedGroup 6 0x38b618b82370639094e35a8abe83ff094c0c081fe9aa30c5c18d82691aa138863e282b49bff36ec2ea814f0b7225a42dd4df9827a05c26fbc49107f531b60d787390e6e0b141648c67823200b2627c66f0546249258cc195163130ee19d87270fed2ff633782a312452de6174895491ff04fc04e485d80b20a9415b453d8a6e14e408e8bba8a23005c2344439881a0c9a049ce4b0fe2388c27683030a220d944248439012614f455888ff1bf2167442e48ff8a7a2ac419587ed05420b5c633897d11ce313c734453d8aaa37dc6334093946619f42aa837b06fa1fb47108e890aaa38844cd8ba7194e1fb419587f711be0b640de88ef06fa188c04944399d0a28ac51984391c96144429e8e3905b2388c27683030fe20d9442487ed0a0631b44d889ab179e2e0c3ed86c50ab623fc0b786670cca04742fb836b102e1d0c6ff48ff803227645fe89d28a7b0b6472585111c72388c27683030fe20d9419582a118da26c44708b6f056e064402b8a25082214f434e85eb0e9d10e671184ed0606392c3f8851106ca2124195837506f60df41508623014a0b5c00c8439169601940eb88dd11ca239c49f88a7136e329c71685bf0b9a29d42b98c3b029a057433088b30bee182c4438a970846221221cca3309da0c0c72587f10a220d94311843911fe15f451144399c4613b4052801905ae140c5bc846b1c5a26c45e787db0d8a15a4540843914f538b61958e230fda13b465387f70b7e1c3472945119c9614447278e2c989f26dc28187f70e1a313a727ca330aaa37da716ce6d146638b471cc6db144538b668182d91c960dbc71184ed18da26c44708b6f0322393a70bc5db0e9d31b62768e231092140c19587ed194e1fdc2df870d0cce05bc00c8e528a23392c71184ed18da14446334df993be1b444eb4c679bf2163c73445118aaa0dd4311851114c2294c2c988ff1399144633e855506560df41b787ed0c4621242888e67146639c471045118cfa1554195837d0fda188c16b8511150e38844cd8ba711be23bc65387f718ce024a288c5550c4615fc47f8a971cb60b5c19582a118ce2dbc15b81910326015c02c8e17194e26ac34b874f0bd6144270bc2a106560adc02b8b6f032606443f686230b7e385c3fb89ab0d2e14465c188ed10920dbc3f6872d0e9e2b0c0b683cf023e1eb406e8663061617dc40b87670dd62434485851110ad385e70b8e2c91ff0b5c19587ed1c4223fc4cd8ba711be329c3fb8c671c5b12841ef4c6d9c960dd471184ed1c5a31b45308a530da229647378e389ce3266c5d388df11de329c3fb81bd012539be20886a90b7e17ac653874f13621a74470819116dd38b67168e6d9d0a28aa734ce6914ea1b4c5584e698da238c26fccdf9150d38b671184ed06de28947168a230db628ca733c2cf05b20f340b789de9c5b140c4248b79003238b40b787bb0cce0a5c72ec5eb0bce00b25d8c14f1761396e47389a51c4228ca72ac57d0ace2a5a729c8490a0611ac33387bb0f62137c0b38e51852200f2716c74f0bd638b2727c6970e9e176c7164e4b9c4628d46218d02989f075c46e8c4f0a161b4c54b858714e9313e4858c4f0f61391620986949c8714043334e418bb21cfc71dc83d100d38b6424874f02da38b271cc6db14a138be14b87b69c5b0f3c3d686669c5320f43058d2e9c4731bc4f34b4b8aea019458f8b4b056d38362ad88d6844305f4110820082ff05fc0ce4e099c4a0aea6fec55b0a16150c64687da98df31bc6fe494991522522703c62307bd37f651886d7146537de1bd837d0fda3a247104de991ea26da6f0c2b700ae36ea6ecc16f0cc1261616989849baf142c4f74dbb8baa14da6dbc3e909ae10f21adcde90bde0d6a6d0c8411881356e36489f49a8f1fb41bd876310312eb63a48bac9a8717a429b4d2f8bb20e521adcde91aae0d6c2f64d2b8bd2202a67fc671124532a6012892e809715940254c838db629ca636c2d905a229825eec5e90d512dc603285269603163c2ea86a8932b069c01648e39196233c43d85c70e421fd2467c5c9065e1fe2465c32d11031c8c3fb48758d82284a371c5bf19051b7616e8157075513b62768a028cf714cc315c3e7094e105a313c14f0a75160e0d38696885b10b465344ed802228da266c87510fd10862108cf889830554083863887b71044193c5810a650c366fe8a0084fb161429b42318bbe14da0eac30d02b501760c3867a8063238415b401381fa0f7a008ca2913ce017419580130fda0a84018801103aa28942e18ca7135623b45c1830710362f1c40c812f054226ac476830504ae0c1c4d888e1006a220458188d1116239042878e6f01be064c74741f99602329a0eac1d51a05075e16b898483ab211411883270a2a289451882a10656329c4d888e1135623b44d98979130e24e440a85ff06f60df43f6890d111622b426081d500be019c06f830b03ae1c8c13e81f90f3e39bc42d862b124a0f6c29141d78542329c4d588ed0fda0cac1be80670bfe2434456805f01be0c2c1bd8881116e26c44da8961136625e41ba81d7132a061c28c892489830a8419587ed16de0adc70b8e4d0326017c0eb441f96020ada193c7ed05420b5c266832b064e329c4d889b3135623844bc88ed16de0adc70b8c6c864f1fb415082d7099a20542ff85c70b86189c3718a848463130420f84ed136a))) (q (ReplayFast.packedGroup 6 0x317c4e946cd8d9a27da487c7c3121d0dfe19a837e81270ab4049478f87363732008c2ad00211e363c6803b0f1d0dfe19e837e8127073c0494b4b8aea2d2a663c7e7198d245e3f48916802320440084e038fd6380a23cc4791ea10c263f7830887031fb41c04c5f85a6317a467c7e9119d232e3a08e4489871fa446543dd87ba130a6d6c4e11b593eae3f48faa9bef15fc6a143d987b237da7e4c7cb146d0176112805c9bcf099c6f3443f89ae10fa78dc18b1e3523fe02988fe9f8f01c402a4fc58692202a7dac5c31f693f0e208853a9f83170c6764fbf80ae14a27dec2b5057a0a940354fbb92ae0c52643c5fb190d3ee600480809f6f163423648f98b8623e46644fb58fca3ece7bc8cca9d631fa47584fb18fd20cac7664faf8bfe2fa27d6c07d05da0b227d5c32b0fed3ea60d782e705893e9e4228e0a9f4b062c0da4fa38b2e14da7d0c2150e093e7e00480869f3b0bb42cb807d1ad9093e1d483ad049e0a0a7cdc00b01013e6665188189f2f170c6644f95993633227c9c5fb0a16170c2a08d3719913e46114822f07593e3e250849b0c7d09ee2ab827a9f1b07d40f98189036d10fe1f4843e9f171cbc4034f89839a07aa7c3c10307513e1600480f49f07206c09885428f371f9449a8939170626c440b879b19913e0619c8f7f8b9a1fe21fac5cb07ea148a7bec06505792f1649f8b8317893dee0d482ca9ef326fc4de8939174e307c2914f778fd23dd619287f69ee7020c1654f718eba33027b7c48b0b692fd623785b4916722cc0ad4b4b85b62d2c0328bf49edb08a41d34f6b81e60c6a7b4c89700d13d9e06580889aa7237c5d3833d057a2e746a94ca9995213c27b2c92b09e1331e3888cc69ec70c7c15e4f6182ae32da7afc5c319693d7607985ba9a0b0a8c6824f5b81b6036402780a2983f0fb460f87f49eb313c431e4f5780fa14da7aac1c103dd3d4e2358e6d08d93d4639b84090e06137c1f54f4f864a287a7a6c2990f653d2e1a783149e93046c625800b01053d1e10a87089e7f0b2416281191e7d3d161628f4386960d340164f4185920b1434b8699023212d479fc245005931b663686969e7b17ec40b8541099210aa79dc7f50ff21c84197887a9e730c5c18e811d046e00b279bc2ef05e2006279ac34701d6047a799c5a50032119a798c271073200e43c94f2f896e047401645ed91f617bc2f68bd712f70d4440448fb9016201c1a98bd691eb2c4c1b0880a8def14ec34982ca8c5b140c2c7865c89d3211427483cd02be00b2274c845052e0f2a1bfc32b06760dfc47d887a8203024431b863909d2040459143098cd61c5c0fd86f7061223d44bd46298c5a1fe4312c6290c4a2f2a316c9b1136e2f3c43687db0c5a0ea2796c819178e049c1288b029e57140c4248666930300944c087289d2b3a542dc4bf78aae019c7858bf719013ca627785c11e293c2e0aa85c50c7133e608c80808337066c78543d787ae33e2793c4b5082d3c962cb80809e47165c0694f21847a0a7a78fc2e102ae2f2a78ec10f01e938ee2f48e3a9e3708d410b4f1982260f3a0b9c11702e53c5e08d82c69e2b17ec31b4f13905e201a788c3350ff92c661fc83f3163104a60b88662815f15142638542811f023c2a18129015d0d6e420835a9e1f065415182b883f307e45b74f0d8f0e3ab2785cc3b06762e723d1c7a30cc5353e2728d4e9e13180c5f44f07908231f2782c76518353c0e2ec88069e0313ec3d84eff82ae02ba77ec7590e093bee2cd87e29df31e0c56e4ef786f22c8a77ac5c319113bce2da8ef189c21c0a093c1270252206a777c7e90fed3bb63f387f8849b096412683a69dd71f9c4d64ee98c7e12fc2784ee78e1a26b2772c7e105913b8e1a782ca99ff1f9c67f4ee186620ad4113c227074d3b7e2e18ca69dbb170c7534edb86620ada76cc8bd03393b5e1388396965b084c5964ed5866a0e9a5e5c7db17960ea2211c60308461502769c75d18351746430894f0ba13b461f9885a9d573aac40d4c5f866a01942e1856f056e2394470886b136214943df8c52927701942ae893b18bd3b3e42287e29d9b107c3fb4ecb8ece221a440c33b11011a3649387c910d6239c293868d05713b262ef853a9d8f10dc2334ec58ab61f6a761c5cb0fe93b061ec847491f32ea46ea48b98bfa22e219fc86111f20cfa471c7e911c53afe48589989d7b0d0c18a4ebb8fda0df46a44eb985b62d2a75bc55b1901126624b849919113ad6084810519013ace3b085ff102d3ac619589ac9d5f066c19882b49d5b084c3824eab978e217a660c7ed19811a165d386850fe9148629082b88d0b2e2449186850a453aa615c868f0a513a9e3f28c529d4b05240a183189d4719b433788549d43036c06b813902e93a7e39787029d3b155c0ab886518bd3a6e1fc83f316353a6648589aa9d2f053431c4e9589b216ea749c14107213a460688e8f827a05d26e6c5fb1b993a362bf85369d171ce439b802c9d130bc4742c07d058d3a0601480270ea939fe18f82ca960b109c2148b049cf70d7c1b0802c983320244038697023a306273bc35106a633cc01684b5100d39ce66b85df1016201c1a88353096a00b25b8c50b0aba2dc2738c0eb0b7539be281846a9cdb0f942224e698a06199a733cabf1cb71aec5004e538d6a2b32727c1110635392e2ae8c5e9c730c5c18e823706d9) (q (ReplayFast.packedGroup 6 0x293450d8a6312ce27fa895c02900560da2894ca59066a2842733ce67156915262a4843ca24f29dc3618abc933f1c447d5470f933e1c3c559512584da448e107818e8e1f2b143878acaa23329fc54086bb13dd43868709118a2432cc43f68a4ca23f206c40c90e90ebe43aa88eca4b147a3ae44e5511b84e209a43825119a1f62b4a85fd0bf1515445e7bb8a64a22b279c14089c8a22705240a085b6a22327a43688a42a21f13b47f4510d821a03d2571cae314ea2a5c2af8aa497f30a845fc510b8396063a884c0d701b2044c043491b953e291452d8a1312362762883ca4914be285c55184eb13b944162858a26a2072a142858a94a2032a0c3388a808d032b3c34089fea1ff2e3c40650fd947e142c51e50d7a1ae29fa87dc7e50fd62b1287cc2e91d0943de55687651555362e4cc89a5170621b440d87eb1452297450a8d8b13b541ae177906aa1eb2aac879c6bf14d943c617782c4a1df2acc55e86bb13fd43b65698a990bf62a9a86cd0d9151d43ae54f85fb1521094e1298ab4a1d32b3454a85fb1545439e55c842514e5439653c8acd0d7e2afa66cccd9155a19c455550e395522a2c2ab8a9aa1bf437c54d50e18fca1f9c56350d1a1a22b2286fcaa91f822a2a868cac3150e434455250dd952e17ec55250db93f62abc3688ac895b72b6c55850d98bf62a7286bc5c31539435616282cb05da020a869d0d321aa27442b18a7ca1ab155c2ae89d4a1a72a3453d856f13a543462e18cc6a19f288c51886bf1459433658587f514a6432e2e18a56a19312b420a50c781d6046418d50c5805a120c6d750c38e0a1cc46ac90119e864042860c26d072d04fe09f8053014542fe2b6855b1552182c54d50bd835e0b9c1664e439092390a85dc35f0e8e202285cce9519aa16ea5c9c53b0a66015c2aa8b93056d42de2ef8909100e1cd45d690b5821e0464859ce950b76335429d50b18802119c25283ea874300b45b583a0a15f06847fe4c2d8a0630b2856c1a316c942ae2c28f56a15306ac1664e1985be3862853c36708cd42961958fab1bd20c1a5bdcb7b10160d745d650a38a72264c04050a18c8e190c299509f851a07aa84ec4eb13b1426e2458702a13315d42b889cea12f0cd41d450958a0e199a849c2630f6d42463c387850079423e3dc87b1047e0a6a846c8bd10fd422e3a787b4a1131de441a8828a10f122c81650858dae27da741c8c7060e16fc7415083803211aa840c1f303e208ec14f507f805a104c299429d84760a7283ec4d1087941ee2c98e5d0a6d41e65d488c6a0ef00742d180d6a0eb10d42a950198c224062839c7771d970a3c3da4d5f8a1624da65bc4b7107632dc1e78117162e00b265bc4b7047e357c01643a38ed23b2a1d0c079058d0e7e1a78bf1058e01e45eb439d8ac217ec3f285c307421fe41ce8ec51332268c5c18961073e2f821cec5fb073a0e8c65b8be08743170c3f285fb136226ac4da8bcf170625847628be1074218e258fc575163d0ace2dc85b501d62c92114c3350fca241c4d889bf1daa0ea46c98c5304523cb408182b29aab0d446aa507193920b845104df98cce37e432e506f9012201c2f88e7a843708dc10d4beb86b20b144048beb048612dc3a8506d83461a6236ec83b1be90a0614086dca0d70684162506990162fec4035067842200f2832c347068a00b2831c80d20c30d4c82fc35100594176405880706a62eb282dc82d11f5325e1628c97059517b641e85ec9edb20645e3876e845708bc7b642278456089a82cc7750eee00f282bd05713ea1b1455550578d6e1b444fb505595661b444ff433f845e0cfa75fc50b1d7e3b12829c77b086e1aca828c5e1209f1774016504d848206da825c2d310b9412673d8809208f090c165504599e61d4a821c1af177a1a6425a8f3ea08318dc2608ca8a07f170c666503d96261c123d1c7a10f4540ee0888fdea07328b451990378d7a28c204ec04f013935760a48d5ca06b002c0048419005606da819c55f18b140c62ee85baa05f2b2c3f28acca05b1c24381826b042d40ae35a8a42a0531b144f4502784d2085a812c5e30bca39ec6ab48f591ea201a811c83b1be5408620886a90d2a1a644c984b7203f090c016501d8bf632fa80dc2f51d9d121e006848704314066241802d0bb6405e07285b89fbf04fc7ef50158cc21ea432f5013829205042dc501181d60c6a807c6b7142540363b28a14a017005c7ad409b8136003a1fcc14500a904162e185fb129a155c28587e5137e26f44e1893912862e9c4b08c891902150466487f91e2a0fe408284290e4e32a27cac7b90f6613943868f950c6d40267a9900783d20062802c2f91ad92236267888ca00702540074ca18fca3282800c23305353ffe6608c131eed3ff60e081f09ff71f9c64f8ccc9ff313745ef4ff784820c527faca051fe73ddc7f8cc1307013fbe281859b1d9e197417b82f5003211b423583e518913fb6254848c9fd7142c74c87f49fd3292452186b514893f9e521819913d13f9616889e69fc716f42da811101e93f8601385f49fbf014c07a4fdd8d721ad45394fdb8d7e28227ecc4cf094a14227ebc3670b7a16d40888fd5896617d2432c56f02ae219462e4eff80ca0b4c77f4fd382ea05dc089801701ad3f462228fcf88d211ac25684189f9b1aec4f84fcb802e07d27a8c01703e53916137803c9b9b) (ReplayFast.packedGroup 6 0x2fc40d88b2ea5533d0c18b52a789160fac38184df24594a967a38215031e1224382826f0f294a8e828853aa5432fd4377529f8b7216d4075847f00592fd62df8bf4a53b03cc59e8e2d062e16f4828917d023a12a42fa4f258a763c942994b099612003a94dc3451a4649021d0c2e907413ab63bb8eac9a63446c698517d8bae45f27fbcff703654a6624487750e05498e1c19262a52f175429952958e362c6a949c5330a7601f42d552919c5a414292dc48500793f860158fe0a4af496c2b69256a51f0c5c18d826904314a365e28b22a51709041b6528985d625aa943c03d01e216f2942ca61066a2862941cd03146d479e00e91e6a50339ec91a527f8d8227ca93ecf43244549ee32a83cea4f32b1c50a8ea714b949de27d916ea4b3457c11a9258a4eb463c2d88e2ca4e70c945275271a0ca0c62937c83b18792d461a88b50a4db082418e526b8c1a49a6308803c8a2b14545145233a4662a82933c34305d60c5412f83caa4cb29c436989f8a4c70a441e752618ab215744e7513594da29fc54791351555497e40b925d8eca28ba8d5cf1d2355496e533857714f948362e18ff0a0bf483440b4407901a101c82f5255a4aa29c292ccf43062947fe1a2820523fd495e2b88a6aa4ab2a0c55b8a93225e31662858c589de704d477991d70079493e146924ea4a7046402a52518b760c44384524f837e09ca926c9f70eca27e2925d191102d1ede3c088350f6d4926075802ca48f03c418e5245a246071401e524386a22032920c209031d40765388ac1203a2a826c0c8491b0148fe9128a84a47b1f9c52d8ab924770cd469f5239842a0c7291bc34321f148d616580cb058948ce2e18a82a4633f345485123a24600f27b9c34316f23dca917cf47001d48b638191d70f2948ae8f68a3296bb00ec5ae44739462279c2398a20a453468c89bd0b919aa00e48864ca5a3ae3bcc6524e159c2a29a489b8a7aa44f476454051e3a3c62a62912cacb0b862a8a8ecd1d91579488e16582c505e2020a7f8cff1118d488659887f8a43f231c6098cc0a43b2cc43fc916d149e28147538a38a4371fe48b68a0518a628e290cd16d23de281290bc7f90fea33ac3888a49118e297a90ac60b0b69484e3f683811cfa205a2b2c5651caa15a4534521194760dd4528520f8b263d5a906c81b232a1d94904520b949a29042e18a3ca41329141ba8a5aa1bb43745685207949e2b4c53291471eed374e6e98a8aa2ff474c40b4c7398e63304526917f1481481603d8536a40700b4900c07b20f53bce2448ef2a3ff0a241234ef189123bc28feca410bf628fa73ece7d14bd47ee11e836aa3f341ec18051f7891247d630685b4a3e70c1409680dea2e745cc54b8a870aba277a8b9d17314f615a44e8420186160c1c12a8200a3671fa48d951f1947e478c65351c7a38e00b28f7c335147147b651191eb8d8628b28efc60f1066477c8f4c773105122260878888a3cf0bf406851e5944631645164f1982323c628f1ca8d0b8629ea8f0c3cb079e0bcc68a51df99aa46dc30e8828a23b4474502404f809e003a8eec30112d5476e5158a330d9228c28ecc5c3153d46e68dc8a7ea3af1c0c1358708a3ab0b6c4e451d3945a47463af8a30a39f06fc0c751cd95322a2450d8bb913c1472e79180d705e605d28e4c0370f29471e3c582070e09471638e8faaa3872acc8e0c6b7157946fe0d582c4a37b28ac8ddc6b5146146e654286b5150146de26d8cd4a36b059c79551b386560c2a8d8d0670e0946be0d2910aa35b039407791ad005931ce5328a5514ae448463951a38b6a468c2dd51ad9cca003a8d5d10d059546a654c8abd18b229da8d3ccdf140546965498aa1232a2f828d1c143221915964e98565139d468655289df0ade2a1a8cfcaed14054676521837514b1466e3158417233312cc2da5197949a0dd45315195948e0dd452e4c498bbe31223dbc2910f6d464e2ea8c48a2d745ac3fc8ccd19d546468c8875f0eba2ada8c8cab90eca2b028b7c60d09c52bfe3888a5e86270f9c384911b15fe0c4c2de814922dd463e1068708a31b0e5c8b2c14922c923fe47f8552a317446c106870523131c242448794a30f051401e5185945e1c44518518389da287a8c0c5ad0e0613843ca517f999628fa620c83b188145f62ed802ca2f71afc54a51799512142c54c5177994e32d650b8cb5142945d608d811d0595459e01c916687630ec41d98664a2e715d42ad89d2a2e320c4620516f89c200f28b6c32b064a281a4d3cdd1134e29828b5ca43118e29628b4cb6b058d424e1389092a2cf00ec1cc5165807205048b1ccd50b794586088814101e9457e7a182caa2bb094c566515b807a13647ae499f94962b0c5678ac9133e28628acca790d862afa8abc7f90b862a0c69f8a84a2ab2b348a9ca010d822afa43aca1710ea2792852c2a1214945462b2855b14cd452e8a58a8aa29f129c1f38414a29b156465f514b94f2156454d514989d627828a3cac70e222b328a2c2a106420c1a8a1c6bf149145062768a4e9d730c8475c513f94ba3c1452d513d9fce2812806d00d142510f61f2843ca2772b143b28abca2730bb416351378ad62a32576caed146544d62128d5ea26744cc3f687eb148d44ce52787ef158d4436028910ca26336ac52687ef1589434656b8a87159e2a5c28590d0a25f29c42b88a82a25b))))) (q (q (q (ReplayFast.packedGroup 6 0x1afc53c5409a0562922a03c6d313e150160c4800ea807296486c8ff0a6572944958932b1fe130362128c0ca8031b1c4f94dd79bae27c29ffc157016531ce8d2876518e54ff62fd894ca7f72a245298a3d150629fc54593f50e263ffa9fcc4d720754fde538876514f143de87b8ab4a7eb2a0c3b28a8aa7e7299c36389eea7e3156c54253efa2fa4ef29b3c74926cd1e463c89394a07716d481d85bc9fd7170c7f553ed9cc62a5a9f5c1b10d354fa626d848ca7cf2a840ab89daa7cb065c2dc93e38482043c01653e18bb220bc1ca4c5d945228945018c5d139137ce4188df2a7bf28443348a128f2300e401b8790a7bb29143618a3aa7b73a2c37d85db19854f668be85b8a7af1e246bf53d5a2fa40642da4cc381ca16da029c053198616f425485b8a58f47c450652a189163dbc96390869b3719c46cd49638912258a594d2a10fe90da6594823706d14f4e09d814501b145a61739168a7a30d548df4b3989062ce29e7c29307914f365248f7714bd42963f490a4a79712dc2da53c995122a647258a1aa78f1e041c48828a78b1f9c3fa53c3871e4a7400753c18e861d3c07592b6a77f2a048ec930ca77b16e433193bb826e00f29dcc47b00594ede25485bca5831fa496053b5a2361c1478d869aa7672cbc3a3897aa54712249d892a316214d76244935ca72f1cbc9cb53b19ab24a629d7c14127312bf619287e9174e23bc7bb83050e1a2bf299fc7ef267d25f616c897c98f3416c597874706a231e29d4d3a914d94a462d79290a75b002c2465233a4662b129d5cccd0fce29646298a10a7532aac53f8c59151d4e9e01c803b0efe0e4441453a5a26245ac90590d724661c4c7bb8a53207e295a9d1ca63149a286c9d0c32105aa0a845c9539f82da198a9cec2f307a14e6e1c68dc5001d3bbe8b68eeea7334e642dc4bcd81be2f341415399a21a14ea9cbd39727313bce2458ef2a7332cbc63b5397804e1dcc81e823718f13bf60138efca27301e489c53958716187c41453939532478c52a88c7147d4e4604b800ea71f295c4638a40a71b01ec7d1538b802e0bcc2c6910882b3056446b5389841a4dc49c3cb1d001d4e162ef880b100e0d3c73d84b509564e0e8d1853aa7032c4c2f28b2b10154dfe2858e00a6fb14dc9bdd3790a6521e643c8912a6f3053c85c53778af615d453e537590a2201a26acfd90a1213543815373940a0b6c4e55371841a3daa9b7cb2f0ffe0a4c1e5536d84ce06340e64e018fda37b4700536b81e6003a6f6c7ed1bd94da62cb8532a6cf178c403536580f636ea8c4ca5b05aa284a143c73d12020a1c8c4903ca6c71fb41ba8321054223c26b3c0eb1ace40429b0c59d05da01e40b58d6ca093015c8245025a04a23d29afc1ab00594d764b192f2a6b72a7c2b08a90a13f06fc84f5359842a063a9abc113022a0b1a9aac9cb139a231c4f053538bae13f432e535199a6201a9a7c04500d54d362878068a697165c7ab4f478e623d1a9a4c1b503164c229a3c42707c54d168d8803d001e084c7b54e5f8292397a9a1d2f7062d4d061348316a67f0a84485533d840a0c52859c5df18a23e2c4038bd719a6043c859533b8a1628926e5cd590eee372a99cd06507060f3a99bc0090105305e60b899a83d70b9c0d581eaa66b23240ff533394de29c468ec7eb1a394cc606e9144a65f0c8416a83a6a65b29041508a0ea65729a42fd8a6aa65328141c08a06a64f41947c3532585320b9c4248b6b07954c8e2e3872519914c063999300a6430d2c8df531f8e4e0cb4699531d8fea3eac905531b82d600b298ccc3b10f546c694c91b10079421e0069086a3631ddc8d8531790922e7a98aca41194e283a989c19f0416091a988c2f302de0f4a987c48b12c54c3652288c714b54c2e8be82b29e8f120c7a343f9a53a0fe401e5309a022120c384530789164a647569286a60b3c5c016530381d616f2808d01100594c061a58295041a06ac12352ff9cf6202a495cf0b0c6e2c8425e863b925618ea97ec03d01e238b495b52fb9e8e34642419064a5f31f944d882291def0ddc77b4c7f804a2c844978b0309e231fa97bc38325eb0e1401e463b960613c40a8863aa5e7414415952f19e863e1a977c731090613fc20685dd09714bb627f84b89bf739ec4064be997d237ec40d4f87862e0c540758f86a5d71c9c19b8d329f0f08340164339934a21b44cd8ba706723e1c3fc52e9965e0aca973c48309713dfe19e8f7ea52f163c94b4fa5846a3e9277bcf811ded3ad62e68eb50ff14b96424816f18594b8e09b92e1821605c296fc5030b0e1972316c5d50c592fd64bb8ba7199a2fd45b04c699426296c6348aaaa5bb10c40075099a13227442be8a66a5b7140401652d985be0b844e352d7948a1d9452352d580ee14ea969d2d303622cbc0cb52d384821cd40d48e7b090640b2968cb2f10194b3e51e8cc114a54b3690a8aa49c3328c44f38e1914414b2e30885b8938325e44e052c98b9a172c43d52c78b7a04447454afb8b2e2bea962c55515ae2bec4c452c380f20b32814d02914894a8e08885bc9dfb01fc95148f191e226fc182881903ee3bf2960c32b05420c1295fc6ff06354af68bf87e514694aee8c88818a5730d1458b52b7a0a216e295ad2b114ed4ace075836ca563299c2e18a6aa4eb09048c59275032d4abe1a88b2ea55b0c741398b52a557) (ReplayFast.packedGroup 6 0x46ee51f85fb0aae43f47bc8da28f1f1f2c5128a290b86288446389ab1706289c3c78a3698e726ac5c18c73146d39e65988a41241628fc527921d0bf639e44d54cc5936226ac5c18c731ba62b1c338892498bf2cc486990092326317c996944298bf2cc42e191bb18be1cb43e1869507da3312a21d16d14ae283c3428aa8a3772cc42e1921d18be26ac3388b83234a2b1a8c9c9d5139a274c4f185c32885402653e8a7b14a62a2c50589d106ea26347098be09f2b1b044f44cc5998a486a2c4c11f027605da257c7cf0b122acc55e84af2012512c4238ab31fde3e52804c589157a2acc25787cb1f2a2acc55e944b1c8f210c2cd87e31c8e340a743c6bb13f5382e423859f1c15162651584e70b1246ea66dc36708ca0fa426b84448da7107427284648b1312bc42185890da63fbc17a8ce48da71f3c5168a2b095e162466d86d29a7b501c53446d39a7a1b4c723c8430a0630b432e80cd08da11ac1f291929a7b1f2c3698d039086140c332865d022e45f40b88039006e40243dd87b90e661e5a66dc4af0b361b4e35c8a228b1312bc42187e30b361624a268a448b131b4c2c44c35853207cc0fa8189209a06dc1e982431a791b4e25788430fc6167c2cd801b0cb230d44fb8aab0da629ba61aca2b095e210c3f1859f0b36006c61a8659853207cc0fa8189039a09bc13687b90cb20f42342c3751d0d162651584af10861f8c2cd8cdb145a210c3f1859f0b12155468187cb0d0a16e42df8a370fd2289c7238a209a07210c3f1859f234e1f2c501916d146e27245108d031d0d336e66d8a808027245c0098306a8832acc7ca8abc895f1f2c2574b6194fe2d8454154038d6a50ba731ce63137d2d3654e8b4d153d12be2578a2ca7fb1b2c53753e395a62a64876937ea61b1ad455a512b8d6a43ca7cac6b5159512be25791bc9da3344453f4e8785a60194018c031045112be2578a289c8f142c33488c7243e3fc44d8876b0eda181449c89251116148c15382a91da12e562858b8d870222566f689bc8b4b23bc74344af895e169455e8abf244e48249868b3113562e0c5f088948b4b1f3c2d2493ba8962aca342c083058e0b2489593e28b4b28d428a84af0f32511c51b9403143d12be25780c50b4a0b3c17a82f714521f3ca208a350b862e322d2ca29095e1f3c42287e30aaa03142d28a45157a2a0455f8aab244e284ca168a9121d60a84598850b05321a147ca89bd0eb2332a2d2c8450fc612bc06285b90b6a03742d291e31276168468a8a350b86391c505493b972a28d22d2c8450fc615542d2893b0b420a6468a8c3307a60f44087814106d62f7c12081ec8b4b28d49448a3d151629ec50585a50bf605342164e47a4160a8459885c306562a2ca20829907a20dbc7234b95a56a1ae486b45a5951228f45458a7b28822cc419585fb05321fe47ca83d113561d641b78b94818b211417587cf0fc616e42da85a5018a2dac24184ab094a4ff22d2c5a501060b1c5b58483095613fc9fec47b0f621eec13287968107014408680829b9b1f3c2d09288818b0b1c062910d02820f32257c4af108a4ff46e68a28a7fb16fc3e793fc9b9b1f3c6e6544b8d7229da5a3c7c7168e0b1a66dccdb14fd512658285409b9b1e6425788450b7e511ca248a3f149e293452185fb020a44846d14c5f9b9a2b4c53289e3143a0a8462f4dcda242513c1508dcd2895513e5068a1b2886281aa24c5bf2891511ea238a3ca2932b4c53191972291512e54c90ed14c63a744f04dcda43626c4492850b1b9a2952257c5bf0f3212bca25544da842290aa25c7cf143e28a4a24d3fd146e511c51a9403a806289c51081050f1d4cae99586b92805511e5448a8b14f6294ca21c5fb1fe14ff65228abd157e43ac7f88a5aa51328dc5118a2727fa28aa257c5bf095e0b3c17582f505ee50b4a1387cf171912be2578299226b421ca2385f4a10f12dca2144af8f9e1f8c2aa908719b244c42df84af234e24ec61b8ab521b244d2257d0871e2e17d425b84a9095e16f43d887bb04ca1e5c01c910d01ea00249445087a10e0a6417a9445288f047408b83d2a88b35642fa9443895e1eea5c6d1a7288213b487e8a05227a2e344e5493ba34e1f8c2d09443154e29f45208a0f13e62a344ea832b284624eaa21d1a7288213b487e89e9140a44f44e59423171951062768a3ca10f460c7f082eb0f9e1f8c7eb8ce50b42006478b8d590bea4ec484384ff088a119a78bc3571e2d5006a008a6aa87f43b48d4543d947e29ec5468a5509d6274aa1dc6b91411441e8838a84a873002c9f485bca86f178c5978e7b04862022a1ac10f0b7150ce48493671cf52d6663e85d916b22e3aa18c3d322ce04ec5ef542b94922b3455c8a85155e1fb4334942aa85f29645218a11156a29fc54e89d706ea13aaa16c4ed148950ae5398aa30ad62a5487490e71abd4f2e41c85d918fa201c73d84ab279550a69738dfa97d7509441d82eb17d5509e54e86bb13e5509641b90bb165e41a25fdcbfb1015508e16b89c8a8431ae451d41f983320b440fc540fa81e2abaa0fc26d03995076565875f15a53e26557875f15692406693820712023e228e4c03923914f269e489e0a83712dc3ab541995162a6c49d89e2a82f46443ad8ac6a82b17542c88532a8272dac9abd3570799504626784a50a0d503e35c8a72a81b08ec11e82caa817)) (q (ReplayFast.packedGroup 6 0xdd48834e539536278c50e8a6515520eb45664d77818a2cbc58e87ff1076118c3e58d771a96388a6bbc7cf22ba3fa48c88cd9234e44cc4a889bf124a28c4624850b188931266bb8a8096b3394c55f4b1d818a2c742ec93cb18fa201c1228b59286a0d8a58ec0c5072a03142f185e5163a2eb460c4b1d818a178c23187cb163a3124178943725021f8a624cc49234e33648998e231b2a1f3ca15904904a646449b78951137e24942858a911fba2a3a9b7ca451fba290a824ca811fba29fa58ec0c5165e178c2df84630f962c74a1b8e7b21e22fac3e790d3145a502488c8a31282e51ac285930d12a226fc49c90490a492c762df87cb08c6031458e8c499c462cbc937823f0486178c5c782f526de50c40f64b1d99b21f2c89984630f9e469c8698a1f20124a0ca1e850b1246242c4de8935223e14944f180651439118e3e580c5106e51dc93280c18e5e20dc4048f8b165e08dc58e85d929021f3c11e8d79088a1ecc3bb82411892118c6ca85a103961f8c23480c1018e1c240c785b111e301540074463906e3e2c3978809165e50948d385d929021f3c11e8241063e16fc6218a1f250613b43d987590f76118c1678a25140650643f688f128e624e43e18c5c88c71f8c23181f4a8ef031441b94770bb231f4403943517ad51e641b9264a8ef0314a1288370f9651dca3c948128ff51fc50f54818bc617945978bd7101208f4a3d547f9b2a13b2a3ed427153d51de3e79476a8f71eec6bc8504a8ef0314a1291a70f9644cc6218837143e4a0c9329425106e51e42768c4328ee4022a3cc837072951de66c85bf0bca2cbc5eb829510121ecc6bc831f04821d643cb826f03da0b3c5019473a83220644df88e1124a0adc285806513a551be4ec86b513ad50f6a1e8a0ca4cb4d9c39f8c1889d7499455640c58f9e0312257c4af0d8e1afc4fd44af94e61b044f642f79e8206bc0fa81f1051a07320acc6bf1475031625784eb05ee0bac06288471c161f8c2cd815916d6175c2da914f09561a520acc2c5058e06c404193d8818b12bc17b84eb05d603140ac8abd1596410c69f4159944e3f2425784eb05ee0314a3887cb166205648718a4082b33f2425784eb05ee0314a3887cb166205648718a9e82b312bc27582f70f960314a388fc928e651d4052839b0ebe51bc4df89bd1386250c5d3896102b228a2a38c2eb28e131c62898c709e8306a47a041598986170c2ab85fb119e0562a3aca2d21a62cc4a39875f28de142c28a8f78a8e72cc48718aa2a8e32a04542904328db1b044f75465a8162afa062c4af09d60bdc17587cb018a3c5c3a785f523a712cc34a490d8542142c6538f791362447c7848939124a24346da86730cea215a86fd22713b2420e6538be31c9522264ea888913b5157655f90df28d90bde27584af05ee157451a4cb18d7e288a2aec55d108e28c471182f50fc6166c51186bf09cd15763e4855d144d1f26705872d243e4a6434a859b0a0639b4a3390828abb287c51687cb144a2cc48d38a030a16382c19589c9145e157403286710f92242c4738935057632c45dc42f785ee28d269fc6c113fd0bde25782f70f962cc469f8a3d148228fc8718a4e9a7f289c25782f70f962cc469f8a81153e438c55f4d3f895e0bdc3e58d3f166213ac86f8a2522ef28a4871c5570a16170c7bc91d31995437e2768aa91516438c50e8acd0b86329c4d8893921be392c64083ed13c6015c34a8e8b02d2502c802c5a1200934fe59891a71a7e51945224d3f944e28b48bb8a7d1516282c5428a8327ea332c1958c131a7d45de285946d232251bc4de8ba719fe48cc8bb546f999628a2a36caa9228e2b1c3388feaa8d72a4454a86c113e10bde27584af0f9651a417b8a2ca8d31cb434a921f2306519e422901b0532117c3dd4fa78b423e9a17bd1a70f960bdca32ca41147e43f45278c33948e22262fd8e0285ef12bc27587cb108a519417b8fa70b42222414c84ec911344d42da85b9229e30cc34a8e1b0e9e1ee444482710f2d5196276884505320bd489a85b50b7230cc68a8cd507a61a54087874ea8b30bc482144eb89d628d290fd45908e130e62cf8c388b4b1b044f544eb895e13ac2d2921f28b6518e5168a3128c31b044f3545f8ebe3ffa970ca37232246147ff521f8f961e3c8b6d45b145a288c603c6c713cd1a162cf8c06857b01942ae893911c22ee465882bc8b4b1a143e58a1f144228b48b691a7166228dc1ba8a310ebe330490f89bd0b7e169271ec66325c216da342c4eb0d0a12ba238c72d0d2a1a5c8a784708d0b1f2c3c7868498730be43f1468591ca34a409f8c390d0a288261cc8430b3e1f8c17c801d01a605ac0b2874f01ea1a54005914f189616d2472c5b90b7a45f48a787430d291a168d38a1f22da289451b8a030d0a27223c7c8430b36140c3f186650cba340c0b5917d16ce1d3c11d87ba89d71e3c51a43ad86420a84285855702ae019416984eb130a30e41b9837111ba239446f893f12c2241467883ad160609fc71e545d8d7e29daa2dc2ef20853bd639686950d2e453c0d881a9205931ce51385c31662288446389b118e624e43968b451de9516639686950d2e453c0d681a32059515e8a78694a8ab1afc53854538d7e2942a28c925289b19c45174b6583522d92a25d14f288f475c78d87088f1f12bc3e58b31144a1e3c520920b149e) (q (ReplayFast.packedGroup 6 0x249489589bf14ae0e0455443c58fe2478c54d8ff114a90dce3f482a10bee294c5458a7b14fa3fc41c08ff306ea16fc25085c9137e26f44928ba711de144c5fc891701ba21ec2dd88ab09b2037c090862086e30f143dd427f852606b47e54133881e00b2057c6750ce619c433487e90a1602bc391827f098626c44d989ab1286261c47686a30a8a15041b8945f02650dc626584bf0f3d04ce099860912a625644568863008e0dc48a240af8fd20c8415083730b964f1c05788dd06ea30421b9c7e906420a842858c53136226ac49c894311da36d442d88af119a080402380df025e150a057c7e906420a8428593c710c221ec46e88e11162232442a88ed127e26c4100804703b202bc1b953db8b3a140c6b853c790f621fc42a88bd00be0adc15d82d103394ed639688330ee620a43d88703276a140c8a7437386421fa43fb88c709420a849e3812f06e645129e5c0c514654f1e304895312b22c844318371122d171603385c50a494e6e8b88adca71b1d7c700487d8ed221f279dc4c31e752f2e2b08bcaa397005c8e54d2d8c460042402c8051a594c363cc930ca70f20f42ec906887e3132c1f84ef78fca3bda79ec5611e793cee3f48f3a986b212461a4d679ace00b21fcc0f307f1472e2cb91ca981b157c606523b804e4c2a90bcdab242d45ae6d5916a98db06bc63640939022024a605c42918153c7e3f3923a996f158478f4805900a32da7f7c8451fdd2fde2e28bf69e53155c79452a38c224f6a933c61d254549661c19266a45300ac92c50ad8a6248a277fc00d215915be2b78efe9f630a847d853658b264d929bfc5e12719372e0138dca98b3156462c53138f164e6a0f5c29303d54c3634f9416a3670a848d9515ba2b62cf25fcc7e917f1411625b90449a0b0b646825281906a4f1a918c60f27c13b062ef85328acb1f642b2454989ba1522243c03b090d12462488ec09e9314c47a4512190224482797c2451e5d44ae15085c30fd23a646534fcb85e63f2a5e5c37302a22f2a88fc0670b8a3ada317c1510c5e5122887c5fd02a218e2883c5bf27c943ce1bb876d103d427655f86b715693f762fd8d1c9ec720b435b9265151d2ee64169264963b1cb494c49cf80860802231c9b104a7469c49240c5818a118c3e7825289ab29ac5288a09131a273a231c8391a5d094e06282532046118c26a8bb91ec22c747ee8463018a094c26a8bb91ec2408c7b18b1d9c2a292455c87ed16393f7653786cb15553d966228e150ebe3f7453f90d914da28442858cbf14861ef47004f639fba43ca7b0c7350d2a336ea2586969773094c23180c5177240944808f6105e2336c59788030ffe0b1c162806f046a06949c34f61818a094c5dc8901088e13543e5902308c63d848698aa314922ae45429103152a297c4ee90e9155e1fb43348157070226fc4e18939128624944b08ddd0a820a9c154863d19e2109c42b8f64977313543e580c504a6118c88388e7050e388a473c7350d2a1a5c0c883ed2046398c47387ed221e402473e89af0ebe0dd484e8a9e91cf434c51e8a41147e43f451c89cb140a17ec03282d31772219449e85bf11ce3d8c0cb510f8e6a1a541f690230fda40248698951250626fca1e893914062ee44e451078f9603141298463220e0a1c887510789aa1f2c06282532046118c7319107148a2a0454f8a5b1522284c1d689d8a20f500c7314f958fda0a848838a5714aa17ec9bf4e63a092292226ac7cb04a6118c0628abf159a135498689018e6a4b4c34b44d58f96118c56680c504a6408c8a0928128ca0a1e14387350d2a1a5c20781ad165e4f92143c2f90b42005c6ca902319b6178c2f28b2f10061ffc143931309aa240423683670e11094e3e7825298931ad45364b1d954629248818a9514be29cc1ba8c0c84a7094c516428199b2248a129c463018a1f2c58e883b0502398c129919105e231248998a31223e48c48218f9512a226f44bb912aa463447c2318e63189248c40d784aea46316d48a78698a25716d42378a2f1b361c346838dfaa23f03142318b1d10720a045188c492256336e2d085b51fb2336a129cacd04a651648a94e63818a2c7441c87cb234e28dc6198a2d163a031441d88390f96118c51b9283234e398c6249133232225444de897711de16e42da80dd08de0c1c18f880d0e1a366c5174e63a2062b048748e0285031f3c50f8a270f96118c0628b1d107244cc41d9283146e447c4df8943146228944e2886d21a648c42858e63107220ec5108a2913920a042fd89e723ca06bc17782c51002358c73d4e63a2664a0c51b911f138a21b48c8891b289a398a918c4631fd328c47b0ca2b0d6a28b2619ca45148228fc87e8c329cc74a048d38a1f20124a0c73189509aef12ac3a84c49818a2c7441c883b08c61f2c2df8b2f10061ffc6bb8f610f9e4dbc7f48a2d05e245749e58c4928320b140d58a2b2462155ca13541985e245749e5919112a226fc6248939058e0b1402b81ab1456320491853cba3222a8c5248ab9150a440c54a8a5f158243a42ab8cc11c0626fc49c8b469ec335dc58e80c50ffe2cbc7b0936f83621a5a7b0cb1d018a118c3e587cf0b7e20e441d915d1fd246448698f61188a25444e18961145217ec31c946f02ae28827b0caa314be27748748f6119814a065458e53149d441e1ba8cc11cc7398ca1e504994be) (ReplayFast.packedGroup 6 0x1d7c40b89bf19be24921b9ca4f147a0ab41b985d91072201c405824506c604541f18a3b228651e435c8a4287c720e452782ad0f3e29243af846322661cd4815437394720924526912106e628ec212855918b2357c605894112860a8c1528b89137e0fd440d8d1d06f2218c581891f10ae11dc1f783e286e744841568373149215163af8463902e094e12989be86e728e45269121055a076438684631b25061e9e580070c1e18342fb82a1030e176441c880710160dcc620902318862e3c89984b11da20eec2a28c4515291516285940f124e24c462c8c488777166c33383bb0fc50dce41c85d9100e202c122831f05420ab46778363022a046440e8a251042141c333859f112a18243f68a790a8a0dca44ac2a11536295454a89d30ebe26145d28d969043289415088951042374c285910314aa1d7c6cb8e23137e4014470898513a522563f68fc890430a8449189bd104228da17dc2fb0fc520869418a310ebe208240ec8390bb2202c1568807048a0d8c08a82a128f21cbc8998a250f3e207453486b9151d20762858927124624c44de8c5914a229e49fb881c8f3f166c7344187a796001c0c38a348db3382c2ae43718a16498449b84251445061e308860d0c1e17dc0c383710db1182628586090ab2452c9c68a728db3211c7058e2305ea1f8c324859b003600f414683d117be07ca304c2a10a1624dc21290e7271a29e21b8c7e9055a061c51282a11c160dc4513855d0a1649844938923126e24c44de8425275229e43e493328abb166c281901b0a1f00647a943718cfa0ab41b8850f14d2006c1f094068a1f166c80d8fcc86e31fa4150850b0d72242c49189ab137a329c7bf8fab187616fc2e5870d06e22fa453c4371908e166c2818f2b06e23b3a1f0c2f5186a406a0c3c2a10c46004c0c38a9b14aa2a643f68ff106ea0c842e585cd070226fc4de88e1124a2e9c477850f0a1a146c48b8305057621fc0be885a86e729944c289e2830f142c15082ad0f3e1fa4493890b124624c44d589bd18b23bbc01e870d030e076444a8a3683b3210c2818c24830f29441c08a78818329644c289d6808f0a3c3d940138542294c5458a8906421fb47f883751fe60e0425089bd174e23bc0094007a79617dc1b987bd0f861f140038a9f15022a4452285570182261c52d83210f962afc904838117ee26fc4de894311de09ec2a08307060a0f840ec8047030e37aa224c9f70db229ba060c00715222a0454f8557148a1f0c2fb82ad23b22af43e5942d21be30fc6538b95136229bc49c89431f8211242a040078f8a1ef42fb82ad0cd219c43e580c1130e001c51f8a3d1482293c5218a47241637c440b875f28d22922003c7cb0182317c3de85f7000e2a6c54a8a990ebe327c8f840078f7a1f0c3e580c10cd2317c15684ed144a19d433987c50bee001c5ca8e15182224342ae8609121e2a8a486c7c30f7a2b4c7088aca8c13385448640078c12001c5549475154d001e156860921a633145698acb283a278465f8817137e37c449c89430b82473413d83fd011a001a662d0d3121b0ab42ae85c31219317e1568c33971a13b2608ce151566435c9d4832b1a6e48825c6c84505ea0a646bd8621029234e2304cab321ae420c4eb40c1943e1f2c5ae86710cd217dc0608d8d0c120f145478a931532222639a8e610e473c6c38246098f960ab406084ed0f7a1f0c5c686710cd21f143048723172a38544448f61203a2b1a444cab51eca2aba391c2ad1ca650bc73188e714ba2a841d688888c130ab427687bd0f862e3433485f70c122e5470a92830e462a8c554890f997e29aa391c6690f861ef44878ad3181a29da304c7c5055a1c8c8c9890f288503063e586710cd21f143e187bd0c1251e40608cd88c130ab45c684ed0c122e54608921f198a2b1476f8aa098232acc55a90d726551826156942f18be18225c6ca3d14a629ec53e8a8b09da40241ba8b95181a299a4c3cc4120463362487c7c30f7a0ab42ab85c3243630fc4d889391286243c2a0486b8f7233a43d94373a79617dc1b98a9f15022a4452285570a160a844c387cb157e1fb46f68925124e25744de89b110d617145c691d911a62af25c6d02318862adc6438ab8930f2a44540850b148a17dc52d87cb171a2afa1b9d3cb0bee0ab41b98c110f96261c51f8a9b152a1fb43af8817137a2e9c9638a99188231124c3c7cb182228944c38a4f1c02408c66f8c329c0329245208a4f0ebe155c2858a4d241644847d99408930f28943e58c110bee142c4c3902314624c347008a36930f142c73c898715464e345544e79a83a4f8a608ca1f188628945138a29146a261e285912a86e7287c9e58373144a17dc15687cb09da261c5ca8c1122f629a2608c50b112a43925cac5a1002e37243108147027a348244ac8952425261e1568e5320921d7c7ca49598d76279a4a9c2d313911c8e5538a6315322b2c1d689e086e74f2c1b985f7055a1c8c5268a39106e51e452187cb12a6272ca3f942092a7290451e8a3f149e20dc1568e9d0b7e3e2c8d38c328e474f2c51283730bee0ab43e584ed0e461e7c41b94791b2a23b651186b914551e7e5318a99172a2b4a391c2a10c1251e40609133146e368c4df9105124918268a48aa68a8b237449f8c58897f12c428443738fe20ab41b987cb1cf10dce2fb82a10fd21f2c1b983c50a16)))) (q (q (ReplayFast.packedGroup 6 0xe8209ec0c51b1a2d741758f4121c62b1c82189911b5a35843108b6b029204f41e4432f8026094c24c83f50f9619a44c387c30f7a03142fb832f147e29049058a4f0cea290a197c01304a612641fa84e90f9619c433487c30f7a28ac51380c50bee211417587e30aaa0cbc7d38ef5145d0cbe51485c30b4a3de418f832f058e015c2928b89127225744d888d3146d13a63e5866905d603148808a7f0e5a2c7434a86211dea103c0a48b6b09d1151693f8aa287eb12644c387c30f7a03145028a0d1416283c9ef83f51436155c2e18f790f9628744d78cca893328b424c85450f96182440e8a3f1c0228f240ec545146a289c3e58609237a51c43f49177146d19d651e8557108a0bac3f18f791fba332c40d8a470eb20dbc3968ef50c86117c34a4609944e15143048a348c87211417587b10e82504c3a746098c8603143e58b5d0732188427084d309ba289442282eb0bee19d45c687e31af61ec414b87410742182233aca250c8603143e58b5d0732188427084d309ba211417585f7171a1f8c6bd87b1052e18247d394010b863732304c5551e66182425a831f26ae00b2321ca25108a1f2c2a282eb018a05240a3813d079a0f4418f8a27146a0a6406285f7108a1f8c2aa850b0c123e9ca00801d0b860344910805718ad182651485a58b8648844d889b51272250c4b08c8111ae18e405389c88a8b31048118bea893303142fb8a05141a282c28583f5142e1f2c50e87ed0a890fd63e58c3284a7094c51643c5897a4102129c2530f861ef406285f7002619a433883c5147e281451e8a411486291c2ab85a514921f2c527875f102e2404526920b1ef10f1612986710cd21f143e187bd018a17dc00986090f960fd41e28a2b12022b1c82f9451137d0f160628d8d0cd21ef42fb8a25078a190c24c8a5714ca438c53144998ce21f14941849915522a84553838115fa26f224cc04114690fd60628a1d14160fd427693df142a3d845ca88e68083155c33a86730cd21ef419285c30ff226c44da8939128625847e08c8118b2235c31b8041093237ba304c0c50bee1f2c3049425144a20741e2c3c51531207633486431452155c6398a348c872acc55a8a59241a2a72304ca0b07ea51e49ef4253945a094c50f45a5947e28f452080c50bee1e64a128a4d24161f2c5278b311b4604148dd8a4288c726fc4a1827a84a7289c514881d0026031451282530f9618242858463250617dc3218901226628c48a9917f181a26fc4e2894310da288c13d808b0b4a445417885a11e82225403780791042003a44ac2c701aa0d847474821975a345a40ec013018a289412987cb0c12190c17780c516ba06bc7a081cd03da3c8416246438026289412991bc8c13142c2fb8a1d234e1fb46f2932888c71f2c23180c488ef2e245d3892319222d1a034c5570b86142c3f488c7136226d449c8943124a25847e08c8107ae0aa41538f0b0c7221540ab889300d1094e06285f70f96118ca128a1d141a1fb4994850b04a5118e2fb8a35144228dc28a8ff087eb28745078a1b0b86513a1f7c7e91eee432c3fa43bb8f1620d4148872d0f65061e8b88c4315b9004e5198007a796001c0c38013143d075e2ec88390e6a201a009c60f0c1a17dc00984e7130e1f143de86690ce228947e483bb03ae0fbc51a832b146228bc3af8817137a2e9c3fb870d28ae48b21f7c6690f861ef45478aaf229a29b20ebc2ad1c16075c90f8a2e83af006c1568ab3151e29b44eb832b18b2250446f81d707c227d21ddc8470b361b641b9ce2301830bd43f140138f8a183c30685f7055a004c2ec883918fa201c18f824519de0d8c08a83bb01822a0455f8a5b2426388c4df88e1130a27642cf8d952129030641c87c50f861ef43348671015e0dcc06085070cce15542cf889507de1cd45608cbf14e10fbe33487c30f7a2abc65f8a6c877751e47c58cd8818302bc41c879f01821cd451740c19f1229646cb89bf1c4623846ca80c086e7440439a8a7e815f2ad439a8ac680271f143de860f0c1a184431185f7002602bc01e8abf14b62af412492091fe23fcc40d85cb0b9a26f45d388ef122e4b0415ec88311a20172057c5f70c46183c00987c50f861ef430682ad0cd219c415e8373015e484c1f789bf12860eec54c8c5914ed0eee90989bd174e26fc47082ad0656329c777870d0d2a1a5c8a78191245a0aec5608a9314e2147c65f40af80261ef454d8acd14ca2b4c53c914b18b202bc4a08ba71f010dce1b983ef243e465454983bb14e10fbe8ce8a8f14da0eee40d8b7318b10dce55a921f158d0af633485f70c46183c00982ad06ca1f1430686110b360dcc51b92131c4626fc4de88e1174e23bc15e864f0c860eec1f78a63064226144f082f920150fbe156832b1dde1c3434a8697081e10140c881ad03460aec016800f00ae03a408f43bb8cea19cc33487c50f7a0ab4559919d14b22abc4c5832b1efe245c2e593c6857b23842cd87e31b2a0b3c1dd8a27146a0cac15e89c887772acc19580c086e719c4334837307760f8c386872d158a3fcc52e43e383b200f21ddc66914550dce01e8ab5158e1cb40ec418789ce4f2c003860f0c1a18442fb8187147e43f4527803d06e6211c1f185d9188249bc7838a43171e1ae425883bb14750f8e51e8a3f055a44841f18a3b084a15648d38d5e87c7448487e86d91492) (q (ReplayFast.packedGroup 6 0x16c3968ead0d2e06a40d884a925e23d0c0168313072e3574007807307f112a6241844f881212cc1fbcf5d001d0a1e00287d90026093414343ab8e6e120c8eb922d194a460423c85bd01e648ba1b9cf431e8a0b1c0d8807900590a1e51a8a25145228dc2e187e50a16155c2fd8f79257909e639b9010849b50cc1a7882b011e09343ff85e5165e4aac91180f31ed62efc102918d0d3909361a78bf1175a1d243a580eb20222efc6a8820f015f2d041cb408f8e6a4aac34b4005944e0014273403f854637ba002c3f70fb2004c00280af007e023c3ac875f0eca2a8c550872d163a1a5c75687030e0a00f411a80f106e643142548d5d028e494a01fc7d900260fdc00280af144a09345318a070f96155c3ac850b14ca17ec3b687e50eca39f452e872d163a016c75687030e0a0fd401e83ed128204841b98fc10a8200fc49a86a7160a0a8c485424d8f962894002824d146e1dac3b68a030bf6170c2ab8ea71d3a26c44da8939128625846da827b221e3342126c7d900260fdc0028a35015f1d64a3c882b015e2b348c88735049902be41594790eb219f43ad875f261a02bc126c24d28ae1c0a002c3f70fb2004c44a89bf000a295c13c8a631996229213cca5728f220ac52f8a65190e2974a29824d8e6a20ac7308695081e49d483092d0800b0014514408f8f962aa2046ce2d043100163e58895000a26fc51b8ccb1469001600283f728c2234a002ca0307ee22544af8a25000a1f2c35f88d30a1624248198b3b0aae28d42e18fc1089e18da002c7cb112a257c4838a2507ee0a1c4e4815705a601940e785570a1619f43ec8005126a24f449f88a919e2023c059801510e221dc44389750dbe09e41d58377146d00160e7867d1212392c2e08b710a16155c2e2815705a601942b7808d049a02cc43c8005128a0f5a126c8a31142237c49f83d707fa37bc48982a31db60092002c01510f221c44398005084e19cc4608b210d560cc412681ba850f0fdc44a89bf146e332c7ee8a3528f2288c1438a2e912b225451048a58f96299244aca031452225436089e7144a142c4a18557112a1afc3cc87cb07ee229451b85fb04f61504045841d14460be400b85a11a4214442358fd3081e00e4284490d989a1422452ca250aae225435f86c10f96250c452893907ee19f44e4806505a6055c7258b710166170443c83d7121317ec51b4879802a21e41fe4895944a142c1fb87cb112a283c50b8a1d0aae51e47da8a1a912b1f2c51283f7121228a43f889390a16155c2e18fc107da243402d8894921b170c19a87f121c21fe44d58b83199628da484c8d31469239e075831c91a751e45184895a05e3ecc56648758f521a52432cba71e2113be27785c70c6e326c788482b90562166484936720c10fde51583f709cd20860a8863c87ef1ad41fb456f8aae15bc4a488d687ef0fdc5184287972a0a1a40ec6c113e91f2640386d9a55e2022324c38f0c911b4e5a786490ceb00f4317c62f01e62cb2324c0f1247200dc30f93c30c87122c943462f8f16084c989848b0e1513a65b48d9a87ef1f6400983f7106e4ecc47d43f7940628d45138a250f9628dc3f2850b07ee296454e90d921ae155c4328c5313ae26c44da8939128625847e093a90a8218dc1f685a10da50fde28587e50f3218bc54f8a5b244e155c62989b1135624e46278b83178a3f046da8be107ee0ddc274462f945228842fd85570b86142c3f28c53136226ac4da89391286313c5c189611b6a43cc31b862f0c7118ee2449303276113a62fd85570b86142c75389b1136a24e44b08ddd1f82216431d44a9806e03c42dc85bd095236247f085f50636046c1fc8373091a003410c43738916085400740c5818a184430682eb108e183c30487e31dea1924322837305220f4413887b886e71e5c1cc864286e33fa451680c50c1a182447642bd83b2211c062860f0bee284c5068a0b143a1fb415e8371135e205c4df894318b228242cd837286e307645058a0d1426031430685f71c161b643e491a7142a19c41b842bd818a0764423860d14220af450b86cb1412166c0608874857b284450986d92875076650f8a0303b213a415e8a2c89d320e4a1942bd903a19d406284e9144a183c33884990c1a208451a92830bee484c4de8a2111de2e9c3e28917118e3ddc1928f8115fa172c182879504920af2410ca5d25c22b1240ec675018a17dc274860f0c1a2894513881d0a16484c4de8ba7093228c44918a21146a0aa415388c71eee3e0426185cb0e1a21fc34a922d10b60fb42379346903b484c4de8ba7144228d48c28f768ceb0314306916d0c13210c2cd85030fc6169679b8f5289d303143078a3683b328b450181d9284a46f20ecca27018a183c0ec84998fd21fb456941d9a37a1264062860f0c1a18442fb9283146e206c4df8a21007a28d44a18ff318b21c340ec8a22893329fc24c94251a21126606286110c1a00f43078a8b14a617dc54493fb1da23fcc42187770e1a011c0ec93f287eb170c5c48ba7183e3f02197c2e7208509860d78f4104a707d40f88261039904f641690bb165e2fec63b4013946628b412980130932261c51a801304a612641fa832f0f9603146c6898716ba19c43de85f7237a04f454d8a9523c62a4c3af8ca10e1a1c1478d8696827b51c40628d8d05d604f45548aa128ea35845b582c50362) (ReplayFast.packedGroup 6 0x1f2c002818518821f640098477144a12c451446739f4e29aa258c55721c21a9c51b4477963a016c3968ead0d2e11dc23889570ed610148328f6b007a003c1c292fa88ef211414c94671c361eea0c2c7cb03090f6669f8aca830b06145124313a1c22a7c55c8abf156e2af49138c870e2230520c2c0051882061451490e1146e155c33e91910bf6205c4df89bd12722e9c51a85c322ae32d464082b11be106163e58a25030a28b215fc0eb1d15061651b82bf030a28a428585570b863de48e88cca857f0614155c7e5146d09362de80eb0be906160028c41154e155ca0e8acb0a161b044ff8005188243b456987d9002606147458737068e03ac7c3831b06de1bfc40f85bb137e16fc08d81171272250c9e49005287d061634b81ad075641940168f871a6203ac1c2803d09123bc42de4005800a289a082c40906264bc2002c24d020a44643e58105049a00142589425057e28b487790e1284e28ac2e181850fea26ac5c18e5b1fba28ba0c2c713145d041612680050962509415f8cd90f9643840828a8114fa294c53f8a8b27ea2a0c54485fb19961c4c7fd89bf137a171c2e4896f174e25dc35c87f725d62d8418f887f21e224440c883d90d21041651680050962509415f82ef049a1e643ec8013060628a4870850b19b2155c0828a350b8611dc4de8185146d04162ab8104830b3e4c3528cca820b19cc0828aa10e262a9a082c67321c2142c66c82ad030a367c38987250e4e170c2fd8a5d08ee2534082894112ba43cc4958540830b43842858a6315a643b4562913b1816205c70187170e2a26fc4de89c3128625dc4b0827b0a823c2c024842710fe21ec155891d030a31aa339d0e10a16336454e8ab5156643dc2e1867319951c3e3ab86cd8e1e1b34555470f8e1e1d5e5578e8715711c3e35a881c89631f2c15f824d000a1c3c3ab824d0fb2004c002834f20d621e440484b116b1202600485e5165e069491144b1849a1d5c00287d900260d3c835947d0bf60afc88c855710f200340048bf11a02488c0d2818b202235dc7a584b509620dbc8898397105600ec4df84451286202423285a11e651d5e15f824d000a1d5c387c70f169a46e4870887121de170c3fa89ab170622548aa4871a3722d3466c887110ee457444ac5fb257921de177850b0aae43844de8477146921c68dc8b4d23b2170c57c9224905717ec41548098a16150487387fb8d6a4ff23abc7d9002600141a782bf0eae03cc7b5928f1aa208d443888088eaf1f640098005069e0afc126875722321fec07592231f4a06d47a5824306de2fc440485bf28fa155c3ef896b00ae21dc2fd915321d121e6555881d155d21de64089351706399c415d191103d1fee947831b0056009c7d2927c8eaf1f64009834f21e206ac59786df251e2fc425a84ab01e216d443c800e857f1f6400980050eae1e543e582be8f2b085441590c30eea00f4078844386363d1c7a142bf800a1d5ca12824d0fb2004c41584430ff603cc4508795007221dc44a807311461f7c15f9371062e0a6ca229012914720ac450803901e621dc44a805721a63d141628483063e3d742df88a322311fee22187d9002600143ab882b284a0934007848b0ff604d401c85bf1fc24a1c0da829b0bee35748ba8f430966259420e94450fbe25ac02b9119114a155ca3e48a58a163022221c7d9002600143ab882b284a0bbc980844301e6228401c8877061e434c44a90f11e8a015c18f8731090649442df8a251147320449c89b1146a28dc3f287f8914303cc1cb803d22b60c5c7979298861f03cc01c8877112a0b0c7b58d5d061d225607980551b4e0fe243bc06f012a0152221c7d9002600143ab882b001e4cec221482b8eee084c8614443891600143ab94250fb2004c3fd8039026a4a1c2df85f71aba3d0c59c84b30eb2259420e8443172a434c2a0894312be26fc51a8a290c72332c532815713c51fee01e8397276200a497847578f961d5a324c64900790afe0798f43057e120c02a8da70b791e567d281b504823daa3abc24d0fb2004c0028757042a1e5441592a5031e1fec0e5826d04de2fb23fdd1b90e1a43c4177831f0592015c5a694410ff61f948ae482b8fb2004c002824d0eae1e5410a81a1034a4d24808941b09562d8c6c682b28f2b0854004834f1e9641ac18d80eb1626488c8c593488eaf1f640098005105622543ab82c505960bc4041831b062e0834109839710ee00e400790130f2a01cc59c802c8eaf3d0c1a5848310ee003c07987570b7a3bc491648958fb2004c44a81b51f4a090c120918b062922563ec801305de06ac43b800f01e61d5c984830f1de218849168d5d09063d0a3abc75728362d6a187c0f305664a742de830f09064c1243bc48b10ee1d5ca0d84b51ede04d443ccda90c4121de2458ca5254e475c8c08fd690570d3c812882b10e31f7c162482b905606d4121918b1aa920ae0d58b2f17e21cec6b3424d8f9609323b5c7411a0d12a62548a80889f00a40138752850f06a49ac424d8fb2004c002824d050e1d6c227800d03522d9c0149175069a03ac8088317041e0e5c01c848d2225113e3ad844f0dbd1d6e01381b116cd1b7e7a1802d01d64a3a227c741089d1a9e2858a35145e28b42e18f791fb919ce23b89bc8adf1b1c511444f8d2a129c22744a9a8da2a12126c7d9002600141268287163a))) (q (ReplayFast.packedGroup 6 0x3141b84047800a433c023809d1b1e0d0c17582c707c2382c00d8083063619647d243e18686363c70581a90362020c8be928f0b76453c02d409d808e433c002809d070a0e0c1f08005108600f430683b509b619146bc87430e9e45f40b687a2876b13ec30687b9052e0ed4220d17d0cc502768678005008e110404e83e086230c442dd409d85220014421809d17ca09ac83283148883433c0028441008e11c41f0c3e119c911c600288431c16006c32c84710f2e183426d864517ca35e48328d350e9d191614b917d0b6911068678047000a02742f688431c1649ac94e8645013e344c01e84fb0f721ec414b917d0eaa4a7c23d84408c8b49ac321803d09f619143d843e190860f8461c801a813b00144218e0b0036196404e850120ca1eb4454cfbb0d2d1eb628090650e861d3c3d6917d02da03ac78c811e813b1ee43d882970e821d3c8be906502da03ac08f86630cce0f349658085013a1834454465990860bd432c901a90ef0c7c32ac7e51036304c699465184262fb2220c44124ed191691d8d588c831f947cc44af9e7216e220fc3450629058611c83450635011e02388ed145904a694e809f0296058471c4047800a433c42181290c1a184402384af007a107c3208ed704c609a45f287b30e864042320c64101d6020c3a79229005a14046118be48c830c5c18e8f4304be2f9220fc61110860bec322841f1dae167e13187b8895f011c00281290c22183486788430d0a11c401e841f1dae098c3dc8be50f6619043a780eb0b76453c246800d1c3d107e2f6841f01d62d9c9458fba883f38e418e85db041e16ec8a78e1e808f433c00285ed0252184430688431872006c257803d0b3e43841478be5135e03ac2ed85f7146e194476b90c1008e07cc0f7870d059e064420f85bb08de1952328d0cf000a17b409485f7108630e400d84af0c22183401e859f146e43841478be5135e03ac2ed86510e1a16ec18e846f229e099c34c81f303220b3c20f8655944a1f145138a2d144628bc62c87650dde25dc4a0441f883e2892328c843008e09ac18e459f8e5a3ab2094d0cf000a210c4c88129007613ec1cb86550b3e19442ed917d0e9e35e4119823d0629195627d8843187219442ed917d0e9e0a546bc46518cc6105697185b8825300148678991082a26e42cf8651007a04a42eb85db22fa32cc49e412990862cf40948877035206c494f800e82533d0c1a68501025119462cf85ed108600f417d88e501d61d3c5b386952516255c8a783150b6a1944849459f803a17b4421859f0d0a2394075813f1a521d3c5b380d30d2a4a2c4ab914f062a16d476b839704c619543dc49b9800a210c61c801b007a0a3c5f289af0bb635ba4d7c28f0e9e00b402381ad1c8a07ba20ac84300b61cb48a7930718961054280865d0b3e38f24c8c00501e2239215ec2bd14090a26144933893170c7c40f4987841a3a2c3844985907241724bac01b03e925be8a7896b924e2c9c34a494da676289a15fcf6f167a48bc15f85b692932adc56086b5155925160068b64927b06c493e493b89163dbc8be8f2f231d24c61a286969257049c1d449278d32090c34a490f81e24b2a321c64301e24a7491c800e8c8700dc01c8642921338b48be92ca91a7019415d48c184de1c2a45dd3f5150122a6079803d00aa207c08c8f66914712dc3a948a1802e3f2c0f98d270312413418a4895839a07ca402c83b100a3f1243cd3bf157921de911887181d6207a415ccd50d39207e9a0831a903b1eec3d88265053520262f28bd68f931fe469992330e26435a3abc28f03e51c560db82528d4f497c51640b380ca02ca352c74f0d2919ce2358469095a142231dcbd9143d12be1778260889312bc2248ab8896316f47f685b88113046404444a9945a3474517441f940628bc51689c91a3a2e9464a441b8bca2cbc5d68d4a800b1f3c0024345848a0db2189c4b508350c3e9c087c8830b102434a4005800a289a082c41f0ff100163e58313000a0bac3ec801306860b1c02b8185188621140828a81153e2afc55e922721d6155c64084b117120dbc4ae8e97079904165128313000a0bac3ec801306860b1c0c2884524b2363c08284a9153a0c3c2a2831b01061ae4339430f820a2a743ec8013000a0c4c0c2830f068a30da254c313000a0bac3ec801306860b1c02b8185108a49646c781051886155c254854506360c54041836f1f4e24ec2e18c81126a2e0c31d86b9096229e231dd0f719962ad22a2c8bb1f4912a61a18d8f0f2a0c3c0da873327110d161758343058e363c7d3808306360c3c7d243138f96139c2548005030a310c0828a25145228d451b85c30a160c4c7d3925d068912a65168185020a00143ec801314560c3c4ac4345999626fc49c8c5c8627170c944430f9886211414c82f5171a44d47b7863b056616e4399834501e24d120c2cfe9020b00143ec8013188206146c7834305d606a40d88313108a4964082928f0dbe03cc3a086950812003a082c1b103522c7402d872d020a003c187803c86271f2c00281850fb2004c68484a9000a31043ec8013030a34246c781b105d60d0c16386a507b2438402b83130a8a155c2e18c81126a24e45c189b10fea451c2fd924a87b30f6455e46a586860eac7c3802d15aa0e141c1811b08ee00f2258c7e50b8617ec40d89b9190111de24485ba830b) (q (ReplayFast.packedGroup 6 0x2b7c3ed899b174e308c5f593ab14e21ae45564c2397f62af260fd3c5145d30569d78835137216e4414877f27764e6429d853301ca053c0658b6098231b0c5044bfb8d6e2fea5a6c7d116832d045a64c0d975a00b440682410d2d302635b8aac97ef2fdc5558bfb8d8629b25fbc6b70d9e29ba5f6ca7515761ae45584beb98d22ada5f4c0eb0232207c59a4bbf852a07d412187b4969f00f41078b4f06292e9635b8ab2971b0bb48214b6594260cac55e4b61879a47ec1e84b598d7a2ada5a6cab9168f1b0c5394b418d7a1b545374b3b8f962cb63e8922a8fe7278490d8a030fd21fcc7f38b9c964f03bc2584b1d8daa288a379c7bd0de52c5e83887da96131b545364b0794462bfe3678a2a95fb0a4c1e481dd048d2be646f8ba722d644b455949e19dde44424e0c6d113d126e641690b287c30f8401e49af871a4a42365c6cb156126465618ab10e262b3a4c2c6d113d5259636786d113d924f636889f2927710cc2324931a076123425880291fbd24260e186b282ab05541d448eda2be0d2c11a831a91cf002c07993c301422cf42968054813f0e3c078809e90e321c47ad48e5a8aa2ada454c61d0f124d72438c1750226045c29b483b80e214e2402d1a30a6d1eb6315870a8f470bbc99047939ce63b023c7c5df270a202c7398cf90a75020678c80808f1b1e1c38546af96ae3d72342c7e51946205a32dca27129a1502046c08d063919663e682b28c9f0de401a464d841a1ccc382447181e611c459e459f8d5e1ed22aec0291b0d11c69db8cb287f3207c1fc441f84e21e4a1f1c7eb0dde270460d409f813e05e40a543e188762c1a1ecc83b1f890ec673a8aa8875729fc5478ab521b222121b8c433080a2592188c5b901d62eb434a880d057b103c83042b38f9602220ecd3f714dd075e4218c3882531d6432040cd89ae1192044c7cf000d011e9568315063a08f49594007800a1f640238089000e076415e884703ad022600280470b3602240948ecf1f4e140c175855d0c1a3fbc1d880cc825300140448847008e04a40ebc2eb1df504a60028089008e04a41c18385108e166c77d81d70c1a00f20ebc383070a0ec427b803c825300140448847008e04a43068611007a075c0f4c8470b360304705850e83af13f43269065051221c401641298112001442380470b3620140eb81e90e9a1e3494e935320ca12bc18a80f101d6349c016929b23fe003c094803c83d300140238089108e166c0608e0b00324c9c2eb84fd23ee3d4a0ebc0050112211c023859b0182382c00c80cd0c1a18447a984fd0c9a41941e7831504be00f2066c59b108e03049a99065095e0c540758957005a4ae434b4089800a011c2cd80891086140c3f181d7019a1824342860d1a05075e159861102761992066c1d7000a011c2cd808910861f8c2f685030622391c30686111ea603340f4803d0f721eec1358e81083d0c46421878f0c1a18441f187430e9e45f4075879f04d3045418b41d7800a011c04488430a06075c1348e470c220ace76b859f072d09a63c7861104d1075e00280470b36022442187e30bda140c0eb82691c8e18347a982b3019b0bec066879f0bae16bc79c42b383d200f43bb87b884d32c7439683e281130224a3141a79e862c5c3a940898112516c7f4409d88fe12e2044cfe9013a0dbc00280470b360eac04483d9146e1f941598471257616fc4de890f174e0e5c01d8269230a1fdc18f8f6b0c9e00348928445103e069c075802d09fa103c23242b386de0dc488d870d0e723a2c8be80eb103e0c7c32a85f70565022600283ab008e02741b78311146a0f848708a3708e216fc4878397014209a432c80f31ed6022402a4471a57626f45d39279199232d46298afe87c3001404e836f075628d41f0911b0e1a1ce4745917d01d616e42fb881f063e195451b43e1800a02741b8c3970c220dc439c93d486e3462c8be890e8623166c00b82f927a60e5c01d859b002e30e417c8f530cb63d6a094c4f7085e496c8b7409d9fd20014023859b07560274238801905f604a401d8f530ca6192c59e8370825311c404e80050756011c18881cb025200f4306929d07c10c4600283ab062111c604e80050756011c23880370142196407980550112207a32cc0370076196400781bf0346448a32cc4050d2a249c386917d253e17dc51b92bd146a26f45d38a211b26280a322ca13247a2ada238c047000a02741d58311025200f4306929d08e219440d1844f0c8a1a64691840f248200b2328cce708e11916227834488e3191458441298756184407881288623075c01e82bf8c1a0afa0ebc6110c85027600283ab008e027406281d7007611c41b8800b01e6207c716831d06da00a48be848d06210dc6327820f062a0c741b880eb126111c601d82130ca209bc2388bef0c9d11c62388d188c9f387c322c405001d11c61b8912283af0eac06281cb007a183494e81d707c10eae2ec898483af075c1d5803d1f0e183424491f712763cbc94e922e857f122415f85db130e45f21f0c47111521914202840f0d260f8400746459f761a62238c4710d321a54227928a88e31014207800f06e21a5c1f0d2410ea50dc64ab88e7251503160788908813b00142cd801718720be441c809d006e3d6c327929d0146442204ed081039a068c6918f2103e9011e00287d9219e011c00381d9057a) (ReplayFast.packedGroup 6 0x249c691831f14662b7c6c38a2a817b34a4023cb3b1a26187430f8047007a1e040d98e49017a01dc2ae905103f20a2c45488350f6507e63e58b3b1a26011c30e861f007a06cc3c08e49017a15744d785bf082218642fb89b903f226722aec40d21723d7440280e9005a0a2c6bb8dc083f3011c05e80771a262cec30e861f007a1e049a59051051622a441187b2817b06cc689861d0c3e011c01e87810aba178482885af0a620a2c0fc883507121ecc79783cf0796015405e8db283f31f2c59d8d130c3a187c01e81b30aba26bc2df84110c3217dc4dc899d0aba17847478d131372187430f803d135e44c4828828b036614ac2df8b3b08221e0430c85f70f9607e441187b909ca11847ad82cf14661edc4f0cadb0d6e4d6a3dbc7b70fb507e665989e113fa28645258ab1159e07e453049e19ba227846e18ada99670a2c0e18c5f0d66090c22a87b498bf070c57cc01703dd278614587db1336359c57c84e50386005c3da824303dd1576689861d0c3e011c01e8b3b0366103485c80e9005a0a2c2ae8e490f02201422f8c5e84072c5c82a89e1133506ce023820303664b5403b905111524faa0d9c7cb0c322cec023820310762624689861d0c3e00f43c085f7137206cc2df85e120a226bc3a7828b22621a743da87b3035a139465988350f6e37443ed47b79336268c5d38961243633320d9cd1316761e0400580090aba14ec03a91a30e9e123434e802b09fe3b2c0d94203808e186459d820325aa01dc57d85af1a21080e689861d0c3e011c01e87811676080c2f0905105161edc41a83890f663cbc1e7883b1b6532ce5528a19149630fc56747b79a26187430f8047007a080c4d785bf0c3217dc4dc8b3b0f9620ec4ce42039a26187430f8047007a1e04005855d040620d41488d3b091a4e0a101c61d008e187c01e855d0f96186459d80471966262468989b9040515760058d1313722cec0798f5d071a0c5c24684ff09561edc2ae4047966a2cec6c4840d08061044023861f0c3a18642fb8d1313721f2c3c0800f19e242b46c785bf0bc2414414581a511522db43da8e8f13761184791899d931226726c7c61d0c3e2cec2068403001e33c48568e490822344c4dc87cb21724d2c6cc8f1d100a46ac74082c708be06843db83009b13011c77e8d131676083c6c2c74f17cd359e4cd89a3174e25848b58ccc933b28cc58b899b174e4d548b5899d154d34e651987139b1e2c5a107c7cb0185080e5158a33162e266c5d38a2f146a287c3898f771441030e3e88d668103357c5154047966a2cec040840308221f2c68989b90c321e0400780470b7e178482885af0a62080c10780c30fa20e249278beba0ae2d3e5588ddf13f9030e74780c313120bfc5a78af913362fa658b8a32969f0a2c0df819f03d9083e1c6926c808f344c3c080811c922cec20684111372011c41a829107121ee43d9845f0eaa4ae4402404781022cec68984110f9626e430c8047020b26243e880cf97d628ca023c08121722cec201800f1c92165c02388048187165c4dd80d51e46005c17e40479676165c68987810c3e187430c89b90f960e345a780eb041e0d141b68e8f008e0a2c0df87b505fa11847ad4081966a18746898b3b018640845f386990ed6249c2aa85970e1a1d3c828853b029e16ec246800d03660a3c067883507120202067d0510a76015c3e58d1313722fa489891a71a724e8c56f92191359030e68987811b0a1784828828b020a20d41c487b31e5e0f2c1e78db3019e030c29c41059676344c6c287cb0c3226e46c48a330fa204144c48bea9b1f266c5d3916b146904162df810496cb472c17e80d4820b2b7c8d385970a72015c5b28ab3225204125b2cd870d6e2d926c4c9af1b0904165568a1115661f9c0824d878d6e2adc55e87131b0d2fae58b899b14562e9c51a86b717d5361e55b8abd26b63baa6c2cd1313722cec3e585331e4a14ec2cb805719f2043440f87d11b0a20d414883891e31361662b8a1914962b3c4c88a6113be0b4c7d84c5798ae1adc5154d77848a090c64c48a99e5e411a324c8a90c9120ee2cb883a9adf00e42448fe29ad70bfc0f64d67945628cc6afc6b7145934fe8ea8a029a732864567928515da3b3269ac4d707d212c2694cc771675349e1798d8498ef4da463b4d23871a4cf2473cb3b0b02165c00488e69a330e3c0788e2c9a271f2c6808a32933b26745314d119b4e0152681c59720412d965b28a449a031f4437acaf514611bce37986f499e33d0c5a74497893a125c31b4ce9958a293499f8a1a999b18dc5534cc588660faa4f0cba713c132fe014840d1e4932d63e88adc996701c429ac5970a69329e1de83c31eb5328e51489c927fe2882650c3890f1620a264fc6bd1579326e7b785b50b72120c0728d59235932463b98c8b8c9a4bca63ec1b11cad31de31385b898e731c4491473d8bbe1cf492148e3910e238a62ec8311be91c1e31584170e0e12b462e4c6997f61b0c362872d177a27b262fc8230f71317612f87b498af296c50993a11489313e0d581ee9897164c6ec4b478d7a2d1a624c83525020e1c414877f25f931160168c418e9e1ed411d8b6698730a4c6b54c37852a06ac0fa4c3589ca322a619d131224e486c4d88bcf0fb646243618a5105aa2822612c0f308e250e42de84cf0f6a08cc11e8f6a95572adc6668aaa9847)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bbc35e8a91153e296c614899b174e191455e80f590462162066ca730d9e2aba061cb2f0b5e2d4204fca9f14fa29ac62c8a8c80a729f47068a8c808f2cec68980470c1e20cc31640479a26011c3b980f50bc241446ac8053106a030a029c0f520a2344c02387730bc23564732930f013e26e402980cd001e0da43828f1b193103366898047013e26e4324405381ea414468980470ee617846ac8e65261e16fc04f80530f962cec97789b9019a041400791ad0fa228cc3e98be70e0a073456f8f1b046603bc4cd8ba702c2262417f81ed0fe61a020b0c0951f8d0416023809f1a26499c01e40f5808e2c4404f80531a261dcc64d803c819b3244689409f9676344c02392ef013e178406640ef93c21f6a04fc09f0f9628ca04fcb3b013e1f442088080813f011c31780372732014e023861d0c3e027c02940c3852e1eca04fc03d1a2620d459d92ef0ee60a441c480ef0f72178478c853b08be14da029cb35008e344c04f80470c5e014c30c87cb1676344c977877313724d2c4c4882301de01fc77e853707da104422f87b119c61c3418087d1058e1a0418f8f3f032228cc58b8dbd135a266c3de87e912da1a445214053808e344c59a8053013f41442d68dca80a7344c59d804725de1dcc41180ef26fe344c023877316764bbc3e5882301de26e402983650186100c208861f0c3226240bb82ff013e1f4400791b10e1a03d4671828f037e11840f940f584062d3a077cd59005a0a2c3d940cf8f56097c38240c39a26011c06190510b5a372c59a40c39a26014c3e580470fa2016c06140cd9ab2471a061cc571465027e07488da80a7187c30e8675008f344c4dc8b3b008e014c0619281106a027c2088403081a033c5b580f50b6a16f48288297186206cc9dd9161079d027e0238d13018620d494080530f962cec4dc8afb0fa6262404f85bf20a20a5c1aa8c3101de033401e87590ef20e2c1e783cb029a04dc17389270b7a006469a846709ca415c5618aa515622b3c31f8bf512b903be1aa83871a3205cc1e740c380a6030c82885dd16760414201853102c21f2c68989b9082216fc2ae804700a62cec08287cb1a2610440778779236e1e043bf85bd27763e745f540ef80a6030c8288b3b020a14c468980ef09f222a4a0687b481df011c02980c320a2177459d8105080614c40b08d130962083c01b87d101de04dc0078f9d034a46bc10d82ca841f100c498853120a217840ba803d1e4622a414584610f6905868af88ed034a4daa082c0c320a217840298d13020a1d3c9f541058f96344c4dc81051676014c57d80c30b7e1572082cb3b00a62bec06185dd20a21f2c68989b91e86346469187d3007a1dfc7a18d23007a13e4082915f115208ec3da4105931216fc296846d00320a543da870d17d2266c5d38c1f1469030e3e58b3b013e1044061409f80a63bf402385b512d6083a029c0470f962cec68989b900a61044201840d013e4a0441a80cf226203d42da85bd0b7e414414b8c31007a4eec0d99165001e0f4484483cf0fa6086c120910b05e611c207ac835236e335427c8c310f620a5c3aa40cf9892344a05ec0171e45027e05e8b3b00a6104404f85bf01ea027c029852b0bc202f48568b3b0806104402387cb1a261f445f58017019e00e427c87b727f211aa067c4b112621edc09b8f22817b2cec029840d08221f2c68989b9008e027c2f090510a6226bc05e87b70fa6041205ecd1313721f4c09f80a302c2309204fc0471676014c20887cb1a2626e42da8cd509ae1f4427c87d3013e2624067409f8b2e11ac00b8bea80a7011c3e58b3b1a2626e4029809f017a20d406687790efe0d142df9051052e00f41c587d3124e44c422e8471931228cc8e184710fb628ac8ea900e88e3266c4d18ba712c21fd43fc93150e1a0c7c3dd8d4f079d11768d391310b2e058c29c83d1079e015c16782f3063e415c50c8acf13223b321a2cd13182a16e2066cd13106a2cec9ca939920a20a5c618803c817b02f48288927019906ce593803c819b033405e85bf013e03d668989b90f961572066c0bd20a2249c59d8597013e014c02387cb019a00e43e88beb03f2005c68980bd20a21f2c4dc85bf013e2fac14a91a700a61f4c222800d0a72073402b81f303de28cc1678191146a45ac4d888e1179e0ae44c187da819b2cec2cb8d13007a033441d8fe2813f014c0238b3b1a2603d404f8835070e20a43bf8c7720a2346401e40f59a262cec9e08be6813f014c0238d1301ea02f42f087d3068a06cc3bf809f007906ce3e58b3b1a26011c05e834501ea177402989b9135e06ca1a2cd1313722cec473847083670bfc82885e1007a13e40d98345214506ce00c81b308cd0d1627c8295177e1ed422e83450472138c2d8831a81eb014c0238b3b1a26165c07a85dd135e2672238c47101e603342de499d9a262cec3e58053133926be078838f1e7126762cb803d09f211b42328017036710dc5f540f58b6a16e4078803d019b13e406640538f96344c4dc8047167600ec01b9281017a16fc2f09051036603d40058053096244343db87d31312249c69c47b782ea165c5b240f5836602f42f08037008e3f8c4b587cb1676344c05e8037008e06cc7f185e101ea34d43e885bf250226e45f581f90abb1f4c4c48d3883f3165c28841b39a2602f4828804725021f2c4dc87d10fa6) (ReplayFast.packedGroup 6 0x139406182cf0fb6268c0548961154248cc31b40c387960f448328b6b048a04541b540a9946a1f9c514809d9336268c5d389610fee18f418f8e26804318643e8804715ae01041cd82490bee2d34223809d018603d45518ac1247e2b2c55c8add0d8a27ec0a8894112ba266c70688850c7218dc7628429024a02a4431871f125e008427841518a162e245d38cff19023bb402b831f056242f457740f596b21af436b8a9f157a47644fb8f5f136226d449c8943179e25846408e0d1d8a18e402b80a701160b3c0a68d2513b1030e02087d12735027e41883890692030c405409d808e2b9a020c7cb0c32289c3e88619008e0544009809d01ea2b5c2fb8193013e0ab451281a71d8a0b3c51686b70d8a09a40348a29146a19c40208a4684d329644f5828f035e07d400b8b1680d328a451a8069143d069e1569131133626644d18bcf04d22e9c49f896110f238340d38aa114ba291c562804100d1069e213842917122e9c28582490ce2248c02481a7146a170c7e086391dda125c1408cfd19020cfe09280a70e3d0a062e18f0b221e0d120d3ca5714822a9c9c783ef054e3e042e59294813f011c0c987d10c32054400980f515ae1e642fb809f0a160da44cd8999174e21e40d38aa1148e285476f8ac4834f44c43388ce9067e170c90d41938fa218640238151002603d456b813d15be1f6c51780470bee03d43c0861915ae1f440a88013105a04f40d3850b1332268c4b082810ce20cfc0c9850b140619c499f86b714850cfe507933f14810a064cd8a13148a0a843f792650501069e53e8a531502282c61489a312c21adc53f81939c3a1cfc2728c85100d054604e84470c321f4407a804715ae1e6412485f706aa064c5618aa5152e298455d8a87159e19c42e1850b0fce054450c81a7156240fc4d889b51272250c4b08ddd110a18dc88784291a3505462e18abb152e314c4d889b512864fb44b081511109064e02380f506aa02743e8861915ae064c5488a9314aa478c54c87e718c228340d3821b8d6e2a3a0c9c04701ea0d541c6809d0c321f4456b861f0bee064c10d81a705fa0cfc76282cf20ae0a3c58b80a3002e3d4461b81f504ce06fc36f831500520b0c748433f85fa09244cd899913462e9c49f8961110a470c19f842918122e9c5c487e70d6e296454e90d71f023f04776910f092e0d1619b8b22867f476455542fd9502080e35b8a7e834f187c30e876b0eb633c436f4193808e03d41aa86190fa22b5c3cc85f7013e0da402385f701ea1e6430c8ad70fa20d5404f809d088e09244cd899913462e2449f8961110a383451481930b863f0431b8639092e12f427881251629064e07a8355146905462138429054a0a8c5828855221e054449485c11eb1027e53e8a832202294c5408a0b15120cd416a8c290fce26b44cd8999134a2f3c38d871911be24fc4368cfd10c2220c43d889911b2027c4858541054a0a8c080c42710a9027e3e3851318e20ad415b819300d6055c127409d8fa2011c30c809d00260eb402385f70c321f4407a8203027a027400982fd055a027c51686c314e2294451d8a770ce201a204fca9f0d8629aa04ec04701ea080c09e87d10c322b5c12485f7068a02745618aa5152e298455d8a75159e170c62c87e71282250c5d3895f0ff2443c19b8100813b1f4430c83ad068a080c1c68303008e03d409e82ad0c321f4456b87990c3e18742fb8bf7013e3b141678f41034e2fbc18a831d001e3d0c2d78e1b0e82102404e41a7871a2b5c133825f162e2e140d3409f8a16266c4cc89a3179e2e245d3893f12c2495404f88852352170c7e087e719fa3bb43fa86371902125c225871b078a0cfa1a2c0470fa20d12101c6190fa2011c56b85f706ca004c17e8203224e44c461983ad256a48cc8ec85c30a161094338932d126d080e1b280f50f021874416886b051e499410143658fa203d430c85f7008e0d141aa836515862a9454b8abb14ea2b3c9428c590b8634dc77643658c321f441d680470fa20d141b2836995be3b121b2c0f506ca011c1aa85f70c321f441a28ad71336266449f925506d2027a1d6ca910d8629a21b4c6190bee142c8d487e707e90d963e88bed008e03d41aa87d10bee18641a28ad718462b7c95a91e323b203bc6468c5886ab0e34061905a868b2a1c17ecd0f150109a64cd8999174e24fc442939284371e041c680f317de0c5c12f8f4309fe1ed479784ab1eb9083e71889f48407011c101820f0c32469c17e821b09d609a45588a1114b23ae44eb42698fde269c3358d3d1d7e28ca10dc01d0c32011c2d1861f0c3a3d6c0ba810b022600a408b90770b764eb44dd420f9496290c3678a3a84072a1c0d9ca7f0da227ba0d3c01d0b463d6c0ba810b04d103d602380f502ef1f4415940f58c32011c07a87d11a022b2455d8013071a2b7435f86c114ea27f441181af0d2e1a6442c840f034d058654881058d7a2a5207ac0470c322b5c2fb8b2d088e1f440828ac315922a9450c8a9714c22aec543850b0ce21ad407a87110b863c7c3f38feb09de331c4d882a50546250c1eb8dee81eb2b7430c8047002603d45674105946218643e881050d7a2a42082c0470fa2041457385f70a162d7c57786bd156e296c8c48a45064230a45e582a10fde0eb44cd89991246237c49f86770cf20adc706805f1135041630c87d115ba)) (q (ReplayFast.packedGroup 6 0x183c59444c393d60b8c4e644af8e423b0a22eca830ab62a4a1fad3bd1e5e1eea1c6c38d071e28d2187c0130c1e0c3a1c6c013106620bc56587d1193d0c3e0788d1927b109a63e98a33008e004c307830f07ea0e343e883bb144a28b41349281146109a66d586f50f0220a413187b30f721c3428182690ae2156c534426984d2266c5d38a211eea287a134c26917f50e36519830f0026183c1c688290f0234021faca352462004a1c7c0130c1e34ba187ca33027b1f4400988330de904160b1939c80271f2c3e9801281871d0c3da409da6ee27442b689d480431b5451d4013808e04140098105013a030c010813d0f12063624489630e1635bc0048216827b030c09e818d071600f20c6c09d027a00843e8818d2071080e26192c91e7504f61018047027a041456b8a270fa2011c5168a25146a287c3f48a2907ea266c3ed8b1715be1b145c68ae913d5063641a91e8830f06340e3413d944e02740109397020a011c56b813d0f06061c8b88735120239847b0869515be0fb420787db13362e2457391071911061e04e93971df204f604e9397020a030c3e8888915b9041604e8021020a209c09e848916921c2a09ec105071e04f2082c09d020a1e249eb8b111e5e2ce47c34105820a008404e8643027b030c01e41058042027418792e9104a355204ec047020a0274009c7d1002502760828187027a030c0108047070e1f4455d84af159e2b0c54b8a87154a2b24868809d1ebe00cc4d989790d6a1172082c105144d069e36289f0820b1f44082813d030e030c81c83c5146a0204517850b145a19c43628a2913ce287c0d3912b140512f67a88fcb096306240e641a785320b9c5c38f41039904163e88187018600841c381a7152212bc08241a7808e008456b813d030e1f445128387253a030c25884bd09ae28c441a88290efe13a427181a70d29138e1c3883510521d6402384e306862c3c18a80eb0a8a3dca274c04719aa16f42da80eb1fa9138e2e1850b19b213a44cd8b89174e3adc55584e30fce3022271cba71246138c3fc82b1142913a63ed8b07059e373c51582990d6e22848ea8a1289c72fd451544d7870e030c01084af154512f63e88799207112c61c380c300422af435e8acb095f20d4414877f007a03c425784b108fe16f2248c6c513dd11c606f830a88c32df44f74187830e28ca22ec7e70d7e1c44274444b8d8a27ca213cb8d13dd0eb60d7869c830f289c3e8804715ae04f41e28081146a28845148a2f0a2a1f9c6308a0307ea266c3ed8b17171a2ba209ec7d1030e04f20a8c235043104f63e88047027a004c0a88c79159105463e8813d008e004c55d86bf14ea1b044fe8021018605443cc8021075a2b721c4c1af05da0b120a8c389007904f63e883bb027a2b0455b8bb9181104f61dd87d1027a2a547b18a90827b0eec3e883c502a228b45188a1f0ce204f43f7841b95be469c75f41518fa231e40a843c5808e28921ddc7d115e90eb620d8b3d0b7219440758bac871303c41c784af0bc616e21b5c6d713cd0da636a86d713d9064e02b8ee282ef436c4d48d5b13f903360bb80cd159105de0c986cb14e9030e023817701850d9617e83558ada0d1654f86b715390cfe1928e8286231a5456e41938d922c22061c0c30fa6289a061c0c3146502765678ac30fce2a1c552853f159202748688f5f0e2217e42fe89b310c625e448f84911b35030e29f87d1008e030c56b80210326080c5128d01250228b451a8a290b86287c134824d13350a063968b4484d319f43ed8b170d861b141678adf04d22ba45118261802e0982134c7db059e09a4528424d974e231c5104249a08627ea101c7d10101064e3e88047018600ec010862f071a34040408193034e1a5466a84b30499069e3a7874101d612ba0c9c03b02c316e42da80eb19aa25aa077cb67035a00b2061c021018628c4023853f0fa203bc57a801281df1f44010816115762b2456e86bf0d8229d407789fc82c31f440a8c021196a05445a386bd0d8a03bc4fd415195721b5436b8a6f01de27da061c781105a030c13187b310120e52092cfd9214d03be20d831081871e044168828813f1b245214069946201063648a2a80432cd43e58069004218bc30c80470fa2004c0208df307122b5c3c585f7013e40e441a8291077634ec3d987b90186139416780ef1346258431b85c3146903d62e1899b1332268c5e78b89127e258467e8c81110a383431b8639097a0cfa054c6bd1489027e010862f0c32011c3e8801300822a7c35e86b715460eec54e4069804218bc30c80470fa2004c5738047004218bc02087d11502186400983bb04050106023861915ae1f4402085f7004218bc0098a25144e288450f8a2d0152027c3ed86a305aa01a204fc09f133502a64428941013f2e9c51a8515118d0106010939700421f443c58add1ac21cd44118c188043011c0bb80410712187430c85f7008e1f440108abb0026027c04e8781106a0a4469d87b320ca4ae49249342813b2b0c56787e7150e2a5c5528ad7159243443888f5f0d7e26c44d9894312f222146cd86b508522da2010c0470c322b5c02083890bee00845468a930152310c3c0883505222a6469d87b30f721f9c38680c309ca0b3c04e87da8153186401087d102c1008630c804715ae01041c485f70042310c3c08835052234ec3d987b90e1a) (q (ReplayFast.packedGroup 6 0x2fe219840508cd028e0168bad1a0d021e01381ad010e40d43588466808f005c17984f100160a645cb8fcb038200f40b180470146009c121823504822bf41e993d3107e21242cb85f52025028e00b800b05320bcc5cb8fcb0382011c0b1802d036e0254a028433080a119c43a810507a6051408c80d0812b0bcc03684ee808f00a401584ff036e103c3a7859f08cd002e1798017012a13cc02384f1215e07ac016800b05322e5c7e580a3007a058c068806f078e10cca0240a389fe13ac3bd84b50f69002e051806f0015028e27981eb005a011c1798017215e094c0518433001d028e02382f3002e42bc00781db002e011c2cb859d15e204946624047817e310c27981db0b2e16840238293005a0bdc03780a3001e10045788adc85ef0bcc6154047817e310c0ed85a1008e3f2a05fc0bf00ae002a05fc1db0b1a165c2ce85a10aaa0bcc00b80bf083a116c17b8add05320d1441a8ce305190d161a28a970437086c5484345868a2a1c5678aa521ba170c452434585fa0d1428583d112822e2429292270b862e921e8c3ab110a1adc2fd8abe817f2e340ed84f3097a02fc01d83d089e70254179807902d2349225ec2f3208600dc0ed83d18b420f44146c2f3097902fe0ed85a105e6005c279806f007a0bdc05f828d03e6391456e84ff0f6a12d423344f3802e0bcc2ae81db0b420f1c17b8adc878f0bcc00b8c37005a005c27f846704a7100400741db812a0bcc00b80d7185e076c693806f02c615341e3855d09e6094c29683c7012a349c0b1801705e613c401e452d9ea611a433984ad186e00b2129c0951a4e005c17980d700de076c2a683c702c61574279800f08663d4c12982f7035600b427f8fe889e74b742a943c78a9a025483a83c703b6005c21b846b09e614b21e3c03b012a349c0b182f3002e15446ca8ca7078e41ac44a4551812a005c17980d700de15445c68adc8aa30bcc00b829909f207cc7e5846b031210bc007454d802e372404a8d2702c6005c17980d700de30bc2a2855d25ba005c17980951a4e058c617854503b615342a8455d8342427c01e4551802e0bcc04a80d700fa1f5417b8fce8a9b151400687d504a642c49af454580261882296c02d03d706ac1498fca83b70bcc03c80bb82d235b205ac1eb0059028e0d0835921a9025604a80bb05e6005c05180390132058c17b8f9d016a00347e840b581760bcc05181631ada025400b82f7028a094c16188911fd1028e005809501760bcc00b807d00de01e405a83c3009e076c234843101450f0e00681a11e82308401e80a3086a3f3a0edc04f08022dac01682930785025605d82f3002e13c404a803d086e076c03787d5014502561798017215e02ec04a814502c6003c6b6843300f211ac23484ad16d64f3c01644f18386309a275c43709e6119a05dc0bb00150f4614c8adc878722541dfc03b006e0a340f98bdf0791076e17980171ada11ac2348169095a02fe5b590a90059002e00b82f3001607cc27882f3058e005c00581f3077e35b42ce80d11f3a0a3414c82c903420d0c8b49043017e00f404a84eb001d02fe21b81250d66138481d400b85e60b240d082c7068645a4615801703b6002c8028d6d0b3a15143e881c30d5a1ac4858800f09de0e6401e83d109e6212c23384b51b81002e17982c903b606841639169002e05bc0b183c31b2a002c06b858d0a5a0bcc8b482c903b60b1c1e190431b2a1ab469d91da8017005c05f800b03861ac401e84f308d5002e0e6803b04de34ec3398551088a002c051454585e6005c80280d11ada1534296c0130fad13c617982c720860a641e08d9515b913be04a81631a4913ae21990b089d310444c944d785d636fa1fac59520410f161638f4500fe407a1ddcb190a4d0ed66d18c1324390e4650f8fab14050e3e297810d029e2c4ca14430f94aa156c5294269944a09367628a26827b28dc009c7cb002628ca023c1af15b9004e12680130c1e09a4126813d0776004c3078047194228c43b993950079011e126813d0776004c30787d1061e011c518877310524ed41c693d50722098c3dc850317ed0e36399898f0f650c3e1c786d284d300ec3c4818d09121e24009860f16c64c2c2de930f26d503e609180f903a9093651980130c1e04f412682691a021dfc1da882884d30c3c009860f027a09343e893a70de909363e98a2f027a09a412687d1071a00f45488a550f22069c01e801302ce0e2c3078299079e1b0c1fa8a68871b0c3c3e88269027a09341e2838c87eb140c1fa441b835a2d9a1e2c0130c1e00f43f8913114420f141c5879102ce4e543ac8a2d0ce2106c16783d10f4e0a5c9f7441b8026183c7628ebf1336469c5d3897717ea135c515870d0eb61a548be84f0849b0e34187813d04d21f4451380470026183c3f8839b0dea44c4512855b09d21d642778a1f145a19c420d84eb277609344cd8b170d8630b4511424d8736004c3078ba717ea09347bb8a2b0b7e1c3434a84f1a3be16d2277c0470fe20e6c51291311d26287c5168671083613ae2ad839b0026183c2dc85bf049a266c7628b170d6e2ba45c68a2a89d3004c307839b0fe220a47498391027616f42dc91650b7e176c4b58713185a2fda187c269027a0eec187803d1462004c30784fb0efe1ec43dc823f22fa198c2da85b902164ee2271c7190e3621fa26bc7e70026) (ReplayFast.packedGroup 6 0x24c62ad850b17163b12497c4051275236e0b7859d0cbd14963e3856d0a4903d62b0899901ea2e0c12e48b980f6178429b486b9c660d445958cf3100d1fee2cc80b70bbe08c403d825a8ab315642fd85c31f8224d45c48939170625744d8881b04ba02443fc88b906fd1b3611483351ac91abe82885330a6e42e42068ad48c8b01f47504607953e181c55444b185ea406c42282990b2a12c401d886a89e713bca0a85d526f10f6636f86b287a7272450182d314410f16514817589e6289a0b9c3d3079604ec0b940b7816e196205cc11904820b0c1b140b7816e335c05c90ad0fba08c205cc0b70c8a335a05bca2f0d5e0f1405c87cf0b3208c403880b7011205d4557866b00262b341e286af1072177c47290e90f9a492c55c9191137a25dc35c8a73197e4184406870d0d761bbc4fd846f172a16d20bac5df02ea1664299823100f6236a0bac3c50d5e02e63ee85df26f902de35787dd0d5e20e42ef83d9078a02242998231217203ac078814f02ea236c3e680b70d9a34843fd90f4816f08c41e285df0a6642e40a780b701721abc41c80f107b203ac0ba87cf1eb5239600990e10112196449785950f9a23943f590e491cb2394560492f8026438489986210cb2022429990b901d6236c3e68fc90fd6252246dc413175a418a3c7ca5d0fd62992357c6210cb21e4c405859920c21abc3c748c1a0ba33cc3a5897a84db09b40e5483789da27a23f0cc510bd24d446a1471593e62f844f840898112236c41b88c11016334ca3c87cd0cb214dc2ca8ce48113236c41b88c10f9641a4a3c87471016334c38a87cd01111c563e685370b2a14ec3f0859900363c9c00687149253094c51b491992b2139a485c39911cf206c51b48db906e201c460c5d90f9a20dc8598004896712cc40348a982de21241e948a58f6a0f043d848a18d7a27da44dca7314e24844769480f8bd2203a44ac2ed2585222650685fb00262872231c463190d18d603c863490f310240164875835e2ef45d68801258521c6039800e90c7313440e445588aa432242ac4e10a8920ee41c88068c9300e432448338e0a136c384482f866a3df20a0c31b062a05041cb482d8bc20aca414c5910f1614dc0c1882780ea003a412d065062d208e1a4831490133dbc59f47f3a1c2492a3f7c21506351f4e3b6837b10311ede424939e8f4f104483644658866100c232479193ba15a454a4567807a0714833878704e515962b28a9713be159c53a47838f06277c2aa8779204229d43ea8e548f17397483f47898272197a3c1c7790aaa40843ea85648f031a5c34a81b117751dfe03f85eb0a6d1de63ea91728ee727742ba8a84813b02748d04721848606d22b9d09913be2a1c2b98a748ad715ac543925722a2485453d456b8ad6495c8a88571242a29a22b5ca750ab215ac9668a9689570e1418a41ed853207b221dc43b068607ac25b84ab23461c8221dc2e7058e0b1403b81a1001e07ac25a82e71d0a12ac66284b707d6006c278843b0e6704d401e41eb85ce36fc5b581ea8e430b9c16391691e5e12d429d4713805239ec89c47118ee21cc43da84a50e051c3e39885010f611c2e55a86cf14f112c62cc801b096207ca36fc77d0ef600f2369c6630cc2140c2d446cb89121e146b9843712c61c2c74587370d66379c99380eb06de2e8c2de46c195f235aa0e3c189038d1afe03e86b58b26350a356c1650cbd1a8e828934a812f10c404b46758d86296a339d0512705097640b825d103519461798bc08bdf3c0c5d685ef06a6202a2d2c5690fb512ce2598c188a1f202c2f78d568a131ae4516442f885e1a7c118807f0ca200ac74485090b4a46fc28745a58d3e08c403f8651005614242d2442f846201dc217800f20d61a7c387465199e600b440684b50a6510be7448403085e14cc6798651237e0064234465188063cdc234464980760e5a1e2c3c50cb118be03f8536878b18bc3108bf1069e1f7c1e284b50c8b1f7476046438a6614dc25a8ad48c5f0d3c40586218bbe196230fc71b067634ca30ec5cb0c331c64664429f847e0a7a307c94b094221ec2e7822d1ef9182616a82288bfb1d6460d45f9853234322fac8191c263b522e0c59b1cdd16862f48f8a8b3f163c5ee455d8b2636ea2a9c6b30fad15462cc80171b2a0be44388039006e3d4c3d78f51096312c40fa454d895a12cc33143c397ae01fc6fb40978b1a005c1768099012e0f0c00745419516170c569417180fe1bda08bcf530072372432e8665022e05c2296c7cf0f9a166c28188430c123bec01d82eb1e6e423c26f846a89e717ec09e44ef8b2236ea191c01314c90c261918308897b4f9c52e445b8a2a28d2215d27314c910062fd8be116e622121e8c0131ba50f1e5108f4f14690ee61b7831507334a0c50f438b80760a6a1a2cfb123de3b3209bc115026e05d2129c25314510bde4a88a1e84a7280c4e48a21131a287a0f5d1bf0059076e47a880d06b22142018c335006106de797906e8267379c4604125828e1512001c8631232142c46b854119a2000c215410584fe04ca043c105010e365402391da820b1f4413f801705e613c497a8017017e0bcc278839902c605140a4814101a2003c036802d081e1a544b584b70b6d021e023801705e613c400583b7077207cc7e5803d27a605141c585a10b3a165c068884b010e06dc0518095280a)))) (q (q (ReplayFast.packedGroup 6 0x21ec77b83a31031196e3b6865a8ce70de467d465b86ee2062317c601024e18e22b5c01322651576152805f0571154e74587808aa33eac6f492c08a7b160481045078362103c1d044999a8617a403d8183175a1e2c2c1807088a3164c29b818300e10fc672683f0867f1fa419f43b596620ed2224cfa70aa102563f88094888b43ec3e4442d8fe24e92200c5570801107640887f2871f177c1c743ef8eee1c1a1b8c01319490d163f687d284cb0b4c41740cf84ca033a171cc69168d0b7e3b88dae800f004c0034077a04602da007c077001d039e073800e81c3038400740ed81da003a036c06d001d01c6038800e80df01bc007405180a2003a13cc9f704e71b6c53742498d7a4212108c9d9031b1af44ee4171829a197a0acc07b0bd6307208ec21304e501d6006844480a717ac41440059d16002403a8053023a00144168efd00fe1a4c7728536823b1f340294095a4163ddc1f78a5280a701d400987350e5a002402980550e723a2c39b870d04f20254519811d0aaa05643fa89ab170605c404e83a1146228dc51482f70ada347a0b8d0510c5d05662aa85bf0c5e05c208ec70d0e5a3a2c02980090e6a01d413c809514661ce439b8159023a266c5d3818d08223bf208ec7db059e047436b90431141063600980550fea05c691386bd247d056603a80130e6a1cb4004805300aa1ce4745870d02b2266c5d387f70fea0c7c2df8171128a06342fb92a1038b2b942dc418d80aa266c4cc8ba717061fd48bf847882b31f6c1678c6d0891025613c807500121f540ac80951465056656b8ae308224b1204ac013146e014c50f80750e5a02541678a310dae410c4f3409580261cd4396800900a601543ed899b13322e9c5c18a3114523acc6a38ebb11c501d60ac80950e7241443968e8b00ea01ec7d18a3301e7288c36a8a3080eb1cb47118739012a4144079800900a601d40d181c10faa1a640c784110dfe16ac40240758e72014c04a807320a203cc0048e8b001e01d429d853708221f542d541598f9a03ca04ac09501e604ce3e68a32812b280c39a8a3500a6287c38680090fb2025404e91d51d61025607987d900122edc07980130e6a002427681330e1a014c02a931d136a25844d58b831d163ac416a86d5144228dc51485151a8e371c75d82d5059e029407b8a230d96005c38f84f1085a00f41e2809501324e2a099c72d146103ce39686f501e504c654f86a113b103ce00987350e5a002402980550e1a03cc5658acd1592292450b8fab13561f3c5c190e922fd03ce07982b3146503ce39a800900a61ce438690511466139c228801328161144009805528ba05643af845101e626f45d38fab1fb503ce40b87cf078900260798008823b0b3c12482df05c6297c1d089dc81e71ce48be8e8b242a182c07985b909162b92085cf4110e20b1a02ac49916622932004c009002601543eb40f38e7245f4396921523ee406437f803d1c46068c8e740e98dd2279202ac72d00aa03a424486ff01e600f40e2818f0346388a079c0e90e724062074c0550e7245f402980e901e61ccc306818c81e71e14951803c81d308443c6408581e600f202ac73922fa014c745805526ca01cc00780e900ea2e647468d1080e7122c205867280ab002439c917d00a63a2c02a800f1ede122c93583710bee182c2dd81330f0e15ac087810b0d661074029873909161e348138a3304be32bc3ed8999127e196a02ac73922fa47dc74580e9001216ec37d87350e5a014c39b870d01d245f42dc8611007a004c30585f7010a01cc02a80a102d60e845c6811f07320c7c0988aeb023904c6567865515a10476308860b0bee004c0988b310caa42fc4d64085810a1acc0e18e22810b107451a8a27144a28cc2ad888512822e9c1c840098e7245f4042800910521962042ce8b023a02143e682b300fe13ba08ec7390e6e2b54088c4ef0cb103ce833878c810b1ce48be8e8b0b7217dc3e682b326ca13bc745811300ae1ce48be91f700a61cdc39a872d0e1a021422885910a0e199c4238fc901e6286c7fa8a0681e7448466f83d3068a28d2029c7391d1603ac08880530cb2414408e936509de20a403a8cf90fdd014e0098a3701e6014c74580eb0e7245f42dd87350bee0fe451a41319532022c0508dfd0aba2a22029ca33023a09e439a80f300a6004c2fb870d146e1f9440d89bd174e116c66440539d1603ac1b78bd50e5a044407985f70e6a004c13c811d144a1c3429e89b1135626d45e78b8312c2014c50b8a1d141e1f942e1856d0262205a29ecd330ffa11e62a08a2880a71cb474580f30e6a09e408e8a2501ee1c3481c85f7027a34cc4d889ab136a250c5c18961163e1f9440b825d00a62a8c91f856d18c218e46e38477824e1c7a029c6d50ec2014c2e1856d02631e7431b40538d3e2c7c3ea8ad7151a014c098800287f31c3437f831d06360dbc43b411d81e63a2c0758739023909e639a8a34823b41442dd8e950dfe0c7418d90c7029214f42a5854481e73a2c07580f30fde04742dc40f39d1603ac5cd87390e6a2024079800f1e5e046c1fc41119d1603ac39c82790dfe16f439c82790dfa3a2c07587371e86207c0098d5d007a2ed4088847709ba342478b9175038e0bac2a9427984f24c22088c0131de21cdc32492f081e7202424485bd022203cc0168479001d24de285855b1789) (q (ReplayFast.packedGroup 6 0xa8432c80290b222fcc0148183108e19642c882cf0fc5060e16986590052164416888df174e1fa419582ad14be3eac3fc871d0e1a16fc52c81831076388c34b83d3034613ba169c2d1144200a432c859111be0cac150901b1c16378415686af13cd00a65d38fab0e1a00a471282d300522e9c3f4832b0ff216fc7d5870d0cb2237c1508ccf0576015c1fa82ad0a7614dc209859907a62114a3d8299002100a65158ba71f5636e43f4832b0ff216fc38682d30cb2237c15083031de60cfc15d80570a76337429b8595082e18ac1f7919b005200ac3c99031026a13847c282170f590cfe32c82d10322066417aca2105ea279a169cba705a6471451842d38f9a2e9c3f4832b10221fe42df8fab0e1a196446f82a1060628ac00887cf108214ec209840b05a6155c34b8d8d16ba1c8a169cba7230a3eaa168c7cd05660a845d38ea71b261c344778375258207dc16882d30cfa36e444288df12ce2fe407e84a1122e20441568303067e0f7c3118836867f0dd44778ba71b260b4c33e8db905420cfc5fc80dd1d4e16fc2dd870d258207dc16887cd11be17dc33e837507360cac15082ad0f9e1c141c09059138a184443684d50a6e25a402b84491141135618185950b321352450c953056d135648d86b909a9221628b87fb05650b4e1688799174e3a9c477837517f203f46c984a10e1a0a8448b88df05a62dbc441819112fe1ca437086971b7121de5d38ea711de0dd45fc80fd1b26128400886230b9d0b4e5d38ea71b261c34168887705a616fc15088df065627245128a2b0b32210429b487785a61fc428b8fe51392075c22d42d1974e3a9c477837517f203f46c984a125820a8448b88df0fd20cac1688043110621fc43d88bf11a2225c4558a31161a21dc66782d300d6146c06f802f00ba248a43bc17d18de06722e0c02f01bd0b4615b82bb05a205f45188883161a170217ad01b05ea0a642cc859512e9210602b8e08907738945b7417f8d0e05fa417c8411be920b63628a00883741442f0841a90534dac18d482185621492404d39111e117165c48ba71efe1efc2e245578aae1a5a3c9c1350a8a16d23a9c695124e1d4a351c07f1759170645f819c8b3709046334557834606b40168ae5256d14b627e840f08d900fe4e18961137e250c49c8ced0aae3ca41eb8db5007e37c2178c2f105661a8c03e8c051d0913be038853685f71e4c15940c78cb20bec2cd88430fc6140c2778539018e11b2277c8430f9e1f3417d859b0fc6140c29685c1018e13ba296ce6d0076137c84742fb9086166c29682fa887b00ec21e47fda61a2afa3fdc7710e091fce43888f089b31fcc40f85b90b76136401e47f381e22d0a2fac03b037e448a13bc2d104ee0ddc3b485f4864717ec19147df80d600044e746f78dee14c6679835f0a611bde3ef8bad00fe0d8437b47df8d2a104c6fd453199e606c41658cf3036217cc5d685310d351f4e3ea8a0c8f9306b40f747a384e2461a35dc16700791abea118a028a1328ac28487cd108a28b435c86bb1446279c2ca80c08c5b210c2c887e28a1328ac48c8509144228bc4728db90c8a1f2c2ca87cd0f9e28dc3f18a2d144e210c3b28a291ffe332c50f89bd174e2c2c35787a314051426515862d0a12288a316ca2b12320bbc5018a2111ca36e43e58a371b2626ac5c187df0f9e1f3435385f70c5a0f12322ca23145614263e68508822f140c2cd87bb0fc6401c08b437985da191206cc3791a91025e2188435002e155404b80d701b201bc0b281a1184200f23cec379125507e6218840303f11e36654863c8f0f212414c87858a061eea30ac4f90079184e309861500791cce2b08d688e0f1b7c5ef86b28dfb186c30b803c8dd31ecc6bc87968d13212436f8f010dbe00f414887b283db06840f646578dbe1ed2300c6cf155916862ce8f2a8af718147c1452190922dac1e683cb02da143e14b802c878313e43d8415d907a1682093c12702b90e3e14c8f4d0f6a2124446435b82de212432842f98d121482118c7a908d9076e3008820836f180c5e141119c6606dc47a409f8b3222e417c80b70ff6177c7608231100a02e41b1823d1cc207d400b862a80ab015404f856a80ab004c02a409f8bb2027c52781111e25027e1ad81110bb220ec525838f107a0024406809f140a076c4808a4283b71764088883b03b5027e1568cef013d0e3e78181118e6a290c08881db83b6292a088cb131072143c08c811083b71b2435b86cf1492291451d883d0e5e303a04fc7ed224217646fd8a051076292c51e88112266210441e8a3914920b5404f85d91cc2065c0c893e5063e2e7430580218ab628fa004c7ed1492204489991210bbe0084520835b0012203440381db013e398420993e50172191c6a141db8bbe3b2476090a10b26195c1c785b88013002404f4021a242177c3f68a49102244cc3ec86230af600840ed8ec92346120c37e83bd8bbe1ba20edc5df149244cc3ec86fd03b6203440383bd140a4dcc18f8851173a2e3c1e08191081a104c00d81f522791bf6002809e8043188c89085df1492204489987d90dfa3e8c01043bd901a201c1de88508dfb177c03d91a31626120c374457b8bbe188c3ec85550af6201411889cb090601ec58986e9a1fe4dd2265c4cb04a2221a031c5cd00c63152365cec513362e9c2e58931093e332230ecf810c3a) (ReplayFast.packedGroup 6 0x502172c1632006349a16cc3c5102d0b5e2e58dda85a7133400a42bb933626645d38b831a66316c6c842ad8b0213a2112c5e71c8508862c98498840314c429d84131cf60b2a0dec29905e63d420cec0e7005906663f5881a830701f47d681ab20f505fe201853282fb1cb43fd408f9cc2023c969412d9dd218e2083c2e9115103f6554856d1515037e4168abe81ab083418d4061800a2f9a02ec02d1cba2f4202cc0eb09b1014e34a86970826068c0d68053005901364358cd6808b1d3c3a19200805f163c7954001802628dc000802f174e1fa419580450ff2237c1568d2d1ba2004406a818280032e9c3f4832b005201143fc88df039e000457681bc80032e9c7d587e906561fe42508059045a23bc150886102fe22c4000402f974e00a40228fab0fd20cac3fc84a100b208b402e88ef054229841ba92c117f205f407e888310c221ec4bf894f009a248c71a802f039e21da026c22d0d0e1b9c394404580ba0134022805911de2e9c3f4832b1f561fe411684a100c2037c960817d020e073c0cc89810dce01645d38fab0fd20cac3fc84a1045a21ec00982a1055a248c2768e351c0d041e5d38fab0fd20cac3fc84a100b20a840bf802f1245037e02c8ba71f561fa419587f9094208b4022804d00c221844758899005202941cd88df0542024c0bf82e5056e248c28d934e80c300a402e8ac911de237c3f4832b0fe20a84156830301ee172407e81bd154a0c1c167884902de0dbc5b0404d873623bc46f8ba70fd20cac15087f9067e01342e480fd037a0c1c1b783ee809b2e9c7d587e906561fe42508059045a23bc15088611162018400881cf02fe0006491802f000205f41bd8304805f01645d38fab045a1fa419587f90942220c468887f117a218445888ef054206745998201009a037c017812d0441018602c8ba71f561fa419587f9094208b443d833f008a23bc15082ad0c4621240b780d502fe041c4918dcf0ca20dbc960817d1c6a0f7a022cba71f561c3402c81910d2e0b5c5d387e9065608943fc8fab00b22e246dc86e1008a435c34780610b862d2c4ea406191be0cac4e882db10ba0182022cba7044a3eac6dc86e105ae00440e787e906561fe42508059045a23bc46f82a10a2e475415b81bd10c2220c0bf889911a2248c3ef804500c32e9c7d587e906561fe42508059045a017447788df05420b6c030886111060f7c4c088b111a21a840ca82011332037c5c18eba844b00a4519862311be2e9c3f4832b0ff203548ea8183837a041e3f482a100b22e9c19587f91f5612840bf8923045a188c46f82d3056d035602c8ba71f5608b43f4832b0ff2128402e88df054225f416c82b7037a2604169830a80e7034406a859d0039016646f82a106560aec02e88ef174e1fa47d587f90942041c02c867d00e6089443089811162248c373818286172e9c7d5802911de1fa4150892301261b9c960422591be0a8419582bb174e1fa43fc81071f56333c009802911de089448b830b025a010c20b88d301be22bc474844915a20dd41e9444991be0a841958ba70fd21fe44778917082e170c1b7833f199e31941f7c2ad07de373a20bc8df05420cac15d87e911de2e9c7d582250616010c48b812d0ff2041c66782d705b638121f7ca2914420d6c8ea43d381260b9216bc029146501ce02c88df05420cac15d8ba70fd21fe408385bf1f5612843868057199e00a447783030a3601141e9821d0e36089448b830b025a037406f88af1156225c4a5806b0b9e029416d82d70c462b0c54389fd00e6114c34b8be70b72068c2d5854f11e10f4e022851b020e1284430889907dd016646f82a106560aec5d387e90ff2041c667802900b2146c02283d307df01ac16d8a3287a72e9c3f4832b0ff23eac250801311de0a8444988991156218461d8225122e2ad41bdc30b06fa037a02cc8df05420cac15d8ba70fd21fe40838fab0942333c014892306f60b6c02c8ab11d464c621bdc2a1174e3eac6dc86e111be0cac15d8a2b174e1fa419587f9020e3eac25088ef054230ec5fe8861110622c444c88d10fbe0f4c100433f9462017602e8517174e1fa419580130ff23eac250888111be0ab41f7833f039e0b6427681bd1c0d0cfe1f7837b174e3eac38e87e906561fe44408d4111de0cfa1f7c303055a1fc45d380290f323eac386871d0fd20cac3fc85bf00ba145c25088811a8223bc46f82a1133e2ac47118ef317ce1a5c34a88410322104c22982bb0aae041c430888307be226446886230fbe02942a585aa80bb2e9c014841700261e645438203119222ac3f48f7f15a20cac3fc8fab11de237c1508c6f07de0aec28d805f07a6248c02e8306882f2e9c3cc8fab0e3a1fa4440832b1a821fe4477837b18de0cfe1f780fd23660cfc0be8ed911990fbe5d38fab0e3a1fa419587f9094222046a088ef05422184441817f116222fc4688923033a0cfc026817d23e50f4e5d387e91efe0cac3fc8fab11de0a8428d805f1246037c09683d286f72e9c3f4832b00261fe47d584a11102350447788df0542333c15d82db020e218444188b1113223443ef851b00be248c1e98a3700bb0dec1be805d08e10f4e9608bf90b820172110c22125810cfe3f4832b05420c1c8d9825504410b4e28d83de82ff08b4846817e85a3104ca3d4183860a0c2c0968e5880533f2446f8ba70656))) (q (ReplayFast.packedGroup 6 0x2dac5cf813b02da2f7c05a4563937e27145e7886d0fb618cc1d4455f8822163c281855708da06b400c45578b1e3974354451b8fd61a8416d899b134626b43998ba71aa6258419d87690ece1d740e58c7e8a130bcc6be44f3934625844cc8b830c5d139e14c931089af0f243d583cc897727dc68e89f884db06b431841cb8b8e18620e4c1c9039609b41378dc489630fb47df426797022bc42078b6a82f3044c0bc40ed81da0c5a0c3c267030d11ce575846087cf0f9c34a442f8e82474a033c05f00ce2c6a1dec6dd17560ef4066442580e24e4406b40bb80f602ea1decc5d105e1b7439a869508260ef2110c2210fb2300c212856500f62f5c066442587864a5c1e18425107a08842178b1300f60302217c403096a0f0c212883d04421f64060875100e208fc1218add1c4610a600b8f54884b34ac1e140c181821b243c8422187861f642cf82210ac9108627f846c81770bcc05d43f9839a4db43bb870487eb1adc54f43c3944e15845144379802e0bb431a8378876b10dc27c846a847707c411d81f287170cdc7c889ac86e316fc498433f92ae3fda191c03b006e1512069c1652006034a17dc3c3101d0bd60a48ff885e3247443d42eb8be60baa177c3db055a0bae5d682fa8593003c29b42b38ffe48145894253a00623c20f4c5f10e8a103497641d780fa0bb40d782c883732074a3d838b0a09031e20980c682f708fc3e44155804e310205cc0b90d3504d69948a1c822f2a744eb8997191d031e3a0869c8183275c2b48a8e816f3d0c40f409f989e083a04dc10907bd02466dc87f48113003401b9051043204d429d8ea508fe418408c906506d901de04d88f080b31c6c38c887a80a7373c519404d83522de2014c33302a9001e52b832314a900163e58a370f9e1f342738005146a0224518875f0052287c0038077016e0acc2ef804d12a21f744e28ec1100a21b41f380591202014c4b4919a80b3287c03b92830112280c494809f08e5014e0028a350112139c3e780530b2a0d7c73d8cf317a1014e2ca842e8053001451a802906a6188402c4029800a28d401480890f9a02dc3108b1306e100a60028a350f9e1f3400380b709061cf4016400581220014515865903ae28c428487cb146e014c51487e50fe21f3c51384e7022e00a43ac8ccb137a2e9c35c8a230b2a031c3c987090b7e41443fc820d078e287c42280c11d9e0bac27640c78cb2001401481d71462142482c8701018e404c0bd9247143d05ee32c8005018e0cfc0eb8a310a1200a4380848b0f9e289c515875909ce014c51487cb146e332c4df89710d72288c97789c312c226f45d387770cd20f143e68001263e233c501800f00fe0bc401689c9034a158c0c781b903961aac0e7842905ea055c142878c818f19640eb8a31000a142401487010f9e289c515875909ce014c51487cb146e332c35c8a230b2a26f45d387e50fe216fc2d887f9063e0c6c50f83c700023b3c1758a028053045c002865903ae28c428487cb146e014c3e783c50f9a1c1438184830916031c0168e65046a08dc1068a1f00520cfc16585bf09da12c41da4029943e28dc0078071140613b401484b1120a094a063c65903ae28c40028509022e1c0c24587050122139c51586690f9628dc02987e50f9e289c07b85e103d2287c06387250e4e21ec177817b031631c419f807f1406469c2768925039e4d8c17a433f8a7614dc2ca862a85df1784013821715ca2d742dc41e9991608540928827067d045e04880050cb2075c51885090f9628dc02987cf078a1c346ac85e10f261bec0638a1f01d60fe2063c7cb146e014c3e783c503ae28c432c87cd1fe6288425884d709d9024632c81d714620014284877525324ec44b184890e6217842dd85b515aa03ac321853b1b5a16540068f26800b075c5188091145e001494c8091145e00140eb8a310cb20fd40298e1b018e516c2a7936f00fe178426b881d0fba14da063c65903ae28c40488a2f00b6102c0028bff0f96014c063841b20a213b44ab8583048220a450f40c78cb2075c5188091145e016c2058413000a2ffc02987cf0f26146c2ab81ad034604942d9802d104e23c2048c05314521f3c513865907ea288c2af84e7084a075c51887cb146e0f143f286710eca3f744df89bd13861b1c4a18971174e25dc4b089e708421aac048945b1406106c0148d4d0c3e220c01288d1123e07fc37c8c6b08de12ec3c9405383ae28c432c82ef00a6031c002804509e5031e02982ef03ae28c442186590b2214246ac85eb0a6e01ec089879f1bfd014e0eb8a31108619643e787cd00a62f9c28180c7022e14243d8877503d1014e32c84e7144619140298c0685df075c51886590b221dfc2a78a2b0c5a0bbc48c454f8e9e1e020ebc4e70f3246f432c83f51961031e0eb8fa7018d146e4f384e707ea15ba277c3430955025604a87f4841f259410744e98d9e29da270ce5d1d19136671589f289ab01bc16344cda7e22a5224cc9e90dae2922230c46109032b644f844619d8a118207ac7e501e9112624086d10dae28ac2248a308903002c4f3447182de1682229ce5f0cc911263b584178eb60e821e9c2e7170206bc1ab8b6685f718c40d68cf285670acc2c8883905f50dee512855b144d0cfe57288f086574544534857114f50c2e4448a0e81c7085410680ed01c612040164307806e) (q (ReplayFast.packedGroup 6 0xcfc18b80e70f011ffe3f588171e0a17dc1b785b9062e177483246b9919637ea24ac48f0d7212523fccef71e091fa616382c50fcf020c0a847e58ef203ec23246b983ee418418a4645a66e3dea0a8c31b103e05422afce49094e18ac8db85b91bf637040878ce086d304cc1b445578b2e2f42046c08d064616e21b4c6b90c890b261b48c8313f5056616481591b090b262af82c90aad1f8e275803c8b3334fc1ad805288cb2ba4319419fa7b610dc00b850308ca0a542cc8243033e1ed403880d30dbd1f860b585db0cbd1f7e2c987c881eb17ec07a42d98fda0b6217cc7c505f11f762b591a481c73e8407147d98306074a013c027130d1f5e3f882ab1a991f3e3f882ab0ff11f363f882ab18a5158e3f28562812f0bb404b45598fca156228dc7e70a3504ee173813a822f045c31a471d8c4a328a1d5c71d075511163f884448f9715ac82f44758fce11d2044c2ab0111018e2ba80628f9320f43f0465185fa1942255ce190c6501762c7805c840314c410043ef85aa0fba183c4ab060d04c609886448f5b0bb443a4665805623b205dc597017517d601b85f487831dec1e041598b2e0562327c3770c9d0a260158288887317c421c4481890219921bdc37b0c651e7e39c936e8ee701a4319469b8ee61a6a187c30f0d551a8689786a08f272b9c328445587ca1152288c4050a211e465f384110b2e264c3a7478d8fda206a3c4c7b50f620a443434783855628d428a87f48c434e44310441f805a21c45b6916903690016002841e811300140444779800a467a029c00500a505de00281768ebf00148ee4311800a0c42369c0050da5033600280cc8acb00142b24743800a1de22b9c0050ae51cf60028782813b001404e46c1800a1b02393c00523cd1c9600292928e4700146c0471d800a2b6a340c0050d011bee00291728de7001488e46e7800a325a36ec00515c5024e00280928af300142bc46c7800a26222d1c0050b450c0600283008d5f001442646ab800a2982354c00510a1169e00285a68d43001456142ff800a0bfa34dc00515911a3e002884a8d0f00144274669800a29d22d5c0050b5519960028a968cb3001456b45a9800a16a2328c005150d192e00287d68c8b001455d4635800a2ac2319c005146518be3678a2285c30b84479462d802e16747a94625800a41c451940e38e0a038c381462180da23c2155c013055628d22f9c531101505460c581508b934cd45e944c19a620502199c2d51d5d00a63e0833300520adc40984c0848f0a5412342018a76080420986931bf5146e19a82d518c21f6c4d685c90b8e26645e7871b170608a459080d906ee146a2b1c8190ac619022cdc72d17ce0e96381888d0f61087e1ba8f2d074a22b4590821f1189125e1ba85630c4a0e021fdc49707f51656406831f1725146e26d85ff1605136e4cd8999174e2e0c43e8816897f20c45bd425984b223f2243c703111a1ed223ec34305960b1c17381b488eb1c6c19689ac889f1f541e1441f85960b1c0d791f885931d0c318417f82fe0b2220dc59d1ae10fde147870d06f31ecc32587b485e30a645f242678a061ec20cec57b07462c0c40b881904aa0982071c213041a038c01e847d090e0672130c6f10de619dc24984c505e211d212bc2e704cd092e5d782c8844b05bc2c9822516d643e2101cd47110e080a0e9c00b025f165c1bc934a82470a6445440fb85da0982021c3210542241c48288e111de0adc182914504ae04bc02180fb16e903fe19082a105aa26fc4de89c511c223bc4368c65056e0c148a283a91dc20e9c0e980ff0496048c0218bcc87c3156c2e582d512621f6c24f88651335079e3ed89990fca2f143658b2283bb0bcc03680d081132a245438c6114a5018603084110a36249c5f38089208a3f0c3d381e7104e07744b583f683cf077481085970822146c5788be7124e02248228fc3029e1e9c6628f9b07c217cc67a84db06321f4420f41dd83ba146c2088af10f4e2f9c4938089208a3f0c8108597029e1f4479883e1104e079a1f0c51b08221a6421984bf03be1aca0eed0210b2e104428d8af117ce249c04490451f86053c3e881dd03cf00b44b5903083bb146c5f38411124e02248228fc30f4e40842ca8b010d32113c2f988270226202c25f885103ce07941e440898b362f9c39f87d121c22c0428d874f0be6104457887a70a7a1a64493870d083631dc7e185f716ba209c089821908660f840448a350c420ee426b8299079e07743d086b28c4318841c8459b97ce1f443a788cb0a361e9c2088af12042165c49386990bc23f0c4138433198a166c383814918ed166e8b384870b3518864d58b8311cd17ce08c8f2f1f85146e81085970b2a1554580853d08221a640c88be70e1a111c711873f11961d3c39685f30352062c3e8851b0b37166c29d8f2f1c9d166e0a7859b063518662fb905118ed146e276914123fa146a2f9cbe71c461d3c2088efd1c3d179e5bf8d9c897f2c042088be7017e331426784be8a37292c5278a05149a291c51f89cb0a3629022e0c1a31ff916ce3b887b48b43051c3c44599802e07bc62f81c1007a01c406945918e1a1d3c664839100f605a42df8f3487970a6438881ea82770a641e58b9f1e9a04ec36f45718a6e14cc03d8413181915be0d78bad1cf622522b4c2cf2086130e96c84c2816b13ec2808849264a) (ReplayFast.packedGroup 6 0x258475d871f111622743ea803f144618cc03685770c46280c16d8a27078a18f4226804a80db18cc0b98a350556014c05d812914621de414c8a031a7e0b3c51483ef02de212445482f106de419403691a7143e00044de878d1b2217dc3ac866118963d342c5870d0e5a25341c88551145e26c4375892482e702ec0948a310ef20e6c437873f187904a601f8a230daa18ca082c78b00f6138205dc03f0133288c57f863280eb120c2da406d863e16fc2ec8f2f146a04a43d9403f817618cc69f807500a6026451687d5078a289c1e1806d063e068c5188a29002628dc2238a0305b61de41cd867d04fe018451280a3055628d422d879b0d0a327401f911f0ec61d8423b40a386ba028a04cc633034640da043c5bf0b6901b63bc86331a7e01b40b4816300a6005c16780bb04fe04140168099010d01b631981a3146201b457a40878c66068c37a406d80da068c00986331a7e01d45148053002e1de416787d5144e02ec13f81050b82018401684eb014605cc3478087079902ee31981a300d101b60d187730c6634fc3bc8053034628c400b82cf077e01b457a86331a7e1de402980bb144a068c51880751452004c51b8017059e1f542e08a2702e602fc0ee808b2006118c01e8a2f212235fa036c6331a7e014c0d18a31002e0b3c38686bd145a17043198d3f00ea28a43bc8053017628942b681a3002e1f5451383c5129a05cc05f806d03ba022c09f8543023e25042f28ba70f05068e3198d3f00ea014c00b8a030ef20b3c14c81bd03ea06240d181cd0e9e1a4c0b481bf09ae1424a0f87a91d8e011a0dfc6331a7e01d402981a30f22280c1678779039a1cfc38687831362250c3a78169144a06f400b829903ea06240df81191ada34942c6808b220a289c1e28542839b1e4413f81cd037a005c14c81f5031206fc5148f4d0f6a20fc27284f909fe28d422d8047005a507c0b483c902320d1c6b68a1f0b1a0f1461f41a38ef2014c3198d3f039a0b3c00b82991456068c7c641cd837a0a64137828d0ef6011a0d1c017177e13e402381a3145906fe51480170c6615541e1856d144a07e421241a38d6e18ca0c6c299007613e432b828c8237058c36f409989e21f8a03ac633034613dc02980170ef2167461782cf00ea046c04c8c270079046e03a863300a61de416781a309fa005c2ce8c2f02de3d6c0a3813f01b608ec016811b0b7101d60298779059e18cc0c681a309ee005c2ce8c2f02de06fc01e809903e2074403a81cc83e3014c00b87790b3a30bc31981a309ee0b3c0b7818d037e00f40f881c108d20b94202877283e318cc0c686f4837f005c0df41a39a7e063402980170ef21674617816f059e068c0f881bf806e070c0df8f5b145a4e448de84310a2107c600b859d185e05bc0f881470c263d6a0f8c59d002e05bc06d841b11b6046c0e881cd1fd21e9c7cf41d18b3a05bc00b87d5038210cc1728f5a8347167400b816f185e068c51687d504763d6c8be85a08347167400b816f01b607cc14991bd0a5a11ac0f8846d005a068c1f2806c831b34fc02987790b324b949ed82f5037905ce5188b1d144a28c435e86c9145628b43118fd909ca014c69f80170ef20b3c2e081d1031a05ca0e8c5610a7e188c045813f078a235c4a1895f0c6e16fc2dd418d802e10140ee810482e7005c2e086231fb209fc0b984eb005a33140ee41738c46243200ac0150c6504c6354880a802b05cc3d3813105d63f0c5f38bad104e0f54208869903222bc402b853d1a06167c0e7818d14061b1c22387db1336268c46f88a705720a8c152885710e6005438e418d82e61e9c09882eb1f862f9c5d6882707aa03dc208869903221c344938af100ae018429e8d030b3e1b1c3f8839b097e280c63a87db1336266446f897717060ae43e087c505420a8c152885b11ee0d04111818d158e0744378418d8c32492a0b9c0611a061044578863315de0b6c10841319a062bcc0988fc3029e10445f38b5b0ea504c68108af30026018429e8d03082215542c7863302e609b40c681310fb5063651b89991706186420e41319406063409841738b7e18cc347870d11463cbc11f81ff0fb61de4167817283ff28dc4cd8999174e2e0c66490ed0839063616d818c83a31ff456641bb8bb220320c0c85b125900ce0198671098e13145e986f903fe0604192837503760b740e883a69053339c59f426384c609c41bc48138c221b4a407c5f70b691fe64d889bf0ff1201614b917c9007059c36f477d8c221a22178c84905e11b662eb85db005a0a5c4248d790f764bdc93d467989f6183433145af807a03c418b44558cee1152267c0eb10f24daa119c23305160502252d263007911bea2b85b487d300b41208b6686530fa419444558cf2019a168cbe705320b4434a43e7858e0b2c0d78300876f1f5432c41dd82d20772135c77d03860a3c35987b508aa1a52123c6e90f6609c41358314840b19c43f58811076e1aa467383e70bee1bf468e828f137a25dc267846f0bca178c401802d035a0814123446f901a16ec830846f094a1be43da81f704e20c72267c5af26d620340c2906087cf339c26780eb26d60f9c34a919901dd133e2dc85bd0bca178c1f3848d27d200b426780c3852a030a1dbc6d920b90cfe03088cb195a419434b833f070a0e0c36f81c707b241f467b83b70f610cfe34b8d45195a))))) (q (q (q (ReplayFast.packedGroup 6 0x44c29b40b98c66003405c810d0286030403084110e6a0c42060c0c113322e0c0a1810d0b1e17a40068d43029e16ec2dc84890bee184401e8111146e00246d141118222207a0a1c10d0b1e00340a140c181822c5a0a1c5e90a664de46a1410d8bd204340ae883d0bda06240a18632831315fc3e441438aca0e642b5800d007e1f6c4cc8b83146e206c2fb8394821b18cc006803f0bd202e42b287db13322e0c0a1810d032e1cd40888a370012368c17b85f70eb216e4382810f046e0d8a086c00d007e02e42b287db13322e0c2f4810d022228dc0048da30bee16e42da814f04fd04360a1800d007e02e42b287db13322e0c2f4880b04b6062451b80091b4617dc2dc810d0b69062673880eb0c5642842dc4143801a00fc05c85650fb626640a1811107322e0c51b8a311da628ba0a1c0cd001a006c17f85e91016203416e874b0286053c321853b0c8e102c34985b5091a00ec14f81f50591050e2dc90b9214104462f4906105ba2d5c73b86270b7502e62f48bb11bed0036009800c81332aa41ba8a40801b003473d82db01320444354873b0be2120c2da85bb028641643814099801a39ec2f88189072218cc85582db0dba01f405c834f01320b940f4853b0e8a157c2da85f70fb615ac4cc8b83121507a62f8835f083614da0c4c013001a39ec1ea811103121aa41b0848303d10d860c483d502221aa40068e7b0e760d3c2f880b906c2120c8d185b50b7614ec29b8143095a16ac7c286fd20e61d7a0c4c3d5001a39ec2f8834f0906468c0c443d5801a0d3c1cc8e7b063e18cc04c856b05b60f5421c86c70fb626644d28b8310da28a420e8a6513c632dc54d441d9b462f84003886913a50f56319800d069e39ec2f880b905b60f541f7c7d517ed0f562d5835f87de14da16dc00d06be4e1c0068e7b0be210720c4c5f10a760b6c25a906e801b177c009818904b601fc406872f0222003421286a88313004c0c4420186de3d2c1cc41898bbe0034100842507aa18cc405880d026214dc29d86a90f42100c22b82cb21722b940d081890d66415a212c5e90b1e14da100c5df00fe0804098c13117ae2032100c00d0bd2163c10083efa34644dc29942018bd22fc410085ed001a163c0bf807f00ba06941048307028200ec9228fe8801b177c00641b5927a2a72006c013001a065c40681110e5e1aa412d807f036a14da006c01300190ec652083b119810f264cc8b830f950efe7b88a3e85f712148fa400d801a20349c380cd04031a8c100400d85f60f54406880b0d522f5c03f83bf0e8e003217dc3c905f60fbc06643c98c6642ac1ea85790132202c40686a907922f5c31587d5213a39c43ed89991706203c3e543d58be60f5435443c98a7614cc03f857f07910e4603e8390883b033405cce7b069e1d2420980b90a75092e125802c86bf0d7c1b0805c8837120c8d141b58a76191c31585b4801b01f47ab853b1e4e003438981b524690fbe6fb807f175a1e021eac73f0a621ae21e4cbd70d510efe2d585368723103429a438f88fe003a1b4c66906d218d204cc62506821f6437b809886bb29643678a508683119457586aa85cb177c35f934b0d521c9483784b525fd0b7616d814f0b7616e425390a085b714dc29d8647094e16d2166c751052700b4679853702322032146c403198904362ef825b032e043413fc62b0a75054e0a985d284770664517417b80fe2ef45788413081600b400781c102f5088ea2391a3059908461a18d731e1a4bdc2d741ff81d6426c6d8936a83f30e3c38141f1906607420eec02d0bca2032042cd73090640b42dd85b5028602120e8c20d231e4bdc2d89270839b122497b41bf825211ba0ded1d7007a18442da41a39e1a3e8438184890916120c97b803d20ca03b20c6cb250e05014e0b7859d00a505ce02380390319058e381864d164904a6656882881771adc3764087902e30d431b406d802e3e3412181f480a7005c6b68d270b82013c21985108097005c7db403f827a014c05d812914621de414c803f00da188c02580870eb21ed40b98a2d02c6386a0b9c06d0c4600fc0258053025228c43bc8299010e1d643da888d0eca1c0c51741638096014c05d812914621de414c80870eb21ed426884d309ea00e40368623007e2234511863302e628d469f8a03059e1f543598a270d2a1a5c07783ed03be05a42ac8f5b144a14ac2da4087809600fc511863300da15dc0b98a3500a602ec0948a310ef20a6450182cf02c6068c1b78d91137a270c00089610d86287c51692f7070a1b7c3ea87b5071e289c27284d3010e3c520b1c6331a7e1de40b1814d009600fc511806d0c4605cc4088129146202ec02981bd23d600f436f826b0f12232c28241bd809600fc511863300da15dc3118173146a014c0948a310ef20a640de8a2d0ef61f543da8a27078a13944ad41bd807e288c3618632834728d4155829914060f240d1831f0c46205c34289bd0a2a000450f88cb20c9068e3118633078a1f548f5404b8c6600fc51186c3145a012c07bc7d5144d012e3bc86331a7e02ec0948a3102e601b407b89ab17061d3c0b48a350556014c14c82cf19962f840258cb881ef1c343118a350b221e0a025c7790c6604a451880bb02e601b43a7872d145e1d9451687690ece03dc3868a350556280c16d839b063e0d1c3fb8a1f136226ac4da89431706) (ReplayFast.packedGroup 6 0x4c44df8bcf0fb61b5c3bc8569026a2ef423941358e9215bc4f34131946e0ec43ee8a31190e0efa08ac0290d5221643b94007946e39ac3c78007102d043e9048a4514263db440c8251265d0376032904b077631d2065c55b043501562b58a3d141622ec1ba80ff259d00a631980551c5200a202ac055005220f42ec8f8a817726644d28b8310da0bdc5e38a21007e02ec3b78251074e280c1908a1e80ab00a47208a3701ba28840658029021e0e642ec91a700aa140c41e87990012202c403831f17ae045433186670bee16746d18a0301fe1bca065c70b01ba002401f832b0fb626640878b830052032c6d185f7107a34ba087c5ed005103769c38029805218ca045c249146100a65188af50faa1dcc014803f0c4a2e341a04029805218ca038c4fd081e4b9a014ca37001200a40878a24805301c402a877300520bdc6d187590bee1cd438285d9037608dc06e818b1cc101c63b9808b005300a451b8009144a043c03882f6821f26fc5e7824c80e3043c5184029946e01c43b98131146217bc0048a25145e289c762899917063b4c1b78028826306ec15e8694821f1d7451740f38a1620642bd825881cb01a409940dd8e6a426c0e280b880ab1fb402a40c98c0a19cc1c080548177289c50f87ed0ce502e6589818c811b0854076408b8e6a0afc2ec81bb037a120c830407181e618ca014cbad10020822008c1b10325003699b80831aa100263198013001a02e43bc8009011a281c532808b14720a84008802914a2104403082ef05d62e4c1e18007063e1f6c0cb83c8805302340458009005201c433a408b81720024460808b0d51023600480290e7e2f9c004808d001a02e43bc80c901764562064c5df0fb615542b885788177003405c808d0176177c00480290e7e20340648cef100e26645c180dd0bee186c37e86170f96416428280cf0f69037667785b9021e0fa2064c77907861f6c4cd899911de2e0c0a9838127b902ee05d800900521cfc00687790bbe203418f9061082614ec29980570aaa31d40c880c6817b304450940bb801200a4006873f011a284c361888e811b002401480710117002439f88cb20c2300a038c73f195a383c46580610bbe20346068241216a043c14987fb0ee216e42a48de70d6500a605c80090d5242da004c013146e18cc004808d00521fb40454029805201c400485810bbe14dc04681ff137e238405d8a590d6e1f5452d40bb801a1de402b808d00a232f4045ca430d6e1f54522405181762842014c0710012177c19384030b0214dc046835f0872003405c85b901ba44340288ad501ca082c09891a7073240f418f8759143e1fb471f89508013003405c877907861f6c4d2886d134625844cc893f1706266c47788df011a01c428b87f10bbe06640a9813503121efc3e0800914521fb43978a3f1472290c406854300520ccc18f808b01922e7415b814d02ae3f9c02b80bd1395062600680b90ef20f0c3ed899b011a26645c188ef0bbe06220f4c48b0519054e8fe87ed02a506662ef80b9001a15ac0c4cda302a717dc185800723fa16e41ba9330811b28dc3198071017200342ef8189044202342c0832726f214da046c0b900e2177c1108189001a1de428b87f10786054c3ed899b1332268c4d288df1706258443681f503d202341b7881b0332362c3c78029097a0cc406442218b2e155c29b906100f604c2046c1890bbe0034110906106a610342ab853b029e3ee404642218bbe04c4104c0eb062d06262ef886b03121aa20fac00d140507a605c8a2882a7177c00685f70b7203ac098835120c2103430c4111953a1b3c535407180e218ca065c7eb0c0229c2064c639050a054a038c3ef00e103063678a088133026452b407180e207a451b40718bbe01c406680b9001a1cbc40680c106c6338411b8241022214ec29985ab0192032c0fa918283d30da405c80710bbe0d7c2d5856b019a1b7400687790fb626645c181e90a7618ac2da81ff8bee368a0f4c00d01721de42ef835f0ad614bc03d8bd71b46177c18591fd05421652038c5df019a01c40c4c72f101a41840a1c4830b7604de0ff80f120b101c6319870b001a02e436e87790fb62664066811917ae04c403885370a7616ac31590b9080e16d409b80f126d615242fb8855170604fc393815d095101c605c8119026241841a880cd17ae23ec006814303d218ac85c84070b6a03c40388323007a215426e8189041d07a60a18533019603241078f8d0f5e1e9425c8db708fe01c40c4cbf702bb070435941438b564dea08cc0eb217214ec299807b0b55030608c810f0a7618ac2dd40b9802617a405c85930182050c41e85030cce05ac5eb8e3a8287030405c85930bd2050c13e8439064e01ec2018071031217a413e8327080601c403d8439005a164c0ae8b1304161c1430587d50b724724886418986be00b48308209062a182c324848d0b69050e3198a37018202e42c985e90b3e050c0ae85930bd2003435a85570a6601ec016840304b609040388ce11fd210a40bb415d90d6155c1599062828702e42c985e906be003406080b90b2600fc2f486b50aae14cc83082cd080620341108243047201c43ed83070282266401d8b83248a335440784a8818302e43ef80c0822318ac384410d8cf616d2060c0b90b2617a42b880cc817317a4086858f017220f42818df90cce)) (q (ReplayFast.packedGroup 6 0x28943ea837b0faa28ac0c5814b140600fc023877100c628dc0a687db13362e9c61d8bcf133205e4424820f09ce3d3418f8ee6831b05343ed8999127e2e0c2bd81e68317052c50180471456053401f87db133626645e78153174e30ec0c4ca3702f3289c06ec14d0d9624dc97c8a20808f011c3ea837a808f00fc3ea814d029636e406e8047155a2ad4547850b0d961f6c4d6899b13320cec19e8ba712ee2e0c49f8937164221ec0ce8090808f052c06e8063008e083c0a68db9135a0c7c19a8a2105e6048a023c14d1b72018c0bc93db086e011c4d68335144105e60a68db90fb626b44cd8335174e02442df84711309037650e80dd0ab61f4a06ec06302f21f54506801101b905e601f87da81bb000c0a68a1b142a28444cd8999174e2e0c49f893701ba02442bd8a090b7e11c450392eb0c39018e3ea806282d3000c27440dd8d9e2842031c0630c65028e1a380a280c728945158a0300c600fc37d814b139205a40a687db13362e9c7bf88df171228844a680dc82d32c1c0a9c8490ee2140c686870f071a0a44016917d02da1edc33c926880c7280c51286fb029605346dc803f135a1f6c19d833d13362e9c04885cb10f628ac4e487db1336237c5c480651e1e38d429382f900c5052e0018a3481bb0cd406e4063829a052c03182a3054a3a6a0a6c0030555052e2ba80650d19013e04e844924ad000e319804f1886000a09ac7b912121852051d2f7079d013e009804e80ab0ba40b4807901b5014e2058ae4809f28dc518804f06d5009e0e88489004d013e3b98003009e014c0a583c300aa0f1409a40558ee6053439a80031a9601545978f610146065a0a6c73500062f9c1de414b8faa2bd209ac03f0bcd04c61948e70822b002c0bb40bb93d21b6c51d40b98dfa023e6c18b530b7101d62da85b9087e23fa02ac055000617942f18b13005a08340f8405580060d24406825b1ce2122437f92f71045014e0018da100d1013e1ac8fa880530bcc02940119416142c50640038026000a004c3010fd1001e2488a80800718cc5108009000e000c397801100aa023c0148a1f09da398467381ad1ec21a54202876b01de2b9402785f7073228dc3cc87ed17b203fc5014011802218ca02ac00700061cbc02a8003000e1cbc09b80750172446c5e440b9a0c20c6410681dc80eb1cbc09b906101aa013a02ac5e30285013e03a8b370b7101260988a24802300a400480110cb21f541aa80290012004432c87d50ca1004651b808100221de43ed800700061b843cc869f00920e6402787d50175013e3f68a1e8093000c003872f0ee21c0c241909b026e3c347d0816320c20c5c5e485e5167d0046040800700061cbc01487711ae63a7c84d8705090639ec6fd85e50b5a16c405c8163041608d41038393059600f4037804f02f2052a001c633001200a400880fd022a001c001809d0cb21f543cc804900aa04c62b68a2880ab294c54080550d8a109a08aca830ada2a82024c00700061cfc0148009002219643ea80490ada181c54f82050895012600380030e7e00a400480110cb21f5445d8a81040a1242008ca2f00920044338889e802328dc0248131000e000c39f869507da12cc00881150fb62c5c3bc87ad068104561cc87c50f861ef4003873f0052266c4cc8b8911de2e0c29182f71b4616fc37591fd101a0c7c18240118f86001c39f80110ef21f6c4cd8b8911be280c3e1873f1c1e1a540c883ed1c421b8c2914011869e2fc457085bf0bca178c62a8011005902a62769028809328dc0048029009204543bc87db13322e0c00181310152001c39f8a2d0eca0bdc102812b8d8a279a08ac0030092001c39f811514b61b145de89ea822b00a40248a290fd604c4001812b13322e0c3538029009228a40988003022a04ae6ea8b170fca47b208ac029009228a42ff80030fd6001c39f867d0f321fc44cd8977145a1d9478282f706de193c1008bf1092a25fc0fb85e50bc61bc4016821d0e5502a65108a290fd60f1435389bf12862f3c6ea8b170fca289c4a691e4809304c400380030e7e00a4707869503220fb405480490ef21f6c4cd8999170624fc3ea8a2111be2e243bc87eb01b20f1440b825d144e280c3b3827b16e215746684049800e1cfc34a83ed177a1f5401483410fb626645c187eb078a368c513837117e1000e3198a37010228845158131015204543ea856d0d3e001c3cc800900920b8436786d11baa2c5c51189e7059e1de416a8a2f144e253400b87eb0cd630dc85781350732287c6d18401137e270c49c8943124a25846ee82a9054e3c2c1ee800307c61c5c345887f1ed2149a001c27b0ece1da400181db02560c246544135873e0d3c94785e315aa0b1a024ca2f0ada268c4b0899b1712266449f8b830fd619ac40b825d01b2289c3b3894d04f6248c6ee804919a21b3c0ab86e50c7904c60048a24822b02043ea8029078902a60148a28800f001c01486a916ee02a203ac5e300e902a67f48133000e00a43548b7700d1001e319800715ee001c054811515ea00240148a2905c22a1455c89dd1baa1f945a340a9800e2bdc4cc8b83022a00a451b800723221aa4660813110b202a2098c859149104567f4800780520024072811514a6295c52f856d000e26fc5e787db0dae1de42b48b8d13d5001e01487d5000d04563ea8a3101ca045401480090786) (q (ReplayFast.packedGroup 6 0x188418b801b076607ca1a9c14d0666192a1a4c34927ba0d46000899b0fb628a42bb8a22869f187c43d434986660f0c1a0c7db067b266c19cc001143d0cce1ed82ad0e9e09b4827433193261a92168c72d05a1053604d8632821f05340874087829a021a019c14d006503ce0a680f28653053426d4261829a13ca07fc14d01fd06de0a68260811305340db400380060222193c14d071502460a68090812b053404a4319829a3ad2188c14d1d550c2e0a68fae861305342bd4277829a09da06cc14d01b10c1e0a6865a860b000c23c42f9829a19ca179c14d126d0bbe0a6861c85d7053438a425d829a0972172c00322f10b8600183c685bb000c2a042db8006116a16bc14d095d0b560a68c60859b000c9e442bd829a3faa15cc14d06710ade0a68c6a856705347bf42af800643b2155c00322750a7e00186808527000c9034285829a486a141c003232d09fe0a690cc84f7053475f4267829a3e0212dc14d0c5109660a6888084a30534784424d829a26b2124c14d161509160018e80848705346054241829a0fc211fc14d178d08de0a68dc6846b05344904221829a248a10fc14d17c1082e0a688168413053440c420580061aba100c003158907fe0a6881a83ef000c34741f580061a1a0f8c00314c507a60018a1a83bb000c54441db80062af20e8c003154d07360018ad2837b000c53b41bb80062a620cfc14d0df10676001836c8337000c3aa419980062aca0cbc0030e9906560a687f4832705343784189829a1bba0b9c14d0fed049e00189fe824b000c526401f829a2e9c3e68d93094226645c18f090ce6196c5818933128e1ca400f85ce81cb04dc07281cd0b75039607181371049026e04d8a2a81c717743988142819f04dc18b881f25ee1bf45d940ad8dfa16f204dc6b7005e28b2033c84920b21ec43d984fb1ca1011e2c7850300ce039472e8245047e1ee436f816708a500be0098041027a28ac5188003016200bc5018047029602b4343862f029a145c22387d507861f6c4cd899900022e0c060809b019e1c346ac89ad0bc239c4075831f257d033e0f487710782058c0718fa10bc216e4413812511e1026e0a683c30fb6266c5d38c3b134625844cc893f12da36e404889ad1b260cf452a8a5714ba026c991866b0d22064c43d40c1829a47f46d140ad815a18bc02385d5121e1b7c060858f0a06010c306803d03860a3c4848c4705fe07cc22c90a0815b188c0238a032432033c05687710732469c09385f70c22183432a83f70079049e2ea85b50c562e4a056c14d1b721fdc4d689ab136e2e0c43686cf147629449088a711f6242946609097178e1da405680f8819f03042c785030732010c2fb86110c1a195401e870d20e636e2021c5d5082a197a011c003029a298c526919705420c8407f8cc107022f1c021932f00a20ea412884cb11aa0a0c00f80231dc2128c10f40b180d628aa053c705071a1ecc12f829a80d71b444f340498ee21c1428182670f6a033c800402f945601ac501814b14621f540a6802f07861f6c4cd8ba71876049c991862f029a0f0c3ed899b174e000405387f7067a268c45389991706073c223804905a605341e289c910360974058837e824f00bc51440a780da287a017ca31008e1754017862e80d7000c0238a030a2e05cc5598aaf13ea049c2768a4300da1b6c3ea8003029a2a745598a8f21b20f0c39987db135a266c4cc89a306760cf45d388df170624fc4b08cc904ba171c0c4887b10c231c428988991a0a01ac63f8bdb0992029c2a34189829a24fc5c1857b251905ce0bb87d502e613b4501869f008e145c0a581890d9e05341e187db13362e9c3fb8cc9021230ec4d18961133224fc5c1896d0da227c44f9809b264621ec48a81930d221f0c3368f3c832705340ca8683055e31ca04dc109093a026c43f85fb12220f5c1fd41898e1a36e43b881a3138105ce0bb8047024f1754033820e81db03b401e40e59092019c28183ff1cb903062c78503002e067c236840d240500be01788030bf101b638681971b71019e2c78471236a006436f83b51ca23432028c14d0f39011e02380511fd1018e0a6812680a30394023c0470c6501260368172808f011c53f80491ae9011e01f8a2b008e012492b80c100a2019c5fb40518fb6266c5d3816902221b3c2e187cd14a1012601f8a251456011c0248013008e064c3ed899b174e01440c480630d6e28dc54f8edd14b50626023819300a2052c3ed899b0faa2e9c0cd8bcf031226620c9c04700a2111c03381930ada0fd20c9c7990026000c0a6839b0fb6266c4cc89a317122e9c46f8b8312c2018c0cd8f7f03261adc54f91d9157e23e499184f31b8e3aa465480651bc618fa0c9c14d00061f6c4cd8ba71efe066c5c487c705460a9474d86b723b2148a033c047076e004c02380510fb6266c5c48ba711be064c0a580010336019c3ea819880cf1f0c33780668333000c0a68ba71d7e478c54d8a3f1992024438681978ee2068a033c66d05ae019c34182b88327053402387db13362e9c5c480510f8e0a8c152814b03363dfc74d85150a45014600180131436283c5088a1d1baa01441ce86b70dda2832028c0031436004c50e80f500a228320c5c14d0a3e146474c87cc80db0a64179806c808f011c319413781d6356409b40479456011c6af406380064702023c1330026) (ReplayFast.packedGroup 6 0x19c90c87990dc2024c8148001120a26f40958a5b00a2043a049c06701460cf40a692190006161c305853f0c46024c07bc399145a00044de8905068a2884074c0510621024e2818a3d163e1dac4e587e101dd019e001814d01b202f40a6800301b204a40a6800301b203a4424860b0146019c07b87db0aaa15cc50f86a102de000433089bd0bb645f414b89e701261d3c2fe87b281ef266c000902880cf000c424814d053203dc386874f0bb605b480a855500ce1f6a07bc299000621247a686e904e209bc1ad857300361f6c0f7899b0322237c1a48001234e32544e540d99092182c96f8e1701b103a6051814d00061cb406c80df8e5a336c02d40d99092182c96f88050f09028e00180a3029902b636286c313d9028e32585d502b215fc746860b00ea028c0568583020901d62ea857f0c1601d2056c74f02264052051c5d50afe182c228807480ef01dc3ed409985320bc44249065048e1d3c0b68679014501de4cd800127b9019e75892d70575017e39680668007017c099800280bf28a403b800301320edc02f80ad0295030607a8a54813302640a6800300c2052c05680bb8a3a2802056c14d00060264043807701760f0c5018a2f0a36288204cc077000602641db80ad00bf073416e805f143902b604c8077000602b40a540bb8faa000a056c7d5015a282c503839d141902b61db87db13362e9c5e78999144a170c0bc833b0f9d026609e814b029a000c46580ef0bc2018403b87d507861f6c4cc8b8301320ab408c409987861f6c4cc8b8313362e9c0de8001018101de514814b029a000c03b80a901320edc3ed899b174e1f540568a8b05ba287456383d118aa1f3c0ca8719056208bc22a8220815b0edc3ed839b015a0b4450540ad87360edc3ed80bb0a2a098405640bb950603d454940ad82ea0ca2054c7710e5a068a03bc0772305026603b814d0006021c04c80610faa0cfc3a785e1023102660a6800300ee13b403080ba810f05f44ab8bfe80ef000c03b8a37076e1f6c1cd8a2501ea03da03bc299029a000c46580ef089e053403085e100ee021c19880eb0a6604642a585b8810f1f6c19e8a0280ef1dc40f94003800618ca018c13700620d1c832816309061ddc0564031810e0ccc14886fc800701dc0188003039a2aa416e8a1d01fa017e16a8a648007000c26c8077000600c400384ed04da15b402f8a1e8063000c06f800309b2000c1368077000613b4003856d0fb6053447c80a901d2266c5d385c30f9e0c7c117856d1346258433e87d700620e6c15b406580ca1b144e34003800618ca043c13706661fbc30b86fd07f24bdc3bb811c8007000c51b40318f321b844c0849b055e18da001ca290f32053403b8087006219f41a780030296017e3ed89a312c226645c1899b174e2e240a6867d0f32170c47c82610f9e08dc117805f1426281c133830705de221c4c08893093e3e3c291852902ae4d3202fc99b174e170c3e7831f045e26645c189a312c208dc1308b8912ee0c0c76e85c51042296c07a8a5500be49e489f86710eca072a02fc9a312c2266c5c487990dc2260409b849b093e1fbc31b85290bee015c03285bd139a122c40440038fb6269443689991706266c46f8ba7141607745408a53000609fc3eb830b066a146c18380d90b8e221c4c08893064e08b40ab8fbc8063073c1428a9f141e29f40e8809914824cb452b803100021b3402f89051336089c429818b0fb50a160e78285069f15b451242858fb6266c5d381bd0692008c2e18284869307740008a3c855f17dc1994087855e01dc5128087145103b609b92390e0a1c0c0b1909b042612241a380ec810f15b43ed814b134625844cc8b8313362e9c2b6830305320e6c7cb85c30e1a1f3c043831f0bee0ccc50182b793362e9c2e187cf0ada26645c189a312c208dc1308b8912ee20845168a2f0ce21d9478281cb99fe072c47e850d123a095415b4333826e16f42449342855f0abc51442d181ea2832157c0771406287c0a5867f144901de03b863283971f5c0e5834e855b07d42cd87590eee082c10485f706de023c07181371e7109f62f0802c80ef01dc0a7426d83b607963628126829f04ac51640778c96053c0fa814d03ca01dc05e41bd940e283c0f48a052432125c1424077829a053c0fa81e500ee04a60de81da80ef05340a781f503ca45640a6814f03ea07941a88a1f02520794209840b00ee0d540f28413081601dca3d8295066200b203bc72d074a03bc673905901ce209c03b412980b60b442bc8b1713322e0c25485f72782339c656869d032206b409441e5882216041ed82ad0e9e09b4318802d08420794843414f829a0a640a78a1d03d2283c13e8a0d0e661d64806872d17ce121a13ec14f14263044199814c829f05340a781cd03b609f415783c30fb626645c18d1d04021cb45f381bc84fb053c0ed814d066606f636181bc83e71cb4243414f8c960d4c0a68349053207cc0a7841304fa006c198874f19ce51ec205841320ca0cc49b58317005a0ecc61c43558e9e0cc607585e1217109f6077807b0bc209f20a7ca3706a60534168834903e6053a094d36b20a215e429d812900ae1bf44c58c74829f15e43ed89991706266c5d3814d0d2a1c340ca85bf0a76053c5168a2f0eca1ffa168c585066107ce14c872d00b60b446738cad08260fe483280ef01ce)))) (q (q (ReplayFast.packedGroup 6 0x1d3c3a081308067414c30682fb03822cfa018c023006600c430880f100b2243c2de807b8bb625ba02cc16501e2184401c85030b3a24bc3f0865f0e9e175c8be80590b6631ea018c0330dbe00c4032803d008a176c8be874f00ef0a2c3d986530f69011636f803d008a008c3ea804b00ce03ac7388db70d661c1c0c3831c80cf1d3c1bc82630516097c0ce831480cb13ec306804b00bf05548be4059847a08ca025c5b90b6a03ac4b740458dbe1f54022803d038609ac1ec874f1b6e176c738404589f6183402280c322f901160df85b901d61d3a018c6df0066008c281859d125e00c43b58155010e45f401687e11ce200d6306848c8063167428193db002e10dc236803d038609ac14786930d81008e0118025870a0312011c8490dbe00940b68022804b212436f801f00471d3c3d887b30a02143a00fc8490bb60d1c33c84a48003000c0a6801f039a287452780011336008c54d85a51d8a278c0198a8a803f280c0a580230006004400f8623029a486401280310aca1f6c126899b13322f3c3868ba711be00045c1893f243a28fc51c8a3b1396182434b82f906ee06446a982b50c1e1f1c21188868063053403086fb06810096018803306561f6c4cd800101be0092019c8cb0baa164c02285370d2e114403d899480630294311850300c21674018872d1ae601242d9826b052a00f48be86110d5900c60128001120a266c4de87db061e11741ba932f075233043b4823f04ea03e43ac8cab2149009651e8a3f147200cc52340238faa004200fc14b0faa053400f83391336019c19587da803f1f540a68061003e0ce42b28b90803f17544248c4b008a1df2008c633146e280c00883030146000c0a68023003e009401881db156e296c5408a91066a00ce365855b1d8a09344cd8999179e1c6c5d382f31dee1822018c14b0c4619f43cc803500ca00c43ed805f0aaa1bec025832a80630cd44cd89a1133226945e78ba711be25dc4b98b8310da0acc12487cd060e014425080310eca187c68e84e300b21fe444188610d8a230c46488d9116e00cc0ad824e80631174549898100620bcc19380a503a9019652a830f14ba142c3658ec50ce21d94121899b1342266413d8ba712e62e0c49f82a3054a0acc30f80f310f604045e940358c461e645298a7b150600d43ed86c50aaa1bec4f791510097140c01393db002e183426f852d0fc2030c0164035866a266c4cc89a5174e2e0c43682490f9a187c128830705f2128401a83df11b2040c362824e804b28b40a580250d86288a018c9db130208b41324025829a000c0518011003e28940128b1f0d8a27242c385030c161f844f393db002e012c21a84310a5a335401685bd035a03c49b585f50079009600180a30022008c00f8a250a7e0c0c311899b174e0acc4d2886d13322e0c4d0897312ee12a4510833504920c1c028831110be28bc40a84c5098e19c430f80590b92067a00fc0230022028c001814d0e5a0afc0128ead007a007c54881db14b62a042ad82d50b7e243a00fc003029a004401180250146052c15f86e10cfa007c018832b0fb62f3c4cc872d057e3ab401e8611026e16e48be821d02f100c633e86e1057e007c018812a803f188c3cc8a5314f6007c3ed86c50df6454401389ee80bf3b140d340318a061cb415f9073007a184401386fb0fb6266c5c48ba700621f342df808e806329544e6828116e1009e281862c803f007c4cd40258e5a04dc30585b90b7e175c2ed917d02c608343ac84c1063a0c7c1b7864101de0a7a011c0110146000c0a6867d004e00c401181db156e27dc54080651522142c365855b1d8a266c4cc8b89174e25dc5c1893f05e60acc30f830910f600940f383a31226364412a8273088e017c4ec8b7116d20ff433b819e80cb03641394023829a000c0088027006202b4008814d0006009c01881e5029a000c00880270062017c05180230df6111c181839b092219f40338b8912ee019436287db13322e0c24884bb249a27c46eb89f90c0a180c6c885270ce223f45b48255033d017e42492e502de11c4306861122fa0a2401e40278e5a0afc97b80ed20b2243c2eb802722f9008e0088003029a036401180ad00630bc404c90650bb61d3c36c40238e5a00c2008ca370c66028c0118011025202f419580768023008c05180030f32140c02f801103d207c40ee81bb024a0a0c762832101fe266c1c08cc111be23bc1204011a432024c5058a13140e2814506801106ea156c76282b9049a26644d28b8310da0d14115818c812748640a68a1f000224144cd89bd0fb6155437d830f06ea0e0466083a70bee1d6413a87e12115017e311814d012607a40ed81dd05ca0494150805f05560804338933f046a24d446e89791c9a1b1409387870e1a1d3c0c981890bb607ec23882cd0926174202fc8490a061cb402f878502ce184414b8440812721240a6850300ce2e245d383391416284c5028a0d00223b142ad831913322e0c49f8309068a079c10e847522fa285402f81670c22198a033c8490a06266c4de87db0df64b9423885f70bb645f4105874f0eb238ba011c79900ce008c04980bd0f32000c03380230126486429f862301ee4f72011c1e90046073c14f40938126280a074c5bf02e1024e0339219000614fc31180fd012640a4000812b120a26f455b89f714b6482413b80e881fb) (q (ReplayFast.packedGroup 6 0x39fc1264021861e00847f98a3680930004051803100a2037c3a187db13322e0c02e83010032013c02485030faa029451b876b01c202fc7a0863b005a45f45728c6281bf00c402780a300ba012402887d501be034c070c75b000102966dc80a481bf0004027859d00621f54051805d0092014428180d30ed61a5434b892f005a06a48be80dd95ca42e2069cdb906f602963ed824d133633ac5d38195014a10aa010c0211479017602880a3009e00c402e870d01a6032406cc0010a0616745c682ed002e30dc23684b50335034e000805d0e1a0144051804f006235649b080c98e860316170824c80bb000402880a3009e00c45de805d1b7202f43a187db049a266c6758ba722d6028c01880510e86013c3ea80a5146d02f600085030b3a0bb400b93db215e0ed421980bd00de034a02ec0510146013c2818031027a16cc14a805d0e861f6c4cc8b830c7617dc8be85b3052a1dc46b98703017a120c80b802c80bb000428185b3052a41cc1768017215e085c3fd40518062013c05180c500870004281858f0baa1dfc028920f0a6601740d28301008610343738f3f0c2208f432b40c58062013c0518028817b1b7c765803c80530004281858f03061754021877f00a21844014805d03821b7c0c7829504720de2059d17d0c22330a056d117149d029612681090fb6266c4cc8b8312ee2e9c0528f77065a295452980450a16079c12e876903fa06da052cb83147228f451f8a4301924bac17982ee81470004018804f0892212402387430a061f6c4cd8ba70146095c00c80bf014a1c340ca85bf00021d6c3b5802d02da1f544248047012619e436f803d0522342a052c0010eb61dac0168b6b021605b4344869703520b04070917d023d028e0008031009e112442480470e861f6c4cd8ba702a61f546dc8091049a16fc18f80750032024c04dc6df0d1234341228291052e00b401e84b509d5024e4248167102501d600085f910064c5a023c001008e10ec3c3404f8026013c04983c30fb626645c18399027a28a410f8a26809f00041cd8075009e024c04bc7db00cf28dc0338a2881271f540184075800200c403087d508920f0c3ed89a313322e0c50f89c912c2266c5d38799088e28dc5148a2b078a4c7c16c9323119e097463f8767145e0f2c0354031802600c2038d043000100c60a58031145900ce540857513b100c681b8a37145a192c0388399012601d430580310d861b1404b89ab1206266451180710fb60e6404085870a06026c05183250066231a051c00114a627ac2ba80fb1399026e0008a39147a27a464980fb1395025e5c1809a80630004049860b00e20e6403a80810e5a300404b89bf179e28943ed86c505c615542ba879f0a0600c44e387e10059025e305853f0c460bdc31d823f0eb21db484d87050e06217c2418489024200f4833820722fa0714016409380ea01c40498a4f14ca2aa41828a8b20f23752049c07100ea024c1cc86c5012e028c4f789eb13d227cc192856d0b86000a051c00100e2020407d809d0fb6266c5d380950e1a02665de800080eb020404c8b0122b2000403880990baa483c0408b0100ea15943ed8999170601946008399145a026e7828a2e813328dc038808101260e6404b853d08220f0c02d87db13322e0c78287dc812f000403880930d86294451d8a6b05c60c940ec85628127291452d9209153e0c9424b825b1fe1023e000848b0445021e1d6800080a701ec00085d502da0d5c03f811f0a763dec029407b8a9e000203bc4b9071e14ea038c6f5000202041e9814e80cb02b413c4063858a000202fc0010eb600b2028c0010b1e05fa01fc09727b500ce07483a8805300040d581a11cba092a000c6331406052c09e805f006600a43bc8001133609a2000c05f00660dec02f8033000200a45d3877904b21f6c4cc8bcf02f22892019c0290ef2026c019806100f50006031833500521de40008a85152a133476283e1073a0b54126899b133226945e785cd11be2e0c179886d0452014497c8377007d018e00080290ef2026c0198a5f0daa29440308a530026299402f8a551d8a266c4cc8bcf174e096406e405f8faa00ce0198632807f0c9c116888704ca22ca018c5d70e6e01c2017c60b261500a63198013029600fc018836b140628dc014806500622c740198077005e00c40e786230736111c03086fb0fb6266c4cc89a3174e2e0c4538259144a017c16b82b3116a0b4c03180b3139100a60188033005e01dc0148b1c80ef052c009803f00ee01ee58e803080ef28a403283c30fb600cc017839b146e0184033ca2501ea289a032c7d50065017e12c82d705662c8202cc90f23ee00f2022c60506fa1e3201ac55513ba1a6c2be902114e500ce57a80319462000601f8013000100463a78d630059000e43387ce800300040998010800305340088003000200c4019861101e200d448785bd0baa01ea01ac0f10c2200e40a680230a06243c2eb85db22fa1d3c2de80350032012405f848c806b0a540d685b3105500ce01886df006600d42ea85db22fa1d3c0328077007900d6019801b0dbe008c01a803d008a0bfc025808702c2019c07590b5103d012e0e18756806b13ec306804b0b72232c0758c4480671b7c281805f0a061b7c0198019017e1dac0438155005a03ac73880350b7100ce03086df006600f413589090e5a) (ReplayFast.packedGroup 6 0x1d0434a4039800200741a1800b07120152005c00b02ee0004023800b80160214107400b8002002c0228001003a0d0c005923705d2048c0208bf7022200e492b806d032a26c44da894312c21c2c3ea862f21b229b465d83aa8083000414c834317420e1c41a91e0804300041a180ce803b004c010804115d6000401082cf208600743b94041804201046de80010082007402ac4490591014e2eb860d08f616da020c01d1462023c02040478016033200ec00100420b3c00e8aeb2086008400e8067008e2bac3128b0700a300049b080bd1ab20362023c001004200740a58a3715d6019c02387d5078a02cc583863b177a26f43868ba70129011e000802115d6052c31282cf0faa074c5c68017078a012c8578c370c76085c4de8ba7012a10b438687fa803b00040338021059e03140238dbd08920074112816f00a203847a080530ef61b7c02a85010e8210bc34a87230812051c037807280ab00040b78521005a1e8c03c807280a7212402985010e821ec2029c417000101460008021008e034200ec001008e00846de8449003a019c16780c500a2168c02a820f01c23d043a7802d0d2a3134204806f09aa036c08d88a480a3014c1074047800203140338021059e0a64028884900ee011c00d80b50f721eec36f80a5087612dc0b385a91c85011e000884900ea1e1c2fc804716d612dc04986de80ef00044248299001608941ad812316d6140469d90870dbe05243914051811e0144583405d83d60002028c00100ce023c0628021059e111c22480770b4e01443b8805c80a30084514814b144a170c51583c30f3236e404889b1136a24e44b08a1f145e27243358051057a289a02ec00105321c445b580dd00ba10cc35981df0589017614c8711017e023c0008b6b00ba0b1206ec00105321c445b5808f172e012c61b83b51bce00f4016815f173e03742198705083208c206ec46b0f521fea069c7f3000101de00080bf087607ac00084ff081a177403b40d19b7a112410740c98ef613d43da40c58faa019a05fc001038207b2033c021059e019c5758071010100fe01f800081670004010862515d6075c0978b06815b2e3400040ab93d627cc1ce89ee810b112400040678002019c042802080cf019c00040a580022dac992931722ce09c435d40859b7a1124032406787a6020202dc4f90eea1ed2028c7c705520a9c2928ddd0a4602ac1f98181025901160b48198806f1da410440319092011a010c14b002600c4010803700b6014404289991706266c5d38045040a019c9e680b3032a02b42df80bf0faa18ec2fb85b50002120ca08914f0cc6197463e931b0b51019e0008021006e019c028c02100b600c402280a500a20312059c0450042025492b8866814b000401b802100b600c407080450e1a2ef434a914f014645f402887db13322e0c51b880f0c75028e0fa88630371016e0008037004200c402d80a313622f3c3ed82c903ae1cf2051c0b30146016c0228037004200c490b8293279a16fc05287db13322e0c05fc6d5113502ce000805b006e0084033c70d00cd029600085551eae1cf2051c001006e028c3868e8b00fe178429d85370d26155405240a3800200dc02d802100cd016e0008031006e0084070805b119600b403f85e10a7614dc20585550fb6266c5d380dd03523dec34b831f0e1a05ca022c045006e008404782c88113142c0c64067977a0b22022c037004200c402d8089008a019a04bca670db627ba022c001012e1d3c0b6884906ae03848be87d5011e007402280930cf200f414883cf06de1b4c2fb832b0fb626645c1823b0279019e010808924ae00c43e887db07361f5403340978d2a453c04b40a186de07fc51b40978d2a038442486890c22059c059854d0059023e1978000811300c4010803700a700044658b6b01c200b403f80530bc20b1c29b82e90faa16aa02dc0e10ee205f45ff805b1bce3c6c3ea843d0d6502163ed80518faa0caa027c001078615942ea920e808b000442482e9020e05bc14882970cf20f3401e81450c220344391807925b500e686b86cf256100de0108b0680571dc40fc4021802600c401b8061004200ac3ea8399007211844d2886d05c212aa01cc001005600c401b8bbd171a1c3439e80c48057004c000802b004200c40278045032e095c22480388093191400040458002013c0158021006200dc12b87390e6e0e8401cc7d5061a00c43a187db13322e0c4cd8ba70042120424c804514621b5c044820313dd00ae000802b009200c401b86950d2e103c20281b1035200b44388ae511e21f546d380a10072458a027c03100c200de0108068805700040188049004200ac12b86950d2e1e7c2078405035200b45b587d515ca21c44788da70142051409c85b9006e176c14e81f7079d00ae010817700620124027839b0faa014400082e7006200ac9e8917c8057023c0158084811f00041738b6b058a023c0d0805d8356107a028c0310e86025a027c00100620084030804f03d605da027c02b0bba0212024c04900021a5428386968093000408a80218026028c024870d006201440648001009e140c051805100ba00c402487d50b3a02fc38680d30e9e24bc0b580790fc2176c2fb8021049a0c7c08f8f7b15c902fe0008d5900f205ac396870d072600c43f085db0bee184430686670f56159c3908021014b))) (q (ReplayFast.packedGroup 6 0x117c0f187b8801b000c00e807f001a014c013802d26d611fc146400d8006007407886df00c6017435881e10269002640f80af062d001e01f80038026052c0048007003e020404580510f262d0400a8005003a000c01780330b7e175c2ed80b1016a003402b8087162e0fb460b4033803a014400280330162012405a4033881e02aa017c081003a035c017864a803f020400280330d7a00d2001c081000e022c02880090f2600145148a37013a170c06c87db000623e44cd831f0e1a2e2404884b1010d0046002801d01ae1cb43b58d17016200b418080da800f005400f800900ca00142618081003a00f402280070002007405885d70021001e00e800700ca020400284d9013a37544cd8b89174e1f3c0ca831f0e1a345c02d8005003a015c041852902a238da022c01d01ae1cb409b804500aa1dac68b8ead03ea032c016829b014e034c6bc87a2807b00740038065010216fc2e184d900aa0094008809101ba0544075936b0e9e345a008c503000a006400e80b1010a00443a0852d00ce345c40e8647167d0096002801d0106033403b8010803f02040288009000a007400f8025007a175c05a8f490d3100f60288005003a00f404880498106033201ec01d00a201f45b340258102002400f801d01e6014400a80050a06004404886990106207c18b90b90c9245f43cb80c280230074042807d0021007e0028009013a02040288015162e266c5c48ba7144a007c3e7831f012212c434c401f8012145200ac0090102007405680650116005400e8079000a009400f874f0092345c36c936b0199007e0b6801e802b02040048015003a02b4003806501aa001426c809d0fb6170c4cd8b89174e06543868d17003a01e401e805b81ba02449b5806f251d00f600e8079000a020c01e8151014900f602b80731c6e14a200ac081003a02b4032808b00f201c406b81c90e5a1dac0608d17005a036c04680e7007a024c1d7805a8013020407480d100122d0400a808a8013020400e80c700ca1044004807b80fe01ea068c081000a0074068807d00fe03d2074c081003a02b4032853d0c95039602a801c807307d401c40e3803a02b403c8061000a232c070802d0faa01fc19f80910d2614e429d85eb0b55008e011801c81b3001431280d5800a00740568dbc8083010452940c780a20264063874f00fe02d2004c0090a7500de1bb803680ab0154042813701aa0152050c013003a028400580e500f2192c19985e10b5a0b7a04dc0250135033640f926b0b71016600e807101f21c340ca85bf00b20b6a05cd36b03860bec01e400b803a002c05c40c9876a4bda05ed053076a13e421b81c708ce14bc048405d81e2414c1ec924508664daa01fc01d00f2001402e8299019a032407492f7109200fc18b4033800a00ca05cc0e3026e02c418d8fa50165028607181370162207c18d80b9041a09f2046c07901b20e140464095803a01e409b8333012617dc05040718706084c06f403f9a2a0252005c01d000a00fc05e80e3026e02c402e802d062e01fc2f08588800b002c1b580051461002e002800b00e21dca004c5dd0bc202d4037802c8003002400040f98422000207bc17b000103d61f3800081e7300400040ef82fe0002076c47d000103a609d8000813f027c00040df9d7a000206ecf7b0001036e085800081b313bc00040d78f3e0002068c5530001003e0078000819f251400040cd88760002065d2a900010316332800081830a1c00040bda602000205bd175000102d68af800081671b9c00040b19e860002056cd09000102ae5788000814b255400040959122000203fc07f0001024e587800081230b2c000408f858e0002042c34b000101f61a6800080f30d0c000407785860002039c2c1000101be0d8800080cf06a4000405383560002028c1af0001009e0d08000802f0b9c000400b85da0002002c0130002014400e8017001603840338005128a014c8be8695004e133c85c4067802e0074056805101c2002c02980a2800b00043ad807d11963d0c002405380021cb43a7834d01d601e47bd8d5080a3007400b805301c2014402ad17d004d014e00b800b003a00040fa8b8d00a21cb402281371a2e029c037825320b10146000876b0eb63d0c01680eb00f23dec9474017802e02c2026cb83145e289c17982f905dd009e0008137004d012e05589f08083030452b40178296005c583403f80024c0409b917d004f16ec02c8483016d005e000801d0082060c176801700a21674281936127b630dc236802d07ca45f41b3804b242a009c6d28053167e04fc0d080d7058a015c18f909d000236e400b859d0a0611b41f6805103060bf401f821b0a16149c5f18d32807f0004028818305fa00fc065404b80020bb400b8c3726c200b4028802f026e014c013404180822c1a023c7db17520242022c7950001010651b800105da005c61b800b025e07d400e8303008a011c01c80810faa012c857821902820c7c22289b113560f144a18b83144e28a40ff825d0a160bcc184839d11f900e6000801d026e010400e813700720c6c40f831717920e5c2de81450e02122c37f80d302c5011e000800b025e2892022c3b706c9010610a84428073000400e831f1e8613fc00e81370e62120c0a187b10b7a16fc3ac85f70d09002e01c8001003a0d0c00582e906e60b1c026806f0812) (q (ReplayFast.packedGroup 5 0x3943ed89991706266c5d3800b003a1f540008a21063e28bc1338173006e1c6c0448a26802b00140038dbd0006002439e800f0fb6266c5d3800d01c2002c051870d0a2a0652008c00b000e025a007c01d0012000c05480790016003406780e1251e03ac9b5874f030a017a006c00f001a00243b5801d0162002c00380050001003e004800301c21dac016800b000a001c00c801d0faa008c07585a70192024a006c009000e000c00e80a90021002e00480070006001400e80610592232c03d80b1011e038c18040098026001c0018005146e00246dc800b0e8606cc00684c3049a1f6c023899902121f545c18a2100d60cdc5478aad006e0222006c007001606cc0028003001236e451b820f02ee006400e8dbd11f2026c0da400b800e001400584c3001236e451b820f02ee000c3ea8043078609343ed831f133202cc5c18fa514560ee436882ea80170024003820f02ee001400c8003003a01e40188dbd089e011c2df800b001a03c4007803b0179003e001801d25ee49147d280de801b05dc00e8079041e000c00280190126207c05e92f680170074077800b01da14ec062840326d5002e00e800300fe14bc0078cc5086642c4242802d25ee024c5aa80de8013001c51b8177000600143ea80090e86002c26180e50fb6012c4d180410da2258486b90d9022d002e0038009000a000c3a18dbd00161f6a004c007014205da003c0130006001400e80070e7a02b4028809901562c5c38684b5133602c405a8ba7032a16fc00680830011003600e80510006026405584b5016a0014030801b01ed001e034800700a22d9c00e80990e8202d40638005010601f407980e1001a3bfc947400d803a001c056800301321c34002873d162e266c5d3819500a21d0405a8b67016e031c0128514800f004c00a8db9001a001400180070e86189458b824d133626645d38017144a288419b804d146d005e3ea8002802b003400e813d00aa00e4583400d800e005400b800d000a005c00e800300362e5c05f8079004204dc015833301260c6c6ac83130dfe369c17a83eb01a5005600e8079000601d400b800700da14540ca89ab17060254006c01d00f2001405287e7011d002e4cd8ba700b2000a003c0070006001400587d50c4a003402383c300521592006c007000a0074001800b0c4a36e43ea85170b7e003400d835d009e093418f8109066e002407880eb002a188c1ef848f005a0a5404f81c101710056001801d000e002c00480f10dbe1f5400281f50b560434191854509ba35ec0a0815d052a0862006c007000a1894001801d005207d41e1824d063e002407886df001a14dc04780910a76) (ReplayFast.packedGroup 1 0xc66052c003836b1462004c0068007017600146de80110006002439e800f002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2441008 : (runProg 6 (evenMask 217) (s2441008,get4 s2441008 0) p2441008).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h27 h45 h52 h58 h59 h64 h91 h122 h123
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u109 := (R (R (R Z4068 u27 27) u45 45) u91 91)
  have good : Claims4 f s2441008 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3199,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1027 u5 5),Z4047,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1720,Z2392⟩,⟨⟨(R Z468 u66 66),Z3376,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨Z1181,Z4117,Z1181,Z1181⟩,Z1884,(R u52 Z2544 52)⟩,⟨⟨(R u6 Z647 6),Z3613,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1426 u91 91),Z2051,Z2742⟩,⟨⟨(R u1 Z804 1),Z3817,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1559 u27 27),Z2251,Z2841⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z3237 u59 59),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u6 Z1063 6),(R (R Z4064 u27 27) u91 91),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1748,Z2433⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3432,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,⟨(R u57 Z1223 57),Z4142,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1925 6),(R u52 Z2595 52)⟩,⟨⟨Z686,Z3672,Z686,Z686⟩,Z1482,Z2135,Z2767⟩,⟨⟨Z873,Z3862,Z873,Z873⟩,Z1593,Z2269,Z2887⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3306,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1100 70),Z4082,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1796 u67 67),Z2463⟩,⟨⟨Z561,Z3498,Z561,Z561⟩,⟨Z1309,Z4158,Z1309,Z1309⟩,(R u7 Z1968 7),(R u52 Z2654 52)⟩,⟨⟨(R u71 Z726 71),Z3718,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1505,(R Z2191 u59 59),Z2791⟩,⟨⟨Z928,Z3884,Z928,Z928⟩,Z1628,Z2340,(R u57 Z2925 57)⟩⟩,⟨⟨⟨Z433,Z3327,Z433,Z433⟩,⟨(R u71 Z1142 71),Z4099,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1838,Z2484⟩,⟨⟨Z607,Z3566,Z607,Z607⟩,Z1394,(R u71 Z2004 71),Z2700⟩,⟨⟨Z769,Z3762,Z769,Z769⟩,Z1526,Z2229,Z2814⟩,⟨⟨Z982,Z4030,Z982,Z982⟩,(R u1 Z1656 1),(R u109 Z2362 109),(R u123 Z3088 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3206 u122 122) u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1035,Z4051,Z1035,Z1035⟩,Z1725,(R Z2406 u45 45)⟩,⟨⟨(R Z473 u66 66),Z3384,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨Z1191,Z4121,Z1191,Z1191⟩,(R u109 Z1892 109),Z2551⟩,⟨⟨(R u6 Z653 6),Z3619,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1452,(R Z2061 u72 72),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u65 Z821 65),Z3830,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1569,Z2255,Z2846⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3261 u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1073 6),(R (R Z4069 u27 27) u91 91),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1763,Z2439⟩,⟨⟨Z533,Z3439,Z533,Z533⟩,⟨(R u57 Z1235 57),Z4146,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1940 70),Z2607⟩,⟨⟨(R u7 Z695 7),Z3689,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1487,(R Z2143 u58 58),Z2776⟩,⟨⟨Z880,Z3868,Z880,Z880⟩,(R Z1610 u64 64),Z2273,Z2899⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3310,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1110,Z4086,Z1110,Z1110⟩,Z1800,Z2468⟩,⟨⟨Z568,Z3517,Z568,Z568⟩,⟨(R (R Z1319 u89 89) u122 122),Z4162,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u7 Z1977 7),(R u52 Z2658 52)⟩,⟨⟨(R u71 Z732 71),Z3724,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1511,Z2201,Z2796⟩,⟨⟨(R (R Z948 u67 67) u91 91),(R (R Z4017 u27 27) u91 91),(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,Z1634,Z2345,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3335,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u71 Z1150 71),Z4103,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1849 u116 116),(R u57 Z2490 57)⟩,⟨⟨(R u109 Z613 109),Z3583,(R u109 Z613 109),(R u109 Z613 109)⟩,Z1413,Z2016,Z2710⟩,⟨⟨Z777,Z3773,Z777,Z777⟩,Z1531,Z2233,Z2821⟩,⟨⟨Z994,Z4034,Z994,Z994⟩,(R u65 Z1679 65),Z2367,(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨⟨Z161,Z3211,Z161,Z161⟩,⟨Z1043,Z4056,Z1043,Z1043⟩,Z1733,(R u109 Z2412 109)⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3390,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,⟨Z1198,Z4126,Z1198,Z1198⟩,(R u6 Z1912 6),(R Z2566 u58 58)⟩,⟨⟨(R u70 Z668 70),Z3635,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1462,(R u57 Z2078 57),Z2755⟩,⟨⟨Z845,Z3839,Z845,Z845⟩,(R Z1581 u91 91),Z2261,Z2855⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3294,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1079,(R (R Z4073 u27 27) u91 91),Z1079,Z1079⟩,Z1774,Z2446⟩,⟨⟨Z552,Z3446,Z552,Z552⟩,⟨Z1275,Z4150,Z1275,Z1275⟩,(R u70 Z1947 70),(R u123 Z2640 123)⟩,⟨⟨(R u7 Z703 7),Z3701,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1492,Z2161,Z2782⟩,⟨⟨Z889,Z3876,Z889,Z889⟩,Z1619,(R u109 Z2311 109),(R Z2906 u116 116)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3315,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1120 7),Z4090,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u52 Z1819 52),Z2472⟩,⟨⟨Z574,Z3524,Z574,Z574⟩,⟨Z1386,Z4166,Z1386,Z1386⟩,(R u71 Z1991 71),(R u52 Z2662 52)⟩,⟨⟨Z749,Z3749,Z749,Z749⟩,Z1516,(R u123 Z2216 123),Z2802⟩,⟨⟨(R u52 Z958 52),Z4021,(R u52 Z958 52),(R u52 Z958 52)⟩,Z1638,(R Z2353 u45 45),(R u123 (R u121 Z3036 121) 123)⟩⟩,⟨⟨⟨Z451,Z3351,Z451,Z451⟩,⟨(R u71 Z1156 71),Z4108,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1853,(R u57 Z2499 57)⟩,⟨⟨(R u109 Z622 109),Z3593,(R u109 Z622 109),(R u109 Z622 109)⟩,Z1417,(R Z2034 u8 8),Z2722⟩,⟨⟨(R Z786 u72 72),Z3787,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1536,Z2237,Z2833⟩,⟨⟨(R Z1001 u116 116),Z4038,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1698,Z2372,Z3158⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R Z3233 u59 59) u64 64),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R Z1053 u69 69),Z4060,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1744 u66 66),(R u109 Z2420 109)⟩,⟨⟨Z507,Z3417,Z507,Z507⟩,⟨Z1207,Z4130,Z1207,Z1207⟩,(R u6 Z1920 6),(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨(R u70 Z676 70),Z3651,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1478 u125 125),Z2121,Z2761⟩,⟨⟨Z860,Z3858,Z860,Z860⟩,(R Z1586 u91 91),Z2265,Z2859⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3302,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1093 70),Z4077,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1780,(R Z2458 u64 64)⟩,⟨⟨Z556,Z3473,Z556,Z556⟩,⟨(R Z1293 u58 58),Z4154,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1952,(R u52 Z2650 52)⟩,⟨⟨(R u71 Z717 71),Z3710,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1497,(R (R Z2167 u105 105) u122 122),Z2786⟩,⟨⟨Z898,Z3880,Z898,Z898⟩,Z1623,(R (R u109 (R Z2325 u105 105) 109) u125 125),(R Z2910 u116 116)⟩⟩,⟨⟨⟨Z424,Z3320,Z424,Z424⟩,⟨(R u7 Z1127 7),Z4095,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1829,Z2479⟩,⟨⟨Z578,Z3550,Z578,Z578⟩,Z1390,(R u71 Z1999 71),(R u52 Z2666 52)⟩,⟨⟨(R Z760 u8 8),Z3757,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1520,Z2225,Z2806⟩,⟨⟨Z972,Z4026,Z972,Z972⟩,(R u1 Z1647 1),(R u109 Z2358 109),Z3052⟩⟩,⟨⟨⟨Z459,Z3359,Z459,Z459⟩,⟨Z1172,Z4112,Z1172,Z1172⟩,Z1879,(R u57 Z2506 57)⟩,⟨⟨(R u6 Z635 6),Z3602,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1421,Z2043,Z2726⟩,⟨⟨(R Z791 u72 72),Z3806,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1544,Z2241,Z2837⟩,⟨⟨Z1009,Z4043,Z1009,Z1009⟩,Z1710,Z2387,(R (R Z3181 u58 58) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3200,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1031,(R (R Z4048 u27 27) u91 91),Z1031,Z1031⟩,Z1721,Z2399⟩,⟨⟨(R Z469 u66 66),Z3378,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R Z1186 u8 8),Z4118,(R Z1186 u8 8),(R Z1186 u8 8)⟩,(R u109 Z1886 109),(R u52 Z2545 52)⟩,⟨⟨(R u6 Z648 6),Z3614,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1428,Z2054,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u1 Z808 1),Z3823,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1562,Z2252,Z2843⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u123 Z3243 123),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1065 6),(R (R Z4065 u27 27) u91 91),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1751,Z2435⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3433,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,⟨(R u57 Z1225 57),Z4143,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1926,(R u52 Z2597 52)⟩,⟨⟨(R u7 Z688 7),Z3675,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1483,(R Z2138 u58 58),Z2768⟩,⟨⟨Z875,Z3863,Z875,Z875⟩,Z1599,Z2270,Z2888⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3307,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1102 70),Z4083,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1797 u67 67),Z2464⟩,⟨⟨Z565,Z3501,Z565,Z565⟩,⟨Z1312,Z4159,Z1312,Z1312⟩,(R u7 Z1971 7),(R u52 Z2655 52)⟩,⟨⟨(R u71 Z727 71),Z3719,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1508,(R Z2193 u59 59),Z2792⟩,⟨⟨Z931,Z3885,Z931,Z931⟩,Z1629,Z2341,(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z434,Z3328,Z434,Z434⟩,⟨(R u71 Z1144 71),Z4100,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1843,Z2485⟩,⟨⟨Z609,Z3568,Z609,Z609⟩,Z1395,Z2005,Z2704⟩,⟨⟨Z771,Z3763,Z771,Z771⟩,Z1528,Z2230,Z2815⟩,⟨⟨Z988,Z4031,Z988,Z988⟩,Z1661,(R u109 Z2363 109),(R (R Z3104 u116 116) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3207 u122 122) u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1037,Z4052,Z1037,Z1037⟩,Z1727,(R u109 Z2409 109)⟩,⟨⟨Z474,Z3385,Z474,Z474⟩,⟨Z1193,Z4122,Z1193,Z1193⟩,(R u109 Z1895 109),(R u52 Z2553 52)⟩,⟨⟨(R u70 Z661 70),Z3620,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1453,(R u57 Z2067 57),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u65 Z824 65),Z3833,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1570,Z2256,Z2847⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3291,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1074 6),(R (R Z4070 u27 27) u91 91),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1769 u3 3),Z2440⟩,⟨⟨Z539,Z3441,Z539,Z539⟩,⟨(R Z1237 u27 27),Z4147,(R Z1237 u27 27),(R Z1237 u27 27)⟩,(R u70 Z1941 70),(R Z2620 u59 59)⟩,⟨⟨(R u7 Z697 7),Z3690,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1488,Z2154,Z2779⟩,⟨⟨Z882,Z3873,Z882,Z882⟩,(R Z1612 u64 64),Z2274,Z2900⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3311,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1113 7),Z4087,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1801,Z2469⟩,⟨⟨Z569,Z3519,Z569,Z569⟩,⟨(R (R Z1320 u89 89) u122 122),Z4163,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u7 Z1978 7),(R u52 Z2659 52)⟩,⟨⟨Z735,Z3742,Z735,Z735⟩,Z1512,(R u123 Z2202 123),Z2797⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z4018,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1635,Z2346,(R u123 (R u121 Z3026 121) 123)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3337,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u71 Z1152 71),Z4105,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1850 u116 116),(R u57 Z2493 57)⟩,⟨⟨(R u109 Z616 109),Z3585,(R u109 Z616 109),(R u109 Z616 109)⟩,Z1414,Z2019,Z2713⟩,⟨⟨Z778,Z3774,Z778,Z778⟩,Z1532,Z2234,Z2823⟩,⟨⟨Z998,Z4035,Z998,Z998⟩,(R (R Z1687 u105 105) u113 113),Z2368,(R u57 Z3116 57)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3227,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z1045,Z4057,Z1045,Z1045⟩,Z1736,Z2413⟩,⟨⟨(R (R Z500 u3 3) u27 27),Z3412,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,⟨Z1200,Z4127,Z1200,Z1200⟩,(R u6 Z1914 6),Z2586⟩,⟨⟨(R u70 Z670 70),Z3641,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1468,(R u57 Z2080 57),Z2758⟩,⟨⟨Z847,Z3840,Z847,Z847⟩,(R Z1582 u91 91),Z2262,Z2856⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3298,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1086 70),(R (R Z4074 u27 27) u91 91),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1775,Z2448⟩,⟨⟨Z553,Z3469,Z553,Z553⟩,⟨Z1286,Z4151,Z1286,Z1286⟩,(R u70 Z1949 70),(R (R Z2643 u113 113) u116 116)⟩,⟨⟨(R u7 Z704 7),Z3703,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1493,(R (R Z2164 u105 105) u122 122),Z2783⟩,⟨⟨(R Z892 u66 66),Z3877,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1620,(R u109 Z2317 109),(R Z2907 u116 116)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3317,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1122 7),Z4091,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1821,Z2475⟩,⟨⟨Z575,Z3531,Z575,Z575⟩,⟨Z1387,Z4167,Z1387,Z1387⟩,(R u71 Z1993 71),(R u52 Z2663 52)⟩,⟨⟨Z752,Z3752,Z752,Z752⟩,Z1517,(R Z2218 u105 105),Z2803⟩,⟨⟨(R u52 Z964 52),Z4022,(R u52 Z964 52),(R u52 Z964 52)⟩,Z1639,(R Z2354 u45 45),(R u123 (R u121 Z3037 121) 123)⟩⟩,⟨⟨⟨Z453,Z3352,Z453,Z453⟩,⟨Z1158,Z4109,Z1158,Z1158⟩,Z1858,(R u57 Z2502 57)⟩,⟨⟨(R u109 Z625 109),Z3595,(R u109 Z625 109),(R u109 Z625 109)⟩,Z1418,Z2038,Z2723⟩,⟨⟨(R Z787 u72 72),Z3789,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1537,Z2238,Z2834⟩,⟨⟨(R Z1002 u116 116),Z4040,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1701,Z2374,Z3167⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R Z3234 u59 59) u64 64),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R Z1054 u69 69),Z4061,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1745 u66 66),(R u109 Z2421 109)⟩,⟨⟨Z513,Z3424,Z513,Z513⟩,⟨(R Z1210 u72 72),Z4131,(R Z1210 u72 72),(R Z1210 u72 72)⟩,(R u6 Z1921 6),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u70 Z677 70),Z3654,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1479 u89 89) u125 125),Z2124,Z2762⟩,⟨⟨Z863,Z3859,Z863,Z863⟩,Z1587,Z2266,(R u52 Z2860 52)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3303,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1095 70),Z4078,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1784,(R Z2459 u64 64)⟩,⟨⟨Z557,Z3488,Z557,Z557⟩,⟨(R Z1294 u58 58),Z4155,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1958,(R u52 Z2651 52)⟩,⟨⟨(R u71 Z720 71),Z3713,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1499,(R (R Z2168 u105 105) u122 122),Z2787⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3881,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1625,(R (R u109 (R Z2327 u105 105) 109) u125 125),(R Z2911 u116 116)⟩⟩,⟨⟨⟨Z425,Z3321,Z425,Z425⟩,⟨(R u7 Z1129 7),Z4096,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1830,Z2481⟩,⟨⟨Z579,Z3557,Z579,Z579⟩,Z1391,(R u71 Z2000 71),(R u52 Z2667 52)⟩,⟨⟨(R Z761 u8 8),Z3758,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1522,Z2226,Z2807⟩,⟨⟨Z978,Z4027,Z978,Z978⟩,(R u1 Z1650 1),(R u109 Z2359 109),(R (R (R Z3075 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z460,Z3372,Z460,Z460⟩,⟨Z1174,Z4113,Z1174,Z1174⟩,(R u109 Z1880 109),Z2511⟩,⟨⟨(R u6 Z638 6),Z3606,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1422 u91 91),Z2045,Z2729⟩,⟨⟨Z792,Z3809,Z792,Z792⟩,Z1549,Z2242,Z2838⟩,⟨⟨Z1013,Z4044,Z1013,Z1013⟩,(R Z1715 u2 2),Z2388,(R Z3183 u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3204,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1032,Z4049,Z1032,Z1032⟩,Z1722,Z2401⟩,⟨⟨(R Z471 u66 66),Z3380,(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R Z1187 u8 8),Z4119,(R Z1187 u8 8),(R Z1187 u8 8)⟩,(R u109 Z1889 109),Z2547⟩,⟨⟨(R u6 Z650 6),Z3615,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1450,(R Z2059 u72 72),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u1 Z809 1),Z3824,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1563,Z2253,Z2844⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u123 Z3244 123),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u6 Z1067 6),(R (R Z4066 u27 27) u91 91),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1754,Z2436⟩,⟨⟨Z527,Z3434,Z527,Z527⟩,⟨(R u57 Z1226 57),Z4144,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1935 70),(R u52 Z2600 52)⟩,⟨⟨(R u7 Z691 7),Z3684,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1485,(R Z2140 u58 58),Z2770⟩,⟨⟨Z876,Z3864,Z876,Z876⟩,Z1601,Z2271,Z2894⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3308,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1103 70),Z4084,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1798 u67 67),Z2466⟩,⟨⟨Z566,Z3506,Z566,Z566⟩,⟨(R (R Z1317 u89 89) u122 122),Z4160,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u7 Z1973 7),(R u52 Z2656 52)⟩,⟨⟨(R u71 Z729 71),Z3721,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1509,(R Z2194 u59 59),Z2793⟩,⟨⟨Z937,Z3886,Z937,Z937⟩,Z1630,Z2342,(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z437,Z3331,Z437,Z437⟩,⟨(R u71 Z1146 71),Z4101,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1846 u116 116),Z2486⟩,⟨⟨(R u109 Z610 109),Z3569,(R u109 Z610 109),(R u109 Z610 109)⟩,(R Z1400 u27 27),Z2011,Z2706⟩,⟨⟨Z772,Z3767,Z772,Z772⟩,Z1529,Z2231,Z2817⟩,⟨⟨Z989,Z4032,Z989,Z989⟩,(R u65 Z1670 65),(R u109 Z2365 109),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3209 u122 122) u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1039,Z4053,Z1039,Z1039⟩,Z1730,(R u109 Z2410 109)⟩,⟨⟨Z478,Z3386,Z478,Z478⟩,⟨Z1194,Z4124,Z1194,Z1194⟩,(R Z1901 u69 69),(R u52 Z2557 52)⟩,⟨⟨(R u70 Z664 70),Z3623,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1454,(R u57 Z2072 57),Z2753⟩,⟨⟨(R u65 Z830 65),Z3835,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1575,Z2258,Z2853⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3292,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u6 Z1076 6),(R (R Z4071 u27 27) u91 91),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1770 u3 3),Z2442⟩,⟨⟨Z540,Z3443,Z540,Z540⟩,⟨Z1269,Z4148,Z1269,Z1269⟩,(R u70 Z1944 70),(R u123 Z2638 123)⟩,⟨⟨(R u7 Z700 7),Z3691,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1490,Z2156,Z2780⟩,⟨⟨Z884,Z3874,Z884,Z884⟩,(R Z1613 u64 64),(R u109 Z2304 109),Z2901⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3312,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1116 7),Z4088,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u52 Z1805 52),Z2470⟩,⟨⟨Z570,Z3521,Z570,Z570⟩,⟨(R Z1321 u122 122),Z4164,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1979,(R u52 Z2660 52)⟩,⟨⟨Z739,Z3743,Z739,Z739⟩,Z1513,(R u123 Z2206 123),Z2800⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z4019,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,Z1636,Z2348,(R u123 (R u121 Z3027 121) 123)⟩⟩,⟨⟨⟨Z448,Z3339,Z448,Z448⟩,⟨(R u71 Z1153 71),Z4106,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1851 u116 116),(R u57 Z2496 57)⟩,⟨⟨Z618,Z3589,Z618,Z618⟩,Z1415,Z2022,Z2719⟩,⟨⟨Z781,Z3776,Z781,Z781⟩,Z1533,Z2235,Z2824⟩,⟨⟨(R Z999 u116 116),Z4036,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1693,Z2369,(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3231,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z1048,Z4058,Z1048,Z1048⟩,(R Z1741 u66 66),Z2415⟩,⟨⟨Z501,Z3413,Z501,Z501⟩,⟨Z1202,Z4128,Z1202,Z1202⟩,(R u6 Z1915 6),(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨(R u70 Z673 70),Z3642,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1476 u89 89) u125 125),(R Z2086 u45 45),Z2759⟩,⟨⟨Z854,Z3841,Z854,Z854⟩,(R Z1583 u91 91),Z2263,Z2857⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3299,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u70 Z1089 70),(R (R Z4075 u27 27) u91 91),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1777,Z2450⟩,⟨⟨Z554,Z3470,Z554,Z554⟩,⟨(R Z1291 u58 58),Z4152,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1950 70),(R u52 Z2648 52)⟩,⟨⟨(R u7 Z706 7),Z3707,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1494,(R Z2165 u105 105),Z2784⟩,⟨⟨(R Z894 u66 66),Z3878,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1621,(R (R u109 (R Z2323 u105 105) 109) u125 125),(R Z2908 u116 116)⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3318,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1124 7),Z4092,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1826,Z2476⟩,⟨⟨Z576,Z3545,Z576,Z576⟩,Z1388,(R u71 Z1994 71),(R u52 Z2664 52)⟩,⟨⟨Z755,Z3754,Z755,Z755⟩,Z1518,Z2223,Z2804⟩,⟨⟨(R u52 Z966 52),Z4024,(R u52 Z966 52),(R u52 Z966 52)⟩,Z1640,(R u109 Z2356 109),(R u123 (R u121 Z3039 121) 123)⟩⟩,⟨⟨⟨Z454,Z3353,Z454,Z454⟩,⟨Z1163,Z4110,Z1163,Z1163⟩,(R (R Z1874 u5 5) u45 45),(R u57 Z2503 57)⟩,⟨⟨(R Z627 u69 69),Z3596,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1419,Z2040,Z2724⟩,⟨⟨(R Z789 u72 72),Z3799,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1538,Z2239,Z2835⟩,⟨⟨(R Z1003 u116 116),Z4041,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1704,Z2381,(R (R Z3179 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R Z3235 u64 64),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z1057,Z4062,Z1057,Z1057⟩,Z1746,(R u109 Z2422 109)⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3425,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,⟨(R Z1212 u72 72),Z4140,(R Z1212 u72 72),(R Z1212 u72 72)⟩,(R u6 Z1923 6),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u70 Z679 70),Z3661,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1480 u89 89) u125 125),Z2126,Z2764⟩,⟨⟨(R Z868 u2 2),Z3860,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1588,Z2267,(R u52 Z2865 52)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3304,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u70 Z1097 70),Z4079,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1794 u67 67),(R Z2460 u64 64)⟩,⟨⟨Z559,Z3491,Z559,Z559⟩,⟨(R Z1295 u58 58),Z4156,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1965 7),(R u52 Z2652 52)⟩,⟨⟨(R u71 Z721 71),Z3715,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1500,(R Z2169 u122 122),Z2788⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3882,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1626,(R (R u109 (R Z2328 u105 105) 109) u125 125),(R u57 Z2923 57)⟩⟩,⟨⟨⟨Z427,Z3323,Z427,Z427⟩,⟨(R u7 Z1130 7),Z4097,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1834,Z2482⟩,⟨⟨Z580,Z3563,Z580,Z580⟩,Z1392,(R u71 Z2002 71),(R u52 Z2668 52)⟩,⟨⟨(R Z763 u8 8),Z3759,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1523,Z2227,Z2808⟩,⟨⟨Z979,Z4028,Z979,Z979⟩,(R u1 Z1653 1),(R u109 Z2360 109),(R u123 Z3084 123)⟩⟩,⟨⟨⟨Z463,Z3373,Z463,Z463⟩,⟨Z1176,Z4115,Z1176,Z1176⟩,Z1881,Z2541⟩,⟨⟨(R u6 Z642 6),Z3610,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1423 u91 91),Z2048,Z2730⟩,⟨⟨(R u1 Z798 1),Z3811,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1550,Z2243,Z2839⟩,⟨⟨Z1019,Z4045,Z1019,Z1019⟩,(R Z1716 u2 2),Z2389,(R (R Z3184 u58 58) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z3205 u122 122) u125 125),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z1034,Z4050,Z1034,Z1034⟩,Z1724,(R Z2404 u45 45)⟩,⟨⟨(R Z472 u66 66),Z3382,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨Z1190,Z4120,Z1190,Z1190⟩,Z1890,Z2548⟩,⟨⟨(R u6 Z651 6),Z3616,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1451,(R Z2060 u72 72),(R Z2750 u125 125)⟩,⟨⟨(R u1 Z811 1),Z3829,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1564,Z2254,Z2845⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u123 Z3255 123),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1069 6),(R (R Z4067 u27 27) u91 91),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1760,Z2437⟩,⟨⟨Z528,Z3437,Z528,Z528⟩,⟨(R u57 Z1234 57),Z4145,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1938 70),Z2606⟩,⟨⟨(R u7 Z694 7),Z3686,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1486,(R Z2141 u58 58),Z2771⟩,⟨⟨Z878,Z3866,Z878,Z878⟩,(R Z1609 u64 64),Z2272,Z2895⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3309,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1105,Z4085,Z1105,Z1105⟩,Z1799,Z2467⟩,⟨⟨Z567,Z3512,Z567,Z567⟩,⟨(R (R Z1318 u89 89) u122 122),Z4161,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u7 Z1976 7),(R u52 Z2657 52)⟩,⟨⟨(R u71 Z730 71),Z3722,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1510,(R Z2195 u59 59),Z2794⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z4015,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,Z1633,Z2343,(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z440,Z3333,Z440,Z440⟩,⟨(R u71 Z1148 71),Z4102,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1848 u116 116),Z2487⟩,⟨⟨Z612,Z3570,Z612,Z612⟩,Z1412,Z2013,Z2707⟩,⟨⟨Z775,Z3771,Z775,Z775⟩,Z1530,Z2232,Z2820⟩,⟨⟨Z991,(R (R Z4033 u27 27) u91 91),Z991,Z991⟩,(R u65 Z1673 65),Z2366,(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z3210 u122 122),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1041,Z4055,Z1041,Z1041⟩,Z1731,(R u109 Z2411 109)⟩,⟨⟨Z481,Z3388,Z481,Z481⟩,⟨Z1196,Z4125,Z1196,Z1196⟩,Z1905,Z2560⟩,⟨⟨(R u70 Z667 70),Z3632,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1456,(R u57 Z2074 57),Z2754⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3837,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1576,Z2260,Z2854⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3293,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1077 6),(R (R Z4072 u27 27) u91 91),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1773,Z2444⟩,⟨⟨Z550,Z3445,Z550,Z550⟩,⟨Z1274,Z4149,Z1274,Z1274⟩,(R u70 Z1946 70),Z2639⟩,⟨⟨(R u7 Z701 7),Z3696,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1491,Z2158,Z2781⟩,⟨⟨Z886,Z3875,Z886,Z886⟩,Z1618,(R u109 Z2306 109),Z2905⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3313,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1118 7),Z4089,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u52 Z1811 52),Z2471⟩,⟨⟨Z572,Z3522,Z572,Z572⟩,⟨Z1375,Z4165,Z1375,Z1375⟩,(R u71 Z1988 71),(R u52 Z2661 52)⟩,⟨⟨Z746,Z3746,Z746,Z746⟩,Z1514,(R u123 Z2215 123),Z2801⟩,⟨⟨Z951,Z4020,Z951,Z951⟩,Z1637,(R Z2351 u45 45),(R u123 (R u121 Z3028 121) 123)⟩⟩,⟨⟨⟨Z450,Z3341,Z450,Z450⟩,⟨(R u71 Z1155 71),Z4107,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1852,(R u57 Z2497 57)⟩,⟨⟨(R u109 Z619 109),Z3591,(R u109 Z619 109),(R u109 Z619 109)⟩,Z1416,Z2025,Z2721⟩,⟨⟨Z784,Z3778,Z784,Z784⟩,Z1534,Z2236,Z2829⟩,⟨⟨(R Z1000 u116 116),Z4037,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1695,Z2371,(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R Z3232 u59 59) u64 64),Z187,Z187⟩,⟨(R Z1051 u69 69),Z4059,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1742 u66 66),(R u109 Z2419 109)⟩,⟨⟨Z504,Z3415,Z504,Z504⟩,⟨Z1204,Z4129,Z1204,Z1204⟩,(R u6 Z1918 6),(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨(R u70 Z674 70),Z3644,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1477 u89 89) u125 125),Z2117,Z2760⟩,⟨⟨Z856,Z3854,Z856,Z856⟩,(R Z1585 u91 91),Z2264,Z2858⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3301,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1091 70),(R (R Z4076 u27 27) u91 91),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1778,(R Z2456 u64 64)⟩,⟨⟨Z555,Z3472,Z555,Z555⟩,⟨(R Z1292 u58 58),Z4153,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1951 70),(R u52 Z2649 52)⟩,⟨⟨(R u71 Z714 71),Z3708,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1496,(R (R Z2166 u105 105) u122 122),Z2785⟩,⟨⟨(R Z896 u66 66),Z3879,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1622,(R u109 (R Z2324 u105 105) 109),Z2909⟩⟩,⟨⟨⟨Z421,Z3319,Z421,Z421⟩,⟨(R u7 Z1126 7),Z4094,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1827,Z2478⟩,⟨⟨Z577,Z3548,Z577,Z577⟩,Z1389,(R u71 Z1997 71),(R u52 Z2665 52)⟩,⟨⟨Z758,Z3756,Z758,Z758⟩,Z1519,Z2224,Z2805⟩,⟨⟨(R u52 Z967 52),Z4025,(R u52 Z967 52),(R u52 Z967 52)⟩,(R u1 Z1644 1),(R u109 Z2357 109),(R u123 (R Z3050 u91 91) 123)⟩⟩,⟨⟨⟨Z457,Z3357,Z457,Z457⟩,⟨Z1168,Z4111,Z1168,Z1168⟩,(R (R Z1876 u5 5) u45 45),(R u57 Z2505 57)⟩,⟨⟨Z633,Z3601,Z633,Z633⟩,Z1420,Z2042,Z2725⟩,⟨⟨(R Z790 u72 72),Z3803,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1543,Z2240,Z2836⟩,⟨⟨Z1004,Z4042,Z1004,Z1004⟩,Z1707,Z2382,(R (R Z3180 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),(R (R Z3236 u59 59) u64 64),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u6 Z1060 6),(R (R Z4063 u27 27) u91 91),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1747,(R u109 Z2424 109)⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z3427,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,⟨(R Z1213 u72 72),Z4141,(R Z1213 u72 72),(R Z1213 u72 72)⟩,(R u6 Z1924 6),Z2594⟩,⟨⟨Z682,Z3670,Z682,Z682⟩,Z1481,Z2130,Z2765⟩,⟨⟨Z872,Z3861,Z872,Z872⟩,Z1590,Z2268,(R Z2883 u64 64)⟩⟩,⟨⟨⟨Z368,Z3305,Z368,Z368⟩,⟨(R u70 Z1099 70),Z4080,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1795 u67 67),(R Z2461 u64 64)⟩,⟨⟨Z560,Z3495,Z560,Z560⟩,⟨Z1307,Z4157,Z1307,Z1307⟩,(R u7 Z1967 7),(R u52 Z2653 52)⟩,⟨⟨(R u71 Z723 71),Z3716,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1502,Z2170,Z2790⟩,⟨⟨Z925,Z3883,Z925,Z925⟩,Z1627,Z2329,(R u57 Z2924 57)⟩⟩,⟨⟨⟨Z431,Z3324,Z431,Z431⟩,⟨(R u71 Z1139 71),Z4098,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1836,Z2483⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3564,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,Z1393,(R u71 Z2003 71),(R u52 Z2673 52)⟩,⟨⟨Z768,Z3760,Z768,Z768⟩,Z1525,Z2228,Z2811⟩,⟨⟨Z980,Z4029,Z980,Z980⟩,(R u1 Z1655 1),(R u109 Z2361 109),(R u123 Z3085 123)⟩⟩,⟨⟨⟨Z466,Z3375,Z466,Z466⟩,⟨Z1178,Z4116,Z1178,Z1178⟩,(R u109 Z1883 109),(R u52 Z2542 52)⟩,⟨⟨(R u6 Z644 6),Z3611,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1424 u91 91),Z2049,Z2736⟩,⟨⟨(R u1 Z802 1),Z3816,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1555 u27 27),Z2250,Z2840⟩,⟨⟨(R Z1025 u5 5),Z4046,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1717 u2 2),Z2390,Z3198⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2441008 ok2441008)
