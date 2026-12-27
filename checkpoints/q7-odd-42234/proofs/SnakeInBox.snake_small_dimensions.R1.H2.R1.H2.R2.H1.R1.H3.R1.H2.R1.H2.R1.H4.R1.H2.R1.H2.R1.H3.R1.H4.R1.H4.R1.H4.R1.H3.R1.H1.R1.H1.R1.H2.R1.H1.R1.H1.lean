import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2223161 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 140203706269886) (lf 155653) (lf 155653)) (node (lf 6715398561535624495238) (lf 786449) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 5033730115) (lf 1810525)) (node (node (lf 663569) (lf 3211559) (lf 663569) (lf 663569)) (node (lf 12819243183) (lf 12214337590) (lf 12819243183) (lf 12819243183)) (lf 48933166948361) (lf 15772459235)) (node (node (lf 1253401) (lf 3506533) (lf 1253401) (lf 1253401)) (node (lf 11437260579666835947542) (lf 131955757547606) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 14966972619) (lf 132506789404841)) (node (node (lf 8191210140627843104918) (lf 16107217008) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911276715) (lf 119311441748167) (lf 140203773485231))) (node (node (node (lf 565253) (lf 8389533761) (lf 565253) (lf 565253)) (node (lf 101716705222823) (lf 98966247473176) (lf 101716705222823) (lf 101716705222823)) (lf 46734412128323) (lf 139103053766861)) (node (node (lf 14161207443) (lf 3473719) (lf 14161207443) (lf 14161207443)) (node (lf 132503030833321) (lf 117660227125306) (lf 132503030833321) (lf 132503030833321)) (lf 128107668971721) (lf 127558718603460)) (node (node (lf 7969822190145161576584) (lf 3506547) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 855784546461073558) (lf 16643981408) (lf 855784546461073558) (lf 855784546461073558)) (lf 1080978823360118928) (lf 9150666052579047833768)) (node (node (lf 15235063971) (lf 12214255623) (lf 15235063971) (lf 15235063971)) (lf 35738221977629) (lf 53332287348809) (lf 1085498367650955440))) (node (node (node (lf 79791760533807327459983364) (lf 3514795) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 58827831861283) (lf 98967321215016) (lf 58827831861283) (lf 58827831861283)) (lf 125908377247941) (lf 52232909938767)) (node (node (lf 117108525670547) (lf 3408201) (lf 117108525670547) (lf 117108525670547)) (node (lf 12148170915) (lf 15435874368) (lf 12148170915) (lf 12148170915)) (lf 129206375243971) (lf 131407143526599)) (node (node (lf 981871590655615122) (lf 1106053) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 66524279119913) (lf 138554169589866) (lf 66524279119913) (lf 66524279119913)) (lf 14430134467) (lf 7181475917)) (node (node (lf 99517145063587) (lf 15301640199) (lf 99517145063587) (lf 99517145063587)) (lf 1564735) (lf 119311441764553) (lf 8121032761))) (node (node (node (lf 1679533) (lf 3178773) (lf 1679533) (lf 1679533)) (node (lf 401453) (lf 100067638165556) (lf 401453) (lf 401453)) (lf 118210990497987) (lf 6510338137)) (node (node (lf 47832447049751) (lf 3424599) (lf 47832447049751) (lf 47832447049751)) (node (lf 101716973740181) (lf 139651399532616) (lf 101716973740181) (lf 101716973740181)) (lf 14027432133) (lf 66527500754985)) (node (node (lf 1302559) (lf 13422362629) (lf 1302559) (lf 1302559)) (lf 833265998702641304) (lf 119311307415701) (lf 61030076833839)) (node (node (lf 30239724216359) (lf 11275477032) (lf 30239724216359) (lf 30239724216359)) (lf 140200551866527) (lf 104575551798932480008470554) (lf 8255266875)))) (node (node (node (node (lf 1597573) (lf 8523849825) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 15435874321) (lf 1384489) (lf 1384489)) (lf 13624713411) (lf 51133398294605)) (node (node (lf 1712273) (lf 3506473) (lf 1712273) (lf 1712273)) (node (lf 16040452267) (lf 119858981978166) (lf 16040452267) (lf 16040452267)) (lf 99135754527527676485877768) (lf 15504007363)) (node (node (lf 84628054252200188107210760) (lf 3424615) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 101717107957927) (lf 14630518874) (lf 101717107957927) (lf 101717107957927)) (lf 16040845519) (lf 136905372803301)) (node (node (lf 53330676293657) (lf 16912523388) (lf 53330676293657) (lf 53330676293657)) (lf 855787295844221098) (lf 122609976631447) (lf 9372026984762366017710))) (node (node (node (lf 1613957) (lf 8120967233) (lf 1613957) (lf 1613957)) (node (lf 101716705222821) (lf 109961363914776) (lf 101716705222821) (lf 101716705222821)) (lf 55531042054213) (lf 1135028616763703500)) (node (node (lf 1220629) (lf 3391803) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 126456320278586) (lf 1466419) (lf 1466419)) (lf 8560226109437932765320) (lf 127558718357668)) (node (node (lf 50031738740763) (lf 3408249) (lf 50031738740763) (lf 50031738740763)) (node (lf 31339772813337) (lf 128658162139236) (lf 31339772813337) (lf 31339772813337)) (lf 5704933443) (lf 131407411962059)) (node (node (lf 12013887651) (lf 524295) (lf 12013887651) (lf 12013887651)) (lf 103916399665325) (lf 48934106505241) (lf 1007715))) (node (node (node (lf 7379382255801213173892) (lf 3211529) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129204227498147) (lf 109962437656616) (lf 129204227498147) (lf 129204227498147)) (lf 8412670172895966150788) (lf 140202699612375)) (node (node (lf 117110136348821) (lf 3244363) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282388627) (lf 16912449600) (lf 12282388627) (lf 12282388627)) (lf 129207314800843) (lf 1044962122311188646)) (node (node (lf 4093878293) (lf 10200743941) (lf 4093878293) (lf 4093878293)) (node (lf 66524816023577) (lf 139654083887216) (lf 66524816023577) (lf 66524816023577)) (lf 8043744303020015894674) (lf 7584129101)) (node (node (lf 125906229436579) (lf 15704342535) (lf 125906229436579) (lf 125906229436579)) (lf 69823350956091) (lf 119311441666201) (lf 16712007864))) (node (node (node (lf 1433745) (lf 3375385) (lf 1433745) (lf 1433745)) (node (lf 11879686309) (lf 116560312827956) (lf 11879686309) (lf 11879686309)) (lf 127008023060679) (lf 106389051217826615441096736)) (node (node (lf 118207768879251) (lf 3359067) (lf 118207768879251) (lf 118207768879251)) (node (lf 103916265447589) (lf 125358553464916) (lf 103916265447589) (lf 103916265447589)) (lf 1695823) (lf 66527500738633)) (node (node (lf 6375596055) (lf 14362001413) (lf 6375596055) (lf 6375596055)) (lf 1116994424494424216) (lf 972894631594852500) (lf 140203907735787)) (node (node (lf 56628540203047) (lf 12482723857) (lf 56628540203047) (lf 56628540203047)) (lf 1144019321196298414) (lf 122610379350219) (lf 2072796)))) (node (node (node (node (lf 1335443) (lf 8523817025) (lf 1335443) (lf 1335443)) (node (lf 57727649128457) (lf 16107315312) (lf 57727649128457) (lf 57727649128457)) (lf 14161600707) (lf 68725987057749)) (node (node (lf 3422724115) (lf 3391797) (lf 3422724115) (lf 3422724115)) (node (lf 8781505959783715651750) (lf 128655075131446) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128106595147973) (lf 8634112179769926238370)) (node (node (lf 101715094462601) (lf 3342701) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015642841255) (lf 131956025983066) (lf 105015642841255) (lf 105015642841255)) (lf 53331750395977) (lf 136904835899561)) (node (node (lf 1335331) (lf 1105937) (lf 1335331) (lf 1335331)) (lf 855786745484361882) (lf 972895731106496662) (lf 9372022478413690945710))) (node (node (node (lf 319495) (lf 3195139) (lf 319495) (lf 319495)) (node (lf 8560118009301034123428) (lf 10201333784) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 112713432342723) (lf 1135028616360984732)) (node (node (lf 29139004497941) (lf 3350935) (lf 29139004497941) (lf 29139004497941)) (node (lf 3557187603) (lf 138550948364346) (lf 3557187603) (lf 3557187603)) (lf 1663051) (lf 13208337187768711561254)) (node (node (lf 120407194837147) (lf 3219847) (lf 120407194837147) (lf 120407194837147)) (node (lf 66524816023607) (lf 139653278580836) (lf 66524816023607) (lf 66524816023607)) (lf 5839151123) (lf 130857656139978)) (node (node (lf 29139809902627) (lf 14227767303) (lf 29139809902627) (lf 29139809902627)) (lf 139100906021021) (lf 53332287332377) (lf 811059))) (node (node (node (lf 1286289) (lf 3244301) (lf 1286289) (lf 1286289)) (node (lf 129205167055019) (lf 11275075624) (lf 129205167055019) (lf 129205167055019)) (lf 56629748359235) (lf 140202699579599)) (node (node (lf 7822230220957885309060) (lf 3375445) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1482805) (lf 119860189937736) (lf 1482805) (lf 1482805)) (lf 1679437) (lf 62129454243941)) (node (node (lf 12684861595) (lf 12080021509) (lf 12684861595) (lf 12684861595)) (lf 136901614297269) (lf 12544200349672429731860) (lf 8389435437)) (node (node (lf 125906229502117) (lf 16643981319) (lf 125906229502117) (lf 125906229502117)) (lf 34638576148527) (lf 136903762026649) (lf 8523849851))) (node (node (node (lf 1695879) (lf 3490073) (lf 1695879) (lf 1695879)) (node (lf 1433647) (lf 125356405981236) (lf 1433647) (lf 1433647)) (lf 127008023109831) (lf 6778806339)) (node (node (lf 118208171532435) (lf 3342685) (lf 118208171532435) (lf 118208171532435)) (node (lf 846777897163571364) (lf 136353669906516) (lf 846777897163571364) (lf 846777897163571364)) (lf 7449731147) (lf 62129453998121)) (node (node (lf 12819112095) (lf 786437) (lf 12819112095) (lf 12819112095)) (lf 94905178115550791936065562) (lf 47834326425623) (lf 132507192058063)) (node (node (lf 127004935774371) (lf 13422362641) (lf 127004935774371) (lf 127004935774371)) (lf 35738356260913) (lf 122610245066955) (lf 16980345020)))) (node (node (node (node (lf 1089541) (lf 8389599345) (lf 1089541) (lf 1089541)) (node (lf 89464347826477860678565896) (lf 16912621692) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 8338874188302428700867) (lf 105181121531399715726917660)) (node (node (lf 12013707411) (lf 3522869) (lf 12013707411) (lf 12013707411)) (node (lf 62126769446953) (lf 139650191573046) (lf 62126769446953) (lf 62126769446953)) (lf 119311039013061) (lf 13134550210374361710628)) (node (node (lf 6789122479188201341064) (lf 3359091) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 855785096552530086) (lf 15301640288) (lf 855785096552530086) (lf 855785096552530086)) (lf 114912858317001) (lf 132506789159081)) (node (node (lf 87650737709102135901454371) (lf 11274616839) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 33539064504365) (lf 53332287348821) (lf 7584211025))) (node (node (node (lf 1368199) (lf 3326211) (lf 1368199) (lf 1368199)) (node (lf 8560118009301034107016) (lf 131951596797976) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 125908377182403) (lf 69825498701915)) (node (node (lf 83417800140907063963435012) (lf 3547567) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3959840803) (lf 14362001472) (lf 3959840803) (lf 3959840803)) (lf 12175328513094859710530) (lf 128108608643271)) (node (node (lf 120407194820755) (lf 3441023) (lf 120407194820755) (lf 120407194820755)) (node (lf 35737953542185) (lf 138553901154406) (lf 35737953542185) (lf 35737953542185)) (lf 14698586323) (lf 1071985919098699946)) (node (node (lf 55528357437477) (lf 14630469639) (lf 55528357437477) (lf 55528357437477)) (lf 1135011022429913260) (lf 66526963769417) (lf 1859763))) (node (node (node (lf 1417349) (lf 3211535) (lf 1417349) (lf 1417349)) (node (lf 1053944579064430763) (lf 131952670539816) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 56630687883331) (lf 1144036915530088606)) (node (node (lf 30238650343447) (lf 3490133) (lf 30238650343447) (lf 30238650343447)) (node (lf 11363464594523139899412) (lf 128656283091016) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 630853) (lf 66528037642343)) (node (node (lf 14832378013) (lf 12482723845) (lf 14832378013) (lf 14832378013)) (lf 101716973658265) (lf 119311307530437) (lf 69826572574827)) (node (node (lf 8412526040113556504708) (lf 17046683655) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 105015911309487) (lf 1117012018962530456) (lf 8523833451))) (node (node (node (lf 927837191354318982) (lf 3244315) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449468967) (lf 136351522422836) (lf 7449468967) (lf 7449468967)) (lf 8486466157489772093574) (lf 6913024035)) (node (node (lf 7895918115861830975622) (lf 3514795) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 846777897163456660) (lf 14362083414) (lf 846777897163456660) (lf 846777897163456660)) (lf 14027448519) (lf 128108608659657)) (node (node (lf 14966579355) (lf 15435874309) (lf 14966579355) (lf 14966579355)) (lf 105016045559963) (lf 12617969311018801217558) (lf 140203773485287)) (node (node (lf 100617059360931) (lf 14362001425) (lf 100617059360931) (lf 100617059360931)) (lf 4362592289) (lf 999920078253867162) (lf 140203773386943))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 140203706269886) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8486285992611741450374) (lf 1187936) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 5033746499) (lf 53332555817045)) (node (node (lf 1187977) (lf 3375401) (lf 1187977) (lf 1187977)) (node (lf 16040468655) (lf 109963377180726) (lf 16040468655) (lf 16040468655)) (lf 99135754527527676485877828) (lf 15369789635)) (node (node (lf 48932092846103) (lf 3539301) (lf 48932092846103) (lf 48932092846103)) (node (lf 11437233557518980268054) (lf 136353804124246) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 16040714443) (lf 136904835915977)) (node (node (lf 1318945) (lf 16643981317) (lf 1318945) (lf 1318945)) (lf 105015911276699) (lf 119311441748119) (lf 140203773452495))) (node (node (node (lf 1122437) (lf 8389402689) (lf 1122437) (lf 1122437)) (node (lf 128104984289447) (lf 100065759117336) (lf 128104984289447) (lf 128104984289447)) (lf 55531042021443) (lf 139103053766813)) (node (node (lf 12013756563) (lf 3506487) (lf 12013756563) (lf 12013756563)) (node (lf 797232803100295312) (lf 119859250413626) (lf 797232803100295312) (lf 797232803100295312)) (lf 119311039013001) (lf 127558718603428)) (node (node (lf 7969822190145161560200) (lf 3539315) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1515577) (lf 16912449632) (lf 1515577) (lf 1515577)) (lf 1728595) (lf 1925227)) (node (node (lf 11476983971) (lf 12214919222) (lf 11476983971) (lf 11476983971)) (lf 68723839311925) (lf 66526963769431) (lf 132507124760752))) (node (node (node (lf 79791760605864921497911300) (lf 3547567) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 102816082665643) (lf 100066832859176) (lf 102816082665643) (lf 102816082665643)) (lf 7822338331541218279556) (lf 69825364451415)) (node (node (lf 117110136283283) (lf 3457353) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170899) (lf 15704342592) (lf 12148170899) (lf 12148170899)) (lf 129207314784459) (lf 131407143297191)) (node (node (lf 981886983952629915) (lf 1187845) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 66524279119897) (lf 139653681234026) (lf 66524279119897) (lf 66524279119897)) (lf 14430134419) (lf 7181475885)) (node (node (lf 125905424130211) (lf 15301927012) (lf 125905424130211) (lf 125905424130211)) (lf 35738356244535) (lf 136903762043093) (lf 1693419987324829752))) (node (node (node (lf 918828892453732484) (lf 3277077) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 11879686315) (lf 102266661453876) (lf 11879686315) (lf 11879686315)) (lf 127007083520195) (lf 6510338129)) (node (node (lf 84023517438318590189256710) (lf 3473751) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103915996995749) (lf 117661971955796) (lf 103915996995749) (lf 103915996995749)) (lf 14832771277) (lf 57731273269289)) (node (node (lf 2080595991) (lf 13422862408) (lf 2080595991) (lf 2080595991)) (lf 1116994424628740264) (lf 121510330671253) (lf 69826438291535)) (node (node (lf 56628003282983) (lf 12080021521) (lf 56628003282983) (lf 56628003282983)) (lf 140200551833775) (lf 104576584825608357357961242) (lf 8255135803)))) (node (node (node (node (lf 1204359) (lf 8523849793) (lf 1204359) (lf 1204359)) (node (lf 26940786663461) (lf 15436226662) (lf 26940786663461) (lf 26940786663461)) (lf 14161584323) (lf 68725718605909)) (node (node (lf 1204243) (lf 3522857) (lf 1204243) (lf 1204243)) (node (lf 12819226791) (lf 12214599734) (lf 12819226791) (lf 12819226791)) (lf 99135754527527676485861384) (lf 15504007331)) (node (node (lf 84628054252200188107194376) (lf 3457383) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 101717107957911) (lf 125358956118106) (lf 101717107957911) (lf 101717107957911)) (lf 8781650092566125297862) (lf 132506789388489)) (node (node (lf 88521290514576) (lf 17046683653) (lf 88521290514576) (lf 88521290514576)) (lf 855787295844221082) (lf 122609976533143) (lf 8855513644349823500462))) (node (node (node (lf 1105927) (lf 7584096321) (lf 1105927) (lf 1105927)) (node (lf 101716168319113) (lf 116558433779736) (lf 101716168319113) (lf 101716168319113)) (lf 55531042086981) (lf 995415378645057692)) (node (node (lf 29138736029715) (lf 3440955) (lf 29138736029715) (lf 29138736029715)) (node (lf 3691421747) (lf 128655343566906) (lf 3691421747) (lf 3691421747)) (lf 8560262138234951729288) (lf 1892455)) (node (node (lf 50031738707987) (lf 3449251) (lf 50031738707987) (lf 50031738707987)) (node (lf 66524279136309) (lf 131956697071716) (lf 66524279136309) (lf 66524279136309)) (lf 5704933395) (lf 131407411962027)) (node (node (lf 15235113123) (lf 1105984) (lf 15235113123) (lf 15235113123)) (lf 103916399665309) (lf 66526426882073) (lf 1007699))) (node (node (node (lf 7379454313395251101828) (lf 3227913) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 129205167038635) (lf 116559507521576) (lf 129205167038635) (lf 129205167038635)) (lf 8412670172896167501956) (lf 122610245099679)) (node (node (lf 6641530511650192507012) (lf 3178833) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12550824099) (lf 17046683712) (lf 12550824099) (lf 12550824099)) (lf 129207314768067) (lf 1071984270166769830)) (node (node (lf 6241361941) (lf 10201636888) (lf 6241361941) (lf 6241361941)) (node (lf 66524279021593) (lf 138555109113976) (lf 66524279021593) (lf 66524279021593)) (lf 1744981) (lf 7584129069)) (node (node (lf 99517413531813) (lf 15704580202) (lf 99517413531813) (lf 99517413531813)) (lf 35738356211759) (lf 136903762043033) (lf 16711876792))) (node (node (node (lf 1695889) (lf 3408153) (lf 1695889) (lf 1695889)) (node (lf 12685025453) (lf 117659824472116) (lf 12685025453) (lf 12685025453)) (lf 118211393151171) (lf 1859683)) (node (node (lf 100615985504407) (lf 3391835) (lf 100615985504407) (lf 100615985504407)) (node (lf 103916265447573) (lf 126458065109076) (lf 103916265447573) (lf 103916265447573)) (lf 5436465227) (lf 66527500738601)) (node (node (lf 6375858207) (lf 14362386518) (lf 6375858207) (lf 6375858207)) (lf 1531963) (lf 990909030104334484) (lf 132507192090831)) (node (node (lf 88859811120685952352403462) (lf 12483436602) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1144019321196298398) (lf 122610379350171) (lf 2072764)))) (node (node (node (node (lf 1597587) (lf 8523751521) (lf 1597587) (lf 1597587)) (node (lf 89464347826477860678582308) (lf 16643981329) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 15235342531) (lf 53332555767837)) (node (node (lf 82814444134824463330082835) (lf 3424565) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1450033) (lf 131953610063926) (lf 1450033) (lf 1450033)) (lf 119311039013063) (lf 1876069)) (node (node (lf 119309428007063) (lf 3162479) (lf 119309428007063) (lf 119309428007063)) (node (lf 105015642841239) (lf 136354072559706) (lf 105015642841239) (lf 105015642841239)) (lf 62128917192777) (lf 128108474212521)) (node (node (lf 3422855203) (lf 1187975) (lf 3422855203) (lf 3422855203)) (lf 1548349) (lf 999917878962077846) (lf 1974385))) (node (node (node (lf 581639) (lf 3219847) (lf 581639) (lf 581639)) (node (lf 8560081976655523119240) (lf 125354526933016) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 117111478853827) (lf 1826911)) (node (node (lf 46731190542357) (lf 3408193) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959873587) (lf 139650460008506) (lf 3959873587) (lf 3959873587)) (lf 58829979623499) (lf 13208364209916567142438)) (node (node (lf 102814874558611) (lf 3416479) (lf 102814874558611) (lf 102814874558611)) (node (lf 31339772715033) (lf 128658296356966) (lf 31339772715033) (lf 31339772715033)) (lf 6107586627) (lf 130857656139946)) (node (node (lf 55528088969251) (lf 14228185172) (lf 55528088969251) (lf 55528088969251)) (lf 139100905971885) (lf 66526426865737) (lf 679987))) (node (node (node (lf 1417361) (lf 3260685) (lf 1417361) (lf 1417361)) (node (lf 129205167022243) (lf 125355600674856) (lf 129205167022243) (lf 129205167022243)) (lf 47834058006599) (lf 140202699579551)) (node (node (lf 1237015) (lf 3391829) (lf 1237015) (lf 1237015)) (node (lf 11363464596172608782372) (lf 13422559304) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 5436448843) (lf 66527500755045)) (node (node (lf 14832345243) (lf 12080685108) (lf 14832345243) (lf 14832345243)) (lf 101717107875993) (lf 12544182333624451366932) (lf 13429788193594112835628)) (node (node (lf 6641602578041397330052) (lf 16644104312) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 34638576148511) (lf 136903761928345) (lf 8389615723))) (node (node (node (lf 1433759) (lf 3522841) (lf 1433759) (lf 1433759)) (node (lf 7449485359) (lf 126455917625396) (lf 7449485359) (lf 7449485359)) (lf 7896134315035445444742) (lf 6778806307)) (node (node (lf 118209782145171) (lf 3408225) (lf 118209782145171) (lf 118209782145171)) (node (lf 846777897163571348) (lf 138552693194836) (lf 846777897163571348) (lf 846777897163571348)) (lf 6375989319) (lf 66527500509225)) (node (node (lf 14966595743) (lf 1089632) (lf 14966595743) (lf 14966595743)) (lf 94905178124557991190806554) (lf 12617996333166656897094) (lf 132507192058031)) (node (node (lf 100617059377319) (lf 13422960712) (lf 100617059377319) (lf 100617059377319)) (lf 4362592317) (lf 122610245066907) (lf 2089087)))) (node (node (node (node (lf 73733) (lf 8389599329) (lf 73733) (lf 73733)) (node (lf 97318121824421) (lf 17046683665) (lf 97318121824421) (lf 97318121824421)) (lf 1613893) (lf 121510733455565)) (node (node (lf 14161191059) (lf 3359031) (lf 14161191059) (lf 14161191059)) (node (lf 91882494582086001678942224) (lf 12482773050) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 128107132035269) (lf 128108474425541)) (node (node (lf 7969714099905612644488) (lf 3391859) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 855785096552530070) (lf 15435874400) (lf 855785096552530070) (lf 855785096552530070)) (lf 132505178595529) (lf 136904835670185)) (node (node (lf 11208532131) (lf 11275395112) (lf 11208532131) (lf 11208532131)) (lf 33539064504349) (lf 48934106603593) (lf 925777))) (node (node (node (lf 1630343) (lf 3350935) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 136349643374616) (lf 1400875) (lf 1400875)) (lf 117111747322053) (lf 53332690001999)) (node (node (lf 83418980732527781374738436) (lf 3342661) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3959840787) (lf 14630469696) (lf 3959840787) (lf 3959840787)) (lf 120410416455883) (lf 131407277777095)) (node (node (lf 120409073901723) (lf 57349) (lf 120409073901723) (lf 120409073901723)) (node (lf 35737953542169) (lf 139653412798566) (lf 35737953542169) (lf 35737953542169)) (lf 14295916739) (lf 7584178277)) (node (node (lf 55528894308389) (lf 14630838362) (lf 55528894308389) (lf 55528894308389)) (lf 1135011022429913244) (lf 53332287234073) (lf 1728691))) (node (node (node (lf 1679493) (lf 3244303) (lf 1679493) (lf 1679493)) (node (lf 1417261) (lf 136350717116456) (lf 1417261) (lf 1417261)) (lf 56630687948871) (lf 1144036915530023070)) (node (node (lf 47830836387863) (lf 3539285) (lf 47830836387863) (lf 47830836387863)) (node (lf 11363464596172608667668) (lf 131954818023496) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14027432139) (lf 62129454243913)) (node (node (lf 12684861589) (lf 12483338298) (lf 12684861589) (lf 12684861589)) (lf 136901614280873) (lf 121510330785941) (lf 69826572574823)) (node (node (lf 8412526040113757855876) (lf 17046757502) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 105015911309471) (lf 1117012018828214424) (lf 8523833435))) (node (node (node (lf 1187857) (lf 3277083) (lf 1187857) (lf 1187857)) (node (lf 7449600047) (lf 138550545711156) (lf 7449600047) (lf 7449600047)) (lf 8486466157489704943750) (lf 7181459523)) (node (node (lf 7896026202252887867526) (lf 3375461) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1499191) (lf 125358687682646) (lf 1499191) (lf 1499191)) (lf 14966989007) (lf 128108608659625)) (node (node (lf 12819095703) (lf 15436128358) (lf 12819095703) (lf 12819095703)) (lf 103916399648939) (lf 12617996333166656798742) (lf 131407411994831)) (node (node (lf 127005338427555) (lf 14362484822) (lf 127005338427555) (lf 127005338427555)) (lf 96716463925156082222497824) (lf 999920078253801626) (lf 17114710238))))) (node (node (node (node (node (lf 1204357) (lf 8523849849) (lf 1204357) (lf 1204357)) (node (lf 8486322024707362447494) (lf 15301640209) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 6644392003) (lf 68725987057755)) (node (node (lf 1319057) (lf 3408169) (lf 1319057) (lf 1319057)) (node (lf 11745452199) (lf 116560447045686) (lf 11745452199) (lf 11745452199)) (lf 99135164195684672269221896) (lf 15369789603)) (node (node (lf 84628054252200188107210772) (lf 3359079) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11437260579666835849238) (lf 138552827412566) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14966972615) (lf 136904835915945)) (node (node (lf 35736342749209) (lf 16644087928) (lf 35736342749209) (lf 35736342749209)) (lf 105015911211163) (lf 122610110881991) (lf 140203773452463))) (node (node (node (lf 1220741) (lf 8121098337) (lf 1220741) (lf 1220741)) (node (lf 101716168335497) (lf 102264782405656) (lf 101716168335497) (lf 101716168335497)) (lf 46734412161093) (lf 139103053717709)) (node (node (lf 14161240211) (lf 3522871) (lf 14161240211) (lf 14161240211)) (node (lf 1080961229026328720) (lf 12483035194) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 8560262142083443769540) (lf 1044961022799544484)) (node (node (lf 1269787) (lf 3252619) (lf 1269787) (lf 1269787)) (node (lf 35737953558581) (lf 17046683744) (lf 35737953558581) (lf 35737953558581)) (lf 5839167571) (lf 8255299691)) (node (node (lf 12013854883) (lf 12482723847) (lf 12013854883) (lf 12013854883)) (lf 68723570810925) (lf 53332287348761) (lf 1085498367650955440))) (node (node (node (lf 110512261243017) (lf 3383707) (lf 110512261243017) (lf 110512261243017)) (node (lf 129204361732267) (lf 102265856147496) (lf 129204361732267) (lf 129204361732267)) (lf 8412634141899923931268) (lf 52232909938719)) (node (node (lf 99516339658901) (lf 3490121) (lf 99516339658901) (lf 99516339658901)) (node (lf 12550856883) (lf 16107044928) (lf 12550856883) (lf 12550856883)) (lf 120410416439491) (lf 1071984270166999238)) (node (node (lf 1286173) (lf 1089553) (lf 1286173) (lf 1286173)) (node (lf 35737953443865) (lf 136355548954736) (lf 35737953443865) (lf 35737953443865)) (lf 14698569923) (lf 8389484621)) (node (node (lf 99517413499043) (lf 15435874311) (lf 99517413499043) (lf 99517413499043)) (lf 35738356244527) (lf 119311441764505) (lf 136904835801273))) (node (node (node (lf 9961593105864873607174) (lf 3162391) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11611234469) (lf 12080119860) (lf 11611234469) (lf 11611234469)) (lf 118211393167559) (lf 6510321745)) (node (node (lf 84023517546408279781031942) (lf 3490135) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 103915996995733) (lf 119860995244116) (lf 103915996995733) (lf 103915996995733)) (lf 14832738501) (lf 62129454227529)) (node (node (lf 4228112411) (lf 14227767301) (lf 4228112411) (lf 4228112411)) (lf 1116994424628740248) (lf 990910679573217476) (lf 110621361578709332567638062)) (node (node (lf 56628540153895) (lf 12080783412) (lf 56628540153895) (lf 56628540153895)) (lf 140200551833759) (lf 104576584816600607743361050) (lf 2072701)))) (node (node (node (node (lf 1335431) (lf 8523817073) (lf 1335431) (lf 1335431)) (node (lf 22542605918217) (lf 15704662122) (lf 22542605918217) (lf 22542605918217)) (lf 15235326147) (lf 51133398294557)) (node (node (lf 1543675923) (lf 3211569) (lf 1543675923) (lf 1543675923)) (node (lf 16040452263) (lf 125356540198966) (lf 16040452263) (lf 16040452263)) (lf 114912455614661) (lf 15772442819)) (node (node (lf 101715094462613) (lf 3506535) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015777091751) (lf 126458467762266) (lf 105015777091751) (lf 105015777091751)) (lf 1712209) (lf 132506789388457)) (node (node (lf 88521290481808) (lf 17046741118) (lf 88521290481808) (lf 88521290481808)) (lf 855787295844155546) (lf 999917878962176198) (lf 9372026984762365821102))) (node (node (node (lf 73735) (lf 3162371) (lf 73735) (lf 73735)) (node (lf 128105521160357) (lf 117657945423896) (lf 128105521160357) (lf 128105521160357)) (lf 97926090784102505085681668) (lf 1135028616763703452)) (node (node (lf 46730922074131) (lf 3522875) (lf 46730922074131) (lf 46730922074131)) (node (lf 3959857203) (lf 131953878499386) (lf 3959857203) (lf 3959857203)) (lf 8560262142083443769480) (lf 13208364209916567371846)) (node (node (lf 10404224882845128286226) (lf 3473785) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 35737953558569) (lf 136354743648356) (lf 35737953558569) (lf 35737953558569)) (lf 6107619411) (lf 131407411765419)) (node (node (lf 8338730055520019054755) (lf 13422362631) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100906021045) (lf 53332287332425) (lf 1007667))) (node (node (node (lf 237573) (lf 3178765) (lf 237573) (lf 237573)) (node (lf 102816082649251) (lf 117659019165736) (lf 102816082649251) (lf 102816082649251)) (lf 1630279) (lf 140202699612367)) (node (node (lf 7822122132367603810436) (lf 3244369) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12550824083) (lf 116561655005256) (lf 12550824083) (lf 12550824083)) (lf 981897982156300482) (lf 1071983720075411622)) (node (node (lf 10805813403) (lf 11274616837) (lf 10805813403) (lf 10805813403)) (node (lf 101717107974313) (lf 139654620758136) (lf 101717107974313) (lf 101717107974313)) (lf 46734814781461) (lf 8389533773)) (node (node (lf 125905692598437) (lf 16107044871) (lf 125905692598437) (lf 125905692598437)) (lf 35738356211743) (lf 136903762026697) (lf 136904768684216))) (node (node (node (lf 1302663) (lf 3424537) (lf 1302663) (lf 1302663)) (node (lf 12684992677) (lf 119858847760436) (lf 12684992677) (lf 12684992677)) (lf 127007486173379) (lf 6913040483)) (node (node (lf 118208171548823) (lf 3440987) (lf 118208171548823) (lf 118208171548823)) (node (lf 101716973625493) (lf 128657088397396) (lf 101716973625493) (lf 101716973625493)) (lf 5436465223) (lf 57731139051561)) (node (node (lf 86441664369572614550798358) (lf 14630469637) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 94905178124558541550665770) (lf 1761367) (lf 132507192090799)) (node (node (lf 96218610196643) (lf 524305) (lf 96218610196643) (lf 96218610196643)) (lf 1144019321196232862) (lf 121510733439179) (lf 16980345020)))) (node (node (node (node (lf 1597603) (lf 8523751489) (lf 1597603) (lf 1597603)) (node (lf 89464347826474012186542088) (lf 16644186232) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 14161633475) (lf 68725987057741)) (node (node (lf 10134659219) (lf 3473717) (lf 10134659219) (lf 10134659219)) (node (lf 35737416622121) (lf 136351656640566) (lf 35737416622121) (lf 35737416622121)) (lf 128107668906183) (lf 7047258181)) (node (node (lf 101715094446217) (lf 3285391) (lf 101715094446217) (lf 101715094446217)) (node (lf 100617327796375) (lf 138553095848026) (lf 100617327796375) (lf 100617327796375)) (lf 101553901283135817486237712) (lf 136905372803273)) (node (node (lf 3422871587) (lf 10200743943) (lf 3422871587) (lf 3422871587)) (lf 35738222026805) (lf 999917328870719638) (lf 925807))) (node (node (node (lf 1122439) (lf 3227907) (lf 1122439) (lf 1122439)) (node (lf 8560118005452542083208) (lf 126454038577176) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 125907571876035) (lf 53332690034775)) (node (node (lf 46732801155093) (lf 3440961) (lf 46732801155093) (lf 46732801155093)) (node (lf 3691405347) (lf 13422362688) (lf 3691405347) (lf 3691405347)) (lf 58829979639883) (lf 13208364209366475784230)) (node (node (lf 120409073885339) (lf 3359103) (lf 120409073885339) (lf 120409073885339)) (node (lf 66524279136297) (lf 131956831289446) (lf 66524279136297) (lf 66524279136297)) (lf 6107586579) (lf 130857655943338)) (node (node (lf 55528894275619) (lf 14362001415) (lf 55528894275619) (lf 55528894275619)) (lf 139100905971869) (lf 48933972287513) (lf 1666398938913718322))) (node (node (node (lf 1679505) (lf 3326221) (lf 1679505) (lf 1679505)) (node (lf 837765199746654370) (lf 126455112319016) (lf 837765199746654370) (lf 837765199746654370)) (lf 56630151028807) (lf 1144036915530088654)) (node (node (lf 30238247673875) (lf 3424597) (lf 30238247673875) (lf 30238247673875)) (node (lf 11363464596172608782356) (lf 125357748158536) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5436448837) (lf 57731273498697)) (node (node (lf 10805813397) (lf 12214255621) (lf 10805813397) (lf 10805813397)) (lf 136901614297257) (lf 12544200349672429617172) (lf 1957999)) (node (node (lf 8412490009117514285188) (lf 16912449543) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69823216705591) (lf 1117012018962530504) (lf 8389615707))) (node (node (node (lf 1695903) (lf 3162395) (lf 1695903) (lf 1695903)) (node (lf 3154468903) (lf 128654940913716) (lf 3154468903) (lf 3154468903)) (lf 8486430125394151096454) (lf 7181492323)) (node (node (lf 118209782210711) (lf 3440993) (lf 118209782210711) (lf 118209782210711)) (node (lf 828761849185206420) (lf 139652204838996) (lf 828761849185206420) (lf 828761849185206420)) (lf 7449731143) (lf 132506789404901)) (node (node (lf 10671579287) (lf 15301640197) (lf 10671579287) (lf 10671579287)) (lf 105016045559987) (lf 103366625961301253300994070) (lf 140203907735759)) (node (node (lf 127005338443943) (lf 14227767313) (lf 127005338443943) (lf 127005338443943)) (lf 35738356162593) (lf 122610245001371) (lf 8523735135)))) (node (node (node (node (lf 172037) (lf 8389599297) (lf 172037) (lf 172037)) (node (lf 101716168335525) (lf 17046839422) (lf 101716168335525) (lf 101716168335525)) (lf 46734143692867) (lf 139103053766869)) (node (node (lf 10403111059) (lf 3408183) (lf 10403111059) (lf 10403111059)) (node (lf 132503030849709) (lf 109963645616186) (lf 132503030849709) (lf 132503030849709)) (lf 128107668906181) (lf 128108474425509)) (node (node (lf 7969822190145161576596) (lf 3424627) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 828762948696850582) (lf 15704342624) (lf 828762948696850582) (lf 828762948696850582)) (lf 132505178579145) (lf 8855486620552901755048)) (node (node (lf 11476967587) (lf 12080021511) (lf 11476967587) (lf 11476967587)) (lf 68723570860085) (lf 66526426882133) (lf 132507124957392))) (node (node (node (lf 1122313) (lf 3416479) (lf 1122313) (lf 1122313)) (node (lf 58827831877675) (lf 138548666662936) (lf 58827831877675) (lf 58827831877675)) (lf 125907840344261) (lf 69825498701911)) (node (node (lf 99516071190675) (lf 3342663) (lf 99516071190675) (lf 99516071190675)) (node (lf 12282405043) (lf 786496) (lf 12282405043) (lf 12282405043)) (lf 129206509478091) (lf 131407277777063)) (node (node (lf 120409073868947) (lf 1105925) (lf 120409073868947) (lf 120409073868947)) (node (lf 66524816023605) (lf 131957099724906) (lf 66524816023605) (lf 66524816023605)) (lf 14295916691) (lf 8389533803)) (node (node (lf 55528894341157) (lf 786439) (lf 55528894341157) (lf 55528894341157)) (lf 1135011022429847708) (lf 66526963769369) (lf 15168323762))) (node (node (node (lf 1417373) (lf 3326223) (lf 1417373) (lf 1417373)) (node (lf 4094009387) (lf 138549740404776) (lf 4094009387) (lf 4094009387)) (lf 98531217785703672605851654) (lf 1144036915261587614)) (node (node (lf 47832447000599) (lf 3359063) (lf 47832447000599) (lf 47832447000599)) (node (lf 103916265447603) (lf 136352864600136) (lf 103916265447603) (lf 103916265447603)) (lf 13758980293) (lf 62129454243881)) (node (node (lf 14832345237) (lf 524293) (lf 14832345237) (lf 14832345237)) (lf 136901614280857) (lf 121510599237829) (lf 62129856897071)) (node (node (lf 1368103) (lf 10200743953) (lf 1368103) (lf 1368103)) (lf 140200551866551) (lf 1794139) (lf 8523833403))) (node (node (node (lf 139273) (lf 3408159) (lf 139273) (lf 139273)) (node (lf 11879702699) (lf 139650057355316) (lf 11879702699) (lf 11879702699)) (lf 1646665) (lf 7181459491)) (node (node (lf 7896026205551489900678) (lf 3391845) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 30239992635415) (lf 126458199326806) (lf 30239992635415) (lf 30239992635415)) (lf 16040730831) (lf 136905372803303)) (node (node (lf 14966579351) (lf 15704563818) (lf 14966579351) (lf 14966579351)) (lf 103916399648923) (lf 12617996332616565440534) (lf 131407411994799)) (node (node (lf 127005875298467) (lf 14630469649) (lf 127005875298467) (lf 127005875298467)) (lf 1597507) (lf 990912328639266970) (lf 17114710206))))) (node (node (node (node (node (lf 1335429) (lf 8523849841) (lf 1335429) (lf 1335429)) (node (lf 8486322024707295297670) (lf 15302008932) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 13356277955) (lf 53332555816989)) (node (node (lf 1450129) (lf 3457321) (lf 1450129) (lf 1450129)) (node (lf 12819226795) (lf 117659958689846) (lf 12819226795) (lf 12819226795)) (lf 99135754527523827993837576) (lf 15772475619)) (node (node (lf 84628054252196339615170568) (lf 3408231) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 105015777091763) (lf 139652339056726) (lf 105015777091763) (lf 105015777091763)) (lf 16040714439) (lf 128108608430249)) (node (node (lf 35736342732825) (lf 16912449541) (lf 35736342732825) (lf 35736342732825)) (lf 102816351084699) (lf 122609976631495) (lf 9372026984762366017742))) (node (node (node (lf 1351813) (lf 8121098305) (lf 1351813) (lf 1351813)) (node (lf 128105521160359) (lf 10201071640) (lf 128105521160359) (lf 128105521160359)) (lf 55530505183301) (lf 139103053717661)) (node (node (lf 7748434236364146507923) (lf 3359035) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1080961229026295952) (lf 125356808634426) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 7969930299079227113608) (lf 125909249589412)) (node (node (lf 50031738724379) (lf 3375481) (lf 50031738724379) (lf 50031738724379)) (node (lf 31339772813353) (lf 126459138850916) (lf 31339772813353) (lf 31339772813353)) (lf 6107603027) (lf 7181262891)) (node (node (lf 15235080355) (lf 12483354682) (lf 15235080355) (lf 15235080355)) (lf 95509714830349899919622172) (lf 66526426882121) (lf 132506722107568))) (node (node (node (lf 6198790635083801870468) (lf 3178761) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 102815948431523) (lf 11274813480) (lf 102815948431523) (lf 102815948431523)) (lf 8412670170696942895236) (lf 122610245099727)) (node (node (lf 117110136316053) (lf 3539273) (lf 117110136316053) (lf 117110136316053)) (node (lf 12282388643) (lf 16643981376) (lf 12282388643) (lf 12282388643)) (lf 129206509461699) (lf 1071984270166999206)) (node (node (lf 1946378261) (lf 1187973) (lf 1946378261) (lf 1946378261)) (node (lf 66524816023593) (lf 138554572243056) (lf 66524816023593) (lf 66524816023593)) (lf 14698569875) (lf 8389533797)) (node (node (lf 125905692565667) (lf 15436144742) (lf 125905692565667) (lf 125905692565667)) (lf 35738356244511) (lf 136903762043081) (lf 16712007896))) (node (node (node (lf 1302673) (lf 3211543) (lf 1302673) (lf 1302673)) (node (lf 12684992683) (lf 109963242962996) (lf 12684992683) (lf 12684992683)) (lf 127007486189767) (lf 53332555735073)) (node (node (lf 100615582834835) (lf 3539287) (lf 100615582834835) (lf 100615582834835)) (node (lf 99517816152213) (lf 14227865684) (lf 99517816152213) (lf 99517816152213)) (lf 990906280989769924) (lf 62129454227497)) (node (node (lf 4228112407) (lf 14228168788) (lf 4228112407) (lf 4228112407)) (lf 1116994424628641944) (lf 990910679573217428) (lf 132507192090855)) (node (node (lf 56628540137507) (lf 12215001142) (lf 56628540137507) (lf 56628540137507)) (lf 860289795624386718) (lf 122610379350227) (lf 1024093)))) (node (node (node (node (lf 1597575) (lf 8523817057) (lf 1597575) (lf 1597575)) (node (lf 26940786647049) (lf 16107044881) (lf 26940786647049) (lf 26940786647049)) (lf 13624729795) (lf 53332555767885)) (node (node (lf 1812111379) (lf 3375413) (lf 1812111379) (lf 1812111379)) (node (lf 16040583343) (lf 126456051843126) (lf 16040583343) (lf 16040583343)) (lf 119310502125765) (lf 15772442787)) (node (node (lf 119307280507029) (lf 3539303) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015777091735) (lf 128657491050586) (lf 105015777091735) (lf 105015777091735)) (lf 53331750412361) (lf 136904835899593)) (node (node (lf 88521156264080) (lf 1187847) (lf 88521156264080) (lf 88521156264080)) (lf 846779546229620890) (lf 999917878962176150) (lf 9372026984762097385646))) (node (node (node (lf 188423) (lf 3187075) (lf 188423) (lf 188423)) (node (lf 6789194545579406164104) (lf 119856968712216) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 97926681079912863791333380) (lf 1135028616763637916)) (node (node (lf 46732801122323) (lf 3178813) (lf 46732801122323) (lf 46732801122323)) (node (lf 3557187619) (lf 136351925076026) (lf 3557187619) (lf 3557187619)) (lf 8560262142083443753096) (lf 13208364209916567371814)) (node (node (lf 10404368998033204142098) (lf 3187075) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 35737953558553) (lf 138553766936676) (lf 35737953558553) (lf 35737953558553)) (lf 5839151171) (lf 129207851638955)) (node (node (lf 1351717) (lf 13422878792) (lf 1351717) (lf 1351717)) (lf 139100906021037) (lf 66526963769429) (lf 811091))) (node (node (node (lf 9887797121271134814212) (lf 3195149) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129204361715875) (lf 119858042454056) (lf 129204361715875) (lf 129204361715875)) (lf 47833655337027) (lf 140202699612319)) (node (node (lf 7822230220957683957892) (lf 3342673) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 6863008549520194945170) (lf 117661166649416) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1053955576194228418) (lf 1908841)) (node (node (lf 10537361557) (lf 11275378728) (lf 10537361557) (lf 10537361557)) (node (lf 101717107974297) (lf 139654889193596) (lf 101717107974297) (lf 101717107974297)) (lf 12544200349672429731908) (lf 8389435469)) (node (node (lf 125906229469349) (lf 16107233392) (lf 125906229469349) (lf 125906229469349)) (lf 69823350956087) (lf 119311307448473) (lf 136904768684216))) (node (node (node (lf 1433735) (lf 3473689) (lf 1433735) (lf 1433735)) (node (lf 846773498580123812) (lf 12080382004) (lf 846773498580123812) (lf 846773498580123812)) (lf 127008023044291) (lf 7181475939)) (node (node (lf 118209782161559) (lf 3490139) (lf 118209782161559) (lf 118209782161559)) (node (lf 103915996881045) (lf 131955623329876) (lf 103915996881045) (lf 103915996881045)) (lf 5302214727) (lf 66528037642313)) (node (node (lf 10805829783) (lf 14630821978) (lf 10805829783) (lf 10805829783)) (lf 94905178124558541550665754) (lf 52232641470535) (lf 140203907735783)) (node (node (lf 100616656707747) (lf 1187904) (lf 100616656707747) (lf 100616656707747)) (lf 1144019320927797406) (lf 121510733373595) (lf 16980345020)))) (node (node (node (node (lf 873787397950718084) (lf 8523620417) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 89464347826477860678582280) (lf 16912449553) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 15235375299) (lf 68725987057693)) (node (node (lf 10403094675) (lf 3506485) (lf 10403094675) (lf 10403094675)) (node (lf 35737416605737) (lf 138550679928886) (lf 35737416605737) (lf 35737416605737)) (lf 119310502125705) (lf 6778560549)) (node (node (lf 119307280490633) (lf 3482023) (lf 119307280490633) (lf 119307280490633)) (node (lf 105015642742935) (lf 139652607492186) (lf 105015642742935) (lf 105015642742935)) (lf 101553901350691461298487312) (lf 136905372803241)) (node (node (lf 6644097059) (lf 10201653272) (lf 6644097059) (lf 6644097059)) (lf 68723839311931) (lf 1777753) (lf 7584210993))) (node (node (node (lf 1237127) (lf 3260675) (lf 1237127) (lf 1237127)) (node (lf 8560118009301034123400) (lf 128653061865496) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 125907840311491) (lf 53332690034767)) (node (node (lf 46732801187861) (lf 3522881) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691405331) (lf 14227767360) (lf 3691405331) (lf 3691405331)) (lf 58829979607107) (lf 131407277777123)) (node (node (lf 102815008776339) (lf 3383707) (lf 102815008776339) (lf 102815008776339)) (node (lf 66524279136281) (lf 136354877866086) (lf 66524279136281) (lf 66524279136281)) (lf 14430150867) (lf 129207784521898)) (node (node (lf 29140078370853) (lf 14362402902) (lf 29140078370853) (lf 29140078370853)) (lf 851282596235411612) (lf 66526426865689) (lf 1859795))) (node (node (node (lf 1286277) (lf 3162383) (lf 1286277) (lf 1286277)) (node (lf 1053937981860438178) (lf 128654135607336) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 56630687899719) (lf 1004422578034032798)) (node (node (lf 47830433718291) (lf 3473749) (lf 47830433718291) (lf 47830433718291)) (node (lf 11363446580124630417428) (lf 126457259802696) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 6241787981) (lf 57731273498665)) (node (node (lf 12684894365) (lf 12214902838) (lf 12684894365) (lf 12684894365)) (lf 136901614297241) (lf 121510599237843) (lf 62129856929895)) (node (node (lf 8412526037914533249156) (lf 16912539772) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 69823216672799) (lf 977398781112287384) (lf 8389615675))) (node (node (node (lf 1695919) (lf 3195163) (lf 1695919) (lf 1695919)) (node (lf 4228243495) (lf 131953475846196) (lf 4228243495) (lf 4228243495)) (lf 8486466154191170060422) (lf 6913024067)) (node (node (lf 6715326495144419672198) (lf 3490145) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 846776247694688404) (lf 119861129461846) (lf 846776247694688404) (lf 846776247694688404)) (lf 7449862223) (lf 136904835916005)) (node (node (lf 12819095707) (lf 15301910628) (lf 12819095707) (lf 12819095707)) (lf 105016045559979) (lf 12617996333166656897046) (lf 140203907735727)) (node (node (lf 127005875314855) (lf 14228267092) (lf 127005875314855) (lf 127005875314855)) (lf 4362592305) (lf 999920078253867210) (lf 14093884496544365527102)))) (node (node (node (node (lf 303109) (lf 8389533793) (lf 303109) (lf 303109)) (node (lf 92919941079177) (lf 92369177608216) (lf 92919941079177) (lf 92919941079177)) (lf 55530236715075) (lf 121510733455517)) (node (node (lf 12013723795) (lf 3424567) (lf 12013723795) (lf 12013723795)) (node (lf 132503030849705) (lf 116560715481146) (lf 132503030849705) (lf 132503030849705)) (lf 128106595131529) (lf 128108474179749)) (node (node (lf 7969822186296669536392) (lf 3473779) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 855785096552431766) (lf 16107044960) (lf 855785096552431766) (lf 855785096552431766)) (lf 941365585509941392) (lf 9150634525732254580904)) (node (node (lf 12013838499) (lf 12080701492) (lf 12013838499) (lf 12013838499)) (lf 35738221977645) (lf 48934106603545) (lf 132507124957360))) (node (node (node (lf 40134926082057) (lf 3482023) (lf 40134926082057) (lf 40134926082057)) (node (lf 58827831894059) (lf 139648178307096) (lf 58827831894059) (lf 58827831894059)) (lf 125908377215173) (lf 53332690001951)) (node (node (lf 117108257235091) (lf 3375433) (lf 117108257235091) (lf 117108257235091)) (node (lf 12550840499) (lf 15301640256) (lf 12550840499) (lf 12550840499)) (lf 120410282221763) (lf 128108608413863)) (node (node (lf 837756402579759250) (lf 1089543) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 31339638497305) (lf 136355146301546) (lf 31339638497305) (lf 31339638497305)) (lf 14698602707) (lf 8389484645)) (node (node (lf 95119098552483) (lf 1106016) (lf 95119098552483) (lf 95119098552483)) (lf 1135011022027194524) (lf 66526426767385) (lf 2039929))) (node (node (node (lf 1679517) (lf 3490067) (lf 1679517) (lf 1679517)) (node (lf 4094042157) (lf 139649252048936) (lf 4094042157) (lf 4094042157)) (lf 113812943986883) (lf 6510338141)) (node (node (lf 47832446984211) (lf 3408215) (lf 47832446984211) (lf 47832446984211)) (node (lf 101716973740197) (lf 138551887888456) (lf 101716973740197) (lf 101716973740197)) (lf 14832738507) (lf 66527500755017)) (node (node (lf 14832607389) (lf 1089600) (lf 14832607389) (lf 14832607389)) (lf 136901614182553) (lf 121510599237781) (lf 69826438324327)) (node (node (lf 56627600613411) (lf 10201735192) (lf 56627600613411) (lf 56627600613411)) (lf 140200551866543) (lf 104576584825608357357961290) (lf 8255266907))) (node (node (node (lf 401425) (lf 3522851) (lf 401425) (lf 401425)) (node (lf 11879702695) (lf 102266795671606) (lf 11879702695) (lf 11879702695)) (lf 40136939708425) (lf 15504023779)) (node (node (lf 7896026205551422750854) (lf 3457381) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11437260579666835947558) (lf 128657222615126) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 13893198023) (lf 132506789404873)) (node (node (lf 14966841503) (lf 16107044869) (lf 14966841503) (lf 14966841503)) (lf 103916399583387) (lf 122610110882003) (lf 140203773485263)) (node (node (lf 127005875364007) (lf 14630920282) (lf 127005875364007) (lf 127005875364007)) (lf 4765294659) (lf 999919527894007962) (lf 17114579134))))))
set_option maxRecDepth 524288 in
private def p2223161 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f22626c83d120d312e1d687ea9893073c3514c4786aa1f2244cc843113131163b787fa9887194c3bb8078988314343d34c3f857a0d3418e4c3d9082236261dc553187323fc48b88d6986f0b5c61ac8d9186723e444b4c31918230be49988d2985b0d6c3e64c2b97722252614c43f0d5124d649b8934984f19242ca4c258cda1a62611c93d0032308616482c7002d229e42288a6983f0ab460ec01f003a0b5a444c8c51111306e16b895098331bdc3e34c17890e231642088c4982b17343e34c138b8e1f1a27bc45b0ae613dc3564c1183122572607c6750f693036296864108b615ca605c67f16c930262938552980f14dc2e08590980b0af41a8831c98072574600c18912e12ffe37e87c697fb11a438185c70d921edc2c84bfb855a0e741694bf985560c9c0f282d70d622fde4478bf5926e24125f9c4e500c52fc6214869897df1f7c29387b497db14dc2e1858e97cb141c5f24beb8f0a141c03c4be984a61ce25f3c1f10e0a1b225f2c28f00f12f8e345801697c309341c84bdf8eae2c6a5eec3250da21ea414c81e503761abc5edc21317b324145e2c93711052e862fd83790fd90dee5e2837b163a1f4c5d0424384860e325ebc3e107be01e25eac6850f792f4e3ba87fa97a324cc4944b7b81c2037c5bd4bcf946202d45374bcd85fe1abc5e5c8a11793245c4854bc78e762c625e2c37b163a1f4c59187df1612188450189730c46018c5e1c3af0fd52e9e28187fa9737027c3de482d87c2194c401437b905a2c8c5cd837b0496280c4b98ba70762018c5e0c4df0fd12e9e5d3882d86f62e6c12882530496280c4df89730fa21f545928b09099613242618b9d002e01e4031882d027a0b341f0815f07152efe1c5817f0bf120b61bd8b9b04a2094c50189bf12e61f443ea8b251612132c4168017177b04f42fc4bb9907e23fa5d4c0dd06012e960f282fe973f15dc2a88b99976a23721bdc973137e2e6c1298b99173a2c243ea837b16452e665cd82510496280c4df8973173e2e6459287d10fb62c8c584813b027a04d403c8b8d00c61cc431085090bed2e665cf8a03137e25cc1bd8b230faa2c2409d813d17322e34398437b86f61faa5cfc37b173e17fc5d44b9f86f62e6c128825304962ea450189bf12e617f44168b250fa22c8c5cf862300c50dee5cd825104a6280c4df897306fe2e94592837b16461f545848b9d0bfe20b6327864d00f10dee5d28b2517360ddc1bd839304a6092c501897307620eb40318abd105a2ee25ddc83d11220b525dcc7bd0e561ff25d8c6870f792eb63b487fc905b13445378a03137e25cc3db8b6f0e622be43aa8b990ed21de40b08b1f16361fa43ff86010c4a1394319817d15ce2eec41688271641216641e88d30aa120b65d88a6f0f561ea44b989bd12e22ecc58c8bb915a62eb44478897108a2104482885911b21abc22c81dd06422a2c0f381e903ca20b452880030e3602bc3e385970aa12eee191832506362a2a5dcc7ab08ae10a42cd8859176f153c5dac84511a12ece35386a10e22074a5d8c6cf0da21a8458c4bad8f5a0b4c16a81af016a1a9c5188b190ba606ec3e5835f14a121663d587a9176120b63d687ab0f5228044de882d106220bc419884d10b2019422d8bad05a6223c4228bb191ba24142b986ad175f165c36787c6975b1eb43d48a0112e206bc3538b190da206f4356804f120a02dc422888f05a92e2600181bd17112e965cd837f04a6092c50189bf12e61f443ed8b2316120ec40318b9f8c4217f45cec5470a8a005a5cdca0312e62e745d287b70f720e3c5cf8b9b164a1f443ed8b2316120ec41d785fd175718840314b9b973e2e745d287b90722280c4df83e117352e7e5ce8ba50f720e3c1c88a03137e25cc5cf8b2507c20f7c03c84bd09922eaa5d2c9bf14062e945928bad17321cca5d6cba5164a2e744df897307c20e341c882cb059a005c39b8a0312e6132c2608bab96121f5459183b1075e018a5d2cb9d137e25cc3ed8b090e6e132c5cf838f17470b2c1668016973f1f4459183b1173d2e7650189bf12e62e940a88ba3027604f45c6873317322c945cf8b9c97472e8c5d2cba5027a2ea658487d5174f1fac5914ba592e626fc5d282cb0706005c5c78b09174e1f6c0bc87ff16492e964b989bf171a0e245d28732974f2c240a087d502a61fb45914ba582ee280c4df828f00f2140c5ce4ba396121f545918b9d140625cc0a883af00c6137c58487d517431fa45914b9f940625cc3e887db16462c241d784c300c52e7650189bf12e61cdc39a868d0d1e005c09e813716121f6c5cc8b2497371cd45ccc7810efe01e25cbc859109f013c419884e972b1d5c3574b938e762c725c8c82d00052e3e34684cb0e6d2e36346868f002d2e2e0018b89809e20b4497884c970f24dc44d4b85920a1ab25c1c4c90c9a17da5c0c7b916d12dfe234858c96fb10a45694b7b83ce07a45bcc00300ca20c4498885896ef21640324b758e8e2c7a5b9c919126e249a5b8c40d08121cc25b7c5410a86005a5b6c1f10d912dae077859096d307dc3644b6788721a9a5b2c43f0d412d8e063856896c30cf45404b5f95022d761a38a4296b72d6c57c85b9159d2d6e2d185a715a52d665ab8a81067a29825abc32b066229925a9cb5316aa2b8c2d18ae696ab16bc2ce8af896a72bc4581859916412d4609f800500c5) (ReplayFast.packedGroup 6 0x1dbc3634c8d83ba0bfa60bc26d00c5221e1ae87c88003260c000888692ab305c3564001800225246218955131532060ee831c92ab1b3c010801b0b2e17442e985cb12ca25844b8896912aa31aa63dc84511ba15ca621c3230f91221e4438982929b0e4c3f54887800225244438951191a25a44a6802100361f2436787cb0b2e174c621896112e2255646988d7107a20fc46088ff1902122a4a6c01f003a0d5c1af895512ba253415582d71122225c41e8841110a236463d87c71887165c2e88c4299331da43fd4c8d800225242e587cb000225242e5888712a2007c00e835706be25544ae894d05560b5c448883d110a1f1c63dc01f00361b3c63d4c8b92662212640cc011919238649588e098e72e642b94bfd926e2372443cc73000225241ae80d319021f244b887cb0ba2174c4b2896118d6234c46b883d107e2ff44438954990300044a4859718fb0d743e54c7b98fa085263bc299043131ce4b480011292307e1ae8c038b961f2a600c6cf0dfa1c244bc810312e92e060ee86b292770ecc3f548af88ae1ab243bc6810f79217634086a28003000443b483b80ca20ec42e4001915e034c49d80dd12aa00045c0895118020cec4ae4c0192aa2e044a887ad003e007400d82d7112220f44358c0302152e06640801d003625c4443883f10de2e02443c8871186307a000c93b01ba255445780d319020002097c905126e22fa000c8af01a624ec06e8955000225746008021003a006c085886910d621bc422883d107e23a446988871186307c4a8812f18e60e4c4c387ed0c0215544b2861d12e225b429686350bc531ce1d1812e98231ee43994b819822042a49dc969115e034c49d895d1316171c4b089710646008400d832f068a25544a68b810f9225e436787170e2225fc4ba85130206322c245498b86461f2a49dc969115e034c4c5893a97fb23044428021003e006c3678c7b042a122c4a6851318ed262e4b885c312ca171c4b0895d0042007400d81890216205c435886f131620f441f88d311861554301866512da121429f8649193124ee4ae80d3115e25a449d89650042007400d89710312042c415886b10de25fc41e883f11a6230c3e385550d9e1c54332848b12c124ee00e801b127620fc4378c01021524ee3e386cf0a6e164422680210036221c461848712c224ec6398bfd12a9326e2038474993311342ca4c97875a1fba64ac6cf0f4d222e421888a85db15a417686a8992723ec34c4c9198762fc2643c5970f8d0006000887790ee260a60dc06308821a9a081c021003e3092000c00101ba2554601810301a6306c640c95d0646008400d833b068a25444a68c0503ee1f244bc86cf0e3625846408457182f305c4864c818d9e07740fb871b0e2225e44b0897508ae31c633686b0988731ac4b24c1b8202007400d810b10de20fc44388c3183e25440978c431316306c4ae4c439902257260fc021003e006c602835103ba1f243678c73042a31c44b04c1b8ada04941c98c1b12b20e5c1ca898712a20af4602835118461fb40ee87c905e6157c63985d698370b141ee838a820703744aa85970b5616a4081898312c224ee010801f00361f2c3e383550d9e1c54381870f129a25744bf897912ea0a6433682190d3223f44424001800221de643895c90cf1944419c7830ff50bf623486c4825f007c00e801b02160b6c072cc8f10d501363fe8c430ffd00064c1804d02c6000449d82fd05f60394433883310ee04bc0968969180622bc60d8c1f12b931e61458078983f0c8c1a2894d0f921c5c63c89709837008400e801b021621ac41e889111a6307c4a88c230b8625c44b286030aa922be60d895c85fb0bf44ae43a7915e0e9a639c01f00361b3c38d8c72991f24cc4484c7b8042006c3678c7b09163236289897e97fb171c5fe4c8b918223f649988fc99132e1c441487191f221c217ec96905fa306e60d89830b2e1f1c4b885bb12c21c5463c4c858e2a1f1a641c75f0d692ff63e381dd17fa320a43ac92f10e931ee37e871718f625e2641c9790e3631ee0f2894c985b1c6c6164c1b8b7a25c217ec955065e300c069801d0036042c434886b108a20f444d88d318f60bf46418987103a260c64283c105fe250c49e8021003a1ecc1598c1a99070f044aa812500420074641898b10220bfc4c182a90f660aac159855312a225644b283ad071e2fb4143817f07dd320e1e08943127a008400e82ff190e1ecc15989831837154c4ac896517ae19445f642fd85fa0494641886b107a234c010801d190e260c60d85c312e225942aa86010c0625b429f86490bf1321e4148970990b202c4c54c7b98f6320e4c58c81902e25c263fc93110ed306e437883f110e21ac41e8891003e00743e587c718fa25341ad8c1a98fb1b3c00f801b03ca08644bc82990dfa25fa63dc943127a1ff43ff86530ca225c403c877718f320ac4bf4c778e2e25fa63ac3ad071531ce10a894c98d7008400e8c6a98e3121c4a6845703ee25e2637c1cf0e261a8a636c44100c531ae292855298d30af41a8831a98cf20fc4434c658f6a223c49b891898c7191c26485fe98c31dbc3fe4c5f926a223a62ec5c30f992e061aa8b8098b7170c3e54c2386a21f2a5c0c1f70e0a0c74611846f17013026010801d181131662e187c698af170c62ac5370b21314e3828c4e98a32e1c4474c4f86b6)) (q (ReplayFast.packedGroup 6 0xd740914b9181a627ec2928089010a020c03389930b3a15dc46e884511a2249c2a7841b172203f4091832306b235425c8c41b13f616746a782c30026039c4ef8d53172227cc2148a0705ea073c4f0834b1a8d2e46044808300d6264c25784a70d9e11ec5c887c29aa702240418323069a35463e189e10d9e1bcc25789f29a9f02140418067132603e407f834f0245353606989fb00ce264c054809501fe308c50a859d1a9714945cf4d4997fa249a6a3c6f30f8535164f7839513d5350e2f3805500a218aa6a0c0dd0aed34fe46880dd108a23742bb4d359a6a0b5269ec06900ce0eb461183e69a6f022404387690f453416214854e928728346858557941a341403d8a0d0cde34f439d87e914221c544f98bf113ee250c2ab8d370a5a27fa69ec8fb108a34cc38a8ccd13e534ee292854e9a6734cc5084d2d83421ef2681ca0d1a0634b438a8cf09a730d5466f4d3597fa223a696cd0b1419340e5068d0313e634d429689ff0a4628342cb807b1a5a27dc6788d378ba2277c4f982e50b2e28343378089010e1e9c3d187170dfa1d544f08a0b007e115c3568905108a22fc243841b0e7e15ac30e8a189a6b28342cb807b1a5a27dc4a18cf09a67280c67bc82b13dd250e4a18a0d0112021c03580691a1633ce37e8cf69287280c4a18597141a022404387c90dfa282c22b873f0f4628643aa87e919e6187448589ff107e18d44718572999b24146664d318eaa1fea696c66f1a610b9603d8a0d0cde165c05482e513be34b44fb8d010b96174c4fd89f31a631494214855311ae20fc47f8d0317e134be49b888e9a5b1cfc50c855f0fd134ae1c987ee9a4f14942a84ccd941a19bc0448087199a1e8c37e8755115e282a5b9c7b516e61f0a68fc1fd0d9934760fe86c8916f30e42aa4843899e17fa172c2e5141a1cfc3f58a1885cb04040548a0d0cde165c044808700a2251c1728a150e7e1cec50c8a111a3a0bbc175884313de22dc4938929108a20f448288d3102228743f487a30c02157c3aa876f13ee033450585510136025435685250a4e11344fd8c2713fd34761728a15072602a403d859713ca0d0c16d8891107a24a43e18a0d1a071cec50886cf19e922de4f783490f85210e04380830d9e1bac11c89e085cb04043498a0d0112021c02889471a061cec50887a70fd21bf42af80d1019a0b9400880130136083e34887bc8417210c45b410f872602a419182eb05b6279203dca0d0cde06bc03d883d10d62274459890719fe28546968d2713c206ec4f2810f057e0bc41d68d04821f19bc0d78d2713c206ec4f289ef0b2e022404389eb041602a469789fb041e277c2e885d3021e27dc4f9852508521bb42a988d1108a246468989e70e76301450881dd0f461f243aa86bd1a3d083e4f789e113d6082c0548d2f13f606bc2cb83451a56346406980dd05e2279c1c9831b078234741a2810b041e0fea697c5970b8e172c50189f313be062401f83450215082e0d7808501060bd417c82a9057a0e4c4f3832d07860c0417f80d3041604641fd8d1d13bd34b667f8943142934ae2cb8d1d02092ed65da89189a530acc1804d27810e020c117823903ba1b3c38b870514222e545054d2586a20af41784d2390222872690c75f0d5d347e3578a0a9a3b06245014d1b883e113c2434d1985520af44f38d1181ba0f0c1804d039a0a283234bc6971429263e0f286b080f701ec6804697905227ba03dcd0313c206ec4f281b30372246c46981af141a165c34b8943131e27ec2e585c313be27dc39f874114321fa430085550a9e14a403d498f8b2e28344c78d1113ed345e37e87c89a2b226c49b88689a232834337873f14321fa430e855f13fe0bd42968d10931f19bc2928d110aa602a417a4943941a1f14685407b931e250c03d80ad01662e2a689c7e105661ed2688c2a9057e1ed43f089ea9a1f18743f44d0d8b8e170c4f9842913ed342e39d8cf5142124c60c380b1020920c64988830972f2e5c0324d03941a340c6784d09825e120a683c2ab0601341639f8a189a07022404387a70e2e340650a8cff93de20a45014cfd81620b5267dca0719f333c4506484d909a013a67bc7910f4533d604480870f4d33ce3378089010e1cec50887a70ede1b3c3568a0a99e31cec5084cef8b2e171c2e989fb13be33b62928ceb816a15425c8c70706962782417c82f172133a622b857299cf02d416a4c638a7e318a2f6c7bd082a336c2f687e899cb08f412085e30bbe049c09584b709662e2a1ddc40909ba11221dcc3bb00ba0ee2671c5390bf1338604f80f699bf07dc11b4cdd89c21a8266dcbc10999329e2388ca699b313942214cd795a6171c57c4cd589ca1122660ccc119a629243738ad499a71bc43728a5299a31dcc3d24ccf806e00ec2ca89b6999b02243d34ccb95c21bb45984cc199822caa664ca1110262872663c6cf004e00a44b186e30dda25ec4bb8cc58cfe1a92661c33f007e042a660cadb0dda296265fccbd15ae1bb452a4cbd8daa1b5c5244cbb8a7e17fc2fb8595013a188c09f4bab8c462eaa65cc7750a361e9265bc4670d8932d63db85689917322c4484c558b8a3152659c76f0f392f465e887c299631bfc3634caf838632b634286a299571edc3514ca983de0c72461c9171185329e3b886c4994b19fc3504ca383fa0c72650c4390d41327e0e486a2993b) (q (ReplayFast.packedGroup 6 0x163234bc089010e1e9c3848696986719fc0e786fb0d492f4646c8c3305a9234e5e888d29b0f24a43e14d8581ba0cbc6a083cf1a060c026c1c011002a15226c0cb8711a127ae18082ab0566279462589ea96f70c045bd82fe90b7216c0324d7f8dea1a8264ac9ff00a201543158a03021e33fc50a85c313f614b431a8d570b8627ec2e689f30b2e1fec64a8cf69afb1bdc2ab8a06992b1d5404480870ede35d450584570ae6238c48b890b192a1ab26abcd571439342e33f8a0d1a16281a47bc8f911ed35ee009813d108535e63dc87309aef0f743fe4d758ede1da450586751419043e08781139a662862087c10f022601ac033861d0cad34ce501882313dd2f163da8215178a2462087c10f143a34cc50c8809140535ce3aa87a29ae319b44c74d6f857e0e2a6b6c0c7024535ae1ab81209a67044c03580670c3a196a087c10f1a6535a63ab8d678cea1ab26b2c2ab05a533de67b8a109ac70f043fe4d5f8152357a6b0c94d05a5241644d890505fe2116357836787821d543fe42eb86c6031c1b3410f80a20154324862f1a6e28340898a030a6e01a4033805313de20a450a85c30f961f1c36787150e2e1bf438489e11416281c33a8d5d0eaa1fe43f582eb13ca0edc0dd810f108a241435786ad03ca11344f38591058a03cc3de8141072206ac12b410f911e23ec34c810f1abf106c2b442eb80aa251c16e82eb0f7a15a420684449abb022404387a29ab72e443de483f941601ac4c9844d08ea1ac4209890b0f7a20fc15488a105fd044e02a80510226356c324862a9ab728746acca031aaf205c4f74d5583761a62679ca1d0112021c4078a150f4e0224043806b00d233ca6a9c089010e1e826a8c7090f4d353e37b878e9a9b2fd44684d478b8e1f326a2c0b505ad350e3368d3f83ca1aba68cc2ab016a279c1ab89de99df079463dc7b5189b1abc484cc4d1235227e495889e91bb24ac484484183760b4c6158bf08ddf1a1c398447981de0482089c06b00ce1974033806b0cae17a450186ef1a8618cc089869713ee27ec50185990a4a1804042808300ce264c0288947108211e400882c1058e033c4f289e701fe04644ef8d3f0bad11e63e487b913f6166429286011326251c23c8a070aae23743bc8a0b1a9627cc24a85d3093a10644ef8d47002d23763dc806900a61ff439c838104a911e636787b913f601ac4c98053128e1bdc3878709141611e44f98a1108ae144c2b988dd108a22fc241841b0832005c1618bb290831ee44fb89fb1406166403489930f8a21042e9888706ae0d7c4f98cef1a32080463d86a3140d31ee2928d4b0852282c2a786c911a2113463d4d1993e61ee44fd89f700d6264c00a81a508e61a8c3648a071a96282a677c053128e067c0e94841864627dc4fd8a030b3214944ef85d71082279415e82bf13ce27ac4f78d411a063462420c3230552149467780b511a22364422884111ba225c6a082d513ce0b146a24d478a4a0b0c16489e513ce34fe69f8cee9a07239447c88a28227350c033806b0cae17ac37786330c02044a5c8c01100261a42172c8df1266246a089c7bd13f627dc033899313de33fc50a8b91176219fc5f18a0705ca340c05385570f92044c4ef80fd016a0d444f245578d9e155a5c8c66b13ee27ec50185990a4a264c4a38a0b17221a0c34280171a8e27cc2eb84570ae623744718845107e23444858d270152029c08980e70f92279c36787110d6207944f04d478112021c38787a71a992e4650589f713f616645038d4b13e62e446a34d4d905628426a5c52508ae10a42b98b990a9d351e04480831a8e104c20684a89a8f0224041806b132601544a3847b089212a2639c6cf0da21b5c3e48a1113c234dc1af835b1a06277c05a89e497c7264c4a3868917c52e7e15e883d8cfe1ef2377cd010f961bbc4fd89f70c661804042808300a2251c1918b9f13ca20f44ef811b06ae0d7c05480cf13ce278400982ab0f8e27dc4fd8089010601ac4c98055128e31cc503844903760b5c44b884111b2349c2cd89f30e0611ec2534c738a4a1c3c37b89f31416166c22b8c2598e6349a41ecb9f13ca0c8c292859f016a349c46888d311ae211441e883f11ba221447f8d4113ce0d544f789e10f8e15cc3678c2514161c0c37b86fd13e6281c508803f037631da612c6cf089a0224041845713e61c3c2538a07083606ec6124b9f86461494611835d06b6279c4ef89e113de03742cf857711ba238c422883f1106234448587c7173e27cc01f8d471a0a281a6a3c6cf0dee1c245058a1103ca348e14c8216973f1b3c04480830e1e1c0c5038a0b0cda07942a786b1083611342534b9190561c5450846ef81a627dc4fd85250c6618040448087010a020c5c889e5173e28542ce85771a96237405480b5108a277c46889270246153c191841b0f861b3c25789f30dde1b7c5088a0b0f4a27bc3b78d22973f27dc30086331722279406989fb0a4a351c4ef859f016a2e7a6a3c9e5010a020c02889471a8e039c1ab80cf0245351e06989f713f6149404480850106019c4c98055128e279c07f82ab0022004c04a809d013e048c191835f13c227bc6a388a3108223942bb857d0b3611344f984ad0e1e11242534d4780d2014c181830103ca0f041e783c3141628744f587fd07221de412b4b91810a020c03389931a9a2e4450a8c2301fa) (ReplayFast.packedGroup 6 0x1fa43d3815f04d60eda072c39300a21fec3fe86510ca6281c3e487c70b2e170c2e585c701ca0d544f5c3e705021e7a072c32305a20d8417d83e313d601e415689ab135e26fc4cd89b3132e00fc0c480b50216039416a4a0780a21ff43fd86510ca60e4c36786fd0e121c5438b89f3140e0bec1f189eb00f20ab401b803b138e26ac4d789c3133619b4505c3391082315c4d94a0787ce0a043d149fb855a0aac53f49f78a6e170c2b349f38a3e138c3f440518ada01443f449ef93d6264c01b80390226268a4c9c07917ae264a4f5c9a714fe01e44f0c3e51327194c3ff494393a601e2489c17b0b2923fe67b859491ab004c00a8c94916f19b43378b3285cb344c1728d4090af24bc42b489b8812133a448cb130b9a2b4241fc7b505ca15ca360c92f122517b60298d008aaf0ab416943158a9e30e434c411387ba0c82029c05313dd043e5e582fe80f71b4421484831862153a029c053142220ac50140538bda044c30e89f700a6282c0288d51140e043c69b807b18e6250a087c5ed022618744fb8d51140e0144501859900a6282c3008a1d19ea18f438a8d4b13e501ee2f681130c3a27dc6a88a0700a2149450185990c021f1c367871513e610a45db8ccc80cf24dc5c2405380a6043c02a8a0300ce33d4664406b84a61cda034c92b11a9019e37e8053021e280c66480558ef21fea029ca0d00a61bdc37e8cf1140d014e3e380551a16014a02ac0530cfe281c2ab805080a701446be8053141a33d4508873d1431014e0288d7d19ea01442f68d7d19f2281c3e48323128e264c029835106ba279c02a86a505be07245ce87bc80ab277c02880dd0ada17b430e85d713ee14942cb806900d6180420d848f0a9e1b14468878d126e36a444d89ea80a701446be8cf9140e1f242cb89e50fd60c8c02885ed0c3a27dc292860107261a84351841b035e153c46c88f9112e0b6c68c82d280a317b40878067128e264c4fd853f19fe2854089883f0b961b042ca80510f7a338418a8d9f00a6282c36486fd1b39014e2f681130c3a27dc4fd8cff142a20fc2e589df0a7e01443de8993021e1b042ca806719c20af44f280b5128e367c50686010cea014c503807b00a9014e4c9894700ce043c2f689fb022633fc50a853f00a21ef43608595107e172c6708c21058a32ec20482c7057a014c5d940558b8e27cc2cb8d0d0daa22dc34c405193f6043c67f8a150bda14fc3608595107e171c4f985cb13be165c089861d13ee019c0288947132601ac02a86010cd61ee44488a0b11fe36b45c780f7019a1a0c20b8a0713c232ea47fc10f0bda27ec29f811319fe285436085951122282c3dc866b01a620fc2e389f30b96277c2cb861d13ee251c4c98601171a1a04079809d012a281c4f385ff1a1a1b546d5872911fe2fc40d78ba313ca0aac05a8329060236042aa4ba3821e33fc50a883f1406022404382f50f8a1e9c6c948ff91f623fc49b89171136235c2a787b306020cbc4f74b8f8a7e16544488a0b0f7219ac2e389f30b96277c2cb89f700ce01444a3899300d601546d684cf01ee033465d8daf140e278668686d500f61a6447f891711ae155405a89e506a20eb4179489180d601545f186871b591b064fd8cff142a20fc2e3899300d6224420984750d821a1c33f8cfa912311342f689fb0a7e043c4a389930f7a27844f38d530bfe36941c1838717460afc6d3846f080e27945058b8f13f633fc50a883f0b96277c19485ed022618744fb80b50a7e1ef415485c713e6280c5068cf3143a1d7c33a8a110db61ab4483893311220b5c39d81af0d4e281a6a9c5ed13f614fc67f8a15107e171c501806900a6251c4c9806b00aa103c26784750d82354c2e3899300d6103c23a8055099e1de4664486d925621b24f0cda113c2308241fc10f0bda27ec67f8a15107e280a4f0c40f0bfd20fe6ab87c70d9e1f2c191853f0b1a163c3ff87fb07820c3c35d89e7141627bc4158a110e2e1c546ba89e103ca20fa6aac66d0dae35526d8c6750ebe34fa452c8b91149366634086a09aa71ef43988733099606a46cc46c18bda14fc087806900a6251c4c9806b00aa11bc36087bd174636942ff84cf0ece1ccc0d482548d831ae43608d529b5f251c4c9801718422f526d6c013013a210a6d5cda9143a0f3c4f74da98782369e08787fe9b4b019c0288da3814604fa610c947132630826d0c06700a20b14164813e9b3f14fc2ca80f3058a0b1c65d84cb002d3676034806b0f7a0c5418986cd0ffe1e326cdc01308de03dc2ca4d97857a1ef26cac2c50f79356622b8d3d8ae61ab4697cbc911c533de23a8013002a104c64ac2cf0f7924161d683e68bdb34046ca8a030bda281c64a810f00a601446ac8a1d0ffe1f2c3e387fb06461b3c67b876f1aea1c5c50589e10fd60e4c69e83b713ca0f740dd89e7055607941698d2f1209365602880550c5d17b602880550bda18ba6c8c2bf10ed357637b86c68bdb365450a85ed140635746c84d958bda043c6a88a031b271fec66446978a26120a2f6cc95021e01a403586971b2a364c50a8d970bda30643c74d99974609522f6c05300a201ac3f587ff1a7a0edc1bb83750bda1cda6cbc06900d630643c54d9580d201ac340867f0f15364e34b8a031b2320945084d8f85de1faa6c6c2c30f79362e3858b649aa302240438d508d2f1a5c5014d898a6e)))) (q (q (ReplayFast.packedGroup 6 0x2fa63478be899cb1f8467248418dda2102052c0a3014933860078d9a99b3151c6bd4931867624c2641c675190531d61af8cf4970b0b1c5c24beb857e31d214dc03b17d5038e01780e280ff01fc14d40bb803a02ea0f5c03103d51176019845c885f0084217442d804210b25f3c68b17cd010600d80408a2f020428b451581021452021c01b008502e600e80b899ab1c3c6a34c9b8076326a290c02919b1147e0148cd488f700dc6704477807611ea239c03b08e511d601d8476888f00ec23a42a78052111a025c03500950226044851e8547022429040cb804a032a066c0250199033e01280ce810f021c151418d810e0a9a042c0850319011e01a8046831f02140c74049806a01225f2c03b17c903de01b80f681f300dc07c40fd806e03f207dc03701f5081601c8204840300e410040ff806e03fa221c0290885034601280d0854b021c15241db804e076a0c5c0850315081e01c8206840700e4101444980521122222c0290889112e014844a83b3009c0ec41d5804e07520ebc02703ad074e01381d29137137444d43bb80520eea6bec7110f9935d60af86311acf01841df4d5b899217da607c4c90e6d246e499891b181d355e26487309aa71e7c27e87a68ef71324343877b0e613546264850a9a6f0ca45d44d1d95ea20245734d1983ba113436448939256224a689c1790715215e125838880cb215c0324d0d8c661ffa685c4571acd09ee13d827905fd333666686a89a0b18145724bb5976a2ba2680c2ab01ba0ca41818d030af533fe39e8af290932124418c83100053046608838899f71ecc6a04cf98e361f2267ac71b19e9123e24786a099ef03745154cf58ba61f32679c265071133c61298388999f11842c84ccd835e0b4a664c649100532f629f87bc99771cec5764c798e221f22639c73d15d9313638d8d4698631c6c3e64bef8a5a2b925ebc43d0d412ede1428732814b02946ad4bb58e8e2bba5c7c1f706312e160fe832087d705ec0bf8bec87d30fac03983e896df1a2c68e49f381ba16a42bc49ef8c4e1894031422b845a08ac257495580be01841db49178b3234ea485c2f505e2056c06640e580521a92026c0e5009a00dc01c806d00de267c602890b120b24143f5490b93de01344e38037007203944cf8c05134601444cd81e5171a26bc37187fd0eaa1da44e586750d5e242c48b88a10fd60eb44d589a711ff0cb4087c2b307860bfa028c717189d01365f18051009a043c140877700a22f8c5c689f30f45236648d87b4821f01445f18bd7078203944f78b8d00f2194c1f2817b0ff632643aa89f3021e150423a85930b9623644aa88ff0d9e1c2455f8a8d164e2ca45538a3314a60d1415981e5140f19d45e648ff81ca255402888fe92ab1edc38b87c906b6254c5388b6f1213070c35148d997c6014403c817b0ca62e344f7810f0a8211d42c985970a462fb464c83e517ae236407288b712121c5c3e4835b14ea299c5318a6114da29bc53484290c06153c5da8d1292132f8c02880790ca632644f788b702f62e34087854108ea164c2e585970ff61d545f683e517ae0f0465f8909153e2adc5758a851456292c1a282b303ca2f32484c051171a27bc46c8be300f2194c3fd8c990fd20b8c65f8205116e1eec29187b70eaa1fac0af862b00b601845b78259035a06bc18a842915ae2b6454e8a49150607946268d1291ff1f241b087eb0f4e0ecc15142e38c021fa2087c6530ff61d540bd8bed19320f940288be317ae0f0446c89ef171a23fc2c785950b2e172c2268c9b08ea104c3de82a90fd60b8c16e8a110f921b3c38b89090fd218040874909957e28cc5298345140d043e45b8b85021e293c52b8a4b0d5a24245f7410f971e2edc4aa8ab7021e2a125dbcab51506043e1a2810e92ab10a401f8954971f288c513832d021d2e165758b0d15ae28d452a8527085200fc505c54f1862121a503ca8d164e2b545948a530cea1b8c087c1e5021e1ab246ccbe300a215b4324853f0ffe1fec64c8ccf0eee01e40bb817b0bf217fc2ca8621170903964f78be3171a01442b682d101ca192429f87ff0ff6333c5eb877700f20f940bd88fe81cb0b444f78b8d01ca2364505800d001e25044e187090f921f1c3f487eb0b86057c66c8a07075e18ac50884e303a608a43d34a0b97c601440268be300a22f5c5db49ef97c601443b78c4517fe1bf43fe86530b0a1b2c4c9c03918f103965f180510ed21fac3fe80e506ee2f5c39a800f19b523665f18b8d00a222dc46c85c30f8e1fac5db86cf0e2e0e4c62b89ef1416264a46cc8b717c62e3402887e90fd618041c98a0718ae27bc4c989c7135e26ec4e589b3171e10a429387170f8e165c2a788d917de23e44904c578eee30861ef87fc97c719445e94bb7971a281c3f54ba3804a00a42b44b9d8b5a149c6824b8d8b8e3212503c0e50eee1dd43b480510ada1fa450386490a7e18843ff8ccf00f205dc0bd85ff0b2a2e1620784ce940f1fa40af8a0700a203943ba877713de1da43b78393170a018402c826d171a003c4e389cb0cea2e3c4e1870914221f1c2ae8cd8971f32f45054b8d80f2194c3ff817b17da18aa505c037007626ac4d78a0b13352e163f4815f05a20eda50ec1bb142b10a418a4a118e121aa2506c3e50ffd281e02880e50eea0b4438b87c70b8e27cc50349ef85520ab415589ee940f) (q (ReplayFast.packedGroup 6 0x245273dc00d125d39e644b8871020d39de2ab8e1b03622e2a73ac4390ac939ce29f85cb1c4d14ae29580af0aa139c65e488529cdf19b4420442180ca10845bb4e6d8166042a695c6011a5539ae21484868843213421088309cd319cc33888309ccf18f47244667963e1d6458e45298a5214ac4184279912e21c461e889511862ee405a85b1007e10a413c8cc30cce122a020c84b03be010410a4e538ba6394a732c525160d398e56583c3153139865e88d269cbf172c6f94e5d8b9211a42c84e5b83fa11c4720427988521bb42a787af17e109ce13982790425108629484210a9d39662e38dec9caf1c243cf4e5596561d645944e538e1e1f1a728ca270b9637da727c5d31bd9393638487c89c971a3c12487329c9314942bb4e478a4a217a722c2ad0736390e05b82d49c83003c00580389c7f1a043534e3d807e122a71dc67f0dea1a8a71cc501113538de3b386c49c6b1bdc3504e1b855a386a719c2d70f5e153434c4e3198a2269a61bc0b5186e2442675cabf0dee2b02488c5b119d514d629a88348ea71d4c02789109c5f1cec52c4e2d837638a2379c6f315a938ae0c481089c5323f464786991abe0b5a713c0ef0b1d389629988d89c47078c0ef8b789c4314343d14e1f88361a8266eccdd01113876077831a9c370e640dbc1b705a5385670a8e1993de1fa270bcb3d0a262b6270ac6810fd609b413386a70e661cdc21c850319b5384e3f58bc11c19339645588ed19ca0db2708c41b035e3312707c6810fd21fac35084e51c1b057c3154e0b840238260cd86a29c0f381c573859b15a5381e2cc85a1159938160d786a29c0719d46ac4e018e121a8a6ffc3d5060137f628384729bf714343aa879c9bf319fc37b86c49bef1f2c1ab8a269beb17446f9c3570f9537c60958b8a9bdf144c2444ded8e061f1a0b1c8e90bc6058c2ef4deb96322bec31a8b0a93ff27fc007800b001a23ba217c42f000622ea6f4c8a505fd21e615688d888bb1cec5a341638ae615dc22e816311b204b4157883510f123261ab87c888bb19b4339845c917b1f743f18b1689df2f0420c84e50fd1117601984ef08ba000c45e44b9897220d44644de794da18d45354de595ce2b9431a8ae2868f37941a3833d14813796523834114c9269e1ca89a69bc71f743ed8aa29bc337846f18b090c862be26f1c6390c7a2bda6f0cb25160e18d458b4ddf85660bfa6eec2450e69376e3288653001d37666e184130b21375e48c873f1249375606e857a9ba72a4439f8a8c9ba305e40a04dcf85120a340d64dcd83f61b326e5c2530e65372628087309b8f1bfc3624dc58fae1f4c5554dc3807600dc2c84dc182fa03f26dfc5a91a8136f628284769b771f543e98b0e9a4319d469043c987920f545404db982f204fa6dbcb430e7e2cc26cfcd9f167a1cfc59540e5804e03926dac513007e12226b8cb3114be2cec6b88a989b67009c01282f49b5f1a3c32cc2c10f79195632c80750ca936b6038806d0cb936ae3eb87d1156536a629d868d0f79276e0be80f88f5b1eac3d685771a060c0a2d5c5ab13b5369e0be80fe97bf1a24362408397be2c72025c083009536966d08a43065e287a6d0c345065a288a6cfc73d0e8e2ca267ac005000e0b3a2d5ccf515f216ac51841a9802a06a426687389b3b18bc2b24d9b8ad205742b24d93858614f43de4d7b81e60c6a6a5c7d50fae2a8a6a3c2630e6533d62d185bd1459338649985a3131126ce00882c31365276e5908b030b4a28ea4ebca6f14d6168c53c49d380be04fa4e7c027004a0be24e5c03b00721b322b8c8d90d6215c418149c7952a24bc0d18318933706744cd49c394420d5c53049bf83762fea4ddc6d114a926de2f487309367030c4d7c2f505e609b40ea49ab8e061f324d3c2ad0672268e0dd82d2933f1c3c3e6499b84ca074a4cbc54119c126462cd8d4a802f260400b498992d6266a4b7c967132d25064af8990927b255c49e4937931224da499c973126524be4c2892e92572634495492592fa2492491c963124524864a98920923f252c48f491d92f6247248cc977123124564a7891491f3256c47c48ef92de23ba03cc94700f123ae4a288ea806b008c01a402b927e00aa458c0191161012e011804a808f008c023404980460122020c07d0081010e03e8042808300b40204043805a010a03cc94100f1003e0078078801b003403c400b801601e200bc9cf002d266e4db8016932f26cc00b49919356005a49ec9a3002d24de4eb8016926726fc00b492f93a6005a495c9db002d24964e58016924726bc00b4921933e005a48fc997002d24764e380169233270c00b49159336005a47cc9a7002d23be4dd801691d7264400b406f80de005a036c06d002d00ee01d8016807300e400b4035806a005a015c02b002d22c649e801680e301c400b4037806e005a027c8b1009d000e45880029073245441c4837922a20da41ac9251069212e492884a90cb24bc432485f9256217a46cc93311b123a649988ea915324cc4544855926e215245cc93711d1066645c8198915b22e44564873917221ca049c8f90125239647c88ee90ff23e447247b592461ed243ec9210f69217e48e87b490ab24643da4853923e1ed20ccc87f033105b643e816c8127217c049404f90aa013a428c851009d20e6429804e800720e40014837906e000a41ac8350005) (ReplayFast.packedGroup 6 0x247a28937128e1eec02b805b1eb21ff428480530f0a01e4327817d0c562e8c2e684731eae1aec3e486bd063d1aee3dc83090f8a1b22029c005000e00247a289371eb21ff43aa896b1e92251c4b98b5105521eec02b805b123a014c327817d11de18ac2968ba30b9a165c2e88963123e33a447388a51702255c67a86bb01ba0c8c1ad830303ca24525c0c59712c633a44718bc908ae3c7c3e4831f0d9e2e0278fc96308ae165c3dc8009000e00141aa87c5122a039466389770cda34f2029c96b00120014003891d1e923d1449b89471b7a3d643fe850912b625cc5a882a90052008c02d80790cae1ddc3c0828d0c3a0a8c4be89670fc219d4292859900a6236441f88df08ae392449180d30952129c3e2831e80a7256c15480590012001c002895719ea0b740298f1f123e0c8c4af83c31e5d3d664b58f49000a001c0048f45126e251c4b98b51055201641e087f902fe3d6448e8f5b00f2195c1f1861d12ae33d416e896700a63c7c2cc891f06463cba7adc95f02fe1fe41e0895b0c020aa43dd87b9128a24fc02b8009000e006402d800500ee19346e483e711de18ac4be82bd0a5a1f8c5d185cd1242165c4b1839519d223846724f5982fe1ee47ac80770a0a0f9c188c3110d993d663dc800900f20a2c36386cd0e0611ca4a3c7fb0ffe0a3c7ac89470f0601e41f28f56928f3d644ad895f0ff625cc5a882a90f76015c004800700b6001448e894711de18ac29687e3174617342cb896308ae20ac4c0876912fa19d441f4f598ffe0dd43f54b518f76002400380050c6618f431a898d11de1fec3ff828f128e0f841c18f5900f1251e3fd87ff051e1eec4a3805900ae016c7ab83e500f22d447acc5030bfd3d5e16e87ea9eab358c1804f538d62036c7114f5182ee17fa7a7c82312813d3638b8f4b8e8e005a7a4c005000e00243f48f47926e3d164b9882312bd3d0e0048007000a1bf438b8715123a245473789629e8310ac2118b8a9e7f1ee4004805b004e3ae279ec0170e8e25da79dc6cf0a4a0024003800500d2238446e854f085225dc37b8711123a245422b8ce903ca18cc69886b29e73207c00b4f378b3214946a08b9912213cd640b895e9c07380c4be4f338cea34f2790c5010bf90b7602b8009000e001467a82dd1e421aec48f4f318c561fa2796c7bb0b862e8a35dc95b12ae0aa40048007000a1f2c2cb895f07860cbc35d86331e5e262479689729e5f0024003800501ba0c04451887f1a823924296896f1a1e23ba796c009000e0014795c04d1e5320ac00b46bb92ae257c4ad83c30f921f2c15487bb0012001c00287fb0ffe0a3c1f3897300ea05ec76b89890b8e165435d84469daf1fec3aa832f0d9e0024003800501ba0c044508bc9105626046228c990e2a247476b897c9e4f05c43ff4f218f96009401180051e42172c6d381191e4b05cc0c5405386ba3c7c1da83ad0c42014c0318005004600946d9895f12e60af43e585cb102e26347908da70c9e3c8e0c581189e431fec3ff828f07ce05ec0b881189e3f273c3f6805317553c760f286770606037c41a4f1b818e0bca78cc5791e2f34bc358412f825e12221fac1e501ba115c371803f13e6238c4738c6710e6229410b810907ea0c1278ac3b3076a018a5f9c7eb0fd20ecc1da8bf2982f1fac3f486a302be305a70cc3af1c313c4e1808f11914a1ed2787c5270c062442786c5250b3e3b32785c5250b3e02d45e885529e130c045ddcbbb11393c1e1c5826707213c161808277079a0192781c3dd07113c061bd87e315493bfe3eb8efd86f62a92501ca03001a002c4994b89836a2e2277dc56d0d62077418c831d07ca03e271bc6871c6d3be61a8831882d700cc427816a9def0e743058ef585aa30d42a84ef38ca21e0c4014ef182ea03da279c6890d1624920b5c4f302d62dda13bc30104ee0c0a227c52f089e15e2777c1f706aa08d2776c0ab05620b52636c5670ad2057c6364b958cea2e52775c00d001e00da774c70b18513b9e0d78bfa9dcb16442828c9a9cf330ac73f4d7f888235fa4a4c5270bc5136626c86988003007400d8001183a39e44a44ee382123b8643988e69dbf30f443e4ce78676339a76ec52514953b6e248840708893b6639d8afe9daf342c4b14ed5986a154a769c42509053b46019802f0af13a1e33f8e869d9f269c5854ecd816a154a765c6ad0f5e15ca3a6c74d10993a2e1638e8a9d9307946ef4ec788123b1626e84449d873a242b54c0b8df2302a760c84b10a13ace759848281c702340714ebf8ba6267a75ec74716313aee26e85fc9d731a8c353870f08853ade19f8ce69d6b14bc2b94eb397fa22fa758c747164d3abe08f812102aa062a756c5cb0f993aae29285729357174c4d54d6b81de172c6b54ea985920b1c4a04b7f8b8e2dfa753cdb90bf93a4674885f69d4b1a9c751c99b0e6d3a5e2a382c90f79181e3038e969d432cfc3378b2c9d3f1cec59f4e9d858e3a6e34787bc9d330b1c5ea4e97824e178a74ac03f090d3a4e0bc80a69d2305e42fe4e8f83fe1b32746c4b10e613a2e0fc83189d13053c04b80ca9bdf00cc0168def13593a1e37c82fc99fb0ab41cd8cfc9d0b0db4741c23b0e65114e2878453091137fe1598dfe9d03136c04449e593ca002c007800d124134163088d0489e314dc2b4440589e210145bc4e7f8cda1b5c34c4e7d801a))) (q (ReplayFast.packedGroup 6 0x14c0b5894b00ae062c7d48fad0f7a00a40128023023615a40698967000a00240038fa90c9223bc4b98f610cd6194403c80571ba2255c168895f00a6016478988f907be0e2c7d583be9e270aac19283c30fc63c4a7d7c25107213eb601280230afe162408d4fab905620a44c0804d13093ea64b9895f10561fec07289809f4f208c49b4f5f8f063d7a6f4c7b503ca37a27d2c28f07dd3e8e14480789f4309441ef839081c30aac19283cd01c20c02721c3a11c853e7e1e087fe9f3b05bc07f4f9b8e0a1f320b5c16b12e53e661df838a9f2f1f7c7cac67510f93e4e6818d4082d70024003800502d63e46497882912bd05ae4af8005000e00240b58f2b926e208c4b9416b92e6257c0048007000a05ac4c481831e5626320b5c95f12e6255c155832500a6016402b8009000e00142b685a501ba05ac4b78f7d11de14b431a8d850aee263447388a506020f041e187ff0ffa23e42848dd10cae0e4403982570ed23ca20b5c95701ba16944af818905560c944a28019016a1494082886b10d230bc6478b8717fa33b416a830104ee39242bc860f0c260e7c0b54f8f8e2e0d825e8c0b50b3e2f446764f8d8f961f1c388836084f302d413c4f8b8b6225ca7c4c7151e953e1e0838d1506053e160f28d0188ae34027c1c7150f9d3b560dd86ed1da93e0610086cc87af0f5c06c83009eff1c343544f7d8052009430e8f7b8a7215aa5d1c5371745101606a84049ef319b441f4bcd8cea2f327bbc805125d3dd645283029e5f16947974f738d9625ea7b8c73d002d3da62938f689edf33a448e4f6d81c215da7b5c64f0ffd3da605a8ef69ec3002400380050a4e14947b04bcd83ca2f340298323064e36cc4a94f678eae3d9633a8cee9ec7167469344d789aa135c69d4f61931219244774f5f8f0a01e27aec7e9126d05a6427816916ed3d5e12887329e5b0f3c17f40538012001c00280531e4f24bc6b9c95f139f20a44b945559e4a3c9c0c542dd905224ba072c7770eea01e2029c0530aaa254c15f82bd12b6255c16e80e507820f544c687fd0ffe1ddc3ba865300f1039616e80e50aaa254c15e8957057e256c0298f2d12ce002400380050f921f2c5c680510d9e1c2437e85970b96258c48a8977123a247c1998d7285bb00240038005128215544a982bd01ca273c15f805700b20ef416e898d0012001c0028815002d03960048007000a257c4b98f2900a63d5c2e389631e5a259c3dc87c501ca25dc2148009000e00142aa895306b624541ae891f007e25cc6638597057a255c15f895b12be0f0c191805900b6085c4bd8ca701123d743d286c704fe021a7aec76f1e793d6e3628f598d921dcc1004f578aaa254c15e8957057e256c4af83c30012001c002835b122a0d7448f832300a63cb44b387c70d9e25cc2d88f4313022e3438486fd12c625dc48e8d73807e10a410bc66d03ca377c4508c6711862f2410b848b0d5e0a4c2868d729e8725cc79fc82b12bd09e60dd827905ad15564b98009000a001c4af8f2900a6002400280070aaa24dc4af8973009a3cf640b898c9dab10a45f882d70f5e3b5279dc009000e001437e8717123a355448a4f238b96310e1af87ca929f22646b045558012001c0028f3b00a63cb44b38c4312ee253c2aa82a90012001c0028f431e95310e0298f2d1e7d253e4c583230aaa014c0048007000a172c48f833f1e46253a2aacc4300a6304c3dc80e512ee014c796896712c610a479e8895112e2ee461e8f571eb2253c7ad87cd0b2e15527adc0531e5a259c0048007000a0d7c48f85b50aab155430889729eb31ee4072897700a63cb44b38963085200240038005041206ec6638e7f0d321d1c39f897b0f5e260449285530ece165c39986c70f9a0a1418482009eaf014c7968967016a252c7a4c5cb0f8d3d16338867317153cf63dc80e512ee014c79689670552002400380051e7a02d44a585cb0f9a0d7c4af89150746268a79ec2a90012001c00282d51e770e8c4a04f359dc2041a791cc790e2e3cf278fc4571ad134d6292859f016a34d46a04b818b3e36125a8c123023e05bc0c5405380a6251e4c681839e6a25ca029c96b12e6001400380091e8a24dc5a88f490c021ee402b80250046016c4a38053057e0b1449089571b4e060c5c089670c563cdc326864f129601e41ef8f250ffa046c3c287c50ba624740728963132225da5c0c183064625ac02982c512ae3d24002800700123d1449b894712e62d4415487bb0f7218745d185cd0ba223bc2cb87c512c6247c29680e501ba35044bb88e7114a0c0c18081dd07821ff43aa850908e61b2448e84570cda1b5469e418392d6014c16289571e92001400380091e8a24dc4a38da7057e24844b98b5105521f243e586cf0b2e060c48e8b810c3a17342e888ef12c6247c296845719d20ca406e8d0111ce0794452894f060231e41e089770ffa19b467ac7551a792e061628957000e001400482bf124218044b98057004a008c02d89670c563cdc3278f231295060e002800700123d1449b87cb0b2e1f244b58f49128e014c1628da712ae0afc490897316a21804154802500461bdc37e87030e0a25dc00b8963122a144c5c089670bae3cec08c88f5030619a25c0c3270b2e002400380050c3a1744477891f0a5a03746a088e7114a1cec180892507821aee3bc87fc80a725ac7a48005000e) (q (ReplayFast.packedGroup 6 0x1aba011c1b903662e2a00cc005007200dc15482ab055a24f408988f8801306d415782d6800f037408240058012001c00289411ec20024003800512e6006479d892e803325cc0118019004a0164013870312be20ac4c0876f0ffa01e41f180871971008e0048007000a25cc7c889730012001c002802300523cfc00b4029803200944b3856d0306014c0048007000a1c543b480e50f8e1a441f285cd0f7a1ffc327854880473d0c2768019004a259c2b6805900ae00a4011800900b61fec3fe8dbd00f20f7427d864d076e129c3f685cd0c5500967a18967004a060c4bb801900a60024003800512c6252c4b78f7d11de14b44af89cf130a37d42768973124218d440b898d1e4e247433684570daa33a469e88df11c61d546478bc90ffa3bec1ee835512b6269c48a4f2792be25cc4158981102e263402d8c451e4e13ec0444f2792be273c4c28973102e263441589810032016437e80270ede1ff43d283e3010d252e4b18009000e00144a58f269e7720a44a0494b830625dc21489670a4a009400c8009000e001427689211e8e252c46486cf12e63cfc4c08f3b0dfa23ec480891d17fa231422b8ce90cc6120a7a3c007000a00242768921030625dc21489670a4a009405a85531e8e245419f8c3a9e8f23445fa8019030625dc4b38009000e00140138355123a1f2433684570daa1c5c3568795002d3d0e0048007000a3d1a5d1c0b51875259e0048007000a25cc4b38f4f126d259e0028009000e26244b9895f102e3eac4c640258012001c0028f27004a252c2cb8df3003100960128f8b12cd25ae38b87c6804b165c0048007000a2e8c670896b130a165c00c89730b4a252c1ab80249e7b1a1c3be8f569e6305d407c4c3b8dda10a461d8e02837b0e7c0de82da9e5f115c795c52d0c6a15ca789c4470b293bbe14b81b904253b5e36b845708523a5276ac0f506412ede101828d176d380e0dd8ed50f622fc2338c41f0ce21a6203cc079003137460c48104804b015c012802316a136ce3bf87fa9ae714b431a8576998f19bc5f840278032008c0138bcd8e0a3bba4bec5250af125ee2fb85090e61255e3bf864d1005254e14082a4927f24dc40e894083070024003800503063c9a03cc3e307ca01e20c1c009000e001449f8182928f0a2c101493f8052009c50848b5851a080a276c01900a60094013835105e900660048007000a0064793421189da145a00cc009000e001400c81839e86005a00cc94700a6257c4ab80590012001c002801907820f0c47c87fd18ae1ffc072876904ae05e41c8401980120014003895f0032331c4c4401992e6002400280071ae624744ab801912a6014c012802705ea0d6c48a81e503060d7448f80dd060a25ec44f88b5114621c417b8393127e165c4af818907f604244118211126e3cbc3198c990ff625f43aa8bcc92f7002400280070032254c4af897b12ad35ce4b989570306014c01280270032254c17a8d7312d60024002800706ba247c6d982f712be208c49b83ad188a256c31982b31e5d36ce1e08c609ae70024002800712be331e0268f2a927f00644a9895f12ae00240038005127e25ee15988f91e56014c0128027075a0bda49fc01912a6257c4ab8053004a00240038005004e24fc1e188f912e60bdc1d68fa6928b1f4c48d493f92be002400380051e560024002800700a60094013801912a6060c17a8d73130a0d7448f895f12ae25cc40b882b131a260402687c712d63b5c3198f2e8aab167c6a041e191b219ac3de41838032254c02983231b6505ae38487c68033257c4b98f3d030625ac4b9816b1296257c01280230012001c0028f1311f237442aa8019114621fc49f896703c214942cc83df07c201e407f811b0232174c1af87c512c608044a287fb0c6614146748f72928b0024003800501ca3ca249fcdd102d6252c2e88fb083c3078416880050012001c78988f900a6016402b87ff1e6205e47cc41e18032228c43f80050012001c6e88555030625ac0b5894b004a008c07f811b0b2e17442e9896712c61ff43ff85251ebe18cc7b74019800a00240038f1311f237442aa818312d605ac4a589570556257c1928053004a008c0708fad023604642cb85d10ba61f141af896712c624546638fb312f624dc1d180190ffa1ffc1c583890a1205e47d140198556251449f80290032009c0f0497b80ae016c70187ed07820f7c1f0862b05fe01e432681e50ff61e0c4bd4fb385a2001400480071e2623e46e88555004a05ac4a580231f5a046408d85d306be245466389630ba2259c3e2859712ae257c0c1896b01c20aac1928945127e016402b80290032009c1c983bf1c0607861e083df07c20c0417f807901be07940f084e912f62ddc66289771cd22102701c9670a4a002400380050ffa1ffc3aa85090c663cc47af8079123a1e047014f3180ae016c3278f309f5b00140c18fac8aab015c2aa41b7873e06da7d8c18302d6252c02b8025004600142aa811b1f5b03fc6d3817b0ffd3c4e4af89730012001c0028fa705a2016402b836b076e1faa6e8c95f12e60024003800505b9060e4b9816b1296257c0048007000a3c4c0b5894b1ba203b402b80250046046c792817103061ffc4c644f18b8a13c27d4c7010d8d37464af8dd11ec3263440b89729ba305ac4a580050012001c4b9895f1ba23c4e2e582dc9ba3) (ReplayFast.packedGroup 6 0xfc4590881f16890fc640c881d15890e9e04a80f684bf05fc689416788aa143c2444025864e079436b866d03761a6447d890317ea2e1c44588991f621ac417f8303004a084c16982d709ea059c12f83f1029201941d3504f8f721b245ef904d851a0802825c5a119d1412630d85fca08f1cdc398828904a9410e2f690430fd60eb43f490371bc62acc1d98aa5131a137c54d9041105640e2822c5ed001a002c00788f8a08717b43f4903706d622f43f187eb0766263455d84df20862c2281ec731207a1cd2821c82b162241063b4903f8e621cd43fe903d8d1e40ee1438254a0732ab43f18b10a06f17b4310898d0fd540d62f68bd7130140ce0f286e30d6140c622b85a91e3e34be697857a9d271ee43db817d1d2540be27f840f099940b60798320a057070c6e75029859a0b2c4905027802603e2812c7851005401e0ba9006a0471bd4363502187ca0f8c4f2501f8e7629c280ec73d14e90a7614e87a2a03719bc5b950198a4a149c535864914d91f9e214859b0a4a33a43f388dea02f132c23947e7985e1f9c2a7501594c60acc530501389be133a808caa703762912807c3250672290a806c17b07cd402e2ff85f702a604fa804c05d0c61401e04e813ea00b17b43ff8fe90ff5400e4118a648d2f1b9421485ad0d2d26162f6800b1309400658d8fff90462b025f9ca7717e629ca682cd0515ce182c5844b7b88462dea7fec7df1ad339c46b44ffb83e60c626e8c0b506763742042c18b010a0554022811e9ff3056c1df4ff786aa0e440d182029feb14942cc883f0f6a116c22c88a516f53fce14387329fe30f8c7f84db38ca236ca7f8c7810ff93ace2cc85250da2115c21485131d6633a27f7c28f0f15041619285990556037405a8189175234540824fed94ba2b7c63a8a3c97772eec5d44feb8bda0034007800b126d12b625584ad09c211227f4c17b17c93f9e14689669ecf208c5404ef795f63bdc58249678bda259a77bc73f0e8e2bfc3b48b0088bb11745974e038dba3d9a011c33f00450fd62d483f49af7149c77b4d35855634d23c4c2c91af51e1e2f6814f00c518b63c380770f1118a6314805f0c59058e296816284f31bb470140238dda09e200fc01f004500a600f802887eb0cb41fa4ef7855a3bda711c0311c45356636f8d589e9f1d5c7a74ed78b3e3b5a7b4c2ad1ed134d61948d3483531ee40d441b7867206da303c7e30c0d114e2d084529b9314246e4484f8f6e213a78fc6db1e3d37363458dcc80d71a3c03540578ef2015a781c2c51e053e9e27f8fa680b7067402d4ef1813a3bc2279c68709e53f962f6800d0016003c48e4fe38bda0034005800f1281117622e8b40996f32dc7f04f31813a3cc27f0c5ed0016003c006890a932717b44c94967801a259a7efc87311b53f76308891698271c3c6094fdb86a21f227ecc01103920b626b2c3251ac93f5e16587bc9fab14dc3de4fd38b021f1a10cc03f068a08627e8c8870bad3f3e20a84cc9f9b0b141ee83189f970af4077834f06393f2600880ca9f8f0af416c8f470022251a7e2cd830f793f0e05a832905a93f061e78c169f7f06941004fbd9eea243a7ddc5cf0acd309e29f8c269a5307bc18c488d878634a203fc88d00fd3ee6008819b05b13ede155830299631dbc6584fb58606322410a4d37855634da7d9c013019522062e68dec83d722040f54fb18cda1aba7d6c1db03593be615e8ef89ccf16647334fab833607527d3c40f088d3e8e2a187bc9f3318f42d28ba91a0637527c8c52d0c8633a27c5c3570f993df637b87c89ef3068c1c84f738a8a1ef27b7c3dd06352ef62a38bbc9ec3072417b4c778de200fc1a28c769ebf387c2a74f57899617da5b4c6fb16d13d4e20587bc9e9f1b6c33a8dd89e8f0bd404a82d88827104c2234f43882611da79fc13d071d35662d38d589e7714946ac4f278ba617340684f21881a1122699c13d0bf9286620684448bdb34cc50c85ed0fd13c5646c889d17512e6e0508b9a9df714e43de4eeb889a38da765c1230242025407f4ec996e21112762c0c70acd263e38b8c468f531ea44c74eb596e23b124a3c31d128e0c6a72dc0130199390615f82f107570ea41d580629c330b2c166893c8ec72fd45fe8e150ae615ec3b187af0a5e14c47a94e1597ea2ff47654ced8b3e33b26ecc5a91ab136f629b8dbc9b871a143534dbd8b86159229ac5470a8a24f2299c5330a6936b60fa86c69973345c54749e793ce0034005800f127931b629c8f2119c5276e05089da93bf277c006800f0016247a60dc2ab1ef1305e155832505fd2fce3ab8a74976729dc5d5ca65105629ba5c4cafd1d922a824f7c49d0a41273e17a809b05b10ffe1ff8eb4800b00145f949cb800a38624c6c0051e2926160028eea9303001460b4977800a31b24b9c0051cb5259e0028e4092c7001460d495f800a3852037c00500dd256e0028dac80db00140364037800a00da038c00500e100e60028038929700146e1403b800a00ea485c0051395213e0028dd889db00144f742d9800a242a139c005175509960028bb280c70014031426187260b620dcc15f02a60e3203cc0050f7601e20c1c4dd0999039613582a480f3170c6e1405b84ca095202cc66f0629015e34386cc80a70bcc17b835b03a900a621584231711009e3368023004a388c5bb821304c2213a012c1e304e6))))) (q (q (q (ReplayFast.packedGroup 6 0x34b616591270c5a14e46368379026a0e1400a85f709761114031871b1a5a44b289bcb2f13aa285c59c8a5d152e29ec012c2ab004944be5a48b010c7a2c7a896c077031a09ba890c68b0f7918b68938205002a4484342870f088618b426e864700d63f5c29187e90c661c3c37b86cf226e44bc2cb9139225a44ee5a78813164544b6367870f0dee44b489ccb0116922cd459e91350ebe3cca89bd12b15be2d1c5828b4116723d3c51e5135966a115c56d51338e762cca898c8b7165219d4593512ba25644b6403912ca25f01dc03a8df307dd44b640f8b24a2572d244058ac4a2531f443e98b42a24f1fa427a462da24a1a7c34282050596005422186bf09ba01ac2fd862d070a1af40d651258d0a0b2c65e5123960618f45905121877601ac88fc7e908b944765c98b18a22b2ba457691138e762bba76ccafb1db22c02113c73b146508161658077002a0f74326910f044e444c342870f0d3e1bdc38887bd040a14e40d68443070a13742fd51138c9a4454326910f2225446e410881f1579446688c911b14561694573511b8b32167c518511995f22b8c2d88a2ca21f2e8425d9070844f0b2c88c86851df6446434f86850c9a0f7416580771066089c3898205035a0e145d385fa844f1a7c34283dd0596005436784430e42137403585f70bf6148c29f838506f206b411382f12236443c1f88a95166e2b7459f8b4516060aac22b87d31ad1446e53d83f114f1407680e8a768d7f1a7c34282cb002a110c26e84e10bf6142c1c284750d7e06b288cd113222f193488ac539174e17da889c3bb222301ac22e44f589ea443e5a38b4b104a2c8a886c6111579442e2fb853908920a9c27084910a1511766cf845ca03f29dc80f8a74a21312642708442a20f01bc0368071101a39ea882c73d1fd5440e7a58918a203018c2618730a1ff115c2928483118a21f27abc1bb067208521e9c5451ead0f461e883d316ed43f63db867f0b22163c2828412a1f7078c3b086aea177003485d4d698cea35a287cc53918da226c2fe50f78f461e7413e82630e1a021a87aceb50e6143ce69d854f0a4e2bda878c2490e6d43be3bc8802a1db1ee417a50eb8cfe1b1436686fb040143a62a180f10b29439e33f86fb121130ce20d8c32a1cb073c37d86a2a1c71cec54950e1818e13c286fc67f0df61b1a6f8c1271be143761458200a1b3194c86c50db9ba62a5a86cc65112cd41ce33f9072a1af05e4162839104be099c12b50c79002426419090b312e507fe329865121ae07fc86387b9058e432c36650c783fe0c84863858b1b99435e164800b03fe40b286ac2c700d9434e3bb87fca1a31a0c35050cf87c60f9400740cb8ad2366c06550618e0e41826edced915f511ae007846b1bb541863c19060a19b0f94075831e9f531dbc7d44d7b816a2a6c6bd8ac8a19711bc01d509981ea4262863ced5064240b484c90a5218e00da76ac3e51da943261a9804b023542f673690bc96d319fc5b450c788de1b32862c2931c421222861c0f32149430640c8b48a16f42dc5a450bf8962177a85ec17f0a120a3c85dc00b001e24aa736c50902fe0a3c0064187830e39b285bd0b7168542e607985430b2942de39d8b30a16b26343f850b38ca603d41f28073170a1b0c6ed85950a8601b2858c73f164d42be3b788009ee33dc449250ad801e002c0068988a1230af41a69090a15720a47f150a9904a005a4b9c1ff12e61652108c4870422122a853c73b164d0a9611b823504d20a92852c68b0d1200da851c2d9019a428602e81d4a13f13e4239509d83920bd283ed07d15fd426e0ff83e3063142663c187851309425e02585d5023d376e6ed85410b294256292883e9da71cd439881ab04a9135e26b8ed29ab31d7c33a8d58a127315c3fe8775130942460fb831ca11f14e467185f7026a130c031508d8a8a151c48e508b910e31f42e9871ca1130d5c1aa8046a10f170c6c44857875e215a842c71b0b9a0d543e64337866e289c1988a22866f0d2419b8a80a1071f843ef8aa2a1031734642507f8fd61fa4312898ca0fb1cf4580425984ce096283dc3e3204941e64d3866d18c937f63638dfd0d91093e127800ca0ef2ae44148af8a0eb1e143fe496383fa07bc390455b8ab60ecc1da89628ab71eec17b855b0fdd41ce37c8cb6a0e31fbc837c3b1075e018a836c4b3172d258e3db8962a0d71edc39950698fd21fac1d784eca0cf115c41f5065a0ca1a343478914a0cb1cc439b82890ed639f27ddc0bf1f75418e8318a530dc22c9a831c6d30dd62952720cb210c062c4a2f6c5ed1c8100162f68004939717b44e5498d8bda26324c0c5ed130125de2f6897692e717b44b949638bda258a4afc5ed12bd00362f6800c801717b4005400f8bda003a6edc5ed1bb513b62f684ec84e717b4139429b8bda0a6a023c5ed008d01262f6804897cb17b45f240638bda018a830c4670d95417e2f689670016003c006803b0d9532c63b78cb10d8a119c4c9447986a611e282ec5ed0c3e186c031505b818e055c0ac8f1b0f76159a82cc1510281415e19d8eec9cf717b40078e7a928717b4326864f128541562f690550ca6194400550558bda194c328800d1bb624ba829c7fd1fce0c82828ca8b03ca2c6a1d5c5ed075539f62f6800f1cf93fa62f6831d0d923fa43634d138a0614fc2ff8c270bee143e0a9900689eb) (q (ReplayFast.packedGroup 6 0x1a6c10283690c6619343fc86490fd2226c4c991890d9a454c384870f23361ef42fe80a3029e36e402f81511d72433c16782f906ba460c8b3503195da2b8c5428acd15d628ac8188aeea33f2b0c8cec73d1589466e2a28547232f3dc449b515386d234b434d87f9232619348bf889b0fd208148cb87bd0bfa028c8a982cf07c6433c7f58a031036250a8a9c69b1b2e0f9c1409152a3332ae455a8ac11e3e2b128cbc5450a8e25064a08937232b208c499519380ea226c8a64efb855a0e541b74369840a0da477d85450a8e453c03683e69df717e42fb817711363a9e03b83e686d334b434f869b040a0f9475387bb0a8a151c01c8035006e463c18e85fb029e04fc02f8151029a110c75c82f7093a1c4c08d83689d4f1ef42fc85f70146463a696cd2d0a723a9c10290f9027a463c2fb83790fde0e0c8ae9193232a0fbc037840d1df546561ef916f22d1464e1ee9192a2d3003c8b451938a72451c3de840d12b646462e1894aa31f226c20480709d4f1fa4753518d857a0bd2808d01114c5462e323800f0016252a8c4c491230d3a9e696915d1d4e0fb48c2845ca30f101c239518585020a3c03b916ba2fe1e8a753cd2d040a43e40bb8ea70c9a1fe48bf916b22eb0a048ba5183a23646065628823163d45fe24d84e101113a9e69690f902ee053c29c85f709ba10247534d2d8fd234b28bec5251a7934b6696845c9f031c147c0517b8016005a8bbc5ad15f1452e88189369a5b08148a59177077645347c287150e2e0a9c2258545001e01842fb85091a5945de8bb86bea2f3201473d4f77926e3ddc4955177877645348b7916a972b07945ca4b6196c22a541928ac696c32d5c5b051758f4611728b9cb49164a20945a651718e2a44b28b7c64d0bee45b62a2854700e145ae007800b22d3375c7f551618e7e24624e9c00f0016274c224514b8fd2452a8add15b0fba1f64555515b95661f845a1514ba2961172860d0c1169a201c5a2414f812e053a8aacb47159245464158b229b8b371455887e11681453e2a2854700dd452e14782810f463e1624d84e10895367e02f806107792e862488407054d08161028ba122ba00347c2914b22aa367a8a5c6850d3e453a6cfcf85040a2e848ae800d07be43e41bc87ef05020a3c00a914b1b3e1c543d184e10889452e7c28ba121f20de43f7820522ba00341ef91469f0b08145d0915d001a0a1c14789930a7200548a886850d3e10fc2208733035a456c44d82c1058e43e42fb85972296054431987ef22c637348b087090e2217442e191671766446c7c2516795be2d0459c8b05168e28f48188a969f0b2cd452c8adb152628e47c28b00a2c3458400650c1900a4302818c0dd206145964068b46a2c71614239516185020a3c8afc08922a545760bf817719c5456e29c80110ace053c87c515988ba455e140828f0f4545468a891558d1e3fca8a8c073174214e400a801121f204fc0a7805f1d4f18b42224ba1840a00547538ba10d0a1a7c7d6914f001a04ec0bf85fb1136130c12984430e661be4385878ea29f0b2c1459133849a06b27d6c3df07c200325d0cea70596081400a844907760a9c030806b174205fc0068993049a0f7c899871b0e2a367c64b91411f5944ce0bf800d07be451c32e853f226545063db91338fde0de42fe4e9f968a3a7c5964ba180d62e842fd813b001a0f7c8a387151b3d44a68998b348bdb44a42f64ea7802a00448a087b70d3611241dd805f1d4e17da8a0c205229e454438791409fe70a3c7f95151840a453c24d83bb229a0034147873122a117b62f68b4ea2a71e8c27a5151801a0a0414787a3223d453e00a82a708861a1434f805f09ba452e8a5914d82fe05dc2fd514b802200344c9813f050e17f43dd81aca2930f941f1800ca22f2ac4175caa70e7e2aaa0a7c14f027d081603a820500ee0bac1f64db78e12451a6accdb71ab2202458c42eba22e0baa316c49d0acd12ee36681a50f790bae00a862d0d0a1a7c17584bb1d72110c8a0c70b224d33fe5768cff15dd048608f812102aa033a357c6750d5d44fe5778525160144f6576867515d541468288a50a27714fc2c651398e1244b6895912ca24b2a842928a9e85d701d4102807707da18b434f8685040a01d400a801105d604fc02f81510fde3ae4887c44317ab1c2c27a462d840a01dc03a8015002211241dd805f027e0fb4175c64d0bf50816165862d0a722f543168205002a0bac38a844500c2137427085390bee142438b913a9ab344c434c873f14ea06ec52b46bfa27e450a2f6c7d10fb22d02175c2050c5a31b41bc82eb0fde451a175cc6d026a14e403a80150c9a442c25d84ff088a127424f87190b1a0f74031818b0ace0bac7658e89038a17b2316c205002a18b438a8709054d18b6102801522821a1438586f50886137403586bf221e18cc32387e905961ef4291913d0c5a44e45a58adf160a35645a0510f840a450488786bf8e1619343ba91250d7d4506102801508920a9c03084e10e32450400a82050776442c887d10f228f44f489fd139227d45165a58b2310522b228a1cdb7169d442e326877522154506284913aa27f2d2c4078b22a27b2c945a6881b169d44ee03b8d2ca27320144048b209a5b021c3d1462d9636203c59b4205859618b429c8bd50c5a31b41bc87ef040a34b4280806b1b3f367c896d13b168d) (ReplayFast.packedGroup 6 0x10cc2b1849b093e12742728edb1e96392a881c00d1f75392e82e861d0a72392c881871b0ff60a3c1f3900d0f9605c40bb811b06c217fc6d787291b2601b2881c61d09e940ee1ce839714c9392e1f283e31c961dfc8a48fba9c9735447258fbb9fd63e2600591029ee30eec28f80130a8a17c27a5cc9904090b761f283e31fd6002c8d2414589ca112c76384450a72187c2ff801302890816092820505ba187475dd1431d6b3854591881715913856405880915792e0e30e914685bb0494102861d05ba19348bf8b829ab71ef46ad8d93013e353a6adc06f01fe0b046a7c11b06c12e0e32687f902fe45d44e9cfeb001e00340058dd68e9b19ac366913085bb081429c812505ba004c1f8c4090be10b7610285390906049430f84e5088a0fc43a682dd0e061fec28185ff014a04fa40cc2c7059201c23e8cb230b462c1216ec3e705ba1fec3c18503172217c23a6c4831136002c2f8c1d70bfd120e03a8177113617fa16ec7bd058e0b2475482dd12650fc60928205093618748ac4205824a13941dd8ba10a3e3c8422580130a8a12740eb82050bfe0fc40bf854507da05fc03b865d07d20c4e65e83130b210fc62a280150026193486783698fd609d64c68c9484bb44a45934205824a13941dd8f850a3e112c12e8205228d097638a845c840b004c0eb85450bfe05fc3fc864d22ea003a0ebc153028b05dc09f4125840a0da409281d70d363fcc12e8145087214e48ae83f104ea46cc03891470e121bdc3c784830e650fc629c82750ff21ccc1c087bc84eb14e4671838310ed09763f783af07620ddc03184dd0e6d05160eb83f1028a1c3c8a34145828a04941b481d70d363fcc1f8916504ba142413a9146828b0fc41b481d70d361a7c09283d3028a130c8b28eb923550fc60eb869b024a0da41f887f904ba1ccc2f88483870221da1f8c12507c20da40eb869b1fe61a7c10283d3177a051403889370986459475c870b07e239ea1b9c3ab05ed075e09283730a72075c3f783af07620de475d806283af1d341b9915d024a120c0eb91b306d2081436787d10866246449b8f89228d1f468ae91b30c6614e41e08ec704ba17f43aa8509217a0e140078feb0fa21cdc49191470cd61a1c7f287f712722374457919121591d361b9915d024a120c0eb91b306d208143fc864d16e2097476387e912323fac8d8919283af120c1b9915d0a7204941b4820500ee0a3c1ef83d903ae0974763849d09223eec2b383a7180e1972241c37322ba14e40928369040a0f4c5de8ce30bee01bc48c807106f23b1c3f78feb090624ac3a380170e2a45e2241c20506d204945de83d300de01c48ae8ce306f21fbc7f5908f049614e42fb84830e521fea241c3d30e661da47a54373824a0da410283bb229a34cc0a281d704ba1fe4284800f06e6450439b83770fdd0dce1538071228e1c54381878e84bb1cc439a87b7070a17f20ebc28f16e201ba0a2c5f70bf61edc1c28736824b1fa40eb88190872081421f915d06d21a6c7f9841b024a37240058937028a451c384912a828b20648ae836903ae1a6c7f98205083610e421f81251b92002c3fc873322fe280c12a82630f463ce2092c5391fe61b3c67185f7170604940a7813f099223e42b3814500ba05442cb903b0fde1ccc49b825d1256201449782758e12353a12ec7d70eaa2e0c4918037007200ec01588eb116217dc26483c1184e015c3b489891fca005c3de84570552280c2898483118222fc4548bf51c2a0dcc1b786b30c7618fc13a825d00ca1d3240cc36903ae1a6c7f9820513a605fc6e4800f00160ee4387870b002e20643f48fea903305fc00588191cf5274e1b481d70d363fcc10283d307721c3c38589d317061fa43164b838a8e356c00549d382ee01b42a385f88c5b24dc4978819002d0ee68b28f710885075e3f481d7040a0da44e9915d0a720ee45c18013001631b4284814f0c5a3ad25c1c1d7040a0da44e9915d170614e48b7849d0866462c4ad516f9d8e17f409f805f00ba28648234b8383ae08141b489d322ba14e45c18feb040a0da44e9915d03ae14e45c1800f001624641dc87f91d6a45bc8c9cf89125d45be00791a29d6b3ad48b78444877314e42fb85f91d8e053c31641d7840a0da44e98539051e34b45b88eb5098601bc24e849b0ace030c1408287051e1fa43d183b903ae1c6c27a49d38776453469689d322da17dc6e485091e4245be030903c93a70eec4e9800f0bfa11243db8f7180c2411a696c28f1bba40f21b4c7e91a5a0da434d8f710a7243e48a9c3830f793dc61028d2d0d3e0da48a99193235e1c243879165225a34cc8b7800f1ee23faa8d7c20506d246bc8a351b5977a463c2fb515380ee0a1c140914f113634cc2fe806f06f204d421b9152a367002c2808d338a8e34ca8d7d19307be46bc326894323633f8c40e8feaa35f0f7c8c98bbd231e45bc7f18feb103a39ea74acad914ae2ccc57f8e95146d46b62ca858d0b963bc28d5c70b218146a637a90c0a343468457a516589ba102422150c1a1822d3c8b28b4aa34f2a1c5c48a4ca34b39ec8d1c81b14050da63f483688773030c06083b922a709bc031436986d234b489c9152a3432b842cd8b06a3371cf4577515386d2451a74ac4571d29250615e8f4706390da6696869b040a0da421c853921f2343c3de80a312810da68c98d2d0d3e))) (q (ReplayFast.packedGroup 6 0x2aca2fdc17d0bf5448e8918b4c8bf705d42fd4e659cca2bd24bdc4c912f547563f49144913717e42fe864d1135474e58d88af15a547460248365045d473e3dd832112ce470c01c4827963e209c55e4d099a121aca8e6c64f02361ffa8e5c7691001472660e8950a1ef43dc39951c788ae40ca8e2ca8319d22a3a8e1c7bb03f20c828e0c2b3107d46fe5758ae315ce412c566514f8f76373c8a743b9a2ca0ee48d7800ca37b2b141e18a92a36346c454251bb85662a528dcc68f236f025401b51b187862ada65dccbb15d1438e54690e3152146be39882890e6d06fe0df81aca35701cc3c742458f02091439951a5827201b286ac2c921a9464e40191930bed072e0e582f0a3472dd458c51938a06226a8c5ca9b079e29fa8c4c769228d093e347824f0e6543c634790f0a30b16443de80f30d1e00da7cec5f71f3a17f28bccec70e3e1d9c3775173960a2ce46748adea02b27ec80a515386360c6401b81f913093eee1ea8a849f3b05e40a74bc3964228ec2d88af096af2d5c5b08a609367048c4d98f9d023d2e0e763844509ca17da4e9d145093f1fa41f7c61d0a3d0c4e326864f13a509be005813e831b1a44869800c824b0f0c55f411b824a046c8c5818d0a8a1024206849f09062e0c34f87091b2a454c189826f07dd1d665e1875b0eb22cca5e1cb350ebe2cf2137c26f075e44b25c1c11b031a127c0928b830c3a117408d818d0a8a10346ca849f0906101c2048bc3230a0fba5e1c3df22e645e43fd84fd001d2e0e08d818d093e1514241840d0812462c09284e508961c548a9831317861172189c273225906368c5811b024a13948c883131f761a6c34f86f70e223ae429c905d031a2e0a7ddc313024a13948c5919102363b6c22484450c3a417424d912d07be0f846a88fba86270494272918b2322046c8c4869b0d3e1c4475c85390c3a4174896818d87be063418987bca3130494272918b2322462422451918e121c54222518b82360494183914484df0a1c140826ea2a715148bc9152a313187422e449f881a10242a287371fe62dc41c285ff02fe127a8bcc3df0c9a003a8bac24b0e6d454e8a985fea2e70f7c1f0800f0c9a1dd42854fbb981e3eea241c17f090545168b39144a2d72c1453d8a971a6e28f26a8c64d0efe35428b3d13b158e208c590513b9036207455e4ea98c9244ea1b9c2bf06e52e0e7f9824b0e661cdc264878e8e430e142ff437582f62612189c38106ea09ba183cbc304e5051632483128237049427281450d361a7c1838ff302362e0c390870922ea3ae2680caa514fe29145598a63153a2aa45508a2503ca18f42d08d00970717c46e4817f001d27be2ae89ee8e43046c0a2812517061c8240cc035045d1c86290870b1ab5046e18381450d363fcc34f812509ca2e9c2f887210e121c443878eb9009614e42b1855d0c3a1ef440c8ea907ce40340b8811b1f1941f65528aad206320ac54d4ea9a0fa0f9a40cc3e51032460c7f54ba78bd21fe43984721824a0c1c2f89031028a1a6c7f98ba70a7210fc30e905d1d52457c390870d09e91c8618381450d361c843b487310e661324131916aa2bf1a6c3bd86fb17621de48c48fbf0d993aa67f983e50f7a20641648ea91cf620a450145f18a8a17c25d3d031028a049436785210e261c2c3008ba6a183099c3f550a9925e42a4499507d8f7a36bc161806ca0630c1c0a2869b1fe6049429f87bd0be20c4c2ae905d0b1e05ec04f8c0f006d17c600984cb0be10c4e29089ef092244ea183c14506260c1c74ac7091ab70fa44068b1f102a2af2406c81307e3205c56243e9964a2d244158aca860f0c4c1f8817f060e197403b83ec860f0c4c18383f102fe191c007917f22ae45cc1f48b4510262c821f4c811101a2b12189c145060e10e421a8407002a004c1f8817f024a179c319869f0d361394300841b0d9e19243fc864d0f7a433c4c9800f22fe0b3c366828122ae0014318815d02be0be48af871106ba40c488c916720fa149469d88d111ae2ff446185731d2a1cf489a4307824a0514189861d060e44e4183812517060c4a183c125062618742ae85630c3e051421f83f10bce1a6c324864d22fe0fa438887cb00961ef4183817f1e4a356c1f343e989ea05fc8ab800b140642ac73d431387e204942f381450d3e1a6c27286010d9e14844f78eb909221c4c385917921820fa41899142a2f318043248ba7a28613d21f8c125174e004c2a283f09c972bc45578b3f16062cdc53c85251a7619d41568ede9b6f05740af82f6974f04947258ba71b6e45d630e912ca2df0d348c64db7974e0494725861d1b6e05125d3c1251c96187c0a285390d36120c3de8da3174d457655080dd1449456614787fa9c97051434f869b024a1b3c29089ef09221c4c38584e51d72180489d8e4b22872d4c20d80052282450c8a6cb21168a20ac5635143a0ee0d1c7a5514195de44ae5738f7190562ada7a5c8d31a75392e2728eb909e92e9e2ff8ba711350b761598e02840b0d3c8c64145824a08140a2817f0bd234b416e8b71093f142400742dd840a04940a285e91a5a05fc24f905d181e1874272844505ba44b430e817f0c9a3eea16ec715228e05fc32682dd07cd127e272851f1e4237240074145824a05147b8861d093e392c8964c0f849200343478c0e9c97187438a9146893f049410281451ee2) (q (ReplayFast.packedGroup 6 0x2bfc69a8a3687771c248b043739296256a0f6d127023605141dc81ed093e0dcc1dd85fd06fe1cd43f4918887770eec4e5914486e707b43f48373228d127e1be87f1093e2ef44978937100a472c495449f86fa127c6999110893f17d41c6872d0ffa451a24dc06b0bea0a9a1bec2cb19e10dce1dc869b12f61da48bf90f6854f0b2c1b942918c9e0b3409e8fa1236507b63f4914706fa127c1dc81450236226c09d9127054e1c64763910b001a1ddc12681ed053e0a42153d127028a0ee41be849f054e063408d871f09361dec3f4889b026a0b2c1898777049a0e2414e83be8ef70ee408d9192893f1a6c24f837c8be713ec28487a2893f05141dc8fd686fb0ee40a291b51c7234cc49787e9127d0a9e0a2811b054e1dec79e837d0be6127c1658253001a247e09d83908be71bfc3809178893f0a9c2f986870772051424f891d859a1ef22f9c11b0d750df63f483b9054e051479e86871b2a46a408d87791992457a153c14502360df42f986ff054e31848a389cb0fe11f4e3458fd68bf7141428486cc8be70df488f45358e762afa1bec3b9028a1a6c37a853521f204f43de837d05961fbc8cb45358df205141dc869b0dea459469987bd059642a21dcc14506d6063408d841b0f6e1eec29c8547077217cc29a82a707761c5438d85fb00d646bc4908039006e246401588eb00e201b48468017122a0c844f3874700491dae50d89d91662297c53e8025153117ee1dc85390a6a0a9c38a911e8a6b14e41dc85f30a8e14fc3dd87b7028a046c20d86cf0e121c4438791650bf601ac398896f0072248c01b908d1312005c48a87550b360c8422b89330a6a144c0f28d088bf71fa42fd462d9676297c5708b0715322b2c1fa8a3e8bf70ee429c85f30e1e1c240c6811b0d9e17ec316912c8d7f0aac701462d8e121a7c3dd87b70ffe1ff43268dcf0f1517ee2a3853f0f76148c4908039124600dc49b908d1312005c492832108ae1f4c29a82ab1ad117ce37b8703054d0ee63f4853907720eec2a38145023617ec2f98f77023605141dc85fb0d7e17ce29c844900c2017c2a387bb0f6e1ffc3b591110be62f8418945fb8bf614e41dc8ba107763e142a387b7028a2474316845c923b14e41dd85470f6e117403591af1aa2440a2fdc7e90bf51e1e39d89248bf70ee429c82a70dfe0eec2a39101028913d66d18aee87731fa42a391110fd213d48a385390772110c270869f0f761edc0a2811b239a1ffc32689d28923471454343b9828a10f48388bd486e7094c1c8418d828a046c15f83b9031a13942b1905d075633cc1b9418d877214e40a282bf192e1e1c8a1818d093a15843e28ec7088a0bd43de8d3300c206840ea89191e9a24da0c6c145077214e43c39143192e0afc2b380c3031a1bf4890914a831b0ee429c856701863b140a287872286325c15f811b09223b1c2228b83209206342fd891d12b517ee32384470bf63bc42c8491d8f0e05141dc8c970a72450c08d856709222e0c763818d00d63aea0c6c6330a723a442b380c31d8a325c15f91df0c9a1ef42fd866b031a248c48c89371266247448f89890d2224f42dd84571baa238c5e487472066005c38b9064831b325c035818d08b9124606180c922860afc21d87150921450e15f91338d361ef2883cabf0e7e2b0a6dcc2bf0f7936de55f873b1585127e00b9107125512461d580630712091c8a543b9828a0afc08d86cf0772180427289ef0a3e14841d5869f09221c4c387870b1ade0bdc1788db7027a17ac066810d093e164c8a143b9828a046c1dc8d33192e36e415387870e2a44024e9c00d13a6373c13f87a2a22324fc4974f7780d63dda880d111229536e60a28c9723ca1e1a2fdcc6906a217ec8a949d3a26600323c3c145192e45123b5c769220118b603580710e6246bc3c7449f8d3e0afc21e83ab06e60e246b78787048e18b21dcc2bf09ba0eec1d5869f071235bc1b9813d0f0e092c123918e828b274c24f814484ab26944f48aa7148a2aa40128a7e828b0ee40a282550dfa44b212ac14522e214e44e983b923ea1c548c88ec700be018427291f70b8617dc2fe8e911b72197400880a500ee1dac12a51f78a723e742b3425584aa1cd2881c06d220547d61dc912ca3e346dc4a3517193a60ee40a29171054d274e4e98d0f13a6051438791e78a421fa289cca411a7e298217cc7c505f1274e0a291390773051408d91e707721bdc3818ec7088a0a9c02f84e50a72274c3de86b70ff9479e0a28d0f0fd21fac272851f04e609b434d8eb88773051408d83b923ce47c28f9cb2714aa2b044d38a72a3e347c48bb4e79965629645628a77037639e44d351f18a721c548c887ff1d8e017c82487fd0c9e19343bb826e9d633ac459a518d857a0d448c687bd034226ba8f7cac107862a3a8f6c88f170e23fa1dcc14507720a9c8f5c71522ed47a60dd914f8a4a166418a43b9828a046c34d869f0e121c3c75c852122ca017c4e987bd0ffe1ff4327864d229e0ee43c551e7828a47963849177a3064552703ce07159e45dc5714da3968e184458f49d38f7617f47488da2828b274c8ea91450c3a14843858d5b13a647548a2861d0a421c2c38986010d9e05148a151e3985e34ea47fc1e511fd47866858b40a3bf3aa46648507088d4776292859b20cd476e4b38985063d47662828446a3af027401b4e639cc6) (ReplayFast.packedGroup 6 0x2a5c582906514790dd629f8f77092a35443ff877706e944465938ae907722bea887c7550eee3f94006800b001e42b449184491231442e03a80770eea0f9c40051038026005420b8c94908709bc0078842a20314fc3248f771aa21ffc3bb90411725423e6a8908ea1f30f8c3fe50c98b2e2d4c754853f0c9242a6802858ea11f1fec3ff8777211b0f947f550418c9205ec0bb90410bfd41c65298abf11fe2a32832c189000d410624a8ba0a06f3ad40375029993219340444f4d80be01847a6500984e618841508f8581121e8a0f6c68d099607b27bbc6490ff53d3603184c3208116f605780288b6f16f42db8ae69e7f1ecc6a24f3da0de1faa799c13d00e121e63ee88789e4318843f44f1d899601ba789c4c320dd23c681b87e88c33013c4788618835b094c0d6415782aa055c1794e818f463a0439a4db185960e3a5c8c699185635923ecc2ab0fb219b40dd83271b622e444834f0b850e0e2a77ec2ad10a937a61598de89c6714945424ddd801e280a3b6c76d1bb92e4647e8c8f1c662362066c011019924765c8891c875f0ebc12591750f720e3a778caa1055a29aa762caa5055a29ba694c2c71a510206044915680fb020403e89f908ae1222761c5390ac93aee2148ab68e431c8439a4eb58d1e372a318c2cd0c6139f682e908e9cf7002c73e48cb9196145271cc7dd1df92d8e01980310d6122ee08d8b62885b22ec2164e1981e6118401d4b638b9e2d8a6b7c2bd0d4e0bd4341868523e12d8e29c8b62892b165424a858e907735bc82e8ec289ab20ec46784d49bab0e74156836c8a2f19e478e44d5890e122426a85169ae30cfc0834d6fa0ba338a6acc2ab14ce471c5204d518c9a2f4a697cadf08ae2c12183c3070fd1348613987e89a1307946d882ab17963cb2679c2cd1e7d063615f813d031a2ef2318c13d177a3c1c1c585ff20ba057c26f863099e3002c73d45a7801a003c00590ad0b4e248a5eac2c51c312e867d385949727003c4c28f1296bf42e422549ef9e0e41723bdc06120110efe3bd85af077d112e0a28594831b17fc26f83ab1ade0e3c1438256828b1a0c3428036826b1514007813b0bfd046e0a2811b0ffe04d4225818d09ca2e820c6c72d023606324e9c3c91cc520965268afd15fe2a1c0f286ae8c5b01bc3c545e795ce144c566449d9cca18b224dca4b03ca2a12225c14502361ffc4f744498cda22ba1b9c81b063f274c58c42758eea20020c6c7ff028b04d4272814516be09d45ea8649031909d637b87030895063609a84e5028a2d7c5c985eb0bce180408d841b0d9e2f54326864f0ffa0c7c790844b0892127438d8013002a003c8bb878104e600143f591310f7a1f2c0c69141072609d4154832306ae3b6466488251056289c7858a64863f2f54326864f023604d40a287fd1fce1d542728b5f172617ac2f3863308361b3c34d869f0e1e44cc75c8e070552004c00a800f0f0245dc1398623000a1fac0c68f252282033c1c9827506e6325c18f80d319e220ac55c8ab509362b02678caf915a6126c58d431f863e0c8c3e290c9199220ac55c8ab5144e2b042928f4e99932be45378f0b1461325e58e8be190562b0a1b9c37316012f5609a84e5028a2d7c5d0cd5b17271c2438a844a96bf04d430e814509ca046c4f79177124246424f7c1350c3a23ea4c4c2670e6d24ae5e588fe904b29645778b2b163e47a453b449b9a16115c6974373967a2cd489f91351e650cae54e8a4915ae2a0c47f8ab486272c645c98b1e828b0514123429d8c9a193c83a800e848f4534121c827105220945624145828a1cb20c6c3af0485051609a914504e60514326864f22fe003c3bb829c828b04d408d8145031a0c1c2728247221e1122123c5eb13de179c82e82471e0e0b341958312848f0b2c1238390862701bc1898372865744cc1659110831b04d408d814513de06342f485e70c02106c367849b12561ee416682c52052386439b892f12960cac125898920ba25bc5a98f4a925717ac2f383912266092c82e851e826b04d42a284090fd224ac2fb49d38e7e2c7249fc93f14f525ee284878c925724ac8bb495b9632207c595493f95be2bcc52e8b2f1646008c51e493da3322b0a499caef16022a4c69a8a3892571fa409a811b11f62486326864f0ffa1ddc00748fb9d6a2d3c59288231595226e2cd859f1451203e55f880795861cec562477b959a16e45734125824a2a9a396c72d169a2b1c40b8b208e5b1cb4408880f15791cb65928829159517d622b859b22f913d653481bb14950efe2d98ad287731494674429196be09361988335148d07b62a28e9112f646bc007413582360ee40f687e9026a17dc26e91910ffe44b209ac14503da1fa41dc82911c7234cc74881350c9a09340068c5722ed0eee53b8b1f16022bbc27a8a931e6e28e2126c925126e24cc40f83ba826b05141dc81ed0fd20a4471c8d330bea0b2c09a913308b904d60a283b903da106c0c687e9052238e469985f5059644842fe81351d22046c36787090e2a1c5c8c88061049a0efc1c4424d86d609340d5800d1b2a191c89b8d5911f62fd43968b3b15c22c1c22b8d708e5b202458e90511a422c6a2fac925126e24ac40383bb8776005a148c11b028a126c2fa82910ffa24cc49b87691e7117d608d8145093607b489687090e2a3b1c699893712562024499449f9522)))) (q (q (ReplayFast.packedGroup 6 0x210c4c29045001625bc3dd8947055a24644918915064621021f8c4f71d2a0fc230fc0f3128d0fc627b920b09ee394427b920707e2480480a91430c3e172c90287eb072636845758b3b24262c6a6d0d205202a19b49018da12426485653e8ae114be008c51f4da194a22b4c5378abd1b422102909c817156a291c5328023144d481e27b920724171c5c6ad520789ee3944903920aa423205c560414b92e22804569814b15f10fc61f887931ab51fd62e98df287e313dc3fa871716920fc458f47f58fea482e59d9009958239ce40b8b1a8feb13dc90587f51ca31c546ad47f589ee39cc90091430c3e1fac1c992050cda480c90487f514fa2b8452f8a3f055a40223fac56d241a39443fa8cd69ca339445288a6f157a28c41a288409ca3205c5238a6500463942907cedf0a9d483676282ad102e2992905d20109ee481c38a8aad16922cac53b8a59227e1f7433682ad10aa223c4d38ac4a40f450c90086cf240e1fa2904cab3154a205c54d5207a40a1fac300839300cd48165988a15957e205c58c40679c0e19b4901920500ce449454e90111429481653e8ae114be399450e406780ce2b4c3fac8171569019e336842921b634ec4c8845711a21fd4033520395ea2b9c40b8ab6a40323c48a151ff8e220d4434e8d96904b20945e591a6915f39c445750418a7e41028fec53f0bf217dc7d391aca3f70a2c10351ab80ea46aa8fcd15f147947de57a8b0717a228fa8facb0115de2f4451c46598d0a19626b7c7ff0ff63a9c7f747598eb21d5c5a1469d8d3a35ba8f8c5cd184545ee0e48dc28d5b00348bd412f825e1ab28f4c0d3128d3f661608fd8a0831ffc6b487fb208236cc1478b92a00b40142c651e5a36e26ba8cac42915c124ae4958d3e82971494214859b0892241c3a58749029545361f28fe7130a30128a1c14f22ed44460059110a22f0acc540414f829e326447d49b3818e0d742e889b2a21738a448350db949a2ae453590b186720ab4420508f90fe21f2804c33f1081324621482f305e202a40d78c909f77066c01c461f8a7e187c2c74f6386a236bc15e918d0f7a251c34691b6829f053c47d43d5807e0f5419982169def0e54420414b985e052c69d4e9f802603da3afcfbb153d052e0a585528c3f16347d3850e85d72bb43af8af4829f13dc38b87090e2a1b3c3ff83751aa21fec3aa877702363a7c29c814f0c36187c42183e516660bac5508b051dee2092175d13105d63d465588adf14ba2b248a58a9685d744c47a88ef705d53d468e988af1e13208c55a4ef7921e22948d4873f20e13a7e27b87fb0eee1ffc6a883750e2e1c2438a86cf1d3e423c78483e52292433c00591949d3f1d5477b8b332262371474f91170566436a599cb3321622ce274fcdd70a4a2d5c8924dd790a61ed45e488a5115e0caa5abcab7159a2a148a58a4a91a7002c0078dd689ef1cb427b86199932453464c82428ae316744698f6289ef091c8a2872d1d3e1c2c27b91451a1e3a7c38591310e5a0dd45a986190d9e2d5c3f4907704e624ec1a390150f8624a46478e330ae247ca719caa510522a6a2b8c927170e24a48d487e10ae238cc46c4e9f8e5a451468786190e3e046c3f58f210fd22f4c3118273011209ac13687a30d4e1ddc3db86831ea21ffa30cc6190e321c4c1218e9e8c3318641234d698ff635a43ff4619a28a1cb4386861909ef2cb427b87fe8c331cb41df8b570c322c6c76ec82915812d5e8a18f0917a61ffc41483e5219e280a30cc72d06ea41dc39691450e1a44c436787e9221609cc804893b0eaa2d5c3e1892d1792474c4578829156915c615989290ae23b7446c414b82961862784d1430ffe35441f28fe29ad3344c7f7450f8bee143c2ff4259855a35a20dfc1ef037e09643f545bd816e16f206fc0df015e3c22723ce471605477e0e386a6a39b295452b86751496293452b8a410a4a3bf28e5cab714ca351451351c58a06133a8dacb3523672b1454988ff14b146a65998ac3152223fc52b51a5963a062451b5199839e45ba64ac0150d063252316c5470a8a45b4316519395fa1d5c5804ea780ea3a9a262c0750026131409f85fea3232a2c5428a611222288a8c7ca710cda29ca8c4cfe30786279a8bfcac5072a29da8bec5070a061064038517980ea01cc3c550f18bfe43c48d24d138a0e344a28bc51710a1125624a87fea11b1ffc147908ca2eb1dfc6ab4495851e14fc820849517ca344c4c251718e66099c1de516195622bcc5828a970a4a0acc42a515f95e62c146768a7a9f0b09cc310826b1f09454e74287fca24f449c59b514b88ae43da8a1c3e30ffd43de47f8bcb206540a61f0806d0c63151c3184f4d8d021da47a6902921ed3d4642184cf1ea13dee26f85fe9bab1f5c6ea414f99c63dec0bb814ea26f1a047f9873300b61a9a5bdc2870e6a17a43f444f78e5a3a1454a83c106ea343c3678c990fd21804139893b14f22d845a98b370cda2c0c5788525155e0acc59f87e111b2241c46f889d142627444c18e4b09ee2dea893c8ff15293a161f283e31aa233c21cbc3970fae22a47424efd8fc23bf2504c2c5224d15c64938b87125a2f24494833503ca0acc2b8407d941201f44f8512787ba424c8295111801a003c48c510187ba1ffa1bac64906ea44024f7d11115a917ae2f589eea23f004c267418d8ef60632832cac91646) (q (ReplayFast.packedGroup 6 0x326402681bf0f8e165c3e483230ff61ffc14783c10eaa1f943df901507ce05dc1b487b70a46375c5ab922301bf44c406f8a85150229845118a91072a391206fd1311ad233dc06f8ab92442289a67bca6b144229d467b8ba881bf44c40008395234e2eec06f8a34a34f0e5457f8a2d1c8b3bf44478ce681bf2eec06f8a3113ba265451b8a330fc23bf47fa88d1111e197c72285570052245a6b4cae314d228ac6b48aec96af0c8c1af85d309ee2d5c4f48aa9134a2a9c5318a7f148a00942148a9c9baf3c844c04b57a02a44c427b8b571bae2a345308a431dee2a0a5abcac1157e2ae45618ab50fc22d5a6ebd131202a469c5398a6b14ea1f846eb51a7a26240541ca92250fc23bf43da888f114a469c6eb91f2a44b2ca456c884114ad375e6eb87b5197e229447f8a5289ef13dc5755223953e2a945508a9b14c628940828a7ea4432b0c6b4cd3719ef1f847884c9599ee2b8a1b4cd5119321fa42ff8c950c4202942678015082e0da25d0c7fb1ad21ffc6d987811741071e8bb81bf038e1f1c47d921f8ff61ffc6a887771741486e90d86e30db6296290dcadb0dba2922903ca9711fe2972900ca8b11fe2942656c1c919592eee05a83291775458633a8854a1ff073c1ad8cad047208d414f8206995706bc6b2431f9ca20cbc51041c791f6071c18f8cab22aa1fec3bb877505be3faa655c8fb038e2b2459c831f037e45dc5588a7b072a32643fd8dc516821ddc3ba908d0ffe1f2433a8feb22c20c8c0bb888f0aae32540d78caa838f071c47d49098d0243fa0e3c1bf1212071c3e388c90bad1a967e887c6838f071c8bb81bf110e1a928a1caa510462a6a0e3c909063e450c8bb81bf19321fec3bb87750ffe1f241f3835f02ee32543db85470a8a337403686a3038e021c3d3514392120c7c2eb8f8ca1ff1a8c350916521a346bc02d8736a0830d7c3e44909921223ea6e1d2070ff5242648491769b433a9c401448380ea45e44018177090617e42ff84df21a2133a501ca270786288a484c1bf0f8e174c352c7ff0ff61dd43bb86a5219e0f946e18a028d4b1ffc18f81bf0f921fec3ba877719320f9c0bb890905bf1ffc0df87c90ff61dd464c82df0f6e151c2a28c9f00d90b7e0bb84830bf217fc26f84cf0d061ef416f86a492130d8464a87b70a8e1514484806c992b17e42ff84df099e368464a4fed95ce208c55b4b578b3614943368b569a230acc1978d109ce32bf444d8afd14e6295451a8ad70a4a2e8e19f8ba296af39c45ab4e51864a0ca45134e3f835e2fc218fd17711f61ffc6a887fb0eee06fc3e38ba10b2e1f2419183c1193244c46e2831f15622ce45798b2f159242345828a970a4a0acc42987b5179222945ab8ba911fe3fb26fdc2b31e2223fa18fc8fb19320c7c47d8c991bf52e8629f85c7172605dc0bd8ba10bfd37ee41191069b87208c7f14d4da20e208c18f4c0f84da018a5abc66d08521b542248dfb21fd270e1af87cc8c5b19b4214920e89ef2a7c5748ae30cda2d5a24acb1915ce2c945378a51163a2a2c36b87d88917138c3d343f18bae1f1a0ebc6e314a506fe8a18d0f22861fa427b81bf0e1e1c241f890411c0e450c3f5839311e21c4408d87ff0ff61d54367860104e609b471f8dc30d4e3fbc6b7862d0cd61ee428182fb0a1e251c19183572416122c0eb921887df179c57c41d79c0e075c1f78aa5092a2be21f7c3ef092a179e4158ab8892b0ab42928bd1145228dc3f088ae87df2a845228a9d07de28920ebce07159a292c57185e71456115c0eb448b94e629045358a6714de270c1f7c4570a26075e01f812e837f48048a184f707e21fec3ff828f07821d543f286cf0bba0fbc38d87172082381c0df901507ce40340b887e90c021fac1c981d7092a2cd45758b27151e2c6c57e8ad7158204141928e610852144c51a80a9122e0d7c72888d7007a230c24544959c0e12548a0881990322f7655f891590562c6240cc14b105601ee55a807b1571125658f8b0115b62bbc59584290892353448b41d79c0e29cc53b8a6914e229ac5338a6f00f7149422b851300f506fe8a187e909ee0d548a187ff07ca1c5c3fd828f0c4209cc24a8fef014a140c0eb85ff0f6e1eec0df862c892b09cc147877f0be21fac607896700160394136881887df48048a184f707e21fec48a871d092a486c80a921d0fd218043f5839307de2ecc2e984771b4a20ac8a08bd995f22f445184477957e2ae45408ab7148e2af451381bb0a4a0c9c61b43efa28613dc1f88915243635bc3ff87fb0fd217c41f7871d092a3a9c23b86210546480490e90150eaa1b3c3e5832322822eac90c84a7007a2f644158b19154a294457c8a8b0cda2f744d3852518c92fde5fb8d64a1e343c43db873697b32afc5408a470cda07940dd821517b234fa90eca59155a2cd45958a77158a38c48d9521b87e2450c27b87fb122a1c7424a92010fea481c3f4860124162f1e5e38c96a4332c6c90bc82b15812f1e29a882b178d482e52c8aad14ee2b148bf8339055a47d2052c0a51b41481e3ff83e5051e1dfc8679149238b280c0058e959e523f8a6a7c51f0a8a131248ad201228613dc1f887fb0ffe0a3c38a804d19322f4c02587e90fd618843118393122a0f9c806817102ee36840678e510f8a353a728c7cb0232175a6d0c0130a8e47142ff4915a26240841f290cf2292) (ReplayFast.packedGroup 6 0x114c3b2407f8aae18cc88682ad036a19343278c4107921e4c1689119052625a44da8af9157242b4516839504e21ddc869833b0312339c1e083e316f6223c6478a8701be2bfc5c388a711662e243d58c1706da0fec0f3823d0a5201fa149d1190792193c32682ad0c660b4429282931fc61ddc86983c107c62dec5408e5101bd0a4e88c83c9055a0e5414987170e2a18844244293872a149415682d10f920c8c149836111ee1fa47f8860117a2277a47bc39507920ab447b8a331c8a2ca247bd11905a21e444478efd239a469447b8b1c85271f2419191190792263c14980df0782434c8c44c4196462b245828feb0b321ddc3fe83c107c62a5c0828a3d17023102710cab915f63716567839521b5188665f87e90c0218841398991011229243f589a704d622543d18bc9221d31065828feb15be14943bb84570ffa20fc14082871d0237124b2ca8105ca2b0a424c9ef1466237c6478ce68f230e541568ce7134e287a149c7e90ed209cc150879e836b44343198ab715e60f2457492030c9a193c0da8b812082292c65f89a7112a2f243f487eb221e3e120dac3c915d22b9c5718ab705a2446451581b50bae2b343e384570daa1c5c52584f5134e00fc44a8c6711862f2410c8489221e0a4c71041b5956e28ac0c4833b07922ba41ca89b112ca2b8c156847d0e2a23dc525898f150a1e4464a889d1146323c438887f1dda0b4c0848d41036a010c297884891ef269c44b88f70fd21fac30082730cd209ac62043c98e120f243e350418e2e4102886d10d230547de0098015059d470e00682c72292470c3de510da21a450a8fac823154944363eb82ad0c663fb48a6852510aa2364468888f11be0ee488691a723be2e0638a8b80a3bf3c24569510d85a240ec1568ce7221a33b27a6ce531e99469e5188823144d458e2978459107d453657c912590462ae2884c3c71df5184e05b86130aa12eee05b85508aaf02945908ac7104602941688ac716422d2c5a280a5155e1cb45638b5315e232642ab469d85562eea30fc0110c3d1a6e34d869c83ff0f8c0ff50d782fe435a81ac70b2069112636a8448972b1b745ca47598f261d62816c2c92059257e687895ea1f71de434386bb10ce1fec3298ff31fc1009e36b8026842f1b5410b4ce58fbe33927fec6751ff943c65cf91fe9ab31ec46ac44d78b36135a70cc5991c31187e164861e8d3b19fc34e4d09867234227a5c59d1e9507fe3c281fe89771a2c25d50d780e6435a85ec28f22992e8e2da8ba2a09f19d487d4dd18b62374281bc015209d32c637f8cb09c1f257c70743b98b360ee25afc781206d1d6635587588be31edc5af444b8f6e112a1e9c5f107a5347e3458d1ea13b1b4c3e1502b8d0a40aa797c5a11e5d412629c904893a70dac4e950318d0a477a761c61d1d852d861688b60a04314148b14e85858242726bfc67f1afd392e3fc90bc93b716244ed41838812060a5a2c82b1689386605b86131cc1370e7198aae8ec31d840f486ae9adf0f944214557814a29e40df8d6f16c2155a6b7ce850ffd155e59b8b3f0cea29e415687e11606149477e888f072a0b542ab8e43015e35bc1718e4a9adf06bc50989d1083600a43548b2c9ad32b9c4148ab698bf317c673479195c62adc5158d111509128e2e3858f1c3216321b4cb2b14ee28e456d802314b1071e90a8b30814b0da46ad8369038e06fc47880a50fd21fac3008d4f07262e34251847711921f24191879124112f6654d87cf902e2aca3c8c623055a2f62251c6811bad11de3f48d4f17021fa43f5827311e240546a78b8d04d609b41c986010946188c5ec900f08ed128e3d384a306462f62251c7cf094608e2052c1c7037e1f1c1e480a5171a353c3f443c98fd6375c3f4868304e609b41358a1122121e9a052c369038e06fc1e487c90646232447887e90c02188413987eb072609ac3cf8d530f220294039828f051a03e419082a917b3480c31191f717b2205c55c8bd1144d0f260e381bf07921fa45c08d4f8c4209cc3f58ba184d613da5c0c5d30f8d125624a8b1a8793071c47881bf07922e343e487e906c218841398819854213de3d38d5301110f260e388f1202a0da40df84f713a60f243f587e904e61f1c135826d0bae1e9c24c8a108793446447887bf0fd2180413987eb072609ac13683c90f3e354c3c8828d04620c8c901862301be47dc29287299572205c57c44f7953e2a94550912515362acc5128a7f0c7a2e021e4c62308ee403c27b83c923ed188e5378a65102e29f227bd203223211dc80791f701be205c2928af886d3071c478836909ee370c0e387ff0ff613dc1f28be5037e1f24844835511921f1c1b48ba11fde175c27e84a90836188c79087e90c022604905866b07de1ca48188aa48e531f1c2cb9141192e2ecc29287e1055a483a311c7e90c46353a27bc1c7037e1f1c1b48ba10b2e1f2419187fb0ffe0a3c1e087550fca17746b483e70fd2180431082730be21fac1c9826721e21ca44c08d6f06be174c90e84f71982206490c407b957e01ec55e4d6fa02a45045d991f507de35bc5e88a229adf45045dd8a2723ea2eec4158a309ad335bc1b4c1c70ff61ffc14781bf009a32644788d5106d21f2419188c92042433c1f29149215a277c0058fe3208a3f9400c896f0a4a02d449283950cea33de16a8b579dfa223a1b4c1c711e2))) (q (ReplayFast.packedGroup 6 0x1e5e2ab91668d8313ec3ce46a5920e40ca2abc029124200a4352855700521b045d988f122ed1b063608797168b23c447d479791f60f248c746c18cea0294319864d0c9e1e5c5bd8b45072f014433a866b072e386457f86c12159386633587090f8e221c2cb8e1915861b047f14e198f5e19ac70c86c11522250c51b4e1993ce250c4ef43978cda1ec43359131165e2a345298abf024a1da447f839711392dee3358a750d8227922abc0290aae24865398ac1163623c44118b388aaf00a42ab86a594c62a9454d88f110462ac22abc0290aae1a9449088f1176527ae1ad8cf893c728cc54689439a82340c6884921a2ee1a9635288fb11e2188a3f3c2b3211e3502352c0a50c66193432786a511e225444f1899d14d629bc532901913ca1664869877712ca0f045bd901514c229d43f082e51fea2884196904114811a96052864f0c9a18cc4a18051168a1f9c49080510d4a1c2455f8afb14a62a348a58ad492430294326864f168a01443198b810e2a44643e4832312422c145648a5d152e28f42928f9311fd2486326864f168a1fcc31987d713d6434c4908ddd001600348c489e711d600ac4588e19215927ae72589ea968b25944c28967180925961f190d28fcf2594695914d0fce477a4b2cb810e2a44643e4832312ca2c145918987142e27545648a5d152e28f415983c3168925963eb914d234e14944b287690ffa0f047108abd14a237ec5454e218fae208c4ae89a913da2a0470cc2b31fe925964b2882315160b9458e4d2b9ea22c12690c281050e3a025a2c1e501ba1eb47fa494394de29944118a7a8aaf00a45348fed11e22bca122c28d0ff900a60148b37168a19d459f866b0aae1cb44a19145048a34825a2c02915e22c845818aaf158e155c59b872d10462d2c5a28943158e0ab44e88a13130618cc3bb9153152a2d841e18ff50fc22cfc623cb7b21a5212638b89c280ff2afc6738a328053155c014807f1636311c56088490f2e1f3a623c07f1713400459c4b579a0634da03fc07f1ab601fc33688fb0792481224fcf391fd501fe327864d00fe19ac33a849f16ae377224fc6750cd62e2424f8c41992e2cf25d3c82b16552e267f1800b001e00347944b57963a127e3c08ff30ff901fe03f864f0c9a18cc3cb849f22862ac224fc6750cda19ac24f8b570eee434c1408e570cd63fcc8984b578016003c00689251e9a24623cbc66b079244c43b48796893f280c86983e3093e2d5c582449fa1a60f8c168903b0d82127a5abcac9147a2a5c1ca8d3494073f8c459cddd10463faa03fc64f0c9a19ac89e807f22821b067f990d28053155c0148b1b15821b04424c81716751b0657e864f0c9a3f945548ac1072a0ab458d88230d821f3e90c8b348f2f1ff45d387e88d832ce457590d307820f8c5478105064a28d41e4904117022c9c52a884115ad11de2e98f8287df33b451f414b947e350454c407f8016003c23b4029805241f40148557221a18cc16885dd055a45048bb8d5b0c9a193c03f86c107de356c15685250296394c2948e0724361e5c7f18ab5148e115c1dc8d3d107e238c3aa8bc90ffa1ea41f18a808f2f20ac6ee8ad314a2115c69e90f701063fc4545414b8f2e20ac3e78b190fea052a3cbcabd0f2e3f8a3e7c82b16322a2c0a58c7514a21d968f689a682971b443ca814a8d832c045628b1f227e16643608e530a52486c5018b8902362322360c8b318ea1fd490e407f805245dc2ab863300fe0fbc2ab8633005245048bb8d5b00fe193c32682ad0a4a1b043f58f21072621242928d5b22ee0ab441587cf146237747f88ce716ae2c72360c6c1157a289c7f187ab0eca2a02360c82b1462377436087659fe22f1a03fc2d122fe24cc03f87648f2f2afc75986d1156a174c3fa8c750f962a045238535064606ec0f28ac30f021ff41e08ddf1142319c5e4821384261e5c7d84b89a26a34f441f87550fc21ff489b8b3c94072a4c52c8adb226a43da491c00b001e003449148b391662caa47bc7e11fe922ce0da8ada90932af45138fe30f562a0403f8ff1148e2b0c5ab8eb68f9f446415682d112663e342eb870f0f920c8c00086c1146227744ca8a0314463fd43f0849f0d0226023d5cd351a563cda3b2c2d105c6482a394c33b14451b061ca8d350c4320ac545452986be31e223bc00d12dd09563ab8aec80ff0d5403385d70f95019e38d8c468053155c886802915422ac454f8aa515360f24033807e836b0b8c4c8407f8f9e2a92033caa70c9a193c82290d307820f8c53f8105144a2e048208a9d08520952014c5570c660ab40da807f11f60f2413080291702381c0338ab51596115c3ee909480cf0f240338717131e11da149cae1102e2b4a033c39505a248143f48cbf0c02019a014c261223200a2130c729160d00a647d82ad0a4a0a4c5658abd135227b45138abf0fba21e405a87b510aa237c44c88d10aee184c7868ced01ae180401482610fd90a4e156839503c60cec106c2e317a1078e51880df902e28fa03fc557036a0ab4886863305a219343278c41079201fc5c090411c42381c327864d055a18cc29280df1fc62ad43bb90d308ae2dec41f87e11585037e2928e0707921fcc1568793072a188458c8975140a27bc56a8a5311be238c22b86e3067230bc64788d911862f2469e84d70d6238640db82d30fc221340f1820d0d82) (q (ReplayFast.packedGroup 6 0x1e1e00a800d08e61e146e644f3a4121adc05281a30dee19348d6800f12ce444400b803b00ae1e1a0d1d2090d6e193405281a309e647f68d6800aa3b70d744d541a38d160b2c0068fad0f0a068a279d2090d6e193405284f30cfe00e48a58e7089e7482435b864d014a13cc8d6c3df20e913ce0079111002e00e439d84f28d6f482405291fd240246b435b88330019055e0ab818a8d6f029437b920923b61adc3fd51dba402029490491fd23b6003c7f09111002e1de43c35201814a48248fe8833001547f61ef9024a35b46b400691db814a20cc90451ada41202948d686890cfe13cc00b806f00e21cec88851c789c60a8a8d6c039081a3adc812800e881b1e0c23686c4822319fc3db84690b8e10342c887cd0222011a86dc07300da0b347fd50a991be15ca81bcfc30f3d406628285090d890a1614282890d993fee80c83909f870a0c13f86c69f432bec5468d371465395644d8d3a87df2bd41f78b0699b339545984bbd827a33645de4f839f062bca6b3c05f1acd3e0e591859916093dee55e8a8b182e29ba66ccf7b19b13dde2a2854700713ade738899317ca1b1a01cc03900761b225ebcbd700c51f66007800d0fb13aa653882ab15193a0657a8ae114fa297c51f8ba31661247e38281f50d91199e231903686d30da458f41fb8cce2c920d1c6c703f6068c48f905e8047008c55e44978f9a125c11b405988520162738c6c91fce1b126a7c70508e62f9c6a74d758d8e141c3644d4f88e600e43644729863e1ca2679c457183532fe1aa8ffa98c714942aa41d7997e075c56a4b9395f62b545938a8d238e294a0ebc1d7164d255e38483610f91234e38e87c6905b3cec3bdce71164d1c864478d648c630184132448385563f0a12bcb0516722b7c51e8a5d07ea2a5a0c6c35f1af90296469853f038e192405285c721523aa2052c8d3038e19240528375243e1f1a052c18d11a6071c32480a5060e095c46981c70c9202941838483031a14fc5c98b5f08b9120e03a882d07c23adc8bc42578e4211720c6c8d3038e1924052853f060e3f5c7d091fd0ef6120c318818d12ae3a045c9418d91a6071c32480a5060e47f43bd863104ae353c7c1818d1aea33ca4abc53f10ee255c1c18c628c630c1c32483df16be18c47c18d4e8907234c0e38649014a3e8429f83070e22120c86d8f770a06141c8d650db8c9214fc5c983df0ffd120e7eb80751d02120a7d0c53f1fae0c1c32483dd1b2a18c42f8868300752e5e4ba89c1140a2e5a6a7c53f1fae1ef415f81d30d46046c13247d9807600dc2ca476d86523512325c0ef06ae436c70e464787da476a2f4c29f03e608da24acaa524022af21e4cab1240e2b220e3cb4511a648246ad8fa1202a23ec1e485e9171a44c43f48d4f0d9e1c5c3f59205092a071c1c985cb0f960c8c9018623244a191c52f884115c1191e40b8ac115021f6452345e991a64824052864b0c8e356c3f482730bd21db4906cfe31bba205c85d4fa19f4248246ad88d3131e2e3472f81c7a406188c9068ab3038e2c92906c623240648149068aa516362af45188a5115a63b141ca83451cdd48369098817241a2a6a7ebc6851fad3c2e785838ea4130c1c47d444b8f4e1e741418086831b1a1434188d3031a00ec225402395022ad45138a47157e29941558022927f2bcc51e893f14f62cbc52e8adf0f662e8a8ffc0f51309333e4a580f7199d46b629f91ad0bfd3a6e1658e9aa3db47b456685b1145147b62d685bb145546d68da8aac9d5b0d7475651cd954a2b9c55e8a3114de0e5467351a58e3646761af8eac8f2f1c441ad8796a32f259c15241c7855a071a8c7d21b166a29543788ad6831b234c29f818d23f945d60ae80d0a0270d5463c44ad8bfe404c2fc440d89561034256516d90562cf27fdc2c507b23fea8b4c325065a2902683c3251a0d3e1e05a8f86a2a71fbc25f906ea297101c35041db84da076a8a1c283046d32a60778ca8a26f171c886c71b0f8d436e4c9831ca12b00dc01c831ca0fb3b7c488503b94ee2a4c3d58a38a05300348b44c258a4a30927fbc8231bb93e0e3428683232d2f560e886a28227259c007898513ce2f5408948d391a61efc0148f83157a0c1c564880915963fdc561919d1ed7315c6a88e571ed63f8a7fbc6811fee45d472b4ff796be255c75b8fe29f07234c3df80291fee3e841838f8322ed406678382569fef1efc0148ff7060e208c8bb8d5118ae3dcc7f54ff791a63e8647d83c91ab53e4e16283189b6b115c6da4f858fca23ea7c1cc571aa23dcc6ee4d998e1236627b9c64f1ea30f843ff4f4d85562a2a79cca4b06722a1424d82ab1e5931ae7f68af2987331ac61c81029dc316646e88ee11c91234e46987bf060e00a2786c033005e00c478c48d391a645da5afcb5f059a04f47d04eb782760a9c740c0730c9e04d48144e5787be0f847f149c38e36270a09ac4cb02692d7e3c0825116be1a345f4c4cb0e711c86326895709921dfc5f4916d0e41392e5498a0f0b7a3592469c7bf00520c1c46988fa9c8b0b1418d8ff7064138863468f729c3316f416948d38f7e00a462b8d5111a62dee3278a0291a7315c3ff83e111a63faa5a7c8171bb9234e62b87ff19323eb41f088d296971c4462449218fae1f745a7450d8a1a19a23cbc1cf195a155e11c823504fe081a014c557005229e43cb88f11695) (ReplayFast.packedGroup 6 0x7a27b6c66b11b13cce05e91989e3b1a2c4d74ecb97a623c46eb87b70ffe0b7c3fd463b88b618ea0f4c1e91f6112ee15e84ba9d8f07dc86f44bb81d612ea4bec033005e25f44da4e8f8cfe439231dc63b1d5538d657c8aa5163214945b04125824a2a32082cb21020a2bc26e2c68b03e235d2082cb03158e2a5453c81051475369e39d8ad89b472b742148b2c96fb2b9c5be8b189b432f246384d79953e16bc5524d6f8cfe408a6b2caa515160f0c55e463f8c7e3db25aec33116b9355e3f0866f107d1df637b867f1ce10a1e34387050ef9015e00b80a50d0e1e04327864d0c920a2c1438eb700ae1ce43819016988f1e046234d4f95363bf453246e98dd22c9a699cdc514d505360258649002e1754327864d1d96062c0a6815500be056484b85fd223e369a650ca1f1286290a0facb1f1602166456d81f5085229646508bbd15260acc90786010fd2368a650cac522fe42c453b4c8d802e0294327864d0dee19fc75b9074984332343654bbd86a20af484d41f58e0a07d25c1c10f15492d863378efc96bf0e4c6b249b7a30e1a82485cb1b15ce2b4c1dc8af890872b9c6938af88273004c09c45ff8a361e7209cc1391085103e20785fe84670114119483b8ede1bfc36541f987c607e416383208bd30d4c02285e889ff0d9411844bf96c22d6453c440f89fe103c256413f80be12fc036813e800f062419780068fa72d043378b2e8f0f2be42248b188a1f19dc8b144c999ba1e8225dc34f06351036025811887d71b4c36f8ad487a7429c59a4139827212b21cfc6890d1601b2142c7850ff5005e00b8d0f228907d63c281f50d8e20ec365410f9516043c55e424f8c9a193c7f041358d121032089c6e90dd62922051c39f1071005e05185cd1bda005a051c0170a72028c3248bed210e11c42378113026a1de45d890ef013e01e41f5824e826b143c26784ad00be401a089c0170c92421c23784710b8614e43e98135177a252a051c0170a72044c05186870ef204d41e9864d0c9e13247f09187050a1cca1e9c7790d0e43bc5c183d308e6015c36284bb05163e02264c0a3026a005c29c8bb10ef21a1c326864f136e1e1c7f0856b1f3a026478e4135802e14e45d887790d0e3a6c5af82cd0992242c6ab81348147044c00b8539184219fc37b87bd19421a8421c8d33170612b48c38fe901461b240398d4f1f7d34ce326864f1fd1328629c80170cfe1ef437b87d3059a3282610c113002e308490086fd0ede1f1c137d1ad0ff61ff432783e7051609bc75b4c21802e48046a886fd0ede3dcc610905e97071e0c6d0483b8d1211ca30dd181168d131633f8e3484df1b2c34490208227005c29c8f8902261a1c3bc8bb11d2e242c2658d78822714e400b8f891e660d5c1a881130cfe1bdc74b92070071044e79980170a7220ec7638113098a193432791870c36017c8248ff704dd186e2228a191aae1e1474744c59d8e2e0c26290cf0ffd044e7638539002e3e2417d8d950d1228645c1861b0c9a193c699806f022520ee1a883570a72005c7c49029235a3fdc41d864f1aae002c7f18ddd09e63ca241dc0171fee46b429c883b0ffe018402e8d6ea0530bec00b91ad1ee63fdc0894f338a72005c7c48f330cfe1bdc74b8ca1994200e2799c539002e3e2479987c90c9e193437e8ff71aae47127fbc3e320e93cce00b907b1e661f227c4c2c722413dae0fb82a49e67005c37e91ad0ffe343c3fd90cf22920f947c4908c9ba70ce450f483b8a7220ea6abc64d0c9e003a0c6c5d10319132629c864d0efe13246ab85ff0d1a3cca695c66d055640cc0dd910a96f746248224b33802600541678da8923b465c7f39142916702fc2b443758b9a30b200bcd0f002e45da0ebcec70e69005e00b8c990c9e354468781d718ae22ca0ebc0170ed21ff464c864f1aa2343c0eb83e31405075e00b90810ed21ff46a88d212429053e2e88c42802f005c6878d5122ed005e8fe814f0f161fec327800f0016003449280171a1e44120a7d1fd0a72343c1ba81d70ba21f1c384814f1ee62474814414f86ea075c2e887c70e1244c46218df52102343c8fe814f1a56193c1cbcff71fc50dd61ba8c5883af343c8fe81d7072e0f9450141d79a1e47f40eb8f73116722cc7b547f99b5a1ecc1fa41d79a1e47f429c921503ae014416f839796f61ffa16fc3e70ff205dc2ff91030959075e8fe92152102343c0eb87090f920d8416f87ff0c66193c7f29045072e488216fc3e70ff20b7a0ebd1fd242a1d5468790810a7244c40eb8d2b2442193c3ff81bf078205dc3e485ff095a0c8c20b882516661ef4154921f1ba6477c8d388231b5a2942910cfe513be248c85689e7208a39ec1598daca42b1fec3fe864f07cd47f68fe908118ae1ddc8698281242a1e7c29c87a3023602242b584db1f39487e5608a2715722ad45238dad1501485630d80809a5734ac59c5213a3e62aa2903c4390d421f1406552019a1e1172886c5cd221947f66879176a35b193441950a38e1e30527decdad08ae1ebc4f94db58b4a1b746da4dad88ae079419980dd1f7a40ca279c6fd09e51df63be8dac9fd311cc7384b8f8d461a840e9806108851ade0fb83551fd22e3a2fbd0a3135d13162ff85f702a613120d1d2091ee6482405281a30dfa315c6a884f38ede417a0d1d209014a1adc324864d03461c0c3c391fd09e5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2af454589431549093e6a889d317b2446445e8dc315022b2c55c824f056638dc2268f989b87378413089431b47205c54c4d51947e28c440b8a26968b2d1430c4d4795f214945734cd18dfa221c37e83f08efb399400b86198efa186457149d39cc6274c8c54ca79bbe45741824bef95be10a459740f181e2072471d477d8c322fba078c0f10cfe1bf47ed8c4f22961df2247c9d31bbd03c633f86fd169603c47ed87c70efa329c2e6848e994f427c2398ca7040235d2247c6fd0cfe2d2c7ed877d0f8e221c078848f0bad329e7e18cd08efb19fc7ac8f7289933dcc3b8877c81e31bf433f8039194e351c078800b1fce40da078c6fd0cfe329c5a58bd500e6021c0788e870991351e37e867f0d9219fc37e8469194e2d2c5ea8cdd08951b0e7ef810a81e303c4361820121d205fc6344d159e0e3fe41c54d13951618e45444bd18a6e16442c6817d17a132c65ed83a699372a2c40b8a809877170c0658c3b188d32465378abd15160f3c68341cb8396018a623c5c30a6e311a646c5c30a6e443462c87cb029e1c44382835b06aa032c61d8c479dca2fb261dc5c30a6e2f445edc07502fa326c8434bd1874e03dc2b380130c4a1112065c5370ad2032c04a801317532fb48ec859096b303742d28d729167174429e88b2941b0b8c69d492581de048247bc8bf17fa3cba3ecc45108aa2de2356ce4115e119766828b151646180c5794657a3da2b4c2da8a308a9334dc2d28d15000d105638287c8836731f432b81b3167a0af41ab86350ada177434985d30ba22b6c577860313222cd434387bd1b0626bc05e8549082a1cc43bc8d5a8caf06cc59e82bd0c6a31d456d8c7d0ba22bbc3018991166a1a1c327c7050d6d06ce2b681b3185e146463e41b38fbe19bc15e83570a5a18d42b6897f139a283c46f864f1be61fd44438df50b2e146456d86cf15de2344797860308521d0464888b9166a453c1d685df0bc61c1455684b70e8629640d98df08c9f1c8c349845c8a3317742cb85d30ba22b6c57784290c0643ca22fc17d0c9910663dc87bb083110c6218800f08be1462326c657002e1972324c0170e59127e30c849f0aa11866293852515ed146628c84a8893f34143018b148247005c32b8800819303241ae85d120b6048a141c5350d4201dc141849f0f3914d63508d530f4e127e24c8cdc881f0cb40f28bdb1a7d0cde2938b16860f06ec18a8c3b015e02dc7a241a98f7639d204fc33b0746182c5e840378b1a16443288653013e00dc4c2878103510b7e34086a703a2072482384df00c50a76865859484e72bd48ca8b3084df368c578424f95022afc51382b3175107d66a3879e829b003c3564105866e427202bc00f0016003449240298eea1e7200bc0170052041405286bb0ef21a1c3fd8057049d041608280290c32193432784ac820b45140148619188e091a014c017005214fc32487fb0ffe0a3c20787d91a2635440d182468053005c0148105014a46b40a681f50c9e31148bb41f58016003c0068ddd09e6127a0a6d0750f0a0a048bb86fd0f3d04168a28029802e00a4082814d014a46b47fb84f30016003c00681bf9d2a37720a6c029020a091c6a88965095904163278a0c8053005c01480a5235a0c1c08286fd17fe31143b7826f0c9e48543fe89930502334424986ca820b005c01480a5060e04143ff87fb1bae1fa430082731276005c0529141029a1e1414e91ad17660b7c291880f202a20ac5808aad167a27345498b2b22fe1f84192866f1cc21ed490788991c95041600b8029014a0a748d683070c66193c08283e7191a07d40df429d8b2e37b470341f5901e4504189882b160244fc5568b3d15262cac4a187e10cde28e48ed81f4837f45043f48601029a06fc64b882b0a6906fe3f48601029a2c0489f8aad167a2cac81d87e10cde393c0fa414d95f22a9480b85251c9e4082082c64f235a41d414e8fe3001600347948ddc8053005c8648307048e23c40828c45005206fc5ac814d1d96133e3bb87fa829b41dc898814d10522adc5618ac111ee2afa082c24711e2005c86483070c66193432784ad0eee041426790d291ef149484e8d4f124d133e01483c10502133c79091570f3e1c2c04444cf9c662d6483b9015226205344148ab71352257456189ed158223dc540414d96362b9c58e8b1914de38d4493909c820b091c326864f095a1ddc3199015002e432483a828b1ade041455b8ab9158e2b0c54d8abf0a4a2d643378d4f0299041600b82470c9a193c256877720ea0a2c6b78633202a4324082866b099e20a45788b3f16062a545968a79155e1f8429287b52382226422689a70d961c0452d44cfa02a2b9c5908af9154a2a2c58e8b1914de38d41988525029b249c6ab87c3089a1b3c3654105848e193432784ad0eee41d41458d6f0782005c3668cb11f5211cc1b18dc30a8a0534082882920ee2b9c2929020895b33c48558ddc827f002c256900b001604fc2674dd78dee19fc6eb501795160acc7038af9163a2c645be85250fc219bc9074ba995722b0c80b8ba8a0432be45458b1d157a28c458c82b30fc2344480bc66f1e21401e43f85789fc322a477d4f9da1663b527c0c13b09593dce33f86f50d89309e2db8a2b0b5e28c224ac4951635103e29f817b02ee103c6134e199516359418047d980161f623aecc2f191e38642a741e98eba) (ReplayFast.packedGroup 6 0x644f3814d001e003400588b1005625bc01a8919085200ec36786fd0e2e3f940528e7b0cda27fc293920d027e1f5430583150a9e18b439f874f0326234415b805717ea22e464c90330c66115422884b90bbd04fe906800f001a002c01a891900761bf47f2866d0e2e39ec4b784291fc600644f388eb005624dc02690ad08ae43dc47c80251896279201dc00d001e002c4b78035123210a400c89e7029a110c09f89ff0a4e00ec7f2866d053242ec02889e505561324856804d1fd61f54305920e899311f42b6904107e10a66221829900a2279214cc443027e27fc3ed800f001a002c01a891912de10a401d8fe50cda00644f38527029a0aac14c920e8077149c00c89e7029a0034007800b0076259c27986c92176014433587db13ca1f24155835f10aa277c4688ecc827f0034007800b12de3f8c00c89e70076259c00b80a5241242ec3658e370d9223e45bd915b00a21d543db82b313ca1f2409f839506be18cc4ef8c5f0fed110e007800d001600d448c896f1fc600644f3803b1cf60cb422188ef002e0294904801f1eb623e44f290150cd63bda221c00f001a002c01a89191cf61bb44b7842908fa3f8c00c89e7029a149c6ee86170c061d542a788d117ea205c85d84f31a863f9201ac00d001e002c23e8019007600d426487090a42279487f8a030e12191c22184e100c2112a323c6a90f92169e17487ea8a430034007800b0076132405289ff12de1484300860b1eb91486006800f001625bc01d84c9014a27fc293801913ce1c247f1814d072e24dc2d385b30fbe1fa402b85211b3116ce15587b5241e226420d86a9035e2d7c3f545a7801e19ac8f386a08903180c31a8f36841b079419382ab01ba3ef46818fb68033002c006800f041a103c856898512ce30144f2814d1bba19349068c99002e13cc50480192102015c4ff8fe52106248c33a852d0c6a419a207c5c30b650836006800f001625bc106920c8533180c6ee420d930a259c60289e51fc60a644ef833b029a003c006800b002e282400c89ff11f23da41ca8937009a08348564299801e00340058357081e005c2798b8113fe3f943e48df51cbe248c6ee870912de42b43018635132224620a6c5a7125e191c4ef8df50c8e277c14c814d0016003400785970b4e24bc2d990ad109e279c7f1894b217613cc84087c7188631f47f289230e1239ec4f281e508ae246463881bb0cda241c48788fd11161a642408f5692972d3c7f14647801600340078597125e16cc85685a51bb9103e007800d00164254162864685330a64491892f0b2e003c006800b0b6642b42d08ddc85332ebc2cb85a7125e37b47f2800f001a002c4a590a3123219b48868e7b130a00ec60390ad109e377432685a50ff6277c3aa87f506ba3f8c4f389e5053206ec2074bafa176204c6ee494b8b4e165c3e5492f801a003c005896f125e42b42cc8ddc925f003c006800b1bba3a542d38ddd0b5a16fe5c689228b6714dc4a545a799e20034007800b0076261449789230b4e16cc2df896f18aa277a497ccf1001a003c005803b130a377467085af180e25ba427c597001a003c005803b006a1b3c4278fe5175e33c436986df19f5213e3678597001a003c005884f0f8e24ba427c00b12ce00344c2800f0076165c3678cd7109e1b2267dd111124612ac21f896f0b5e377266bc00d001e002c6704cd38a5e19ec46c4cd186b6345a665c56909ca27da30bc79f0c2e1e72663c58b02fa39c20b8cc5302e2204c5984171983e331c0b88813147d331e72c881315c12f660fe809482e316c4301852719a610a4289854f11ae230c71e881314bd007e68b821106a2007a0abc35d057a35ac70e817102ad1ade38282bd2122430c35b4a1b8cfe37e437dd04d0d9100e65b4846f03ee1bec33f8d751d8e40b401c82c7170a40ac8ff4a0b8b3e250a4c4c3551af923de0af868d0d4e1394204898900c506a629b8d930cb21ef46dc894b08720b7c0d448f191ee36d230bc08900c2021a02ec05d0c5d185611f836c88a72af45458a311a222a92108c21108070d4468b4095935e02542fb421180a2180407886fd08061fa410880171a2e1f1c3b7908106460d7462c859711e2114c55e8a8b14622c2457c852d0c2a239c4528d11154a31843fd879d07c213ec32646159a8218cc62244538b2e005c3df86170c2a181444889b912da2a2458589fd145e2aec5278af70dda00fc0c480dd021221bc43488c3170e2ff42298751109a1fec782863319f523c651e8a5d16462b2454b8b1515be2c140c48b59007e037477148cf962e205c55d424f8c02093a201c6010422093e00b87e90cb9084630087e911f5037e4678210803f093c47d8bff0b8e165c68b832301e2312c47886fd1d5a15b406f801f164a29445188a8b15ce2c6471c8b0919ae2a945be8527007e1bb41598b45241e235c33788c3163a3bac24340df944e2afc5408a4715962adc55d8a9b156a378c29382b30852282c9078e370cde2b0a00fc0df2406062440b89d91436297c5988b171566332c57082730a4e22f401f854f11a2235c46d88b91772230c4398e3d090e042c0c386630a22113405685df1c6e100c5a1801f198d282e2268469156a00fc376842914152d165738b7d0cae153a127c24f189623ea127c0f10dfa2d1466891db223223ec4788d171bc20c8c6a8824f15f2)) (q (ReplayFast.packedGroup 6 0x28045848abd1e0229bc5458a31164a149c15583cf125e234449a8b87117221543fb8c911e5a0f5c2ef819704f61012007c13514ca2aec540800f144d04d66d1862303c6205c0078b16820704d4081822506aa252a112c103044a04d46ad894b197e440486c8fcc8207089409a8a8b06aa404c3e5831302060f746ad4225826a45040068601044a2a2c57c806706aa404c56984151632264458d4225826a2d3c1128705082a1f1c1af85d6969f019c4a5ca930db720ac54042258f9e381c0d18619026a450400686290c02273c1438991044a1d2c8098a92844b33a475988e30e9620ac5e48711090224f209ad141001a068c3148c4b0c0204d41128c751e46381c30c8c751e461b6c1af894b139f2b6c4158ab48e9330bc3a48d26929731e43a5842921e623445fe828719d2248e90b8b348e972e9c55f46db961229bc58d8b1f15f22b4c155845713221b6c7fe8b190e962c72112c1352282068c3148c4b0c02089489b892312962c247808a6f16362b4c29382ab0c5a24bc58c88d10e22215424086751639252e3d58bb305f60aac4a5852712df279455d494b9222236c44c894d08851eae49b8a308e971c447074225a28200340d186291896180430c8555044a24da3a4c94d0eb9089611282878bce2c02112c7ab176504d617d81a30e0a10543e3835f0e92175c6ad8287026a1ff43ff90750f0619340bc82250a3f0b2c277cd832241089631490db1ff61a2423187bb09de3cf209ac3e107be05343c18dc520c220cc28284fb026a43ac112851f09510a1e382877900aa0a1c34386bb02fe32da2aaca6f15f228c46768b990aa91d266ad825d90ce05a40f4c3e107be05320b4c8670ffe41d4329814c82070b14694831b0f12160c036868d1b2900360d18629001a2b9c57286390c6a2bd4571804d2281003631981a30c52312c300800d0ff644043ff828f07820f840a684e90f062f4c3bf894b0c32040c5848f0114de2a2c58d8b1f163a2be415586750f6a214c4528bc91a6e3c7c5188c7515a5040e30c8de7169e040c0b48a2f0c6a28b20b4c61918ea14a47038deb0a9e10a45688635159d040e30c88d111ae236c61e8bf5170e2ff45dc88c31132273c4b7835f18ea14a43e48e07127a37ac367897d00fa1d24871825d05560c94683874b020607a47218168969f24444f18c3d141720ac4e7494ba26e248c791894b1407149c4ffcabb13cf2c244f2c82b1621252e4a58c3d1766273c4b789e516123c045458b1b163a0aac7ca496f945e288c51a896f146d279641589e395822aec5408ac313bf19d415587df20f9273e5888a93166a2cf44b7c2ab1f2d252e5d9892f122224de513891d905628e2006c1a30c52312c6f0891d162e2c9453e8f23147e3c3c46d8899147e356c4c7800d153124760d186291bc2248c89b8c4b0c02246c2938639157a29bc48e8d13125e236c40a8899163e41040068a30925f15442a780b516fa14a45184923a26e165c6218656923b263c6ad491b9576246640b8b088773299c1dc8a6a81830304036476d85561db22cfc59f1e6a3922489cb3b15962a6452f88ff156523e615e8351128e01cc0bd82031df11a7e2e587c50b863f6437b82bd1f8e251c34f858321e123be1298db08cef19dc71248eb854a01cc48e48b18b22331c2c6484f984e2f0a40cd0191ce11fe63dd89ce8fe32cc458c86391615151686586cd00de264a038c5470a8a01b2037c17f122501b6036807100de0532098c1310bf90fbe57a8a5f147e29f4740833f1e7d09e605a85b503760c9c1558d45185609e20a5c77d160e0fbc5cc814a8fbb1dcc3b8814c88cf119c6e347918fba1f8c583801715ed191e5548ac1151e344451a44ff945a29345678ae317462bea119c23309fd191655082b3150d182e1a78e1c8b7f1bfc65942ef85de1fc2290c7bf228911e63ee87e302e72b2c00b8aba810b011471380ef08f205cc04240399d8e00e40fb8b6917ca05ec18e846f21a913ce32986510299132601780311f6e268225cc52d115d12b63788c671186348c68c848689031a0422ac7e90d4213944c0445195b628e463a8a588887339c2418a80881f0f940a6407f85a20e54169807f0f2213d21facabb1d9e293a03fc07f15d1095612a8aee872f2bec55f89e3154d0ade75387fd0a121ffa14cc4291451084e7a986a0837f2a745678a29159a282c54141939b4e2b520c2c7df123505b63408ea4829b002c256413f8c06149c61b40d79a1e0292049cc8f1ac1015e4428907042500ee3f18129030a0f1c32280db1fc205b2015c2ad0a5a04ac06b80ab1dda024c44b4019855a41e2007cf0f11b62264006c94d0905002e006800f001606fc02b801913ce42b401589230c9a3f8c01d8e7b065a377409f85d313be037440b90bb002e13cc4ff8fe516b2079447388a51f3e0c1209fc02b190a248a01dc02b1246015c856803b18ea277a02bc02b0b7d00ee006800f001600ec4b78ddd1fc600644f388172176005c02889ff0902279201dc02b2102248a01ac7f90f5e0fd2015d20d005611f47f1801913ce003c006800b002e13cc4ff840f1fca42b42968457072e24dc3f5907f0726279419282ab006a246436a866d0076277c0a78e7b206606ec5fb403b88fa27cc06e88e311ce2f24452910f1ea900d683f87090f8e1f243f485d109da189440c83608057) (q (ReplayFast.packedGroup 6 0x2c9c68188fe90eb2bec5508a6b1572293400c8afc904b2b545338a9d14922ad400c8ad684f32ba454f8a4b15d629a400c8ab681af040c37e80d6806b040c38b83610f96040c38a80350bad09865308a43150a288c5d18a8283c709e454440358206165c38a86fd0e2e1b3c24c87bf20d240540f182b7099e1dcc3aa87692262487c130889115ee293c5178a89006a2c32130c39f226240541b0826119722a1c25c8a8284c34054898921f073e2fdc1308aa10a5a268a130cda5073e0f0c412852d19421e9c4a180191469078e2cb88cf1a0228440f18acb148e21d455c41e39422078c5708b07147e297c01a8b3a83c7284480a82610a5a36140f148758a5a21d46a848cf919e2c225fbcafb072e14b45854851807e085a299c53310a109e65858ad1149e29b4517827915c92f2e40b8ae69237480c293891a89ff13fc5354aab8fe6188a206c40d14a1029e053806c9423326c54c49a394c62a845538aa9154a2a8c54e863519e51e9e5358a6f1bce29944a18a208ee71ff40bf87fa899f053432684ce8a8f05fc3fe440d902e291a1cfd08315561f8c5874337866e2bd2167c40d0bad071e57e8643161904e65308a8d1346290a081c39f0fd21fac0af87c90f8e28441918063131a41bc13587a70f3e354c3aa84f70b8e174c2e6849316d2005c0e38e370ee61b2408181390f7a3ddc5f38b6f06c104e618481a5059d040e0ee801722b6004474b8547027208044e9863302061fdc49c889f194e326a1cfc7e90fd6057c3db87c71422018c4c6906f04d61e9c3cf8d5309ee1734793849316d2005c0e38e370fba1dcc1cf8e93027128460af80610c4a138c225800100a20eda24cc70909321f243f487eb02be09ac03184e509c62844114844a8a6b2a7c5718a85227a1f9a24cc7090f4e1f1c3f487eb0916057c27b8063093209b450842838a6a0a0c3514b7f8b8e1c0c2348b7f0a1222c25e1ca59176f29444158a46975f01b40a69073086a45f233cca511052291a0cac67911b206543584299853228aa37dc6fb0d890ed61da87ea974f36cc7f889e193c2053243ac0dd066635046818dfe8c5318a443a428f834a13ba109c2df18960a3c3fd40e781ce0514109806c822f045c8768b4a9733360c32c4b8f82fe193214ec711189d0a3e3ff828f171e0d4415b900d0f1619fc37b899b0cb2363414e4b8f851e3f643e4827b0dee45e41f38b7b8d36365a5b4c7e91c1a1faa0e9c68503a50a0e1418269010d2d7e5e586ae969f2f2c5d24a9185820b0c03649f584821f6201ec03d094d26de06289b693bb2edc19049b7869e0bca16fcc4b0fd21fac002815f05bd11b633f86a10f920d847278a1b171e11b48c3499b8cfe327c13d49358ffe1ff48bc89318a121932496c7091fb523de3408e00919b18d44a148758d021fac3f4815f00c609b447b8eb890971a0439b90d1133641bc00087ee908f1a1c37b890910ba312c83786a10fde45940008ea28e531c148ce46298fd22f04272816c8bc33cbc57342cd859a01b22ded00710f916ce00a868b1bf9152634086a10d4643444cd81830a061cca1d0cd75136e1b220dec699177224b42a583150f862d340528b170c062c92004c1bd05ae002416d82b107423d02020c6d710a201047a0452b964a152c0528b170c062b2c59d8b071bc214ac59889910fea2b82295c357105639345a442338e3208ca28ac2bf071d134e1598f111bbd10162968527160a316457943d78f6e1ccc281873684f7150c2a0806c84ef1fec3fe8c5702fe0532112c657171a44620cbc4e50ad1052e1ec8fae826b17441ae80c7023d040e38d8103182a2bd2081c71b13d629f4592854b19f20d541af87c7153228fc56585c7016a2c1c2a480dd13a63b840d18de081572b9c5528b1b1516028e159862c801f0b347d1400d989a0122003cadb173a2caa000c1a30c52312c300800d0206263c38b800f0c32001c0008b0914de2a2c57c82ab0aaa0d7c63a841515a62c6c485899111be2c640c284811639000600381a30c0218a4625800d0206003c30c8717131e1e4c10480ab223203840008a8914c2288c6d19191016a1ca40c487c711a2236c61785d7117221cc479847d026a042c334804301462a42000c601034618a462580e122320dac18f800115ee29ac5168f0f055602d40c488d111b6098445c887311321f1c6e8810b1c86175c06a80d908fa04d40218aff108e1f7c43a812d129100060d1862918960c7c88c86190f2618040008a2114da205c06e8b59031229f446f88e711c21f1c474887311ea175c084866908fa04d40218a750147212c3ef88cd0bbe134c25a85148003068c3148c4b063e446430c860106d61efc1558f37000228bc4ee8995102e052c3e385d7026a28dc3ef8197146619bc43e8c3d10fe14ac31f80a2832f40d433585b281471f7c337887d241e215461e88e50856223c2a88613129216f409682d3014621ea09ac7690fd61e7428e906e81c32ae45328a811e6e289a055d0410205001e0d186010c52312c0068103001e186438b898f04120dac5348ab715ca2a148208ae3064a0aac57389f5136244645158c951a82062446f88e711c21f1c4748873114a23d42eb8007021224c407082770cd211f40558043108e21d4032812d09d61782007c04d24061c5c3e385970f920c8c0268f23226e263c00789bd12e2) (ReplayFast.packedGroup 6 0x28ba139ca7314aa2e8c51a41bd8932040c38a80b10e2e152c09c80931cbe3a0420680b10272024c72f862308522e8c0dd8e7f12021fa461e8a310c022e72049c54b0162040c38a86fd0e2e1b3c24c809314fa2cc45658a5f1676468413981bb067219b40de409382061bf405880d70e2a1c5c24c87e91bc2180450a854b1c0e10a42a788d111ae2ff45dc890b0126123c57e8d5514d5123e4c89210860f1dec2cd854b19d2237c64781b514e22a9c5198abf055a0cec03f413982061bf409c81030e2e1b3c24c87e50a5e2afc4d489ed148e2a04532842903ca0c9c183848f004914be24c81030d9e1c5c37e80d7061600d43f880d70a5e344c54c452f8a5e29f431c8a6e8a5f040c38b84290d9e12643f2852f14be18e4528452f855645a40f2832b11fe3cb43b5430b9616293c5448b0d162e2aec53682ab03ca0cb41958f2c8163035c0588619009a246c19b41df9456149c51740b18ade02c42e185230932040c37e87151bea308c06590690f96059e623830b0fd61ef44aa8a18816341fc2b78df520d21ebc06b81030e2a1bf438b86cf09321d942cb8167157225a457d8af713f226d45678a4d15fa2a845168a6b15f20ce401f81bb134e062444a88971772319c43886991eae0864085842703be0a5c058853282cf14b4297853116162b44527896d14da28bc4fe8aa315762c345848339134e00fc0c48895112e319c461887102cd1ece44881088ecb15bc6fa90690f661ebc29180d702061c5437e87170d9e12643e583230eca14b4297853116162b44527896d14da28bc4fe8abb161a16a40dd803f1c522c244358885118206240b3c1091eae059c448c0db1c451d963d987af0a462ae457d8acf149a2a845168a6b0376269c57c8e29112a16ec0c4886b1772330c6af86988adf41a429180d702061c5438b804b0dfa1b3c24c87650ba21e4c3a489b30a5a00d45858ad1149e29b45448b0d0ade0c9c69547938ba2040c24c8c1f0f9600d43198bed1b1204342b385690c4a3b6a3b2c1030e2a1bf424c86cf0e2e41a406b87250e9241fc61d475f8b1a16445e8817d074e15a23a4cab915f62b3c5438a4d15fa2a8447f832b20fe29aa392c7b30f5e14b45688a4f145e2a246d68b0c8a2f2c1c0da8b3a88ff1d7c57a4093949229346748a54806b126401a804d240a040c37e8035009a024c09ccac11676040c37e8e728127126408187170dfa1c5401a804d01261f9409c862308fe26a44f68a4715020794193848f153600948348eba88ff00d402681390c4628440818717201e1bf401a804d0e2a12643f2847f14be244c47f906904e61daa23fc2ab079e2e94081871708fd04e601a804d0c46227447e866d0932040c36787170dfa1c5401a804d01260c1c28b8139148640540dd906917e22a12183c8a11792319c44e88fd0cda291c54081e5206606ec1938307042904e644e8c8f0932040c38b86fd0e2a00d40268093201e145c4a681388a2f013408187170d9e0cac52f847f902e2942195c8a11792319c44e88fd0cda079481981bb1eae0c1e23f8e7e81272b545338a49156a2a0c56b8ae1055606ec19381e51e5a024c44e403581ae040c38a86fd0e2e126401a9069202a0c1c56a8acf153a2b4456b832b0a5a1f8c3368f10860f00d483480d702061bf438b8499060e2a9c57d8b0b164e41c4451887f1e5e2c62183c03520d2040c37e8717060e2a845358ab9150e29343b28afc860f00d4834901502061bf406b871709320c1c5398aa9161a2b0490991ef0a5a1f8c1ca888f114e22e442a836d0cd644c411d87e90e6e180485f4307806a41a408180d70e2e0c1c5408a61148629fc544852d0fc60062183c49902061c5c37e80d7006a41a418384570cda40cc5278a45148214b43f18cf30b422942183c907191e0c1c296849194da0fd45514307921e2294486887f2096125201ac1030dfa035c38a87170d9e126430c803515c62ba45668a4b15d62a148df81e508ae3684471403591221fa430081030e2a381c1b580d70c3200d408086fd0e2e1b3c24c87930fca0c1c4d6896115aa299c5678a4913e22ad45418ad715a60aac19381e5004a19b42158041112a223c44b8c671792215461e8eef1f621c941dcc6130ea5010621581bb036e390c16b8749015e221402043078fd2180408187151c0e1bf438b86cf09320c1c4ba89c1140a29c47548a5315f62a3455f8b2713de0c9c22b88df11c6239c6128c2f191e230c5e488a5016e135c0db851717250c1e44887e90c02040c38a8e0706d6035c30c86fd0e2e1b3c3f2842921e6234446b88db17fa2ee4461889912fa124403e830719d20ee40128a4c860f040c600842901ae1bf438b86cf14e62b0452a82ab036e45a418384d116d1224606b861902061bf438a8717093222444d18aab153e2a8454e81b515512aae30c8c0715562b4460ac7e31049301e57287e304f12aae30c89a3155619b40da8d3315712aae80a8a73161a2a3c5608a55242647bc3f19169072a223c42088a70cd644c41b687691d05268e5748aa715f62b54593859b20e2340c674489181ae186408186fd0e2a1c5c24c88cf1bc609e441288750b36224424c81030e2e1bf406b8619119e378c38a88250c32233c6f1827910ea166c5558a1119e64022467ca7d16622acc5658a5f167622f400c489194a62a9c5468abf13de)))) (q (q (ReplayFast.packedGroup 6 0x71c26784e90eea2f4c3fe8633078206d467488df11c6239c43f8c8f11d2230c5e48873041601f4106808d14e2294c55f8b19007e0cfc01d81890c0e12241fd8511052a0a5c5cb408d88ae19b4638824f148225445328a6f007e0d140c48d1b021604240468890849f0ab443e420d9466287c51389a7144106d62cb85a90369071e22b877307ca1d543b487ff226218cc69e8dd90b4228c209cc49902061c5c37e80b10fc6024c83f8875006a37d406b8139119d06d65198a1f1bee00645104139827216842d48a3082733e4446f8a150cda21e431140ab88ae3c5c6744093801202c406b81030e2a1bf438b849915a22b3454e87e320fe209201ac0b101ae040c38a871700961bf424c8093027241a40da89b3006a2b4460a8a9c806b04e4081871709321c540258093036a26cc01a80d71bd604e4081871709321c540258093036a26cc01a86330dfa41a405580b101ae1b3c3a481c708921d543fd88cf0c860c2a0e3c13902061c5c24c87150096024c0da89b320d2035c483890f191e2294248813902061c5c24c87150096024c0da89b3006a1bf48348635092904e605580930012035c08187150e2e1b3c24c8ae9159a2b945258a85156e19b409c8ae3009a307c57a8a6906563ce209cc4572066243443f85e08157002408186fd15d641a438a8ad70932024c38b804b036a26cc0558138836b024c29b87928157002408186fd15d6024c06b87150e2e012c24c89b3038e00d2049c0ab02061bf4049800920fe2baa055c09320fe024c62580090162035c08187150e2e12645748acd15ca292c5428a2b153e126c33683330fc60acc6d684d315c6013423f4093801202c406b81030e2a1bf438b86cf0932024c0559069159a2b945258aeb150a28ac53484f5093619b419f803f055608547da8885192a323c46c804d0fb60fba055c00901ae040c38a86fd093202ac56b8aeb187600d40e3813984e62cea055d0150126002405880d702061c5438b86cf0cda02ac5668ae5149628ac5348a9f09ea126c19f803f0fc62f12055c0930cda405405880d702061c5437e8717093230ec0558a43151229fc09c8a608157040c37e8715093230ec049866d202a02c406b87170156293c5248a4d143e291422b85a901ba1f8c2de40ab82061bf438a84991876024c33690150162035c0f280ab15a22b3c54e8a67145203743f183271e220c0a055c1030e2a1bf424c8c3b012619b480a80ab144236b453540ab82061bf438a84991876024c33690150162035c38b86cf03760c9c0558a2f144a04e63f18019243d02ae0f2803f1b5a0854550879111161ed2049c00902061c5437e8717093229c45298ad5164e2ba45468a331876083457d40098a9602c406b81030e2a1bf438b84990126013400480ab02720c1c15b824f044a0a4c26781b50ee610a43aa87690a9e0e7c468920f17ea2e1c32284490c8d0c1e0498965060e1ffc5e9840e860f024c09c80ab001201342a580b102061c5437e8717093218cc2eb8c23060e13fa09cc0ab0012024c026854b0162040c38a86fd0e2e1b3c24c8c4b044a175c14984ff0f960d8488083dd0c661ff43aa882c8157024c02680ab189604e401a8633081b1ffc5e983e1099d02ae2a580ab01ae0f563f5895516d10a4e06b81030dfa126433591310fd21da4709873084e7013405880d702061bf438b86cf093200d480a86330ff632643aa9131073e215443a888f115e484a055c009012601342a580b101ae040c38a86fd0e2e1b3c24c824f037a381c15b84cf0ee61d543b49131073e06d4214854f241e191446880ab17ea112458641b59bd6268a055c54b085202ac90786351e762a3c1598aa88013024c2a580b101ae040c38a86fd0e2e126456a8a49156a2b4456b866d001206d454e87e3104a06f46fd8a82837f0f0c26941bd92761fa402680d702061c5c4b2808716d2138c3d18775099e42f425d41b582061c540268acf01ae2b446258ad30c6a00d409cd10106ae0b141ee831b02fa424a004c1030e2a126456a86fd15ae19b4049804d159e035c5688ab513e21c5c5248961135a152c05886cf1452226c1a2813918961fa45698a670c0206ec78780b5062a236c44c80088273040c37e8715159e035c5688ab501621c5c24c8a9d0fc6209456985d70c6a308c0df409382061c5404982931569024e06b80931576035c48c8b168127152c04981030dfa1c5c24c81bd036a04e41a88c23057a3f1c30f85f70342066c60285830f7904e60498c4b13a606f42a581390852040c37e8717044a09cc5658a5f16762acc51f8a991b4a2142139c54b037a089404981390852312c08186fd0e2e1b3c1398a4715022b0454d83d5144d09ce0498c4b01ae378c2a581bd044a040c37e813901621fa43008817015506d60de80930272312c06b81030e2a1bf438b86cf081a123c1398de10369123e2a581030e2a175c611440d8a962c1c52f8b3b147e127476b866d06a223047e388fd1c7d06f604981391896035c08186fd183e06f41398de10a2e06d640b81b484e72a045608acb15722a6c159866d1bc6190c8ee41bd82061bf40498c1f0272035c6f0852b036a180c40b848f157106d658d81b515f104e624c92048127152c05881030e2a1c5c24c81390126397c7408a150272024c72f80b101ae040c37e871704e606f45278a6d1746) (q (ReplayFast.packedGroup 6 0x290202acab7144e2ad42da8278804714fc29b822d004601541ee83d4841720ac10582ad1559082e4158b1114722ab48bf81e39e1e30d467340558a6e14fc011805501ae0f5202ac02300122ecc29b82130a7e1f3c291822d07820d843e587c90afe1c743fd81c703c601543aa8ea704160a6e1bd882b0535082e149882b15260aac105429b96221f7c59e41e38012084c11681c71f1a3fbc2bf87fa8047148c13d853f0a6e084c116917717c645247d682970b2e15fc64c839f00461c5c65787c922620c8c13c865d18d640540f18a3d14f641f459141e3a34e208c8fa829b1611008e14b859706c21f2438481e3127e3fb48d3802323ea3694411829b9ed229ba14bc7c71f1e1f2a14ac7df162908b611686510ffd08b611687fe84f32adc5138a651af62aea116c27904f61eec3db857f0ca605343fe87c70f96373c116836085272a2c5288b1d0d7e2c7a13cc5430a821ffc329865113b6473a139c77f0f020532109c21302d109168a484711a3d084e13d8867229208341b087cb0afe43ec12e8c450a7e083429b83610f921bdc1ea845c841b09ec3828fd317cd082e8c7820b041a19d452b8a37161e29d419f8f0f1b022e92106c8d910aa241c4688d3f2272287c7878a4e84172bbc5258aed15d6380c54241eb8012356a0e3c00f12be040e16f8628801f3234388919d001e1a0c0e381031696217435084370812212a0e3c541002a004c62685c708c20d542c6859102fa333a081cc8d001245040048c8d012602945018711233a323432b80090126029400786831696040c0f5820b038e1eaa105ca6d0c063d7a0f5c103191a1c448ce800f0d062d2c32b8a3114de071e05a8e1f0aa5040e388919d001e1a0c5a5854111b622640818a31157a29bc19d8e0514de1db46a28a8b1b2a3b12081cc8d0012024c052810312dd059e4158aba82071c448ce8009126e0024049800f0d062d2c3018bb3187a323405290131416278a007c0090126059c00781c71245003e0818711191a1a0442e821d1f7631340078908838f071c0b380091019071e0499013001a059c0818c8d014a1c448ce81c70f9208743518685040e47ec12241c795322bd458b8a3f066e2d0c53e860313bd059e8098711191a024c08181dd233a003406b8a8b14de0aac0de91cd18a22e0a081cc8d01260294388919d0206071c0068167202a2c6c55291cd15ce2c2444785270fc6215489b867512122c720e3d19d00120d546268049046e0a941408e8b205a01b20b3c00902ce252a0dac711195d059e388919d012600340de810302ce40546468009014a44dc484839f036a06bc351866b03d62ecc48e89e5073e071a0f5ca2714ca2aec0e3cf0f0a4e3b7a0dec31f1ca229920dad015036a289c532813f157506d680a882b162228e409f8a76801b1c448ce879706b600320b3cc8d027300248a04103991a035e00087e88163002462040938cfe02c4007809321ce01b2049c0b104ba312c64687110cfe467400480150a8211bc5ef8b7f1b2a1b2448f80930cfe211c21b86308127024c3c68075132d02c633f871101ae02c436440d781ae1c44238867f1aba46742348049001223ac1aa8c8d0d46073c48490152282040c32b8a31157a2a948e68d6514de2c7405a888f112e0e543f088a7187a0db41b7823d0482356c56989bd140225c400b8b090a4e24bc2a98609083a37c2081c009191a1c448ce84690cfe1a8c0d781cf01ae11c46ae804911d60c8c1aa9141202a356c5d987c7002e0a6c329805510562c4409f8a3881af19fc38880b18d46087420a4093a1b225ea02ac693157a172c51385c3156e002456280171576024c5328f0f11b622640588ac119d6015412e87c915360c8c1568e05239502c62e180930ffe1fec55e85cb144e171c55b80090d5602c47f78e570c521c4448440b18d56005c55d8a651e1e234430185271b662b0c4f186752202353a049c0090b960a74109408d857a0b0c86586fa80fb005c6ad40558cfe1a1c6db404d896a41b201ac6870d7601540bf8dc90c9900ae3e78009806a0024015804d00fa308c2e1920280fb01f401a802b1cbe002405880d702061c5437e8717093202342e185370f96059c065408d980e2a7a03ec02b009a00248349202805700d400480b101ae040c38a86fd0e2e1b3c24c802b0fd241a45738e0715d22b345728aeb15c618d433684571a7a1d545b480611782138c3d1808704fa259439a82ea805700d400480b101ae040c37e87170d9e1264049802b15362a9c4f48959148a2a8c5548a9f154219b46fa8a250b5200fc1a2807d14c6404404688cf038e1fac2678393154a13a431a81891e5e02ac46f88e711fa323c439867120ae1eca046c03f0b52115c4ac89a513d2190c6ec87630eaa220c45f90c5043101f6004907f153d00ae01a80090162035c08187150dfa1c5c24c802b15ca1f8c13c8c230bae06f4901402b812600d405880d702061bf438b84991bea41fc0158b0b149e2c3455d8a6d15ee28bc1fa85a9111e00645fe88bd073e33a43198c9880571f8c049907f006a37d417d80b102061bf438b86cf093221d403e8979164e271452a8a35158247cc539803f03760cfc44a8899072a0ab463387b500563d5c10c86731cd20a540f5407d8932040c38b86fd01621f8c049907f10ea00d46fa87150d9e115c09c87eb0726) (ReplayFast.packedGroup 6 0x2b0a178c7bb054a0c6c2a1831d04f607e486c91490a823eec28c82f10a2d14663dd82a5063a09ec0fc90d9063645242a185411f76056c17a851797a6091c16accd500450a9615280ef13b61ffc13d82d522911446532882914dd0b565e98242854b160c13d853701de3f6428880f50a82150c3dd8a3b15e229e41528aaf05aa2b1a152c01705f60f744e382a485ab0cec05a801716260e5415682d5112e30f47878b208a23267c011446d962a2c8c31a8b0488a3208c55d4437817221da212c0251471107655d8527156d0fbe8f6865715cd0ee62798f5100150d9e5918ac9031228f207dcb9b01f5095e12b8ac8867f36945138a4706662a02166caa515162af4518894315f10b0e6c98da900d906ce2d4894282df1844488416d924236ac55840b985960b3203cc56d0c6a0b0c89740418dd6406a012c16f15de009456d833f163e172c5808079014a2c443018b3508ae165c79588df185e245c212841d083618d44c88b2b11ce22944718bc911d2323c61285270202283c4e6897f158a20345a48529243629648bb83671292177c0ca8147011e12c4417804110c202e416881b3067205b45498e1b013a2ab21b3c0b1208618a219fd17702de2bbc03c80a51622149c0128b350f8e37cc6218c7d0d9e2a4c19f83ee83672b1452c8b3503ca305c1b386b2824303bc1ab804b0c3e055c090416f958a05bc5888017169206cc4058b46836706cc0b7c16f0ba21f1a0b7c6cf0bba2b146fa8a9302de29dc1558079166a009456d8a0f139a25fc0a78a590e3a45dc1dc906912be1fac44e88a1155a40e459e839311522f248de86751df60db48198761025204ac4fa442788ae14b41fdc675030a1a921dcd06923690b0e00b8b1082df0d740b44135818e0d742e8804b019235b409a816f0772307c07f89b30586110478d8c0f05e90ee609a835d0ba235b40b788b321c203fa086c2ab0cda0c9c36b8e2c8083178c2ef814708022e2a012d183004900f645d80a4804b01045808025183e29da012cb4700822c048d28a59158a0ce416885d300f22cd450789cd0fea1f2c3e38e5315261b3c595921d0556079433681bb06d600941fd841b162200f41f785230a4e2bbc71484f1120e0434638844d18a900f615581e50772283c4e6836b004a106c5a381bb0cda0ce4391906915de10ac2138e43016e1fac44a8bf920de1fa4633844d09c600f47ab4427941e25fc3a943b9867206dc6458eee80832d1c56285d308fa01e459a8101141e27344bf856d086e11b453b842715de44fc0528b1118ea11443fa900f15260aac0f287c71ca61b3c595921d07de0dac3918b1f004a180c2158041112a225c6338c3d1dde0ee221bc43714ee11b62e98c7c886f109c5778599163d109e6fa8e5305a201e463a9069243906ce03e8b1080f3356c03c81b3006a02c20d9c07923062d1c14a841f16562b1452c8b01002e2c442968a0f139a25fc3f487eb0c020e4c0d98a93006a2cf433783f514ee31f46258b1f155a18d428c91bd056601a467243f5855606ec42a87208367460c5a387eb00f2107c595801716222c041ab8df511920fd45b481b312aa3f341ee86bd0ff9107e37b88c90617306429486f70cfe394c2e8888708da38241d041698ba21f2a03ccf490e0a296437b8b2b0b960c2c21b86cf0a22356c00b8b1115b613fc5498a0f139a25fc12e8c7d21f61ef40b48aad202a40e43e58a77167a47dc1e0917f06462b140dd866f134e2e44420888f0836109c20f8aef0e86229c45980791df606446f845118e06397424c80e981d2429221bc4370d7203a42c8430b8b961ca4601835d183229dc52c853715de14fc58885230d562cac0dd85111cb22b6c1858cc10852180c2d690fb062a19bc59e4511958a1aac5a48e59102e0c2a27fc35701de13fc3dd8ca304f513fe1ab85cb1c4e2dac23884ff02fe14443dc864a89ff1e2427f45118b962dac2388e2702fe192c5f282c70592151227fd0cb0b162e1227ac17f1d6d0446234811116de09ec24c44e9818e2d42247c70506aa123a0dec1bd1446298419d8a8089771c143e3449d8ba2126e1af8f9a89332dfc17e44918e0a0d546268f890092123e5e68cdf04d2076223fc01700fa23ea110c6c704421e92230c07d08b90236160808c80fb002403e44378d121a2c03640b18162005c2f6915b07f7343c0d1429586be1052058c0b105290a163ff8833050a0a6e1f0814c852b36ec14a8b40816302c41cf87df1576002414d409d858a0f7488087fd0a1245e43c5905305123c0c1c883b1013a05021f7c009158a29dc5888a59167a45a4155818503ca342433a889d120e2d244228ba4866f299415583ee8047008c13d87bb06ae0cdc654804a87eb002458f43ef948e380c561433f8f8e18a438e430b8046172c621830a866f172c29b854306ae2492185c0230b962c6c55e830b16460c7e4108bff163d0c2e0118a5106160d5c53785cb18322af40048b1f15a61bc4545853716fa2c640dd831f172219bc58e881521f62c9218fc009163e2af413d8393072a2a9412e873b163a23bc1be825302ee3e94835430b9806008e18580231ab50c2e0118307801223ea175c2ab186d0a668f689110a9e0a6451942a5872241641c4422d8f761edc3274187830e183442c886a8427084c5138dd31441084e109833f0676291a109ca65068a))) (q (ReplayFast.packedGroup 6 0x15121b4c7550eb21fec3b087210ca21c0c38286f703aa1dcc80a8bc706d1146603e83d486d300941b4836115de14643e5476183aa45dc3aa87590ffa0f043b987fb00fa19343b087950ef710945888b1f160229dc3b6ca9316ae2d623b5c19315b50ca6296832905563c523b0c077120907563ac81d50f2a00920eac75522ee43e43fe83dd0ff613cc0ea901300ce1c141aa87610f96165c83f86710eaa1ff41ee87fb21f213cc26a863300fa2fcc156876b167a2c4458091350a5a355a3b5c02b0ec71d5c64b41d5a2ee1d543fe83dd09aa1fec87c84f3078218cc03e86cf03aa1d8c3b5876d17e60ab43bd89cd12fe283c2128b3d15b62cd452c8b11163e2c048bf9135007e16a42968f2f0ccb238c47088c319ca1994244477b8ea6020c90c875714ae2c3c57f88f1146d1db635586f719d62454595476b8ff61dcc87c814d0a0a13cc1a88c230bae1d9438e85931a3e03fa3b2c69b0a66365a3b1c7030e1e19c65938b290eae2caa0ead1770eaa1ff41ee84d50ff643e4279877300fa02c434987630e0619c41a88c230b9a24ec7e381d51f5603e4602467197e631048c9873b162214b433847638d261fec3b990f9029a14143fe83dd09aa13cc1e0863300fa1c7468f876101fe164c3f4860118822f0c349873b203e27344bf8a0f16222b14580917f134e0ab4296889319c91d8603e85d718460f523accb4916861d6437b873b19b113a62968dbe81930d742e880c909d11d663ac8b3a8ea72b5c3ab8ad88b27164c8c64419802e01f4896411b8d0e32f4548808d099611bc08d8418892300e4248472986aa10522fcc7291e1617e42fe850102991ca609d8bbe8e472ac45a08b15160a29ec33a852d1df90bce37081851b0d074639181d112ee15a4179843915211c8e39482f482e718d431e817283a710fc38785cd095e12ac27c81d28a7b1bdc4cd43b38d062d9a177c2ef05ef13b41d982f685df1d4c391853d05de1a9a29ec6850a791d4e29987498ad61c8e22090b485ef13b40e8872305ee1ca63dc8b6715211c8e27681d10ac61a9c818853c8e431fec3fe83df09e51bee377851114f11bbe5328bb3001229ec4118a6e8dd32c442128f0f14ed1b0e1d38e9f088a15a21c6c15b07191afe15584268d7b2b2454b8b3914ba19b449541b395be06cc51e46b78a5a3c52352c66d09a519c65628a5900322cd232ccea707ce264c3c286cc81371ef44d787f90136428472d44ef858213ba32bc7d3147a0ca478a421d8cfe1bdc3b78fa91bf208748c38cc48c9f382c1d0464b89aa405415980511485191e0f281be85370a6c3ff40db807e241c06d464589ca28621dccc5717c60ee231dc5c306ae0d44065463985563194241463186c2345a13bc28509f609da18bcd1f01e60c5c34486cc8c530a040a646238e0207dc36543118f720c4230fc7dd0c2b264c365429f853e1e7a305c3eb0dd117de2e88bfe81d317dc2c8858d01da03a440c45f78f6e2db413d433588de030a0bacaf3183e2c14236865d1321010615983350081004e00981750021004e8eb8175002517c627987fe8bdb0d5c4d544918d6e124201cc3550071178687d80348bb714045c745bd893a476c09a431986a20af418c8c0502f6409a2b7c351057a07f42b74593857a3e243de868900d915be18c8c0502f603e22adcdaf00d9151654887bc895b0d1401f867f18ce12b47088c768a87154c7ef810681b7413c06d41218b9604822a0c66b05050a8e0798c4683a710fc1518b650d5201840e9453f98924664656853d8d0601b2295c2b7171d135654d852b1549036e2d484570a5a230446f8579181a036c26a452b904620ac2958ab08a6317443e6439f8a620e7a0b6cab102da005c6a545338ab6072407f4531802e456a042c3530b920212297c2b1015e0b5a295c00915590f4615988351062216c1e886148a33170c32644a381fe1ef2055c66d0155127e3618550824313fc090409d802e02720c3c0b3030d09663f08258806f005c01b446b8a96127a02bc6d100ad0cae004893485e3030c8c242d98dda0caa112c54b04490b5676291cc85932a448f242a58b3218ea0fcc2c7195107be09b90da83c70af44db401f99a2007a0c5c27b0945052e162814a82af0af430541458ef21bba0a0c53b1ce903fe29d814081870b1c07f406d818601b2099c13300d904de09b806c81e703cc03640bf817e01b205ec0bd00d904f609e806c81330264036409b813601b20a0c53d00d9025e04b806c81ff0b2403640a1814201b2045c08b00d9004e0098140802300440a040f7802203da07cc01101f103d600880fe819f0af406780f50ca619444c9831b0f1205146cb40f5857a055c0c5831b01ea3f9c400418b87ca264a0abc1571fb20af4067807500ee062c23285f121722ebc16c81cf0405062e03b81571fb20af4067818b1e8e0c5c0e790c70405062e0ab80751fb20af4067858f12e6251c63c85da82af0af4067860b01de3f2c1f283e308d643644b9865904063ccc03640cf8f7614dc2a1827b0a820a9418e831b03f207bc7dd914921b2033c3fc8cad023a012c0ab8bd312c5047623285c90b25033e13d87bb054a0c7418d914905e20f942a183dd03de14dc16a80cf0316078c08c811d0b92012a0f1c0170a322c4c5788a79158e2abc5908a3b072a0ab40f1451997c6090a28bcb1d1052) (q (ReplayFast.packedGroup 6 0x10e3ff87fb23060f843ba84ce803709f400d8ec1008509f613e8757142509f63618a17001209f450747618ba2308c09a475988661592062c0c517aa2f5a3abc9ed1052280213ec9ed105628020fac6870ece1ccc3cf81f504fa021a3a9c81307d11d1640a83e8897b12f439a44bb8976029229fc7110a7d1ba64e8898316f119ce3b48732873b459c1ce86e910462afc8c186e9104619cc1ce8d4d047622a43b484990b8643ec62c8ba70a6e2a045608717021a291a374c673073a353411d88a916321d1c58f87690932170c87d8c59174e14dc58d87171516043452844998e8a1fea11dce1507d21ba41ce88a9185e0b446a68fed093232643b487fd078205fc6ea823b0e661cd434685010016133426d91568933256c3a384988e8b1ff41e0817f1baa193411d85010e691ba600b86739c2a0fa21cece150ce60e7236dc7e509eb005c47d439d873a11462288b088887406427a439d991e0e748c187090f921a8c1918ee6873b0e743eb8e150db61ba415682d10cd6110c4ab9182888717442e5877d11b10e761ce87d70db61ba464782ad0e2231e42948323234e2fec22181af1fda1a8c2e1866b11b214b48a646e9a2361ba232cc4390ab21962374c6db191e1f5c15682d106d64604384898f0f92232419186e905aa2c242e18af90a5a3db414146e9991e2fec0d788f7055a307436d85970d861f5c1ce87e505a20dac41189a9148e2b0c13c8a270e8a170c67e8eed1572334c73b46db8f8e1c248c1412380ee01cc09146cb86722942361c9ed1046280235cc01713711a262198fb30ad119ce00b83e88ce31eec7b0827a899719cc15c8854826301c40af815b0262132c0534667817e15a2332c0150d1e0da232cc0c30f7917e6038813d0bfa3c4c2fc44998dd22c7a21ac49908d22dbc13d405b8d02217486886a1030610f421a807700b60da2322c0b90f79186e15e86671521185621c843683a3031c0e84315835e0c521f4c30707d1179e0c483450211151629b85c3210e16440be86c28a330c1c6ad4503821a241a278c0bf0acd026e1a882bd0ade026a1dac2670e6900460bb801085870afc6e582c286d31ccc39b850309990a4e1498b1a85f30d6c6be41158e1e10fc62e811509e106c622681668323117c19041679d56478c46f40838ff613d43fe401d8eaa06440d88d5b05f200740419177002e02c43fd87fd078205fc32680770a0a406415b86cb1bf219ac3458c4b03ba080414a832906d2059c29685e686d30ca46ed83b506d2059a1daca27144628841558f11182d0da65d5836911ce2d6436d4369914a34dc36d432995f22a2c5848a6f065228c217cc755003a06c46ad82718ff61ff41f1817f0f92053418685050d9509561ab8530841714143fd4083803a1f24041917683f714dc2e189f70c8a15a20eac82122a1020e0ea832303620644041801d0eaa09545658a3f03f6082c85b42558f8e1fec3fe877310ce161430a420b801e19fc7438df914be1b1c570844d03ba16ec378803f0a2612244448d2283ab00747a441b183621d8c0c841b1a43206460418b4901621d5400e8b3d0c36005c58887fb0ffa1dcc3e387c9064606446258fdb06b62b1426a83e7056e2a4c52c828b0c9a31642c28aef0d96149c59a86750c8d06463e385970ffa0f043fd86330f921dcc58f8017162210940128a0f12fe273453b81911602193406c852d0a0a0f741868355158a13543658a59072a0ab459a81b10b9a2b6c89a918f1e5e00fc33241b195de180c905419194ee2c7c00b80250e423164577820b1589050e6448d2281ab1a24345806c803b0074041c7f3101a07ea00ec01d06d200748bb87550eb21ff40ea87730ff603543268ea718962fcc03e83c1010603662128b11163e1db458040d5803a07548bb87550eb21ff41e087fb0d9e02c439084f309aa09c41b48255001e1c3c0a183b5010627344bf8a0f004a109459e8a59163e2a4c19f803f0b76062433a88ff056643dc0f2889d1142228c22688a918ce21c410a8109021606bc06980d901aa02a43ec8191048206c413d836d14ee16441c982f8876b00743e74255803a0da412a808300490da65628ac30eae2b0212ac01d22621d648bb87550e4213540ea807d01620da438d85c70f960d8483f833f04aa1f3c0418a5916222a4c293864686d345dc3aa87590ffa1fec279828105161c8400e807d0d9e012438e8c8d0a320d6c11781af06d2095612a8aea86d3050c338913117e2240461e808316222c7c003c603000d020e415808282871d4c56d401d8dee1c0c3b587550eb21d8439084d50dee0754407801d0566438a00ed1770eaa1d643fe87fb0ec213cc39081d50ee60da42a286590d121ee46e6827b0dee01f41da81430e0a307c19f84d50e060f0431989e70d72007405489af1276029c3e2805301a61d7c1c983ef0f1227345078425167a296458f8aef007e06242938603021221b467247898f162f7235cc7550eb21ff43fd876109e61c840ea877306d2151432c86890f721bdc6e68705183e0cfc38186b91e3a01b41f78789105644723c5c73b18811ae68bb87550eb21fec3b084f303aa0da42a28dcd04f61bdc3828c1f067e1c0c3e2875f0b22034c35c4789884a296458f8aef007e06243018527093d1ae660f83ef178645042938795084a2cac01f84290a85151623785870d72) (ReplayFast.packedGroup 6 0xc8c04989b50b36149401e89c5005a00cc0ea4107820e26a20eacd17139a1b94243820d117d041e04989b51362166c292803d138a07544e086f7020e26740788e8f139a266425688e31da1041e292802d005e02d40838869041b2ff476841d58202024c4da89b10b36149401e89c5005a00bc01984290a8602d44ce81d5133233444e686e5090e22fc5fe878c83ab26c42148093136a166c23e803d138a00c401680330dda121c46088c7185e222c72a8d2304222732049c03d138a00b401780330126270472c89ad03aa26544d4820d13321bb411489b10b6a10a424388c710e6179c4de4229935200f44e285c317fe273441589bc841b07544ca803d138a39644d68031005a00bc6298705041a12444ce8c59134206f44d882ab0b6a3e1a0eac03d138a39644d68093138200c4016802f09fe172c60f89a1133a0aac24d8999064e1bb40dd8fb4812708a404989a906a2267401e89c509fe265401c89990dee19fc21a89ad005e306462c8597136226f46e8886f095a208c4e6800913a9024e1148323007a271437b867f006200b40ea89d50012024c4e68999137a396460c89ad0b2e1a8c37881af1bde222410a41d584520c8c01e89c50dee07544ce84c9114621c428987c683ab1f9401e89c501e227340ea89a88a2708a4191802d005e165c2e589bd132a1216084818913510f3e01e89c5005a00cc07889cd0de2144c4cc8c33090908a601e8f7d138900f62be803d136a08a41e789c10daa1b5c4d6913713310f3e01e89b50afa08a43678c59136200c4016802f18261f243e389ad0646165c2e586e3132a2664809829d134226741558f86845300f44da857d006200cc1e7866b0cea19b44e489c10c0a1acc3aa81f913b21d6c4e6870911ee1e7c3e487c704520a0a1e7c031005a2d8c487888b0c0a27041e78649079e2d8c30289c1121e229448688c50afa00f44da8643189a18a44d6464386460d542644629807a26d42be802d006618a21e7cb630c0a270448688c5007a26d42be802d006626741e7913706b626b4314cc5b0f9626c42cb8e6a879f15f44ce8b630c0a270448388fd121e00f44da86ab13320f3c4d083511846190c62d85c7035e26c45f889ac879f00f44da857d183e2654452888b006200b40178333079d181648788a5111600f44da857d0d5600c4016802f0c0a267414e89990c5208540d7864313420f3e1818305056613544d48d23079e27341dc89d88c87307c1a88c5b1f8d18a601e89b50afa307c4ca829d13320c8c19987c90f961a7c4d04605921e229448688710afa18144d8862913421324191832718f22662314c57d007a26d460989ad005a00bc72f9013132a266405a85b51ae11816445857d007a26d4018802d18b2316c3848711064627344cc8d23135116764b284f2890312044e8457d8f222742240c829137909d6328827483f31fec3fe8ff309e505be1a981f8801b1c448ce800d06b6073c29f80cf128100f63c489b90a5a00bc019859d0f2615f446f8c2f137a120401e89c10da21b5436b89cd135a26640048051210231d44ea899d136205bc4ca403d8f1226e4296802f006616743c9857d11ce229443989bd090200f401687c70b2e18144cc86dd0dc627344d68b81132a179c4d446058f920c8c8098c4f099226722cec9d10eda120436989c10dc2266436f89ad0db2273430289d9007a15b401880330fd240d433581cd136216744be88e317921ad43aa87fb0f3a1ff43cf877309f618a20e6cc29039a13b2302c4810f1226e42968031005e00cc321857d11c62f2464189c90e36274436c86df0da627344d689c1100a1d5c4ea44818f1226e42968031005e00cc24089d50f2615f446f88e311d22f2435886b30cd619d43aa89c90faa26f43988605217d1e4e31a89bc89031e444e88789137214b401e8031005e00cc24089c90cea1e4a240c79113a21e244dc852d007a00c40178033090227043368793990e3c623c8c9bd105226a23c4c78913a2005c4ec881113511e2e40a89a88f13005c4ec871b937a204c4e684fd801220244ea403d806200bc01986cf09fa27443c489c118e2243443f803d139a1c544d6871b1372005c4ec89bd0b4218f42bd471b89fa274401e89cd0e2a26b401980310d9e1e244e08c71121a21fc79789bc807b26f401980310d9e1e244e08c71121a21fc462871b133a19b427e89d10d5600bc3c8878b1e1a15f42d28635132a00f44dc478b8a5a26e400b881313b11e2627e89d10d9e00c401987090e1e27344d689bd0b421e4445f8bf517fa1ac43d78ed08e3713f44e886cf006200cc4e08c71121a243c462888b0f1227343c5871b137a1e464d685a11bdd1e362b6859b12f91e2e4e086cf006200b4324478993821b3c018802d0e2e19264cc8f57135113f63c58789133a1efc32489b90a5a1b3c018802d005e00cc7688f1909fa238c336834111862f244e089990d661c3438989cd135a1e6424447898f121e2e2d189bc8f131efc32489b90a5a1b3c018802f00663c6433a866d1392270416f876d93aa206c4de476b8f6e1d9e34286830ccd13f63e18d491da10bf637c867f08d20bf436484a5198a066c27e827b11610a4e1498a6e81370d443dd87b7013602544a347639a961f8c58a47578d0240d2362c85519251b0e58880091625082e38280838d0e1de4362820b0105))))) (q (q (q (ReplayFast.packedGroup 6 0x3dc1d3847b00a516d63fd86c10c2d16ce0f28ba51e5a0f045d683e88b4f20ac0124265818e02fc3418264818f17441ae80c68b371d543ad87fd07d10ed61da903c87db46ac1f64589969e2e520e9c3750012422a08acc8d0012074c08a804685470a8c21c863a8b0f0cac00484f51fde1dca151c5370c763a64151404d878a01322c0cfd516050b063128ba109d9073638981cc80bb018402e41d185824482063c0c703a23a1407f457f8b2615bc07f457d9462289c41584248af701dc0398fe8828700240a1407980f22c02247c48f210a01220a1c82b044a1b0a087c33f163e2b4c0878a31157a294401f81428aeb19fc69c8fc31ed5150e5188af91516037464844f58c9a05348ac87fe89871e9c53040d994ee46f406c4115822a074a21bc4370dce26ea21bca590dae2cd21b8c37101fd103e55a8a65148e1b8c0788ac084432b4c3718b1a843b19fc68b876f043a3dcc27c822086e307c42d941ef87c6103a0d5c1cf1efd04ee3938370817b1a0c34280bc826304c429c84f50c3a454c7484131827604c4671861d09e904c60d580b90a7205fc0be85eb02623a420d5c0b9027601d429c8f8102fe0e440f781ab0f7904c609d838b1e0e130c153813100c50aee7eb843703dd01c6038813d0bf9036e15d82b901b5149608388548a272c8458191230c6a005c589410d821a22721f2c80907d109361f2824c8903120443d44fd80121f9459a866d09591326707871102050f3e1e781c4860b1b8c18244ad96560024597430588ae079406e85a9066627cc78c88e70f623dd213ec0dd06660c1206dc27d0dd100b6016827d01b50f46016827d07a1013613e802d00991296016827d1e81126e13e802d0eb910be016842e890f00b413e8df0890b09f40168ff4804f09f40168026884300b413e8420800700b40014481805a20da21ac27d005a33921f2c02d10690f3e016882e864b00b413e8b76849b00b413e885a80cb09f40168064841b09f441c404f84fa013a0e2c27d1099058e016816282e72af40b98ab88383115c2cd8c248227044c3798a52834301ac26f8664833b1e8c8ab808683131af459740e9841a2cda02cc1a10336062428c80e900b245dc0e0819d20010166074818900121f3c16081890a3206843de85230012005c0e481af038a1b3c38181d520fe360c8a08c1f21f60fbc407824d16222c7c5958b3d0c060162126c82b062508962128b01119a2c7a0eac9cf15a5071600b81a10336005436487c71aea160423988811b05070628c91771672067637e8c9c81d3062428c819b01d206741a88fcc833b06240748c4b22ee0b0428c81a10f7a148c3558017039206740e083b91b06420409a82570086071473687331a9907163fe839102f224c2074c2c1031214640d087bd0a461aac0e2819b039207040ea8fd501d245dc840804b019203e415b8257099e08943fe87691a99089628c817f1932353207ccc051df20f9407c41d58582062428c81a10f7a005c0cd81c9033a07046c181d5180a160c61141d58a32005c17484d5044a09341e081d485d302c48218032849b1aac898866d20d61da43a58b1884532a2c540882b10462a4c0048a96844b14643ff84f30afe434c3e585a722ed075660f833f0a46146400b81d50cba31ac8bb8225171a08a45458f67152d08a635582b309a6483c82881e517de08464118a4683ab1aac00485a7012506260d0819b039206740e082c1048e4514396907f002e312c339839f031244c40b687bd0422148c6c187750eee13cc0a687ff1daa0f040ea42118582066c0d08247228a1cb40c4816d033a19cc0e4913120fe005c625839f03821ef43fd87730ffa148c6c1858907822f8c8e181d583aa08365578ac714b637ec54a41d59c6607545ae8829151641440df41d59502291c1268de883133184622876f02fe17ec3de86cd0b0e19320b6cb1b1dba2cda084c829222d041e8dd8aae81d3002427687ed05d21f243e585cd0e39024e3e487cb0b8e1c7202fc719094900f602f836880671d8c0b640318dea1e72016c9a9005a1202017c70708d21724074402d805e00cc04989b5005a2ff44de8031136214942cc8210805b00b44d44031807a27140838881135900b64348107135a024c4da803d138a00c4017820d134226f4016899523b6267415583250606228c43f81090b3222044d84109805e00cc2bd8d730c7a0752016c02d005e062419785a50211083610689b110d200f44e28107135a024c4da802d005e26f42cc8229133a476c4ca85e718a62662114c20d136221a408389ad007a27140178dd10bda2652106c869007a271408389ad0e06024c4da802d005e421412a8999132a26f42d285e6820f0834083878b13b1041e106810708fa024c4da802d005e00cc00b89b9137a14b43c985a10aea238c47388c310e637bc37286f1138226641e7818d133a26544d4833b1c5508360838093136a00f44e2802d005e00cc4e689bd0b4208344ec80171a2e26e42fb83230a5a1e4c4ca857511ce21cc242420d939a13f44de4107937a26c408389c10852024c4da859b0a4a00bc019820d139a00244ea8fdd11a22ff4108c5751cce1e4c0ea420d8852166c292802f00661a5c46088bf185e2ff42a7865f0ae9041e0838995012600f420f89c483ab1ae44ec4107807a271408383231efa27044d88429020e) (q (ReplayFast.packedGroup 6 0xd4460280d3021628f40b48174821700fc2f340f7a2ee045c07b87550eea1ddc0a684f30ffe42341f084d502161b3c38b87090311042e26a9177022e2ce407b8769168219d40588ac915be005c2288c59080a1f1c3e4865d15e6165c2e58a3d06ce042c52e800d131e2fbc325920e82170c8c01f849f016a29ec1a88647152d03de8bb811716722b2456f8b23002e1fec5f187fd0e42194c27981ef078213540198281152e1e7c38b870914ba0f24597832d11460b64336887114f643dc60f844d147a0d9c07b85bb007e042c3238af30a9a085a08bc6fd0ede2ffc63087fb17c6194c2c2861e81db14dc2e1801708ba03b43bf8781029a13cc1d390871b7a032c7d3841300ba36bc6dc904681db117400b853101da14dc2e184e509be032c2b487311b5e1a3403640ed9d9209fa01cc03903f61a3434780be807300e487a83a704e500e600b827f1b7a137c39891af0efe13cc0a680ed17d90036006803914f603c408b40398e2209248ce8a3d1592003401c8a97065e19fc00b845103662bcc59182ab1c0a04fa006c7110492467451e81b315e6005c5648b2308a2003453d8f0f11b622648aa898f07722a5c26a83950905092600b845103662bcc2938adf164616b432e8ac908da09248b988df185e20ac5a380510a5247e20d9c269098a005c22882af160a14b42368b2315be1c4417c8a3d0b762b248b98b3911be404c14e8a9714f60aac0d98ab1038606145a04269802e11441578b050a5a11b45918adf0e220be451e85bb159210e415d917311ce2294809829d0f8e2a5c8b58559036609a215dc249055f1c4462c426987823e7c55887fd057624c2124c711043a45da0a8c07307c23fea03cc079163d02de0a88012815f02bc05b83ce841b2c7457f81f58c7a18d41f4801708a100b63f2863322ce05cc8c188fb104632640218af9005a1c246a6402d90461f9447d86332306326458e81f5200219d400b8b090a5a135477f88210f920c8c1068a6f1d8a0e743da889d1132090c4c788c914a2469c16a908115a608840164243892a0d7c229420d90461f9447d86332306326458e8675002e2c242968eff189e3f6c5288647045107d63f288fb188a460a0e6cad30f0e2c6a05dd02f088e141c398400384861efc13489d7039a0d0483b85a316b616ac5a98597017610cc29d8149163206ec0fa85690152000c4818899129a0b6a001c1cd0f7e09a44eb90770b46165c5ad8b530b56052458c81bb0dd602ec1fe897108fa2d5410687b109b2000a106cb5b20ee168c3df826913ae073405d859716a616ac0a48b190a7610cc0fa856901523b0c5848f010a5a15940dd834104120b5c44788550d2e19b432440038f620abc1588699000610b20fac1f50f7e165c5ad8b530b56052405d87d106e61a3429d8433228e005c3b48731098236720fac59716b61efc5a980bb0a7610cc6cd40bb8ce61efc13490770b462d4c05d8ec50a4218943214149887e1dac6c540bb8ce607343df826913ae41dc2d18b5b16a6165c32f80bb163a05243e8873f163210fc65a8d8a82930d043df861d161214b478081490ad21edc6c58b19037619bc42a888f0c51052620d843f16321bac0dd866f0d8902ee33981cd0f7e09a44eb90770b4616ac5a98b5b0b2e02ec31284ed0c3a092458480ff0a5a3c04333841b087e2c6437581bb029219ac3624149a1820da205dc673039a1efc13489d720ee168c2d58b5516a62d6c2cb87d106a603fc05d8b19087e1d9c6c540bb81163bfc4b8810103ea06ec1a082d705a605241d280bb10c61d3c10643539dfe0d043478d8b163206ec0fa82d3137e0e4c55288ef06fa01ac0a985ef002107d610487bf111e07d48a38b1b002e19b41a9465f8ce61efc13489d7039a0d0483b85a30b562d4c5ad80a9017e197c58c81bb05ae223c34b8b1d228a092631284ed0c3a092433246978f7e41dc2d18b530e7e19bc3e8861d161214b478088548ce71efc8ea465f8d0a362a324cb1b163a07d637f81f48c8741bc150462985a6185e1c982a086a721542968b0885431fac8a242398f6e159a0e6d13b0fa241dc2d18a510fd21efc13490770b4616ac5a98b5b04720c8c1a98a8b0c2e018429081cd0c3a2c64584852d1e021cb412387eb0e320a84136906f0f3e08cc5528d650ede1da40ee88b709a508e65ad87bf0b56011483b85a3157a185c121823904da20743f587d084731c6415082388c2f1efc5a984ed228909a683b85a30f7e2af45a9881d20fe1f4211bc23504d208da228c45113fd18163fa871d119117f61e0859a88a30024228453d8b5a2872298cdbd13ee311c87a8b71237113e66de84f913ed123e1168f89091d11462288b1485f30d7c298427f8a6e170c6de8d9b0c5d06d61058d4c822f06d41ad81cf05f2039408b804883871a0438886a30d42070c21c80b9094503960e7871106b608d411c827f1d1e03946928556811b14f404687bc8a130f743fe850912ca28240be81791c890fb664c83ec8bb71ff42ed873087db3fc43fd83ed0ffd13264af84c880ef01dc039864c8bd7360c6d743ad8fd21cb412387690fd624ec4c683ad0b93137c81f402b805605b227cccb1188d12be03a8073088e005410343ed87da1dfc0f744ab80da23e4813447b887e12ac25784f91e862d921d3cbdb188d03de29b85c30a8a0ee42c880611b3e) (ReplayFast.packedGroup 6 0x3c607886fd230503c607881b50a9608ec0e0809f1a9a005c3bc8687024607ec36340f1828a03c48c14145836a05142a5823b005a070400f87e506c2345c40f83ba836b051411d802d0382007c30881b51d1e091641180e0836b06d404f423b813e045c8c14123802e048c36382011f7e3f120a2c145013e08b46308024845b207c00f41fb851e43720a2c01f013e0514622823a828b05fc0e0809f03f60f7c12e814d061614040a241fb82fe3a9c32685cb21f630646a641c1813e07040fd83571efa17846a641fb8382027c0fd821783fe08b410b880083ff07fc279422d8f061e1484c81ef029a2e14859827b1daa0cd42ca40cf977a13cc06781ef0f06085a067c351057a051c6348ef9019e2f6210bc1ef041f0914238827b062e16520fdc1c1013e007c2a59119002e1f9441191770ede1bf420187c71a2e175c19185bf04ee09e20e0c1c106a207ec191809f041e152c2cb8017003e1f948c18187104609e20e0c1c1041e152c0fd85d70f921c548c1420f83f6174c1078f09003d083e0fd85d30b2e0704016809f003e152c116881f004a083c4f788df1152085a11dc81f004908b60e0809f002e114400f86110d262e7446888a70e8e009410bc18709aa35344118c990ed2176c24c87b714ca263c7b1420f86ae393401241fba306027c0c3809f1846005c00f854b0fca263c3e38df304261c5402a41c18382027c5d38d4c8383027c5d381df0382467a0efc823003d070604f8017003e152c3f2892d0e122e343e48e5f0646061c02ac82300a9061e2849100828f08b427f8490825b1bb429e408f811e051c096409f87ca007a027c33303760baa00fd183003e2e3470a8b250a96013c0528d0508a200b457c801f0e2a3bfc3e38b810f92165c5188323157a061c1a8813f14de3b1404f418794622be42a580a508a2351c4b88a8b0aaa0374631894300a2237c4738a5120a230bc47488a504fa210c69d85df0bc60c0c1e680ad0166100415a84810259013e36d801f1dfe38545928bff009e124c2df404f8ede393c68b883b1b8e1ff4335868b07820c34145832913d6080200fc54b0fca2af400f8a6f22362c7c0278a3107de2f3c0c388fa836f2df42a9418786760e8c2a5801708a234142938f691dea1354155822901bf44041ee8c610a11013e00f911b163e29bc55e8ad30a963e1400b84510a4e037c57c81870e12013c29486cb11922c6c0db8a511516115c47382ab07f622942d98b1c830f152c00f8a6f22362c7c7c280df002e341455e83a315a62c640e08b1b0dfa232414a8b1914de2af4528833915a62a2c1558e6f163601de37e807681bf045c2e5884902420ee426a849504762272027d11b163e1f9402788fb022e107a027d11b163e152c7c281170bae05aa00fc01f009e03c488d8b1e809f007c55e8eff0a96029458d84510a4e446c58f87091f0a24b4028816b1516221c528833f0bae0ee426a85410c8d007e55e854b003e029458d84511a0a446c5698b1903822c7c29386d50a962df44b8805114a2307c51883ef168a00fc1a288d7030e1d3c3a888c3009e037a0e0caf9005a264200fc54b003e446c58f8d17022e2ffc1ae85d6803f152c58c801f16e906de016890a8367152c1f7882b065e208c006800905661f8c301852715b608940078b2b0c5a2cd46298a7722fe02d477a4145828a35320cdc3ef145228ac51981df1462180c316419590562bba0c4c66d19dd056e46c8056819b0af41aa916f1a4a056c3fc80cd1cb6083a0bac3190591059603288ca821b1734618410b8cda140c69f40f7855604345d240918af6193a006c00d11f501fe2e98f8a801b03dc03f8a5d189e29ec006910d15e62c8c00b865d08a2101463a8a3d1222236c43985b1016a1f2489b80670646419203fc0f7001a005c1048091152e3f6c53d810b16721f1c3e488c90b8e17341918a3d159245dc32e915f11a2236c44c813f09aa1c8c156854900fd04fe284840c821703dc0488a971fb6003400b88811cb219742f691f9185e23cc00b800d1cb211b44408f830cba042c5914091801a024459c8e4f001a3964582801708da22047c1865d1646114451e8b5911c223d4085d17706ce14342df4091802e114407b8405001a2c8c4c381e50f8e1f242cb85c70b9a174c191846d160a19745798a3d16b2037446f88e711c21eb461788e9114a23d4564836708d6153c4a485df04fa0c0c334809102ca10041e582b509d6093207bd1eb001902be0cd820280671edc15e80171a4a0bd40ad8d9f22e20ef43bf82671f9e1cda006cb2315be03dc58285a1002e1144296846d22ee00cc057800d00a22cbc0858b3922e634bc36a866d0f92263c4738d3d06be22943aa8d6322d5042e8bb80af00a229ec006801708a203dc582852d18c2082c1e080b1131e0a5454b82ab0cad02be52e803316462b7c07b8b050b42005c228852d08da45dc5648077167245cc37188df11c6230c5e480af04ae25942da87550ed24782057cc8f185e03dc58287c715be29743718d2f002e1144296846d130e221c53d88c90ba22a5c32e8af31ab21ea40ca81b70cee070426b80ae80ef1dbc62280770b6900ce5918adf01ee2c142d0801708a214b423691770d9e1c5c38486fd14ba2cbc59c91730cda34bc05588e71a7a07740f288730eaa2a5c3fd850915921354019801914f6))) (q (ReplayFast.packedGroup 6 0x227413782ff03ba20ea096c3e107be05343ba8bd30a021cd41bb87ea80cb2cdc5818af10a4e20ac4c187df0cea04fc2428e47107e23cc1fc83cb079a23b422b845b0cd2019404f88ca824f312c8a2408f81b6091c3968c61045a2d4c289836b002e1ab48a28b210ffa1ffc3b487751262117c0b0817917d6023c1628107a1ae3de4190408f94f22cdc3fe8769167e19d400b8b130fbe2c0c5788527158e2a5425f82ab025a391c41f83f3079623b422d8e61064a252463f808e81b71cb4123914501b605947538187036a049c59f8145020e19d459b4127802e1da43b981f9029a1a3466d8d2c820f1cb406d8187158e2abc53c8395152a0f0c083801716261f8c57885270d5a2c844c18b3f0a4a1ed442f88d1115a049a0a2c14515e106d657881b50385061e06d8af10e5a091c8a283ad028a061a0e1c01716262abc3f18af10a4e041c42f851316062b1c54a83c30d5a2c844c184bf14f20e542428b37086a00d459f41b58cd606d459f8675028a2cda0dac7690bb61fea0b2caaf158e036c54a83c3020e1cb400b8b130fc6091c8a28b2118c2061c25f812d98c22cdc6868a9515e2260c3ff87fd21a613cc3b48b03167e19d424240db8e5a091c4b280db17c6278206dc72d048e259400b914501b62cb43f487eb02be18ac030895509c60af45cc8031025a1dd40f7814d0ffe05f418d8321069a080a096c7fd0f3a1c340ce40318ede00c206dc72d002e2c4c57885270d5a091c8a28b210d26036c2f08c450ede31840e08ea103de296c27d85bf15ba04b453c893b0339036e5a9851316062abc30b872d048e259400b8b130fc62bc429386ad228a2b1c5908b37036a26443368a5b15ba1b5c00c8a79075a24ec3f58b3f010e26340b2851d00d2238446e885f0f46153c152904f0eea0ffc06d816102990706622876f18c2188c28281ee836b2abc30b872d002e2c4c3f18b530d5a2bc4581852d0a26091c4b28ac716422cdc4c8866d15ba1c640e088ed0bbe12c40b28b3f0ed21cd476982630f3d05963f188ed0bbe23d40da809f078e12d40b241c18e5a005c58987e30d5a2bc42968247228a2c8403488e110be15446b982ad0152034c53c8c3f0fd21fac8b7898d0436122a0dac7e3130623b421a809f1292177c15c84b70e86121a0b2c82b07f20f140b28668830f2a541d68b3f166e19d4578872d002e2c4c29387df1c822c845638983155e041c29283c30f6a217c46888ad129a049e29387df06de0db421a8127025204ac11e823f048218dc3308420828b31841e0876f0ee6311431980171c822c4c59f8b2113062abc08382b7132619346b78b2d02de051456e416f88d220ea0a2c527173a01a43f58393086904fe5788527030902f605e90ec81e300245c440bb8f0213ca04fc4b30c12177a042c08502de09ea027c01f156e460c84080378fca23ec00f8ab7006e170c55c802d0ba22ad48c18ac1157a0b4400b84510faa14b4797804f11be2afc1ce870909aa1f2409f8a8106c20aac0e18945158500de55a9183003e2adc55e8037148e3e1400b816b08a21f5488387cb064605ac55f8ac119321da431987fd0782013c29b8ba701ee2a02027cac10cda005c2288ab90a5a115c2d08c1b107e2a04156818709a900de4b59182804f110421c843f0a6e005c34087bd017600da00fd183004e027c028804f0e2a2e3400f82bf081a051412f83ab07521474225401f813e013c5c6802d0a962e0488c80f10382005c2288527003e13540da8c990ed2077e15b8547099d06d64118ab91502289c56182e50cea2b020a2c40d0e2a133c49885fe809f009c2a5804f028a05ac3848fd0828b3534027809f004e32643b487fd02fe133c64c84fb0a021da43fe80510e6a17cc131819c809f027c0278c990ed201566d984f31a421ff2027cd4d01e2007c7ff809f004e014460f81c1067e08b426a82d1002e1144293801f009e19ac114801708a21f54159821110a6191c0f28bc9081e2114269404f8e12009c0b580510505009e02780270382027c00b801f0a961f948c1816b045a2e342e581bd00a9048e1938a46809f06d40a281c1013e005c228801f03be013c0fd87d50a4e18443a38a9315b60aac091404f809e44dc01341fb90462afa027c145036a256c0e0809f002e1144293801f0c221d1c549802514b2013c51c41df836a03c475841b5813e009c078814503be07040fd81b4845b315c5f184f3053507ee1dc89fa83bf19ac898876903f106d604f801708a21f54293801f0c2241f442a88d1104606d45ce8abe836b289c5c08ab4828b009c07881c1013e005c22887d50a4e007c3088a7314e21d1c53b83b9171a405453381238b5a18b2013c01f103e077c55c81df024600940a281c101e200b404f801708a21f5400f86110b3206d401381fb13222afa0fdc7d50a4e18445478b2705562e7421488d1241e22e433588b70bbe1da474640279582166400b84510a4e2ad463a8a47157e2a044ae8327004d06d65398a71170226445334145803e44940a280f1200105160a2801f0b32048c0e0802d013e005c2288611036a115c0b388230836207c29480251b322b0c7b386bf148d06d600f822d004a2e047844145a006007a091c1c1005a007c3088244804f0aac287866d183606ec46c87b510aa483c22d888511be241c44c88d1085618fc2978613004d) (q (ReplayFast.packedGroup 6 0x15942e88fb31d120e32021c03d0022014c75a8c110e660eac83787b90d1a025c68a403d808600f4029c4df0e6900f60088043037200f2021ceb501fe159c2b585cd0c2a075a01ec7330022018c75a80ff0f721a0442b862f00a500468348043070a004407f83831b52025c2518877002605dc0ed8053026604f401e84bd0c5d014e11c856b0b9a075a01ec01300860e141c18da9002203fc09e809702ee076c39a84cd0306137c2b5401180860e0c6d483851d361a3c29c803d0021010e1e08013045205140bc805300863a6c347825311de14dc0ce866500d63ad47f983d700c2137426d87551f5a359c1f480090fb637843bd89530f1e1fdc2628939113e068405b811103ba06b41558fc102460bfa0d6c82b14c902de74d8537002a2f9c0f8870508e6125c05b85cd0455068674d85370026150c7bd849d03ba04420cec2530341010e83480431b520e0434687370086131c47d80bf87c20f7c005404381fe014c0a280b90c8a02fc397838f033a41a400688fb1ace13342808042833b41a42e180b901fe191405f872f071e014c0a288fb1ace0f7c279902f0b1902fe0fc906907c20f7c0a681ad01fe02e402980130e421fec27d81ed071e092c10380bf014e03f42e88c43033a45da05fc0bf0abe07ea103c0ff02a603f405380c100c6139c2b081fb852e45da0f6c1ad03d907e60d688fb075e13b43f781ed86ee1cd20d6c0ff0c8a1a1c00981db07c20c1c8d5419781fe05ec07e85d1032e054a0bdc5c31995014e625801300a61edc16181db07c223ea029c2bf1b52004c74d8db91b22156c053817b035a076c39a824b06ee014a0edc2731f4906b639785150756137c26e856a828b005c29c8e9b028a23ea0c5c07d01bf353400640138026146406f9176802741a4009415381fe17442784151893a123a0a3c82b1601048658e8b1b15f219d48e94111816e076c3f740f3801244a205bc68f035902860068009086e12b459386dd14a5004e009809d801a01fe00f8fec80e7007c6394023801a007c68e4013802602740098023058a01cc28c83dd0ffa44040a8893080e7068c28f4013802604840a940138346008c03f80f300e6051c0508203002604847c9835707e1004e0d1801301430f6405b4013828e008c0d1807f01e6080c09082c500260c8203fcd831d39004e0d180b7028e01cc03f804701e6008c00482c51e62004c153838b0e5641bc3de80a113b610c488091aa81e701cc041851880e701cc09086bb0a3101ce09087e90346051c07987b70d1e1a346258073001218148ba8111058a004c39581538ffa1462088c7e9058a029c0a987eb0c560de41bf8bc106421cd405b820281e7051c0d18023058a1ef46c180f3022204861ee851882230b144ee40f38346008c6c1800900e6051c38e80a10822102c08880f306ae1f148449027094e1fa403a91c68223068c0118d83014201cc004814707b6181481340f3828e068c16280131f260944101407383461322011c0230222027401185c70222068c0908d951d361a340c580f305e211940f6807307b604dc72241ed80163fc432d412184f6094c0d087e88047008c0f6809d813a1462011cc4b004636540a3812103460b145d88e9b0d1a03cc3f58b6907622f0406880a706f20dfc19088b50e6907b612e8518828f035c4c7800d003e404c5da41118e06051c08841e3803e003400483d2813b002404e41cf9f923ecc34884a28397135455741c587d22d320abc2bd063a3ee44a3411d857a26340f181ca81df055c0f780ef0ca20472062c67f107a1be40628670825b1da409687fc83874274369832319021aba0bccb0908a2070c589415182f205420e1c8291575069e3a187410389052e07f8759034d02f60e780bd18dd004e1c483910762004a05bc2c505120a340a58389016e0c820dac7ff17a607ba083c3dd058a1dd4498845f02f2041a0d6c2cb0359069e07f85650ace10ec0608062828b18740a280b90bf1061e5458229152a20a45404165856e161a0b0cc5d0a6e170c17680ca8293253477a41458c3a07b209fc01f152e00243108a9281d319d42fa40658e2e0be2026c5cf029100c68a282470e5a00c415087e920fe272c5578017162625541c98ac716421804276825b04d609b40328c611a1a2cdc5d68b3f0cea023c07489650ffe053482a8161160614b453c82ad0fc6260c127885f11ca10d4303804d0bbd03a683f8c61166e29e4156801716261f8c3fe87550eee03a456e84f70d9e12e42f88b0281d33ba425f8a95002e2c4c3f18a79158e2cb40748a5b0466077410381a7037e0694296858081d338c4893406589da09b4133826b20fe272c4aa8393002e036c75380650ed20ed4399841719b5036e0f7808f8be62f4a032cb3f078218045578ac7097e3a9c032814d201a05fc622808f166e19d425f8a9514f22abc156801716261f8c4c184d301d2217c0ee8233086a474428985c50a6e163a047c0171626148c2968b030b2a163c2e285c10aba0d9427b8049082612bc353822f0e3d019654a83c1002e2c4c3f18a790eee455c3cf80890e321c2c37f84a114b62cb47508b3701ee148c32340318e5a005c123914516421ab406d822d0a262d4c04783c107ba0f841ef814d025a312c00b8b13167e1f7c54a8af10a4e2b1c53c84bf0556019462284fb0a0a00c475088d9241e) (ReplayFast.packedGroup 6 0x248c7801d03ca0bec00084d5008646cc5af8b3c808700242e1898b003a000426a82b300262f84004820918b21c742e1898b0a6e463c0f2800109aa0acc17d86af121e2294177830301a602dc87e88d480270bec58e8d650b11004610482fb000213540088af9002628c409a8023892a0056537839d1139004e2e1822103ca082400084d505f60404009810e8023449400a882300221b8c55a40158b863534411869302d6109400a8907172a2b0a00ac425000213541ce901d0e7a0052009c16b1a9900461998823156a00fc56185c3002200740b591068023079400084d505661abc487888b114a085418181af01a602dc1d98d4c8003014c009822900e60aac0118001008600445618ac1009e2af4523800d064e0024562858907820cac3a94053802608a403982ab05a2008c02180010022018c0d1861902f205cc5618ac1009e2af455b8053030a00340708907001231d449e406380e6008c0218063009e0032031c0630b9a1744011800100860044004807d02f2025e55c817315862b045628a27156a14b47a74063802608a403982ab0046010c00080110162025c006807d02f22ae40b98ac315822af433a87cb06be018c513409780e6008c021804e80e7008c0218013000208a40398009001a007c55c8ac114ca146455b8051002e420409a8a470e4a2ad41828a2680e7008c5328c4b22ed008e011807322ee312c5d940738046146400b81790086004c00082290012003400f88231fda400457c8a6f210214b4028813515a629441828a308047146400b81790086004c000801104520aac011800901e2003400f88231fda2be458e90810a5a2b4c4a28457084e237c52889f3029e469a011d177004641a48a040238a32152c01140638b4a025a030c5cd0e1e11ea011c01f001a312c0098001002e0044021832b07821dec0bc80b101ae018200acb29018e28da000c011002a008c0008015008600440098229003a018c29b85c322ee460c62d8c4b005602841b08bb3004a2f740858bb680c7004400080150086004c0319115003e003462583610125018e008802500c601cc0064063804a004400a8cbb189600940d181790002010c00880b1002608a42938293005620ac19b400180023234006801500c5000600080150022445400a80110047002406f4001834605e40218011002a44c405880130452149c00f800d0012312c0008b2914ea2c7459e82ab0c0641f443e8a37187a172c4e18b9d0325000600a804303c6007c0068001189600240d180430022005489880b1002608a489b8f230fda0e4c5d981790a4e0aac31c819a802b029c60980150172002411680228173068c0bc8043002202c40098229003a463c05c8c4b0df61f3c15580bb15de2cf452c85271ec902ee895852700c20cda05cc00d003e4502053c015001e0272030c0610a4e44aa030c82b0525005629b85c3014e005434184390282366c05c86a10e12018483480ba80c315a403082648177106431740b98b86029c29b84390ad2366c3418db91f65029e29b8fd7014d02de2e185371751029e29b80a7236e170c2b480b922663162053c5c30a6e010c5f685910a0a428c22340918cfe024204bc0dd016d01c62fb863080d700b42748af880af170c29b817b0ad2111420385448087010c035805711f501ae021917680c700446a64043a0d2010c00f800d01ae01ac021801f001a0a1412e80110012312c00980630fd60ec40388bc7004901c679283611b8203443e487cb0e060b3a035c043003e07ac0064043808604e40064063883e0d847be404380222bb4021919b00af1bf43b782770f39010e55b8bcb07d100f639e800c802300f4006801f00223fb201ec0430a321c8401e80bb0ffd010e171804280a72adc3018abc808700440d186191896002400982292282356c5d984c90fd21fac0008393006a00ac021807900a5010e0218bdc80a7009449940438cda0aac0218ab9157a291c2cc81e5064e06ec77a849b00ad010e415837b07ea294201ec77f017d0046008906911f61da48bb40119d6a03fc01e824b00a61ee405c80110b861cc45b884c11b36018a008c03d00a60e1c05c87b900223ad40218251049603fc009873116e2130426380630016366c2e880fb0ffa19540c0815902aa15aa029c0111d6a128c343801300d636a40a9803d049601c40a584f908ea03fc2b391b7018221dc2b28a1909c2014c397804304a21ff432a818f0a1606040054071a0d2004475a8da900a603fc04b8071014d025e2e180111d6a004c6d4806b02a603f40be811080d70044029838b1d6a03fc6d4803d0496057c031806b012e029c0bd845f0223200c28c40b78a5a423c2bb4097807a004475a824b09da014c07f8da900e101ae0088eb5007a092c27680530716057c03180ff1b52004c03a806b00e3156c68a406b81fe065c0534053807a004475a84a30d0e1cbc07f8da9008609441258133012e04dc031814d02f601ac27284e30ad21734029406b80223ad4251868701fe36a404b803d049604cc031817b04a204dc0a6872f008608e42b585cd09c2014e23a850b0ffa1952021c251049604c473e905d029a14046368071070e388201ec0111d6a00f402187b917d202e2021cda9027a0e4201ec0111d6a00f40218da9012e0e42021c043007a004475a80ff0f720afc05c87390812)))) (q (q (ReplayFast.packedGroup 6 0xfc0518c190cfe0c240fe84a30bad004e0168b1f0076008c55e801502021efc0098361015620540e2801722ee2e9c58e873b1632304c151805c8157146401d801500460404009821706c1004e0168015000214648bb801702f20ba4055800109aa00ec1a88229056635940168b1f00462af400a8a51068a2c6c828801320fe0b7c5738b190a4e1a92055c5e10626023637b867f011900b6004800d003e2b9c01685192102045c005402d8012003400f8ae70076008c080800115f200b447d801702f24204055852d15a60d442d482cc81570024006801f15ce23ec840803b002a008c0808abd06c201dc01f403b80761462051c6f70cfe0e82035c2bd135e12ac4a3403b807601ac573801f001a00243e487cb0146171c0558f7d21f60c4a055cae7003e00340048b1f0002135400b81790fc6008c00a8a5102022c6c38e81c7163a0b74114803d00b9028e0358ae7003e00343e587c90002135400b81790fc600ec00a8a510046040455e85d70e1e1c0c58c8b1b00ca00645378fc7057a02560ab8059012901ae01d80150046040455e800118b61f243e58af90d9e165c2e68ad300d6002437e8709001a2c6c58c802d059a02ac01f81dd180a03e40ba406b8f96173462d87c9163e45dc0358f7d0bc24472035c0150046040455e871d00ca1d9401f403b8a32005c0bc852d0a4e2be462d8ae6802b146400b817900d600ec00a8023157a02dc64680a30a4e2b9a05bc06b007600540118101001a007c57385c318ba04347cd871701d9028e58c8101191a44dc20a83ef163644dc5698c8d15ce002458f800109aa005c0bc87e30e761fa458e8601174e028c09f406b80760054011810100020d6c035800d191a2b9c16a8bcf112e30f428c801702f244dc29383ef036d01ae00a801f15ce170c4b591a3007700540078711001a007c62c8ae6802b01ac38b87c900d60024006803b15f2000426a835506b60054121406b95f200ec58d80230202000426a8b1f00d60d5428c801702f21f8c29680b7001a404c03387c90f962c6456985d70d9e165c336845720fe3b1425c80bb107d02de57c800109aa007c0168ae7210a2b4c2d48ce911be0e743a38a6f0a7e2c62035c519004604040008af908a6228c43f889d045200ec00b817900d60194006406b8002135400f839d00d62b9c537837515a5019600084d5002e05e43f18abd004608a419782b31aca2c6c57c806309922c6433686b680772be40118101157a25c400084d50e0a146400b817904161f8c2968b1d0f8e1ca46298597045235942298ec514de0b3406e889d11460e5401d869d0c8222a443f8ae706da0dbc886824102562b4c22783d0804728c403282950172008c58d80b70a3102e60328f231461019601180650172146400b805c817314640118009146202e41ae85e11efa0c4a05cc02314622c6c28c8c1f016d01960118a3100ca1d8406391db03a5019651885d114a2008c0048425157a00043df8a6f0672019458d8815038a02dc6fa856d0a6e08a46b280f70022428c58c4065946217440118009084a019460c8b1880cb2af43df873b102a2c742f081c4804728c455e800d00ca008c58d801f15ce174418f40659462003400f8ae7031a019405c402394620034355802281733af42124023803e2b9c2e8800109aa37d463e8022816f28c435580010012109405c889d11be241c05f80b7092902fe0a7852918ea242c0e680bb8c6634c205ccaf9185e323c05c814f0a5231d47038ae716fa283205cc0090d562af400b800109aa294405b80630992422c58c89a714dd02de52886dd00122be4355801702f214b400084d50fea0d5c6fa860515a6381c0818457003a2c7409082591ffa243453782a910fe2e648f48578807f000426a801702f21f8c0498af9163629445698a6f146214b4110803f08ae16a400c8b1901322c7c05b863307da34c410686750f3604ba05bc5a908ae005c0bc852d000213542b98f4f11be2c741ce84c90019026600b81790a5a000426a8009001a00b41ce90a88127024c41580f11669024e0498073028d024e4158093013201cc2124099802e05e479788e31792230c22b85a10a5a000426a87e310460034004918f14b229dc00c803f095a12242648e17003a342a049cadb00e70024411800c806f005c0bc8abd148e2b0455a8a65157200dc797800d11c600244618ac51bea36d451340538ada00e400882290016014a02ec00107a9015600b81790016000426a917703aa2ecc1568e5f042615f42dd80532282149c05a86030291014e62d8c5905461c7201ec35118b61f2c7ed809302ae160c5bd40398f9e002e004800d00fe002c3848c5880170024006801f1fda0024006856d0a32400462d8011045218ec62383a7061e09d40058ff11a99004617d801100860bec0088055004f005c00085370b86014c646803909f20174013805702ba158c31780cb09be36bc2ad868d208d009e2e18711004e058201ccc8d031a00e2008c011007a01cc04c8c8d1785029e4158a58813345dc039c5c3001205ac06f403d95f200f40049125001900f657f82fb160200f4031c00102c9004610482fb0022010c0298055850e2be2029c0010a6e170c0298681004e3f546cd85690d4e067c0d48b330131014e2e188d30087000464c876900aa077a008c2fb0002004400681650412) (q (ReplayFast.packedGroup 6 0x5e4840800b0b2e170c2e88015131e08a48ef8fff002214b422b80990985005600380130126013c37d400b80120034007908102d61f1c38b800b002a010c6a64015800e004c0498036801f002404e4007802a0d74003800908ee0034013807e800f0054003800f18ea0d7475f908a801f00544438027001e0074006801f19fd00760ea86cf004e003c00e8015004a001c0099141105600ac64b8c1f157205cc0744027802a03240a7804a802b001c00a80270072014402b851900b232340764059801e014402b880f00a2015c007845d05c6009c003801500a2015c0078461002647b462786cf02f244c400084d5222a149c0ea857d105606cc595822908520c54066405180a2009a02bc027002a01243888cad01c900f62dd8ace8073009c1ad8015001e001c009851918f20144627801702f244c400e917703aa15f43678097005620ac58080790a5a3762019c01702f1009e00a800f000e004c00084d5004e0034019800b007208a4159882320022b0c33a921e8073003c013800d006624b46a64033804e45da016c5a51451009e00a800f0162001c009800109aa002403e918f004e08a419f82b30a32018c2b68039002200b420e8ac3148e380c562402d800213541598009003a0f0c01681e5140e45b2016c009014d009e01382bd06a2005400380091fb61c7434d85330f79009e0048015000e308c01e85d6802b00543878fdb004e0024840809c804f0054007800722ee14646098062802b00540038b27001e037c003800f01e50056003802d02f200542a5802706a20af403380951f8d009e4f5802d02f20054293800f016208a400391310002135415987b5114a007c0068009004d00b6007818a802b00548f8800f15da2ba404e8009222500562ee800f0162001c000801506b60dd46168c4d1456165c30c8de50a69005600780151496294c52b90811c5d009e8d491b50e7641c200ac229000213540078015078604948d88ac321021cec8de4015867e000426a82290566003c0038ba511422f2400a80270139005689887e5001200740508d3e801f004c00a809d0012003c0ca8ab6801f001c00a80a502f2149c0078057005a027401980090fca000426a822905661f8c00989eb014200ac02c8ac5157e291c02d866d03ca166c1e084d280b30024000805909a9016e55f8189148d003e02b800f005a27ac19f40578002135401682290566001c00a80a502f21f8c007801323da015c301852700da01a4035832f00b501b60078049002a001c016809d0f2e040a02dc007002a02940bc80570a4e004c301800f23da00b404e800109aa08a415987e30f7e01a4035805b028501ae5608ab50c5a2afa034c179033628d202dc22900021354293801300121f8c0d9803900b320ac27e864714b1015e00a803b82720272016c02d06a2005400785190f962e9c2eb402d800e0054052800f005a00cc03380a50bd6026c7b1403380021c3c02d402d801e00540038351013a0024626803c802b005483f8027a10245da00ad07f001e001c00080150a3245dc028804306a224b47b1806b00b200ca00ac0070b86308c0138518801f0d740b4835d000e003c23b8ebf18ea422a007c519002e001c009809d0012009460f84c90fd2381c300912b105601ec90c4007802a00ec003800f0119001e00a803b001200b401280070a6e170c6468e5903a2164c02b875f08de01b2003c02d18a600ec0048b2b002a009472c8adb15de10a421280130b7625fc00084d51982296403e81790c06149c00388d700d2146446180cf21f638f43f58229237a2cf43318393056610d2016c03b0012004c016882b101d00b6629802d002a046c0bc801321f605c47b8402d802a00b472c85370b86316c611805701aa0b843de40659572051c0094015802a2ae4009803b0012051a01dc015002600348929177022e146200ac015013a15b400a847f0c3205e4009800109aa002401d91190a32178403285d71832308c407822910560892032c0090a3200042f0847f002a15b42778179002645043018c53007615f488c84d50fc618640fa87bf08fa1c0c7ed82290286008c3f38c6312ba2b0c55f867b11be19f450d8c2f11d2118c879809f011610ba01dc009004a15b4009841f0a3220ac2f08db6802b11fc00a85e10a31005600a802d9bea16f200ac013002a16942d08a27146e28a40398c0b044e1092011c52d1286201a00ac56d002a034c011856f212203fc5cf857e804700540bc852d002607d42b6800109aa08a406e8a27146e01cc112873d001a008c39d8bf680471bdc33f853305ee1ef43a48a9105ce10e4662401598a615b400a82bd0afe15bc33f84a2802b05e40098d7311ce229400084d50f7e08a419f82b31bfe223418081c515860f046308ac50e762afc177917680272af40168b1f01462084006907f0a3200ec0518351002608a40168b1f0002135455e80150046040457c84531042003403285e1002e05e429688a310fe037488c84ef204215e437b844d1435028e28c8abd002a2944016800109aa005c0bc87e300262be42968a6f22ee028c58e85e109922c6c00c8b18814700b455e801514a22c7c00084d5002e05e43f1801315f214b453783950046040476283450e762c6405190a30e1e2b9c16a8cc9111e106c65291611635028e55e80150076008c08083610026) (ReplayFast.packedGroup 6 0x1844148ac3144e2adc3a18991156a00841a5800d0e32017c3ce844d19e9018658e8a31157a2b9c3a1834900433d2c84e8571124e02cc26580ad004101763c18f730a0a42ba02cc6fb00af002c02b81ef07c60164016405b83de1e0c0ff820e80b30704047893b010d015e630802c80ab07fc7798803204a3e740a640258b3a06d200ccb5d00320cb40124053855a33da028c5dd0c55013e2a5829880831f84020402180421292026c34f0239011e3b884668087180c5ce403f86b202f201cc76f1add00c623e860a805335e40e540179c66072a00ad0770029003633c802480130d1c01c8511067a0024560802b038200b2004c511067a2af401c8009156a16e4005802b005a259400b8179001e06d42798ac30c662ae43ef867508ae14b4006883f12620ab46bb8a9a80130d1c004871900590026004802b005a1dd42ff4009868e00e400481f30a220cf41a18a27010a2ae44b3800b001a00b2004c3230072144419e8343144e00b4014800b001200aa014c511067a0d0c513832300720d1c0148045046a08dc0ec82c7063900a601685e901d6261428d8029005500361a3803906460cf41a18a27001a2b040fb90cd0055003601c833d0686289c0758075064600ac00b8179001a1f040f790cd0a5a2b0c3b9831b03ba1f7c33a8755055231ea000c001006100f60008126807700041504039800212fa01bc00102d900d6000884e805b0004123402b80021cb2013c0010ba900960008a5a80470004563401f8002176200ec00106c9006e00083628033000454a401580022c0a009c00116a50046000871e801f002c006c7eb0fd200340968769002e057c1db826b04ce023c399868d19b61cd2006c12d0ed224ec3f587e90b922632005c0012289002600b804d0fd21fac81a815f0f721a1431580e71ede2552003c2b31e222232000c00109aa004c003800f0452003400a82090032299455c8173001606f45138009156a00448868ab68023037469a8f37016a183c1cc839b0036167a004c0190016289c0078007001a05cc55c8a65002a08a4009847d00122adc2eb8f370c0612ec0bc400988fa003400c8ab90026002c51385a5001e08a406e81730012000428c91771a1e05e42968d73056e238c27a8bc90ee61d5400e8ac1002211241cb401d800e0064532800f001606f4114800d1572289c06e80130b4a35cc47388a51f6e07740b980150012000426a870504160dc40118abf0cfe23546fe400b8a32005c00a8007003a002a00cc0130012001c006800109aa003c3df8019038a005c41580d8803b053c02e40198012203400940158a320074006800f002a006460586f70cfe1a8421c80908033005400084d5002e0024003800d001e036400c8abf0e7600d456140198012001c006800109aa003c00b802701b1005600c800f04521aac00084d5002e05e43f18009000e003406c9015002645dc5d9882b00222ae45238abf0a5a0794193866d0376056a008c017001a003c2648062801b1464006809d002e0054006c519003e00345608009158a170c60c90fb1b6d0036006856d001e08a435580110a31007e009801f1056002452c8c8d22ed007e0078009000e0824013802506c2316a006c007001e00240099137003a22040068c5b0b4e0d82006c00f045244dc523800714ca0c9c0048ac5003a14dc2e38ac123061b740068115157e03dc2fe810a803b146400b8007003a2adc00f805d0019007628c8017003a002400f882115dd003e007854b0056029400f801d802a0032007c00f0a32085c016801d243100b600e8009166a00ae28c8217001d007600780090d56007423e802b0a3200b401c803715dd00e628c802b003a1aac01c8027156d00e6007847d005a002401bc5c3191a2624076402d86aa300a015c519003a11f4355800f000e0154009401d8076002c355800f0012001c646801d022a014c55a874515b500760078c8d0b861aac00485190f8e1c740078c8d0d5614dc2e180071bea2e9c3f486270d12030c0e7856908362f1c0048007000239e426a400f801e11fc0bc400f801e01fc00685dd002b001c02e400f801e001c377400f8056003c00a90850012004c00084d5055a45dc0ea814f1a1e404c0bc801d0fc600dc4158bdd157205cc3368457005900de00084d50fc600245808079226a13f4016c52d107d00ae0078015003300243e74015a10a127402483550012001c382857502a1003e6fa800f000e000426a80470426005400c84791582299452382ad009e003428c801702f200dc2968061157e19b40dd894f0f69006600386ef0026002428c80a7002a001c023800f0012000426a801702f200fc3f1852d00c2009c59a80191655009e4158012802b0024032400f8a3222046fa80150dee1aac2f08013002e05e400480df0fd2180476c81f50a5a003c4038cea803b007401e8a2c803b1684016401584aa005c0bc800901061f1c00582710f0607bc68680150fd23b64300852d101e003e00480070026003c00084d5072a0ab40048cc1002607542be882b12fe2cf452c8b2b134e06ec44a889318ce10d41fb8218802b19fc32c86a0801f06b453b400ba2ee0026004800d003e3fb400585190dfa420462c800f131e01da007c009001a002c37e851918b24204041800700e208746a6400b8a32003c004800d000e004c00084d5002e))) (q (ReplayFast.packedGroup 6 0xb400b800d002a000c01587e90c021fac1c9800f000a1bec0048033003224a43e186cf163a149c3ef8675241e1ed420d889919561aa200cc02d002e003400a802b0066149c00781851639005e0028f4d0df500560038b1a801b00445734007800619fc02f802c8007000401580110006001c0068012800f007401080050012001c00d892717fa24a4001802d0056001437d8c2f0066008c6048527001e00940da88b7007a18cc1cf88d9055a3b141588ef11552180c021804d02c5001e00e80110056000c003800500121bec016800f004a1dbc0e08d77002a044c3e189270a2e2d8400b40078fe6148c02a877c800700ac00f802b0066004400185271ad1000e01580050df60044003805d0556004c2b6803300921f7c2db803b000644c400488d910aa217c44e888f115647246b485af1c862c6401681a7045a21940148e19072a018c0718052800f00ac0198019005600cc00887f3000a1bec00180070042149c004801b125244c446c802d045a4052003c77d0032002400d89292262001c46c401b80ca0072003c2ab000d000e002802b0df600cc0088003009200d4009803b077e01743ef802f0042149c2d78b1914a219bc41383f5045a0e540144003805600cc00c802b0066000c0108527000a002437d8011005a31843b78c45045a016c5f18773202a006c4c9816f0226012c3e18929185e323c46c874d0b0a162c75782d50c06013a001c02b006600640018061005900663ef85168007004401580050df600243f9877d000619ac3d8802d18c231141e081e907c2110c02385fb0d9e1c0401381dd21ba1f0c00d804b01ea249c7578b871f420bfc1304003802200ac3f9877d000a002437d8033005a31843b78c45078207a4282800705562364001889d0d9e3082003ca8110522a2a002c001005600440028007003200d407783be800f00ac00f80050b2e00ac01980110032001c01a83bf007e00c46258d690a4e16bc01c889d092900c601f82fd0df210f430d898d0189001e00c80050b2e00ac0198011006a0efc024803b00ba1f7c19880312262312c01480210a4e16bc00381bf01a6077482888270e320d6402282351b1e047a018c011000a00ec198802b006601243ef83bf189600a46b485270b5e2c643378827037e07740b74019800a00440094005803200ac002800d804a00b2002c00d003200c415e802b005a24ec0da8965000a06ac8bd80870406023c06d81908063006402b802a803300ac00f802b001a00cc0108527006200b428b80370fd224ec62587eb002e263400284e30356112c00c86cf0f8624a401c8109030900e658e8a8b16362a941598184806300ac0068039005900860088d68801b00ac00f802b004200b401282d100b20032010c021005a312c28b802b0fd2180401980110cde1f7c00b8d690a4e019c4ae8a8100820acc52388d910aa217c3da920f00b624a446888ab11da10ac211803700d61544082871901520d640228069035e00c43a187eb090e0e4c09d85e480d308d417a81a50aad019e0158033002235a429380170fbe19bc4148a8b066201041598a5111b2016c4948065a13a00da02eca850b5e2a2a024caed0b5e2c7201dcab70b5e2af2011c5270c1a2eea008c0110056007e007802c802341fc008802b00661bec000802d0a2e002483480690fbe0074337801f0a6e17040128023030e13cc869828b05020f040b7803701ee017438c8678803f005c1568001005a00cc00a801f000500760108000802b318403081ef0a3616fa008d07f005600cc37d801120d20e7c000802d0a2e002400b803b0fd2019403382ad058200dc367867500050046000907f00561bec0198009005a145c83487df002e0ab4036803722620fac001802520fe00b401d906912aa2f8c04485370fd213b4160826d04d600443d1877709e605343ff802300de1714257801d0091000e00a80030a5a2dca036d07f00561bec0169069002e0ab401985170fbe00246308c450ede01b401281c1002a07bc00181130a5a14143e18d1f062224a407f81e080db00b46308c4502fe41fc01d906912aa0adc04083e680cb19fc03240698fd21fac276826d1dd1019e29b87e90fd62f8c276862504da09ac04483b30f46111c3bb84f3029a01bc3ff40659afe1bd44c040638fc604a4884405b988a1dbc0308701053e13ca02ac05503fe016c061880308de42642ca406198c214ac6224023a00a163a00cc0190522008a024c22f04621c64024405d8eee1e7a02ac05b00a900e6747867f0dea38ec01c876f0d42072486e82011ee601747e187a1091a337202fc6f508a900f60da81071aed00c612081e70331003600a800d00432c644148abe801b000c6a69131001a008401b800b20fe35a43f487eb131a138c26881b502be3c94625839f0c0218cc4b2893b069e00cc29682bd187200c400b8517007a013622c842302cd00f60da863312ca00cc2968743007a237c483857701a60c7418d81c301b61d5404382230f3900f647488d912920ae42434031869e0af44948927185e2ff469385770152034c102831d0232087c057402180661b3c369803120c61a5459c8b1b15ae0134022907f0fd2001431a84e315d618040d884a8801b003400fc6d3006d003689880330a5a000c005803720fe06d43f487eb000a007c3198601007a26341cf801709c6) (q (ReplayFast.packedGroup 2 0x1fa40af8001000a00cc008801300a208b44aa40018002000c01580050df600cc0088009000e00b400787eb0fd20e4c3008015001a2a0455b8ac115860aac29387df0cea0bcc90787b5148e106c44c870d1999003601680151052003200ac02b0fd61fa40af800f000a00cc008802500a200f44aa400d9516) (ReplayFast.packedGroup 0 0x2c015802d0fd6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223161 : (runProg 6 (evenMask 217) (s2223161,get4 s2223161 0) p2223161).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1596 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  intro h54 h58 h59 h64 h96 h112 h122 h123 h125
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223161 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3262 u123 123) u128 128),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z945,(R Z3999 u112 112),Z945,Z945⟩,(R u1 Z1647 1),Z2329⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3500,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1144 71),(R Z4064 u96 96),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1814,(R u121 Z2519 121)⟩,⟨⟨Z527,Z3782,Z527,Z527⟩,⟨(R Z1345 u59 59),Z4128,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u71 Z1999 71),Z2680⟩,⟨⟨Z735,Z3932,Z735,Z735⟩,Z1465,Z2198,Z2847⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u64 Z3279 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z982,Z4016,Z982,Z982⟩,Z1698,Z2363⟩,⟨⟨(R u65 Z409 65),Z3577,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1202,Z4080,Z1202,Z1202⟩,Z1842,(R (R Z2588 u118 118) u122 122)⟩,⟨⟨Z578,Z3840,Z578,Z578⟩,⟨(R Z1374 u123 123),(R Z4144 u112 112),(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R Z2061 u112 112),Z2698⟩,⟨⟨(R u65 Z828 65),Z3949,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1493,Z2228,(R Z2908 u118 118)⟩⟩,⟨⟨⟨Z163,Z3337,Z163,Z163⟩,⟨Z1022,Z4032,Z1022,Z1022⟩,Z1736,Z2393⟩,⟨⟨Z454,Z3653,Z454,Z454⟩,⟨(R u121 Z1251 121),(R Z4096 u96 96),(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1884,Z2632⟩,⟨⟨(R Z628 u69 69),Z3898,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1390,Z4160,Z1390,Z1390⟩,(R u121 Z2104 121),(R u54 Z2759 54)⟩,⟨⟨Z873,Z3965,Z873,Z873⟩,Z1534,Z2251,(R u64 Z3070 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3412,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4048,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1774,(R u64 Z2441 64)⟩,⟨⟨Z493,Z3719,Z493,Z493⟩,⟨Z1298,Z4112,Z1298,Z1298⟩,(R u70 Z1944 70),Z2656⟩,⟨⟨Z686,Z3915,Z686,Z686⟩,(R Z1422 u96 96),Z2158,Z2819⟩,⟨⟨Z903,Z3982,Z903,Z903⟩,Z1576,Z2298,(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 Z3267 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z951,Z4003,Z951,Z951⟩,(R u65 Z1673 65),Z2334⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3514,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1152 71),Z4068,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1824,(R u121 Z2528 121)⟩,⟨⟨Z552,Z3787,Z552,Z552⟩,⟨Z1350,(R Z4132 u112 112),Z1350,Z1350⟩,(R u71 Z2004 71),Z2684⟩,⟨⟨Z758,Z3936,Z758,Z758⟩,(R Z1476 u125 125),Z2209,Z2854⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u64 Z3283 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z988,Z4020,Z988,Z988⟩,Z1707,(R Z2376 u112 112)⟩,⟨⟨Z421,Z3591,Z421,Z421⟩,⟨Z1216,Z4084,Z1216,Z1216⟩,Z1848,(R (R Z2593 u118 118) u122 122)⟩,⟨⟨Z596,Z3859,Z596,Z596⟩,⟨Z1378,Z4148,Z1378,Z1378⟩,(R u57 Z2072 57),Z2738⟩,⟨⟨(R u65 Z835 65),(R Z3953 u96 96),(R u65 Z835 65),(R u65 Z835 65)⟩,Z1512,Z2232,(R u57 Z2923 57)⟩⟩,⟨⟨⟨Z189,Z3352,Z189,Z189⟩,⟨Z1037,Z4036,Z1037,Z1037⟩,Z1744,Z2420⟩,⟨⟨Z466,Z3665,Z466,Z466⟩,⟨(R u121 Z1258 121),(R Z4100 u96 96),(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1892,(R Z2644 u123 123)⟩,⟨⟨(R u6 Z650 6),Z3903,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1394,Z4164,Z1394,Z1394⟩,Z2112,(R u54 Z2765 54)⟩,⟨⟨Z880,Z3969,Z880,Z880⟩,Z1538,Z2258,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3432,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1095 70),Z4052,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1780,Z2457⟩,⟨⟨Z504,Z3733,Z504,Z504⟩,⟨Z1306,Z4116,Z1306,Z1306⟩,Z1958,Z2661⟩,⟨⟨(R u7 Z704 7),Z3919,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1427 u96 96),(R Z2167 u122 122),Z2834⟩,⟨⟨Z916,Z3987,Z916,Z916⟩,(R Z1582 u96 96),Z2304,(R (R (R (R Z3205 u118 118) u122 122) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u64 Z3271 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z970,Z4008,Z970,Z970⟩,(R u65 Z1681 65),Z2341⟩,⟨⟨(R u1 Z376 1),Z3564,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1158,Z4072,Z1158,Z1158⟩,Z1828,Z2537⟩,⟨⟨Z561,Z3817,Z561,Z561⟩,⟨Z1359,Z4136,Z1359,Z1359⟩,Z2022,Z2688⟩,⟨⟨Z792,Z3941,Z792,Z792⟩,(R Z1480 u125 125),(R Z2220 u123 123),Z2858⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3319,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z999,(R Z4024 u112 112),Z999,Z999⟩,Z1720,(R Z2381 u112 112)⟩,⟨⟨Z433,Z3613,Z433,Z433⟩,⟨(R u57 Z1226 57),Z4088,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1852,(R Z2618 u59 59)⟩,⟨⟨Z610,Z3868,Z610,Z610⟩,⟨Z1382,Z4152,Z1382,Z1382⟩,(R u57 Z2080 57),(R (R Z2747 u118 118) u125 125)⟩,⟨⟨Z847,Z3957,Z847,Z847⟩,Z1517,Z2236,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3375,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1045,(R Z4040 u112 112),Z1045,Z1045⟩,Z1749,Z2425⟩,⟨⟨Z473,Z3707,Z473,Z473⟩,⟨Z1269,Z4104,Z1269,Z1269⟩,Z1905,Z2648⟩,⟨⟨(R u70 Z667 70),Z3907,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1405,(R Z2140 u58 58),(R u54 Z2771 54)⟩,⟨⟨Z889,Z3973,Z889,Z889⟩,Z1545,Z2265,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3437,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1110,Z4056,Z1110,Z1110⟩,Z1789,(R u57 Z2496 57)⟩,⟨⟨Z513,Z3749,Z513,Z513⟩,⟨(R Z1317 u122 122),Z4120,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u7 Z1974 7),Z2666⟩,⟨⟨(R u71 Z720 71),(R Z3923 u112 112),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1453,Z2185,Z2838⟩,⟨⟨Z928,Z3991,Z928,Z928⟩,Z1589,Z2313,(R (R (R Z3210 u118 118) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u64 Z3275 64),Z35,Z35⟩,⟨Z977,Z4012,Z977,Z977⟩,Z1687,Z2353⟩,⟨⟨(R u65 Z402 65),Z3570,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1181,Z4076,Z1181,Z1181⟩,Z1836,(R Z2565 u58 58)⟩,⟨⟨Z574,Z3833,Z574,Z574⟩,⟨(R Z1370 u123 123),(R Z4140 u112 112),(R Z1370 u123 123),(R Z1370 u123 123)⟩,Z2038,Z2692⟩,⟨⟨Z814,Z3945,Z814,Z814⟩,Z1486,Z2224,(R u64 Z2867 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3327,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1003,Z4028,Z1003,Z1003⟩,Z1727,Z2385⟩,⟨⟨Z442,Z3620,Z442,Z442⟩,⟨(R u57 Z1234 57),(R Z4092 u96 96),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1875 u5 5),Z2623⟩,⟨⟨Z619,Z3883,Z619,Z619⟩,⟨Z1386,Z4156,Z1386,Z1386⟩,(R u121 Z2096 121),(R Z2752 u125 125)⟩,⟨⟨Z858,Z3961,Z858,Z858⟩,(R Z1529 u96 96),Z2240,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3384,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1054 u69 69),Z4044,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1760,(R Z2431 u112 112)⟩,⟨⟨Z480,Z3713,Z480,Z480⟩,⟨(R Z1294 u58 58),Z4108,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u54 (R u6 Z1924 6) 54),Z2652⟩,⟨⟨(R u70 Z674 70),Z3911,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1415,Z2145,Z2808⟩,⟨⟨Z896,Z3977,Z896,Z896⟩,Z1571,(R Z2272 u112 112),(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3445,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1129 7),Z4060,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1797,(R u57 Z2503 57)⟩,⟨⟨Z522,Z3763,Z522,Z522⟩,⟨(R Z1321 u122 122),(R Z4124 u112 112),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z1991 71),Z2676⟩,⟨⟨(R u71 Z727 71),Z3927,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1457,(R Z2194 u59 59),Z2843⟩,⟨⟨Z935,Z3995,Z935,Z935⟩,(R u64 Z1597 64),(R Z2325 u125 125),Z3257⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3263 u123 123) u125 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z947,(R Z4000 u112 112),Z947,Z947⟩,(R u1 Z1653 1),Z2330⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3508,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1146 71),Z4065,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1820,(R u121 Z2522 121)⟩,⟨⟨Z537,Z3783,Z537,Z537⟩,⟨(R Z1346 u59 59),Z4129,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u71 Z2000 71),Z2681⟩,⟨⟨Z739,Z3933,Z739,Z739⟩,Z1466,Z2200,Z2849⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u64 Z3280 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z984,Z4017,Z984,Z984⟩,Z1701,Z2365⟩,⟨⟨(R u65 Z411 65),Z3578,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R Z1210 u96 96),Z4081,(R Z1210 u96 96),(R Z1210 u96 96)⟩,Z1843,(R (R Z2589 u118 118) u122 122)⟩,⟨⟨Z579,Z3841,Z579,Z579⟩,⟨Z1375,(R Z4145 u112 112),Z1375,Z1375⟩,Z2064,Z2700⟩,⟨⟨(R u65 Z830 65),Z3950,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1494,Z2229,(R (R Z2909 u118 118) u128 128)⟩⟩,⟨⟨⟨Z164,Z3339,Z164,Z164⟩,⟨Z1032,Z4033,Z1032,Z1032⟩,Z1741,Z2394⟩,⟨⟨Z457,Z3656,Z457,Z457⟩,⟨(R u121 Z1252 121),(R Z4097 u96 96),(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1886,Z2639⟩,⟨⟨(R Z630 u69 69),Z3900,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1391,Z4161,Z1391,Z1391⟩,(R u121 Z2106 121),(R u54 Z2760 54)⟩,⟨⟨Z875,Z3966,Z875,Z875⟩,Z1535,Z2252,(R (R Z3076 u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3417,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1086 70),Z4049,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1775,(R u64 Z2443 64)⟩,⟨⟨Z496,Z3721,Z496,Z496⟩,⟨Z1300,Z4113,Z1300,Z1300⟩,(R u70 Z1946 70),Z2657⟩,⟨⟨(R u7 Z697 7),Z3916,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1423 u96 96),Z2161,Z2823⟩,⟨⟨Z905,Z3983,Z905,Z905⟩,Z1578,Z2299,(R u57 Z3124 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 Z3268 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z952,Z4004,Z952,Z952⟩,(R u65 Z1675 65),Z2335⟩,⟨⟨Z368,Z3515,Z368,Z368⟩,⟨(R u71 Z1153 71),(R Z4069 u112 112),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1825,(R u121 Z2529 121)⟩,⟨⟨Z553,Z3789,Z553,Z553⟩,⟨Z1351,Z4133,Z1351,Z1351⟩,Z2005,Z2685⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3937,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R Z1477 u125 125),Z2214,Z2855⟩⟩,⟨⟨⟨Z88,(R u64 Z3284 64),Z88,Z88⟩,⟨Z991,Z4021,Z991,Z991⟩,Z1710,(R Z2377 u112 112)⟩,⟨⟨Z424,Z3593,Z424,Z424⟩,⟨(R u57 Z1220 57),Z4085,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1849,Z2594⟩,⟨⟨Z599,Z3861,Z599,Z599⟩,⟨Z1379,Z4149,Z1379,Z1379⟩,(R u57 Z2074 57),Z2739⟩,⟨⟨(R u65 Z837 65),(R Z3954 u96 96),(R u65 Z837 65),(R u65 Z837 65)⟩,Z1513,Z2233,(R u57 Z2924 57)⟩⟩,⟨⟨⟨Z190,Z3353,Z190,Z190⟩,⟨Z1039,Z4037,Z1039,Z1039⟩,Z1745,Z2421⟩,⟨⟨Z468,Z3689,Z468,Z468⟩,⟨(R u121 Z1260 121),(R Z4101 u96 96),(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1895,(R Z2645 u123 123)⟩,⟨⟨(R u6 Z651 6),Z3904,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1395,Z4165,Z1395,Z1395⟩,Z2117,(R u54 Z2766 54)⟩,⟨⟨Z882,Z3970,Z882,Z882⟩,Z1539,Z2259,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3433,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1097 70),Z4053,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1783,Z2488⟩,⟨⟨Z506,Z3735,Z506,Z506⟩,⟨Z1307,Z4117,Z1307,Z1307⟩,(R u7 Z1962 7),Z2662⟩,⟨⟨(R u7 Z706 7),Z3920,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1428,(R Z2168 u122 122),Z2835⟩,⟨⟨Z924,Z3988,Z924,Z924⟩,(R Z1583 u96 96),Z2306,(R (R (R (R Z3206 u118 118) u122 122) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u64 Z3272 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z973,Z4009,Z973,Z973⟩,(R u65 Z1682 65),Z2342⟩,⟨⟨Z391,Z3566,Z391,Z391⟩,⟨Z1163,Z4073,Z1163,Z1163⟩,Z1830,Z2541⟩,⟨⟨Z563,Z3818,Z563,Z563⟩,⟨Z1360,Z4137,Z1360,Z1360⟩,Z2028,Z2689⟩,⟨⟨(R u1 Z800 1),Z3942,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1481,(R Z2221 u123 123),Z2859⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3320,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1000,Z4025,Z1000,Z1000⟩,Z1721,Z2382⟩,⟨⟨Z434,Z3615,Z434,Z434⟩,⟨(R u57 Z1229 57),Z4089,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1860,(R Z2619 u59 59)⟩,⟨⟨Z612,Z3875,Z612,Z612⟩,⟨Z1383,Z4153,Z1383,Z1383⟩,(R u57 Z2081 57),(R (R Z2748 u118 118) u125 125)⟩,⟨⟨Z849,Z3958,Z849,Z849⟩,Z1525,Z2237,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3376,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1048,Z4041,Z1048,Z1048⟩,Z1751,Z2427⟩,⟨⟨Z474,Z3708,Z474,Z474⟩,⟨(R Z1291 u58 58),(R Z4105 u112 112),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1909 6),Z2649⟩,⟨⟨(R u70 Z668 70),Z3908,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1409,(R Z2141 u58 58),(R u54 Z2777 54)⟩,⟨⟨Z892,Z3974,Z892,Z892⟩,Z1546,Z2269,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3439,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1120 7),Z4057,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1794,(R u57 Z2497 57)⟩,⟨⟨Z516,Z3759,Z516,Z516⟩,⟨(R Z1318 u122 122),Z4121,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u7 Z1976 7),Z2667⟩,⟨⟨(R u71 Z721 71),(R Z3924 u112 112),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1454,(R Z2191 u59 59),Z2839⟩,⟨⟨Z929,Z3992,Z929,Z929⟩,(R u64 Z1591 64),Z2315,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u64 Z3276 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z978,Z4013,Z978,Z978⟩,Z1693,Z2360⟩,⟨⟨(R u65 Z403 65),Z3572,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1186,(R Z4077 u96 96),Z1186,Z1186⟩,Z1837,Z2570⟩,⟨⟨Z575,Z3835,Z575,Z575⟩,⟨(R Z1371 u123 123),(R Z4141 u112 112),(R Z1371 u123 123),(R Z1371 u123 123)⟩,Z2043,Z2693⟩,⟨⟨(R u65 Z821 65),Z3946,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1487,Z2225,(R u64 (R u54 Z2873 54) 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3328,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1004,Z4029,Z1004,Z1004⟩,Z1730,Z2387⟩,⟨⟨Z443,Z3641,Z443,Z443⟩,⟨(R u57 Z1235 57),(R Z4093 u96 96),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1880,Z2626⟩,⟨⟨Z622,Z3895,Z622,Z622⟩,⟨Z1387,Z4157,Z1387,Z1387⟩,(R u121 Z2098 121),(R u54 Z2754 54)⟩,⟨⟨Z860,Z3962,Z860,Z860⟩,(R Z1530 u96 96),Z2241,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3385,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1057,Z4045,Z1057,Z1057⟩,Z1763,(R Z2432 u112 112)⟩,⟨⟨Z481,Z3715,Z481,Z481⟩,⟨(R Z1295 u58 58),Z4109,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1935 70),Z2653⟩,⟨⟨(R u70 Z676 70),Z3912,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1416,Z2150,Z2811⟩,⟨⟨Z897,Z3978,Z897,Z897⟩,Z1572,(R Z2275 u112 112),(R u57 Z3117 57)⟩⟩,⟨⟨⟨Z315,Z3446,Z315,Z315⟩,⟨(R u7 Z1130 7),Z4061,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1798,(R u57 Z2505 57)⟩,⟨⟨Z524,Z3775,Z524,Z524⟩,⟨Z1322,Z4125,Z1322,Z1322⟩,(R u71 Z1993 71),Z2677⟩,⟨⟨(R u71 Z729 71),Z3928,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1459,(R Z2195 u59 59),Z2844⟩,⟨⟨Z937,Z3996,Z937,Z937⟩,Z1608,(R Z2326 u125 125),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3265 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z949,Z4001,Z949,Z949⟩,(R u1 Z1659 1),Z2332⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3509,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1148 71),Z4066,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1821,(R u121 Z2523 121)⟩,⟨⟨Z550,Z3784,Z550,Z550⟩,⟨(R Z1347 u59 59),Z4130,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u71 Z2002 71),Z2682⟩,⟨⟨Z745,Z3934,Z745,Z745⟩,Z1468,Z2201,Z2850⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u64 Z3281 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z985,Z4018,Z985,Z985⟩,Z1704,Z2372⟩,⟨⟨(R u65 Z412 65),Z3579,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R Z1213 u96 96),(R Z4082 u112 112),(R Z1213 u96 96),(R Z1213 u96 96)⟩,Z1846,(R Z2591 u122 122)⟩,⟨⟨Z580,Z3854,Z580,Z580⟩,⟨Z1376,(R Z4146 u112 112),Z1376,Z1376⟩,(R u57 Z2067 57),(R u54 Z2702 54)⟩,⟨⟨(R u65 Z832 65),Z3951,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1499,Z2230,(R Z2910 u128 128)⟩⟩,⟨⟨⟨Z187,Z3341,Z187,Z187⟩,⟨Z1034,Z4034,Z1034,Z1034⟩,Z1742,Z2395⟩,⟨⟨Z459,Z3658,Z459,Z459⟩,⟨(R u121 Z1255 121),(R Z4098 u96 96),(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1889,(R Z2641 u123 123)⟩,⟨⟨Z633,Z3901,Z633,Z633⟩,⟨Z1392,Z4162,Z1392,Z1392⟩,(R u121 Z2107 121),(R u54 Z2761 54)⟩,⟨⟨Z876,Z3967,Z876,Z876⟩,Z1536,Z2253,Z3098⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3422,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1089 70),(R Z4050 u96 96),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1777,(R u64 Z2449 64)⟩,⟨⟨Z500,Z3722,Z500,Z500⟩,⟨Z1301,Z4114,Z1301,Z1301⟩,(R u70 Z1949 70),Z2659⟩,⟨⟨(R u7 Z700 7),Z3917,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1424 u96 96),(R Z2164 u122 122),Z2830⟩,⟨⟨Z907,Z3984,Z907,Z907⟩,Z1579,Z2301,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u64 Z3269 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z954,Z4006,Z954,Z954⟩,(R u65 Z1676 65),Z2336⟩,⟨⟨(R u1 Z370 1),Z3546,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1155 71),Z4070,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1826,(R u121 Z2531 121)⟩,⟨⟨Z556,Z3791,Z556,Z556⟩,⟨Z1353,Z4134,Z1353,Z1353⟩,Z2011,Z2686⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3938,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R Z1478 u125 125),(R Z2217 u123 123),Z2856⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3317,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z992,Z4022,Z992,Z992⟩,Z1715,(R Z2378 u112 112)⟩,⟨⟨Z425,Z3596,Z425,Z425⟩,⟨(R u57 Z1223 57),Z4086,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1850,(R Z2615 u59 59)⟩,⟨⟨(R Z601 u5 5),Z3862,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1380,Z4150,Z1380,Z1380⟩,(R u57 Z2076 57),Z2742⟩,⟨⟨Z840,Z3955,Z840,Z840⟩,Z1514,Z2234,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3372,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1041,Z4038,Z1041,Z1041⟩,Z1746,Z2422⟩,⟨⟨Z469,Z3691,Z469,Z469⟩,⟨(R u121 Z1261 121),Z4102,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1900 u69 69),(R Z2646 u123 123)⟩,⟨⟨(R u70 Z661 70),Z3905,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1403,Z4166,Z1403,Z1403⟩,Z2126,(R u54 Z2767 54)⟩,⟨⟨Z884,Z3971,Z884,Z884⟩,Z1540,Z2263,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3434,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1100 70),Z4054,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1784,(R u57 Z2490 57)⟩,⟨⟨Z507,Z3737,Z507,Z507⟩,⟨Z1309,Z4118,Z1309,Z1309⟩,(R u7 Z1965 7),Z2663⟩,⟨⟨Z709,Z3921,Z709,Z709⟩,Z1450,Z2170,Z2836⟩,⟨⟨Z925,(R Z3989 u96 96),Z925,Z925⟩,(R Z1584 u96 96),Z2307,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u64 Z3273 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z975,Z4010,Z975,Z975⟩,(R u65 Z1684 65),Z2343⟩,⟨⟨(R u65 Z396 65),Z3568,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1168,Z4074,Z1168,Z1168⟩,Z1833,(R u54 Z2553 54)⟩,⟨⟨Z567,Z3823,Z567,Z567⟩,⟨Z1362,Z4138,Z1362,Z1362⟩,Z2034,Z2690⟩,⟨⟨(R u1 Z806 1),Z3943,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1482,(R Z2222 u123 123),(R u64 (R u54 Z2861 54) 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3321,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1001,Z4026,Z1001,Z1001⟩,Z1722,Z2383⟩,⟨⟨Z437,Z3616,Z437,Z437⟩,⟨(R u57 Z1231 57),(R Z4090 u96 96),(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1866,(R Z2620 u59 59)⟩,⟨⟨Z616,Z3880,Z616,Z616⟩,⟨Z1384,Z4154,Z1384,Z1384⟩,(R u57 Z2083 57),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨Z854,Z3959,Z854,Z854⟩,Z1526,Z2238,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3380,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1051 u69 69),Z4042,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1752,(R Z2429 u112 112)⟩,⟨⟨Z477,Z3710,Z477,Z477⟩,⟨(R Z1292 u58 58),Z4106,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1918 6),Z2650⟩,⟨⟨(R u70 Z670 70),Z3909,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1410,(R Z2143 u58 58),Z2806⟩,⟨⟨Z894,Z3975,Z894,Z894⟩,Z1547,(R Z2270 u112 112),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3441,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1122 7),Z4058,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1795,(R u57 Z2499 57)⟩,⟨⟨Z519,Z3760,Z519,Z519⟩,⟨(R Z1319 u122 122),Z4122,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u7 Z1977 7),Z2674⟩,⟨⟨(R u71 Z723 71),Z3925,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1455,Z2192,Z2840⟩,⟨⟨Z931,Z3993,Z931,Z931⟩,Z1595,Z2317,(R u64 Z3219 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u64 Z3277 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z979,Z4014,Z979,Z979⟩,Z1695,Z2361⟩,⟨⟨(R u65 Z405 65),Z3574,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1193,Z4078,Z1193,Z1193⟩,Z1839,Z2571⟩,⟨⟨Z576,Z3837,Z576,Z576⟩,⟨(R Z1372 u123 123),(R Z4142 u112 112),(R Z1372 u123 123),(R Z1372 u123 123)⟩,Z2049,Z2696⟩,⟨⟨(R u65 Z824 65),Z3947,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1488,Z2226,(R (R Z2906 u118 118) u128 128)⟩⟩,⟨⟨⟨Z141,Z3331,Z141,Z141⟩,⟨Z1013,Z4030,Z1013,Z1013⟩,Z1731,Z2388⟩,⟨⟨Z450,Z3651,Z450,Z450⟩,⟨(R u121 Z1246 121),(R (R Z4094 u96 96) u112 112),(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1881,Z2627⟩,⟨⟨Z625,Z3896,Z625,Z625⟩,⟨Z1388,Z4158,Z1388,Z1388⟩,(R u121 Z2100 121),(R u54 Z2755 54)⟩,⟨⟨Z863,(R Z3963 u112 112),Z863,Z863⟩,(R Z1531 u96 96),Z2242,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3390,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1065 6),Z4046,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1769,(R Z2433 u112 112)⟩,⟨⟨Z484,Z3716,Z484,Z484⟩,⟨Z1296,Z4110,Z1296,Z1296⟩,(R u70 Z1938 70),Z2654⟩,⟨⟨(R u70 Z677 70),(R Z3913 u96 96),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1417,Z2154,Z2813⟩,⟨⟨Z898,Z3979,Z898,Z898⟩,Z1573,Z2276,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3462,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1139 71),Z4062,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1799,(R u57 Z2506 57)⟩,⟨⟨Z525,Z3776,Z525,Z525⟩,⟨Z1336,Z4126,Z1336,Z1336⟩,(R u71 Z1994 71),Z2678⟩,⟨⟨(R u71 Z730 71),Z3930,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1460,(R Z2196 u59 59),Z2845⟩,⟨⟨Z939,Z3997,Z939,Z939⟩,Z1640,(R Z2327 u125 125),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R u64 Z3266 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z950,Z4002,Z950,Z950⟩,(R u65 Z1670 65),Z2333⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3512,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1150 71),Z4067,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1823,(R u121 Z2525 121)⟩,⟨⟨Z551,Z3786,Z551,Z551⟩,⟨Z1349,Z4131,Z1349,Z1349⟩,(R u71 Z2003 71),Z2683⟩,⟨⟨Z751,Z3935,Z751,Z751⟩,Z1471,Z2207,Z2853⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u64 Z3282 64),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z986,(R Z4019 u96 96),Z986,Z986⟩,Z1705,Z2374⟩,⟨⟨Z417,Z3589,Z417,Z417⟩,⟨(R Z1214 u96 96),Z4083,(R Z1214 u96 96),(R Z1214 u96 96)⟩,Z1847,(R (R Z2592 u118 118) u122 122)⟩,⟨⟨Z590,Z3858,Z590,Z590⟩,⟨Z1377,Z4147,Z1377,Z1377⟩,(R u57 Z2070 57),(R u54 Z2710 54)⟩,⟨⟨(R u65 Z834 65),Z3952,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1505,Z2231,(R (R Z2911 u118 118) u128 128)⟩⟩,⟨⟨⟨Z188,Z3351,Z188,Z188⟩,⟨Z1035,(R Z4035 u96 96),Z1035,Z1035⟩,Z1743,Z2419⟩,⟨⟨Z463,Z3660,Z463,Z463⟩,⟨(R u121 Z1257 121),(R Z4099 u96 96),(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1890,(R Z2642 u123 123)⟩,⟨⟨(R u6 Z638 6),Z3902,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1393,Z4163,Z1393,Z1393⟩,(R u121 Z2109 121),(R u54 Z2764 54)⟩,⟨⟨Z878,Z3968,Z878,Z878⟩,Z1537,Z2257,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3424,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1091 70),Z4051,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1778,Z2450⟩,⟨⟨Z503,Z3724,Z503,Z503⟩,⟨Z1303,(R Z4115 u112 112),Z1303,Z1303⟩,(R Z1952 u118 118),Z2660⟩,⟨⟨(R u7 Z703 7),Z3918,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1426 u96 96),(R Z2166 u122 122),Z2833⟩,⟨⟨Z913,Z3986,Z913,Z913⟩,(R Z1581 u96 96),Z2303,(R u64 (R u54 Z3172 54) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u64 Z3270 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z963,Z4007,Z963,Z963⟩,(R u65 Z1679 65),Z2340⟩,⟨⟨(R u1 Z373 1),Z3563,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1156 71),Z4071,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1827,(R u121 Z2532 121)⟩,⟨⟨Z557,Z3792,Z557,Z557⟩,⟨Z1354,Z4135,Z1354,Z1354⟩,Z2016,Z2687⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3940,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R Z1479 u125 125),(R Z2219 u123 123),Z2857⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3318,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z998,Z4023,Z998,Z998⟩,Z1716,(R Z2379 u112 112)⟩,⟨⟨Z431,Z3598,Z431,Z431⟩,⟨(R u57 Z1225 57),Z4087,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1851,(R Z2616 u59 59)⟩,⟨⟨(R Z602 u5 5),Z3866,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1381,Z4151,Z1381,Z1381⟩,(R u57 Z2078 57),Z2745⟩,⟨⟨Z845,Z3956,Z845,Z845⟩,Z1516,Z2235,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3373,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1043,Z4039,Z1043,Z1043⟩,Z1748,Z2424⟩,⟨⟨Z472,Z3696,Z472,Z472⟩,⟨Z1263,Z4103,Z1263,Z1263⟩,(R Z1901 u69 69),Z2647⟩,⟨⟨(R u70 Z664 70),Z3906,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1404,Z4167,Z1404,Z1404⟩,(R Z2138 u58 58),(R u54 Z2770 54)⟩,⟨⟨Z886,Z3972,Z886,Z886⟩,Z1541,Z2264,(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3436,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1105 u118 118),(R Z4055 u112 112),(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1786,(R u57 Z2493 57)⟩,⟨⟨Z510,Z3739,Z510,Z510⟩,⟨Z1312,Z4119,Z1312,Z1312⟩,(R u7 Z1971 7),Z2664⟩,⟨⟨(R u71 Z717 71),Z3922,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1451,Z2181,Z2837⟩,⟨⟨Z926,(R Z3990 u96 96),Z926,Z926⟩,(R Z1585 u96 96),Z2311,(R (R (R Z3209 u118 118) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u64 Z3274 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z976,Z4011,Z976,Z976⟩,(R u65 Z1685 65),Z2345⟩,⟨⟨(R u65 Z399 65),Z3569,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1174,Z4075,Z1174,Z1174⟩,Z1834,(R u54 Z2560 54)⟩,⟨⟨Z568,Z3830,Z568,Z568⟩,⟨Z1365,Z4139,Z1365,Z1365⟩,Z2035,Z2691⟩,⟨⟨(R u1 Z808 1),Z3944,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1485,Z2223,(R u54 Z2863 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3323,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1002,Z4027,Z1002,Z1002⟩,Z1725,Z2384⟩,⟨⟨Z440,Z3619,Z440,Z440⟩,⟨(R u57 Z1232 57),(R Z4091 u96 96),(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1869,Z2621⟩,⟨⟨Z618,Z3881,Z618,Z618⟩,⟨Z1385,Z4155,Z1385,Z1385⟩,(R u121 Z2093 121),(R (R Z2751 u118 118) u125 125)⟩,⟨⟨Z856,Z3960,Z856,Z856⟩,(R Z1528 u96 96),Z2239,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3382,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1053 u69 69),Z4043,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1754,(R Z2430 u112 112)⟩,⟨⟨Z478,Z3712,Z478,Z478⟩,⟨(R Z1293 u58 58),Z4107,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1920 6),Z2651⟩,⟨⟨(R u70 Z673 70),Z3910,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1411,Z2144,Z2807⟩,⟨⟨Z895,Z3976,Z895,Z895⟩,Z1553,(R Z2271 u112 112),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3443,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1127 7),Z4059,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1796,(R u57 Z2502 57)⟩,⟨⟨Z521,Z3762,Z521,Z521⟩,⟨(R Z1320 u122 122),Z4123,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u7 Z1978 7),Z2675⟩,⟨⟨(R u71 Z726 71),Z3926,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1456,(R Z2193 u59 59),Z2841⟩,⟨⟨Z933,Z3994,Z933,Z933⟩,(R u64 Z1596 64),(R Z2323 u125 125),(R Z3237 u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u64 Z3278 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z980,Z4015,Z980,Z980⟩,Z1696,Z2362⟩,⟨⟨(R u65 Z408 65),Z3575,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1196,Z4079,Z1196,Z1196⟩,Z1841,Z2583⟩,⟨⟨Z577,Z3839,Z577,Z577⟩,⟨(R Z1373 u123 123),(R Z4143 u112 112),(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R Z2059 u112 112),Z2697⟩,⟨⟨(R u65 Z826 65),Z3948,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1492,Z2227,(R (R Z2907 u118 118) u128 128)⟩⟩,⟨⟨⟨Z161,Z3335,Z161,Z161⟩,⟨Z1019,Z4031,Z1019,Z1019⟩,Z1733,Z2389⟩,⟨⟨Z451,Z3652,Z451,Z451⟩,⟨(R u121 Z1249 121),(R Z4095 u96 96),(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1883,Z2630⟩,⟨⟨(R Z627 u69 69),Z3897,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1389,Z4159,Z1389,Z1389⟩,(R u121 Z2102 121),(R u54 Z2758 54)⟩,⟨⟨Z872,(R Z3964 u112 112),Z872,Z872⟩,(R Z1533 u96 96),Z2243,Z3052⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3408,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1071 6),Z4047,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1773,(R u64 Z2438 64)⟩,⟨⟨Z490,Z3718,Z490,Z490⟩,⟨Z1297,Z4111,Z1297,Z1297⟩,(R u70 Z1940 70),Z2655⟩,⟨⟨(R u70 Z679 70),(R Z3914 u96 96),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1421,Z2156,Z2817⟩,⟨⟨Z902,Z3980,Z902,Z902⟩,Z1575,Z2297,(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3486,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1142 71),Z4063,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1803,(R u121 Z2516 121)⟩,⟨⟨Z526,Z3780,Z526,Z526⟩,⟨(R Z1344 u59 59),Z4127,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u71 Z1997 71),Z2679⟩,⟨⟨(R u71 Z732 71),Z3931,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1462,Z2197,Z2846⟩,⟨⟨Z942,Z3998,Z942,Z942⟩,(R u1 Z1644 1),(R Z2328 u125 125),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223161 ok2223161)
