import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1835613 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 2064508) (lf 286739) (lf 286739)) (lf 99517816152213) (lf 123709085573325) (lf 1062978719843958954)) (node (node (lf 963870386419859607) (lf 123159530176596) (lf 963870386419859607) (lf 963870386419859607)) (lf 68723839311925) (lf 53332287234073) (lf 62129856946225)) (node (lf 53328528793625) (lf 106115691323553) (lf 123709890928797) (lf 3211529)) (node (lf 837765199746654370) (lf 48933703852101) (lf 15772442787) (lf 3514795))) (node (node (node (lf 1433759) (lf 102266795671606) (lf 1433759) (lf 1433759)) (lf 105015642841239) (lf 14698602707) (lf 139104127639781)) (node (node (lf 7969822186296669536392) (lf 125358956118106) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 139101174472877) (lf 15101272265) (lf 1859795)) (node (lf 2885984291) (lf 14161600707) (lf 53332690001951) (lf 3277083)) (node (lf 15906250925) (lf 8560262138234951729288) (lf 1062977070778040484) (lf 3506545))) (node (node (node (lf 1220629) (lf 117660227125306) (lf 1220629) (lf 1220629)) (lf 12953526455) (lf 119311307415701) (lf 9298240007367613317292)) (node (node (lf 837756402579759250) (lf 139653278580836) (lf 837756402579759250) (lf 837756402579759250)) (lf 69823216705583) (lf 122610245066955) (lf 15571026104)) (node (lf 125905692565667) (lf 112713432342723) (lf 140202699612367) (lf 3522875)) (node (lf 12819226791) (lf 1053955576194228418) (lf 1071984270166769830) (lf 3441023))) (node (node (node (lf 117110136348821) (lf 128655746220096) (lf 117110136348821) (lf 117110136348821)) (lf 105015911211163) (lf 118211661586583) (lf 132507192058031)) (node (lf 14832345237) (lf 140200551833775) (lf 68725987057749) (lf 140203773386943)) (node (lf 58827831877675) (lf 56630687899719) (lf 123710025113761) (lf 3375445)) (node (lf 12148170915) (lf 14027448523) (lf 16175145161) (lf 131951596797976)))) (node (node (node (node (lf 1597603) (lf 105565196386356) (lf 1597603) (lf 1597603)) (lf 103915996881045) (lf 123709085556937) (lf 68727060930667)) (node (node (lf 84628054252200188107194376) (lf 131955623329876) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 106115557187765) (lf 119311441764505) (lf 13577312604388730732592)) (node (lf 53330676293657) (lf 7121298999747529801888) (lf 139103053717661) (lf 3260685)) (node (lf 3288703019) (lf 128106595147973) (lf 1603340847951945764) (lf 3424613))) (node (node (node (lf 1204243) (lf 117659958689846) (lf 1204243) (lf 1204243)) (lf 855785096552530070) (lf 14698569875) (lf 139104127639725)) (node (node (lf 50031738724379) (lf 138553095848026) (lf 50031738724379) (lf 50031738724379)) (lf 7084401006900703232156) (lf 8265118743802991411352) (lf 1040487)) (node (lf 15235063971) (lf 8338874188302428700867) (lf 123710025195735) (lf 3162411)) (node (lf 8707709976289488486564) (lf 58829979623499) (lf 1892455) (lf 3187075))) (node (node (node (lf 46731190542357) (lf 126456320278586) (lf 46731190542357) (lf 46731190542357)) (lf 12953526425) (lf 972894631594852500) (lf 62129856929839)) (node (node (lf 1946378261) (lf 139653412798566) (lf 1946378261) (lf 1946378261)) (lf 106115691405471) (lf 999920078253867210) (lf 208915598639164)) (node (lf 125355869642914) (lf 125907840311491) (lf 8265145767599913156766) (lf 3473729)) (node (lf 1450033) (lf 7315628109) (lf 57731273498697) (lf 98966247473176))) (node (node (node (lf 954862087519248530) (lf 116561655005256) (lf 954862087519248530) (lf 954862087519248530)) (lf 855787295844155546) (lf 972895731106496662) (lf 131407411994831)) (node (lf 10805829787) (lf 9371810785588751548574) (lf 68725718556749) (lf 140203706269886)) (node (lf 10994520702001000833058) (lf 118211393167559) (lf 1013431976714764448) (lf 3490133)) (node (lf 12282388627) (lf 13893198023) (lf 1630363545496281162) (lf 1490998)))) (node (node (node (node (lf 1638537) (lf 119858847760436) (lf 1638537) (lf 1638537)) (lf 846776247694688404) (lf 1080978823360118984) (lf 68727060930637)) (node (node (lf 119309428007063) (lf 123159664394326) (lf 119309428007063) (lf 119309428007063)) (lf 103916399665325) (lf 14564384969) (lf 132507057856721)) (node (lf 123705863954585) (lf 869299194036617376) (lf 9298167940976811278492) (lf 3211535)) (node (lf 7315234853) (lf 128106595147913) (lf 128108474425541) (lf 3391851))) (node (node (node (lf 12013707411) (lf 126456051843126) (lf 12013707411) (lf 12013707411)) (lf 1515577) (lf 1531274456747122708) (lf 139104396091565)) (node (node (lf 120407194837147) (lf 128657893703776) (lf 120407194837147) (lf 120407194837147)) (lf 9298010295745849426076) (lf 1558297154291458122) (lf 843831)) (node (lf 12013887651) (lf 55531042021443) (lf 123710025162959) (lf 3375413)) (node (lf 4228243499) (lf 12175328513094859710530) (lf 131407277777095) (lf 3416479))) (node (node (node (lf 99516071190675) (lf 139650460008506) (lf 99516071190675) (lf 99516071190675)) (lf 1414164371881811994) (lf 12617996333166656798742) (lf 69826438324327)) (node (node (lf 10805813403) (lf 138554572243056) (lf 10805813403) (lf 10805813403)) (lf 140200686117047) (lf 999919527894007962) (lf 16980476124)) (node (lf 127005338427555) (lf 125908377215173) (lf 53332689952801) (lf 3178821)) (node (lf 132503030849709) (lf 15906480331) (lf 15638257893) (lf 109961363914776))) (node (node (node (lf 100615985504407) (lf 125357748158536) (lf 100615985504407) (lf 100615985504407)) (lf 35738222026805) (lf 53332287348821) (lf 140203773452495)) (node (lf 10671579287) (lf 1581121) (lf 123709890977949) (lf 3219847)) (node (lf 129204361732267) (lf 127007486173379) (lf 15504023779) (lf 3391835)) (node (lf 1482805) (lf 16040714439) (lf 130307900334251) (lf 1736788)))) (node (node (node (node (lf 1679533) (lf 128654940913716) (lf 1679533) (lf 1679533)) (lf 101717107957927) (lf 14430150867) (lf 132507057873125)) (node (node (lf 119309428007061) (lf 131955757547606) (lf 119309428007061) (lf 119309428007061)) (lf 139100906021021) (lf 123709622493337) (lf 8892402629997261095088)) (node (lf 1008894837821505688) (lf 13624713411) (lf 53332690034767) (lf 3424537)) (node (lf 12684992683) (lf 128106595131529) (lf 130307766132901) (lf 3408241))) (node (node (node (lf 14161207443) (lf 139650191573046) (lf 14161207443) (lf 14161207443)) (lf 35737953542169) (lf 119311307530437) (lf 9298240007368016167084)) (node (node (lf 102815008776339) (lf 126459138850916) (lf 102815008776339) (lf 102815008776339)) (lf 35738356244511) (lf 122610379350219) (lf 1900728)) (node (lf 55528894275619) (lf 55531042086981) (lf 140202833862815) (lf 3506485)) (node (lf 16040468655) (lf 120410416439491) (lf 131407143297191) (lf 3539325))) (node (node (node (lf 117110136283283) (lf 119859653066816) (lf 117110136283283) (lf 117110136283283)) (lf 103916399648923) (lf 122610110881991) (lf 132507192090831)) (node (lf 10805813397) (lf 105015911309471) (lf 53332555816989) (lf 139104060407996)) (node (lf 126455515504802) (lf 1026937276696404162) (lf 12986944728738332016672) (lf 3424585)) (node (lf 131953275027628) (lf 14832738501) (lf 15638257865) (lf 123155503644696))) (node (node (node (lf 118209782210711) (lf 138551887888456) (lf 118209782210711) (lf 118209782210711)) (lf 68723570860085) (lf 53332287348761) (lf 8855513644349823500462)) (node (lf 14966579351) (lf 106115691421873) (lf 139103053766861) (lf 3482023)) (node (lf 102816082649251) (lf 1035941177416278210) (lf 15772475619) (lf 3408225)) (node (lf 1387141674136010772) (lf 62128917192783) (lf 129207851638955) (lf 1867876))))) (node (node (node (node (node (lf 141841429446674) (lf 2080894) (lf 141841429446674) (lf 141841429446674)) (lf 103916265447589) (lf 123709085573321) (lf 1071985919098699946)) (node (node (lf 963870386419851410) (lf 125358553464916) (lf 963870386419851410) (lf 963870386419851410)) (lf 68723839311917) (lf 123709622509781) (lf 13577312605488510992464)) (node (lf 53330676293663) (lf 106115557171377) (lf 139103322218701) (lf 3178765)) (node (lf 1053937981860438178) (lf 99135754527527676485877828) (lf 8634112179769926238370) (lf 3539297))) (node (node (node (lf 1695903) (lf 105565330604086) (lf 1695903) (lf 1695903)) (lf 100617327796375) (lf 14430134467) (lf 130307900350669)) (node (node (lf 7969822190145161576584) (lf 126458467762266) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 139101174472861) (lf 123709622395033) (lf 1859763)) (node (lf 11208532131) (lf 15235342531) (lf 69825498701903) (lf 3490077)) (node (lf 12684992677) (lf 8560262142083443769480) (lf 1044961022799544484) (lf 3539313))) (node (node (node (lf 46730922074131) (lf 119859250413626) (lf 46730922074131) (lf 46730922074131)) (lf 12416639129) (lf 121510330671253) (lf 1957999)) (node (node (lf 981871590655615122) (lf 128658296356966) (lf 981871590655615122) (lf 981871590655615122)) (lf 69823216705567) (lf 122610245066907) (lf 2072701)) (node (lf 125906229436579) (lf 117111478853827) (lf 140202699612319) (lf 3350935)) (node (lf 16040452263) (lf 1053962173398221003) (lf 1071983720075411622) (lf 3506559))) (node (node (node (lf 810733705035423890) (lf 131954281152576) (lf 810733705035423890) (lf 810733705035423890)) (lf 102816351084699) (lf 122609976533143) (lf 140203907735759)) (node (lf 14832607389) (lf 140200551833759) (lf 53332555767837) (lf 17114710238)) (node (lf 32438747488291) (lf 113812943986883) (lf 123709890961617) (lf 3391829)) (node (lf 12148170899) (lf 14027448519) (lf 1080992019110461640) (lf 138548666662936)))) (node (node (node (node (lf 13020446866) (lf 109963242962996) (lf 13020446866) (lf 13020446866)) (lf 846777897163571364) (lf 132506252353741) (lf 68726792478821)) (node (node (lf 119307280507029) (lf 138552693194836) (lf 119307280507029) (lf 119307280507029)) (lf 106115557187757) (lf 123709622509769) (lf 132507192107241)) (node (lf 10625612834976808796184) (lf 869299194305118384) (lf 9298167940976811344076) (lf 3293453)) (node (lf 3020251173) (lf 119311039013063) (lf 1603338648727093284) (lf 3457381))) (node (node (node (lf 1812111379) (lf 119858981978166) (lf 1812111379) (lf 1812111379)) (lf 828762948696850582) (lf 8043744303020015894674) (lf 139104396091621)) (node (node (lf 50031738707987) (lf 139652607492186) (lf 50031738707987) (lf 50031738707987)) (lf 9298023808194401697964) (lf 1794139) (lf 1040471)) (node (lf 11476983971) (lf 1613893) (lf 123710025195727) (lf 3195179)) (node (lf 1433647) (lf 58829979639883) (lf 131407277777123) (lf 3219847))) (node (node (node (lf 46732801155093) (lf 128655343566906) (lf 46732801155093) (lf 46732801155093)) (lf 864792845495992472) (lf 990909030104334484) (lf 69826572574823)) (node (node (lf 4093878299) (lf 131957099724906) (lf 4093878299) (lf 4093878299)) (lf 140200686117051) (lf 999920078253867162) (lf 1711436585126035516)) (node (lf 125356406513826) (lf 125908377182403) (lf 9371954918371161129118) (lf 3506497)) (node (lf 62126769446959) (lf 14027432139) (lf 62129454243913) (lf 100065759117336))) (node (node (node (lf 954862087519273109) (lf 117661166649416) (lf 954862087519273109) (lf 954862087519273109)) (lf 846779546229620890) (lf 999917878962077846) (lf 131407411994799)) (node (lf 10805829783) (lf 9371810785588751483038) (lf 123709890978005) (lf 140203706269886)) (node (lf 10994736874783114616866) (lf 127007486189767) (lf 1013431976714698912) (lf 3539285)) (node (lf 12550824099) (lf 14966972619) (lf 1630363545496281130) (lf 1523770)))) (node (node (node (node (lf 147339658756124) (lf 123157382692916) (lf 147339658756124) (lf 147339658756124)) (lf 846777897163456660) (lf 1080987069898670284) (lf 68727060930605)) (node (node (lf 101715631349909) (lf 125358687682646) (lf 101715631349909) (lf 101715631349909)) (lf 103916399665309) (lf 119311441666201) (lf 132506789224625)) (node (lf 123708011454623) (lf 869298094524989600) (lf 9298167940976408625308) (lf 3260687)) (node (lf 7315365933) (lf 119311039013061) (lf 128108474425509) (lf 3457387))) (node (node (node (lf 14161191059) (lf 128655075131446) (lf 14161191059) (lf 14161191059)) (lf 35737953558581) (lf 1531272257522401300) (lf 139104127590605)) (node (node (lf 102814874558611) (lf 131956428636256) (lf 102814874558611) (lf 102814874558611)) (lf 9298023808193998979228) (lf 1558297154291458074) (lf 712759)) (node (lf 15235113123) (lf 46734412161093) (lf 140202833862871) (lf 3391797)) (node (lf 11879702699) (lf 120410416455883) (lf 131407277777063) (lf 3441021))) (node (node (node (lf 117108257235091) (lf 109964048269376) (lf 117108257235091) (lf 117108257235091)) (lf 1414163272302936090) (lf 122610110882003) (lf 61030076833871)) (node (node (lf 10537361557) (lf 139654083887216) (lf 10537361557) (lf 10537361557)) (lf 140200686117039) (lf 1810525) (lf 16980476092)) (node (lf 127005875298467) (lf 125908377247941) (lf 12986944728738600517712) (lf 3227973)) (node (lf 132504104607919) (lf 14027432133) (lf 128108608659657) (lf 116558433779736))) (node (node (node (lf 118208171548823) (lf 126457259802696) (lf 118208171548823) (lf 118208171548823)) (lf 35738222026797) (lf 48934106603593) (lf 140203773452463)) (node (lf 12819095707) (lf 11806208975238779568176) (lf 121510733455565) (lf 3227907)) (node (lf 102815948431523) (lf 127008023044291) (lf 15772459235) (lf 3490139)) (node (lf 1387141674337476644) (lf 16040845519) (lf 130307900137643) (lf 1753174)))) (node (node (node (node (lf 13691617436) (lf 131953475846196) (lf 13691617436) (lf 13691617436)) (lf 101717107957911) (lf 14698586323) (lf 139104396091627)) (node (node (lf 101715631349897) (lf 138552827412566) (lf 101715631349897) (lf 101715631349897)) (lf 106115557138605) (lf 14564368585) (lf 1085498367919390896)) (node (lf 1008911880453079196) (lf 14161584323) (lf 69825498701915) (lf 3162395)) (node (lf 15906218155) (lf 8560262142083443769540) (lf 128108474179749) (lf 3441009))) (node (node (node (lf 12013756563) (lf 105565599039546) (lf 12013756563) (lf 12013756563)) (lf 106115288719541) (lf 121510330785941) (lf 8855504637150434525356)) (node (node (lf 120407194820755) (lf 128658162139236) (lf 120407194820755) (lf 120407194820755)) (lf 69823350956091) (lf 122610379350171) (lf 1769656)) (node (lf 55528894341157) (lf 11953868503918762827842) (lf 122610245099727) (lf 3522869)) (node (lf 11745452199) (lf 129207314800843) (lf 1071984270166999238) (lf 3359103))) (node (node (node (lf 99516339658901) (lf 123158187999296) (lf 99516339658901) (lf 99516339658901)) (lf 103916399583387) (lf 122610110881943) (lf 132507192090799)) (node (lf 12684894365) (lf 140200551866551) (lf 51133398294605) (lf 2089087)) (node (lf 126456052433063) (lf 1026937276964839618) (lf 12986944727638820388896) (lf 3457353)) (node (lf 131954281685166) (lf 15906480325) (lf 16175145189) (lf 125354526933016))) (node (node (node (lf 819742003801809042) (lf 139651399532616) (lf 819742003801809042) (lf 819742003801809042)) (lf 68723570860077) (lf 53332287332425) (lf 9372026984762365821102)) (node (lf 14966841503) (lf 106115691421857) (lf 139103053766813) (lf 3514795)) (node (lf 129204361715875) (lf 1035945575462789314) (lf 15504007363) (lf 3440993)) (node (lf 11363464596172608667668) (lf 62128917192781) (lf 1071986469458690250) (lf 1884262))))) (node (node (node (node (node (lf 1335443) (lf 100067638165556) (lf 1335443) (lf 1335443)) (lf 103916265447573) (lf 132505178595529) (lf 1941613)) (node (node (lf 1253401) (lf 126458065109076) (lf 1253401) (lf 1253401)) (lf 68723570810925) (lf 119311441764553) (lf 13577312605488510992432)) (node (lf 53328528777241) (lf 106115557171361) (lf 139103322218653) (lf 3195149)) (node (lf 1053944579064430763) (lf 114912455614661) (lf 1876069) (lf 3375461))) (node (node (node (lf 1695919) (lf 109963377180726) (lf 1695919) (lf 1695919)) (lf 105015642742935) (lf 14430134419) (lf 130307900350637)) (node (node (lf 7969822190145161560200) (lf 128657491050586) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 139100905971885) (lf 15101272217) (lf 1728691)) (node (lf 11476967587) (lf 14161633475) (lf 69825498701855) (lf 3277089)) (node (lf 15906218149) (lf 8560262142083443753096) (lf 1062975421309026468) (lf 3252619))) (node (node (node (lf 46731190509587) (lf 123157785346106) (lf 46731190509587) (lf 46731190509587)) (lf 12953526453) (lf 990910679573217476) (lf 62129856929895)) (node (node (lf 981886983818403986) (lf 131956831289446) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115691405495) (lf 122610245001371) (lf 208915598770268)) (node (lf 125906229502117) (lf 125907571876035) (lf 140202699579599) (lf 3408193)) (node (lf 16040583343) (lf 5436448837) (lf 1908841) (lf 3539327))) (node (node (node (lf 954848893111279762) (lf 138551351017536) (lf 954848893111279762) (lf 954848893111279762)) (lf 855787295844221098) (lf 999917878962176198) (lf 140203907735727)) (node (lf 8117414157133615939732) (lf 7084410014100092207262) (lf 68725987057741) (lf 17114710206)) (node (lf 58827831894059) (lf 118210990497987) (lf 1013431976714764496) (lf 3424597)) (node (lf 12550856883) (lf 14966989007) (lf 1925227) (lf 139648178307096)))) (node (node (node (node (lf 17717329929) (lf 116560312827956) (lf 17717329929) (lf 17717329929)) (lf 846777897163571348) (lf 132506252353737) (lf 59930565189709)) (node (node (lf 101715631349911) (lf 139652204838996) (lf 101715631349911) (lf 101715631349911)) (lf 106115557187741) (lf 15101272279) (lf 132507192107185)) (node (lf 88521357631641) (lf 869299194305118368) (lf 8265136760400524181660) (lf 3326221)) (node (lf 7315234859) (lf 128107132035271) (lf 13134568226422339960868) (lf 3506533))) (node (node (node (lf 10134659219) (lf 123157516910646) (lf 10134659219) (lf 10134659219)) (lf 855785096552431766) (lf 1744981) (lf 132507057823917)) (node (node (lf 10404224882845128286226) (lf 125359358771296) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 9298023808194401697948) (lf 52233044189211) (lf 1040439)) (node (lf 12013854883) (lf 46734143692867) (lf 140202833862875) (lf 3309867)) (node (lf 3288719403) (lf 58829979607107) (lf 128108608643271) (lf 3375485))) (node (node (node (lf 46732801187861) (lf 131953878499386) (lf 46732801187861) (lf 46732801187861)) (lf 1531963) (lf 990910679573102740) (lf 62129856897071)) (node (node (lf 6241361947) (lf 138554169589866) (lf 6241361947) (lf 6241361947)) (lf 106115691372719) (lf 999920078253801626) (lf 1711436585126035516)) (node (lf 125356406571173) (lf 117111747322053) (lf 9371954918370892693662) (lf 3522881)) (node (lf 1369129474381430828) (lf 13758980293) (lf 62129454227529) (lf 102264782405656))) (node (node (node (lf 100615582834835) (lf 119860189937736) (lf 100615582834835) (lf 100615582834835)) (lf 855786745484361882) (lf 999917328870719638) (lf 140203773485263)) (node (lf 12819112095) (lf 9371810785588483047582) (lf 123709890977997) (lf 3162371)) (node (lf 96218878664867) (lf 127008023060679) (lf 1013431976446263456) (lf 3424599)) (node (lf 12550824083) (lf 16040714443) (lf 131407546245323) (lf 1572928)))) (node (node (node (node (lf 1417373) (lf 125356405981236) (lf 1417373) (lf 1417373)) (lf 1499191) (lf 1080987069898670280) (lf 68726792429613)) (node (node (lf 119307817394325) (lf 126458199326806) (lf 119307817394325) (lf 119307817394325)) (lf 139100906021045) (lf 14564384921) (lf 1085498367919587536)) (node (lf 123708011454617) (lf 5033730115) (lf 1826911) (lf 3227925)) (node (lf 11879686315) (lf 128107132035269) (lf 130307497681093) (lf 3342701))) (node (node (node (lf 10403111059) (lf 131953610063926) (lf 10403111059) (lf 10403111059)) (lf 31339772813337) (lf 1531274456545656852) (lf 139104127590573)) (node (node (lf 120407060603027) (lf 138553498501216) (lf 120407060603027) (lf 120407060603027)) (lf 1564735) (lf 1558297154224209946) (lf 15638143161)) (node (lf 8338730055520019054755) (lf 55530505183301) (lf 123710025162911) (lf 3424565)) (node (lf 11879702695) (lf 120410282221763) (lf 128108608413863) (lf 3473789))) (node (node (node (lf 99516339626131) (lf 116561118134336) (lf 99516339626131) (lf 99516339626131)) (lf 105016045559987) (lf 119311441748167) (lf 132507192090855)) (node (node (lf 12684861595) (lf 139654889193596) (lf 12684861595) (lf 12684861595)) (lf 140200686117023) (lf 53332555817045) (lf 16980345020)) (node (lf 127005875364007) (lf 954875284611965122) (lf 12986944728738600517664) (lf 3342661)) (node (lf 132504104607917) (lf 14832771277) (lf 16175145191) (lf 117657945423896))) (node (node (node (lf 118209782161559) (lf 128656283091016) (lf 118209782161559) (lf 118209782161559)) (lf 35738222026781) (lf 48934106603545) (lf 9372026984762366017742)) (node (lf 14966579355) (lf 11806208975238779568160) (lf 139103053766869) (lf 3326211)) (node (lf 129204227498147) (lf 127008023109831) (lf 15369789635) (lf 3318163)) (node (lf 1387141674337476628) (lf 8781650092566125297862) (lf 131407411962059) (lf 1785946)))) (node (node (node (node (lf 385055) (lf 138550545711156) (lf 385055) (lf 385055)) (lf 105015777091751) (lf 14295916739) (lf 132507057873101)) (node (node (lf 6789122479188201341064) (lf 139652339056726) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115557138589) (lf 119311307448473) (lf 1085498367650955440)) (node (lf 1008911880453062808) (lf 15235326147) (lf 53332690034719) (lf 3195163)) (node (lf 11879686309) (lf 7969930299079227113608) (lf 130307497435301) (lf 3457393))) (node (node (node (lf 14161240211) (lf 109963645616186) (lf 14161240211) (lf 14161240211)) (lf 101717107974297) (lf 121510599237829) (lf 9298240007368015970476)) (node (node (lf 120409073901723) (lf 131956697071716) (lf 120409073901723) (lf 120409073901723)) (lf 69823350956087) (lf 121510733439131) (lf 15571026104)) (node (lf 1315106069726666786) (lf 11953940561512800755778) (lf 140202699612375) (lf 3359035)) (node (lf 12819226795) (lf 129207314768067) (lf 1071984270166999206) (lf 3383707))) (node (node (node (lf 117108525703317) (lf 125357211287616) (lf 117108525703317) (lf 117108525703317)) (lf 105015911276715) (lf 122609976631495) (lf 140203907735783)) (node (lf 14832378013) (lf 140200551866543) (lf 68725718605909) (lf 8523604031)) (node (lf 1400875) (lf 1026937276964864197) (lf 123710025179345) (lf 3162443)) (node (lf 12282405043) (lf 15906611405) (lf 132506789388489) (lf 126454038577176))) (node (node (node (lf 963857191877664914) (lf 117661971955796) (lf 963857191877664914) (lf 963857191877664914)) (lf 68723570860061) (lf 53332287332377) (lf 9372026984762097385646)) (node (lf 8191210140627843104918) (lf 106115691389105) (lf 123709890928845) (lf 3547567)) (node (lf 129205167055019) (lf 1035945575865442498) (lf 15504007331) (lf 3473761)) (node (lf 101716973740197) (lf 62128917192777) (lf 1071986469458690218) (lf 1917034))))) (node (node (node (node (node (lf 1597587) (lf 102266661453876) (lf 1597587) (lf 1597587)) (lf 101716973625493) (lf 132506252353743) (lf 62129722712165)) (node (node (lf 18143619768341) (lf 128657088397396) (lf 18143619768341) (lf 18143619768341)) (lf 68723570810909) (lf 14564384981) (lf 13577312605488510795824)) (node (lf 53330676293661) (lf 106115288670369) (lf 139103053717709) (lf 3244301)) (node (lf 1417261) (lf 119310502125765) (lf 1603340847951945796) (lf 3391845))) (node (node (node (lf 13825851550) (lf 116560447045686) (lf 13825851550) (lf 13825851550)) (lf 855785096552530086) (lf 14698569923) (lf 139104127639757)) (node (node (lf 1269787) (lf 131956025983066) (lf 1269787) (lf 1269787)) (lf 139100905971869) (lf 14564270233) (lf 15168323762)) (node (lf 12013838499) (lf 15235375299) (lf 69825364451415) (lf 3309861)) (node (lf 15906349229) (lf 1663051) (lf 1062977070777794724) (lf 3449251))) (node (node (node (lf 46732801122323) (lf 125356808634426) (lf 46732801122323) (lf 46732801122323)) (lf 12416622745) (lf 990910679573217428) (lf 69826572574827)) (node (node (lf 1286173) (lf 138553901154406) (lf 1286173) (lf 1286173)) (lf 106115691405487) (lf 120410684874907) (lf 208915598770236)) (node (lf 98967590576290) (lf 117111747289283) (lf 140202699579551) (lf 3440961)) (node (lf 8781505959783715651750) (lf 6241755205) (lf 62129454243941) (lf 1245208))) (node (node (node (lf 954862087250813074) (lf 139650862661696) (lf 954862087250813074) (lf 954862087250813074)) (lf 855787295844221082) (lf 999917878962176150) (lf 140203773485287)) (node (lf 2214846491) (lf 9371810785588751548590) (lf 68725987057693) (lf 17114579134)) (node (lf 58827831861283) (lf 127007083520195) (lf 8302034753247350751392) (lf 3473749)) (node (lf 12282388643) (lf 16040730831) (lf 61030211084331) (lf 1474612)))) (node (node (node (node (lf 1245321) (lf 117659824472116) (lf 1245321) (lf 1245321)) (lf 828761849185206420) (lf 1008921229322191048) (lf 68727060930661)) (node (node (lf 101715094462601) (lf 119861129461846) (lf 101715094462601) (lf 101715094462601)) (lf 139101174472891) (lf 123709622509721) (lf 132507192074449)) (node (lf 123705863954589) (lf 869299194305052832) (lf 9298167940976811344028) (lf 3162383)) (node (lf 3288703013) (lf 128107668906183) (lf 130307766132963) (lf 3359083))) (node (node (node (lf 10403094675) (lf 125356540198966) (lf 10403094675) (lf 10403094675)) (lf 855784546461073558) (lf 1531274456747122756) (lf 139104396091597)) (node (node (lf 10404368998033204142098) (lf 126458870415456) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9298023808194401632412) (lf 51133398212635) (lf 843863)) (node (lf 15235080355) (lf 55530236715075) (lf 123710025195679) (lf 3211569)) (node (lf 7449485359) (lf 12175256455500821782594) (lf 128108608643239) (lf 3391869))) (node (node (node (lf 10182981046451145187346) (lf 138550948364346) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 1414164371881812010) (lf 1761367) (lf 69826572574767)) (node (node (lf 85837127663781805736280084) (lf 139653681234026) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115691372703) (lf 990912328639266970) (lf 139104127525053)) (node (lf 100617059360931) (lf 125907840344261) (lf 1843297) (lf 3547567)) (node (lf 106114751783085) (lf 14832738507) (lf 132506789404901) (lf 105563317338136))) (node (node (node (lf 118207768879251) (lf 123158724870216) (lf 118207768879251) (lf 118207768879251)) (lf 1548349) (lf 1777753) (lf 140203773485231)) (node (lf 14966595743) (lf 9371806279240076607646) (lf 139103322218715) (lf 3195139)) (node (lf 102816082665643) (lf 118211393151171) (lf 1013430876934635680) (lf 3359067)) (node (lf 6863008549520194945170) (lf 14966972615) (lf 131407546245291) (lf 1638472)))) (node (node (node (node (lf 1679517) (lf 126455917625396) (lf 1679517) (lf 1679517)) (lf 105015777091763) (lf 1080987069898653896) (lf 110016382146554406048989228)) (node (node (lf 101715094446217) (lf 128657222615126) (lf 101715094446217) (lf 101715094446217)) (lf 139100906021037) (lf 15101272277) (lf 1085498367919587504)) (node (lf 864779649745649816) (lf 13356277955) (lf 53332690034775) (lf 3277077)) (node (lf 11611234469) (lf 128107668906181) (lf 130307766132933) (lf 3285391))) (node (node (node (lf 12013723795) (lf 138550679928886) (lf 12013723795) (lf 12013723795)) (lf 35737953558553) (lf 12544200349672429617172) (lf 9298240007368016167116)) (node (node (lf 120409073885339) (lf 139653010145376) (lf 120409073885339) (lf 120409073885339)) (lf 35738356244535) (lf 122610379350227) (lf 1900760)) (node (lf 1351717) (lf 55531042054213) (lf 140202833862863) (lf 3473717)) (node (lf 12819243183) (lf 129207314784459) (lf 127008828350631) (lf 3506557))) (node (node (node (lf 117108525670547) (lf 117660629778496) (lf 117108525670547) (lf 117108525670547)) (lf 105016045559963) (lf 119311441748119) (lf 140203907735787)) (node (lf 14832345243) (lf 105015911309487) (lf 68725987057755) (lf 139104060407996)) (node (lf 100067236438178) (lf 1026932878649893058) (lf 12986944728738600452128) (lf 3408201)) (node (lf 105564995961004) (lf 15906513101) (lf 132506789404873) (lf 119856968712216))) (node (node (node (lf 118209782145171) (lf 131954818023496) (lf 118209782145171) (lf 118209782145171)) (lf 68723839311931) (lf 53332287348809) (lf 9372026984762366017710)) (node (lf 12819095703) (lf 106115691421881) (lf 121510733455517) (lf 3449251)) (node (lf 129205167038635) (lf 963883583378350274) (lf 15369789603) (lf 3375457)) (node (lf 1387139475112755220) (lf 1712209) (lf 131407411962027) (lf 1835104)))) (node (node (node (node (lf 148439304618014) (lf 139650057355316) (lf 148439304618014) (lf 148439304618014)) (lf 105015777091735) (lf 14295916691) (lf 132507057873069)) (node (node (lf 7969714099905612644488) (lf 123159932829786) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 139101174472885) (lf 14564368537) (lf 1085497268139327664)) (node (lf 1335331) (lf 13624729795) (lf 69825498701911) (lf 3244315)) (node (lf 12685025453) (lf 8560226109437932765320) (lf 1062977070778040516) (lf 3482023))) (node (node (node (lf 7748434236364146507923) (lf 116560715481146) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12416639157) (lf 121510599237781) (lf 9298226494919463764140)) (node (node (lf 120409073868947) (lf 138553766936676) (lf 120409073868947) (lf 120409073868947)) (lf 69823216705591) (lf 121510733373595) (lf 15571026104)) (node (lf 99517413499043) (lf 11953940565911115702338) (lf 122610245099679) (lf 3391803)) (node (lf 16040452267) (lf 981897982156300482) (lf 1044962122311188646) (lf 3408255))) (node (node (node (lf 117110136316053) (lf 126456722931776) (lf 117110136316053) (lf 117110136316053)) (lf 105015911276699) (lf 122609976631447) (lf 132507192058063)) (node (lf 12684861589) (lf 140200551866527) (lf 53332555767885) (lf 1720444884026638398)) (node (lf 32438747504683) (lf 1630279) (lf 123710025179297) (lf 3195211)) (node (lf 12550840499) (lf 8707854109071898132676) (lf 15638241481) (lf 128653061865496))) (node (node (node (lf 963870386017198226) (lf 119860995244116) (lf 963870386017198226) (lf 963870386017198226)) (lf 35738221977645) (lf 48933972287513) (lf 1974385)) (node (lf 1318945) (lf 106115691389089) (lf 139103322218709) (lf 3383707)) (node (lf 129205167022243) (lf 1646665) (lf 15772442819) (lf 3490145)) (node (lf 101716973740181) (lf 114912858317001) (lf 1071986469458493610) (lf 1966192))))))
set_option maxRecDepth 524288 in
private def p1835613 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc9626584cd064a0f02556c0d5099d2aae32e8aa98d5e1fea387c7a90e1d2a9e18c83c0954b1abc4494aa3890e111a2c5c42f12ea162a550c60b0d892a7e2e38586953b183c19b8a9b8d8a270421747658f4e1d9254cc6670dc52a5e0f286a6952b173436288e30b111e263d387888e331e9c38c45f98bf21342549c1290b052a462ed86bc8eb31e9c3ac4a75890a29d2547c5f904d92a3601d80c0951715c4544c1dd0d4d2a1e3078a288f5f1ec43d74a85806a099a541c65d0dc5294623b8a50950317442de47af8f5e1b1253fc2810d9129f63cf879c94f70ff41c14a7983c61a9a4b8c41908c91da63b4897103e910ae0028009085529de35a83108eff1e043bf4a75883223b2539c6090d891d3600380bf0e9924f649e85ea94e31a941de88fb04c61342537c2790d9129b60ef826694d7017c0524a698aaa1b24533c9950ef1299612180a294c70ad43724a618c861b924c5c0751315297e52686a694bb12544f14a5b86da176424883a294b3124435e4a5788fa2956084855483ef012c0fb4a5388f629461fe8552949f15e42fd40918132024401f4a4d800a001c2c14a4b848e0292524c337085d291e296856a948b10a40604a4382021562520c1530b8528fe0a985be947b13bc36a4a3b878213223a6c3c109a11bf637e874c9473138421889c10d95238e4718788946f08fc0ee820a946b0ff43414a3387fa1a22518c60b0d8d183630683390b0d28be2ea86b88ddf1eac37747118e22007a516c04b08651c0e38180129457012c2184a29866e161a4bbc9770b0d289e02581f4944b161c4ba842e933b10844ce4a2382c2059c25984b1015202ac1d683a911ed288615d86de8ebb1ea43ae42ad86320f341ad42ab855a00541554a1f8836132a50ec6d50da614244d44a1b806e01ea4bcc2a312f128661eb83d30b3d285e33081510b79285650a85030c661b4250ac9990da21b4c2828978942724cc1df4a118dc61b9c16a894893d70dd44f5463f87ba006c282863e941f0f641aa4a0d88460dcc50685bb08da198432f8079004d28360048373141716ec504c5bf0cc2055a503ca0510de12344354a05892212844484a0387b20d6a500c7ff0fde17343fc49ff8cc21a724fcc2a10c6618d44fc49fd8ae2168a4fdc2a10c6218bc4fcc90f003627de15186d485431b4436982a1121d27d63fd85c90fdd243e27d890e880b198c202869c93e70b4437344a3894615b24f8c36b0b75262e244898a93df175c2de49ed856e0bd23adc79f0eb527ae32f85ba93d318142cf49e782a608aa4f2c1a30035278e12386ba93c3091c35c49df8cae1b8a3b6c7a70ed9276e15382a513b527762b986a693b718bc00d49d983be0a2410549d784f209424eac0bf09a126ae21089aa8def1bdc21b47638ec61ec43bc49d3862e0de24e8c23f0d79273e05f826c939b0a7c36a49cb81f6070417549c993861b224a9c97712a5271e1a8859e935318bc4d449c585a2261a4e1c8e30e692706471876493470b144d149bf83ca0b6c13349bd87e21a724ddc545137319c437149b786da16ea4bec6e512fa1b9a4dac1c1004d1bde3b2855b0dee1dea4d9c5d50d6d26c611f86ba935f1ccc3a249ad848a1aea399c7b10e6526ae29484668f0f1ec43c349a98c62006a4d3c5e10d6d1c6e3d4871a8e3b1eac38e49a5853e08ec18649a383ca08a24d0c1dd047e08a24cfc2770d91267629d899b877613424ccc6350035265e32e86e4932b1ec43d74993891a1ada4c8c4870d79263e24386ba931b1234299856d08ce11ac21183e30d6e0e341bc498b883211a24c4c4910d6d23ce16588f2930f077411d8228930b14cc23349838a7e11b24c0c3bd09a125fe37e873a92fb151c4bdc665004d25e6150801a8df71bec3b44977886625d63c5879f0ecd25ce0fb876912e31e0439c47578eae25be3d887628f771ef43dd496d8a7a11b24b5c4d70d911cf612086b88dff1bfc39e496984821aea4b3c5d10d6d259631086d292c7126c35b4961848a1ae24afc2e312bb0b84013495b88321214234495983ba08fc115495784f207ca4aac3d90035254e19b858a92a3038c28883cf07ba18024a7c4a50d750a6e14d801a92670f3c499494d8832121c2334169835a05a2316c5a30b420f6c316801a9297168c2d083db06a925261f8893a928f05fc30149458c0e17aa4a1c6550c05250630585e8927f182c47785e9127b1eb43c7c7bd0f1d24ee0e28026927305e413649378c8a22ba49ac3d1099d24ce1e886d092631a9412c84ca925f02f4013492d82de09a2495c2df05ba009a494c5770d4d249e33186e2924b1f64025881292470b7c2a386ea823b047407e492181c6099a48fc0bf09951be637c878a923b150c48dc541004d24662bc86a6922f051c2d246ed800604ec3764915899e244e2148911884e002a487c4f90035243614c88f492170a6414b801a921307ac483c1ed001524162fe8603034e240e1e8801a92030edc00d48ff8cde23f633680268e231c44382c0130de31bc438248fb8afe0ef430048f98b02002a47bc0030ddb004c37687a90e0523d63148627003523ce0ef828904cd23c630788ef85021b1a476c36d08c923ae19b886e91d30d8c473c3b906512396388801e91c71bdc3d948e1863a0c642fd48df88462376212800a91b701d423448d980be112246bc0d30035) (ReplayFast.packedGroup 6 0x23da5bdc49f16f52e0e2ec86b697032dac284850716ff23d44bc86d296fb1fdc28b87f480070cf4001875496f7092435d478f8e261e3c51185ea96f322345bbc6ab10f92dd64608b738d56224a5b8c7f316df1aac4014b6d84861ae25b5c6d10daa0a8c47a4b6983ce0562293cb6916d6227c293889096d7146c28f888e96d322dc44e8517115505c60b885fe96cf112418b846896cb0f941f783a28c7305fc31c4b6387f60fe43884b6180c20a741064b5f9066182c4174b5d86a616925adc1bf038604d25acc1510b852d5e30e85fa96ab00941f586030ede06025a9c5d70b752d4607c8080969f1ab43548830969b0aec15f8822968b2d145a5c8cf0c1623025a4c6450bd12d1e07a80c0968b161c4604b438c16161a596cb2d1196182c45e4b418042153259fc581167b07843534b3b883a15fc3534b3981f201f259bc34307392cd607c8082966715ec2dd4937926e22c2598c20d042607840a44b2f8fd208dc3e34b2d8c12183c45d4b2b8696002a594c44901c21112593c1e3083e1a9a3dec4f30f792c9603b8228964706542fe47b1800a078c3d84b2194de1b1430788149473005c0604a0d8bf61dbc320475f824a1d7a4f6c231048e08fc3f08835021227b23dec4b909ee1dbc00d47b180b21eae107820d034605223d4c49b0f4b176435e479783ce07a40054781877a0ca23b9c49b0ee3177c35e476f8bf6066c301475f832e051a3a7c57b14191d0e2388a3880271d0c00940038e86000a00fc797003d1bd63cb86f48de71e9437947158f4a1c523a0c7ab0ebd1cae3d5872a8e531ea4394473f8f621dc2391c7b10e7d1c4e3de876e8e1b1d3c3a040cf8f02033a384c7810ee5033e39180ce803f1c4c00f40138e1a004a383c70700251bd6384801280071bd400146f38de6000a58fc3dd0035251e2c08946952b183c54a403d807600f2543c5cb150d1d36214874c961b15cc5864ae783ce2b9a50bc57d142d250e2bc894293b3177c52c4189848a27620b4c18902d12a9e1e68aa6963b042411c82f49637038c2898b1980320aca58bc3bb09912c561dd860096270fcc1f2869c96231a5c1f3869e8f4f0eec2bc86690bf51e7e1dd83f48f271e7c3c947358f4e1cd23c8c7b10f212c3e068830c961b188c2fd83cd0b3d2c2e07a82668c3b187430f801a961305dc132470f8e1e007a583c19b03052c1629986e6850f139c14386c88eeb0494132470b80261dd43854aed8c121b1a3cec4d710fd1df634b83d70d391cbe3ce879f0ef91bc657686828ddf1bbc00141cd839a004c378872e8ea71e943a94b03851e1b4a580c02f01a601a257fc12d0256099257ec4d70d892bee0cb826495f305fc1324a8583da2a1257bc36508c92bd629e86ea95e710843534af181d2034408c4aef8d0a2bb63638a5f932a1e62482c34f0b3d18e6136826501aa241231bc637003218e201ec03d14bd2bae57586ad0d662272575c8290d5620e2574c8c90d562252573c153045d2b9600b80150c752b8e20d84f50daa287c570c4c9034e0354499801a85d303dc07d894c85cf0ba401082e6947f15f451f4adf85b2252256ec1bf03052b6e284850700352b66281850500352b5e00b801905512b4e07d82ea958b0ff432285cb0c121a0a55dc471085d2896107820b01be019250ec84b04ee21824bec3d7081d1a2e560897d15a606dc33286e30a662b044ae8ac515761a6c30285c50d162abc56b8ad9102e22bc43989a9054e1b5450e84d3144a221256cc95d15821a2c5698665036e0b843718533158a2b5c55d869b0c0a17143588805104a20b44d482a70daa28742698827144b0cdc23d8a2495af176c3fc4ad395822b4c0134ad5866e1fba569c2e3155e2afa568c6b10fd12abe560865d150626cc2ea86e50a8e11644da85c08d172b043458aaf159f1994566c2dd0dc92b062a289268d171a2c560865d15061754563c6e508b21ae42dd85c10afa070410e815695832b0439d86e7124e009c1718abe9583199456386e48e77151c2a280268d17257439d86d313661adc34586e30dca15142a38ac0958f0b8455f498d88f629224aec491134d1cee4ae86650cc6195c39d898d0a7a108427c86e7004e03cc07b84d108da0c7c1e0498d8e76038c4ae86630cca19745638019004e151c37380ed01ee26344a6850c958f1cec071895d0cca198c0f882a9158e2b2e2a380269593176c2d34ac78cc61994561c6e715670b54013473b92ba198c332844f0da2069c315862f0d161ae435b8231092a12345598ab70e752ace29e842109961e2e06a801a8e772acc237865d0e762b0c3c586b111711e2e32e826f066e1e2c45188af0fba13540258769085d2b0e559865d105e1e2c418495d8dc61b942a2854715722b0c35c86b7092a2572562c6970d3a18bc207495d83e225741254ac38dca1b8c2a285470baa2b064ae8abf8fd22af635887fa954710645514abb8d22103c1ea86d095730b4c0134aaf804e24ac5574ab7804e0b8c557c5470dcd1e2e368868b0d7208c435b860504de1cec2e483370b0e1e2c3cf873703ea281e02587c68e7711bc368862f04de19943318657140e1f444d4804b01aa07d4557873b10da1d3c26a876b08612ace5558ab30da21a2c35b84870fe52ad607b846c95671974332866310fa221401385470dce0b8c358882695631abc4424aaf923a)) (q (ReplayFast.packedGroup 6 0xb4c3724d118aea15dc0054d0f83c234360f1800a8f2b16f42dd836702a6002a30bc0130f2a185a642c41b190a287a685c039167134263528227045603dc03e4c7d874a31f41d04d078066019a682c0df00c51c06357880e89bf191440c41fb872e283a044c20f00662892006c04b021207ec04484df0e020032681c0e301ae09a2680c3db06ad33fe1e683be99fb03540604cfb854a2b6a67cc60f0b1133de0cb818099eb06840ec419d833a0762679c29f01ba1b52678c0d9061d33be06e811899db035c0614ceb8af2170a674c14904211bb614086cc86730ce419886ec99cf1784672c4a10d6d338e2508b829387270c4ab4c998af219ac64c4ce18cce1b9213fc0f100f907ee13f813b03f5337e29f846699bb01e41174cbd82b2070c65e4cdb892e1aea66cc4e1085d335e26483f30bf533563368cd38a821baa668c075091f123c4d54ccf804201f2666c1c102b1332e0e18158999326543a24cc785a21b9247bc32d11ed331626e86c8998713742184cc189c229ba65fc17d04d932f60dd85fc997707141764cb982fa0b741364cb7830609aa65ac0eb010532ce140804b09c207d439a87b314fd32c60df826c8ed3012c23a8769145532be12586ba886f11fc21b4cad8bc21afa655cc390d8d32a60ab85bc8c27055c2e14285850a184a653c41b0895329617f8568994709244a74ca18096318264fc1b903b1327629686e69937145c5284c9982fa17f264bc1050ab5325607d80f504d1324e29b8926992312344d64c8f814a0284075811a991b042451587630aa9322e2de85c3191317641bb4c8785961b9a3d7ca510f5e1de2642c3eb099d0bd63c182f4963f03bc08d44db834a2c7a241c48309b5320e31286230035320602f820c98ff17841d24c7d86420f8c1be4c7b854a0a9c00d49558da61b4415282a712a931e636986d10b42038c4f24c77852e0a6456d801b07b61b4263acaad09ea1b54368829705320f6c00d4c7388ea012c3b4843298e3035c1354c6f84ce06641364c6d94da09ac0de8b0698d71e1c3cc4c4d89fe1b4436a81a7189a006c1eb85650ade0c14634c0ef022d313606d80df1899319e16d826498cb0f3c00d46ed82721bb25ddc5791775185614286150d8d318e11f822698c309e426e8bdc98bf03c403d4c5d8af6316e2be800a96c32d8414d4c598caa16f262bc46907de274a62ac49712d1314e0ea869a98a31c343dc4c4f8472289a626c4ff089a15bc2b483e507a61adc1ca84109897069c1544c499546112427e8c4787120c5c1ab4c09883613ac2234a1589422e4a4fbca150a0a27da4ccc6331331136e20c8446896b12d425880ab0152136c47b47538ae23022272c5d50d7909ee13d87530e06139430886c48ea7139c13e86c8867f0cfc3a9870684f709ec309c6130d8d311618c8c43879a0d5a5ffc2bb17fd1e0e37e87829883106c27a8446987f129c3b84c3d87fa1fba61dc5a10b4a177c1aa49c3938629ba61cc9c303e930de1a88448986b29bc53385529867174435e4bc584722f12618c5d9136d1e9625387a494cb01d424a8a6491db124447647778e261dda617c3e3082530b65a384ce9857126c5fa4c299546303450f47258e4a1322613c5a5184b1d7c3004c23885230860f486a6982f136460b4c1f85762c761388b1c983b0fbc2a54c1b83ce30662c086a6982f02a42594c1581ea00fa609cc0d099d1c9607a84ce8217042c00f8724982305542e14c0f874e17ea606c0d3005e018a605c7230e8930262e989b6980f188436c4c0582ba17f20c6c27b0d8e06341274c038576300613b8bff82120bd25fec99514dd1e76270879c97f7127c35d475b8e6e1d6c1c14bf98f6e1dfc2aa4bf78bb61cf25fac35108892fce1a5844497e3108424a8ba897df011c2184bbd89ea1b4436a841b177a2b825f6c6d50da618d44874beb82121f2226fc4df17652fa62b985a097cf04ac0c04be58a762f8e1668026978b09c45e24be1894e2e4a5efc867056e20e25eec76908612f6e24a8b8697b314ec0134bd786ea009a5eac33708652f4e3bc8a528b1b0cdc2c64bd189222e0a5e7c8bd0c8e22ea21bc337086d2f3627d89f68e0b09243824bcb894e2e0a5e4c49107492f1e2ed86b8978b012c58e89af935e07d25e1c58102ea17f25e0c5710b9e16825dec2a312f224cc1ed84cf177a112a570c6d50da22b842654b7f96d613e427d8b7e95c723d43694aad89ea1b5436881a708362b8c55686210c66006c06a80df099e112c5dfc3eb154d2ab627a86d50da2069c20d8ae3155a037c00d8933099e2ef60178b46955b069c20d84f5088e112c24d83db06ae006c18c8aac977719542dd4705892a1aea26fc4e309be1c124b9c04b12e62eca5dcca530fc12ede42e85d110bd2ed61fe84810aa52ece23e8a2a9763281c2184baf8da61b5428488f4975b121c35b4bab883212245d4c07508cd2e9e1958ba58b46167c0d28146974701d41144a138c42284c56d86d09743232c1fe8874942718d42b986d3034606642d285fd0c020d2c1f68a12973f17442ed8b9107fa23125cec763085d2e6e071850c9733055c5cbc0090246252a5cacb95110211cc4374b9588e211dc43447c58dfa1f125c9c5df0d6d2e462e885df10e51b0612486c0971f0fc41bb4b8d8ae217442dd4b8b8ae2167a5c4c49f170f090c35d4b858156) (ReplayFast.packedGroup 6 0x31a62b78c690ac9379e4cc859701be11324d3c49b134d2e7626a8337173a379a730c5d90d71397e31185d1171a16f4701812b0c05276e36a89db0da12e3e2de8b8f0b7d05ee0bd80269beb1b8c6fa86e49cbb170c2de85d306ed2d7633986e4887710ec15282a716b910ee35282111cba10ec4cc86d89cbb1a940308210851b0a34145801a9cb7174c4f8471192161b621d4c3a90e212d76350801b13322d7272cc6a1128e17f448681a707a2190272bc29715b53956518860b1279394e35086710dd60fbc2e14e51858a089a727c0c3003603cc14b8e4d82e60992725c6e50dce06fc724c3f3004d1276029849c99db09ac13280f319d9391e132826702ee391605b801a9c87175c32f836b0b81390627b84f30035122620c8489089138fe02f80db01ba320435284469c7b03540614e3b98f61b4c71cc1a5042138de28a86e69c6b1b946d6822e96a3118c5a84e338ad215b41ea8410871b14cc58286e3038a0b946f180ed08d60e342b64e318a662c1437182df129211942358e2f884a01ea716c0e3055d38ae0d381a5042538a62708aa084fb176413e4a4789ba13843fa8a470fed389e3048a731c4b297c3414e2387da1084268896d0992388606b8dd89c3f38742338419084a019270ec02d00f52c2e07d8b0a9c371a8c2df8b331c33070c0ab4985891a261270bc4fd0a02006a70ac1e9000a256411f802d0f55384e27984ce9c2318042fd81bf0301383e03f80fc9c1b17ec2ff85811c1706f40c04e09848a2cc2703c1dd047e083268cc4f909f631ec5714bf59a321b4226dc35117ea167c2d18b2909b5305635186a101f23052702c577028d380e1f4831f077d38061db801b09e202c42654dff80ee08ba6fec1eb001537ee003807c9bf319cc3754dd981e237626fbc0d9022d251626e86c48e8302dc135472b86d21192377c0f7007d18360a880268aa311cc54e43af882215921cdc543004d0cc62e68d4484fb0e6c1cf84a7001d062e2488d40819f123423240ab82aa16f2022c4e115421ed43c9894512821eb43898a7d0f661e243db860b1a8a18342c486830d0a0cc4090818b07f206b45b188e50e561d043778169075e02ac0228c1704fa15440674df581f60b4c29b80269be714ac0134df18482089a6f7c673004d37b61dd83bd06ed37ae2f0840d094232b42b28249001e31fc1d18317140537a61e783c09bcf11c428b85529bcb08cc3f44de381ee0b926f0c4d10992035c0604ddf802a144a6eec84d0c1e211a6edc04b1955376601a80c09b671b9c6d986e29baf202440287c9100e375611b82b7180129ee2e6833708f629ea2e4c5c90b8e21da6e9c81b101a205c543880a9ba319bc0134d47910a205c6a388ae89bf206c26f88169b9f171c3ff479d8f3a220426e889e9b9b1ecc3ac83829b9705e41324dc98796134426480d707aa144a1e5c3e10796104a6e3c2ad09a2132406b83d90a25323623e8c8c9b8b037c1594dc384da04ac0ac4dc181f236b26dfc2e11b7136f62a28dbb8cda1b8a6dcc66f0dc936de0e286789b6b0e841d183d306b536ce07b89489b6304dc33b4daf99661f1a6d6c1c3004d36ae03c84669abb1e743624d478fba32cc42f4cf98b92351a592c4191ab919de2e38cf88ceb07a4592450f8cea009433b450b8a16005c2874c6b8b9a31aa6bec60f15dd35be2e68d7c96cf10745b34b5587e62d525acc57d16b134b62c08d2c99d7199c6754c6783ca319a5f3c1bb17cd35061f48d6e8b2b16546a04cf7824a33da62fc03518bd36a61d083e30749369e54e882493e327c4013427f806a09fa6d2c243187d0a3e14786d49b47138455d4da1800a050c5124d9f82ae16fa6cec1eb0d4d366e20c86a69b33146c26b85529b2f079416d82269b2b077403a823d0455364e00280629b2307745128d59000a34ca6c7c42b0d4d32ae13c8caa9b1b012c11a81f49b1709e43634d89825a055a6c3c1250291361614a86d8893b12742234d8382fe17f24b6c42112d9360616586e49aff00140918a249afb0cdc6bdc4e11a8927be32e89ee9af3001c0314d7792d21c1403d4d7589c21b126b9c14d026932ce11c8cb298c707746314d7188422a5a6b7c31f06f135b630d86d09ad7001406044e989d20ccc2174d6984861af25b4c22916d208b26b3c041013935962e886b89ac70bb4095826c9ac3109c353491f8852247a4f4c7c10f7e1d944ca842f0d8a0cac4f44d5f84ee1b1a6aec6a5084a01941084d5b877a13226acc20f005a2892080c1010aa90c8e191837886fb0c8c1be4d57817e09aa6aac60b0b11026604c806a9aa70a040fa4d458c1e351254dc60915353546253849b00d5353e2708a729a9b0c741ad4d238b9a348a6a5c0bf099d352656284e10f3226545394c6b87fa0cdc3418c6b0b0d351e27083371a8b161c37c87b50d89350e18e83569a830c746804d3f95fe055a69ec281195534ee05280a3005a020a69cc05f088d34de13b88209a6b0a540ef8264988723846214d33845633341144d3181c2283c697c00700c934b60bf86009a53083c10580df1a510a461488293003534ae0f08577041e082c2d085a301be0f6c694c1a70035349e123800e9a4b11d45154d238c0e28a2690c419090e111268fc3dd01c6006a68ec2970da5346e36a86d1053226a268cc8f5054e1b5268bc5471a2b0b543734d138ce6))) (q (q (ReplayFast.packedGroup 6 0x2cb478e88be9e371ab43f44f0d9e1a160478a4f0d8042174c20d8009000a3b1c0608f07002e177678283568ba7018c0048f0d1e3615dc2cd892b1e46009c05e80fb099a2a9c1db817f06aa17f42e985dd0cf93c8e0f581c11e4305e409a4f1b9e1a018c00482ad06b20e2478d80fb004e0b7416b8f1f8bb23c4278ec8cd0c0e234278dc4cd017a009c0e282dd16b23c6678788029e2f1aa44634f0f8d521fea786c009000a3c34350859106b60ab400b8c2d09913c360318f0d0bbe3c3a78ac1c5037a17f2787c0631e1a0e241cb800906b60ab477280171dc20064787814d135a3c4e4d882e69e232d3c4014f0f800a03042668027038a257c29e8b5910513c36004835906aa15dc2cd8017079a3b867708ee581f603cc2664ee1800a009c4da80c1037a133c352813480c7018c7728ee1072e008c20d8005190a3c2e2238f0781a60302770c0631dc23b947858f06830b00540c24f0b8836008c01282ef1e1315dc0f386a69e0f008c0318ee5001200141ab801701823212770cee5083615047704f05872e111a781c701102d3bbe2e1812d0d4d3b960048ee50aee166c77783b318753c0605080a301b201a277fc8af1092217c40b8b1d0fb93bde4268863103622cc5e287e09deb10842324eef9dca166c2bb8063004a008c00480051dde0bbc77b8c3b002e030477a84cc9dfb0e5c1c484649def079c2cd8577004a00243d385d302a60d5409a801903093bbe772859b0aee018c0118009000a0dec775c0c1002e30ea772c063004a008c004800506b60ab41ac8017072e03041bd8b3585de25a417549299dca220a1bdc5410999018e0f58b35083624a459a8063001217841ab83cd06f6106c264853b1dd317547794ed98d5222e259ac063001217842ed835886f715043318ed880c707ac1bd841b125207ac1bd841b0e22321412b80b704c2001459a853b0bc60e5c1cc834d088e018c00d4b3583d60dec20d8c8504ae02dc1308009000a13241d983e906ae006c73183970732111c031ceef004a008c0d481db05fa0c0416281891a76018a388c57d0d4d0dee388800906563ba42ef859b06aa0dec00b83cd0a7614ac69686d10bbe00442e880051dee2cd42378eeb1df13bee77d88989dd717447754efb8d5e231277bcef71df3226c35788c69def3b8c7754ee98e2200241ad82ad06b20f4c1c485d91dd23bd629d8ef390062ba63548ae89de32354355889a9ddf04a43534b35804a008c5c382ed166a0624124806901413bb63c485870ff13bae76f86af15d13ba6696850f07e90dee774859b0aee1c440f5800906aa0dec1e68d2d099a143c13085b302693ba62bb81eb15e53b9e0ad81349dcb1384456471183d6009400482db0a821c442bb85df0b361744353815b083604d41aa8261079a1332388c5410e22106c770c4c91dab0fb437147118012150438882cb05b607ac0128023065617141ad82ad06b2005c00c83d31a5a13242668ed9072e1764350842104c23b540ad811b026a04dc0a68e6710023b84771cee31dca1f4c23c88809dcb11c423a87d89dc7224443e847d0fa93b8677087f1148e2a6c3fe4ee1917a222445984e10b153b7e448887d1132225c76ec4e1153520a641486b30d622252414c8290d5e20c2388cedd07661c4276ec4cd04ae1b621bdc59b0aee07ac0048355079a0f4c26683f504c20dec2da81349db723bc362885509c2216a76cc4c908360d6c1ac83d307120fd276bc29900353b56748856496af006c1db8b568e830a443a04ed381ee03c41364ed181e200d40414ecf89ee2a8a766c8c709ba228a158c01700320ac26adc4271ab53b2e1e983d90add3b2615286310da53b1e20d8c85154e133a762c4f508362fb436886211332035406f8c85099e2a9c22544a3881a128a761c6670dd53b0668786a69d7f137454d4ebd80be12225c2c5790bf902a60548b849d7707040ab4eb9855a0e7a72dc5711cb53a8e07a81e504da2c2c0cc81829d37151c2a28eb702aa3a8c35181e71d353a8e0aa822f1d46118c5ac4eb783d2009c0aa8dfe9d6b09e46c58c5104a13ace36886d505462662758c4d517651cae33286e4890b12143954eaf85c6009a756c4491652018a755c44b0116111269ec6091a793aa6171807104593186025883b18c22192753c37300153a9603c8dee9d4733746ff8def18ba3a6e74d800a99bb0b8c66e44b5865a12d2750c2d705b2009a74fcdad0b7d3a763bf85589d370dcc2e14e9983d205541668dfe9d2f15bc29884109d2b0b141334e93882215ba748c3f301f624ea747c077084a11b25f1c2cf17c539e63358669004d237634e86950342075a2dcc54700f20b8c0108ae70b7239e446e846c9d1b0ef47084e8b82aa2f5c2364e8984ee30043a2899512d53a1e00d835308893a1600b80d90822159a741c57b00153a0651280651cff00540a44e7d87c60dda73dc15505c2089a6f7c6711bdd39e639d842308d939de1b4846a9ceb0b6c3754e018a5e3802739c1e1001539c61ee8e71061e0c2c06e82490036066c134826515e203a40f684ef018539c61ee81a10036035c6818267036607ac0ec861b030539be56786e50cc6009a14dc29d0535240648084ca9cdb106c50f8901899202dc4804e6b8d42180c3b78be69cd310a40054e6793c2278c25385e29ccb090c0074e63890e25c2584c2971611) (ReplayFast.packedGroup 6 0x3ec24ec6e10a7a15044da895f0b8620a217dc0d701e60302031c0630bba0bec48a85911e2a12741a58f271ef63dd224ec9150bbe3c2c17d85dd1e621272706c2910421245648a8f2705f63c2c7bb8c210bba018c7068f789ef730840054f79988a12727bbc2fb0bba0b7416b8c991e213dd648f800a9e17018c2ee82fb123e356c005449d9d22127258bc5e10bb219f224ec5fb0bfe1a8413084ce85f7127479385dd05f6164478a80630696310c78a8b17001512762ee82fb0b223c54031849d1e0b03ec621cb55004d12762ee82fb0b22018c6ad85df09392c5e2148b17004d12767988f7506a90bee17d80630bba3ddc793841b0712310c0038027190a0fcc7838f050939310e03185dd1eee3c9c20d8c431c1b0d0c0054c43988a133c0608017002a350c708449d988638341ab4389883613242658c451e0e3c1217dc0630bba3ddc793841b004a07140de81b717ca238462183b700160e5c1c48395093a111c7838059005a015c50f895b00363c2c2a6814b03520bec6344f0b80b206dc0de82d30da2052c7854f77855a3b945f28027122613245aa83f31a9a383600c8e0c9eeb00647084be5838a05c470645dd80c617745f28f7506963d0c7634f7580c617745f285910bbe3cc45b0800b084e133c7b9c25f0d4d3dc648986a69a97247c3dd84c89843009c1f58b618852352a11dc1dd04762d841054be5984217745f285d11e213dbe36484e1110e2bb44444f57919e2354446887b11a623246a488b69e7f11b4232849518bd302e1098f07099d2f966058c211ede177403185d11e7e2f947794f3f8ba2164477984211ead3cc61e6831906a93bae6ec84cc9843302c2ee806305a616444898f6f12363d5a605cf6f0bba16440318eeb05ce0bac0128913154e302c36c84cf01aa30840604c0b9dd6018c48982e70bba1644605834b1842002a785c05900ae0aac0d4801a98173c2c7b78eeb05d6009455380631226177419585db0ba2177c4e98ef303820b9c15a85291dc23cc45ed895908de133c0538c0a9e173dbc77582eb004a2a9c0318f3e9097212c304884c9dd717742c880631dd60d2c20d8ec70d4e00ec0054eeb9ede17742c88063056a3bac2a086e10a5a14f43688aa7136a3d2c78585c30bb6177c48986a7099e00ec0538b4701a23be45588a470fd52ac6558887c948f291c429886110be218c6a4885a948f09dc128870d0f72291c4cf4f6f80462a9c7724f6d84e2094278bc81b102e202c40988191a922032605cc0b1dbb3c5c46a4c0b9dba1aa460588169dbb223446788b71dba234a775c0631dd6244c26584c901e62a9c7b5c02505c93bae2ee859b0b22018c1718f57084e10a43dd8eeb09993d5e35384cb099200ec3dd45dd922a17740318ec7017e097c7ab4f5988361a9a7abc41b1e691eee18c800a8bbb1b4448a80630bba1eec7ab8f591ed33c6c4014f599eb23c9c5f28b709ecf07741074f619ec2002a7adc6ab0fe53d667ac82411eb60e5c2f14f5b88363d6c2238319001607a47b0c02d1a653d6620d85d91eb13d6e20d84c89eaf177448a8f271ec23d6c1778f571ecb14a45754f6384f21faa7b0c5dd122a3c9c7ad82ef004a07140db8f4b0d353d7e016800a9eb71eec2ee891512d2121c7744f59988a13223ddc5dd122a3c9c20d82b505d60b9c7ab8f5b0f76125c7ac4f5d80b2002a785c3891e9d1eee01287bb0a992cb603b800a8f77145419585c51546121c35d89b1008208c44008f0b165a3d743dd8587108e32ac40a47bb8f0a1be43dd87b50dbe3ccc3238a1c9ebb2134655881a9eb7245479385dd05d63d5c0db81c5004a106c7ad8f5d1eb33d642234f5d8aba1a6a7adc54d15463d667838ec69eaf245420d8025154e13227a7c31706ed3ad601a807c8bbb245420d80631d8e03cc2ee85410dc214b429e89b51e96009c0798f07056a0cac2e281b705a61a6c75a8317063a170c77c8f511e9e3d5642b8f538d5e217a7a8caa511713d3e59685870df21ed46af8f4d90821abc4244eb5814e002c01d84470d6a1eac3f388010fd62cb475a4f4b872a0f4c20745dd922a3b1c0798f07083613241e683190bb93d2623d88909e8f244c2678f43817e002a48ac915055a018c48984cf017e097c79ac00b063a1a9a48ac0631e6a0ab47728f43122a28e40138913099214ec7a2c5d91de5245615689149e870ab40138f418a823cfe48984c89e7b1aac76f4f3b9182223443d88d511a635bc45b42fb85f615ba79bc0d51bb13cd601082ad00c6244c2678a3909923cd479b82cd1e3d3c1e0178f069e6f0ab448984cf09923cd40108a39072e174c2ec8f371e7314a47794f379e620b9a79ac02114720b8429e85d910513cce59686c69e6300840128f2508d21532797c1c1038a3cb62e185e29dc300840128f2508b615325a2cb4511a928e61ac835d000e28e2157c01700320aba2e9c389062e0d62031cee100c6174c793802705ba106c0f582d70e223c42786c85d05022052785c8c1103e234c4338b4511c623c2770c0630ba63c9c01381bd038a26d420d8009056a3c342bb859b06a217f409a8f0b154e078476384c91dc2029c06a86d91e522d642ed84871dfe3be2795c6af11353bfe3f387ff0ffa182475a87ea9817212477f8c0b13ad3ca622c83769e4f03ec0798a1e9e4b087c35d4f0b883600147858ec69e3b)) (q (ReplayFast.packedGroup 6 0x17444ea4395872a192c32388c2872b231432888ca842f294c4294063807a095447084271b9a0c7418b831915260d0c54b8063072a3cbc5ec8aea80c700f412a8427063a018c5498a971c82110c4708dcd062e0c640048b351c1a0bb4145821718a6052c122820c842f018c5498e41007a0954213831d152e23846e68319062e2cd470682ed03aa002400382171e6938360db86a718a6085a59ac2dd1c1a3c2c37183e7004d2a4e01e825511c2109c6e6831d0632018c1ec835d0bb2109c4eac3950f3f2a5c7884395884e3c2c7824255807a018c1ec8f2715260e542c8859b0ba230ec20d8e41166a09521caca9300c60f64793803d188e0d6c1ab841b1c820e542ec81770f3e09542c089d509723d667318ef2962f0b5c01349d58bfe071458b83f313aa002a3cfc2dd05be1e7c0134a9380c60f6401e8a930b22166c61d841b19992f665ec8e62966b0b7416581db042e1a9a549c06307b23c9c0fd803d09a60cac2e28c4706b60d5c20d84f51c82176478e8b35152620041d386c51e5b1ecc3da87890f26161c45d88bd169222e259acf1105ae2cd47794a9385ba0b2c0ed8f2d18a62a4c3534c5383be314a796c2170d4e160c0b9892b0352150412b84d09e4f176c2f083569e2706f40db81a8996f0b5c0f28cb69c93134406b851291c30c7418c84270c023c54470826109a203ec7244f0b85ba246a782cf7309a13b560bb86009c1b0b7416f80270a82198c1fa4dcd81f63de2666c9090d4d314e0f5814a966b0b645ec8ef48f3f1504336879e893b14f477a425d83be383212acf1502ee17f430083bb0cf9085e12e8255035100f603183d9007a16442cd82171e2a127459a85d118763c44628c41b02e92cd60048f0504751b8625c85fb07e619f20fdc43d03f5127610b803d0b223c542cd806307b2134c370823b0bb630ec20d84f709ea390435382fb166a0b5424e4b35856a0aac0ed81a902ba1f9c3f588011e3e3142370c4b90dc217ea24eca8d1336009a11dc42704750bee3538b3f1a1908ee00383bd05f5085e01e859b0b22018c1ec823b042e0c5c1a2834b093a2cd45e1c5d11de52cd62e88009000e03ec25b85150b0a134c29d85290d4e009c5e18f27166a125454482cd17cb310c35488850fba22bc5f28816988722dc446881f10ce32343f24bc3802217442ed858509a63d5c28980e101ba038c5e181ef1dba1aa453282cd1e2e22143ee88af17cb32345db4bc39512084c12282e6957313c400d45f581f614ec4da8027038a170a24ec03d042e0c5c11d80fb0b22127210bc23b00c612dc01e85910bea0d4421e82170ba23bcc07d853b0d4e0de47858468842f018c2fa843d088613dc01e835109d608ec07d84b70b2214f42a086bb00222ae4353821701f62c7c7bd484b94e6212c3624b3593f20b9a11dc0630476001c2138f7694e729bc48ac81b14e62062177c0e101c6084211dc03d00c60f6426985f5083613ac1a8843d09ea2f0c48a85d104760bbc1bc84651de508ee2e883510836166c195823b1de611945d4835f0ba23b7459a8be50d522e443ee8481115d2f962e885c5166a1aa446288c3172222bc5cf8dcd14e52cd642888cf1192207c43d88b711a62cd4537423b84763c4a177c02305dd2f0e03185f509ee00f420d85911ef21a9c54684d11daa2a9a59aca5f15892c560e286e2922b176c01e45f5807a166c2c8806307b230ea2eec135001508860ee821082eb1e5c353403d807a018c0ba84b917ca03ec2ee84eb044217d42a687a71de517d607d891a8bbb0f645018d4d0012310a0bac221007a018c1ec8c470bba0e5c1ca8915083613dc2218e41068617d45758b150bb22cd40e28b1705d605d41dd8797048233342688dd904552cd63cf8bc3004e3c545f2800b1e4a3cb258acc1b166905d60ba80270b022c5259ac0f701e6002c0f4803e8beb018c01e85dd122a0d0c221839507320e5c1ec8c470bea0b541698b348beb106c62986e3038a0b946f186bb01da03cc04f824b09a22cfc2fa8b27001531465378c51049d3cb635184bf007d3c7e13c827710113b8601f800a98a70b8c1708b3591fa1e7c013469b908e267c42e45dd87b21a6c1ae4221807a018c11080fb097214ec5f280268443108403183d9188e08841cb8464844310841ec835d087a119201ec0630bba13ac21e803d1efe03ec59a8f7f01f6018c01e85dd087a13ac20d83d9188e14ec4da8469004e07141108ee11e3e311c6a18f2c84433dfc29d80fb00c60f6462385dd083610f42348027038a13ac7a5803d1c8217846298d431eb208841734f7f807a018c2ee843d08360f6462384651e8a3dfa09fc13f00153dfe03183d90bba1a6e20d8c4506ae001c17d42ef804a0bba01ec0630bba13d427584d3007a03ec37085411e96009c0db869b065617144008f7d9e3a1b14776ceed0f653dee3538f7d164e00dc7bd4f7d8016020c0f08f7b813e092a01ec5dd0836018c01e80071eef0c6417d403d8bba106c7bc806309ee0f641ab8f771ef6176437183ed09a200f40604f7b9ef2009a17dc2fb09a13de601180f3154e13427bbc0630bba13dc20d802500422a9c26880c10bb200f259ac54d004a2cd2793c4690d4e3c2e1108a1b0e0a0b9a2eec06307b20d746a68a030ba60ab42ee85d91e3124561568a03000e0bec21384d08bbb001c17d842709a2) (ReplayFast.packedGroup 6 0x34b40ef85c5146204cc132826f0ff21ff447188009463077c35348e180b201844704a2d8e22002a470c1df069a0a4400d8e4d00150dee0ef8cb48117022c50185df141d022e516839706b2174404a81df007a2384516839706b216445798b6106aa005c2cd8d85065628c425485db0d6a3f0c7e8820f0d4e022c48989a11dbe0dec7e98134946328b41cb83590b36025401e88e116c2077c35a84a5144928b604a803d11c22d846c2832b0b8a28b41ad8359002e17842ec8fcf001634b4518826f0d9b3c743fc85870df21ed436688009463077c13281251f851b3651886cd16871fdc270888691c72d0c4718a309f7b130c1364f8b817a14bc2664a2d812a00f44708b611b0a077c19585910bb617442ef8fcf145a3bfc3538edf88422e5477c8edf0d563d5a516cd8506563ef47e88f8a86f7096c0bc8a2d06f60e6a7e9c15b02562d6c13684c30dd53e2e5ca8ef91dbe1abc54dc8c5110a230c7c58a9a9fa32d8477f4fcf9f7632747794fcb8c8e20d2790cf21004d3bfe696800a9ba317ec7c4867c91c3077c1e682ad0522166c1328a6d04ba02fc46b81730f7502562d5809511c21b4204ac5ab012a3bfc6e885d9188a0d5c1ec8f95090e2dc27d3cfa700f93ec63fb851f0fe52d060128b409f2b106c70684469efb05541134eff8b56025419585c506b217842ec8eff1af63b7435488c5117222147c58d449dff16ac1ac85d9012a3ec47794dd1812a3c626bdc8c111aa234c4468d7b116d314609481488b57174404a8f110b2231442d54cb58b221a9a2d5c59b0b22025461d85df1e62283c2c885aa8eb712944d645ab802e2a3435385d103f710847794095807a07ec04a85d10bb231141ab8359002e0f6420d8a8d0d4e16ac37241fb955a1b4436983d91406243c0d1859118750256400803d012a07ec6e8875b06561fac3ff85c50fce1fe43078cb49ba31b9c4bdc6e50a8615044bd475b8bc6200419585c50eb6134c3ff8d450ff1334e0ee823f1ece1a9c09487aa8eb70e5c20d8389088e0d8659f8f5c83f7025420d803d0b221a9c1b086e70a7a07ec77c8cd31e9907ee0fd86b50eb62a3458784ce99a7166c1a98eff007a1b9437385410a7a150c28a8b7b0bbe176c64e8cd309a63d246e887fe9e932e444578895102e2e7c23b8c349ba31c0453787b70efe1fdc3f786af176a1f52669c41b088e38346e88cd29dff26b4122829b0882084a1b0c0950836164435385df007a0d840fd8fbd0f2e3ad63f485d38d661fca1b0c095083616442ed86a7007a32742e985df065617141b0849f090e1ad43ad86e70dca2a3426787250a82029c05a8eb51b5a002c11681310c023be477f8b27964e3d32739c6af10812c9e593885f056e20c2593c7e9056e1abc42b436188363ef422387eb10021ffc1b087fa8eb71b9c3728cd30a8615046e843619e3e01043fb87970fce1fcc3f787ed06c20ff423b8de50eb607d22e9cb271ce5025601e8c9d065617147a48a0306b60d6415685d3002e00641cb85e1093a02544d686e70dca0ac42a18c9f06160c3c1248118812b32747e5809515772aec441888b1a8a222255dc7f710023efc3d987651576224c6a28898812b3f2c1578017151a00647ca8c9d00321a9c2148095026e052409286010fee3df445f889b111611c42c54f958d423834108812919d13d2601e85910b36176c2ef8c3b141e3cc400b8a8d0d4e1b9c37285430a823e5c7ca867887072e5441e884f108a212441f884d070621025cacb9510d63d2443e4fcd9f1622127e5cc9d1f9320043f88fc789c21fda7e2c8d109c222ca7c5cf8b118d025600c80171f860abc12289ad0dca083c5128095193e0c427e1c2110416091c0324a8d8d4a133c3928a8c9f830de42354fbf8d923c7c4038a7f10753ef624e8af507e20de27cecf1f1f3a201a50ec6c90d8a2874304884d133e218a7ddc4210a5213227dcc83d0576214a7dbc8cd116233644434fb588ce3ece1f783789f6310842948efc9f5f10a47bc4fad806a002a5efcbdf10a1260e21089829f57213c42284e1107d3ea642482bb10bd3e9e07c80f109993e9629784cd01d215aa66bc3bb19ad073e0e781a88bbb05ec2ee4fa381aa2a327d0c3bb0a5613222eec5fd1b5a17727cfc85510ca336442d4f9b8996133c2a08aa69ef3009c7cd800a945b1bac7bc84cc8eaf1acc41a42539102204c51687d88363094c12881b102d50e0e1fe836119b21d5c1c14f9d850220ea587c0d5161d3e6e352814f045d3e66357887c9f2f1a945ad891299e3037c6784f959e623e4e7c4802699a72a9c7bc8cd29f23218c15b88349f1b3e344134f8f804e2d640054f8d856e21527bdc52f1ef53e2e27088ae9f1317ec0df86009f0f1ab441a4f85804219f27c1c84d14de206a7c0c0bb00153dfe3078d8a9ef713342b380e9018132d62c388e31b150e261c48ec7196a111a7bcc3ed154d37ce2978df29eef0e2476384470a863c1a15ec83b057a208279ac27904a53cbe7af84689e17006c782c057001523e623486a700ee23e2706c4c9196a133a6ebc6ab112d32d607a8f06968b02943d88cb501412cd646088cf11aa2d144718aa0952731141ab83d90991275642782bb10c9238627a8a028ca313ac501438989920e240118aa684ab1a6c3648aa11439018e6eb8812807b00f412a842706320c744708dcd00c6)))) (q (q (q (ReplayFast.packedGroup 6 0xf43c6497b978601a41ec84eb125b3d141ae490780d212ec01e834b1c821e3604a808b120e31ba23ac069097612e425b83d9007a0cac2e285db0bc23c9c6238d4306ba00440038009087a13dc2218e4109ea13ac4bd8ee90a7e2f645b386a71f1211d43c68cd3135a01ec58f8a4a8f1b07bc10d86ba88eb05bc400826904de1fe447187fc872f06fc0dd85c2871315042a18b5d004d0e0e14b892c85731dfc528408b83d605cc13640698116001c2138319063a073c03484c88443090c7d341cf8db2133c39286a704b233f2034c38901160c6418e8a8f084e0024003803d0656171403481cf193a3e6c2a085430a7a38345a38cfd004e005406882b91faa0d0c2ec8149070620a41108fc915750e0e1878c9f0dc90ae62a08543004e06ac2138f9b000e2d1c06880c7002e029c64e8f4b063214f418e80090656166c1a2834b0ba232d477c8397151211d42e285d107062e5477c8f1704f21b9432187870f661ed43d6876514fa1bfc7db8f9f13ae3cd415c81611df618243418b630fed1e1e7b788b1143a2bb4470447584823f421cbc1ef17222ac47a68b27148d073e034838901160c6418e8a8f084e0cac2e28787039e1e346058475072e17646bd8ee71e2226c4768cedd0d52212413c88169c8b3c7472288d098170cac1a28a9a9723091414d8c0a953717447ab8edd0d522e44457888508f62a6a3c6c1cf0f0e0c64213878d08ea176479c4475804211d23c6c52917851e1e6f981cf068e1a165e18f4506563bc479d8b951e790d1e29d853f004d073e18c8427000e073a131c3f30cf5073e2678e0d168e3b3c5b841c98a5e009a034cf7501160c6421384cf016e1c941c4831d151e00f40e78b1f1dbe150429e8027068e098c78e8007065617147ea839707320d042ec801b0ff21b340b7858704de09943c6878718ce077c62986fb0f323b4403488010352027c6a381c91dc6177434286451f6d3f565ae85e284c7166c1a48cb50036096413181a903721b9276fc1cf1eea022c18c8427099e02dc1c4831d151e00f476f83471faa0c74213832b0b8a3f5c1a085d900361b340b7826f04ca07947884fd78656171479d8f1d152e1a9c0ef8cd70b0e1ab437c8805106e1ed476d4fd5863a17443cf4edf884e0c643928fd4839f022c18c8427099e02dc3928389007a3f5c2a080271fa62d7476f80090296178c1a081ce9faf3dd40458319084e133c392803d1fae00942a6831d062e001c54b86a704b23f627edc82d09c2209a722c8cd10f2222c45f8e4511693f663828af100f60c3435a84689faf109c7eac02707e614ec18e8a97063a0c5c00486131de53f4e0ef8289048a3dda7bac08b007a109c64e85291ee91efe78e87c10f7e1e244ca8587117e22f445d8815088221727c9c6090ff90d1e18e831706960d0c1a3801b02de178c353825918a606a40dc81b50b853dde13281b306153dd618e8f47952e2baa76fc59b0692073e14681cf00350e263688388985b14fc5ec438981160c647a385e10bb6109c0038c2d007a022c003842706320c745478f471eea17542ed832b0b8a0e24243897b1dbd0e26045842706320c745478f470bb60e2276fcae91dbd3dd62ea85e10bb63dd4616c35d002e30b27bacf931eea1ad47e88f9b10053dd67bb8f749f273e4c35a84cf1fa32c3c5a34f938db63dd64b48f109e8f022c18c8427063a2a5c3928f47147328e44014f478a822b3c0134f2d84b2314c0d44a398baa2d3a23aca39099d11ce239886b08fe1f52239c47308ea1f4276fc85111aa3b7c13b88669c9b181c722c64718d5372e14581cf82de073a66bc6ad105d2efe3568832951f109c3928cd71f251d5e005828b15f117763ab88988117022c04a832b0b8a17746e5826f151e13242658d4b1c8a24c41d383cd154e096c388829703463c9c0128bbf1e3a20047968f32977f16447264a8f8da202546e5808b0bba2efc26782590e4a2a3c2a08027196a2b3c78e826f065617144008eed1e653c860d1814c951f02540458dcb0bba2efc267825904de2a3c388832b0b8a32d4773cedf1dba1aa446188e31171393654b8ee69b9717740458095007a372c6a58e4503d639326e5cbbf16c21c947908541001607ac6e580269e432efc3928a8f03d62bfc13281790266009c1f783f30a76170c7794a8f977e3d1a2eec08b012a3dd4547891f0992132c4808931017a068c1dd800b0b021772547c03d012a3c847a3803d012a3c840458a8f1f9f241c3534fc5920e27727bac095007a2be47ba803d012a2be47a384c5120e099a790cd2d098a0dea547c6a3098a2a3a57cc1eb15f13bfe12d860086f707ac1bd4edf9182233c47188d49c8b132426583cd1c8939a605e826c98a30fbc1f985c28c1b07ac2be860d1e412bee0b981348117025420d84291cd20ab477f842108362bec779841b1cd20d642f0835b00322bec045803d029a10a435286a118a2002a734c41b085202542ef8f311dfe106c57d803d1cd207ec2ed859b0d4a1a84628493d8c1224f45764c518dce1b942a08b5b0cf12bee2e885d906b123867e2888888830a04576437b82fe09b2045c095007a077c045837b07b2110c720829115f609721bdc08b083602540ef837b11c20e5c22086b506ae083c353801918a12386045841b088e0164005832b012a022c6c2841b06f600f422388e1188a) (ReplayFast.packedGroup 6 0x23f2817c13700823d9a5a2c05f048e127c5a2502d894a2e1a815c4a513c5254e19b820d0416010409b8952a053048c005501d884240742335027847e2cfc0ee8cd30d4e34cc2bf8f5e9fdf1fec7f790258d52200a811c48d0fe54086003807aa03f123421089ab203b11946a08d7ca037009c1718828928325043fc4fef9fe63fbc4145019883613d45704e218dc638843734e238c6613e43684e219c4636da6bec4c91c4213422f7c5ef0269193615b8bc4808f013402341cb839619346be50178c6a05042d2501587da0f02809c8b102121f7a67ec4ef0dc640348098429147a1b9c67e90151b6d404e37184ef202540561f684cca02713241f68db70dcd3dae0118f6a8183008c00383b9018213423c5c1a30f1540464168827100a2ecc3e5500f9e260b9265ac3f107da32d2806c023004219e2805cc830bda13c405884cca0131e444ca90051095388e1f88e22a00b134c4708fcd119a13243049004a00f356c5258dd0832f065c47d4dd1877a356c6e88e8ca00b0e9c5a450038286002a800c3bb0edd3ffe37381c51d5d3ff607680f701451a6e34d8ffb8d8a1b246ee860f04ee218a7fcc8c511723f3430786c49fef005c1ee8a449feb0b7c0058f2788523c9a737c3cf09a1287e50f8ca701e63c1a736c3bb1cd9196630e8658980b09dc4ca87231abe093c3028c0496870b6c7374abb89762aea483ca4b120d23365a188cc9fe7108429e878118861b9c332838f004d3fbe6218fee9fe30b843724fef8dc61b9c3328eae871f14f407b80f309a20e3c5934fed85ba3fae31c800a9fd33c7c3634a8f8afe0ef454745f98d4202fc2fc8c0a972300545c847818a7a1b8a19cc4270f01011e02383389fcf13d420d86d50da20a5463d83db07a23f967068ca69fc723d427d8fe1921a1b527efc17718153f761de800a9fb301746044d199a322fd2736c76f1cd93f5e7158e409fab05fc09a4fd181b2036c1064af795ee343a7e4c7cd0f9e267c3f14afb83d62bea7dbc1eb04d53e7e0de8266948b132452284cc9f3705bc1324f759d8e329a7b0c28d058e0c3a7acc00500c93d5e5268f4b83da1a9a7a2c41b08893cf61468e469d1b00242bf8e8c9e7321244cf885e969b20f44cf88528ddf07b45a686ef004d1d063a083b70c011d060ef874100353cd621080bf03da2d344ce826d0a7e05f401346398b0207ac31c4f2783da2d32736ce411cd93b5e0ef82911c8d2c267238b091dad3bf663d86d88f0315fc3c04efb89da0f7a774c90f12013b9e1db83de9b0f065c6c340e981d2034606881169dbf01dc1b2800a9da32f8c1144cd199a21fda74ac059194d301e74a8145121e301a74ac1a30c4215cc0a18c7b076e3842724c8cb11622e843414ddf804614bc1924dd189a2035c6414d8583ba169410785750aee3d8202dc05b0425236620d88d8871f11b41c784669723106c0308b908b2f09e412740958b2e02526bdc1e51d29355e7208a1e9a9b0f045b04d1d816e0aca65ac3290015310e2a08926985b097c1dc84d0925f07ac13681c7125d302e0f68d5697cb36140a2890e97233904225490783be02fc483891e96cf109c26584c9016e0ed400d4b4d817e247c637826709a2390455c80e3079e144a474c8e900152cd6352826c9663340c2894ab989da2ae2593cd4108d919661dd86590bf50976279825c957731bc7204a9b8772009a525c0191bbd241e26883cf052212e6536826b037a060a1c4c1a3056501a621084d1017e05cc0b7800b06de0d6a01ec389007a1b9c04a806907b20e642e88389188e398c5b8435b884e009c05e84d0812b0e2401e86e70712025403483d909720d741ad84271dfa3bca2d5cd1d121d12e61c4803d0dce01a448384b90b560e24213831709f60c642688dd908da3bca483c4b90b560c642138095071201a41ec803d120e32747244a4781d638ca483c06907b20e2404a84b90b56109c18c83171de6033c724478d969a2f7a25cc389007a1b9c25c46cd8d4a12f4637468591020ff443444b98b36164404a806907b230ec213879e896f0a440ef8fc288eb206453f8860812b0e2404a803d0dcd02561c4806907b211d40348e4108360e2401e834b012a022c05f800b03d632d223acc471eb1022e268808b18de07b43dd43998ba217641ae4199833218021c4c069097612e428a83d909a600f419585c508ea0e24294853d0a7614fc34284b70732177c2ec8d4d06b6009c6e8800700121b343c684fb05422bcc58f890703ba3c424bdc6070ff9241e0f78a651e1e310a3c6c5131af6005407080e31dce3c44768823f16611b363668383121d1b3626985c50a2603740718d030d9a06cc18744b78d0a0e2429d853d0a5211d403484b9096e14541ec84d306560d742c285910ba237440088a9b09f60a8458f8f11151229945f2468580d212ec01e8e410d0a0d0c3c6468580d213d421e83890a7a11d425c84b707b2134c19585c5120e311c6a18c2d08d21a9c7c48684925b0a3413446858d76086c59a8cd70d5a20d44128331106d0e2601e868507121b8655487f28d9b1fe478e85870df21ed413381df0d9a200448a828115422182342c06907b21a1427a8bc312591a1623a806907b22f0c4bd8b41148e35341ae85d90dc21a12523c0691c82291c1a18bc308ea134c195880316ea1aac44c889b066221aa523c0690976)) (q (ReplayFast.packedGroup 6 0x6141724a27894a35a2068cef302b6026c1c786b9144e148435b8c9d094a08c43f587f305c61b8c8288f1f1b6e0f9c1f687f10f8e034426987690fcd03462b580d1099914861c786b70942327437181c5208e0b942b9900b0b3e16847988520944f056c5138ef2969b3cc46124aa5894a1ada513c38f193a1adc35c8c43094a257c125415b90021fec1c7815b10521adc5b684a8903335243f747878286252a328cf310bdf3e24290ccf70c01056e0ad8ef2855f091c61f415b8fd6194404d838f02b60abc78f87f11b4a14843509053071e1e1c3d987650bde0cac2d1859f034a18f41e883dd1fee3b946c245ef9dc6336412945219fde3b8c78f90090f0e1de43d987b50eca1cd43c990050bde206c40988090f92203c40c84df021210c449e816502c2156c2aa80490a422d8a2f7cf1f0bde1b0635787d4855f08fc0ee8c3f1b420abc68486c10ae62a223ddcf6b0dd51b0626584d114960f3c2898e2d0c7a038410686a303c61eec2cf45ef9a4a313c42b415b8ca2026c1c786b90dce1b8c5f09047038a15cc125815b0d821a9421484270016050c2f785a08d8315cc8204651871e1adc25386e70dc6198c4af86e701360e3c35c86e30cca0b9412581858dce0e3c35c86e30cc619944ef815b0ca21a843528429084e002c0a1862d030a04d2328c0f31b9a132c26883cf078215d435381fd0b4510de210848d08ce36cc067409b813610dc2468a268b931294360409b813610361c7873d1051026e3fc87fb081a026c41485c91de60e3c2518437193a2a9437144a3847e1ae2206c4370942289a04dc43720e6026c1208deb203e20a204dd073086e0e3c3708421091a119c80f840d013615b42b280dd01d6045a04dc40d0946159404d8c7f07460c5c3284a27871e1ada4f6c33718e510de400907f086e27cc80d90730462091412487f11f8e1fac83c8b210aa31ecc39a87e70f8e09e451344379002406c21b8551047e091c5a689ed0ff12d3642488af10be3fe43ee883114b31ee437e8dd493db1fdc80d84370aa208fc3f88d27071e20a42108dc71b922f244f6883d1bba33e24f6c4e1048e08fc7fd87b90dfa27b46b787d1104a375442949ed90c609dc4f645518ff21fdc1c786bd2036296424a84a70fe213845a688c5112a15444394b4d8d5e40d252cc437071e1af4237901b0fe213845a68849118a217c7fc87dd0c1e09dc08487b70f721dfc37e855b1baa0ff4418887303ba296415788951a121d0c2658041149636c25a6c7f109c210dc1c786bd08de406c3588ffb0f661e243b28a49086201045a68a5920ee209452581dd1b6338b41064b4d8d5e20a444c8db11ecd232642a8f8d20ea209a21bc7f1119210dc3ed885d115a32cc40a44379192406c5a687f1046210dc4228ddb116523265a682431ba620a221bd01b169a1fec3f884e11f7e1ecc3b286b10d5e0e3c21b90111cca1ffc2e38d4506561fcc21084911191376e40987d90c1e376a6e9c7fb17e22b425a6c38f1f9a296480e84951a8e3f341c7901b14b2407424a87f10fee10de21b885d102a32cc3ed443789c210dc3d98f8320662d3221bc4e10f121d946e9843719661f8454387d09f9b406c1c786bd08de4134462888511723f34457885f102e2a746598873094e1f7280dd07f0dce310c3718665071e1adc80d8b278842124401380f301ee2c9c268507fa0e63ea4812878b1de541f66b78872a0f71aa445b5079903620d43f08f8304f208d40258c38919337241d2478b84623f344648bf11e210abe032820d041e0abc3c55077871e1af424a84910842412c265806519a534260ee8429084e34248148a249f5309047884065805e034c0324f3999661f9221bc8530f9e012c21b48c99092231c46488af10be3ea43ee8f391992300283ac237180141c61ee9070a0e70e3c35c507187aa1a7a04ecb01013941be4fa87f8a0db210443e889110ae2f143ea4ef79dee2222835ca03084e0302834c0070852405426850678dce1b445729054a0cb069436943e181aa036c19284cd07c215aa831c0771a653e965f68e2318f5291651e84ef179a25e449983d71f4a2912423c85d108e20544608883115a1f6c830c2bb1789417e4428817115e1f7442f8fa91789417640f887b111a219c45b87e5066e0ff402581090ded416e2538b86a0b313bc51e86d118f60f441eb8fa51fed41567728a449c570694715905504153b26764890f13b5415e11f858f151141560188064871f0e3c3fd470d84f2275c38687b90d91414e37386e320a336fc17188fc9fdf15cc80381749f331aa44694f2b8d52207a08ac4a5022a092471980231a7539ce35987e8871f3fbc812904d08420e3a552cf2b05c60b845528f991ce63c7c357802710d619b419b88e3112d413e3578898a09b1abc3f9504b8842132c2648d411e7d3a3e6ad842109921a9c6a085811d1e002a7c2c0231f09275645a87e310ca20744ea8bc49ba7374c40a504987ba190259ec5771679287e50f86e6a08f1b9c3718f6b1b6d361680686ea8b270e5432288ce8b1f164c2c78d84a08b126c4d85043883613ac24b8444a083401c17d503f8d5e225a81ec429084e400a81dc1e11b4124ee040803e871f1b9c71086e3071e36f449d50399ebe1eaa81bc33710f5389671286c4a06b2264448886b10fa40ce3078cf8a0631b9c37182d305aa) (ReplayFast.packedGroup 6 0x14ec19184689fa73f4c76a500586220c2c06d81189ff730e43644ff985961b3e367828e9fef09242544c3f849230fa79bcf37004d24d645e88b9115a22fc4388d4911750826104826a8bf302fc35085f9126a13427facd870292068c6054e8f9d1e221249ac3b705211906320904912693fbe00b8fee896f16842d183db096e3fbe00a863c80a301440054fed8d5222ba5f2c5730c422f947ecc5a5007a16827e9c4bf04d13f366d287dc9f7331bc0c14faf91aa0a0427086c89f4707941134f978fde36943f44f898502313a7bdc54305be1b9a711cbed1c46242a7bbc92b004e150c3734105820a15527a2c6831e7319143fe4cd98c861b8a2d5c5ab0da132e666c81ed017e32e279bc0210a863bbc7fa4f298042150c05e8f2706f6002c777c3bd06b53366337817d19b215fc1de86029ddb150466a83bb0cda251c4898f4109a2292c82482610bfd3b7e1bd800a9d8b292c8244ea39a3613e427d890b13521b4a585c1ed161631bc6e2803e9b8707946e1822e9ac315fc6b04e9b804202f426584d1079e2c6c525851304d603843778e9b078200240c14e9b877a05fc0054e8f8d522232742c5410a863a125fcc10917f13a160138e7185c21caa72fc89b0d6620da72cc4ef0c421b42727c867189e1f924bec69d12fa1a5a5b4c24116d138ee5fc86c49b730b4c6dc4cad894e32b2710c02705a61caa70dc64513f5384e82d85e316d928a651487ee9b9b09c462787c69b63001c00481ee89c70f5c209404d809a138c2184b9d88e22e72062c005018934262108d088b2300146e6458f8b22163a6bec2e11b612c0e07d8d7c8d9f1b3c58145f586e617d22c9c67f0b2537fe0f48dfe94273b145094deb8cce1e042bc8ce113761b8c2a389b50b86009c0de86031e2a0f44701400d847200326f3ca011dd90e36245838c8ddf02fc3774ddd9f163dea6edc57d1cbd374e545905684a73b8c12940c59c9e0312626c497189937360f490628397171c0e5458f8ae2163a6e4c2c71eed12e60ef84b89b6319cc74d4da18afa3bba6c2c17f1cb135f60108ea29adb038474246cf8d9e39c2698c0191c7531b60ef8c6c9a3f0b1c7e948e9922623a22fac57b0be934662138fae9a171b3c6f34cff8012386a57bc6a515ed126624c8fd899b319bc7f64c7f8a7234522c9c5a90b253086610891e847708ec6ad4a418afa2902242c419090931ae20d8e1297d305545eb478d849a1e3221bc529086d2f262bb9016978b13d47a248478d423e5a3c5c3ef1e511bde2218d3088bf09647d143e18db62ba210dc45f1a1507ee18c8cfe8317069c68f40d18c422fa204dc02b036100de04d81fb1a320e3c04d878b03f635b463f842101a22dfc01b901d0ca211bc24a884704360f845e28849107e211441d87cd100e20f432583fd0212012c19b8c6b0dee181426984c909961b6479b818a978b086c1c7809b0f1607ec6b68c7f006e407424a8b7f20be1aa410d42ad9f7221bc429880b178a1f4210dc0d1071e026c3c581fb1ada31fc01b865116fe407424a884708de223442888b711a6417466c84d317be356c3cb8e8e806f10846b68b7f0922119c23286bd1afa0d941e583b7006e0ab45e48e65011e092a01bc5730c4230ec57980370436049c0f74d6d96fe13bc82c8a3d0da22b5c47a80d501b61adc266856b09420eec20846518ae618842cf86510b410f861f0884c980f15cc3108c070b41351e45c8885115e231446189fb10e534f635084271295062e233818b08d934ae03284ca9a4b0f4431d4cfd8922119c76f846498f3216c43089fb10a50f8643182bb1ded0aa624a86bc83f703443c5809b071e0aa467e873d09462db435b83e103f62b821f0c4d309f213ec48783e117da26640d18c790b4e15d45078a4589223bca1f0c46f108e3bcc2488f0f20ba234a154c4ef20b228f436881a7148a2b5c1f082a899fb03447884cd98fca207c5e2886699932cbc3f649fb8c0e31aa3c5c0d101360e3c4fd8d6d09de1e2c4ae8ef293f7026c4fd8ec9199213bc51e86d115ae26a406d80d50ad6101c1924cc981360e3c63f842112ba1e2c5704c7f81a23bca3c5c4f909f6243c4d486d3033e056e34f8b11081d034604d838f0d7203440ad8d19048a08fc823415b98fe414c04d86e70dc631fc1718949071e1ae47328b6d13e61adc068878b056a33f46db84a907ce0e7c1958cc917da09bc63986b904621fc40ad87e699931b8c1f6906709f641aa63fc38f0d6e03443c5882898e741b440740d18dce310c4af809b0d1620a204dc38f01a2264c04d4c039a221a9a593c6a9110a217c40b88c50fba230c0258d3c813741cc04d824101a23c444eac38f0d6e33e43c54703933e3324601409b813603441c786b70e061e2c839823f1e211e2e3718e210dce36f43378b268e070e3c83980d10d6e33e4812878a8137200404d80d1071e1adc24a8c7e8137034404d89d519b23884829870293ab0e3c06886b7092a33e46398c7f109e27544454c7f98fe31ca67cc6e30dce310c3328b2699b303441c7898898e731cc44645cb8fde172c3ff4c7f8d52351a639c867103e235479c88b68e0710841c78573200e1a9c4a5812703de00ec01b899d06f225b2290c3d10b3d10360a18d2a81a31034068418589d21c0a0adcc730f8d0346400809b02b60344779838f193a1b8c25181c50a42))) (q (q (ReplayFast.packedGroup 6 0x1a601b85d10ae201a479386b90692008c01283cd0f3e1a445f0907d13e2054c0918669096e092a348c0370ba21ae44b384a90a42091c5b68b1b1a7d0d2601b85d100d21ae4793857106922f84348824b03be1a9c2138af51dae24bc1a7903295eb17442b89003096d24be76b834f0c46286477346919e4e17442b88af50f2a008448b867a869300dc2e886b912ce15c4254824716da10dc0048427174a1a9c1a48690886f15c41bb8437129501a601b85d10ae201a40118025079a1e7c497836b1cb60f9c349827d123e0d3c83e890b15fd24be01285710d2614823cfc3ed07d216ea349c4f9121e242c3668a971a7d148648f84c9084e40a469e43cd8b7a0fc42df4069806e01a47f185d10ae20f3448789350d9a0d1466643cd879a02dc4cc859f0db20d3c4854069806e17442b886930a422f940344693806e17442b884f9121e1b3454b86a7126a1a461aa8f4f19fd14862b8891f079a02dc4cc85a10b3e40d47a78437a05216fa1e6c4cd064a0f3429040698c4203445a6859e806f1274034852d006e327421b82db1051143e26880bf04be300a104c3e30ad901be00c84ed120101a624e8ef30a52123401b883100d21c144b4901f20da37a2034c49d1de614a401b806900de082478840698a5210842468467019e257435b86bb202e35042ed8ab909a201a4287901f011a15b420386910d260c8c79686a68a1f14a421080cf12ba3504268848d1ae2401c19180e9080e15b2037c49d1de614a401b88310842123423380cf00de2c9c1b483650f3e143c7ab800b03d61a9c099812f1da6009c49782d71e2124be0f5892f04ca09b40cf8d1c8f3f10843cf4b279de612742948037106201bc2468cf91e22401c40185e30d7a20041188b2699f312747798529006e1084418879f99f23c42037c4210a52033c246901d0f3e01bc1b28cfd1f8a37a23cfc4210a52033c6a084d1017e34443cf4cbb99763bb41764dfd9f3e302c6fe508590ae420e3598822a1033fbc805507da0fa23a283fc52f122d273e0f689cea0fb0d1400550798d6620ca0eac4070a561a740ea8301157215aa183c1d5157215ac18386b8a0cf0a4412b818b07a21332536c1df14da099405b80bf1b0e3f0a825c69d0abb157435b4f8b84fe09b27c1c5630d6d3cde377800a9e532ae45b3493f912e215c4078893127e226a59ac16f166a132a6efc40b0ac6377a776c1b70d3934660048ba482df247c0bc816f16ce002a552c5db15492bd67938af500fa3462481c9351206167a76fc6a90fb9358616490669a8f2ae44804cf983ca358460c800b017e3c9c26883bb1d412bd680e8f83152d24d62d181a50b3d248e1198ffa922f241c05e8f271dbd241e01080231ddd20c62778a3d0b560a3c14c890b07ae24cc2b585651f16129408b449d8dc2108478c853d1062124424e8db308cd20c63708f190a7a00dc64388311fe633e435b4831920e1b8478c853d006e245c4918eed126a3cdc41886b1110a22bc462907d118d248e3708f190a7a00dc48b89231e6e241c01382dd19722bd441886430d62351a491c02312460b7c794900c9e6f1b8478c853d006e14f4714c2db0dcd388e0118e9a926b24d444149178a7a1b8c7f186e71ef60b6c6db894907da38a2483c6e11e3214f401b84211c46407483c904b149641fc48390811e6d241e3708f190a7a00dc711904b149641fc8398183122e34444838b1b1815420621089dd19aa097c4ce507f9c4614f416e8cb91e4e41cc6888916a0f3108480e8e230a7a0b6c54b8f271f0715d40054b2196423e0a83bc5e30e7941d62ba8a88a00b3cac40b42cd83a60b34802409983da02fc013803f1f3e037c04c49178842407435381df028e168404a8916a0e70f7431e506d89221084232846706d20d9460c842100163d7c79a82c70ddd41ae60c800aa0cf0b1c013503387ba167a804c023004202f4005835b03060f3c4964b5180ea090c8048ba28bf310840ef86a71832002c05f85f90a7e2d44013803f040a3e7a23ac4e108e940762bb8d9c9f3f3e7c135406f88ce119403783651a2240725f8c3d512531a7c34a81b903ad241e2bb89071a21082621081df0d4e2fc411f85911b2204a4005857519a6361c0328208919b01bc23446c78d921b1c466860b125138a62108f3f09a111d623a8e292066217260cc1eb183140ce3628a7f08ea182c40a4de988421194233903306d237a2831d06310d211f43e8506388f612043e9501f884211942338d41203d2e4e2488b9287470e8c1d083d30825417e1fe87f6a0bb091c1544845908a220442d87d9102609c46274bff97fe1f22156c2ad107915662ac8860a0af22b4459886f1a4622c2828d05112b1414e3548884a0a326d44d050418d52217a2e5c5cb0ff5241e3708421120e412a809c0e100d537a662f8ba189a237a426545599162404c5d08558906320c4413441789920fd427c8416801b11f40064db587420c746da4dcf9b9e1fea418c8311065386e36c83df121520c64178831105a20d470d882498f3218c63c885c8f3f10843cf41cf839e1b641da890aa06b167c36c8349121540ce210846508ce0c7c80fcc5f09a140766ce800aa03706940a65017884211946a084c8a017069c1594641834e19025f8c1e517e2090c5d1853b1d413f8e7f185aaa01326d41155007892a10845f880751ae2) (ReplayFast.packedGroup 6 0x17542df85bb001619846d68427030602f45188b1b04d101a601b80690d9e3c9c145808b084205bc011837508ca11b424a8d7100f505be01b808b08421b340b742219162232c49788ba82df00dc03486cf01163c9c145816f044210846e3835d082e132a110c4211e4e00dc76b8ec50992356c2f68fea82df10843678f270ba2407420b8ea7099605bc77f408b806e01a43678f270516022c110835914da12fc0f58757079a17642f98267097a1a9a3abc00914061b3c57f828d07aa17cc349c36b04f917ce2908f3a897f0a2c01b89130016371c1efc37111cd0d660128a4b0ba20f341ac90730b42167c09183d903062cc21acc6690c722e341b8800a8517317401b4221811600dc03486cf14963c9c110907305160d6400481eb07be176479d83770a42333c13281bf0cf50f7e0f580370d9e292c839828b19f219ec5ad81bf04ca0a240a64359844200dc03486cf1e4e022c525907305163c74269800b07be17641ac43df9e3a3bfc1b383599e76375c7228b73097e2a82145c5d10b42167c77f831707b22424005828d0ee90886045803700d21b3c0b78ec51dad05be3678ed70c46320c79e80b71a061a942f984d0811701a401b891f1a6a022c49c8b35001624240b7828b099a02dc1ac836b04410d66147863712123cec1ac852115fe09940b9801b07be0f9c1f185c28a4339145b98f1d04de1b1c25fcde7082a0cdc5bb44158d5621aa145c02507da0ecc1f48a41051a34fc2e1416f966a247c01b85d1079a1e7c8148aff0a42168c1a7828c811701a448f803701161a94213816f001612fc20a85d919f219ec42381bf04ca0a24145814c882b01a4147816f097e18dc0458427123e10541bb8ee6897f00dc0458427123e05bc00586a50ba210dc5f28aea896f36343ec43f59fb640420b7c08b00d20a3c48f8037122e3a7c488408b80d2247c01b84c9099602f4045802702de2424516416f82de0a3c5b3831f05163bfc13285d118a618dc6e5408b80d2247c6ad8757120101a601b806907ea108425b808b1e4e3b146e38c5d0d261e9c25f46cd83d61c42349c03707ea10840458f2718ba01a46e384b71d8a3b5c25fcd9d06bb292c0058ea706520f3c2898d03072e060a045c03707ea12dc210806909f2242c045837508ca11b42488a8518ba0d72045c4f9011615e46a0408b921e13e42108a7b152e2bcc3a681eb1212105c753808b097d12de210891f0996317420bc6a7152e07ac7538f3e87eb00dc1fa86a30af615f400580bf1e4e247c637890e87eb12dc012802300d200dc1fa85d906d627c41f384170d263c9c3668009140609f2366c9131b8e23a2349c417006e12dc01283f50bb21a4c1e64417896e00dc1fa836b123e2cd4484822100150fd625b8069006e0fd41ae8f271e762dcc20b83710016242438884bd04ce09b458d812b18c62baa20bc06906ba00dc5368f3b1c8a3c7426986c50f6a29f479380250046105c2138a9b1b8e0ca220bc90900161a9c25e8a0104ce09b4137815d0256170c3218e551c910d7601b8025004613e4487835d0d9a1a9c0f581ed121232d41b88a9b082d29b63d38a7b1d890fd625b8069006e247c49c8b351212002c1ac83f50c6e2bec7768e7d07d20f7c1488a6c95f701a401b84b7127218dc59a8359123e002c4848eed1cfa0fa41ef84cd016e006c0b9826507123ba457d4eed806e08861108aea9963163443a4b35804a008c2138a9b09910fd601b84b7123e01a4484800b07ea0fa42668b351dda16d46584eed879a3ba60a98aea87eb01a41fa8b35852a29b21fac4b7123e00dc484800b166a01a41fa85b307da1334658c6d5052e096c6b943f5896e247c01b800b0b862bfc48583b307ea0f5c368422182a62904573822707da088259ac037123e002c51f8aea9273247c3348d5b1fd512de01b84b71e4e317425b8f2700d200dc59a8ec51272176476b8eff06ce242400586a719f212f4658867a927301a425b8b351d8a3c9c77689391dd20dda49cc0371dd2242400586a7199e12f449c867a9ddb00dc76bc9171932009a59ac4b71e4e00dc76b8eed0bb21ae477f83671212002c3538cf90cf6211c59a816f016e099410183889dff16fc2dd81c30cf53bb67768377063e109c2644eed882a12dc0348ed70c6e3c9c7738ee9884e3d1a773c0371212002c1ac86a7199e19ec59a816f108e02dc263826507be279276bcf27006e245c6ad800b1d3f386c31c4e699d3e3e3a72dc3771f1e386e3358026896f00dc25b8de98af234d427c8d418e9a317269ac037123e317225fc90f0d9a29ec19484bf0706347633d8612896f12dc48786cd1e8d2b8632388869263191c40144b780d200dc48f893115c2176425b86a5084e002c67c867b02de211c13282971a6a053267cc5bd02a204ac734802697cb17643ca815317c92b8601b8931123e01a420a8ae10d4a109c1bb83590016333c33d8b3502de211c2638e1b1a6a406a667c5c31f1e04ac7344c0382a629045f2cae7044e19ec1218cce969b1ff4593c8031613191c3ff4a7b89f2242c48784fb11ea05dc7e944b78d4e132426584b7121124c649886a51612189c1db86d91dfe1332498c6a71dd224c431486d894e331e442a492f94f621d2348c8f514e112de18f80bd069316fc6d685ba80d300dc2b885d100d210846b8901d0d4e07b40058ea719fd)) (q (ReplayFast.packedGroup 6 0xfa407485c50bb216bc70a811d05ed03a62e0821d0d7101be034803700de07442ea865f080e1e7c34e869503422ae42b58565099a129418380e883a307442108b7083a31dd40e8432595c2222217cc375019d0a4e201869283a300dc037891300d2074441882930ba218dc01e83df1999047608e87f11e3a200436287b30f1228a217bc8030d5624fa149c03700de244c01283cd05232a5c0ab41d1908e0eec334900112262ae4264406f80d200dc03785d50526074400481eb142e009c05e8ba108421ae435b84a1094a377c1bb85bf147e04ac135826d05ee03b4125856b09da0a420e8c069006e01bc2ea8293122602740058f2906b207441ad831f05f107462ea81d11f0627fa17cc325006e01bc2ea85bb069216fc33080bd05f207946c442f985f2099a192c03700de17544898069052602741ac800b1e52067c0c58f830d3d0be616c81568527175432a8bbb0406351c79484210709080e0bb861f0bf901be034803700de0be400483250842080c1c485d10bb20ddc20480270c1a347c7908292881307ac004800500420b2433d8cce87133bfc1c2c6b709420dda149c1eb0246049414985c284070c9421082f9001200dc10185d906ee01bc1c2860d004219ec5208aea870b0c9421082f9001200dc10185d906ee01bc0f580050246170c1ae8c0315d5080e17c81eb00de00dc10183850c1a008405e867b04d604ac2de438583d6048c09285bd05270d741324203864a00dc034842105f200240378eff06ee128435e8005070a0e2414882930406349c27684090c1a377455383a48713002477f8377000a3c8430680210cf61e54575438580d212840048005106200dc57a90810b42167c0a08389070a2ae406d8566864b1dd417c43019aaa32c217cc91300d201bc01b809d1e8e3a9c067411d979e2302037c03700d201bc366842110620c9408e428b870a159a08ec9171d3d01be4898037023a1744034883100de351c14582f9123e3f7c013818b19310be670d800b077a2832145c9071f9d04760348831006e244c0378d47146200541458021120e41fc00586ef01ee0b24035848f02390a2e25f8f271dae002c31283bd004e19ac506411d806e01a4418891300de28c46a3801515d6079408e84bf1dae402c723411d85b241fa034c037023a3a8c03486a10afa15e462e80bf123e02742688a4b004a0ecc289409d817e105c48f4069806e04742ea80690516001400481eb142e16ac011865f13d60f344f885bb02a6048c0958e7d00220bb404181890d3a0c0417e82f90d7e09ac04e84a88b570a2c0348ea1023a3a8c0f580370baa1d5a25ec01716310a2e01b811d0baa244c145865f0f3e16ec26883711e850a2e08e8ea300d200dc2ea84bf05920b6405e861d09a207b4005831f19fd047601b811d004a0a2c350857b0afa15e400580bf123e13441e784bd1496144e289818301c6302a25ec11d05161a8401b857d0af6002c05f84d1123e0f3c2bc80251216302c58385aa851701a425e82c50d220a2a423c3bb108d0a2e145877583d61c4401b44bd897a0a2c08e8025004601a401b82ed02a61d341e685d10bb21dd42108b95108e3c7479d87f11c8a2dcc7e386c511971ecc3b2842f066e1052423c669128d1dd60f58a310992134452582611ae512f614581eb0d4e1dd414784bd0e811dd6034828b006e07ac353811d004a008c176874d0eea095c25e86d48eeb1d04266474d87da0fa4520474183d613e4487890b02e705cc135428b80d20474489808b0d4e30b4005411d806e04743508579051634d405f84179cde1d3208ec0691ac2047401b87750ba201a420b8ea10e821a440f58009006e28c430e860d029a00645258a3a8e8300dc3ba85d90ba2105c0f58009000a0474034817f108e108472d80bd04d636142d98135034605348338740908f07ac01b8a310c3a009c306901b19311dd603484171d4207ac08e80370eaf12fc164861d0d231084575461d94623a6a20bc0691ac2244c0348f73006e28c403484170c3a0d7408e84d109960f3c5258b1b078232dc18f816f1a39187648980370ba20474034861d017e09840058d5b1d8a23ea30ec0370ba2047403484d109960f3c1de8ec50a263c540708f36882f04740348037097e105c77f8913017a28c471184d1063e242220bc0bd120e002c2148416897f0d244da89490b79105e51884cb09a22c6c1e783bd0a26002c07081ed1f3e1bba08ec0371bd204721aec1c50cf5047601b8069023a07ac57983259d422baa08ec08b1222022c3538a9704be132c26884fb023a002c18f8d1d038a05be0e085c2823b1a44005408b88523d2a034c03700d217547518f27023a108462e89eb0d9a05bc045411d80d23a8c79380370baa317408e865f079a16ec1b88ee9001504767518f27006e175408e816f03d6285c01380bd04ce1cf435c8249060a383a0b7cea31e4e00dc2ea816f0016109c1ac8a4b20120d24013836703a619844be411d9d463c9c01b85d5011600240f58a1719f2009c32a80bd18de099c1368125025616fc1bb811d002e038c192411d8566318c1ae824700fe04721aeccad1449022e7518f27006e17540b7800b084e0d64045831f06b6134433080b70b7a144c0da83dd07aa1a621acc4c9099602f41a4831f001505be7938ed70c3a002c05b89131301022e7518a4b006e) (ReplayFast.packedGroup 6 0x45616e8df8817f0f5420940998ce20dc42dd406f937224aa034c03700d201bc2bd857d0af2026405e80fb039d026601b81150baa026439e811d0132045475180370baa01bc2bc857d0af61a8c03480bf0a76317401382d71d6d02fe2a68b4100160f941f980bf1842074452581d7196e062c34c411d813200dc08a85d500de15ec03485290a5633946f983770cc205542e04099806e04542ea806f0afa1a84034811d02de258435c86b7049231740ea853b08b602620eac54d168212a40ab8e4282df047408a8ea3006e175403785790afa15ec35186a100d2317405f81d5004a19845a08f9f051a0a3c2e089b502dd0a3e2318459007e081435e428d897a2c6c6a642598ae21a841b684911b6a11a435e808f001d047601b81150baa01a412c811d1be5096601b8069022a17542ae852b1976096401389cf036627fa12cc03718ba01ba110c1570b81045601b806f00d204542d78c5d1ed22dc429d8b171bfd080e3ec87d11c9a1f7a0eac2ed03a1074e4998b60822b01a40e9811507de153422c86b6822b00dc03785790afa15ec03481150a762dc20e9c03700de15e42be857b00d214a42958ce506ee045608a89b506ba170208ac115004e1704005816f8376273a08ac263037e273c005406f80d200dc03781150baa05bc29f873d15d5073e01081d483933fdc35c416f806e01a408a85d5011605bc50b802682df01bc01b81150baa01a4045834902de15341b984bf06b20bdc005416f8116072408ec66103a627fc3be85611ec104560348115017a03ec08e837b122601a408a853f1e8d0476034811501f614fc0378037023a0084011867b001207ac2048c8919f1047601b806f00d2045407d86cf01de14fc2978021023a17442ec85f3192a0c3c0ca8182823b01a408a8b03006e00840118306822b01a401b8115023a109c214842102de002c423854c82df130c21084270d4a00dc295851312250476037811516fe01a401b811d02de174427881cf108e009a0e7c03700d201bc08a8b7f023a05bc2e884f1004e2dfc2e884f1052231420b7c08b0692159c2a6411d806e2dfc295811d0ba213c4013411d8a5612fc74f852b023a072208ac06f00d200dc08a86cf051e0b1416384bb004e098c3a083ef0c2504560348037039e17442ec81150d4a109c21484210986002c2898c510a5604ac2f9826a822b00dc3668037039e174431b803d1e3a17640378069022a3cec72282031212002c05f828d0a76009c0b782c71f3e3a641af89cf04de057436387b30f6a1d643c982210d5a3f2c2f5416f82de0962146cf3b0a9a2d042908c511af6055a101c00707be009c1018ea70a9909661cb89ce84070b1c1cb8329098a0ed449641cf80d200dc0458027097e02740e786a51f79073e01b86cd006e01a404584bf004e02744e780e9069201bc005848f063e073c187855f0d6d073e037828d09da133c12c86a680df01a401b806f0baa022c0e78a17004e14fc07d80f915ce2baa0e7c03700d201bc2ea808b1d46244c51881cf0caa080c5ab80b7070614bc20b4383897e047401341cf806e01bc4898a311d4601a40e780210a5e02f41c4800b07060c7c3928a4b1636060c64a4383806e01a403781cf00422c0c2ea8d9e839f175404584bf039e002c01382f7813a273a0e7c5d50116001c013848f0cc203a4825408b87de0fcc2dd406f80d200dc037808b039e00240f5871115e6130c289802101f60dec33d8cf91912333a0e7c08b12220bdc0378069152e101c0e743078cf632a2110c221110d073e01b806901161a9c183800b004e117c2a68ea70bea0e5c0e7838304d2243c2b5890a839f00dc04584bb098a073c194839987b60e6222fc4ef147a242c22f856b876a133a183c00b091e0d24277831f147a117c26742f780de01a401b82f70d4a109c21084c3060e144c01080fb04da0dec095867b1915144e013817904da12fc0e285d906ee2d62183c91305ef00dc3668037146201bc03483070ba2045417b84f1004e02f41c4800b077a1c9476285fb007a16c419c42f7822a00dc18385d90ba201a431b8f3b007a0bdc01b806f00d2153401385130acf0dcc6664513806e01bc034839702de273c0058329098a09b40f28f1a89e33264335817d0c0613141de86411bf905be1ae816e891f15347538348860f04540378069006e0c1c247854d069212fc79a8ea6891f0c1c08a8a3100d202f420bc0fb0712002c1de87251636099c0f284078a7e2baa1c4c0f901f62c2a1c2c6c90c1e3c321acc54d17ae0d22183c11500de01a401b8eff060e00845a0809d097e273c753430780de01a401382f78a7e0a4e5818aea83ab24240e8cfb904d906d618b8ba4823b19ac0be8603139e3f7208aca971eca01a2074c1b9036a16f204ec1bb037e16f2037c069006e0094628806f0d4e2a5c6c4406f804a008c35289130986054c6b14069806e01a4418806f0d4215ec2be857901d2175408a811d013a002a08ec00b0cbe075479341158af21a8408e85d5004a197c20388dc81d301a401b806f0af215c42be857b0d461a84074811d106200dc01182f9001602fc793891f1fea0b142788a0303120a4c008811500d624ea074c03700de15e435080e9023b027462e40e980d220c401b806f0af215c42be857b0d42008c01282f9001602fc793891f09a20bb426983a707da))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41e20d80950ae21a9c2e886cd146207b427540998a5a025401f80990262041c296809508360e3c08a845f152615ec67f86a6822b041c1c78099188a14b404a803f0a82150c7a782ab1f2a009c33984ba8133025414689b3020e311404a841b071e0ac408a8a930af602641ad42b1820e0e3c20d80950d9a31142a085431e9e0aac5b082b0871f00f463a863685633a0c1a442ab89e613d46a18637007a0d22146c095020e311403186b5087a0ac47bd8b611e9e31741a441078a5a025401f84e5020e04c62ea865d09761ada083c4e50a5a025401f841b051a2f1422284490c6e3904083838f00a60aac2f987110262049c0d481db004a0084148410788360a3422484e500c614b404a803f020e13143068ead181a001c5d0460d883615860ff80590d4e1c44741410788360a3422284d3178a1394821852d007e1454083428d89ca410c031852d012a00fc237849f0d6a0ac45568f1d0bba12ec3218673051a134c0138543143d12ee15886e30dca150c17281c10ac212fa146c60d1cbd018e04a841b00c60a342b885d118660d2c353843d1d8e00ec005812d079a3d3c2df428d80c60254517828d0d722ab425d428d8836018c04a86bb087a1b341468d4a80c702546b280628c1b09543da87b70f7229f43bf86fd0c1a216c42e88530b9a28d2306c7f70c1a0ff4341855b0b9a04243ed460d904a1f446ea883c88830c7c5994063812a28bc03184e5143e139404a8a2f00c6110401f8cdb0836134c27a8f1d0dce1b8c079864309a20e9c4008a0104aa1ed453e8793128239222facc3d0d05143e1bb85ba888300fc04a852d0882131633887ba8883009c0d5c6730dc5018e01f851509ca336c296841b00c62f1422284d3020f177440082550f6e1dfc2874063812a13142a08543052214542728cdb00c62e443d88b47123a002c7f380950af619cc0d5846f0a5a00fc20d8f1d16ba07042e1831f099e134c7208187020e218c42d885710ca1ebc42941078bba200412a87f70f6e1dfc2aa85530206041c5b14063812a15042a182910a5a00fc20d814b004e2ab45ae82ab1e3a18dc8078e5f1c82112c02080631076208c3e78809046a32aa031c5dd1e3a2cbc40087fd00c63fa422088068be707bc00585ab8af61a9a272c4e5051b0254146891c8ac317042bd878a898b336c296803f0836127c2628b290a86004458f8d3a89cb025408a82b11eed131666d852d012a00fc20d849f071e13945e2844508923c7400884d3008216ac7fe86eb0c8620042b084c510c515863f685610f32265437689148b57102469d452d812a14b42a18541004e15ae1708b5c8acf079c38845619402157e3418c3d0fed14b604a82b10a433ffc37145138b5e08aa287c7f70fe629443f744f184fe08ba276c2e10dd513ae5958ba4898b20d440d84c38502248a247c2810dda08cc61c445f862e2a4a20bc41b082d10fe3c48676882f150433683bb1cda13442bf8f428813046c06c80dd088d101e2b984da8737183c417439980a611221c7c49f083634e402f82471fae127c12388d9007a1af2031c7b30f721cd437e8d5300c5025604a8abf1b7e0e3c3738cd507350e3e6df82e3071e23f4371438f85c6246a130cc450bfe097e62285950c05025601f841b0732008c012854118861b9c371894907ce0fb45ec84c909a2134c72080950a1e097c12b82610d4e406431b81db035204dc094814b0b06399c007838f09362cda1c7d04d118e23144398a95117102561cc8541203200fc621841b0dc60fb426484d1014e134c01180250dce25245ec82b5208e0e3c251809487330e64203867907361b8a203c4071fe62eb2203c39910523abc74286e687330e64372878105c220a21efc7ff0ffa0f6e32287fa877331d45e24399838a101a0dcc41b09ea3f9c36a8c751a0a112a01fc03f03720ac62a089b8837300fc6898408807f130c20d83df000a00fc2a08c870dce1b8c4ea838f056a0fb44b08f4109a2134c053809590020254424870d102d0256380870d0fd500fe1ef83b90d46130c22f83db07322dec01382d31b721b9c3728e4b149a145429e86431b5a06e44e780811be200fa040c5df12c500fe04080070836172c77c8f4d012a258435b87ff056200fc578830f082e09bc46188af10e618241fe86f0882f1ffc2e5870104f21fbc7c9905f0de10ac620d8f0719e210fc08c84cf061e0ac41e040959e9a3be420d8095091e0104678805902320c4418782310d6a09bc22284d31e923fec38043df8732106c20b8541190e0f7a261cff91779117e27584970a5a32746528cda88130e6401343b98732106c35383b9000a07ac20480270a820f7e37183ed1bc10ee620d86a707320ee401d845f07be150464286e309e641a21efc41b07320ee4353803b08be001c1ef8ba0891f106c2478095097718dc01e448f889611246778a7688bf36e4013854113350ee61cc841b082e150400583b9190e378220bc399004e102616984078dce0f7e29e86e087b70e646218e20876b0b445b443998a8634521aac3770691051e4a58ba5028e00641aa43898f3e0c7c1a44383806e0e6401e43599d021eaa183c6050b3e3c7217bc66b0c0505be0348f7b02dd0a46004802706ee19cc5ac428f848e1e920b7c06902de150401b8027051b19cc56641d59fa2046a0b7c03700d2045408ec9b9004d) (ReplayFast.packedGroup 6 0xb41ac4a1783ba08fc5a08ad318c626840a99039000e2ce24b1c41b03be1a9c62e8e95188a2d82376c4d3044217544b189db1ed22eb440089770dd9283637188dd05be0f942a44977807e25da4f7c57b13dd282e0f0871093df0c5c505497789ae1fd24b1c22112c625dc3498ec9139f1fc426a87f492ef134c01f89db12051d6657586931366124423783871d92175482e822112c21fb43fb89ef0eb2209c356888c8eb31fd408488030a3615543bd8765085e1ab466b833710491a4e2ea8aeb20ba003c110838712c2258c34989031192273c433888d0fca11f40848759133e1b14428860512ee15e432a8a310bfa05fc46f4759911a1ecc3db87650efe10bc2ad875907ee296a4e7c5d512c21fb42ea905d139e282635687ca939f0884481838702121ab4413892f105611f42aa8779132a1cfc36284b10c0a28244e7493f8a361fd2464c8370d5a2352349c9630baa25841108aeb20ba05bc46488010d261faa17dc57905f51a4e49f886710721a4c3f2493f8fda2cbc356893e919317544b0816f057a258c110838715d641747d5880109c2232442a874504ee265436385790caa3012464c4e111921f4a2a0c8810a8221bc2174a098af219546074a038d5a20b24f7c7cb0d5a1f924b1c2210fed173e25486b6844317542518221001215ec2e785d50cba16f40ab81c112c6157437449d389ba1fd24a3c8231a6e20da110c5d512c2264c35b84a104420ddc73e8025128d08862ea84a31326274c4f78aeb0baa1974567822093df175425189610b9e197437186e50b8214e40e082e493ab128c57549d38baa128c4c9857d0b761e3632e8aea857b2f7c3c682bc939f2d7c41b49779696235245fccc3086621e419b88be92830cdc4bb45cf8baa128c4c98aea870f0e1c2e7865d0baa2504206823f0ae200240a18aeb13372eb44ae894a870f15c42ea89410286168c50b800912c21adc1c3894b175a39f41bb89478cbe23724a0c9410ae2175425186b9128e0c5c19089fd03fa1a9a4c0c7d51122295442b496d90ca137442a49418ae217544a084a30d6e251c4c0849b094225b24c0ce7d06ee258c0ab83cc92db17542b884a3128e1adc4f0894109520e2c4b1815713de2baa4b1c0e913fd251e2b88a090b9d25062b8800b084a29e249fc82d104620e441b87cb0e06208249dc91f13a6008c70e493998de3714133410789fe041a497c82d0a3620aa496cbbf0d5a20d441188210c8e288248dc41908d2119407c891a923b247470e417383d605ca491cc4109ea304a48fc4870832315c4a6491d804603e44e98e629237387403d8447000e141c1ab491788321124756802d000e25347d984688733127c20f83989223012c23f8432920b01d478044d9892e1ada082c4d90209240e3ce88a9116a1354445486fa0c621bc23f87d89203135464648fd8722004247dc5311ced23ae36986d1052e2b62474c4d5085d0f063cf83c091cf03e42a443ff86ce0d141cf43638036266448243298d461a9419443418682009c1b183fe8a93152401f854c91b30f742864887910e10c21ffc3ff073d221e3ce84d511510f5e36883d70add211e1f383f30ad920ee0a18831883a107c00540a580c2091c24f8e3f01491ef60eb81b3036e09923ddc29f0da514f62b885d1079a14f23d8c8211b1620123d7c12d0d4a1a8c1e685bd0cd617b439280268f0315cc64185a5028a050c6328e10832f065c746477d807e14ec22c8efe8eeb00fc29d836d1dfd1d66446903711811d5e6af87b30ffa1fe43f787891a45187e30f8b230d2d1d060a285a089db19bc276470d962a2c12380cf1f100d1bc62378b831729187621787f089d70bbc7e144c5863e0dda0d5c88b1112220c26288690b9a389201fc03f006e13ac37186e70cce187401f803709d626e40d580268c3b18741718eb48ddf1acc3ea46ed91221acc416469980963fea349ca59133d1a1605e8ba08b9f15c42e785ba8c834124746461d884203dc07983c512d9184e09581568c1b220442a880d163a1f4a2f9c57d0f55150e08487d08a83220447588ac835713ac01f81ab006d0f2e1e58eb88a7b15c472e452d8ba215c41a444eb923a00fc01b853d0ad63ad2272c23f03ba39ea262c6851111045636a81150da1097e12f88ae8977415c440445f804200947618579097d02ee00380bb004d0f161e284d0829f0b840a781e7045d10f64da84bf188e170a20bc60f0ffd0f1e0c58e38806300c400543c587d20c7c5d0438fa01a03cc375435b85ba3e6a158c5710d4d0aae09986a685230f1c1e28552851b0d9c194425f8d5e224211dcc4506ae17fc1e981b30d3105062bb81410b4104c64cc801b0db2068c2d0411595ca312a083cc770da902ee05d8ba0813315c43cf8aa70b3e3fbc48140958ae20d2c80e8fce807f00fc24d8b830129018e73a8156807f00fc29e894d1b66398a01fc095007e106c29680630af2199c04c81150a82150c08380271e9e0e5c5c6825f0bf9045633385791d86131411d837719d636840e08612820f018c04c80950836246433385790a82150c3de8291089638340188fdc8133025420d8919183232e40f684170016247477740638a5a025401f841b00c602642b885d10d4e041c08a834b026213147a783550b7e00846c441318a82150c1aa4115883624d42d18e4103fa049c225803103dd)) (q (ReplayFast.packedGroup 6 0x121c00c817102de0efa191c6a108461084176c5fd0c060f441df42c7804a077c60c86a708d205240d2857f0bf200641df8170805f077c7cf802f00ca106459d906a81e7077c176820b041a361c132826b01e60b1c01342ed8312077c11f88a91b0e05fc10888df0d4e15fc0058f5f005e099c176802701f60c8c55a42ed804636f417648a984ca09ac5a580f31b7a009a163c02f01a601940618419090e14ec8138e1e8313077c0c48289048a361c106826515a609ac16282c7004e00bc069806518be030c20c848708d219644544b7385ae32fa5b4c49f048e017c0504b67847e3424545819b19a6285c6954b658046009417549879c56261a5b1c6a910e52d864628873146222e25afc877131a22f25abcc8d0fa92d2e135826501e60bb210bcbb312de1de46468216968f07ac59cc42b0e212cde57286d2966b204442c889f191a1f5a598c9bb12562b2e4dd86e716ba2b2a597c72f0aa51f2e3e58b2b8d621f72411c85f0d62208a583c81b0f92204c404880b16030ff44ef4ab1892e2c1c2238bf31e09221e580893884bf1d945ca825f110e2ac2591c945163f27046614b1b83ba08fc699802101ee056463148f7892a1ad4243903b0ba207746c88d330b36115c6e944e99fa20462024c47f198610bc2748049008623da58cc17f1f6d071e013815102f619ac0e34b178afa05445ad85bc961715ec1b984650a6221b6234886d08c92c1e70b8e8695f701842808446834b06940a44af58fca1aac3ea40898d4a0222578c5790cce2a9c6754ae18a362202569c2c904c92b3e75385c3136a2ad607d8ab4959b02c426747a7894a26ca32fc6610cbe009a32cc99d077614ec21084c901ae19a42bc87a70ede196447a90488acb15e462c423d847a2e8a18fc31f0ac92a9e5f3860295431c4c3d64a9b9c823f92542c4ff0da91c2613787090f6e331253dc3fd09ae389253ccc7f1b72009c29b8dba8a0b23ac4cc850505321b5253bcdcd0fe10f767b586e507e61b9a191c46709220c8a14ac3370fa1066e14a86d507ba066c01f8a6d89ea01a21eec2950da61b541ee84b903be001452c8ae3003631b40178d3094b300540708ce883370a5436986d507ba12e40ef8ced03362b6c00d84eb01c204946744a51856a1b7a527c4d50fe128c65188a52949b121c1b685d914ea28f65b283a2947713545da8a318ec6263225cc1df052a1b4c36a8965133218d406b82ef028612e2516cb8f064216fa514c8331a4620ba02dc9990b32016a506c2d505a633bc67a8312941336e46de8d17004d280e3078afc93bf0424240855a933f417424a81d500ea23f4235470d8a661c324c3c2a50da5258e3108573184d257626a897285971a94165492f848208b6168822c85970b2c13348a987de0da480f48a588920f64551425592fa095446e486d88c603e41a442ad90f6202c429842d0a9e1f44156806910da1354447c51b191920f64e687bb10732b9446c47598ff2135452e8bd120c620e419b8759085e1f944b7851b17a520e65e887ee904307741228c63130e1ef60a9802c8eb311f426a8337085e25bc3bc88030a36294a376ca2f0dda08fc3ac41d5848e07745328ba301da0752349c36d14b630c41f38efe8ca715c45c685579c3216fa207c5650ada0c7e06e811685f70eac32985e88333062c071857f0b4a0f6418c819900350af624384211a42111c48f893b1c3a14fc4b84195892e302202cc2210fee065428a8a8300b10956207801903ad016602c8802832b01643618a2f1a4e08fc37683870baa258415e82fb032a1a4c43388c1113a106408482550ef226544cf8aa110a20c7c46742558aaa155c24083f714b621ea0cac2bd05f628bc12386ed04420e1c2ea8961007e20840ca888f114237ac55088a4832b17544b0838704421bb45178247057a0bec41086b708de197457e86050d2e1a541fb85530ef21cfc364826f096212cc1d380a7149e09540ef826b032a1ef2410c6b708de1ecc3db87650efe15544c0810912ba2eb442e88531492215217dca2f048e1bb41c385d50fb61f5417d86b70f6625745d6846f0eca1f4452487d2857b28bc123823f057a107e35987ca85f728bc12380590fca00fc3eb865d0baa1adc1c387db0d861bb44b08aa115fa3f243ef860503be277c5dd89190d2a0e2c190878a857b28bc11f85d512c2420c23c844f00b228bc11f86ed044217544b081090aaa1de44ca899f0d6620e4410865d159e2834372425d802a144202cca2f047e1b0c36d869300b2126c4d9405984421fdc2ea8961070e1bb4517823f0d861b6c34982bd00b2091c11082fb04ba15f436d8a3108322baa17dc41f05f60c7e2bc8a3085f728243568823125e20945af8109090238ea12eca2f047e1b0c36d86930016107415e8c5d1461016620d8a310af6077c388800b12c601647fa825c857b28bc11f86c30db61a4c1238231044217544b0883d08361fdc17d82bd0fd50bee37683870baa258436282550c0a2eec2bc865505f60c7c2fd42bd8f721bf450486db057a30043568822907b28bc11f85d512c2091c11886ed0442280c504883d090222a428d88590e06210a41ec8530e0620f2454c8a90f6e1dfc2aa86ad0212208a454c6c30d921ab44a3479f91aa146c454450f8882316c3cf850e944b1a84213891302a62e3a376c6ed143f08fc517402d8f56) (ReplayFast.packedGroup 6 0x188406883190c5e121c20c86bd13ba07f40938031121231043ca462f8ae618842cf80d10ca23cc40cd8c24863315cc310859f01a20d2c18c86510336258a315c85f0fba228c4628885115e21cc2b184d50c371d8c58045638fba228c4578eb1102d1316421883f0f9a3ac440342f583ba078c75382f48757216c433851b15e621621d4c3ab075106f62bc81bd1822131417b44058af233843338a9901f615241ee8b5507de29021eac091092e313435d43c3890e1fc2177c7c7066e2442048c2ef0d1602442ea86e087271b4c56b8b9a86e313543fb430f90ce0bf6355885685df02440ebc5d51e3102a60548f6c825b2b8443f412988ca11a448d80f91c3a112205dc38b05f9024605d89a90122346c4ed86d505461adc17781290922339c253812d0db62de4355880f108222443ea906110ad04b604889db0d7202ec4d486d505461adc09484a70496339c24882ef1a3618c4401803f1ce2075c18787ed1e9a3c0c53b87390df61f1c3fa87f71d621fc2094c2ef0d6e1ae405d89a901221b5415189db1a3604b409484a5092a090c40183dd06e204cc32e86e08253092c1c984a91006324c0948e711d5d0e4e3458802825b0bbc35b80bb1352024436a82a313b6346c1c9848d0fee125409643938d721b6c1c9824315d50e4e35c80910daa09bc4ed839305de1b6c5ba8231082a1f1c3f887f313da1f9a17ec12d0fed0bbe35b84871eb602444ed86b9017626a436a82a30d6e127c12584970936121c31888030fe639c40eb82ef155609520d9c813100e2ffc40441298e5603764de86e6812302ec31880dd0d1a024437286b905fa06dc0eb40919e320e4c05d861b0c6218fc0948adb01ba26a406b8a2f13661bb41e181d7036e06cc0748d030d421a8c2bd8c5b0122056a1e1c24115d504a635c8129071709047b441298d6e125409486b901ba02ec31881d70496009401081b71e323adc62e80e882671b9407d86e281bb0374099868b0dc10dc601385490cca1b8a177cb13124d04ce78c80dd8176186c318818b1352035c35c80dd02662db439e81290d6e2b6c1c9863f05de12a40ad830f9ce219745418405004e03ec372415b82b622dc181c6ab11210bbe3188adb0726186c31f868b051904ce0f2826705b209ac65b821d0cbe04cc2de428d8fee056e401812d8fda1f9c3f587c720c21fc206ec1290d721adc05d89a901ba035c3188adb121e0e4c30d863f031604b4125830f02b61a2c7b442198d5a200a0f6c5c10afa055a0adc4a90f1a1a741c58b530b8215f475d412d8d6e1ae424a8bcb02b61a8c352812d0d9a07b417a800b06e21e344be415b82b600242bd86a706420bd20adc99f02b61a842be80910015056e353842b05e904b63518db1133e2e3c2dd81c31b1104a635b86b9017618c456d890f0726186c31f818b135218bc4b0823f03362784096868b07ba12a409483c30d461a940f081e3001620a44f7828c825b1bb4788412985de29640948d8e817702ec36886d301c61ae435b8303003631ec4bc890b033e1a7c34b856302b6129c24d838b173600fc78c86610b7e0f5409686a7122628fc125412d843204b40f743d5800a308c0ab40bb8da21b4c07186a10d6e0c0c00d8c7b033e1a7c34b8b110ac6056c24d8d5107162e6c01f8f191776197c3308c5d182a02ea181c6b9003241c41ea830312510e4e2ed862b07261ae436886d301c6067c1818bf100350e4e31585db0d3e1adc36886d30ac641c4071815b00360e4c0d18ac894ab204c52a880890db12442ec836d11da0fcc4364bd99d96311a5b5c5330dc616c42354b398ffe1fbc3fc87c70fe21fd440087fd066e11fc75f43af9c66005c06e83ae9567344c4dd8ab315950b3601082cc934b077411489a5166f03ac2744269814e09a2305c7fd0c161fe22abcb190dc90a5614a87d285eb155c2dd4237821208dc17a48d98daa23643694a3d854e2cda070c29f16d61eec571862901c1189e6de8dbf156d0666313819892cb04b459c43a3947a0e8c232846b004638ba3a9c4910bbe296c1b6875307ce0e8a3c3c0090aee1e1a4aac14312ca0a9c4cc89550b492f5e24686ba97a7237c544493f927e1fda2a1c54310a5016e14f896100b61b4a5e7c42b16792efe2c78a8897371b445cd86d292cb1b4c36a89990b320bba3c0cbbd054a0a9c4cc8ad90da112e625c862117ea25944aa80e30f012ef636986d50c6a2b6202ac05500151d0631a8740937b14dc4de46538ae22e9435c824b1796194c0a383711e9d2e86215901c972318142f54b77848e12946194b4b8dce1b948068b1987e61522569c94908d52ad62ed84a293970ffc1b3841307ce2e320ecc0d9061a0c4c0db81d881c3038470441998ae618844b286d101c6006c0d181991875258e2b98c248c4f189c368893307b2258a17ac2f516010d8e2ef8362937b14e4013499f86ee39f44de48a98836356c26485ed07760ddc5c68ef28f2b15cc2cf85a10bde1d7c2fcc1fb07da17f204ac09517490b1e1e685bf171e3d3c68c41c983ba090c5d18d951396267a0d2c5d10392259a0c4c005147e1e541f8867a82e3237c15841498d562262079c6a10bfa0fb4300402f8312077c01780f30af21a9c20c88df163205fc032820d047e22a2017c1df004a05f47cf826505ae071462f802f042208341918c190d4e0b1c0a481a50afe))) (q (q (ReplayFast.packedGroup 6 0xfc4014103807e29b40b783b90daa127c48581d3037101be03786e6806b079416d8e290dca0fcc80686791c6a06fc633826d053200d406140ff81221ffa05dc5db0d6d01260248011017501ee024807b002202ec3f4407b8d621fdc024801101761fa43fd807b043102ee24a8419084a090c482407b8f4e125435b8533129e2dac4dd808d1c65012603d87f70092068c401404988321fc402484210fe9012602487e70fde1f1c28d84d51d6225bc3bc8a530ffd01363ce8b1f14fd012603d81a30832341c46f811f0842108c35286a10122240c05d8049009a216c3ec8881113e22d453f804b10de2c7a026c11f012201244819063009a21543e9888d025a222c5fc8a7e809b047c0488049120603fc02688650fc61e7c64640ff8fca219c7d780e593822eca026c11f01220124026851b10b232cc3eb404d81220ab4831811f0092240c59a80e50d3a036c5f7842f009a29fc2ed894b065a1eb43db84b9026e1bcc389877f13861c7c2598555020602b2072c0910a16240c3b0896f0eca1c4c3bc87b3096212cc2aa8fbf1db61b241d380a701fe18141378d2d01ca09ac23a81250bb618b2024c90310121f244088813101a202c40f881d08fa146c52a877b0ef21d944ca804905061b2205dc1a3084a108c350811308aa02ec2ed899b17ee40a42df8f108177068c40180bb026b1cf42ea8f0e8177106403d81a3026a3c4440180bb145d04d621084190fea01ec04888010346200c08984551206109421188df0d4a1a8409a87fb0baa27ac5dd8e690b7e0b240958aff04da09bc05387f70a361b1c55084b2826b068c2d48f108227068c4b489b31e21036e8318bb3085e0a543ed407b8346123406d899312d228e406d848d0d7625a44c9842500f627dc2f18179022614c423041138226237c35286a1004e054409a839702da117456c8e33060a1b520bcc14d1e42419203dc48d01b6044c4c9896903461064210842508463c442e8807b08ba14c40138f8f0cd62ce203dc419084a01ec210846b08c216c41918b388227008c08985351c65036e4c981a303ae164c2988535091a068c1c985e301b605e21c9c5930a6214d410d845d084a108c46f8f8f1d222b9c2b441798346009c10d84190842109421188df0d4a1a842f183930c6605e41258ea11ef118ce210842511be0c8c748837b1c7a2be20bcc39302f2193409a86331e462bfa326d02904563c42319c4bd210230ea2c9c48d075e32ba2b4c48d195d11860118592875f12340d183af132611842b48ea106ea1a32230c5d511be1234573846100f2290418fc117108e0f9c18f45698baa12345b284c5822e0fc60768e32872712e476e8e8f03ee0fc41c98fbf0f661cd47c4900489731f1c229c7e704721fb21f8c4b90fb90ebe0d18f18822f38cc1d781168727137476686a9115507de42a87cf10a611fc31941a38846068c0fb845307261234299870d0dc613144af83f10d1913162998e311bc63dac7e04393884210640d181f708a60ad42b480910c56193416d8627072618142e587ed1dee1fdc34f879b0f461d9437e84c50d2e1f9a34fcc3d1e891a5e58e87c68d1b3c94235464d83ee15a420c81a308420244568862a8ad3108420c81a303ee114c2b48ac112be24ac32687fa8ad3108420c8903034607dc229862b0ad20b6c313869f0d1a1d9439a86970d391a363bd87b31f7e1a2a2b4c419084218ac2b4868c8d3f240c408880d160e20743808a67198915a63b289030ad11a7642a885b17661f3a34bc7eb04e21fc462788450fa218fc3f1468d92061dec3d98b070d1629fc411468b91a221943f188b5160221e2326c9030c9a3efc3d987650ad1114e22986e68c9b21943f18837103a22d4445864d109d18ce42a87cf1012318442c44538c66068c2298cae8cc3182453d463f8fc235243ef432391be05ec1914633884a108c37385470a8a086c7bc41f783ee2b2a318c95f06ea29022c9c37500f611aa281c7f119421f1a0fbc1a31376257c12586bb08a6068c12586bb091a37ac59886e31506190c3fb84210832092c35c85d10fea17142a787ff0fde07dc169c11510720e4a0fbc8011e3a29ea0d1cab30756068c20c842111be1a9435087f70a06114c2a385450d76009c11882d30dca2d6c09b87f50fce1fc426a81f70ac615a6358901083ef1dac4bf81f70f95140e0d187e9142210940d186e705aa01ec23582d3004e36f43718663190e10641d587f720c6108421186a10d621f7445188c5110a230c43988170ac6212411a8ca112ba1d9c3b588c7026e1be44bf8d231b1a22e4137894b0da61b5435a8a0c8757109463f8b05091a14cc6fa8d7715a5068e4b4845313e5036e0d18635133218cc06d86050d421a9446f89550ba2171418c80910d76140c2698fa90832108431587f7055a12e41d588a710c62224469888f10350eae35286a10b260ff434187a10efe2ed44ef83aa8a07068c31a89990c66036c30286a10d4a237c20c8955084217442e2831901221b5413789790c563cac7cc859320f60ab41fe86830f361cd43f886a91c9d036e0488ad90daa036c74b856883471a8435288df0832255421186310da21b4c2818ad9034630ea318c41908461a8436886bb09a6283c11885a5026e1fdc3f887c712e61f9a317d0250c550ab6156886889731aa43f243199426066625c819883fb) (ReplayFast.packedGroup 6 0x8fc173807f006e01840ca407f828607842b986a70ba22c5c579841b04b234f403f81fd021e03f206cc6251572083c64186230ae6235c0588195006e17443d786a7098e05ec3348e6b0799019e3128ab9190615cc033841b084200dc2e88259099a0eec2f6850f15022e3406c84a10246009c4fe810f05150966297852b098205ee013817b05ed019e3128ab91906133c2658fa11c0217b4294802701b200dc24c80670329036600481510a79019e64180d90c4a2ae47d086230c32019c61584971d25083e0b78c83016e189420d8e41099e0ef448489dc83fb009c33489f083d3122c47d41e38af21dbc57840eb836e0672041c075048600442c881d51e01017602e84f7088d017e02f8247093e00440528a6b16d203ac0f48a5d01062d140f183531902279410741e996d2091c24f8a6b01d60e6475e80828237365c16d86e70dca14e429b8dac8143106403a824303ca236c05088fd0551028611480a301423ff402e811a83af17445b681cb92ce17442b88be1093e27843298b97058d068e4e481f2831331742d688cc82d307f401d413f848601d409f86a513ce237a09fc243092a2ea446d8375027e03ec0b486a316a104fe33a813e82d3125446d8375175203ec5a8894903ce07a45674141853a0c2209fcea708c62b9a09dc0fb097d04c62ec801386da096451f88df00d900363f38f1d0d8a1ecc3c487f90b0e16243d687130f6a1e4c53e87350e321d9409c813b0fea1fb43fe87fb05f63d141408b490c8a0fec577893d03960eb4009833b001a011402387c70a3a288c24787430fd61fa43f981e505b62e8a009c7510eaa1ca4387801302d2147460b41258836390422284471d8e0d3446b410380be323a060c65f0b8101ce210849500e6337a036c86d136d01a644688b7113a1d0c46a403b820601b4487803b02620a9409f812509f600dc034814103a603040c4846708ca317c1e24189854a1ad44c34141847e07742b383590d4e16bc70a4069824a003c081806d121e00ec09882a5027e0a0c2778091006e00fc034814103121a9c62e81a319a6274450b8e1500ca12a42db83cb09a1068e01f814115d506260ee81d282ab078417a41418122040c0d1806d007613bc01f81888183068c081806d121e00ec09882a5027e0a0c09284ef012200dc01f80690a2a14fc29d8027018208fc0aa8e1503ba159c1ac40c1900624b43e087c30f121dfc25d906303ae156201dc12500da13e427784fb121e02440818037007e01a42e885710c6a167c0a08913001e1a9c01d808b04c63bfc3a98317141d00ee489803f00760c5c0608efe8077244c1e0800b00761342131cb410116098c77f85bd062e1e5c0ab4131850601b4277812502610a0e092806d09f213bc487803f054225e40d0838b06260c2c0768cee839317443a041b990d6224c448828d112d04fe3528427085204fc275412580da13bc0dc84fb121e134c0488103006e00fc034812503920a0c2e885710c6a167c5128a0f062e3bfc04580c085072e541418b791bae2e541418b750d5621ac448828d9c9a2262141c88d119e234c43d88c11a4625d45244125824a01b427781b90122040c01b803f15d612546198282824b00fc1218f6880db02440818037007e01a4092806d094a259c35d89e304920452036c06d020604940dc828d0392090c0488037007e01a435086a5084e10a400581530456089c03882a30e9a2d946288bcd20a90a8e1bb835d1f1d01b61468125020600dc03686a703ba0a8a036c2430d463174036822b0b5e1ae2151c28d024a090c35c8091020600dc353803f00d2174436a811512f20a8c4998a8c8393090c01b803f00d21084382849500ea236c0e482a900223c042d68c22851b04940dc8103006e00fc03481d308420a342e88571056241746d8894b024e051a146c03f0206049404881b905071ff40ebc8030d5a20bc4138835105a393441241d3807e2baa0dcc103006e00fc3d2824315d6068e0488103006e176421088ed04b21dd20c4c7ff10061fbc3f887f90ffa39343fb4179906a28a44124131820600fc034828c824b04c40928103006e05e42e885711f4a1ae4611824a82f30244081803f024a04c4034811508521b4436a81a71a4a38346698f68826304942148091020600dc01f806913f20a8457286d512f224cc2678a8d1bb21a9c7b482410a261cf2092c091020600dc01f8069024a317409889f905422b945468af316e104c6081803718ba049401f806902f217440c48999151a04c436c85a10d4e40f456b4189820600dc0bc85d118ba049401f81a30312022c1e684c902a61a420c4c091020600dc09281790346002462e800f002e17440dc841303122bcc52d8127129506260928103006e05e40d180090372174421b8091020600dc0928179034631742e8803f1f4a1b5435c80d5049613345a08188837300dc2e88fbb19c610da0d1c913099e03545f641798122040c01f8069022a02440bc801715ca3bf20bcc125020600dc01f8069151a05e400584270b5505e60818037024a00fc0348a8d0afa2bcc7d3817920b214ac297905115d505e60818037007e01a4546857d15e62d9c575416d92f61fe2092c6d10122040c01b803f07a204942e8863b034e1b52092c1250882316c1e0412d86e62cca092c3ed0cf640540108c5d0711040e0818aac8227)) (q (ReplayFast.packedGroup 6 0x103a07bc11d023638c206ec11d013a259c370409d81ee0b8c08e809d0cba19cc33880dd137a009c01183f081ef04745c1809d8dc20b8c08e85330d76103404e802306d2100c0f4884708ca02341d5840e813b10342998993013a261437383ab1256257c1c6409d881a264c2ec811d05c60f5c04e870d004d027680680f70139103608e82e313260f5c299840d0ce619c45b58a47004d103608e82e31326178c1ebc5330cca198c34780270ada03b458243558dd23dac26242e58a661b82171c2e515520b8c3f942e585ca1b8c4de856b0fd10b962e982e38a661b8a08dc2db023638a43728b05048614e44de8537037e0d52049c90b089a024c1eb40899ed60b944da86730b8500ce35387ab011200cc73f8d2e823b109c206842905c20b8c4de811c8853123475a4427891a1b82212c80f009609c462787310e721bfc38986fb1eda093c2188433095a12bc0b081670969104e3e88853101609c411c876886ab07947c58e34836b1f9c28187f482a30b1c2088025004205441aa81b50a5910465cc82c6881b408c35787fb01bb2d7406e440b891a25a2202c57903ca2a5c64c88311a5a05fc3a68ea1004e3b4c57342cd8baa090416683b513e6331c1f988e687f714c424243f58a6a36aa1f4c3d91a850f4600b840b07b231a21e6c487048608fc48b43cb890e26b21e0c3ef07d213221ddcd7d0e750ee65208b2d044a15ec2e143ad8baa15ac32e8a83132e1a5417183e5004d0e6627e8aa2872f0dcc3cb40f183ba3b42003c00701e20012003cfad01e2001a1c9c5650c3e2f9a1c7c28119890e2e12187a4809b012c02643899bd6338416884048393015c1bb81970b4101fe6d285d10392077411f8363081a003c00b82a7139601fa1bcc49713650dde2bc817486bb08fc0ee815306b90dbe0ee85670d4e15ec7ae435d844e25641acc0f700f90cee09b8a368647125c4d684191a422bec63483d305190c2624f8d7885f7126c5c142f78bb210840364083892a020a17acb2d123d0b9e1a884e30826271c2d380191c090b262ba8f5c85832ebc67d8bf4857b17bc7ec42ad893e1af2154cd0f04210a8e41d843a8203149408042a181f239e2146c41107c614c44b8428b99b6121c2a4428390621a9a131c5d1173e22ba041c13f010509662168758806b00fc01a40d99062036211ec091169508ee32d823a841f1e5c47c420d81ea0e3a0f1c66703c507f620d8922839f02e40e741ef91be3cba0f0c4231615071e01f8f18835b237c67e410f83ca2dca061ce59007502ce5bf803a801702cc00540b98172002a029c053001500ce019800a807300e400540298052002a003c0070185001600280c280fb001403e40778c7e1f6203ac10d00ea151c2a289b50cea3444544407580ea01dc33a8d11021a2a2203bc2e3136901d6012802300ea40ec087807700160dbc0ac8def171905ee4b68858821f01d4011903b03ba04347458d3280eb0774086823d00ea0b8439d849508cd04363528419084a237c211810d045608a40a7902905a2257c39d810f0112051c0088bd703a9051e1b4849308d5043e4ec8048821b115c46f841900ea40ec3b8804882170094010854909d903f643586af10e5019e03387e4818f3c3c06340678fa21f640338bb8818f200c0638abe81d7418c437888081cb36bc3f340d9828e0c6c5d240c78c4e1b8205ac2b71d1102c646888b3109a1f844318f911d12229a04ec6e70dca19bc4de407388fa1f1a034c88b10fe20fc3e988551d122202033c7d90a361f5a030c9d30fe1017618980eb0619015e01f8f190c4a083c02b85d100ba00fc4ea405d884215cc02e83bd1ba20dcc1a3839705ed01762b98af3167a343202bc57300ba01a420d8625041e019c0ba8e4100c200fc64185d118561a9c03987af03de02d402b8d57088e3b3c058854c80d301a402e803f0c42018410786250c0a15cc2e88073013a308c0638ef10842159c0058ea71ba214fc29640c78c0a1884107806100d21fdc0638fab107e201c3e680e50d89031e30280610fee036406387b281b3362c6ba880c818f1d94302803f0c32018403488030d561ffc007805d0fee12ac64180c70f6a1eb43db8a7d0dfe1dfc07e87c90fa61f5406c87530fa103f63b28605007e083c310806100d2200c355857300ba17443fb809d01fa203440784e108fa10842178567174d03f63b280610fee1fc4074c4e11765027646488030d5a1ec43d987650d5a0fd2034c05d179601743108061041e189464186050ae617440348073097e009c04e80e905ee071c1de814680e70eec3348aa7079901a6008803f021a01cc7788f5b10a2207c5758279048601c46b380688163320c0588acd099617b43c58b8c81b3138423d83fd14a62fbc2ad85250a46036432782c10d0e06b42cb40d991ca042c38e82bb015e3db202ecc8301b200dc20d849f00b9036601b86251c82036407e8347185103f601f8ef281b3189410780671c82106c01f806119060094615837901b22d0420d86251c8230ac01f88a881b3106c2438ecf057a306c797407f80aa0832033c41b077a0d2c54d40618c4a2ae4641857300c200140038429016a132c7d08ab10a5214bc01b85d119c60d52030c625157215cc030800b084e356c1de8df3156200dc2e8809d05ed0186107803f1906188c06c806703c2050c6948247048a) (ReplayFast.packedGroup 6 0x2342e286b5015204a469880eb19d209bc0c387ff0ff21a044a087f0830f03ac17987470e8a1d243a587890e4629f43bf84bb049e15643ff85e71465047e1b9845d0b5a3b02054c6b5040e08140ff8e1d164a1a9c2d68468813f026c32188030dca1b8c078873b0382344c04e85450bb200442e880cb0266023408a87ff033a106424385070d7608c412581890b8610f41b984630892027c020811f0fce026c08a819d15b6061c3f586430dca0ad401d85c5052a09c44d782f30fea1a04054429590ba2164430860701531fe414a87370e621be437f8587065e0cd405487ec852b07d40d5c2710fd90676046803b05a5027e24f840900a6027a078ceb50197190c401809b0dc600ec7f8873b0196416c3ff8b890fea1fcc04687f70fde03c42e883fd0ff22e743f840f18ff6191481f40cb8136190c37282db0fd61b8c7f8873b05a20ad428a808d019606740d5829509be1ffc07889371e720ff442f88950fba1a5c08484771d3a1d2a14ac7eb0b5217445db88bd115a224c4388815022a1a5c26982b90e9506ae37181331fe2009c1f7873b011a08fc4d884a90356178c04c8a41106106ae2c782a3151106762ec85df117222ec32288bc8197026c32180cb0b0a1b8c0998ff1004e0fbc37282db0fd61cec16882b5011a178c520819d1062026408a84d30fde1ffc3f687f70f8e1f9c58087830d2d0676046803b095226c4169405d83ba269402e82cf09d1026e04d811302072c243fe409b8ffa200408182f107be174478e80cb0b8a2c9c04687ff0fea1fbc3fc87f7140635bc1fe84d70f6a1edc3f88a951a8a29f43bf8b7b066a1f1c04d8481192d064e19b847f085d050624b89ac82071ffc081808d12621ff2081c3df0ba23c7406585c50ffe040c3fb88010fea1fbc3fc87ed0fce135c57e8d6f1a8a1edc3f8832b0efe2c0464d87c70fe604fc24487e90082130a081c3df0ba2032c3fb801110021fd43f787f90fda135c6b78a030fe21edc052877f16021f1a052c247093e029408140f190e6191443a40cb8ffe1ff42ec83da81330dbc6694065807e0734237809900ca1ecc3b280ca81330734033848700ca1edc3bf87b30eca123424e80f10d861254248846f0ffe05042e885710efa12742b885d102de04b404c89351fde41cc0c984cd174a37645738ee51ad5064e24e85d1094505063618f3b1402182c3fc861d052a04040a083250355050619b88750c8e0112096c5d11715032e195861c80cb121c0b787eb091a1274361849509221b24362826f0c0a032c50e8a731e3a019470388f70ae21bdc2cf40cb890e05bc210848d093a15e409640678fea12543e387ff08de121c2488495091a073407887ef00ce200c1fe851b1b321dec3bc8765132a1cfc36486c51406064c308826f096612c40658315067e3ac466180411c0e1f9a033c7f1085e25bc3bc80671006146c5da87fe825b1234243849d025a0ac41bb8a4b03921902078c48d0fed01961208065004601e4078406583ba090424e84e900ca2f8c7be802680cb0774120816f0842009429d837508da35640ce814107720fb426680651bb20a747034141848205bc41081410ba20264775412d8842121c246849d056204b433583471ab60dda158c421090e123424e82a587060ddc1b98338825b15e421085bd025a16ec0a9845917d23e0426541cd891a07343fb428d8af22bcc6878155077a0dcc1c18328839b13841e141af8caa17f202ec29f00ba082a0c7cc0d1271026e3418689031e06bc0e64001809e000404d41ef86a2177c24d83a507420f8c173414592120ac2074cadb054a142456d8999028a03a410886a31a1e0d2c2d240e995b605142848999088616945e482c8813b1b8c37282dd0e7500362d4828105e207c4361867f0ffa182457687f10fea01843d980e90f121d943fc86a90b8e19dc54385871006011c04e848f19861fdc3f4847d001a090c3e340e98f661ed453e87650d52200c04687f701d22b143e386b11f2d07a61258c32819f106406e848d05fe033c234853503d20b8c70e839883d3106417f80cf0a6a12340f480dd08160a34269850109fe07bc224832b10021fbc3ff83310ff107be6bc8d9303dd0a3606e848d1a42120c6fb856f1d960a3217fc48d0d7608c45d681e908320374182804105fe102c1fa85e31bee0dd41b985b51c66009c3cb8463045e0b5c3f5831f17b2348218fc4ff10021fe43ff860f05c90c1620c848d18910bfe24686bb04622eb40f4841901ba0234020831f062e1bdc623893b1a02005c76583d30b5a31a418286d7199a1fac46482ff10061ffc356839a863f12345d681e90832037448b8b290b5a0dcc6c980310d4d0bfe46482e599561f9a0f4c41901ba12345d68323136213f42f182e30b5a07a2171c419091a033c2348535041338748108357089107a61b98ec0823b0e5436f40d381a6001a06ec0dd1326178c09f811b9e36045e046880281bb123406e86b681ef023478840dd811a17448168f10811b153c08e809d01761adc35d85df01ee40ac06e807b130a02342998465041238ca07bc0f7022e29e408e809d0d76259c05d86e30dce36dc17f8846822f047404e896705c903de04e811d12ce031c04e811d0d6e177c4b380bb01ba14cc07b811706aa403418f41178a66027408e86b70bbe1aec05d823f075e0fd4067811707c6)))) (q (q (q (ReplayFast.packedGroup 6 0x33402787230e66182c2f2801710ba228430b8191031a07e415f8041105e329c01e873c802f265413c896b0fea26546c5860b04f21b24269860500020334399824d08362a3c00e81f90082112c5518447007a126c1ab8c4504762a4c00b801903a631ac39283f31ad60604130401d932a362c30282790d92134c54780cd083618542f283c9050e25ac39181390e161bd4396872103621ab43f48c1b005202bc00e82c302d6165a000c99500023dfc3ff400180023fb40008ed9169e1ffc13c899512d61b242698d8b0c0a033457686a91146230c20d8a8f0ae605d2000c99504f21b242698d8b0c0a03343fb896b00022284799841b151e0ddc66b40018ffe033413c87330ae226546c586050ba2168409b81f3046230cc0fc86c909ce09344b583c9085a1c8c576828504f61bd43948717000208d43fe85d1025a10e43f4857103921fd2066c733132a09e40f8824d019a00dc090813d032e06bc66088ad041215c44598aed1b1622c4302812d1fb204dc2f781f91e6230fc4924209915a2fdc6b2882d049212da0d7c995027a3dfc1048585019a00dc13c86c3035e15e436342098d86238453741af819a00dc4ca8f7f035e161409e82790d8609346c586c70c0a19541044197827a033401b899504f21b0c1268d8b0c0a065c2c28f7f0d8e22242bc86550baa08261c985fc832f265413c8d8b0c0a00dc39988830ba215c42d0813703e608c46b2413d8fe204840668037132a065c7bf81af0b921f1c399813d035e1afc250846f12de012c5ea87ee835f17543ff41978242033401b8733027a35943fc413d8462092409e40cd819a048602787ec819b2654090873319460334118813d84f207d450387f0819b26540668d650ff23dfc51787fe819b03343fa41218d86240c53740cda0a6265413c8cc480c31b6c35487ff1e2222e45fb885e809f265447786050e460aec2cb815d009e01842c2860b1e1e15e40d74061932a23bc39182bb031a29fc1e489d7019a1ccc030870b12ae165c393812080c3013c17881f1046201843f884b90ff2127c5484061932a330417881f109721fe455287f6809f265453f87230576275c06688ef0792165c0c682f10e6609e40f8819700561c2c38387270e2a08243ff88f1024207cc11c804f19821aac0308de5097233443f94121824204f2104c99511de29fc1e487230576275c066818d04f21ccc2cb81970e0e1c543858727005610b4027823912ae048420b813c832f07e409087ff0e1623c40cb4207868635e422441ff87f214642a941d38e4a152426441978e4e04f20a3c1431cae2eba0a1cfe10da1037e48980e301be2b341de8ee0824f00242c08146806315cc7ec8197083605d40a1841b0d4e049c0188449007a1ada0a1c48703a504666718f1881c3038451e88d881a32f8c410408f90062e4c7ad400d8bbe023c0688b7113b2092c0068573018e01b6036836d147e237a006c05516e20344047800f023200dc3f388010ffe1fb400687fa8233177c2b8869281a3177c251808f001e3c4450a875315d5023e5e580c7023101562ef880300aa050c0ff80d1040e082478789d90bbe023a104c7f1142a1fdc49f87e70fea1fb448087c6840f200c02a8143142a07fc1048207139e1fda068c57301a218843af859f0bf21802104cda515d5081e29383030d560c3c5bc820596ae203a0ffc5df0e7a2e4c575408f8ae2023a0a1c055100627e4061803702de15c417b87eb05fa0aec3558aeb1b4a31ca02ac5df03360154603803a80ab177c02a85711ed229144e840558bbe1d041b182a7028628dc2d183451a1e084402a82af001e1e045e787531e21050e2ef874106c6005c157800f028607fc3c089cb040a07744e8823f163634cc2488dfa840b1e042ef82af001e2bac2488365074507fe2ef874102860d8c1538d0f00aa381c0a18aeb03f7237c35341ed8ae6034431085ef0b3e07ec1a78345004a33dc0a341c1940610fc3d9419d8082381a0c4c419090e398c23480f90411014e0298446806708fc0ee835d0065051e2fe860107da0efa08cc8030d5604646d28b4e8233129c2ef857118661fcc047c36d0d263bfc047808b028d025e2ef83511322025c24440ed848a0a7c185831301da33cc08c405f851e017a04fc47f013d041e0838088815321ac44d887d153a224a044c64301120f7c0548b4d03121b8c37280fb0a9200941f781ed011506265a683df0112190c0c3c6e30dca0b8407d86b9004e08741f785c08247090c156411f8b46048c5d241178152040c32188030fe6331c73941078206045a078c96f0eca1de43d986c50d15032e20c848715460fa422440a987be040c044864310061adc56386e2813f012c4a0409d858a1b3a049c4970d7613fc0838a8501260f52044c10301120f7a04dc4d516bd02262ec87ef0c86200c37180f10e76344c3f6809b0c86200c37286e301e21cec689809d019604cc04f811f01121a8c5ac88df0ba200ec52e85d90a2a02343fa80a900821eac35a81290ffe29743fc87f70f8e28ec3f840a98c86200c37286e301e21cec689809d019604cc04f811f011215ec35185d116b217642e280a90be63d743ff87f114ba023407587f90ffa181c4a040a98136190c40186e50dc603c439d8d13013a032c099809f023e02243518b5911be174452e8cc9147a1fac2ec82b50a2a) (ReplayFast.packedGroup 6 0x259a00fc42d051a05bc3f585250a46146c27084310082381c1378f6f0f5a1bfc36e824f04a2032401580af0e421c6c00f816502be061443a405780ae1ecc3b280670fce3da409f842d17a203ac3fb84e1176109ce405804b0fa1019e02b87b30eca3da4401842d006e2f6c13940579e323da43fb84e117a2012402b806712ce037c2bc8a9716421faa02bc42d02de1fac4258057164109d6529877b0eca09ce354856280af00dc2b8816f00ad02b601580c90159068640786b3100904b613c82150fd5015e02b81a11e6204b211ec4bb12ea150210acd81048238a409e89a307e637020eccd2f002a07620b3c215085a03ac17882b719921f1c744880106321fbc021c67f020e0adc26a8b01046e1dec3bc826f04e609d43b28791085e10c4196833300861ff438386f30da6059c5c841f19026206c3e4880b101a205426a861b131904662f183890229024e04987e7023626c424682bc8187264c3f9409381260c0c40081190626023440180c30fea1fac0f882ff047a0c7c5e186510d6e11bc15d86ab16f2225c43584250fa90c7e04688031326174478743138606024c400811905fe0f543fc87eb0fe20bfc53b82ff0e721bec177c2ef0fdd027e07f8800812720040cd81190fde024c04f87e68127024c3f8409f90020464282831305fe1fe44758605013e1f1a189c091140105462e884d902a10c0e18187ec861721ac4a9887c860b02345754303811a200c7ad840b1e350bfe816808d012203745754119811a046217eca4d14ea296c2ec855c85ef106404c42f5894e35a2176c03f0af2199c2de85bb06d60d9c17681bb0c25007617a801d20610bd6168808d16950a9e16d8638804b023432e8a83004a0a9a179c673175a1cec2d88e6285bf1f9c00087990abd0b5601286ea858b008416f81d0812b1b342b885d10129018e2b985d10cce3b0c22f8b8d15022c3470185fb0ede180c6ed80631c150aa606a800681a7034c703428b84de09dc70387eb01a70b6c4df80d3134100c602b803083c7147c28b82a9100505ce0b98fb1100505ce3f9803f16f903162838adb09ea242c0628172835f175c32e81af11b907263698ae511b106c68188961048a26b40d8849b0bc6338416a81e3051506c6122808d11e6321c0d881c91b01044e12089a3058a044c6bd42eb83ca066c2bc8405050618a40a9817f1ae50ba603389b0857f348415f8aa285cf24d42cf83a505ce286431e42e78b3e0e941d08623185d0b8e6d280110276020a170ce65055d0b7616d8e71168603e407a8dc2858f15cc2e8811f85ba2a6200eca091b720234168801c80c317442b880610ba21cf44b089670ae2344c56582c70822055c6c4811f08721c4216ec06119c10b3e046809105a227cc4b486e516961cec22d81c3125d0b1e2b885d1058e16fc39d8a10804b0094010854883c70fac1f781e2859310ac59f4105982e1ddc082416182ca05841d4405d812208fc02e42c3890e259a15fc91d123d079e24b89b083a7079c0e942bd811a2dc215cc831090e08ec158857506962a2448b42b18f2e2cb469942af86a20e841d283e306fa31f426d42ab87b2311c0c442a9807e1fd2153c6e304aa0f9446e42a18c86192c3728802853b024473340ed96f603b211ec4ff092e13645de8d0b0da1025e0488a1503de025c007423b853a0d2c1e64133811a08f4048823b1b6e04ca14ec419079a3c2417a42958a8a121212ec01904b9068602b82bc81db03b44e681a115b50a4e16d84f1137d0a267ae8446850f02641ae8830850b1ffc13dc3fd165e28d2130ca7d0be909367898f9a847715240138b150dcd08e63f58c1f0f8d025e04b81ee844f373c3fc4211893628020b5c8310832054c0b5420983ba0d7414141a78ae617bc2d240ab93d6197c0558026817b03e450d401b803600240d380bd0042082401f81f90525082601080bd034e07e401f801b083613441938f4683f3106c1a383c51cc5069e00d841b120e0ef42bf87251c8205dc76a81a71929037e30586c4803702f400d8d57007e24240fc8c6e8037037c484841b01f603e455d801b0e49037e48480bd0046106c34280fb04da0aac0e7401b817a099c63783b706f6037c00d41f985b20ba457541f38a0e2b6c4bc86350da506ce37e81b283bf34b41e7812683a708ac1ac8226839303d458c41c58d721aec24885e2837b180c1f582ec836f00fc41e41b18512077c6438dc90e7506be2eb89ff036e265a0cbc23f0d4a1a84019802d1a65064643e84d5112106065b282eb038a06f20bdc181106d022e0c8817b11e2022a0c8c3850d89063635988270303369c417416b8d4228b20aec0e908960d4c1a58c7b055104f60f28e508277106424f8bab14ca03bc204413986861112090c5710ba21682089cb0f000d03362bc83730b86119415084688117220c26e88a0809f17fc0ae8a63049d00060008113009e1fd2030c08b0275013e0008803011a2ff426b87f680530d2c21c8174803b1b941da866d11cd00060008121019a315478d401798aa2d3a000c7f7000219fc02789951b16181400b8585003a04dc5e08060803b000400b899504f21b24269896b019a013c39981f303f2010401486ad003900a62ed8231132207c420d8447093e12e436d8bf715d5007642c8bf71055005e4ca82790d92134c6c583c90c0a0a1c4b580010cfe)) (q (ReplayFast.packedGroup 6 0x1360158013009a0eec009802b009a018e03a80630dd501d633886731d4a257c0138ae70b72237c66e839708d9019e272873b00ce257c338806280cf08fc0ee89a118c601d43de406392be18c41ba88df077211b2027c03f143a018c34d404d8056004c01f87f50fee1384216804f009a3314362826f0c0a019c04284e5146e034c67b8a1d0cce2e12042c7f709c2004c015842d009e0134033803f0fea1b143028cc504de1ffc7df8a0318ce3c343af812080cf1b1430283ac809b10b4015804d009f09044b48e61095101363fb84e1085a3b8c0b987b70efe154c1fb802b002601343ff85d50d6e06bc254404d8fee13843db877f085a3b8c0b989810aa60fdc2aa87b30eca10c4217832b0eda00ac1fe87c70212021c429845106be09f2023c197204d00ae023846f009a05cc009803f0fea1fdc270802b1ea2019c04284a701fa29246b787610eca1ffc37f87130f6601b425886cb0fd60e9c302860b0cae013a042c0670026011c237804d02e61fdc270842d095200747aa8a6902121b043ee401d84821ae42f0801c80cf01340098067010a3c0c140812d1ea90216137803f03ba08fc1458f5505a20c3459b89c480cf011c02684a701fa011c253826f009a00ac7a8801308de1fdc27083371ade1ffc03687eb13ea09e42c5833b1e0500ae009804708de01340b9803f0fea1fdc270842d0d861614015800304de019c2548085015e294c3bd877904be1cfc02084b31c0e029c78189bf1ec5019e3fb8013007e1fd40268173008e11bc2c2802b000613841bf85df015e1cf47aa828b191a3c0a015c013008e11bc026803f0fea10b401584a906fe177c3ff80af0e7a2ad40368f0308a632843f5402b84862f1c3ff400389c2331453487b30f5a1edc3b287130efe10c421784b1096607fc1488a5300560c54073833d00061d4438d875d0e1e02b41d8864902c624f2023c04d02e6004c01f87f50fee13840338969018e33143db877f0ffe294c02380af010a11f452b8f53130102be05786af1f9a21ca023c7f709c201340338013007e1fd40638cc50ffe1ecc3c48f510c1e0434781804701ca068a023c10d009a031c7a88013007e1fd43fb8067198a3c0c3d987890eca1ffc064860f008e0402086c7f7009a019c009803f0fea031c66287ff1ea2183c3d98789047e27442e28589026e3d9c02081018e861fca072c5890462171435e40c98c1e368c54f8894818f004c026896900ce05cc01f87f50fee138413780c9018e3e7478689bf014e12cc38987ff0f5a280a063c26f007e1fd41458a37026e031a064c26f002625a40b9803f0fea1fdc27080e50ef21ffc0648a530ec21c4c25980a7137e1fac7ce8277047e1dc442940e584de00fc3fa89950e7e1b1425884b30c0a0e9c05389bf1f3a28744e88a370b36069a064c26f02e6004c01f87f50fee13843ff8a5301923ac414087cf1b4a214a064c0c908fa295c218819d10110326057847108620104703880b1b4a1f22057c7d51b4a21aa033c969002601b4026801313623e740b9803f0fee10b436186b7170e12e42f08ee300ce07da026c04d12d22f6c4d880ae818f218c42e81c110bd02be3f680e50fed01de4e0838e80e7218c42e8d6f10a50136009804d1ce22b0455b404d809a004c313860b092211bc5ed803f0fea1fdc270842d0d86041c039807701e2026c21880df1e2e01043d987b5047e3d9c251878914fa04dc2e28a350b1221c203bc49120ed01ce009803f0fee138421680db0eca1ecc6ae404d809a1c14171404d8192004c01f87f50fee013403985df13b21cf411f88630f9e20240638eb110c21d943d98d4e80e7004c31380c9020e004c01f87f50fee172c03988c510e6198446140738fee03243fe88190ffd0136009842d009a08c40868073207601da039c04d05e212e2026c7f7015e01cc02640af802610b411f903b021a01de83a82b0809b1fdc17880c90026138421686c3015e079416d8887001e01342ef8491018e01dc35082e7065610bc3b287b314fe245203bc01305b6079401f87f50fee138480e8a97035a15d428a873b165a3b8411780a7037612cc3848c66809b079417880c9002600fc3fa842d0c5601244ee8f17009a01dc3e840af802600fc05740c9802600fc05d8ab50bb61ae45ed846f046201b4057c7eb085a06d2033c4e100ce2fac534406d85ba38a2033c4e1003f32343e3401390061aa43fd80670fee13844018f69003e04d421685d516e204fc25c8013015e15c403685150a361d3c3fa894b02de04dc3f58fbf1f3a270c0d987b8815f3da45b8813f00ce1fdc2708803003e04d4216804920c602bc3d987650862036c1398a49102902be7df80df015715e454b406d9ed22dc409f801f0baa019c3fb84e1100604d42168571015627ac036802100f2418c4f480af065610bc3b087650e261ecc36286c91f7e1814137816f05b22f043fa875f04d212ca057c5710baa2e9412a8ae70c862942033c8030d523da400f8a1f0ff501960be815880af1aac0dc401f9006007c7ad40458d56260200fcf69085a015c00f803705d1007e7b48057003e0ba47b4813f085a2f4407587f710061384146810700ca037c500860b0f6e1ffc13d877f0ff21f4443a81010089007e7b4813f085a2f4407580570fee200c270851b0fea0a3403280df0f661d9400f406580ca) (ReplayFast.packedGroup 6 0x10b401b87f500f6137405487b30eca022c76c40a9885a00dc3fa8075047e000c046880300e62d8c01786a3198a09bc4a98ed8814f000c03a802f0ae215d42bb808d1006029c11f82b11eb5029e017857100f500be03a8003011a200c0178c911eb5021626e88cb128a183c0a44033885a01d4001803712c20e0c2e2875b048a01dc039808d10061b0c305863700661e24180813701460a6c04280d10766100477d40a38426082c0ec8d0e810b1ab47c388331a462092019c42d00ea000c4b085c500e632443ad847300ee023440187b31e6609bc575824503ba1aac185402f80ee01d403986c3085a000c0468803010a00cc24680dd005e1fd401b816f135614a421087eb08ca0be4500828d06e6343c04d80a30f663ccc356826f128e2cb47038d6d1eb1028e305807700ea01cc001808d100610b43c48301026e356411f86ad02f1026e305885d0eae22f2017c07300ee000c01980dd010a00bc3d987650ff2021e03987ef09ba01dc19b8087085e11fc3f0408b9dbe064c5b1402f89ba01d40398077000600cc06e8085198a037c017869a810f13740548a9c8067021403b807500e6021c11f808b1132215c449886b0066183c2e683370fea251426e87b30f121d942c6902f086900ce043808500ea01cc001842d006e05bc3f580330c161d5a045c00300e302345b74033802208fc046808b00661294038408b83ba06047b8815318c5021603a8073010a01ec2e8842d0f0e022c0aa81fa8117000c0468aeb010b01cc03a8077000602340428b7701ba3bca042c42d00ea08fc81d8bd3057a000a03bc0750006088403b848d136201ee07b800280ef000c046807504423bca038c11100e2028a03ac0750ff21f9c03b809b014e01cc03d87b30eca0bba03dc7f509ba29bc53f8cc50fd609bc08987ec80ef01dc04d8003014e01d4039842d006e05bc4d985d5145e1fac246873d0462021430585511fd101de053809b00ea01cc001808d1006153c2168077011605bc3f58f5b0ffe123403d840b0a521f9c77a84b906e60ddc3058cab0eae012c3e7408b80e61fbc053808b015311fc3e3408b8fea1374053809b00ea000c04680a90ffe022c54e840b16e902a626e8815153a206a045c42d0d861ffc0458a9d0f661f6c3b28a2a80ef029c04d807500e6000c0468803085a1b0c01b8edf16c640142f187f5009611fc39e88bf00ee4102053c003205a026e08d8002810b15e432a85651776187c5f38ded128501d6039809b0006123405d80dd00ea029c04281e8814f000c03a80f6813701d4043c305000501d6001808d010e174477980870bb601d43fa80730006153c21686c300f6102c06e84b90fce029c0fb87cf03ca012c4ee809a814f0e3c3d987351f121f1a043c0a7010d026e429886301362182053c9930005026e304847f1645021e001873d144e01d425c87e70fea1374001808d10061aac18787d505021a62042c5710ba2264c39e815080eb000c04688030d5610b401b85d1018501ce0018ce3000601360468f18805f09bc017402b807e1fd4009c7c7016a1fb2001c00300562afa001c085000601d4015801305da182c039804d085a021c01f87f50fee13846ae87b30eca404435987d51d62203a042c075010e013421685ce80eb000c026842d010e3b8c01587f709c217542ec85dd031a1fca039c087009a10b40398961135a176425440738006013421680871dc600ac3fb84e10d8601d42ea85d90fd201cc2ee407580060134216808702e600ac00987f709c201d406f87b70efe421452b87c680eb00fc3338579010a01d42de400380260b1c2e8800312c20e1c026842d010e3b8c0b9802b0fee138404d832b085e25bc3b287790f6626043ff8d4f20f1026e3618571085a3b8c27083070d8a1edc3bf90851302295c20f4003810e000c2168013034a1744026800f1dc605cc015803f0fea1fdc27081a101361d844b787650e261de43d984b30aa6331453780a707ee09bc3f583ff0596051204dc1a1085a13848088eb10ddd000e2c2804d085a021c77181730056004c01f87f50fee1f9c1259085050228bc00185dc810f004c55986c3002600ac0268bd1155e332401f87f50fee37ac59881070fd602c404387e902ce1fb2043c6c309c2182c50080df01e21ed4130809a809b2f2c0264085807e0b542de81571b12363a026c04d002602144cb87fe810b1fdc33f804d0056004c270842d19c21b9456586e71c6e29845ca8b1901de021c0e5860b14020212043c24906220c340cf8c9e810b09ec3f7407592ca3aea037ca7b0fdd013e2e8810701be297c042404d8056004c3fb84e1085a1b0c5e5804d15061ffc03a87f700262f2c0268a830ffe336403784e1009e1ed43db8a7d0efe2a6404286b7092a1fbc0b98a52810b17142e88084809b2f2c009804d0baa1adc517849504920092026cbcb00561fdc270842d0d861ffc02680758e0a069403a404d8fee1ffc5e5802b0026138421686c3009a2cc40e580758de205ec039c6b3015101363ff80fb0fd63dac2a484951bd629744b3860b020e280416f402b80261fdc015804d048601d416d82d10fd635943d283890c1628bc0394075802600ac02680750dca04fc1218b1916da16cc75440758056004c03a86710a4101d6015801300ea26e44af40738ffe1d5c03940858c1617d203ac6eb0025))) (q (q (ReplayFast.packedGroup 6 0x200c2f1812300de03bc1f0406f80160794141819b0b060c7448b80e480db002c0f28283106202740cd80910936052c043801500da160c10380a101c901b614b862902ee06a412681da80d70154400800b03ca0194141819b0ae201ac04b87730936177c170406b80aa20040f2800b00ca0a0c2b8809d012601ac17182b880d7002c0f28065050615c4779406580163c64366841916e1015e4008091044d015678c8055001602042e8816b0ae22a5a02ac0550fea002c02b8065048204f451787a902a620c405581170fee280403787fe80cb200c02a80650d8601ac7ad800b0baa048c0f28419090e01442ea800b13220b6416b821d0182009a035c05500ae1fd400582fb01ba1fbc5b88419015602243fb8a7b0ffd0196005823f1712263c143405580aa01343fc800b092e17444e8808102d6025202bc00b0c0a1014305405590063d6c2c2800b03ca106454b805700aa1ffa02bcc55092e079c1bc8ce7205a245c1e88d4280ab125c20c83f51006161433f80cf07f62d4400782fd1e1d00e6174880080430b6c010400b801600d601788008043265c036400b8fe2002c01080e50042002c361809302de079401a803905b61b9471480ad163100e602a8802806b05bc5a340218016015c010803500c900860b7800b0116015c01083190d86024c04d8159007201ac7d182430b9d01ae3618093012205bc3fa82db00d6200a01cc16f0072026e16b809a8073008417a800f00161b0c0498ee30c8605bc045805703361fd40ac8039056a0b6416d8adf004e200c29383e70dbe0e7c3e0832b0eca094c47487f08073079401c822e811710ac60d403982de026c01082f5001e015c005809103ca09fc053837b04ce17dc48586a70072086c1a08e291f09015e010831902de002c3618093013a066c3fa807b1006149c045838b0d562bd4448885700ae21f2045c6c3012605bc04887f50db601ae29386ab00472264448889310fa0644518886a8043002c01087f3004633845b7402385b62dba010c0210afe160435080910632178c3618093033605bc709814309a6404c011806b00161b0c049816f013a066c16d821f1006149c35d86ab140a215c102887c80d7050c361809302de008435085810afe066c18c80911c26404c011800b03ca029c2fb80658dca3bca011c14303ca3b8406b88f515c6143412b825b126608bc2ff809b02b100860b7800b03ca1a9c21580210286008c01ac2db1de5008e0f2822f197a056447a817d1a0500860b7800b0856024418c85e30d86024c01c8321063600d401082430d6a39946fd839d0286008c05f403582de002c21580390632024416c8e131bf500860b781e5014e01947d1400b80160c64078400b80d604c401a806b092204c43618093033602440b7800b01162a5c60c857f035a2cb41078369015e008416c80b91b8502be3618093004e36fc2a5408b812202d446f817f018e3a840ef809b01b219f2005c629121a053400586a111be108c0bf808b15f23a84633822506d211ac05781bc8017243447a81e5152e30642bf85f1001609aa035c0f101e601aa078c0f1006b00d478c40f182de03c2035c19b00922a5c3618093013a020c0b781e5123230642bf8b2d0da62e6c14c893300d63b8412b825b045e332c2ff40f38336012454b86c3012602440b781e501e6062c0e488d90be231c2079c1430d86024c04e808302de03cc078cb3101e2200a079c0910d86024c04e819b02de036431740f180aa1fc2077c19b00922a5c60c857f165a3ed410740d9828600d202ac42d00aa04c47ad4057901e06446464055885a000c40080550122041c04e819b01261fd463c8057027e07c43ff80d9127e000c40080910fea1ffc0498371000620040488093085a085c11e40d984061f6a02bc00310020244049805680ab07940cd80910ae21744353805500922e8406c40e780121074141831d088a0c2422540e59de600d6048803481bb171410886b681a7364c6bc85830505021e56d808681a307741158d7f1a650326225815d06a6167477e40c78b02360a062cd1313722b0a061c1f31d6503061ba80c0816b237c0bf80f28163142406240af87e63e142a540ad81ea0b12039c2d1045a03e40394087906204e40434085906204e404240a9855209b2053c26504da0a64003409b83ca06fc0e1810f04ca0aa4117408b83d63f52043c831088a111c1a68f0a810b20c4144407b8af2047a03bc3dd026501d63618093012207bc24d835101d20a8c22240738aae27ca028c18f088e11241ec851101ae2482019c17f15f212f4093402f8fe2000e039800300ea01dc0178033094a091c35e80a700a215e42f14051800602344018077020601d40198247005e1a8c216860b00f6021401b857d0af601442f94085800600cc2528075048e1af42e2807300ee03743ff808d10061fd426e80851c4a35141c0841480f7000c046807700e600cc06e8b748067000c04680a7013612345ba8073005e01ec04387f5085a05bc3f58579014e022c03b860b006602a204dc073005e01ec04387f5085a05bc3f58579014e022c03b860b00ea26b404d80a981521e242c3833710ee1d5c42940a98f66357c3f64087814e1fe4053802f00f615e430589450f661d94043408b80ee029c0398a0080f7029c03b80731402000c0468803014e01cc5b18edf08fe) (ReplayFast.packedGroup 6 0xb240234043800a177c0f6403d8042004c008803501220132009c013093626c475a80130832010c01e80130086004481340438936177c203403d8042004c24d803d1a1e2bdc1b280bd12b500f6009849b08322cfc04280211992009c59d836108920b04021825d078e00fc01e807e808700147168ce880270b0400980110dc1004e00280210022121c5d689b1005e178c01880128043091c5fd803506320a74008c04f14ba004402780430122041c18c802101060162021c04f0022010c2e8857102aa2f44036878702e1008620c848717a2282c04c802102520dcc7ae40438022024402187fe80b303fc0084043809e297402c804f00220244028802717a2418c043803b0fea01c44018067159607243f482b504de29c44e780890fde00ec3fa80050fd6010c3ed89fb0fbd02263e9823710d101be037872f003501c602780510db601c2043c0590107013c14687f500a237ac038c2590fe101be500816d0be90166027805f17a21064243898f13621584010404f80de1fca01cc5eb02c217a2008c06f0fe601c401380870ba2004404181d500720bdc033403980e201640438083047e20040018051007226c44c781cd11120a3402740839ed201c400888010006009c04180a50fe1021e251905d199201fc041c03f00271fd4400805119921fa400280130fd501a64008003004e00143f58f8d00d101fe400800300a200143f588030d6e2eb40e688550e061f4a038cbd11002000c03782fb10f901be0378035089e01bc0138083012201c42e885710d6e12a403f8e7280e302443ff80710bb2128c7394071889e01bc01380831dc601c43fa805103c61fc426a801b0ef61d942178ad50ff1020e22781d701221ffc147806f00e21fd402887f100fb1fbc03bc3fd173a1fe2038c03f16dd01be02f844f0d661fa41ae88311516017c227828680bf2e2402f406d8ba215c415180e90d4e03246878201069627f202cc059100100962ea802480d700bc013823109720b8c04185e30559015602a8027010603ac03587f680ab00bc02a406b80a61fb401380830fce00fc3fa80050fd609c43f884d50031019626a81ab17b901564c78bad0476178a029c011004e0754017804d847e263c35d84a3038a034422b8bbe805f01340488801005e121c05d404d8122200400187f10ff601344c74051804e1fda026c04d047e2b42026c98f157e41bc1e6832b0ff21fec0488801000a3e7447190250c4e1ff2013c09300061fc401383790099009e0388027011a200c78d84970fe6106402685d10ae207840ba4027804e033c15e402781020234026802716e1011600280768067024401a400b805e024a002c00b000a2afa013c37917a2033a010c487083200542248357062e062200dc5530aaa0ff42a1400b80162cc40028eb48033281c5ee4015890e2292005c8031e3600160f2800b000a00fc20d801b1006005459d837718363d0c0878027133a2ba200ac0050016079401d8021047e09041218019031e00546378e411ee90056002803b03ca002c20d86a7002a00cc0108241048608fc00c818f019600fc13f822f025e3d0c2bd8ef28033008411f8005007620040198015048609040f2800b08361a9c01f880300360ad416b802700a202dc6068195019605cc022844701ce329c1e086b51e860cac1ab8595147e00641e9892920de1efc08e40458836134c27980df1a861edc224877f08de0112028c03f100607e47ad4033800a00fc00581e508361a9c2b88015004208ec7794015804239941218241047e001401d81e50016106c353849b024a005410380330aee15c461b85df1e86063c15782d703f100ce002803f001600cc20d86cd1e3100ce010823f0486002c24d80050836049400a82071cca0794353801b0b063d0c2ec8c6f05ae087c0138ee1190a110c6d440218016263c0028007807e2dc2002c05505b6002c0f28033000a001c3728e2915b6051c1f980ad052e0d6c013400780160014418803300aa0b6c10a808d03ca097401080e300ca318c4d0800704da06ec0ac891903a1008616d81e518ce26fc06b8007045e06ec0ac891903050016019805500420b6c10a808d00160794058825d00a201ac0298065137e083406b800480cb038c159405380aa0b6c0f28c6300da2682028caf90b0205fc4a8403380aa0b6c10a81e500ca01bc02882a715f20dec0bf88ff01aa3b4c4d0900b00650146005805503ca01bc59d806505b6085404688310506014c48c89dd204e063c0288aa30896126c0858d4302b212f4149406f80aa0b6c046800b03ca01bc141807d010e2cb418e8d20810f20c40438fad04fe0c74755408784da31bc0e88add05a901f602a800b03ca0a0c418806505b6085404689a10452090c0c78aa308960c7471486e5039e2c62037c05500420b6c0f2806b00de08bc0a78aff1b860354106800480df0154032802105b6085400581e500da365c6318243031e01bc551807c80df403407c8e7480db04ac0548afe80d7015404682db00160794573857d02a61b346cd8e5311ce38a2032c2db011a002c3728e2901b2051c17986711632239c5738b0280a720c424f805280ab2dc402a880100160794032828300da15ec03582eb1062024c2438b2d129a11a45818c1c80db0154400800b00da121c0a380e480db0154400809300ca01ac036800b0122)) (q (ReplayFast.packedGroup 6 0x14000800d0012003c401801501661fd400b87050ffe1ab43f482411aca1fdc3f8851b06fe1354529877b0eca263406d8814802f002400a8001000a00341bf81a50166003c29387f500222dbc0114015800a00d2007c00900022acc75a800900020904559800e802300cc002c005000200242ea873d0fd200442e94005800a1ffa007c00f001100160028014801f1cf416880c50dca16cc0394005893e125c237800f001a0dfc5008011001200143f587e70ff21fdc0b987c707fa005c0598b810fea041c3fe8607020a28d43cc87a10f221dfc5218038802f004400287eb10022dc44bb8c34802b00443f9800912d239ca008c0010012121c4b487e915660862007c009000217445d6873d1d6900060e3800f0fe2002400c880300022e04167801a80031fd4008880109ae00542a78173001a0dfc004801910062dec00980050fd6006c00e8001209e0ff43578016803b0024166873c803700544144019802a0f8200bcc35101d00063fa801109ae003400287eb102e225446280010ef2326a00ac009090e25a43f480110a9e0864243800d06fe00245bd8a0912d22eb448b87e9057e171415586b109a6030c13180bb1186200446281071c4d00463fb8011001e1fc2008c08d1006005c004400f8006024c3fb80031002003c006847b0fea13540048091012610b4008801514121c1416781c90fd209bc3588b2b102e012c11a8bdc802b000c4008009012200341bf9077105100460018801085a00240078199059e2afa007c7f509aa00240018093001a200c28d800f04ea1c141f0400f8006027a006c7ef001a003c3f4800904821ae44b485d909220072007c00f0bb22af2007c9890ba500367b4800d1de600241208e60801b2f4478c40098012003c75a400980561fec0108015092a1ffc00c8967003600845008deb007e1fd4004801b004200340288027000a0b4c0084015801a003c3f38009000a1fa402887eb0fda0adc34b80290e8d00263f6800f0fd21ac43fd82c3004a006c002800f0fd200843f582710466007c3fd8a010ff200540fa804100110056028801b001e1fa4010873714fa1ab44018deb020e1ff430385f480131064243801b001e003400280cb002a11241ab80091b620a0a015c00f15a1006e00787e917a22af200ccf69001f006478c802b001e10b400c80370006200400d8021001a009c0028b930c4e0b4a015c019003600343fd806b0d5201544014019801a1f9c00d813f0f8e00143f5801b001a003c2168131009204fc25c805120c6000c400804b003200ac03287f480570a9401d40198056006c006800f085a04c40248003100200643fa803b0af20ddc32c8373069201e44c14019801e006c09f842d02620062015c01b027e003c2168131000620042e881690fea00343f3801980a2135400684b9000a1fac3f6842d20c609c400c400f8fe2006c007802b0776018a015c02b0ff5003e01587fb1006006c0068051000a1fac09f800f10021f9c000874504721fb2007c01b004204fc00782fd090e0034016802f020e1f9c02888030fea146c3f6880300a200143f582390f8a2882017c419090e15e448c817506e603341118468805b0034002803b03fa2f140188c44805700842d486a9100600ac3ff800d0fe200b425c801b092200fc3fa85a90042003401380050fd6106414a802d12be003c0f7802f1002015c15086271c6e04542698509040e1e5c069844906561fe44bd85870f0a1e3c3fe402f801a014400287eb09ae1fe42e3860f1a8a0cac224804105c900b600d8027024604ec1c8898a8057006c006806b00a9007e01087fe80371b8400d87f1003e00ac5b880210ffe014401f87f503ae01f43f9402b803e006c01384a90042003402880050fd600ac01f87f509aa1ffc4b387f300ee104a015c00d004e00140ad401f803e001c3fa401f80360144527801b0fe20e2c00d80271dc600143f58025001a12e400f87d510ae012c1388bdc803f1fb402881e3003d00a639a8a76804b00343f3401b8dc22dc417d8b890036174401380050712014400985c5004200340138005004a046426987f303c600a2012c021020e00143f5800d004e20043ff8f1d05bd004e3f984770025006e006812302d60084002807b0d6e11bc00d81870ace19c44af8e37004a045426980298042041c028806f0ffd00962b880291749006e010803f0fea00340288027000a1fac40087ff02e6135c00d877900021f9a010c0911002000c3f88021005617544d38bad004900ae0138803004202444008003001a00143f586ad0fd200ac406885516f2000415d813f0e8a1832015c803004217545d68f5a804300cc4d3802f0dc10036006802d14ba4132008c10710023c740018a7b10d1003600887fb15a2003400886af00a61fca009c4790fa1003601085df09460084664800d011e024401f89a700d100360078021002600440158075001a2e4c022402b99921fa402880050fd62004015808100190086010802d80221fea010c011004210b4001880101222b4411f81dd01a200b46bf804d03a5008656890450fe1004e0088abf002600cc01e823f0022004c0108027009e010c35d86270951010e01b87f500a2200c0238042809f004c18c8034808f1354829404380a200dc3fa88030a36414c3548b60807b00440098037004200d401e8043006e) (q (ReplayFast.packedGroup 3 0x15e4000805f00220822003c0150002000c002805f002200341bf80510026002c08380070fea003c500801710023c7426b8284802f00040018009028203b43dd40158002001400485d112c1001e0038011801200041e58002801f000c0048001079600240008003028205ca005c0090002091451780058ff60024001800107964132001c0330012000401a829f0166000c00580e08007000c01a80090002091402d40038012000412287f1000620040488961053e001405185990f750016005800d06fe002400087f1000620044d684a90122001450481b6800b000400580090fe2000c400805d1ed10006002800b0022) (ReplayFast.packedGroup 1 0x9001a0dfc000800300160014003800f100640c403081b0801f3c6c0018007000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1835613 : (runProg 6 (evenMask 217) (s1835613,get4 s1835613 0) p1835613).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h58 h59 h60 h61 h64 h84 h122 h123 h125 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3905 u20 20) u84 84)
  have u66 := (R (R Z3906 u20 20) u84 84)
  have u3 := (R (R Z3945 u20 20) u84 84)
  have u67 := (R (R Z3946 u20 20) u84 84)
  have u8 := (R (R Z3981 u20 20) u84 84)
  have u72 := (R (R Z3982 u20 20) u84 84)
  have u124 := (R (R (R Z4045 u20 20) u60 60) u84 84)
  have good : Claims4 f s1835613 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4046 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1303,Z2039,(R Z2751 u125 125)⟩,⟨⟨(R Z525 u67 67),Z4115,(R Z525 u67 67),(R Z525 u67 67)⟩,Z1494,Z2241,Z2863⟩,⟨Z746,Z1621,Z2368,Z3352⟩,⟨(R Z1051 u69 69),Z1810,(R u121 Z2532 121),Z3763⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4063,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1360,(R u121 Z2102 121),Z2784⟩,⟨⟨Z577,Z4133,Z577,Z577⟩,Z1522,(R u124 Z2266 124),(R u121 Z2942 121)⟩,⟨(R u1 Z798 1),(R u65 Z1681 65),Z2389,Z3446⟩,⟨(R u70 Z1099 70),Z1849,(R Z2589 u122 122),Z3831⟩⟩,⟨⟨⟨Z421,Z4080,Z421,Z421⟩,(R u124 Z1408 124),Z2158,Z2805⟩,⟨⟨(R Z627 u69 69),Z4152,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1549,Z2313,(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩,⟨Z878,Z1720,Z2422,Z3596⟩,⟨(R u71 Z1153 71),(R Z1901 u69 69),(R Z2645 u123 123),Z3883⟩⟩,⟨⟨⟨Z466,Z4097,Z466,Z466⟩,Z1468,Z2211,Z2839⟩,⟨(R u70 Z677 70),Z1578,Z2341,Z3257⟩,⟨Z1013,Z1754,Z2470,Z3707⟩,⟨(R u121 Z1251 121),(R u71 Z1988 71),(R u124 Z2690 124),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4050,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1312,Z2048,Z2755⟩,⟨⟨Z553,Z4119,Z553,Z553⟩,Z1508,Z2253,(R Z2885 u64 64)⟩,⟨Z758,Z1634,Z2374,Z3376⟩,⟨(R u6 Z1060 6),Z1828,(R (R Z2563 u49 49) u58 58),Z3778⟩⟩,⟨⟨⟨Z368,Z4067,Z368,Z368⟩,(R Z1371 u123 123),(R u121 Z2109 121),Z2788⟩,⟨⟨Z590,Z4138,Z590,Z590⟩,Z1528,Z2271,(R u59 (R u57 Z3010 57) 59)⟩,⟨(R u65 Z828 65),Z1687,Z2409,Z3517⟩,⟨Z1105,Z1860,Z2594,Z3866⟩⟩,⟨⟨⟨Z434,Z4084,Z434,Z434⟩,(R u124 Z1420 124),(R Z2167 u122 122),Z2810⟩,⟨⟨(R u6 Z638 6),Z4157,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1563,(R Z2323 u125 125),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R (R Z894 u66 66) u84 84),Z1725,Z2430,Z3617⟩,⟨Z1163,(R u6 Z1925 6),Z2650,Z4016⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4102,(R Z472 u66 66),(R Z472 u66 66)⟩,(R Z1478 u125 125),(R Z2220 u123 123),Z2844⟩,⟨(R u71 Z714 71),Z1583,Z2346,(R (R Z3262 u123 123) u128 128)⟩,⟨(R Z1025 u5 5),Z1777,(R Z2484 u128 128),Z3713⟩,⟨(R u121 Z1258 121),(R u71 Z1997 71),(R (R Z2721 u49 49) u61 61),(R (R Z4033 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),Z4054,(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84)⟩,(R Z1320 u122 122),(R Z2060 u72 72),Z2767⟩,⟨⟨Z563,Z4124,Z563,Z563⟩,Z1512,(R u124 Z2257 124),Z2897⟩,⟨Z772,(R Z1638 u128 128),Z2379,Z3384⟩,⟨(R u6 Z1076 6),Z1835,Z2570,Z3803⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4071,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1375,(R (R Z2140 u41 41) u58 58),Z2794⟩,⟨⟨Z610,Z4142,Z610,Z610⟩,Z1532,(R (R Z2297 u41 41) u61 61),(R u59 (R u57 Z3014 57) 59)⟩,⟨(R u65 Z835 65),Z1701,Z2413,Z3563⟩,⟨(R u7 Z1124 7),(R Z1875 u5 5),Z2626,Z3875⟩⟩,⟨⟨⟨Z450,Z4089,Z450,Z450⟩,(R (R Z1451 u25 25) u61 61),(R Z2192 u41 41),Z2817⟩,⟨⟨(R u70 Z661 70),Z4163,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1567,(R Z2328 u125 125),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨Z937,Z1733,Z2444,Z3632⟩,⟨Z1193,(R u70 Z1941 70),(R u124 Z2675 124),Z4020⟩⟩,⟨⟨⟨Z506,Z4106,Z506,Z506⟩,Z1482,Z2224,Z2849⟩,⟨(R u71 Z723 71),Z1587,Z2359,Z3320⟩,⟨Z1034,Z1784,(R u121 Z2516 121),Z3735⟩,⟨Z1269,(R u71 Z2003 71),Z2733,(R (R Z4037 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4058,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1350,(R u121 Z2093 121),Z2780⟩,⟨⟨Z569,Z4128,Z569,Z569⟩,Z1517,Z2262,Z2908⟩,⟨(R Z787 u72 72),(R u65 Z1673 65),Z2384,Z3434⟩,⟨(R u70 Z1091 70),Z1841,Z2580,Z3827⟩⟩,⟨⟨⟨(R u65 Z409 65),Z4076,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1387,Z2145,Z2801⟩,⟨⟨Z618,Z4147,Z618,Z618⟩,Z1537,Z2304,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨Z854,Z1710,Z2418,Z3569⟩,⟨(R u71 Z1146 71),Z1889,Z2639,Z3879⟩⟩,⟨⟨⟨Z457,Z4093,Z457,Z457⟩,Z1460,Z2201,Z2835⟩,⟨(R u70 Z670 70),Z1572,Z2333,(R (R Z3209 u122 122) u125 125)⟩,⟨(R (R Z947 u67 67) u84 84),(R Z1743 u66 66),(R Z2460 u64 64),Z3654⟩,⟨(R (R Z1212 u72 72) u84 84),(R u70 Z1949 70),(R u124 Z2681 124),Z4024⟩⟩,⟨⟨⟨Z519,Z4111,Z519,Z519⟩,Z1488,Z2230,Z2855⟩,⟨(R u71 Z730 71),Z1615,Z2363,Z3335⟩,⟨Z1041,(R Z1795 u67 67),(R u121 Z2525 121),Z3759⟩,⟨(R (R Z1294 u25 25) u58 58),Z2019,Z2745,(R (R Z4041 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z4047 u20 20) u84 84),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1306,Z2042,(R Z2752 u125 125)⟩,⟨⟨(R Z526 u67 67),Z4116,(R Z526 u67 67),(R Z526 u67 67)⟩,Z1496,Z2250,(R Z2880 u64 64)⟩,⟨Z749,Z1624,Z2369,Z3372⟩,⟨(R Z1053 u69 69),Z1820,Z2537,Z3764⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4064,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1362,(R u121 Z2104 121),Z2785⟩,⟨⟨Z578,Z4134,Z578,Z578⟩,Z1523,Z2267,(R u121 Z2943 121)⟩,⟨(R u65 Z821 65),(R u65 Z1682 65),Z2390,Z3456⟩,⟨(R u70 Z1100 70),Z1850,(R Z2591 u122 122),Z3832⟩⟩,⟨⟨⟨Z425,Z4081,Z425,Z425⟩,(R u124 Z1411 124),Z2161,Z2806⟩,⟨⟨(R Z628 u69 69),Z4153,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1550,Z2315,Z3158⟩,⟨Z880,Z1721,Z2424,Z3613⟩,⟨(R u71 Z1155 71),(R Z1902 u69 69),(R Z2646 u123 123),Z3885⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4098,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1471,Z2214,Z2840⟩,⟨(R u70 Z679 70),Z1579,Z2342,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨Z1015,Z1773,Z2472,Z3708⟩,⟨(R u121 Z1252 121),(R u71 Z1991 71),(R Z2696 u84 84),Z4030⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4051,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R Z1317 u122 122),Z2051,Z2758⟩,⟨⟨Z557,Z4121,Z557,Z557⟩,Z1509,Z2254,Z2886⟩,⟨(R Z760 u8 8),(R Z1635 u128 128),Z2376,Z3378⟩,⟨(R u6 Z1063 6),Z1830,(R (R Z2565 u49 49) u58 58),Z3780⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4068,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1372 u123 123),Z2112,Z2790⟩,⟨⟨Z599,Z4139,Z599,Z599⟩,Z1529,Z2276,(R u59 (R u57 Z3011 57) 59)⟩,⟨(R u65 Z830 65),Z1693,Z2410,Z3519⟩,⟨Z1110,Z1866,Z2621,Z3868⟩⟩,⟨⟨⟨Z437,Z4085,Z437,Z437⟩,(R Z1422 u84 84),(R Z2168 u122 122),Z2811⟩,⟨⟨(R u6 Z641 6),Z4158,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1564,(R Z2325 u125 125),(R (R Z3183 u58 58) u61 61)⟩,⟨(R (R Z895 u66 66) u84 84),Z1727,Z2432,Z3618⟩,⟨Z1172,(R u70 Z1935 70),Z2653,Z4017⟩⟩,⟨⟨⟨(R Z473 u66 66),Z4103,(R Z473 u66 66),(R Z473 u66 66)⟩,(R Z1479 u125 125),(R Z2221 u123 123),Z2845⟩,⟨(R u71 Z717 71),Z1584,Z2356,(R (R Z3263 u123 123) u125 125)⟩,⟨(R Z1027 u5 5),Z1778,(R Z2485 u128 128),Z3715⟩,⟨(R u121 Z1260 121),(R u71 Z1999 71),(R (R Z2722 u49 49) u61 61),(R (R Z4034 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4055,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R Z1321 u122 122),(R Z2061 u72 72),Z2768⟩,⟨⟨Z565,Z4125,Z565,Z565⟩,Z1513,Z2258,Z2904⟩,⟨Z775,(R Z1639 u128 128),Z2381,Z3386⟩,⟨(R u6 Z1077 6),Z1836,Z2571,Z3806⟩⟩,⟨⟨⟨(R u65 Z403 65),Z4072,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1376,(R (R Z2141 u41 41) u58 58),Z2796⟩,⟨⟨Z612,Z4143,Z612,Z612⟩,Z1533,(R (R Z2299 u41 41) u61 61),(R u59 (R u57 Z3015 57) 59)⟩,⟨(R u65 Z837 65),Z1704,Z2414,Z3564⟩,⟨(R u71 Z1139 71),Z1880,Z2627,Z3876⟩⟩,⟨⟨⟨Z451,Z4090,Z451,Z451⟩,(R (R Z1453 u25 25) u61 61),Z2197,Z2818⟩,⟨⟨(R u70 Z664 70),Z4164,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1569,Z2329,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨Z939,Z1736,(R Z2456 u64 64),Z3635⟩,⟨Z1198,(R u70 Z1944 70),Z2676,Z4021⟩⟩,⟨⟨⟨Z507,Z4107,Z507,Z507⟩,Z1483,Z2225,Z2850⟩,⟨(R u71 Z726 71),(R Z1609 u64 64),Z2360,Z3321⟩,⟨Z1035,Z1786,(R u121 Z2519 121),Z3739⟩,⟨(R (R Z1291 u25 25) u58 58),(R u71 Z2004 71),Z2736,(R (R Z4038 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4059,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1351,(R u121 Z2096 121),Z2781⟩,⟨⟨Z570,Z4130,Z570,Z570⟩,Z1518,(R u124 Z2263 124),(R Z2909 u128 128)⟩,⟨(R Z789 u72 72),(R u65 Z1675 65),Z2385,Z3441⟩,⟨(R u70 Z1093 70),Z1846,Z2583,Z3828⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4077,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1402,Z2150,Z2802⟩,⟨⟨Z619,Z4148,Z619,Z619⟩,Z1538,Z2306,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨Z863,(R Z1715 u2 2),Z2419,Z3570⟩,⟨(R u71 Z1148 71),Z1892,(R Z2641 u123 123),Z3880⟩⟩,⟨⟨⟨Z459,Z4094,Z459,Z459⟩,Z1462,Z2203,Z2836⟩,⟨(R u70 Z673 70),Z1573,Z2334,Z3211⟩,⟨(R (R Z949 u67 67) u84 84),(R Z1744 u66 66),(R Z2461 u64 64),Z3656⟩,⟨(R (R Z1214 u72 72) u84 84),(R u70 Z1950 70),(R u124 Z2684 124),Z4025⟩⟩,⟨⟨⟨(R Z521 u67 67),Z4112,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1490,Z2234,Z2856⟩,⟨(R u71 Z732 71),Z1616,Z2365,Z3337⟩,⟨Z1043,(R Z1796 u67 67),(R u121 Z2528 121),Z3760⟩,⟨(R Z1295 u58 58),Z2025,(R Z2747 u125 125),(R (R Z4042 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4048,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1307,Z2043,Z2753⟩,⟨⟨Z527,Z4117,Z527,Z527⟩,Z1499,Z2251,(R Z2881 u64 64)⟩,⟨Z752,Z1625,Z2371,Z3373⟩,⟨(R Z1054 u69 69),Z1826,Z2541,Z3775⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4065,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1365,(R u121 Z2106 121),Z2786⟩,⟨⟨Z579,Z4135,Z579,Z579⟩,Z1525,(R u124 Z2268 124),(R u121 Z2944 121)⟩,⟨(R u65 Z824 65),(R u65 Z1684 65),Z2392,Z3472⟩,⟨(R u70 Z1102 70),Z1851,(R Z2592 u122 122),Z3854⟩⟩,⟨⟨⟨Z428,Z4082,Z428,Z428⟩,(R u124 Z1414 124),(R Z2164 u122 122),Z2807⟩,⟨⟨(R Z631 u69 69),Z4154,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1561,Z2317,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨Z889,Z1722,Z2425,Z3615⟩,⟨(R u71 Z1156 71),(R u6 Z1918 6),Z2647,Z3886⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4100,(R Z469 u66 66),(R Z469 u66 66)⟩,(R Z1476 u125 125),(R Z2217 u123 123),Z2841⟩,⟨Z682,Z1581,Z2343,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨Z1019,Z1774,(R Z2482 u128 128),Z3710⟩,⟨(R u121 Z1255 121),(R u71 Z1993 71),Z2700,Z4031⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20),Z4052,(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20),(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20)⟩,(R Z1318 u122 122),Z2054,Z2759⟩,⟨⟨Z559,Z4122,Z559,Z559⟩,Z1510,(R u124 Z2255 124),Z2889⟩,⟨Z766,(R Z1636 u128 128),Z2377,Z3380⟩,⟨(R u6 Z1067 6),Z1831,(R Z2567 u58 58),Z3782⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4069,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1373 u123 123),Z2117,Z2792⟩,⟨⟨(R Z601 u5 5),Z4140,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1530,Z2280,(R u59 (R u57 Z3012 57) 59)⟩,⟨(R u65 Z832 65),Z1695,Z2411,Z3524⟩,⟨(R u7 Z1113 7),Z1869,Z2623,Z3873⟩⟩,⟨⟨⟨Z440,Z4086,Z440,Z440⟩,Z1428,(R Z2169 u122 122),Z2813⟩,⟨⟨(R u6 Z642 6),Z4160,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1565,(R Z2326 u125 125),(R (R Z3184 u58 58) u64 64)⟩,⟨(R (R Z897 u66 66) u84 84),Z1730,Z2433,Z3619⟩,⟨(R (R Z1184 u8 8) u20 20),(R u70 Z1938 70),Z2659,Z4018⟩⟩,⟨⟨⟨Z503,Z4104,Z503,Z503⟩,(R Z1480 u125 125),(R Z2222 u123 123),Z2846⟩,⟨(R u71 Z720 71),Z1585,Z2357,Z3317⟩,⟨Z1031,Z1780,(R Z2486 u128 128),Z3719⟩,⟨(R u121 Z1261 121),(R u71 Z2000 71),Z2729,(R (R Z4035 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4056,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1322,(R Z2062 u72 72),Z2771⟩,⟨⟨Z566,Z4126,Z566,Z566⟩,Z1514,(R u124 Z2259 124),(R Z2906 u128 128)⟩,⟨Z784,(R u1 Z1647 1),Z2382,Z3415⟩,⟨(R u70 Z1086 70),Z1837,Z2573,Z3817⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4073,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1378,(R (R Z2142 u41 41) u58 58),Z2797⟩,⟨⟨Z613,Z4145,Z613,Z613⟩,Z1534,(R (R Z2302 u41 41) u61 61),(R u124 Z3098 124)⟩,⟨Z840,Z1705,Z2415,Z3566⟩,⟨(R u71 Z1142 71),Z1883,Z2630,Z3877⟩⟩,⟨⟨⟨Z453,Z4091,Z453,Z453⟩,Z1455,Z2198,Z2833⟩,⟨⟨(R u70 Z667 70),Z4167,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1570,Z2330,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨Z942,(R Z1741 u66 66),(R Z2458 u64 64),Z3641⟩,⟨Z1204,(R u70 Z1946 70),(R u124 Z2678 124),Z4022⟩⟩,⟨⟨⟨Z510,Z4108,Z510,Z510⟩,Z1484,Z2227,Z2853⟩,⟨(R u71 Z727 71),(R Z1610 u64 64),Z2361,Z3327⟩,⟨Z1037,Z1789,(R u121 Z2522 121),Z3756⟩,⟨(R (R Z1292 u25 25) u58 58),Z2005,Z2738,(R (R Z4039 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u7 Z295 7),Z4061,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1353,(R u121 Z2098 121),Z2782⟩,⟨⟨Z574,Z4131,Z574,Z574⟩,Z1519,Z2264,(R Z2910 u128 128)⟩,⟨(R Z791 u72 72),(R u65 Z1676 65),Z2386,Z3443⟩,⟨(R u70 Z1095 70),Z1847,Z2586,Z3829⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4078,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1404,Z2154,Z2803⟩,⟨⟨Z622,Z4149,Z622,Z622⟩,Z1541,Z2309,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨(R (R Z868 u2 2) u20 20),(R Z1716 u2 2),Z2420,Z3589⟩,⟨(R u71 Z1150 71),Z1895,(R Z2642 u123 123),Z3881⟩⟩,⟨⟨⟨Z460,Z4095,Z460,Z460⟩,Z1465,Z2207,Z2837⟩,⟨(R u70 Z674 70),Z1575,Z2335,(R u59 Z3230 59)⟩,⟨Z1004,(R Z1745 u66 66),Z2466,Z3661⟩,⟨(R u121 Z1246 121),(R u70 Z1951 70),Z2685,Z4026⟩⟩,⟨⟨⟨(R Z522 u67 67),Z4113,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1491,Z2236,Z2857⟩,⟨Z735,Z1618,Z2366,Z3339⟩,⟨Z1045,(R Z1798 u67 67),(R u121 Z2529 121),Z3761⟩,⟨Z1297,Z2028,(R Z2748 u125 125),(R (R Z4043 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4049,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1309,Z2045,Z2754⟩,⟨⟨Z528,Z4118,Z528,Z528⟩,Z1500,(R u124 Z2252 124),(R Z2883 u64 64)⟩,⟨Z755,Z1630,Z2372,Z3375⟩,⟨Z1057,Z1827,(R (R Z2562 u49 49) u58 58),Z3776⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4066,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R Z1370 u123 123),(R u121 Z2107 121),Z2787⟩,⟨⟨Z580,Z4136,Z580,Z580⟩,Z1526,(R u124 Z2269 124),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨(R u65 Z826 65),(R u65 Z1685 65),Z2394,Z3495⟩,⟨(R u70 Z1103 70),Z1852,(R Z2593 u122 122),Z3861⟩⟩,⟨⟨⟨Z431,Z4083,Z431,Z431⟩,(R u124 Z1417 124),(R Z2166 u122 122),Z2808⟩,⟨⟨Z633,Z4156,Z633,Z633⟩,Z1562,Z2320,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R (R Z892 u66 66) u84 84),Z1724,Z2427,Z3616⟩,⟨Z1158,(R u6 Z1923 6),Z2648,(R (R Z4015 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z471 u66 66),Z4101,(R Z471 u66 66),(R Z471 u66 66)⟩,(R Z1477 u125 125),(R Z2219 u123 123),Z2843⟩,⟨(R u7 Z688 7),Z1582,Z2345,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨Z1022,Z1775,Z2483,Z3712⟩,⟨(R u121 Z1257 121),(R u71 Z1994 71),Z2704,(R (R Z4032 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),Z4053,(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84)⟩,(R Z1319 u122 122),(R Z2059 u72 72),Z2764⟩,⟨⟨Z561,Z4123,Z561,Z561⟩,Z1511,Z2256,Z2891⟩,⟨Z769,(R Z1637 u128 128),Z2378,Z3382⟩,⟨(R u6 Z1069 6),Z1833,Z2568,Z3801⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4070,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1374 u123 123),(R (R Z2138 u41 41) u58 58),Z2793⟩,⟨⟨(R Z602 u5 5),Z4141,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1531,Z2285,(R u59 (R u57 Z3013 57) 59)⟩,⟨(R u65 Z834 65),Z1696,Z2412,Z3546⟩,⟨(R u7 Z1120 7),(R Z1874 u5 5),Z2624,Z3874⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4088,(R Z443 u2 2),(R Z443 u2 2)⟩,(R (R Z1450 u25 25) u61 61),Z2170,Z2815⟩,⟨⟨Z656,Z4161,Z656,Z656⟩,Z1566,(R Z2327 u125 125),Z3204⟩,⟨Z935,Z1731,Z2435,Z3620⟩,⟨Z1191,(R u70 Z1940 70),Z2674,Z4019⟩⟩,⟨⟨⟨Z504,Z4105,Z504,Z504⟩,Z1481,Z2223,Z2847⟩,⟨(R u71 Z721 71),Z1586,Z2358,Z3319⟩,⟨Z1032,Z1783,(R Z2487 u128 128),Z3733⟩,⟨Z1263,(R u71 Z2002 71),Z2730,(R (R Z4036 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4057,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1349,(R Z2063 u72 72),Z2776⟩,⟨⟨Z567,Z4127,Z567,Z567⟩,Z1516,(R u124 Z2261 124),(R Z2907 u128 128)⟩,⟨(R Z786 u72 72),(R u65 Z1670 65),Z2383,Z3417⟩,⟨(R u70 Z1089 70),Z1839,Z2579,Z3823⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4075,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1381,(R Z2143 u58 58),Z2800⟩,⟨⟨Z616,Z4146,Z616,Z616⟩,Z1535,Z2303,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨Z845,Z1707,Z2416,Z3568⟩,⟨(R u71 Z1144 71),Z1886,Z2636,Z3878⟩⟩,⟨⟨⟨Z454,Z4092,Z454,Z454⟩,Z1457,Z2200,Z2834⟩,⟨(R u70 Z668 70),Z1571,Z2332,(R (R Z3208 u125 125) u128 128)⟩,⟨(R (R Z945 u67 67) u84 84),(R Z1742 u66 66),(R Z2459 u64 64),Z3653⟩,⟨(R (R Z1210 u72 72) u84 84),(R u70 Z1947 70),Z2679,Z4023⟩⟩,⟨⟨⟨Z516,Z4109,Z516,Z516⟩,Z1485,Z2228,Z2854⟩,⟨(R u71 Z729 71),Z1614,Z2362,Z3333⟩,⟨Z1039,(R Z1794 u67 67),(R u121 Z2523 121),Z3758⟩,⟨(R (R Z1293 u25 25) u58 58),Z2011,Z2739,(R (R Z4040 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4062,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1354,(R u121 Z2100 121),Z2783⟩,⟨⟨Z575,Z4132,Z575,Z575⟩,Z1520,(R u124 Z2265 124),(R Z2911 u128 128)⟩,⟨Z792,(R u65 Z1679 65),Z2388,Z3445⟩,⟨(R u70 Z1097 70),Z1848,(R Z2588 u122 122),Z3830⟩⟩,⟨⟨⟨Z417,Z4079,Z417,Z417⟩,(R u124 Z1405 124),Z2156,Z2804⟩,⟨⟨Z625,Z4151,Z625,Z625⟩,Z1547,Z2311,(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩,⟨Z876,(R Z1718 u2 2),Z2421,Z3591⟩,⟨(R u71 Z1152 71),(R Z1900 u69 69),(R Z2644 u123 123),Z3882⟩⟩,⟨⟨⟨Z463,Z4096,Z463,Z463⟩,Z1466,Z2209,Z2838⟩,⟨(R u70 Z676 70),Z1576,Z2340,(R (R Z3235 u61 61) u64 64)⟩,⟨Z1006,Z1746,Z2468,Z3663⟩,⟨(R u121 Z1249 121),Z1952,(R u124 Z2687 124),Z4027⟩⟩,⟨⟨⟨(R Z524 u67 67),Z4114,(R Z524 u67 67),(R Z524 u67 67)⟩,Z1492,Z2238,Z2859⟩,⟨Z739,Z1619,Z2367,Z3341⟩,⟨Z1048,Z1799,(R u121 Z2531 121),Z3762⟩,⟨Z1298,Z2038,(R Z2750 u125 125),(R (R Z4044 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1835613 ok1835613)
