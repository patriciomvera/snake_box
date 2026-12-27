import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2223028 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 131407411765419) (lf 155653) (lf 155653)) (node (lf 12013887651) (lf 3342663) (lf 12013887651) (lf 12013887651)) (node (lf 9150449853405433594024) (lf 139650862661696) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 14698586323)) (node (node (lf 927837191354318982) (lf 1085498367919587504) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1400875) (lf 3391859) (lf 1400875) (lf 1400875)) (lf 35738356211759) (lf 48933972287513)) (node (node (lf 100615985488019) (lf 70926084087873) (lf 100615985488019) (lf 100615985488019)) (node (lf 26941189365801) (lf 12214919222) (lf 26941189365801) (lf 26941189365801)) (lf 6644342851) (lf 139103053717709)) (node (node (lf 10537361557) (lf 3227941) (lf 10537361557) (lf 10537361557)) (node (lf 828761849185206420) (lf 128653061865496) (lf 828761849185206420) (lf 828761849185206420)) (lf 5436448837) (lf 123710025212113))) (node (node (node (lf 73733) (lf 139104127639757) (lf 73733) (lf 73733)) (node (lf 12148121765) (lf 3178833) (lf 12148121765) (lf 12148121765)) (node (lf 105016045559987) (lf 16913170516) (lf 105016045559987) (lf 105016045559987)) (lf 102762974726248130400632852)) (node (node (lf 82814444134824463330082835) (lf 1007667) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 129205167055019) (lf 3506559) (lf 129205167055019) (lf 129205167055019)) (lf 106115691405471) (lf 1117015867454554264)) (node (node (lf 84628054252196339615170568) (lf 3514795) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 132504104607917) (lf 16107044871) (lf 132504104607917) (lf 132504104607917)) (lf 13758931139) (lf 69825498701903)) (node (node (lf 4228112411) (lf 3391789) (lf 4228112411) (lf 4228112411)) (node (lf 93696104703966975552176150) (lf 16644374568) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 8707854109071898132676) (lf 15906709701))) (node (node (node (lf 40134926082057) (lf 69826438324303) (lf 40134926082057) (lf 40134926082057)) (node (lf 11745419427) (lf 3473755) (lf 11745419427) (lf 11745419427)) (node (lf 35738222026781) (lf 131956428636256) (lf 35738222026781) (lf 35738222026781)) (lf 990909030104334484)) (node (node (lf 46731190542357) (lf 136904768684216) (lf 46731190542357) (lf 46731190542357)) (node (lf 12684992683) (lf 12214902838) (lf 12684992683) (lf 12684992683)) (lf 9371810785588751548574) (lf 122610245066955)) (node (node (lf 1269787) (lf 3490067) (lf 1269787) (lf 1269787)) (node (lf 12282405043) (lf 12483436602) (lf 12282405043) (lf 12282405043)) (lf 57729259987013) (lf 123710025162911)) (node (node (lf 35736342749209) (lf 3424567) (lf 35736342749209) (lf 35736342749209)) (node (lf 35737953558581) (lf 102266795671606) (lf 35737953558581) (lf 35737953558581)) (lf 13893198023) (lf 130857454583974))) (node (node (node (lf 1679533) (lf 17114718383) (lf 1679533) (lf 1679533)) (node (lf 89464347826474012186542088) (lf 3391851) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 139100906021021) (lf 118211661586583)) (node (node (lf 7822230220957683957892) (lf 69826438225983) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228243495) (lf 15704563818) (lf 4228243495) (lf 4228243495)) (lf 96718788228420168508112928) (lf 12839366271999406604316)) (node (node (lf 120409073901723) (lf 3522841) (lf 120409073901723) (lf 120409073901723)) (node (lf 33538661720085) (lf 2031633) (lf 33538661720085) (lf 33538661720085)) (lf 58829979607107) (lf 70925010329693)) (node (node (lf 8264866511433774596240) (lf 3309887) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 106115288719513) (lf 119859250413626) (lf 106115288719513) (lf 106115288719513)) (lf 123709085573325) (lf 61030211084363)))) (node (node (node (node (lf 9518817198302440767492) (lf 130857655943338) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29139809902627) (lf 3457353) (lf 29139809902627) (lf 29139809902627)) (node (lf 1531963) (lf 15033172040) (lf 1531963) (lf 1531963)) (lf 14430134467)) (node (node (lf 401425) (lf 1085497268139327664) (lf 401425) (lf 401425)) (node (lf 58827026554915) (lf 3539315) (lf 58827026554915) (lf 58827026554915)) (lf 69823350956063) (lf 119311441764505)) (node (node (lf 6715326495144419672198) (lf 3219847) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 62126769446959) (lf 12886007872) (lf 62126769446959) (lf 62126769446959)) (lf 13624713411) (lf 9298167940976811344028)) (node (node (lf 12684894365) (lf 3227943) (lf 12684894365) (lf 12684894365)) (node (lf 31339772796951) (lf 139648178307096) (lf 31339772796951) (lf 31339772796951)) (lf 7315497029) (lf 123710025113761))) (node (node (node (lf 1122437) (lf 16175177901) (lf 1122437) (lf 1122437)) (node (lf 30239321546787) (lf 3473749) (lf 30239321546787) (lf 30239321546787)) (node (lf 103916399583387) (lf 128657222615126) (lf 103916399583387) (lf 103916399583387)) (lf 119311307530437)) (node (node (lf 14161191059) (lf 111830139851395718072385586) (lf 14161191059) (lf 14161191059)) (node (lf 1053944579064430763) (lf 1089543) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 140200686117047) (lf 52232909840411)) (node (node (lf 84122774184073) (lf 3178765) (lf 84122774184073) (lf 84122774184073)) (node (lf 8855301943827497320592) (lf 2064391) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1630279) (lf 52232909938719)) (node (node (lf 10805829787) (lf 3506479) (lf 10805829787) (lf 10805829787)) (node (lf 105015777091751) (lf 102266661453876) (lf 105015777091751) (lf 105015777091751)) (lf 7449747535) (lf 15839592644))) (node (node (node (lf 237573) (lf 132507192090799) (lf 237573) (lf 237573)) (node (lf 1384489) (lf 3277151) (lf 1384489) (lf 1384489)) (node (lf 35738221977629) (lf 131957099724906) (lf 35738221977629) (lf 35738221977629)) (lf 52232641470487)) (node (node (lf 83418980732527781374738436) (lf 8523833403) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906250925) (lf 12885991488) (lf 15906250925) (lf 15906250925)) (lf 1581121) (lf 999920078253867162)) (node (node (lf 50031738740763) (lf 3326229) (lf 50031738740763) (lf 50031738740763)) (node (lf 12550856883) (lf 1187912) (lf 12550856883) (lf 12550856883)) (lf 44535120453641) (lf 140202699612375)) (node (node (lf 53328528777241) (lf 3227961) (lf 53328528777241) (lf 53328528777241)) (node (lf 35737953558553) (lf 117659958689846) (lf 35737953558553) (lf 35737953558553)) (lf 16040714439) (lf 1974505))) (node (node (node (lf 385055) (lf 62129856946225) (lf 385055) (lf 385055)) (node (lf 101716168335525) (lf 3539307) (lf 101716168335525) (lf 101716168335525)) (lf 139101174472877) (lf 972895731106496662)) (node (node (lf 30238650343447) (lf 115457138711704186097745982) (lf 30238650343447) (lf 30238650343447)) (node (lf 11879702699) (lf 2031749) (lf 11879702699) (lf 11879702699)) (lf 106115691323553) (lf 139103322218715)) (node (node (lf 981886983818403986) (lf 3277083) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 93091568007182266614972436) (lf 17046683665) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 129206375243971) (lf 53332555800609)) (node (node (lf 2885984291) (lf 3440961) (lf 2885984291) (lf 2885984291)) (node (lf 136901614297241) (lf 16644522042) (lf 136901614297241) (lf 136901614297241)) (lf 1080978823360118928) (lf 59930564976683)))) (node (node (node (node (lf 1204359) (lf 1639371844329504812) (lf 1204359) (lf 1204359)) (node (lf 10773132750418740527108) (lf 3375437) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 34638576050203) (lf 2064456) (lf 34638576050203) (lf 34638576050203)) (lf 8043744303020015894674)) (node (node (lf 1450129) (lf 958547) (lf 1450129) (lf 1450129)) (node (lf 10994736874783114616866) (lf 3187075) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 69823216705583) (lf 136904298930389)) (node (node (lf 1253401) (lf 3285391) (lf 1253401) (lf 1253401)) (node (lf 62126769446953) (lf 14228185172) (lf 62126769446953) (lf 62126769446953)) (lf 14161633475) (lf 1826911)) (node (node (lf 14832607389) (lf 3408169) (lf 14832607389) (lf 14832607389)) (node (lf 34638307680279) (lf 105564391079976) (lf 34638307680279) (lf 34638307680279)) (lf 14832738507) (lf 8302034753247350751392))) (node (node (node (lf 73735) (lf 16980484269) (lf 73735) (lf 73735)) (node (lf 10846928735012479320070) (lf 3408215) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 855787295844221098) (lf 139652339056726) (lf 855787295844221098) (lf 855787295844221098)) (lf 117112149942421)) (node (node (lf 12013756563) (lf 8523800663) (lf 12013756563) (lf 12013756563)) (node (lf 7315234859) (lf 1187973) (lf 7315234859) (lf 7315234859)) (lf 105015911309471) (lf 104576584816600607743361050)) (node (node (lf 101715631349909) (lf 3293453) (lf 101715631349909) (lf 101715631349909)) (node (lf 3959857203) (lf 10201735192) (lf 3959857203) (lf 3959857203)) (lf 12027628456416746422278) (lf 69825364418591)) (node (node (lf 10671579287) (lf 3375413) (lf 10671579287) (lf 10671579287)) (node (lf 100617327796375) (lf 117659824472116) (lf 100617327796375) (lf 100617327796375)) (lf 6375989319) (lf 129757942939812))) (node (node (node (lf 630829) (lf 140203907735759) (lf 630829) (lf 630829)) (node (lf 31339370061863) (lf 3408225) (lf 31339370061863) (lf 31339370061863)) (node (lf 106115557187765) (lf 16644964464) (lf 106115557187765) (lf 106115557187765)) (lf 103367511405016791359471638)) (node (node (lf 117108525670547) (lf 139104127525053) (lf 117108525670547) (lf 117108525670547)) (node (lf 8707709976289488486564) (lf 14228168788) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 35738221944865) (lf 1810525)) (node (node (lf 10404369013426501148690) (lf 3277079) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 12550824083) (lf 14362484822) (lf 12550824083) (lf 12550824083)) (lf 99135754527527676485877828) (lf 140202699579599)) (node (node (lf 87046200935750735069642768) (lf 3473723) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 31339638497305) (lf 131953610063926) (lf 31339638497305) (lf 31339638497305)) (lf 62127843434569) (lf 16175145129))) (node (node (node (lf 1433745) (lf 111225344864161882050265136) (lf 1433745) (lf 1433745)) (node (lf 128104984289447) (lf 3375473) (lf 128104984289447) (lf 128104984289447)) (lf 7084401006900703232156) (lf 53332287348821)) (node (node (lf 47832447049751) (lf 17114710238) (lf 47832447049751) (lf 47832447049751)) (node (lf 11745452199) (lf 17046741118) (lf 11745452199) (lf 11745452199)) (lf 869299194305118384) (lf 121510733455517)) (node (node (lf 4093878299) (lf 3522847) (lf 4093878299) (lf 4093878299)) (node (lf 101716973740197) (lf 100065759117336) (lf 101716973740197) (lf 101716973740197)) (lf 129207314800843) (lf 70925010214945)) (node (node (lf 6644097059) (lf 3547567) (lf 6644097059) (lf 6644097059)) (node (lf 101716973658265) (lf 116561118134336) (lf 101716973658265) (lf 101716973658265)) (lf 5704933443) (lf 109412288176133265261609034)))) (node (node (node (node (lf 1597587) (lf 132507057873069) (lf 1597587) (lf 1597587)) (node (lf 12148056227) (lf 3440975) (lf 12148056227) (lf 12148056227)) (node (lf 94905178124558541550665770) (lf 123159530176596) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 51132995510293)) (node (node (lf 1812111379) (lf 974931) (lf 1812111379) (lf 1812111379)) (node (lf 129204227498147) (lf 3383707) (lf 129204227498147) (lf 129204227498147)) (lf 96111964126363120197550110) (lf 1117015867454570708)) (node (node (lf 48930482233367) (lf 3350935) (lf 48930482233367) (lf 48930482233367)) (node (lf 106114751783081) (lf 14630838362) (lf 106114751783081) (lf 106114751783081)) (lf 46734412128323) (lf 53332690034719)) (node (node (lf 2214846487) (lf 3522857) (lf 2214846487) (lf 2214846487)) (node (lf 65424633159703) (lf 119858042454056) (lf 65424633159703) (lf 65424633159703)) (lf 15906513101) (lf 1013430876934635680))) (node (node (node (lf 1122439) (lf 62129856929871) (lf 1122439) (lf 1122439)) (node (lf 100617059377319) (lf 3539287) (lf 100617059377319) (lf 100617059377319)) (node (lf 855786745484361882) (lf 16644784218) (lf 855786745484361882) (lf 855786745484361882)) (lf 121510330671253)) (node (node (lf 29138736029715) (lf 136904835801273) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315234853) (lf 11275378728) (lf 7315234853) (lf 7315234853)) (lf 140200551833775) (lf 122610379350171)) (node (node (lf 7969822190145161576596) (lf 3244303) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3691405347) (lf 12080783412) (lf 3691405347) (lf 3691405347)) (lf 14430101703) (lf 140202833862875)) (node (node (lf 14966579351) (lf 3506485) (lf 14966579351) (lf 14966579351)) (node (lf 828762948696850582) (lf 131953475846196) (lf 828762948696850582) (lf 828762948696850582)) (lf 14027448523) (lf 16040648871))) (node (node (node (lf 1679505) (lf 16040943791) (lf 1679505) (lf 1679505)) (node (lf 31339370061833) (lf 3514795) (lf 31339370061833) (lf 31339370061833)) (node (lf 103916399665325) (lf 17047683198) (lf 103916399665325) (lf 103916399665325)) (lf 119311441748119)) (node (node (lf 117110136316053) (lf 139104060407996) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228259887) (lf 14630821978) (lf 4228259887) (lf 4228259887)) (lf 96718788228421268288241712) (lf 51133398294605)) (node (node (lf 102814874558611) (lf 3408153) (lf 102814874558611) (lf 102814874558611)) (node (lf 33538661834773) (lf 15033573472) (lf 33538661834773) (lf 33538661834773)) (lf 99135754527527676485861384) (lf 9371954918370892693662)) (node (node (lf 106113677893785) (lf 3277117) (lf 106113677893785) (lf 106113677893785)) (node (lf 101717107974313) (lf 105565599039546) (lf 101717107974313) (lf 101717107974313)) (lf 62128917192781) (lf 16712016041))) (node (node (node (lf 1695879) (lf 132507192107185) (lf 1695879) (lf 1695879)) (node (lf 8560081976655523119240) (lf 3482023) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 35738356244535) (lf 53332287348761)) (node (node (lf 118207768879251) (lf 140203706269886) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040452263) (lf 11274616839) (lf 16040452263) (lf 16040452263)) (lf 869298094524989600) (lf 139103322218709)) (node (node (lf 4093878293) (lf 3277089) (lf 4093878293) (lf 4093878293)) (node (lf 103916265447589) (lf 116558433779736) (lf 103916265447589) (lf 103916265447589)) (lf 1053962173398221003) (lf 106390194929471084095471648)) (node (node (lf 11476967587) (lf 3342661) (lf 11476967587) (lf 11476967587)) (node (lf 136902151184553) (lf 128655746220096) (lf 136902151184553) (lf 136902151184553)) (lf 5839151123) (lf 109412288167125515646877738))))) (node (node (node (node (node (lf 286725) (lf 130857723322570) (lf 286725) (lf 286725)) (node (lf 801734203301724323) (lf 3375433) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 9150449853405433594008) (lf 14227767368) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 14295916739)) (node (node (lf 1187857) (lf 8892402629997261095088) (lf 1187857) (lf 1187857)) (node (lf 58827026571307) (lf 3424627) (lf 58827026571307) (lf 58827026571307)) (lf 35738356211743) (lf 53332287234073)) (node (node (lf 118208171532435) (lf 3162371) (lf 118208171532435) (lf 118208171532435)) (node (lf 62125695688749) (lf 12482723847) (lf 62125695688749) (lf 62125695688749)) (lf 6644359235) (lf 139103053717661)) (node (node (lf 12684861595) (lf 3309861) (lf 12684861595) (lf 12684861595)) (node (lf 846776247694688404) (lf 131951596797976) (lf 846776247694688404) (lf 846776247694688404)) (lf 6241787981) (lf 123710025212065))) (node (node (node (lf 172037) (lf 139104127639725) (lf 172037) (lf 172037)) (node (lf 6641602578041397330052) (lf 3375445) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 105016045559963) (lf 139652204838996) (lf 105016045559963) (lf 105016045559963)) (lf 102762974708232082422267924)) (node (node (lf 10134659219) (lf 811091) (lf 10134659219) (lf 10134659219)) (node (lf 129205167022243) (lf 3539327) (lf 129205167022243) (lf 129205167022243)) (lf 140200686117051) (lf 1794139)) (node (node (lf 84628054252200188107210760) (lf 3547567) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 132504104607913) (lf 16107233392) (lf 132504104607913) (lf 132504104607913)) (lf 14295802051) (lf 69825498701855)) (node (node (lf 6375596059) (lf 3440941) (lf 6375596059) (lf 6375596059)) (node (lf 93696104730989123407757334) (lf 16912810024) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1695823) (lf 15906709669))) (node (node (node (lf 79790579942186610048679940) (lf 69826438324271) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12282290339) (lf 3490139) (lf 12282290339) (lf 12282290339)) (node (lf 33539064504365) (lf 16644833376) (lf 33539064504365) (lf 33539064504365)) (lf 990910679573102740)) (node (node (lf 46732801155093) (lf 136904768684216) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906218155) (lf 12482723845) (lf 15906218155) (lf 15906218155)) (lf 9371810785588751483038) (lf 122610245066907)) (node (node (lf 50029859676187) (lf 3178773) (lf 50029859676187) (lf 50029859676187)) (node (lf 12550840499) (lf 12885426193) (lf 12550840499) (lf 12550840499)) (lf 40136939708425) (lf 140202833862863)) (node (node (lf 53328528793625) (lf 3473719) (lf 53328528793625) (lf 53328528793625)) (node (lf 31339772813353) (lf 105565330604086) (lf 31339772813353) (lf 31339772813353)) (lf 14966972619) (lf 15973531814))) (node (node (node (lf 918828892453732484) (lf 9372026984762365821102) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 89464347826477860678582280) (lf 3441003) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 106115557138605) (lf 122609976533143)) (node (node (lf 1237015) (lf 115457138711704186634747998) (lf 1237015) (lf 1237015)) (node (lf 7449468967) (lf 16107044869) (lf 7449468967) (lf 7449468967)) (lf 106115691421881) (lf 12839352759550854397980)) (node (node (lf 120409073868947) (lf 3162395) (lf 120409073868947) (lf 120409073868947)) (node (lf 93089501971846011145191444) (lf 2031761) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 12175328513094859710530) (lf 53332690051105)) (node (node (lf 8265006124671624773776) (lf 3350935) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 136902151184567) (lf 123157785346106) (lf 136902151184567) (lf 136902151184567)) (lf 132506252353743) (lf 61030211084331)))) (node (node (node (node (lf 1204357) (lf 1941613) (lf 1204357) (lf 1204357)) (node (lf 29140078338083) (lf 3490121) (lf 29140078338083) (lf 29140078338083)) (node (lf 34638710399003) (lf 15704342600) (lf 34638710399003) (lf 34638710399003)) (lf 14430134419)) (node (node (lf 663569) (lf 974965) (lf 663569) (lf 663569)) (node (lf 58827831894059) (lf 3252619) (lf 58827831894059) (lf 58827831894059)) (lf 34638576148527) (lf 136904298930391)) (node (node (lf 7895918115861830975622) (lf 3227907) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737416605737) (lf 589831) (lf 35737416605737) (lf 35737416605737)) (lf 14161584323) (lf 9298167940976811278492)) (node (node (lf 14832378013) (lf 3260711) (lf 14832378013) (lf 14832378013)) (node (lf 34638441930775) (lf 98967321215016) (lf 34638441930775) (lf 34638441930775)) (lf 7315628109) (lf 123709890961617))) (node (node (node (lf 1220741) (lf 139104396091597) (lf 1220741) (lf 1220741)) (node (lf 30239724216359) (lf 3490133) (lf 30239724216359) (lf 30239724216359)) (node (lf 105015911276715) (lf 131955757547606) (lf 105015911276715) (lf 105015911276715)) (lf 119311307530389)) (node (node (lf 10403111059) (lf 1728691) (lf 10403111059) (lf 10403111059)) (node (lf 1053944578930204834) (lf 139269) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 140200686117039) (lf 104576584825608357357961290)) (node (node (lf 119307280507017) (lf 3195149) (lf 119307280507017) (lf 119307280507017)) (node (lf 8855301943827363070096) (lf 2064519) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 47833655337027) (lf 69825364451407)) (node (node (lf 10805829783) (lf 3522863) (lf 10805829783) (lf 10805829783)) (node (lf 105015777091735) (lf 105565196386356) (lf 105015777091735) (lf 105015777091735)) (lf 5302214727) (lf 15839592612))) (node (node (node (lf 368645) (lf 17114734831) (lf 368645) (lf 368645)) (node (lf 26940786663461) (lf 3318163) (lf 26940786663461) (lf 26940786663461)) (node (lf 11658630518499585654812) (lf 16644915306) (lf 11658630518499585654812) (lf 11658630518499585654812)) (lf 103367511432038939215151174)) (node (node (lf 99516071190675) (lf 8255266907) (lf 99516071190675) (lf 99516071190675)) (node (lf 12684992677) (lf 589829) (lf 12684992677) (lf 12684992677)) (lf 35738356260897) (lf 999920078253801626)) (node (node (lf 50031738707987) (lf 3162391) (lf 50031738707987) (lf 50031738707987)) (node (lf 12282388643) (lf 14227767313) (lf 12282388643) (lf 12282388643)) (lf 57729259986953) (lf 122610245099679)) (node (node (lf 53330676293661) (lf 3359035) (lf 53330676293661) (lf 53330676293661)) (node (lf 31339772715033) (lf 119858981978166) (lf 31339772715033) (lf 31339772715033)) (lf 16040845519) (lf 2040041))) (node (node (node (lf 647215) (lf 62129856913457) (lf 647215) (lf 647215)) (node (lf 128104447402149) (lf 3178861) (lf 128104447402149) (lf 128104447402149)) (lf 139101174472861) (lf 999917878962077846)) (node (node (lf 47830836387863) (lf 115457138711701987074490430) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879702695) (lf 2064389) (lf 11879702695) (lf 11879702695)) (lf 106115557171377) (lf 123709890977949)) (node (node (lf 1286173) (lf 3391773) (lf 1286173) (lf 1286173)) (node (lf 93091568025196665124454420) (lf 17046839422) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 129207314784459) (lf 70925010313297)) (node (node (lf 6644080675) (lf 3473729) (lf 6644080675) (lf 6644080675)) (node (lf 106115288703145) (lf 16912957498) (lf 106115288703145) (lf 106115288703145)) (lf 1728595) (lf 61030076801099)))) (node (node (node (node (lf 1335431) (lf 16175177963) (lf 1335431) (lf 1335431)) (node (lf 99517145063587) (lf 3440973) (lf 99517145063587) (lf 99517145063587)) (node (lf 67624193450011) (lf 17046683720) (lf 67624193450011) (lf 67624193450011)) (lf 1744981)) (node (node (lf 1712273) (lf 958515) (lf 1712273) (lf 1712273)) (node (lf 102816082665643) (lf 3219847) (lf 102816082665643) (lf 102816082665643)) (lf 69823216705567) (lf 123709622493337)) (node (node (lf 18143619768341) (lf 3293443) (lf 18143619768341) (lf 18143619768341)) (node (lf 91880723694654925561987088) (lf 14362001415) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 945866985711370435) (lf 53332690034775)) (node (node (lf 8117414157133615939732) (lf 3424553) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 30239992635415) (lf 11274879016) (lf 30239992635415) (lf 30239992635415)) (lf 15906480331) (lf 1013431976714764448))) (node (node (node (lf 188423) (lf 9298240007368015970476) (lf 188423) (lf 188423)) (node (lf 96218610196643) (lf 3424599) (lf 96218610196643) (lf 96218610196643)) (node (lf 855787295844221082) (lf 123159932829786) (lf 855787295844221082) (lf 855787295844221082)) (lf 121510599237829)) (node (node (lf 14161240211) (lf 8523800631) (lf 14161240211) (lf 14161240211)) (node (lf 3288703013) (lf 10200743941) (lf 3288703013) (lf 3288703013)) (lf 140200551866551) (lf 104576584825607806998102042)) (node (node (lf 119309428007061) (lf 3326221) (lf 119309428007061) (lf 119309428007061)) (node (lf 3557187619) (lf 11274616849) (lf 3557187619) (lf 3557187619)) (lf 12027664488512300269574) (lf 105784551419033653416149022)) (node (node (lf 12819095707) (lf 3391797) (lf 12819095707) (lf 12819095707)) (node (lf 105015642742935) (lf 119858847760436) (lf 105015642742935) (lf 105015642742935)) (lf 7449731143) (lf 16040927431))) (node (node (node (lf 9887797121271134814212) (lf 140203907735727) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 57727649128487) (lf 3440993) (lf 57727649128487) (lf 57727649128487)) (node (lf 106115557187757) (lf 16913399920) (lf 106115557187757) (lf 106115557187757)) (lf 103367511432038939215052822)) (node (node (lf 117110136283283) (lf 16980476124) (lf 117110136283283) (lf 117110136283283)) (node (lf 1433647) (lf 14362001413) (lf 1433647) (lf 1433647)) (lf 70922862567457) (lf 53332555817045)) (node (node (lf 87421711769747) (lf 3293463) (lf 87421711769747) (lf 87421711769747)) (node (lf 6863008549520194945170) (lf 14630469649) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 99135164195684672269221896) (lf 140202699579551)) (node (node (lf 87046201075363972919820304) (lf 3506491) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 35737953443865) (lf 16644489270) (lf 35737953443865) (lf 35737953443865)) (lf 62128917192783) (lf 16712016041))) (node (node (node (lf 1695889) (lf 111225898279995991998988336) (lf 1695889) (lf 1695889)) (node (lf 101716705222821) (lf 3408241) (lf 101716705222821) (lf 101716705222821)) (lf 9298010295745849426076) (lf 48934106603593)) (node (node (lf 84022336846697872777953286) (lf 17114710206) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819226795) (lf 1187847) (lf 12819226795) (lf 12819226795)) (lf 869299194305118368) (lf 139103053766861)) (node (node (lf 2214830101) (lf 3178785) (lf 2214830101) (lf 2214830101)) (node (lf 101716973740181) (lf 102264782405656) (lf 101716973740181) (lf 101716973740181)) (lf 129207314768067) (lf 106390194929471084095537232)) (node (node (lf 6644129827) (lf 3178821) (lf 6644129827) (lf 6644129827)) (node (lf 136901614280873) (lf 117660629778496) (lf 136901614280873) (lf 136901614280873)) (lf 5704933395) (lf 109412288176133265261609002)))) (node (node (node (node (lf 1597603) (lf 16980484331) (lf 1597603) (lf 1597603)) (node (lf 99517413531813) (lf 3457359) (lf 99517413531813) (lf 99517413531813)) (node (lf 94905178124558541550665754) (lf 128657088397396) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 64327135043605)) (node (node (lf 1812127763) (lf 974899) (lf 1812127763) (lf 1812127763)) (node (lf 129205167038635) (lf 3408255) (lf 129205167038635) (lf 129205167038635)) (lf 96114251522628260181950494) (lf 1008925627905638552)) (node (node (lf 48932092846103) (lf 3416479) (lf 48932092846103) (lf 48932092846103)) (node (lf 132503030849705) (lf 15033171975) (lf 132503030849705) (lf 132503030849705)) (lf 46734412161093) (lf 53332690001999)) (node (node (lf 4228128799) (lf 3162411) (lf 4228128799) (lf 4228128799)) (node (lf 93694038668630720082395158) (lf 123156577386536) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 14832738501) (lf 7181459523))) (node (node (node (lf 1237127) (lf 62129856929839) (lf 1237127) (lf 1237127)) (node (lf 11745435815) (lf 3359067) (lf 11745435815) (lf 11745435815)) (node (lf 1548349) (lf 16913219674) (lf 1548349) (lf 1548349)) (lf 990910679573217476)) (node (node (lf 46730922074131) (lf 16712007896) (lf 46730922074131) (lf 46730922074131)) (node (lf 7315365933) (lf 12080021509) (lf 7315365933) (lf 7315365933)) (lf 140200551833759) (lf 121510733439179)) (node (node (lf 7969822186296669536392) (lf 3260687) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3691405331) (lf 12214255633) (lf 3691405331) (lf 3691405331)) (lf 963883583311200390) (lf 123710025195679)) (node (node (lf 14966841503) (lf 3522869) (lf 14966841503) (lf 14966841503)) (node (lf 855785096552431766) (lf 16644472884) (lf 855785096552431766) (lf 855785096552431766)) (lf 14027448519) (lf 15973810374))) (node (node (node (lf 1417349) (lf 140203773485263) (lf 1417349) (lf 1417349)) (node (lf 89462576903014139050622984) (lf 3539297) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 103916399665309) (lf 17047715966) (lf 103916399665309) (lf 103916399665309)) (lf 122610110881991)) (node (node (lf 117110136348821) (lf 139104060407996) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449485359) (lf 15033171973) (lf 7449485359) (lf 7449485359)) (lf 96718788228421268288241696) (lf 51133398294557)) (node (node (lf 120407060603027) (lf 3424537) (lf 120407060603027) (lf 120407060603027)) (node (lf 29140480991253) (lf 15704662122) (lf 29140480991253) (lf 29140480991253)) (lf 1663051) (lf 9371950412022486253726)) (node (node (lf 123708011454621) (lf 3309885) (lf 123708011454621) (lf 123708011454621)) (node (lf 101717107974297) (lf 12482838586) (lf 101717107974297) (lf 101717107974297)) (lf 62128917192777) (lf 136905372803241))) (node (node (node (lf 1433759) (lf 132507192074449) (lf 1433759) (lf 1433759)) (node (lf 8560118005452542083208) (lf 3506545) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 35738356244527) (lf 48934106505241)) (node (node (lf 100615985504407) (lf 70927023743073) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040583343) (lf 12080021511) (lf 16040583343) (lf 16040583343)) (lf 1597507) (lf 123709890928797)) (node (node (lf 6241624093) (lf 3424547) (lf 6241624093) (lf 6241624093)) (node (lf 103915996881045) (lf 117657945423896) (lf 103915996881045) (lf 103915996881045)) (lf 1679437) (lf 106390194929471083827036192)) (node (node (lf 12013838499) (lf 3162439) (lf 12013838499) (lf 12013838499)) (node (lf 136902151184537) (lf 131954281152576) (lf 136902151184537) (lf 136902151184537)) (lf 6107586627) (lf 131407546245323))))) (node (node (node (node (node (lf 548869) (lf 130857723322538) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 3408201) (lf 1351717) (lf 1351717)) (node (lf 9150449853405433495704) (lf 14362001480) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 14295916691)) (node (node (lf 139273) (lf 1085498367919390896) (lf 139273) (lf 139273)) (node (lf 58826892337187) (lf 3473779) (lf 58826892337187) (lf 58826892337187)) (lf 69823350956087) (lf 123709622509781)) (node (node (lf 118209782145171) (lf 3187075) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737416622121) (lf 12483354682) (lf 35737416622121) (lf 35737416622121)) (lf 6644392003) (lf 9298167940976811344076)) (node (node (lf 14832345243) (lf 3162407) (lf 14832345243) (lf 14832345243)) (node (lf 846777897163456660) (lf 16644243480) (lf 846777897163456660) (lf 846777897163456660)) (lf 7315529805) (lf 123710025179345))) (node (node (node (lf 303109) (lf 16980517101) (lf 303109) (lf 303109)) (node (lf 1368103) (lf 3391829) (lf 1368103) (lf 1368103)) (node (lf 103916399648939) (lf 119861129461846) (lf 103916399648939) (lf 103916399648939)) (lf 102762974726248130400518164)) (node (node (lf 10403094675) (lf 811059) (lf 10403094675) (lf 10403094675)) (node (lf 837765199746654370) (lf 57349) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115691372719) (lf 52233044189211)) (node (node (lf 84628054252200188107194376) (lf 3383707) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 7084346957107568115856) (lf 2031623) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 14295867589) (lf 52232909938767)) (node (node (lf 4228112407) (lf 3457325) (lf 4228112407) (lf 4228112407)) (node (lf 93696104730988573316399126) (lf 139649252048936) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 5436465223) (lf 15637979301))) (node (node (node (lf 684626317392527492) (lf 16175194347) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12282355879) (lf 3539291) (lf 12282355879) (lf 12282355879)) (node (lf 33539064504349) (lf 16913268832) (lf 33539064504349) (lf 33539064504349)) (lf 1761367)) (node (node (lf 46732801187861) (lf 8523833451) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686309) (lf 12483338298) (lf 11879686309) (lf 11879686309)) (lf 9371810785588483047582) (lf 120410684874907)) (node (node (lf 50029725442067) (lf 3227925) (lf 50029725442067) (lf 50029725442067)) (node (lf 12148170915) (lf 12886089792) (lf 12148170915) (lf 12148170915)) (lf 48933703852103) (lf 140202833862815)) (node (node (lf 53330676293663) (lf 3506487) (lf 53330676293663) (lf 53330676293663)) (node (lf 31339772813337) (lf 12214403126) (lf 31339772813337) (lf 31339772813337)) (lf 16040714443) (lf 1908841))) (node (node (node (lf 253969) (lf 1974385) (lf 253969) (lf 253969)) (node (lf 89464347826477860678565896) (lf 3457387) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 106115557138589) (lf 999917878962176198)) (node (node (lf 30238247673875) (lf 115457138711704186634747966) (lf 30238247673875) (lf 30238247673875)) (node (lf 7449600047) (lf 16107217008) (lf 7449600047) (lf 7449600047)) (lf 106115691421873) (lf 123709890978005)) (node (node (lf 837756402579759250) (lf 3195163) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 93091568025198314593337380) (lf 2064401) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 129206509478091) (lf 53332689952801)) (node (node (lf 1335331) (lf 3375425) (lf 1335331) (lf 1335331)) (node (lf 101717107875993) (lf 128655343566906) (lf 101717107875993) (lf 101717107875993)) (lf 132506252353741) (lf 59930565173323)))) (node (node (node (node (lf 1335429) (lf 62129722712141) (lf 1335429) (lf 1335429)) (node (lf 29140078370853) (lf 3539273) (lf 29140078370853) (lf 29140078370853)) (node (lf 33539064487963) (lf 16107044936) (lf 33539064487963) (lf 33539064487963)) (lf 14698569923)) (node (node (lf 1187977) (lf 1007733) (lf 1187977) (lf 1187977)) (node (lf 58827831861283) (lf 3309943) (lf 58827831861283) (lf 58827831861283)) (lf 34638576148511) (lf 123709622509721)) (node (node (lf 7896026202252887867526) (lf 3252619) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 62125695672361) (lf 1105992) (lf 62125695672361) (lf 62125695672361)) (lf 13624729795) (lf 9298154428528259072156)) (node (node (lf 12684861589) (lf 3309863) (lf 12684861589) (lf 12684861589)) (node (lf 31339772698647) (lf 100066832859176) (lf 31339772698647) (lf 31339772698647)) (lf 100344827939109294114947140) (lf 123709890961569))) (node (node (node (lf 1351813) (lf 139104396091565) (lf 1351813) (lf 1351813)) (node (lf 30239724199971) (lf 3539285) (lf 30239724199971) (lf 30239724199971)) (node (lf 105015911276699) (lf 16644751446) (lf 105015911276699) (lf 105015911276699)) (lf 121510330785989)) (node (node (lf 12013723795) (lf 1720498) (lf 12013723795) (lf 12013723795)) (node (lf 1417261) (lf 1187845) (lf 1417261) (lf 1417261)) (lf 140200686117023) (lf 104576584825608357357961242)) (node (node (lf 119309428007063) (lf 3244301) (lf 119309428007063) (lf 119309428007063)) (node (lf 1466419) (lf 17046683655) (lf 1466419) (lf 1466419)) (lf 47834058006599) (lf 69825364451359)) (node (node (lf 12819112095) (lf 3178801) (lf 12819112095) (lf 12819112095)) (node (lf 101717107859607) (lf 12080185396) (lf 101717107859607) (lf 101717107859607)) (lf 6375989323) (lf 15570862244))) (node (node (node (lf 630789) (lf 16175194319) (lf 630789) (lf 630789)) (node (lf 22542605918217) (lf 3342687) (lf 22542605918217) (lf 22542605918217)) (node (lf 11658617006051033448476) (lf 16913350762) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 103366625961301253300994070)) (node (node (lf 117108257235091) (lf 8255266875) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906218149) (lf 1089608) (lf 15906218149) (lf 15906218149)) (lf 35738356162593) (lf 990912328639266970)) (node (node (lf 10404224882845128286226) (lf 3211543) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12282388627) (lf 14228267092) (lf 12282388627) (lf 12282388627)) (lf 57729796874309) (lf 140202699612367)) (node (node (lf 53330676293657) (lf 3391803) (lf 53330676293657) (lf 53330676293657)) (node (lf 35737953542185) (lf 123157516910646) (lf 35737953542185) (lf 35737953542185)) (lf 1712209) (lf 1908905))) (node (node (node (lf 9961593105864873607174) (lf 111225898279995991999184976) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 101716705222823) (lf 3342701) (lf 101716705222823) (lf 101716705222823)) (lf 139100905971885) (lf 999917328870719638)) (node (node (lf 47832447000599) (lf 115457101795695841518534718) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819243183) (lf 2064517) (lf 12819243183) (lf 12819243183)) (lf 106115557171361) (lf 121510733455565)) (node (node (lf 2214830107) (lf 3522845) (lf 2214830107) (lf 2214830107)) (node (lf 93091568025198314593222676) (lf 92369177608216) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 120410416439491) (lf 53332555735073)) (node (node (lf 2886000675) (lf 3506497) (lf 2886000675) (lf 2886000675)) (node (lf 106115288703129) (lf 139650460008506) (lf 106115288703129) (lf 106115288703129)) (lf 5839167571) (lf 61030076801067)))) (node (node (node (node (lf 1597575) (lf 139104396091627) (lf 1597575) (lf 1597575)) (node (lf 11342749859) (lf 3457357) (lf 11342749859) (lf 11342749859)) (node (lf 32439015923739) (lf 117661971955796) (lf 32439015923739) (lf 32439015923739)) (lf 51132995624981)) (node (node (lf 1204243) (lf 1007735) (lf 1204243) (lf 1204243)) (node (lf 129204361732267) (lf 3416479) (lf 129204361732267) (lf 129204361732267)) (lf 69823216672815) (lf 136903762026649)) (node (node (lf 13745439023113) (lf 3318163) (lf 13745439023113) (lf 13745439023113)) (node (lf 91882494649641645491191824) (lf 14362402902) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1613893) (lf 53332690034767)) (node (node (lf 1302559) (lf 3457321) (lf 1302559) (lf 1302559)) (node (lf 34638307581975) (lf 116559507521576) (lf 34638307581975) (lf 34638307581975)) (lf 14027432133) (lf 1013431976714698912))) (node (node (node (lf 319495) (lf 1957999) (lf 319495) (lf 319495)) (node (lf 100616656707747) (lf 3473751) (lf 100616656707747) (lf 100616656707747)) (node (lf 855787295844155546) (lf 128657491050586) (lf 855787295844155546) (lf 855787295844155546)) (lf 121510599237781)) (node (node (lf 7748434236364146507923) (lf 7986667575) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094042157) (lf 10201636888) (lf 4094042157) (lf 4094042157)) (lf 140200551866543) (lf 122610379350227)) (node (node (lf 6789122479188201341064) (lf 3162383) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3557187603) (lf 11275477032) (lf 3557187603) (lf 3557187603)) (lf 13893165251) (lf 123710025195735)) (node (node (lf 14966579355) (lf 3424565) (lf 14966579355) (lf 14966579355)) (node (lf 855785096552530086) (lf 123157382692916) (lf 855785096552530086) (lf 855785096552530086)) (lf 7449862223) (lf 16040927399))) (node (node (node (lf 1286289) (lf 17114718443) (lf 1286289) (lf 1286289)) (node (lf 57727649128485) (lf 3473761) (lf 57727649128485) (lf 57727649128485)) (node (lf 106115557187741) (lf 139654083887216) (lf 106115557187741) (lf 106115557187741)) (lf 103367511432038389123694614)) (node (node (lf 99516339658901) (lf 16980476092) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719403) (lf 14362386518) (lf 3288719403) (lf 3288719403)) (lf 70922862469153) (lf 53332555817037)) (node (node (lf 102815008792731) (lf 3326231) (lf 102815008792731) (lf 102815008792731)) (node (lf 1482805) (lf 14630920282) (lf 1482805) (lf 1482805)) (lf 99135754527523827993837576) (lf 8265145767599913156766)) (node (node (lf 106113677910173) (lf 3522875) (lf 106113677910173) (lf 106113677910173)) (node (lf 11511056563710617518104) (lf 16912924726) (lf 11511056563710617518104) (lf 11511056563710617518104)) (lf 53331750395977) (lf 16712081641))) (node (node (node (lf 1302663) (lf 111225898279995991730552880) (lf 1302663) (lf 1302663)) (node (lf 6789194545579406164104) (lf 3441009) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9298023808193998979228) (lf 48934106603545)) (node (node (lf 84023517438318590189256710) (lf 17114579134) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16040452267) (lf 1187975) (lf 16040452267) (lf 16040452267)) (lf 869299194305052832) (lf 139103053766813)) (node (node (lf 4093911069) (lf 3211553) (lf 4093911069) (lf 4093911069)) (node (lf 103915996995749) (lf 105563317338136) (lf 103915996995749) (lf 103915996995749)) (lf 981897982156300482) (lf 106389051217826615441096736)) (node (node (lf 87650737709102135901454371) (lf 3195205) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 136901614280857) (lf 119859653066816) (lf 136901614280857) (lf 136901614280857)) (lf 6107619411) (lf 109411845445267746617638954)))) (node (node (node (node (lf 873787397950718084) (lf 15906726093) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11611218085) (lf 3490127) (lf 11611218085) (lf 11611218085)) (node (lf 94905178115550791936065562) (lf 131955623329876) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 102762974726248130400632900)) (node (node (lf 3422740499) (lf 1007715) (lf 3422740499) (lf 3422740499)) (node (lf 102816082649251) (lf 3441023) (lf 102816082649251) (lf 102816082649251)) (lf 106115691405495) (lf 1117012018962530456)) (node (node (lf 84628054144109948558278664) (lf 3449251) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 132504104607919) (lf 15033491552) (lf 132504104607919) (lf 132504104607919)) (lf 11953832472922519257092) (lf 69825498701911)) (node (node (lf 6375612447) (lf 3195179) (lf 6375612447) (lf 6375612447)) (node (lf 93696104730989123407855654) (lf 128654135607336) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 15906480325) (lf 7181459491))) (node (node (node (lf 1368199) (lf 69826572574799) (lf 1368199) (lf 1368199)) (node (lf 12282306727) (lf 3391835) (lf 12282306727) (lf 12282306727)) (node (lf 35738222026805) (lf 139652607492186) (lf 35738222026805) (lf 35738222026805)) (lf 990910679573217428)) (node (node (lf 46732801122323) (lf 16712007864) (lf 46732801122323) (lf 46732801122323)) (node (lf 90673421238059478307651620) (lf 12080685108) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 7084410014100092207262) (lf 121510733439131)) (node (node (lf 7969822190145161576584) (lf 3293455) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3959840803) (lf 12215001142) (lf 3959840803) (lf 3959840803)) (lf 44535120453701) (lf 123710025162959)) (node (node (lf 8191210140627843104918) (lf 3359031) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 855784546461073558) (lf 16912908340) (lf 855784546461073558) (lf 855784546461073558)) (lf 14966989007) (lf 15973810342))) (node (node (node (lf 1417373) (lf 140203773485231) (lf 1417373) (lf 1417373)) (node (lf 89464347826477860678582308) (lf 3342691) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 139100906021045) (lf 119311441649815)) (node (node (lf 6641530511650192507012) (lf 2089087) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3154468903) (lf 15033475168) (lf 3154468903) (lf 3154468903)) (lf 96718788228421268288176160) (lf 53332555767885)) (node (node (lf 120409073885339) (lf 3473689) (lf 120409073885339) (lf 120409073885339)) (node (lf 33538930286629) (lf 16107044881) (lf 33538930286629) (lf 33538930286629)) (lf 58829979623499) (lf 1843297)) (node (node (lf 123708011454617) (lf 3162431) (lf 123708011454617) (lf 123708011454617)) (node (lf 136901614297269) (lf 116560715481146) (lf 136901614297269) (lf 136901614297269)) (lf 101553901283135817486237712) (lf 1925227))) (node (node (node (lf 1695903) (lf 132507057856689) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034123400) (lf 3539313) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 35738356244511) (lf 53332287332425)) (node (node (lf 118208171548823) (lf 70927023743041) (lf 118208171548823) (lf 118208171548823)) (node (lf 8781505959783715651750) (lf 12080701492) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 4765294659) (lf 139103322218701)) (node (node (lf 85837127663781805736280084) (lf 3522851) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 846777897163571364) (lf 119856968712216) (lf 846777897163571364) (lf 846777897163571364)) (lf 5436448843) (lf 106390194929469984315408416)) (node (node (lf 11476983971) (lf 3211591) (lf 11476983971) (lf 11476983971)) (node (lf 136901614182553) (lf 16644571200) (lf 136901614182553) (lf 136901614182553)) (lf 6107586579) (lf 131407546245291))))) (node (node (node (node (node (lf 286739) (lf 129758144315562) (lf 286739) (lf 286739)) (node (lf 24741763391523) (lf 3424585) (lf 24741763391523) (lf 24741763391523)) (node (lf 9150449853405299277976) (lf 14630469704) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 14698602707)) (node (node (lf 270353) (lf 1085498367650955440) (lf 270353) (lf 270353)) (node (lf 58827831877675) (lf 3506547) (lf 58827831877675) (lf 58827831877675)) (lf 69823350956079) (lf 136903762043093)) (node (node (lf 118209782210711) (lf 3195139) (lf 118209782210711) (lf 118209782210711)) (node (lf 62125695688745) (lf 12885426183) (lf 62125695688745) (lf 62125695688745)) (lf 13356277955) (lf 8265136760400524181660)) (node (node (lf 10805813397) (lf 3211559) (lf 10805813397) (lf 10805813397)) (node (lf 1499191) (lf 16912678936) (lf 1499191) (lf 1499191)) (lf 6241755205) (lf 123710025179297))) (node (node (node (lf 565253) (lf 16175177933) (lf 565253) (lf 565253)) (node (lf 25841275035683) (lf 3424597) (lf 25841275035683) (lf 25841275035683)) (node (lf 103916399648923) (lf 123159664394326) (lf 103916399648923) (lf 103916399648923)) (lf 121510599237843)) (node (node (lf 12013707411) (lf 679987) (lf 12013707411) (lf 12013707411)) (node (lf 1053937981860438178) (lf 1105925) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 106115691372703) (lf 51133398212635)) (node (node (lf 88520954929301) (lf 3227913) (lf 88520954929301) (lf 88520954929301)) (node (lf 8855234388183685070992) (lf 2031751) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 954875284410613892) (lf 69825364451415)) (node (node (lf 86441664369572614550798358) (lf 3522861) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 101717107957927) (lf 100067638165556) (lf 101717107957927) (lf 101717107957927)) (lf 6376005711) (lf 15906414757))) (node (node (node (lf 756683911430455428) (lf 132507192090831) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 6715398561535624495238) (lf 3342685) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 35738221977645) (lf 139653010145376) (lf 35738221977645) (lf 35738221977645)) (lf 48934106488855)) (node (node (lf 83417800140907063963435012) (lf 8523833435) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12685025453) (lf 12885426181) (lf 12685025453) (lf 12685025453)) (lf 9371806279240076607646) (lf 999920078253867210)) (node (node (lf 50031738724379) (lf 3277077) (lf 50031738724379) (lf 50031738724379)) (node (lf 12148170899) (lf 589841) (lf 12148170899) (lf 12148170899)) (lf 57729796874311) (lf 122610245099727)) (node (node (lf 35736342732825) (lf 3522871) (lf 35736342732825) (lf 35736342732825)) (node (lf 35737953558569) (lf 116560447045686) (lf 35737953558569) (lf 35737953558569)) (lf 14966972615) (lf 62129453998121))) (node (node (node (lf 253959) (lf 70926084202605) (lf 253959) (lf 253959)) (node (lf 97318121824421) (lf 3506539) (lf 97318121824421) (lf 97318121824421)) (lf 139101174472885) (lf 999917878962176150)) (node (node (lf 47830433718291) (lf 115457138711704186634616894) (lf 47830433718291) (lf 47830433718291)) (node (lf 91277957943850287122169894) (lf 2031621) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 106115691389105) (lf 123709890977997)) (node (node (lf 981871590655615122) (lf 3244315) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 93091568025198314593337364) (lf 2064529) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 120410282221763) (lf 70925010329633)) (node (node (lf 2617548835) (lf 3408193) (lf 2617548835) (lf 2617548835)) (node (lf 136901614297257) (lf 131953878499386) (lf 136901614297257) (lf 136901614297257)) (lf 1008921229322190992) (lf 59930565173291)))) (node (node (node (node (lf 1597573) (lf 62129722712109) (lf 1597573) (lf 1597573)) (node (lf 10773096719422698307588) (lf 3195211) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 33539064422427) (lf 2031688) (lf 33539064422427) (lf 33539064422427)) (lf 14698569875)) (node (node (lf 1319057) (lf 958563) (lf 1319057) (lf 1319057)) (node (lf 10994520702001000833058) (lf 3449251) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 69823216705591) (lf 136903762043033)) (node (node (lf 7896026205551422750854) (lf 3260675) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 62126769446957) (lf 14227767303) (lf 62126769446957) (lf 62126769446957)) (lf 14161600707) (lf 9298167940976408625308)) (node (node (lf 14832345237) (lf 3375401) (lf 14832345237) (lf 14832345237)) (node (lf 65424767508503) (lf 102265856147496) (lf 65424767508503) (lf 65424767508503)) (lf 13758980293) (lf 1013431976714764496))) (node (node (node (lf 1613957) (lf 16980484301) (lf 1613957) (lf 1613957)) (node (lf 10846892702916925472774) (lf 3359063) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 102816351084699) (lf 16913186902) (lf 102816351084699) (lf 102816351084699)) (lf 121510330785941)) (node (node (lf 14161207443) (lf 7852433461) (lf 14161207443) (lf 14161207443)) (node (lf 3020251173) (lf 1089553) (lf 3020251173) (lf 3020251173)) (lf 105015911309487) (lf 104576584825608357357895706)) (node (node (lf 88520954912905) (lf 3260685) (lf 88520954912905) (lf 88520954912905)) (node (lf 3691421747) (lf 10200743953) (lf 3691421747) (lf 3691421747)) (lf 47834057990211) (lf 69825364418639)) (node (node (lf 14966595743) (lf 3244337) (lf 14966595743) (lf 14966595743)) (node (lf 105015642841239) (lf 116560312827956) (lf 105015642841239) (lf 105015642841239)) (lf 7449731147) (lf 15839297700))) (node (node (node (lf 368669) (lf 16175194287) (lf 368669) (lf 368669)) (node (lf 57727112241189) (lf 3375457) (lf 57727112241189) (lf 57727112241189)) (node (lf 11658630518499183001628) (lf 139653681234026) (lf 11658630518499183001628) (lf 11658630518499183001628)) (lf 103367511432038939215151126)) (node (node (lf 99516339626131) (lf 8255135803) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906349229) (lf 14227767301) (lf 15906349229) (lf 15906349229)) (lf 70922862583841) (lf 999919527894007962)) (node (node (lf 10404368998033204142098) (lf 3227927) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12550824099) (lf 14362001425) (lf 12550824099) (lf 12550824099)) (lf 44535120437257) (lf 140202699612319)) (node (node (lf 87045020344130017658339344) (lf 3440955) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 35737953542169) (lf 128655075131446) (lf 35737953542169) (lf 35737953542169)) (lf 53331750412361) (lf 16712081641))) (node (node (node (lf 1302673) (lf 111225898279995991999184944) (lf 1302673) (lf 1302673)) (node (lf 97318121824393) (lf 3285391) (lf 97318121824393) (lf 97318121824393)) (lf 139100905971869) (lf 1777753)) (node (node (lf 47832446984211) (lf 140203773386943) (lf 47832446984211) (lf 47832446984211)) (node (lf 16040468655) (lf 17046683653) (lf 16040468655) (lf 16040468655)) (lf 7121298999747529801888) (lf 139103053766869)) (node (node (lf 1946378261) (lf 3408159) (lf 1946378261) (lf 1946378261)) (node (lf 103916265447603) (lf 98966247473176) (lf 103916265447603) (lf 103916265447603)) (lf 129206509461699) (lf 70925010313249)) (node (node (lf 3422871587) (lf 3522881) (lf 3422871587) (lf 3422871587)) (node (lf 136902151184565) (lf 12885491776) (lf 136902151184565) (lf 136902151184565)) (lf 6107603027) (lf 58830516477995)))) (node (node (node (node (lf 1335443) (lf 132507057873101) (lf 1335443) (lf 1335443)) (node (lf 11611185315) (lf 3490125) (lf 11611185315) (lf 11611185315)) (node (lf 67623924883483) (lf 119860995244116) (lf 67623924883483) (lf 67623924883483)) (lf 46734814781461)) (node (node (lf 1543675923) (lf 974947) (lf 1543675923) (lf 1543675923)) (node (lf 102815948431523) (lf 3359103) (lf 102815948431523) (lf 102815948431523)) (lf 69823216672799) (lf 136904298930329)) (node (node (lf 31338296188951) (lf 3326211) (lf 31338296188951) (lf 31338296188951)) (node (lf 132503030849709) (lf 14630469639) (lf 132503030849709) (lf 132503030849709)) (lf 46734143692867) (lf 69825498701915)) (node (node (lf 2214846491) (lf 3506473) (lf 2214846491) (lf 2214846491)) (node (lf 65425170161703) (lf 117659019165736) (lf 65425170161703) (lf 65425170161703)) (lf 14832771277) (lf 1013431976446263456))) (node (node (node (lf 581639) (lf 69826572574827) (lf 581639) (lf 581639)) (node (lf 11342766243) (lf 3490135) (lf 11342766243) (lf 11342766243)) (node (lf 846779546229620890) (lf 131956025983066) (lf 846779546229620890) (lf 846779546229620890)) (lf 119311307415701)) (node (node (lf 1220629) (lf 1684415537855774774) (lf 1220629) (lf 1220629)) (node (lf 7315267629) (lf 11274616837) (lf 7315267629) (lf 7315267629)) (lf 140200551866527) (lf 122610379350219)) (node (node (lf 7969714099905612644488) (lf 3211535) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3959873587) (lf 12080021521) (lf 3959873587) (lf 3959873587)) (lf 14430036163) (lf 123710025195727)) (node (node (lf 12819095703) (lf 3473717) (lf 12819095703) (lf 12819095703)) (node (lf 855785096552530070) (lf 128654940913716) (lf 855785096552530070) (lf 855785096552530070)) (lf 100949364644900102929465414) (lf 15637995687))) (node (node (node (lf 1417361) (lf 16040943823) (lf 1417361) (lf 1417361)) (node (lf 57727112224777) (lf 3490145) (lf 57727112224777) (lf 57727112224777)) (node (lf 139101174472891) (lf 2064632) (lf 139101174472891) (lf 139101174472891)) (lf 119311441748167)) (node (node (lf 117108525703317) (lf 16980345020) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719399) (lf 14630469637) (lf 3288719399) (lf 3288719399)) (lf 96716463925156082222497824) (lf 53332555816989)) (node (node (lf 120407194837147) (lf 3375385) (lf 120407194837147) (lf 120407194837147)) (node (lf 31339638579221) (lf 15033171985) (lf 31339638579221) (lf 31339638579221)) (lf 99135754527527676485877768) (lf 9371954918371161129118)) (node (node (lf 123708011454623) (lf 3178813) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115288719541) (lf 139650191573046) (lf 106115288719541) (lf 106115288719541)) (lf 62127843418185) (lf 16175145129))) (node (node (node (lf 1433735) (lf 111225898279994892218925104) (lf 1433735) (lf 1433735)) (node (lf 8560118009301034123428) (lf 3457393) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1564735) (lf 53332287348809)) (node (node (lf 84023517546408279781031942) (lf 140203706269886) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819226791) (lf 10200743943) (lf 12819226791) (lf 12819226791)) (lf 869299194036617376) (lf 123709890928845)) (node (node (lf 6241394717) (lf 3244321) (lf 6241394717) (lf 6241394717)) (node (lf 99517816152213) (lf 10201137176) (lf 99517816152213) (lf 99517816152213)) (lf 1053955576194228418) (lf 106390194929471084095537184)) (node (node (lf 11208532131) (lf 3227973) (lf 11208532131) (lf 11208532131)) (node (lf 106115288604825) (lf 123158187999296) (lf 106115288604825) (lf 106115288604825)) (lf 5839151171) (lf 109412288176133265261412394)))) (node (node (node (node (lf 1089541) (lf 15906726061) (lf 1089541) (lf 1089541)) (node (lf 12148088997) (lf 3539279) (lf 12148088997) (lf 12148088997)) (node (lf 94905178124557991190806554) (lf 16644735060) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 102762089264516544363790356)) (node (node (lf 3422773267) (lf 1007699) (lf 3422773267) (lf 3422773267)) (node (lf 129204361715875) (lf 3473791) (lf 129204361715875) (lf 129204361715875)) (lf 106115691405487) (lf 1117015867454570648)) (node (node (lf 84628054252200188107210772) (lf 3482023) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 106114751766697) (lf 15704342535) (lf 106114751766697) (lf 106114751766697)) (lf 11953868503918561476612) (lf 53332690001951)) (node (node (lf 2080595991) (lf 3260715) (lf 2080595991) (lf 2080595991)) (node (lf 93696104730989123407855638) (lf 131952670539816) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 15906611405) (lf 1594332548849745954))) (node (node (node (lf 1630343) (lf 69826572574767) (lf 1630343) (lf 1630343)) (node (lf 100617059360931) (lf 3440987) (lf 100617059360931) (lf 100617059360931)) (node (lf 35738222026797) (lf 128657893703776) (lf 35738222026797) (lf 35738222026797)) (lf 972894631594852500)) (node (node (lf 29139004497941) (lf 16711876792) (lf 29139004497941) (lf 29139004497941)) (node (lf 11611234469) (lf 12214255621) (lf 11611234469) (lf 11611234469)) (lf 9371810785588751548590) (lf 121510733373595)) (node (node (lf 7969822190145161560200) (lf 3326223) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3959840787) (lf 12482723857) (lf 3959840787) (lf 3959840787)) (lf 48933166964805) (lf 140202833862871)) (node (node (lf 1318945) (lf 3408183) (lf 1318945) (lf 1318945)) (node (lf 1515577) (lf 139650057355316) (lf 1515577) (lf 1515577)) (lf 16040730831) (lf 15570878630))) (node (node (node (lf 1679517) (lf 17114718415) (lf 1679517) (lf 1679517)) (node (lf 89464347790445215167578120) (lf 3359083) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 139100906021037) (lf 122609976631447)) (node (node (lf 7822122132367603810436) (lf 69826975096895) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449468971) (lf 15704342533) (lf 7449468971) (lf 7449468971)) (lf 96718788228421268019740704) (lf 53332555767837)) (node (node (lf 102815008776339) (lf 3490073) (lf 102815008776339) (lf 102815008776339)) (node (lf 31339638464533) (lf 16107315312) (lf 31339638464533) (lf 31339638464533)) (lf 58829979639883) (lf 53332690051161)) (node (node (lf 7084274890716363292816) (lf 3277119) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 106115288719529) (lf 117660227125306) (lf 106115288719529) (lf 106115288719529)) (lf 101553901350691461298487312) (lf 61030211084387))) (node (node (node (lf 1695919) (lf 1085498367919587536) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034107016) (lf 3359091) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 69823350956091) (lf 53332287332377)) (node (node (lf 118209782161559) (lf 70927023611969) (lf 118209782161559) (lf 118209782161559)) (node (lf 1450033) (lf 12214255623) (lf 1450033) (lf 1450033)) (lf 5033730115) (lf 139103322218653)) (node (node (lf 10805813403) (lf 3178789) (lf 10805813403) (lf 10805813403)) (node (lf 846777897163571348) (lf 123155503644696) (lf 846777897163571348) (lf 846777897163571348)) (lf 6241755211) (lf 123710025212121)) (node (node (lf 12013854883) (lf 3227975) (lf 12013854883) (lf 12013854883)) (node (lf 7084382990303170461848) (lf 16913006656) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 14430150867) (lf 130307900137643))))))
set_option maxRecDepth 524288 in
private def p2223028 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26cc48d899119ce0992675c331004a008c1b48363115e10f45678ac70d0e33a61f188be99cf089466b8abb066233a4673892519d611dc26683bb07c62b1a674c2ff037e33a2675c2ff037e272c20c8ce98876134456383e309f127fe6688996800b2b4c1478119022e067c5558027004200145528393072a08ac6758ae7159627fc446889f19f6246c5028ce899f7009c0128023136628941b4862315762b3c34387cb19aa23041f78ac693ff0bfc56981bf00922aac0138025004600840028001154a33f4036893712722424486896513fe0534299855514062814492891b139626cc67d841899fb0bfc0df80250046332c5018a05124a246c4e589b319fa10641b18ac315763354563845107de13e267ec2ff037e00940118cfb8876134456384f907de2aec1b48cf5915e2b3c672c68719b31f2c45d4cd19242282a20bc81b11a910562548aee851f33440cf82dd051e105c20784150822089408c811701c601245558027004a008c0018001154a33d455f8231130e26244c58909121a24444b2893912a2053c03680f70e4a17d466c87c515ce335c55d8363136226e44928921145e28ac672888b19f3188c56788bd11760f8c3488ac7039a2b6a67bca33151e2a7266cc025004600841328991123626cc66c4cf5844a046408b81bf155a2a9c0268aab004e00940118021154a03b41cc8ad319d61f145738acb0f8e2b8c3de87bf106a212c427852915de1d9c4268081152e24944d88a0306c6154c55d8ced00da24d44828a210bbe0734679cac719e30fbc45e476791ca23b43b38cef91761a2c56d4ced8b9a173c56d868b0e821e5a675caab004e00940108005154a09944cb892114162b2c674cccb0aaa01b4299893919c32a2c4ff4cd1833e0b74147840f082a046408b80e304a633446704ce7804a008c4d88cd986c6336455d4ce1957e0b741128aab004a008c0018aa5046233844c44ce58c96338e29487be99c3243449c806d15ce335c55d83631366246c5028ccb1595337e457862299a3067c16e82530232045c0768cd115cd33762f7862299a32b4c17f828f081e10540df8aab004e00940118021000a2a945658cdd00da24e448689ff0a6633442aa4cdd85fe06fc012802319963346502891b13660d8c6688aba9997009c0108cca99a333546684cdb88ce13e266ccae719af0d041ee83b899ab07341888adb15c61a2c669c7cf1175334656383ef09f2333e2338aea999b119c46a4ccb8aaa16942ac428f809601240018001029a0a3c4b4899f94de267a664c59b00c5331e34b88be995716446554cc58bfe1a1c3334cc3865e2a5c54e8925123a26c44f289c106ce136c089839e99831eb43d5859d1052018a65fc7ad0f5616742934cb58b9232d265ec8610b92020265dc2a3101132e611b87d30f7d32de17d884d0101297e54c8a5e996b0bec0404cb38ae60a8c00e4cb18586018a400cb59188a200446b846115ba117c0318caf905e234a656ca99131d32ae2c988d2993722ac21386c885270a4c21a4801900230fc62288cb18661bcc5ac8add0dea018c22f8c9a994f21444784c9b988a232c61986f316b22b7437a8063191f20c446a4c8396fe030c5da4c7198e20022400cc831002311a644c4b70ea623e2641cc451936320c15082a305362d6458e8add118e322461985730ae215ac647801d0102018c0b183510dea329a654c0b706d120066418c9b10020a845ac8b1d195212dc04085c311e132a66418c9b100223ca653c43303761b22652c1630d91326e6228c9b1036200a650c0ed073d326664c8a2e9937320c64d8ca11889328e4798ca18ffa235264dcc9b1889327e3a7874d0101326e64182a305362d6456e846108ba325c03188d30b36326c6214c9d923628943104c9b95ba325264cc925144532563d787a90fb2088a647c60f0c1a0072646c6f300c5320e6418b59163a2b746468c47192a321c4048c99086e10d41a78351191e007264ccb1d16b232346238c95190e201456e8c98992b32346238c8316b22c7456e84b7086a10e41a78351003a32544038c99988a325e2308c76992b2d6456e8569188a118422f8062991b320c5ac8b1d15ba231c6228c33191a15cc644843719270d3c1a8801c991331142308c88991b201c63b84610dea10dc45586cc9917201440482cf0b26018a641cc8d03062d6456e8c83191532365ac8add191a05646228c9198ee2352646cadd163a32341a7842d003a324c6198c91118e06d447a8c4699272d6456e815d190631fa646cadd163a2d6421881b3191a20144048593191e0074648815d0ae2018c04082cd05ee080a648c167030a235c6224c8f96b22c742b9856f1866020446384b5188d32360d98b59163a2b7417d808110b617146238807118e3114619815d18ed322e622880716b22b740c1845f00c616444698c4499132d6456e88c7188a30cc22f856b00c5321e42e885b0101321649b892b80a624244954c8398ee3112640c905017a240e481800898ff15cc4034c7d8012014c4818a91125131ee548890298f32a644de4c77904620840314c75868611442194c739166123c4724c7180da241c549893698df24dc0364c6d8a12200a635c6090c160072634c2370f7d319e07f866898cb08f43df4c6381b218fa630c21f0f59317e60f8c2d0ce2310a62ec02b014a06040b2806f00c5) (q (ReplayFast.packedGroup 6 0x45c0cf814101c60124012802300420004552876f157e03dc4a5894d129e2414484890d12e626b44b28939029a053c43588991136244455b8d49158e0f8c6a18abb06d226cc4dc891b12422644515826119ba1f145678d4d8d0e23026a5c7c7159521ae025804915560094011802112222adc6a48ac703a6347457787171a962aec1988369136226cc492891b152e2644476825b04c221ac16d83149a9734745778aad154e2aac0128021003e2a9466b8d2b048a090c2538c6b0102168c29c806d0cd21a1c5678cdd14462894492891b152e264447682db04b534761f184a9076e0eec45582451a39352620481bf155a009401180210992073456d8d2f19e62aec19883691366246c4c88cd504b533ce3458aa7003e0d0466b83dd076e09141218cf29a8f0f7445f4cad995a2a5a488c3e7047a1f4c1dc89110a6e319266ec02700463372679c4c318d61d04333476f837e2ab40138025004600843b78899113622cc5778cf3156e34bc56d81cd158e350c55d8369136626e448d8921132228ac13086231a8b1f145678d3f8d0e22ea697c68b0e7e1e5c33587930b76165c45d87cf0bd133ce013802500461f4c6988abb06d226e44908a2b0c462b3c3438d2911822b6c1fc8d2e8edf34e455d876f156e33cc1ce88a71a7e2b1c6a1c3ef1a861f1445e4d43804e0094011802104c2264448d8a250c4634426a0c7cb118134fe0138025004600840e68cd515b6096c3458991132e246c4908a251416188c56785ff0cd214a456588bb0f8a1552679c025004226f4492898f19e534f6012802119e7096c1308cd50f8a33ca69dc7d31a6134e60128023065e0da469bc39d1a6b31e44d84d3187e622f2697c1cd158d1dbe6978adb039a2b1c1fc8d3515de1dbc196832f066e2aec5618451043e0df23b7cd2f15b6009c011839d1a6226f44e08687124a24745678a23153a18943b7876311cd34d66978adb039a2b1c69a832f066e2aec56184a318e934d66978adb004e008c1ce8d31137a1a1c4928acf1446189431186d10da617ac56b8d338e921b22697c68b1a620cbc6974d31804a008c1ce89bd124a26c41b48d2f9a1a2aea696c7110ccd34ae1a083d7076d34a62ff86850e7e199a20ac4150775349e3a5866c9a3b2ab45538d1d0ea21d4c0404d1d955a2a9c33685390f72020425688f69a2b20d43de400581c6045c08c80051a2a03b468e87c5157e2adc5738d2387ce22f268ecabf0c8a2adc11281bf022200940118ae707ce335c1dc8abb06922b0c68e83631366246c5028d229a4b15cc3674d23804e00843e98c651a4314a468fc55515953476556801f087610f45758ac7117e235446b84f90b3e0c7c03186ff0e061a6a4ddc9231375346e3a488f49a3320944444d1788d2018a68acad3000a2adc5738ced8fb233b2689c921145534465678d0f8d0e22fa686c3f3117d342e29486689a130da4683ca2b1a0b29644dc4ced99da2b1c67fc3f9117933f65028cf9952a2892677c3f3118133b60e68cee99cf1a2c45d4cdf8bfe1a14333873f0e6a2bbc4638ad693132a6454b428f951e29d2026c7490cd900161128119022e067c0718027004a008c124828f000a1f1402680ed157e2b9c66b8abb19be2624446889f11420da44dc8921145633e24c4c5a3044a335c55d81bf02822ab40248aab004a008c00f8001154a2624561814d069225941dc83bd12120f8c23b84b3126e2b1c577806d039a0b8c56d8ce7152e24944d8836308762bac658c8d7086e235437f859f1961339e45888ed11ca1c4439388fd15ae2b8c57586e90bc61e524c4ccd7157606fc6828331136226e44928921139628ac2ef8ac7039a10f456d89890831337e66b8abb037e009c0118cfd19fe2b1c56181cd087a34141988adb136226e44928921139628ac4c48419111a227c3118acf13171a4445d498999ae2aec013802308ee11fc57788f511761ce43488ad7159e17d466f4911954e007c1a6834b00391d9e5558003154a01b4118893900d72a2c4c4404d800a1f141478225022e067c0718049155600045528ad315ce013455f80f719ae25344a7895115762424486891112ca24e44c5814d029e0cc467588cf136224944e5806b00da0b8420c843d158e177e1f188bc80d7000c552806b046101361128ae70f8a046408b81bf155a2a9c0268aab004e00940118021154a0e4c1cc839504562b2c3e38ae30f7e1ef42948539106a2114425884f15be2bbc04088c50ece2a5c49289b11406154c676806d126a241451085df039a2b1c1b6c8bd11760fbc3438abb159e22bc1b44005851e09241128117037e067c071804915560094011802100022a9400280ed157e2b9c66b8abb19ce09944c78991124a246c54b89b31a0a2b0c0a6834919fe25941dc83bd0b4624241f18477096624dc5638aef00da0b8c1b188b109a6239444688a106d10d8e1b1889306d9341666b8abb155a0094011833106c610ec21e8ac715d60f8c67e88bd00fe13e43ea88d510620c9a681c14d119e053a673cabf05ae000c5528ce70461340649289ca99ff0d2467d83bc99cf01240008987121225940a6814f119e339a67ecaad154e0f8c1dd84a7094a020267dcaad154e12c42578080800b0a3c1128117033e038c0248025004200045528ad3000a2afc07b894d121225940a6814f119e2b9c66b8abb19d6) (ReplayFast.packedGroup 6 0x181c699461f8c3e2244312411792ae24944de8d6d15d6050408b8aef116612141ce832d065e0cdc55d8d63158535b60cf8399072a256c48e89e912ae249454b804915560004552811715de2b9c65b868b15b623fc26f88e711ca0b5c2da87171ad701b40a789371ad32a4c4b24cb792ba247c4ca88bb19471354553c7d9156d13563e280250042099418ac31102331f3c5714117955a2a9c47988f50ea61d446514005833e038c08b8119000a0c5407684d5196d2b7e56f84a9093a359e5778c9f91922b0a56fcaeb155a2a9c6b08ac3119223344678aef15be2b5c47988f510ba327a6b0c34908ae10ca681c0490002340a65bcac7157e32dc56d8d6115cd35960128021117a1f141308911156d35861f18027004a008445e87c50fb21f545658ab715c6176c13089ff0ab109ae1f188bd155a119c1a08cd706fa13e413582c50faa0c9a6acc2711ac935462b986cc996f2b1c55f81bf00922aac000875d03a625cc4828963029a35445738aeb07c600940118cb7117e2aec3488331159e22bc6b04cb7955a2a9c25284a70102119c1a083d709f20df41dc82c504ce0c9c41285e30f9232dc43f4d51958e2afc012802315ce0f8c66784f3157610ec1b188bf1ab21a446a84d3d8c9616cc4714cfb88ce0f5c27944d5862a03b455f80050232045c0a080e3039a2b6c26a8ae71ace2bac69e8cfb15dd359e450888d004a008c6678abb1ac335641b44cfb9192231c4628ac315ae2b7c67d86e90e6e15c436544d5839a2b6c18a80ed157e001408c811701c60094011802109aa11dc26684cb1ac22b9c6678abb115e0d8c56789b30d22246c45f899107ce359612d8ab69ac711742194d6188ee2b6c012802315ce333c55d8d5906c532ce1a483b689ab073456d84c9062a03b455f81bf196613545738aeb155a357c55d88af159e1a4437c88bb0f261e643ea85bd0bd233ec02f8061105e11c446d4d5f87ba35763e588bc9ab70dec3d744d59966073456d831501da2afc0028119022e050457384d515d535660128021136626e448d8921132228ac6aa8acf0d2222fc45d83e70f8a355e1308ab69aab009c0118d2089ab038c01280231a7a2bbc26a8d4b15760da41b1832d066210ec5618cb1955a007c6584d4b804e0094011802119ae0f7445f88bd0d221f1456785ed0c46289448d89911a8b098411e8ab69a7b2ab455384b90976020469cc7431a5f217c4784cb3839a2b6c18a80ed157e06fc0718aad19662b9c6678abb115e2bac56786910df222ec3c987990faa16f465785e899670c540a08117023200140768abf039a2b6c57380e3199e2aec6598aef004a008c26a836306d210ec21e832d08662b0a26ac027004626e44908a2b09aa2adc1f388bf0d222b3c690c5ed0c4513564dc8921145626cc48d89911362249454b88b1004e0094011802104b6098426a87c511ce22ec324869119eb188c5674ccf86820f741db4cb3955a2a9c47a88f30e861d14651c861010131ae48f8994882722a44d88a9914fd0c560df819f0282038c5568aa700922aac00f8001154a2b4c18a8ca308ee104c561814d12ca242449b894d01ee333c5638c6b15de231c462849515d62b5c56f806d08ae181c2d18433086a0d441508cb301021d2c3674ccf994634bc5734ca3862a2b4c0028119022e06fc0a080e3155a2a9c6678adb039a2b1c6518c8715de232446388c515862b5c56f84a1093e181c04087470ae21b3a643caad154e128c25584ad15860204466875115be321c4784ca3912a22346358aef11922b0c5758c7508ae2aec2198d3906922afa635cc6b15ae233c4658ac315d62b7c22b8ca30869333e450889f112a2234569819f0282038c0248027004600045528ccf15de34a43b78acf0c46288c49289bd073a2afc07b84b3129a2b0c48488cf12ca053a667c8c715d62b5c30386e90e6a1b223b7c73f11e90c5656981bf0ede11dc18a8ae71a5e2b1c6678cf51575333e1f78ccf09e526b64188062862b1dbc23b8ad30232045c0cf80e30092009c0128023004200045528ae71a5e2b1c18a8abf01ee0f8c695894d076e2aec484832d11560da44b289b31372053c48d8921140a28ac66e8acf0d0e230433487c51a410c565638477000a046408b819f0282038c025804915560094011802100020e4469e8aef091e1254561814d18ea258c55d890506d226b44d9891b1322244455b825b04c2352c18a4d3d837e0094011802118d62b5c4888ab71a7a2aec1b489b31372246c49089911456098466e8d449a7b34f41f788bf13221a1c48d8acf144a3372697cad3037e038c55681cd15b6354c6978aee9aa7067c0248001154a11fc242814d01ee2594549894c9a23212c4794ced8a6e19b266ac70111a531ae5568aa70c0e1d2436486cf0cda06f447c850d0b22170464385768edf2b4c0028117033e038c0248001154a2b9c3b7888b112633b455b8d53073a2afc07b894d121225940a68cd5158e0f8c6358abb115e3442635caad154e007c66b8d2b048a090c2538c6b010214e433685cb19e71f2c3dd4cd5881206fc5568025004213240e68cd515b6096c6978cf313222aec48d89b319d5354e4de8925131e33b455b8025004209843e28d3d11762aec3438d51915e2b3a6a7c989136135266758aba9a871f64460491187f221ae3ec88bc8edf2b4c57380050232))) (q (q (ReplayFast.packedGroup 6 0x2a96013802300420734092895912b6246c48e8a2513d2187c26d86d10876235c575499991761f142ff86690a52009c0108a091a3d264e294866c92cb0f74460490982c610e245bc82700c5045e23388d6800b248c4cc4003951e264a000c0e3000a000c00080ed157e045c573814115be2b1c49b88a1111a00940118021024a25644ae891b123e26cc4ca836919d62aea08bc11700032b9c555819f0006340c4b28909129a2a9400080f715a6001465b83bf079622da65bc8a1113e22340138023004204944ac891b136628943118acf0d0e32dc3b08ac6996719bc45d4aab81c6000c5698acb0d061a0456d8cdf159d000e0018ae6954f209c4444963904a2352024c82b1af1000e0028003022e03b455f80e3009211dc6678abb12c62b1c1f1825b1586102c45e8271151b0f44553496388ee05041e782710876102c5618349086524de1df83d3116d0126071819f000a000c0768abf022e0124486c3bf1ab910364868aba85b735545674049804a008c010812512ba247c4ca8ceb157609c421d804915de2a3456383e3095213c41dd82ff044a356445e40498042008c092895d123e26544ab8925152e33ac55d827112b2246c4d9802512c62b1c1f1804904b62b0c2068369117a22fc4578acf0d221f5456d88fb15c5096e24e8cb2809322c40248aab004a00840008aa511ce0b6c472872f0e4e20d40a78965121224dc03682e3107e096c5718ab70f9e351611e87bc99d700940108cd707ba089445e87c51a892a360a0843b13ae2b0c21e8d5f1575275e1a484b30865258e0108023024a255c4928a9712b624744f4814112c623fc5758adb13ae2b0c6af8abb087a09c24ebc349196210ec22e89cb84e22aea4b1c2db09bd254e38e88b111cd0b6e0248aab00022a9445888e711ca1cbc39382db1ad5045e33d8aca80971d4469740038092067c0008aa5022e0e1c07b894d121225940a6800501c62b9c00184770816333c55d804b04e224561df890d87a222de4358ab6871b26245274271804a008c010812506c60e3c4ac404b81c6045c573800315a619bc45f83e3158e354c6bb400395ce01240cf8001154a045c1c380f7129a24244b2814f029a2b4c00280e3004e0094011800300960efc1c68ac7117e1a2c3438adb159e1b4c30f8a251456246c4908a51137222dc57784a9199e0edc1dd8abb065a0f44457836b117a2adc21d827109e122de38b877711f62b8c225c7cf11790e4617b8080871b0efc0138023079e0f4c55d8ab71a8e22f434586870fb62b6c5678acb15c61b4c30f85db1202046e513877d123a294a025c027004600840928959123626cc5128ceb1576351c345868715b62b3c369861e80072b9c024819f00022a9408b838701ee25344848965029e05344a98915151a253c4868939133a0014071866f023633a43378ae715a60e1c0258aab00062a945638d47157633ac198843d136226cc492891b13962a5c4f3841909b6135c16a806d05220e3445b88fd19a62b8a1c6cd770e562104476438b871e279a08bcad3000a067c55f8117158e0e341c583950722112c57345a98b52238a225cac7004e00940118021089604944ac895d1236247c4d9899514120db43e2826115962adc2ac83f90fb622fc571868b0bb62b6a225cac7004a008c3378d731576355c4c8891b13660d8c205804b009200040a68963120a275c2254d578cde00940108acb0d062b6c67388bf0f8a0fe46ab4d7387de22fa3b0c02500460da445f83ef15750e3e54a89b2871b00140cf80e3004600841c78d73071a0e4c687812512ae25644ae89251236247c54b89b3144a28243b08aef15ce009c0108acb06da1f146be855515b614a439f868b0cd50db6012802306d935f601380210f8a35ee3e785590bb62b8a3b0c76115cd257e39a86668ec30894013802300422b2c4af8cd90d161a1c56d8acf11f6187c571876b0ec21f3c2a988ed0a5220d43e0495f804e00844af88e715b61c443458ce70cd61f1429485549a1f2b9c312c66f19b10e3e0718027004a008c010888b1132226c1c788b315ce2bbc312812512b2246c4d98a2506d2188c55d8acf07de343a6b9c0051af635cc1df83cb156e21ac5734d73804e008c010812512ae2564492891b137a28941ce8893114e188c5678ae70d0e35ca6bdc66f023635cc5734d79905a018a6b9c025004222fc45d83ef07f21f1455d8ab7065e09841ce8d2998f2263a4afc0491556000455288e711ca1c8438b82e31ad50e6652c895e822f2b4c0718117073235cc23b8d531a522bba6b9cabf15a635cc4598d769ae735dc573866f079235cc66288bf11761c443e28d7911ce23f408c4d79804a008454b8a9d124a24744c789c104c20e7455b832f07e62aea651c9bd153227921cccad3022e2afc0718399072a328c6bbcaef0c4b2b2c34186810c4935d65488962994719bc1e48ae71176328c4928a970f9e2b8c47e88e70e2233146b9cacf0d022b2a651c98f194534a647a873f15b61a0c5654625959e34a456d4117957e0f2400280230042049431281169ae306ec262462588ee18945754d6f91ce16d4472462592b624744f48959123628940a08027004618945778ae7196e1a2c3438adb159e23fc30f84db1adb1b44699c43b11ad18964ac891b144a009c0118ae7196e1a2c3438adb159e187c36886d315ae) (ReplayFast.packedGroup 6 0x120c26f4da187e609fa6cfc0bf06cd34860618d209b3b10f426d4d9b8e221b22494c92900a5366638887949b2f128c27a4d958bda24160618620920724144814d9381860d9a6c8c8ad0a2235ec35d88d29b1f0a1c14686ad0d56051c0a585610aba31f26c6c8fd08fe23a26c5c6010d9136266c38d17105633526c3c8d711aa1c0c0244aa78bca2a9a6c2c0ad0211360e11e827c9a2f11ac68b4d818b3216543d44d7f909e09043de4d7d9afa32be37e8cae9afb26b46be41db83b61bfc3c94d7d91a6235437f8d169af732ac2ba4d7991e223d42568cb49aef1f1c6074acb8a722b2a6b3c59b0a4d359630485371aca1eec336884f109a041c0404d65803614dc3dd87bf109e091a6accc090d1630126abc84f110d346e047809316a22d6434587969a07340c41788311a35354e5af88fb16d5352e3e28d49805a347e01787ac9a3b340c416882b1a3732340318d0f88d6235a681c8d311aa11a46464cf587a201040924ceb8e2e30e266fc6070d9e1b1c33680ab0dea0592665c1ab036e13d2646c6f5191932de25488f49963119c1bf4c9f8316167c6bc4c87918e24fa56fc2350771282653c8a08959721343dd4aab90161ea2552c24307712a3629487c293bf11e4112839c9397123c4a949b38596018a4ccc3f511790b6e573890d05b526561df88bc926f1a3c46042db95ce24dc55d82db115e2b3c0008ab309ab1a5466c42db80022acc49b8abb132a2b4c26a8027004222f43e288bf0cde1a5c16d8acb154a2b6a26ac02500460fa41fd83fd157e2b1c55b832f06d226cc4dc891b1242264451584d511760b6e337869505b526560008ab30d1e22fc0008ab30d1e24dc55d802500460fa41fd83fd157e2b1c55b832f06d226cc48d899109aa22ea4afc71d127f22cc24288e6926f0004559891f87ea357248eccf70c9524665478a32922b19bc45f478d953228ba3b8c3f5117d1d9e1fa88c08ec31a3c45f45a9862209922d3c1bf027900060008ae688a301b424c893b14de277a20ac21f081b1f5c3d543958b4e16a218ac34308a20df2135c39509bd04660368919127d000668780e3023203b40758abf000209ac55d8915157e09ac55d88a1111a0094011802106d20c544d989b9123624844ac8991145604946aa8acf0d222b6c0e68ac707c6096c6b28ac3044a232420a426b911a333c1ee8aeb04d624dc563825b0952359a135cccf19ae0bdc11280230042352c56d840d123e257409281bf039a09ac563440d932a33aa000c001077e1034071811901da2afc00083bf126e2b1c45f8111199e0d0445e84a50ec22b6c575846704d60df43c687a311b51d8666784a7094a0d04556875d15d6119c135837f030e078200fc5db0ef5000668780e3023203b455f800101d60c5400f8ac704e30f8c6ae401f804a008c13881cd15b61a445678d5f157622bc6aa8a2b124226e41b18369087610f41968aeb15862ab400f8cb111aa235c0c2859f135909c60138023004204944ab895912ba249448d891f147628944ca8ceb157609c421d8aeb11ae1b4430f8acf0d221bbc56d8ad706db17d438986ac862b2afc1b68761039a2b6c0df8027004a008c01088bf11760f9c3e28acb156e0c541328991132e246c4908a25141615642e68aeb0f321b4437c861f159d0db655f836d0ec333a4563436d8042008c092895d123e28244ca8abf004a22fc45d83e70f8a2b2c55b8ccb04c2099418287668233343c0718ad30232272c1b68adb0d162aac57788c715ae181c4af436d9142227c4468027004a008c01087610d0e2b3c5658623144a28ac48d892112b226e40928369039a2aec56383ef123a0db46438abf15de096c64f47619142227c446802300422a3409281cd158e1d844db89b9123e24844cc8a2b0ee22b3a546c027004625644ae891b123e28944cc8cf482332b4c687811913970efc45e89cb151a2aea4e5c3bf117a1f1449b8ac713262b2c3438acf0d162b6c01380230042272c30f8aa5944a246c5028d7a93971b4408b8aea93270efc45f411b8236187a3b5ca25152a294208ccad31a1e000407180270046008466c868b0d0e2b6c5678acb023211dc48e8ac7039a1dac0928adf15dd24763b88a251456246c49089b906da2afc1f1825b199e35245614771955a009c011801f0c3e1b4457588d711a611ac234882f00c51dae23b8027004a008c01081cd090a049455f8959199e246c55d89b3144a22bc1b488a70c4504665658687159e1a2c56d811915de1dac56380270046247430f8a251456246c49089b906da347455f436d8ee222f41b683ef13951dc65028d7c82331a2c56d8687159e2b2c3b58ac7004e008c0108119132624743b8861f144a28ac48d8921140a26e42ac87c5117a0db41f183ef157e272e1978aba82331a2c56d8687159e2b2c3b58ac7004e008c0108993123a187c5118a251456249448d8921152e281452889b902321c443b287170aa62b5c29486070cd9046647387731136176c08c836c923b009401186d115d6235c21d846708ae2aec5618363066226d420d891d139d264e0138023004204944ac891b144a187c3688aeb11ae10ec23389ca8ed7009c0118021039a2a9409288ff12b22574577891b123e2894504861f0da61dac56b85530c0e1d244c94adf92b2246c512861f0da6346c56b4aab8e7e19ac45d87b311e1)) (q (ReplayFast.packedGroup 6 0x2ce252bc7cd0f5124e649c806c94671f243d4492596aa015402c87070e1637645ac86270cde02a43688b3116c61a1c5a48b510bea1c4c6e589251237024c048891a924b2dac45888c70e2617d4038805715622bd45af8d530bb61dcc5298a5114ae2a3c54a8a59146628f45508dbb0d56238c6f08b3d0ab620d45ad8925115a20246498e249b9723c447a884b16be357423b868716a219bc71d8b451c6e128c59e8b411b760cdc51b8dff1b9538ee1df8b490bb611dc3438b510cde073448087751c76295c59e8a5909660f744f68b411b3a2ce2720c38d0eed38fe52c8a5693df00640b189ee885f22ac2b98c7f085e1b3a71ec5f51b7538ee34a869116622d6471cc1cd1b7638bc3bb4dcb916a0efc1fd8dcb073d38de048808f09520f8c27b4e2f8f1a293a054cb671c5e02a4039806f0dde1be43aa4c7b801231ec4b94e35952e2a645384e33868610ca718c0d9027d38be0548ce516c5342e0718d0a9c5b0cc421e83649c570cbc1b24e298876202c46a49219242295a713c83511e537ce20080d908091dfe3438cd28153016402a80a90efe1cfc3a487068eff37cc3bf8d1916bd1dc634787709c43024c04887cf110d3466049809116c6246e3ea8d188eff016402a877f0e0e1adc054860716b22dac6f98b4d0e221b447108b3d12362d226f0c8c51bc1249603880570036202445683490549246e47d867d1c2a293c528892512362a5c5128b631c52222c44688e3106e389c5ad4e299c4e2d6c462883711c6226430e85150f9622b46f387ad0682380a713c07100ae206c40388ad069238961a582a49c432dac47d8b4d0e223884446889f118a2d6c5b18b490cfa3854528891b144a187428a881b1c471f2c3d44e21916623ec048808f169238545278925152e24fc4738dc11689387e33f8e1d839a1dda70dc0c306d1385633e8e138bb61dca707c32f01862cf41f48b309c1b23f4242893f1c170e74704ca9d13832a3c4e04e079542344c30e4e0581fe0f8409e4df38152016402a870f0e6a1c32054c07300de37cc02c805501521c3c39c870c81531dfc6fa80a916c61b446ae8b4d16a22d6433885ed11721a6c1fd899907fa2d145a48b39166a22bc70187ad0f56209428a880b16be187418887c7145624866e1892114f5380e02b8ab103f6088a054c0a91159380651b8dff94b227126feca31152a2a023bfc77f1beb33645b14df38eb21d6c3748b669b7722d47044d918622098a556c34d115902a65a886d100e601bc57a805900aa1ad4386875b0e0e37d43bf80b3155a02a4057810f1c0a37f4047808d1bfe380409f40a991aa02a45a6808f011a364433a8dba815322ac5a68055156222bc5b18b3911761dc43d183830152037a6c8c08f011a36446ddcb31026e37f46ff4d91969a22ac70585ed0e2202440478dbb1baa030c59c8d9109ea10cc5a28b411c260efc7068e0f167a28dc0768479066e24844e2839e9b23384c1df88d511561c44038805708ee23bc6c88a37124227147068b3d01da0e7c40d8337054e10dc5a04dbb969a22ac7058711144624945178dbb11de37cc6c880c31c262ce26ddca23124a28bc2f68091011e23cc27a8433168a2d046dd8e0f167210f47034dbb916a2d8c59e8dbb117537ce51589211372288c4928a2f077e1c444778d91113622d47098b63167a2ce41f184b306ce2d1421e8b409b232d342f6864f0c9603b42948b3d07521f0a556c6b50166016402a87070efe1c3403780730eb637d45aa88ab169a2d4438886d111a237cc7018b311c1619d40398d911c2a28bc4928a23155a2ce4708c8af1b292ab6518891b147a273433a843b0bda2bcc556808300e2015c233845d06f22d145a082a5119e201c5ad8d8f1c36224c20c8b6308f2384270dca2f124a288c70cc61d1c2f14543d74e158cea23cc21d85ed1c0e2ce47078e13916a2d8c708c3dd1679383e32780ed167a38366a38b629c0f19d445780c31baa341c70340b380de015405981669c1722fc5b14e0981da193a703c07100ae0efc1b38331168210e442a82a69c0b01bc57a80af0215380e047808d00de2bd46fe8dff026e04fc057810f1c030fa45b14dfd8ee22d8a6f9cb4d16a217b43888dfd16622d8c047808d00de2bd445f8df307d237fc09b80af021d37fe02a8ab1015203826fec05700aa19d45b188bf1be6138c59c8471115e030c2598dd5167a37ee5118df9916a03b44928a2f0c9d37de6f183669beb006c00b86b500b20154383873f0c2137ce45f84e300e201bc22e8d47097937c6188886e9bdf1b444694ded8e721e526f5c5ed0c3937a669a839e9bcf02440468de587ce360a6f1c78d1361378641b88e29bbf183c0b2495f91fe257a6eec6ef0d8d376e1f18b3c9bb31a545b14dd7887623626eac5ed0c41374e12187c29ba3090c3df4dcf8dd2235a00fc1cd003d27be2bb86ce9247248c4f74dcd8aee1b326e5c0ed1661372619b839e9b8f0f741a0837c9b8b176c4364dc39202176c43b4dc188ee123c27a8457168136fe1ce824b09b136f623c839e9b771ed41de4db98da214543204db7901623626dac5f10be631f26d9c345068e00724dec9bd1532255a6d8c8cd066e22a26d7c8d316cd0a3e147895a9b5b1ba4377869a9b5719442a181209b53071c05f811e920f2a4c4834da783963216642806c9b4b0cbc1cf4da3838a) (ReplayFast.packedGroup 6 0x179a06ec0930bd100ae01580dc81bf00ac06f40e180560382193c091064d0c9604883248657024419541df811e077a022c0390089078604781e0996b00fc65a410980760422085c03b0215043601d810c848f00f4123410f8076043a293c02f0a4d0ca6048832883c7023c0f14223805a088a0bfc08f02fd3aee0158eba9ca7163c7294eeb86923a8a774c1cd079e136a773c1910e1e3b9603084749dc714e43e1469d8f2a1e3c0ee869c9dc3172c2de88869dbf22042df88889dbb244460f4edb8a0e1efa532ca7914c9338e1128ce29db30d944daca8f1369298654a8a609daf099c3de4ed5903a200c2c787a89da706d42194c9f91aa327c46b4817902e20640314ed1853610c249ac93500d93b3e2ab855909fa147a171c2e505c60e72766c4971d971c8c4734ec983f210c2498c053149624c2763c7270bea192a762c8810b32221a53bca7714f22952761c32f116a03b41e283a11c02194a760ca090aad241e483800893ef2a2c4fb42d985b20b5c1ce4ebf914e36ea4faca9313e93af622b88d49d7702940c080e09d7307fc0fe84309d6f0a9c2184eb581da2de2759ccf71b753ac641a88f89d5f0a8c2184ead843e0c52755c607115905fe0d4817f03c13aa60eb816103793a9e2fa8c169d4b089407183ba991710e42188183191522de41488b693f72a444fd4ea3847a0ed2750c337091e106a74fcc7311ca3a7623f8bc29d373a6c45988b518613a6e5e488b117ad3a665e088b517bd3a5e12183bc9d2b180437788d71b1628be36382cf030632ac03144c19126224444580ed145e3a4225fc4c100f612fa749c73111cd3a46076867b0ca13a3e5cd8c41188e2f8c188847f09b13a362588cb49d171c0c38080629d131bf437f80629d0f1c6c3bd85a50c953a1602f806108e13a0e3388dea9d030e041be818d01bd347e25380fb076d32fe68f8cbe9cff16642f34e7d866e39ee23c839c9cf30cb44564e778fb634c2540ca81115139d610a87aa99fb33f42aa4e739cda246c4258e4519a61f3c47987530cb61f041c8c03d072139c64298e6f896a23ca736c751194d39ae015802f0c7d39a63ea87b09ccf20944694e65897623d2731c8d311120644730c2c708e1397e198832f178139762ff86870c79396e59380809cb306dc3364dfd8032006c72145118d921b2c28885769b6322d46d88dfd1b7524d654889349ca714242bb4e0f805606340244dff915237f43254df5805600bc3204dcb80da03cc49d8a6f12a136ce19883649b5b0cbc6504cdf862221da649cab115ea36ca513ca8f144d1ece3e587b3117528ae1a488ac8f672d9c48d83af01661bbc5a687cb0dd2191445e87b3115e2ce41fa869a8f671f2c45e87b307ea0ebc3228dad01651ece36883af01661ba45ac86ef169a1f2c45e8b5f0bda19bc3228b390f662354405869b0cde015c5588af500e60fec1fe8b49168a2cd43e383111b8629d45478a270c3a14543d68223003607dc29d87be8f670efc1d780b30dde2d342f686d1087623443d487ab0a2a081430e8a2b14b226e41b18e0f06c90ebe05980a900de2ac457a8b510c0e2d8c5b38df50d1e1ecc33688ad1b0a0ec466f87bf0f9e0eba3d9c0b316a2181c0548ab115ea22b43d986cf1ca614dc64947b381662d443038b670dde01c402b8ab115ea01cc02c850d0aee149c3d9881b1b951ece039850d00b215dc3d987fb0f51256e547895a941737fc5054a07951e281a4e3c9f1138d372e4568803100a15cc1008dca9caf038c3364e55918a2392729c06f00aa3946058816499bf181c336810506920d2c66f857300390ebe0388073115a0ec41d787c311ea218a727c0190a6e04243364e4d90aa23c2725c3411159392641a88049c8f2ac457a8db31159391642588f09c870d4c4564ddb9c4a27aa6e0c091011e11dc6e08ddb09ed388641a8e209b8302440478dc09c2719dc7094e3b8f961ef2712ca7914ed37661a188ac816702cc6fa4dcb99260a9268dc347115924962ff8664816702a4492875d0166346c5b14d53843e34163e687ac944b28ac68283668e1b11fc47240b396c6016402a89250d221c3434b8b31169a19bc5aa80a900e201bc512888d1116223c44988af1672336c5a28d5316d623c447a883508ee357c59e84bd01da0f241a1845d073e23544df880b10362a545ad8a610fe622b414080b3086d354e2fa8727152e357c59e4b41923a238a54bc0ed079236ec2428a2f9c020e7a512cb6300b2015449286910e1a2d2434b8b31169a2d542fa866f00e201bc3688d5316d6231c4588727144a2ce466d8b451abe2cf426280ed079236ec2428a31146e2a5452c8a3d138a1ab41cf8141065a0cdc6b18b40944b22c40618dd50f96288c5128a99152a28bc54b89591b76192c59e8529117a379c1f187bb166a2d1441a8cf511c6133c4764d53924a2d8c34b8b3100b20154348870d169a19bc05486d111ea11dc6a98e37167a336c59c83c51b95336e048808f07de336a6a9c92500b201545b186910e1a02a447a84770d2e2cc45a686450cde01c402b86d1168a354c5a084b3167a0f246e58b390686117446a881b115a02cc21b82a70c23005c00d86109b9703b445a80c3065e37541cf8c791445354e5a280a911ea19bc038806f0da2102425e8d531baa28ac52c89b91abe2ce41e7843d06620d9a6a9c0c31abe)))) (q (q (ReplayFast.packedGroup 6 0x2b9c5508e3f153e38943e287c918a2303c70985db0a5a1b5c36a886d18de203c4954f7f906a20dc3dd87c918a13de67988f789efb0cc47988f7b143217d461c4f7b95363de6473847f1eef238c41a8bfd1eda37846288f75904a1f243d4887f0f7614947b9c5bb0bcd3dc618388749edf124c2488c849edb2ba45b18f4518953dae5918de117923d9c61549478192243c4a34f69964637845e58c371ecf0f8c2254f658cee30427b1c67717593d8645f83e307d22dd27afc6951ebb0fa445f4f5b81c60eda7accde10f9e2ee27abc14b18f93d564a680f29ea71a547954f5186621b5c36a892908860dac6d9809707a203227a7c2ff037e13da7a6caf116d6313c7a28c009e97176c2ab4f49891e3ab45e78ac1167a3d127a3c08b010e1dea7a2cf2f0e061c047a1cc771a2e23524f1cb55002a004400989e29e8338fc3258f3f93f61dca79ec51d001227e24fdc5030b4a187429e858113f53cee1988a189e7327c452f8d8f0fe53cde0cc809b02da053279acc2311623052799c3e911793cc646488cf18793cbe46988d708d631da4fdc51d13e627ec2984f2d929e24e2795c3fb117d3ca65918f2794322a6a792c80b11a53c8e0e7891712f13c860048a009e3f202c6f74f1d97661c4c5d84f1b95ee2cbc5bf8b7d1e3317bc36987730eee0e544978979039e05b40b986ad0c423c5e5138a3e9a9f353c4734a0f9ad231ba2b1ca0f0ac53c562fa864e9e272c9c788c8c9118e2f82787c8c9164d3c2e7858f0d18661c9c6134f0d8e2e1c746124f0b988e30c43898c3c9d3b0cdc1ce4b279d3a2c9a784c7510ea60052645c2a319153c1e2ec85d319093c1606d846506fd3c0e07686529e0306bc0f04eff8a4a1eba77ec2f505f2080a77dc2410f853be65e98be91646316277bc2a3102e201277ac81710053bce03f85c31de3202454282a49ddf171c2e185129ddb00fc01d86689d9b309c5bf8bcd181219ec6dd4ead88fe123c5e14e9d91ce2c8c74e4e4f96462f446f08bce9ac306d40b24b2b80e601bc3ac4b2797b224fc5e04b239166123c4734b1d8bb601042ab4b1980f61d6258ac34511592c4603c80750eb12c3630188ac961306e40854b05913e22843278b019c020e8257ecc43170a1a0c6074029811a00a257acaf5171a0f245b64af587a60f1c5b84aed95d22d8c0314ac596fa03b45e54ab18c7e063c31d4a99868e18144564a8981521bb45444a95820a0eda549cc43185a19e45c24a9186a600ec01e83ba951f00fc01e87c295172f4c51b81fd07692a060fc8a8095131adc3788a8500c52a1e23c83c709b12a1640182c310112a0e0e683d309c12a0615f822294ff328c26c4a798c12393a537c7b311a50076572801c94bb2b545374a5995a22972525cac914b1290e5608a4a947b2bb45214a3b95ba28f251bcae91475287e5668a36943b2af450f4a1b958a28724f1cad91435020624e8d6080732ac44f14029805200e2022c0290089010e04280310085005600a80808027004c04040118022020200ecb23003929be58a801c94bb2c4400e4a5996120072525cb010039290e595801c947b2c7400e4a3b964e007251bcb0d0039287e57e801c943b2c1400e4a1b963200724f1caf5003901de03b801c80eb01d400e403f807e007201ec03d003901e603c801c807700ec00e405393c6014a004c9e3001125564f189549293278c4a4406d949601b2489ca4b122524be537892e922f29bc48b490f94de243a485ca8b1215272654589c893032a2c4c0494f9516253a4a2ca8b1289249e5458926941f2a4c507499d952626724eeca9113b9266e548899a930b2a444c2494b9522252a4d5ca8f135507d654781f494332a54540496b952a25aa0beca9502f9285e54a8a3c939b2a544e649a9953226a24f8ca99147525be4f8896e857b27c415e493d93e224f20d3c9f1034d24ce4f8893293ab27c44ea496193e225824d1ca59134525ee52c897a814329640504a1594b2290a509ca59146d269653c89a492fb29e44be496d94f225b2454ca891151284654388a893572a0c45449a994fe22a24d3ca8511511e7e52e879e8b6f287c2db49a5943616da4d1ca1d0b6d268650c85b68b1b28442c6497d942a16324bdca170b1925c6509858c85cf26a4173496f93560b9a15ec9a7057925b64d282bc92d7268415e494193460af20fac97b03e924f64be81f4834f25c40d3493b92de069a0bec96b02f924ce4b6817c81432504050406d927a01b2497c93b00d9014e4998052925b24b40294917925e014a004c9170011244e4898008921f243c004490b921600226c7c8cd1b1d330e1e28cc2952f22d454b4e0d916638326b2c0151ac9327e0478c9e9c9f005472749ef8c1e27ba6bcc03f1af13a5e4598ecc9d2322d47484da9879e36a26c6c8c91b19272e46489ca9d1b00fc7464e7f86963a5a68fc3e11a3d358e1a18d62997b00fc65e40f5806603d20e7c087039d074e04381d283a3021c0e840c980460322639c8c918e50c4e044831284230094108420f804a083a07bc03301ed03ce01980f2845f00d41174231806a08c2299c0370a6514c601b85308a3b009c28e451f804e147a021c0210085177604585dc818f008c063431587de0c526f3c3eb1d5936160498e7e9acf00bc6b345e98fa6379a29dc03b1b09011e01f853a807300e402345e78126) (q (ReplayFast.packedGroup 6 0x363c35586ad0eee031406180bd0a2a243c481855d0fca05243d68979125208140e78443061625b24a4c8e71ed611fc5f941139e163cc43e58f791b7e2edc5d78bb5176617b433886d31ec62a7454d8aa1144e246450b8e3f0c421874325864f0d561ab43b98777012e13f42ae81470a7a044c28e80c7129227e27b1c8e7164611fc5d385df175536fe7668f791e163cc47b18dbe9e27239c591847f179a177c5fb4dbf8662305c5cc8c350bda22f41df8dbf16fa030c7898a9d144e26d431183691efb145410287ac9e27239c7b4847f17e936fe1df833108120fa41fd8bcb17ea3c4c756843d153a2a8c4da89c1124636fc6d94f799036234c46a87a90b363d960c887069ec73c2c2048f6314262a8445d88bd0d360fec1f48f129ec717d4325852919e61efc45d88bd05f21a6c1f48f4d848e3d2600d81f7197d3b367668c190ce63022766c6710cee300a56cccf711c525ee3698620817f3c2c7988f79017e30ec6228bbd185e316c2fa8f650f9625ec5ea8b23153a24646dd88bb0d2a2e1a4bdc5df11762ffc34a847f087a2e1c298c9531dd20b9e4918aa2817f3c2c7988531188e2e946188c3d177e02fc33b8c12817f17d419887cb15b230041e6843d16d22cb457788bb0d2a2e2460981cd00823b346278f4912b626d448c89ab024633d46d9864b0f361e7407580e7017e081410685290a5a241c48187ad0f5624a467987bf18de145440586d50aba175441a822508f60c14145897b05cd3d260e6843d13d2294c7748a830eee1dec23d847d06161b5c36a85cf19093b3640d8f490f512b662648ad91e9936c634a8f7495b3177c5eb83c3066217d45b48b2d15de3d4c5c48c13008236ec6d880ed146a28e43cd879d12c2271c0918121073e0e840e180b90916089456c45319e163cc42988b8b176a2ecc5d88f630bea3b345d5847f12a62a745508aa3123238fc491864b0c9e1f2c59b8afb157622ec45e8695077e2dbc5d681cd01d614b43bb84df09b61b5c36a82b5060a3212766c7cb0bbe2e9c5918a9d123236ec7a98b6e8a633c2c79884090a622e6c6198c270bea3b345fb847f087a0f344738a9d154626d44918db31d1e08147be4ecd8f96177c7a98bcd164633dc76645318c4a14c27c6c3111f193e2e18883cd09b13dd61fd88c28a633c2c7988531172e30947ba8a9d153e2a8c4918f8b17e611fc1e6843d1dd213645bd83110d2a3e366698c2a9f1727045898b4f16a22b4c56a83311e8a30a47c585fd0bf61f2c2ef88bd1ea62f241df8b7b091e0e7c1ce8c051f0f03a411282291f0d3e2e4e08b13169e2b4c4d5879b0f3a1f2c45e8f53077e0f8c5bd8c0517923e26247839f073a03a407282251f0f08ac56cc90b0f7a1efc49c88350a52157c2e789a48a630cc43098f310a622e6456c8bf508fe0f3421e89531f072a7454d8aa3136a27344918ec186ce106c77484db02da02640cb814f019225144b34ad996aa2b647a28c351ed22a744e087cb117a3d4c1df83e317962b144a3c48f073d14c619886130bea14c455b8af9128e2e4423f843d12a62a7454d8aa3136a24644d589cd1246192c327841908363ba428181f30292051c0a58903121e250c4a880c901e60f041b349478f9622f47a983e316da2e347598b228a6317d419886130a6211fc1e6843d12a62a7454d8aa3136a24644d589cd124636cc1b3864b0c9e106c77480250412025c01b8503028e251a298cf831d821e6c3ce87cb1a9222ec45e86950a62209448d8f7d0f52148c292863311b6345c16583ff044607dc6e887bd1eff172402345318fba17d4298864b14262a846f08e4f07c62fea298c7cb1a9217d430980370a5233cc3df883505f2238c4318a9d1542168c2e289b5123238fc7c2864f1e8e0b6c7bf853117f62e0c1f18dbb17a13dfe04a80ef01ce00f41218b709d833b047bf88250faa1ea46698f498c66234a760c5f51d822a7454f8aa11232389471f864b0c9e3d1c01b852905b63d243e385db0a5a384c3bd86d70daa0664679883510ea0c1c1868c849e932fbc6058acd16923d12760c8e711c63d2441a87cb19e622f429483e307d2192c5f78b75146a1f1c2ed80411d813e0e2fa83311bfe28642948a9b11c63e0641a8cf29eff31245fd8b5f15ca3d127bec8251ef71f543d54f7998ae2eec7bc8c589ea30c446e145318012240c50089430a62384c36b86d51ea208344944f799ef230b27bacb5115aa239c471847f106a2fcc7a28c291bc23dd46154f7997423c2c7be8f311ef2310c61c8aa312463dec4e6838f0662184c5738b251efe11fc1e6843d1dd20d9c20d84191b6613640a3814b03d2083418280c91286266e4cd89030f360a427bfc8a317fa3db43cd879d1efe19dc6074f7f97fa3db45508e3f153e389454e891913820cc4325864f0a52038c7c38f7f1f0214a43df82251f0637445e983c307393e0e29487bf0f760be47b68ae916c63d145b08b2515ce3e0c62888630b4617147c28a37012a241c48189fd0a621f1c2ed8e1310da1b5c36a880f12513e065508e3f153e38943e287c918a2303c2ed877b10ea06641838f809f0f14a47b68ae916c63d145b08b2515ce11dc249848f09222f4c73f8f7f1f021efc3dd82451f06218c2d185c51272242c04a8a371f0b180c29185129f07209442687ab0f52088c29283210bce22227c0cb61164a) (ReplayFast.packedGroup 6 0x3f0c66c866f0d1e3c6c6df8a5314a22e044d58a170fd61aaa7e1c6d30bde0cc41e880c3120a288c51689f113761ab420583669ecb0f44684c0c31a1224122fec8e3106a239c23f8b2317e22f1c2ef85fd1b7e306a2fec7dd0f9e3d92180ca9b142e2a7419884090bfa307c5738b2516c230e42f786d30e2e26ac35686ab028e052c0a4855b0602312c6df881b11aa234c403819105820bd438382a50b3607e43d743018a0a2a6c50b8aa31b1e1e742ae855f0fca241c481892918de110c1068301057917f654e85fd0e2e305c3e58b53162e2b5c4da895b144e0cc445d88bd0cde1a3c1df8b7d180e030c1b4836719ea082410684450ec6241430f8fbf0a3624a22fec5fd182e2d4c58b8ad7154238fc54e89b5144e0cc466c866f0d1e2df460383d101860da41b38205041208342228d4912523efc31185151f831f2c3d64fbf8be217cc4814d498dba35227bcc68f1e5517f65508e3f153a289c2fe8fbf0bde1b4c4828cd90cde1a3c3b98b8116ee176c7bc87d517053efe60d8f898f963de22fecaa11c7e3efc66c868f0bfa0efc1e888bd16f22ddc3ea86d31f0f38545c145fd953a289c66c866f15360cc47bb8aa11c7e285c4da8f970bfa17bc36989ab0d5a24143bb879d028e052c0a48af718f6073a2feca9d136a0cc47cb8aa11c7e33643378f4715363ddc4e08a9f161e2fc45bc8c030bfa26ac3ce87cb0bbe3e245e345fd961e2a8471f8f47153a270454f83310bfa1f2c2ef8bc7091e0e7c7c38e9c9f7f2a8c4918a9b142e273454e89b5066211fc21e83cd1dd2106426c8f97011233643478b7915ee17bc3698d8e9f7b176c34187729f272e8c5d08b990e2e2e5436985ef1f7a2e747df8b911f82288c4c48f9311c53f067e088bf07f62db4482c67f12093f06337868f0c42030c5b64fbf8e2e2be455b83310c8a11fc21e88e7153a2a6c55189c11356273450b8923083610643558ee9029605240f9850516da241c347894d117e03d41df83e9073e2e327decaf9156e2ccc1988fbd153a2a6c4d589cd142e3ddc3ce8d8f0d5a1aac0a3814b029215742af890b125a24e4221849108313ef66f088e716462e7c23f8b8d0f9e177c5c84fbb8e22038c6624fb98bfa242a7dbcbad0bb62ee27d7c4fd0a653eb62ed883710d93e960e681228a7f14fc29e877282273e940898c4299d703fc333411382263e946758fa518b13dde3cd85fb1431044e7d28c591f4a310c7d280bf18ae044c5dd4e6b8daa35262ea877282273cc40898d4908fe239c54e8aa3136a248c21e8ba119520f344128db3040a1eaa6a4c1131e6235247bb8a9f1542389471f85ff0cde39ac0148afd16c62e846078bfd1eda3edc62888370f8e176c436880b0f521eac29185251a2e236c3688e8b0c721de410b81bf146e03e409b4d4982263eb454f8aa11c4a38fc6a48b631742303c5fe8f6d1f6e314441b87c70bb621b43b9880b0da23ebc3d44fb79a92209456587a91af614944448d1706423a2c46d4fb58f5a1ea47d9c2cd04453e9e412887e9af736042f341139e62044c23f843d11ce2a8c49187c919532e847c58c508eaf0c4426c41139f4e3ecc6bd87c5066217fc7988f77153a2a7c55089b51382389471f87c900522bf45d08c0f17fa31442ed883710ea044c1df83c317a603fc3338669027a171c0d7875682270bfc5b18e6b02261b4438087791a2e06fc27c84f507c211dc5e9839f073a038c1258ca9026d3e9e7d38fb39eda2ff27d6cf311eed044e089863c9f4f30e42ff8d7b1cd61f1479887c91f4e3eb454f8aa11c4a38fc5b18c0f17fa31442ed88370ee621b4368880b1f6318ec7d7c8db0a4a345a7d6c7dd11ce3784727847717f603fc1f086690f6e0eea7d5c0ff076d35ee79886891af611fc21e88e71546248c7748b849af719bc3e28f311af61f2461c8fa79742184c7bb8a9d153e2a845038e251c7e3d1c5738b85181e314402085db106e1dcc7d3886d0dae1b544fc880f00a53ea6132826303ce08c27d3c7730daa3b3a6bdcc4b103635ec46980b31d1618cc01687ae9f4b339405f4fa386222a0a7d0c81b1af63a2c4694f9f8bb6301a7cecbef07c62f127cdcc490bb6302a6bdc83111aa0b2c16087af100a201c29185c51af53e5e011802506d1044e31d80b70f42375c1b340bf9e623c2c05f8113184230ec6228bbd185e316c36983311e82239c591847f17aa2ffc1388c569e8319c42f68a9d1542289c48c8f4113553e3e4738b2308fe3cfe5ea85df17fd044e0898c59022630b40898bbb1e623c2c0898c5f1f1e3de461c8c4306623cc479f8f310812239c471847f106a312c6f08f969f331dac30e4f979df22ff4628882511021ef43d583210486088a7c7cf8f17753e565db8f93906a36fa7c7cc3918860cc479f8f8e9f2336fc6254f3f8bea2a745508a27123226ac71f864b183e1b4c79f4f8f91c620d46df87c91ed7314441b8c4a9ecb306c6f08c1c9b7f206c40188d311aa32ac7b241139e163cc40898c3d177e1f2c7bc8c4f1862308c2f68c470da619c445d88bd0d360efc1988b69165a2bbc1f483fb17ae300423c843d12da289c4da861d1efa36ca4b6c9cf147e25266c7841882273c2c7988113182a2e5c5698b4f162630945d88c270bde0cc436987cb1ef230a445d866f12922a7454d8a9f1542289c4d58a171c7e188430e879b0f3a))) (q (q (ReplayFast.packedGroup 6 0xdac05e80c307aa0a1c40d8b9c87ab107420c814f091e11fc4b389c907a924562218ab9166a0cc415784191a0611fc5c8435f953a26d47a18a9b139a0cc423f843d083610646d98367013235821aec8e3154238fc55c8b351e620d7436f835f172234745cf8e1517250d7e1df81cb122a1dda1aecf3111c62ae459a86a306ba0d7c7ac4c5d93ea2e721afc3bf154238fc54d89cd153a26d455b8b33066211fc21e841b06d602640a788bf12d219bc48b8d4917250d7679883bf11c62a6c4e68a9d1232289c55b8b3306620d7c1ae8c5d172211fc1e783c108362db445f866f0d1e2e5c2f68dd50c9e17f404d8f549e63238c54e89b515722cd47a18f311b6610f47accd0317213d0e1988445018a0d9a798ca9b139a2a744da83310d4631745c8847f087a0d9c20d8419017a35860f4814f12ce26041074c5d95722cd46814a0f9546248c54d89cd153a26d4198847f087a106c20c836709b202640a782d5141d044e05f811311922dac62e8c5a822702fc0898d6118ad3c4e00a801100793be66b4899d0522107404c814e9d83207c3d74e95808215626fac7c90f55366e29b869e9ac3316460f86010dde37d45d08d61079a366a6b0c6ef11a618046fa8d611d821c445b18e949d83239c23f8bfd0c021bbc6fa8b631eda34746f08c509ac31bbc3008df50d4635846cdcbfd1a9f2d8c681430188d6345c655859d0d9a0c043204113817e1a8c0898c2118b6353c38e8ce5185d353e6108ba31a9e366c7474d4f87860f346a74e8f8f963e3a6cdcc2106622a744e08ce5185e35845ff87cb0bbe2f54247839f1ea603b45c34d619546248c54d89cd153a26d4198847f087a3b026a7c3d117aa2e1c34a8f608dc7014c52386e28227044c5b58c5d99c2308a089c3310d46044c5a68ad1172a2d2c5878c5d0e221c8c390871d182a181c51786f3191a3584681883117e211fc21e8d9b1a9e23944f489e7136a27341b3841b083202640b78d6b85be35aa6cdc43d06622a7454d8aa3136a273449183670836136477484db013205b418280c9128a24e26b0c3bf07a222fc3478b789a9f2b445a688d50876345c1638bf108fe136477488e506222de441a8c1d0d1e22147b98664945f235c4698a2f0d9131765688b4d06621a8c6818bf108fe10f41e68f8311cd27d679786f30dea3d0a089c3310812180437788d711a60b3c670805913ea39740898c5d1b35338637788d711a60b3c3008df51d2a206c41780630306063436686411657170c72949f58dde235c46982cf0876102402a8b51165611c46c58dc10282254c6df841a860302946b04113859e10ec6fa86871cba18ec45f80b7031a16741df847100c60d9c6e08d4e817f3cc408980bf177e2ef41808bba8ec30b2c1114301976a2ebc1808baf176a2ecc36985ef0e2e1d845da8bb30e2e3d8c7ac8f9511c51d8654e8aa1144e38fc30e851513ea1ea4412876093eb1f543b0cbad1c2a2ee2180c67d175902fe18080bf18851d7e42287ba817f044c1808c19186617bc5cd8c45188e02fc3228f3108121d843af8f6916fe030c4fa8e8f136226e41c789891a260e644f386230c4214543688ce1187e1f2c45d87ad0f52356441282cd008231041118121106e07dc0fd80e311ca31cc23b83bd17993a3e2f7833106d20d9c102843b087a105c5fb8c3f1d1e188451189890f961eac2ef8825179a3104750c83718e53a3e1988367088a1cb439586d90d4a2d5c56d8b1b06620da41b3820d087624ac20b8c6f187e12441458843083e23946dfc9d5154533865ac8add1e5e235c4698bf7087620547474761877e0f4445f868f16fd1d7e62283311ed22dfc0618761153a289c4da89f50c421b443af49f58d0230223b0c7cb1e251d7e69983668603044c05f8f31060230f462c8c230da617bc5d28b69165a2bbc1988f69171219fc1e880c31a1224143af8205145a1c444b08c130082048407187cb0f5a32fc30485070cd91d7e36985ef066219fc6848905041208345118cf913e226a452886ad0d561dcc0a3814b0a0a15f463e4301822602fc79883011f2517f636f86dd12550c067988301184230ec62b87170bfa239c591847f1f862f545ff8b8707c61d822fec6d30bde2a7451389051ed22e1a180c3310c8a3cc418085fd0e2e1c8c3908c1715ae2c5c5a98c391b7e31bc49c893513ea253c6708f6916fa19fc1e880c30ebe3a847b28905041a288c5148a2d135228244dd8367088a24a460380410a3617542a985030a653a8606183d10cfe0cc43b186df0dba24a4221820d06c626c44dc89a91a260e643118cf50a0214723afc7230e2e0cc42f885f30ebe2c5c56b8907041235a45a983310c8a19fc1e880c306d226c44dc8d011a260e64603861f19ea010428d81c9024224ac0a780f708863a826dfc49111ca20d44218dbe8ebf2d4c58b8ad70ebe1d8c30a86df0dba36d477c8b7d1ed31a3c66c4db5841208346da4f1b9412257278ccc6f0136241a77cc3d106d226e41cc8cf5180d17f679888e711c611fc41a85fd18722fd47b48dbf9b7e30d22fecf3111c620d4473847f0922124c23b8331081217f460f8ae9164a2d8477c8bfd0bde1b4c7e18b8501fe0f841db83bb11560d2c1a6803d1e3619bc78c8a5314a226ac50b86ab0fd63e4278dc5370cd117f679888e3106a239c23f849109260cc42fe85ef0da6) (ReplayFast.packedGroup 6 0x2e0c2818c2a9aeb1f5444047798662102459388e708fe2d0c58387cb117a0fa45ba87791593206c4128bf91bc22fea3bcc8d511a610ec368867f01860d9c4dc8d131c7e241430f87770ee63efc0e485811251095619882551592124c391877884ab2a744da8b5b04aa1c746ba4b5b9b82340c710881b16be20dc5ad4dc190362094570883715c935d654e89b511a609543688f4095931a8c55189231536273454e8c5d0c2a206c412887d97f220dc5fd4615840a019e3e587aa80cb013c19880650e221c8c390871d00ce18544728c7310fa370456083e30bbe22fc3e28d7501860da44db8e25159a202c681800b001a003c3ea8ac8959b23544698acd08d200b46464ac995ca371450f4a0f87f60f8c5b8487d91ca11fc2488c7306623a7c5648b4516862c1c5f9892f0c0e3d544a88a2f0cfe030c36883691eca26e42f9839901ee04840208bee8c2b0cc454e8a9f136a38947cb8f4315e636cc21d843d11ae23543d98d610c2a340a033c0650e3a1c843918711009e0cc410280250412083403388e518e611dc5078dc115820f8c2ef88bf0cde2b3443e88d7087635d40618367136e26e471283991a06002c006800f0c2a072467a8a1e9aeb340c56a868f156921f64cd88d109e613c4164887d064e323403d8ad50d1e0782566c8d511a611a46468aa9805e1eba507c8e508fe12441988e9f15922d145a18b0717e624e463786070bfa28bc646883111aa10ec7aa80c306ce26e468989050be217cc4854067809e083401280650e3a1c84391871106622a7454d8a9f136a27347128f4300ce095430a8d030f662d4446b860708761b240a08dc10835266e37a8d0e8c2b202c5548aaf104a2b946a58f1884ab2354469843b08d21ecc1b38c8d01862b547bc8ab480cf2a744da8f43153627341068209004a0cc43518067092211fc5648b4516862c1c5f9893918de181c5178d6111aa10ec1b380bd1df20d7c4854067953a26d47a186a300ce09545648b4517e635843038a2e84ab2a8c491843d09b613640438311141e20945904067953a26d47a18a9b139a270419886a308122354469843b0f661bd41b3841b08e202f4061814f00b6259c6b4894f01ea0e7c0338bf316ea35d45e140679546248c10284db09b2021c188830518de2c843e58cc080cb013c19888e3153a2a8c4da892315e60954249836b00ca36cc1b4843b0186235c46a86d10f6635847a08d0315aa3da455a40658926238c551892306d601a40338065153a26d45798f4306623e5c5508e3f153627344e0820504121de47988acd11ae10ec1b3841b083202f40618197033e0e7c30a87770cde3d8459e8ac08c2b1b7430a8929133626aa566c8e3154238fc36887b315993cc646987b31ec51de61048aa312460dac0338065153a26d45798f4306623e5c5508e3f153627345a28f311ac2206c41288d717f22fec21d835f06ce106c05e8197121624b436e85d90ef13cc6551892306d62a6c4e68a9d13820cc446a8f5908762f0c20d819f073d2bce221820d1b65095602788e3153a26d47a1833115e6123c12a8dc11e6236cc21d88d71eda2352798c8e3153a26d47cb8aa11c7e08141048f6315820f8c45f866f1e8e3db446b843b06ce3cc468180bd0dba185455489291356206c481879b15c13db63688f309ec723544698469191a00bc3e587b084ab124435188e3153a2a6c4e68aa3124631744da8f4306622d1475682551b6610ec46b8d6111a909565838b43153a26d47cb8a9f1c4a3d64405882517f63c1c436825510e53d6654e89b511aa234c21d86d106ce3d040618bf31eab2dd46bac68f1ec12bce351804f11c62a7454d89cd1546248c62e89b51e860cc47cb8f55087636cc1b3841b041202f4061814f12ce25a46ba8973039e3d647b18af30f66242c469835f10362d6a7b1cd03040a2a744da8f4306623e5c0178aaf122e1b7479887ae9eb32a8471f8b43122e1b7431287769eab1a8c02788e3153a2a6c4e68aa31246317446b88d50da21ecc7988d6095832b046814f31954238fc566cd03104a2b9470a8acc9e3321bc43683071e0d35865648d1d9062323262ec9b51e860cc47cb89c108fe10f477484d91b660d9c20d841906220c14185824b041202f40a78e9d12ce25a44cf829106be242c57f8af716420fa4225435f8be21e6c4d5404f966a2ae4027871d172e0d7c1df88bf0d1e2db41e78f5887ab3894514435f966a2ae402787110e3a2e5c3038a2f191a1bd4379833108120d7c41a88e107aa2e4421e850316da2ade0618ee9122b0e2c1b345038c0e1a3c333866501fa03e40b286cf0b8214342bb8eed18ee0a64402435f95722cd4351804f0e461c4438e8b970c0e28bc64682ad1eb211fc1af88e4809f2be455b8b330662013c1ea8b9108fe10f44738a9d15362a8c48c89cd1246106c20c8ee905be2db448a83bf1ac222fc337868f172e17b44d5864b0c9e07cc2d985031e31245655189231536273454e89b5087a11fc3518db306d624541af43d595722cd468e8b9f106e3172027cb351572238c54e891915362734027849307aa3d646b0c3bf066210f41e7841b16da067c45f866f0d1e2e5c4e4c5ed0c9d0f56027849311c62a8c4918ab9166a3d641b5c43d06bb071426d404f91c62a6c4e68a9d136a2ae459a83310d460d7402782ad0886323446989151b66)) (q (ReplayFast.packedGroup 6 0x239c54e8aa31382248c4ca87c509b613640e6825316de3a7468ecf33174d2dae46b8d1d11a92b763e28b39157a1c4438e8bb10c0e28bc646883111aa293616587aa8ec72ce455e847f1a062eaa2f8c92904ae241a281c71d1391013e05f804f188a2d642818ce11831140e6238b9b16ae2b6c58d83310d461024309850317ee10f41e68c4302320d9c6d980c3040a2dfc3e58f331c3104661e6843d08fe232419889b113720e3c68089891a26279c20d841911ca239c26d84d903460b7c2da816d061624d4637811912e624a46b48a4d03a2053c39980c30cea17e46ea85870c45140e5ac8add1a05044e6208837187d013e19880bf0226013c5d18c5b16d62e1c1e8850317fe11fc710450398ae030c1e888c915d62d9459483310d46140c1b389b1137234044c48d130ec608241068e8f0e461c842f88c6f0922106416f88e48be317f448285f10be6241a3b1c0c306620f443518c570a060d9c4dc83991362262468089b718d619fc4648b65165234b420d841911ce23940d182df0e4231bc6b4876319ea30423b1c1a303921d8c0a785f31ec934b623b848f17aa0f8c1e885df0f8a30440208cf51e9e0992281c0c307a219fc46484451a5a39841388bd50a0630bc38e85ed1d66254a281c7cb040a23245758b651652184c60885031d4a239454e8a270c4614543d64ea5906a36d66798537197d140e19885f10be636d428186dd0a36288c30f4e61891e09c45ea4d2d87a2030c198836913720e6468989b1131231e44db8c6b0886111421d867f11922bac5b28b291a5a239c47287230e4239845ea839f073a0b8c07282291d0f24d46378939121624a42fe82569cc30f441f185df0f8a30440208cf504ca06fc6a7c2ff09f134b623b848f17aa0f8c2ef84f109e61f1417f81bf04ba3a9408f4c5d83fa0a925b5cba316d6315c1e18bd5079a09c45ff4b6b91922e8c3518c5716d62ffc23f8f69185e254c54e8a9b15462734491836b18b92dae62b8af187f63572557c9bf15360e7c47380e31a59140e4648c791a0226241ce88e711ca3a5c11487210a05013e08980bf009e23244668c4f08122bc45b589f50c26105c40d8e8511a6323416082cb18fe019629387ae809f013c5d28065079a2abc60040658662353c0328b89155e3004710c43d156d01966a78ba518b22da45968aef0c261a8c5578c01087a3da4618877917ae01946d9820508121f2c70cccbf0032006c3068e4280cb19c421e8331136226e41c78c791a02344c4f3839f073a106c1b584db09b203bc114816d061601940a74dc18bda30c26a7cc591a9e19c433f8c3117122abc5ad8d6b980211e45eb4d4f974a31645b48b2d15de0cc46a78c310bda35ac5c480c3155e300421e847b08fa07341b389b113720e3c3c68d131c7e279c6ea8e8715061b7c36e8935061624a26b5cc59155e300423c877917ad35865128dd49a9f0cc45578c01087a11e45eb8b5b1712030c0e6836713720e6467a8c1296b71a3c7ae4aaf96d62bc4681406592ce25a448589170dba095a027c04f1742019402783cd0baa2ff2554c2430a723c4a032c04f0baa0192470c0850112099230bc67d181d020e55780831a05140e487890b12d224e40a785028bab2ba46a7450385be107a032c04f00ca2ff212bc5f10a321872032c04f1742238438e87110d46019423f88e504ae1024281805500ae0ebc6e04257866211fc21e86a3009e2e8403288e5106a238438e87210e461c4412b8db313620e3c68089e70836106426d84d9028205b416f808705fe0c441858c5115ce2c946168885126a181c49486cf0af6175212bc6a3009e2e8447087230e421c7423f806511ca185c1028711081223544698e850da21bd473082568c2f0cc421e8ab706622c945b08617136231e4680839f133e026c20d461786623d0c1b380bd164a2d844cf8617137d267e1cf82e31e5a03d212bc33108fe10f455b861304ae19bc62f8607170a33ac5e94257866211fc21e8ab7170a095c5e94617939a106c6b5841884af20d421e847f0662095c4d8838f1a02279c20d8141185a32a430388850d9e17562dc85e684af20d421e847f06621a8c7a18367017a095c4e789e90836106426d84d9029e0b7c043831112d224bc59087c91101095e5138a07164a2d84616860701fe19b42948c0f1c3200946da86170baa154c12b855091c31a8c03288e70c2b11fc5fe4255872a1dca032cbfd153a26d45798f4306623e5c55189231536273423f843d06d6136420d84191b660d9c18281e9017a053c592896712d2242c4cf835f0521013e4868065009e2d6c46a88d308d21ecc646805b805a2aa2027c04f00ca09542048e210c2a1c4438e88e10a06016a564c68f19a5016e2048e21106a2354469843b1d0a1bd46d98471071e0b1c16089e71aea20d402d8bfb106e20145fc405b9dd21364188805a8c2b1024710804f04aa18546b08a9d11ce11fc5644d61936a36cc21d843d1ac2235a30ac83508122354469843b0da21bd46d98471136226e415682c7131238fc59388e70926124423f861516ea1de61f48d5c8c2b2b1c5838b430cfe1ddc3b981c90b9a3c1c4428bfa84ab081412a8b5b1e61095612a820d0412009420487790e221c7471085030c29388602a80570f66370623888d68a07370440d8831104a32345178607185620dc614405b80b6) (ReplayFast.packedGroup 6 0x22f41df8f9711761a4434b866f0bbe389448c89c115da1324464875d1c7a20dc7d887c71f8a40ac7e4848f073e3a7401980ef01e22b1411582291eee407c6384fc9936a0cc47cb891912b62dc45e380c31b3e3fa44e48cf512ea03ac0e94fb1877e3e747e48b769c7b2b845e78e3d17013ace46482711c9d2bb602d881b14dd1cce629873318562ba63e58ce694931a4445f4733881229245728b5f1192404c3e588bd0bbe22ec1fd8e4f17a219bc7598b828bab17545d046158e821cf478945d58baa32a446483310c290b7e16f87568bab314462b8029009e2bb43888ae916c6303c2ea8c2d1f62307c61690290f8e2d845928b6315d22b9c46483312026340c6258c39106e1cac39685ef0e662a7454d8a9f154626d41af89ab139a389480b8f430f3a3f147b7892b125a242c637814b0516107a399c5ef0e5a1cac41b8c2d20522d845928ae709921d742488c73126a2f4c4b98e05170a030c34083d51372344c1cc862119ea1b6c0e943d58d0231bc3e38af31e863fa439983d51f89175639385d5187140ae045808910e912464648491204f20fc4724fb18d0a3ec40ed89ad905e26b25aac08f01262d54374879495c3016c61a8ae11a052bb60278c0f204e2bb4616502987a20f0c5c28e0517a52bb63e38b6116c62ba457384c90eba404c6258de1106e2a7454f8aa312b626d471290171f8a2bb4337868d0d0a2e1460f83d11b3e01040618fe919ea04844ba819903a52bb65b18ae92026312c41b8de1153e38947e288c91a0630e41988a9b1eee285c4e68a9d16c22c94573902b15da307c2f789ab0f3a40a480c89291ede1fbc481814b083d2bb65b18ae90df2408c7d8880b105e20c44368aed0b9a061c3cc502b96c62ba46818c392026312c5b08b2515ce17442af886d10163ec460f85ef20321e744d54fb18df217fc7d85027809e303c3e38b61164a2d8c5748ae711920cc48098d03189630e46f088370bea2a7454d8a9f154626ac4e68a171eee389480b879d1f8a407c8148f6f1252240c0a59027083d40a61988445028e1074813c7ef0d65407e2e8852d0abe269202dd0131036016a054d01f011e024c0548798a04b2e0c0618c1ca0471be4810c5ff0c7938160ee868d1c09407e04780930f2d2b5656a8b511a06309280ec6f911ad406e01b80330ca1020e0418b52a0331acc355814b028e1b6463e5017888608341868287101e0af280ac5cd0f3132061988af31e860da46408928a027105c2358d7c94932b945af85ed0bea30741808c368c2b404c30a8c508e6724bc6378a490e6617bc495851b0db21872809cca918a22ff4808c8c908fe1d5c807c2e711cd32a61e68bfc8c2b18545928b6117fa32a421e82df93d2279c4f289b5139a26245798db308360b7c20c4757887a1d5a654cbfd087a32a27b9c6831ee527de28f89f7125940361868876867f0cfc20d500b87a6073426f50099f1e190259cc47f1671401e493892ca00b1384801c92314b5385e1028e16a0031e6c4854fff8a563fda7fec6890c793fee30086ef0c793e4e7c981d085bf35bc472820903460b7c63788371ec53fe61e88d929fef17dc3254f0781163c1a7fac6530f1a280a710c3cf1c413fce2f6864a9fdb01047f64ff19c2a2fba7f7c2051b6b1f2c6da4fed9d2a155c28b85329fd727c45274fe987a2367c579892a9fcf11fc7f2c43d1f153f8e23f88e69fc31f1c6084fdf9cba3e3c6c54faf9f5e1b1a7eec7af1fb72a044034fd99c2a303a7ebc5d90ee53f563078aac9fa7176c6074fd18f9220943d54fbf8dae3efa7e7c47f1f9b10f47744fcb8cee176c70981770ef53f262478ca09f8f35dc5d04fb3915a1eb43d4834b1f653f162eb880d10d93f0e1a588ac9f7f051c3564a8d844a2a327dbc0410aa93ebe0da86cc9f2b073c7c9c92f12f13e4612287c29f1f0604052802a9f0727344f34f738082155c7d785589e9700dc0188f4b16153db63698c389ecb206c46c4f63933a0a427b0c5290aad3d6640d87ae9b3f0cc42228d9e9c430cc47104f558d42199a7a7c83f1ee1124e249849118dd251e19b89469673073426d4a1d9672004400a801314393cc62ff863e9e5b1f143d54ea58b5e14146384e63833e026c0a74e61802628da6f4c2db1f2e37a455f4d758b9e1dea69ec6870d2a2dea000c023004200040904d1d93720e640904add841231f22fcc5f90136193a517c5230c751d8e0cd87768be717cc05e86208be31cbc69e42558b66192a125c72104a902fe49a85f118dd013e05f804f177e2ce45de824b19c22eba180c6ef11a6235c3008301145d092e5de8b8b17761d8c1254abd976e20dc5dc425381820492125c8c916722af45da84091a062eac5b5843b04a6398456e8d7511ce2a7455189c11246136c26c81cd0622092c5b78bb91d3a1f5468e4d7596722af46818b6b08762eac388871d1762181c7b48a2f16de1b4464688d10cfe073416384db13ca27b44c48e3f11ca1df441a8d751f6d39861e983c716de38663bc8ba695bb2ce455e8d0316d63a1421d8bab176a2b744738aa31246136417f8311177220943ea8e631a5b3b7c2f34add96722af46818b6b08762eac388871d1762181c5178c8d11a20b1c7b48b6f039a136c4f489e50006262447288351aea2ee4188825d132b089471d4253957a2ce45b5843b1a062eac46487c515ba))))) (q (q (q (ReplayFast.packedGroup 6 0x415e69a83669603089458047638e3e1d8a016c0f10c9d003e25688f4801b115c218400b801e0034005802d146d4156177832686d711f41b550538bde1882828c7131c25160e26f817509b105ee2c085831bd505e60bc84db02ee05cc6ea417982f605e46ea4425884a0a92827c30905c621ba2eac72f0ba9413639c88f4a03f1c4c80f504b85422012824c48507391c36464870ca08f06ec0da8434a08b1d0c65350438f761efc4278246a08309ec13f82eb065140fe347903d87fa22fa08cc1190241347668e8368a0770c445434df7915e17b433a80c31bee36ea81cc727152d40de4638e0ca06b22d465041e3827e04ec0d581e2a06719c40e68d9520631dac3bb502f90aa23ca7e0c3a711721efa017c0470f8500b6017802d1f8140b625188f4993319c42f68dbb19322412814c5c30d9940960d984bca043400c26d501f9202384a80bc6852041404e40f881d00c5404606c837e9f9311b4237806299932354469846d08de33224d9c8d511a61eac0c889b29ec7117c2308f629f63271c4544f639d16018c2ce88d29e8717b433a80c3144a188a795c433058210e278dc21f0f55077637c88d311ae0b3c0ee80630b321e3c3cc84ed1df306bc0ef41dd831206340ee4eb3896610c2747c801119e2f8a71ec80117c528ee5ac8013002228ea6f4c3dd0769364e1b38d070c4133a63a8885f11f12d560d8810896830e7c17083a095db17dc295865095cb02e419a836695c31e8c3d285a095ab004c00a803a9583149c3d84ab9908a1ef255ac69119d1264e2928a3292f3022c0428559168d25ce39588e28eaf17bc3564649814600aa148c321110907a60f482af0521175641e852d16810b7e1028f2c83b7008c01082db1f2e34745594127824604664b08a388193052c0a380c88107013c20485d501062e8c59a8ab9173e046438881270d162e5c3938b991a0619220e9cd131421049e3888af916662324198875d0812076c5c881d308fe10f44c98b990e561cb43938b97024e2e542f782df13620e3c68089891352279c20c849111ca07cc26c8c6f106e0c3c7b142df972e10f423f8af91666232419883671e86030c05e8b6d16b62e3416f89c1133e0e7c47280f515462544491892f0e670c2426c42df88fe27a454e84db09223e4a0edcab9166a1c440ed8d7c82332e7c464833102322e4423f843d11ce2a744da82df0d2e1a445b68b950a030f3c6c942df93262e7c08c8b91087a11fc464833111ce2a6c4e6841b08322a8c4918a9d136a1d741b38db309b6136405b816f03d206fc0cb830903ba2e540618b6d03a23d744b98b8d130a08bc70641dd8df2190c3cc87930b7a165406e411995722cd48098b9d1bc22a7448c81190cde1a5c348868b16da2e545cb85ed1b7609c45c64119866233a45c6848f02322ba45cb411999d22e3455c8b3520262e746f08a9d138204644c9839e823333a45c680ed1e562db2041c5d511920cc402781dd010604645948b6518a62ffc23f843d079a0b7a08cc7110662102408c8cd90d2e1a4434586490a022fcc60a8b7b087a0f34399838b1ff1192637488d311ae3a1416784710306062436587950b720372093c6f92046331432481270f251cce23f87568c931be48118cc50f26028c0c3802a8a03232419887310e5e1c9c5fa8b1716a611fc21e83cd0eae27a44f389e5136a27344c48db306ce2bcc20d849111ca08240b78c6f106e3be208cc3310eba2c845718b5d17f610f466c86970d221a2c5c18c1d18563fe4393811883a71ba43c988d311ae06241678470810713240418c5303a633621eac6010dca18f20e9caeb16ca2ca4464875d0cde1a5c348868b170e30846178c110a02030c398872f153a1244637892f12f20f544dc8d130732365467a817703a50f563e380c307a23d0c7f481d30bae146c67a8f1b1d29020e3998cd90d161a4434b83310eba2bb455a83d10c920e1c2478de90106356460a8b4f16262b54614872b0e5a20dc6398a9d136a27041ea822b1d39020e388872716aa2b940418a9c956b2cc45bd8ab50e4e340c5be464999b21a2c324827117911926388872716aa09c4560408393822324398872f0e4e020c5708ac1091e0e7c74e80330c9203bc1158229127240044d54ae595c220dc6398ac195822f2a399cb5f15ca1ccc3458c2b0e4e340c61b47338e22076c5728b5f1af907762ea804f03ba1ccc6298c7d17fd1cce464873318fa2b1c5a18b0719b219bc34b86910d162dd45f88bf317de140454e8e3c8a0301042f680c307a20cc4513895b136a26ac311812106d2367c579851b0a02039c56e4e3d91c6378441a8bf9103633cc4018d4b8a1a17040234d338dfe235a63ec3cd20211cce464833117f611fc21e83cd11ce2a744da836719b21a5c348902483bb1754027873303ba23247478a9d1232336433786970d221a2c5c38c21185e17b43e58dbb0bbe2f52568cd070c4507761988aed1d662a744da81dd0f6602a434b869116622d346998ff883bb2a7c7128a9d136a0cc463e86a30dd2340c6708ae111ae234c6a58ad1106e10ec4058ff910da2ad42e681dd0d2e1e6263eca9d153e2a6c71289c1136a2bb446483310eba1f2c2ef88bb19ce22f434b83bf1f2e2bcc71e8d5915aa30a45a78b1317922dec3e38f77106e123c1cf8e9d1b3e3f14072822918f938f64da83310f96) (q (ReplayFast.packedGroup 6 0x2d9a898c34909660ed27d6c34101fe0f6c1dc4da1802e00aa27bc82516cd03863e58b628147115c27b40918f8e3eb2047c0c3078a0d9a046c05501220384047808d00de0ff40519131026902463ec8091011a368289bc3f1070143e63e68091011a085487c4e7986a239e26d0c21f1b4133be03987b319de19042918039008e32e2677c05519de1a5431b8d53005533be3e680551a8233bc1fe802aa26b1214868513383fe091a68ac2251a2944c6347810ea0b7117446c444da0b61132897c2a310090136303804c88e70244047805700aa11cc27c4dc988f23722896c60b0c1200e2895c32f074144a67a98d730055449e00c802aa24b261c1185123856e0aec2704d758e4235d26f4c3411bd1140e3388502a2430d247554c8791fe1c5c643511f8c1622b288ec81511a5446e48c8a9d12bd4466527877a994322cc38e867919423804781409381262d9a88bc01702c9069647381a50c9d028e047808d00aa04fc09e80a301c144561f488c09fef0c247fb5113898a44460fe8438a21f03ac398864e8b6b0f7c75142558b6a09522f8c78d131217c2652c60f1949443610c83828b531f1c02083d30b51442628a8aaa9cf30d3c01c4df9906e1c326f6c48519411d6e2b986c68127024c5b140b3854a2022054c7cd18c9024e8848093011e02cc3ca8711015219bc34586910d2e2cc43ad8ded11ae10ec6fc87cb06de22f26fccb4d00e601c40378a1d115e2d443e588bd077e37e43d68cbf0a2a142c73c8f429bf31f2c5a6807300e201bc50e80c316a217b410287a7221a0d8c2f489b11bf22cf2886cfb51c06442e30888ac86df0de41b787ad197e246e28588ac8eb702a434591090126023c059879500de01cc3ad8dcf00e201cc48d881b10c61f2c67987bd008e22f43068507115a1eb41b782691c05442646980b38dd202ca883c98918f2239c4508ca0a20b0e040518e8090d3202c43488d908761362537ca6f16cd365e0e68e4089ef02440478d9688e713dc2518472a2073ae412351018c0222b2113c307044e098a87fc78d131241bc41e889f11c525be24a883f060e08ac4b750fd827e04f4051810ea1f7036431e50f9846e09e2691c7db1a4543de22e8343086143d60c78d6721e7006406f4a8788f20cdc54390f19f061062877c2a3100d43a61c0837d031a43a2876c34306fa116e22c845b00c543ae1a2838106fa1eac3d6818d0b3a43a61678062941f0fbc5078ba71c2319d470850e7942a2a82872c5ff0d0e18ea871c59f0322018a7dcc5fb1f71438686e86ff1d12012486fc45f11a9437646b88d308c2012286dcc7708de235a86cc88f111a20342ae87f093bb08ec3de4499893227744944a438096435c5218753001d435e43084ab11e53ce64658f3894872cf40098011002a290a86ac323111140a630090291b15434e33888af018a43343b58dd4961302bc58450d1865e0f041ce50cf8bb21b7485950cd83961b7c3bb50cb91560ed41dc81b7021543260c6802a9fef0c3c6424cc989fa3fda005c00b19913d8e0058f629f93002c7e446158016185256ac00b15a926b600589aca027002c8094c91801632427a2c00b1e8926ce00589b283bb002c0ee4b6b80162daa4fac00b13e92aa60058aa89e27002c789430180160c02797c00b1e5d3e860058fa09def002c77b4c8b8016322a03bc00b00ed2c460058b109deb002c77a4a8980162a2203ac00b00e900ee005803a9523002c5484079801601e201ec00b00793bb60058eec807f002c01f4a8f80162a3a64fc00b193d3a2e0058e8a916f002c45b4e8980163a2240bc00b102d3a060058e809b0f002c6c34049801601226c4c00b1b11340e0058d029afb002c6be4d178016345a646c00b191933060058cc0992b002c64a40638016018a63bc00b18ed325e0058c969bdb024c0478deca18f06440c28434a18b063446b50c3918e1c9c47150c1946e002c01e803f0f961efa85fc58f0ae910961608424a17b0b1c1944949939a285c4a450bb8df2234a85cc2bf054907860c581e0a16f119c4b150b59c4a370a859c71d0ee542c632885b10c9d0676075864f033a047a846c64f211a047a857c3df077542b6076811ea097216482550ab8e4e3782854c74b0ccd069e0a4847d034d429e08383bca14717d485150a585fe1362851c7270c9d42860e6811ea13f0adc132509d896623ca84dc8c70e4e239a84cc5f50e26193a84bc71111e9140e4588502a12b1b1c2e58802a1271ee43365091876619b212dc3e101fe096a170c2e1212107be0f781e706c9424616b84d8935f3804328406b80d626ba847c74311e142360df8d98a11711741c150898cea36ea843c3110bb621d2842c74d1a5d420e223820d06c94206223836505661362798c6891e6141fe3e887bca0fb0a8421c5007a00e010a83dc92b129941e6035822ea0ef0bec2625075854212d421c50738d2e3362838c8b5065e0f0424180f1073d2b761068adca0df1cbc296864a9b3b0f0423c8d9c9b5720dc72a4d958bda19d406188af1e860d9c4d889b90f1a0e646d54a25818619d45128d949bf717bc45786751b2a1c9c6fd506d824226f41d0506b98f2293a834c2470f85419e4208934a0cb02640a650639166125c074839ea0c31bbc82fc6010c81417638b88c711ce1ab423b81410865416e48b89d89d4b03947525059873e) (ReplayFast.packedGroup 6 0x3302022c039008932d601c8cb480c700e40314c77807231da64bc039192d45fe61d8b5f18b545f601c84f700220054009803f0f8145ee01c86f10dda018a8bcc0d90312062c80888ab0c7945de0c18166a2eb0f947d5517380723f2446a82cd0705398601c80151cc1396e01c874d0e9e396a8b8c03922e21d4c3a88010a2e300e43a9875100263c2451b516f80723a2c419516d8072087c78d87ad0b3a43a28b5cc55090a2fea3cbc7930f2e165c06e445b8072116a8b4c2cf059a0e128b3c03918ee20128b2c0390c1a018c64685670d8d108e01c846108be108c0318c8d0ad61b2a7a1c03907721efc7a187bca2c7171430386cf009a1b1c8b0c18520613b4e0dd8ed2a2bf12142478bff062a2faa8aec7bf0f76456e17c82468def00e437b86fb00c5456647e9157890a23aa51ec60f0c1a28f254bc8a1113e1c7454b515598b6231c61d42a5900e200c17a82a4821b04340de5153968a1eba50dc0390026004400a8a1aa2a30bcc152514f80721bcc37a8fc91921436e01c90db11a527d601c89f4a29b170428685748adf006c2b782a6a29700e42b580630dd6055c36451498fa61ef28a3c1050779451610a8efca2870064085513f90c223e289dc0dd0f2940c60d89030a2731c8c637512d8f921ef2832c98512fd287625d84b9143926064c0821083471ac435581a320c944a625684ab1439443e01c888110fe0c842f28e891a2e236a081c10300e9441e0db80b4a1f3123c19b83a4a19303743c74cfd808233f285cc68b0cc9428e12287bca143286454d88eca1370b2c218508d8ae6011a841cba9066e2e9a837c5910aed415e33887130ee536f61e08dbca09306dc25e503380ba1c3a818c0ab02c9408e01c88f51e8623c256ac03900222b5280cc2ff04ed3fe633f81cd2062241211cc23907693fb606183cf21413f8e0c684749f7f12e47df4fcf90b623c27dfc85d11e53e6619785ed01da030c33a83c5206a26fc4e28cf90732284c31086d121193e5682b90349eef00e40098015002228f27a1c1b719693bce17c84f693f7041c33344f7807213da451c8cf13f521a64518868810709240414eb391ba3bca715c3551d6537b61e48dec9bef0cbc6fb4dad91f638aa54ac3c51b591c261a68a948e0b1c1402f870893f717bc80c4869911e27ea433c86710d13c4e3408fec810723740414f0f916a441a781c8af20653bce1aa80829a1322bc6844eb391ba013a727c8c91c9d17c645885f09bdb22c46f64a25915e289274fc8af1e8532664578c989bef0f146fb4b3991fe2ce2710c8af1c4139e60438f94960b22d45824e4788123c3a71bc8c91d3d38ae458913a9c3722c48874e03915e386a6f1c8c91fc536be45990489b5b22d46d64da7916241ba6a4c3cd2105264e41389929a3323fc7e74905915e2412677c8cf1f7d336e33e8d48992722bc7fc4c5d91963dda5b3c5cb1de52d8e45a8f0296bf22c484d4b599162428a2f9c8af0be52c8e4648b2296ab21543e14b518d0a408a5a6c3491d652d261788c5c884b08042124b4583f242e259ac0ab16a9292e01c8013002200545254a6f8072217c65e83910f7d278e01c8011002a004c54747b3847a2e821c8c039072113de0098f1288e7308462d8503185d00e601c8b488843088c3d740e192c228b2051c45711ad024e2478e9c811b005c10c8e80807300e45b34073816e33d2038c3c11c5501be76d85268073346401c40598a1617fc2934057869e22b201cc03901c101560e28da680732d8c3d9805700b244e441980390f422d7c0468055014622ec45e88d70cde01bc2918629115a391c73c847080df00e403991391ca61e840498b59011a2d14480851500e201bc02b805500b22d34293836f0a16287423888ad115e109c21086cd11ea278c38886d30bde3e6470a40a3a272016401c807100e6218c05185270a0e33ca051d13900e201cc43180390f42148c239408d807201c4039805916c60234051852701c213dc89c87a110c611ce69f804719e503865378b628147038401c8507011a2d8c038807309ee44e405140e180362d8c02b87cb117a1eac1f789110445028e4318cf2811b2d8c01c808d0032006c28588ad1c6e1ecc02b805914de13dc89c8833022e028c1a9408d96c6244471b87b3007201c402a80590a4e023407088ab22662cd43d088d308e622e431e80a722512cd601c80590a4e01cc69f913c81c300e402c852716c60384598c8bb075f18a445640e196c600e43d987a11b5d02361f78d73192622f431b87a5070100e65b1808d16a20ebc02b805901c21ea427b913910661eb45988b3521f2450c89685370072015c02a8911115a235c1a88470966b1eb47da8e0303ee1efc45686578cae22ea598c05700b203843d484f7227220cc5af880b0f5a08140468b5101262d646a98cdb166a2d143e383111b8629d40018b3d16621d9e3478766967b01041e98264811b0384049864516c6023486488bb0bd3266434d408d81c219143d68b63227e0814038806f00e628747da85e9167a0cbc8a18529008e00642878cef169a02342f688af1662030c1e28e911bc60da28a1c7bf228309a4435513f80e6006c0fb913d808e1efa864c05700b21ea427b913910661ecc46b87ad227a18ec3208695115a029c1bb90c8a27b01cc3028603008e00e40fb87bea2771c746f051399036))) (q (q (ReplayFast.packedGroup 6 0x2ff2922c3411961490e306860f00f1490692088c9118a2f92920cbed119a313a913d24118b102960529226a48322c4616523f98a62ffc4808c44a47b18343078076a477316c62988fb188948e662d8c5311fa2ffa91bc65b008d48d64598bd2a46712d425b8012a46323245f5522f85f60bcc402522d81062eea90ad21518b548ae0dd81b30d9548a625d84b90025489e0c08164a44b303c61686771885488e3e1922183fe22b290fcbe717f62ee46208e211705487668b88d8a437118c90cc3d706f9485e5ef85ed17b948564628c4ca427316c617871d1889484662a8c2b0e3a3102905c7cb2415483e1738a5ca41b30b438e8c42a417234c62b5209a412482c5bc86791831482e338867516fd48266138c150cfe2dea903cbd3116a30b2902c46100c5480e0088e609deb018c2b58ef4a1f322cc87c475b8de23972246c60d0eb5122e245848d18dd35f610f83eb070934ce6998d7ca40311b441688d4a1170d0c84550298c0240a472986cca3ff37ac30e85ef1849468e0318463234547f642a88f8a3f722b41a28347007d47e63dd87c30f9a091a8fbc7cd23eb085465f51f38a2a354a884ce25141221b48848550a00f1994333853901fa2b524f0c1cb039a401a24dc9e109353cc606c8f30a3e31f343de4f57828e3d5a8f7c2f7048d47b63a9875109ed47ae1a6834b218147a60da834908723b4c16082a6963b2e1c6298b1d1889473e3a9875123d209148e7834b23a61f0a8e7c245077a473c3318efaa3d30d340088245228d479e1a58074a3cb26d44a051e391a6478646b91df88d626b28eec6d312090f8607f83e10775476e42988f2a3b318fc558802aa3af0f9425d91d581f60eea83fc84b20fd474e29b803ea3a3041c8d451cfa14e0ef48a391a9238a00ea853c4bb214d473628b88a29d1b14e474684af0962278a8e5cef30f7d472608384a70779470629c84a7094a47028e3ce3f0ef5471629b87c2a3870bb44424253838e094a8e0c013237146fe42c885715a946f6443887f05920c92784c753020e12ec03d8e7f0f723c24336860b00e923de42588f6a37715cc15251b98a6e14e4008803ea36f0d041ec8464a36b0914554866c812f025c07b51b3831e037a13dc27d04f60b1419451b180c646be292863a8f23017c0c380dd0f2146b61628326a35716ec02351a990be218456a4f099e121824336514b896623e2832c73b22950b760f382dd055e4192174c1ff03f609e20bfc59f05d213d4278818b07f6018c1618435086205fc0d483510dd2059a174c59f0592018c0c290c708660ba41a78327102a0a9a8d3c3f909e213cc18f818b00c5419e4219066a34b12b447951a381aa0dfa232c23d0771118e232846300c5468672e90e5031a1674031519da33a1b228cfc6011b164676363815d0ad6018a832c22f20ca083a8cdc809150a2d228cbc4d907160d928cac68712493b4622f8ed09df31e6477c878ea01f23344658be09f1b26b43d0818d0c8520ae6c3882b1b13235446987011f9134f616082a894bb240480746278bfe30b4302860314ba22ac313847708fe123c5f98bc907c6090c1da46278bfe189c617462b903a1f2c67987bd229a07f440446278bfe36245f988dd0c0230944678c2d11563e348ca866f0c4e18ac3488d3d184e3c2c60281cd11ce2a845518e3f12461dec68c85db176230ac8cb837ea32b3e342ff88bf1859403e188900a9f1b17fc6c48bf3185a1804612900f17620fd41ee83f316f62f245cb91951f1a309c37c83f503ba466646b919791a620ae4158fc89f1b321c55189231f1a402a8cac3bf0bfe30b43008c250c4e1a4446b8c2708762ce41738c86a01f0efc2ff8d8917e623743008c25119e30b421e91950d2234f46138f0b201e2ce28cac5ff19b230b26c4c5ff185a465461386911ea629246178d8903b946562ff8c2f0bfe180461288cf0e2e239c54f8e25153a27048cb8c2d0c0636247a28c2b185220dc8ca83e317923a7411287cb1eff1ef47bf87bea32b17fc6c48c2b185a22f445f87c50c4e46528cbc8dd0bfe180461288cf185a0efc5248c271e16239c4c48a71185e362445e8f45117e30ac3e28c290c4e20dc8cac8d3180a464e4058dc4853f0a7c00951918502080a8c7c75511f13bfe43088f28c5f18bc236846f1dfd18be455838308aa18bc4d688d888ab22ac06d838288a711542298062a31b1ebc292862d231723648c4c46108be018a8c3c8d711a611844d651858aba321277fc063135a3bfa8c1c85f11f2171c3e15181878e0ce41148daea1c7059c03181b308be0a5c2184f6d9eda310a01cc03921c543a601c90e8a1db00e487650e18072438286ec03921b943ae01c90ea801700e40054f6380723d8a7e4c0391f91185601c8614935b00e44d650138072404a648c03919213d1601c8f4480b700e402d49b3807226ca0eec03903b92dae01c8b6a99c300e46704acd80722b32554c03915510c0601c83009e5f00e47974fa180723e8277bc0391ded322e01c8c8a9deb00e477a40138072004a008c0390021005601c80149e1300e47844e8b80723a2a45bc039116d3a3601c8e8c9d1300e474448178072205a707c0391c1d359601c8d649b0f00e46c34049807201226c4c0391b11340e01c8d029afb00e46be4d79807235e268bc0391a2d323601c8c8c997b00e465e4cc18072) (ReplayFast.packedGroup 6 0xd3c645534586a2468a8cfd17b233d4d0e043808909bd481699d8ed124094d067e488d8a67f0b1c192533d9442177299dc4330862057499d4e3d919238f299dc29b00c54ce6646919c86bb24ac226835d18dd4cde22b88daa66b112426d5333a66608846468f64a6670b2c40d82191f9215ac152533180fa1cec288532f94ca2a7a996c6cf030a404a995c0d50709318e3008c629c930a0472452f7a5ee3162994d17b1b154c9e3a68ca6a64b10b42b686cea53b4a744695323896212bc0095321a0b6088464652e38c1a1b24363815d0ace018a8d1c163194a3cac21986cf22f64a440c885910e1d12fe54084bf04450fb61f691a2a54b18343078074a533431c38752918dce4a4284dd09b04454a0e2b8884710054a062b68014a067018481950319c6610dc17982a6897f0b2c21a42d18f9640c416884bea417183400a81610d9d40c69058c570dde1ba495292830a0e1bd430682d10a121b3c818801902ca349c913807b00fa006c2cd87c90f9a4a649408e4b1f9247e420b88629d5b3ab46b552cd80524b3235ec8ab0d7a3caa947cc190bb6300a25fc4bf11e90b463e582d0a4f330fc4808bf8a49f0b044034acd98324a3c60146b5983a2ee445792e2898f114c21a438d98b62e8c5f58bbd249e020a168d20b18ae1ba42638749159a131c3a484bf24161ae462b8c8d25064c6414987c90dd249e435a87110b361b44283801b00321e94456929b00160d4c7c8883505de0b4468b8c43183e31446078c5917d22ff470a838d1b194a6e17a82f10f85131e3e48c57098e4a6a566cacd2621131e90586e9098d4a6e94184bf25364c7e3a6874f1dfe005294dd2832416315c93c87c92536141c00d84bf244e4c7c00587cd25014c7e64686b91e560a4c1a4931723f10a4e22f8292a5374a0c00d920b0d6e166c63f92c1262a49e494d82a500ba0b0420b870ea5370a6c94d5279a4f2482a98ec4f520aa23ca98dc3ef06f94c663a3874b00294c5e2e58862a62b1cdc39d8014a4f749ec62d531398b2314447e8bfca62331645fe88ff18854c3e473930b1bc245aa97bd2f717a54c362de85cb11094c2e5fc893f179d42563068faf212a4b0400a53098d9a109c4564eaf869e3aba983c429100d4be61a792f8a60b058421c530386a222b2980c5c70b961f0a97fc8ad25fb0d3c97dc07700f201d49335001a00224e28b5d16b17a14be61518438a5ef12145fe52f58d8610e2979c1610e761b2a978c8b317a92c6603f8b18a5df09141da52ed9ace234a975c07d014949267668c0524923052974c8ab0d9a3ebc72840df88da037a323c5ed0c8e1872730c0751cc1037e1a08e4b0c1e037a973d1eb11594b965ed847f17dd4b6e27b8ad50775393e72792db17c94b8e5f38eb317714b865f28eb3176d02ae055803aa5bf334453d4d6b9ad62fb2693c6071a4d4b762428bd89b83370461141a98e7606a436552db9bc22f9a0d4c1a90f2942562b89094a5b30d041ec837ca5af060c72852d58ae21cdc3634275808a100c13a52d3985236ec5c052d190ea0adc43652cf96f22e547d18bf09f2f3e5c55d52cd880204d2965cf4716ad4b265fd847917a14b0e9618bc6a58f0cdc5e952c593c63bec54752c388f22fc2960c80305ea201a119c233040534866178c21177a34845c351e7869a479a10dc21b06f94afe9238bbaa57b2f642428bc0a577483462c52b98532201a95bc6c7255e1b32841ce5f21054ad645583bd076a0f6c58452b3985230fc9538952a563123c5e352af836a0292956cc43170a19fc60f52ab97d6123c5ea52a997d611fc5ff52a797ca11fc5fc44bf8f9612fc952d20b253a315a951c29b100d49ce0dd92729ddb22b41a8834f1dd94a866178bbd17aa2a545c3526d868649b294fc1b715a94a76646845f16d54a6e6468c56a46348c462d529998ae340c94a52718c1a00642b99270897f1f2c25f5295a52a4a5c62088fd17ed4a5e47d88ff17f54a566238c5512023002949cba5177e324c5c4528f9f7a2de292ccbed184649645df528d988e308c5df8c011ff22e2293bcc5918a223ec6215275871a385225fd28d2506148c283920b24ea1e942cd87c90f9a4a3c91384bf18ae1ba494084c79a0649fa25fc1bb0d6a392c25f9277098e118c3ac82f305da0b44948c6eb00c54a3e0dd87470722005417d87c2a51b4a0c2839275037623bc3a6928ca4eb482c94180190c1a49d2946c3910f85037e1c1837d07b6037a945c18f03220e0a941d20b25061f2c93c527780fa49da944cbdf01da2dca943c4631af94a1617d88f0a507359c9055281983e4a04916521b8682486a940c8af177549fe6218c5112022ff293ecc1d183224045f8525187b649428e1c2fb238549ee62288ff17fd49e63778c56a4ef01fc26352758a1249c693886cea4e701f40d98e530d9d49c60c281b302c949be21688aca4db116c1c1526b984222bc5de4b358cda19943478b34a4d348d462c526790c6278a916cbe918b248b45d0525fa4be308a932cbeb18b63acc5de4abd957a2efa931c58f0a12149a930cbe917760cc420d525f982619cc618525d868244141dc400180022aca92dc331087a106a92cc8af009d495e03f84bca4ab394c2848078a4a7474c334525186820e02927cc5b116230ba926c3e7117d492e2838046a0d31f4c83452498cfa309a923cbd30782)) (q (ReplayFast.packedGroup 6 0x20220e8c4b503a13f8e1a88ed31e563f8c05a534991ce238c23b883519154a0e2b893492505505e03d81610d921b3c2c88ee720661c3c21b818f21c6505c2bb801b054d505e2b982a300e93ca646483371e51505654e89190a05250e6dd8e0126fd031e4a180c6a82712e48ed541187f622f2a07ce0115292d1640d93fd168a201296dc7d51b0b221c6c288809bef2e246dd8bd69adb0f8c25492da94b3004400a8a58943f004400a8013143d32666fb8d6d193150361fe886a94b3004c52c53eda7da30c2a05cb7f11fe2e229e6c7db2799502600c801b06a5023e457808ea80f29944d3540588fa496aa01c8af018a1b7c31053f3818a18829b1d3d118ad416645790589f3322bc7cc4ab7915e2ada0b4c01702d11cbe458872e9f2b0cbc7ca4e818c0e3a0297ec35125f9278604389e0a39f12e48e748d1837623420bfc17f1d79433e47d90ce9fcf23f47f351a1807246828a3c34d228d3e866708fa0a20f21549b1902f009623c43a991069a6748047449198995f34cc6578d16a61f215447887390e8623cc0dd910787221f0c4f182f3101248bc2c9914c86bb4d0c1ae4f41915e3d02640c8af19013c668158f1892db232c4b64aaf91662aba06fc05d01bd416645a9058a1ff237498750e382c6441a7ccc8b51f312ade1e78ab694ff0f0453f4d21a4d634820b4d0e302d11cbe39790fe8bab22c42ea41dd8d2207726b0c6711ac147a646493f29f2b22bc7ca5031868640c24f0c02113c1473e43091ce91a301ec8f44791831e1e420bfc8d102fd024647d8090a2e701848b950d38dbe434a867c671219d283e1f18a0e81070d540414501915e14027c6c8d11f1947de00d91f69fdb19fc7f654018036457282bc6d320ad45664599158952f19e454b4dbd865e36f203bc85d00ed4f763a2800e852320b41485271a4e212328d0c2cf234147762f791dca2df167c8b749479166251a554c24515513ab62048eaca69f13249ee52d78e7223c2922c6ef269d48de1eb9244a1eb171c91b456f80fe15ba584c63921e9109e21392d68cbf197c58450bf8a1242fa01cc2cf00714ffe043808909c14ff640d87aa9ac322bc06286df1ac14fee0e28776a27317f489c52e5a5ca30245f78bad1c422dda9fccc0917de2eb468c8b76a7a3206c3d493d10f554fde21e8070a7eb206c99987aaa7e711fc3868dbf24b53cee4578f3aa6e730545f88b7926fe2f1a2dcc47f243d06a637493731b9e234c16781a91d0a16e423853f197122efc7108c00a7df23fc7fc4d2d9a5a22229f6cbf311fe309a9f5c69b11754fa65da8bab11fe2efa9dfd3bf17714f9e1fd869a9d6b3ad460a53e58b261ea2875c21921d54f8e2cd87a88dc3161c3704f9581860f147ca53df8d2e4f7a88ac69722294f869318fdaa7bf0ff446153dda78a0f245b753db901621b29ecc83510e94f5e3068cbea7ab3ccc34d53d3843232fa9e8d263279f4b045a28806a79b0ff445e53cba4ae23e29e4cca326fd3dd634b8f74a78f0f7445e537f866e0f249bf53c587820f145ba53c386b61882865c2cb00c53a061a0860f0c1a432c9d28e80a783167c2cb88889d773aec09a53bf975624045da521fa43e30722dcc1830312144436585b90f29377e60188af1759266e5b5935b1f9106a66e786e91336345c65585990352377a9dec2e71a314eee0e9861ca773308c60c88ff17e14dce3748dcf11a63f242c9859903524dca9dbc3c71c194ed61e183d116e129fe53f90d0a7672fac6108c5b188a2e1c5ff8bbd27634aa47105371a6e22e1a9d7c6010dca1a4431d4e51830a3942046c34501194eb61e88e9ea75738241d153a98d2e3d729d3c6730cf62de29d2c1f700794e8e0e68124a743006408452b1a5622f729cfc6e91036234a9cec2c5059613d29adc82f26b54e6e1e18bbaa2c31b1c8b086cea73303b41e583a0a72f203449452b9866222bc7f2892311511aee64686bb10464ae29cac4791c414e4e23b88f8a0b303bc05e9058a72312ac2569202a71f20c410b87aea71b2fc45d58e0316e94e2e2e285769ab7356c46c5389935a23643d782cb08e14e1e614903517014e1661f81cd1701495e03e92568adb12e447c416580fa00642b681650d9d4e0e0c18062a7031fec469537f88f240d29becbcd178e2e9c4828b70a6f72fec21e8bb8a6f317242e2851300f1458e2e49162a6ef0afc63f532d8ae6123499691a2a6cb23d417d9364827b06b40db813ca6eb12ac2568f76a6e7017c2cf8ddea6e330846178e1117794d163079344a6df06b425e536d8b221b3a8a9d22f22a620129b5d0dd191a20b486f51698ae245a2941c81725054d564669354a6d320d48a550ad97fe31145ea8c2f215a2e1a9b3c4b911e54d9625d8f76a15b07348564077896a322c03b50958ae642529b1c74911e1074625b9233002a004452c40f981f200ea0ccc19903a14d8695b905ea6bf31dc37a8c9711ad4d760b180789e77232479d535b8de6234a8cfc57300ed453e8a790daa2d32a148cf4a47a2d245ea370c053148e1b82707ce0f11a54d661a78436a6af0bcc2195355866226a26efc6c71bbe1b2a9a9c5ed178d28ee00a8a3aa6a3114c24f84f4a69f180431d534d97be0cc45d8534b97c60cc45da533b9752378c5d551bb88a64cea8d1c01b2375441e1a891a3220e00429a4c15d0d9d4d1e1e98b389917) (ReplayFast.packedGroup 6 0x519c1c88cb50f79108e6ec86c90d9e3b9c2c885730e1e00f40c7835126ae438a086c1090d7a043400d834f115a3aac211842f008e4b143e1816103fa10dc8c486f319561b2a217c2fb10c510b646287f1265e3952211c34f08461aec15188d9086e057463b410d8d7a0434215c60d26be4bea086c6bd021a22b4515842d0d921b3c37a842b25f6143498382fb05ee1f0a215c42b13ea10bc8b3807520ed1af63079302821b00f430688ad166a10b437a86cf085e1434a44410982121f3c08686071596015c40b86bc821b04249b593450f9e043442693210f7614d42dd8079069e322c1218eb92242221c27588bca24314a44568d258bd613b662d921524923a6c9098c45185e2ffc5ea911b0c9504369b593450f9e349440b834f1afe004c0b084330bbe22f41fd84ed0219205e9b593450f9e205c01e860d166a40cca378015063a213c6c24d258f9e1af400d834f1afe004c0b0843903fa44f235ed36b268a1f3c40b803d0c1a2cd435e850d24161b3c427815d0f7a1c3c175859f0b2e220a01ec03d007e1efa59ac6c70d920584a33850d007d205e9a2929d2096211440b89e3151e057491e8d248d7b4dac81987cf0f7e1eec01e884f1de6183415381611bb23b9c21a41098d7a4f849a292990c0e2cd403e85390cca19b4347912102112cd635e92990c0e4f849a287cb00ae2cd48e986c92376522294cc6bd27c24d1497f948f00fe40cc3e59321292e51e43d587a903ee166c1539298a92f215c6458cf30a6a2a3aa4ac0472911523ea4786bd27c24d1497f8ec9a06651e43e587ab0f525224283859b25fa00fc2298ec8a91f4bfc35e91bba7c21f2c825881d202646ec0ae90c711561ffc36753e1922205fa97fd2ff0f964c84a4993e0a5ff4bfc3068ca526731f2c92a52ff994a1b1c99c92ff0a1a1f2ca4453398d92058435e80a3194a4ce259ac8ad14560d3c8e98b34a3970c4453f504ba68a4a748258015002600fc8e554898f7e1eec17c8862a8ef1f4c11d87bea673123499c54359916216400951cba3964b1299cc047258a21647bb530790c641a2982c8371835044e0898c46a40b1ef412081fd260a45f28abc7c3258a07f49824c9b8de6462464686f518ee0a6ca1a491d8e3a2472411c82311564814410856b11b24c1c3654823915a4ce464d882311b13bae1f38eea923b24748ab442f98ee10baa33c7bf1de61eea881c7d3008e32e4a4446bd8f961af4303912100ae22b41a8947723a61efc3dd9467280208ec2e2857310c51af63e586bd291e01fc99094930f9622f466c869b27c20fd4a068f331dce440aa47c6bd268a4b8e3e588bd19b21a6c1fa940d1e66495400d8fb50a42524292ac047291e32fa35ec7cb25c64c84a49807f24aa1af49f054938b8a17043dd46bd8de632348c486bd289728ac88153e1994a1b1c30693a527ad4c863de85c90f7d49568fb94492486329436486c702ba15c492a947ea5c71f2c971949328964c849f054938f961bcc64686bd14564bcca48c52724965002a25cca527ca05744d687ab0f52512c925948fa74a1efa9f2c6cb0a22163c9f253e190364ff49f087a8a5c71f2c8fb9449194a5224971883128955226023803d0f7d4f7e1fa8cc6a4df49bc36753718fb64f7a370cc2f18422bac62d8b6517fe2f545de8b8729122a5433a8449088e26fc67c93710dc23482793c32f1e4d52265ff8485291124261a889088f0b221c3c288baa91b4a44971548b8bca1e2c9985489985e30845de8f95170d521e00d8fb4a90b1a5c45d54838536404c4035421a842235aa40c3f90fb20c7c10e8f75008a09faa3fd2f30f52164c0315353a6a62f2264ac0610b263252047c32f011d4676948919ca5e71eb416687a8a53b1e3c0b0934525f201d23c7c07b00fa50620efc6e91b9e4a7405184612312166465587950f1e4bcc34b81dea8fb01f4a0b547b896a23d2a3cc59f106551de01f803b0cd951d65de8bd5065e2ef45ea8b8728e70f14701547187f21f6c45e546f80fa01ec0b0807524160a9c2c884c682ff05fc051546d8fb624da9abd357086d51ae2cb9469911221fc177832495ab041c56a54678c0e2cd4367546581860492a31d461180619fc5bb54618cfa1a0c5bc545f839a2e1a96ec39f128e4b72a2ecbe318322fdc5bf8bb5087a140249bc3fd126d516e5f88b7907922f1a972d2e517b5514ea298bf8a8b32fc46d28baea8af2f6c8438b8e89ef13dc13d545587ce21aa837c6cf20de1b22a29cc3f270a3e6c3bd4239869212bc11c545187820f1c5c54da5878236923d8c21d0f61513e02080c320d9513670a8bc4a8971ea446c85212311512637a8c8d135a511e10e87aaa88b1f6445d544385de09f256fc0ff15bd4d7e9af929ca86b50d49514e0b9c1623920e9c1d312095106251845701461bcc8d3d1a702fd50fe6bd888886770cec485542ba4f62ffca158bd4a87b017c02e8832a8771f641f9916ca8730d0c22d90ed06fe088406a8062a643206c99094378f5e0b443d554358d7e10d2a19c3331e7950c679582a6a85f120418484dea85b176ca1651578e3a455aa16cff710e950ae62d921322ad50a63a79427896e23d2a12c86f1bb61382a11cb6b28434d6c8c4541f9fee248c26f541d83921ddaa0dc1c50ef541d6184886e80ef01dc1a8816320e950662b9920a80ef217415080770ae6)))) (q (q (ReplayFast.packedGroup 6 0xe41fc90c709de1ff476b4135a7c21efca00851307f214846a184530e1e1a6c277818f04de04d2211c079053a06ec0b0874b00f601d4262878f1156108a262c07d0036011c27444238f9601e414e807b037605843c792fd06a201d49f0807d0e7652242868ec91f5d0a7603c829d098a1834307860708462c448718758898b0a7403c84230f960434a338759085714dc32d8eec88471f2c39b86bb28ce50d439b86e109d90a763e58079021a499c35d84e3053a22ac97a429d80ae01e408686bb24ce138c48484e528ce01d401f88c30a1a0a7427a878711750a7603a84530dce4c2203ac07900ea1f3c9b5810d053a006c1a78d7f00261cec3a58161037606e4769843925f239fc0fe87bf0a5234946ec8ee71dca373214ec07900ea1f3c086936b0e22322c6ec829d108a1d7c28887bd0a523bd4112815d098a1cec3a58819007a15cc7d792491dce3b4c1a48c5b1d3649ec215889f08461af65ff848517a910ae35e8a9d1382246421546bd97aa24fc5ff442b88562f249a9864a898b1aec370917c853b01d43e78c8b1bb24dac03c829d00f61cec0b08819007a13142868faf20663b9c1539046898b01e403a829d0e96234474d936b0f9e322c6ec873b0f761efc41a822518b650ac54e89c117aa10ae5de913517fd0a763e7810d0d760a7401e801109c6242214ec7cf021a006400a88c3109e13943c2410d8b8e172c3dd407580f2043435e807500360d3c4568eab0d860a7403d81bb25f2218c023915680eb131435e842b098a1af40868079147a05840dd807518161f2c59a4c0b9936354259ac4c51456043451e86bd00ea01ec43194890f7a143412394491f5d28f603c86bd115a1f2c01e88c328ce1ba42868dcf084e1b32262c10d00f21314455860d0c0e1b0c51e829d00f606ec21c92f903fa218c017429d80260a7421c82fb008e3bea51eca3d098b015c3e5810d00f21314456835111861d2c97148c38eb2474ca334819837206ec7f1478fa86210e2262cdd9021a01e4351875d0e6a1ceca3386bb09da138c4848a2b007e141c2628fb48dc321641508809121215cc01f44ed8e764c54008803c89cb0bbc17587bc89c70bc417a87bc821b01e403f93010b8e172c3dd87d3021a22b45159132821b01fc03e88ab24861b0c121911280f3043403c913d00ae01e20efd305183901e603c810d03be1f2c921807f2642524c36386e72522114c93794812895077e3e5807903be04349218dd900fe1a8c99094930d9e058c27684e31456091a271c75d047a1312086c079021a1f3c3c784e5002e006c1a78d7f002605848378607117a22ec34b948b2206011c3df8dd103fa10dc21c84e3035a0ffc3ca86e708b5139603c810d0f1e1f3c6458109007a2cd4a4686e709ca114c19086e1002a12846658ea889cb01e408687cf0f1e322c084803d291a2cd4370920b0a1a1392370c7cf062e205c6ab44e5903204343e78c8b00f21e3c08484ed03be37643ae86a30f76519c3df884f02c21b841a484e522651b863ae86e1086513969b884e4903304343e78c8b00f21e3c0848b35007a523416380391112205e3c588ba8dc311dc258824726e21b823c7c7cf108a1d7c288919d291a181c02345118536206440244e9869e006c00b807b0942218c8ab410d8f96144430384e900360434a4a451180ae13a63e584e889db474c85c44e9821a01e46459489021200fc59a850725e64a42262c4c509cb316c5ea8bff090a1b82262c3fd198d11ce11d8fb4862b303441b8c0a821b1f2c08683150c0e41da1aec0470f750c5602b810d8f9601e40ef8c8b233a043435d881f20950436645878f260601d2084c163102e329203cc0790f9e0424086801700360d3c6bf835d00fa213456593210f7608dc12181f703fa46ac01484c5021e0c5444384e909ce139446184371d761a6a1aed1bb00f21f3c086834f00364dac08484770d764c8c25081611d7217ac30384ed008e0d541a781e50f9e10243dd8cb90f7e20d40fe84370876116c2bd8c5b1d3649ec90a88e5153a2a8455189191c7e248c9098c45185e2bac5b28b2918422f545d18bff08e6459c866864b078e1364077830506160d74494852f120513b60868109264601e49b5834f0f9e1aec2508eb90c0e17ac0b091bb0a2210dc0fe87bf0a5213b28b3d1671841144677385111dcb017c77251bb821a01e442282a3102620128b3cc450ce230ba890cbf722422f32211c423185d44868688bb488473a6c9098bd5177a2ffc3258e0121a1043603c87cf1916043442694930f761b3c29a935c821b01e49b581090f9e1aec25084b102c2043475c92730d9e0d4403a850d28021efc3e787ad04d222f2086d36b0f9e04349219282821b1aec250842280f3043403c9121227b1f2c99081f727ad438e2b890e2a243015c03c50e390ae32ea4f7c5c50b82374a14bc297086d01e6084810d24861af4456932500f1205e9b689ee821b1f2c0848817069e006c08686bb09423ae430394950d7605842509323069e11dc151843721c648ac01c8806a1c710ec3038e9b003615ac22d80470f7e32e4112923b18a62f545d18bff23962ef283bc01b002e495275ccdd9282d205e084881709421f2c35d48178f96043408486bb0846522440b8c8b8c1a183c01e481782c23764a3e86cf0a1a4bf2211c1610f1e01d430784228d77) (q (ReplayFast.packedGroup 6 0x40ac6aa886f10da05ec7fb40df826e037c51bc8f51a5e4e4206fc1371c8a31445889423026e00ac7648c43183e30b46258bfd17d2233406f8bbb1cc20cc421e8ba1195235845798a372406217c9c98fe5181e279c4f585db0f8e2734712841919be1f8c8434a3797762e84654802b183e22bc7ea8bfd097623e441a8d77146d2bce21e8331119a11ec14590f11fc928de0ca8311087a0cc45928ae7146e27a44f589b51c4a2bcc7838874946f06541888b2515ce138454181bf170a03ec73f81bd146e055c8b289ad055a3c1c43a8a75136a0d9410294368b07160c72d4efb90763dc2730c0a91dea172477d8cbc81bf2c447ea94231d92392c30680df2486398206fc3410056090c10c820301be0aa278cc0a9047a3bd48eb8cbc9deb08f48f84b11826e391462881371d92508c588920317fa2f4c78c9247078e2eec77a8ba09e33508c5e98c2d0056307c62181371d922c4490192071336312c5f488cd17fa11e419b85ed16c22c94573819517763bec457843d1742358482c83111fca4ae453f8a87232e27ac3cd879d050e1fb41278e2512063c62186c80f061a21ba78cd3971e313f8e49a890301de42c277ac7cd28923c6c77a93e49df71f34a2493e502ae26b46a18a4c9deb055c4d64ef3896623d2773c1cd16ed3b9605b908a9db3146c6424ed797c62f3423c8bf68e3f330410e8062805b1c7c0164ed39f8a50b2764c861026e23c272dd3431fee24ac21f84d88ffb10fc49541378e9e1d3409b80130ffa004401f8e5b1d8b1f2ca334e5b9cb604de09b8749205d372e0198dca9d831f4c361474990ba1d343a482f705e62d5484688089d77206c9fe8a8f0f5d0a4e25584570526235a09bd0d7026d3ae65ec9355175504de3a6874f026e1f2435d91da826f0c7409b46b9866e1ae2754cd3117292a3645a89c112320e745468ff29d4710f453f46b9916a37fa18ec74f0e9a1f2c35d8efe826f1ae40d78be918a22ff40158c1f0e9230b42f68c4318be1d3c3a687110d320c74607923d0bb6392c4568bd308f2250c5c28373174200a418883c7026e06fc3bd89dda006137a1b9c7cd13b904de1a3810f026e0dcc87e4dcd8f122f8a35cc6b91b9a315c368874d0e921d3c18e923d0e2200ac64686f3106222b41968ea3151e1f343d78c0f18a2310c5dd8be917fa2e8460f82051c2a22bc21e83cd1db2294a751c86113ba1ef47da8245292139be9478c1c9b9b315c3a687490e9e0c7491e88611cde373417b8b6b0f8622b421380470a1a1b32737c8610e9a1d243a7831d13ba1eec9258fb49b9b1d343a4874f063a48f443086b9151e1f349c488ad00be0174155832b05fa09141a980190162373235cc4b518ae5084149cc8d0d720a4a6a8c07b00fe1aec8fe45c18b821b3a11fc4b9047e0d2c1de40a7814e43022e0c5c10a1a41ba3fbc2190f5d1fd63fa87f68b0f070c78345818b0e16043b94d439d0a2362692cbcd16e24e8c5e14ccb84423b02663c2170f5529364d68063149a2362015c02b19c2315a662cf6311ad22766228beb17fe3f345de47f5913a1fd2652d4931ca61ea4a1e947e951f1e841684a8990c223c24eec86113b9278e6ed903a8f132f3473e8bf68dc31d343a789e286030d3c86040778a46015c4568351007900ae0158749198a408c8ca402b86021804370802b10aa01dc544874d0f12492c6794a8990aa47f45889271008e2d543dd922305ee41a23c4c02b00ee180445688550e9a1d3c544831d13c6190495b80a7233d01de30088ad10aa015c03b83510f122a3c3fe941880571b8418086011aba1f2c456802b194a148c6638b1120de492c28880b10f7e01ec8819132998f1d343a78510994b180497987ad22f60dc40fd8641014e0d4a015c601115a1f2c02b94231bb20d4401e852325e61eb43d48fb522f609a4387864120fe50f40154c758f9e212c84288f111e61d3c35d4c638396136a22cc34324da116415f8436981714343dd4b3588f24f2452e4b1190be4f2a370c6011f8635741f483e707ba1f2c7ea86e10079291e25c8efe947b08f413d49098662465a40cc3cd16d91ff63a6874f00291e263a6885b22d11e1e00c801b06a62c3227bc4f71de6510a3c2c0cd0c7d1d7e34a860121f603641fa8a470d2a0fd463182d111811c3e34a903c8dc3148c7da88b923b10c0684290d70602003c7bb4301a8820c02211c7cf0845003e3a7800e8d8721644ee4511808e519a277ccbf1f6a088c030852689db08f41f38f431d4513a65ed8be70f8e2e3a262d4930a1a519a239c859101104d603a94290269108e425917c863b006c009804710c23bea09ac7cb00ea04d43a6874908460c7400c801110c212d448482f1008e1f02211c34f002648cc4309204863b01d409a874d007a322ca338dd9002a32f428384730f790a76480801c835f2184737413580ea51ec0d787cb026906be03a947b1a5e004209ac135002634bc03a413580ea00f409a86bb227e005209ac85f0a6a1eea03cc9c11b4901d603a8135035e01e439d874b0f9e334c137d3e7117906be03a81350f9e01e40869467035e1d6432d8cd8835f04340d7801309d906be427831d1aae3b143c49350826b01e414e81610376108c97c92a50f9601e403a829d145606ec0b0842325f231d40d781b90e961cec4568351162215cc7d781350a0e1eb43d48fb52026) (ReplayFast.packedGroup 6 0x2f445e18bc1106e363248ac9151b393e4e7c98bcc9fa7420c7e94e379c6e4af44724fd39eda4b747c9cba716e22f0c68c8bc09edb2ed45fb8f6d17993dde8b58bfb177236945e84f6d890a369276fc8c5118e30d214bc34f052d086e10d80629d930b9c7e64e658fb234fa728c0ed116a19e484c47858d2a18143c24de798d62cf26b6c22100c531ee4a18bd698eb07dc7bf430186a20c0258cc6d72839292e7b68c1e947730ec62286d3184127dea318c090d022dfa4f0c6d31ff1268e46a88d308be3a224c3c79d143125d63e984ec918737c471a8e3690ff149c0238637202d208ea4985768eab06e418c474f8b361c1a3a6c4ad0d751d266a280a9094e32d239cc8ab0a250c663aa800f0eb109f62f785ed184908ee11d831904f91c6e61b8c41213230aa371c00f231d0c16182847b2015166646985990f3104fe06d83f50d2a45e409f46178b8201fc1778d7b10fd170676f943e8aff17bc61e4497945233e45048a510ab227843be431391aa234c159c6fd1f9101ae0f382d7056608bc0358312884708bc4c3898d120e01b42fb871b0a5e192a18ec7cb264200ba181c00f17c10b560ff88ab26421ef442c87fb1f5e004a0e7d0130f5e088410c82a50b22018a0d9d01d11a606344d64177a6ee468a09bd1d30cd90076007801d18ae316462888fb11fa310c6578bfc803b003c934801d17a6315c6578c43026e307c30b8177001e49a45e987c5183e003c62c8c510e22312c6f08aa11c7e32bc6218a9d0992303c3e385db1c2a2e843bd86d10dbe47dc0e781b3063a2eea0e7c00f0c0e1d2c3a388c324063aac35d84e309ca0064058823b05fa1b34595947f00be4e2a0d9c8af18b2312c462832f06be24644e08b2515ce1c4458c8c2d262e17b44e48497211226ac07781cf0f3a31ea0bbcc1f001e316462892690e22312c6f08aa11c7e2a7c7128caf106e303c6218c510bb6385478f886c826f31443888c4b18ae32bc62184c90c261804377899b17760cbc21181b30f8a19bc0078c5918a21c446258de1154238fc54f8e251536298454e89c1188620dc5b08ae70d46303c2ed87730ef605dc09b88730dc22c64616869f262e044424b85c1039e0c0c16a8975125615fc3fa4497832a125c0788759074a171c11287c08dc3003c3a3865b291117066078b250e22003c616869f022239e42d1852d0eb2268c2ad8fae836719bc0d944238dde49147fd902911a606044d641b38c26003c62c8de1154238fc54f8e25106e2d8457386a31fa606cc3b9431d87d6119c6a98de71afa51248b68b2b11564ada0d9c86d0ef605dc09bc80d101e1b8a015c58113ed00766288c572846003c9208ce10e2249a460f8c5917d2393c54e8a9b154626d44e089cd12462f4c19b8bfd001e4bdc9348b6b133610ec5dd8419207622bc923836505ba4342007c02b003a1ce409b8135261e06a484288f126ca007409b904d0e7200ac544800f026a409498781a91c8a42143e581b2801f04dc00e8739210a003c6bc8ec4836732949f286cf0dce4a44306852725e504de00e81370366216c96b41b3803a1ce409b88f111ea217490181b318ad0a761e48b84852708843d541b3803a1ba496b93812455065e3e68f1a826f421409b416d832e05b47c94137826e480c62b801d0e7223d437481b3245632ac9984137803a1ce496b82fb11e90136942876e803b0074817885511e21d24370401d809a007409b908505263ddc3a7800f1c8a48fa149d0d71dfe218417692db247d04de62b801d809a0a4c14e8137210a291c2118011002a004c51d801d120235b4525413785260c7409b8cb6863b013414e927f264e504c901429d8e9e3992149cd030b8231d42e0908505260a7447a88f110c24094411429d8b820a4c3a7829d063a12f214ec74f009a421477f931f14960044009829d147517062e0874d210a214e9c888f48e9b170409bc74f0e9a04da2e0c04d24fe3914026927f0e9a1d3c90188531dfe0bdc8964293805604d42e0902d0e9a1d3c14992028b8300ac09a804d26d649fa09bd0d72405013609b8e4d026e01340158e450b8204d43e58ca51d92181c45686c70d9e43c47284ec9826e3914842802b009a1f2c764906921e218343079254a1e300ac02685c10f96329409b86c70d9e40cca3c815727c6018a834c0150a212d162868046935f11e41e0839a8b83013409b88f111ea34bc42a85c10366208e3e58b6b26b64f9401c89b28b83170402681371a5e3b122e0c13711e2215469788f5197a41a40d985c10c1a011a06fcc1517ba2f1c75a9373116a26ba026cc5701be0134764813723fa21545a240df809a037c09b882322c623c2846c9cd24b5208e09b80df1d92480c83488f4809b04dc779804c82133c24853404d98ae037c3038ec900ae423406f860700ae04dc76488230056480c08491d3009a199407e86a0905320a444150e38f921eea846c53910be47e283bd459178d160e2c18c6ea0df4b0c64d50698c0e06dc0d985c10099412e1a28eaa81bf04dc72680de9ee307f41234c9b98322fc45d78fcd16f12d1640d9153151e2d12411cfcf240612dc64d88229cc31ea497994789cb724b4494890b1fc603bc5a04d779206242c4948967050e110c0a7841c81bf037c62b4a599a5e296447a4d618432322a52cc4bb14b10afe15f82a69aab087c1f8837c9623))) (q (q (ReplayFast.packedGroup 6 0x118e307860d2181086e5e586d31799084e78888e281a706ec72c403d87d600f410d859d0b3e034c231846706fa084c58690c081a7034c302864088c7315c3e98cf084370fac7828463043500f63e68347068a00f42918d52a64b167c08b53238ff61eea98fc6430c8217fc34f530b82ae1b32984c453094213d255cc23d0fa22ae2983c69719a54c16427884d15c9185630a866ca6071c9c61d52ff9192233c618800f18494bf65ef833717914bee1ed8faaa5f304343314415904a105297ac1f7048d4b963498f12a5c72d7c67b8b58a5bb300496dc00f17e94b5e5a48808a5a33bd456a823d015232d40db83b90a6e479a3a8c7530ea22b92962d17b26c14af647182e511cd3f3e57287431f9d4ae6251817e809b4a943b7873f009a32bc92b92b7a6de1e5a952c9a3135a1bfc23088d6a53b2f5c5e48e9b2185338e3e38c6b14123644671855480df1eac3d482690c66166c037529990364a1646987a92507166c4d95271973a0f9c5e7526f8a02023c5e1526d89762b9243dc8d70dfe324240bc87b102d499e92b88f30b9623d292ac76b0c41493e1ee8bd6a48719e471c48eb8cf217d471c48e991d6225447450318686117446a88d7082e26b4418818525160864818450f9efe143c3df523d8d3633628d1cbdb180a2ddc60191a317893c061f78ccd08ce045c7808caf03c13c062338ccd07de26b43d1932a83c3078427988f503163c020f0c4ad0956078427c82c9064d48ce38b87729c2f2cf470b8e94a4570734341877ca4171c5c6f152058e7e0132901c46d11a947662c0861ca3af01841114fdd90363f728e5c7cd0f7d0ca616483289d6f26b4418881b08c23ada8ddcc7711b1342636985ef1a112b96008920292773a2446d40eb9426193a050c8cf0292070423e872901d6423449d403f866217d40a580e701722b9405089b8802b22c45ac872715b1004e5298a2723b900460088013002a00fc762516589520eea88dc0ed152e446c2814e078bde381c643515ba79a4faa8a3ce01225544e63488cd2a23b1be488e50378e4e40da87ec47721a13cde80e86f9059e234a789c6f90c79390679b86ac8bef17dc3cd8a18856b35d424284db09be0ad4a1785db0ef644e43be4b93a4f639046224a1f8eba30bc5c3867924f643f2500c693145d25566c29165237904765d68bef0c26377c66c868f16ee07240078c070bde1b4c8ee8ff9145a248c6088e73023a303484b8b9308ee2972331c6630372519a48ac10d28ce06e433441c998262eb45f786130eba2ddc9728075180e05162f781438da61c5c7fc411d8fa6003c60386d30bde21ac49b804b077e0f9c5bb8bc5018607347fc89150e22425c5ed8a89096e287a07bc8cb0082176c36985ef1f7a1aac3ab8a5314aa15742af895b140e389478989fd14022554806892b039205140608143024a04741e580f6a01b203c8064fbb91f61c5c70a453b86820d1429d91d31f754516679915b0f7d2b560548537047a1f349908ef5228e00f41a58e7f228a2b528d5c59b07064a2c31c8706874723fc5ef8b7307462a5c4e08a9d12a5468e33a8942a33f00e40c887af0b3614249278062a33b180c291864100721eba8c7cb53001e2da28bec71d0e262f5c0078bca8e1717fc72e863f0a4a1c2a8bcca8f275d45a667985370f9636d40fb826909dd0f5634883d4a2cb179c0308324a2c70a2c20c47fd88821ff28afcc5b0e2e30ea8abd38517f143ee5ff8af521f5454e5fb8bcd16fe4dfc5f150fd970e2ffc87e8bd486bb302ca49835ca27b1834645911384863dfa881c60d0c1e00f411b8f7ea1fb316c9098a97215a24fa87dcb87174631145ff8bd51876304461781cd1ca201040768126a15b2a744e089191d7d3dce54e89c1128d3c8602081cd12b6270450381232302155c74a8f7301ca13f47904ebf9d7e37b2821c507208542265038e949c8328ec5c38bff17aa308462d8c3b039a19fc38b8e41190d32862948ca09d5b1c744a98cf71fe537066e0800f04f93a9e02391ab00fe43ea13ecea704fa30526b5cd6b1d5a4af21d1ce9d25120e8a6bfcd7f11d93c3e5628c249aff1c9c6174d57979612145fa49f38f9e355c00d8219117627cc3488cbe93e735fc871884b0f9e355c87583dd003608646fa90fd117619bc4128813242a20d441383f5077e0d14a1d8cf113e649ec74d8c5b211202dc93d8b8717aa457c9098c2f215a3c3c4ab50fd9a7e32fa844c38324da38dc21d90889aff1f3c6ab8219068a50ec6bf801b19e232fc69f91ab008e43ee42691bc9d4f09f47534d579aae1f3c9e38d31117a410c283850f0f5a41a61b888ac9aaf1f3c01e8347287641a49e390432356011c6ab82472641355e2728d56a1e3149c3d450899546248c5c38ba317fe4d1c5f55085a1c6213476250698f9e00f43058d1aa09b1d0434586669cef038409249f3984e27cc5e683dd089538f62cd806293e7438c4258c47116238f43e78e77173633c45fb87bf044a213c41a8387090a0f1c123821921d637d41fa882516fe49ec07693ab11c92456197843d122916ce4f989f9126a014c2d992d0998b1be46624079927e121403c8a9ca04b2f3438b8bca9f7706e43324b2793ca26244f489c111662c9c7dd92dca02f420c80b8a9d154627044918f93116636bc1ce848f17b13f4e7e988b31f25405e87f930b1166) (ReplayFast.packedGroup 6 0x30543a68a9d1382147c5f88c1f11264422a05c80b0fe54ac63e38df0a21326649e38b791bda2f1a3a6c51f17e223f460f93b9183620dc445870d1bc22f7409a8c170e4e1c5c60a8ae91831147e60f93b91836222c446874d184620dc28f8c150f9644246d68c1919e2177c9358d03254a305c958940aa213307c3e59411153a246460f87cb0a3e30543a68c23221249ac6818cd90bbe305c3378bc71d6a2d62884cc1f20c71f2c6784b199b5a38d4048451f98421d346118c1f0f96339c60c88fb2772306c41b8acf16962c3c449888b1a0622f44888f790bbe305c1df8b9518064a3c5bc9463178e1c5c3e38de1153a2a6c54f8aa11382281c5308e25221238fc8318e9521b23bec58c85b309fa147a3a6cc1f0f96505c566804b0e99505e60f87cb251a33c4657926a996b172c18c466b8ede1a2c39f84bb117e23c41d58cb50cd5502e39388eca7df22443898e3912861b448c38bdc9adb35b41be53b9a77230829f4ce011ca14f9e1a18347054a14248604f7b90263dea0c3c18709e613e41768326a7734ee4032c81b082e234c0c880630596467c03253e5900e4f3c540918900263d929ebd0871c6a1c329e4c7cb27a24ff440d903123121ea446c926300263f6a9dccc2127724f24410c82111a64f36655859b1fb94f263ec9298a04340849a853b998422084818805f0016073c46953ab8e8a2b929d1c7170d56439c10949d3942a274a9cbc88b111e10b28eac3e523a94e4e00d8f7ea7031ea43d593cf15024dde85f85c510094dbe99087bf1efe492ca43536d8036005c9d287b50f55211e423884915c94b2e9658caf188d4b2e3ae86450c264a363e5826f84de33628b5d07b1159456e1a18436a23f0cdc7d88e9ca0fb20142e288069dc7215c7714f279e4e24fa83dc60b0c124302752c2251b213a3e32586510e262b12739c4af20f9385e8c4870121b904ee34a83f501b204ea3edc539021a4652382c8650eba300494a908686a301f403f84c285c70c443e38cdf1016385a159c6d3187909e686d82b310f50746009918710d60fcc5de41c986a2447a047ce151759004e09a86d10e0a40c448882790026023c3ed915a811f1f6c691903f1ce622ec337808f17e2306460b8bc716f24ee46118d97190d023e3ed88bb0cde22f41df8e73207e1914691808f16362b6c5ab8c3317ee3a3c5da8bcd16fe311c2f788af065e22cc24293611446262463c89f1135223b47b68daf20c61aac0f882e31d49023e0e48bab17ea2f0c0478b74839307440e493e9281623fc61e808fa3ba28b44dd808e8393072494688b3090a45ac54e8aa11546289c4ad89b5138238fc4918001219a336c9658777039a07145b788af065e36942f9908120f603d28b5cc87127e227c9b741d197962e9c5b88bd70bde4fba009c279122204d438290310da20744009916b207e4db443583e717a22f0c5e58ba716e224049b8c5ef1ff14db60099455179945ae3e9886b11760ff434d4f87920a33e45288ff91fe1047608e8c99277d004e3e9886b11760ff4009869a823b326471c8baa802704d438287d3117619bc43583fd03a209e448890310da24dac94a8387251a22cc08e8d5722d612145f78bab17ee2dd40098e14823b4db49b788c711ce2a745508a271c7e4d649b089051f0e04729b7cbb317ea30cc7fc8b7ca6db227c2f788e71866301c93a8c36a51b30f42f7928ca6d7012c5669365896e12d45724acd80964d920e8c279122204d43688bf11832305c60e927d0fa621ac45d83e707fa2f1c34d8acd149e26246438c23009607449b2c8f51dfe1d4c5724279826a1c4413c8c19182e1c5c3898c23182a23d402581d084f31c4413c935f91e223d417d84b726bb217c572535192024d429accbb916de2ed49df8bab26a22eb213cc911026a1c148188f0b04f230f46238bbf207e2e248ee8cf914a228b44dd8c130da22e249ae8d2317ae023e9ac808ea6bb311c600929518aa4d462ed922a84f304d4382935f122240c436893510bde1c5c4638bf7176a515481288b3090a4d845118a2d18f24d744dd90d1188208949e687db16fe0114998808f040a10ec13c88d510f245229b0c8af0c42030ca068b7ea6bf19bc81e89f6a6bb23f424288b3131231e447290d1106a08948a453519766515461987230e422fd447f90251aae0f041979351186e4f345be8ab726b310ec4b153519aae301c33e8bf511fe2c5c5a98ad70bb621ac1fe8b7d0186073455b922b0236112452d851b283d469e22991a6a68f1a4437b863d145e4d1606890c0a6630cbca3941198cea04644e4532f868243a63d687ab0b3a43a2993c2a326b143f61018431044a43f227bc27b00f613da992cae504820a7c42c82fc8cc719a43318664a36330b45c2867b181d1bde37b91b0a6471eac3d482210a4a018a54cc0db0df618f229dc8ad153214ea929cb89106e2e028d9cae5048e4c028b6c10d28cd18363e6916c8a7714ec3064f05970a307c3408c0e816701fc42b80b29cb3164c8a693229afb29dc4394cb18e2e30621f5c85710b22b9218fc4a115c90b368e987bb26f25222097d1d30f86034c1c8403d8f9a00f410f846707d60e1406a81170b3e018c18f827f025e13e201ec46707d60b3401e4b0d8f7a4c84431403d88ce35f401e91b3022d0b361a38cb106fa033c166932500c51836455834524a5)) (q (ReplayFast.packedGroup 6 0x219413f8ba3117a0f74835427f87e6087c0cb827f05924102171c003140e3894171506b849241ec9475069a0d638522f4c7cb20d217a49dc9429a0f6392a820c21f208141a683488bca7a714dc8fd50698bd21f2c9dc907b20d24f4aa11d0e70d594f5e3e393d6a7a71f2c9dc83f3197e1eb42839144826f40c409b53b980364f4a9d5c7a306ea235299fc5210f5d4b0e43292751c9d3b9e7738bee93b72a6c4e68a1714c233bc3558eb521b2157c4ed52b790364ff49fa87a9217f4f3ca4990bea40b3ad47ab45e98f96336464d85e89c73240471c50dd8c222c52825c1bb0631186e30d81209a3723f438641e188de26b20e3c0df115e43745dc8c53038e326c62041c781be437462988af177231443ae9205038e30dc38981e10ee230aa0e3c7112062003c90887cb1d56181c82581c727ea0d1c64682cd24c61b1a0f0c1e10e2240c438b871318aa30ac09bc8f111ea0bec6ae83dd20921f2ca0b8b151a3604da0f0c75d07de119c6818c370e2e315408b886b03c23332902d0dd18a21f2c86e8c51117a037c86e8c51240a2e0c33f8c53115e2ee48188be711220fbc1ee83f317f62f444a18c2b282e2c54947cd1b23a645126cbd29717f6365c6f1520581be22bc86e8bb9123e314286ed0dd24d627cc62b50dda1ba037c4578bbb0faa209446988d5240a4f8c68b5205904a235446987d5240a438422f9189002651aa902c8250faa3a144d946178c2e0b1419250dd904a437451951ab8296106a887d07b145544261e380df18862c945738b6111262244445888d1872292c38b8c87153a2a6c4e08a17230236bc1cf86ab0eae08ac0cf809b0ac2157c63850dd904a002a86dc3451fc70d1c86049db9256124c49889db11262234227841b02923aa275ac88f111a203c14387f29d53224c446892912623dbc49a89db0516113c20c4c9b852611b423789ad159d24ee110893a94b3035452c4acf9d12234a52cc3db06fd1ee68d588d88e9b148486045b18a0e32fa067c347019e0e0a28fc88f111a20d442f87b90fe61fc486c946705160a1c2af81951909073e818881b21b6105c0058191039d0a4e46a88d710623a220e3c8310525037e60f81c7183a037c4f9926a81bf307c0e38c1d0f9e112c06f947119e220943d487ab0a3e170419084eb0446236c00d8d668a3f1f3c41287ab0bbe33c4a38910f19ce213c97a936e81bf307c0e38c1d0a3e334c337844b0f9e22442d88ce7260e20943d5874d1a4609a406f88178a52472a3a6c7cf104a1eac3d4930719ce27cc22583ff26de090c27782230a0e0b2c16290e311b6205c44445b1838e307460f844b0f9e20942e086170f560b1413983248a3f1f3c87090dd002620942e08ebd11aa185c99f41c790ca147c3a68c230b6249f46108a59254a071a52cca4714b20c4e3a193aa838f219428f85b124fa307c5ee8ea90d2e2de4337874d18462fc464d8c151806003c60b93b918362b3c5a58b0f112622444468bc701be4dcc961945b128614ac4df89c50e2227345308399142623c441a90d9038e2ebc21e925b08320a341438f56838f307c9dc8c1b0e9a308c0078c170a3e2fc42d88c211d5219bc432927d0d2e2de464d8c151122250c38888f1106a43643948eb518062b3c5a58b0f111e222c4468d3b06262e5440580410fe6048c146828b050e071c7f189289d53336460f4c9b8ede1a2c39f920526d6012c33592b68b631d34611800f182e147c5f88c1f111a44247548baf117619bc2d88ce726d62b343478c1918064a3c5ee847716f2326c0e689e713da273471f925b0ef64fbe35293508b631d346118ea924d6307c884800f277216c495293ef283e5084779810d11a20c62a10cfb5228a13bc29a924aa83f184402b53ef9d5249ac3a68c23183e16c49528c19182a442445d866f001e305c28f8bf1281a51545bc93ef178d16c660a8c1f22121d346118ea9117a0efc5d788bb0cde003c60b851f17e24ee460d8acf16962c3c4488bdd087a507c5ca940d28aa2de45e380df26e64b0c05080ed128614a42d889bf138a27046798a61073227a441a8da909b243647fb541f8a3e2fc4754874d1846307c88488bb04920c44a0f8f33148e29640868ae50e8a1a6aa0fcbf1175e10f44458bc7258629fca0ec22526dd3aa660f91091d5234c45ca93df16f222ec60180410f8e22f41df93c70d1619bc28f8bf1112250745ee80df26e614a44e187bf18d63a92754cea917ba50768188c20a82f41ec30493d29d5344243a68c230a3e307ca0b8c0317e230645bc81cd0bb6518475489eb13da389471f877b0e2223c441a8d31210e2e52754cb79278e2fc49618a5d1d51505e8848999183d44263e58c1e8e9b307c3e58c1f2212339c60c874d154238fc28f8bf12772505c81f8b791806073447e88dd10ca1a0c2ed935123ee1dec368907b0e221c5c60b8eab0d921b1c05892630599505e60f910919ce30643a68a9f1c4a147c5f888fd2772306c41b8b951806421e3e39086a21330843a68aa312462a744e0851f17e2307c8848baf282e22ec952869717ba4dcc7f394551729506629480a8a82f305460c871d22122ebc3a68aa11c7e2a7c7128a9d1232270428f8bf111fa307c9dc8c1b106e2b3c5a58b0f1122222c4468c0324924a3c2ea8fcb0c961dec29481c50f7e3b4c11287c7172a02a489a8bc6a213) (ReplayFast.packedGroup 6 0x29447ec43ed838e034c06f82cd1886316447d851f115e2eec62b8891111622341f68c4b10364ccc9e78c391496156c9d143ed8fba071c06980df059a310c62c88fb0a3e2fa44578bbb0442315c432888f1116113c264846707da17a4455834118722f4c00e8c8d091e1b1c46c855b101610b2227c0df01a631641668c43164a2b9c5b088af1776315c0e388931122223c445888d17fa11fc68d899b153630e452589cd142e298438b8d8f0fe638a420c43ed81a60b3428f84c90bd230e41f68eab24190fb606982cd01be22bc5dd822118ae119c28f84c90bd230e464688d9105e0fb49568b85135a05ac40581c7188623ec5f48b2515ce2d844498891111e222c4468de1153a2a6c5508919139a298471f8eb50fe21fcc2ad828b0b0e1b742fe891713b2113c2d584931d52106c70d8141185a181c36645ab81a60b349568891111616ac3258eab1859161e3bb85870ee517a60e380d301be0b3462188fb17d22c945738b61115e2244445888d0d461b4c38b89db0425147e06980df115e2eec8188c568983285453343a188ce236a166c0d301be22bc5dd8c9b18ad074606f80d3115e2eec0e78c56823b08641218ebb1f5a4372069c1c710ca037c45785e924d604740e8804d176a034c566804b22510136345866b0099034e2f480df115e2eac1668b6f03a2003c5d9811d15762cdc57d81c710ca1d743698901039a1f2c8838acd26d6012c45e8bb708ee1aec5d48a1d1bbe4d641df83ff032a1d4c2ed8a5114aa296c8fb88f114c2248c83d883521b2137c26d80d3088214a47fb855f0e2a2692166cf690239074608e85e901be22bc16681d11ed22dba166c0df115e17a493581c710ca147c3e582cd106a2af476a93c8859b071c06f88af0bd22efc28f8bb511f62a8c935888b111a238c38b8bb300ea340c5d48d1b1755074606f88af0bd22efc08e81c703a223ec1d041d19246130406f88af0bd22efc08e926b038e21940e887110a3e2ed438b8bb300ea181c75287cb115a2e2c9e891f728921b1c36494931ca602c4166451f95d20472260c5e901be1a046ef41d181be22bc2f48bbf023a49ac0e3888b03a22ecc03a8d030f962eac99d8ce715422ed471f81cd0ef6176c6ef41d181be22bc2f4811d03a21b4c1d0cae9176907464ea80df115e17a45df926b038e2194448888b111a0744264891110422edc55e8de115362a8450b8a611c7e1aac356855f07422ea49528f8117690e860e390d901be22bc55d8b3715f63ad40a481471d51074608e8ae90bd2037c4578bab177e04740e388651122222c4468bb5039a1ddc5288a4f142e262435688e311ce4cec0a08835157a11dc0e89349097e36d208ec5e924d6047441080df115e17a42608bb512362ec470c8b6f0cea071c43287cb2082003c5d988bd0da60e845168a5b147239445078bab277e38721d0d04101be22bc2f484c1176a246c3e5926b117a0efc0078bb30da62edc08e8b8b176238645b7867515762cdc57d81c710ca224c448888b111a271c28f93bf07c64ae45d38ba901da36ec81a83a1146211dc1148a1714c223cc35586ad106a15842ae92048a3f248c4e3904101be22bc2f484c1176a246c3e5926b117a0efc0078bb30da62edc08e8b8b176238645b7867515762cdc57d88931122222c446851f1462246467c8a1714a61aac35687770ac2157c0e68bab2572283c5d480ed206a0e84245814b0452241a28fc0df115e17a42608bb52082003c5d986d312361f2c93588bb117a2edc08e8b8b176238645b7867515762cdc57d81c71122222c72889c90c962e9c07185290bbe2eac18881cd14ba2a0c3bb84770876294477f88f31cfe235c46a8a610f7e3f047da859b0e0e202c75b816b0a3e2ea2820c0df115e17a42608bb512362edc70c811d17162ec45b7926b038e2efc47d8dad15422a8c71f89231d4a2ecc3698f819f7a377a752cbbf11f601d46818ba917560c4423f900a92372ec478e871d001e2efa260c5e9023a386493584c1195e246c38888f111ea1f2c06f88af117a0ffc42f8a1c923717a406f88af24d632bc5d5811d254a2ea45d88e1916de19d44488943174e1f2c45e936f04860e9c277891b1f6913062f4926b023a208495280df115e2ec45df84c101be22bc2f48891176238645b78675023a2e2c93592a517522efc7218ba7038e219455e87cb01be22bc2f48bbf24d64a945d4811d171638645b781c71116177c45e8bab077e346c6ef8a9d0f8e01049b780031d49390e07683cb1b7638044a344c18e221c9c0d48bb2823b17a406f88af24d604749528ba928aa2e9c3ec8bb11c322dbc4358911077e2eac6ef8479098214a48e58cb904d232fc3d680190a16390a08ec0df115e17a45d88e1916de51545d380ed24d61f6494c8bb70cea071c4328891176a3a445df800f17663c7448886d302393a46a0a8dac9c3317a406f88af1c3250345c54e1981be22bc2f48e911c31208641080649d23092406f88af0bd20e1c7488bbf001e1f2c9b7942103fe442a748c0df115e17a45d88249038e1f2c9b7822519b21a5c5da871d1d2250445d54e91912622349db461b8a523e022f4cd3b01be17a45d18c11208230bc33987cb2772071c44893c7117a26646788bd5228a0efc5c38bff0a5203b47488041146a28e467189610c35410683185e90f961d9c02293b9038e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33e0698c5701be22bc5dd811d03a2033a097c0d301be22bc5dd8c57022e0472067c46727721eac41789ad019e43043d68507243604bc5d0824922b904be01e87aa823b034c06f8c57115e2eec09781c7059a0744432899b14960ac423789ad08ba11b47e4811d188649fc5fe843b170a0c145d083d9047a497208ec34107b6494406587af0a424304121811d04060ed417982a8860b0c4428f8a828563037c45780d3177604bc1a082cd038e219462b899b14962ff493f81d118862c9457392d907060df45d080b7077e0f6c1888b85255a07348188be90b062974270830508fa10fc2208f0702361df428a8a550562389440588770f8a1eb22c1c0df01a6071c62b88af17760b3409781d106820df41ed8b851336292c5fe851f1885125e23f920b05ce402a158c1d10f5d04be0698c5701be22bc5dd82cd1336074409782b1080b26b43d7874f11b10ac60698c57025e26b40e880df115e2eec7e482b1068a0d1c3a687ae8563037c0698405185a2f4c5fe88af1776315c22e8be908f23f242bd843b038e0b340e888651336292c09789ad24fe310c449888b111a1ebc3d588ad0a2a1f1483d8c0f0ada2e141588ba106220f1c543903b050227a410189c113bd0ac606f80d3059a310c33e81c70bb6219462b88af1776266c5258bfd24fe0744449888d049244dc05b861f144628a424b8d011c4a0c3c20c82b110ed15b60e683c92041147e4f68c0f1c7e4d42202c0d301be2f4c5fe88af1776315c22e8be908f23f24236843b025e26b406980df115e2eec0e3886518ae0b344cd81d11496191486e8c4318721c4c5f4927f164a2b9c5b08893112222343d7858f181e0a9470a8c4b12922942097c0d301be315c4578bbb03a20fb4818812e87db11bc02e881b1eca3d64945834527cd0bf63898e3885570fc4995412f81a6037c6258c5707da2fa417e88af1776074423780cf17a60b340e388651336292c61c8bfd24fe310c44888d511ae202c945818f11560d141c2926707e22e1495681cd080a0aac71c8835185a04bc479440598861c44389909711e230b417d90491ea90fb606f80d3115e2eec62b82cd038e21944cd8a4b187249fc621888b18b21c5c0e792c3181d0bf606980df17a6315c4578bbb059a266c5fe81d117420bf406a851f211631646b59109039e312a17ec2fd106a034c06f8bfd038e2e8418888af1776074462b846f019e017c5e982cd10ca49fc6218b85080a023487690c117d20fb423c89e52015147e0698c5705fa20d406f8ba1038e22bc5dd81d108de033c16688651336292c61c927f18860354845838317d222ac1a290c107da293c60790511c2a30b438888f924ae04ba1f6c0d301be2f4c5fe83c718ae22bc5dd82cd133630e46218893111631e43c68e7b044a1f0c60785290a6e19f461687131fe50bf606980df17a62ff45d083c7115e2eec0e88c5708de033c16681c710ca266c5258c3924fe310c4458c0f0bb6421c2278a7514f630b44e08e3f1c2a48ac3888b8501aa422c1c18be911560d146e491d31cad0aae06982cd18862c945738b611122223c3bb8f39149d074606980df059a310c4578bbb18ae071c432821f17420fb40078c39149607441558c2d05fa147c10f846721ae045c46a91ad25ea26b43d1932103164e4427a42fd81a6315c06f88af17760bf466680df115e034c5dd82cd18860fb40078c39055630b40e88a4b043e2e840e388650a3f49fc5fe8c0f089f407c53b908685fb037c45780d317760d041668c4307da003c61c82ab185a1c4c62f81d11496147c5f48b2515ce2d8462b81c710ca2244447880b103620bc4d68c4b1f92296479c8b85149e303c2ed8fbd0eea06fc93f84a919f50aae06980df115e2eec10c907b18ae087c4568e4b068e43048e993ab2801074606980df115e2eec10c883505560bf48fc81d1185a41ec9e941d181be034c1668c43106a0fb40e381d118960aac4578bbb043e0bf497a8c0f0cfa176c3de87c5043247e4294883b1072003c5258c390a3e2fa45d08b251122222c44687130c9628c451a8919142e28245298cef0d5a155c80f87750292010473c42fd87da034c06f81c703a2312c166800f149630e44578bbb043e2e8410c8c4311222234725907b185a1c4c17e84a917fa0c4460787c7203e294452a8a171c4a1aac216c7e11b850bf671383ec8557034c06f883507da22bc5dd821905562f4c725856d0972091421642ab81be034c4578bbb043e2e840e3883503a2312c1f690d717fa0c44166886524fe01ec03f883b1072003c5258c390a3e2fa410c8c43164a2b9c5b08893111611e41e382ab0d760e443e287c3181e14a417e839d0452113c4f58a551b46402c80f899f185a02548e9444f81be034c1668c430cfa071c2ed88af1776087c5d08bfd0622219493f81d118960fb40078a4b1872147c5f48b2515ce2d844498891111a38945048dc3201a154440687e10fc6145c7ab832b883e274c35842fd88f2270c4e08e2513d2370c6d1880d0b050aae06f80d3115e2eec10f8ba1038e20d40e883ed21ae2ff41e3886504420cac166927f0432147c155800f14962fa46218893111623e417e8711044a39ec8348c0e885b41ec95a43ed8a3e034c06f88af17760b346218c57038e22444468c5911f60fb441b8c4b10364ccc9e78c391496156c38b86ab142e) (q (ReplayFast.packedGroup 6 0x32e463d940d1a6912de2758cb926be12dc25a88ef15ca383e2e38cf29c0f30a45c093e9270d377e3bd8e2f1b7534d69b590310f9633eca0f94211f6a0d2452384b31d6e0fb263dcc7b1899341e0518ebd0946167c8d34cfba30e3a2c41890de80274a940094cb99dbe313c4658c3c809b09cc02646578bfe182c30487cb197e4e9432b87be8b572e2448887cb174a177c65f83d1040a16aa183c3071db23a522d5cc47184630f45c485ab17ad10c621c91770861327612986db193a256240cccb916ea20645b74cb999720f441e78b9099732eac1e98b8a99632404658833117cd32c64808c3717062f9c9bd91dd1a0e140264acc371196312260dcc1b144e2e1c6228905184131ee4658c3a98bf2fc45fb890516e9306e5298bb798a62ffc5c38c4526a2304209bc137187d2d9e5ff8b8717aa2ef46228c21272a2faa525d2290a72374a43bc3ff1ab916ae1978d08826f04dc60d42b38566308a284c0bf06e33e840e78820856b206c05f8ce727fa0ad428486870bfe2304456837103f6029c1808ffb2701142640d87a927fa4f4493190311fb50ad640d87a927fa148c290850927a240c49f241d1979a2ed419781c928ba34d46e641c9a69e4f145d541a7986e2e0c6848bb88027004c8c34137970230d48ee8bb6817f399405f81c9026e47dc8604137817e4dac8188e650fb2339c009893704e6006c30485370f7628ac3df9477026e4f2440d85211b0232542d0413794de218c03e8a78817f24443ec89371cca09cc05f87bf015232e483d804504fe37f45b340bf98be1f6429c8e3b126e011413984f707ce0efc41a8e650a6e32fc10f820519ce4f448418c7b017e27dc5bf8bf717c651745e68ed7176a30fc06189b1137210f446689891a02344c20c841b050e0a3409b929518e6311a09bcc0916362d5c56d80cf001e30cc2f793610c461b6428b8f56817f09cc73287d919ce24dc29b8cbf040a087c62f85391c76011427b83bf07ce31ec84193d1106a47dc860809520f6033ca318137017e4e342d58e0317722ea45d38bad08f2069c00793f103a231ca0d3d0831c062ea45d384790bb607345d986d3056a1df438c80e9034e296a2d5cb7116de4fdc5b942b58bb613ac84180cf1f2e0734701866b166e2bec5d48ba717662edc369877d0ada294c5288a5b087e11045138a171246187426f942f0a36283c7fb87150d5504de1398e650fb2339c49b8537197e081410f8c5f0a7238ec02284f7077e0f9c63d9083252a4efc45d800f197a1d4c09b8901186e34245c140bf936226241398c7b210620d405f8bfb16ea2eac5fc8d0925b6292a05fd46313720e64000838f13ce38fc689827318f602fc5f38b3f16062f6c5e08b731576073400782b517d902fe4dc8e3f28c609cc63d9083106a16ac65e875311ea11dc00780bf26b21b4c5d940bf89d60e3c4f3843d27fe0dac4dc83990002344c4d88d01136a033c7e6921f232e136c20c8af716fa21dc5c08309061e072c14686d312da1c5405f45ab871e279c4d889891ad64fc463985aa98f7033c5f88baf24fa2f7421e906f071636ca62fce650fb214dc5b3d141197d2aee5f08bdd16e647745d44a6fa3da4c5a525cc01118a2f0c4598de11c6e1c5c03a8bf4826f1a2c5fb868f16ea1a1c5f8800f11e22fd447a81371756477451689bb0f964dac53788bd17b206dc25d83bf06620ffc9c691f7040a41ec6768cbe943b0d041a391d322b9283e2af918493bf30044588bf293b740bc42a8e4d03760c649338b670b8e374a0eec27303ba29224eccb730d062f8a4e4c95b0245267e37e8d16929311e488f48899962305a440cc070bde300a43bcb790bde2df23dccbc90bea2f2a3cbcc310bea30f23c5cd870df2383c78947759ad62f7c6138b7b27da2ec45f98bc91d9224fa3a7cbed171231ec600474d8da6381a335cbb30bde2eba30bc48f206917a65e78be5173a390c5c04587a08a161ca09926c8b832fd423f8be0816b02d486045ab9f262f5a2c7cbb1176a3c745d5894316dd161e8ed8583862623d22bfc8f3037623c2080cbed06622efa01dc101007513ae8078be5119e30d2202c57f18450bae5e78bf9187e321c61a42738faa209417588bd11a623540c882c709d6018c2cd85971cd209cca3443eda506234a1a6cbbf16de2eac5d98ba917622e9c182c72712850bae41287d5111222ec469878b278234b2166c2f905d62202158c5c10c2e1eaa0e8ca9f1c4a2efc47d88ad03a22e9c7e1834d23a60ac45c5908717590ac63e98c6483a32a8c4918aa11c7e2efc5d780cf11f61d7455d8afb166e22cc027903f16de4d3c0e6867f056a2eb20e3c79700be062c864412f973e04bc5748b9a825f240447d8b91174a037e86b804b01be2b3208ec8f501bf12b457240d3996a23ca067c0d318ae0744097882f0f5e034c62b812f00be033c06f88af1776047423381d1059a2a3c202412f81a6315c06f88af1776047423381d1059a04bc7b28ebb07da1c1a097c0df01a622bc5dd830506860d1c1a288ab189604bc06780d305621e8462b8831135a037c4578bbb023a119c0e38865191a062c0c78c39250e160c62c858727224c722c3d0c11dde4de44784583823a13240e388370bd1147e40d8f591d761ee2182c0df115e034c5dd81d118ae0ac44d6928b025d0ac60698c5701be22bc5dd8ccd0239) (ReplayFast.packedGroup 6 0x48ec3a1881f0f961e6400880ad1faa0e349d986071d5622e41f18fc31522474c996874b1d8902b6067923b18b64bc4932401190361d0c14f800f0166207c3e5879920263b04008815719b21a6c8fb86071d561d2c196932d0d9e1b2465f90c123ce1fec0c58205015a45240de822508ee316c6108bbd17aa2e1ca3a83c5116634da059c81b18ae02cc40d8813053e1d0c40f87cb01fa1e6435d801109c6139423993250ae613ba3ccc57110ae4b5c99040fd819e003c91d80fd071902ce007881b10260a7c91d87432462207c3e68bbd18b6311462b8beb184240fc1fe833123ee23048b39213185e3b0488188b1115a02cc0088799255650244ec88e70da23d024ecd01302ae4c2c36487fb21ea33ca059c57101651e660548529047a0f949688c2f1d5a11dc8ea46c5906a08948f846c193b22f6a307c15b218108ce10a8232891b1e8c101431d8c0215cc29192c4853f1e1440f929120260a7c00c860f02b61b2496a87350e761f2c288429f903e4a4414f90c1091a15cc98a87cb09c611ca14fc31d103e4a443a1901302ae1f2c16a88ad0d8a0a7c42b919b26410c7640f9291063a181c3e586c10d961fec1ae46c18e761cdc360829f80220a7c239431d903e4a4436686c925aa41943fd873515ca006c120831c8e871e1409a901302ba207c3a147859036315a3a1c60122f61b342b984f1860222b2164c59f09e613c40c582c900c50bb617691ac807b1f3401e8f1a868f1a5445d41ab8f261e643a180dc827f035c378863c82770fd450f410f81b20fd434a8029027e38c409d81ab0f0a1dc408783470a4a404486583808f0b04ec1fa86951c6206ac3c28f31021d323606c92509917322c22f8c971d16234a645c8d70e063242605c8c71e4d2dae7b48aac95a32154817930f1c9a276c2bf84b523660c642e18cba955b1f2c799899999b250343e5869513322a96a108f4926dd287e34a88be8e131a3c45d4663856a01d232ec01b0a6e45121d1cc5118aa22c44598c2b17a22d6c1d144c3954a41ea1d1c66318aa22cc5e888b11856314432e84c30cae1f2c45c8709020e12c482683a28e131aec990810d0e1122e68e084a70f7e45b438444c398aa22cc5e8865d0986129c4588c2b238231441ee86630f9602343df916d20f61c261d991b4898731544598bd118a21974261824505f638ea261cc5511662f444588c2b18a20d0432e87090986041c66b824322d51c268188c528cbb31544598bd1116230ac62887090cba0d0466786591159197662a88b118563144384868b188219743318c1d181a2e0c34088b317a222644458bb90cae030c0a28cf30f962e7c6e887bf00820f447da82450a2a188c51689610242038c3369317056a314a384c65d18aa22c46158c510cae199433487cb25f1197662a88b317a2314432e870912ca1edc6f447099706287c62a88b11856314432b87cb11662f444588c2b15aa3eca32ecc55116230ac29b866311662f44628868b0cba310473f8ccf23a62ee43848145117213ba50fcc55116230ac29b866311662f4462885150f962b5465f8205143e197473f8ccf09dd287e3318c1d181a1a0462a88b317a2314444d8899111635044b283bf1772030c5688e028cc7198c3e58c508cc731544588c2b0bfe22cc5e88aad0cc51f6e0dd86ba8cc731544598bd1116230ac2ff8c510d0e1f6c3318fc323a505163ec88bd18aa1d741aa83fd07f20f9c5c1929717f62f4450f8d3f183a0e8c09a8145186d287e62a875d242230ac0768a9700f1060603a8180943b003c443ca1f188907260e48b71174e0f3c5e145b9979a45f45e440fd8c0e1a3c07e90a884db1ef413688868303003c62d4165868a287203ac1810de61bd4646827319c2003c03a87cb10621ea46638c8b115a059408694890a0e359a0b2cc8b001e16e42838165291116e66458823218202c436743a3a52a2fec62a85b917cd06060c0907307461de40c043a38302338400780750746181c81f87cb115a1d9ca048cbf03f613ba4cdcc01188e2e947a88c1287470604a068d03001e3a6c1398ce100ea033c94a8d6b074613144cd804e898b2f945f18be717b22e3c5ed88371b5638d484343a399c2003c03a8e9b04e64a544cd925883a336ac95941819a06060400c88d30f96266c9ad89ad117a3f544118c0b07fd06a660e88fb183106066818ce1098a003c03a87cb030226b49748a4d11b21eac4568d611d0906061398ce10f9613140078075019e302c5b5801b1972043499081a90d8e1b2c11281ff04864e9494a86070302060c74d8d6b07064964027881903a22f641d18bc0997333842628b6b00361f2c65c8eab03f632fa65cc4c519c22dac00d933896d71f2c5b54c0b99c21f2c6058b6b99161b340c18b6a98171f2c00d91f48b2730a45c0911b179d13164698273001e164c3e584c51816208a64ac5370f7513162e28863271601ec262437b831a0b2c1bd847098f703b403c48018e2201e64598078896f12dc00792152482338409a44b7913e13ac65c8c7b04e6341c64a936b26be1c4425b8eff0626200470c8bf5184a34d448087d31dd6503445d8bcb16fa19bc0e68f9f1bbd38662758cb918f64d7c25b8eff06262004388936b04e63254683889f11962fe461492791c322e049c286791c3a092443592711f36377a70ec4eb18f634d465c4e1989d6))) (q (q (ReplayFast.packedGroup 6 0x34fc5ef871d152e1dec5e08a4f07ce262451e8dad1d822f92226c5db11f621945618b3f16062e3c2748de919be010441f844d14b628346e785570b663b3a226c3d300820c440e68961000a248c09285a91506448c1b0844c898b045c5ee872f17c6176c47d88650da22b0c59f8b0314ea29c453d8a7d140e262471f89230ed2373c7fb84c516e607343bd87110e2e1c745f08bdf0d0e43947ef91950a2a343429484e90aa1131608b8bdd027f1a547ae811717ba1c3c5c78695099223745f186d1178235ac45983c7190e131426c8be1087604fc8dd8bea8ed313245f188fb11ba045c5ee86c10ed219dc3878bdf171e2d6c3b88311178235aca2884de8e5f21945f18721107a3b242748de914e229ec4c48e3f22b22f04397866f1eba1b02397c83d0e4226248ac8bc111f61cbc6ba8bdf039a2d6c5b94ec997c61c842ed88fb0fa61c3c69f8b730d822f7c0e6872f2231045e30981170da62fac5f0861900e9373e391941a8c331f2c9e841179b9e1b4430c811717d518665f18ae91b9e34ec5ed8bdf0ce6184c5ec8be31b9e27cc5f38b8f09d20c443e593df27722dcc02083d30c323b242d48263040a089465f8edb0f593b265c787cb27be2dcc020899719a2155429493c7228918666e78be313e62f9c5ec8673171e1f2c9ef8b7319c625741e980410c32048407693c71781338e1e9804118d6338c7be85a881c3184c067862301c204826e7c7cb17c63b245ed8ba911761a5c5b980c31b9e2f645f586450c0a22f448885df17c20efc6cc8b8f17823a645f6804101da1c9c08c4dcf91761a5c5b98bdb0ce617b43228ba90c2613241e78beb117a20841f38bc121063a640768d950876373c0268be120722fb2410c27317ce2ea41e784c90c8a2f6c5c784e910420104188865f17ca01349b78be117da089473b8c97195a098a764cce717bd3aee75d8e6517bd3aeea2a886b07fa2dcc1fc8bd917821f6473d8be71d763b164c58be29d773adc54b81cd17da003c5f085f50e2635842ed8bda9d6f24047394a97952e257c33c871d215939ce7398bea9d5b4f3ca1b4e5f8d2a23026ccccaf00991bfe4d689b2809b01345f444f981ba3662026cbd904e62f9c64d804d0dfe234c46b89ad105e10ec0c481ab0d221a5c5d48b73079e2f745ed8bdf0f96357427c8e9f0a0214544db87ad18d608142d48b8f07ce2f0474c92891b2913e63e5800f065a397c45684ed09f21bea37fc6ff0dfa26b43e589b29d032fac75684eb9d0213aa756c81b11a61bf437c80649d530c0c5f64ea5a1b60e0a553caa7104a345c6fa88db043a3a22317c62f0432059a749c4891d253a06007924086d30cd405e836888e711cc7df85829cf709cc5f54e7797d62fa447e8e7384e62f9a117c98d045d39a63fa87f9107620e4800448b866e242c48389390916458a72dc9b50a01054e01d81530169249606e85bb0e7a24922a2c53d0a8a187272bc2431c9b059c4564e399cee1882718cc450bb6314a714c8b51cb50c1e34083069aef23346bb4e2792023b4a70ec1c9202d2c9e1c38b268eeb23743ba48c391fa230a64ec0c1193938664598f269c1707247e9491d91fe24720e9c8af03a537a648094568df7059c37d4ddf8ce23ab26b0c6791bbd125e47f84968adb24042b6444f9202113a69bc8b31c15185683d86149a6b09cc7804d0387463dda667c01b208532ee4598f2899730cbc82c49d993b2315a1a9c16706a5185e19b8616992f22c48554c918c0e44f25c1c8ff241526be19889ae805b22d40164adf86962b7a58ac901210d06f61a281bc827f180409f4a598682296257ad1a701452abe45890c283671be40d94a918c023a02545c3491ce528be1a092fa93eb215440147938c0628ba32fd39f00e918164fa807482cf180c0b3415982b243020a9c1532181057e0af90c0820b041486040cd819a4302065c0cb2181058e0b190c0816302c486041678c0a4302057c0af2181025604a90c0803300640b34017802e059a085c0170215196601185ed0c26033c01386228c1710c472544c3868210c497d80ff1f5a12ec25c91ed236910c645584c30cb241ec2ff80ff011a195c32f810701c6033c304860b115617ac5c28c1f177610c45f48f050f2632dc5fe4431801e0e1c2598a8b08611e4e1e780c3001e30e421e833106ce26e4689839923ba188408f8c430da206fc3c94a1f8da64fea4fbcbbd184230bc5ea8f99170d2766488923e91730e3c55747fb8e26176c271877a8f3318a445d478596d62e0a075c27d18762f5461092a1170e30bc4e280ed0cea1c9c07546bd8d7a316a3adcbf50bde2fc23acd46313ee306237dc4ef0a163ed227cc6111f85138e622945f17fd0bf633c82fc88e73efc25d8fce86a71bec9a3431d95ea2dd45c883cb17850bb634d8d7285ab2f8c5e68bf716fe250c613429f985e31143898c3a837b0864101415b8e4e2f242428bf282af2dfc38b8b7c81fb316c5f58bd5185e2e8c7218b86816713e417684f280231e1400887cb19e2207c3a180110f0a1f2c059800f10360a7c55680d1a78e221a059c607016615cc996853726324a6c23940b39d562c547f140119036315c0088601103e1d0c18e80ad22f60a7c00790130f9622b43cc82d506a6056c06893290c7a1d6c4ec8758815b3f547e190c08023206c62b80b3019e003c40d8813053e) (ReplayFast.packedGroup 6 0x2e345e28b15178537a64458ba117a62ff46288be9062211e4751442180c220bc21044b591e223cc25a87509b9f04d40154d818bb635826bac66f19c531a661b878523ba2ee25f6c0a711590b0e16184348b6f174441c852d0abe1c942db412781da049c6dd406f80de33624fbc469159d1aee17d929e8b3323cc47884b5062512ee847857f26ce2b920d7c4ab062623c2098d1890c8604c42cc406f80de27cc98781af164e1a443458d5d0f96326c1ee83ef1752495c35d87db17da492c0d68e610f2901be593806f097212ec1898d2f15c901be0d78b2708ee1a2c34886971aba1f2c0378c6924ae0ffc6a28bed13ed35163e5884b20fe33cc134924b0f5931a63e584ab12222f62037c7cb1aba06bc593869704e632bc92b83ff0d761f6c0d68bed0f2a3a24418806e97db360406e4be5a5fe2c4c5698b4f17624d34061843d0a0226c44dc8d0113e2344c92d84190c42188c35286a7050e0a348e64bdda76a2dbc1e58ba697b7141c7da4bd99e9a4dba5d4cd3b277245725c7cb7d0186305a5b9c27317a92c9e77f8582835f4d7c0d7831296071f4c6a24ac39be22aee71a8aae9533122476549fb8e8227ea524c84b1911286e4588ec6930f0ecc3e149258fa208f43e04821a60a1da61c887c08e631d2c3a38ae48e5f38244e54709818638e2360ca170fc21aaa2cac339130d1296634907a859b14dc8f541a58e6206920d8c4a5094e2b92055c84b0f9237d489682cd25e9006600c81b1002d006605581b1003113a634285390cc901563b987770b0a01520cecf43076903de0158be881671a34633404d8e5a1224473402b8b2a2ba473d8be7033a2fb45f188fb17b602cc5ee804d178216545ad8b730d0219140158ac3167e16cc5c784e917d618645f2807517c21c5c07b8feb1c2916ce1f392d08b2b06745f68bdb1cf62f9c0598bdd00562f7c2ca8be311f61c7470a8a4f131236b45f2861917d516560268bdf17824ea45b98beb01661f2ca2a8caf193620845ec419d833a01345e080b3148e131450d84bb159a1f2c9ea8cd8898b34bc42f8e0e85fb441c81784a913b5093600880ad02ee1eaa026c7cb009906766cc8bea809b013467880b317ba13145b982fd17be19d494483871d32485c0158b3f16062ea484180c3078a38445118a2d18f21e344b089bb22562d048588121033a4cc40f38939049a41e217ec04d098a2dcc1c38e7b17ce02cc5ee8ce717c619fc5ed85db19e2244432e80b3197e08142628b7317b62e3c0208e7b09d22f745d484ef266207dc4db87bf14123d82026cbeb17b213145b98e7b17ce02cc5ee802b0b2a2f7c94482fd0cea2f8c740804d17da39dc9e88e7b17ce2f9403a8837002a2f822cac0b317ba13145b98ce717c619fc5ec8e7b17ce00ac5ed935114a629545138595001e2aec69d8ce3171d16565ec8e7b17ce2dcc0158bdb26a2293c4c48eb7070e2fb46b588b31b5614245f244c58e120e1c4cc40b39cf61f2c7628be709aa3aec5c787cb01662f645b9802b0eba2f6c3608303a6a2043e6718a54816713545b980b317522fac4888b8f07a218145f087cb1316177c69f8be31782420c74c8bdf26de4a245808e5081671314059870f021d02ce5f581dd016509ae3d59323044208641a940b381660fbc5ec83f3077e13145e08e7316e62f8c0e68eb7171e00ac432831117b613a4360804126a2294c52d895b0006248c091826b1b210bf654b82fd1d5102ce5b984c5178200ac2258be717b629245f186c1117e21ac3438b8f17be4a240598bd90b2a0bf418140b397b621ac5c78041098a2f041e588bf0d0e3a645ef8be3089616cc0078be11ca228e44b0812302422fac0df80b708ce02cc1c245b397b62f9c5f185db00562fb447d90b30e3a2fac5278f451312393a17ec5f505f916565f68bc107961f1c5f185db15862c0c5ec8d6b152e29743978f2113d113167af8d470d0e084c0b38e4a89330f741a083b519ae06dc8a1421387ba0d0412183b519ae042e0db810a822f1a446b985ff21ca2a6477c8595124900ae08b8bdd0056070e3488cd8805739cc5f181c317da084c01586d517c2045c5ee8ce117d50ad615a936e8427045c5ee86d102d61b5c5f58be10c02181403a91bb18ee22b484a90db08e20b2ca1b41c397c6045c5ee86d1001e2f845f588d311ae202c8d08bdf0bea1c4c5ed8cd90d2a2dcc0e191df17b1070e33b85db1d6e07343bd8d6114aa2f04712813f28aa2e3a09fc7c719bd00ae09f8bd9022e2f745f58f5316e62f8c3028be10e2e1b447978be5098a2e3c47d886515862cfc5ed84e90d82176c02081c31d2a155c28a84fd21ca2f7c58c8dad101e2a8471f802a838720dc5f0871711f62b0c59f8a031412281c4c48a5514ea084c474877b061a3bec45981c30931131609f891117b104fe09f8bda889b20d4109413f89922f8c47d8865022e2f7436885db0e5e1314226870f0d2a2e3c2748de919be20d4405813f0b6612246e786770ed22f7c4f490e516b61dc44e08bc11752420ca2888b3164e4344788822505a21ef22d9c86509d237a447d85db171e337c405883f106a2b0c59f8b0318de24ac3e58d411c761eac15683f50aa307dc111413f97c6219408b8bdd089a1c3c47d8b8f0622293c52d8989124604fa226c4c5022e2f745f185db099223ec4328b73008a1b040e6844d0fa6)) (q (ReplayFast.packedGroup 6 0x33fc3e58db1028a039c039883519e61ef429482251aba0efc1f183ef05d620d43de8cf307de0bdc18ac7ad03ee3ed2185c5c711e10bde92585c71af10bae609811317122e946188bd71d362af42ed86830f8e0104076912b1416155a0efcc3117ae3a6c9cc41a786023aa20a2c7cb117a1f2c41a8ce5028a41ec3de81f71b69051667287cb106a05148b487bc828b1f2c41a8c9523f633ca0a1c07318b5046645d88f111e615fc025865b0ed104562ab89ff1b21039e03987cb106a31540738c52821f1c4c47540e780de23c4479857f1176039c6789031278e12f493382f70632196c3e040e791e611dc47888bd0afe01bc0078bb901ce0c6476785c707521f02073cbb911e611dc478806f1882003c5b584b50ea234fc2558c1d17f632c490f40738f96237408787850746314c03a8ed900e62f4431280e7185603b439385f50c9e28e44e3811503be262c0898a9710fa22f467883bf157a251c54a8be708ee4f8208ac625021e039c6158c5300ea3b6439388dd074617d43c2807317a203b43278a39138e1f2c18a88bd022a0efc5cf894700822f9c08c903101862af208acd311222340a073c625021e314c03a8ed911ba0e8c3c287cb19ce044c38b8ce503be1b4c0738145157a33c48188d970055039e46e810f18a61f2c673811300ea3b6467281df0da61c5c41a8c950c4a01cc5e880e717ce0c0432b88ac81cf1e145cf83cb11ba0e8c5b583371b2e33c47f781a680e7043c62980751db223741d187850f9620d425b85930bbe21f40a1898b0226073438b80e7157a081c5f38073022a11dc25784b111ce2b9455082eb1c7e23043bb83a90cf21f0429c8c2a822b01cc0878c530f0a23741d180751db21f2c2ef887d0286262c08980e7157a081c5f38717039a164c41a84b7061630ac33c877714a6294448c8a1702290c2e1a485ff115904561a488dd074630ac38d85f51436038c35685291cfe05047c8878e80e7043c3c288dd0746314c03a8ed90f96177c43e81431316044c0738abd040e2f9c1e78717039a164c1c38c491082210c5ae8ae3164212dc36886d70daa01cc4b9804d11ce2884494806d08ee111c4c68eeb173e0c2c1068a8313d227b400189b5123238fc1b180b71cba30ac33c8a1b16b21dec08a85dd0a8e3ea2039c8dd0f96043c0a1898b02261e140398683181901ce08782eb249a2e7c54e891912b623743e581431316044c36880e7157a1e142ef887d039a17a46158e5d00e60c522f4c10f18a601d476c88350bd10bae54e8919021e314c03a8ed9028620d433786870bd230aa103d3bd1705039e0878c5300ea3b6446e87cb0286262c08987170bbe21f42c98c491082210c1d1878516ba2b8c59084b720622594015866f0d0e11fc5c18d9718560c5454e8aa30dae1b542fa92e312320bac07180e71ffe24d463791b719ae241c4948b9f044a1e74142833d040e24f20a1c7cb0bbe21f49e388dd157a043c62980751db2077c2f785930f0a1f2c35a8ce70286044a35ac8dd157a043c62980751db2077c2f785930f0a1f2c61587270d6a278408946b591ba0e8c45e83e7254a1ad22c9c10f18a61e1446e87cb106a4f1c2ef88bd157a21f494a83bf07ce262c67381df18564a9471d802b048610f41988fb50a2a3a7a087c837021e3132175c8b11d2633dc70d417f9a523642087c83711ba1f2c41a817f10fa0bac4c581130b26494c4ca8ef50f9601d40bf82eb1316237408985931db21c5c41b8b9d11ba494c089887d11fa0c54341810f28a526565e78a971a7e30a22c9c0751db223743e582eb1316044c38b817f10fa20dc41a84b71cbe0efc1f483f5179e2af419789951c190bae0bf887d00ea3b6441b88dd0f9620d40ef8593290a044c36982eb185219c418a901f14a624642f4ccf30a52286a175c1df00ea3b6446e87cb0b26521408986d30e2e05fc43e88fd106e2d6c17592750629164e46e925300ea3b640ef85ef02fe21f447e88370f9612dc45e88bb0cde331461487270b2630fc2f482491a7649c463d8abc8bd330a46fd903107ba17a26fdcc291162033c95292e08b2730a439388dd0da6164c78183dd157933163e588bb0cde05fc43e80751db220dc46e868b02260c5436980bf06062e720bfc0751db220dc46e87cb106a22f467885df117624441df83fb157a2f3c3379253065e05fc0ef8cc51852339c0898fef1a1133162f78bcf0e4e37ec2f486d1014505fe3e585df179e23746788abd065e22ec33788bd07f60efc48880751db2262c69f81131e1630a470385f508ee05fc2f441318d2222fc37c8cc5203a04c40ee4ed9986e20dc61a4ed39a7634d2767c785186e31046158bd1281e3942700cbb316de2e9c7288e0120693b2e3178e4a9d9319ec5ac4d738d2235ca763c07518b519a63458609217219a43a093a08cbb1f2c32e4ec5979a311c0898c729d573aac3e581649d7721144024583a1ae160a73bc1410d6125ce026893520ce25ca1c0c3811cee0e1275bc7130e3a4b72394c7250e5224e2754d10102693a8e3e585ff282d3a663e183bd10be49b273bd19d21b511b673b83839d1611b41c14e778c5e39dc4d680db08de19043d385231d4939de74c8e771ab53a6631786411cef14949a043838e063a2c4d682211cee0e0c86d8e7b8a461eba73bce8b04421c0c4d686390f5d39ce39f913a9cc3) (ReplayFast.packedGroup 6 0x11e459790db14ea29f44e0892326fe29745a78b570a6e19a235dc80b16ca1f2c9424119921a2d82033c067040a0ad45a38b6102322d7403987c7051e2434470428f8f96022404589970006334453a8871101633643d4866f1025049e9ce8222823328745b0406796c20464405806682330ad45b2827300e62d7442c8b3701120214043808b0f9604645ab88bb117a262ca42866f168e0efc5a58b2f0f8e030c147411996ca09cc5ae82b500ea2d4c4f0890111f62d0c5b490d7024e2d3c56681190ea2012c32b84ad0d7632f433641278bea1c4c0428087117a22ec2ef83bf07f619bc59d8127165d27865b2827316ba0ad403a8b53141629ec71f87cb0f5a1eac4f08b4f0e2632cc7a349e1905e0164456485993c22cbc5b28b6115060ad41399031144a2d7459f8b4314160f4c53e8923268621644fd4a83943a2d745b28a25168625ce47e890112e52896233931a943f2d7450ec27316c9282e43280730112022c439902b10163cb24f0cb6107ea1f2c87448598876119c9ff8b42856b0ad45b248138a2a25e232cc8131d750ad64f0824916c202b6056881b0f524ff481893f5217d02b640d93fd0cb22a044028c7f10b20ad40fb92f508c602b24fdc4791b8e2cea147c871051e04924f0c7cb16c10dc65ed940081cf316c1b887d904e64a6407343538f521eac2928215043a0d4c03145838b0606bc42f9390936f2c945738c70835f06bc479499ba68a19023edc10d0fb51b8e291862925cd0c9e27a832720aa01fc03d86e2932b0f147b98b22931b3074280878492e72da40378b56927b0c0421b48eb8ba61c543b9487d9156443483d48338f524bcc41948678c5e0e0c06c86408ff71c6450f44ff922e24b44b4890b09fe068a3b4d02f11a23bca122c0ff077a39fc122876915c91e5e37281610e76362a3b4c68d20f627ea3a7cd1b195a16a238dcb991766020c5f042d1859606340314177a86e05dc30092e70e36180445681fb014e18fc16888ba8e371a1c67086951439183e3079345205241820adc8e302b6239233ace9b0e0a30845ff8b870d7a2f5461788e501da19d454e8015138230ec9bf8dce8e0b455409a92308d6b31a4620415b82b6355a32cd3fd10362a043d49377100d18965508e3f153a24645138e830ce219648678cc90be650cc7a045e990ce2c522d5c5ab24f516fe18a936e8b5709cc94a44af839a0f4c091437186e231541398c5a86e32194073837118b5101641a8e3a85df0d2475442b3a60630ba0efcabb10e9070e25884af15c9039e0738c230386039c62d8c230f9601d403981df056634fc3cb42b3a52a30046238c55056634fc3878c13008a30c47858b890bb607346b08bd707ce2c0c6c182ef14790ace6238c55174a0acc1d48b890b561014301911302cd10161d48b891826101460045ab9802311c62a85ff182610163e38705022a29ea159cd3f117622f46188f0b0cde1a543a7903107fd077e03a85df1b6224446788d3f11762f5c5c48ba5177e30c43cb8f0b0cde0cbc6fb8a39138e4dbc11281de81cf184c07387cb0302316c15992950bbe244467888bd177e0fec2d5928c8567184c62382b3189e315403984b7182619f420280bf1ed22e945c48303180233c42ef8bbf0b5719742d54405988e19f42ed86130566101461e80cf16d22bbc5968c311e164b2c8288c0114a6294452a8a271232285c71291ff1baa1aac35685150a36157c0b78e231016371443985411fee067c32644bd89de32fc0a2c1fb1159040630e85151c45039e0c08c5b0f96184c2028c3d254a00ac30980e719ce497c6188c131802315445e9485077e2e24080814517ae35ac74d937f01da271450986510a521eeca448ba90b7e3e645df41459712184c0678b6915de2cb49e39455177e2e9421e8a25007e4eb418887c725261b6c36c8517136e2b746f3410180560cdc927810081cf1f2c67392cb186101ce0a28073022601bc61887cb106a316c4c584bd01ce2f5c9e38b0319e64dbc18a82430a0e13ba25ed2cb1845039e089806f00e6316c60987cb117a22ec33794851712051461880e7180212f481883f300562e949bf859399c6270a25ec073022601bc600814518621f2c62d9485171203b445a8387117a0efc609898b18462af41ff832f1b2a10f4009802a896b01fc03d831928f50fa647887db11e50bde61d8c45146a24647128a53027e407c5d1870f14750bae6228c1117aa0a7c5c384e31b0109be33b87fa822720d40a2811311e223cc0dd8e0f0631050e3378c0716fa2fd4480801e822b0f4c02087c7039a1a0c2ed839919a238fc0928e9526a202dc6dc411384de01cc3e58c011826044c1758143174a0bdc1d48b8900820f4c9e380e700e6304c5d287c7028a30c433b85db0f9620d4679936f0a52089408a43a987d2397a17bc07318260bac137929518021f2c5eb82f7068e2e2217bc0e70226051403985db039a3b1c17b414385d601cc6098113028a039c2ed826f252a300441a870f171207345818bd705ee01d40a142f798621e5c7858d6085d701cc6098113028a30c433b80e704de4a5441a8c2305d6050c03a8c3d1e160acc8288a53123233cc77a85291d363fca175c11300e609bc94a8c4f028a039c25b8ec718262e943e38dc1186230f478582b320a2294452a8a171c4a1aac3f0899a84df1f2c0a2826f0f96)))) (q (q (ReplayFast.packedGroup 6 0x1d7a56fcba127362f4a56ec64f1eda19c45f8848520ed2af64878968957711246314ab58e023a2c68b8c8e936f240c32a433b921a1952018c0310675019e03389b6954f019c79144ff8062019c27f47298062019c39446258062189202ac03100ce0152245c03100ce122a541c067006239a2507c0670062283a183c06700620c1a228c03100ce11423fec0670ff92896033803115b9108e01880670845287e03380311aed05b6018806702d9287601880671c51282e01880671d0d27fe0188b1093f700c40338e2693c3019c6e549c980623cf24cbc03100ce3fda4bcc03100ce3d5a4b9c03100ce419a4b6c03100ce3ce24abc0311f71228e0188067114524e60188067190117f603385fc926b019c7f444938062019c249493180ce00c47b7492f806239e2496c0311e0d244e0188912801300c4004490f8062243a483c031120d24ae033803112d9242e018890a920700c448149298062019c63749178062019c49c490d80ce00c449a48e18062019c497406d8062019c036489f80ce245a438c0671261014e03380528ebf019c49646e580ce24aa32ac0671251194e01880671b1d193654b8b6e8aab20d4474444d97ee3adc5f9410b8772042c1da43058bea0c121eac785173e30dc33d85f504c31c9c721425f979a2f0c480817196e62f42098d2c717d1021691483b4806f106420f81711cc500d639e874115c900c60188b2480670c8c3e88aa680632c2c1308b13006a00c44868871010a19dc33d8b1b15ee3d4c329870f160e2be41888033131e364412f83cd078e081457d8c8d15fd00ce1308b13010a19ec57b890d0cee2c6c7a98b070c9a2cb4458803518f200cc3938b170ebe2bec89a93a915fd00ce3c6898910e2193459682611626021433d8af7121a3d4c58388fd116200cc01b8de30caa00ac44f85eb127e28ac57f408584c22c4c3268b2d116221c44868033006e021457b870f15f21f1c0988b1b0e3a3fd47a54131965221c43268b2d010a2bdc4868f53160e23f41308b1300664ea40988ce11ad64b8c58b40858c9a2cb44868261162600c401b8111010a1c44393871d162e2c6c9d786e50c020f5428a86530aaa2834002844d1f1e1b22329c90d0f8a262a042c2611626193459688b110e200cc01b8653146a31ac504808515f6113458d89731e951136438890d006a00c46b98691160e343457c83d30899021601b82611626193459688b10066194c51a8c6b10e2243401a80311d862bfc0428b1b156a1a44583924d079e2be4226c7c71b21021601b82611626193459688b10066194c48c8a9d146a282443880310bb623ec7a58dad0aa61f1c58f851515f2388c0428ef500221132326c871121a09845898031006600dc007806f162e2c6c2fa88e10cee193451a8a39141225847a587c715f225cc387891115f62bdc58383cf1f4924364868af704c22ab2486c90d04c22c4c587867312f22c1c587826116261f2c4ab8cf115f525e6088804504c22c4c58786730bda00c401984c90f96255c57d89f304fe2c8457c8ce312ba28d4257901b163622c40378b2c92af17b4018803301860484070895912ae14541c7878d0f5a406c102889b1c0525d608a899684c3357413083e3160e0f7457d8b5b15ee16cc57c87cb161600cc66c8d3f0cde1a2c5878b1b1fda2574671887084c335741df87cb006a00c45948273017e339c5908af90cba2c6c66c8d3f161619bc65f87c7040a3d2c4ff826092e700c401b89f316421f1c2ed8af923e6154a48dc3e515bd2386393871301ce01bc58d4871964209cc594433b86720cea2b4cc150da6309a151c91b17690556151829b02be05542b480628cd3205466688d3082e4a6468b87d7279916c661b827318710fe65c9813516cd056e0ad81351c6d0fa60888785185e2ffc14f8bd5182222d471882f70c950c2e2d887ac856b1f4c42a808b8f760c2c1f440898cf23b0a043c751200d02161a489748043019c01080311909019e5b2808501162d840338b3304e624445ae88fd168502160338b3316c221ac045806716662d843e98089010a021c1df83f307fa0fe41f38b37165e2d0c59d8485065e137c4f4895b138237b45a78ce71cca2d5c5a5946328c9022e0338b3316c21f4c043808b16d2463c0378b5710e2503469888bd165e2cdc1df83e7056a2cec69f8b4f0cd217d46b0487196c2019c59987d310e233fc5a1487196c225cc50f4813a0f607dc3d547098706190429285231f923a9235dd189203905660ac80628cd31c4c38e918e86e30d042339218856b021404380cf169617bc369867f0e110a3e061868119e904661ee932e80cf2d8450e8b61051e2d0c334806704922d744b9811903f61f2c7da87a707da2d9208ccb61056a2d741478b430cd22cdc08c8067115609245058a7d0f96248c9ff843d167e015c515837106010a3e5b08119056a022404589e1165e204c50e8b5d00e61f2c35d8b4f19ce2d5c5a3828f0d06238410287ad0f561454405897925be21c235dc7cb01120214043808b19b21aec2ef866f10e22cec53a80ed1391204e50e881316b9278615a83fb168e112c5ae80730f8e19a408c8249011202146a087cb051e1a3ca0e82628cd319a448f8b6090b3148c433466996c2287c15a808901162194039906316861aec334887110271f1c5a3466980ce0d0c59f83411676) (q (ReplayFast.packedGroup 6 0x3dfc526922126891e4606786c58f524bcc4d68e8b1a1d064e62b80cf0326059c35387ad042a07dc9b746a7819e1494316882883272f4c5dd8c57115a1a9c0c981ff1efd1a9e0678cfb2811064e45680cf01621b1432085251a2e1b1435388d9135a07640c946c5819e1c04354c7030dfd1a9e6578aef185a22444458b8515260f140768dbb1472271c89582251efd183e2ff84538c0631d40b34275835a315a11bc689010d0256625870309f615843078c38808f1a9c02389ad019e1c0c04a882518a2206c6258831105e202c2298bbb15ce1f14670918718722fa42b0855d0d52148c3d38c0f0f8e2e843c8823702ce16848c38be91126223c445888d11ae4b9c21d8d1717a6491c5fe84790832273c4e889c114ca39f436287f2846f461c5f480cf19c230e45dd81e5046e235c68b87b101fa47c42ff88610c7a4b9c85e868904e91ec65fe8c5118962b9c4458c59262606dc38691e9153625e45308eb48f23033c38190c48d53011c06786a7135a1c0c86286a7008e26b406787030f8a1eb404a882518a219040b382151f8d1a9e02387c525091686143828d0b41114e02381ad835a033a04ac047019e02540d6c383035a114a213c0cf0c021bbc03a8faf0d9a22b42138f648c9b2e9c3268bb0829f2dfc6138bcd01da3db204ac0cf008e1f144c58791122202542d580e710f21c3c73282731116223445d8ce11f4251543378f0b21fe2a7454d8aa1154627044e68e3f124633ec78585ab01ce2244446802b1ad61dd41a682d51c16151c9fc925b1e1e1a9c8284095808e1e4443c8911019e1c3c73287c5131609cc448888b111a003c45d8fa1117a515467d866f00e60efc01592670a8e163c3d8880b135a25b40b581950b9203f445694091efe0254112814f1b9a3b5c61982d508b326fc354908c829f2244337858f087a224c445888d120211642d685b908f229fc1ce8309137e23844e6896908361aa40a7496d86322a2457247b1819e234c74586330f61116648088910cde163c21e845912da2afc5e78b7117962f140e6855f0aba176c4cb8afa92db240421e847912da367477484d905c2455c5598b7d061e283a4b6c66f11262244447888d13d2279c4f289ed12b627044e68e3f00024e1c20d81430d4e25b22c7c58f174d151e5dc92c91d9d116633788911116240445b8abf179e2dc45e48bcb039a157c2ae8459132e246457d8bc50a8e192a57dcd7d0ef522de480866f1122222c73e858f08f2271453f8399142638fc187830900024b4c507814290f32444067870f1cca1f144c588931122222c5ba8bf717e611345f786830b9222b445e945519f650241df8bc31efe03b45808dba8f23033c02387c50f2234fc45d936f062a149431988299a2e235a3c8c7c50f22357406783ff0de222ec3438797a6de0e9c4564405880a2e42321c6430c7e3a2c9c781668f231f141a3c347019d1d0e62187110e2e377461c46f182ce17fc121850e87e314dc7c2438181b20fc410f8380874b038c1d246499126222c1ce839f045208ac07780f100cd172607e816689ef199c3c88648880b2fbc3e38bfa856330245cd87c7188107566438e091b5d011e62b87c50de2011c0c0cc57177a3364067870f170e224433786910d0e30bc0c08c5313b207545ea826d001e2444175426d985e03b41e288911116223462d92131b7628e448c89c7153a44ac47182250809075606786910e1e1a1c0c0804507ce2c0c11e80a90b92177c27b4181a8e2054c691888682a7112c4258d4521c616ec13640fd846e4e4a023c6f1177a1f1406788911746336433786910d0e1a54608936f0f8e0c5462985250a4618dc314804719e64214425921302a6090c0fb936d110e03f4660887903aa4c220a9d085228a47ac7b38153116e0ac2023c0cf0d2a2e1c34386910cde14a4023807f0302091c7b38ea6830308946178c45048607dc5ea8f7b1d861c740c0829e816b47ac1d680b4858b017441482c519811bc606789f318a61bb47f08ba28ddb087c68683f31aa618dc1c04635897249b22d0c5250a46018c04a816b136d06b60678383135a11bc0d6456786f61eba25fcacb260a428c57244a1819e234c46a87011a2d11f699d8bbe835b26b4067862f01b606b223ac525105e168222cca3f13d2073467784db09c211f44cb4455838a265a229c0cf26821494067862f0706356c32041ad835a0b0e3d38640836f01cc7b541ad88aa036c384413d8c0213c409e874318fe425414d917a827b148c00d81ad027a058403d878f068606dc1619328836f4bcc3e681b68587006c03d860122f60a9c7d78641208e159c8c4818d08a611d20d6c16100f6180402b81ad22f64ca47d782c30c8213c42b3857300c60a9c0c690468587180416141ad8c0206b4161c52309e106de25f87af059e0b0a0d6c7cb25e504f630081bb02c24ca409e86ed25e61f3431f84b10942362c22c81b7035a1e5c31a92cd0d3d1bb60b081bb265206dc3008a8f24e6148c3a18301198e02d231acd27115a14dc180413d82c212c425081bb1b164ca422c86350c724bcc37687cd0052100409e46ed8c0205846c586f1224e13c222cc6ed08b208848768df30c72341257ccf4111cd2bde390892e8e630f5c1a086071a560ed4977810704861cc4082928122c12bbe6218c2d25761c4c0078c3892af1acc35789570dae) (ReplayFast.packedGroup 6 0x4a6447d831888eb2ecc5e5832f16fa1f2c5cc898b19ce301c5c78f0f26de0104112906c878722cc1388bca86ff1f2c66c90d70bbe0dfa18ccb9917960f0c1aa8c390632039c86b87cb19b20dfe1938315048e44cc1f6801b115a20bc3148526864f1f2c9b787bf0ea235e218ccc390eba0c640158bcb04e601cc63988b3153a1c6c4e080cf128e1f2c7a98d3f1e1d0c6661c85b11866341c75e80a301ce202c2cf88fb15ea11dc24e8bcb11660b2461a8dab153e3894603809112222e62164cfa11f1101ee03f807b0631062e46a88d721ae160c621837f15de30b451b89ad10621c0c0c58c1f08ea2f4c24688ef05920c9c01e83f7177632645c2448d801e469418c85c723f21844911447589520b241ef832688df20ec507437f809645c4429418f831e11bc1bf445980fe2184017412598ea1eaa04bc1cd07a612bc04b812488a70a2c1438a0e885b1454844434b953a270430b42a981da270448c8ded17de3b245fa423f8cee2dda0fec05313f1042e1a5810a835b23c44aa85bd2379029637c869113160a4c7c688d280af202c85d40478bfe3ff200ec0111d5900062ad80cf000206b40fe8c570f9a1f240238c390c021bbc5478faf0d9a1b1c7ee905f014a28ac00e404783fa000462b855b019e116402381670552234c0678167135a1e8431d8641268a035c6cd8f84808f07f400081ad0f923144607848d18861f3400d823f25ce2b7c5e9845908a6312c5d08bbb008e015c5f4847517fa0c44216843d08f229f4491927f09b111d60fe847518ad12360fe8c57047e116400082a9819e234c0d987a10c8108fe22c8453000207f43e48c57019e224445585ff185a144411f8cfb11a6235c4d6882f1f1a11ac0c4866f24fe4c4c3498b85091a395c154448d97fa2fa45e9926709f2250a11fc1fd08b2315c11f8475a3c2128211fc00103fa315c22c8511019e17fc61688ab03ca114c62587c918a21f345d08c0f008e22444458bfd0a76395c23a82a918864894577842d14ea246484c864b01c614a411f8e9888eb07f400081ad0f9231443e68ba117fa0c4422c8453189615742b08bbb18ae011c2ad80cf18b21ec40db81df17d22b0c2e6880b08ea462a154c0cf148e42ec67d82a9091914ee0fe8c2d08a6312c2af8561000206b43e48c510f9a2e845dd8c57019e2f4c29d8cfb17d110b6188842d162914ee6548bfd087a11e481d8ca30c91144641888d288b307f40d680010f921f340678c570df2310c38189ad1d161b446288029181e33ec25088d517d22ff421d82cb0f5e148c319862d0c724b9c5e9840108f2078c2b68b8488a707f462b8fa1019d109e52a83479c4a2c520d6c1ad18ae07f63e58000830319ec076818117ee2fd46e281fd213106069bf89c31c4a37146f88b9a812b48e4037923e8003025445d80950002060445e80cf0d2a1a1c348866f07de0f741f98887001e43ea120c7710bfe1a1c29d4181830209049b78241012a060406783150a4609d41a3913316610d1e0c980ce84eb01fc03d85108483033c69f8094830300040c0401f96f62fcc00f8c0482ff0c746208c090f122dfc5fb8b9b008205fa0ffc5ff0b91071e3268baa8003025406781c70f3202541a380cf038e025400086331175000606781c70a4a293468780cf038e148c0c981ad012a000473283ff1a9900062ad81ad019e071c291819303921494526816b012a01dc01588ad084e262c139889111163dfc2a3822503fe4d1431e866f0b1e234c405881b000216ac12f88d724ce25b421d819504820b5445b827516ea2fd4168c0ed228e3942120c88b111a113448084791cfa1164619400184e601cc448802b0cde163c2a381c9008e222c446824111ae499c4b6843b032a0b442d6844d0b7211e473e8a7f13862714184830f1c4a0e64486886d000215f432a42d18cde011c44882d504ea0b445ba8bf517de2f0c6e281fd1ca10b460e48047116e2afc5e78b71179607342ae855f132e509213ac1c917e622dc5e4424181ce3c2c70e41c7812a033c3d492f30f5a20bc74590e508a6190416888d6812b025406787ad0c1e071a0fece251469071e0678c57012a4bcc74587a9135a156c4568641156218c406b83f103661a7a04acc57019e14942918193012a18e48628a4c83271bc4973409584ea033c2928c570d4e2934607819317fa2eec023889311162f4c92380951156059c30085ff0c52143c2e48c39185a089412081fd03ee2e847e887ab18a2202c81b831118b2071c8c490fd0d76270c85a8c42838f37a493f92670626071a04acbd30d4e09d40678c0f0a4614940c98bfd1776315c02388ad00ee18f45f48479012a07fc0fd87bd26421efc7bf8fd10f5620d443f868918a2202c621927f170a37146ed8fcc812b2f4c0c98bfd04ea033c03b8be908f22eec21e88ad248e149462b8a4d00ba148c573855b1126223c445888d01621b3461c86a927fa1eac6258095101615742d08419139e27444e08a651cfa34543f946a998ae1e9c46946a7819e14943548c568327315c2ad80cf032617fc45683f10c62149468b88d70e0626b42504631819e1ea497987ad135a3a2c0fd899a832709d462b80cf032618c429186a725cd18c631882750326315c06792f31d161bc4320463184ea064c62b80cf0d8a148c31892e68327315c06781930f22149429186310c72))) (q (q (ReplayFast.packedGroup 6 0x311433e80cf18b609346268ca51b56090444c903328f20402175cc45184228ec8af8e14853f11dc6298ce515d22e8c5c381ad0f96017c91d8c451842033c6088c5b0c0e04d4955824d194a09043688e1511be1cc493242418f960f8c4608607049a1b8436341ad8f9630446108c450cfa017c62d8bff19c60c0c4f58a3b14ba04d495441538d0233f43114119970e30845ea805f18b630bc4588bff0d7a09fc5de80eb1f2a04d421e802a822704d49d8802a80f70bc47b8405f80be054c089807b1c8a3444225937509ce3b8203dc1530232044c037884b1c8a01ec0d641538faa044a08cc1130f9e212c6698d1111e239b43a9865b1041044e0a9811315e22ffa089c1190226017c5d14113982201bc6228c210cfa003c51d80cf18a6240471881430482407c6178b5b17aa30440378e31188a314c480800f1476308433e80cf04821dcc388877d0396050c80f8c2f0ff623ac3e382490bde2bac3e581130b1e19745de8c4d00e613bc19789fb03ca29d451389b50c4218746a4851b0a2e160a120cc110f8e050c2f78a5314aa289c712861d19be14544058e2282a7314c02f8ba3182201bc622800f170e1a0c0a98bff0f96046451d830282a7054c0898bbc82a72e1c02f8ba307a20d540378c45001e050c3e58119075e177c610928d205a19748418cbf040a342208cc05f1746304462987c700de38c40898bbd0f963114007814319ca30bc9b78677044a0c5428a8119170e01041e88e95140628343c680051ca2364479f41198f96339402f811326de0c542918275044a01bc6228c11185e19dc00781430bea0a7c5d18c530f8e38c45de8aeb1ea6397c1d48bff012a0efc5ea92f5062222d43d5880b1b860fa417b8a7514f614ac84c80031c7e03bc12e8fcb1cd62892089c7cb00be2e8c608806f188a003c67889f317fe314c089813b170e1a0c08c824121f5044e4f98c530f9633c45ff805f174630440378c45001e050c51d8c210cfa0c0c5c383f50ece2304617844f106a044c679858f08ea43d46368e2280bf244402f8bbd13e609fa02fc7d900be24dc5c3891117fe16cc5ea83c9001e050c1758c210bde30440378c450cfa28ec06791dd01860cbc67c8d091b262944102843d176e0c2c5f58a492109017e617806f001e0a7c0a182eb184217bc6088c450cfa28ec067891117fe1f640a982b518a6276413f84b7189a044c8288bbd14a6294452a8ff921a6289c4e08a171c4a2e1c74186ab1e3214542af8bd51556017c83889fe85d724443ec806f1cca0bac6a98153056a32947118aab18a6044ca1e83f085d7148c73287d9092a003c0a18c2f0bea24443ec806f02a63dfc62989d9047a0baa02fc8331556017c0398c53001e050c0378bbd0f8a30443e38ba3122232941f880cf147630842f785ad207e306a2d6c00f028617bc608806f188a19f462987c7174624444ec829f185e384c7c38a53170e289c78c8e830a820fa21f8c5ad00de311460885db10ca02540078143092a01145c384e30d060fc414f8c2f15f617d417f8de505d50fc60b3806f001e0fc43438bed0e1516b6037800f23ee03f424a86871b421c2a29ac01b0a6a47e22d0c6091bb10d161a2910c8b3f209c9f1441188221fd22c7c7cb10aa47f46a88cf31c763b548a68803150a202431591512296091a2c1c0bd018a26da2bec001272d08be489822e82ef00440bb454b8e3a1c4c073800f028514ee2ed8dc525be1562288d2e724d113e6934853718cd0a5e381804882d31c0474586ef231205a414b44af9b0e315a250c83d12510b9e4598a9905ce368a24ac3fd1cbd124624a9026891b3d3c71a849082330f7408c90eb040a059c4ba85a888eb0fd440f881d1cb2215471d943925ad09fe13f891f0089116e802877c86971f540c943199502426a13fc7d904fd050e61d845b16d62df418c8bf50286039c23a8c25152e30cc3e583c9090a22cc2d89299254a23f461a802b069636aa23accd90cde1f2c5b58b7d06322fd40a180e708b61214459868b180e16ac61d85b1017e02b45cc8c3519c62a7c6d5445b88b62f2ca2a87cb1aba4f1c9b78243074e1bec456445b9796357c5e58b5b16fa050c61d80e706322fd42d888fd1766195c3e58a2b19ce34fc01585c11866388460b4379841a19520a1c475028623d466c8d2f0c6a0de4347899886f3050c47a8d2f0c6a2f2c9af802b1aba0efc66c87cb08ee0c645fa806f186630dc4808b7d06f230943438c171c422ecc1f983c39d460594456437986322fd40e68337120240d459a89c1173227a469d8d9d1765050e3e587db1a220f0c0398c37091a2f2c66c866f1aba0efc3e587db0e2230d40378c3306322fd456b88f3159a32d46128aad032a06d45628b7d039a0de469d8bb3180e050c5298a5512b624647128da902462d8c2a5852d13f50de65be8bcb0f962fd45cc83ff166a00ac719837908b61eb42ce87aa891b35741df87cb021a1f6c66c806f06322fd4a2a93c71e662ecc5be88f3159a32d461287551cfe1da47da802b0a2a1b8c198843d1d3e305a23ac27318750f0e03782c918750c66488831907862ecc6788d3518750ebe3e587db064f1f2c2ef8cf119b2244486b8acd064e2f6489983af06290f0e61d835506320dfe488837e8633039c1e189110f96357466c8cf10bbe0efc1fd866f176611d46198c3b0b62) (ReplayFast.packedGroup 6 0x273449193730a02106426d8b7717022dec14585d502d90986067847f11623cd46148c0517ca2dea126cc1d131a17bc2094241a54a017a01fc05f254a00fa0d6c39f137a048201fc05f195e197c5b58b7517de00ac03780e7028600fc69d846d17221d6c5f886811abe2f0c3e58ce704c22fca0d3c80b00de039c01588c912f2069c3f4828b11461ac4396872b0db60cea0d3c06f01ce00ac464841d083e10ec6b5893b1b8d04f636c851b0bae15742c640658ac2157414389b6807f050c5b5827300ca01cc5fc829316d62dd45f7843b007e02945f8403f827a00ac5d58331158e01bc07388c9115e17bc34081a7136226243c68eb90f361e743e58d5d19ce0efc5f9803f0e4e369c483849311d9069e9378c9328aa2e4209ec06f15d2277a032c87b1d0a07740324119906a1eea089ca9b142e2a7451386db0c4205bc356404d916217bc6f58a2313121e344f8804d257a2d64356809b13c1040641f822b1a6d03ae1ca890d267903463978946811324bc3bd405f80be316c0808c2f116202245ff80d10f9603ac89c869118a602546a083bf02264f7c88a870f177a4dbc18a8bd50d7a2e8c19782250a460c4481b8a7f04ea30ec21e91331d522faa089c0d101d61a446a087cb0202046408986f112ca1e5a089c0d101d644e46298101185e30445c3867b01122ffc3e581191746338c54f86911a82025402f8c5b11621af41ff917f1b56044c1354119820230bc6088b870cf6034407586911a82022489c809518a61f2c02f8c5b11620d4c1f386ed17aa1af495080ed13824b8c54e8c3b1b56044e0088c4c81d71f2c0448bff00be316c0808c2f11623044610867301d6314c04a8113027a04d40d38b87023232441268c4d00e6395454f8ce328aa2e8a08cc1a7170e04f409a802b01d6314c6088101185e308433987cb01122ffc5ea811926fe164c5d141a7827a04d404480eb012a033c068810100be4f7c34b903d071904f6089808901d602546088101185e308433987cb01a22ffc02f8c5b11620acc8bf8a9d138224647f985290f7e33cc1128835027a2f5433a90d127be2ef209ecc11020230bc610867300be316c45882b3011203ac04a811322fe2a7448c8ff30a522a7c62987cb01a22ffc88a80a9170e338c5d14113811203ac04a8c53182204046178c210ce61f2c0688bff00be316c458847725521af477582ef222a2e8c0a182b3170e338c51a8a9f027a3fca075cc11020230bc61086730f9603440448bff00be316c4f99307177a2e1c075847725521af477582ef17464dbc0a18243062a13bc28a85071a4233cc5118a2d106a26244b08aaf099e0a3a075c0d11aba0efc9838b8713e62ef461087cb01122ffc0808c2f01d604d4015843d06623e5474f8bd50a2a51542df40eb81a24c1c4f98c11020230bc610867300be1c143e58c5b1162050c075945526de090c18a84ef0a2a141c6908cf3144620d44c48d7e81a3034404481ad09c6017c0808887170e30bc6088c450cee49ec9098bff18b622c4177802b2552378c5508aa31c7e248c3bd889d13e638c2068c05f011206b408087cb01a2017c0a18113011206b40808887170e30bc6088c450cee49ec3e58bff18b622c45de820717d60d240d384ed26de09bc18a8c530a460d2a089c05f011204040d68887170e49ec3e59213188a2ffc6178c210d3625945de8f03022628ea0d6c1011559022602f8c5b020230bc4588c110f9609c45ea8911174602244c58cf11eea30845de936f17ba2e1c9d3832f048102264888ba304e22f543e5805f0112050c62d8101185e22c46228cf1251a36c45de936f17ba2e1c11282d0834f294c52789191312286c09ec61b155d02260808c2f1822017c62d81ad0c0209fc62287cb1b622e1c0448e31027a51545d181a7145609320d3cc530f8e19dc6268dad16322a742168aaa827b24445ea8089035a09fc3e58db1170e31143008101185e017c62d8ba3079604f41f78dd921d600ac9559145066e328209ec05f24761f2c0808c2f1822311433b8c5b11622ef49b7826d062a499429181a6811306b413f87cb1b622e1c0808c2f1822311433b805f2426316c4588f6728e233c42258bd5177a4dbc1df80ed044a2c14044912b0a5227046799085153a20d409e92ab11d909fe8bc898a835b017c62d8101185e22c46088c21026a19cc3e581ad122233c47ba8ba3117a177c5de936f170e0efc5ea908304830894076944e835b4a34080c1010faa06b44f9865704823d9c669865d0d0e12f2120c10113e609045c38bbd0faa339c622805f24f609fc69f811397fe017c62d8113184109fe02f81010faa339c93d8bff04822e1c4f98bbd188a050c8af827f184228ec9b8427f8efe0402120cac9020106b602f81010faa339ca38927b28da27cc2d988bb0d0e0fe2080c05f19ca2ba491d87cb020216cc49b81ad026a090413f8b668483244408041ad99ca2ba43e58101126e16cc02f8911172504067b48c5318222e8c3e38ce518422ba4622867d1c62017c91d8b87008204047128a09163a1564294851519e6388c41a91928203314c6728ae917462e1c0d687cb00be48ec6088a5505d6181c09a829f17aa09340808ca50da2090214fc135019e017c62d88b31d564992080ca5500be30446298ce515d248ec175829f026a181c54f8a2917462e1c0d687cb1842)) (q (ReplayFast.packedGroup 6 0x2f1a045c17116e62f440458b8d06962dc45e28041028a0d4c5e181150c8a02b40ca8abf0d022f540049031179a2f040e0895d13d6295404b8fa326a2253421f85fc83832f145b98bd106962dc434081451786022c6718b8c82e32dcc5e8808b171a0d2c5b88bc50082051418e8bc3022a2e9c1ff8d4d11822f1c337868b01863494671895c828b045404587cb0cba34fc6788cbf0cae051427741158012022c2dc832702e221940e0800f0f72097c5e18bd515a212dc10d8115178d086e5e58bcd01162e341a58b7104363fe470f8ba714a2296c8188a1712462f043568a5d08163e8a12fc1c104be02b20e0c17110ca0c9c5ea81c10f960454678826883833a6c2dc8bc906962f1c9a9837d099218145e5821b05da2f5c46380cf01160d2c02781c126f90df65e38bcd06962dc45e1837d206204d45d3821b1e050df65e18bd701162e341a58b71178235ac9078e46864f05c45e688fb17ae02b41a9825f895a0c9a056cb7317a202b4004825f179a23ec5eb84c512d9097e056835316e62f440048a43179a23ec5eb40ad96e62f441a58b71015a097c5e38bd5001218145e68bcb043619fc2f7837d14862f145eb85db204a1dcc5298a270f9633c49be437d84be0024056834b06fa0bb45d3437d9792097c5e380090b720d2c5b88bcd015a2f54302821b16e62f447088cf914a2513212fc0ad16e6097c134cbd101162e345e287c706962dc40208bd500123d145e680730d061f2c66c8d3f26de0c5428a86330a4a14ec68b8db684bf418c056c00916e62f545e68bc317a20d2c0458b8d16e21f2c0568075022a2f1c33f821b06062f1208ac7cb01162f54056807317a21f2c5e1834b16e22f340e6808b171a2f1473086830bb6338c53d8a55022a1dec2ff85b8811705c45e2800906960df43e993eb06962f5448886ed03922e9c3e9837d0b9200242dc8b71179a2f2433c825f0bb62f0c0e6877b14b6248c527898914a2298450b8865157e22f4670929917961ee45e784b700e64a74456808b10be33ec4b68bc12812065421e8fcd08f633bc7bf84e104d20c3c3d58a0f10161044359425f8012244412f437d817e2f521a9c00904bd0d2e6ae8bd5178a1f2c1a5434d8c7a18ec06b852514990d2e1fe8b8d07f62f0c1fa8ba704e62f440048bcd069622ec34a868f178e2f241a68bcb0436113c94c8072869b033c007813517ae3a6c7158bc08697504412f430d8a4a219a069c0d3196d0bde46589ab12550bae15982eb146e0bc63e487da85d70bac159818b18ad0bae15984ab09524e440078a3700961f6c98087cd048e44cc62b88ad1a2e1844163c82f19a90ace62b927f26220acc2578e67052f344474582c7052e20ac70b8e8505d618d4177d30d194d0bae14b925705d62b940dd8e4485d7179c8e142d191a244441de42cd9cda39c45728751284d0ace988927f001e315c4128e6711aa0644383859710961f247d342ab9c8a212c68889250b8e18d2154c05f18ad0a7e10f89ad1f920aaa148c4d903361382000c88f00021fc2147c32f168109fe4d680d70c8509e62ae86d90d5509be1488e8884db33dc50d426ba9262d12037c38506fa01bc86d41c18382288a130c7cb1549093645a8e8e8483473c3a8422790be21848e8863515ca39fc784907b214e0b3433642118c6a07ce525853920f6261c33641dd8ce23fcc4349056838326244f888e711c64af435586ad034216bc22841a7954238fc70a8c050c4a2eb20c3cbad01862dda008c1350021045e04c816f029902966b48928803b26244f8905c8023004400e92631c4501be879805d030d00fe432807308f2233c3698613019e17bc9a8856d14a6294452a843b087e11045138a611c4a18743108cdd162a145c28d80bb173a1d7c48588d5051a1e74a05400980be2dac01f8241001202940ee8117175a09e403a888100de050c0738b6b0eba1f2c66c8ce7278e356439391a2822f2dac08b8b6f175e1a04037865f028619ac5748b6f01ce23f4015847f09922ec41a68b5f28aa2a7c5c587cb19c5045e6af8d5d00de09e403a814304e601cc06780e711fa00ac23f84c916d60efc1f98117179e2f1c5b88abf171a17bc34087c70622010464e81a71a36230c54f8aa3101e2034712892310e21b9443a84df13061d3c63585d1038208441138928834f01bc5748e9a822f01bc07388b3077e00ac139827900e623f46398a9d1382372416d8a9f1c4a2a6c50b89cd08fe0cdc4648d3707e601d40a180cf09922dac08b89ab03e207cc5c08b7916da31743e388c3061a3f140d341f380de039c015827304f201cc47e8c73153a2a7c19b83f300ea132415487cb19ce22ec6ba8b96822f01d4574827c814b0024037803f048200ac02f82731772303413c80a5183a2ba413987850d0201d40a185ef01ce30ac39389431abe2f42052c27900ea09cc6068b6b00de039c37c8691022e22fc6a38c2b07e60f545e84009848200ac01f805f00de039c139865f028609841d18c0d014a1e141e78ae3087a0cc423f88c9019e30744c6824d0bde030c34089b11372364c4c48d011a26496c20c862302961a940f9851711da00243f6879e84c301bc073865f028600ac21e833106aa11fc46484c916d61d7413988fd014a033c574827d0f964f4445d88bd00e619bc1df82611a3647a47598a9d15362a8ca2a89b51382) (ReplayFast.packedGroup 6 0x27b45138a611c7e47fc310877d0a2a030405d85d91c46202c03a879b043501d63f984530fe100de0918d3b172e2fcc08c805f04e630ac4808009002600ac46e847f006e0f741a0807516f6084c0e88a5d02863c2c4f68e3f1c9a30542b48e1e80eb237469d812300be09cc6158bf302320024009802b0276040453889890f964f4403a80731e163632080c273002604ec08083ae806f004c015812317e6237402f8273185634ec5cb811912023a6c01b8b7b027630149eb81018c3201ca01bcbf3023209cc6158901002600ac97f808b078e11fc97e810106220b9c46e8e9b14ba125c4f489e713ca000c4e089cd1312251c6d58d6f125235a44ce8037180a07a42d441238c8a048c00482092479086e3ce89c88413191455641d19522392a0c0c679047d05fe3e5862f070622b40af90db06ee148c3d6412388da017a08cc009002600ac56d8bf70496044408c8b9b07a635741f48c410412309c10d83dd01163b5c8a98337116a03b44df89c5138e27341cc8a1300be07440078143119e499c0f5896d187e01cc0ca82271b12202c60482b102fe010433d8aed0b6e0604114822b0246245c26991ab1215089e0e880091aba086c1ee82090116004c08c824b0222309c8a9800f028617d44e28a1301da22d490490dd0ca21f2c294914483a3357410d83dd011600241f48c41002600ac12581110412309c8a989c100be2a7445a8ed701ce16ac4648b2303a2453c785421b801204646ae824b02220ffc104826b19b20e9c1218e4d0d3508266ae81190496044413a83ff070e00245da8b9b17ee0fa4620831107a62b6c009802b044e039c2d588c908fe3f9c4f489e713d6000c4e68e2524b6017c3e5866318120ac42848143008216a461f8073028e3644104821b15e64492113cd5d0232092c088827507fe08461208227042223e213ac1190f960f0a135c7cb1efe12649b74119829e04620bbc17700e904660048c27049604445fb8adb002600ac3e98119001e050c15a88cf0bea30fc45d94551a7619bc0458ed722a64d2c5da82d501da22d44df89c5087a028439289cd1426106420d828d02963024576848a8233017c0048c2701ce22c4009802b17ee11fc46485ab0fa6092c08882731882046403a81d102862a744e09153249a19bc136852918c9046676082730012309c07388b10b561f4c125811117ee004c015804501fa09ac8a989c1153a0464386426b8fa60f9c51e4119802620d408c826b1de1092e0048b7f281a00245bf8f6904fa09d4125826084fb00243bc8b7e84eb002448f8b7e8497002426a8b7e83d7441c4ed415b83f20afa0a7c0bf00bd04d613a8246811f1dcc3bb85db1dcd004e02f8cfb00be004c047805f26d6341c818839507a9023e02f9031011e0e5413086570cba13c2047c3950116039c45981eb04fa017c13980732062002409a81430bde033c25b8911252a02fc0ad8f0b153a2a6c04789c10496053c36c86db0da615a461f8adb176a3db40778595065e111c1af89b684fb04d40a181eb072a022c1648bf100be00241399031183201cc5d7832f07820f2c0738c8703aa2a7c1128e2507e222cc60c80bf239609f460a8529249224721f8cc1d00e62fc45ca8b1518050f2e02f82c920620e549b583cb07ab2ab443b43cb8026017a164c3e905920f540738009180639bc1e543d589462b321e5cc191dba2e5460e87c703d601cc09a84b7072a022c459888911f6238c02f8a9f1d7a38949ed42c987aa0e5476e826083d70024164805e829f039c0a188c70116092c49f8aa312462a744e089b5090a15a445a80cf03d62ed40a7912100e20f041fe8225040a13643e9901883d709240a18569011609f445a80e7118e092c49f8a9d1232270456e80ef01e20b6c5518923136a033c3698baf00e20f04605913503d60b84924842284972fc43698bf6811f04d413e8143019e0e540458409153a2a845138e3f07520f2c1258baf011e2ed21e5cbf11fe22fda125c8c7065e0f0449f80791816383454e8a9b05b607c44da8a170d5a1aac04d819f0a0a242c4b3811704960532164c3cb05910fa6139805e87ab40c402f43cb9916017a1e4c07500bd0e5602f8cfb07290ebe5cb8c05162a30aa1cac39500bd09b61368b5e87531ad460e42c9826a0b221cac135069240c43e588ad09da195ca0f86fa871b33ec07b4385932e0f04270942f088e0cea1bec4791b3a3e0c92d437981ce31621a9c5610aba26da1a5c83b20e9092e224836682bf190438485250f4e4d02099c48715321ddc12584cd121a0de412e40b581fe0d24675866d0a6e3a347d583bd1cfe04cc05a815f15510c9e1ed83411f9229646b6431fa1b60dd499f401986860f6c2598a5913ae00641db431d896a51ec94d907b08550bc672282f11a210bb619a890a823b435c697811c837708f477181b10b6a42bc8f58107237e47120dccab523c505a6381816881a712a48b281b901a5050e0a18c3882b30bec0dd85cb15c90556150829b02aa2b942b2856f02b10b4624f831e835f435c9ee935d035d09a60148e0484bf120c49442558b3223d44308312843721d443782b90b0a1b920e0c8f5194e18d20dac4b30692214465a8755036a0b420b8d07b0cd9051631787090c6e1eba036c06d0935045612a883b125102b60458bd2812f10fc496877c81171f2c08a808b1a7e))))) (q (q (q (ReplayFast.packedGroup 6 0x4bda113c0092621086e004869c8427002491a420d801249a2104c009248d081e004922683db002493041eb801249da0edc009245907460049206839300243d941c7801232a20d6c00915f906a60048a92830f002434c41818012101a0bfc009174105de0048ae682af00245fe41558012312a0a9c0090805053e00484008277002462841378012303a097c0090d3d04760048c2c8233002435041018012307a073c009177503460048b8481832a6495e890c812b4af44f0408b80124892039cf150bea02742fc8a11142a1ab2037c75120f6424447c406b8012310a02fc00917a60a745fe403781f646a2015c80502aa200a00fd1b923f1004e0048ae717d2312c0a5814706a5004619b8fb11b91002602f800902fe2dac008800907de017c1398cf108ce244403787a319990026004801f019e0044009802b012a039c4888037009e22cc138808a806f01ac00f805f002203047bc87590c0a050c488809501ce0fa40678013005600dc09781a90bde18643e58d5d0bbe0efc045865d091e22cc65f84ef03ca07dc58687bf05a614a403987170e561cb40ab82b115b6320c494804102a606b428b80e5120d01ce00f83e9012a039c008805f122218140a180c11ef200dc0d487cb0bbe197427781e5197e081404588b3002600ac2478d5d077e186403985ef025e1d6406781db11da2a7454d8a27136a285c66e83a9026e09e447d835f12722ed2060c011003e4a3204ac0950022244400f80df04c1025600883e301be00442ef84a9023a23cc3da80d2811f23ec70a406b802600ac047801f0012302402f8273181a01ac07388fb0022033c2648911009e22cc7ce8d5c811f418c008406b8022017c0358ed319e101ae008837f00bd00de009802b06624d2c47d8bb8803f017c0dc801180222fbc068814f0012061c00f869b2889007e1f4801f012a33840a1803700222eac09d80d10392022c0a78bf3116a2dd407681190cf2426451c89c7225608940c380130fa617246fe8f7e803f0fa40088bfb0232176c0a78bf301a22dd433c813b011603b401b81c9116a00242268bab030e0924009802b132a0de4007814300be42645188a3514722464933838f1c4a271c529896d2256023c2bf86d1106a235c469843b10163714439806b10f236ca008c17700220444080401182ee04641f48037029e004c015813b001200441bc800f0a8e24040a181c7087a022c23c81db16f63ba40e689ed06fa38fc0608c0527de007a0bbc013005604ec0458479038e0f040bb89c1116a3a74112801106f2003c0a185f50232152c48c818700121f4c0c0870f0f7e14a4766864a830300441bc81870fa6004c015813b011611e40e383c102ee270445a8e9d044a003c0a185f50232246445d866f102e09320bbc11907d200dc0a78013005604ec004801106f2003c2a389010286022c0e383c1087a11e40c3908303b6273c4f48a3f08323f341b58abb1b3a1364187830924ce04044b6854b0bea15fc41a82b5281a455c5598653141e0a3449686d503a2265c29789a08203053c5bd80d1a81a061a008c11907d24a5c09d808b002600ac0088b2301a22a72008c14f11ba0024785810100be05dc00840d18276022c0e383c1006e004c84189c11b5e08944da80d102320fa494b802b087a11e40c3814f0012076c5918775154607ac49190a481a304ec04588b302320fa494b81c70782004c015843d08f2061c12480372106076c2a581e9139603443c28a9d15362a8c16d80f101de38344da89cd12460894170841909b207b417f81eb0302246421141eb8fb2004c01583fd0e1e09dc06782051b65071e0c381c7077e21aa0e3c13b011600dc0a78bb1116a002415183e917724efc009802b08f2061c841811903b607ac073847d038e383454e870f044a24645d78ecd102e3fca0f5c037029e2ec40c380130276420c08c800f281a38020edc0130056233c46481da830f053c09d803707a9053e7b4814f006e21dc09dc13b0012061c10885aa83b7050c0078378830f04ec5ad80370b66206410386130232518c02f80cf07d2004c01587cb0cc6050c2f786d3030e1e145dc937b01860cc46c9418782321b4c1f4805f0026184c30c80730f96518c01b818717562eb45c5830316dd061e08c86d30bde00dc40c861328c6033c1f48009002600ac19881db030e2dd462f8bef172210140618d091f0e28a42ed8d93041a1c5438c8e25141221d42228306830f0cc43099463019e10f40f58d9314ea030c0c38b1516d9081e09d83e9006e046400480130056081c1048baf24fa2fc421e8b5b0b662de4a3192cf172a300c73789e905c627aa104cce5027505de004801302ed081e09d83e9006e0464009802b17f61e145dc8c1d0d0e082407383a318a6081c0a18663151e4912104c21102772ab409d8009247907ae21e8331019e289c4da861d1efa0d920f4c8c908fe14c209dd455027507464bc803e827700dc3e586f126de0c54091c52325cd03060c080c116f5040608c83c91e1903063418c04817f003c0a140bb8396115201bc03700be02fc3e5816502fe4ee48b5403f92ae1b54357403780be05fc556803706f2003c0a18123001215a46e0805f249230540678273002607ac0398c291a762e5c5f981191856240401592ff15a62dec0e68d5f0116499c23c803f12da29740ca89e913ce) (q (ReplayFast.packedGroup 6 0x2541bc80bf0da6003c513800312321874325864f00e616246648009015a04c419c8389072611740138d5512c615042a1817f1b2204ea007c0bf0da6039c45388a102aa28fc52986ad0d5643343fd8561001e0024098400f813e05dc204845d029a003c4b380310159025608880c101ce0aa414e811d04120acc0ab889b114201ac0aa880b012a2a744af8de31b5a02b407b813b064e416c3e4859e812b0aa414e811d1136229c48c864f20620274071806b11260acc08e81b505520a74309811102ae226c452880b01ee04c419b847f1bc60f6c04a8aa3219a248c079880f055503ce15482b302ae05dc09d8053082a0adc15d81870052169c26e40c1853a047410482b302ae226c453832d11262284035815502ee202c1aa8331065e434c07b80ad0182288453581a7027603cc1bc81b5102206940e08a9d1546289c48c89230c9616942ee853d0a8a188c3b683572245070609d811d12a6238c23b88351dea1f246fa8125063106961978335066203dc05680f306f2025408e806b20ae28ac3e4812507a9025608e88a71142294c5278919131217c40d28094836b16142c5858921661dac74141a7901e203432a40c1865e02b419880f7053a08241598157023a01ac86983350666226c45388a102aa05dc48181a7088e0adc407813b01820de4079c1c1036a4272060c0c113ca03cc24481c509b903ce4a580f312e62b6428140c1931217c406041a7866a0ccc154829d023a226c44988a100d605dc4058487017e0de40d380530b0a162c12b876b2165014e0298a6d1021121e44d88a71126228436983530d5628fc5138919199218720d3c355053a01ac1bc88d31bc21b440d340959136229c450811d053a0254327441d91b20aa2183ccfb05510826154880b1d7a107407b417d9136229c45087172846238a0a8c35502ae23140bb8e55060e35bc4738499090e210c19d87170caa35a42fe8209018a11240a8817d13cd121e4628e551086121a251c3fd00c5127e8ad935702b5121e1838d6f1251029624484871ff2127c38b8721014a054224fc0c3079e073424484871ff2241471c8721145a0084224893289373af4159420982ae039c462817711ca35bc24c883510860cec32a820926691266462830712e6239205ac3cb016a125e1f2884f21451256177806a88fb0d0423e43e587f60f9457244938bde1b4c92a8e1e8917235446983fd1a2d121666682b288fb0a7423ac3cb11590aae0ab833101ce226c453806b02ee23547e488d30da20ff438b8b8305562a6a20ec331199a039a01fca17139a10743f4828d007d119620592af0285118e5958e5325d6101a19dc1cb038a0cea104c0e70412071c77a817e867b106420f87fd029224a2192c3bf09b10bf6198847f118a0bf454d8b8311d222643f187e10832274c35542fd8662273450b841924b6194c14685fb12f10bbe33e81368557232c50b82ab0ac21aaa155ca1714321d5c19e89788017217c87185c711ed002617e80e70552002400541f38c6a217c12081f28013202c2548635097212cc03784eb02aa002409d406f85560bbc9018324801312a40ab863510be423c0358009101602fc72581970bd618bc0bf806f026e040408e829d0da6385422786c114a1115669e82028017039c154880b0015114e3b58e1e88a3113c09b436f8c5e0d043d4850b1ace02bc46c836f076d002e72583410212002c47a88f30f521ed495a410b821602bc1dc406f897218d429c8a4b00de1f0a084c24119d223e489f810915c90bf642a930f213a0bf2226c6d50dae265a04cc79d0f3633e450b8dd51bd609e43ab8099004d0f1e05683c702fd0676121819c88971a4c1e4878a809b231c02641dd8e260772015d12f00550066317801884f3232c13c434f90be0d3a222c62f0e1109562598254857f0afc10342f98e7a0be2216c05d290510ae3518706802f1a8c00b44238d461842209c6a30af11046351857482871b340a1440b8d8e050a203c6c90285058e0b18142880b1adc0a144038dea050a200c6bf028505760ae814282c305840a143ff8dde050a1fec6f302850fee3a5814287f31cec0a143f58e6e050a1f9c73502850fc6375814287df1ba40a143e98dce050a1f3c57102850f963a3814287c715cc0a143dd8ad6050a1eac46302850f2e3038142879318040a143c3803614dc8ae404d8e4e01320eec6d303b9008e01184fe87830cc450f43af919a122a03ac8cb00e90ea64578d92824b006c09241a5916206921d3c21321fd044e2f78112874723f463e439983d63b121cac8b11bbd0dfe1098e3686d3084c727415f8fae1c7a00cc38302bd003e007801884f317bc13c413d901a04f21a7c07f0a690c560118582860f23fc54c4025804a289200ac8c70029009e01389c8857f182415f430391aa0aa2049c8b301250be62ff84e885d722bc1b442e785f229ba171c60314010b6e3e6874882b30f940ac42d5909644b20b4c34f02d1056607f891b20f60562169c6cb0285056611e8465077647ac29b91c502b219b2164c6cf0285002600482ea8567002415942bf801213e215ac009257d0ac60048ade85470024288429d80122bba13ec0090e85062e004818a84eb002498f4131801204c2139c0091ea9019e004806684e30024989426b801246c2130c0091e090936004927e849700249b1423f8012) (ReplayFast.packedGroup 6 0x26c40998a9d15360d7c4d58a170f3a1f94012858b0dbe0692012c7c906aa05fc08080cf00d6241435580d1016a125415883c3026e0674a01861d0be618843b9854f004a0c542a6909e8267033c0c389b1131e293c51187c906aa05fc08088c502ee238c47392bd106a1f7c3f08841192a1ef45088137033a089450a867d280606949dd89050eee1dcc35580d10336153405a892f056204ca075c865101623740ba8101019e2314035811d053a081c92485ed036a061c5118a4f1362500c0d28e83026a3d043b9876311c64af4075853d0fbe37fa0d2c86502ee202c36882a900a64cdc6a48156830f23144c489a90fbe238a0bac49b0551043e46e880b021e07ac15481698f924a12087c80b021e1b4446982a8821f05540078029019e046c46e8e2b040e08340c3889906aa05fc080806b02ee202c08783cb02d21f143e4813b036e0aa409b880d1f860a8c456853702ea14543d7873904460b2c46c84050cca19b407f811882eb176c33e861d145233e47128a0914a22c5443a8e950ab238543be82590e462a9c0b98175075105a646e811b0052033c7158207021e0f2c0078155101606943d481691159069646e80cf1c56081c1e5820d030e22640bf810102ee219425f8495020e0fec6b2827323d6347c0ab81c7087a0ea40628053033b202c2bd90f0821f05540078029019e046c46e8e2b040e08340c3810100d61c5c0878279142e294466d8136830f0d5415682b705720aec40782a902763f443e484bf0446154408381fb033a39fc8e483bf08ee465c0ab410f80d61c5c08d8029019e38ac44c810102aa23140bb810f0f9204ec0db81370cfa023c5298a51149e289c50b898928061aac474855f1261043e405810e82d3083410388ab23d6141c64a94890f7e0b9c03e83b12369056e8b588ad1ba2198473f415187aa102a0a7c23d1619051605287cd0f561ea423b814500fe056c0a780f7091e02b411e9320829f234c8638e3c828b1f343d481450a0e4bb20a2c8dd0f9a522208dc80b023504d6035811d053a2be208dc7cd021f4a1415440d9a30e23541fe918881ab122c154402980520aa2039c5230f5100a67928073005102963e6944680e73a2c234880b060500a603980d10552055467d80a501ce0acc0ab806b02ee202c07b843d1e4a1b44745870107fe1c0c156871705fa203409d8fd10f92057c10b87a90052059c29186390c66078c973814e819704dc0358177023a022c7ff8e6b12f102961c080d9061a21644338383088a011c19382190f4a04d47bf40738552202c0398d8901cd01ce0398155055200c4052813b02ae01ac15988c5001e202c68c847f087a07a44f389e5023a27344c485ff0832264c3e487e30f522b2c47485230aee09f2052c15700d633ec07b8d1913da38fc9a8813680633c7c154400f801e00c4039840902623b2c154409f88761072018c2090062003c44d80cb11260acc0278073860e03da007c00f01a208240ab80cb02fe0f4c018806b039a0acc44d889302aa04043ac809f01ce013c06180a500e616142c585890235029615c82bb22460e2c1b14073814a21941bc806b02ae0cd415988a7112605dc02986df00e502961bc806b02ae0aa419a82b3114e224c405813b11a6203c40686d100e70294039409f820200c41bc8209114a224c0aa880b01aa04ec154880f101a027a06ac00f0eb20404104815701a20acc40580d504321f243d485150552229c196889300d6042c08786d10da6416c1ea8e4b0261043e229861c821745ac14e40d5901637d2065c80b0552032c67d80f702620cc4073821f0c5e0e0c96c8145235e3f22065c2a90062082400788a71016032c0738331065e03dc06a80ac81f7100c25140d581ce040406882b302ae0de40358def1ff20a7438b83cb1455032e4058196806300c40568131065e02560739031055100c604a8031001e0824004832d06aa060421888ac812b00c419680cb0662025407b40cb81ce0f643054031817e003c06882090566055c449806b023a0a740d480310202124c36980c3021e00240564031855233ec01840c182ce463400d809d83ee08540c0810a806303dc09883311d96039a00bc0bf096622b40b3918d02d207dc0fc88d9077a10e423080fb002d003e018800f02020aa467d80f70662039c18683268063003c08083070261003e03582ef10160aa46f782a900620de400782090566226c19688a100d60554065809d055a203c09d80d502a2288c4c480c111cd0546407813b114e224c405861d01e7145451940d5865a11dc11f917501fe28bc1de85511fa1032e10482b3114e0cb4449806b0b0a162430e8cf914a21dcc060c71708e902761548379114a224c405809d00e6039c04fd031055603da039c2a906f20acc44d88a711262284035817710160cc4199833500e621940a88053153a289ca01407381ee0de4159806b0276234c6d588d5153a2a6c8c48a27142e01cc1fe409d85520de40ab832d101611dc23f823f22ea03dc07f8a2f077a234c46a845f231215442cd87ae8063003c309832d10160aa401880e706620cbc07b80ad012b12cc0844073a8061884011861c80630cb4018813107b6130a018c0bf20b6168401880d5019610ac2cd87f68063117443e88ac801f044410482b302ae226c45388a5065a224c450806b023a0a7415480c101ce))) (q (q (ReplayFast.packedGroup 6 0xefc6eb818589b227a400189b5167a36cc0688fad01cd014e09d815702fe0c440678e891ace1ebc102822101ce10f40e38908806b18d43b740298552202c469800f030e003c0298781101600a401a874105523a2418b93051109014e0c2819d00530aa4080811d0bda033c368802902ae219401f800f02aa05dc2c383ef1d124a941bc820711960ab407b872708fe34cc073843d0662014c0d382790fce29144ea8418834f232c4d58a3f0d5a1aac0a087e1214211dc23f80f706923caa0d2c01b0a6e41ec289419d830a003c40582a91d121f2451980a51aca359a0cdc1bd046606020c2c187001d049e3e484be8053003c09380290201049e4058127083a049c1548c9f001e0aa47448321007e049c27a819b036105be1f483f100c5049e007819d007e0614309816f001e202c3e484bf094e075c0838ad50f2a34ac73f8d650bca049c560419d933e0aa20cdc00f0bc6213413782a8830b184c0b7800f101606140c887c91bea167c8654185843617940c241878df20aa20c2d21d055105be007803f10160aa44fb88db1d121e0c3c0826f0642172c0d884f4818308f485740618f36030201fc03f001e4a9415440538bde014c36d814700c2273c51f841f0fd21ac2060c79d062901862f7835f13561e743f387e512f20caa01fc03f001e202c06082a900632b3c149806105961ebc018852681930fcc0a084068183003c64d82a880bb32bc154403f801e00a640590bb055100962f788cb0d561d5c2b0851d02de07f2010ce67052e258a007c02506f2202c010800f0f9237d416a884b21c6005c2dd8d7a802f0b1444182670aa1003e010802506f2003c0aa880b02760aa4014803b030a1ebc00b81fb04460b2c181401790161ebc01d80bf115a042400b84230842088c02e82cb0856236200bc109053a22b440587a90f8a1ebc01d817f070e02fc0dc816703ca4e3c74588d9007e005c060403f8876055c18880e7038e0acc3098205101a203c465806b02ee03dc238837b15e605ac13a86550ebe04444c28945046209744c8838f007e03241b14185827602fc1f687a5030a47ac45681870486080c084842308b218b48c68d3d11b104260f98108830f22b42f581370a2a02fc035916b02ce047492480cf0202359c36991e30c3a055c67c8a51203d061605f8e7b0a42234c46a8191085500ee3e68e751dea08f405487a910be141c65e863523d600ec1de40298552202c01481358f9a4a1208dc1cd1f9a15b41be89ed0d4a471a06ac5271ace350a018c50b1bf900a601082b102fe02b40128379055204ec0738155017e232c007806b026e00c40dc8157056600a41c6403182fe04ec07380bf1016033c08080eb0062478c0c5809581be345c2cd87af084207ec02ac423115900c603586d30bb6203440788cb02ee055c1598311005200c4241848100aa20e421388ea80ab2034407833b121a116c22481a680630c4436987c70bb600c458a8efb10720cec4ee877c80630c4436985ef119629d45398a7b14fa289c50b8e3f1246500c2f9861d0c421fec47584d90caa008c1b0890d0f3a08a414481f480530c4423c843d1fca2a1c4f587e3068d00860128379017e003c0aa880b06aa065c004817f015a002c09d80290552203c40688ab0686436c2428ccd01ee0d3c0ab8479078e00843d7837706ea04dc00c88d9020203ac36880310a6e144c2c88412806301ac0bb811d053a00c42274021832e05fc188848500d614542918521019e04040759341085604dc2f786d302d6176c3e3861d145228b467c8e251412248c5288efb0ab2368c47580208017065c3e48df505aa212c10c91ef048e002c2728d7b110500a6012837906aa002405680bf001e0554405813b0552333445681570c5e00a423b847901ee416c6b190f7030a10ac030859b0fee0c74153402980d622b431781010da6202c0758197078e17ac24280ad02fe05dc014810b22d604742288031901e20d441c883b151a294c02a40298202033c405819702fe006c3fb85150c3a28a451681371ace389449185e8804b202c014802501ce00c406a801b0fee4bb4154403182aa00a4080802501ce025407b80311016046c46e834121b605d40db81eb10160d0486d8175027602b424788dd041a22ac0bf806b1b562a7454f8aa11382389471f81350e220a7429b81650cda1f14071813721f2251c2ed825110e905d63e48ccf0f5104d6087806a81ab003c0aa8029020200c406788dd01aa04ec0f5810b22d62374035811d040e17b40c38a4f021f385409b40d5801e055401481010062202c07580cf0f921ea428a810b22d6231446e880b023a081c2f68deb2776288c3f289f1030e1aac06a82b281d7125408040b58686117482d849f0b3e06142154095812a009608d802902aa202c08780f7004a04ec0db82a9101e234c06c86d102ea05fc08088c500d605dc2f78717250a1f1409b867d0bb6023c5298a5114aa293c5138a171c4a2624a0187570d563bec47481a1141d009646e810f01ee046c0bf802902aa003c3e480eb1596009410684bf0386041c73f910e804b1f240aa800f0052046c0bf810f01ee03ac08080250bd617bc05a84f082670b242038591104502d61e184971ac900963e4817f01d601ac01287110e2e35941e584f0804b05fc075880b02ea040406788c500d6061c5118a4f131e) (ReplayFast.packedGroup 6 0x344056815702aa000c12e81b70afa330a12cc01901ce055c21e825901ed094600c80e7015a0cbc09d80d102ae1be4135811d152a03b44df89c125c6273454e8dab02aa3d9440d843b04a203dc46484191c921c3212fc2c1100e41f4208425d8d0a17fc1d382f90e2213da12cc6f90bfe1a143c984f084a70f240c6818304461902128c3c90df246246558f632012050a123c3c90df22d441f98f8f080d0916056837901a203dc182811c846f173c38a877a84370f2410d863c846702fc20985c30b8a4f2a118caaf11c61c5c613422382862cac203421b87921194231863a842f228445386b080fb0694209807d0b8629e2104c20917f22fcc64b8bfa841308246148c2b1bf22f7a104c72716be378c9538c9717cd07f63bd8a7719bd06f607b843b027606dc59c89e51312363438b81bc83f327d442a835c81b7199c811866480330e0c00c8cfb01b626b49a088d90a4a159a0fbc3c702ad079e52b80a50a4a3a2c90e41e38e3224a20efc48104bd075e0318e8b0c7a063446c406591961f7400181770fe201943f941c19d1220b437e87c9136506f61ff83c90e2206d646988d7059e102c2038cab2705028e1ff80a283530f9c20541a7845601720cec0f702aa000c3f9828b0fe205dc03a855f0026110419f806683372454332416382ba061c77b8162830f0f8c4014151a0fa0a6c95182d10802131a09ac67d11f6231c38b85ef0da6023c5298a51149e289c50b89890c3a1aac6f088e302a2146c28b85af0ac501561548055026a0ac20c2c2a110ba20120b8c1ff046d05be96090ef15ca0f541fc840a807f0f9c21690ef007d05462488e970942238a086c5ff0d1202943e68e8b0699017607880ef00cd015e750805c80ab0ad402a8057055204164d6846b0315015e09b805710360aa202bc05700aa02b407383c506f20ad41df8155036e0aa4059c8c50276176c068875d03d6083440589ad08d6076405988e5153e38946a7887281c314e4990810d094a08941d2866c81131d7408e808b005a0222059c9ad08d611dc279407f9016033c154857d1062123c745805da30e03da02bc06b00ba0ad202ac8250551014e7b2840b07ba345a01fc16f07aa0f9c1fa840a806b0f74205400f82ba050a001c00f0552000c02b810080534b9c7258fc30ec239ea001c035007e003c0018635164d000e00782a900061bf4792400581521f3492587a8800700a41bc81b7000a081c08e880b001e00fc15481370ce6184c06780530f5e1ea410287c50f9a05fc1bc813b195e055c138800307de23649a0918903b5000e1888aaf03be2a7400189190b52286c0688549064e09941e680e680a700a40028207001e00fc15480350c26033c92585270152142c5158caf1c9609c40ed4035801e34e4405803f005201fc00782a9000a00d403e811d0c260de410381b70166014c00d89ef048647ac98080e100aa0fbc16988d90306445a070c2432602006c8f589ef1456108c1f782d311b210a48c482030bc22b82029c80b134604dc3398613019e202c02987af040a03dc1bc817f027632bc0ab827106a2346c3a781db153a03441a08e4b12320f6c1ea8f5b16b1014e07b837902fe184c067813b101632bc0ab827106a20c4468d847f03b62a8c1a08e4b1246142c02980af11b20edc21d83248167081c03f80350c26033c09287ab0f5202cc657827106a2076c1b78e4a816728ac2858d670a4e416c8eb405987de054201ac03b0f9a053a002c03f000a14e4054817f02aa003c01f80290552001429c873d00fe184c09d880d101604dc01a805902e214549318185020a039c05980e301fe034402081870186098407040b38e7a02ca082c1050165061e1e983d102ae0e8407341858bd617bc205410581fe184c1a0905b030a44141d688d906823f2469e8521040604120c2c3410f4a056a0b8c13702fe184c40587af040a02cc07180ff01a20104130817101ce0d040c0c21922d505c61e880c3024225641c78dd706c502ce73f817080b304dc0bf873d0c26033c74480590f5e4e3c102822120f6039c0598a2b0cda034413080f701c601041e880c30662347202cc3ef0bde1bf474486d1027604dc3e385a30c8a184c06781770a2a149c02c84fb016628ac0688261161203dc30e8a29145a28244dd8fb70a6627f449a80e7068245ca01ac00f000a00fc154880b03e600d2046c613019e1b4482983ee806b32bc4d18350800b00fc0028035011a14dc3db91eb077a1984456408d8a6e47ac0ad40358052003c01f82a9006a0de409d80a902fe32bc0ab808d11560cb41a083490166039c07b80d11fce10f472d89e8811b003c01f80290552001401a8caf048a45ac1218dd3076a218c17a819a800b00a4007803f055200d40aa842f000a1f0c4c38dd31f221852002c13b101a203c4058035036209c40ab81c301ee11dc30980cf027604dc77a853702fe47ac18887c7000a041c07f83b30756041457280d1011a0bcc1e980e7040610f41028184800b184c23b81b1038603dc01a8271027614a409b8ef50a6e014c0bf87c702ae0c448f581870a2a06743db83b9000a3eb406a4005877e05fc09b81570c2605dc0688261030201047db8355141a25840028253167a098c3af81e7130106768f587bd102622b20c3c137027605fc3e383110a6e47ac30980cf0f5e1ea410287b70772)) (q (ReplayFast.packedGroup 6 0x7c05f80f7119e206c073885503f220142ff81f3115a080405687870052029c3448047010e0a54745401f9036061442a81f9191244bc2ff81f3003d006e00c80e702ae33ec07b843d002e02fc0aa88cb0006020c0358021027604dc2ed8085003617fc0f980ad00520434065402988f210f403581370bb603440d6811a8037039c07b843d00d604dc2ed829d011600a40b3801b024a03f43e2817f19be07f453e81cd124603447f2903b08ee02b41218e7f230600dc0174029823a039c07b843d026e176c05f88ad007605fc09f8a7b14fa38fc491905120761b44056802911b100ee05f803b0f9a01ca042c01901ce055c67d80f7087a0554001808300d6005c010813b026e176c04285ff03e622b405694090142032e0bf89e3027d028600b85ff115a07cc041802100320dcc3e681d70ea20ca40b8885f008a054c57282e904f6040c849408581ce03dc21e806b026e176c14e808b019622ac0b380fd02fe1f1c09f81fd14fa073449180d11fca40ec23b80ad0de2090c73f80a1230604b404240cb81160a744188e8b135a039c07b843d00d604dc2ed88ad019605fc3e3813f03fa29f40e6892301a240ec06b81230159032e045829d017e01ac3e680cb00e7074403940cba3d63c6408f4073823a039c07b843d026e176c0bb8055015a502423c8f7f044a39f453f89c5138e0c3c1848e3f0b6e39ac0df40179f4233ec07b83790032039c0ab8083019601cc00b83bf00aa0f34968817e802f01ac38b847f01ce10f40aa8003026e06f40f489931fa21f241028acb0bce07b42be8835002e44b20f6c47f087a0cc41b2919713620bfc4c48555110507a60aa8003027606dc2be88e9153a2a7c4da8e251b660b7c6e241bd80d61c5c23f843d066205540018831104a3a2c09d81b70afa23a454e8a9b15422a8c4da89cd1c7e248c1b38215016e011c11a407386f2020c035801901ce055c1ff821b00e61a2406888d7079e06f2065c37902ae33ec07b847f0032039c21e833102aa2314041806b040e047414e895303d22a7454d8aa101a224644e68e3f03da10640a08287051a032c1ff83c90446190406b938883f3215440289f503f2352c3e68b55150201ec73d91eb1cad075e1b9875111e1047e097879281fb1f3407e40b98172039408f418386660bb2039c7c9104a01cc7e8899307fe0f2446c8a4d0596094c0c181d71d76211420390f516921f0211ac06b01a207340bb8137035a08dc0e69351089a138210ac8cf02925012104c47b0e6501a6034883b00e9012e722884b04061f440258751063636120f9c109048207cc8f588f90a6e474433642039a223914933904a837f0cec3be877b0dae1b940f141ab869204220d4c0e7077e01541e681c9226106362b0855f00cd058e02780f682c30f740a180cd82c60584423409d82ba088c320863b01ae04ba041c0190df2020c0668587203a095479b84bb08e6036c7428063031a06240918167003622ac74281ab0d26027477e824308a9048e0918640819b03340b6c6f91ccd033606686f90d0a17fc041879325cd033610380830032055c1bc813b01ce047406688ab0792059c463872719f603dc198843d08fe378c1d18a9b02fe273411a8214819b0064073837902ae081c04186f919f603dc19888c9087a11fc0b6869305c64b941a6863b23d6033406b82430f4a1bdc10182810532106410d8dbf041105b607b847f023a039c09d826b02da1c9c13683a30a5202a40bf416d81ee11fc073843d119204ec0b68a9b1546273449181ed1fce05040bf81431a9602a20b6c47f119204ec68d88e7036e1c4440d8f650352001401440a18f4209fa041c6f90106036c73380a081b717fc342873f01b502860e880830df2234c056881b02ae407421d86f911a600640508693135a20bc0a3c1890355028605f8155119604742fa80e7065e04dc0bb826b01a203b48c38d9926fe11e44a180a1137e271439289cd1426106c20c8aed02960a341d740c9919e3a02041c2450d26044400c80550df2020c88e90e10896420c2758d6b02ee055c056813706f2039c0aa80f70192047402380d7009242ea064c43d0eba2d7c3938a9d15362a7c55180791382273449180ef1b5e496c20c84db05c2051c0b6828d050e06fc1a988410a5a40544d24083848a1a4c106801900aa1be40ab80ad047e0de40738083191603dc123811d0c4e011c06b91bb18ee11c474282c105c6201483e8807106a104406491e8848f00640738157048a08fc1bc86f900aa083434980ad0106322c07b843d11920cbc09d824711560f240b38b5f206e1c9c54d8225074627340bf8215883208548c8424780321be47b28e8510360b8c21e88c9065e1a4c02a92e503ae02dc0668299100a20d41bf8d37153a2a6c55189b5139a248c1b184191fce0b72041c32f027605dc0aa8003036e23146d5857d1a6e2a7454d8aa3136a248c123821b01ee317421e91e9010607bc170814b045d091e12885ff048d094609d81551b562a7c71288c5036e34dc1128003048e143c3e287cd1be205fa123c63b069a14943d0918a848b1be400c8247223a4384275825904d6055c056837901a2039c08e824501da200412842598bfe1a143c54251879206d2123c20d0df2006411f837904a217fc5a88685048e18ec46387930a4a096412e8f651036097c0eb425d81ce) (ReplayFast.packedGroup 6 0x47ac0c383e31092201c2128416806b01340108019044e005c067820d006a073c073837901ee38ac050c7d727a100d6010804d102a031c0268021102a03348c4932707aa00d4050922f1ae102868c484350536028446c4035902a03348c4803505920a6c1f1893c816b205406680b5018f0ff41ee816121de0f5205aca8b069246249938433086e0f54258829b15ca018c1f38403001d00d601a84070143100c031408d8396110426d404d8032005c035810105de006403580170202023436982270bde0de438b81570042033c41280a1016a039c7fc80d1070e05544628fd10f9228cc10285150c3a288c67c89f114a21aac3b9855f0b9a013408e8acb02b205fc0e381ed01ee0d240e1815a816b0de408085ef00d61b4c38b8155118a05dc41280cf1fa21f2451980b50a2a03dc30e847f1446262468089f1170623a413c86531136210c420833c81430de40ab80ad01e61d32046c15506f223140108019002e04040ab8227019e028404180f708fe02341bc806b0196081c08e804f28320e5205dc6dd23b102860ab8021104a00641138017019e08340638a9d136a020c07b81310142039c02a804f087a0d94102840c814308340aa8379118a005c08080c7153a033c041813106be03dc01080ad1546248c48c89c1144e08fc00c815702ee20941138355032e05fc0fb91811b9228cc05d8515023a0a740bc8ebf0bda03bc05040c7815a05541bc88c5003201ac0ab8021044e257c49f811d0e22031a06aca17119617bc35580af0ac2060c4b340af8bde33e405740c7879620943e48a3308ea2b2c72980c681771f2405d40cb879611d409391eb07f6041c67640c79fa207ec412840b0592100c1fe80b102be05d205dc16508e902be50b8621022e1d5a050c903018e188a04fc1190cc902368cc920101f500d61fe80348043027c09d801900d6055c0108379044e005c0e7929901d6039c3e6813702fe176c58a8a7b14fa38fc491808d1fce03da04fc021106a023e40d88d3082e06444028803058232ac0314087903620144018a8124c63d62042d0cd0caa1b747eb4029810603da010c01906f206dc09d806b02ae021454f8e25010e008401b80288043006400b810100d60bbc00c806b06f206dc0428a9f1c4a04ec0ab80210053027c0bf4021815a08fc106801906f201ac0438227036e021454e89c1153e389405087c5015e2a8471f89b5002e055c0db8003020204ec06781370042176c047832d10e61dec368802909a2235c102837500e2039a057c7110e2e0f2c0da83fd08061bfa050c0030276371409b4087810a2a8471f801906f2055446281b70006005c080813b00d6055c0bb82272492047414e85ed219e04dc5508e3f153e38942ed85d510e602ec3bd408580320de40db8155027601ac0ab8227002e36b4042811d006e05fc043809f962a04da043c10100d629ec53e8e3f1246021c07b918701061b4438b810e810f01ac6c68fe70e2e021a046d18701061b44919408788fa039a042c20d047e3952041d18701b2100c4d640738bde33e41c78a171e76188c6d982790886018202cc5ef0db64fca00cc0190382399a017c80708220b2c8cf401b8ac2019a00cc01b1036005c080813b06f2055c13880cf00324a949e880f70f9a11fc0bf8311039e039c0ed8331087a3f9c1e689e9232e26d41028c931eb2034406a868d057d006600d881b06f2055c1388017003211dc11f847f01ee00bc515834908463b447448f6520b6462402392630a42200c0578857077a00143da855127f9011e52b84208033040409b811d040e04ec1bc80cf00324f443e681cf03b5006633985ed103600bc4638b5f0e4e09b49718a9d153e2a8c08985290a56289c71289230032039c02386470da21b6404f805901523e2c0bf405981ce2d7c5518923153a24644e089b525c61c9c4638177015a01541978e1921a203c484081f11439011e40d85150a8214f47ac8a57150205fc402831127b100fe86d87f722d5006600c905a80770574993402f903600fc1f7802f02de0f748c4401b82aa006c1bc402f87de236200dd2a5027613ac1388837003600bc44b821302ae000c09b80f7006e11fc0bf87c71be229cc5388a7d139a29844c489230fe21fcc6c68fe7050e0a34073834108ea1cb42b0819c805f006c952813b106e09c400b8157026e03dc386847f153a2a7c4da89c11c4a00ec3e3802e8077000c6f8802f82fe00bc01bc7cd1dea2b5417d814e805f03dc0678131015a00a4102821f01ce015471640298f9a0384185948880374a9409d883709d609c400b820702ae000c09b80f70202047438685ed0ce62a7c2ea8e2500364ac40bf401b826e0474103883702ae03dc3868a9d1232005c080867308fe47dc00d80a90a52352c7f9826d0e22016200dc7cd106e055c07b870d153a270400b8101019e04c4056801b1bda31840cb80d10b3a0a7a010d1f722d5007e04d819f1505006e2f68379106e2314073815702ee015411f80ad11ca0cbc54e8a9b153e2a8c2fb8a27136a270448c85951c4a248c0bc908120e2369450e805d02f60b6443940199d1202341108ee4802f005c1598cfb0032006c80e8f371d0a11c40c486f91cce036c0d988d3203a2c9c69c80dd0f2a1d1418987db07221e8c8ce84588037005c138816d044d005e0418017004204ec0ab80190036)))) (q (q (ReplayFast.packedGroup 6 0xea405e801f137e279c5288a730ff623ac003830f09b212041cb81df122e35a401a85611216082c14281f5128100d646581a3147e29044da8a6500e20abc3fc400782aa000c2f7832f0da6002c0bb8047000e17642ae81370a36013430e401f8032002407380ad065e02fc00b81010bde055c0678cf9071e00d400f4051802e033c00c80bf0012039c0ab8101027602b402a802f081200440e889010da6111c00f89bf13ce294453987fb02ae04ec48080bf0da623ac22380ad0812004445a81d1112e000c2f7832f001605dc02381e522d60c041a79365000e17643be877309a21c447588872800f001c480832f0dca0e144a681df1252073407a822d0735011e0aa80030bde0cbc369800b02ee011c025c3530046012c2ec851904ae013651389708097232c372889f125225a441d814d0fe21304358404782aa000c2f7832f0da6002c0bb85f3144628a451689f113760bac02385d90aba25f428d8136808f232c480832f0dca21c444f8997070a077c494898312d220ec1a5820f10e6093c3b28e410735008e0aa8003120205dc48580670ebe0c2441d85d910e5007e20481550032002407380bf002e04042f780ad065e055c02a800b02ee033c67c861d0a2a006c0f2916b06020d3c0d28413105e011a00dc5ef19f2188430e85f3142e232c0288257004500460aa88cb0bde0cbc369800b120205dc00883a9018602f400d879b0f3a242c4838967009626fc52887fb11d6045c00f86450059012e19785ef02ee33e41c78051006b18740388d490a2a0814682817e805b1b4c3ae8177023a0a741b6804d147e28c45288a2703b9006e19785ef0da6055400883a9017a232c001890102ee269c4d588a9009629944f48a5313761fec475807121020abc105848100362a0a008c8cb0bde0cbc369800b120205dc223804b0f361e74016864500a225644df89e714a21fec4758011006a17cc5118a2d13e226ec175805d0bb215743be86b10996026c1cf405d8dca21c40ef892913060e74115820e80a3232c2f78cf9142e17cc310890b06a6259c0d1402d8bde0cbc369800b12021d740bb811d053a01443fd8e2f00590146369832f0bde01344df8a3114a228742ec9056809b33e405785f31579012e46585ef065e1b4c005890102ee26ac50888a92776074c51f8a531a26271c3fd88eb0be6188401f8645003e35a4372855d034500fe36985ef0c421d740bb811d053a414405d8024805f002400c80bf00d64a941498e85005e05540568157003201ac95280f708f20a4c21d80091d0a02fc06480e7065e015409d8017020217bc0bb80cf0062499c4d6803902d60624739811d03a232e401f89bf20e2012c36c8051136226d4680935512561e6c3ce804c80a3014423c8cb9007e26fc8388e7d1b7a279c7ca832f00e207bc02e879b1216240c4bb897f0332083c18884d680bb1b642f793bb13560bdc28c89cf009b1c941d7404b82ee11e465c803f137e41c4518832f0bde012c4d88d0126aa10643cd879d050e2872025c17708f232e401f89bf20e239f46de8a3113ce3e5419785ef00e20d9c0f7804b0f360184485830f12ee066426b404b82ee269c4d58a65139e019420c8115055e1b9201fc479065e17bc1c789cd142e31742ca8a1900e2106448582af0fde0a2c39488a2806b241c00f402f9036023c4698acf10b60b04017401f929a24a407a828e8027002400c8017103621544fa926314ae021a008c1cd017250bc4858907122e00442e9877a8017031422483a88013005c080800919361252004c0190012002c1a081088017006400b803f0032002c09d9031026202b405f80170202326c03586d3056600242f7815700de288c5148a2d19f200d452f8c791a0227c4712892314a207dc0bf87fb0025002e64d800a802703dc23c808d02aa000c4678177207610fc02588970f3a01346e4840f0026007a025c17700d224b409f8136806b005c080801919360acc0ab806b017e33e452887fb145a248c056903101ee11e43698177032e01e402589ad01a2017c09d816b039a136ca17809680231c540f14009802200d400c83550022002400b8101023a326c05f806b0da601ec0bf82b302ae04ec18881370f8e0282008c019002e004401fc81b007d00460aa8019017e04740e88c9b206203dc467813100d6005c08086d30bde02b40ab82b3053a490c06880cf040604ec03c81f702fe0c44008879b0f3a01743e38099137e294473e8dc911d6069a02ec1550f3a1e6c00188cf0da6028404c89bf14a229cc6e4904f11d60172050c92120a1004635c801114224eec4a484fd01de38fc29f85810452009a01ac825006901ee1a083d90c1900fe42a89f5032e201403d8b550a1a498c01f8d4a801720940054079832e20bc14f406fa062006405f85ef002e033c30e86210a2a02dc037916b21b60694119882f0b220c7c46c406f868a07843fb404d91961ac43f7841e806b0064a098d1100de18d2010c4bb164e217c31a40198042013400c80a11fa22ae45408658803300d400c8227002e033c10680a100aa05dc0ab806b06f2040405680e70e2e1b4c64388c70bde0cbc7fc80791c322a6c7a081d503e2285c35587570a0a026c0cf890f12a203d2050c1cf009900d602680210032089c00b80cf006a02d40e780c708ea02841038162814302d405040c7902a) (q (ReplayFast.packedGroup 6 0x43540178031904a34b42cb8e66805f00cc003402d891620b402480fb1a1d00760088007195e001c06f802506f2007401b8212803b009401b802501ce015400e87cd0202033c056832f06f2055446281eb00d604ec003813723ee04d483d8475005a04441fb802f0a6e0c2c05380b101f2087409980fb0cb6050c111813903b251fa017c0ad06f2055446281b703d601ac00391cb044a02cc0a28d36805b040419780d10232066c29b830b1dda081407b8e03091e22e200ec5ff015a00940f583790f9a00b400e8689021a0d34418916e805b1f340db8155000601fc2be8a57091e01dc07b401d808a1f34035813b026e176c2ff80ad00aa0de401281b702aa000c0f580e7058e00741ff847500ae2a7c712887305fe0ba401694090162208c0a1402d8146001a00ec0d1027604dc2ed80ad065e09240db8155000605dc38b801d1bc203dc54e8a9b153e123c4ca89b51382298462e8e251d3a03940748d9f10e60b5c03a81f1045d00960038025005a00647d0802f010e092c42b87b503620f82017c02d003207ac012806b1f42033c0ed810110360de4068802f07960a8c29b83e325820f9404f402f81ce04ec38b86d323ba04dc67c8a511f7900b601281eb06f201ac09d820d015a3e84067810103b600840064025800e06ec1068fa106f201ac09d800710361f3405286c31cea41ec01280fb07ca014a012c0ad0202008e0678021826a04da00fc00707be32dc06f823d01a500763e685ff000e01dc0f388ad105e01f4180401b800e119c40d8f65054a063c2c8842a8033001c22b849d1d5e443a002cef50376215c002401787be1f3411d814e802707ac009400f8bde1b4c00e400d801e001c22b800d237600ec1ea400f800e100c1fe8c7700c60a6c0a8400d800e115c46c91bb001e0f8c1f387ff06020b44006401386d21c5c1cc8be2802300f4003400b8fd61fb445184430831002665780078022258c733800b003200444b18e670322001c00480bf002e492421582cd1d09004600380170202125400c8021000e005c0808495254a002400c82931d0a001c3378017006226b401c8146800f0064178800680173a241658fd0800f004c00c80bf002e0404003800b00d61b4c126813b0bde055c0bb800901ce033c0018155003603dc198843d003e00441878287004a279c528802309c223ac1d48209039a24a405e80d1005a241c10591e506c900b605f81551196000c3cd8561009a1fe2012c287061e10f419888cb02ee33e44e68a6112d617cc20c820b08f60634541401f8ff608546808a4e8023006400480e702ae006c07b843d02aa000c05f80170202001c005806b0da6093409d8177019e00444f38a5111d6010c0118209003e24b43ce828d037e00d452f813d026d008e0ab80e7038e0f3c0bf8f1901a1007e36988eb087a0cc42f781770752082405e8a0f125a282c0338025037d004619880bf119601ac36985ef02ee33e450b80590be6004423d8a0f007e1aaa00dc019017e05544658003002e0404003800b00d61b4c1268387027617bc0ab800901ce23740678409003e006c4f38a510ff623ac021802f00460c3c27084d9039a01b417280d10506011c1d480bd00a2012c3ce802c80a302fc0aa88cb0006225c3f9804d9e32298c0bf89b51a9100b620480bf02aa232c00185ef02ee012c3cd890f035625a40a6802c8097501c3f94047914a1fcc5318a69144e4f0c15e402f8352055a011c02303ca005c00c800901ce055c09d8007001601ac126801b14a200641a480bf002e040403586d30216043a011c017019e006405f800901ce055c080813b000e002c0358409049a006c5398a510ff61b4c475801f0086011c2f78023017a06a41d4402382aa008c3cd802e808f229419a8333005d010e03590cd007f084414e402f82aa000c36985ef02ee012a012c5190099006e0678101003e02fc36985ef19f2477431080d100360c3c0178357004a0a4480187fa804b0ccc2048155017e1b4c0bb80d50e2a0092017c38f019e352478c817e804b02fc2f78cf90c4217cc530840902aa232c0018177114a0d6c06a896b0e220a0c8a58067106a15843f8401b817e1b4c2f78cf90c42187402c8a61142e007c259834908120554465800302ee006c0f2802f0e3207143fd82790d5a295452d80250282068471289230bb604fc3c784db02fe0efc11c402f8f3a02fc465803505020a2421c8a0f1ced007e05f815500061b4c2f781770876112422389d7169a0504140801f14a21fec0178043112e00d45318a67144e285430e8211007d00d646580348087102405f81551196000c2f7817700861e6c3ce81ab0059010e46589a714ca00d63f9846f0ff100be2f7833506660d641a986211e2e085a00fc409017e232c50b8a6100361d5c3ce871126d21fca005c0210031001e00980190012039c05f8017020217bc056832f02ae015401786d3001604ec4808177019e055400380f7087a11e41d48ab7017a00444df89e7140a29441b5903b04121364475817f122e24341878997124e253c042892d00861c4c07a89af044a472c09b85290a36154a008c43d11961b4c2f78cf9139a285c10a8419050e0a3414586530e2a282a003c1550006006400480e7017e005c08085ef015a0cbc0ab8055005e1b4c005813b120205dc06784090022225c0e888b500a2) (ReplayFast.packedGroup 5 0x32ec54d8aa3029605243cd879d142e1aac329855f12de019a00cc007216e002a00bd0310015003e46286d30e2e1d5c8738de08017001c0dc806b02020bbc00580bf000e478c002800f0316041404a400f8002001441280aa801704040678001015a01ac0038379001619a409d81eb0042005a005c3790202033c0738001015a0cbc035817700aa00140aa88c5001e03dc027848f03d6209400886d30bde1c5c7e88a33040a14549dd861d00e61e6c3ce8a23153634044f8800b11d9003e00080ad00d6039c067810106f20554007813b03d6020c462832f0da617bc38b81351bc22a7454d8a2706be285c2ca85f30c3a09e4013400f904a003a000c001002b20940b4400f9d7a001a000c007002a0dc410c942900d600540178379001e055409d800303d6006438b8de1036e231454d8a6100022a745138007246e02dc236811d0bea01ac080924912f5006600a800706e208641ea8e4a801f0054017837903d6001c1b88221043248dc05b83d70682119c0358f6508da1b4407d80cf0202006c2f7800f0032288c9248620802b001c00a80df003f001c8f1818b1a2e166c65b84a911e6172c00287551cfe108200ac06b000a05fc09d81eb06f200540018155003e1c5c6f0801d953e389400e401f86f205544628003036e00140bf813b0106076c0008a6114e600760488136802b07ac0738005004a005c00a8379118e0a7408e881b03d601ac0038457093a02041a48ed111b200ac0a086d11d1620d40be81011e8208c200bc005001a00567d080cf03b50016003801d000a074410381af003d00160038caf000e001441287d721aa0c8c0184011805a001a002c007000a0de48f181050316345c2cd8a56800b00740038015000a055400b80ad0022039c657832f118a047408085ed019e23740bb813b00d60a740f58dad1d222a7454d8f4101e203bc1af89cd0b2a1b4c36e86df078200a200bc00502aa0054080801d023a04ec00382db018232bc0718e9100d5001600a8101019e04ec003805b103601ac3e68005015a04dc12581350019005646e801d000e13247d0800302aa06dc00b8011015a039c02a832f0066002408e87270bea231409b88dd027601ac0f5808b1b5a176c00a85d5153a2a7c55080ed138224647128e3f10e63f2c16c80888067237400e8fa102aa04dc00b801100aa02b43e681ff036e000c09d800700120ffc0f3806b03d6015c4d685db153a2a7c04e89c11c4a03dc10d809310e604bc11282ff07ee035c1618276802f1f347d0801d0492001c1ef81c9002e0b6c05483bb0a1e064c022812b0a0e04a431f402f800e119c0c5401d800e007419188250fae))) (q (q (ReplayFast.packedGroup 3 0x10453a8a2712b6281c8ee81210aae0f2c685400b800a09a40034001800e32bc005846d000e002c2338001000a1324056817f00d604040098379001e19a440d8f65027607ac3688011001a03ec95b80f7199608843e285150a3e436c0c38835026e31cc2ed867d07d62a74550848d032a289c5038e3f0c3e3a5470a877d02e62bda008c0070016003c009866902760de4080806b0002008c056400f8016004c1bc806b000a05fc00080ad0006055400b80f7001e004409d81eb003a3a82009c00708ce258c017400f820217bc03586d3002e13ac07b8155000a05fc00080ad02ee033c1bc8717003204ec0f58013001e) (ReplayFast.packedGroup 2 0x5540db81370cfa024453a8a7314f6289c5308e3f0fe21fcc2ad828d050e003c23a83cb23d613ec29b81a50cda1454388862301760c52007c6d31f75003600a8001000e32bc06f801f03a10026000810101ce0344061800502fe0f4400a813b040e0de4004806b0eb200940018155023204dc3e385db0122)) (q (ReplayFast.packedGroup 1 0x81c1a0818106e1000e00381b9000204040738015027600140bf8899112e222c44a8007001a083410383790012096c07f80f7001601ac0f580250006) (ReplayFast.packedGroup 0 0x154800700020054001802f041a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223028 : (runProg 6 (evenMask 217) (s2223028,get4 s2223028 0) p2223028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1332 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1340 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1342 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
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
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h60 h62 h100 h114 h115 h122 h123 h125 h128
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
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
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have good : Claims4 f s2223028 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2742,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z835 65),Z3651,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1423,Z4101,Z1423,Z1423⟩,(R u121 Z2096 121)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z2907 u128 128),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1004,Z3835,Z1004,Z1004⟩,Z1539,Z2238⟩,⟨⟨Z512,Z3284,Z512,Z512⟩,⟨Z1164,Z3950,Z1164,Z1164⟩,(R u1 Z1650 1),Z2372⟩,⟨⟨(R u70 Z664 70),Z3491,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1319 u122 122),Z4027,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u6 Z1918 6),Z2463⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2787,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u114 Z889 114),Z3689,(R u114 Z889 114),(R u114 Z889 114)⟩,⟨Z1455,(R Z4121 u62 62),Z1455,Z1455⟩,Z2140⟩,⟨⟨Z391,(R u57 Z2925 57),Z391,Z391⟩,⟨Z1045,Z3885,Z1045,Z1045⟩,Z1563,(R Z2275 u100 100)⟩,⟨⟨Z551,Z3337,Z551,Z551⟩,⟨Z1204,Z3971,Z1204,Z1204⟩,(R u114 Z1725 114),Z2390⟩,⟨⟨(R u7 Z700 7),Z3528,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1346,(R Z4045 u60 60),Z1346,Z1346⟩,Z1952,(R u114 Z2579 114)⟩⟩,⟨⟨⟨Z161,Z2820,Z161,Z161⟩,⟨(R u115 Z937 115),Z3738,(R u115 Z937 115),(R u115 Z937 115)⟩,⟨Z1484,Z4143,Z1484,Z1484⟩,(R Z2168 u122 122)⟩,⟨⟨Z434,(R (R Z3102 u122 122) u123 123),Z434,Z434⟩,⟨(R u70 Z1091 70),Z3910,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1583,Z2313⟩,⟨⟨Z580,Z3408,Z580,Z580⟩,⟨(R u121 Z1246 121),Z3988,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1802,Z2415⟩,⟨⟨Z745,Z3575,Z745,Z745⟩,⟨Z1376,Z4063,Z1376,Z1376⟩,(R u71 Z1997 71),(R (R u115 Z2645 115) u123 123)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u115 Z2850 115),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z975,Z3803,Z975,Z975⟩,Z1517,Z2211⟩,⟨⟨Z472,Z3231,Z472,Z472⟩,⟨(R u7 Z1127 7),Z3930,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1613,(R Z2353 u62 62)⟩,⟨⟨Z622,Z3439,Z622,Z622⟩,⟨Z1286,(R Z4009 u60 60),Z1286,Z1286⟩,Z1869,Z2438⟩,⟨⟨Z787,Z3611,Z787,Z787⟩,⟨Z1407,Z4081,Z1407,Z1407⟩,Z2039,Z2703⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z2752 u113 113) u125 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z847,Z3656,Z847,Z847⟩,⟨Z1428,(R Z4105 u100 100),Z1428,Z1428⟩,(R u121 Z2104 121)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z2911 u128 128),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1017,Z3841,Z1017,Z1017⟩,Z1544,Z2253⟩,⟨⟨Z521,Z3320,Z521,Z521⟩,⟨Z1172,Z3954,Z1172,Z1172⟩,(R u65 Z1673 65),Z2378⟩,⟨⟨(R u70 Z673 70),Z3501,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1325,Z4031,Z1325,Z1325⟩,(R u6 Z1924 6),Z2470⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u114 Z2792 114),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z900,Z3712,Z900,Z900⟩,⟨Z1462,Z4127,Z1462,Z1462⟩,Z2145⟩,⟨⟨(R u65 Z403 65),(R u57 Z2929 57),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R Z1054 u69 69),Z3897,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1567,Z2291⟩,⟨⟨Z555,Z3372,Z555,Z555⟩,⟨Z1213,(R Z3975 u62 62),Z1213,Z1213⟩,Z1746,Z2395⟩,⟨⟨(R u71 Z714 71),Z3542,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1353,Z4049,Z1353,Z1353⟩,(R u7 Z1968 7),(R (R u114 (R Z2588 u113 113) 114) u122 122)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2836,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z951,Z3754,Z951,Z951⟩,⟨Z1493,Z4158,Z1493,Z1493⟩,Z2183⟩,⟨⟨Z443,(R u57 Z3118 57),Z443,Z443⟩,⟨(R u70 Z1099 70),Z3914,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1587,(R Z2325 u125 125)⟩,⟨⟨Z596,Z3420,Z596,Z596⟩,⟨(R u121 Z1255 121),(R Z3992 u100 100),(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1806,Z2420⟩,⟨⟨Z752,Z3583,Z752,Z752⟩,⟨Z1381,Z4067,Z1381,Z1381⟩,(R u71 Z2003 71),(R u115 (R u114 Z2674 114) 115)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2863,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z979,Z3809,Z979,Z979⟩,Z1522,(R Z2220 u123 123)⟩,⟨⟨Z480,Z3235,Z480,Z480⟩,⟨(R u71 Z1139 71),(R Z3934 u60 60),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1621,Z2358⟩,⟨⟨(R Z631 u69 69),Z3446,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1293,Z4013,Z1293,Z1293⟩,Z1884,Z2448⟩,⟨⟨(R u1 Z798 1),Z3616,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1411,(R Z4087 u60 60),Z1411,Z1411⟩,(R Z2060 u100 100),Z2710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z2779 u50 50) u62 62),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z870 u50 50),Z3671,(R Z870 u50 50),(R Z870 u50 50)⟩,⟨Z1442,(R (R Z4111 u62 62) u100 100),Z1442,Z1442⟩,Z2112⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u57 Z2917 57),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1027 u5 5),Z3866,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1549,Z2261⟩,⟨⟨Z527,Z3324,Z527,Z527⟩,⟨Z1181,Z3958,Z1181,Z1181⟩,(R u65 Z1684 65),Z2382⟩,⟨⟨(R u70 Z679 70),Z3509,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1334,Z4035,Z1334,Z1334⟩,(R u70 Z1940 70),Z2483⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u114 Z2797 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z924 u51 51),Z3718,(R Z924 u51 51),(R Z924 u51 51)⟩,⟨(R Z1476 u125 125),Z4131,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2152⟩,⟨⟨(R u65 Z411 65),(R u57 Z3011 57),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1067 6),Z3902,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1572,Z2301⟩,⟨⟨Z565,Z3378,Z565,Z565⟩,⟨(R u57 Z1223 57),Z3980,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1769 u51 51),Z2401⟩,⟨⟨(R u71 Z723 71),Z3563,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1362,Z4053,Z1362,Z1362⟩,(R u7 Z1976 7),(R (R u114 Z2593 114) u122 122)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2840,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z956,Z3759,Z956,Z956⟩,⟨Z1508,(R Z4162 u60 60),Z1508,Z1508⟩,Z2194⟩,⟨⟨Z454,Z3204,Z454,Z454⟩,⟨Z1105,Z3918,Z1105,Z1105⟩,Z1601,Z2329⟩,⟨⟨(R Z606 u5 5),Z3427,(R Z606 u5 5),(R Z606 u5 5)⟩,⟨(R u121 Z1261 121),Z3996,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1820,Z2425⟩,⟨⟨Z761,Z3594,Z761,Z761⟩,⟨Z1389,Z4073,Z1389,Z1389⟩,Z2017,(R u115 Z2680 115)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z2882,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z984,Z3826,Z984,Z984⟩,Z1528,Z2224⟩,⟨⟨Z493,(R (R (R Z3258 u123 123) u125 125) u128 128),Z493,Z493⟩,⟨(R u71 Z1148 71),Z3938,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1635 u128 128),Z2362⟩,⟨⟨(R u6 Z641 6),Z3467,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1297,Z4017,Z1297,Z1297⟩,Z1892,Z2455⟩,⟨⟨(R u1 Z808 1),Z3620,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1415,Z4091,Z1415,Z1415⟩,(R u57 Z2072 57),Z2721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2783,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u114 Z880 114),Z3683,(R u114 Z880 114),(R u114 Z880 114)⟩,⟨Z1450,Z4115,Z1450,Z1450⟩,Z2135⟩,⟨⟨(R u1 Z373 1),(R u57 Z2921 57),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1037,Z3881,Z1037,Z1037⟩,Z1555,(R Z2270 u100 100)⟩,⟨⟨Z534,Z3328,Z534,Z534⟩,⟨Z1194,Z3962,Z1194,Z1194⟩,Z1698,Z2386⟩,⟨⟨(R u7 Z691 7),Z3515,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1342,Z4039,Z1342,Z1342⟩,(R u70 Z1947 70),(R Z2487 u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2809,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z929,Z3724,Z929,Z929⟩,⟨(R Z1480 u125 125),(R Z4137 u60 60),(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2161⟩,⟨⟨Z424,Z3098,Z424,Z424⟩,⟨(R u6 Z1076 6),Z3906,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1578,Z2306⟩,⟨⟨Z576,Z3385,Z576,Z576⟩,⟨(R u57 Z1231 57),Z3984,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u115 Z1789 115),Z2411⟩,⟨⟨(R u71 Z730 71),Z3569,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1372 u123 123),Z4059,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u71 Z1988 71),(R u115 Z2639 115)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u115 Z2845 115),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z968,Z3763,Z968,Z968⟩,⟨Z1512,(R Z4166 u60 60),Z1512,Z1512⟩,Z2200⟩,⟨⟨Z463,(R (R Z3209 u122 122) u125 125),Z463,Z463⟩,⟨(R u7 Z1118 7),Z3922,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1609,Z2334⟩,⟨⟨Z612,Z3433,Z612,Z612⟩,⟨Z1275,Z4000,Z1275,Z1275⟩,Z1825,Z2433⟩,⟨⟨Z777,Z3602,Z777,Z777⟩,⟨Z1403,Z4077,Z1403,Z1403⟩,Z2025,(R u114 Z2688 114)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z2889,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1000,Z3830,Z1000,Z1000⟩,Z1535,Z2230⟩,⟨⟨Z504,(R (R Z3263 u123 123) u125 125),Z504,Z504⟩,⟨(R u71 Z1155 71),Z3945,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1639 u128 128),Z2367⟩,⟨⟨(R u6 Z650 6),Z3472,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1306,Z4021,Z1306,Z1306⟩,(R Z1902 u69 69),Z2459⟩,⟨⟨(R u65 Z824 65),Z3641,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1419,Z4097,Z1419,Z1419⟩,(R u57 Z2080 57),Z2725⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z2747 u113 113) u125 125),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z840 u113 113),Z3652,(R Z840 u113 113),(R Z840 u113 113)⟩,⟨Z1424,(R Z4102 u100 100),Z1424,Z1424⟩,(R u121 Z2098 121)⟩,⟨⟨Z315,Z2908,Z315,Z315⟩,⟨Z1008,Z3837,Z1008,Z1008⟩,Z1540,Z2241⟩,⟨⟨Z513,Z3317,Z513,Z513⟩,⟨Z1167,Z3951,Z1167,Z1167⟩,(R u1 Z1656 1),Z2374⟩,⟨⟨(R u70 Z667 70),Z3495,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1320 u122 122),Z4028,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u6 Z1920 6),Z2465⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2788,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z892,Z3707,Z892,Z892⟩,⟨Z1457,Z4122,Z1457,Z1457⟩,Z2141⟩,⟨⟨(R u65 Z396 65),(R u57 Z2926 57),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1048,Z3886,Z1048,Z1048⟩,Z1564,Z2276⟩,⟨⟨Z552,Z3339,Z552,Z552⟩,⟨Z1207,Z3972,Z1207,Z1207⟩,(R u114 Z1727 114),Z2392⟩,⟨⟨(R u7 Z701 7),Z3530,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1347,(R Z4046 u62 62),Z1347,Z1347⟩,Z1958,(R u114 Z2580 114)⟩⟩,⟨⟨⟨Z162,Z2821,Z162,Z162⟩,⟨(R u115 Z939 115),Z3739,(R u115 Z939 115),(R u115 Z939 115)⟩,⟨Z1486,(R Z4144 u60 60),Z1486,Z1486⟩,(R Z2169 u122 122)⟩,⟨⟨Z437,(R (R Z3104 u122 122) u128 128),Z437,Z437⟩,⟨(R u70 Z1093 70),Z3911,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1584,Z2315⟩,⟨⟨Z584,Z3412,Z584,Z584⟩,⟨(R u121 Z1249 121),Z3989,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1803,Z2416⟩,⟨⟨Z746,Z3577,Z746,Z746⟩,⟨Z1377,Z4064,Z1377,Z1377⟩,(R u71 Z1999 71),(R (R u115 (R Z2646 u113 113) 115) u123 123)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2856,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z976,Z3805,Z976,Z976⟩,Z1518,Z2214⟩,⟨⟨Z474,Z3232,Z474,Z474⟩,⟨(R u7 Z1129 7),Z3931,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1614,(R Z2354 u62 62)⟩,⟨⟨Z625,Z3441,Z625,Z625⟩,⟨Z1290,(R Z4010 u60 60),Z1290,Z1290⟩,(R Z1875 u5 5),Z2439⟩,⟨⟨Z789,Z3613,Z789,Z789⟩,⟨Z1408,Z4082,Z1408,Z1408⟩,Z2045,Z2704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2753,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z850,Z3658,Z850,Z850⟩,⟨Z1431,(R Z4108 u100 100),Z1431,Z1431⟩,(R u121 Z2106 121)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u57 Z2914 57),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1019,Z3854,Z1019,Z1019⟩,Z1545,Z2255⟩,⟨⟨Z522,Z3321,Z522,Z522⟩,⟨Z1174,(R Z3955 u100 100),Z1174,Z1174⟩,(R u65 Z1675 65),Z2379⟩,⟨⟨(R u70 Z674 70),Z3503,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1328,Z4032,Z1328,Z1328⟩,(R u6 Z1925 6),Z2472⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2793,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z903,Z3713,Z903,Z903⟩,⟨Z1465,Z4128,Z1465,Z1465⟩,Z2147⟩,⟨⟨(R u65 Z405 65),(R u121 Z2944 121),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1055 u69 69),Z3899,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1569,Z2297⟩,⟨⟨Z562,Z3373,Z562,Z562⟩,⟨Z1215,(R Z3976 u62 62),Z1215,Z1215⟩,Z1748,Z2396⟩,⟨⟨(R u71 Z717 71),Z3543,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1354,Z4050,Z1354,Z1354⟩,(R u7 Z1971 7),(R (R u114 (R Z2589 u113 113) 114) u122 122)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u115 Z2837 115),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z952,Z3756,Z952,Z952⟩,⟨(R Z1505 u62 62),(R Z4159 u60 60),(R Z1505 u62 62),(R Z1505 u62 62)⟩,Z2191⟩,⟨⟨Z450,(R u57 Z3122 57),Z450,Z450⟩,⟨(R u70 Z1100 70),(R Z3915 u100 100),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1590,(R Z2326 u125 125)⟩,⟨⟨Z599,Z3422,Z599,Z599⟩,⟨(R u121 Z1257 121),Z3993,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1809,Z2421⟩,⟨⟨Z755,Z3589,Z755,Z755⟩,⟨Z1383,Z4068,Z1383,Z1383⟩,(R u71 Z2004 71),(R u115 (R u114 Z2675 114) 115)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2866,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z981,Z3810,Z981,Z981⟩,Z1523,(R Z2221 u123 123)⟩,⟨⟨Z481,Z3236,Z481,Z481⟩,⟨(R u71 Z1142 71),(R Z3935 u62 62),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1624,Z2359⟩,⟨⟨Z633,Z3452,Z633,Z633⟩,⟨Z1294,Z4014,Z1294,Z1294⟩,Z1886,Z2449⟩,⟨⟨(R u1 Z802 1),Z3617,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1412,(R Z4088 u62 62),Z1412,Z1412⟩,Z2064,Z2712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u114 Z2780 114),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z873,Z3674,Z873,Z873⟩,⟨Z1444,(R Z4112 u100 100),Z1444,Z1444⟩,Z2117⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u57 Z2918 57),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1032,Z3868,Z1032,Z1032⟩,Z1550,Z2262⟩,⟨⟨Z528,Z3325,Z528,Z528⟩,⟨Z1184,Z3959,Z1184,Z1184⟩,(R Z1687 u113 113),Z2383⟩,⟨⟨Z682,Z3510,Z682,Z682⟩,⟨Z1336,(R Z4036 u100 100),Z1336,Z1336⟩,(R u70 Z1941 70),(R Z2484 u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2803,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z925,Z3719,Z925,Z925⟩,⟨(R Z1477 u125 125),Z4132,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2154⟩,⟨⟨(R u65 Z412 65),(R u57 Z3012 57),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1069 6),Z3903,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1573,Z2302⟩,⟨⟨Z569,Z3380,Z569,Z569⟩,⟨(R u57 Z1225 57),Z3981,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1772 u51 51),Z2404⟩,⟨⟨(R u71 Z726 71),Z3564,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1365,Z4054,Z1365,Z1365⟩,(R u7 Z1977 7),(R u115 Z2626 115)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2841,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z958,Z3760,Z958,Z958⟩,⟨Z1509,(R Z4163 u62 62),Z1509,Z1509⟩,Z2195⟩,⟨⟨Z457,(R (R (R Z3205 u122 122) u125 125) u128 128),Z457,Z457⟩,⟨Z1110,Z3919,Z1110,Z1110⟩,Z1603,Z2330⟩,⟨⟨Z607,Z3428,Z607,Z607⟩,⟨Z1263,Z3997,Z1263,Z1263⟩,Z1821,Z2427⟩,⟨⟨Z763,Z3595,Z763,Z763⟩,⟨Z1392,(R Z4074 u60 60),Z1392,Z1392⟩,Z2019,(R u115 Z2682 115)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z2883,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z988,Z3827,Z988,Z988⟩,Z1532,Z2225⟩,⟨⟨Z495,(R (R (R Z3259 u123 123) u125 125) u128 128),Z495,Z495⟩,⟨(R u71 Z1150 71),Z3940,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1636 u128 128),Z2363⟩,⟨⟨(R u6 Z644 6),Z3469,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1298,Z4018,Z1298,Z1298⟩,Z1895,Z2456⟩,⟨⟨(R u1 Z811 1),Z3632,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1416,Z4092,Z1416,Z1416⟩,(R u57 Z2074 57),Z2722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u114 Z2784 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z882,Z3684,Z882,Z882⟩,⟨Z1451,Z4118,Z1451,Z1451⟩,Z2137⟩,⟨⟨(R u1 Z379 1),(R u57 Z2922 57),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1039,Z3882,Z1039,Z1039⟩,Z1560,(R Z2271 u100 100)⟩,⟨⟨Z537,Z3331,Z537,Z537⟩,⟨Z1196,Z3963,Z1196,Z1196⟩,Z1704,Z2387⟩,⟨⟨(R u7 Z694 7),Z3517,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1343,Z4040,Z1343,Z1343⟩,(R u70 Z1949 70),(R u57 Z2505 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2810,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u115 Z931 115),Z3733,(R u115 Z931 115),(R u115 Z931 115)⟩,⟨Z1481,(R Z4138 u62 62),Z1481,Z1481⟩,(R Z2164 u122 122)⟩,⟨⟨Z425,(R (R (R Z3099 u122 122) u123 123) u128 128),Z425,Z425⟩,⟨(R u6 Z1077 6),Z3907,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1579,Z2307⟩,⟨⟨Z577,Z3386,Z577,Z577⟩,⟨(R u57 Z1232 57),Z3985,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z1794 u100 100),Z2412⟩,⟨⟨(R u71 Z732 71),Z3570,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1373 u123 123),(R Z4060 u60 60),(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z1991 71),(R (R u115 (R Z2641 u113 113) 115) u123 123)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2846,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z972,Z3764,Z972,Z972⟩,⟨Z1513,(R Z4167 u62 62),Z1513,Z1513⟩,Z2201⟩,⟨⟨Z466,(R (R Z3210 u122 122) u128 128),Z466,Z466⟩,⟨(R u7 Z1120 7),Z3923,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1610,Z2336⟩,⟨⟨Z613,Z3434,Z613,Z613⟩,⟨Z1277,Z4006,Z1277,Z1277⟩,Z1852,Z2434⟩,⟨⟨Z781,Z3603,Z781,Z781⟩,⟨Z1404,(R Z4078 u100 100),Z1404,Z1404⟩,Z2028,Z2691⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2891,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1001,Z3831,Z1001,Z1001⟩,Z1536,Z2232⟩,⟨⟨Z506,Z3272,Z506,Z506⟩,⟨(R u71 Z1156 71),Z3947,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1640,Z2368⟩,⟨⟨(R u6 Z653 6),Z3481,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1312,Z4022,Z1312,Z1312⟩,Z1905,Z2460⟩,⟨⟨(R u65 Z826 65),Z3642,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1420,Z4098,Z1420,Z1420⟩,(R u57 Z2081 57),Z2729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z2748 u113 113) u125 125),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z845,Z3653,Z845,Z845⟩,⟨Z1426,(R Z4103 u100 100),Z1426,Z1426⟩,(R u121 Z2100 121)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z2909 u128 128),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1011,Z3839,Z1011,Z1011⟩,Z1541,Z2250⟩,⟨⟨Z516,Z3318,Z516,Z516⟩,⟨Z1168,Z3952,Z1168,Z1168⟩,(R u1 Z1659 1),Z2376⟩,⟨⟨(R u70 Z668 70),Z3498,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1321 u122 122),(R Z4029 u60 60),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1921 6),Z2466⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u114 Z2790 114),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z898,Z3708,Z898,Z898⟩,⟨Z1459,Z4123,Z1459,Z1459⟩,Z2143⟩,⟨⟨(R u65 Z399 65),(R u57 Z2927 57),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1051 u69 69),Z3895,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1565,Z2280⟩,⟨⟨Z553,Z3341,Z553,Z553⟩,⟨Z1210,(R Z3973 u60 60),Z1210,Z1210⟩,(R u114 Z1736 114),Z2393⟩,⟨⟨(R u7 Z703 7),Z3531,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1348,Z4047,Z1348,Z1348⟩,(R u7 Z1965 7),(R u114 Z2583 114)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R u115 Z2833 115),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u115 Z942 115),Z3741,(R u115 Z942 115),(R u115 Z942 115)⟩,⟨Z1487,(R Z4145 u62 62),Z1487,Z1487⟩,Z2170⟩,⟨⟨Z440,(R u57 Z3116 57),Z440,Z440⟩,⟨(R u70 Z1095 70),Z3912,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1585,Z2320⟩,⟨⟨Z587,Z3415,Z587,Z587⟩,⟨(R u121 Z1251 121),Z3990,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1804,Z2418⟩,⟨⟨Z749,Z3578,Z749,Z749⟩,⟨Z1378,(R Z4065 u100 100),Z1378,Z1378⟩,(R u71 Z2000 71),Z2647⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2859,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z977,Z3806,Z977,Z977⟩,Z1519,(R Z2217 u123 123)⟩,⟨⟨Z477,Z3233,Z477,Z477⟩,⟨(R u7 Z1130 7),Z3932,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1615,Z2356⟩,⟨⟨(R Z627 u69 69),Z3443,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1291,(R Z4011 u62 62),Z1291,Z1291⟩,Z1881,Z2444⟩,⟨⟨Z792,Z3614,Z792,Z792⟩,⟨Z1409,Z4085,Z1409,Z1409⟩,Z2051,Z2706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2756,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z856,Z3660,Z856,Z856⟩,⟨Z1434,(R Z4109 u100 100),Z1434,Z1434⟩,(R u121 Z2107 121)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u57 Z2915 57),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1022,Z3856,Z1022,Z1022⟩,Z1546,Z2256⟩,⟨⟨Z524,Z3322,Z524,Z524⟩,⟨Z1176,(R Z3956 u100 100),Z1176,Z1176⟩,(R u65 Z1679 65),Z2380⟩,⟨⟨(R u70 Z676 70),Z3505,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1330,Z4033,Z1330,Z1330⟩,Z1926,Z2474⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2794,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z909,Z3715,Z909,Z909⟩,⟨Z1466,(R Z4129 u60 60),Z1466,Z1466⟩,Z2148⟩,⟨⟨(R u65 Z408 65),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1057,Z3900,Z1057,Z1057⟩,Z1570,Z2299⟩,⟨⟨Z563,Z3375,Z563,Z563⟩,⟨Z1216,Z3977,Z1216,Z1216⟩,Z1751,Z2398⟩,⟨⟨(R u71 Z720 71),Z3545,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1356,(R Z4051 u100 100),Z1356,Z1356⟩,(R u7 Z1973 7),(R (R u114 (R Z2591 u113 113) 114) u122 122)⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u115 Z2838 115),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z954,Z3757,Z954,Z954⟩,⟨(R Z1506 u62 62),(R Z4160 u62 62),(R Z1506 u62 62),(R Z1506 u62 62)⟩,Z2192⟩,⟨⟨Z451,(R u57 Z3123 57),Z451,Z451⟩,⟨(R u70 Z1102 70),(R Z3916 u100 100),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1595,(R Z2327 u125 125)⟩,⟨⟨(R Z601 u5 5),Z3424,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u121 Z1258 121),Z3994,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1811,Z2422⟩,⟨⟨Z758,Z3591,Z758,Z758⟩,⟨Z1386,Z4069,Z1386,Z1386⟩,Z2011,(R u115 (R u114 Z2677 114) 115)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2880,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z982,Z3817,Z982,Z982⟩,Z1525,(R Z2222 u123 123)⟩,⟨⟨Z484,Z3237,Z484,Z484⟩,⟨(R u71 Z1144 71),(R Z3936 u62 62),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1625,Z2360⟩,⟨⟨(R u6 Z635 6),Z3458,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1295,Z4015,Z1295,Z1295⟩,Z1889,Z2450⟩,⟨⟨(R u1 Z804 1),Z3618,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1413,Z4089,Z1413,Z1413⟩,(R u57 Z2067 57),Z2713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2781,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u114 Z875 114),Z3675,(R u114 Z875 114),(R u114 Z875 114)⟩,⟨Z1445,Z4113,Z1445,Z1445⟩,Z2124⟩,⟨⟨Z368,(R u57 Z2919 57),Z368,Z368⟩,⟨Z1034,Z3875,Z1034,Z1034⟩,Z1552,Z2265⟩,⟨⟨Z529,Z3326,Z529,Z529⟩,⟨Z1187,Z3960,Z1187,Z1187⟩,Z1693,Z2384⟩,⟨⟨Z686,Z3512,Z686,Z686⟩,⟨Z1339,Z4037,Z1339,Z1339⟩,(R u70 Z1944 70),(R Z2485 u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2806,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z926,Z3721,Z926,Z926⟩,⟨(R Z1478 u125 125),Z4135,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2156⟩,⟨⟨Z417,(R u57 Z3015 57),Z417,Z417⟩,⟨(R u6 Z1071 6),Z3904,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1575,Z2303⟩,⟨⟨Z574,Z3382,Z574,Z574⟩,⟨(R u57 Z1226 57),Z3982,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u115 Z1784 115),Z2409⟩,⟨⟨(R u71 Z727 71),Z3566,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R Z1370 u123 123),Z4055,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u7 Z1978 7),(R u115 Z2627 115)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u115 Z2843 115),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z964,Z3761,Z964,Z964⟩,⟨Z1510,Z4164,Z1510,Z1510⟩,Z2196⟩,⟨⟨Z459,(R (R (R Z3206 u122 122) u125 125) u128 128),Z459,Z459⟩,⟨(R u7 Z1113 7),Z3920,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1607,Z2331⟩,⟨⟨Z609,Z3430,Z609,Z609⟩,⟨Z1269,Z3998,Z1269,Z1269⟩,Z1823,Z2430⟩,⟨⟨Z768,Z3596,Z768,Z768⟩,⟨(R Z1400 u60 60),(R Z4075 u62 62),(R Z1400 u60 60),(R Z1400 u60 60)⟩,Z2022,(R u114 Z2684 114)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z2884,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z998,Z3828,Z998,Z998⟩,Z1533,Z2227⟩,⟨⟨Z496,(R (R (R Z3260 u123 123) u125 125) u128 128),Z496,Z496⟩,⟨(R u71 Z1152 71),Z3942,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1637 u128 128),Z2365⟩,⟨⟨(R u6 Z647 6),Z3470,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1300,Z4019,Z1300,Z1300⟩,(R Z1900 u69 69),Z2457⟩,⟨⟨Z814,Z3633,Z814,Z814⟩,⟨Z1417,Z4093,Z1417,Z1417⟩,(R u57 Z2076 57),Z2723⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u114 Z2785 114),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u114 Z884 114),Z3686,(R u114 Z884 114),(R u114 Z884 114)⟩,⟨Z1453,Z4119,Z1453,Z1453⟩,Z2138⟩,⟨⟨(R u1 Z382 1),(R u57 Z2923 57),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1041,Z3883,Z1041,Z1041⟩,Z1561,(R Z2273 u100 100)⟩,⟨⟨Z549,Z3333,Z549,Z549⟩,⟨Z1198,Z3964,Z1198,Z1198⟩,(R Z1716 u50 50),Z2388⟩,⟨⟨(R u7 Z695 7),Z3519,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1344,Z4043,Z1344,Z1344⟩,(R u70 Z1950 70),(R u57 Z2506 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2814,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u115 Z933 115),Z3735,(R u115 Z933 115),(R u115 Z933 115)⟩,⟨Z1482,Z4139,Z1482,Z1482⟩,(R Z2166 u122 122)⟩,⟨⟨Z431,(R (R (R Z3100 u122 122) u123 123) u128 128),Z431,Z431⟩,⟨Z1079,Z3908,Z1079,Z1079⟩,Z1581,Z2309⟩,⟨⟨Z578,Z3388,Z578,Z578⟩,⟨(R u57 Z1234 57),Z3986,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1800,Z2413⟩,⟨⟨Z735,Z3572,Z735,Z735⟩,⟨(R Z1374 u123 123),(R Z4061 u62 62),(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u71 Z1993 71),(R (R u115 (R Z2642 u113 113) 115) u123 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2847,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z973,Z3774,Z973,Z973⟩,Z1514,Z2205⟩,⟨⟨Z468,Z3211,Z468,Z468⟩,⟨(R u7 Z1122 7),Z3924,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1611,Z2340⟩,⟨⟨Z616,Z3436,Z616,Z616⟩,⟨Z1280,Z4007,Z1280,Z1280⟩,Z1860,Z2435⟩,⟨⟨Z784,Z3606,Z784,Z784⟩,⟨Z1405,Z4079,Z1405,Z1405⟩,Z2034,Z2700⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2898,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1002,Z3832,Z1002,Z1002⟩,Z1537,Z2234⟩,⟨⟨Z507,Z3273,Z507,Z507⟩,⟨Z1158,Z3948,Z1158,Z1158⟩,(R u1 Z1644 1),Z2369⟩,⟨⟨Z656,Z3486,Z656,Z656⟩,⟨(R Z1317 u122 122),Z4023,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u6 Z1909 6),Z2461⟩,⟨⟨(R u65 Z830 65),Z3644,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1421,(R Z4099 u60 60),Z1421,Z1421⟩,(R u57 Z2083 57),Z2730⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z2751 u113 113) u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z846,Z3654,Z846,Z846⟩,⟨Z1427,(R Z4104 u100 100),Z1427,Z1427⟩,(R u121 Z2102 121)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z2910 u128 128),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1013,Z3840,Z1013,Z1013⟩,Z1543,Z2252⟩,⟨⟨Z519,Z3319,Z519,Z519⟩,⟨Z1170,Z3953,Z1170,Z1170⟩,(R u65 Z1670 65),Z2377⟩,⟨⟨(R u70 Z670 70),Z3500,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1322,(R Z4030 u62 62),Z1322,Z1322⟩,(R u6 Z1923 6),Z2468⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u114 Z2791 114),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z899,Z3710,Z899,Z899⟩,⟨Z1460,Z4124,Z1460,Z1460⟩,Z2144⟩,⟨⟨(R u65 Z402 65),(R u57 Z2928 57),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1053 u69 69),Z3896,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1566,Z2285⟩,⟨⟨Z554,Z3353,Z554,Z554⟩,⟨Z1212,(R Z3974 u60 60),Z1212,Z1212⟩,(R Z1741 u100 100),Z2394⟩,⟨⟨Z709,Z3534,Z709,Z709⟩,⟨Z1350,Z4048,Z1350,Z1350⟩,(R u7 Z1967 7),(R u114 Z2586 114)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z2835,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z945,Z3749,Z945,Z945⟩,⟨Z1492,Z4146,Z1492,Z1492⟩,Z2179⟩,⟨⟨Z442,(R u57 Z3117 57),Z442,Z442⟩,⟨(R u70 Z1097 70),Z3913,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1586,(R Z2323 u125 125)⟩,⟨⟨Z590,Z3417,Z590,Z590⟩,⟨(R u121 Z1252 121),(R Z3991 u100 100),(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1805,Z2419⟩,⟨⟨Z751,Z3579,Z751,Z751⟩,⟨Z1380,Z4066,Z1380,Z1380⟩,(R u71 Z2002 71),Z2666⟩⟩,⟨⟨⟨(R u7 Z292 7),Z2861,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z978,Z3808,Z978,Z978⟩,Z1520,(R Z2219 u123 123)⟩,⟨⟨Z478,Z3234,Z478,Z478⟩,⟨Z1132,(R Z3933 u60 60),Z1132,Z1132⟩,Z1618,Z2357⟩,⟨⟨(R Z628 u69 69),Z3445,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1292,(R Z4012 u62 62),Z1292,Z1292⟩,Z1883,Z2445⟩,⟨⟨(R u1 Z795 1),Z3615,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1410,Z4086,Z1410,Z1410⟩,(R Z2059 u100 100),Z2707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2757,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z868 u50 50),Z3663,(R Z868 u50 50),(R Z868 u50 50)⟩,⟨Z1436,(R (R Z4110 u60 60) u100 100),Z1436,Z1436⟩,(R u121 Z2109 121)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u57 Z2916 57),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1025 u5 5),Z3861,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1547,Z2259⟩,⟨⟨Z526,Z3323,Z526,Z526⟩,⟨Z1178,Z3957,Z1178,Z1178⟩,(R u65 Z1681 65),Z2381⟩,⟨⟨(R u70 Z677 70),Z3508,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1332,Z4034,Z1332,Z1332⟩,(R u70 Z1938 70),(R Z2482 u128 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u114 Z2796 114),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z921 u51 51),Z3716,(R Z921 u51 51),(R Z921 u51 51)⟩,⟨Z1471,(R Z4130 u62 62),Z1471,Z1471⟩,Z2150⟩,⟨⟨(R u65 Z409 65),(R u57 Z2956 57),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1063 6),Z3901,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1571,Z2300⟩,⟨⟨Z564,Z3376,Z564,Z564⟩,⟨(R u57 Z1220 57),Z3979,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1757,Z2399⟩,⟨⟨(R u71 Z721 71),Z3547,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1360,Z4052,Z1360,Z1360⟩,(R u7 Z1974 7),(R (R u114 (R Z2592 u113 113) 114) u122 122)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u115 Z2839 115),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z955,Z3758,Z955,Z955⟩,⟨(R Z1507 u62 62),Z4161,(R Z1507 u62 62),(R Z1507 u62 62)⟩,Z2193⟩,⟨⟨Z453,(R u57 Z3124 57),Z453,Z453⟩,⟨(R u70 Z1103 70),Z3917,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1597,(R Z2328 u125 125)⟩,⟨⟨(R Z602 u5 5),Z3425,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u121 Z1260 121),Z3995,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1812,Z2424⟩,⟨⟨Z760,Z3593,Z760,Z760⟩,⟨Z1387,Z4072,Z1387,Z1387⟩,Z2016,(R u115 Z2678 115)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2881,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z983,Z3823,Z983,Z983⟩,Z1526,Z2223⟩,⟨⟨Z490,Z3257,Z490,Z490⟩,⟨(R u71 Z1146 71),Z3937,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1634,Z2361⟩,⟨⟨(R u6 Z638 6),Z3462,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1296,Z4016,Z1296,Z1296⟩,Z1890,Z2451⟩,⟨⟨(R u1 Z806 1),Z3619,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1414,(R Z4090 u100 100),Z1414,Z1414⟩,(R u57 Z2070 57),Z2719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2782,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u114 Z878 114),Z3677,(R u114 Z878 114),(R u114 Z878 114)⟩,⟨Z1448,Z4114,Z1448,Z1448⟩,Z2126⟩,⟨⟨(R u1 Z370 1),(R u57 Z2920 57),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1035,Z3880,Z1035,Z1035⟩,Z1553,Z2268⟩,⟨⟨Z533,Z3327,Z533,Z533⟩,⟨Z1193,Z3961,Z1193,Z1193⟩,Z1695,Z2385⟩,⟨⟨(R u7 Z688 7),Z3514,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1340,Z4038,Z1340,Z1340⟩,(R u70 Z1946 70),(R Z2486 u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2808,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u115 Z928 115),Z3722,(R u115 Z928 115),(R u115 Z928 115)⟩,⟨(R Z1479 u125 125),Z4136,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2158⟩,⟨⟨Z421,(R (R Z3024 u51 51) u60 60),Z421,Z421⟩,⟨(R u6 Z1073 6),Z3905,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1576,Z2304⟩,⟨⟨Z575,Z3384,Z575,Z575⟩,⟨(R u57 Z1229 57),Z3983,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u115 Z1786 115),Z2410⟩,⟨⟨(R u71 Z729 71),Z3568,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1371 u123 123),Z4058,(R Z1371 u123 123),(R Z1371 u123 123)⟩,Z1979,(R u115 Z2630 115)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u115 Z2844 115),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z967,Z3762,Z967,Z967⟩,⟨Z1511,(R (R Z4165 u60 60) u62 62),Z1511,Z1511⟩,Z2198⟩,⟨⟨Z460,(R (R (R Z3207 u122 122) u125 125) u128 128),Z460,Z460⟩,⟨(R u7 Z1116 7),Z3921,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1608,Z2333⟩,⟨⟨Z610,Z3432,Z610,Z610⟩,⟨Z1272,Z3999,Z1272,Z1272⟩,Z1824,Z2432⟩,⟨⟨Z775,Z3598,Z775,Z775⟩,⟨Z1402,Z4076,Z1402,Z1402⟩,Z2023,(R u114 Z2686 114)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z2885,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z999,Z3829,Z999,Z999⟩,Z1534,Z2228⟩,⟨⟨Z500,(R (R Z3262 u123 123) u128 128),Z500,Z500⟩,⟨(R u71 Z1153 71),Z3943,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1638 u128 128),Z2366⟩,⟨⟨(R u6 Z648 6),Z3471,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1303,(R Z4020 u100 100),Z1303,Z1303⟩,(R Z1901 u69 69),Z2458⟩,⟨⟨(R u65 Z821 65),Z3635,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1418,Z4094,Z1418,Z1418⟩,(R u57 Z2078 57),Z2724⟩⟩⟩,⟨⟨⟨⟨Z35,(R u114 Z2786 114),Z35,Z35⟩,⟨(R u114 Z886 114),Z3688,(R u114 Z886 114),(R u114 Z886 114)⟩,⟨Z1454,(R Z4120 u60 60),Z1454,Z1454⟩,Z2139⟩,⟨⟨(R u1 Z385 1),(R u57 Z2924 57),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1043,Z3884,Z1043,Z1043⟩,Z1562,(R Z2274 u100 100)⟩,⟨⟨Z550,Z3335,Z550,Z550⟩,⟨Z1200,Z3969,Z1200,Z1200⟩,(R Z1718 u50 50),Z2389⟩,⟨⟨(R u7 Z697 7),Z3522,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1345,Z4044,Z1345,Z1345⟩,(R u70 Z1951 70),(R (R Z2511 u50 50) u51 51)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2815,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z935,Z3737,Z935,Z935⟩,⟨Z1483,Z4142,Z1483,Z1483⟩,(R Z2167 u122 122)⟩,⟨⟨Z433,(R (R (R Z3101 u122 122) u123 123) u128 128),Z433,Z433⟩,⟨(R u70 Z1089 70),Z3909,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1582,Z2311⟩,⟨⟨Z579,Z3390,Z579,Z579⟩,⟨(R u57 Z1235 57),Z3987,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1801,Z2414⟩,⟨⟨Z739,Z3574,Z739,Z739⟩,⟨Z1375,Z4062,Z1375,Z1375⟩,(R u71 Z1994 71),(R (R u115 (R Z2644 u113 113) 115) u123 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u115 Z2849 115),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z974,Z3801,Z974,Z974⟩,Z1516,Z2209⟩,⟨⟨Z469,Z3230,Z469,Z469⟩,⟨(R u7 Z1126 7),Z3929,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1612,Z2342⟩,⟨⟨Z618,Z3437,Z618,Z618⟩,⟨Z1283,Z4008,Z1283,Z1283⟩,Z1866,Z2436⟩,⟨⟨Z786,Z3610,Z786,Z786⟩,⟨Z1406,Z4080,Z1406,Z1406⟩,Z2035,Z2701⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z2906 u128 128),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1003,Z3833,Z1003,Z1003⟩,Z1538,Z2236⟩,⟨⟨Z510,Z3274,Z510,Z510⟩,⟨Z1163,Z3949,Z1163,Z1163⟩,(R u1 Z1647 1),Z2371⟩,⟨⟨(R u70 Z661 70),Z3488,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1318 u122 122),Z4024,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u6 Z1914 6),Z2462⟩,⟨⟨(R u65 Z832 65),Z3645,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1422,(R Z4100 u62 62),Z1422,Z1422⟩,(R u121 Z2093 121),Z2736⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223028 ok2223028)
