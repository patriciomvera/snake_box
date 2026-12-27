import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2458785 : Store4 := (node (node (node (node (node (lf 548899) (lf 11437233557518980268054) (lf 794711) (lf 1157564759124410560)) (node (lf 1286173) (lf 68723570810925) (lf 123710025162911) (lf 3547567)) (node (lf 10773348923201055662114) (lf 4765294659) (lf 1908841) (lf 105564391079976)) (node (lf 7315267629) (lf 14027432139) (lf 1076488969238724782) (lf 125358553464916))) (node (node (lf 1695903) (lf 4362543159) (lf 12765570287405265141786) (lf 3244301)) (node (lf 12684861589) (lf 9298023808193998979228) (lf 123710025113761) (lf 3391845)) (node (lf 56628540153895) (lf 125908377182403) (lf 1925227) (lf 117659824472116)) (node (lf 4228243499) (lf 7449731143) (lf 2089213) (lf 125358956118106))) (node (node (lf 99516339626131) (lf 101717107974313) (lf 105180088500219139439820828) (lf 3457315)) (node (lf 12819095703) (lf 140200686117047) (lf 7181459491) (lf 3482023)) (node (lf 1035923583082487970) (lf 127008023109831) (lf 59930565189677) (lf 125356540198966)) (node (lf 26941189365801) (lf 123709085573325) (lf 14020102025498287898684) (lf 1867876))) (node (node (lf 188437) (lf 11584834534455803985946) (lf 69825498701915) (lf 3522869)) (node (lf 3422871587) (lf 141300197744829) (lf 127558718357668) (lf 3375485)) (node (lf 58827831877675) (lf 58829979607107) (lf 69826438324327) (lf 138550948364346)) (node (lf 1482805) (lf 14765695172) (lf 70927023808609) (lf 138555109113976)))) (node (node (node (lf 1597603) (lf 105015642742935) (lf 991317) (lf 3187075)) (node (lf 2214830101) (lf 103916399665325) (lf 140202699612375) (lf 3178833)) (node (lf 99517413499043) (lf 13624713411) (lf 66527500738601) (lf 123156577386536)) (node (lf 90673421238059478307651620) (lf 14832771277) (lf 811059) (lf 136353669906516))) (node (node (lf 1812111379) (lf 8120639543) (lf 999920078253801626) (lf 3162383)) (node (lf 6375612447) (lf 69823350956087) (lf 1013431976714698912) (lf 3359079)) (node (lf 10847144912193109418018) (lf 125908377247941) (lf 61030076801067) (lf 126455917625396)) (node (lf 7449600047) (lf 14966989007) (lf 2089195) (lf 136354072559706))) (node (node (lf 98966516703378) (lf 136901614297257) (lf 139103053766869) (lf 3408169)) (node (lf 4362346525) (lf 140200551833759) (lf 57731139018789) (lf 3473779)) (node (lf 1384489) (lf 15638077639) (lf 68726792429613) (lf 136351656640566)) (node (lf 1369129474381430828) (lf 5839167571) (lf 70927023726655) (lf 128658296356966))) (node (node (lf 1269787) (lf 35738222026805) (lf 69825498701855) (lf 3473719)) (node (lf 11476967587) (lf 106115557171361) (lf 61029942616103) (lf 3473789)) (node (lf 96218878664867) (lf 129206375243971) (lf 69826438324271) (lf 119859653066816)) (node (lf 11363446580124630417428) (lf 120960574849172) (lf 70926889590849) (lf 11363446580124630417428)))) (node (node (node (lf 147339658756124) (lf 855785096552431766) (lf 51133398278219) (lf 3350935)) (node (lf 6241624093) (lf 139101174472885) (lf 9371954918371161129118) (lf 3391835)) (node (lf 125906229469349) (lf 55531042021443) (lf 16712016103) (lf 1376296)) (node (lf 11879686309) (lf 15906611405) (lf 1693423836756508728) (lf 125358687682646))) (node (node (lf 10403111059) (lf 3825639465) (lf 68725718605909) (lf 3293455)) (node (lf 6375858207) (lf 69823216705583) (lf 6913040483) (lf 3539303)) (node (lf 100617059377319) (lf 1468220762757849154) (lf 13355929156955920744490) (lf 138550545711156)) (node (lf 11745452199) (lf 16040714443) (lf 1925307) (lf 126458870415456))) (node (node (lf 3691241495) (lf 136902151184553) (lf 123709890928797) (lf 3309867)) (node (lf 123708011454623) (lf 9371806279240076607646) (lf 13134568224772871192612) (lf 3408249)) (node (lf 89464347826477860678582308) (lf 114362498449544) (lf 130307900350669) (lf 116560715481146)) (node (lf 3959857203) (lf 6107619411) (lf 1720445434923302974) (lf 139653412798566))) (node (node (lf 10404224882845128286226) (lf 68723570860085) (lf 69825364418591) (lf 3440955)) (node (lf 29139809902627) (lf 141300197695649) (lf 13208337187768711561254) (lf 3383707)) (node (lf 1053937981860438178) (lf 1053962173398221003) (lf 13503584176538449985582) (lf 128655746220096)) (node (lf 103366442524836) (lf 14899929286) (lf 141304358969569) (lf 103366442524836)))) (node (node (node (lf 13691617436) (lf 31339772813353) (lf 12765570287955625001034) (lf 3547567)) (node (lf 12684861595) (lf 139100905971869) (lf 6510338081) (lf 3342687)) (node (lf 1368103) (lf 14295802051) (lf 136904835899561) (lf 100067638165556)) (node (lf 15906349229) (lf 7449747535) (lf 17181909176) (lf 136353804124246))) (node (node (lf 46732801122323) (lf 66524816023593) (lf 68725987057741) (lf 3195163)) (node (lf 14966595743) (lf 96111964126363120197550110) (lf 7181492323) (lf 3309933)) (node (lf 127005338427555) (lf 15503843527) (lf 1071986469458493610) (lf 116560447045686)) (node (lf 16040452263) (lf 8781650092566125297862) (lf 68726792364093) (lf 138553498501216))) (node (node (lf 118209782210711) (lf 1531963) (lf 9298167940976408625308) (lf 3375413)) (node (lf 1335331) (lf 96718788228421268288241696) (lf 128108474179749) (lf 3506553)) (node (lf 128104984289445) (lf 127557309071496) (lf 1135037413930598604) (lf 126456320278586)) (node (lf 3691405347) (lf 5704933397) (lf 2105473) (lf 139653681234026))) (node (node (lf 120407194820755) (lf 35738221977629) (lf 140202833862875) (lf 3375425)) (node (lf 55528357437477) (lf 9445602264933595545760) (lf 130857454854310) (lf 3539327)) (node (lf 3020251173) (lf 7315497035) (lf 140203773452495) (lf 139650862661696)) (node (lf 846777897163456660) (lf 6510272597) (lf 141304224751809) (lf 846777897163456660))))) (node (node (node (node (lf 141841429446674) (lf 11437260579666835849238) (lf 991319) (lf 1157564759124213952)) (node (lf 1946378261) (lf 68723570810909) (lf 140202833862863) (lf 3227973)) (node (lf 95119098552483) (lf 5033730115) (lf 66527500755045) (lf 116559507521576)) (node (lf 4094009381) (lf 13758980293) (lf 1144045712696787118) (lf 126458065109076))) (node (node (lf 1695919) (lf 66524816023607) (lf 14967087323) (lf 3260685)) (node (lf 14832345237) (lf 1564735) (lf 141302345474257) (lf 3424613)) (node (lf 56628540137507) (lf 14295867589) (lf 61030211084331) (lf 119858847760436)) (node (lf 7449468971) (lf 7449862223) (lf 2072811) (lf 126458467762266))) (node (node (lf 117108525670547) (lf 136901614297269) (lf 105181121531399715324264476) (lf 3227941)) (node (lf 14966579351) (lf 105015911309487) (lf 1876069) (lf 3359091)) (node (lf 1035927981128999074) (lf 14027382981) (lf 68726792478797) (lf 126456051843126)) (node (lf 35737416622121) (lf 15101206735) (lf 1711436585126035516) (lf 136354743648356))) (node (node (lf 270359) (lf 11584825526706189451290) (lf 53332690034719) (lf 3359031)) (node (lf 6644129827) (lf 106115691389089) (lf 129757741613220) (lf 3391869)) (node (lf 58827831861283) (lf 12175256455500821782594) (lf 61030076833871) (lf 139650460008506)) (node (lf 33538661834789) (lf 14765695124) (lf 70927023808577) (lf 139654620758136)))) (node (node (node (lf 13020446866) (lf 104465954168998) (lf 991329) (lf 3195139)) (node (lf 4093911069) (lf 103916399665309) (lf 122610245099679) (lf 3424597)) (node (lf 125906229436579) (lf 13624729795) (lf 136904835916005) (lf 125355600674856)) (node (lf 11879686315) (lf 15906513101) (lf 679987) (lf 138552693194836))) (node (node (lf 3422724115) (lf 35737953542185) (lf 1810525) (lf 3211535)) (node (lf 2080595991) (lf 69823350956079) (lf 9445746397716005126304) (lf 3408231)) (node (lf 96218610196643) (lf 1026937276964839618) (lf 13355938164705535475786) (lf 128654940913716)) (node (lf 11879702699) (lf 16040730831) (lf 2089179) (lf 138553095848026))) (node (node (lf 116558702747794) (lf 106115288703145) (lf 121510733455517) (lf 3457321)) (node (lf 53330676293661) (lf 9371810785588751548590) (lf 13134568226422340206660) (lf 3539315)) (node (lf 26940786663461) (lf 15638077637) (lf 13429720636300764741676) (lf 138550679928886)) (node (lf 97318457409704) (lf 6107603027) (lf 69826438225983) (lf 1884262))) (node (node (lf 50031738724379) (lf 68723839311931) (lf 69825364451415) (lf 3522871)) (node (lf 11476983971) (lf 141300197728441) (lf 61029808365607) (lf 3506557)) (node (lf 129204361732267) (lf 129206509461699) (lf 69826438291535) (lf 123158187999296)) (node (lf 11363464594523139899412) (lf 1761367) (lf 70926889394241) (lf 11363464594523139899412)))) (node (node (node (lf 1417373) (lf 104465886920854) (lf 51133398278171) (lf 3416479)) (node (lf 85837127663781805736280084) (lf 139101174472877) (lf 9371954918370892693662) (lf 3440987)) (node (lf 125906229502117) (lf 55531042086981) (lf 136904835915945) (lf 136350717116456)) (node (lf 15906250925) (lf 8707854109071898132676) (lf 141303956185273) (lf 126458199326806))) (node (node (lf 84672462880915) (lf 66524279119913) (lf 68725718605901) (lf 3326223)) (node (lf 10805829787) (lf 69823216705567) (lf 7181475939) (lf 3391851)) (node (lf 127005338443943) (lf 14430036163) (lf 13355938164155175485482) (lf 139650057355316)) (node (lf 12819226795) (lf 14966972615) (lf 1794235) (lf 128657893703776))) (node (node (lf 5838921751) (lf 864792845495992488) (lf 139103053717709) (lf 3522861)) (node (lf 123708011454621) (lf 1581121) (lf 13134568226422339960868) (lf 3424633)) (node (lf 97318121824421) (lf 1044949476048404616) (lf 130307900350637) (lf 117660227125306)) (node (lf 3557187619) (lf 6107586627) (lf 14093889002892771967038) (lf 1917034))) (node (node (lf 10404368998033204142098) (lf 68723570860077) (lf 105784551419033653416149022) (lf 3277117)) (node (lf 55528088969251) (lf 141300197630113) (lf 13208364209916567142438) (lf 3408255)) (node (lf 1053944578930204834) (lf 1053962173398212802) (lf 131407411994831) (lf 1572928)) (node (lf 103366442524820) (lf 14899929238) (lf 141304358969537) (lf 103366442524820)))) (node (node (node (lf 385055) (lf 3825655861) (lf 12765570287955625000986) (lf 3383707)) (node (lf 10805813397) (lf 9298023808194401697964) (lf 6510321697) (lf 3490145)) (node (lf 30239321546787) (lf 15369543875) (lf 15638241449) (lf 102266661453876)) (node (lf 8707709976289488486564) (lf 6375989323) (lf 16712007864) (lf 138552827412566))) (node (node (lf 3557007381) (lf 8120705081) (lf 68725987057693) (lf 3244315)) (node (lf 10671579287) (lf 106115691405495) (lf 6913024067) (lf 3342701)) (node (lf 127005875298467) (lf 15503909063) (lf 1941613) (lf 117659958689846)) (node (lf 16040583343) (lf 1712209) (lf 1711438235534458972) (lf 139653010145376))) (node (node (lf 100066162565266) (lf 33539064487979) (lf 1826911) (lf 3391797)) (node (lf 2617548835) (lf 96718788228421268019740704) (lf 130307497435301) (lf 3539321)) (node (lf 128104984289417) (lf 1663051) (lf 1135037413930598572) (lf 128655343566906)) (node (lf 3691405331) (lf 51132995625029) (lf 70927023841401) (lf 2031736))) (node (node (lf 837756402579759250) (lf 68723839311925) (lf 123710025195679) (lf 3408193)) (node (lf 55528894308389) (lf 9445602264933595480224) (lf 1071984270166769830) (lf 98967321215016)) (node (lf 7315234859) (lf 6241755205) (lf 140203773452463) (lf 117661971955796)) (node (lf 1499191) (lf 8120885333) (lf 141304224555201) (lf 1499191))))) (node (node (node (node (lf 1335443) (lf 11437260579116744491030) (lf 8120967253) (lf 1157564758855778496)) (node (lf 4093878299) (lf 95507501207548606221221916) (lf 140202833862815) (lf 3342663)) (node (lf 99517145063587) (lf 6644392003) (lf 57731273498665) (lf 117659019165736)) (node (lf 7315234853) (lf 14832738507) (lf 1144045712428351662) (lf 128657088397396))) (node (node (lf 13825851550) (lf 3825655849) (lf 14967070923) (lf 3293453)) (node (lf 14832607389) (lf 35738356244535) (lf 123709890896033) (lf 3457381)) (node (lf 56628540203047) (lf 15369609413) (lf 59930565173323) (lf 123157382692916)) (node (lf 4228243495) (lf 14027448523) (lf 2072795) (lf 128657491050586))) (node (node (lf 117110136283283) (lf 106115288719529) (lf 123709890978005) (lf 3227943)) (node (lf 14966841503) (lf 105015911309471) (lf 59930430972003) (lf 3391859)) (node (lf 1035927981531660455) (lf 15637995717) (lf 68726792478765) (lf 128655075131446)) (node (lf 35737416605737) (lf 15101206733) (lf 1153060608667254972) (lf 138553766936676))) (node (node (lf 270357) (lf 855787295844155546) (lf 69825498701911) (lf 3408183)) (node (lf 87650737709102135901454371) (lf 141300197744825) (lf 1062977070777794724) (lf 3416479)) (node (lf 10994520702001000833058) (lf 12175328513094859710530) (lf 61030076833839) (lf 116561118134336)) (node (lf 11363464596172608782372) (lf 14295793812) (lf 70927023611969) (lf 139654889193596)))) (node (node (node (lf 1376393) (lf 104465954168982) (lf 1794139) (lf 3219847)) (node (lf 6241394717) (lf 106115557138605) (lf 140202699579599) (lf 3424599)) (node (lf 99517413531813) (lf 111063963566275) (lf 15638257893) (lf 126455112319016)) (node (lf 11611234469) (lf 14832738501) (lf 203416228479026) (lf 139652204838996))) (node (node (lf 10134659219) (lf 4362543157) (lf 53332555817045) (lf 3244303)) (node (lf 6375596059) (lf 69823350956063) (lf 1153045214564843680) (lf 3424615)) (node (lf 100616656707747) (lf 1630279) (lf 13355938164705535475754) (lf 1474612)) (node (lf 11879702695) (lf 13893198023) (lf 2089147) (lf 139652607492186))) (node (node (lf 1237015) (lf 136902151184565) (lf 123709890928845) (lf 3162411)) (node (lf 6510092321) (lf 9371810785588751548574) (lf 13134568226422340206628) (lf 3252619)) (node (lf 26940786647049) (lf 15637979273) (lf 13429788191944845393964) (lf 139650191573046)) (node (lf 105564995944616) (lf 5704933443) (lf 1720445434923434078) (lf 136354877866086))) (node (node (lf 50031738740763) (lf 33539064504365) (lf 69825364451407) (lf 3359035)) (node (lf 93469629776035) (lf 106115557105825) (lf 13208364209916567371846) (lf 3539325)) (node (lf 129204227498147) (lf 981897982156300482) (lf 69826438291503) (lf 125357211287616)) (node (lf 11363464596172608667668) (lf 12617996332616565440534) (lf 70926620958785) (lf 11363464596172608667668)))) (node (node (node (lf 1679517) (lf 1515577) (lf 51133398212635) (lf 3449251)) (node (lf 10805813403) (lf 139101174472861) (lf 1843297) (lf 3277149)) (node (lf 1026915284316102818) (lf 1459212463857246274) (lf 15638257833) (lf 138549740404776)) (node (lf 12684992677) (lf 1695823) (lf 17181909224) (lf 128657222615126))) (node (node (lf 1220629) (lf 8120639541) (lf 68725718605853) (lf 3424537)) (node (lf 10805829783) (lf 69823216672815) (lf 6778806339) (lf 3441003)) (node (lf 127005875314855) (lf 15503777987) (lf 16040960235) (lf 102266795671606)) (node (lf 16040452267) (lf 16040714439) (lf 1144052859522465978) (lf 1835104))) (node (node (lf 118208171532435) (lf 1116998273120780456) (lf 139103053717661) (lf 3178801)) (node (lf 105563922088092) (lf 35738221944865) (lf 130307766132933) (lf 3449251)) (node (lf 101716168335497) (lf 127556637982856) (lf 139104127590605) (lf 123157785346106)) (node (lf 3557187603) (lf 6107586579) (lf 1720444884026638398) (lf 136355146301546))) (node (node (lf 120407194837147) (lf 68723570860061) (lf 123710025195735) (lf 3277119)) (node (lf 55528894275619) (lf 7121298999747529801888) (lf 131407277777063) (lf 3441023)) (node (lf 1417261) (lf 1679437) (lf 131407411994799) (lf 136352327729216)) (node (lf 101167217803412) (lf 14430027926) (lf 141304358772929) (lf 101167217803412)))) (node (node (node (lf 148439304618014) (lf 66524279136309) (lf 12765570287955624935450) (lf 3178765)) (node (lf 12684894365) (lf 9298023808194401697948) (lf 106390194929471084095471648) (lf 3514795)) (node (lf 56627600613411) (lf 117111747289283) (lf 16712016041) (lf 105565196386356)) (node (lf 4228259887) (lf 7449731147) (lf 140754200363192) (lf 139652339056726))) (node (node (lf 5704687637) (lf 8120639529) (lf 68725718556749) (lf 3277083)) (node (lf 12819095707) (lf 106115691372719) (lf 6913024035) (lf 3285391)) (node (lf 127005875364007) (lf 118211393151171) (lf 68726792478821) (lf 119858981978166)) (node (lf 8781505959783715651750) (lf 184723389923404) (lf 1711438235534458940) (lf 126459138850916))) (node (node (lf 117658348609682) (lf 11584834534455804051498) (lf 53332690034775) (lf 3424565)) (node (lf 2885984291) (lf 96718788228420168508112928) (lf 129757943210180) (lf 3187075)) (node (lf 6789194545579406164104) (lf 58829979623499) (lf 1067481769849749676) (lf 1523770)) (node (lf 3959840803) (lf 12544200348022960848916) (lf 70927023841377) (lf 2064508))) (node (node (lf 981871590655615122) (lf 68723839311917) (lf 123710025162959) (lf 3440961)) (node (lf 55528894341157) (lf 9445602264933327044768) (lf 127558852591782) (lf 100066832859176)) (node (lf 3288703013) (lf 7315497029) (lf 1144045712696983758) (lf 119860995244116)) (node (lf 11437260579666835947558) (lf 712789) (lf 141303956119745) (lf 11437260579666835947558))))) (node (node (node (node (lf 1597587) (lf 105015777091735) (lf 794709) (lf 3162371)) (node (lf 6241361947) (lf 106115557187765) (lf 122610245099727) (lf 3162443)) (node (lf 125905424130211) (lf 13356277955) (lf 66527500754985) (lf 119858042454056)) (node (lf 7315365933) (lf 14027432133) (lf 811091) (lf 1736788))) (node (node (lf 1543675923) (lf 66524279136297) (lf 14967070875) (lf 3326221)) (node (lf 4228128799) (lf 69823350956091) (lf 1153045214564942032) (lf 3539301)) (node (lf 10847144907794660253730) (lf 15369674949) (lf 59930565173291) (lf 125356405981236)) (node (lf 7449468967) (lf 14027448519) (lf 2072763) (lf 1785946))) (node (node (lf 117110136348821) (lf 136902151184567) (lf 121510733455565) (lf 3309863)) (node (lf 4362346527) (lf 140200551833775) (lf 59930162520101) (lf 3424627)) (node (lf 1035927981531652258) (lf 13356277897) (lf 68726792429645) (lf 1490998)) (node (lf 1369121227842879528) (lf 123159329751244) (lf 2089087) (lf 139653278580836))) (node (node (lf 10330428900450144256008) (lf 1548349) (lf 69825498701903) (lf 3424567)) (node (lf 11208532131) (lf 141300197744801) (lf 1892455) (lf 3441021)) (node (lf 10994736874783114616866) (lf 120410416455883) (lf 69826438324303) (lf 117660629778496)) (node (lf 11363464596172608782356) (lf 120960574849172) (lf 70926889590881) (lf 11363464596172608782356)))) (node (node (node (lf 630813) (lf 101167352037526) (lf 52233044189211) (lf 3227907)) (node (lf 6241361941) (lf 106115557138589) (lf 140202699579551) (lf 3359067)) (node (lf 125905692598437) (lf 1613893) (lf 128108608659625) (lf 128654135607336)) (node (lf 15906218155) (lf 15906480325) (lf 70926621024313) (lf 123159664394326))) (node (node (lf 10403094675) (lf 66524816023605) (lf 68725987057755) (lf 3260687)) (node (lf 6375596055) (lf 69823216705591) (lf 1153045214430625952) (lf 3457383)) (node (lf 127004935774371) (lf 56630151012419) (lf 13355938164705535279146) (lf 136351522422836)) (node (lf 12819243183) (lf 14966972619) (lf 1925339) (lf 125359358771296))) (node (node (lf 3691175955) (lf 136901614280873) (lf 139103322218709) (lf 3195179)) (node (lf 123705863954589) (lf 9371810785588751483038) (lf 13134550210374361710628) (lf 3375481)) (node (lf 57727649128485) (lf 127557309087940) (lf 139104127639781) (lf 105565599039546)) (node (lf 3691421747) (lf 5704933395) (lf 1720445434923434046) (lf 138553901154406))) (node (node (lf 50031738707987) (lf 33539064504349) (lf 69825364451359) (lf 3391803)) (node (lf 1351717) (lf 141300197728417) (lf 13208364209916567371814) (lf 3359103)) (node (lf 837765199746654370) (lf 1053955576194228418) (lf 13503516619794991923246) (lf 126456722931776)) (node (lf 101716973625493) (lf 122609976533143) (lf 141304359002361) (lf 101716973625493)))) (node (node (node (lf 1679533) (lf 35737953558581) (lf 52232909905947) (lf 3482023)) (node (lf 10537361557) (lf 139100905971885) (lf 6510338141) (lf 3318163)) (node (lf 1026919682631073957) (lf 13758931139) (lf 16712016101) (lf 139649252048936)) (node (lf 15906218149) (lf 6376005711) (lf 140754200363192) (lf 1753174))) (node (node (lf 3556941843) (lf 4362543145) (lf 68725987057749) (lf 3162395)) (node (lf 12819112095) (lf 69823216672799) (lf 6778806307) (lf 3457387)) (node (lf 100617059360931) (lf 14430101703) (lf 131407411765419) (lf 105565330604086)) (node (lf 12819226791) (lf 16040845519) (lf 2072701) (lf 136354475212896))) (node (node (lf 118209782145171) (lf 1116998273120764072) (lf 9298167940976811278492) (lf 3309873)) (node (lf 123156108132508) (lf 96718788228421268288241712) (lf 130307766132901) (lf 3473785)) (node (lf 128105521160359) (lf 127557309087880) (lf 139104127590573) (lf 125356808634426)) (node (lf 3959873587) (lf 1744981) (lf 1153061708313116862) (lf 138554169589866))) (node (node (lf 120407060603027) (lf 35738221977645) (lf 123710025195727) (lf 3350935)) (node (lf 29140078370853) (lf 9445602264933595545776) (lf 130857454854342) (lf 3473791)) (node (lf 3288703019) (lf 5167996997) (lf 140203773485231) (lf 138551351017536)) (node (lf 103366241058964) (lf 122060220711062) (lf 141304224751841) (lf 103366241058964)))) (node (node (node (lf 1433759) (lf 35737953558569) (lf 12765561280206010400794) (lf 3195149)) (node (lf 14832378013) (lf 9298023808194401632412) (lf 141302345490641) (lf 3375461)) (node (lf 56628003282983) (lf 125907840311491) (lf 1117020816129425576) (lf 116560312827956)) (node (lf 7449485359) (lf 6375989319) (lf 140754200363192) (lf 123159932829786))) (node (node (lf 46732801187861) (lf 106115288719541) (lf 68725718556701) (lf 3490077)) (node (lf 14966579355) (lf 106115691372703) (lf 7181459523) (lf 3309935)) (node (lf 819750800968704162) (lf 127008023044291) (lf 59930565189709) (lf 123157516910646)) (node (lf 1450033) (lf 14027448525) (lf 1711438235534327868) (lf 128658162139236))) (node (node (lf 2214780949) (lf 11584834534455804051482) (lf 53332690034767) (lf 3473717)) (node (lf 6644080675) (lf 106115691421881) (lf 129757943210148) (lf 3219847)) (node (lf 8560081976655523119240) (lf 58829979639883) (lf 1957999) (lf 136351925076026)) (node (lf 3959840787) (lf 121510330671253) (lf 70927023841345) (lf 2080894))) (node (node (lf 981886983952629915) (lf 68723839311901) (lf 140202833862871) (lf 3522881)) (node (lf 10773132750418941878306) (lf 9445602263833815416992) (lf 130857387475110) (lf 102265856147496)) (node (lf 4094042157) (lf 7315628109) (lf 1144045712696983726) (lf 123159530176596)) (node (lf 11437260579666835947542) (lf 8120967255) (lf 1157564759124410592) (lf 11437260579666835947542))))))
set_option maxRecDepth 524288 in
private def p2458785 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf82363c3e501460f82361c05704191a76002869c8d831edc20087988d7b03ec412469d808a06560fa81f3032a045234bc5110b351a460e8822b01f6079210fc2a5043e0b5a347c0cd046e0b7207cc0f910391a0628288f68cef177445540118cee004200ec6970039183e35e860e80071b3400146438d9a190a327c6df0c9d193636e864c8c631b54318466f8dca23fa329c6e50d211906372866e8c4f1bc4313463f8de21a3a0c4c6810311024e34e809281cb1b04072458d8d961632318c6c70b19189e361858c8c471b242c641898ca60622072c64101c9024e31f8092803b18c400e40118c4e0042310c6210021183e31180108007183c00147ed8a02141c3f6871092830c9c2704819843620621ccc4b107312426258890891831414460493f8a2e166a49ec24d0d312466125891891eb0e0c47a490d8a32166a414c0cd045a0b62362c6e50d8a20a2369c90d0da524ee20587889273086c40246b78d821ada1fbc33b07ed24de128859c8cbb1b5432e46b38dca1aca49ac31b061918a6314801c831f063c0b84933887624c614185be925f06a40d381fc925b0adc495c4690ba124a601d828303cd249e04781e68c4b004434b8624924b10bc3be460b8c16000a341c6cd0d05248e01a81e6924310bc2dd491f824612f4277491d8ac2173248dc51d0b3524660888698922f116c1f845978a32165a2cec51d0b39156e201877a86d70dac18645598ab2005c2ad4915826a082a489c7f90b9e24461538736921f04ec10942cd802a004c2ae42cb859a007c165447188e21742356c6ad121b1b5437a85ce901b20340f2490b88aa114c00c49098a06164441a84f0920f07d40f880a1009524162d585b30ec5240e10f81d712030a940fe48ff8d8a163247ec12111e213b247dc1d1039e1cd247bc0fb11ee230247cc4b109661f22314c6dd0c5123de41c81e491eb0c241b7439989da0e6426548f383a20792478c80b03f923be29e85ba8d171b5434546a38daa1a8a31ac6d50c6923b62f9859891d7180c2cc48bf8962141445f48e98972158445c466b8d0219aa473c4ed065a0fc2472c8370b99238e45985cc91c304bc27c48df90a2164246ec2a30415236e28584f891b309ec2df48d7906e164246ac2a70b9d234e25984cc8c5b18b400e48d1916a07fa34dc69d0d35233e33d82d8919b09c42df48cb81de22a244fc4b1113d232634685be918f16ec462c68d0b99230e01a830f07c9230607d881c917f03ec26748bd867614441ab48bb807a07a245cc12109dd22de0fe88b58dea199e36a866691671bd4458c6d50d5922be07d81ec901f203c266467f827613fa30cc6190cfd22b62b084ec915711942e647ef8fde1a8a454c24303e1229e2b084ee914b014c451c2a503fd228629e85bc913f0484278460b8dbe182a30fc61f003922760e781fe913700ec0f3489984d20b6244bc22f03a209a40f2461d8a2a13da304c61d0021181e3048606912b00f40f3456f803a15bc31886970d7d05860b0816308361064035806f06c20d7440046878dba1a1a14ec30907060caa14dc29d00260a6a14ac26705fd0a4e14a829291270914105407580ea10a2448c38d0655221619c84f68cc319844428590911f04d4107488d85de07c2445c2a90b9d222619383e4910f08542cc46a98b761a3637786e08ceb0aa42e8462f8daa1a321ccc6a90d3d0ae600e82b90c5e1af433a4397872e0e62442c6190db51a6614381f08c671a64308c01d0c2218ca441c56b0b9922060e781e890ff090c2cd487d8dde1a7a43dc32709b921e6160884890ef1fbc32e4875896213b2439c4b109e121c615d820c90df0cec27b486d836e0092435c2430b3121a632d867a87330e642e64867849a166232dc6e50cb51a8637286a090cb1134431c32307c1198e33186f10cf1185630a86d28c6f1b7431b48618a3a20f21d1c5d10746173a315c01d00e618ac31cc6df0c71217e121820c8c9709ac2df46178c2e192a42ec58d0cb21bc4361485b863a0f8242cc5570031215e28982510b2d2156074817090a716fc428c6d10dc71b94371484f8bfa1652426c6ef0cb1212e2f084610ba1212611f820c908f11fc1f9484589160fda421c55f09f1210630c866085270a4c00c483f8bf2166241ec24f0b3520ee26788398d4a197a41bc6cf0ddf1bc437748358d521b3a419c42f0b7d191636686449063091c2cb466d84ba186e30d866c905f091c2cc482d86760fd2415c33b09f920a625c858c901b203432d48278486083a412c1d104e20792411c5db0b2120860e78219024207a4278881f8cb21aa637886a8903b12c4266481b851a006240cc1cf0dde1bd430d86150cb219e433381e705b2017c0ff4813876a204a40bc5db0b9d2056259853d0a55204e0dd8024902309ec2ef85bc901f1a84406c6e50da1202e33486af8d821aba404c123024a1fce3f98002900f03bc27146a58c2e1a92402c05303fd200e09081fc8c27184c32d81e68c3f18ac306c0110c1a187a303c6070005200600180110c0e1b7430e47ff83fa1b3c3fec6f10cc51fee34386dd0d111fe615785ce8fef09ec2de47f586760fc23f9c01d0c161b7c31547f18c5600723f7c6150dcd1fb6193811109c11fae3ed87c10a061f2a3f4c79107fe1eba3f3c7e70fd21dec1ff877e8fd310141fd878e8fcf1e243cc83f90f6d) (ReplayFast.packedGroup 6 0x9c446685250cbe1a943c6842b07c20c3c4db89710f8e22fc3e8452588561492443c78d03a209c433087c7110e09c433087c70c561e32292c1d10a49006e00d87b49277074413888cd0b7a0dfc0f58441010e023c12f893383ce1974338444188821a563078694910f1b9c32e863d83ce00d4444462b919a02ae21589b6803719b4206806d137e02ac00d8215038308d42cc87128037074413888870382174437a86f30cba1b8c32088f303ce233412f825d02f2037401484390c42189430786430ca218f408080731142006c0b341c1910e0744138846908ce070449940ab846202ac20688871276074413888cd085624cc31585d0910f0744138888692771b8437789c50ba124ce24b88cc815724ec11881d104e2272439c80ab110f24cc37386e10cba186c44340ab881a074413889c30ba21bd4379865d0cce1b8c32081ff119a097c0558439135d270e20681d108ca270c3bd89cb8dc626a24e4c40d03a227242e889c7138927264d2882f0ec9271e499887712512716233846903a209c44e181c18dce1b8432e861b0dde079c12f825d0b9e00dc0e049c388ce11a40e88271119a16f421c81eb0c1a18943f886b91386173c37a86f30cba19044d7825e938707441388569034609742a586710cba1af20f5c1d103d527064178712937f26e44dec2a7055e1d1c2cc82470ee5139619384e4937722243e149b988161f6a4dbc32707c126d6479806f136703c440049b186420f824d7c1d100de079c30780290c7a01ca336c4070f6907ae037817b0cda196201fc03f03d526b621b88cd0dce19740e88271112926ae2b087b281d703ac0b749a98cca1bcc0ff88e70ba121a61348868932f1de4152874c931f189c34f84cc834f067c0d3815092f30f340b3449989320b621e6c3cd097f12fc3184869807a20a443481e6910f079c041825e8a7f12cc2b4853e8cc303ec284866111e51a2607d84d28c571bd432e852583ce0c1601a83e280db01b4136c5a50fb907060d1862a831311241f1406d80da1cb2072c689077901b63da80e500da101c3c6406d81ca263c205806c82c308cc037c1d1132d01b603684070f1501b603689a900de101c3c4406f880e174415388f70eca20bc39c406d8de6194c37a81d1110e1e243d483cb085a1184318841b083201ac037806d12f20c1437986530df20584260835d06be149430586070c121fc413680f703820622443c88713531184203877c934f0f341e78606910f221c4d285950b32101c3c087650a16091c3c1898b0e71269637c861913470a9c1348828910f221c07d86f50cba07440f489a1807a1e1a4cfc3cb0f0d263e203870281cb03943da48e788b601341f940e581ca1cb23d2c99d0cde0f561ea800281cb03943d2454d8a9a004435d47a593021f72072c7110fbe03944bb87a5118711843d347a58f4a230c28085950fb5230e3d288c30de617342b087db12e21f2a461c7c1046203ec25981d108bd1e963d285010a12141c4cd87bc8f4b08cc0e885910da21f04259872381f6117e350865b099e230c0f440e592ee261c4c7845b08be1eec3dc87090f3e1edc39285a3046611b423787b30fea03943d8445f931e116c4c3897708be118438387230f561ea411985a30f4a1fd43d185070ac212e42c886d70d5e239a22fc98f08b6261c4bb87e30e2e1f943d687330b4608cc22f84630fb21fd43e880e58a0e164436880e50dad267625f811d87a619ba072c6af03a212e433783d507a6047427785650c5a000c0b180f101c9047608f811d0fe5263e4c787de933309a40f3498f931e1ed2472c8e50b21263e4c389770fba263c205872e931f263c2abc32707c2242c2ab84dc931f26644c786f50c2a22c4280899d12f2158425c84ed065a0fc41fa80c3092200341d4832706a12676280859104661c424c7c4e7131d26664cc899b03a21f34386898f04661bd432e832707c20f9448580350aae07a407784e493371fd4416886f076e030c24849998a02266437a86150a1a1f3438682330b212666286898e932f09b407b81e4932b11843da499387c60f8401a84d503ce264613385c4931f17344c085610f950fe63dd879d07f21e324c6c6190df1262e47b82af0432048445a89669313142c2ca49878a2e16524c2c2af03fd260e37985cc9303168c3e9497f8a1613da4bec7e30f760ffc3ce453f899a1fc429f860c92f70acc158861e92f3168c3ea49778f2e25d620087b492e701bc40049718a2216524b7c1d10cdd1e3e3c7877f08021dea3c7c3fd080e1e3a4b6c66f0de521361538691109a17424b5c6390fe108e64b58239045e1bea4b5c70104661c724b4c969044e08cc38c49698df6087437e469184d21a424b3c1d703f925963db842f0f51258e1d483b306ad2586152826b05ad257e023828f03e52576114823d0df9256e3a2853d0e81256605c80d692af06d40dc80ec92ab04e427f48a78972229a4a9c7b3085e1e9233ac9110ce9254615382af0e6d24462e888f71221252e4a5894f8fb214f43e3494d91ee1d1a4a5c7d912861f1a4a4c8f9128f14f426549458fb21f1c3bc826b114119d63a786750e69250e25984ca91ff1f4c29e87c091ef0abc2e846f181860172372c32306a11b7e18c83508d831b2c36046dd846e088437e46d588161eba366c7af085e1e82365c40b08061e3a364c6c708ae)) (q (ReplayFast.packedGroup 6 0x9dc0f2817d05ad26d61cf84ec936709ec2ef82d6935f03dc4d94899842e0a9444c49938a26166a44ac1211129262e4d085bc92f304fc27f45678ace18a215bc39d084102be15b81ff015e1742339c37b0b7519ae014807080a30adc02881fe85bf07d416f81f686c70c0c1b1460f8cd60802142c60f0ce60a12495c2b31255084609882bd04210ad615a892f0b9d24ee15481fc901f142407d880f0b21237625a84b70c0d234e2fe8866917f0d544e183588aa703f446945518aa6154400c4299852e0a6400c489b8cd6163244ac6ab09dd184e309866490b3044426f47a584f608ac07d87a4909b09fc06482dc8f4b1a8c32e84cd0d7316240f240b9817203522aac555099519c608886618aa615440f881f501420062327c5cf0c7b046446e4281850215242de461b896e074c33745298486082a291c03703aa079a25fc95f103510f626b84d90725103e2368882879b08cc33041eb8b5e23d421441a3861e0f820bdc46d0b990406016804881c71b442c840df80721c42043c0df020100e6071801b007214a2037c5fd094d00e6043864f02f618f413881d103d61b9c370865d0c361bbc41281e700de097412f85cf074603c401c80ad034618b400e80030ca225e20f5c27103a223342de843d087e07ac312860d0d720f342a586bd0cb2186c377825d04be173c1d180ad03461fc21e6c1d1081e19741e681e7007226d2207c6710dea148a0bdc63d0f0e09c40e8849502f61b9c370865d0c361bbc41281e700de097412f85cf074603c401a8029015a068c316801d000618cc32887a702ce105c25f417b8f0e09c4466840f1275021e13881d1092a193c2e886f50de61b8c32088cd0b7a05ec12e825f010e18f611582190c79021e043837f0c4a1ae4310865d04e2074435e882503ce152c07880290a4e000c3d283cd0881193e15782a70c7b1d1c3b9862b8bfa20ba291c25d0a46173a311c3fb0f2d14a607187db13b208cc13886610f82074431e88410dda18aa071c0e30e2109be116889481c709bc00d8623109a1f743b9822b04d20a9c0e885a50f4e11b423788590cb2196c30d86ef0cf6097412f85cf05ae105c0d181c50c4e1fc429480e30c9d21662fb8595045609a40e886910f8221644e2484d909a1f72319c44507c511ce3198472909b17f42d187d303a220bc3a382af043221343e080fb096617f44178747055e074444d86590cb6189c4eb89a90f2d226e0e881e9006a00f42ab8786909b17f4417874708b6168c3e985a50f4e11ac2ca87970a02142c1f887cb065a12e42b088fc8c4709bc00d8623109a1f7242cc44f132521362fb8773054e09a4115884d0ba21f0437a86f90cba22c430c88f305ae053c0a585950a161f2c45389808c4709bc00d85fd12e21f2c4c5882f0e8d09be13787108aab1a94311453f8aaa2162137c01b0a7e09ba2abc44f07c514fe22d87db0fba08cc29f87970aae1b442c885070fea1f2a2abc1d10d42155c3c385a30fa616941f887a706760f2c36287ca8aaf113c4e983e10fea1f0418788bf0f9514fe23589d484df14fc00d403f83a209bc01f453f8fb61f74119853f0ba21bd430a85910a121f0420489d30f0d14fe2ab865b0a7d155e11986d10de616442e685070a12100c2af87cb0f8226bc3cb453f84661a8429f85cd0dea18542c885010a1210243e085570f0d14fe119889b00de0acc29f89d988121e1a29fc9d3130214fc3e049d787a227562d287a693a7113c4db49d1888a26da24dc49b05b1273e11b8524928310ec13a85be926709cc2de401b80361cb2443c0ef0a2e250200dc01b0fbd019632e861903ce019416c401b80361ed2207c1d10856103c1f1825f006a24ca136c65d03cd006e388826d0036221a4e3c51709bd21de43b88cc938b1e1c4e0c2311129268643b81e6910f09c40e88231110e1b9c32e89a103cd221e46682b1886e1e1a00dc26d0b6e006c30189b904da0ac423087a703a208c44e3846508c2116c3cb89c507e20fcc1578747048e015c2cd89c1089601241a283e4856309b413881d104620ac437a86f30cba1b8c44342b193720ac413649cd8a16166a158c8f70ba2074411889c70e8e091c34b893f04e207443e587c111061a0415885470a921832434c22d10d12696288886e918726942e8426d84da230c3ee49c9854e1742461c01b137217e446186f90c32268c3b949c3874e0f1a461c9c3118617424e1c2a70bf21dca4e0c3e307c226ec0248307085200542d7836f875a0dba4dcc9b90f6914fe2b3853e937f04f427f49bd826e082a4ddc097005e0122493c1d1124d14fe07d85090a7d26be286886e924f09bc49349ad86fe1832327c64f02cd226e0e8826f113521a60e8886882f709cc2de817b04b90ac615982b10fe1006e00d872c930b152407c492583ae2612292c2a7038101ce12e826103be01ca0e0c26b019a0b6200dc7df003608540e08231003501b621b89248037006c03685250e121c1c4d682af054e1bf438089c108161c22292c7b5003601b429289ad0f4d14964de852503a209c44d7842f119a1b9c32e81e70d7a00d420589ba935f102c3d449ad885e118446687178d1a1742292c9ad0f0d006e00d871704621492443c1e7006a233421583e28a4b19b400d871703a201b413885250dce19740f386bd0f8e00d4444878c8a4b1e3438b88870fc6) (q (ReplayFast.packedGroup 6 0xc3c280832b053a005403d85ab05a20b3c56f851107f316ac2d785a5105e10a447c85d90bfa116c24387dd11fe0fe42e886f50de61a8c3718ae1899616ec561cac30f012b7e2d98021053a0014004832b002a01ec563842895bb25a42c84ad38faa1f0c4a387e093db27b456987e093db176c2f087b886a70d4c4f64adb8faa1f0c3e687e113ae21f42bf4ad9902e2b5e3df85610f792ae655c878c95ab1e6c1ff87b895a717743db4ad1849e07c22e9c7df0f961f4c3ee87110f821ed43a38561024217742e944658fbe1e5c23287b491c71f7c3e588e30fa523e647c87bf09721ef2567c7df0bba1ed2566c7df1597177c3b94ac7890e2b1a564c7df0fa61f0425985d110fa132a563c4770fcd2b1621b87b4958710dc3d74ac18fb610143da47ff839e1ffa55fca830fb92af653884a895771f3c21887a2906b140c51188350b212ae620287ba93d710141fd87bb08ea1e721c0c11f0aca13ba1a9c9eb0eea177c3f14317862e0d4c1c0830c83bf077c31349738a1e13e2035c06b12e52a8619d8aa0956f1fd4247848d00492ad62868a78951b1ed421787a68af315e45464ab384f60b62558c7f507521b7a557c2bf057a0092556c5750ae60092321c6430c412aae1208914911f09044474a9784d6070454b867a95530064553c32907c12a963718920954706440e54aa18a2a13ea54fc13d058e082a21ec1f503e6065421e84ea935b044c4fa84e2903706b40e545678ad2159a275c28f1035009e2ef82a909d612ec013418184f6177c33e86e70dea26cc16c881111b206040cf808d13592a7628e8a9b8492166a54cc23b04521cda0fec23b0ee102e625780b9094d05f6096800a804f09ec10b81cf0b9e1bd437986f90cba199c371861903fa07fc46c87f702fa079c06d808f06fe009a471c56111c6229a54bc6e310652a5608281f08a5b1a44258885c84b71bd437986b30c62096c2964a0b801a0d421aec35d0c3d061e0c38a0a95272a4c38585070f792a4e28185090e192a463e285090e292a3e0c382848fff141c09087ff0b212a3619c84fa951712c428184ca8897112c2238018940f12cc5034a8987660edc33f4a8782222164270838f13e92a163ef82a90ee5292610784fd149213e2541c7db0bce1ed2540c5e90ee529fe016805a94fb06e409f4a7b889a114400c45d38ba622cc511416f836605ba4f6c9ed0fc129e619389b709ba1384363839114ef065c00c4a75875a0c2c1b6482b8a2a20aa539c00700b9295605d8a5494e3026c06a4a6f886216ea536c47d14d70cdc1f84a698ac21caa533c2290e3129960628a5e8cd7193430440ad883e1064056866a840b0abc0eb8204826304c44494a6391aa1a345094a61918a23ba52fc4770049297634689c894b71bbc31f85d10b9a10640d4839d0add251e259894694b31c6c0eb87189147085c4514a578eae03ec37f4a55806201ea529c71d0e321c6c528c221054a07023bfc5050e2101b6036877f08621e7a527c3a507020f1a526c1310415292e42e8690949303044094a4783720092507c05907e500e60a4803881bf171c06f49498442283a2bfc5211291154e2a085528afb15f4011857e8073171c01c40df83c2037a407c233101d273e2f289ce8a4b17ac29241c18bd607024eec22b13b9268e2f289a2915b12e445649858a0a261240ec5df11b10846122821081d706c407540e981d22072442c885004929160eb8200948708fc160820a94830abc4b34907800a042c4834a3f800a012251ec907141a00144e24a3b84e2262a51cc03d0436079a421c2710b791ac608c88428c1f183c3584a378be6165251ac21901f61a2441c88f2946703a408a4a318dc61fda3d2c27b0f4a1b9c2de42dd825a082a0e3c2d905ba06740e34a2f800a039c4834a2d86320f82515c2c1112528a62b68817034a288a513c6a1099524e60e78938944b001c024417f82fe071a511c4b109dd288629e84b31142133413380ef03e1287e21788ee943b039c08a4a1b855212c428281210d5a13ba50cc08d05b1285e026885e8c27088401e827b039e184c5074a15807a07b2509c26b0b79284613e82d6941f0aa44024a0d83ea00b44834a0b83020b5a0abc21302ae0832504c0c705b1281e29e84cc940b270c16c4a0384321a0242ac3d112da02a20f4c4cf0b1207a20d5c2bb047e004c50080970136099417a85b1035621540f84a01847e07ca4ffc26b0e6927f639a876311d21d6a4e2c20f138a08324fdc007009527d60fa81f1014227d24fcc1f105120a2c00c49f783ea07c426f84e101420e3c4fac199003127ce289883c93e3093c00643d587a60f5204ac4290b6602cc04a807a89b717141f384db03ed27be3fa882d0186016a24cc499092e16fa24cc6ed0c3212620cfc5cf0746029c0cf87f093db27ac3bb85e30fc927ae2ed85e90ef124063bb876112021d2a4f4c0110d76152a35cc4c70d71279e0e7821703f9279623585cc93c70e0c1b64099813201ea40ec18d02dd203604f80d6900308740e7880d0b2103e60f981f7049e0452079c81d01f203cc40049e180b2083243bc8771049277e2fb859493bb09a40e8868093b711bc2e849d78ac2173a054c46b0ba1029e05380a90ba127160db814093871b8c33d40e181a212a206dc0e101b607921e7c1db079e19ba013c027100109de21885be82fb) (ReplayFast.packedGroup 6 0x17f42cc834b05c90eb622d8b11061e14043ee83ad15912bfe0f58b2d14af07ac15e8aff14be2bfc0f58b1b08b60c3c360824707c620bc1708a5706322cd258ccb330015295e5868b110546140428987df0ba21bd43518b1901de07c400d8a570e352c6e15e8b1a95ff2bfc0f5897911ea0e941734aff857a07ac151830f0a022cc457f8b05048e25e41f18309166b002c28e8b33805a2712582c8f9161a2b6c4be8b050dea1a8c3ee88ff09961fa2598c1eb0eba25e4586830900161454598869d00352cc6586823f146929a65348728965f08fc0ca4b2d85a2008c24983e3068a0c64595c3f5165300b40054b1b890e009257fc3f307e2009402b833d001525162d5806f03d6040c151830f0a020b3c16581bb036e2ae422d8aff08ea0d144a284ff11f22ca458a8b1a96530f8c413804500b925161a2830f0a020d4c3ee84ff11f2251418c8b2787c62c0e022800a95ff008c249834506322bee1fa8ad380ae002a0f5c02103d52ae60378023003e23d44bcc979085127ae2b087ce92f3253c1f145d38ee617ac3da448991fe1f4c3ae87c10ee627ac503406f8b6601ba23cc51312f10fe62448b250ba21bd430a859115a501be2d2806f06960d1414e85ab07f202f42138025077211e4288857c88f3109c1f885ab017a0b3c168857d09ea14542e98479041d174e172823f0ba50fe62d5806f053a0a8c18785010852031416882cf157214441fc8024957303145638024875f0ebc39642e585ca2ae24a7c02f15fd11e6018805c80df06dc0dd834b068a0a8c2d585a509fe11e44a782bd00de1764586859915730b8c257406f861e1404037845b0a3a2c4a037c34b068a0c3c280851d07e22c4c0378464929f16942d58b150b560b2c1a281b7037613fc47c85a506960a74151830f0a02241428e894f08b6174437986e30fba25145448b0304ce232a544c8ff0b79253e214894f094e12a42c980950062083a4a7c60310d628d2482c5a50b5624143f28779129e2c944f5c7ef142511e62d28345036e06ec27f85ab035e0d2c151830f0a02147c1a6847907fe2b6c4f580ef02ba085417282e30b2212bc3678ab90dde2c1448b85d0875b0eb43ed49eb91f20a8c56d89eb15f511e60db81bb09fe147c47c85a50b5606bc151850105960d4c544847908b62c6a544c50106a62b6c47c824102ba03bc23c89eb951227ac23a86d488f30fc423c4ab98b562ae2592c94b0fc92c8e04a84a8963f2834107429f802a005c14f41038b66040a58dc7dd128b23fc3ef85d10dea1bcc35186e3099616f43b6827b0e4d04b6084819a820704b40f58025036621b408184d901d90ffe3ed87dd075b176c3ef41eb818a02f40f541038b5e16ac0d981b7003e0eb40968005061e140447a8b1b07fe03b407781030a3a0f8c4a285d90b3207bc08b8013009125163ef845b11f20a8c4a24103875a007c0db81b301da001409688f507fe0c8c1a58b1b0b560c3c28085a5163e17641a9851f157e040c25780d300312c7e2d280ef08b623e41518adb163e2c842e886f50d46133c3c8c4030f212c86201879c963f0a8c2d28adb01de116c47c8475163a174437a86a3099e1b5258ec40b0f750ffe1ff8428963706ec1a289549633134c3e043ad8b660eb258bc45b16262c5656687dc962723e43ef8b0b0ba21bd435184cb162323fc3ee4b0f95321642586cacf0fb92c2e38587bd0f7e1d044eb8b09916623a2583c7cb13ae1f4a23cc7e70c02129a1d6c12d08f213641d685af11e92c1623285d08ba72afc202c01b0ebe1d44202875488f304b41a28009061e0cac14e89ed002a0eb400b800500f610a42d784790ba52c0e47c82a310d617643ef89458ba21bd43518b028ba7116c01281bb054614042d28955128a0b2c582851d022e219c2fe85d2960b00944aa88f901de00142808b050a3e04145448b070f8a1f1c2ed87c2960f133c34f872d11f62bc43134a8991f22b6c4f58a88960b016c1fa49eb88b6133c34f86ef0ba227ac3c64945837625542d2845b01de0a8c28082bd160a045c28e8b0706a623e42d28a89128a133a583c7870b4a11d455f886895b72b6c3f14b0591f2116c0778501020a147c43585d9128a2c0e26787c0928b169434f86a50dde1ba42e88905128a1f92544c7810f221f1c1fd8ada89131a7c35286ef0dae17442c887e288f3001403d842908f212243c743ad875a27b606280bd08510eb6012886d036603b2096c30f0b660eb42d58345064e0c8c2d7802100460b4416782a302590ffe57f83e2825b0084002850107c62bfc5448b011606121c23b812d13da0ffa581c3e316020fc4096851f0c5627b641785d9146904b6002812d048a017410743ff8b4a25f44f68adb00361d4c1ff875496032bb4023810900312a2633f8a89076210a257fc09700f52bf628c8ae78fba2b7e5678a3580361d721d7c7d30eba1f043ee87110e8e14f41388a34875b2b7c26c8ae7075a0ebc57cc9c715f12bee1f887e705cf129c17384a895f30fc4311c6230f0d2bde53881f68c47188c3ed4af590d21e1a579c4b909dd21a63ae87730e5a21a43da4af18f0e0f243cb4aef8f0a12e43c14ae795be13644e38adf0b562b1c5734aed89d62bae11f81f095d31d4c1e4875095cf14342d7857d068a0d2c1dc4ae5868a0fc2571c34b09521f9a56fc5b30046008400480050546)))) (q (q (ReplayFast.packedGroup 6 0x147c540842307c6011412d807709ea0edc1058583001607bc4ab425b93de1b0203bc67f001500be1ff802f00ed045656c87de805f0ba42af829d11220ffc5888115005e116c23a87dd0f0e1f7c2e686f30dc61e5c54483c907f61d7c3e187d50966096a017c34b159a10a42548b230c020bc4002802f0879045628f82e909ea0cac1a28173076e160c00f81b509260fd42448005005a0452244c34509260fd43ee83ff0a02002c07680ef00b62b7411f848885d30ba41fcc3ff00ed0ba619580170a3e0d1427f8a1d053a22441ff834b061e14041fc82e905d600bc214845b08f611dc3c380250fbe04f42048afa85d7002c4aa8b2308f6297a174c1f503ee0a7c17582e9095d0fe61a283f9163e001459587e6963f0cac00a804a87f3147c1a2832b002a0a744488115000a2c7c3f3848b15c9045600b83ff16220c3c2808115032a07dc10a8267053e2cbc3f38ae508b61f741fc85bd0dce1a8c4a38b24963f002c03d8955004a10a424387e696371d3c1548734960311ec566412d808e01142758019025a002a57fc27104c522ae3bc876711561daa52cc94f03ed23ee47d8a5894cb100c3cd49eb87f216445328ac70da21b3c35086ef0afe27ac2e64ad995b22bee3af87c30faa1f843a4853d11ee21f44a14ad992ba0fe42c88ad90da21a844a34af9890e122c571c6c315bb00944de800a95b70abc3a24ad98ec20abc3a5494792b60abc4a34ad58f8e1f643f28b250fde23ba566c34b094d2b263b087cf0fae1d2c2b087f8928f251c3ab495b92b61d024a3c9470eb5256e3a2895b128506f65808b0282e72b943f3414386560a7400b8429012a0ee40598005004a050c0b981bc92f310a425480b312f12b1e3ab82a70ed92a0657286c086a70d4c3af8775054e2b6a532c75b054e1dc252bc75f0e920abc56d473181f61cc251ec445112101062d9804093fb1f2c2b087d292db09340f9475388ee0ee2374c3fb0f851a9626586a50dd21f7447787d28e4f1a8c30a84cf0b221d0410e87268cef19dc3dc87e10bda1dda33bc6770eea17ac3db46778bce17a43b540c58cee1d4a020c041084603123f4c7df0f6a17943b941b7836e1f7a22cc475014a11623c4c2431479029605180a503ed1c5e12081f4818b1c5c19380c48e2f031426c834515f1155627581f080ef01dc20487510f1a037c38f43838e5a23343ae43218fb62a043ee40c58b5e031205ec0c1017a00ce019800a859709c4135871c818b010421185ab00820314225844907be11141c6842b05460c3c2808383063214742888b0d06420b2c12684eb0d3a07e60fc810900150b2e165860310d5109e21387b90bca1dda213c5df0bba1daa190c01b0eb61d5c3b0853d06410e0e0628041068a0fc422286c085cf2c442e985bb0dce0b9635184cb0f810b8e55f8b110fb61fa426586a50dd216ec56a42239622088a062c5a501890afe2fc882e836f1dcc2f187da818b010421582a3061e14042d581b7018a0b8c0128ac708ee144458682bf0fb90b8e215850105c614443ee88f916220a8c1908acd159e0af423a875d0f822bc43a381d70aa90b8e3ee845b08560a8c58883ff0b761c5c3ef42bf91fe0c820dbc30f00820a741a2834b112216ac2158501036e0afc28882e2857f0fc42d5842b05ce0024151850116220ffc2dd83210dce1b8428a86a30dde2c942e885cf0abe0ee427f8025027e02dc15f8601095a11920dbc041068a0c3c1a585ab085614040dd81b709fe0b94171c7dd16220a8c19085d9159a2b3c25682e30b310c8647c85bb0dce1b8435186ef164a132c56b85ce85cb0d141f882e505cf1e2c3cd83fb0fc10b9602081bb068a06dc27f88f9061e16ac21582a30a022c441ff85bb15b61b9c37086a30dde2c942658ad884471b8c2dd87dc808316bc020406f84461642020c5b30b4a01bc193804085bf0ffc51a404180de145c02042d1961a1f7c2e886f50de622c437187b5040e0ac63eb874b0f9e23a438a4207856216fa0d9c9450fbd040e56e8076808316ac1038041054606cc22d810307fe140439687df0ba21bd430a87db0b2208743a34103820601bc02085ab040e06cc4b682d1004613641a5832505be13ac24982e503e10b7e26c83450636002c1fa802d05bd0a6e3ac89fd0dfd081e037851700820af44b68207163629943f34207808206ce57287e706960b9a0cdcaed047e0e0c0fa894f085101de3af87e301be1cba020c5a512da16ac1678103035e06cc03784d900820c84194800b07c60114021829b03360062020c06f0a2e01dc22d896d0b560b3c0db81bb00de0a8c28083530082081c1a284ff14ae1e242e886f50c2a164428d8238840f16ac08182cb00de0d1418d8afa808316ac03b810312da0b3c0db806f09b22b244b682cf036e008c24982cb084e136458f820706960c6c300800b017201040194ac985962c7c1658207068a0fd203bc96d0b560b3c01188f50852253c1f1807693db100c3a949c784d61dca4b6c02111ea27b203bc5ab00de136408182cf004623d4214896d006201dc1f989c701aa2b8a55cc1d104d2097a4b6c31b00151e263c4875f0faa1e643e6872f03a20f2425c896d13ad295e3c6879d07f61f8a4a2c72d01be1d721d6c77113ae1dba037c5b300dd07ae2b085d480df169403781eb02060a8c2d5894514ae0b4455c8aff075a) (ReplayFast.packedGroup 6 0x109c3f287bb0bd61de203bc0c500ee05cc0038309012b025412a4173863205ca173c09914b101de06282e7063201da173c4750632188a14ec29d0fc61dd42f287b6853b0a742f185e10ed50a763dd85ed0ef107e602285d0832327f42e6414388121e32096c7310e2903162d9802e808b2a143a3402f8b4a00bc28880450b5600bc28e8ae7018a050c191802f0a3a10f412684eb0d3a04b41ef81f9089504b60628143064613ac017824d07c6011c00c81f1031a064409640c5805e14742d58045018a2b9a0e6c3530ce903162d58045161a00bc28e860310d61f7c21e830f0a0216bc4fe81cd018a19d422d8ae4839b0bc437a86f90d4622c430c829b020615fc1734045805e14440224145827a082a022c02f028610f42d585010a3a01140a282070c561f7c47d872d0eba1f043e587110f2e1d1c25880fb04320abc402845f0cc905162d5802f0a3a1224022c02f11a600bc0a18633008a011c21e8a3d0a3a0d2c1a285ab00820c3c2808b150172164c3ef85af162215f447c89fd084a1d4c4bc845b08f6173456e86f50d4622c414d84cb05cd050e2d5802f0a3a050c5738207086d050e017843d0a22147419588910b5601042808143061e1f7c5868375002e07340cd85af162223e417889fd053a2a242dd81451586024413984cb0d3e1bbc4a685cf0f6a119c4bd42e78e820abc585429d8dce1b8435188b10dde256c3fc829a83372c3414e885f0a5201e408c8a1d0336116c2d788e2839b2c34301886b0b5e23e43ef82f10f0e0d6c1734143805e10f4288851d068a0d2c2d580410a02234c58a830f065612643ef8017039a16bc2be82f10286116c58b811501a5050e44881430951126600b82430a52234c50e829f03e1124e48986f50cce24943a3435386a61bca244cb15036511de06f872c884b23d42128021074a2af222cc24d0aa910f628b802e886f1e1c202c3fd0f2d0fee200879687f3174c3ee413f827e1e0a1dcc78706b72b143ee413f827e1f3a017c5a5005d0d4e37182fa805f16ac1ff802e85bf2974325402f805e1f6a03ac64b0d1a2352017c5ab00ea00bc1c684d9068a0c9c28d82df06a60fc423a8a3486a71164572434d8242240a165c2cb04b61c6a17dc75d0c961dca03ac5a500e90bce4e4877285e30ac44598ac885cb014c49241038eb61f5c3d98771139e1c3a03ac5af0b5600bc03a810285c705742e742398dea1854587410387fe1364280850d0a361f7c4fe87db05e2040c10382e315ca116c472821503e225a2103c47515c9040e178850107fe146c3ed87dd0c020bcc1038103106e08e2103c2f10c020bcc1ff850d064e1f7c26c850115ca116c1728675042a1bcc0f886e3040d0bce23a8acc85e30c9c31140758b5e16ac017804100ea14042868ae515f20854172c45b07fe1f7c4fe88e50fb500c6018800a80eb16ac03a802f09b20d2c193851b064a0b9457683f885cb18043f384af07f22bdc04e80b88317265c3b141458ec21d5421b875081c31d64153876e80eb16bc2d5802f00820c9c03a4079818601e205dc2a90e9d01d628d807480f302ec214407585e6008447a801f09b20d2c2868325028a0b9407085ff05c60bc4214807500f202cc00c800b05f6062c07642f38a360b941ff84d906960c940708aed14690bc624587e685cb18041a28b010fce122c1f840c5915623543b080c50ea908e611c801b0eaa1c6c3b187350e9e0b9413d82a909310bae153875c85d309040f842e58cea1f7a171c3ff064e146c19284eb0809038623d80e085bf10242ad41a184c6097c0d0816684b709ec3a74255869612a2103cabf04ce1f7410387b481ff190c07f42118ee60a943a341ef83de1ce2017c5a5005d07be152876482bb1d1c157875c828f09540ca402f8b5e00ba09fc4370f6104ae3b989c90eb9034e3a388f70eb903463ac88f70e8501263a3872d043a079a017c041061e140401785ab07fe01242158a3d15aa0d1428a88f913fa0b8c11186f3122e1732024c0d10b560ffc588830f0a0204ac28a83e311f204fc024845b0fbe27f42e682e50de9012628a88f906460d2c1a683ff16220c3c2808979159a12a41ad88f50c02034c17882ef05e6008c00c817d0fbe01244fe8a57000a051c0ae80ef0e4e1ad437a852b0b9e2b6c3ad417d821a07c20abc47507e104fe0ab813f005a180456684750de104ae06885ab07fe0c3c28083450a2a0f8c0be83f107ea122c2438b2b004a04ac0f78a7e82d305a407641ef88b62be44498215120a27ac1a9417d8a022c144be875d055e0a9c3b98747027f055c449802d02f9045643e894681a316ac28a88f9065600541ff8b11061e140403b80d108b611d43c387df13fa173437a86a30f2e132c37440d18a2a15f41a2829d06960ffc1878501159a12a41dc84290c0203440128a5504221f7c4ec8a5680ef2b043c3402f808216ac017834b068a147c187850100ee07bc51e8633027e13fc12d897908b611d408a8213005a1bc208ac3ff022904fe1ff851f061e140409f845b08f611dc012813d022904fe1a58979159a12a447a860101a60bc40118049000a00b4106813e83df0b7c03bc02f06460d2c28f8077147a18cc0238045003207bc27a825b12f211dc2c181b500160424076425b876223d20f7c34b068a002c1758109084a2b34254860105e2223203bc02f068a)) (q (ReplayFast.packedGroup 6 0x184c2fe88d30b3e091c12887cb0f821c4428283068c271d743e087cb069a02541f883f3009a0cb402082070be21e1c30987df0ee61d1c10887308d6f075c10b86b68e631c9c110872d124a218433487110d5e141444f434d8f821d743e58095069a17f40208831096202541a685fd0082167c10a824d04a223ec578872d0b1a2104395c6bd0e210d363e0875d069a1f2a393c26b03a212fa225c1d7044222921a6c09500820d3422585f10c27166c12482430911112e020859f10d60924225434d8f2e12c404a87870082081c2f88613107a0d32309c7df0ee61d1c309872c812b16ac04a46f78f961cb43a3871109621af4282881f117104fe3368786812b10fc0e0813f03821ed43ae8095091209240cd4095842a090c127840701290706126825115cd04fe10a813f0381149632586ed0c321492378c63103011ade0c086238cce228a25fc22d007a09b61368180887f01042cd41c182e61d643e787d10f621dbc070843f1386070204ac78b0f1a07bc3818765012a198c4e742078b2a01062d2804080af015c4e2419b8fd21e1c022886881e717dc43540418f9616ac0798041040e066c28c8501097e23ec1f885af065a06cc2ec8599042a1d743ef87110e8e1f4c4fe82af097223f225fc0f3040e066c28c8ae70c561222020c207033601040798437018a2bf20cdc0f3040e14740cd84bf0b562b9a25fc0c5005e16bc2ac419b8b56066a225c4b10eba2bc4388872d0ee60744525419b840e147407985010336112c1f8832d060f1f0425883068897066c28085af0895066e0798489040e18ac0cd444b8c461f7a183c7870e221f043a3872d01f60b8e01e882083372b9c079c5ab0a02066c10383070a3203cc02080c5161a16bc17143078b56081c183824f01e616bc2ac802f018a0f842cc8447089612fc30143078b5603cc0cd85010b5e156401780c5161a0b8e3ef89fd05c5066e079820704861adc020830703351ade10380f30b5616bc2ac802f018a14043ee8b0d0d6e1f02171c7d30e221d1c58482e281e7081c28b80f28c4727f43ae87d30972188a079c7dd0b5603cc3e046e996520652079c2070a3a081c28085af0de2234c3748b1501e51bc62d78501161a1bc4079c7d30fbe1e1c38880f30e8d1bc62d782070a021ada374c2070a0221ac2ec86b78d6e1f7a311c7110e8e188c44a434d8e221d1c31187730cca0d32361c24d11d91ade12186b70fa51b06073800a8d6f108c35586f3114e275c08c82a30a511ad6003805a8d5329a439946a58f0a15843c644bf897e05f2307c1d70c1d1a76029822504011a2608984e28ce71d743e586718ee61d1c1a687108cc31f243b88745069a1c3a21ec2970c9d0dee1bd843c8cab08bc3b9464f821a0ba22c0c77304d21cb21d8c3b507620c3400545378042007c2c040ed8a6e03b2177c24b05dd188e57886230e8d02563a8809512ce1ce231ec1d704e2280a311c1d70cdd181e2048782840f081c4dc45e588161ec22f0c4090f01081e3ed855b040e164e2018796840f081c062457f843a22722bec40b0f6902761a580b88137026c04e81f28ab71e1c20487da83bf269c0ef86068aab0744313450d848a13c616e86c3001513663aa81d10e49071e04681c6834b288c0d285ce89af1524499443f8eb2192c3b743cf8d561bcc453863d13ad03ce29e84b111d21aac35086e3079e15fc18988ef062210fc07944af847e082a22fc9850fde117a24cc40b0ed511ee205875488f3102c3dc41a789d60be20cec1a7102e06740d2815088bf152413e85bc88b308fc19b8333155e2b8a08fc11f0ada288a21ec37f0995109636d86190da21b8c13f8a190b7d0e6e37186a10a8e19cc54541c5838a28420c6c18d14650c4e189854709950d8e1cd836288471a843718a20875f03ec50343758ac21b9c37088b10dde193c579435b80ae0ccc0054353847a1c4218fc7cb114e1f4a183c01713590bc635b86f685df044433884e285cf135c33042d18cb61b8c42188250a76201a158c0c90c3d010626a804084471aa42e7419b88960f8208ac4a705de12a207cc6290caa0722062c44507c1012e11387fe805f0104288802e808316942d5804b008203140178ae50a3a10ac18785010b6616bc07c81150bb220bc43383ae822b10ac07c8ad504461bcc0c8846511a6251207ccb1111f21f7c58a89fd04461bcc2e786a5158d00be017804b15ca188a062c02f0b6610f4183804b07e210da04cc9510315025638181210e7100be2d98319005d01ee25c84f080f31c443e587470242238a03bc7110fba1f043ae872d01f608c443b404b8846010602080c5000e002418480770b5e169402584290b6616ac18c809500f214742888ae50afa2b9c232807b003e0ac203cc3070612001c26c850b0a322bf42be82e7003e01e44228465056101ee03d894f0132004c07c404b8b5616cc22d80c50b5e01dc004800700820c3c280831906a62c34168851d0a221f7c08a8ae710d6180c123819b0026012c0ca411596260bc408a819085a3140426c850b0a320c7c57e84590f121f7c58682f101a61bd4458829b12a2271c168435388ea0c6421b42b1961a00241588511028214a451a432b876e160a158c307001211e43ef830f0a02064437a86f30d4622c437182b106362c4447c8ae084ab09544a1872a84ab250c344870e82e7) (q (ReplayFast.packedGroup 6 0x16bc53a8538823b12ec08e41398272255c27c48c987e211f41f7c3f507de0fc2460ca7b1551228e55a855a9063137c26e8113065200622c1c04708a20f8a195c9570656160c1da83f08d1b228c1f843b387661a32287c50f150d05660ac82fe845308a43a34677955e2aaa309c17d071f0e3c1c883e082fb092c4af84eb02f9123e2f98830891b1234247833b0c26009214ec6770b420a7245dc3e107c60c8c0238018816b02d453f480b8dde1ff447b88e7124915e60268846859323a44058226858f0b1c1648579004906a62e681a90ba122de28b893f064e261c4f88359094626da41fc24d107d22d612181f28b3b0cec28887f509e7258c2ce4227844e0484520439f910615ac1cf84f281eb03d41ea866e916708bc0c048ab8bce287a453c5cf131a26ca296c1d10a5922560e78894914b0aa410b81cf04d91f5e1e286e4895716c43eb438d870e0e34255474b92021d840eb874a87df0fbc061868c91470ecc34680c307e9214e19d88bd134a0eac3c740d592fe29f427e409f894e12b404f80d4907b17f449b47ab90a616423a8c46105bd19e62d887b283171cdc4ff874a8133062c04c8b1a8ceb1cf41548768887f1ddc218876484b702644b34189887e096c4c541558b7616fc1bc8085151d02ee33c86ef0cfa199c33a88e70175015628e82a10bde166c12485f700aa147441e859b04920a842f782150bee17e42ec875107e6116c2d185a703121f7c030875d0e5a034c37a865d11f605543b94751809a147441e859b0492085415085f70bf217bc2ec85a30b4e062647d87df13fa06243a7c9131636173a0c4c6f50df2199c30c818901761c6439b89a30e690626392876b03121cfa216c0450ea21dca0c4c2a90e9d05f60be801882ab08b44cc405593de20b43fa802d00aa06242488963076e055455043e982260062036c06d0f561ee4216878a80c7018c16c426d84f609b218bc29906460fa2158c2d705b2070c1584283866a0c5a09ac915026a29220f1c6a1140e03d42a986e3096623bc450837b03c60a0c337862107aa110244fc24d12bd22764c98056912b08b415489490da7199c0c0406f85521b4c03744fb823213ea449c5430a8a1882448c23d0e0114263ed85090f810f3613483cc8aab12cc2aa46138a2a184a446ca930b2115e609a8578911708b421f45098a121c4243ec23514cd21b608584e28fcf1f9c3ee4869868e057a410c33506191dfe45c8710826704cc4b94613826613ea1e1c77f0f950ce63ee87730e8e1ed43cb875d0c26294204ac09506720f0c41048598a262a6a422c53b09ba2c4241bc75d12ce1d1a27bc8c90b990ece1d983b709ed06d60d881b509f11e763ce873312721d32410c35702aa166a40fc3430951204e07d8710900f180c2ca452b8d1a21b440984f885e314ac17885ce8f1f13f427b81b90b051a3627e8a4709ed025627c83b509f9015e02b843708ea16cc04a42bd8ba21a342de41c1839e28e20cdc77313fa222a02bc5ab0f1e16cc04a848b090e116c0cd85af100e169458680250ab2070448d859b0a0200bc03c8057057a00344de800b06660d44527830c900f066c2d985a5161a24fc0d9c24d04a206ca3ffc25112191f9e3ae82710e591a963528782822f045c4ab47e5843622ea3c4c1210e011e0602c80248737073c1cd459d86ae0d541c383c683371f7c0cd859d0b66025422d87e901a61dc637a81ff8cce19ca0cdc59d0b6621840cd40bb83fe249405d459d8b661694301859d10d612222cec5a50c0616722cbc2490b2d1676124859c8ebf0b0c526475394361c423a8c7470e5a1d3e10b889c854314742ca419983320a823a2c8b70b9d1cc64d085be83b7076c001472982e61732318c5190c611bc6124890c804f073c10b8027039e0aa410b86f08e4f0ff43c346b7848624fa013c02712750d363f4834c897f1f04460871087170e2c1e3439b84f612fa02bc00500ad0a2e2ed839a83570a2c0d5466185521ada0fcc5c703f117ae2f58a9689431284505445f8bbe117a03ac5df00e90b7e2ef82de8c47140c514403983c200e208fc505023d124e19b8ab0870312e41c0443f83a228ea1d6c1cf11450dde0e88afe8133096404c4131857a04c21b1c37706c50c2618489e286b70fcc1ad83f0869b1f7c3ae8773054e2bd204ac5a50129081e2f78594812b010404a82070b56213c2ca859b07e6176410a804d069a090c2d787df13fa124c3ae434d8082166c2ca85d90b560d3412481b2869b025410383f3009a01042ca85d90b36213c2d585af042a23ec3ef875d13fa0eb4489872d0dea188c3a34207808210fc103824d04a20d342ca85d903650f2640588e8869b010451b4207869a081a1d6c9510e6e0eb445a8924869b16ac30142e982220ba204ac0950f1e010442740958fba01041e4887f0eba1dcc02080950f1e0f241a685af15e22c543e587df13fa235453186f50a761d1c0eb88590cc118c6088824f13ed0f263ae872900820f243968b150fbe2a6c06f43c98e5223ec1e4875915d21d3c3b1871b0e6a0aa431843c98ee61c9c1e487968e4f1c9c3c143c98e5a1e1c1e488fb0fbe0a9c3a38631842e06043338631004e279a394c34d0f1d1c9e39487d10cc70a9c39346618cce18c425c86608c27198c2254095812a1f721a6c041060f17c42ca4095812a01041a683f1065a) (ReplayFast.packedGroup 6 0x22943a380fb0f8203dc077822b05a6096429085b703c2236437386e10dd61bb431a88b10c2a1bbc31f861911ce0d7404080c9109a2acc049814b029a053c1518069063e019c2c8804d0fb6084c487850b027a137c0cc818f04c90d761ae841f083201c4236896a86eb1f4c3e084b307160dd43ee438b8c561dcc4ef844f0bee14042cc85a704920f843ae8711061e1a4407d883a86eb1f4c3e084b30c561dcc116809f0fbe0e1c47f88a10dce1a8c32e838b061e0f9401a81ed01f61324388824910b20dd43e5438b89a2132c07d850115361c42136c26d0b560b963ae826d013e1ed4203878703c216dc10a83870f4e0be4217824910ee221c03b426d8eba07440f08773042a0e1c3ef82a701be060413682490cce1d1c21682e500be1e5c05d8898870f16dc58a809f0ba50d66193851706b20d541d3838a852f242c14b890b022607dc485811308aa14fc1ef84e285db0bb440e416b82d614e21a4ca25147e2caa183c1cf0552272c3fb42e3886a188204fc09f0a2e0c1a127c58d1082270205ac01914f6129c1c383e0813f027c2f880b511a616b42d48971105e23ec2d088130f2d02d604f87c10be216ac2d485ad0b4216644b889550eba085405a886b0e6d02d63ca83ee813f11fc5358955060e14442f8824f0b320854280847f0abe1f0429b80250aee168447c85ad07e21d741968349013e234c41780b50e5a1d1c37b812d0f9e1c54171878a8a6f16a429b424f8be216b435388d310d60c1c2cc824f0a221f9c3e082150e6d1f9e2f8847f0bae0fc41f983490182027a39bc5ab0eba08443f387010ed21dbc39b876702420f44258889a8fcf1e5c3d387470e221f2c1e884b112091a9e2d085a912aa0c1c2f88599042a14044b189570f8223e458887110e5a16b407d84cd0d4e21043f381e49027255418385010f8216ac39687a7162223e41e886270d3e204c26647958e5a245c296c7730e2214b43e543ef8f261e543cd853d07dd258e2d6875d03a21cb24abc5f112e113d627a820a920b048448249558a3a0c1a256c6a10dc6132c25685ba92a312045074931940a16fa32fc4351261172628281cf01f6079432f86590d5e1ff445c85c9100511f623e87f48413082427f494d88fa120401244838906175a39cc73914de1cf2441c8830ad626d24a3ca49041523f610e81cf015d22ce15488b291cf11bc15685d0919717dc4b8448592e20cec2fe84850df60032464c45b0fe922f626f88310226042c1c648858182017243dc8cb09a5215e2fe897082af0cec0ab438b871621ea256c42b034502d6183884708fe17c41f88ae506920f9405a84ac8e772184006872992e222f4288833b090a127c1f846238516188c30f4471855a11c2358c2ab0b9d081637386e10cce1bbc3fc86b10409091619d88c8826b091409a42b1846e0ac205dc1fb01751b4e10b86d28e33171c39445258bba149212dc1fb04b50b2628382c880fb08b44734007800e01f2002c00500f9016e002805a80bb001402e443f887e1da236ec5910ae7141c388454f83fe146453c41ff8ae6153c0ff86318b6225122b9c5d9130d153e2d487de89ab215c38c439b8fba1f7c3968747150a1dcc1cd87868763145c53c438d88a2002a17fc6dd0e02089439b42f98fba1ed43ae8773042217ac3d341ff8b5207fa173c46b0e760aa43b341ff8b6215440ff889f03fe15442a785830c06165426a86c683ff153c2d7853b0c6207fc173859a83ff09341218b150fba07fc176c8fd0f0d0b7655d878283ff16ec0ff86e6835f0bfc0d782f8835b00942b98884805b251c275828d041621e417681ad1036120c55582dd02a6175c1c685a90a6e291c1d8802d03e9251e10582f7035a07c40a98aa287b7161c2dd83db099511761f5849508ba1c8c23241af835e2a8a4a1c5a90fa51c8e2d587a68c9316bc3d34043885e010a1cfc1cf09620864282872281f3141409086490cca1aac3798151015e047c1cf80f8927316c43ae49338b5617c454646d38da6279a48bc3d10f4d22761e884b3039e03ec4c7488b8b5a1d72406c511076d18ce2d887d28b3f2364452830588560c120c4c055111503163d889ab0f7500be28e85a5101a15640178b110b360854127825104921cb43a381cf018a18cc01a87dd0b660622062c5a50b56222a017c5ab0bb22c3458a80c504a200bc2cf488b8b2a166c1288602905720ac38c822d0e6d215e38e82a90e650ede1db886e901b227442b85a5162220342d987dd0e5a1e1c01e877311161d7244ec2511139215e02b85ab0b4a176442b8b14901b27cc02b40b785fe0bdc05b880c922b16843ef490d8bfa1ed237dc251132508c637d8231045a1c0237dc71d046e1bea417c5f3105d20ae110821b0e390a8615085ef0fbd0d7e097882a86bb0d7c1ae4905854a226a481c7a307961e0a480c2530b3113ee19684fa87df1c8438289dd0ecd07ae15781ea876f144419d87f5076e0fba360c29109e717ec2e2448589e60fc2241c4830909072e17c82ff035e072a242c485004903a607485388013002400286c109ea137a47ec4310f4d226e0eb889b12cd1eb63cf85dd0f59239e13d8a1491ab091443842cf8042008c16748c788d61e9a021c5dd08c2231a005c8c107c626c4021800a8fcb073c3f2401f8486271400f80c1028214a217ec81b05f9035e04d80d68977))))) (q (q (q (ReplayFast.packedGroup 6 0x53e03582628297130c0dc40f58cb609c40e8822f112e1ae407a40e98342052c3718271031e0744138865b01d206ec2ec842b07c6053c2cc41bb8342052c0dcc6e3035b05bc4214087830a190c04341a1807e1f7a074c03f0fbe03a40a586e304e216dc04f806d031f170c0b7c5a911fd03a601f80e88297052c01f86e304e20e1c3ef85bf1266052c12c826d0b31052e01f87df0be6261a01fc03f029617f44c3816f007e052c2fe865b0b32094439587c082df00fc0a5862b04361d1a01fc5c70dc609c42db8b0d007e130c54487b51066192201fc7c1007e171c2db817a807f00fc2e386e30b6e0ee458688cc829b142c427403f829600fc42b8056829705343b9403f829a1b8c2db803f087e0e1c466403f8b8e1b8c2db803f00da2b3c466403f90ae05342e3865b0dc609c40e8803f031e1df43d0876902de17f40a589c10e7a165c383416f8b6e01b40b7418f8f0e171c32d86e304e209dc1c38acf029618ac3a3403f8dc609c42db818f0f061e8c16e89030b8614f42a385490c82196c13881d112de186c25a84c700d6068401f866a831f0744258866f133e1e9a0b7c7ad1199053e10a8922829b074432d8271029a09bc3c3414d8dc620740e882710cb60c1411681e68273104c3374087898e021a08fc4350f5503ae46f85ba81d316ac3ef40db84d61eaa02dc7f5105a030c02d40cf87c20f94363800d1606006419981f4814b171426d80470a7d024e25b807583ba189a030c0610e7610da034c5cd014a173a030c061007a01a43c387df0ee6015c58a87a70fba10c416f875d00ea16c40a640758fba1f7c16f875d0f8229843194069807a1e1c3ef80610ee6015c58a845b0e221f043d387dd0f96141422f84b1046e11ac237846d08621e5c04980c90c52182403a80450b9601a2064c11f0ada0aac35640938a8e053c1894075819209fc49840698ee601d43ae824306b628bc29482a3044616c4588406191a604fa01ec009130e17f409f400984261f7c58a80090c62084c0308009001a2c543ef80cf00ae1cb43ee82310e2225143c387a70ee61f4c3e58093007a0f2c218827b05da12e439886e703aa1974034807c80c300241098b150fbe01840a684890b661f740c7872c80c300241098b150c621f7a004c00d04262c5428b87df10fe00240a6806100ae16cc067875d12261bd433380d58ee61d1c225879680c31f7c004814d0a2e084c43f800d086e033c3c387a70fba0bfc58a83cb08621c4402287470f96173c11181210dea21143458667061e080c03083dc819f145c42940a585ce19d2004c5170426201c28b821310fe036c17f8b150fbe16c406a810b09be04e42a881ad014a033c00485170216137c2d7853b09c21d741a184a90a6a116c46d891102321bd437986670dc61d2c12d873881ab145c43f80db01aa0cec21b40db8b62084c0ff851709be1374089810b01d20c9400680db01d614e425d83a506ad03ae1da83ab06ad03a602b8b150fbe0c242d880e901b614e42af81b9037614a43b8874e81b71d7402b8b1501d605bc29487dd0ee609ac33987870f4e036c33240e98b0a03a2004c0d509fa25fc29a800884271e1c33682078a2e277a102c7e9128907d61c483508387093430140a1873e1aaa04ec44f0b8a155c1f080a1013906662ca85170a221d743d387c10e5a267c296418f8ee61e1c3d3879704f610c423584f682f7261c49f860304a205960068358819b0b1c5554067829a019c3ef85ab040e1f740b2848f0b3616b4066416580ce05343ef82070b56027c51b85ad0e8e1dcc11082f8829b00ec3ee89fd0b8e019c4ef87b5080e10043c38797031200342ce403b80ce00ec2e38acf109e2b2a01dc03b0f0e27f4033814d07fa12143cb414d80761e1c2e3814d0e5a00f42db87d30ad227f43b9839b0cc609ec116875d0b661e9c1e5843104ee1cc4373858903aa197403e806910b21c420a6c14d0f2e00ec393414d8e7627f206dc6e304ed00ee033803b0ee6213c3da83fb00ce27f401d84850ee500ee4fe803b0e5a036c093c73b0f2d036e2e382d300761cb4033887f008a1d1c4fe859b042a177c2af805301b61e9c1e8846b01521bd4333862f040613ec1f640db8b66171c2db82d313fa019c2ca860300761cb443f87470bbe1f4c3ae826b040a228445b87c0807708b413d85df05a61f4c2b485c713fa139c033859b029a05241248747008a225445281810da61e5c01d865d01b6049c183864511250536169806713fa166c2e385b70b2a180c13d81e104a62ad41ba406780ce14444fe4067922a019a066c2e504861cb2033c5010a22145c28e89fd11f21f7458887c10fa61f7c38887cb001a15942b185ab013e1e9c0338747024203342d6875d0c7a1b0c39640cd8f6a10bc1fc87730b76033437386eb0d4622c434d84cb080221cc187832d06020cc41a8868507761844231849c80cf14444fe87df013e1ed43ee85ab0f4e10bc28e87110a2e1f4c3e08b110a0220bc1fc87730b761e9406682370dce1bb439686a30c6a18641218a0701de07d40f8803504ce1a3c16c814d0546285c033414f8fde16ea0a5c271038103de209826281e30e1c19040938456070c1558569114d01a607880f7045609640348433086a26bc30483610c9a059404086f30df21acc30c85330ace0ab4504408191ce18a42b3817a80d3) (ReplayFast.packedGroup 6 0x1e5c12ac067098623fc23589e505ca1bd4379842b0d461b8c1f085bd061e099c43d8254865316dc11987df0a021dcc43f83b70f2e27943798a310e5900e63778038841f083c16ac07d0fb9083e2db809d027d05de1078a2f138901ce153819f05aa18e4306817700e5037e15385ed01be125c4e4432581f60672189c23f10920bd402c80d6861323fc50943079606095a182ca2d164d01464928051009e202215cc1cf056902c628383810972176c44188e913ae247405882b886031fd441683e3090229fa177c85b164d0a4e25888830c4509de25e8002849f1b9c37086670dde17443ce41c18b6e02741ac41b58476224206fc6f90c32126a01dc7730076027c3ef81b50bbe037c49c41b5813e1f7c2ef807d03c22a743a3882b039e0aa444a82930f2d00ee01d809f0fbe177c47f88110dc21bbc0da806d813e1f7c58382a900d906d63e5809f0fbe00ec47f88110dce1a8c25f406d953a1d1a01dc07d007606d428c854f00d906d604f803b0de209ec3ef85df0e8e011440c8b06807701f404f87df0bbe037c3ae85b1136e027c3ef803b0bbe037c3ae85b30f4e09ec0f0842b08a213dc22d846b0f2e0fcc080888880fb00f43c340618a5606d4132405781521e5a01ec5b70cda027c02b814107ae018401e8a9d0735015e03e875d0cda16dc1eb809f00c2101402b87a7079607042fe883d12e21cb40e882710e221f2c3e084b1049d0706336809f00fa1d743ef8acb05de037c03e82ef0cda0f5c20280570f4e16dc04f806105961f7c56581c104ed0bbe33683d70b6e027c030872c80fb10142db83d70cda0bbc2d987a70862027c3ef807d107a1cb43b9881d04f60706373865d153a07043a3407d901a16dc1eb866d05de16cc3d38431013e1f7c39683010c561dcc40e86e70cba1f0438880fb00f90c062db83d70cda0bbc39685b30f4e0f2c3a381cf0f961f0438880fb096221743f242ef813e0186430806085bf0b7c3b942ed846e1c42173c029010601c2172c067118a07d2072c0e509390b8e1b0814e83b316c40fa41998a3a09442cd417981a61f7a0aec5a70fb903ce04f87df07e20fd422d804d11a2175204ec7dd13be147438887dd02ba0afc07989df0a3a145c2fb88cb0b4a1f043e587730e5a169c3ae819913ba14ec04e415d813e1f7c0bc85a702b905e6465809f13be14742fb8599042a05e441f85a30f9614043ef87d30e221d1c39688e90242073c4784179813e232c4ef851d0a021f7c2d385a30eba1f2c3e986710e220f243a3415782f2180c4b840e5872e0392050c4b1014222e202bc15700ad050628b884f0ffe0762073c0e702810b7e135888a81e316dc07842dd867a0daa168c7f50676122c1d942c78c4a195a10cc6bd10720eba07cc4b101f6073c10c81e50d02172432d854901f10a4e4e5859e85230bbc194817c844b0894401426f852613ca0f5cb0903d508c611887b4838727340e1898884db090c08989f884c72b4c4e2401f9606007c539425d88b60fc4232420780aa081c0b240e58c52039212dc1050e2d08ce58a809f07f108c622e8796845f0f0c3e0422b87d22bb2111c0470d12006210bc1110a361392109c10501e9082e20187928407024422041ff952603aa0fac8ff0b75076e3f187c7106a1f420ecc17b0079055634986e70dea106c20c88f702a9009e10b81810cce009a0eac79b114a1c820ddc8c70f2d06e61078885041506c653d88ba81a303443e841ad93f62ca20d0c5730f95063e30986c0830b0b0427a85d682f3144424241638b22140453c41618a3629e20a7c1d903b5052e430872c8267090428d8a86821f21940be410785222baa04bc8a9116a14a442f80e70282007c59481b104ca16cc04b800681fb016455640e3802208cc07140f584961a62074c0e9086a10cc31240e98b7e16ec13f85470c49021e00c8a7b10c501b626e84df0652041c087838d003100e634f86e1099a16f4077826715a100de2d7802e802300443ef801101d216dc1ff87db007200dc20486e3108609c42df837f00da061432d81d1046a24a42058440806f01b43718843030a09c42df837f006e0b8a036c2710cb623cc07482350fb500de37182710b7e10d4421837f0c8207440b18086802303a437182710b6e16ac01b832100221e9c13b87868023196c371806d006e16dc074832101fa195413885bf124e210c1bf8825030a004435d8621092a0f5c2208773029e03d42a54087810e19ba07ec0e90fb500de07487db128608d42d582710dc61e9c03685f50d66190432d81d1104a079c0a585c3086610d401b862102c203f40bc87110f82097413182a308261054362852f0f96157c0998482806f16ac3d381d1133a19040b1866f098200dc001414b84e216ac3d3865b03a2079c01a85210b6e150c588814b0cde0f2c4448786829f1b8c13888430b7e10d4449837f0c8209c40e8814b02c619ba0a5c4c10a8a053a036c0e9150616ac07486e304e216fc4b2814b0d9a16dc0368235064e0b420a7c641133a149c0a7416388260f5406e8376829716ac26186e301d2052c3d4879f0bce06b20a5c4c30dc609c40a5842f031d052e074814b0b56196c37186a104e21edc0d085c302c603f4479858f0aa616a44a941638dc609c40d085c3086610d42d586b303a218842d48953096619bc20883d502c614c20d0c4c302dd)) (q (ReplayFast.packedGroup 6 0x1d1c04c805303ae02ec4d481030dc615843a28a130f11007e020803f11f200dc017800b081a01ac430878710d621fc2ec8501003e17bc3ee8b11085e0b7c2e086e70d461f0426684cb01de0c3c454829f0d91007e01f80670486103402088f9006e00bc00587df08c204ac37a88b109de13b408c832d104e14a416780c109220fc402e801e80d72184388800b0eba084417f800b0eba1d1c0eb803f0082200c33486af11f2019c11788b880bf101c01b4053805e002c19c403f807e00bc12185a90b4623aa01fc02f0b52168c2d787e9007e1f72020c73b007300e43cb403f8fbe002c01b87a7085e11840e6403b85fe00bc00582f88073100401bc02f0f69007e0ca801f138900be04e85b704660534017803710c2002c04f803b10b2264c2898747013223ec10a8039067621bc2af80f28073027400582cb0b6e027c3ef875d0ece1c8401c803f0cc2017c4674037805e2184017809f0fbe002c029803b10b2264c3a3809911f6085401b804080a700bc04f87df00161bc43a3809911f620ac4e880418f4e02a437a8667100900be01782ed0ee500be017805300161d7404f87df00da1a5c2cd8773054e01ac2e78b070ba2157c22d804103760fc41f98ae506661ba41f08a7b089a04240b689f5097501ae04e809f0fbe014c03686970ee6002c3ae87110f821f2c22f80c9096209ac153859b0a0200bc37a86f30df222c437186410c3222845448a1305f60b642d787a706fe10ac06380e9060a0ac432880d90ad6059c2768261065e01aa036c00b0eba00bc121874703ae027c04c89f100a602743ef87110f821dcc135806d0e5202ec4d487cb05b20714371815d018e284c17d856b06fe0ac2036c00b0eba02743b9826b013e1f7c3a380990f2e035433286670dc6190433e86f514260bec10f82d908e202a41bf808d00e501863ef800b128900ee01d809c80a7027445b8ab5007700ec396402f80161d7404f84770fbd002e0a7802f00a6027401d85fd126e16cc029809d005e00ec427850100161d1c0f080970b6201b447f806080db014c04e802f007617f44c3402f805e01b4469872c80db01f43b9402f80fa1dcc2d385ad00da16c4396893d00f2044404a802f0f4d01e6126859b0016014c04b82310b6216b42808078824f05640d7407d80fa053c04f809d0bbe1f7a03ec2d300a601f40a7814b013901f62d88067024e01f40058747029e057604f87530fbd053e04b8976824f014c3e5407d812e1e5c03e87df013e25d203ec09700fa02744bb407d824e01f42d883b111fd049e00587470552049c02985b1160d049e37986e3007a002c3a382a90b8e014c04b85b10b7616f4048827d024e16cc352877d0f0a1dec57782f108660d8442a814f0c41049e37986e30b7610ac4db87c0812f06c404b85a70465025e0ae81270f8216c4029812711f2025c0b983c311fe12b4355806700161d1c1e188f90efe1f2a0d8c5a70fba00f43c381270b62019c0b9805300161d1c0d8884f11a61cb428087cb0e2202843e041b18b5a2c3409385ad012a01a20b9c12700a616c404b805502e600bc3d381b104a223b458680948363049c04b805500a605cc2d8802f0f4e1f741c385ad012b16c403387dd11fe02543ef417380aa1f7441e814b8076052a0a6c07d0139049e093803d02b9049e1d88786812f169c16a4053841e2ad402985b111fe0572029c5b100a616cc3d380670b4e16b43ee87df159e0252036c5ad0b4e2c32030c0970f4d014e005806100a601b40a68253139901b62d987a70b620184029800b0e8e20340368501012f1e5c38887d30e5a22743e0406d80160184029859b109e094a030c20f0b62169c3ee8061012e01b403440978a7623fc28588bc80db018446987730b4e1f74107806100161d1c04f87df0b62234c11988b700da1cec1728435086607e437986e30b7a1acc37a866700ce09f43e987970f8218844a482e3102901b6030809f0fbe11ac09340618b4e1f7410785b100c2227c2d687df00ce2b3c2d987a700da02563da8461154a260a036c53b11fe142c41840618f6a0184034c5b30f4d01862d385ad0fba002c0b987df0b6211840fc81c30de623fc552405393e61bec40685130b2a083c55a85d9001601b404f87df0b62083c03385b300d21bcc37185a70fba23fc2de826703ea10ac37a862f0f4e144c3a383e3006a26ec01c83d108d60184010878f065a014c1f640618a2602540118060812b144c04a802480db16cc2ec806d0b4e1f742d887a711fe06c404b81190dc21bbc118851309f2157c38c82018b5a1f7a04bc5b10fba1e9c47f81b1046216b43738667001620ac3a387df049e025c0e784d483ab1d94414871e812f24ec10080530ecd00e60ea8766801716cc2d6815d0016091c49f80388017025c2db800b02f6083a01cc00b0f4e16c43da8acf00721f7a0d8c9210b7a1c9413d876a812f16dc00587df084e1e9c2d887b5007310bc23082e4801700e400587c100db2ad4107400b8c5600ec036872d041e090c04b8a7b0016042c55389f8812f005c136406d8f8200e6107862b0b6e1e9c26185b111fe0ca401d88f9012e09242cd82330ee61cb4280803900d9025e3d3820f0c5616c4194803b0b6e1f7c11983c30e5a09543cb8951036229b414480250586025a194c4c311fe18ac2db87df10b208cc0338329101a) (q (ReplayFast.packedGroup 6 0x1c94035826913921bd403286f880fb039c22d84610fea13643b587af0eaa1c9403587b10a0612c42c886d10c8219bc20b8ab880e7017c365406b80e61daa02fc5a113a6017c2ab806b12a229c400c844f07c2169c5368319004a02f422d80230fbe039c03e810115a6004c054803f00fd02f640f83f081530cec1af81170cfd01f641683f3007e116c03f405f8032155c2d385930eba01dc3ef805d00be074413482a700ba00d411681e70cb21bbc05489d480d7168401185930aae00d42d1801900d61f7c39685a711f602643ae807d0dea19742c081e680fb07e44648b0680331684060801880e71eec153875480df0354066803e80af1dcc17587de80670c7c3ef401b80ae1f7a00cc01901e60a6200cc5a30b4200642ab801b00e60564485806f07ca0c640fb80bd02122b4c1fa83f300660cdc05f817280e700641f1406f8032155c4bb40418a061f1a00cc047018e03cc00c80730036036c1ef806f0c9e003409b8041117d01be06d83df02b201cc063801b004601f43ef8137007e27f40e0806e826f0cec0d885150d19036e039801b008e031c0798019004601f418289d50212036c09b407b865a01ea06dc32b01b60cec33f413780e6031c18289d50036008c03e805b01b71f7c3da846101b501ce02380c701e6006422783050212169c039895114da009409b816880e7008c4e9844f0fbe0c0404c803f04722c1a00dc073003505960b2828302d9031e2c98022818b162c20f40bd83ee042405e406f8f761dac062806f0e7d02f60fb810d018d01fe3ae88d705e501f6079807c802b005412d83e7063a2b4c2788033017a01fa0e2c23b0ee501f603e8215053207cc0f88047003204340da407d80ee071411b807c838b085401b843d1216071402380f30031071618b81f283870bbc00c41b9827606e20e0c46111c906fe00b8086837b1fd455b857b091906ee18c8820800b0a1c132800500d106de54a8b028367132c26984b7030603fa035c06b10fa086c02e406b90fa01aa0d8c3e106761fd4006835107120ea41e341af829a26da0cdc145033501d603a81de833727840124031800e00c20bdc30b06dd00260048b1882af048434e40cf864e0f8443686c7052e033c00b817a8297055c0a58024833316842d48b10832b0484307807a831304ec4a341858dc2210a016c23f005905ee206845682f310342da4173881a1242002c40d0009001e206800682db10341b84167881a0db20b2c40d06e501fe206807e82bb111c3d3415988921e9a0abc48b0f4d053e23a87a6829b11143d3414b890e1e9a0a3c3670f4d009e1548026828303c40cd4135843a0ae2024c049004504ae217875082470b444cd41038bea0612037c5e300dd033628a80cc81f3145409a406188f20182079c45310c50156105805480db07f403640ef95220182029c6d500a503a621487a681cf08d411d871c81b727f401f88e48013002418340d980120a7206ac0090a11032600481da818f00240a340c1801206da05dc0090ab5029600488a281430024190409f80120ffa04ec009157d025e0048a82812b002412b408d8012180203ec0090e2501e600487b680ef00243ba407380121812036c0090fa901ae004874880cf00242ff406180121f8202fc0090f310176004872e80ab00243e6405380121f0a020c0090a3d00fe00487ea807b048c48f8909074215c201dc0090fc21d843e283cd0e2900e62f480da806f002454c874904421dd2017c6d50a061792011c0090fb5007e1878a2680370a5c052400b8e5a08643e94009841e002400f802f0f2e00dc01d801b11a6093441f8b0d0b360034280800b007214a442f811900b211641f8825d11c616bc0114039807600240068867155e0b845358337075225b437286df0379008e24880230752039c3728aec801700dc3e587df00161d743a382af03ae002400d824d0b36140441f88d302f62c3401d87110f82048411286690cce1abc37a887302f20cb412e401b8076002401b87df00721f740a080610bba006a01dc199001100e600480370fbe002c3ae85a500aa081c15f822f0f4e006c3a384610f9626040f58710806f002442b89710bf2055a017c0090be616542808971130e24dc361882f0e8e16a403387cb0e221f04050872c803f1004004800b003e25c434b85d90be606ca00fc3b10036027c3da401b8012006c123800b049a1d1c12882d30eba1f7c3da809d0e5a1f2c388827101f21f0200dc009121a1662004c0390012007c0178901005e007c00d85ab0bde00ea017c00b0eba006c2d587a70b8e002400f803705421f74119803d059620cc3768619005e07bc0ea402f806e002c00d85c7054208cc00487dd059616ac3d388330dda186437386670cba147400f88fb0e8e1d7448d821514a620943b981e701de0a944f383ad12c200d408c804d037e0f9443483f480370024017800b0eba1fa400d803f005e14740c4401f80be1e1c54e8009003e010400587dd046600dc0178adf0b561e9c2178076808300bc3788164803f00e402a85a1003d00fe004802f00160d3200fc00b005e002410287de8013007c43086b7001a007c01f81c10b42002201fc2ff005e002c01f85ab05f100fe017817b0011007e00f80410f95007e01f87a700be007a01fc03f005e002c3ae85ab0b4a1f7c3f488610fba23ac47f82150486) (ReplayFast.packedGroup 6 0x2c431940e38e5a08d400180db82c202ea065c7cb0eba1c4428380e28193031c1f881310295031e1998337155e1432062c6e3128224ac14940bd866624d2056c52113d102a602c82c50419027e29d80ea805300a438187850a0e027c411407f881200a2013c07f004d029e4bd89d6814319243ad409f8dae1b3c35786ef016100ae01582bb013e0cf4286409f91aa04c43c04019803205e204ec0190315025600c80a0811f006404f408d80322c32044c0190139019e00c808c80cb0064033402980321e2a008c0190f71002e00c855880071f04000800b0bca00643ee80190016027400187b50e46140c2c886d10dc610bc2d68382800700640058b0d000600a40088064810724bc09280c88103151c21c80ea802302ec005840b0a061644368801107ae078c33c8754809710ec23083d3083a1274025836480cb006400587250052140c0008b0d0b221b44371800300ca250421d81d90e35019600c87250e66140c2588b0d0b221b4435086e300e61b3c37786d70d5e0a4c234892b11ca1c6c2d886a88053000400585e48007000c005c019000200a439687cb0a06002c05085910da202fc2d680c680170004014872d0f96140c2fa80bf0016164c23f884707e216b4026832d018e1994355887310ea04642af8a2b0bae1d1c151857e801702fc01480010f96140c2d485ad0eba002c3884029800202ec05f872d00320f5c24a809f007e164436881e3002200a200ec5030b221b3c37786d70d5e02a4368828b09621a8437180730db6186400e80a7055a10941638064803b140c258888301520a4c00e827f0cae071c3d540738a9216f40c184cc80e3140c41186cf0dde1b5c35786d10bb6018413a811e80c31b8c2ed84d70a0612c4441828b0c4625ec4ed402b826200aa024c01914c9000600c8001013a012402fc03b0b25012600c809f00031f04000857c808f10bc2d481f4800302fc000872d0e4605bc01d879707a216a42d6875d00be061201dc47f0fe900ae4a683f0800315f400080470b2500063e080010b22140401580010b2202f42c9402b82461b2a000c0bf0e5a0004015803380661b2a015c02b00e6164a015c4950da2004405d83d703c600a6319875c8007006403040018f821f7c39680bb000602fc06a8000801f239c04085670556205a000c4e707ae164407586d1085e00440f180010dfe16c4387400181d610d42c886d10d4210cc37182810c421a0c31286570c8e182430687f70d9e1ff437786d70c2e194c32d80fb101e00040ce858711ba23f444087f1005211b415b88e480071cb405d83d70092000c06a85470a92139c2c886d10d9e1854371865b0ca60044377865f0c1a182431b800f04f6060447388b305460aac3f8839508da23941ce802b0dfa148c04a8071033610841e88704805703ec45781e505ce162c210400f8a92151c2c886d10dc6197c31086830c4a195c32386cf0ffa1bbc36b86170d421c0400081350211000e00c80490e5a02ec1eb80ef0e2a04b43bb859100761b4436786d904b21a8432d86530dde1a6c4738003010603f401580cb011e118406d4003801e0df41bf8379099e07a42c384b7096a02b420f863b0052000a041c0190a8212aa015c5910d9e1bbc47386db0c321b44329865b0d4203cc07e82790d7222bc0f284cf0056020c044858b03a6031416c841b06060aac23687f281fb239c2a686090ace1ac404040f3811e03ca024c72d09ce02ec1eb82d301aa164408386d10dae1b3c30b86ef0ffa02fc47f8011009203f4084c5490b221b44371865f0a8e189432b81c90c421a0c323860d0a7a1b3c3fe86ef0dae185c35080fb0002054440088fd023616e43f883d508da296a083c1fb05a61cb427380bb07ae164436886d70d9e1a8437186170dde02fc32f88ff0a92151c00886250c42191c32b868301fa000607d819d039205440948001096e0c5426740fd8b621bfa047c08f012207b2079c6950885039632488fe81b706a407240c780221d7205fc0190fb902a62b681a480ff0f644524049826a0c9437e4047829e1fd200cc0230b4200642be4035932a034a019c515024500663ef801913a602ea00cc5a3017600cc01a80d5008e006422785930aae02a41f089fd061e0c8c137853b059a0d2419687c107321f2a01ac0330032164c4a88a6d02620092019c5a3017601fc2d380bf0b26113c1f0830f0aae00d403f88f9007e00642fd80c701e609bc166855d0692065c0c98347068a057c08c80330f82012435540c7889e063c00c407f817601fc2c940498e8e1cb40e786a10cb6012426540bf8eba1d1c3e987cb05921c4205ec5010489011e2ab844f00321b040838047071e29da054c9510aae113c00c85a308fa2abc012813d095e03cc416826f059a0402024c0490a76264203fc44f060101f608e82770cdd012e3fd83bc808b030402287470e22012c3e54077829e0fc202ec05d00ee15d44a64079867613fa03bc05d01fa0fda02ec33b137e0172039c501048a00fa032c2db02fe0b6200cc019017501764a687f48033168406085a1003201743ef85a702c2251202ec5a100b9017e3ae85550fa501763ef85a700be0064032807700ba1d7403c82a713aa1184461406580be126400c805f0b4e01cc4ea807d08160192035c82d0fea0cec02c867f0c3a05cc569800d0925019607384d90eaa)))) (q (q (ReplayFast.packedGroup 6 0x1b443da86e30e460224023401581b223fc2c880eb0da210bc371876b06121d52004c0bf0fbe1f2c00080150182002426180570eba1dcc00e87ed0175006e0998000802b02fc3ef80010012176c3ae8015006a00bc00d859100aa1fb421b401b8bb61b3c3a386ef055e006a017c02f00122764000823f12be01260df822a806b00bc00481af13b100be3658015801200542808a79017500563ae85db10461b4436786ef0ffa00d400a80e3005e034c236874703ae0abc3fc82b5124a2c1c3c3862d009e14841e5807d0add00be004875d10461b3c3778035002a00bc00c8001047e241c000823f02662544006826308b20c6c05e83f106a20b741b484a1093e2abc0d3402f8bb6019401782a300920abc06984610e7d0126000823f002608ac00b84af1092016450680d702220bf2017c84b0f69005641186cf07d61d742ed8049092a005401787468027000411f8013051e026c17481ca809304fc01ac0011046176c004804b006a160c460801700020c9c4db8049111100d636786ef0bb6002401a8001047e257c1158051000226dc1c880ce80a3014400c404b8bb6012c004405185220002025c001064e26dc44480450093088c215809e803b208c01c86d10d9e1b6c00e86e30dde186450989d7030e0dfc4f4401d854e1092004c01d0012012200ec01d0bb600245904041860a000200ec0090f22002402a8009003a2c8201ec26715d5007601e85030b221b44350807105161b3c37784b10dc601cc36b86af018a007201ec00913d9005615781d70dde1ff447b82b5074602bc2394009802a002403f4015801217840048607001200542ed8142802b002400a8142805f00044a8845900ed005628185910da20a2c00a84950eba01c400ec0e50a06164436886a109621b8c03986cf01d616f4545827504060c4430483db00e9005609f8009817e023c3ef802f002a2a4c2c886d10d9e1ff43778009003a1d74071804b0e1a1d0c06881d70ff22904492846d056a15bc08d804f0fe22674305401d8d9e1bbc36886a1152605341f0830f003a1b5c3578a930c920a6a017c7df00120044017875c802305341f1801107c1005605f808f0029009e000810d020a29ec0e1401580020054004875d004e160c01e808702ea005c0be809900a201043e8405180a2014c3de874100c21b9c37086670dde2904274874e80c3192c5098435086602b447f405384d6140c3a181d700a6199433d80631249014e13586e30c82192c509825f098a04e2028c76f00e21db201ec7df0b221b4436787fd0dde00543ae8027007a012e038840f0e82075c520811d00a100f64058742802b00243ae8027002a030401f80030292164436886cf0d421b8c320802f0fa21f1c25880730ef209ac325842b086a10cc1f0830f099e03fc0ee809301ba03da00ac00104822544098817d129a0094226801507e20f0419e8115036d00be3e580710f81009e004814d07c60f843ae8011011e00fc0a683e1061e164436886cf0d421bbc01386491295009e0a683e1061e007632488ff11f2256c2658ad70ff100460a7895100ee253c074864911ea051c0bd40098012004400e847b0fbe2a4c046888d0da21b3c3fe86ef0dae1abc01387bd0e16089c3a040278dc6023426b80270f621d0c0688081128224ac0eb82b508ce187a013c6e309ae031438482270e7d00760a4808d004e007401786d50a061f4413587b101be1492017c26b00120b4c04c808d0b2200e436886cf0db6109437186ef0c32284c16b82d9030e0dfc306819f0fbd009e00480270932012c017808d0b221b3c377803d0f8e1ebc3a082af109500f604685910da21b3c3fe86ef0dae1abc371806104e609d402987d10e9a1eec25881d7010222ac041866f0c4218941ea86bf0079014e04680710f621184068404b800205f4022c15d10c5009e001808d0eb21cd43b187550eae12c4281859101021b4436b86cf0db2185435086e30ca61abc377869b00e6220c496862308761eac0fa88ef01160214324846100960552004c0090023102c008400980122a4c022847b04d60184022800915260234013847a808b0024046888d0da21b3c37786d70d5e1264022847b00a62c7403885e4808b02540008a930dc6023411f864911fe23e40fa80450b7a1ef43e387af0f7e09d413988830872029a04ac7590ec61bfc05880a0808b000437186a1011a108c3e487d90f6601cc0624009829202340048499003a09ac0228061012a140c3e887b101c217aa04ac7c702561eba030c08d0b221eac36886d70d9e10bc21a86af0dde1ec43dd80610f5d011601780278b221b4437180e5142500763ac8763003a1d5a004c001048202340be895f018e032419183f507e20f8402c8173075225642158351069e00fc032815b052a1eaa001c1e10003008c4ec800101ce000c55a802313b202fc00480010e5a039c00185ad012a0584065400980461f7c0228009000202fc39687cb0ee61e1c0138746808b0024000882b0e5a000c0b08044801302ec077800101ce000c00089b71112028c5128a3f001103be00080e702c2000a000c0230e5a08d400040e38566276a000c0e30002102455a878681c702fc2be80e3011e1cb411a80030b2602ec4db8889108e114408040e38e5a038c06582010f961cb407182350dba1b3c37786d70d5e032c12c871105a6) (ReplayFast.packedGroup 5 0x2022c95f0001010648c8000807b08fc000403b83e2000201cc1f3000100d614380008067044c000402d82160002010c24b000100761208000802b01a4004c009038a002400a8352803308f4381401593b200040be857d001208544af81be802705f4000401184761de2006c23b0edd002e000824b0a1d002605f8009014a164c008800d0e46002c004803b037a035400a40118b5200362c987df002223fc005800d013203c400487f5105a116c02681f9057a1bd404e8667124a1d72008c5930012002c006809901e20cec3fa882d0d1a030c2808aad0b2201e436781190ffa20da006c0bb001a0064004800d003a164a006c593002215f2005c009014a02ec004800b001a017c04b400d8012002c006802101aa164436886e30b26000402d83050b52004a010c0010016043c00481bd0d95003605d8001019a0034521813b047e2a7c43c806f0e462adc2d486e9037629cc01080c302da059408180170112287401e802e8017002405280bb0002002c019853b011e002430980d5007203ac21583010b25002e0048033001600d429d808f01f203540758431005a1e1a01ac0bb0066002455a8649001500ce05d8033003200cc0048ab511fe023c01a859300022ad402d8045060a05f421580d501d500d6000803300122ad447f808f047e00d40dc804701aa03ac2158040808f000433b817d028e0c8c1df815d072500d6000823f12be00443fa8045024601944ac84eb024e2bb2019c0bb0c9200d40048ab50066003406a80390b26000419d87f5105a29b43eb894d0902160c04386b502ce15d40b54039811e164436787df0d961d7440587468067002401980010a2a092c0be895f089a0c8c1e282ef004e0e4c09780ed11c100ce0198008806b02ec016c001001203e4006823f156a192400e86cb005a06e40208b2f14f6113458183df051a2bb419a835109461294093402d80022ad411f818900822cbc58183df066a0d5200ec82d00ba0164556806a801302fc00489d8802710ac0fa40098002002400987cb0eba1dcc3f680ab0071002600980f1007e164436886e3001203c43ae87730332284a009c001005a1f2c3f6801d001205842d487110fa6004c3a380350242100c33487970d5e11fc03d83f0802700042fa8013009100d63e5875d0e8e1c440eb812102ae29142bc8796805b0004004801d0bea00fc01687cb0eba1d1c2c9847f108e16a42c183f1016a01343e9832d002e06540be8710805b00042fa823f0582257c01682f7051a021a017c59110a22a2200ec0bf027e1ed4044801d02c61b4400080090e46022437189210a76085c06786ca803b0024044803f0b22)) (q (ReplayFast.packedGroup 4 0xd4024803d00b20aec43880a9031a099400080308007164c0a48015000a23fc0068009001e004401b8b0f01d600bc368842b086a10cc35080030f81004601a802100c2004c01c8057063a0cfc186838500dd003e0068015000a23fc004801d009e01343af80a9054600941a0847d04121f7c2af8043102e1ebc3d980510de50036008800d0012096400288ff11f2023c3e08353005e07fc44680910da21b5c36786a10dc61acc35786ef00e6132c1bd80530c121a1c3ef89fd0322003c1b188150fa5003e00f800f0f910066004825900321e340148782803f239c149400d93b2164c00680118b5a0022006c009001a0304046802100b60114013400d80ea001447c8011038a164436786ef0f8200343a381410fbd004603a800900c2004c008822900d1004602d82bb0056054c035400d803a007c008806d001a01441e7401f81d6164421586d1003e0f82001c1a3000501a6075842b00dd00ae01a82bb005601a203ac8ff000b16c40044003800606ca000c005000101c60bb800080df0bbc000406b895e0002034c3130001018e287800080c3084c000405f8456000202eca010001016e07a800080b32bac00040579606000202ac5830001014e001828480a3108c000404f911e0002026caab0001012e4838000809306ac000404793f2) (q (ReplayFast.packedGroup 3 0x360058001001a06d400d8036801b002c1eb8001001201044ae82bb0019002e00080a5001d001e0048035007a012402e804b035a21c2001c00b006a00f415d804900ba01640018871028a00b45518b2902e20bd413280b3000d003e2c987df0b22001436786ef0f96064422d80050b221b5c35783f1065a22b43e9400d800a00241698035008200f4024806b00760064001805f1182206c016806f00ca02da001c0170066011a000c0bf001216b404780bb0b26000c00a800511fe0034004800f00022574075842b085e0c043da400f8006005400288ff001a019c0da80eb085610bc3da83e100aa02e41a582448003) (ReplayFast.packedGroup 2 0x46164c00180010a020cec34640038002068406d803f000300242d6808f0002002c10a8003000a018c4ae800703690016001800b0002071410a804b001200d4020803912ba01244fd8b2900e1000e00582150002002400a800d00c625740da80050005))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458785 : (runProg 6 (evenMask 217) (s2458785,get4 s2458785 0) p2458785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  intro h44 h56 h58 h59 h76 h100 h120 h122 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have u12 := (R (R (R Z4028 u56 56) u76 76) u120 120)
  have good : Claims4 f s2458785 := ⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z1346 u59 59),(R u44 (R u12 Z2230 12) 44),(R Z3312 u120 120)⟩,⟨Z633,Z1499,Z2415,Z3620⟩,⟨(R Z868 u2 2),(R u1 Z1644 1),Z2647,Z4035⟩,⟨(R u6 Z1073 6),(R u70 Z1935 70),(R Z2855 u120 120),Z4116⟩⟩,⟨⟨(R u71 Z312 71),(R u12 Z1381 12),(R Z2302 u61 61),Z3375⟩,⟨(R u70 Z676 70),Z1533,Z2470,Z3776⟩,⟨Z907,Z1727,Z2700,Z4053⟩,⟨(R u7 Z1124 7),(R u7 Z1977 7),(R u125 (R u121 Z3132 121) 125),Z4133⟩⟩,⟨⟨Z453,Z1403,Z2351,Z3483⟩,⟨(R u71 Z729 71),Z1567,(R u57 Z2506 57),Z3830⟩,⟨(R Z947 u67 67),Z1789,Z2760,Z4070⟩,⟨Z1164,Z2039,(R Z3182 u61 61),(R (R Z4149 u56 56) u120 120)⟩⟩,⟨⟨(R u44 (R u12 Z531 12) 44),(R Z1452 u61 61),Z2385,Z3570⟩,⟨(R u1 Z806 1),Z1617,(R (R Z2591 u113 113) u122 122),Z3873⟩,⟨Z1013,Z1869,Z2817,Z4088⟩,⟨Z1269,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3270,Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1365,(R u44 (R u12 Z2239 12) 44),Z3318⟩,⟨(R u6 Z644 6),Z1512,Z2420,Z3689⟩,⟨Z876,(R u65 Z1673 65),Z2662,Z4040⟩,⟨Z1079,(R u70 Z1946 70),(R u57 Z2927 57),Z4120⟩⟩,⟨⟨(R u1 Z373 1),(R u12 Z1385 12),(R Z2324 u105 105),Z3382⟩,⟨(R u7 Z695 7),Z1541,(R Z2483 u108 108),Z3784⟩,⟨(R Z924 u3 3),Z1736,Z2713,Z4057⟩,⟨(R u7 Z1130 7),(R u71 Z1993 71),(R u125 (R u121 Z3142 121) 125),Z4137⟩⟩,⟨⟨(R (R Z468 u66 66) u76 76),Z1410,Z2361,Z3509⟩,⟨(R u12 Z751 12),Z1579,Z2557,Z3839⟩,⟨Z951,(R u100 Z1831 100),Z2771,Z4074⟩,⟨(R (R Z1187 u8 8) u56 56),(R u57 Z2067 57),Z3220,Z4153⟩⟩,⟨⟨Z580,Z1482,Z2392,Z3577⟩,⟨(R u65 Z824 65),Z1625,Z2601,Z3877⟩,⟨Z1031,Z1884,Z2821,Z4093⟩,⟨(R Z1293 u58 58),(R (R Z2169 u108 108) u122 122),Z3277,(R Z1293 u58 58)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R Z1373 u123 123),Z2281,Z3328⟩,⟨(R u6 Z653 6),Z1520,Z2432,Z3735⟩,⟨Z886,Z1701,(R u100 Z2681 100),(R (R Z4044 u56 56) u120 120)⟩,⟨(R u70 Z1095 70),(R u70 Z1951 70),(R (R Z3074 u58 58) u59 59),Z4125⟩⟩,⟨⟨(R u65 Z405 65),(R u12 Z1389 12),Z2335,Z3388⟩,⟨(R u7 Z706 7),Z1549,(R u57 Z2490 57),Z3792⟩,⟨Z929,(R (R Z1768 u3 3) u36 36),(R Z2725 u61 61),Z4061⟩,⟨(R u71 Z1148 71),(R u71 Z2000 71),(R u125 (R u121 Z3149 121) 125),Z4141⟩⟩,⟨⟨(R u12 Z480 12),Z1419,Z2368,Z3524⟩,⟨Z775,Z1586,(R Z2566 u58 58),Z3859⟩,⟨Z973,(R (R u100 Z1847 100) u108 108),Z2785,Z4079⟩,⟨(R u57 Z1223 57),(R u57 Z2076 57),(R (R Z3234 u59 59) u61 61),Z4157⟩⟩,⟨⟨(R Z601 u5 5),Z1488,Z2401,Z3593⟩,⟨Z847,Z1632,(R Z2618 u59 59),Z3881⟩,⟨(R Z1053 u69 69),(R Z1902 u69 69),(R Z2830 u56 56),Z4097⟩,⟨(R (R Z1317 u89 89) u122 122),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3296,(R (R Z1317 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1377,(R Z2297 u61 61),Z3339⟩,⟨(R u70 Z667 70),Z1526,(R u44 Z2442 44),Z3757⟩,⟨Z898,(R u100 Z1721 100),Z2688,Z4048⟩,⟨(R u70 Z1103 70),(R u7 Z1968 7),(R (R (R Z3101 u108 108) u122 122) u123 123),Z4129⟩⟩,⟨⟨Z431,Z1393,Z2343,Z3443⟩,⟨(R u71 Z721 71),Z1555,(R u57 Z2499 57),Z3816⟩,⟨Z937,(R u100 Z1778 100),(R Z2749 u113 113),Z4066⟩,⟨(R u71 Z1155 71),Z2005,Z3178,Z4145⟩⟩,⟨⟨Z519,Z1428,Z2381,Z3563⟩,⟨Z792,Z1610,Z2583,Z3863⟩,⟨Z990,(R (R u100 Z1851 100) u108 108),(R Z2800 u120 120),Z4084⟩,⟨(R u57 Z1231 57),(R u44 Z2121 44),Z3264,Z4161⟩⟩,⟨⟨Z619,Z1493,Z2411,Z3614⟩,⟨Z858,Z1636,(R (R Z2642 u113 113) u123 123),Z3886⟩,⟨(R u6 Z1063 6),(R u6 Z1915 6),Z2849,Z4101⟩,⟨(R Z1321 u122 122),(R u44 Z2224 44),Z3303,(R Z1321 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R Z1347 u59 59),(R u44 (R u12 Z2233 12) 44),(R Z3314 u120 120)⟩,⟨(R u6 Z638 6),Z1500,Z2416,Z3635⟩,⟨Z872,(R u1 Z1647 1),Z2649,Z4037⟩,⟨(R u6 Z1074 6),(R u70 Z1938 70),(R Z2856 u120 120),Z4117⟩⟩,⟨⟨(R u71 Z313 71),Z1382,(R u125 Z2305 125),Z3376⟩,⟨(R u70 Z677 70),Z1534,Z2475,Z3778⟩,⟨Z913,(R u100 Z1730 100),Z2704,Z4054⟩,⟨(R u7 Z1126 7),(R u7 Z1978 7),(R u125 (R u121 Z3136 121) 125),Z4134⟩⟩,⟨⟨Z454,Z1405,Z2355,Z3491⟩,⟨(R u71 Z730 71),Z1571,Z2541,Z3833⟩,⟨(R Z948 u67 67),(R u100 Z1826 100),Z2761,Z4071⟩,⟨Z1168,(R u100 Z2042 100),(R (R Z3183 u58 58) u61 61),Z4150⟩⟩,⟨⟨(R u44 (R u12 Z534 12) 44),(R Z1453 u61 61),Z2386,Z3572⟩,⟨(R u1 Z811 1),Z1619,(R (R Z2592 u113 113) u122 122),Z3874⟩,⟨Z1022,(R Z1874 u5 5),Z2818,Z4089⟩,⟨Z1274,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3271,Z4166⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z1370 u89 89) u123 123),(R u44 (R u12 Z2242 12) 44),Z3319⟩,⟨(R u6 Z647 6),Z1513,Z2421,Z3710⟩,⟨Z880,(R u65 Z1679 65),Z2675,Z4041⟩,⟨(R u70 Z1086 70),(R u70 Z1947 70),(R u57 Z2928 57),Z4121⟩⟩,⟨⟨(R u1 Z376 1),Z1386,Z2329,Z3384⟩,⟨(R u7 Z697 7),Z1543,Z2485,Z3786⟩,⟨Z925,(R Z1744 u66 66),(R Z2721 u61 61),Z4058⟩,⟨(R u71 Z1139 71),(R u71 Z1994 71),(R u125 (R u121 Z3143 121) 125),Z4138⟩⟩,⟨⟨(R (R Z469 u66 66) u76 76),Z1412,Z2362,Z3512⟩,⟨Z755,Z1582,(R Z2562 u58 58),Z3841⟩,⟨Z952,(R u100 Z1837 100),(R Z2776 u56 56),Z4075⟩,⟨(R (R Z1212 u72 72) u120 120),(R u57 Z2070 57),Z3231,(R (R Z4154 u56 56) u120 120)⟩⟩,⟨⟨Z590,Z1485,Z2394,Z3579⟩,⟨(R u65 Z830 65),Z1626,Z2607,Z3878⟩,⟨Z1034,Z1890,Z2823,Z4094⟩,⟨(R Z1294 u58 58),Z2170,Z3280,(R Z1294 u58 58)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z1374 u89 89) u123 123),Z2283,Z3331⟩,⟨Z656,Z1522,Z2433,Z3737⟩,⟨Z889,Z1710,Z2682,Z4045⟩,⟨(R u70 Z1099 70),Z1952,Z3096,Z4126⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1390,Z2337,Z3390⟩,⟨(R u71 Z714 71),Z1550,(R u57 Z2493 57),Z3803⟩,⟨Z931,(R u100 Z1774 100),(R Z2726 u61 61),Z4062⟩,⟨(R u71 Z1150 71),(R u71 Z2002 71),(R u125 (R u121 Z3150 121) 125),Z4142⟩⟩,⟨⟨(R u12 Z484 12),(R Z1422 u76 76),Z2372,Z3534⟩,⟨Z781,Z1587,(R Z2567 u58 58),Z3860⟩,⟨Z978,(R u100 Z1848 100),Z2786,Z4080⟩,⟨(R u57 Z1225 57),(R u57 Z2081 57),(R Z3236 u59 59),(R (R Z4158 u56 56) u120 120)⟩⟩,⟨⟨(R Z602 u5 5),Z1490,Z2404,Z3602⟩,⟨Z849,Z1633,(R Z2619 u59 59),Z3882⟩,⟨(R Z1055 u69 69),(R Z1904 u69 69),Z2844,(R (R Z4098 u56 56) u120 120)⟩,⟨(R (R Z1318 u89 89) u122 122),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3297,(R (R Z1318 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u12 Z1378 12),(R Z2299 u61 61),Z3341⟩,⟨(R u70 Z670 70),Z1529,(R u44 Z2448 44),Z3762⟩,⟨Z900,(R u100 Z1722 100),(R u100 Z2689 100),Z4049⟩,⟨Z1105,(R u7 Z1973 7),(R (R (R Z3102 u108 108) u122 122) u123 123),Z4130⟩⟩,⟨⟨(R u12 Z433 12),(R u12 Z1394 12),Z2345,Z3445⟩,⟨(R u71 Z723 71),Z1561,(R u57 Z2502 57),Z3817⟩,⟨Z939,(R u100 Z1780 100),Z2753,Z4067⟩,⟨(R u71 Z1156 71),Z2011,(R (R Z3179 u58 58) u61 61),Z4146⟩⟩,⟨⟨(R (R Z521 u67 67) u76 76),Z1433,Z2382,Z3564⟩,⟨(R u1 Z795 1),Z1612,Z2586,Z3864⟩,⟨Z996,Z1852,(R Z2801 u120 120),Z4085⟩,⟨(R u57 Z1232 57),Z2122,Z3265,(R (R Z4162 u56 56) u120 120)⟩⟩,⟨⟨(R Z627 u69 69),Z1494,Z2412,Z3615⟩,⟨Z860,Z1637,(R Z2643 u113 113),Z4032⟩,⟨(R u6 Z1067 6),(R u6 Z1923 6),Z2850,Z4113⟩,⟨Z1322,(R u44 Z2226 44),Z3306,Z1322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z1348 u59 59),(R u44 Z2235 44),(R Z3315 u120 120)⟩,⟨(R u6 Z641 6),Z1502,Z2418,Z3651⟩,⟨Z873,(R u1 Z1659 1),Z2651,Z4038⟩,⟨(R u6 Z1076 6),(R u70 Z1940 70),(R Z2857 u120 120),Z4118⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u12 Z1383 12),(R u125 Z2316 125),Z3378⟩,⟨(R u70 Z679 70),Z1535,Z2476,Z3780⟩,⟨Z916,(R u100 Z1731 100),Z2706,Z4055⟩,⟨(R u7 Z1127 7),(R u71 Z1988 71),(R u125 (R u121 Z3137 121) 125),Z4135⟩⟩,⟨⟨Z457,Z1406,Z2356,Z3501⟩,⟨(R u71 Z732 71),Z1572,Z2542,Z3835⟩,⟨(R Z949 u67 67),(R u100 Z1828 100),Z2762,Z4072⟩,⟨Z1174,(R u100 Z2048 100),(R Z3210 u122 122),Z4151⟩⟩,⟨⟨(R u44 (R u12 Z540 12) 44),(R Z1475 u89 89),Z2388,Z3574⟩,⟨Z814,Z1620,(R Z2593 u122 122),Z3875⟩,⟨(R Z1025 u5 5),(R Z1875 u5 5),Z2819,Z4091⟩,⟨(R Z1291 u58 58),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3274,Z4167⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),(R (R Z1371 u89 89) u123 123),Z2276,Z3320⟩,⟨(R u6 Z648 6),Z1518,Z2425,Z3719⟩,⟨Z882,(R (R Z1687 u105 105) u113 113),(R u100 Z2676 100),Z4042⟩,⟨(R u70 Z1089 70),(R u70 Z1949 70),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4122⟩⟩,⟨⟨(R u65 Z396 65),(R u12 Z1387 12),Z2330,Z3385⟩,⟨(R u7 Z701 7),Z1544,(R Z2486 u108 108),Z3787⟩,⟨Z926,Z1746,(R Z2722 u61 61),(R (R Z4059 u56 56) u120 120)⟩,⟨(R u71 Z1142 71),(R u71 Z1997 71),(R u125 (R u121 Z3144 121) 125),Z4139⟩⟩,⟨⟨Z474,Z1414,Z2366,Z3517⟩,⟨(R u12 Z758 12),Z1583,(R Z2563 u58 58),Z3854⟩,⟨Z963,(R u100 Z1841 100),(R Z2777 u56 56),Z4076⟩,⟨(R (R Z1215 u72 72) u120 120),(R u57 Z2072 57),(R (R Z3232 u59 59) u61 61),Z4155⟩⟩,⟨⟨Z596,Z1486,Z2396,Z3589⟩,⟨(R (R Z840 u89 89) u113 113),Z1627,(R Z2615 u59 59),Z3879⟩,⟨Z1037,(R Z1900 u69 69),Z2824,Z4095⟩,⟨(R Z1295 u58 58),(R Z2196 u59 59),Z3283,(R Z1295 u58 58)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1375,Z2285,Z3333⟩,⟨(R u70 Z661 70),Z1523,Z2435,Z3746⟩,⟨(R Z894 u66 66),(R (R Z1715 u2 2) u36 36),(R u100 Z2683 100),Z4046⟩,⟨(R u70 Z1100 70),Z1958,(R (R (R Z3099 u108 108) u122 122) u123 123),Z4127⟩⟩,⟨⟨Z421,(R u12 Z1391 12),Z2339,Z3434⟩,⟨(R u71 Z717 71),Z1552,(R u57 Z2496 57),Z3805⟩,⟨Z933,(R u100 Z1775 100),(R u125 Z2728 125),Z4063⟩,⟨(R u71 Z1152 71),(R u71 Z2003 71),(R u125 Z3155 125),(R (R Z4143 u56 56) u120 120)⟩⟩,⟨⟨Z513,(R Z1426 u76 76),Z2374,Z3545⟩,⟨(R (R Z786 u72 72) u76 76),Z1601,Z2579,Z3861⟩,⟨Z985,(R (R u100 Z1849 100) u108 108),Z2796,Z4082⟩,⟨(R u57 Z1226 57),(R u57 Z2083 57),(R (R Z3237 u59 59) u61 61),Z4159⟩⟩,⟨⟨Z610,Z1491,Z2409,Z3610⟩,⟨Z854,Z1634,Z2627,Z3883⟩,⟨Z1057,Z1905,Z2845,Z4099⟩,⟨(R (R Z1319 u89 89) u122 122),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3300,(R (R Z1319 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1379,(R Z2300 u61 61),Z3372⟩,⟨(R u70 Z673 70),Z1530,Z2459,Z3763⟩,⟨Z902,Z1724,(R u100 Z2693 100),Z4050⟩,⟨(R u7 Z1118 7),(R u7 Z1974 7),(R (R Z3103 u108 108) u123 123),Z4131⟩⟩,⟨⟨(R u12 Z437 12),(R u12 Z1395 12),Z2346,Z3446⟩,⟨(R u71 Z726 71),Z1565,(R u57 Z2503 57),Z3823⟩,⟨Z942,Z1783,Z2758,Z4068⟩,⟨Z1158,(R (R (R Z2034 u8 8) u36 36) u56 56),(R (R Z3180 u58 58) u61 61),Z4147⟩⟩,⟨⟨(R (R Z522 u67 67) u76 76),(R Z1450 u61 61),Z2383,Z3566⟩,⟨(R u1 Z798 1),Z1613,(R (R Z2588 u113 113) u122 122),Z3866⟩,⟨Z998,Z1860,(R Z2802 u120 120),(R (R Z4086 u56 56) u120 120)⟩,⟨(R u57 Z1234 57),(R Z2142 u58 58),Z3267,(R (R Z4163 u56 56) u120 120)⟩⟩,⟨⟨(R Z628 u69 69),Z1496,Z2413,Z3616⟩,⟨Z863,Z1638,(R (R Z2644 u113 113) u123 123),Z4033⟩,⟨(R u6 Z1069 6),(R u6 Z1924 6),(R Z2853 u120 120),Z4114⟩,⟨(R Z1344 u59 59),(R u44 (R u12 Z2227 12) 44),Z3309,(R Z1344 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1354,(R u44 (R u12 Z2236 12) 44),Z3317⟩,⟨(R u6 Z642 6),Z1508,Z2419,Z3661⟩,⟨Z875,(R u65 Z1670 65),Z2656,Z4039⟩,⟨(R u6 Z1077 6),(R u70 Z1944 70),(R u57 Z2926 57),(R (R Z4119 u56 56) u120 120)⟩⟩,⟨⟨(R u1 Z370 1),Z1384,(R u125 Z2318 125),Z3380⟩,⟨(R u7 Z694 7),Z1538,(R Z2482 u108 108),Z3783⟩,⟨(R Z921 u3 3),(R u100 Z1733 100),Z2707,Z4056⟩,⟨(R u7 Z1129 7),(R u71 Z1991 71),(R u125 (R u121 Z3138 121) 125),(R (R Z4136 u56 56) u120 120)⟩⟩,⟨⟨Z466,Z1408,Z2360,Z3505⟩,⟨(R u12 Z745 12),Z1578,Z2548,Z3837⟩,⟨(R Z950 u67 67),(R u100 Z1829 100),Z2770,(R (R Z4073 u56 56) u120 120)⟩,⟨(R (R Z1186 u8 8) u56 56),(R (R Z2061 u72 72) u120 120),Z3211,Z4152⟩⟩,⟨⟨(R u12 Z548 12),Z1481,Z2390,Z3575⟩,⟨(R u65 Z821 65),Z1623,Z2594,Z3876⟩,⟨(R Z1027 u5 5),Z1880,Z2820,Z4092⟩,⟨(R Z1292 u58 58),(R (R Z2168 u105 105) u122 122),Z3276,(R Z1292 u58 58)⟩⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z1372 u89 89) u123 123),Z2280,Z3321⟩,⟨(R u6 Z651 6),Z1519,Z2427,Z3733⟩,⟨Z884,Z1693,Z2677,Z4043⟩,⟨(R u70 Z1093 70),(R u70 Z1950 70),Z3070,Z4124⟩⟩,⟨⟨(R u65 Z399 65),Z1388,Z2332,Z3386⟩,⟨(R u7 Z704 7),Z1547,(R Z2487 u108 108),Z3789⟩,⟨Z928,Z1758,(R Z2724 u61 61),Z4060⟩,⟨(R u71 Z1144 71),(R u71 Z1999 71),(R u125 (R u121 Z3148 121) 125),Z4140⟩⟩,⟨⟨(R u12 Z477 12),Z1416,Z2367,Z3519⟩,⟨Z769,Z1584,(R Z2565 u58 58),Z3858⟩,⟨Z964,(R (R u100 Z1846 100) u108 108),Z2784,Z4077⟩,⟨(R u57 Z1220 57),(R u57 Z2074 57),(R (R Z3233 u59 59) u61 61),Z4156⟩⟩,⟨⟨Z599,Z1487,Z2398,Z3591⟩,⟨Z845,Z1629,(R Z2616 u59 59),Z3880⟩,⟨(R Z1051 u69 69),(R Z1901 u69 69),(R Z2829 u56 56),Z4096⟩,⟨Z1309,Z2214,Z3291,Z1309⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1376,Z2289,Z3335⟩,⟨(R u70 Z664 70),Z1525,(R u44 Z2436 44),Z3756⟩,⟨(R Z897 u66 66),(R u100 Z1720 100),(R u100 Z2687 100),Z4047⟩,⟨(R u70 Z1102 70),(R u7 Z1967 7),(R (R Z3100 u122 122) u123 123),(R (R Z4128 u56 56) u120 120)⟩⟩,⟨⟨(R u12 Z424 12),(R u12 Z1392 12),Z2341,Z3441⟩,⟨(R u71 Z720 71),Z1553,(R u57 Z2497 57),Z3806⟩,⟨Z935,(R u100 Z1777 100),Z2742,Z4064⟩,⟨(R u71 Z1153 71),(R u71 Z2004 71),Z3158,Z4144⟩⟩,⟨⟨Z516,(R Z1427 u76 76),Z2379,Z3550⟩,⟨(R (R Z787 u72 72) u76 76),Z1609,Z2580,Z3862⟩,⟨Z986,(R (R u100 Z1850 100) u108 108),Z2797,Z4083⟩,⟨(R u57 Z1229 57),Z2117,(R Z3262 u123 123),Z4160⟩⟩,⟨⟨Z613,Z1492,Z2410,Z3613⟩,⟨Z856,Z1635,(R (R Z2641 u113 113) u123 123),Z3884⟩,⟨(R u6 Z1060 6),(R u6 Z1912 6),Z2847,Z4100⟩,⟨(R (R Z1320 u89 89) u122 122),(R (R Z2222 u105 105) u123 123),Z3302,(R (R Z1320 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),Z1380,(R Z2301 u61 61),Z3373⟩,⟨(R u70 Z674 70),Z1531,Z2469,Z3775⟩,⟨Z905,Z1725,(R Z2695 u120 120),Z4052⟩,⟨(R u7 Z1120 7),(R u7 Z1976 7),(R (R Z3104 u108 108) u122 122),Z4132⟩⟩,⟨⟨Z440,Z1402,Z2348,Z3456⟩,⟨(R u71 Z727 71),Z1566,(R u57 Z2505 57),Z3824⟩,⟨(R Z945 u67 67),Z1786,Z2759,Z4069⟩,⟨Z1163,(R u100 Z2038 100),(R (R Z3181 u58 58) u61 61),Z4148⟩⟩,⟨⟨(R u12 Z528 12),(R Z1451 u61 61),Z2384,Z3568⟩,⟨(R u1 Z802 1),Z1614,(R (R Z2589 u113 113) u122 122),Z3868⟩,⟨Z1000,Z1866,Z2806,Z4087⟩,⟨(R u57 Z1235 57),Z2161,Z3268,(R (R Z4164 u56 56) u120 120)⟩⟩,⟨⟨(R Z630 u69 69),Z1497,Z2414,Z3619⟩,⟨(R Z866 u2 2),Z1639,(R (R Z2646 u113 113) u123 123),Z4034⟩,⟨(R u6 Z1071 6),(R u6 Z1925 6),(R Z2854 u120 120),Z4115⟩,⟨(R Z1345 u59 59),(R u44 Z2229 44),(R Z3311 u120 120),(R Z1345 u59 59)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458785 ok2458785)
