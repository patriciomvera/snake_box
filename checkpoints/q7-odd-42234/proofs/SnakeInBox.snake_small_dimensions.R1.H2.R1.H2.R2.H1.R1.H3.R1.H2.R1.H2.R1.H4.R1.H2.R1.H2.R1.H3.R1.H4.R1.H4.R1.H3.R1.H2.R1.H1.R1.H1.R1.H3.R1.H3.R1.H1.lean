import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2454031 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3162411) (lf 286739) (lf 286739)) (lf 129204361715875) (lf 13624713411) (lf 13208364209916567371814)) (node (node (lf 47832446984211) (lf 3359083) (lf 47832446984211) (lf 47832446984211)) (lf 132504104607919) (lf 1663051) (lf 130307900137643)) (node (node (lf 14832607389) (lf 138549740404776) (lf 14832607389) (lf 14832607389)) (lf 94300641436780481776779288) (lf 5839167571) (lf 131407411994831)) (node (node (lf 1026919682631073957) (lf 126458065109076) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 9298023808194401697948) (lf 122060489179290) (lf 17114718399))) (node (node (node (lf 630813) (lf 3424567) (lf 630813) (lf 630813)) (lf 7315234853) (lf 117111747322053) (lf 57731273498665)) (node (node (lf 1253401) (lf 3424627) (lf 1253401) (lf 1253401)) (lf 3959840787) (lf 1053962173398212802) (lf 62129722662989)) (node (node (lf 12819095707) (lf 102266795671606) (lf 12819095707) (lf 12819095707)) (lf 9150449853405433594024) (lf 51132995510293) (lf 16175194345)) (node (node (lf 127005338443943) (lf 125358956118106) (lf 127005338443943) (lf 127005338443943)) (lf 96114251527134608856825886) (lf 1135028616763703500) (lf 139654890127552))) (node (node (node (lf 1812111379) (lf 3547567) (lf 1812111379) (lf 1812111379)) (lf 4228259887) (lf 127007083520195) (lf 136904835916005)) (node (node (lf 10404224882845128286226) (lf 3441021) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1499191) (lf 15906480325) (lf 132507057823917)) (node (node (lf 2885984291) (lf 117660227125306) (lf 2885984291) (lf 2885984291)) (lf 855787295844155546) (lf 14899929238) (lf 2040021)) (node (node (lf 89464347826474012186542088) (lf 138553766936676) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 140200551833759) (lf 140202699612319) (lf 3211529))) (node (node (node (lf 10182981046451145187346) (lf 3359067) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 16040452263) (lf 44535120437257) (lf 136904835670185)) (node (node (lf 1946378261) (lf 136349643374616) (lf 1946378261) (lf 1946378261)) (lf 66524279136309) (lf 16040730831) (lf 69826438324271)) (node (node (lf 55528894308389) (lf 128655746220096) (lf 55528894308389) (lf 55528894308389)) (lf 68723570810925) (lf 51133398278171) (lf 208915598770236)) (node (node (lf 8560081976655523119240) (lf 139654889193596) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691323553) (lf 57731139264549) (lf 3227927)))) (node (node (node (node (lf 1335443) (lf 3309867) (lf 1335443) (lf 1335443)) (lf 1053937981860438178) (lf 55530236715075) (lf 131407277777063)) (node (node (lf 100615582834835) (lf 3178861) (lf 100615582834835) (lf 100615582834835)) (lf 132504104607913) (lf 120410416455883) (lf 1071986469458493610)) (node (node (lf 4228128799) (lf 105565196386356) (lf 4228128799) (lf 4228128799)) (lf 106115288719529) (lf 6107619411) (lf 140203773452495)) (node (node (lf 56628003282983) (lf 138552693194836) (lf 56628003282983) (lf 56628003282983)) (lf 69823350956091) (lf 68725718605853) (lf 17114833137))) (node (node (node (lf 1679517) (lf 3391803) (lf 1679517) (lf 1679517)) (lf 12684992683) (lf 1026932878649893058) (lf 66527500755017)) (node (node (lf 101715094462613) (lf 3375481) (lf 101715094462613) (lf 101715094462613)) (lf 31339638579237) (lf 6241787981) (lf 68726792429645)) (node (node (lf 14966841503) (lf 119858981978166) (lf 14966841503) (lf 14966841503)) (lf 34638710399027) (lf 14832803989) (lf 16175177937)) (node (node (lf 127005875298467) (lf 139652607492186) (lf 127005875298467) (lf 127005875298467)) (lf 140200686117051) (lf 1826911) (lf 3187075))) (node (node (node (lf 5570224147) (lf 3342661) (lf 5570224147) (lf 5570224147)) (lf 7449468971) (lf 118211393151171) (lf 132506789404873)) (node (node (lf 102814874558611) (lf 3383707) (lf 102814874558611) (lf 102814874558611)) (lf 11437260579666835849238) (lf 5436465227) (lf 9298240007367613317292)) (node (node (lf 6644129827) (lf 128655343566906) (lf 6644129827) (lf 6644129827)) (lf 35738222026805) (lf 5839167561) (lf 2072757)) (node (node (lf 101716168335525) (lf 136354877866086) (lf 101716168335525) (lf 101716168335525)) (lf 9371810785588751483038) (lf 1144036915530023070) (lf 3260685))) (node (node (node (lf 99516339626131) (lf 3318163) (lf 99516339626131) (lf 99516339626131)) (lf 62126769446959) (lf 128107132035271) (lf 9150666052579047833768)) (node (node (lf 4093878293) (lf 102265856147496) (lf 4093878293) (lf 4093878293)) (lf 66524279136297) (lf 14966972615) (lf 110621361578709332567638062)) (node (node (lf 95119098552483) (lf 139650862661696) (lf 95119098552483) (lf 95119098552483)) (lf 106115557187757) (lf 12765570287955624935450) (lf 2072813)) (node (lf 1400875) (lf 12953559201) (lf 13134568226422340206628) (lf 3178785)))) (node (node (node (node (lf 1122313) (lf 3195187) (lf 1122313) (lf 1122313)) (lf 1417261) (lf 55531042086981) (lf 130857454854310)) (node (node (lf 118209782161559) (lf 3309935) (lf 118209782161559) (lf 118209782161559)) (lf 1080969475564880040) (lf 129207314784459) (lf 62129722712165)) (node (node (lf 4228112407) (lf 1474612) (lf 4228112407) (lf 4228112407)) (lf 136901614297257) (lf 6107586579) (lf 8855513644349823500462)) (node (node (lf 56628540203047) (lf 125358687682646) (lf 56628540203047) (lf 56628540203047)) (lf 69823350956079) (lf 12839492372788570325020) (lf 17114734785))) (node (node (node (lf 647215) (lf 3277117) (lf 647215) (lf 647215)) (lf 15906250925) (lf 1630279) (lf 62129454227497)) (node (node (lf 6789122479188201341064) (lf 3473785) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11363446580124630417428) (lf 14027432139) (lf 132507057873125)) (node (node (lf 88521357631641) (lf 128655075131446) (lf 88521357631641) (lf 88521357631641)) (lf 11584825526706189451290) (lf 6376054855) (lf 16174948529)) (node (node (lf 1035927981128999074) (lf 1966192) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 140200686117039) (lf 69825364451359) (lf 3260675))) (node (node (node (lf 10403111059) (lf 3162443) (lf 10403111059) (lf 10403111059)) (lf 11879702699) (lf 963883583378350274) (lf 128108608430249)) (node (node (lf 120407194820755) (lf 3539327) (lf 120407194820755) (lf 120407194820755)) (lf 104465954168982) (lf 5302214727) (lf 69826572574823)) (node (node (lf 11476983971) (lf 139650460008506) (lf 11476983971) (lf 11476983971)) (lf 68723570860085) (lf 8120885273) (lf 1135043460841767092)) (node (node (lf 128104984289447) (lf 136355146301546) (lf 128104984289447) (lf 128104984289447)) (lf 35738356260913) (lf 6778806339) (lf 3211535))) (node (node (node (lf 117110136316053) (lf 3391845) (lf 117110136316053) (lf 117110136316053)) (lf 11215908654132681343016) (lf 114912455598217) (lf 59930565173291)) (node (node (lf 10537361557) (lf 117659019165736) (lf 10537361557) (lf 10537361557)) (lf 66524816023605) (lf 1712209) (lf 132507192090831)) (node (node (lf 125906229436579) (lf 128656283091016) (lf 125906229436579) (lf 125906229436579)) (lf 103916399665309) (lf 122610379350171) (lf 2089087)) (node (lf 10994736881380318609451) (lf 1597507) (lf 130307766132933) (lf 3178789)))) (node (node (node (node (lf 11275534473) (lf 3473717) (lf 11275534473) (lf 11275534473)) (lf 3288703013) (lf 117111478853827) (lf 1908841)) (node (node (lf 819742003801809042) (lf 3457393) (lf 819742003801809042) (lf 819742003801809042)) (lf 3557187603) (lf 129207314768067) (lf 59930565189677)) (node (node (lf 10805829783) (lf 131953475846196) (lf 10805829783) (lf 10805829783)) (lf 101716973658265) (lf 46734814781461) (lf 13577312605488510992464)) (node (node (lf 96218610196643) (lf 136353804124246) (lf 96218610196643) (lf 96218610196643)) (lf 69823216705567) (lf 139103053766861) (lf 16712081601))) (node (node (node (lf 1695919) (lf 3375425) (lf 1695919) (lf 1695919)) (lf 8707709976289488486564) (lf 12027664488512367419458) (lf 66528037642281)) (node (node (lf 828750302635278472) (lf 3219847) (lf 828750302635278472) (lf 828750302635278472)) (lf 12685090997) (lf 14027432133) (lf 130307900350669)) (node (node (lf 105563922088092) (lf 139650191573046) (lf 105563922088092) (lf 105563922088092)) (lf 103916399583387) (lf 47834326425623) (lf 679987)) (node (node (lf 26940786663461) (lf 126459138850916) (lf 26940786663461) (lf 26940786663461)) (lf 140200551866551) (lf 122610245099727) (lf 3482023))) (node (node (node (lf 46732801122323) (lf 3244369) (lf 46732801122323) (lf 46732801122323)) (lf 11745452199) (lf 44535120453701) (lf 128108474212521)) (node (node (lf 981871590655615122) (lf 105563317338136) (lf 981871590655615122) (lf 981871590655615122)) (lf 1515577) (lf 7449862223) (lf 69826572574767)) (node (node (lf 55528088969251) (lf 119859653066816) (lf 55528088969251) (lf 55528088969251)) (lf 35738221977629) (lf 8120770585) (lf 2039993)) (node (node (lf 101716168319113) (lf 138554572243056) (lf 101716168319113) (lf 101716168319113)) (lf 11806208974138999439392) (lf 6913024035) (lf 3326223))) (node (node (node (lf 1237015) (lf 3359079) (lf 1237015) (lf 1237015)) (lf 106114751783085) (lf 8560226109437932765320) (lf 13355938164705535279146)) (node (node (lf 12684894365) (lf 126455112319016) (lf 12684894365) (lf 12684894365)) (lf 35737953443865) (lf 132505178579145) (lf 132507192058031)) (node (node (lf 810742502202319010) (lf 117661971955796) (lf 810742502202319010) (lf 810742502202319010)) (lf 106115557138589) (lf 999920078253801626) (lf 210015244501054)) (node (lf 102815948431523) (lf 5033746499) (lf 1062977070777794724) (lf 3227943))))) (node (node (node (node (node (lf 548883) (lf 3195179) (lf 548883) (lf 548883)) (lf 129205167055019) (lf 13624729795) (lf 13208337187768711561254)) (node (node (lf 47832447049751) (lf 3391851) (lf 47832447049751) (lf 47832447049751)) (lf 106114751766697) (lf 58829979607107) (lf 131407411765419)) (node (node (lf 8117414157133615939732) (lf 139649252048936) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288719541) (lf 6107603027) (lf 131407411994799)) (node (node (lf 1368103) (lf 128657088397396) (lf 1368103) (lf 1368103)) (lf 9298023808193998979228) (lf 1810525) (lf 17114587327))) (node (node (node (lf 630829) (lf 3522871) (lf 630829) (lf 630829)) (lf 7315365933) (lf 125907840344261) (lf 66528037642343)) (node (node (lf 3825410069) (lf 3473779) (lf 3825410069) (lf 3825410069)) (lf 92484965266054652776169490) (lf 5167996997) (lf 62129722662957)) (node (node (lf 14966579355) (lf 105565330604086) (lf 14966579355) (lf 14966579355)) (lf 9150449853405433495704) (lf 12544200348022960848916) (lf 16175194321)) (node (node (lf 127005875314855) (lf 126458467762266) (lf 127005875314855) (lf 127005875314855)) (lf 106115691405495) (lf 1135028616763703452) (lf 139654621692096))) (node (node (node (lf 3422724115) (lf 3490115) (lf 3422724115) (lf 3422724115)) (lf 7449485359) (lf 118211393167559) (lf 128108608659657)) (node (node (lf 10404368998033204142098) (lf 3473789) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11437260579666835947558) (lf 15906611405) (lf 9298240007368016167116)) (node (node (lf 6644080675) (lf 1523770) (lf 6644080675) (lf 6644080675)) (lf 103366643761306) (lf 14430027926) (lf 2039989)) (node (node (lf 89464347826477860678582280) (lf 139653278580836) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 7084410014100092207262) (lf 140202699579599) (lf 3178765))) (node (node (node (lf 86321931657363) (lf 3391835) (lf 86321931657363) (lf 86321931657363)) (lf 16040583343) (lf 114912455614661) (lf 9150666052579048063176)) (node (node (lf 6241361947) (lf 138548666662936) (lf 6241361947) (lf 6241361947)) (lf 35737953558569) (lf 13893198023) (lf 69826438291535)) (node (node (lf 55528894341157) (lf 131954281152576) (lf 55528894341157) (lf 55528894341157)) (lf 68723570810909) (lf 52232909905995) (lf 208915598639164)) (node (lf 8560118005452542083208) (lf 12953575585) (lf 59930162520101) (lf 3162395)))) (node (node (node (node (lf 1597587) (lf 3178801) (lf 1597587) (lf 1597587)) (lf 1053944579064430763) (lf 55531042021443) (lf 128108608413863)) (node (node (lf 118207768879251) (lf 3309933) (lf 118207768879251) (lf 118207768879251)) (lf 864788446912544936) (lf 129206509478091) (lf 129758144315562)) (node (node (lf 6375612447) (lf 109963242962996) (lf 6375612447) (lf 6375612447)) (lf 106115288719513) (lf 5839151171) (lf 140203773452463)) (node (node (lf 56628540153895) (lf 139652204838996) (lf 56628540153895) (lf 56628540153895)) (lf 35738356211759) (lf 68725718556749) (lf 17114833089))) (node (node (node (lf 1679533) (lf 3440955) (lf 1679533) (lf 1679533)) (lf 15906218155) (lf 1026937276696404162) (lf 66527500754985)) (node (node (lf 88520954929289) (lf 3408249) (lf 88520954929289) (lf 88520954929289)) (lf 33538661834789) (lf 6241755205) (lf 68726792429613)) (node (node (lf 1318945) (lf 1490998) (lf 1318945) (lf 1318945)) (lf 34638576115755) (lf 14295802005) (lf 16175177905)) (node (node (lf 127005875364007) (lf 1867876) (lf 127005875364007) (lf 127005875364007)) (lf 106115691372719) (lf 69825364451415) (lf 3195139))) (node (node (node (lf 5570256915) (lf 3211591) (lf 5570256915) (lf 5570256915)) (lf 4228243495) (lf 127007486173379) (lf 132506789404841)) (node (node (lf 120407060603027) (lf 3408255) (lf 120407060603027) (lf 120407060603027)) (lf 105015777091735) (lf 5436465223) (lf 1957999)) (node (node (lf 87650737709102135901454371) (lf 131953878499386) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723839311931) (lf 8120885333) (lf 1876181)) (node (node (lf 128104447402149) (lf 138553901154406) (lf 128104447402149) (lf 128104447402149)) (lf 9371810785588483047582) (lf 1144036915261587614) (lf 3293453))) (node (node (node (lf 117108525670547) (lf 3342687) (lf 117108525670547) (lf 117108525670547)) (lf 35737416605737) (lf 114912455614601) (lf 9150666052578913616040)) (node (node (lf 6241361941) (lf 105564391079976) (lf 6241361941) (lf 6241361941)) (lf 66524279136281) (lf 16040714439) (lf 110621361574202983892762670)) (node (node (lf 99517145063587) (lf 116561655005256) (lf 99517145063587) (lf 99517145063587)) (lf 106115557187741) (lf 12765561280206010400794) (lf 2072797)) (node (lf 58827831861283) (lf 12953526449) (lf 13134550210374361710628) (lf 3211553)))) (node (node (node (node (lf 40134926082057) (lf 3375413) (lf 40134926082057) (lf 40134926082057)) (lf 3020251173) (lf 11953868503918762827842) (lf 1071984270166769830)) (node (node (lf 118208171532435) (lf 3375473) (lf 118208171532435) (lf 118208171532435)) (lf 3691421747) (lf 120410416439491) (lf 68727060930667)) (node (node (lf 6375596055) (lf 125356405981236) (lf 6375596055) (lf 6375596055)) (lf 136901614297241) (lf 1744981) (lf 9372026984762365821102)) (node (node (lf 10846928735012546469922) (lf 126458199326806) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 69823350956063) (lf 121510733455565) (lf 16980582641))) (node (node (node (lf 148439304618014) (lf 3277119) (lf 148439304618014) (lf 148439304618014)) (lf 12684992677) (lf 56630687899719) (lf 66527500738633)) (node (node (lf 720660063086346376) (lf 3506553) (lf 720660063086346376) (lf 720660063086346376)) (lf 11363464594523139899412) (lf 13758980293) (lf 139104396091627)) (node (node (lf 106113677910169) (lf 131953610063926) (lf 106113677910169) (lf 106113677910169)) (lf 11584834533905444192282) (lf 6376054807) (lf 8892402629997261095088)) (node (node (lf 1035927981531660455) (lf 2031736) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 140200686117023) (lf 69825364418639) (lf 3293443))) (node (node (node (lf 84672462880915) (lf 3195211) (lf 84672462880915) (lf 84672462880915)) (lf 11879702695) (lf 1035941177416278210) (lf 136905372803301)) (node (node (lf 120409073901723) (lf 92369177608216) (lf 120409073901723) (lf 120409073901723)) (lf 101167352037526) (lf 7449731147) (lf 62129856897103)) (node (node (lf 93469629776035) (lf 109964048269376) (lf 93469629776035) (lf 93469629776035)) (lf 68723570860077) (lf 8120868937) (lf 2039929)) (node (node (lf 128105521160359) (lf 138554169589866) (lf 128105521160359) (lf 128105521160359)) (lf 11806208975238779568176) (lf 6778806307) (lf 3244303))) (node (node (node (lf 810733705035423890) (lf 3424613) (lf 810733705035423890) (lf 810733705035423890)) (lf 11216124826914795126824) (lf 128106595131529) (lf 61030076801067)) (node (node (lf 12684861595) (lf 119858042454056) (lf 12684861595) (lf 12684861595)) (lf 31339638497305) (lf 1513254010252525640) (lf 132507192090799)) (node (node (lf 99517413531813) (lf 131954818023496) (lf 99517413531813) (lf 99517413531813)) (lf 139100906021037) (lf 121510733373595) (lf 69826438225983)) (node (lf 96218878664867) (lf 4765294659) (lf 15638241477) (lf 3227941)))) (node (node (node (node (lf 13423018121) (lf 3522869) (lf 13423018121) (lf 13423018121)) (lf 4094042157) (lf 125907571876035) (lf 62129454243941)) (node (node (lf 963857191877664914) (lf 3482023) (lf 963857191877664914) (lf 963857191877664914)) (lf 3959873587) (lf 981897982156300482) (lf 68726792478797)) (node (node (lf 12819112095) (lf 136351522422836) (lf 12819112095) (lf 12819112095)) (lf 106115288604825) (lf 6241820741) (lf 13577312605488510992432)) (node (node (lf 100616656707747) (lf 138552827412566) (lf 100616656707747) (lf 100616656707747)) (lf 69823216672815) (lf 139103053766813) (lf 139654890193136))) (node (node (node (lf 13825851550) (lf 3408193) (lf 13825851550) (lf 13825851550)) (lf 1433647) (lf 12027736550504854519879) (lf 62129453998121)) (node (node (lf 828750302635262088) (lf 3375485) (lf 828750302635262088) (lf 828750302635262088)) (lf 12685058197) (lf 14832771277) (lf 139104127639757)) (node (node (lf 105563922088088) (lf 105565599039546) (lf 105563922088088) (lf 105563922088088)) (lf 105015911211163) (lf 52232641372183) (lf 203416228479026)) (node (node (lf 31338833174565) (lf 128658162139236) (lf 31338833174565) (lf 31338833174565)) (lf 140200551866543) (lf 140202699612375) (lf 3547567))) (node (node (node (lf 29139004497941) (lf 3375445) (lf 29139004497941) (lf 29139004497941)) (lf 12819226795) (lf 4899528773) (lf 136905372803273)) (node (node (lf 981886983952629915) (lf 116558433779736) (lf 981886983952629915) (lf 981886983952629915)) (lf 35737953558581) (lf 14027448523) (lf 69826438324327)) (node (node (lf 55528894275619) (lf 1572928) (lf 55528894275619) (lf 55528894275619)) (lf 68723839311925) (lf 1794139) (lf 2072701)) (node (node (lf 128105521160357) (lf 139654083887216) (lf 128105521160357) (lf 128105521160357)) (lf 12953575613) (lf 7181459523) (lf 3178773))) (node (node (node (lf 30238247673875) (lf 3408231) (lf 30238247673875) (lf 30238247673875)) (lf 132503030849709) (lf 1044945627757707400) (lf 13355929156955920744490)) (node (node (lf 14832378013) (lf 128654135607336) (lf 14832378013) (lf 14832378013)) (lf 66524816023593) (lf 114912791199944) (lf 140203907735759)) (node (node (lf 1026915284316102818) (lf 119860995244116) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 139101174472877) (lf 122060556427418) (lf 1720444884026638398)) (node (lf 129204227498147) (lf 5570617411) (lf 1892455) (lf 3309863))))) (node (node (node (node (node (lf 548899) (lf 3244331) (lf 548899) (lf 548899)) (lf 129205167022243) (lf 111063963566275) (lf 13208364209916567142438)) (node (node (lf 10256777031044749778962) (lf 3441003) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 132503030833321) (lf 12175256455500821782594) (lf 130857723322570)) (node (node (lf 1302559) (lf 100067638165556) (lf 1302559) (lf 1302559)) (lf 101717107974313) (lf 5704933443) (lf 140203773485263)) (node (node (lf 30239321546787) (lf 131955623329876) (lf 30239321546787) (lf 30239321546787)) (lf 1564735) (lf 68725718605909) (lf 140203706269886))) (node (node (node (lf 147339658756124) (lf 3211577) (lf 147339658756124) (lf 147339658756124)) (lf 11879686315) (lf 125908377215173) (lf 62129454243913)) (node (node (lf 88520954929301) (lf 3539315) (lf 88520954929301) (lf 88520954929301)) (lf 1482805) (lf 7315497035) (lf 68727060930637)) (node (node (lf 12819095703) (lf 116560447045686) (lf 12819095703) (lf 12819095703)) (lf 9150449853405299277976) (lf 14832804037) (lf 16175194289)) (node (node (lf 100617059360931) (lf 136354072559706) (lf 100617059360931) (lf 100617059360931)) (lf 106115691405487) (lf 1135028616763637916) (lf 138555110064320))) (node (node (node (lf 5570207763) (lf 3195205) (lf 5570207763) (lf 5570207763)) (lf 3154468903) (lf 127007486189767) (lf 128108608659625)) (node (node (lf 102815008792731) (lf 3539325) (lf 102815008792731) (lf 102815008792731)) (lf 11437260579666835947542) (lf 8707854109071898132676) (lf 9298240007368016167084)) (node (node (lf 2886000675) (lf 125356808634426) (lf 2886000675) (lf 2886000675)) (lf 104466155389082) (lf 122060220711062) (lf 2072805)) (node (node (lf 89464347826477860678565896) (lf 128658296356966) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 9371810785588751548590) (lf 140202699579551) (lf 3195149))) (node (node (node (lf 99516071190675) (lf 3440987) (lf 99516071190675) (lf 99516071190675)) (lf 8781505959783715651750) (lf 128106595147973) (lf 9150666052579048063144)) (node (node (lf 2214830101) (lf 98967321215016) (lf 2214830101) (lf 2214830101)) (lf 35737953558553) (lf 14966972619) (lf 69826438291503)) (node (node (lf 10773132750418941878306) (lf 136352327729216) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 95509714830349899919622172) (lf 12765570287955625001034) (lf 1711436585126035516)) (node (lf 8560118009301034123400) (lf 12953559225) (lf 59930162274341) (lf 3244315)))) (node (node (node (node (lf 1597603) (lf 3211569) (lf 1597603) (lf 1597603)) (lf 1053944578930204834) (lf 55530505183301) (lf 131407143297191)) (node (node (lf 100615985504407) (lf 3342701) (lf 100615985504407) (lf 100615985504407)) (lf 1080961229026328744) (lf 120410282221763) (lf 130857655943338)) (node (node (lf 4228112411) (lf 116560312827956) (lf 4228112411) (lf 4228112411)) (lf 136902151184567) (lf 5839151123) (lf 9372026984762366017742)) (node (node (lf 56628003266595) (lf 119861129461846) (lf 56628003266595) (lf 56628003266595)) (lf 35738356211743) (lf 68725718556701) (lf 17114800369))) (node (node (node (lf 13691617436) (lf 3522875) (lf 13691617436) (lf 13691617436)) (lf 11879686309) (lf 1026937276964839618) (lf 66528037642341)) (node (node (lf 101715631349911) (lf 3424633) (lf 101715631349911) (lf 101715631349911)) (lf 11363464596172608782372) (lf 7315497029) (lf 110016382146554406048989228)) (node (node (lf 35736342732825) (lf 125356540198966) (lf 35736342732825) (lf 35736342732825)) (lf 11584834534455804051498) (lf 120960574849172) (lf 16175145169)) (node (node (lf 819750800968704162) (lf 1884262) (lf 819750800968704162) (lf 819750800968704162)) (lf 106115691372703) (lf 52232909938719) (lf 3219847))) (node (node (node (lf 10134659219) (lf 3227975) (lf 10134659219) (lf 10134659219)) (lf 7449468967) (lf 127008023044291) (lf 136904835915977)) (node (node (lf 120409073885339) (lf 3441023) (lf 120409073885339) (lf 120409073885339)) (lf 105015642742935) (lf 6376005711) (lf 62129856929895)) (node (node (lf 11208532131) (lf 136351925076026) (lf 11208532131) (lf 11208532131)) (lf 33539064504365) (lf 5839167513) (lf 1876149)) (node (node (lf 101716705222823) (lf 139653412798566) (lf 101716705222823) (lf 101716705222823)) (lf 9371806279240076607646) (lf 6913040483) (lf 3326221))) (node (node (node (lf 99516339658901) (lf 3514795) (lf 99516339658901) (lf 99516339658901)) (lf 62126769446957) (lf 128106595147913) (lf 1925227)) (node (node (lf 6241624093) (lf 109962437656616) (lf 6241624093) (lf 6241624093)) (lf 35737953542185) (lf 16040845519) (lf 132507192090855)) (node (node (lf 125905424130211) (lf 1638472) (lf 125905424130211) (lf 125905424130211)) (lf 139101174472891) (lf 12765570287405265141786) (lf 2072765)) (node (lf 10994520702001000833058) (lf 12953460897) (lf 13134568224772871192612) (lf 3277089)))) (node (node (node (node (lf 145140366901257) (lf 3391797) (lf 145140366901257) (lf 145140366901257)) (lf 4094009387) (lf 11953940561512800755778) (lf 127558852591782)) (node (node (lf 118209782145171) (lf 3408241) (lf 118209782145171) (lf 118209782145171)) (lf 3959857203) (lf 129206509461699) (lf 68726792478821)) (node (node (lf 6375858207) (lf 126455917625396) (lf 6375858207) (lf 6375858207)) (lf 106115288703145) (lf 5704933445) (lf 9372026984762097385646)) (node (node (lf 10847144907794660253730) (lf 128657222615126) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 69823216705591) (lf 139103053766869) (lf 16980582593))) (node (node (node (lf 1433759) (lf 3309887) (lf 1433759) (lf 1433759)) (lf 15906218149) (lf 56630687883331) (lf 66527500738601)) (node (node (lf 828750302635278484) (lf 3539321) (lf 828750302635278484) (lf 828750302635278484)) (lf 11363464596172608667668) (lf 14832738507) (lf 132507057873101)) (node (node (lf 106113677893785) (lf 136351656640566) (lf 106113677893785) (lf 106113677893785)) (lf 105016045559979) (lf 5839052823) (lf 811091)) (node (node (lf 1035927981531652258) (lf 2064508) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 105015911309487) (lf 69825364418591) (lf 3350935))) (node (node (node (lf 1220629) (lf 3293515) (lf 1220629) (lf 1220629)) (lf 12819243183) (lf 1035945575865442498) (lf 132506789388489)) (node (node (lf 120409073868947) (lf 98966247473176) (lf 120409073868947) (lf 120409073868947)) (lf 855785096552431766) (lf 6375989319) (lf 62129856897071)) (node (node (lf 1351717) (lf 116561118134336) (lf 1351717) (lf 1351717)) (lf 68723570860061) (lf 5704851481) (lf 206716307046456)) (node (node (lf 128104447402121) (lf 139653681234026) (lf 128104447402121) (lf 128104447402121)) (lf 11806208975238779568160) (lf 7181492323) (lf 3260687))) (node (node (node (lf 954862087519248530) (lf 3457381) (lf 954862087519248530) (lf 954862087519248530)) (lf 11216124835161333678124) (lf 1044949476249747652) (lf 13355938164705535475786)) (node (node (lf 14832345243) (lf 1376296) (lf 14832345243) (lf 14832345243)) (lf 66524279119913) (lf 114912858317001) (lf 140203907735783)) (node (node (lf 125905692598437) (lf 136352864600136) (lf 125905692598437) (lf 125905692598437)) (lf 139100906021021) (lf 122610245001371) (lf 210015244632158)) (node (lf 102816082665643) (lf 5033730115) (lf 15638241445) (lf 3309861)))) (node (node (node (node (lf 13423149193) (lf 3359031) (lf 13423149193) (lf 13423149193)) (lf 7315267629) (lf 117111747289283) (lf 66527500755045)) (node (node (lf 963870386419859607) (lf 3359091) (lf 963870386419859607) (lf 963870386419859607)) (lf 3691405347) (lf 1053955576194228418) (lf 68726792478765)) (node (node (lf 14966595743) (lf 138550545711156) (lf 14966595743) (lf 14966595743)) (lf 136902151184553) (lf 6241820693) (lf 13577312605488242360368)) (node (node (lf 127004935774371) (lf 139652339056726) (lf 127004935774371) (lf 127004935774371)) (lf 69823216672799) (lf 139103053717709) (lf 1144052860462170304))) (node (node (node (lf 1204243) (lf 3440961) (lf 1204243) (lf 1204243)) (lf 3288719403) (lf 113812943986883) (lf 66527500509225)) (node (node (lf 1269787) (lf 3391869) (lf 1269787) (lf 1269787)) (lf 12148056213) (lf 15906513101) (lf 139104127639725)) (node (node (lf 1335331) (lf 109963645616186) (lf 1335331) (lf 1335331)) (lf 104466222637226) (lf 122609976533143) (lf 2072825)) (node (node (lf 31339370061861) (lf 131956697071716) (lf 31339370061861) (lf 31339370061861)) (lf 140200551866527) (lf 122610245099679) (lf 3383707))) (node (node (node (lf 46732801155093) (lf 3391829) (lf 46732801155093) (lf 46732801155093)) (lf 16040452267) (lf 5436416071) (lf 136905372803241)) (node (node (lf 1286173) (lf 1245208) (lf 1286173) (lf 1286173)) (lf 31339772813353) (lf 14027448519) (lf 61030076833839)) (node (node (lf 29140078370853) (lf 125357211287616) (lf 29140078370853) (lf 29140078370853)) (lf 68723839311917) (lf 52233044189259) (lf 68726792364093)) (node (node (lf 6789194545579406164104) (lf 138555109113976) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691389105) (lf 7181459491) (lf 3227925))) (node (node (node (lf 30238650343447) (lf 3424615) (lf 30238650343447) (lf 30238650343447)) (lf 106114751783081) (lf 1044949476249747592) (lf 13355938164155175485482)) (node (node (lf 12684861589) (lf 131952670539816) (lf 12684861589) (lf 12684861589)) (lf 66524816023577) (lf 131955422773452) (lf 140203907735727)) (node (node (lf 1026919682362613922) (lf 1736788) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 139101174472861) (lf 999920078253801626) (lf 1720444884026638398)) (node (lf 129205167038635) (lf 97322144410151951708749891) (lf 61029942616103) (lf 3457321))))) (node (node (node (node (node (lf 141841429446674) (lf 3260715) (lf 141841429446674) (lf 141841429446674)) (lf 837765199746654370) (lf 1613893) (lf 131407277777095)) (node (node (lf 87421443301523) (lf 3457387) (lf 87421443301523) (lf 87421443301523)) (lf 132504104607917) (lf 12175328513094859710530) (lf 130857723322538)) (node (node (lf 2214846491) (lf 102266661453876) (lf 2214846491) (lf 2214846491)) (lf 101717107974297) (lf 5704933395) (lf 140203773485231)) (node (node (lf 56627600613411) (lf 136353669906516) (lf 56627600613411) (lf 56627600613411)) (lf 35738356244535) (lf 68725718605901) (lf 17114833145))) (node (node (node (lf 1417373) (lf 3359035) (lf 1417373) (lf 1417373)) (lf 11611234469) (lf 954875284611965122) (lf 62129454243881)) (node (node (lf 84122774184073) (lf 3252619) (lf 84122774184073) (lf 84122774184073)) (lf 33538930286643) (lf 5436448837) (lf 68727060930605)) (node (node (lf 14966579351) (lf 117659958689846) (lf 14966579351) (lf 14966579351)) (lf 1531963) (lf 121510330671253) (lf 16175177961)) (node (node (lf 127005338427555) (lf 138553095848026) (lf 127005338427555) (lf 127005338427555)) (lf 106115691405471) (lf 1135028616360984732) (lf 3162371))) (node (node (node (lf 1812127763) (lf 3227973) (lf 1812127763) (lf 1812127763)) (lf 4228243499) (lf 127008023060679) (lf 136905372803303)) (node (node (lf 120407194837147) (lf 3359103) (lf 120407194837147) (lf 120407194837147)) (lf 11437233557518980268054) (lf 1695823) (lf 9298226494919463764140)) (node (node (lf 3422871587) (lf 126456320278586) (lf 3422871587) (lf 3422871587)) (lf 1548349) (lf 122060220711062) (lf 2072789)) (node (node (lf 97318121824421) (lf 131956831289446) (lf 97318121824421) (lf 97318121824421)) (lf 9371810785588751548574) (lf 1004422578034032798) (lf 3244301))) (node (node (node (lf 117108257235091) (lf 3277149) (lf 117108257235091) (lf 117108257235091)) (lf 1450033) (lf 110514274869385) (lf 9150634525732254580904)) (node (node (lf 6241394717) (lf 100066832859176) (lf 6241394717) (lf 6241394717)) (lf 66524816023607) (lf 16040714443) (lf 110620845065368920025317422)) (node (node (lf 10773348923201055662114) (lf 138551351017536) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 106115557187765) (lf 12765570287955625000986) (lf 1711436585126035516)) (node (lf 8560118009301034107016) (lf 12953559217) (lf 13134568226422340206660) (lf 3277083)))) (node (node (node (node (lf 13020446866) (lf 3309873) (lf 13020446866) (lf 13020446866)) (lf 1053944579064422562) (lf 55531042054213) (lf 130857454854342)) (node (node (lf 118208171548823) (lf 3285391) (lf 118208171548823) (lf 118208171548823)) (lf 1080969475564880044) (lf 129206375243971) (lf 1941613)) (node (node (lf 6375596059) (lf 117659824472116) (lf 6375596059) (lf 6375596059)) (lf 101717107875993) (lf 6107586627) (lf 9372026984762366017710)) (node (node (lf 56628540137507) (lf 1753174) (lf 56628540137507) (lf 56628540137507)) (lf 69823350956087) (lf 12839352759550854397980) (lf 17114800321))) (node (node (node (lf 385055) (lf 3178813) (lf 385055) (lf 385055)) (lf 12685025453) (lf 1026937276964864197) (lf 62129454227529)) (node (node (lf 88520954912905) (lf 3449251) (lf 88520954912905) (lf 88520954912905)) (lf 11363464596172608782356) (lf 7315628109) (lf 110016824881924623630434348)) (node (node (lf 1297054836638056472) (lf 126456051843126) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 11584834534455804051482) (lf 1761367) (lf 16175145137)) (node (node (lf 1035923583082487970) (lf 1917034) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 140200686117047) (lf 69825364451407) (lf 3227907))) (node (node (node (lf 10403094675) (lf 3342663) (lf 10403094675) (lf 10403094675)) (lf 7449600047) (lf 127008023109831) (lf 136904835915945)) (node (node (lf 102815008776339) (lf 3473791) (lf 102815008776339) (lf 102815008776339)) (lf 104465954168998) (lf 7449747535) (lf 69826572574827)) (node (node (lf 11476967587) (lf 138550948364346) (lf 11476967587) (lf 11476967587)) (lf 33539064504349) (lf 8120885321) (lf 1745077)) (node (node (lf 97318121824393) (lf 131957099724906) (lf 97318121824393) (lf 97318121824393)) (lf 1581121) (lf 7181475939) (lf 3162383))) (node (node (node (lf 117108525703317) (lf 3375461) (lf 117108525703317) (lf 117108525703317)) (lf 62126769446953) (lf 128107132035269) (lf 61030211084331)) (node (node (lf 10805813403) (lf 116559507521576) (lf 10805813403) (lf 10805813403)) (lf 35737953542169) (lf 8781650092566125297862) (lf 140203907735787)) (node (node (lf 99517413499043) (lf 125357748158536) (lf 99517413499043) (lf 99517413499043)) (lf 103916399665325) (lf 122610379350219) (lf 16980484317)) (node (lf 10994736874783114616866) (lf 7121298999747529801888) (lf 13134568226422339960868) (lf 3359011)))) (node (node (node (node (lf 110512261243017) (lf 3424565) (lf 110512261243017) (lf 110512261243017)) (lf 7315234859) (lf 112713432342723) (lf 130857387475110)) (node (node (lf 118209782210711) (lf 3441009) (lf 118209782210711) (lf 118209782210711)) (lf 3557187619) (lf 129207314800843) (lf 59930565189709)) (node (node (lf 10805829787) (lf 128654940913716) (lf 10805829787) (lf 10805829787)) (lf 106115288703129) (lf 51132995624981) (lf 1974385)) (node (node (lf 10847144912193109418018) (lf 131955757547606) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 69823216705583) (lf 121510733455517) (lf 16980517057))) (node (node (node (lf 1695903) (lf 3350935) (lf 1695903) (lf 1695903)) (lf 15906349229) (lf 56630687948871) (lf 57731139051561)) (node (node (lf 828746454143238280) (lf 3187075) (lf 828746454143238280) (lf 828746454143238280)) (lf 103916265447589) (lf 15906480331) (lf 132507057873069)) (node (node (lf 88521290514584) (lf 138550679928886) (lf 88521290514584) (lf 88521290514584)) (lf 105016045559963) (lf 52232641470535) (lf 811059)) (node (node (lf 1384489) (lf 2080894) (lf 1384489) (lf 1384489)) (lf 105015911309471) (lf 12913148743045081579550) (lf 3449251))) (node (node (node (lf 29138736029715) (lf 3178833) (lf 29138736029715) (lf 29138736029715)) (lf 16040468655) (lf 1646665) (lf 132506789388457)) (node (node (lf 837756402579759250) (lf 100065759117336) (lf 837756402579759250) (lf 837756402579759250)) (lf 104465886920854) (lf 7449731143) (lf 69826572574799)) (node (node (lf 29139809902627) (lf 117660629778496) (lf 29139809902627) (lf 29139809902627)) (lf 35738221977645) (lf 8120868889) (lf 2040041)) (node (node (lf 128104984289445) (lf 136355548954736) (lf 128104984289445) (lf 128104984289445)) (lf 11806208975238511067168) (lf 6913024067) (lf 3293455))) (node (node (node (lf 954862087519273109) (lf 3539301) (lf 954862087519273109) (lf 954862087519273109)) (lf 97318524526761) (lf 936859236700815496) (lf 13355938164705535475754)) (node (node (lf 10805813397) (lf 125355600674856) (lf 10805813397) (lf 10805813397)) (lf 66524279119897) (lf 132505178595529) (lf 132507192058063)) (node (node (lf 125906229502117) (lf 138551887888456) (lf 125906229502117) (lf 125906229502117)) (lf 106115557138605) (lf 122060556427466) (lf 210015244632126)) (node (lf 129204361732267) (lf 5570601027) (lf 128108474179749) (lf 3162407)))) (node (node (node (node (lf 368669) (lf 3408183) (lf 368669) (lf 368669)) (lf 4094009381) (lf 125907840311491) (lf 57731273498697)) (node (node (lf 963870386419851410) (lf 3391859) (lf 963870386419851410) (lf 963870386419851410)) (lf 3691405331) (lf 1053962173398221003) (lf 68727060930661)) (node (node (lf 10671579287) (lf 139650057355316) (lf 10671579287) (lf 10671579287)) (lf 136901614182553) (lf 5704818709) (lf 13577312604388730732592)) (node (node (lf 100617059377319) (lf 1785946) (lf 100617059377319) (lf 100617059377319)) (lf 96111964126363120197550110) (lf 139103053717661) (lf 139654890193088))) (node (node (node (lf 1543675923) (lf 3522881) (lf 1543675923) (lf 1543675923)) (lf 3288719399) (lf 118210990497987) (lf 132506789404901)) (node (node (lf 50029859676187) (lf 3416479) (lf 50029859676187) (lf 50029859676187)) (lf 846777897163456660) (lf 14832738501) (lf 132507057823949)) (node (node (lf 2617548835) (lf 116560715481146) (lf 2617548835) (lf 2617548835)) (lf 104466222637210) (lf 14899929286) (lf 2040037)) (node (node (lf 89464347826477860678582308) (lf 136354743648356) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 140200551833775) (lf 140202699612367) (lf 3178761))) (node (node (node (lf 46732801187861) (lf 3424597) (lf 46732801187861) (lf 46732801187861)) (lf 12819226791) (lf 44535120453641) (lf 132506789159081)) (node (node (lf 2214830107) (lf 125354526933016) (lf 2214830107) (lf 2214830107)) (lf 31339772813337) (lf 14966989007) (lf 69826438324303)) (node (node (lf 55528357437477) (lf 126456722931776) (lf 55528357437477) (lf 55528357437477)) (lf 68723839311901) (lf 52233044189211) (lf 208915598770268)) (node (node (lf 8560118009301034123428) (lf 139654620758136) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 12953575609) (lf 1876069) (lf 3277077))) (node (node (node (lf 47832447000599) (lf 3457383) (lf 47832447000599) (lf 47832447000599)) (lf 132503030849705) (lf 1044949476249731208) (lf 131407546245323)) (node (node (lf 14832345237) (lf 136350717116456) (lf 14832345237) (lf 14832345237)) (lf 66524279021593) (lf 131955422773448) (lf 140203773485287)) (node (node (lf 1026919682631049378) (lf 125358553464916) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 9298023808194401697964) (lf 120960977551514) (lf 17114718431)) (node (lf 102816082649251) (lf 13356277955) (lf 13208364209916567371846) (lf 3522857))))))
set_option maxRecDepth 524288 in
private def p2454031 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xac3624b9f8bd217bc2e88412973b068c1674b9b83462b725ccc29b072a0cba5cbca1d0eee2e561c48922878f06a416b43c5878e00d41e24b9391ea26c44db894304de0e241e9459f94960ab22cec59f0b3a00b21edc3e507b60b3a5c8c61d0eaa2a043014b8f875a02341684b8d92920d2c4b04b8b85c62e2614d83870585227e44f873a970f0a54149892094db103c53685e710ea228a5c1c16117062b525c2c5cd0b9e27123e7c8b70f9d2e0e40c82ac9703100424e4ad18bfe2b442f34b7f8f0a2df61d487a496f70a541564b79817202ec026809e96ef0a4c5204b758d2a1d7a5b9c26f0e3d2dc630d85e690bf22bc42f4873915e21ca5b7c38f16d30a4c57782db16d12db634f8abb167a1d7a5b5c5d50db62c9a5b4c8c110420b12411c84110452d9e0058051107d2d963a9879a96c7002c22680990a8d2d862e6869f0f512d7e18d83ee96bb10c429f4a85950a1dd25adcb510ef12d0e5a1854096b32c843ba4b578ffa2d5654b875496a71b2c3424b51950a1d5244cc89b11312d3e1c48776969b1a445a5c5cf0bd11f4e3e9803296931a4c3af4b478016035441f4b4594ba19da5a1c07905892d061a88762915b27dc34f88ac967f173457d4b3d94e222ea463c8c7167723244494b398e2a1a1259bcad70ec52cd656b8774966722b43aa4b318d9a17542ff4b2f85260ab258bc431162d2cb603c854295ab0584537481d95aa2072595c1b90e352ca634785e6964f062c3004b25871e2b4c1618b23919a208645788209643233443ec8af10f92c7e048830b01712c7604880b89637058415a4b19886211da58bc6cb0bfd2c563678774962729342f44b118352185a587c49d0aed20fe24e85808f771eec41f4b0d893a15fa585c6db0bfd280e501887296131b6c3004b07881a179a582c50b0f4d2c0e2d48576960301fc57fc38705892bf634a876095f7062c3014af98b9e1a5c20885e695ef173c348862d0bcd1eae45c87aa8fa31f440194af585260b12579c69514312bc61a483d4940b0bc414a834905591f0e3e18024915b281445647a9881e179a3d3c7a90f4d2bbe1ad876295db017415746e780661b9c3eb886911212bae40c85e88ef70e243bd4851916e21421c0c401096610b21bfc381004e0dfa574c30915cf068c0f24a8b86fa2a2a572c6f915c7069c3084add86120b3a51ec44f15b9264e25f842c8f7b1ef44c988ed0c6225ba4c9c63b0c5e23da440c9910c36264a3dec9bd12e618dc47e47658b3628f22b1c76511761ef4440889d0cea158c39d4ae1888a183a566c6490c21206e40d8acd0ea92b7e0cc81e295bb1bdc3074adb8306185a3bec86f0da21ef4463877c95b31d7c56bca8311752b56464886e95a70e3c3bc485b90b61dd2568ca7110dd2b3e019839f10671f544478832886710cc2ff4aa7899a2a9a566c7bb11691f6643587b580661ed43ec4acb86a20cba564c3ff08a52b1e3718774958b0a4c1584ac381aa0d1235fc6bf00591ffe3dd87fe95832a0c4374abf957a1d8a549c3af15252af6501881695771b4455cc5cd0bfd2ade2e68602956b1734368861b0c012ace1d182d09563068c3084aaf87720cfa556c83b07b12aae223860e9553097c01d485b90b6231a553c4cf0ee92a964178364902b22fc40a4871917e21c2551c81d119220e23dbc7b711591f8e45b87e295431de426c8776953f1a7c30d8a6e953b22c443f86008ffb0d2c3b147b98f721ff254dc5b9092e160254cc763152f22ac45ec8bf11792a56514881295270c0c1684a918b7a151a547c4990b012a363dd881a95170dec0164a89915622fc40a82b090bb22fc42e481990ea2062543c777150b22a4541c8c9118d2a0653888a894ff22b4457889694fb16ec2a347f9914e1fe253dc32d104f1ef44134a79888e150a53bc4470c292136453884c94eb10c42ff4a4b94962052403c7e7111e201a539c29506a20ab2538c8c910f129be2e685e894db140c39d4a5989d62962535c70b09d600ea534c2050d19299e2e786910ced29960ce864f0c29298e376868c94c3173c34a867494bf173c34a8a190cea297645d8a5b9192220252cc2630075295e2e7867c94ab1b344d64a53896e15fa528c1f50681293e1de83bb007529364388a4b917e22aa524c8dd00ba244243fc89b10fd291e1de85c50f09291606a857a94870e9c19f45498a9225b243ac7b910e9290603f82c4947f14fc4f2485b8f7a216a517c00702c628ba51ec599005928ee1dd834494731a1c3468237096e00b251bc7070e0a00ea3e8c7d10f8b00943d6c7ad0f8928d636686008f4f1e9c0034a3389321a2a518c007145f00943d388b70f8528b61618a2b915228a6464881c944f1d1c4da4a258d7a1aec0164a23892e28862df8576943f0d9c19f4a1d872a1dda50dc69f14330d6c3b04a17888e14fa50ac2f112b5284e207896c942310f4507c493080928362e189e49417063c0c88a09800e00cc3d588b90fa1281e3e88032940b1d7c501c7b71181280639d89f7113a232445449ff88021a124fec0910a8527ee311875493f3068c30a49f78c5a1d524fac749122127ce3a389e493e30bc449149ef92460bec47349ed931e153c4b649eb93d2248c178890493d30b84173890893cf279c4df89c90c36275a4f3c9e71372188c4de49e78c3a18b44e349e5936625f44f1c54b131d) (ReplayFast.packedGroup 6 0x7a43658687135d32ce4d988f50a261d544f286190c5618f431c8557135a25b44d888dd14f228f4555808f19631be401d4caf8ce607ba656c05f056532ae14a8c9b055e01640614c8785ea0a541a888ab115222f440a882916821d846438b7b19360abc257815700b2145c3e187c70f5e1f543f188010bb6030c0f7833099531924555486b8ba617443d547e98db626ba06fc2ed06920e2414a8813102a209c541883b065e0cb43bb877907aa043c12484d901be1f3c3da87e910d604bc2a685b6994f26c436789ae8a0b141428387aa994b05441034c83903e232c1628c830ef1328e4b48387127132863ea886f0bd11f8605e857a849b090c12681be810b0b145f187e10109201e061880703dd327e0fd8686993b14043eb4c9b852a0d3c64cc05f055d325e33b84a50cf932560c181be9927099c38f481b82c218d440d8b7a992305842f74c8f89ca2e02646c2f50a060a540b086350eaa22ac43888151082321c15885d10ba617342e7805f00b226b44d787a70f8610442f785530d4225b44d88c8b888e1924644c6ed0c1d321e17a834d852a0d3228cc2b10e6a14642f54c858a0a141c3d34c838b5201e42a045118a221eba5adc38905f62d6a640c6af004a223263fc09114f131f631e896e98f702442a04c798a1e210263bc189030e2822542ca850ea931d650b8a79155613b409385c898e70244168434d869a31c60ae82ac98df21443e145498a9225f2636c26f05da0f4a635c395058931a6465877498cf13ac2284c6589ba13ea631c399072e1f42630c0610f621f7a62fc7dd0f8d317614a88408fc31f843e94c5b9836316642088ca98af17344204c5598aa0bec17888e498ab23ac17a890898a7314c17482f51209314e47282e111cd22861a488a098a326dc4cf85ab131d313e14d82c2989b07dc3444c4b8b8631262e2803a988f137c274847c988b0e1c1a583d28d8308143604c439886239c17f88d698870bac17488d2988310042bf4c3f92621a54496401385fe004c0e24c3d84ba09840a94c3b834e185a61cc20517d61a1a61bcbeb0d0930d601c84e50d1a22741034c338c92183a618c4e909ca101204ec1270139307e2748454961317545844b95972a307a617c389072a248a5cac77918362e52612cc25185b275434a89c29857306c4998b15126130a63668674984f048c06b4c2593aa30744e14c23970a308634a85e6983f24ec5698920983b173c2f34c099812273c34a89bc98370e543bc4b3f9386240c4e68b3f1271306601a85ca982f1c843938684982b049c04d4559936625b42ac88dc9827108423b4c11883211da607c55113653036093809e94ab29544d74c0b8c6218e44df42f985f2239c17288d285f30be417188d698131a4c34f89ba9807096401d4c01925a22944824551931e154446e48a38b26228a5c1c09505a12db65a0875f15771a7c48948c986a21a7c4528abd0ec122fe01480d69173173445bc18b1082180c29cc539058d22be342889d0d91223e0a7888e914f18e43aa48a582c229ca451c56f0b2e227401648a1852a0bb40b082ac913f0e1c17183d2913b1a14115868c911f089c0bc486d95460f4a434c15f14dd218e1498c0290c318845c148558c362aea41bc2511801009641b8024806721a4019400790d2001a429c86910a91f2644787c88f67223c3d947b1911e1ec23d7c8a70f5d1fce45387f28fc3229c3f047dd914e1f72151c8b90545210e45c8852900722e44014801916e20023fbc8b70fed1f5e45787d6908322fc44f482d917e218a414c8bf10511f5646487d4829723240a54811919221823f7c84110590ff643683fc8e77229439d47d791421cea3eac89d0e751f36451873a87fb210c1fe42a390220a8a0a5c7ef029500ce3eb80328f931f5401940258f9a00923e3c7c700491ece3e48024800f1ecc00347b18f62001a3d7c7af000d2d8630d8b6c94db173c53648338da220ca568c5cd15a118963128b60972317345c84c07863e2f1a602c30b171d2b563108ad49797089c5e54b8189662e02601c737053a05942f44c01844a0a3a5ffc1010b4e2ff6015838297f7125c2bb4bf989ea11da5fbc44f0c2d116622c871896470b0c591877697eb125c38086849137125c27748879136221a5f9c60d08e92fc600b80ba97df0ab440bc8af102d220e45f888297db048c19f4beb8d6a1adc0164be983fa0cf23e7c7cf00652f9e115820897cb0d8c3b14be3849e09341614be180b60d8c1574bdf81d60aba5eec03b17b7033c19f47cb804a21a43e540cf819e003a5ecc6930ec128e651c871897af1cfc4bf4bb188622ec23d5c7ab000d2f5613887ad804a1eb44064847914e211a5e9c241047e0b0a5e8c2030679211645c8844979f1a444c14bcd809e03c403a4bcb829e05fa058c0170161133e267871e9793054419e48c7918e1c6a5e3c01701712f1616381550306077a5e1c66113c92f06113833c977f1b2c3c24bbd8a5e27925ddc183058d2ee626f853e976f063c2ec860090671b4c36a803310660e825dac6db0ee92ece102833c97631dd42d4853e975f10fc29f4bad8b761e125d5c03b1753080c3604b3b880e13c423b4879967621e25d3c097012a00ec00785c3089214fa5d2c49508092e8e284897a97431c6c51cc7610d8b22f444a46c1868a0cf40798a388d7f1b0435f46c38d86)) (q (ReplayFast.packedGroup 6 0x5140f64b6186b60bb40b08ad0969b173c6558b4c95a321cc40b85e9145f1cdc156489787720cf2449c4a3082521e665585e690af15ec2c08101096a00b23e4c5d3052e1f5a253c15b145d11761b086ab0ec111662e982971081103634f85cd0c361b4422c87770eea045443c840d0bfe2b445b0887b10fa12ac43888bd112e29bc3b0871901da087c3e18aa70f9d103636884590eea186c2e6869f081a135422e8897112a21cc45e85e70ebe0fcc253884b0a6210e2253c4ab108a146c209445d8da211643ba84d5081a1ddc43c81150c36173434f87190f9e215c22e85e710ea230c3af84a909e5117626a84a709e51166368861b0b9a1a7c46688cb119e21cc43e88bd113229bc2f38ab50f921d7c3b0871b043e04fc255823f01da1f143e5880d0fea09c450c8164881b1b4430d85cd0d3e10343ba88cd119e21cc44c84590bcd1036368861b0d3e103422e8718881b1b4430d85cd0d3e225c44a889310e622f45418a6f0bce1d7c3b08777043e103407688791a271f1468648798da2186c34f824b04822ad443c871a9a23170c38487849a1f047c04c4d0d89aa04545034d0b80ae0a64157405b86b60bbc40b8873056a0ab402d80570e6e0a5c2f485eb0d521aac2048a309a131964683c01708f528d62ea8a349a0b18d43aa4d038b5e2b1a40dc2f510353406376861099ff16bc3ba4cfd8a06159a67dc79712a933ae3a38cea9497292c1574ce98282084c0f74ce38a9623ba66ec62d11ed050e0a1816697af1d045eb4cd9917620442b247ef8fde2312576c2ef15d9330e23283ff08511f663188b4c8b6f1f642db4b4d82c22d3265cc775162a1b444e24cb795ee32b65608b14995721d43e64c8d8f7e00520e0c015038a070411f8274972717544204b2b8d22179a53dc2f505da2592179c2f31221209e1aa87629027211c3e347ed86a61a9e35387608f932ad434f8b2b14dd19ce1d68cd88cdf17640c38600861b1004259842885e7037c4db42498482070a06fc2950cde23d412489b506a20c343cc895b07120bb43a0897d0ce61de45508777196e0bcc06f88c11176231440b88270f76326c19783d5021e1fb409740df9682161406f88a1196919ce1768351052a233446588d1102e22f441487bb19362d0419783d50b0a162c0838cb8861b19bc12489b506a223d414a89b1061a1d044be87c90ef22a843bb86d91726230445d8817104e0cbc0878a070ce6140c65542f386a20a541798cfb10262a3441388c5065e2d04087858514f51f261a888cb117a1f220a4c14919850d3640b82ae861b19bc12487a1136226d447a839512560c34646897d069a16a467188dd19fe230467e8ce9102e263c4be8cdd06a20a546564cfd8b5233f267fc5a9072a24ac1a88b410ec2162c2c686a718c633f663d85b3131d338e17988c9196915562aa896c869b25f4337839512560e1412489b506a223d414a834d19f623745c988c111762a0c3ba86d719ba338c639898e99c725f4656c50119571f5c39f89ab02c232ac4354b9386a21f263b0869f19690d361a88813151a2a0c462877516821d8436b858b0b1a1a9c631424991ea0a5419387950f26256c4d8838906920bb45c9883d107620e440b882915060d345bd832f065a1de4550877702ae043c1248a070d9e338a339c2951176209c1968249065e230440b80330f92281c40487e70ce6141c28280c302ae32b255ecabd168133ee1798aec99f32af41574cf381ee04e266ac64d1555334e342876f0aed31b61a48c6c99970e243bc4cb389ba13f2646c7410cdd321e63d88e297bf33cc2bb466f93662f7c47a82f51996156c646897d196619bc1cc8397190d332e6698cd4991b144c17a8cca97bf323446687b7136a23d44d982f50eaa18d45ef4cf793a2173c4df4c8d944e323267ac79712b533ce091857e8fdb1f243f64cf18356185a677c1a5059d33b6078804f00e533ae3a589c099cf18ac0c587551456313a1a7c295069d32364da89b312fa323460d8779070a0e244ad8557125623741858c7313c532364be855712fa339c4cf8c5111ea32345ef4ce9872a31ec4954ce791ba16a44be855b13c6154c4b68c7b12562874673895b0f2e26c43688a171359339e47a80df11422f7e3a289aa869f0d3c5ef4ce5895e1f12671c80303dd33860f4868699bf0d4c3b08217065933761cc8397140d336e355886898d70a6c6354cd9875600ea66bc06b020533564cf83511366206c4d5874b136625f42c28b41118222ec3db8a8313ca1d543bb85530c3218ac365896d155626b2669c99f06a226cc40d89ab0e9626cc1ca892b052a0d444be85851682230440b87b7055e27943aa805d0aa618ac46e896d18fe26b2668cad70ef1333e2e686210bd533363a589c28b1f163c433c7b310cd332e4be8351103633263a589aa998f22f46414c5f98be0182662ca030ec1330e33881ee998310942fc4cbf930e32f63a589be99770c2c6394cb9852a0d3415787b300821f9c0614cb7852a0d44124832d1056205c4528cb58e7e26aa339c295118222ec40b87d7104e0cbc19681490ce607bc00f815d018632ae02c82b294f70a541a887c90f9e1f9c6558b410ec2162c2c687c3069a085c53d881299570a5446088bb102e209c655832e8cdf23d414a835113660bd465988ab115222f44148a830ec20cb43bb868f0cde) (ReplayFast.packedGroup 6 0x39be01d800f1cde0262738c46708d61312737ce4d19dd39b62a0878f0e821cf43a185810aee047c02880f50b062ffc2d380d7098639b4221843f1cd739ac01d4e6d8f1e10c472f87410e7e1d0c4d58b53936226b434f85cd0c362d4c4be861b0b9a103c6e84b539216254c25388c110fa2cc42ff8b5312e139ae00783bb1cd307fc19e4e679cca16042bb80f50976169a732c4db096213f2731c3810b0215dc07a84bf0b4d398604785409cbf1cf44da4e5d833e0b3a07bc139027603dc00b80b69cb703f41c14e5984c61c4272bc5c3152b110c29f4a41952a290272ac4551ca711ec23e84b90859394634786851811393e0928a589c9b0f04725c3bf0075392600b81e69c8f005c0f24e4584c200ea721c0970a8139064c78541012e24aa45cc6211171345634f8d149c7f0a9471e4c23836e37125bbc66d18451c3e16f8b768d8f1a64363470d81e200b22d1c70d00721c3a2d0c5a10052168a71ec1b705e5349e1768d269b8b1dc41794ba18d3e2e8254ec62b1539037e3b880de96270bd45894d938b9e3712638c2ed1b2530d61768c708c7b13b461a40138c7a004a585c5d51615336e3108cda8f53173c3d44db98df236e271dc6ff0c2d34c61848d3091270fd44494149842e0522652c259194937ee2718dfa90d3053c4344d0f80a2343a71cc47b09ba11fa71bc2ed11912b86570803a9b3701446cd4e3591fe068c4e44e3380ce014a718c8db0e8e238a717c395189d38b61ad8b2f85b62cba715c057056138a61dc82ce9c4f024418382d29c4b0d446aa489f8696227a711c3510ec138861c78dac9c3f053c0bd41c38f7e00540e14a7594ea11da70ec2050d0d386e1ad8e1996c223043b04e1783360b3a70ac00900e90c6618c807117e10f661ea83d9048209ca709c66108fd3846006842c9c1f0a4c1634e0d875e2b72566c6f51599382e37287770496380a704c6a90fa1381e59b87769c0b086c1394e038b9a1802700c1a91bff06040a94dfd85f63412351c6a30f85374e1c785cd0c42062c6e986009bf7100c2294df981ce0f526fbc35b05260aba6fac5890b0e1f126f9c35f1be316343b141b983722b4a6f7c2e7059137b60a883449bd71b641cd87769bd3017415a4de78dca1dda6f2c8cd0ee9378e1a58760899b133426c87189bc312642bb49f98c8a27e26efc21d07a5377616b81d305a1376e52685ea9bb303541a14dd78d2a17a26e8c69f1ba2179a3d4c62f0f51375606a857e9ba72c843bb4dd190ea230c3af4dcf979206b26e6c1a3061e07926e5c5eb0e6e0ac26e4c47d1a3611fa6e3c4030d092bae1d18aeb01e2287a575c74d004e0e8c18182bf059e0cf419f815101de05ec0e383ee86fb0df451246378c6e058457588a09b8b1a4433a45398e7214e26e1c92112a22dac4a44dc1840a1a2a6dfc36f06e200b26dec75f0ec61a941aa87c28f531a443d4451189860404016450f8a1e14426ddc873102e28bc2f54db98c9636de0d08610960f1aa45834db58eee2a840848243140d36ce220800e911b009444686ac9b63178c5174daf93ee293457b4d219a4215ea6d6c29305b60b0a6d5c0fd00e536a608080f50681345616e8d149b4f16ac3ba4da58966126a6d1c0f301ad21a611382068b3f0b84149859f0ea9129e1ad876682bf104420584a682b317340af81591462368a0acca6f10d205626d1cc77140e06fc10e87c494630624126860082bf057c0acc1591461368618483a31739367e0ad829705612af655e8a729b3b1c0c6964d9b823e026a6ccc5ab1629365e3258ab086af0d5c0b182b49b2b16f42a0426b84d6057c0df4d9386920a544304d918b621de26c7c09705ad16ce2d98ac69b1b0fbc397879a9b171b6c3bb4d89881217442f547318e62079a6c3c4311721361664c87c29b07175c6c0c5d90f5d35fe2bb8d7d89da1a12085c7050b7e1e12084c10902161de26bdc2cd0a8d35e639087849aef0c2c6bac091156535ce14c88409ae30a7c28388409adf16143b14c7186ae31c26b6c3bb067935ae1ab82ad04320f4a6b4c0b3169615026b3c64b0c21359610183449ac714f423b4d618fe6059a6afc4d50bfd28ee1018a3a83730d6c1c7829305b62334468881710421eec15682c30372356a6aec5850b5633445774d5b86b60f4a1c6c2090685020e14982db071a020c1624c9986b23262578c2db070e2bc26acc6cf0eed355e3bc8aa10b6d355667c87609aa706b430b4d518dbe1f3a6a7c4d30ad90e761ce82c51a9b044c3bc4d4b8d5232446a4c4ab0ebd351e02080c09a8b0cf412c82088d4f0d843534d43873a01f4162483186ca1ecc4184a95952a0aba6a0c4d31a7f0fd42424d3d8b8215da5a6c631169934ee43f88b113f534e63aa8d378faa22a254ec18b05d22a744534d3584ae0a32699c27d04c934c60cf83ab05a934be1cd8be30eed34b610186869a570e3c1614b138c6a058458987549a5317442e987a6913f09bc44f4d2782c218c41378ad1107a0f4a08cc0bb016e046409c4cb388f632cc23f4d258c9a1142691c7d511753486272857e9a3f04841e14b4b823a04e2363c163169510de01480270d8d10d621a843714113476066857e9a370ffc22a4d19868a08a41c14d17867e08a41a24d158526186c2e68ad510c2062c437835b14e228a430082c7058604444194a7f8e3229fc3aa4cab848a))) (q (q (ReplayFast.packedGroup 6 0x19dc441887a9eaf062436e86009eab0a2432581e49ea734845c0857e9ea3105c23c8f4f89621012749c16b1d253d3631682f116aa286a7a5c6ff0f093d2630786170c8a06b27a3c173057d3d1629f8541089e3d0e047803a9e8319143084f11888e3c4279fc38108f13cf604483249e33048c1a287ff0452082231cc8f50c7226c26dacdb51893170c3c1877f189206ac16b8f270a7a30ea6dacdb51e463c641df83c11e353c6679187850c1a3af26dacdb50f0a3cbc1e38f310a8d36d61df83c10f023c6478d800f1b6a0b3430b4f3b86a2388c3f7c7ef065d3ce60cf82d69e6f09f40ee4db5807611246da4ee38e123b8a79ac08d05a9359e37a8d669e6712643424f31889a003a797c0971e1d3c9e6c78ebd1e1e3c9c0074d8f8782363a796c35b07a93cae187801d01653ca672286149e4f113430b4f259c9e2e6a756c4ed1d593c8e04a854699631bdc6584f218fe61f1a78fc5c5012e18342a34f1d8932081a74ace9506793c6e227803a9e3306a401d870917ed1f863fe832f0b061f8278bc1e503c608b41474f158e0a1e12789c3051cb93c4632886129e1f1c24385803a9b6b312c2a34245888615120cac3b90f0904fe09f824504260652146c253051935463708d5099cb068c16943798e5e1c9c11c437786f20ddc01645658af615dc0668491005906560ca856502cd08761ad883d118223346ad83d514322bbc10e8db501ce33925f4c37317d13c3678688d905ce235a786c2fd05d6248a785c81911493c2631c8a7e96b31b6c5ac8b0898cf184463386149e033c041674201840200ea783c8ab0ea93c161b5836900593c0e1ba837300592d162e78afd0d2a2d12780c30b181d3bfe47882fb12ad1b9e3bb8aa10dcd377e1118dde9dfb1bc4379803a9df71a14345825d1df31bc401d4ef79dee23dc31589b89def187431a88f89deb270431a89009de73bc44e0873d137d3bc63a2873f13b93bbe315818b145b28b43aa4eed867a0cfc775c1fd1dd303340164ee78c3a058c537822305593b9632486f71dc711143094ee18b9a18742f34b1d861e2c7276fc5970b2600b276ec2f113f53b6e16780ad05ad375e2e78dd69db308cc0bf4ed7861e31ca76ac2ef1a153b4e2df85c100753b46495818b13593b3e11b8235057d3b3632684749d9728943434e4f85a6185472786108d8b1b1438c4ec989ce160453e857717db03d44b94aa587760cf412e87848fff04a45f643d185ba062c31085cd02c217ac437887714e228a43ff8a8d1c06180c16182c7146206fc15682b109ae044410d83d101d21f3c5524ec79642380a762c5930afd081e345868504ba081a761c4e30806126a760c00d092a082275fc64f0c2129de3288a769d7b025416b416d82da30f275dc70b0f0925ce08f89729d73113c29f4eb582523ad275bc5850ebd3ad6090857a9d6703341a14eb183fa1a1a757c1250a813ab6131812900753aae36d89169d53197c7234ea7802e2de26a3c2eb120934de1a58d6e8fef173c69b45658fee1fc2087c56b0aca043c6a34ea583d208e2751c12500a53a860d3803a9d3f0c7c5f84e9d9196287274dc087001d3a6606883c7001d3a5e0cf8adc9d2b07a433b4e93833a078a748c09301a2014a747c1ab0c213a3659a8b749d171d0c4884d33829a34cc0c04e8984660cf20f6c7c3100207b2743cad71995374e36d8dd29d0b2a0c40887790eea159412784d30dcd3a0e0d381529d031d5c3084c218b9e308273fc9070536241273bc4b50939128650b84a09ceb16ec2504aff85b62bfa737cd230ebd34564a5894511d2251c68a89209cdb25140b088e8980330044734e5185b60bb44734e41824a0f0a5b4c5810aee03d406b4abb88ea100c22a44a18e821cfc39e87430a7e15043ab84a11cc6399c73684e31bf6100c23f8abb0f0a04945548e4d0076096c12a8b690116005c0078153030200ac11a8e7f09392da629f840309c615043ac87570e821cfc39e87431cde0064687800903be15ec0bf84b516a7009c2d34abb8e7a1cfc3a0853f0a82128473187571cce39b46fd847f0806138c3ac878f00f210c42978e5f0e861b2c3c08b53006a025c047811f0e2200642bd84910d06160c2d38345004e0a3c73b8b69157624625b4c73f178a2e1c7208b4111822da465a869f12c52f164a5869f12892da6410881706b60b6c5e28b2e96a700ec383825d093a00a401584b5070615ec19e897380a2035a250c7411cbe39cc29f84310e7e1d0c3c78b69118212844b98e5109d62d4a250ce7316d2230443e85410a7e10c427184030942126c25b8e751cff1e14343812504b600ea5b4c75f16d239f634f8e7b92262bbc4ae4b6992322bbc4b14b538a821a3c03c8b69196925ce3a08e5f1cda39cc3ac87570f1e10c439f873d0e861d7c460887310fa2d4c3618cb51cf639f401d84eb1cae1a345e588371cfe26b456a8e810c3e186c4b94e818b9a179c301818303be23b420788ee9cff246448689150c4a242a73ec87d0a8204943c28e758d9639d273dc7070f0a096c3464e798e0e00ea5a9ccb50e86397c3c78e6d0e8239cc3af88c108622d4c221854100f22da643e87411cbe39cc3c78743136226b42e6861b0bfe2cc436587850d0a0e14726891712c22da44984b718b9a2dc273bc75f118221f473ac9ad135626c42e6861b0bfd39ce4be8585133d) (ReplayFast.packedGroup 6 0x1447ea8d0e9faf1e0c3cf4fd59f4a02ea7e9c9c113a62cac4ec4fd198121d827e7c2f312853f364b8855313053f2e61289e09f7f253c48e89671142240245fc42b085e002c45f4fbb88de12e4217442788ca0ffc21543dd884e1d041ee4c2d92ba0d6c489457d9386247c49c8903139a25a4616829305ba0d6c43043dd8afa109c3a383dd1d6a00ec1dd83a50f3d2d461738b508afb0f7475a803b04b62aa42be85f702a53ec64bb854f133515f67da857c9f5f3ebc1d58fba8afb00d412f825b02a6055400483dd17022da42be8fb1070a101c30c85a91f7d3f261708dae9f7f2e144db8779119a26ac43985ea8afb098c2be8465187515f61ee8b81001a15f42144fb998123efc4e04fb19f6a0f745c087830aed109e1ee800d1f623ee42fb8a4f1f9200ec06981290af22e042488205084e1a1c32186550e293f2612f8fc783fe054a7e2c3bd00753ee67d883dd001a0e142038619085a0e04215802b1b8211942bb81291d5a00ec55481ff07760ed461d8fb90cc2196c7e187491bfd3f0e2d48fc1970a3eec7de8779119a21cc2f38c091f7f274c34889d89f7304a401d83bb074a07fc554879f0e92054c0c0865f0f45276e4ef89c313aa25a44ed893905ce36ba7c3c9e113863e1c7dc4fbd91ee26e44dd892d1b162c845b54fbb920627844e689d513b624e4612818b10de29c451a4fb9920637f44b44fb18be63ec27dbc2f31f2625327dac26304b61a1a7d9c5bb13c93ec6006842d070215f6014857c9f5f240c4f089c3139a25444ea896913b609bc366834b17413eb62d485eb10de3e6e5418f998ef226da7c4cf8913bd38064378875150622c43bc875513bd15f62be8d21825204842bc457d8012035c2bf43dd880e0f742be8f991f3611942128d21092e1a1475685769a4300dc01c83cd079200241c286191a42035c7d2802701de1d1c105874f0e8224447008b851f5e16e47d64faf970a002429f8fad936e3e247d5819b06122fc404d82d29f57037c4a788e9128a3e2c4a44e018ca238027d4cfa31f4f0bcc4a88945128e10344a54fa581e2035a7cdc5f31f353e8e179894e9f4327b44d94f9f85e625327cdc03707ba003400484290052035c6904f998afa0f7401c8037001216fc51185771a42122427184e701ae009c07880ef0e8e3e6423984250a7e1d3c3a08f9b1f3e1e9433283df17e2303a7cfc20b0cbe1e440c083c302a60b3465c4f9d90e220a47c2894515970a545654f9b80122c4404f8cb89f3300342f984289f2f17543004997930a14044cb4ed19da223d27c6c3af0f4915f62f9857c92832504280893e8ca7119429f457d87ba00e401b800d00120e142038619085a0e04215802901ae3e341e486530cb619342be85a909da1a145c28795136a30247cac9b70ef2233443985e71355194e1ee803707020024006842d0052035c3294f8d8b7e15f2329cf790af90f762f986530e820f727c2cb851ee317ac5bb891702c223ea1eec6530e8e0f741c284070c323dc47c285b909ca37044db8f8d0cbe192c4f68f889f1b194c7c286191ee226dc2d483851f1a0e8c3bc88cd0f6e26cc3a78f9398a61d527c8c0b7181d3e3e4e889bf184227727c6c7470f3d3e161ee86531a420cdc7b880cd0676003430c85770912125c21486490cbe3e127c5c69516253e160168747070a101c4db874f0f3e0e8c143823902aa3e147c4c9d1137e27244ee8d8b15822dda7c3ca4d18493e165c28c530eaa22ac4548871150617ac7c0c7771ef726ec36d89b89ee334840668037001a16fc510848909c610a4239853f00120ee404f83a9027214ac65cc0b3181d194e1ee800d1972196c329842a997317cc7bd4b7d86ce1e7a1f0c9e113be240c4e18c2d1626247a1eec3dd0e820f821e8c9c11396240449b891d05260f421f0c5f307ba2df40068619085a0e04215802b09721194326866119720f825c2cb85137617544dc4cb99b8215fc19d8cb90e86060265cc0390b52054c0c181b307461cf47458cb913c2274c5ac89ca99733dc44d888cb197226da1eec5f307b935664cd89890a9a238a1f0cdc10b4613ba1eecd2106760cdc6ac84e30aea00342448429019a00b429f847309ce3e043288c0f07ba053430b43dd807200dc11c815305220f741f081a916f13e0e4e788fd137a275c48c8f7d8b9e2c4a6accf7b1a420cdc3a380cd06762df401c8385080e37042bb85a90b7235642398421005a3ddc1c28d591efa3e063328169047207440a94f7d981216a41c286190ca2303c7c08155136e1de446688731ef93e060048153047206a414883dd07c2303405c4f7f9582179a6acc6190cc619ac0ce815302aa35644f689dc9ab326c47bf886f150627b46ac4f7f98123df62f789aa9ab327446ac89de9ef70e042bb8f798b7227927bbc9d913c227744e98cb713813da64bf898b1306261465b8986932b26644c8899715ee26525bec00d0b7e3da45be873f001a16fc7b48b7d0e8216fc1c085769eeb263c4be8f738a9a23727b4c57709123da27b8cc09117a3dbe50c895a9ed73dac48d4f6d93b2259c4e989c105e236ba7b5c9051232245c48989e91b5d3da63a38f678be610b21bac37500593d9606680fd06853d8e0168f61892230da7afcdbf1d653d7608f8051013d3d6e31686910b9e21e2540c61d1c062a043aa4f598d261b342ea86230bfe)) (q (ReplayFast.packedGroup 6 0x1d0c0be5013897e14942164c29970a23044618873110e179c4dd89bd185226e23bec5f30ef9401612d825504713be62dc8fa0871b0ed41c6477d8c7a403480083ff1df21df420c8663200a3e82800c4010d163ed44ff833b0b0204a4800477d9f763be480683ff080218f469090130efa168c4f287a3074a00ec2dc84ee8efb0eec01d85bf0ef9404e4f29005a00a14fa807c3bb0b7e00ea77ccef90a4a0f127d6c92d05c2244a77cd00d080218f41e28ef90eca3eb47dec1fd0d153eb677c863d078a1d9425f842f0cbe19247dd900d07fe1004203879706e6404c30c8fad201e27927d6c38504b609541da823902aa3eb44df89df13a223fc4e489351ba625927d6cb85136e3ef42f5886f10ea2a0c4588fa71bfa23d277cce630c7a403420083ff1f76404c1e284bf085e11cc20381291f5a3ed477c89fe9f5b04a47bc8fad0075404e1dd83bd007616fc37d84eea023195c32f84289a4304a4690500fa01e0f2c09281290a89403e1db8fe70a7d1c3e4cd891d126e1c3c471500d878a1494806489b8b7e1c1444d500d878a402e2f989928c7b17cc31e5009929a2d0448d4eef85d23bba7fec00b09323ff2802c1290b722aa401d82630c2d3e0601b8f809fef156463d8fa08efb1e04277463d8efa0f14802856f1fee04a42928993001a18f2802c3c50a4a4012803c3510696242217ccc5505f22592673c94f126e272c4ee8ce712013fe64a287fd12b93f4e2dd853e8efb0f14292877c9f5f2de46074f8180720f32690c03702422e042c0477d878a1dac1e284bf085e11cc4c984270702160c1c284070c32348480381290efa00ec7bc865b0c9a26d47dc8f808efb16a42c183850c323eb432d86610c9a3ebc5c28ff913b23f4c3be89ca9ff33ee47fc4fad8b520e1430c90091382274c4f08f770b9e192432f89cb12022d641e481bb1f59402612f82630b52160c1c286190c2e169c07f80fb1f023e241e48c0905b2197c05d879f0756310a803c3c5200b0e044c9800b1ffb0f742c04ff9870a3e065c2875f118222ec4398a831f96179c7c04d2180160f743c1858087bb03d409080d6878b17cc6908eb51ffa40147fc83c507ba401c20c8ff3001d401e186857f06761a2a802cffd078a0f746f09003948a003a7ffc2e70ea934867fe83c507ba0e046908dd50aee3ffc342900189da00ea7ffc26313fe003a7fecff907ba0f1475a8ffb0c7b18f401d4ffb8aee125c01d4ff99f6a0f127fbc2630d090f162f983c49feb2c846c54fd9948a3f642bb4ff3807613946ea4ff193a624dc4e58b6b12013cee14a8f3a9b87251c6e188e89fdf25344e889d712360a543498f3a8af325cc2bc4fed98aa1d527f5cb2116153f9614a8349065d0b2e05982cb01753f8617989509f4f25846c5895e965700e41e143c587ba0f1475a8fa71ea603547ec857716560e947f387571fc92cae1e28fa707ba3d4c06a8fd90e8e3ad47f083bb16553f960078fe388323e827ecc401001d3e9e1e28747078a3e9c7ec87410f3539b673689069fbf0bcc7e04eab9d56245248fc93905c2247a7eccfe31f4e0f1475a8fe5079a3f7c3cc85a9070a101c30c8fd91f120f241c2874f12223d4c5c382e1017a24b44908931126e1a5479d4fd98c961d3c7ec4fe59fc63e9c1e28eb507ba0e1420383ab1fca3fac7f38799170a18644db8f8913da197c3a78fab12213fae32386491fd33e847f3c5b900753f963cc8385080e18644db8fe5170a3e243a789110aee3eac32f830c9fcb3ad47f286491f413f961d585410a7e00ec04a8449001d3f762328fdc9fc70f147d38fe18e821e7a7efc039170215da7eec3ff08a13f6e028809a9fb30bcc4a48945129e253447489070d2a3df27ebc9d31fab1b6c4e54fa78f063e9a7e0c949128a25346d7894a9f4f0f147a981211f4a0f742bb8b810966100401c84e30852003c1078473019614fc016874f0e823e547c683c307be0f8c05d8c0e9f2b1cbc32f879102fa0dfc11c43c58eae0e042bb83c51a423e3e7bc803a9ed305f411c4f5b8afe380606a800e932b193c6a943c5878a0e04690838500720e941dd83b50aee26543a4873d122227c4596c5a9084e18642e58b2d1c0127c64f8893505b625924f8c9e913e138064db899d119a1de24cec8210f6e1d5457a8934932b1d5c3cf43c99c023f2c3bc88cd0f6e1d547c743c58702348420383c51f2a3e9c1e48fc1117e00ec2bb85a90b721e5c3a48795070a18647b489950ca226724cac385132a0bcc39a8737129225144a68f5b12953e9e1c08d2116553e561c08d211f2a3f0445f803b0aee3de432d864d0cc226d43a18fa69f830e042bf4f9587022cae510803a878b109c1c08039006a15fc2bb88bf08e61e0c7ea8f950e7a00d41c083dd0afe15dc3c183c5117e00e421384071f821e8a4cecb85132b26743bc88cd10e626542a589bf13a22cac4eb499d933a152c4ef4fc19f4a0e1430c86490cbe2e142e58543059625cc01380f302f60afc48882f3128a39b47d64f95806a0e042bf88bf0aee16a41c284070c323f5c3c18fd907563e5432686611f812d362808b4c9f2b097c1318427070a101c30c8f949f4b013c7d24f958b523ddc6048617170a3e527ecc3810aee1e0c3d049418bce21e443a89411186378a7ebc035117e11cc01c84270f06196c7eb8fd587560f7c1f185cb0a86) (ReplayFast.packedGroup 6 0x10cc4b641ef86620cbc12381eea07f031c016502f8076032c80cd04300593f7e1ad893a9f6f069416b4a8d94e200b4821803a94e3032c0074a4b826a02ca0b2cf2102c9109e213892488df00ec61d800e840f11bc546820714e22f7a16aca4b0ea9081e16a846f0e8e081a026c04d001d081e5468381040e15da213c38712a90b562378a8d05aa109c33184650e8e406257bcaf7135d109e2378747205e11bc5468fb705aa0a44203842d08560e0421380290ca215fc06b89730012150c2e5803909da185c3a481ad05a20b647ef502f88de2a347db85bb13e53b16342825d0d1539e617082f711ad32e64a28a1d125911be16a846f0f352b760b481dc913707dc826800e840f264c2168381005200ac2bf8c270012081a237ccb905aa40bc81f8ec50cc611bc23284730522226c7e985c11cf214ac3a78ed32086170438390290d0a1a1c007817f0aea329412887a500a6077456e831b013939e61c08e790d0941360cc8152a09724b448982e1055d32e616a8cb90f3541260b48152a08f02cc05b831b0271411601a8715203932e673185251971410e383904183ee1a1a65cd02f207e3b1416a866308ca3f4c237889b1cc611cc148857b0a561e14383803b022e047c65c50398d3e388a762c65117ea40e41868429201a1a147628703024600ea81fd02f05aa19ac33284652072101c30c904120861d3c81f504397ea17043bf8e3b18061a1a820d02f05aa199481c8291080e18643a78f4b207f3e8c1798f9f128a23a4736890712962f142f782f5114f2934453503997ea264c216838100561a2c5ef8201040d40be16a8291202640e4817503d9fb600ea81cd0390f3540ee5018e22a073404c7ea90350a563d4c2e085bf0b763b4c7ee90390cc611cc7ed8f5d181e02cc05b80ef06362d2a7edc19f059e0b5c1878fdaa0731c2c0d08616a05f0b54335846508e61994148902f2046406281bcc3d187540be7e989e50a561d3c2108f53206a3f4c769870b0c2e30ec12c82530356003c0be87a51eba032c817802ca06b1e1481885769ed727c47b550339c4624427eac4271fa940c62738b80a05f08e41f48cb89fab3f4c4f2499d8cbe3f5216ac99d151a0b543a383811df72f7c77d502d92760e3c490499d8e42267416a84070c321a142488381061a40443a786491db70bcc4a6894511d239b4483894705ea3b6a815c351066140a61008686a04f07ec345501d818e0344813802c9e7b0b5c1678f3d001d406e0c58a809db71d545268cce939f15dc80e857e933b404c3c88edb05220b5480d89cf08ca3f4c32f84730dde101c30c88770d0a35e41c085c10aea1d3c295837f064226745bc8103013a3d8c0299026933b0c84095813b016e01e4814894d11fe24d44b2891b070e0b8c578899d107940a673f8c531f2622ac4548871102a28a4814894511d239b46678946a0533004162838712ba23ac4528908a04f327c0074edb85220b5451186ef0f2235e42e08c170d0e0e042ba874f0a560dfc76d8f6303ee00ea76dc0270206329476d813a9cff2e1c73f501b8c920c3460b5015872a249216ac2d5202a11943a3901aa03b048c7d2501b951a40662168381005215fc4b9854313c9405616a8fd58e8e10aa7dbc57714e31d1c1c0453994e228a429c860287930f2416c82bf18a90f261e487551f2a405445588a910e22a0c5bb8fd50ee93e464a689bf13a2277449a869518362b0460e4c2187921d5461f88ab10e2308231ec1ab05ad0b5680e85a90c7a0a442038619204e11cc23286490cbe0b547c889b720321d3c7db4f91880e16a48108993085a0e044db80290afe3e4480c8c2712e61d5402782d9016d0b565c2901b05a9407e5c1803b19de003a16acb85132610b41c0857f0052309c4b981230012150c2e58039035e1e7c16a8303203d409e1868429085600a476289732046192c7d085b9204b114c2a150238e9e3f3a810c9b71f224064621875493d327a44f88904a03322ac45488711506406461087789daf3b5c2ac4c3f929e0e5449b4c21987e0e54610501d8c7a4034324865f170a40727e5c9c313aa27847e58a0316e9407e7d583e0a03b398c80dc9b70e9e3eaa80cc94f1396274c49b86db143930866108944987f30fc4964c219842252261fc931187e30727d5c91105e63eac4a65017928a252473685cf0bd540564a2838912b9403e068803aa01b0c3421484bf0aed40066c589ae9f87253c1c489669f1325344b283891f113e564a4838912c13e464a68935072a3e22673c16112392a362ca89928c7b273c31e84651fa6197c23982910f2235e42e089e50a4a3d4c7d28f5d0e9e0c847c84877929e2774480893712ce0ba41c38ce68c7b1e244da82911af23b4c148863d0c32273c32f84651fa62e343a884070a4a3d4c2108877001e014406582d7005a09647ca487799de0b6448889ab1f0a3f0c43b894911f62a344524fc39f0a1a5443a88b111861d54711894c971b1d3c4f249cf861a10a425f85770efb16ec7d0463d8c921bd45d68fa0878b3fe43b18b7517190a462f98290866f0cdc36886cf13890cde4e386db139d0a461e285250c7a40348008d21080200343be83c5097e101c30c842f0cb619843268291066e009c39e85a6866f0e143b2802d019a04042c0838d1f850a4600683bb0752403c148858101ea0cec19b802d0472)))) (q (q (q (ReplayFast.packedGroup 6 0xcf40f485f7170a101c30c8a7b13ba27444e489bf16ee1a5436d886f14b619da53dc33d0bee29ec20b841d1c6f25f46ddc55312d929ee01681f5007616e453d841913c929ee3a7842e839717dc3978721052229ec32f8ef90076072c0168c25883a1d420e5c1f5039608e253dc5f7001a199c0be8417083200b41bc8a2183ea3e3a2fbc5f70836107c77c802d007607d41bc49ef93de267617382e911d50be65ef8d7f1d8a00ea0edc27d0851075e3ab81db040e0a4417c81d7144212cc4ce41d783ae30940ed82f91afe29ec38a877f0d0929ee148820714f60be2612cc250522081c0ed82f91b7637042ba8fd49b7728842598f031b7628842ba834503fa00b41b5879e984b076c1038291184936ee1f0800e984b3bec2598eec933b28842ba8fd5068a07f4101802d01fa003c4ce8ff294f715d419f4a218afe0ce4345499d824e014a1f0c5c101aa28ec7f942f983b6081c2b281fd0af6034c2bb849705220cf45228233001e1b0461e803a83b7076c2f983e1133a0be2214c19904c90be61f082071b76323c5ef81d705f210a42f98e37052218645108747067a2f244478c24944316a4203834706da26dc3ce891b13a223fc4df8a7b13911e767f688ab10e22e147ad8f7b1d5617ac0b088f90db623ea1f0c2071b76323c5ef81db08520a441f0865f0f3a0cf40ff8fe88f3b076c1f090110056197c71b82071b76323c2bf80cd17be10a4148833907060a247d085b900760664390826487c30be42f98e37040e36ec647857f019a2f7c0eb84290522186433383e1067a2f2444781f91f8e288401643e1970a0f842d48407068e3ddc7bd879d13a241cc4ee4f77991e15fc0668369005a10843a84dbb85f2081c21482911dd207e419e83731fb11e767f688ab10e22e147bd8f7119ce17aa19bc9cb1f0a26e20edc1d70be6198c17c8207085238dc14886190f3a323c2bf8bdf019a0cdc0ed8747067a2f245e58c259ef23f1a0edc207052238dc0eb85f308520be43ce8c8f0afe033400486630c322f7c19b8373005a108403a836d067211943328139184a27942dc85430076343c0cc8bf103b63f1a612c19b059e076c0a943378b52101c7bb83371fa20d1c19e81f903fe00b401d8a2188423de219bc8c1117621cc5418c25066e1dd23cec79d1dd10be621485f3040e0a4482780d31b760be432f830d144200ec37e81ff033209fc13242f99b76081c21485f303ae38dc14886190cce11cc2328fd320ea1e2482780cd01a60c9c2038ed30dfa07fc19e83470f2204e41c1802b04f610b41328513030606947ae83d1166a14ac0599073197e0be4489892d1322237c7c9807f115241e65148e0ea0eb0a4481a4dbb840e10a42f981d70522199433184651fa6413c06990350b7e00ec0cc80cd13ca108401681691b75400e4e889dd20e626fa7ecc3690f3d3ba62bb857b09663ba27adcc55150910a61038fd9191e3d6a0ebc2070522075c5fa8d9d085208147eec03b1d43034c1a2442983ae17cc1038d9d2006003c06a8dd51fe60e04093852b00a5075e2f9820703ae1924806830d17be38dc3258dd5001e10a401581811df2379259ac9d11376245c47d893102c2167a0ebc5f3040e0a442038ea11ea6034c06a8fdd001e41d432881d72019231e58a86cf118d075e2d4819d0e8e26dc7bb9077007637940ff81d7067a09941a386cb166941de27484ed0c2d2cd659a8fd0a0eb3d4c066866b084200b43cec1f9067a0dcc1b4879c9fbb40d42dd85bf1fba00ec385846e9d4317cc1038e37085a10ac1c0802b0ca237545ef85770302003c7bc8de59d423f1a6ddc1f902a529ee0b08a7b0db636ec6f241cb83960992673cce712013df64e08901123a3df44e9506d92be0e3c497500b86b62f627eac205068938de3a7900b1c6d3e1e458887f161538de3a185f308561d2471b86491faa1e6a71bc5f3040e1d2421582911c6e3754203861920da197c0078dc11faa27942bb8bdf0b5216e401d81ff067a0d1c1b38f871ef626bc834907396ee280c57e506993ba24044e589670db641a27bdc9bf11ee25747bd9068a0e300ec0d28fc69fab17cc7ea506d8be6081c71b8dd50cca003c0b589e50aee2f7c2dc906ca0df27444b08dfd11f5374e4c088ef12aa260c6e989249f0f3e1c4ef506d9f8e066401d506b92fe152c4c84fc79f8e00ea834c2fb1509419e3778f628e2b1a1476287149c6f17cc1c04207840e1cf471b4c198072306271bce370e82081a7d4c1ab059d38de2f98e37040e10ac32d86610c9a3ea43a18206a0cb23945938904a0c7273c7a98b81006e3e9259ccec51afe2ce22bcc5790a8138de71b8787040d345668a89069c6f081c3a082070be610ac32d86610f1e250c3a189b1136a26ac47a89111c6e256a2a4c549131d081e2f982069d0f3a1c3fe4b8b83162e2a830c763200e241c577893a9fbf401c7ef8906a0bb023401d4b039fc20bcc48c906111d2241c36782f516062a12054c2cf01520b5a7cac7791f2a1b6c82e50598d261c6a615cc2b20b2252248cc94b01be2462830c94901be245a82fc051001d328e6518950a0bb251c1c4895ea0b7047c2a35059962a252a82bc95b169e250a82ac721203935fe24b8d7ea0a709e411c50518402054a6bec4971af9411601b90450b7a15ea827c57b0afe16fc5c0504d865a04340614433935a) (ReplayFast.packedGroup 6 0x163a7abc6db11ee244c17a8755150a22c4454887f15062c2c7ab8acf9b16135408a8e3f159d35164d78b851a8a39b647c89151f1626e26a2cb7d170a279436d8d45176321ec4658bb11615351636d8871117a220c17989ab1bae2bf434a8e6d068e19dc1d18d4496fb3e4c455887116fa23e448a89b902c2375a5becf93116221fc4558c53170a1b6c54285a91afa23dc593892c8a4330745c286190ab62df47f688ab116221c4441887f0a42272c4e089d31f86259c48090691fae24745848b0b19ce0c9c1c886c71626135434bcd0d0bd61a5c401884307e632ac2428a568a43186460e8fed1156205445e887118aa2e142908fab1376258448b88fb07fe3dc41ad81610b06101c15a906d80aa14b27d5c619183a3fb445588bd20a61b6c7ad85a9135635f644188bd16ea3a2453045218c32307462a8fed115621c445e88150a42414c36d888316fa0e145c28fab13562bf434a8d7c8a432e144dd8961122e23ec4c183ff1ee20d6c0b085210569414e48a895f15e626e2827c43f001d234e17d82fd11a5254e4aa855312a5408644388cea02f16342c587c2a02301747cf4ff38112003a7f4c54b0b6d3f8e07a85809f9b19647554fc792223e9e170892a9f3f1d2c4c34f9586a20a541964f9185ea0bfc46a4249831209222f8c5f103953e3e47c89151c7e251a7c4c2e115093dee76f857a9ef303341c14f77880a003a7b5cff314893d9e37e828104c930763a28c1c9e170edc1da803a9df70d141328ef981a600ea76dc499080a1a14275871495b32b643bb4ed7887e1012762c57b0aee0334246802c983b30743cd4eab8e9638da74ac9d316622762744c5831b4712042bb4d8d81aa291468b833f0b023b7c08084b50b4d35f61a38e949a8b07a419e4cb79a2e215e42b833e942328440074cad9bf614fa617cfb5184905e67448178984b1bcc5d44c21892e1bc43424c1d8e9630720abc7cf101609d20a5c157052e061c0a54c1d9366195471b4493892600ea5a9c02b16a52df662a8fed11521edc5418b7c982f0cfc1a1825b04112df67d387771d562df46c5821d13952df610e89d294a308cc1c149d58b0203540fc81f5001e11240eb45f3918221cc1b689aa83af00ec06985808397072c39e89d48397305c2f981cb097e075c6618a3e93ab305c2f981d71cc51e764b2835b12350a4614881ae885f30bc65143ff922e2bbc4b043c98dde27fa1b9c2871e0a08e2103cf050681075e3ab8b7d183a16ec10381d7182e101c30c83730b520f244ea89de879316a44db89ab136232dc4d74373883638dc4d9429184b230920ebcb7d07fe0a440e5857107921d9460e89db06e6305c2d484bf080e18642f9842f0c92197c3cb879d13be1d240eb479d8b52101c4db87490f390dce1b98a5087ff1e241e4cc17079227942dd879a8793072c25f8c170b4e040407d80ff004e2df4103800d0ae216a42c18291080e186460e85bb0be610bc7e586490cbe05ec19f83ff079130764f28c178a4a072a5bec1cb0ade3b144ed89e5039615bc7628d7d007617042ca879b039615bc60b420783960a4410384bf1ece2c0e2b88d171dbd28860fc834493b716e42de803a917f13b438945a3868e0cf220ec64d0a910db61b68c1d122d0db660e8c9111f508367828a210059075e1b682f3119a21cc80b41cb8eae075c20081cb0aed074e19282d08397075c200800d00160a440e5841d0afe2f7c17c8c271b46009c0778747041a17cc3a48fb3080e2f7c2bf88bf13b616a430c87a303a619444db8b0313a9074e2d1866503a63e3a4edc5a90c321e243cb86490cbe26dc3ce8f9e8bef0d1c7e8441d883a32b40eb441d883a1e6a1e4c3c91f111076203829103ae072c2008bdf05f215fc0058da3184e03bc2f9879f07ff16a430c8d8d07fe192432f8edb06060c5c81043ff9b1a0b6430c83ff0c9626dc20e894d13ba27444df88ff1f221a541818c1d1e16246a20ec9b705b230841818fce87ff1864333828907de0b6418489b718423e420e9c27d07de074c132436d9f2a1dd20e5c1cb0e8e3ecc0eb840103961d1c2f9874905f22f7c1ff800d0522101c2fb802b082e10743318b7d06da26cc2d4866b0cc618644f285b90076068430b86cb1dae276c7b58a8496fb0cf4596c2091583096412e8616883b075c2fb802b0802072c17c83ff001a0a4420e876d0e42351430b45f783ae10042bf80cd03961d1c5ef8291005a0dcc2fb49d593a226fc4eb869116f910760eb8401039617cc3a482f917be0a4430c8ac1082e107433389d506da3de42e589b31dae16a44db89e9165a3f324eac1d71582107420b802b08020be40e585f30e922f7c0068291067a082401c89b30b96199c76b87970b5218644f489d5136e2cb63aa88a915062a143bc86db20d927563cb891713aa2584498838f16592b060eb8401039617cc3a482f90b52101c30c87470f2e10bc32f89b70f3a27444e489bf11fe246c36d81610eea2b0466741cb83ae072c656c5bb1fc62792612c2530471072e0e5879a96fb27444df89d7195a3072510c1f520a517de510833c8397075c20082f917be15fc0e585f716fa18fc61245f78396192439080cd07fe0034148833d0bee00ac10482590c2d17de01681f51fd1072e06681cb0bee2df4612c79f184a3c1253dc19f04c917de20f8f050f3d072e14881cb136e)) (q (ReplayFast.packedGroup 6 0x3c7ec8dd89127000c444c65f1c6d21366c68ea30075211624c8c21185e075a413c0cd0b01204e7af802c90071b2c0c1819b13d22a023b9c36f050a07f40b982388d5f308401d46978d823ccc007454b81aa363454d83450b7a080c01d4003800626ca29dc183059d14de1d283a70075148666d8a030311000e60e80031355017e76f8564803f126476b4003803e1d1c02f8c1d0cce000c00f86190a4223e43a782f3122a251c17a875511522a0c29d879e8a43186460e86670006007c268805f0a4214dc3a782f311d23c1429d88cd0f6e3e4c1d18eec8a771de41c2853a8a6f186460e86670006007c02f874f0a6e1d5417a89108a6f0bcc268852111522a0c3bc83850a6d14ee26885308a6f250c298cf051dd9148647a874f1fda31547ad88ab11521b8c3728a8312b61de41c98a07136a205445e88710546336c3e2835f12221d8c0b0851b81d60ad202fcc1d0cce000c00f805f09a31ad424884f90842164c262405f8e4e017c47a41878e9e3fb202fc01f0c32017c46687b70eaa0bd43a7891080bf3074001801f0f3e408c782805f0d961ddc1c28eec80bf3c142d4874f00be159414381fd193e3da202fcf051dbe07f428d8688803f26b402f8c1d0006199c0c3801f1355132e1798944803f23d435981cb0c32007a126c4cb0bfd007e268801f049a33ea28dc573068509366fe8b5b115224fc5418779070a093200fc01f19e91346359849109f21664262401f8b9a1d6c3368717003d0dd624884f9098909367768be906e9061e60e89ab11ea25f4268818705b20ba417f89e512b624ac46e811518e616e433941878c32017c54286cb0006061c0148f60830f186460e866708ae017c268895b0eaa2a14371854b000626d44548a830ef20e144558871117a0a8c66d8187122209344a18c630b1a209a126c377143e3bac19e41599466003a02fc00302b2017c4d688f512fa1c5c67a86190b9a1d6c336801f803e27d2125cbe90ec9017e02f89ac848309343bb8241049606fa02fc05f11e90626355835d0ec1017e2d4861900be1d544f282e905fe045202fc159183a199c02f82e905fe25f42d489e3022b24ac63d88dc80bf13444da897d0c3222c443f81890b9a22a45148a830b52115c2ad895b022a2a8402f854b1fd224ac4c78187020a244429f85058606110c21f8673203d13461e7879e831306243728e02890b36fc77643f9895e179a195c8b50f7622ac45e835f1bf21d8a151c8bd10e21aa46a48ee0830f173445588710546336c458887f117a058419485eb0f8a1f0c3e3840b1096061c6428d730f5d04562e688a9150622c443f8e0b0ee6045419585fe87e7048401d439f89221312195c4d51fd10ca61b18df08007000c4d742c98c32101c59481ca830f00140c384390c050a8e20886a90bcd017e0c58603059214ec08985b6800726b402f8c1d0cce18640ac800311e90a863ba88cb110622f446688731d1a375c5bb8afd14c212ac10f80ed09a231bc69f41bb915622c44548871117a21fc5418dd716ee2dd457e8b0b1c16362c10f84ab01da344a001cb8508ae000c17d8cf505421b6c3ba8b59119a06ec4398dd713690a8617482fb0db62e1422b855b065221ec4658b0b1b160a8c437887514b60a82194c55b10e222f44da8b7719b62dd457e84ab0a363e2a150c4d50a620a841238a57192e0fe421c84851086212a150c4d5022a00cc3e98835109a0e7c15084390f9a0fe4195867c854716a417f8b09161606ec2988dd71336321c7f840038e921d544548a83116221fc58588ab0db62a040c48a8500061d3c15142a189aa14dc1fd84388007362c08a84d510e2061c0c581890db62be400183cf022a135444181870316062468680330a0a20d4420839f05420cac63b83f914ad000e152855b140e220c45e85051082000c193832915fa3f0a001c8431006000a151c755115622f443886db13122ddc5ba84ab07e5056660e89aa80bf30745c287170c3214843ad805f1376271448b88fb0e8e260c00f879712c1007e0b082f50eaa22ac43885eb08162c4c25688b110fe1ee451888b50f7622a4541881505461b8c00f83930d2d007e17a87cf11121abc00f8ee70532056234bcddf0d5e222444587cf0f9604241ac83d48547058417a8755115621c42f5840b116221fc3dc8a3105ea1d54458887f0cde17fc30088a9150622ac542877709aa04546868c770a0a35ca02fc9ad0a421e5c2908c1d0c321d1c7f688b110fe2c244548a831b16092c36d8f5b161613544558883102a21c462a8b850ab6204c02f88e5121224346868b6b0cde0e2457c88031086141442080038546000c24286750cfa1a64655405f8496045426a86c70d2e23ac47787cf00660e3c57c87c30ff6017c6cf81928d2f1b1c12584d51c7e2c4c0b0869690273fb4458887f161610c436d8f5b0b5214fc8354521983a186429083cf1026272c4e089d312023f5c48e82f50eaa2a1454088b1115206240c5887f15062b3c58548138a420f3c60e86670c32351440989ae87e71d544548a83116221fc54285ff0eee34341f988450825204e5c28e6d16fa0b042898b8508ae1b6c7ab8695102621ec4658bb116161dd429888f11626243a409c871117a220c7b88dd716ea2bf453084ab043e03b4409889297631b6c5d84fab90e222f43638f7116ea2bf42558f8b81da) (ReplayFast.packedGroup 6 0x61a1bcc513000604542dd806b0ab61d3c5c286191f42197c7f68c55115626ac40a88711ee20de40ac90070d2a17945bd891686f3241c7d58948822b01ac001878906f2045445586af917a26d4242c943135626bc34a839f9bc6256a08ac6191c6e1af432f811486f31d3c001878900d60de445588bd10520e7c2bd80bd090a259c4a7891d1fca0e146bc44858af602f46bc838512222b2c4a2894915e624ea1cfc8bd0b060f144da43798c323fb432f88f880d71c9c035437587760be6360800e82b3401c3b0406b80061e44001806b0efa1cb40e580030dde05646f08a230af60e7c409415980061e244da861902b20dd4035858313e901ae001878902b20dd41bf848503961bbc32f86af0b7e170452b817d11460be401d84d1001e0de4016806b0a590de60fb83788d5f121426880030dde1abc6f08a230af6204e80e8a5715191ff653880d68d5f000c6bc84851dbe000c3c4815906ea0dfc32f86ef193e05f41bc81f70b0618647f688ab117a308401d83c1121e21da1bac48500060dd476f856507c20be451185c1159d0be624c82f8890b000c3c481590ea10dd600186ef1d6105663a7872702b10c8e1d88f6682b30dd401380030dde056458b80290646121452b85c1203a15ea242ca711f6615ea1bac88900061bbc0e583230cce0dd40168c9f18421a148218499001e1abc01d85c10af5056619180030dde05640148027019a12144098a3b077a1a141028f6b0d771264007415986461aec1b981588d77072c5a0802c82b30c8c0e580030dde199c1ba802d1b7e327c0fe86bb02b10c8e00187890f2238dc1918955131225fc2c180030cbe23bc6fe88ab117a1ff449f899d005203d40808eed147630847e2499d96a6419a191c3231b75215e045800e86472d4c00186ef0cbe215c4ce80ff0202308434386851c3e15bc15f83231c9a35e24cecb5320ce000a42bc65f16a6000c37788570d0e1a148338e1f0ade03fc08082bf1af20c1c7da8e410a82279208ac75513ca26742dd811490af2d4c00186ef185e3084342856f0ae63f1442b4003936e307400189aa90a7214c4074a8b8b9a29bc0af85e6800726cc0018d1d0e8e29d64be87158aae237235ec55712f91aee0fe8dd88007000c4d9437d84b205440da40f198ba31a2001c9ad0006307433286631a3a35d438a80f113e6005c05086d10c3226bc48886911be2368c3aa8bb505c216a408a40f1983a000c3318d1d1a920df460e80030cca198c68e8d490636005c35e8a750d76289409a80bb017201bc07889e5153613f42bf857b0702358a53ac6bd0e2a307400186650cc6352400b8d750c32072c76d8b391afe399424884770862115442a904510fe22c43aa831b1516244401d82e11f6a33bc49546bd983a000c3328d1d1a9216542cc87650d7a0a0c42281cb13ca1c5460e80030cca198c6a480171aea186400f8a750eaa2a2e18d80170142003c488808b05c202e4495811502662d6a53ac8ab116221c443f885514ea10c45dc84fc8e2b000c4d8437d95160df42cc84910396131427a87149b47186446688cf10e621f444c8da29bf308cc11781dc9be31b4430c88ab116221c444c887f1b471c642788a758c32173436882c914e935d63a48d1c9ae7368c6c94d4980061e8a6a2c89d00bd3476001879a9a1b10344d84cfb99da14b267ac1991e6d336e1708af4995708140a94c9795de160c2964c8788622ada001c003136d31de0fc816f06f131be0c18a80989b05040f64be98bd620645974b6b852617340b082dd16d6146443d4bb19d6603345bec25b067d2d6614a87d492e307d419e489397d61bcc626451990e2205428c8840862b0c540b981dc8007000c3a388928a970c2422dce171706003a150c34905e20f4a0ddc943052a2442001cc1d135626d44d6855b0c32000c32f81bb0a960a8451888cd10e621f44d78b7708b62c2a073c0e707b10a864b886db0eea0a847f54a318fd21dd22a5c54b13651a5e3608697001e1adc5f584991dbe34722a5cc1d1356224c28980030cbe18642ad854b16b22334465887310fa1edc45e89431f4215644da89ad06a60a8c2e682c90e9e23e448789110b7a160c2c78e230a5a037434780671462295c0074b598a9606ec3bc83850006197c4a185591996306c4ad892b06362d622a5c0030cbe18645be854b119a1edc3aa8fa10ab20b6448882f105c2256c6ba892a8a97224c0dd80030cbe1dd43bc86cb070a152a5a0c4911681152e3608fa10a96003c24c868d113a080c4ed805e96fb1d3c4494b5b9a623f9a5accfa118e61562449c89313651dce3638a0308b906ee0dd89b286e71adc3b941bb983a26ac4da889306e616a4001865f037618643a788f8837718640dd43538d560d4c3b04b418e5a13120ddc9ad037626ba1b9c72706e6072c2d488931dbe3dec2bb84910e1b1c342964b2988ba1f0a52bcc2114ad2c5e0068f1c959f003c52bc03b0de640a21b9c373136928c624c8405162e30da1b9c5a906e628c42bd8a5701a23bf48208ffa94af15ec6f080270056415406b4a318b520dcc44980030cbe18642c1874f13eb23e445588bd121f250c5a0891091f31d547fb8fc6908b05a40fd82389007126444e46af81a21aba1b9c727183a26ac0018893135a16a402f877303fa00ac4228169193e41241b98802908b16a402f81fd108a))) (q (q (ReplayFast.packedGroup 6 0x6ec1a688dd18f624ac2a082db00f208744108afe869b0bbc02e834d043906264d689b7135617343cc895b136a250c4be898f0a021d0c48881bb18ba1f5c46588c120ae16cc6658f6f1be6062437285b51c112e2e2808ccb18ba232a5b5c9ab12fa26dc48888f5135e24ac3108b6a96ef002c2558580969b06ec47a8911131e2d344d74b6790e629ba436c86d1b592d6e0ad8106919314040dd87d685bb0b744644b4189861b22595ccb913852c5e68689b68d8b1b143af4af38e860bca567c14d001d201e403854083ab1d5c0ea483fa02a24fa403c53f1bf61daa3f7c2dd12351dae2bb8bed0b0119a63a589e483ab07544d9466385360d2c6f183870fdd09a613486d5174112ae273849c83ab07543a2806b095619a433181d50ed615ec2bb84e7100e27ca3b5c06b095619a433181d5000616542cc859b13ca2bcc41f466980d6198c25581d500061d1c3c2878b0ed615ec2bb86690ffa2794403c54112e600a429f843f093919a600181d50ed61d1c03586630bea279472b86688ffb00dc59545f5877e1e12255c00309561c1c38281d50e8e17d44f28669959e00ea2fac76b03a9041e1e983d5047a041c40344ab83aa000c3c2876b0ed2334c2bd8de114463ad4248902f20521ff21fcc4ab07f117c648985cd12290a8614a8a0506920a840aa832d04ce3a921bcc037006a1c420eac1d500d6000c1bc85f10e9617d458b866916821c4461e89e50a821a0c007843f1fa52d063a58af313c92c5e7e681d495e713ac764468380a22d9c2c084b50af517c61bc81d50be2000c3828707162e196457985f50d06279259ccc050f491a0e00f85410076047c0498097001e16040d9868302a50de60358af316720de44f24b3980062c5c57989e51633110c7e94b1795e638da546d02915190de600187a506f22eb2579c74b03a9298624b889c92c73e343c2490f892e22ba442c8531c962de2429c11b024a02e22a8cff90ebe1d8c5e2869f0696258a0eac1d513690f7e429827083ab01ac2a886c303962e140ea890f0cc6199430c83df135a1b2c7dc8e6714c22214460875f0b0626c44d58d73135d298643e85ff13d229d22a8c90f03aa000c53087070aa12b3e2bd811f0a81154653a89e51e8615021efc7a500060f7c3c241d5936a01ac0ea86c30396243c3318665000629843658711006a2a0436181cb1f722e1430c85830b2e164c3af84fd118221f441f89ad0aa227a42ff483f8a823f4c4b9843f107d298603587a5000629841d9878494c301ac3d2890f14c2000a540c9610af5298601d89f587621e121efc3b105d70ecc01d41d5800601ac3328663121e1e9417583df03a9194e14183ee83ab0bac3c287070076194c6f0857b1a7a115406880c71cca124433f8683001e00b40e581d52091194e3c2870700763b7c2c9828309fa154418d8017026602ec1f78527046e08a423b8a3308a907560ea847687bf1e941d98f8d07be0f8c4ce42eb8a2618642a086531fa6007c218846d06f22eb436587070076023c0498097023e003c2bd85811ef607ec0b485830cfe0a0c11c834707ca37e40c189f511821d8c4e589c11c6224dc1758a8093eb21f430289ac86f30ec41bc803a93d3005c58c490f80d6243c36181cb0cc6199400189e9152a1e1427084eb08ee005c2a849e9806e1e947c683df07c62a544cecea70aa125867d2852c921f01ac0018705092e243c4578949898615da487c49700061c1434246bd8d7a2722035c06b136522e61de8d8d001d22de08b803a914b032c01d848900591a5e25a858080d701ac32a8e370e9601aa1f0ced30dfa0eec34b8b0307c1045643888bd11060452444c4970e5a3f8c5114851892e35121b7c36f18ed1cb65f58c208dbb2eb44f246bd971624d20f6c34b117a20a46f1832d0d1e3382035c9b300061e44035418785ea2292035c00303da16ec5c6806a822b2dd45bb8afd0d2a375c255834701da087c19e87c303d2214433b8d410cf501ae00181ed0b76279400181ed0f0616ec3c4872703961cb408a806b170a18642ad8513030e22ac45888a9117a21fc5148fa10cbe31544d786bd0dba26bc62a88b9170a3eac48846bd935626d42e085bf15fa2dd41a38583067e225c2ba80cd098a00b40fa803a83db000c390811503da1af43a7888913c91af60f6865f00060454390878900d618640ca890f1fda22a451488b110fe22ac62a8327170a222435e86dd937223dc4c88913125a0a4c45b46bd8d7a3fb44548a29116221fc4558c551172160c2bb84811fda22ac44188bd10e22e147b8905315fa1a546eb8d7d095603b433d821f0dba313235ecfed115228a4458887f115622f462a86bd117a2dd445cc9cb123a266c49b8901052622e2487c9d3122e23e64b0835b166922265d68a95149d07b60f688138e9e38da2f2ccad0aed07b600187890c320454390819513d21794193806b170a15dc2408dfb0a7e26bc4d589110eaa204c4558883117a21c47d886c720a62ddc57e869514c2375c25583630cf61b740ad81ec8bcb38dc39080030f12045403585e51f41204e45588bd16ea3ec235ece7b138117962c18003175a06541c2874f0c3227a43aa88ab115222f451489af0bca2dd473d45e5926e24741498b4286f316ec7574115800604542dd89e5000604542dd8789030e22ac45e83791369061e30c8fa10cbe) (ReplayFast.packedGroup 6 0x274c30f838f05260b6c5918c830a3221040c78871102a058c6428af91b090ffe1ff895c985f19743c9810b0ea63a2c41385a90b7216f461789ad1cf60c7c72e4c2f92aa249461789889cf739ec4ad892b185f00ec1c78c2f15af1a3c56b4e7b9de6259c49b89770076173430f840f184a080c13f8c2f15522fac0ef8eb302aa0d1c5f448279b4a209a6f9c97d021637cc2aac55511b939de2a08e6d862238c44ed4827904e3896630803a87ff1d7c57783ff0d2a244a6f9c3111be5343e29f85411c4a110c6874e5d92fa256c4da892b11ba24441c782930699392e23e847b097213f2576c94312fa256c46e891106922bb2724c9ab136225b43d489ae9a1f343c71fc5811cee15ea70cc541152a1a0c70c4e31876a3972472cff516150b8e16d82e311c92bd616d8af49c4b14fc2a084031a1e160270fc2330301386e11a81809c33150454a8c610131382612b81e4846f08dc1c14df9846e22e26f9cc7b18e616e47854df18e7a1e826dfcaa905a5308667c87628217042c3cc810b0f1e042c3ca873f162d042e3a1810a982f0a7c3d74b6186ea294e28a803a91731b245a08a528f7f36fc01680cd182d1b6e68b8208802b1efc3e1801502ba0712085c73f0e7a042c4884515877a14521bac37501aa28ea28ac0d31faa00d42e088b9086712640eb43758e0e080c1ba84990d19042e4da86db0f421b6c0858b61135614542df8e631cce256c219898e95ff198457f4433935a26c42e68df10c36286c0ca88c10d9613ac43e875708ea10ca51ac9c5146a00ea5b0c9ab131e26b408586db0a2a256c6f889b10d3e186c50d88c116c223d41888e29033e30826f8c5cd0a0226c44958a1b1aff0a4c691410b8db614544bc898112fe042c4c24cd196a62d0251ac3bb0e0e2ea2085c61b0d3e25541ad85cd04d2286c460887310fa2d8454f88ef02b6020c49283b9062238a40c1819f146a30840858982984300ec2e08c60810721f4410829301061f5c285850d086a1ebc2ff86d30fa530663ff8d171cb6014a52fc817132116ce149838f05b616ca36dc73d1d161e3436d8c19136e13942d4851514be1cb461080cd0d1e15fc5ff833f070a26d456bccd11edd297e4da89ad1356256c1ad89af176a2b5c57e46db931e1cf43c68c190a2a209c4db8d7f136a26b44ad8e8b13561b6c6f885488db7160c4d785770db6120452f4df19d161cf428a897d1cc62bbc45d8a830a9a40041c28d8d1be6284446e831f1c2d209e24b88270e5935fe60c8039006e1cf43c68e8b0a2a0f2c65b80cd0e5a35fa62dc2931cdd30663c6873d0a2a37c42e58c190ffe048c093812917fe0d1468b857f070600a407e805318b537c639e8e8b0a2a31846f8803b076a369465b903d136a37ce4d689ab12b626bc47a835b0d2a188470c4df18a2a1cf46308e8b007636946bfc9b512fa263c2808d7f052624aa6d2cc2f0d6e2fac2b28bff176135fe5c287d511763dbc6bcc9ab0d2a26ba481c78d136d218609c80f9176115f64b4893905b60a4c1ad89c3139a240c2be88610d1e30ba630c03501a615ec2c084b517fe2d4c2d3834301fe213462dcc5b093a00341044c5b8932081400745158a2a2792582c29b18b5265e0f381e304a606d228ace8b0a2a279246fc0191b9122064ae8aed11bd145628a89ad0b9a32d228ac9ad1afe14544c7894312fa1e3c3cc85a90a0226c46bc89b68a2b250c6bf8881132e14545824b8b802e198462385cb024e04746034b05936e26c43688b04965f145c15745159afe14543c389b4932f145439e898893230b6c59782af02b63182440cd7f0a2a22043c9894e92831ac47da48819afe220428a85a90f1a1e4c4b3899b17162782440c5150f26262228ac9431b4a25f439f829512b637c44cb85011322220434f8515128137c614a87d5136226ac45d8a1a9b7b12f427e4da5928616a414a878d12fa263c28087d7119a256c66589b69b470a0c0ba8cd29aff06244f24d798da203c21a6c35b069935261d78f009a671fb46de4c29802e411a575cd3302fd0176149805c8f7b04a46a4437186e22baa2f9c7bd0be5213606a884c981330246144d758c6a386a436c2db10d926764ce89ec9ae7177c7c24d33979634ca134c61b04d1358e01a8fda9a9300d478c4d458c3a382a611c2a5184506362ec818c911316fc4444d418a4e418a69fcf2b016934f614a8e249127009c44943758e0e0dd218ac2830629052e2ec814a9a3b0a548154d0d9ffa3782217c327085d31761e78c5c93e30a944f84cef80723b02670c4a31a7d10062008da48a2308dc2884cd3863639220c6c6d5031a180265cc6d3140d32b602081ee993b348c8304c778f0a0b4437e86fb20b9062639e8188960b0a54582895a977325e44aa88db160224925b5c4e308f92c165a78bb9131d29065b589ac83131cfc0c442df8a1a2c1202ec05d05be2902634c6db1726232c3bb4c5d978a0b9446a4c4d88fa11fc68d84eb183b1ff43c24b0185360b945804bc585b60b7c46c418983121e3c72f874317892fb64ab854d11b12f165e2818917da12844034bed978a26ac4be89ad1362256c0dd898f122217342808d2314352f163c6818983122c5a5dccc9d11992c5e4da89ab162e26b25d0cf7515ff005c2dace631cce11fa2d9c7d7043906263cc89b512fa250c4db895b06960e240c487431222)) (q (ReplayFast.packedGroup 6 0x3fc426800e83731cf4125810b0bda1d0c0dc45ed984a2aa452c861084c7098c38944c38cea40843bb42f984be185a125c10b0496191c2f68a3d09861e6417c45ed8496042c32385ed006e00e437b85f395c215222f6c7990216191c17c84c395ca00ec1a0c0d3196d0be63c98d8d0216191c1a0800f0aca0be420181d70b021be406686110b4e094c26184bb0e6515962bb857b01a63094201800e868336346df8beb001e033454742f98f262d4c08586470c2a183c37c8e450412034c3a18bff0681092e085824b1d72042c596879504961d0c39f82f91f72159465b80d3007637940ff81a702aa0cf41a38369030225f453b89b5185e230443989af1356173c50985ec8acb042c59687950496363470c42f99b1a042c6df8cd10aee378433f82f88497042c59687951b1a159435c873f04962d6c2f9875716f917ce00689930f2a2f240ce8f05097617cc2228ecc96b7042c0078e63141f112c50746b98aca042c59687951b1a1ae439f8bd7001a2d6c327864d08a217cc62c833d04ba1c4a5adc00d02161e545a9873f1b4a3214228860d0e26095c61e825d067a0d9c5ad818097af1ae40858b2d0f2a3634007841d1b4a2e86220854883bf0c740d0827d03bd1ae62b2810b165a1e5435c8cd11b7d1ae63ca8dbf0d7214c22b2cb2d021629142b28dd3001e2e842bb45f3936a26ac7dc834706ce30bc2f9896d081e25f25d0c03909ce2e5424484e31622193c7828dcf0c2d15965968795148a042c2bb857b01a6159401d8d6b001e12743a18de500561cfc0c0864f17422f5a6b5c5071d8a0da419e4565965a29146f0856506d22ecc0074b2d821635ac75c810b1ad61cf46c6873f1cc638946688dbf165a1d0c6308bff1cd200ea596cb53001e3cc420284b50b4e2cb46d44e259d7229142bd87430e7a0334069803b0a0e0cf45288de51c333cc429f4d6b9ad600e401b873f02161524326844515c2138470c873d1b1a389400689931d9938967318a109c3335ac08585490c9a21b65ca857684df09bc436424b97ea092c6684dd3807200dc24985769b67244c149892c9ad71cfc085873d0e86363463085490c9a35ac6688bff1b7e0cf401d8da503fe36ca6b5c10b0a92193465b80cd0e7a1d0c6308d8d1ad600ec6d285070882003c19e8a511d0536fe0c48d9d0075369630a860f04c21c4a6c2c64f034218526b5cd8d021606246f0800f0d821c0c01d4d2b9e5211ba64dc7131329326665389b6990b18440d381511fb9316630b846f02a23a825adcb5b1ee92fb65f68954986b0c445ce4c258c2a39143074bd788a229940074b9589ce138c3074b7d8c2213ac30a4b5b8cc20c7c7234b23862238c2582c57b0b02404c57cc4e308e92b5e77d833d068a08bc7bc4a31846e0cf2219c433124d252e1498c5891a307a4132457d846a05fa2a6c9710059146611582370685141e52281ff03ea3b14007440d928a251c4a8894b081a253a265c10907a910ce492854d11ad06260c480d31b1a3f540074189806a00dc219410b821606243c68e74837300dc630418983121e5439f8799162d062608581b90e7a3a2c3a1873f146206247d182f309963e3c7f0893f127624842e6895c8313042c0dc81890b521d0c39e8a310afa39fc39f8e8b0b7a16e46f88753063e141c5c288d1090a26b428c898891a322ec5418af88a3327847e189671fae24dc01d851905b62c8c13f8ad68a0f39fc2ad866d11a2141c4e548d191a2232c57ccb95136d2b5e0c18ea891a322f44148f6f0d1e250c2178f9503d23bf43434507931227847798fc3129e259c49b8b950b9a0d2416d8b05119a232c4688507102e20a43dd8c9b16f635ac7f28b5b065928c63a181b914623f3a413c0910626209a518c73d0e7e3a2c08581b9031216f42dc85a9062200ec0cf82cf15ae26dc4da8a3109092b5e1c2803b136e26d456b8fb4948309fc430c19f03c9209e6df8c728afb39744db41b99be2042c430873d1d161d0c39f8c25104e16e42de857d148216a40dc457d8afa27820dcc66d064e1c5c0dc89671ca22be2413cc250e7a1cfc3a1810b104e21846f88da5148128c645d8a83146226b2597cb7d06852be64c489cb123a259c480893707a22704149818b082234ac40f8871102a2b5464c8c351901209e4308df102161d4c39e8e8b0e861cfc6128827136e2be46e98bd6904f0c9c59788270b5216e42de8c850afb15f401d4c85864e06e45974c2590c237c4612895b0e7e1cf44da8e8b06b630bc4608873135a23d44d789ab0d2a2b52612c7430e7a042c41389db076a30920dcc95b125623d40dc8910965f26244e08977081e0f42430c9b7021637c459787431b0a1cf46428e190b7216f472e8743063e005c01d827f10c23aa460380bb04b2022c7b280749c331cf43a18e19152a14fc2a0831f18c210fc045803b001e09fc0cc8ea89be71a5448b4d85821637c459787430e7a321472e873d0e860c7c6c28da59b4a2a547124d858b7216f401d8c2504fe2aa47544c85862239b473b8e31152a320e04b803a965f26dc3a18b2e985f35e43b04b2f9be61cfc6f8879302161d4c6178e8b15f225544bf8983124a26241ad8afd071e0a4c16d8cc695f32e1457c895f125e25744e54af9970a1464495895b12bb0a4c1ad838f05b6320c45e881510822cbc3b145199de6259c49b89771fae) (ReplayFast.packedGroup 6 0xabc6f9486d85262c32428c5bf0b821df41dd8b2f01aa0cfc2ba8f768efb00ec0ff8a4f0679181e3a0877c88972d1c2258851111216ec7a5860710da165c5f58fb514d73abc01d486d91123d2c68686ff0aee15ec64d849102421c9c546485188962d1c2dd83f28c0f1bfc2dd85f310a2291c01d444b8e962d1c2dd844b0dea2eb43038035196e192c6304607968e21b422586f50f22181c510c5bb0072113c2538f23083d181e5d68aa90b76181c30b486d88962d1c37a85bb0be6291c69246979382247458989008acb034471f444b88962d1c2b285bb0e1214fc303c44d147215022b2cb470c0e16ec75c85bb196e17b45d6444b968e181c2dd85f3089621b438481a90aca3b7c34b83bd01a6288470c46978e12283c5358d2a8acb15ec2b280d30d2d21b62dd85f30e82291c5bf803b0b2a21b2303cb470b76307430385950e822d1c2dd8c59175a1e941d98d259d7200ea303c6070a7d30765a385bb0aee15ec1868d25183a354c384860720b600ea6a9c5bb0af62eb409089609a4b16ec2bd87410be6034c3a3803b0e122dfa1f9c3f31a371bfc7a587411dbe16545308c5905d61e921f9cf4b144615ec60e83f299f31e1425385ec996f00dc4ca4c9b8aee2e5464d41c985060fbc0e48238993715ec09085ec98c300dc09083c11c7e160400684031aa5316675d8c2f87621e9260ec7411d7630661d88c018e8e1e921e2c815117a0f147df89c097fb072c7a9843701ad05660ac893b128a23a46ba890697af1c2c6db42dd937e277447f894d126a0b7448d4ba1a066250a5afcceb13a624043ec891c91f323e45ba8916941f283c01d4b5b87762c0a225c5f3201a0c3422581d691f32dd447c4b478e823e8259bc13316bd2cb64e889bf0d2a2772588c9c1185a412a587c6330c6a23b2586c35b05a90b8e49a89dd12360b8c3ce8d5495cb1d043d24aa39366244458988f4951f30044904a5f888211d251cc76b093a38fc01489728c27068430949958f0a048471f85810806183a487c0350f0a048471f8581001a100c4ca44a78e123072249c29306b6129a20fcb690926107c00748b99a36392a440cd9b05ad21362df870510a1129e67c84a68d9b1b3451c47958c6237423c9c03b1c8a3822381c2db0696388c6aa86631182038452f46f9870e0b145518f2c8d771c0c6db46b98e02243a188c1a3062219f67278b9c8a6312645b4441d8e061a321a0c0ff083a17041de8340883b03fc08585310b76107433e426384c6244a33ec0ff0a6216fc08586970cfa00ec1dd884c8d2f00ec527870b190919f607f85310b76152407f85310b7e042c01d86478e16003c220860e8a6303fc08585f30eae14c22f9c3bb1d7514c601d810b01fe1c24307844f0be513fe25d84fc88971c24225860e8987408433e40ff89861e6407f442b806a182a0dccae5007503fe39f80ff0856130c09480d303721e542d487ff0a62345c1a3849111722f7c34285830d9626d44db84b5966e1dd20dcc0ff085604a42de84c3021612d401a80370e2600340dc8d25190912d607f88810857042c07f84c308561e543ab86db0e7e1aec01d442b89861e543ab842a840f15d424682068857042c07f86db0bda00ec17c84b5184a130c3a18647001a37940d38345067a1cfc2b885751e0a1b0c70f831d03ca39c421584ff0989191e08580ff0db617b401d82f915861ae2261c0ff021637c432387930db6130c0068ae50076034c09487ff1faa1d0c5ff833b1619130e08580ff1be2191c36d87930e861be43768c8904963d8c06684c30b7a1a5c5d0800e9327259c1c78936898717b4261803a8df3042c07f8df10df2220601a80d30252182a37cc6470db617b437c800f0076213617c8ac28df3191c36d800b0d711b6e27484ed0c1d1aee6ce870304061a342ba8df9165d1ae62e58f3118491a5e09381291831182e36d834489871c0c101868d15861aea25ac25704a6184217cc25904ba1842131c97f1b662202125c1fd0d6e1a1a0dcc00d001200d41d3871318b106a606a8263148903fe08580ff0c8e092c17c8ae5037200dc5be81a90f320f2a1c6c60d0e650cee0148bfc85f3042c07f864703721bdc5ca860f0b02112c70041b981fe1e4c125810b0c8e17b41d381b881ff092c39e838d01fe0e1473382f90e7e3ee425a89b7067612044d589b1135e173c36784c28677042c327873f0676182c30484ee896b042c5ca85770b063ee44db89b50ebe22ec5418c990eed0cee3a185770b022d4c19d8dfe883f139c2718b10871b03fc01c824b02160e341d1841f09ce2e542718994883f03fc085873d0aee16045a980cd01aa00b40078b5b083e112c20242f982161cfc17c438d8216092c07f873d0e8600e401b83cb0e7e0be45ad80d5148a2d4c5ff838c85f32fd424b8cd10aed098e34b8b4681ff092c29b873d0216098c320864f01fe0be4006810b0e8606e46f2818100562d4c58742f98216098c320864f01fe1cf40858743037200ec6f28e1b1b39098e125873d021617b41d387a083731d0c63040ff849614dc08581b90c9a03fc125826305f2034c06a8aa90c2e3cc42a442f982161d0c12581b901fe098c39e85810af612d45a98bff093a0e3420182f9193503fe08586410e7a092c07f80d50676003c6f08cd1146503fe08586410e7a092c2c0857b096a126466885a71f6a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d042ca8c590b062844007803b0882304423a865106f22ce400c43dd831201cc3a0820b0b2a31642c183dd01a200ec384896315c21226328837887bb062410585730bee165c0fc897300e6285c2ca87410b062da41ee800f022e0f1c3d283790c7a303a1bcc54d1355082e0fc80730e8215dc2bd8481017a1d1c7dc820b13a226fc48d89dd129a3fbc2e78351070a2efc48a420b80e615ec0fc820b12c2083e1bc81210f09082e0c480730af61d1c2bb81f90e823164105802b004e083c507803b01ae12ac2718b950012258c30b86510359083e039857b03f2082c0138973005606243a0874718b215dc73280370242045c24e8785001a11043d286cb041e12245cd82d7180a00643048478891315ec01389730e8e3ee436185771cca26d42968ced08ea18f430c8f8302fa3e4c45588b1117a22647e8871b068e099c11c420b8e8201cc2bd874718b215dc10580d11149082e039857b0e1a06240fc80730aee15ec3a0874718b2141c1058e650052122406b8973116e04843c287a50a5a33b431e818102a618245f9463d86362f1a283ca110a0e00b4063803a8a0f123400741f98e9e07e21f4c3bb12e10da62838d6c83f31d2c0fc420d95121d520fcc741136601cc0c4874106d23b7c2c985950a4a2dfc498863d041a0ee46c687a51e0a0f6c44b871103f22842106c741031201cc1068d0f181d08360c4807306d214943a0859516fe3b7c498863d07d20834388463d8e1218f2498c3bd01a6345a3b3ca95181d168e4e989d9138224747e4893687d313ac27083e8841b06241b485830b2e164c2ca874113ce00e427e8edf03ea0eec5c28fb90d8624c410688c10b461d9a106c8730f6e1d547d689eb041a17a2498c9d9123a24dc4e5893105c234ea106c155041924c65c28fb90d2e272c4f48e9486d301cc3a085770af61d1c5bf903119f601cc2bd80d30e821d1c5bf857709ce391481886cb1f721204522852d0c7a2e144f387111cb22a9405483470f4a0da4762800f187a05544288915122e167c49849158cea29747e84851923a167c49b463d8be600ea039c74b0e8226cc3bf807284ef26e451a8115139501ce3a780730b2a3ee436185bf0b2613f42b88edf0b0617042dd81890e8218f401d8b5b10a2101c6a081cb122a101c60789ab122209dc4af854c84ef09dc0d0801703ca078416c831b02aa3f0455e8f6c90a3303c033885112bf0224029463d8b8216fc01d80730b2a3ee436185bf0b2613f42c185bb03121d0431e84070832072c0078ae3122b2e144f38dc9181e26ac00b8f831ba21a5a31ecfb90b0624541df87a50c7a2e144d589111a922c4c0cf88f48c7b18f47d4830b1829245660788519f7226ac488854d002e11dc23f84310c3219444d688511f4e1d52428c8ab116222f443f875f1d2915367dc8c531f0622b47be40738b8216fc01d874f00e50db62018c1e80e701cc2e085bb03121d043a3854d10a2101c6a08f53019601441b68c29181d0db67dc8f83122a26ac31689f7149a0db248ac2d918aa314c1d882d090a315342dd8741040d15363a38fb900e617042df85bb03121d042a6841917fa003c5718b851172303c4d58017154515362dd87410a9a303a1ffc3ff13951b364e7852c8bef1104202454d80e616fc2dd81890e8214b44e7806f1cca15341df80a90356067c0d2800f0cca100c23a454d9cca1d1c7dc86c30a9a1274016800d080611d423b8619002e05f43328f931f06185c455825304b221c445e82390bee2d7a2a6ce650e8e3ee4246800f08d2069c30886190ca23e0c7c988ab10e222f45d08b5e88d3307c1f4c47508ee005c3324159917a0562039c5c10b7e00ec3a7896f077601cc78283db97621532039c3bb0e8216ec0c4842100e615fc246834503fe003c103cc0f03b7019c2964073877625bc0158aeb031210843a0820713ce2e143a38fb912be17042df85bb0aea0354039840510a2003c1a3833920e2076c7c186971f262cd445588bd17b101ce21084c509e200a44f38b851f7210c42348e710a5a01cc4d58911135a2c4c1f4833d068e0f941ed8e311f061a5c36688fa87d33ee40f4825904a207847c186971eb223ea1edc3e507d22de2103c747077617042df85bb03121d043d2820707b61274782891487b71e940158aeb1bca003c06a8ac3165e09641f283e907b6096417c861708da3eba103c4190882185c2028259040d257e3a386c2922b37547354807914223fa225c9f518010ffe4e38915128e40e44dc418983120ffc2258b468c0f37842bb857b0922031c5f5901c87ff0ffc303805f8dde092c02f43b3975a0ecc3d2444b8c0e112c40341898c0e112c0c48807168d06264af860707fe1d1c4b783a90312213401d496f8e8e2b924afc7411f420ffc383874118322eb2497c95f1396251c331892e8bcb1a24112873287ff1d044d9874f168e181c225880707fe17945a38edf0c0e112c1d483690a7e37ec4ea833c87ff2d1c303844b100e17942ca8edf0b06181c2258ae518c234ac4f5874b135e0ffc46087b70eaa25bc4d643ff96ea0ffa695c5e50b2a26d2630c3b918c1326e142817303cd08be06a81a916ee160426d8733044a08bc6ec4c61832a345c37e86fb1df1222640a88bd1cfe21dc1e281590eba22224b7c61d0c5225ba60ec3db112d179622586070bca2d1a444c9eb1622) (ReplayFast.packedGroup 6 0x303a0e5c3bf1f6d02a604e8f53017a062420c800f003e1bf421284070e821e242e085bb015235045fe8c2715c6009c07781a703a606940c0815303d2072c47f89bf13ba1e744e486212005072e77b8fed115621c44148337039635cc4898d1d1289072e4e08ce708c9069e6068115816a02cc00b83208153062400f86fd0b8216fc2dd87890e820eec3be80cd03fe08dc1c18b4b15ae072c13d81a503321ccc190847116f10276769874b003e1e440c4801f015215bc04e8b850e8201ac2dd85970b061e242e08513022a069c4e8891b129a26fc4ee8999165a25944e48b75052a3274285850d18e2230447f882104fe24d40e98c0e84ff0a545808702834f02742c181db034e074c60a8378834f069c60741db9dee3fb41e288aa83a70c3c00b8a40834f2d2c6068529022f30a419080b4822b2d6c054c01f0f22007c3a08189022e01ac3c481150152069c48d894d13ba2cb44f8906d1a7902a600f878906fe16ec0c48741077e02a460a837903a502a629689cf00de02a41b681a5001e067c23a817d091a1ca4148802c834f007c3a0806b0b761e240c48c0f0a5a01544e7836d08f6005c4448ef711563fb208bcacd0c92069c32341158a5a04546768dab165d04561dd801f0f1201bc08a8d19165d04560378055077617042df85bb003e1e240c487410ab615d404e806b03b6045c0078c1f0efa11ec1a38a51002e41c477b8fed115620545c28b3504ee04546738850822f1d0400f87890b760eec02a81db0aea045c20241db93a2246c4df89dd165a1e744e48afd118221cc56a88ff1ac624d44f882931aa9045e2188b850b760eec00f87890b8216fc2ad81db207a02a477b8c550306045a0edc431170a17041dd801f0f1216fc2ad89eb03b63bdc768811684ef36cc58841db93d62e1400f874100d616ec037805507761e242e085bf0312156c13f80171b9213e41ed834714a207840c1811703b626ac30e89c50d2a272a0edc9ad172233ac4898db31aa9045e3aa88ab116221fc3018276813b17dc56681a7001d01ce13f8a7a809f0b8c4b2401f8e9e007c027874100e6027429283dd1446403c2bd409d80e6062400f8421084a013c3a085bb0b7e170427e803b06ea1c1c3a3852b115e15d40298079022e027404484690cca237a04ec4250e8e01e421084fd013a26ac20381db13ce24444d685cd0592372400b8ed105b90b260e582c90d1e21d445888c30eaa0b8449b8e23124108ae00b8dc8822f045c17586c9046208ac1328183034206ac16ec2dd18a60ecc3aa89ab0c5a0fae31a88fc876739fc45588a9102a28a41638a8f126d0bae0e582f90d0d045e55485ed1986185a039c189003e108420c8425080e013c3a0807305d6279c1f987470a4a14ac1ee85770af600ec28a800f07663ad408b811f03b607ec3c285410d9619fc3d28c0f016a301431e82d907ca0fac7c98239115622c40aa8871117a205443f83ff08ca345453985f120c911964e08ccf12010fce426854c83b7275c4df89dd0d3e076a1d9d03f1ef50bae0c48421083210940278d1b1e961bfc5118eb50bda330c23740738e8216ec6078741009e007c2038189084a10640ea874700e6279c2e085bf0b76108417588b9001e005c01d82010e0e1a1c34786c9046a076c82881a51f2622ac43888bd07fe3b8467589131c462512175c421083210940e586650d9208d444d803a83b7275c48d894d137e27744e4903b16e107562e085bf0dfe11bc769800f08ca2b8a00fc74f009e076c1f98d1b0b2a164c76f8189091214a400f800b09560754175870509fa00ec23a8e9108a90bae027874118021e1453082ea803f1d0402781db07e6346c3a589e7091216542c98edf0b06062428381d50a9a13f423a847f086217fc00f800f0a8200ec0fd8097011e0ecc00c86cb2092168c0c18609137e27744e49009167a2ada304c20b0ea917fe1f9804f03b6346c2c985950912141c0ea81890a9a13f423a843108fe1d043a589e71dbe160c22a853110061b2c3d285a3181e005c6028f9305b9168e45588b1117a21fc1ff85ff0b9a26f44a28b6d1381153601b849716d10b7616e89d68a0f013c255c84d14a51226027874107b9112e617878487e71d3c0ed857b19f606242bd87470aee39940278de1144614b40378b6112e60fcc2a081d508aa11d21eec7070895076e0ed804f11461c1c76941f993e227ac48d41db83b607e42dd804f03121d043a583dd181d11a60cf8e0d0f490f7629689cf093239942344379877e3ce2105ce791a8e23520edc04f0dfe3b4c0fc85c10b7e16ec3a08c0f03b614b4366806f09321244007802d040240a411a8e8283f3013c039c3751da5013e3a787411366013c29281f90e8e062402784251f72101c03987410aee120481889630b46082c4f38c091741082e0398577009e2e0427181890e8e40c421286c30396183a027c74b0e8226cc10581f900e606241bc81d5009e39942b9847501a3138c2018e3e809f0de45c2820b0b2a3ee42cb81f900e606243a085810ed60f74068804f0a82303c4d58c2915450f760fc80730b020de41078b6886f3082c2ca85930b0601cc0c4874107ba1604732837900162ddc24e896309122c121bcc20b00e60f742c08e6503121d042ca8c5903f2164c2c18379001a127401b8b05083e12221bcc20b00e60f742c08e650312)) (q (ReplayFast.packedGroup 6 0x1d3c0278375006a02a42bd80bd1bc2007c37785f50e82062403581170f2200e43c48e7f01aa101c212815913d6032c29f8bad0a82118c1c2825f04aa244403c80510e66003c3479051125e05540d38f3b12422514162881d1dc1069e4e0894f12ce24dc2e6861d06922fa20acc0a90af602f40278de1003e1bbc2fa879106ea00d401c818909a21e243a0891b129a27744b28935070e3cec3478a8c8197062406a84250e82007c054857b009e378437785f500d6045c3c88375006a00e426881a9151a1e1401380cb01de1ca412f800f189a41440c081d91339045e01a80390bda3d2a06ac04f06ea00d454080a9803e1e443a7804f003e3b4c0548edf0ade224a054c01f0f1202a41bf818901aa10642e085bf009e1344377852b0352056409d81170206003c2ba82010d19056600f804f031213440d480d50a561e24054837f083210943a085c10b7e16ec03586ef02b2246c4a689bf13ba259414a81a714ae2a3400781031c6604ac03c808913e21be449a41a78d1e1ca46f188c1102e228447f86bb0455056600f804f031213440d480270dde069c06a87890152106421287410b8216fc035815914ae1ccc546868705d6003c0bf84711c66300c03c808903c227ac77b8f931da20eca0acc01f009e062426881a9004e1bbc0d380d50a561e0c3c480a906fe10943a0806b0d1e056400480cb022e014c0bf857f00f202ac05680890d02079c4f5826503060ecc3aa89ab034b18d447a4159831210642128741003e1e242e085bf0dde075400782010852069477b887702b23e4a0d4cbeb2031069e39582510d0d035600f804f01aa3b7c2b788931da5035676985bb009e1d0406a8c0e822f032c66b40d5803e14b40378beb2086419a054c01f07c2013a04ec8790a7221ba027c74f009d026677b8754809f007c3c8818901321064212809d003e1e243a0804f1a8202a437a90310dfa1bec2bb85810ed622dc2c1803b03b60354690800f01ae045c0cd82d681af005c05940a9831202643a0809d0152045c2fa87851a42069a054c0990152165c2c1804f1a82062420c8425013a1d0400f806b0f121e14690813901ae0efc165803b08ce11c400b84ef03b615cc771841f059a38ca06bc7fd1472035a054c09903121d0404e857717022a546078189013a02642bb8b81003e13dc01c80370af602f4271804f0f121094203874100d611f400b8ae1206a02a477b8385122231544da87551f3a22aa027c099013a007c02790310dfa1bec0eb404f831202642108741003e02740358195009e165c76f8527046e081c0ca801f0f1206240d483bb00762a547ae809f0a3208ba0d4c1951b1a2eb404f404f813a06541938189013210942038741003e1e2403585770af62e042718b9501a6033427b8a951eba303c06b847d00aa005c1e881a912362cb449a8293009d06a64f58ef70eaa22ac43888151ae609da04cc01f0f22026206ac5650075026606a8099013a007c3a0811703521e1437d803b1c86303a0d4c0d5022e02643a0809d03120f040d3c767007505f60d18ee2822f1d0404e811681ab1d2c0c4817d0b06035404c809d0e82007c0358789034e31ec0d4803b07821e1437a87230456076a0d4c4f708fe11d400b844503b5069e0c4817d0b0603543a0801f00d61e240d386f503b6005c391847e834f06240be858301aa026404e8741003e01ac3c481a7196e076c68381a9024207ce0688580835302743c241a787861e120bec0d5003e02743a0818900d615dc2bd8cfb0a5a05f40378fa512e604842a087850e461bd455d40d5803e1d2c3c8809d0e82007c06a81a71dbe318408b41a7813202743a08189003e01ac0f940d5813a1d040c4801f00d603540d380d3046e1604068872308e903560d480d502fa16020d3c09d003e06243a0806b013207cc76f8c610b2e160c3c4803b09ee2a5423f8475013e24444d58017088a035c4f88055034e26d477b8755152e23e211bc3bd0f0907ce2bb857b01a600ec0bec4f715f102663a0801f013a062401c80350dfa1e440be859703e617d404c800b0d0638fc7d2820781ae045e6078d0f0311035e09c811681331d2c3a08189003e01ac37e817d006a02740f98b690b2e035c068860f0bea160c3c8878903b6341c04c8a7d181d076e0ed80a883e7007c04e86fd07761e120d3c91b13ba2cb44b2893513e2124a0bec09d003e1bf401a857b0f0a0eec4b040a9965a069a04ec74f013a14940be409d803e1e4400f85bf0b82027401d818902fa3d4c06587890152014464789cf0e821bf42dd8b4b03e6303a035c64900d507ce210802d04f6109405980b5185211cc233847105b20c846788733170a1a3c0d38ef70d2e05643aa41a7923625344df8965139231c447f415982b222aa0bec74b0e9e007c3c887410b76303c04e81a70ae214a40298079001216fc2e0803b00162d6c00f878906fe3b7c13d85830e8216ec0c4808903e62b3432482f91b72060c0be83c5122226ac11c881f115627c4837868f1c1e173c49a8b1311cd07ce0358c1f08f6005c1e281db103e25344b286bd11fd069e3a085bb040e0272054c00b003e1e2406a8dd507760cfc24e8791067502763a78ed30312027420c8741003e16ec37e800f0152165c76f852704f607cc0d287911696069c60741a5877e069413240a9803e1e443a085bb0152) (ReplayFast.packedGroup 6 0x14044c64089810e005c0448037011e04cc3a6831905c6003472a42e3863602240998bf1010e023400b82bd132d0b364f2878f162d0226043831b002e0b345f882f905c600ec221843d05ca002404481b507da0792171c2f9010e0c6c00b827d19a607940b5819f05c6022c82742cd810e0c6c00b807100ca01b40528369009a0b3423d843d087e00ec04f827d10c10da6006816b0e9a2b7c01d82e50886394a166c04d082e0ddc01682830599021e18d80170ca20c84043803b088a0be423e806509c22ac4555809e810f194418d80171d26021c0928133001e2fc4220806d08fa11ec25c833786ee194c0164321834209f40f242cd85fe07941f782cd03690bfe01c803504fa079455483ee85f30c6c00b8bf108fa11ec09a84b905d70ddc7a3802c85c706d401c803505c50b96007809f02d6066c0f142e388aa002c04f40b1810e04cc05842c985ee0a64715427f90e2375c0ad86c7117a173c5ba8afd07f20aac1b188410f8e143c2c7423d8a0626a210cc821043907ce3a0810a83af0e3c5438ffe837b06f477881d7037a086471b89e503e6075210cc92b0e9a08620f9c64303e508662d4801f04de32647c4891083e7007c13f41d78e9606f64d981d7136206f431689aa837b26ac13783cf0b52156c4d786cf162a07cc2e78691150a233446588cf118e21cc44188990bd2364c5338719037a08642648ce1047a0f7a13fc5b9088e3692137c01f136d07ce2e786911efe2c520ebc01f0f4503565e282c281a30b9447040cb8e0e17d2054c8eb05fe236200fc0cb0e7e032c054801f021603443c78f4b0f1a0b8c1a080d503e639042a0801f01960d0406a80a9021603447a586ff0f1e0b8c3c681f31a3e075c32686110af62d4c6688ca50d0d07ce137849717ea252435c41d7803e032c054810b01a21bfc1a08f4b1a1a075c22887570c1d0346065873f01a1075e00f834102161e3c25340d1803e032c08580a905920be40f982eb04fe007c06580a905f20b8c3c7834103ae02f406842f9866e1e0417c82e301961e34164801f0682042c0548e631cce0c8401b836914723a6471f432181961e34054801f05c6399c73182f905921e3c01b834102160da41908e3e86d3193452f433781960b2405482ea864302f40eb42eb8f0a0f0401b801f0216243c4ca42c9803e032c1a0810b01aa1e3c17582c900750bae17580cb003e042c06a878105f2193457042f9803e1522175c0cb003e042c06a80a90f0a1c2401d42e38f0e032e06589b285bb3c7c6c742cb81a638fa164c03714410b1631f860e81970b240658b1905890b2605480d5019600ec00f8e6114e90b1600f8e3683e7049409081f314f909fe7978f1f14fa0f1c75e8f3084f71fb480b8d3284ef05440d6426f9e960f0401d423b99a605340da423981860cc211bc227041108be0d18f40845706745be41ed83da275c1f589bc83db302c66e88fe822f25f450989aa81ab007c06a810b01520d0408b41d783da250a08bc0350e163aec1df83b10eae33e206ac0d5136503462c080d10a7d0356054801f03ae1c1c2fa822b0f2227945d6811712820354103c9ad1256256c4d581db8c3a3ffa06ac01f01aa250c0eb822b0e0e076c05485f50f2227945d68385115622f4414822f1256256c14d8206845f22a45148707175a0e143c885f5126e259c14d82e71685045e08b87271f6908ae05481d70e0e076c225420786961f820f6c9b5125626bc4ad89ab0d2a198a0edc0a901aa1e240eb878b0e0e17d40ed874513ce032c5d68385040e08ac0f685570a82022c46e422b8e0e00d401c87692051081e00f893f12aa249414d82e71ffe22a45148b4283db00d4298800e83b702a40eb8707003e3aec12f861713ca111c71b41d781aa00e405481d7019507664a1892b070e256a0ebc01f1c6e3f4c2a0843f1471035600f83bb01aa1bf436e40d581aa0eec01a8039003e27945d68e4504ba1e9460e81d90152035400f85f306ea075c11d897d131e26d44d881d5125626bc52a85d5153a1e941e781db0e9a244417089fb115622c445e889916920ca435390590b162f520edc9b5135635f443d8b5d1661076605485f313590356054876d01a9075e00f8bbc83ab26b431189b08353399479f40d586d20fa43b240a98b7e170401d801f01aa0dd438380a902161e343c78787034e07544a189b512b606a44d841d5803e042c38381ab1d0106a649588f505360e1c44f81ed1075069e32786ba81ab03543c780a881ab03543c680a8831326b4314896c82b3154c49e411b8692206a06ac0a90e7e26c406a801f01520d0408585bb0e861c2c08a8b4d1355035600f80a90682042c4c1893f0e862554385890d069203543208611030606ac0d08925084e09bc47740d5921a2554385897f0b9e1a4406a896b0c9a3a3c4aa890d0692109c69388ef022b068475f40d58c6e23bc3278bd68197007c4f240a9803e3eca049c26711a1017e328861280a326bc4d589110fb223d2027ce4912f9007e00f87910e9e032c76f801f009e1bbc2cb8beb193e200c02880a90e82062402f80d5001e04540498540822b1e1408d83c11c82303c033811481ab013c3a08189003e01ac02880cb0dde3b7c2cb8beb007613dc24b85e480bf017c00f40cb809e288c02880a9003e1bbc303803a80a3062400f804f09a201442cb81a880a3))) (q (q (ReplayFast.packedGroup 6 0x1d0c0b9838d0e7a006c1158267038e0b644da8485118a1eec4888d5b12b508ae00d80d50e86042c0ef81730c9e079416c801f01fe0e3473f873d136e26d42428cc71255035600f80ff02161d0c0b9838d1cfe1cf406a41c7803e03fc085874302e60e3473f864f0e7a071c0f180d5830626d424288c1104224ac06a8910838f01dc08581c70e4a3afa0efc73d0e86007c07f89ab136a121446089af0b9e25f4464898e80ef01dc09bc73d003e1e8203bc22b0216193c18e827d1eea0c4403b81e703be006c01d85bd142d01de18e80090e86042c3278ed902fe009c03b8e910bda04da188c5b90ac909f613e822b0216193c1888f748acb3ae40854311862200ec78d86db0a7d0c462de8257801600dc2b2422b803e042c1158f75001a193c798840f1b0a18540d185c08457042c0078a650456111c7ba422b803e042c327822b033a184438982570e8603fc00d81e506220c7473f897d136226ac4d7896d0f522064576440f889a183a0d9c25f03650ef631d840f077908ee1768a1b06b608ec46043bd8d3e0ef22e5c4e50d09171e62e8bc5121117062e08713006e2d8a2e0cc4b117d16fe5c7803a8b77268c28189808b472684281897e8b2f23cc28188ee8b2720fc4c54575970a2102029c053001d15ce4d7899f12da29b44be423d847a262a2b8c64d093f111c50b84ed093d15be37d819483733ef40dc84e70801153e145873280d301a4007454d89da02222a2c1a30c9619f2158c30f1e69072617681610c421734438881515aa17ac1ab82b1095a102c39c81c88a7333643af424d8c361b4c12687188a631c045fb45258d0e1a3425b849a8a33252c569451586b637a2286c3091565141e1da8d648797140c4cf412186860cf409083ca89ff13fc6e445018da2369a18acbcd062913be3c789b689a308141a144c99256306c4a144ab8bae31e2253cf17006a1e4a24fc543079a14fa249c74f091b29d44d944898c8611e636d8c2488e712dc7618472826f04dc1f744738cfe183a238c6ed0d6a1ccc2588684818f031c2bf446f8346192c6804469930e16144d2446583162e4207aca9b092e16e42bb80f50e022fd444e872d144a2d02228c4451865112e32581ac885f170c2e2844700be00ea214c9c71266406c47e4427860e31ca212c6f519510f060ad80011b3e0ab40748c5e82fb0efc1e0817d007508be40888ba81ef005c63d8091163a047407b416d845e05b40d189f914b20494169424f8eea093c3bc4423802e384a20fcc471c95106e5e7897e84470ac415680e9044620c2040cac70dc61354302407f915228a40c582e9116221fc31586010e6e0b1c16181110bae181433787b90a9e01fc04084350f4e323412443ff82b6143c42043f384620a3a1f5c2f104390f86405812d825a0f621efc6c5167637421eec5a918350f6e2d58b2487a31a3c77041b9804e07f4765408b811e022c0dc800e879b14f40938c24878b29e4654808f196105b64fc844d034619145be822f1d7a003c1e3816d19050f0e54c8754877b1d7c5018c908777009c2d243b38aaa25f21b6c98f0a0225f2171c36d05c625e21c6cca3085e40b21c1c977081e27021bac929071e25621b6c2e317450da64b3858512a90c660cf8e0c862b345c72d833e85f32e5c816877685d724444ad892b071e2bd2172c6a10d450b360d18a7684770584318869f15a108ce73989b4839320544208459056a0a643d383590f8505ce327831082d7049c04440b1802e0c6c19082891eaa334c01d8133016208d4113823310a60722058c01700e20a2418d8f5519a606740b58ae9064200b40bf80b1159e110420d84790e463d22058c31b00c602c20b5c029005613e40bf84230d7e0e3423c40878636005c11d81e480e3021c18d8017016e0da431e807100ca04cc17282eb02d60be40b982cd05d6021c31e8133002e0c6c328832100750b365e18dc908f6392c25c8c9b005905ce0438017063602dc03282e50c7a04cc175816b05f201c45e180870c7a005c18d80b700ca0da4038874905ca0bac099816b05f2003c220803b1a6237244cb874d02e600b427c82cc85f3413c2a242eb85ca021c12282a51d16021c00b831b016e01c44f242e58e92021c00b831b016e01c41728c470cb2197c3288661141a2c5a172c0870c7a04cc00b831b016e0194044816b209e021c31e813305c905ae0b58cf500750b962a180898b8e007c2e540878e920bac17c82e5011e022c04380890cc2000c1b480d901220c6c00b831906da09f412f81dd062a05ac016800f082e123c76b436d80760f342218367068607f4102802d001e105c5fc43198762395c01d42f985d6022404382e50cb2023c045865f0636005c36182f9001e05ac67a831900750be61b482e501221d3c04380890cc2000c32c8017001a10fc17c8477082e0ddc0168173062a40140da4369863601b419bc13517e10be67dd84050962136c24f42eb85ca023c045831b002e0be41b4843f08ee3d3c18d833717e204d41754337863601b4052833686d3003c0b58cf50076110c23b84df15290be6172808f0116021c044865f0cb20c6c00b82f9014a04d418c803b05d6105c007816b19e90c6672b8b1685f30b940448661011e197c18d801717e201b419b8417009a05ac67a803b1cae1e6a172c74f05c9000e00f800285cb2f0c04442e38a06) (ReplayFast.packedGroup 6 0x436cc14120990e5e45e832906a21d8c7118829052a145c02c88410186043436c4239917a0d441ff87631c4612bc3538bd91052205414a82a516f60acc16c82f505ee03ac47a87b30f961f1c3f387df10121a8c28b805910821b641c28149123e2e746c189cc82930e5c1cc814904711b667ca8acb0db20522234c8bd06a204041ff87631c4612bc3538bd91052205414a855b1ade1624234898b0f661f2c3e387df1012308c36e8b7b05660bdc35146dd917a0d443b185891c4612bc41482950dba1c22386cce91f29091e1a88295065e34741238ce88e13157c420470392fe16144d046f98dde1a1a36ec5610a1e050468e43ff803e22f41a887630eb608cc664801f133e1b7408088bd06a2388c3b1845d095e26cc2c487c707fe1bce3c8895a87ff20541a8829505e228146d883fe8dbb22f4711869f13610406080873f117a388c3c689b10d3e26aa2afc2211e42050a080c101136d09be2af810104dd1b6601780c2820332d408088bd20721e644d841018202256a2afc8bd06a21d6c1198762820320a445e829514320e24577868f1f2a2b2c0f48101196a177c6bc855f0d861d044c0810b0b9a1b744bd455f917a0d442898d6f133e1b0c0854101917a2bbc41483891596038c50c84af1f2a0a5466f881506a2040402087cb0f8e1f0c3fa88090fba1f8c4d88a1b0abe2dec17780611a6e145c061802f029221022afc14102ce2bbc0718389054a0c9c0db8919201631b46748839005e1b6454180c30abe1dea080c2af05660bb40a089b10f96286c08046dd8ac221020a1c5e302851b6e2c483c28dab0afc369c74d02f51a6e0698a428d17192c001464788ee11fc22380028b8f2f7c044857682031fd40b340c7820203f4063849900a5139e7d4905d05a1128e34d8646890f29c47bd41f78de61a1c0fb8f6286eb1dd41ba8776849f159c34f875f11762a0c460885f0eea1de412786d7021a281c42184e70946102c24344e78f2a148c020886a86eb171c1ba449b8d0e1a2c273849a8d933c2c19e46638e8225f200ec01d131e198c72f86c913621b4c64c417d82fa30d2369c01f0f1e256c4cf8509135e1cfc745817313561b1c49585cf1afd198e3318c990d9b1e3c4ad466391ea397c4d887430d9a24422f9c039006a02242f941a18e82152200ec01d194e13ba00ecca7136e1d643ab86c90d96183c2278cd50c221d042f68c4b079a068400e8663076517b6307844f0a821e1409285ec8d9b08ec65a46c994aa26c2363d00b135d10be2178a168d8b1d3c4c446c38dda1a1a35ec6cf1b251ae63288ae68d5f188c3e78d5119fd1a8e0308001195914062808b2115691a763a08340891329e404784890a7d1a5e1a089428d230a4c1c78cc714311a0e2c487c68d031b5465c43498d3e378a02ec34900b919fe6e289428cfb3fcc05b466f853615d2265c3930995198e05c80b7023a33ca329c067016d074e00b8c7b163e074c623811d0075191e34e8bb51b16344c58546458b122f9227bc35b0969095627b847c80bf068c7728649173a3394092803b19620954520805f08d61cca321c78d04ad11362a1853f011e11e2045c44d089e022a320c28700590dc646688cb10fa1edc45e8ff10eaa2cb43af430386e20c0c1d18ab3143e18fe31f811f001118fe82f811f01b118ee56386e31abd18de32880028c630b84149839c8c530e3c1f54627880e41b2311c5b107261de2155c5cd10e222f44208a9f05561d8224fc49f1555090e26c82430f9d188637286128c2b0a8c6a287d08c270e443bb460993ee2a5c50d42578e820c4c12b809118e6042c2a18c7b09d204a42e440f7861e03da20ac4150a45086616d8218849b1734126420f8246083a28ac1bb15d910ae17785148193033c21540958dfe1a12007c0c9001d01d604a800e80c7018c007406780ce003a032c065001d00f601e800e8017002c03a40d980160362004c00901b1026e004809a813f002404f436986d225621dfc42701220efc303cc4b0a8113464fd87550c5623f2065c039006a022406540f981f203bc26845ff932627822facc4b0a7d17960628fd48b8f16ac493838f12ad17063138b72873f0e7c4a145b58d7615922b8cc3f0e1d159601d870115c1086610c8dac8a6714cc3bc413985a202e405b885300de04e21f9c29302c23282186c64d038d0a3e55f82ac84fb08741ad8bee84af0c4c63d89fd04fa2e0c12b427d93fa113c63d8129104d095e798853d078d08ae09485ec81eb1cfc085831100ee03d40d3803a8353079c0f1883704a60a3c1f9802b0d163b0c0d441df935a04de3f489b6822b0c345c084db002e2daa07fccc50bdd03562e388d7120a0bbc49140778e82042c03b813701aa1b2c08a81de81ab042c00f817301aa03fc39e827c83bf193c0e3801f15c21844307819d0882003c5c58256826f042c0ef81150216193c06a822b007604dc51e8548845701dc188854883bf035403b810b003e03fc39e86cb03be32c4115827c8623023c6ca427d936e0be435788ca84570c7c0468ce483bf04dc06ac10b003e03fc39e80d5136e3a2c3cc81731f7226d40ef85a90a7e15042b2844d1471077e61588cb128622f471141c78ae22aaa06ac10b0c9e01dc39e801f0f32152400b8b8b0b6901de03b879900ee042c0ef80d5038e285c78885bd1961071e00f80ff0216)) (q (ReplayFast.packedGroup 6 0x5263cc805c828703540d04141943a24aa06ac05d063a1cf4071874102e61cfc4db81a70c9e071c0a087991362113407a844f046600ec04781330a8202e405a85a9045601540a18663079605241a387ff01aa250a0a4c85b0a4612d41c1414380aa08cc3658611039e2cdc1a3897d079626d43b188c110be045c29140d5925626d44d583950d3e2b62031c3e703ca079c0ce8ed880bb193c02e80e30e7a32243d0405d8e7a038c3a081730e863a2c39f89b70c9e018c06a816d028634040c1805d0d3a3564171843317da0a4c06a835b1c42207c45e881510821d846d88262828703544db89b102861b2c308818300ba1a740d488c110422fb4710843280bb250c1c68b870292259c49b88e3131201744cd41498202207c5dc8e2f12460d3446b4143936235640a188cb117a040434b814882db018c0a0c7410c9e071c1d9406381c6069c327831f028205b4308819d1be206842078f1b0622023c2a08123023a014c05c8063039e30dc2388ec2835305244d38967126e266c14982db07b505b63768df0829305241b48a1b0e05052673e875e82870dd41a082f882830c7c3278017088211140a086ed0c1a129a0a0c017063e193c0d3856510a61d043a1873d0e7e038c308819d1d36301c05b8131062a1e8461b8beb07021a1c21188690e61038e0d3864f003e1bfc3c78611033a05040a18741063e1e3439f87430a92038c5e5857d0d0d050e32781a702821d047ba41418dfe312c2f6410d98963d12071c0170351037e223848881870a2418d8ea8801f003c01640a389d219ca030c28303362b7202fc62b0ea9012e00382f51e0d011602285890b0e1f2a022c7630ebe0d7c35487ca805f136c200400787fe26dc06f802f117a0d440258763102a06dc0038a15069d001e45e8e2306a21d8c2578007044220a414a87b30abe1f9c022402f917a04040258e2306a21d8c25780070442050c414829512ca0e247ca8acb0282038c3e5888b00be21042b08c23005d017e11085e30ce21ab202bc8bd1c460d443b184af000e08843e382950abe1b7401788408097015c02f800702aa04044148815117a0d4414a87630472012c2c480e3069e308c19782d911ea0e141448fa7133e1a2c6398cd313d9012e45e8e2306a21d8c2578007044220a414a87b30fce037c0db855f008b2104022802f0002050419683310732030a017c007117a388c11083510ec612bc3e588090f8e1fcc3d987e710520a540b38afd03de012c061802f021a1c3202fc0df036e017c022899e80bf156c02b80610e2a017c46d40618a26015c2ad88dd00bf22f471183510ec612bc0038221102a0a5417b8be10b1d015e08089b2808b001c45e8e2304420d443b184af0dba1a0a003c815052a0d441598b7b028620a445e8e230ec612bc07580070bbe011402b87b3111a1f9c3ef805f05ee2104338832d06620434020827b0185017e0a188bd06a21d8c71184af102a0a5415980070bbe03ac02b888d008a0ffc080882913be017c49a8841072a018202fc29502020d4440a82b3000e017c051901111c1017e1ff810113be050c45e83510ec6388c2578815052a0acc00385df01d6015c44687c3008a1a3c11c8b7b05b220a41c482ed1f2a2b2c63488ff03d601044e48e350cae1e9c02f816d07e2319a051c0a105820ffc08089df117a0d443b18e23095e205414a82b301d6015c3e2882501462dea030c6711f29015e40a829506a20acc45e87630a3a205414a8351056620a445e8e23042e0cc40208cdf021a001c3b180eb16f61d6c02b82f700c21f6c3f180c30ab61d2c11940578202015c4c340a398460c0202bc74b000d011600385df102a0a541a882b3117a1d8c0758e2316f604044148517008a015c10b8cdf066204342b080c30fca1f7403082f7197d015e022851701d612bc3d987df00c20bdc7cf4007902a0a541a882b3117a1d8c0758b7b000e145c02280570146018202bc8bd06a21d8c71184af07fe20a414a87db0fbe1f8c3d9845d042e337c4e18331073215840614007902a0a541a882b3117a1d8c0758e23095e2dec0808841000e0bdc02b89bf1a522ca2003c295108222f47118d790cda20541a882b30ec603ac257823916f6050c1ff810110520a9412389bf1386223417a8fad042e337c47a846f066226e402085d90bae1ec400387e70fbe20240a4827b9ade0182123c8bd06a21d8c0758e23095e20a414a845d08b21ecc3e587e70fbe202435181ef0b0a0e5a11cc9b1028720a440a88bd06a20a54711876317b21a9c257827b0a2608e42c4814316f60acc3d987cb0fbe202405186a2828708e441488bd06a20ffc5ec86a70ec6388c25785890f96202412385610fea09ec34f82951082050c6118ccc84730ffc1528e3d055e08e445e8e230d3e0d443b186a717b220a438442af917a0404711869f197a09ee45e8101055e0ffc4c3827b10021f8c19489df08d20d443b18e231052205414a8c230db20acc28b8059072e21040a4832e855f11a445e83ff1c461a7c353835117b21d8c4148239055e262c61187098db2038c68e82470282358440246d9917a388c34f83510ec612bc3538bd910520a543d987cb0abe1f9c3fa88091082059c123804b0db10abe11c88bd1c461a7c1a88763095e1a9c5ec8829102a0a54194827b0f961f8c40087f5048e0e5c15782f502ce) (ReplayFast.packedGroup 6 0x4cc04780b8805300a4004803b165e30f44a189ad053605bc2ba82010d1a12dc81440ab8f221722024c31700220afc03681a10e9e1d240358233024201c43a981cf0a7e150c2d4808f014e01240a4874d1ca618640558477080e130425980af0c9205d41c281b31d5a054c342825b18963f2c1b88778815f19943cd877f1876312a055c4f509f200ec81b86648093105c7a78476802301b401580710da605540b8814f029a012415e806d005201ac3a481a10e9e14bc495812100e20c5c05080db001202bc1a18c4b07620c8c4a1829b016a14f40088f0f0c2d00463a98ef70cca1d54055841f115622c41f7801110e21ee413389ad038a23f44808a9f11ed02d61d880b514f2150c77b84310eaa22ac458887f135a05bc2ba870707da09920b7c73515f6165a06dc133011e02d2024c14f02e201b4014806b03421d3c297892b024201c4050853f1cc22a5450b8431001200ec1a1808508621e441d880490f0a1cd42cb85a30b761b2c54e842880933bdc1d887850eaa0124383866f115502be09e80090686172427284ed20ee1a340f5406d80d606840bb80af00da036c0b781330b9207bc623416f80da06842a180db00da06840358177015e1d3c0388317011e172462384df014e11d415f817b062e0afc0358027045a089c31f83ef06863e0206dc06d0a7e0682036c1a100d605dc05787491256048403883170ea610c4223843f088601b406d8135005a1504052885702de0afa06dc7530a5e0c5c050874d010a1504047803b074a0fbc140879a80db0c5c2e4853d026604a405a83ef00da19043cd40af8e9e0c5c0d485c3189617140d88135005a1e4427e80ab087e14f41f480db038e02bc23f874d0859071e15f816f00a502ae2a180ab083d06c662583b10b861d3c038831707de1e4413c84fd005a01b405a82bf0a7a11d40bdc74d1c2205ea0d4c74f00e20c5c29f8e61175e1504221803b0e9a1e441d8842d09fa11fc05583ef04f234d43c2417780d60684495812100e21d4c0d48135005a06c40bb879103e905de09a802d0c3201c43a985c318960ec43c8877f0eaa13f44548a29038e09e418b81350ea6073c2a18227046a05dc0b78079015618fc132885708ee287c0c1840713fe0b1c14d8fc083631d243a981b10f3507d629f81c7888e071a0d8c2870caa192409081a10e9e18643aa88a9150622c443f88ab00d604cc4958071062e028439383e30e4206c429f85a90b9213940e782270d122e140fa833d1b8507d614d8c1b047a21020e7c1cf057d06c639086550c9214bc2188443010a00ec1b781f5036209920d4c74903420c5c3a981a9087e110c2368149017202ec047806d007600b413c816f07de40141d887270f3506a630c874903420484038875511522a0c29f83170ea616a40d48c4b07620fbc0ba877f04f20a3430b81c78e9a19920d4cb6502ea0e147cc41758e5e0fba035c317038e01ac1bb81a10352081410a803b024201c429f85a902ea0f1414083ef070a007c3a68ef70eaa3e6c45442158b7214fa102c08f152107ae77b8755115228a454188b110fe22ac6e18047136d06a600f81a10a5e24ac0908071014210c4223874d010a1a6c0d4406b838e1d243a9801f00d61e6a0a4c06510ae02d2035c02b03420c5c3a9806b09f207ac1b3869b029206a44ed8475097e3ba20f5c1a1078a13e43a9806b003e0684297892b024201c418b80a103d602d4102847508621d340424205805225cc25984bf0afd07ae27c875300d6007c29780a10e9a0214218847d014e150a042cef70eaa22ac45888a910fe2a0c5148b3f00920a6c50e8c1b072a011c1ce84d9000300040424049928e251423288e8808f20a414d8a1d18360e546358d2f073a136404280330092011c404884117320ccc10a8cae838f1d243a9801f034224ac090807102ea01ac0e381eb0862111c10280a50e9a3bdc3aa88b1115221fc5418b3f0a820f744a1420582660684221803b050210fc22384310ea601ac0e38135003e24ac0908071062e08141bb802d057e3b3c0b781771286215c77b80b70eaa11ac45888a90e6621fc54186cb143a2cfa102c1a1088e10c43a9806b038e04d4495812100e213e410285a90a8202ac32384b3097e15e2102c01f0e9a250c77b8755116222a443f8a8318362cfa0f5c06b038e07ac27c847d03df02ac2a141eb826a1d3c18b83770b4e00b40e782bf02de150c055897310ae310423d41cf814a150a0e3c1330352071c4ed853e838f0d9c0388317074a2cbc19e81f5040607fc3df86d51c0202bc7a841a986ce10fc221803b074a2cbc19e81ff1c0105d600f8174834f34144d541a18ea62e320bac7530e921e6a0b6c8cd11961edc45e87550ec63bd20a4c3a5067a09441f7412182420ba449541438b0a140c34f85390ebe22ec5418811162a093a090c07111e9035632884470899028e6398c7b014627f2067ccc102ea1672062c29d182d018e10281fd019e0314247802c80bb00d401b86c90241013607181a70c9e1cfc39e8e8b0e861d040b9805d01aa050c2b28149009a1b2c3078611088206747ba805782663a6c31e404d936e01341a0816d17162bfa026c037063a26dc32781b718a21dd44658f75002e04cc4298e4b00c63a7c31e8441179a013419f813d1c2a26d44a180dd00ad05b64a18141119a232c41081010ae1)))) (q (q (q (ReplayFast.packedGroup 6 0x173c03080b901e226c4659862d080e21e46d782a9054e03fa078c5cf002e0a140b780b112b60d6c57e88c10fae0a4c6e6892a81731d2c6bc89af004e00ac4d5801701e20a143a589ab135a18744d7801704fe21ec455875505b20b841788ea9017224ac4ad8183023a380c3398c7703bd03c64d6861d0b9e26c4659840710f236bc153907280c326bc2e788f50c32197c32889b1135a295413f887b112a22ac5988f9720b23b74218823f04e20f7c6fa880c805f263c001899f0a1202144da89ed0ea627943a589ab03422444607802f0c32197c32889b1135a2c5c34f82ab11563b743aa895b05b20b8449580cb075e301470b8ddd00763fcc78a8419186100be001802b0ea6303c4f6801700c23b0c683802f08f901864c78003133e142401589ed0ea627943a589ab181e005c0d0891100c2106465985f7113a1adc37789ad0d963ef44db8c510b9a03c44a1406193da1d4c607801713ca021408a811900ce018208cc027005605a4813889d17d608c46598e4b117218340f0406193da1d4c4f28c0f131e015c04281150006267c284802700561d2c4d5801703422444030852d12560b8444e86cb023205c437f89b1136e31443168a84823324ac6078017135a22e42e6828511261bbc043817712b504563a58037113a00a43788705162d000e01580570ea6303c4f6801713ca18dc0558003188e2fea001c9ed0ea627946078057005618dc0558085003e26dc4da874b034224444c785c70932045408c8b17050a1adc0a9806702d2211452b8cd300060dfa0a9c6b7050a1d2c4d589ad0c3a1d4c31b8027002e018449582e103ee1d5404387b70c52256a08cc027002e14ac030892b0052000c4a18007072a207c465853319b5045601580170a5a32cc68380670d6e11540fd86c281571d2c05585c7093a2e042018d068157005c71c8c47022a15da042c75313e5015e4c7875313ca303c02b831b061e24ac08c80ab0b2a267c28489ed010a26ac0d089110526256c16c8153105620f40ba87d5115227dc4d8878902ef26dc628851882eb009c015895b002e17342e789ad135e19445128171136232cc4fb8419037222ac24d894303b2205411482a082e3194400b816f0dda30dc2008ec31a0d054e14988170f6e1f5c7ff89f70b9a173c2f089b1135a26bc50286ed0496250a055c98f12b6160c0d08911136a02ac00f8aef136e22ec1c78b6f150614ca08cc753034224444c78c0f00ae0c3c49582930636256c16c858313ca3b7c2ce899f136a14241ad8aef07860a3c46087d70bc2332202bc5830ea6303c4f68017034224444c789e502e2015c76f859d005a267c4da84210976142423f86190cb2197c32889ab136226b42e688ad0d3e1d7c73788c105522d9a02bc11913da1d4c4f28c0f02e20684488898f050605d44d88057135a054c32c86371356267c055850902f205dc495417986f6263c4cf85090b9a26c41418753181e27b400b81a112221e2c4db8c510da214040788183128607741d18bc082ef26b42e6829305c228020a9c01709fe00e408e808680af26c4141802b002e19443a586b90642334c0a98cb3135624ac1138169046a060c20384190a4e0a4c1708057016e00ec03c8445058e11f440f84db09c221c43448af682eb04643a98c0f13da005c32f817502de02c20bac11913da1d4c607865f1b4626ac00b8175046a089c0aa80c3030627940b881a1122226b42e6861d0f2e26d40558177080e106429385eb00c202dc437892b1f4e01e483c4177935a26ac00b8d071c7210c422a8ab710f621c45378a331af104664f6875313ca303c0b880170a5204620bac65f050a079a0b8c06f01f62fc20b7c44504a905b631a8161041905761ad82b5145e01542f58407192d018618780b7023201847f9411d802e0c3c08e802d1c7210640a9819b1fe6194a0a9c1e3045a079208ec42109ea11fa05ccc4702d6022408e80b8829b0c3c5f841499d8e1dda090cbd317a9036e4478178819f00e401a808881931f4c3fc8192818f090c3e140b59952285c53c86490dee0f32042c659010902be01c86fb0a9d02ae01583ba814f0ee44408aae810b1dbc067406d82ba0d842cf405d9af21d7a001c0d3003e000c036857b1ef6160c2ca8d1703fa0e141d3805d068e144434386cb136a381c4db406d800604a40938b0300da2f7a001c741006e0b2c0948b0317be1274258848101a60d14064815103d23d4c3ff8347024e04742de85a90e96007c3a7874705ae0cec4db89ab1f42303c31e8065000611d422a8c850d96021454289b50c6a2d1447d40038c32000c3248b35037a3ee47c186cf168902164ef89d119ee130c3ba406d81a60cfc68b84911faa031c016406b93660b54488406598a623fc3f7893480932c3c63e88f6805319442da401180220d9c0d0874f0e9201ac495812100e20c5c3a682bb01b6250c14d83470466012422385430a7e127c03c861900521d5401d85c911522b0438583b114520f9c5dd8264809308cc77b8755115622f44d68763134e26244e0850318ad00a64a18e57152a05b42d483c318362782008c06b0e9206843a7852f125604840388317014201b400882bf009210c4223843f088601943a680af014e150401480ab0ffe171404240299dee1d4c3aa879b115622c42e2887f005102be77b84310eaa22ac458887f0052) (ReplayFast.packedGroup 6 0x1e6404e895b0d9613da04fc5131ee9027604289ad0e7e26ac2e68e8b0ee2263c289810b1ce6267c1b6801d0f32256c743835b1aba2bbc28c84b512860e141c98391118224ac09b86e30f921f5c18986c10fa60a641688ff307e21eba042c01d131e013c2898085133e39cc7b987430f3224444ad835b0f1a26dc6ae84b5070a0e3c365892b0626114427340858a26007400f8341136e1d0c4a1891104de232c3cc8ccb12b5013e0278799009e26c404e8085133d02762aa85130a920d044a1801f01ea2bca042c08509dd013e28983b30e86013c4d8878d136e027404f82571255027e3a1891112b60e3c14982db12ba09f434885e31969013e4ad87170eb6244439f89ab14362304439804f0f4102762898548809f1c5c4b685131356013c11d862511ea038c4d640858e861dc42c2855b0e2e25b4289875b12221cfc58b89ab022e18bc34f83bd1ba223d439b804d0ae5015e1a080570e8619fa041cccf0a3e072203bc4130bd501ae27482d302522aa2030c01f0dfe184430784450882149412c8276803b1cfc035801d00c213ba035c799003901860358061135501ae3a0801d0f1e26dc62883410e86042c026867e80c326c434f877118a216a44d7807711ea1d0c48887d910de21d452d88c30d7a3a243af401d8e7e0184628895b003a23d43c689b1135608ec745403f81e618fa00eccb5003a26b40db8061133e31443c6895b0b9a1d0c4d889110d3e186c50d835b1182230c134887311322a7c266815b131e21f428485ad01061f5c0648299086a180a00ec74300c231440b9892b01c626bc3c6801d0bf606dc4ad89b112221a4c1ad86c71182230c40b8821110e0b6c7168df7052601ac6c986750cf204fc2ed85dd04260b1c0b3803f0f4e1fc2035c9af00c231443c6801d133e15742b185cf196901864ad875b003e1e844db869d12860184495806b0cba07cc3a189110202207c4658e210282060c3658d011e8201da035c69d00d6250a030c69d12860184035c01f15e501863a0805782e6042a02ac4491749014e50b84470b7a11e2017c30903463c92001c75313ca332401789b1000606dc31c87530342244417a89e502c2014c02a8085136a1a7c45680290bde160c3134055805e26c400181b703421d4c4f2891105ea014c0b086390e6e17a434f8a2680a7229c4d8402f8ea627943a380030ea6068448889ed13ca303c3a589ab02c218d438b82f50142115c4da81a7115622c443888bd102a1ee40ae845d1a9600bc1b1851b0ec500be3e587c5101e1f040e0402985ea05b2001c753034224444c78c0f13ca27b447a80570e9626ac0018029135e173c029840708421064016806f005e256c17880550cbe02ac4cf85090e8e26d46bc8061143235fc49540618cbe1d2c4d58017061e02dc2a28ff3135a066c30e81e30eaa05546ed40559b5e26c2029c9ed0ea6279447a80570e9626ac01489af0006303c00b81a1122214b4037802d00a626c402a895b05e227dc45588bd2016289a02ac9ed0ea6279447a80570e9626ac6078017000614b4037802d00a626c43168029135e068448889e3010a26d46bc827f0ee621ec45589f705c224ac03080171a0e38e4218867316622e6c4d640538cbe13e423f40298ea627940148a26805f0c6c19b40298006263c4f6875313ca23d402b874b1356303c00b81a1122200a4296805500de00b4017806b013a26b4328847f09e213e425e84b11362370434f862d1286014c00381e5112a324a04ec74b1356005c3a985cd013e38e427a848b0c6e1314609899f0d1e13ac2848a690139027e2e685fb001a005c3a984551a0e304c32f86371cca36f44d8899f1b821a7c284809d8376348c5d0406b801a14b402a874b1356005c3a98183033a066c0cc89ad1256187414982e100a62c344ad809d08aa00ec683813310a607441f7834700d5027600b84f51b0e304a017c52d00de00b402a874b1356005c0bf8067091e10142fb8431087a26b42e3861d0b9a267c2848053005e060c55b887b10820a4c495819f007630140468138805f01544d589ad0c3a014c2e6875b002e078c017865f014a05ac4d88b170d3e0aac442887b0f0a1b2c55c405385b20c6c187895b10da24aa017c2d312560a4c1708d388053000c4c789ed0ea6279447a80570e9626ac0d08911181e278c2108419005a01bc0178029002e014c05b80b314960c3c09580f912b624ac4a1800710762bc2029c75b00a604ac09a80ad01f2256c7ef82f10c1226c44a18ea9000e099c5564053829a2fc47ae809f0636040c09285e506fd00a603780dd0e9626ac00b80a102fe00f404e8029135a18742e680b912560a4c170805320be035c5f8810306360d1c4ad8fff11562054420850b1321035e00b8135015a256c0f186090cbe26c2029c0b301de014a05cc30f1fe60b4a017c753181e279400189ed084200b403780dd0832101c4c788f50e9626ac00b81a1122200bc04e802901720c3c33e40b9836a0df401c80cf04c2121c292409d80de04c474d80d6805f060c09e819d033626b4495861d0b9a0a4c170802f0d561aa43e182df0e761f34411887f058e14d455b40618c6e01844cf402f830606740cd89ad12561874770829305c20272001c98f11ea02144da802b042227b43a989e50e9626ac6078017034224444f18003133e142401789af1af2)) (q (ReplayFast.packedGroup 6 0x2600e8035003e0ee4004804f004e00fc71482d9001a00dc7dc811500ba38340288f8280bb00dc08c4051803a38340f68755115621c40284035803e00dc01a404f803e00241dc8039017209740ca80cf003a007c00483b9007202e412c8e2905b207fc0f4800d006e3ee479387a51c1a0c0c08a8f8314aa027a01bc01d001200341dc801f006e013c3a78233011200e405c82591c5201744d940898772007c013803f1c520c1c15c8aaf014e047c625856f0075013e00e8009001a1d444da804f01121bec01d808d012e303a044c01d003e0ee4004800d0ea226d40278027007e38a46bc8037032a1e440938c4b00ce026c00188c1061e26fc4e488ff123621cc56a404f803a35e401b8b850e2e0ee400f80390dfa02e43c8819503d209640ff8067019e38a446088c300ea024429e82d90f6e221c09b89d1137e272448d896511c219ec027848112ea106420240378772007c37a8195024e31240678089004e00fc83b400987720b5c00481ab022a00dc37a80d70329019e6bc8100806f0074006800907720b5c08a82d105b2068c0f68755115621c47dc801f02320c0c0288f82806b0c0c08c4009803a0ee416882d905ae060c006801f006a05440cd83450012048c0ca86cb01b626ca01ac03507720b5c0d7850d006e046201ac01d001a0ee416882d7003e00e401a81cb06f2098412c8195067a0d141f282b901e60c9419d875101b2019c067801f13fa114c6b485a508ce14b202ec2d9060a026445588bd00ba26d204fcb85013222ac441867711f626ec5898916804f182c01380aa806f0ee400682d1060a143416b819b027207346ee811d0f7a312c04f8037011104e621b8be71461047628683b905a20c1416b81a305b200340ca811d1af2040446087b7022a04de3aa812b935618744d6411d938204744e54115803a26ca06dcb8501323bdc458887f0c0226b201bc4df0e65003600e800d112e0ee409582d704b22f24168874b006e04e4187848c806f003444b83b902560b5c5e48259041204545f380db006e0a4206dc01d0e9600341dc812b05ae225c12c80db007634444f240db801a1d2c55780db024b00744f2400d877204ac16b800d02a2096419c860a806f143408c400d803a0ee4095800d006d036e10782dd148d00de09282d0801b0ee41a2812b026e0034303812b026e03cc35f83b905a20b5c00f8039006a072c13082530356036401b80db0caa409206dc7330bf212e427d84630a8500de15b80da801b0ee416b800d027209840678194801b00741dc8345003e00341e38009006e048c22a874b147d04e60d786f5058a065427487bd007504de00e83b905a20de41878607181d009e3058209004e18fa095c12b012204c63a5812d803a1232095c01d0cd104a600f899f131208cc67e4009867a00241a2412587ca1e9208ec01d0d96277416882d705b231ba007c687001e1a1208cc01d0f4901ce10183b500e5045e00f899e822b053c11b410b84063674239841c803b1d0400e403f82a200fc5e441018ec224441ad895a803b1cf44da801d12f9011e0db862b064a14ec584400195420a6c000804681ff109c72680910b86091207cc443007503d614c87ae81e3058412040ef87523d2a071c3850a6e1c0422785310c1e060c30c8a2c81bb0e6c6f3400981e6002206bcc4b000502fe3a78232812722d43dd88a9145222ac414838705360d2c5c48c45065a060c04940b98d9200fe01f8344816f0c2c27340b398d6350c03d8a0a80c70a4c697400f840607f4031803b091633bc00740ad8b9a18ec30a40ab807e0cf2054cdb50005027e1dc86fb0a9a05ac091809e814b1bb4399409f8f7a37b416b409d91a602a2042c19107160b0a030c2fb0c56062c3aa8a2b1bdd016e39583ee80af0e3c10c404f86b6230440b8ed505de21cc56a85cd118a1eec30f85e700b62c1c204816302b61e9c405812d0f85002e0058856809b010407080c0803b1cfc3a18513009e0134326810b133e140c4d589ad0b9a39cc042875b162e198447a861913621a7c488801d07e624aa026c0851356144c3ad804d021626b458b899f1ce6140c02b892b0f1e02144d8861b0b9a1a7c027845712b61d7c6e88e6f1182230c2058411053a0a7c062887310fa22643d38859049a1fc427985c10e3e09b44314057933e144c7398743003b02144d8869f009e144c488801d00ae230450d86cc80af2444439881715aa23d4250878f01ee312c5918514803b140c04289b10c36173434f801d0f1e256c50d835b1cde374415588c1117609a414b8299081621ec44a887310221ebc545824d0ace02fc3e9404d80ae267c04289b113561a7c04e898f003a01844db8eb7028622ec47a8a831b3201344d74061935602144d8804f00c21d0c0be891111ea08ec36640619356144c02b8e73133e140c04289b10d3e013c4958061135e173c3a18c5b122101860718060813b0c340274057809e0c34042801f136e144c1a089b113561a7c00e80570992232c45e8743174102163a1804f010a144c32d849f0216267c281809d14922374739873f13563a2c38b879912b60d6c1778aef1842230446282970532217c40b87bb0a4610ac1ab840b02c2057c3d383e0813b196c24f89ad0e7e26ac745879912b60274321892a813b17342d98902810b240c0428513021639cc00e8e8b013e) (ReplayFast.packedGroup 6 0x22a4541852f12fa256c2d481130eee0e141c98391071e16dc49584c718f6053c2a9816d00d1044e29785a90dbe1b842db811302dd05c62ab875511ba186402d416f915228a41758c7b025905b6166896c82d704d405588f482d3035471b401d8122007202fc2fb00bd05965418a290c4634bc37341639dfe256c17d8ce281070584041415f87ae38141ea415d82c2325207ac29701e905564d789b10fee27da094c9ab0c6625b207dc0fb0252047e08f80d31df9052639c856a826b26dc4ad81df03ae24aa093c107024d047e06681011872047a080c1010d0904ce1cd86e503220522052cc8908e2319405240d9800e3a72005c65f01b21d2c01681350015023e099808e81fb140c25584148177367470e8685020e040407d853700763c145ed408b8d0a092c07d802c80b711340458540802f1afc09a836b00b5002e00b863d011e02ec01d800b01fa0bfa047c08f0c79030e7e381148017385400540b18186197c1448261010e1bdc0584153819a04a20a8c9370012253a0a7cfa919060b420a6c11f0245024e2188092828b31ec092410b9b720ed40d58069059d040e08581030075050e28787c68283106c4c2407980f2023c1638f0f15b504fe63f8002827b10e4425884f0f5606343da413b8a06348c6b741399c4e097c2134137852e0f02094c57f133d049e2bb899e824715ec4cf411f9c02267a08ec59b133d0336066899e81a7034c4cf411b8b32267a085c5bd133d041e24b899e820716e44cf41018932267a07dc491133d018e170806280a7014c63a40f7861616fa055c0ab024903ce32f81d28163194405840db87563a5a05bc673016d00be328802e81b319646d140bf861e02fa06bc189022903460ea811480573bd401540cf9962365a05fc09119c902f650a8910817316044cf40af828a041a023c7330502013a00ec01d008d019600e8064813f00740f64093803a28fa046c01d0925022600e8962810b007479e406f803a303a034c01d0649017600e87a280a300743cd404f803a1e7a022c01d0ea100ae00e89dc804f0074335401f803a1992007c01d13cd003600e89b3000601143a786ef00de0234044811500561bcc3c4800d003e003c1e48054803f007c1198a47149e00ec3c28a3b0b5202f402e8129015e2192007c6ef0de60f3c037808d008a01441b9801f0f1216842e18785148e38743438685001e0cd42458027005a04ec0348102808b0074377808d0112045402881b700561e2437983cf001a1c5c0fc89b5008a22ac3aa804f0c3a26aa027c02b1359011600e83cf03f224ac4d683cf003e267c45e8101102a1dc4336804f0ec616242c389ab12221aac6d88293008a1f1c4488084809f22f443883cf003e267c3b8866d068e0d6c616835f06ba17c4354861d008a1f1c4488085053a031402781650f0a36245278e571215021630e8755115228a4458887f10820214287818f176e2e4426b86e8811b0454028802b0f121bcc0068093011a00741e781f9136a26ac4d680a70c3a3c1a046c717001a1e24379802b00a2045404981b7079e007c4cf89ab013e22ac45488b5117a28a43dd89ad01720234355894303b224ac022834b05360b9c40783d3010a09ca05cc00d0f121bcc0158051022a024c00f899f1356027c45589ad0b9a253c49b829b1082140c36240af8f6e027a049c0930e9e0f3c055c01d091a03dc71b4093936a029c45589ab135a244430e82f10ea9022602886ef032a01cc625405d803e267c625804f040628ec1a38689017a1d8c240822f0ad10146377805100ba2ea400e86ef00ba014401586f30f12003404480930156109c46e89b3136a250c17e8ef716ad02ae00e83cf0156246c48e89071dee31545ab40ab803a0f3c04a90611182205c3db809b137e201c4a6409b9dee3fb204ac01d13ba253c4e0811b1201024e00687890056024c00e89b3136a250c47a89111dee012a049c789003e02fa044c01d079e21dc4d989ef0132250c049892a80bb01440378fb480a31bbc62587850bea29ac00e802b00de1bcc1e7800d0dde110c27184dd0cce1a243998225015d00ae03786ef003e00ac70e8d9d00ba291c6258f1b00a206542258e3a8057007403780950dde1a1c00f8089194a09640a8802b1d863224619864b035a026c7d040a792860ffc488409b989635ec3c24089803a1e24379800d159a359c680861913660f3c4da80891156205440989ab128623d40c389108113204c7f6406f803e1adc044806f0e4e11cc6808ca514c501be02e801d01122fac35b86b50d1e1e24379800d0dde026c4d9801f014e02442a18ec30d1a32940558e3718f601bc2e18d3f159203ec29640ab8886393416b40a7879e027c45588bd073e26d204fc9ab1256076c4d6409b801a1e24379868f011200744d989b5135626b446e808d0c3a0bf45aa408d9bc6250a044c6ef003e0174523872700a2022400e85c3152a14fc2a085591bf61124534885681131bbc5238a4f17550176001811480a3042c51e803a809f312c3c18bd0807f322c0014035803a3c3449a80d112c9003608a8003022a1bbc3588685001a04c401a8eaa804f291c70e82030076312c0134037803a156201ac655003e1e4401a84b109b63b0c2008d090bf21d3444740358e660944112828b002e11f423f84430801009e24a84e310ae151a006c6b10df1))) (q (q (ReplayFast.packedGroup 6 0x90439a8d290c622b1450380410b5e353c5424013922201142898013004235e4015809f007e0122015c6a90d5617ec3aa88ab115222d43db88bd102a20b40038a830f7619143e587c50f86203c3f587e300560d6c10e86230c520e141c88a07098e16bc54284d30086239c1ec812f0142342c03480c1029e15b428488f08087058458d82ad009a1ce42b6402b8d561aa43aa88ab117a19143e388470f96203c3fd88a914522a0c45887b9102a21c4475800500c603a2010c01500262444022851313b200ac4808ce712ce1d5404a88ab116222d41938871102a20b43dc87bb0042010c00a89671bbe01dc2ff4021804212b425784a50bd6372c39a85d30ba2043c2b587e500821eba03bc01512ce2404015868f04221a646ef826b0302274c1c2818319561bb430b8dc70109010e3aa88a91506188c45a87bb115620b440a887100ee022c1ac8db116360ab42f5804301c2039439c829702920f542b383f5072216bc504408b8c4632043e18d510c261aba03bc0d501a5004e48885fb008a144c1e780770eaa004c45888a90f722a0c51480cf011623d4074c6ab0eaa22ac45e86450d521f2c40782750f8e211c3fd87c50d2a22a45148a8311621ee440a887102c200140df859f0c6206143ae8a070a1e16bc7424077802a00ac04f8049007e35e2009c2c1079e24442fd80450a261d5445588b1115221c445e88150f722a0c06786450d561aa43e587c70ff6203c42388f5000b05841208275037e065c00281370ba6004c03b40d581d603b415a40d390ce1642017c71700a1006e017801a80bb140c02e4045802a0112067c0151369033600a8050810723746bb89428037020c00d81a3019e0eb415840c9825a03cc09240bb8dda02ea04dc363078603ac16a408f819a2fac08f408b80c603c447340838512192c574406b805204b200ec12d028a27f4048830b00d632ea00ac01d0f2e045400e878b002a26da014c0111c6d008e339814e802b1d143a48083002a00743a3802305e6049471b809113fa023c69880f8804700540418943003a35dc0014015936226ac3a48083014200540618e7f13ee22ac4548a83145224ac4a18003073a0e5450e852f000100564d889ab010600740648083011627dc4548a83115620543168327014200741e7875b125623d401189110526058400a86d7154e29fc35082228047026c00e401593ee22a45418deb145222c43dc8899115621c4316801d079e1d6c149863102c200a43e7859f01d220bc1b2821b05ca008c0e2871f1922118400a408b803a020c04580c98136030a045c08b125501e6081807881170074041808b013700443a38e368117020c00189f7115228a454189110c620a4c458887f115618b4297874712fa38dc2a980d5135a173442a88411ae218ec1fd813c81071d1c0964079824e048c069803a805b3e4447a401d8e8a045400e87490e8e02f4016812512b602ac6da8ef701061d52016c749017a007448881170e8e00b4006812d024a38dc495829312fa140c4d589b113ee22ac4548841145217344d6844700f2150a02ec4ab1b022102016c01d022e1d1c016850312f900b63a4891112560a4c4ad802d170a2104455808a805b1d2405e801d1222045c4958293005a1d1c092812d1c6e035400e89af0e9224444bf88ef0b9e2c4c3c48140805b140c4d5878902a9007608a8749005a017400e87471c6e049464587450156256c04d8083915621c44be8911135623d404189ac805b1d14016805d003a1d1c3a480c881f724ac173895a819304544db80c91c6e0494495895b19162b4c46687b701150326061866d0e2e16ac4ad897d135624ac488898f0a060a4c064808b191638da064c38f115622a442085cd02c9024e3db8206811704ac7ff402d8e8a045402e801d011600b43a38943025a049405582f301260512016c6b3023e00b408d80fa805b141c781833f06860edc0fe803b005a041c08e81528117007402e87471c6e04944db852f191624ac4ad82e7071e022c4a1829b135626b430e8fff02660324454408b925626dc1c7801d0e8e38dc02e8125191626dc4d5892b135a022c30e8b5081171acc3bb87790d9616a40808e1d029a047404540c9950628a4062c39d1aad00763a28115003a26da05fc113012704e4081401d92b626ac00e874712fa155c6fe80c511ea237404980ab1255024e7ff812501aa04a200ec95b003a26bc4548a83176a26b44548a8315a61d1c4958159000500763a380930b5e16ac2d8895b135e25f44d5898f0a0602fc4d681df0c3a04d40eb80c5115622c44548b9310fe2a0c7cb8d8b0c42060c0a3838501920b5c3a4801c818b26ac4d6861d12b637f40b540bf812616ac4c789ab0e8e25f44d7895b0b5201740628169125602fc4548a83169e1d2408540bf8aae37f405f88dc82d30e3c1738777119a1edc0b840c5935616ac4c7895b0b6216bc37087b50fa6213c0ac80c5125502fe05f88f482b304b463f8e36818b17ec4c7897d018a155c6fe88dd02d223d2062c5030b9e22ac4598841018a102c24183fd0aa610ea089ce270122060c64385468217042c0968c7f02b1042e63d85410216025c69240938b521d1c4ad89af1356000c2978113135a1874049839307221d242db80bd09aa3e1c3aa40938c3a024c472411380061d1c4be89af0b5201743a480bd02e2) (ReplayFast.packedGroup 6 0x37c001401b827e005e0678017000e0f3c012820b003624444d689b101a224ac47a8ed111ba27ec149804b00da3bbc45588b11152026c45e887f14520b1c03e807b10662c9c5db85d70f5e1f1c352875f09523c2200dc017004a082c01985df000e06dc00a8117122226b44d880d1125623744fd801b052622ac45888a90956026c45e881510fe28a435387cb0f8e1f143fa802d02ce0b243d7402d831e2edc163807d0d01009600b8025005a00cc3a58a74804b005400b806f002e00dc00583190be9005e0678017000e0f3c0178065002a1dc408b8911135a26c4068892b11ea3b44268801b00da0a4c777804b115622c4454809b095622643dc887f14521f2c01282c7106a213c0888833074201fc302803117a6092421c845f0e3900be00a8003075e32ea00bc0cf002a244400b80c30066001c4d689b101a224ac149809b022e006c4fd88ab117a1a9c01288490f8e21742ef874b12fa154c2c280fd00b2017200bc01500060ebc18d8c72802b0334003c1150006001c08a400b887e110c339854a800f2444005800705ee2372005c007017a030c16c80a2800f0454001800b000e109402d8e368017033c4d680150016001c006805b135e1754495895b000e2444149811706b604ec4be4015800e002c488800d022e015400a801700920134020803d0baa017c01785030e96011200bc015000e003400480a711561d544d6862b11e9005602a874b0155002e3c88007822a0154003805b024a38dc06f812c800f04544db8015000e0bcc02d897d135a2444067894312b623d41ad805f00ae18ac1e188ab116222a4495858d0b0a22f443f8a831ede188425189af13c6023c2838043001500564db800705e6016c38b897d135a244447a862b0eaa22c445487b910fe2a0c51489ad11ea18ac06783cf024a155c2a9808312563b4406e863100da02043e781570385001e08a89b7000e004a005c50700f200ec02783b7067d001e02d812500b6001c4be83270512015432b8015119a1edc3aa855701ae04b40058083074a021a00ac00700b6011c0ef80550eee0e14005c97d064e0a2432b85571c6e04b4041831b010e02c400b8039002a13e4005404780aa195c358897d064e0a242ab8e37025a020c04380b11a59001e02d89ad1222033c4a1800711561d5406b8047019224aa02bc18b00ad016e3a5805580660452023c007103e03642fe8e2e802b00540234053802a1032004c0150011014600a8088809f00545ff404d802a274a024c01512cd011600a8988808300544e5403d802a2402019c9ab000a26b400a89b50c3a00f448880450a2600cc4d8403d802a00f4006861d122201142898755115626d413f89ae807b00540288005135a00f44db8911002a26d438b80410c3a1d54455881506c6256c1e1802b02c20352020c61d0eaa22ac45e85cd10e2009c4548a83116221fc3db80ad12b60e4c1f5403d819e010448889b7008a18743aa88b110fe22a45418d4511560a8c00385cd10e222f40138a29102a144c13f8943135e000c024809b108202b43e587c3020a18c44048efd125607c404183a3009a23d4184807308b600f401d404d82c2052c66782c907ee1e9a024c61d0eaa22ac00389430b9a21c445e802711522a0c458887f0f720a4c495804906c619141e1808f0b06141c03c4049852624ac003894307463514151861d079e1c5c05687c70f96041407a880f1dfa0fc413a86c100ea143416b815d11e9010e08181070171010600289ac807b015420383d113fd00ce2e68755115622f422e88710d3e22b41558a9f0ec20fe40ad80ed02863e2a015c61d0eaa22a454188b110fe382c45582a30b9a21c445e8027116a1eec015810907260cac3d6815e805718742e6863b1c1602b4019835f101e039c1e140278d561d8410f85e8804318743aa88a9150622c443f88ab00420d5436d4021917a0d4c30e85cd0c760a8c30a8c631b2100164d580051222045c3b885fb008a144c01087170c5a27dc45588b1115221c445e8815113228a40678f4d0d3e006c35386450ec209fc3e387c3068e211c4ad8ba1135e03bc1d486ff1766009c0db8da1005624aa013c8f502c22c4c6488b9f1a52101c22b82c9007a30c401388dd0c22103c05b85f3035900fe00a8118805f00540174021804226c400286f5000610bc01b8db902190086002803f013e012437a8020807f033c0028755115622f44d8800d0f22019a017c8ab115221045ac829302a100160028015005d00ae149802b02421c6a015c7cb11222f8c5ea84cf0dd5006e35285871665004e00a804e800b00540278013000a26c43258003016a00dc02d8db90205004e4d589b105e601140028911019e006c0d285130eaa2ccc4558871117a11743b0801306c6163a00dc68f1af202ec4a140139a9623d2002c9ab136e00143aa86330c32000c029896c800b005402780cf122200144d88013000602d409440138512006c32588ab117a117432288a914522a0c0228513000602d4009875f0ec22e842c38347125609fc3e2829300c618c44d78a0701c61bb435d86c1098e103c5ee40138d1e02946bc4005935626dc48880450026033c0d28004804332a400140058bf6144c47a8b330b121d5445588710b0e22f422e87c7108e1f2c40787fb0f861f1450c88a914522a0c45887b9105a20540b08b13000a)) (q (ReplayFast.packedGroup 4 0x26c44ad83491355003e007801b800e38da007c0050016000408b80710e9e1d340078755115622f40128550802f03fc002400b8016033a00ac003077e0012005c00b0002003400a812b0eaa22ac45e8484802b1e44000c00100171d340024001800626ac00580cf00560e340038001139a262c4a889691272173430e834b053604ec3aa88ab115222d41958871117a20a46b88a290f76009c57e832d065e02bc6274001935a002c067802b002e0e34003852f0c3a1d5445588b1115221fc5418a291a8a0004017801b002a248a00bc38d128e24ec490861d002e1d542908061115622c4454832b10fe2a0c6a680ac80370e5414d8a831452306c6978aa1003500be492859305360312015c00500160086003806a80370e742db401586961d545ab88ab115222d4195858b117a2a0c3dd835319962d3c26580c707a5002e067800700163bdc04c89ad135626dc00288b110fe250c01080bf0259002e00380ab136e26ac0038943135a036c010810312fa14fc0058dba800300540108d03125a2cac14d83951c5e000425580b2802f014c4a38951128a1c5c01540078e9e0016003803f000a045200ac3991b21001600b801b002a030c0988004805b1d7c012c58512f9006e00b80150186001400d8eaa802b005c05480148037005c00d80c3000a) (q (ReplayFast.packedGroup 3 0xbec47640198002002c07d800b000e02aa005c0050e9a002c00a803680170014000800b002a003c6218a9300320b643c88003012e141472b8023003e392a00ac005000e0054014400b80160014038801a802b00140078a930122000a008c95505f623ba007c0130006003c0108004801f00143a7801c8003001c71b800f000200fa007c005001e0044005801700050046008808c801f0334000c001016a000a000c0010017001c0964001819e002c01f80011c6e1d2c0074001800a000400a8010801f003c0058001013222ac45e80250036001408b8011180a005c003802d0d1e35e40658a3701ee172c02840259286) (ReplayFast.packedGroup 2 0x115000e04b400a803f000a1d340678003000a00041e288128003002c00680150002002408b80071af200b404988c0801700540094001802200dc000800b002200d404e82d9001e000c0028e571c9a385c7898ba705a10046005800f000200644f780070022154c0b1801712a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2454031 : (runProg 6 (evenMask 217) (s2454031,get4 s2454031 0) p2454031).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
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
  intro h44 h48 h58 h59 h61 h112 h122 h128
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have good : Claims4 f s2454031 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3517,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1043,(R u65 Z1673 65),(R Z2616 u59 59)⟩,⟨⟨Z490,Z3801,Z490,Z490⟩,Z1198,Z1852,Z2736⟩,⟨⟨(R u70 Z679 70),Z4046,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1400,(R u57 Z2067 57),Z2844⟩,⟨⟨(R Z897 u66 66),Z4117,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1530,(R (R Z2328 u105 105) u125 125),(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3575,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1076 6),Z1730,Z2651⟩,⟨⟨Z527,Z3837,Z527,Z527⟩,(R u57 Z1235 57),(R Z1904 u69 69),Z2765⟩,⟨⟨(R u71 Z726 71),Z4063,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1423,Z2135,(R u128 Z2890 128)⟩,⟨⟨Z931,Z4133,Z931,Z931⟩,Z1558,(R Z2376 u112 112),(R u128 (R Z3314 u112 112) 128)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3620,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1118 7),Z1775,Z2675⟩,⟨⟨(R Z601 u5 5),Z3876,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1322,(R u70 Z1950 70),Z2792⟩,⟨⟨(R u1 Z798 1),Z4080,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1478 u125 125),(R (R (R Z2219 u105 105) u108 108) u123 123),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z975,Z4151,Z975,Z975⟩,Z1579,Z2424,Z3352⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3733,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u71 Z1155 71),Z1812,Z2693⟩,⟨⟨(R u6 Z638 6),Z4029,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1379,(R u71 Z1994 71),Z2821⟩,⟨⟨Z860,Z4097,Z860,Z860⟩,Z1499,Z2283,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z1000,Z4167,Z1000,Z1000⟩,Z1621,Z2545,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3524,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1053 u69 69),Z1696,Z2627⟩,⟨⟨Z503,Z3810,Z503,Z503⟩,Z1207,Z1880,(R Z2750 u125 125)⟩,⟨⟨(R u7 Z694 7),Z4050,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1406,(R u57 Z2076 57),Z2849⟩,⟨⟨Z905,Z4121,Z905,Z905⟩,Z1538,Z2339,(R u128 Z3292 128)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3591,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1091 70),(R Z1742 u66 66),Z2655⟩,⟨⟨Z556,Z3858,Z556,Z556⟩,Z1271,(R u6 Z1920 6),Z2770⟩,⟨⟨(R u71 Z732 71),Z4068,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1429,(R u122 Z2162 122),(R u128 Z2899 128)⟩,⟨⟨Z939,Z4139,Z939,Z939⟩,Z1564,Z2382,Z3318⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3641,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1126 7),Z1783,Z2679⟩,⟨⟨Z612,Z3881,Z612,Z612⟩,(R Z1347 u59 59),(R u7 Z1962 7),Z2805⟩,⟨⟨(R u1 Z811 1),Z4085,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1482,(R u44 Z2225 44),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z979,Z4155,Z979,Z979⟩,Z1584,(R Z2432 u112 112),Z3376⟩⟩,⟨⟨⟨Z453,Z3756,Z453,Z453⟩,Z1172,Z1831,Z2698⟩,⟨⟨(R u6 Z650 6),Z4034,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1384,(R u71 Z2002 71),Z2830⟩,⟨⟨Z872,Z4101,Z872,Z872⟩,Z1509,(R Z2300 u61 61),(R u128 (R u122 Z3195 122) 128)⟩,⟨Z1004,(R u128 Z1629 128),(R Z2563 u58 58),Z3469⟩⟩⟩,⟨⟨⟨⟨Z141,Z3555,Z141,Z141⟩,Z1057,Z1710,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z510,Z3824,Z510,Z510⟩,(R Z1214 u72 72),Z1886,Z2754⟩,⟨⟨(R u7 Z703 7),(R (R Z4055 u48 48) u112 112),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1410,(R u57 Z2083 57),Z2855⟩,⟨⟨Z916,Z4125,Z916,Z916⟩,Z1543,(R Z2355 u48 48),(R u128 Z3299 128)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3602,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1099 70),Z1746,Z2660⟩,⟨⟨Z574,Z3862,Z574,Z574⟩,(R Z1293 u58 58),(R u70 Z1935 70),Z2780⟩,⟨⟨Z766,Z4072,Z766,Z766⟩,(R Z1453 u61 61),(R u44 Z2175 44),(R u128 Z2905 128)⟩,⟨⟨(R Z948 u67 67),(R (R Z4143 u48 48) u112 112),(R Z948 u67 67),(R Z948 u67 67)⟩,Z1569,Z2398,Z3323⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3661,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1139 71),(R Z1794 u67 67),Z2683⟩,⟨⟨Z619,Z3886,Z619,Z619⟩,(R (R Z1371 u89 89) u123 123),(R u7 Z1971 7),Z2811⟩,⟨⟨(R u65 Z830 65),Z4089,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1488,(R u44 Z2233 44),(R u122 Z2998 122)⟩,⟨⟨Z984,Z4159,Z984,Z984⟩,Z1589,(R u57 Z2496 57),Z3384⟩⟩,⟨⟨⟨Z463,Z3776,Z463,Z463⟩,(R Z1184 u8 8),Z1838,Z2707⟩,⟨⟨(R u70 Z664 70),Z4038,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1388,Z2011,Z2835⟩,⟨⟨Z880,Z4108,Z880,Z880⟩,Z1513,Z2306,Z3211⟩,⟨(R Z1028 u5 5),Z1640,Z2579,Z3488⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3568,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u6 Z1069 6),Z1721,Z2647⟩,⟨⟨(R Z521 u67 67),Z3829,(R Z521 u67 67),(R Z521 u67 67)⟩,(R u57 Z1226 57),Z1895,Z2760⟩,⟨⟨(R u71 Z717 71),Z4059,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1415,Z2126,(R Z2880 u64 64)⟩,⟨⟨Z925,Z4129,Z925,Z925⟩,Z1550,Z2363,(R u128 Z3308 128)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3614,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1105,(R Z1768 u3 3),Z2665⟩,⟨⟨(R Z578 u108 108),Z3868,(R Z578 u108 108),(R Z578 u108 108)⟩,(R u122 Z1308 122),(R u70 Z1944 70),Z2785⟩,⟨⟨(R (R Z789 u72 72) u112 112),Z4076,(R (R Z789 u72 72) u112 112),(R (R Z789 u72 72) u112 112)⟩,Z1462,Z2185,(R u57 Z2928 57)⟩,⟨⟨Z952,Z4147,Z952,Z952⟩,Z1573,Z2419,Z3335⟩⟩,⟨⟨⟨Z431,Z3691,Z431,Z431⟩,(R u71 Z1148 71),Z1800,Z2689⟩,⟨⟨(R Z628 u69 69),Z4019,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1375,(R u7 Z1978 7),Z2815⟩,⟨⟨Z849,Z4093,Z849,Z849⟩,Z1493,(R u44 Z2243 44),(R u128 (R u122 Z3091 122) 128)⟩,⟨⟨Z991,Z4163,Z991,Z991⟩,(R Z1613 u64 64),(R u57 Z2503 57),Z3390⟩⟩,⟨⟨⟨Z474,Z3784,Z474,Z474⟩,Z1191,Z1848,(R Z2724 u61 61)⟩,⟨⟨(R u70 Z673 70),Z4042,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1392,Z2049,Z2839⟩,⟨⟨(R Z892 u66 66),Z4113,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1519,(R Z2324 u105 105),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z1035,(R u1 Z1653 1),(R Z2590 u113 113),Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3519,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1045,(R u65 Z1679 65),(R Z2618 u59 59)⟩,⟨⟨Z493,Z3803,Z493,Z493⟩,Z1200,Z1869,Z2742⟩,⟨⟨Z682,Z4047,Z682,Z682⟩,Z1402,(R u57 Z2070 57),Z2845⟩,⟨⟨Z898,Z4118,Z898,Z898⟩,Z1533,Z2329,(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3579,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1077 6),Z1731,Z2652⟩,⟨⟨(R u44 Z543 44),Z3839,(R u44 Z543 44),(R u44 Z543 44)⟩,Z1237,(R u6 Z1912 6),Z2766⟩,⟨⟨(R u71 Z727 71),Z4064,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1426,(R Z2142 u58 58),(R u128 Z2893 128)⟩,⟨⟨Z933,Z4134,Z933,Z933⟩,Z1561,(R Z2378 u112 112),(R u128 (R Z3315 u112 112) 128)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3629,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1120 7),Z1777,Z2676⟩,⟨⟨(R Z602 u5 5),Z3877,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1344 u59 59),(R u70 Z1951 70),Z2800⟩,⟨⟨(R u1 Z802 1),(R (R Z4082 u48 48) u112 112),(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R Z1479 u89 89) u125 125),(R (R (R Z2220 u105 105) u108 108) u123 123),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z976,Z4152,Z976,Z976⟩,Z1581,Z2425,Z3372⟩⟩,⟨⟨⟨Z448,Z3735,Z448,Z448⟩,(R u71 Z1156 71),Z1826,Z2694⟩,⟨⟨(R u6 Z642 6),Z4030,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1380,(R u71 Z1997 71),Z2823⟩,⟨⟨Z863,Z4098,Z863,Z863⟩,Z1500,Z2287,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z1001,(R u128 Z1623 128),Z2548,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3545,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1054 u69 69),Z1701,Z2630⟩,⟨⟨Z504,Z3816,Z504,Z504⟩,(R Z1210 u72 72),Z1881,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u7 Z695 7),Z4051,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1407,(R u57 Z2078 57),Z2850⟩,⟨⟨Z907,Z4122,Z907,Z907⟩,Z1539,Z2346,(R u128 Z3294 128)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3593,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1093 70),(R Z1743 u66 66),Z2656⟩,⟨⟨Z558,Z3859,Z558,Z558⟩,Z1274,(R u6 Z1923 6),Z2771⟩,⟨⟨Z739,(R (R Z4069 u48 48) u112 112),Z739,Z739⟩,Z1439,(R u122 Z2163 122),(R u128 Z2900 128)⟩,⟨⟨Z942,(R (R Z4140 u48 48) u112 112),Z942,Z942⟩,Z1565,Z2394,Z3319⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3644,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1127 7),Z1784,Z2680⟩,⟨⟨Z613,Z3882,Z613,Z613⟩,Z1354,(R u7 Z1965 7),Z2806⟩,⟨⟨Z814,Z4086,Z814,Z814⟩,Z1485,(R u44 Z2226 44),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z981,Z4156,Z981,Z981⟩,Z1585,(R Z2433 u112 112),Z3378⟩⟩,⟨⟨⟨Z454,Z3757,Z454,Z454⟩,Z1174,Z1832,Z2699⟩,⟨⟨(R u6 Z651 6),Z4035,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1385,(R u71 Z2003 71),Z2832⟩,⟨⟨Z873,Z4102,Z873,Z873⟩,Z1510,(R Z2301 u61 61),(R u128 (R u122 Z3196 122) 128)⟩,⟨Z1022,(R u128 Z1631 128),(R Z2565 u58 58),Z3470⟩⟩⟩,⟨⟨⟨⟨Z161,Z3563,Z161,Z161⟩,(R u6 Z1063 6),(R Z1715 u2 2),(R Z2643 u113 113)⟩,⟨⟨Z513,Z3826,Z513,Z513⟩,(R u57 Z1220 57),Z1889,Z2755⟩,⟨⟨(R u7 Z704 7),Z4056,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1411,Z2117,Z2856⟩,⟨⟨(R Z919 u3 3),Z4126,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1544,Z2360,(R u128 Z3301 128)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3610,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1100 70),Z1754,Z2661⟩,⟨⟨(R Z575 u108 108),Z3863,(R Z575 u108 108),(R Z575 u108 108)⟩,(R Z1294 u58 58),(R u70 Z1938 70),Z2781⟩,⟨⟨Z771,Z4073,Z771,Z771⟩,(R Z1454 u61 61),(R u44 Z2177 44),Z2908⟩,⟨⟨(R Z949 u67 67),(R (R Z4144 u48 48) u112 112),(R Z949 u67 67),(R Z949 u67 67)⟩,Z1570,Z2399,Z3325⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3663,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1142 71),(R Z1795 u67 67),Z2684⟩,⟨⟨Z622,Z4015,Z622,Z622⟩,(R (R Z1372 u89 89) u123 123),(R u7 Z1974 7),Z2812⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4090,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1490,(R u44 Z2237 44),Z3052⟩,⟨⟨Z986,Z4160,Z986,Z986⟩,(R Z1609 u64 64),(R u57 Z2497 57),Z3385⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3778,(R Z468 u66 66),(R Z468 u66 66)⟩,(R Z1186 u8 8),Z1841,Z2713⟩,⟨⟨(R u70 Z667 70),Z4039,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1389,(R (R Z2033 u8 8) u48 48),Z2836⟩,⟨⟨Z882,Z4109,Z882,Z882⟩,Z1516,Z2311,Z3231⟩,⟨Z1031,(R u1 Z1644 1),(R u122 Z2581 122),Z3491⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3570,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u6 Z1071 6),Z1722,Z2648⟩,⟨⟨(R Z522 u67 67),Z3830,(R Z522 u67 67),(R Z522 u67 67)⟩,(R u57 Z1229 57),(R Z1900 u69 69),Z2761⟩,⟨⟨(R u71 Z720 71),Z4060,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1418,(R u44 Z2128 44),(R Z2881 u64 64)⟩,⟨⟨Z926,Z4130,Z926,Z926⟩,Z1552,Z2365,(R u128 (R Z3311 u112 112) 128)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3615,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1110,(R Z1771 u3 3),Z2666⟩,⟨⟨(R Z579 u108 108),Z3873,(R Z579 u108 108),(R Z579 u108 108)⟩,(R u122 Z1314 122),(R u70 Z1946 70),Z2787⟩,⟨⟨(R (R Z790 u72 72) u112 112),Z4077,(R (R Z790 u72 72) u112 112),(R (R Z790 u72 72) u112 112)⟩,Z1468,Z2188,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z953,Z4148,Z953,Z953⟩,Z1575,Z2420,Z3339⟩⟩,⟨⟨⟨Z433,Z3707,Z433,Z433⟩,(R u71 Z1150 71),(R u44 Z1801 44),Z2690⟩,⟨⟨(R Z630 u69 69),Z4021,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1376,(R u71 Z1988 71),Z2817⟩,⟨⟨Z854,(R (R Z4094 u48 48) u112 112),Z854,Z854⟩,Z1494,Z2276,Z3158⟩,⟨⟨Z992,Z4164,Z992,Z992⟩,(R u128 Z1617 128),(R u57 Z2505 57),Z3412⟩⟩,⟨⟨⟨Z477,Z3786,Z477,Z477⟩,Z1193,(R Z1849 u108 108),(R Z2725 u61 61)⟩,⟨⟨(R u70 Z674 70),Z4043,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1393,(R (R Z2059 u72 72) u112 112),Z2840⟩,⟨⟨(R Z894 u66 66),Z4114,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1522,(R (R Z2325 u105 105) u125 125),(R (R Z3235 u61 61) u64 64)⟩,⟨Z1037,(R u1 Z1655 1),Z2594,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3521,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1048,(R (R Z1687 u105 105) u113 113),(R Z2619 u59 59)⟩,⟨⟨(R Z496 u3 3),Z3805,(R Z496 u3 3),(R Z496 u3 3)⟩,Z1202,(R Z1874 u5 5),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z686,Z4048,Z686,Z686⟩,Z1403,(R u57 Z2072 57),Z2846⟩,⟨⟨Z900,Z4119,Z900,Z900⟩,Z1534,Z2335,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3582,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u70 Z1086 70),Z1733,Z2653⟩,⟨⟨Z554,Z3841,Z554,Z554⟩,Z1269,(R u6 Z1915 6),Z2767⟩,⟨⟨(R u71 Z729 71),Z4066,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1427,(R u122 Z2160 122),(R u128 Z2894 128)⟩,⟨⟨Z935,Z4137,Z935,Z935⟩,Z1562,(R Z2379 u112 112),(R u128 (R Z3316 u112 112) 128)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3633,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1122 7),Z1778,Z2677⟩,⟨⟨Z609,Z3879,Z609,Z609⟩,(R Z1345 u59 59),Z1952,Z2801⟩,⟨⟨(R u1 Z804 1),Z4083,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2221 u108 108) u123 123),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z977,Z4153,Z977,Z977⟩,Z1582,Z2427,Z3373⟩⟩,⟨⟨⟨Z450,Z3737,Z450,Z450⟩,Z1158,Z1828,Z2695⟩,⟨⟨(R u6 Z644 6),Z4032,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1381,(R u71 Z1999 71),Z2824⟩,⟨⟨(R Z866 u2 2),Z4099,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1505,(R Z2297 u61 61),(R (R Z3183 u58 58) u61 61)⟩,⟨Z1002,(R u128 Z1626 128),Z2560,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3546,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1055 u69 69),Z1705,Z2639⟩,⟨⟨Z506,Z3817,Z506,Z506⟩,(R Z1212 u72 72),Z1883,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u7 Z700 7),Z4052,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1408,(R u57 Z2080 57),Z2853⟩,⟨⟨Z911,Z4123,Z911,Z911⟩,Z1540,Z2348,(R u128 Z3295 128)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3596,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1095 70),(R Z1744 u66 66),Z2658⟩,⟨⟨Z559,Z3860,Z559,Z559⟩,(R Z1291 u58 58),(R u6 Z1924 6),Z2776⟩,⟨⟨Z751,Z4070,Z751,Z751⟩,(R Z1450 u61 61),(R (R Z2165 u105 105) u108 108),(R u128 Z2902 128)⟩,⟨⟨(R Z945 u67 67),(R (R Z4141 u48 48) u112 112),(R Z945 u67 67),(R Z945 u67 67)⟩,Z1566,Z2395,Z3320⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3645,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1129 7),Z1786,Z2681⟩,⟨⟨Z616,Z3883,Z616,Z616⟩,Z1365,(R u7 Z1967 7),Z2807⟩,⟨⟨(R u65 Z821 65),Z4087,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1486,(R u44 Z2227 44),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z982,Z4157,Z982,Z982⟩,Z1586,(R u57 Z2490 57),Z3380⟩⟩,⟨⟨⟨Z459,Z3763,Z459,Z459⟩,Z1178,Z1835,Z2700⟩,⟨⟨(R u6 Z653 6),Z4036,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1386,(R u71 Z2004 71),Z2833⟩,⟨⟨Z875,(R (R Z4105 u48 48) u112 112),Z875,Z875⟩,Z1511,(R Z2302 u61 61),(R u128 (R u122 Z3197 122) 128)⟩,⟨(R Z1025 u5 5),(R u128 Z1633 128),(R Z2566 u58 58),Z3472⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3564,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u6 Z1065 6),(R Z1716 u2 2),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z516,Z3827,Z516,Z516⟩,(R u57 Z1223 57),Z1890,Z2758⟩,⟨⟨(R u7 Z706 7),Z4057,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1412,(R u44 Z2119 44),Z2857⟩,⟨⟨(R Z921 u3 3),Z4127,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1547,Z2361,(R u128 Z3303 128)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3611,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1102 70),Z1760,Z2662⟩,⟨⟨(R Z576 u108 108),Z3864,(R Z576 u108 108),(R Z576 u108 108)⟩,(R Z1295 u58 58),(R u70 Z1940 70),Z2782⟩,⟨⟨Z777,Z4074,Z777,Z777⟩,Z1456,(R u44 Z2179 44),(R u57 Z2926 57)⟩,⟨⟨(R Z950 u67 67),(R (R Z4145 u48 48) u112 112),(R Z950 u67 67),(R Z950 u67 67)⟩,Z1571,Z2401,Z3328⟩⟩,⟨⟨⟨Z421,Z3668,Z421,Z421⟩,(R u71 Z1144 71),(R Z1798 u67 67),Z2685⟩,⟨⟨Z625,Z4016,Z625,Z625⟩,(R Z1373 u123 123),(R u7 Z1976 7),Z2813⟩,⟨⟨Z845,Z4091,Z845,Z845⟩,Z1491,(R u44 Z2238 44),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z987,Z4161,Z987,Z987⟩,(R Z1610 u64 64),(R u57 Z2499 57),Z3386⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3780,(R Z472 u66 66),(R Z472 u66 66)⟩,(R Z1187 u8 8),(R Z1846 u108 108),(R Z2721 u61 61)⟩,⟨⟨(R u70 Z668 70),(R (R Z4040 u48 48) u112 112),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1390,Z2038,Z2837⟩,⟨⟨Z884,Z4110,Z884,Z884⟩,Z1517,Z2317,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z1032,(R u1 Z1647 1),(R u122 Z2582 122),Z3495⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3572,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u6 Z1073 6),Z1724,Z2649⟩,⟨⟨(R Z525 u67 67),Z3833,(R Z525 u67 67),(R Z525 u67 67)⟩,(R u57 Z1231 57),(R Z1901 u69 69),Z2762⟩,⟨⟨(R u71 Z721 71),Z4061,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1419,(R u44 Z2130 44),(R Z2884 u64 64)⟩,⟨⟨Z928,Z4131,Z928,Z928⟩,Z1553,Z2372,(R u128 Z3312 128)⟩⟩,⟨⟨⟨Z368,Z3616,Z368,Z368⟩,(R u7 Z1113 7),Z1773,Z2667⟩,⟨⟨Z580,Z3874,Z580,Z580⟩,(R u122 Z1315 122),(R u70 Z1947 70),Z2788⟩,⟨⟨Z792,Z4078,Z792,Z792⟩,(R (R Z1476 u89 89) u125 125),Z2214,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z962,Z4149,Z962,Z962⟩,Z1576,Z2421,Z3341⟩⟩,⟨⟨⟨Z437,Z3708,Z437,Z437⟩,(R u71 Z1152 71),(R u44 Z1804 44),Z2691⟩,⟨⟨Z633,(R (R Z4024 u48 48) u112 112),Z633,Z633⟩,Z1377,(R u71 Z1991 71),Z2819⟩,⟨⟨Z856,Z4095,Z856,Z856⟩,Z1496,Z2278,Z3178⟩,⟨⟨Z998,Z4165,Z998,Z998⟩,Z1618,(R u57 Z2506 57),Z3415⟩⟩,⟨⟨⟨Z480,Z3787,Z480,Z480⟩,Z1194,(R Z1850 u108 108),(R Z2726 u61 61)⟩,⟨⟨(R u70 Z676 70),Z4044,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1394,(R (R Z2061 u72 72) u112 112),Z2841⟩,⟨⟨(R Z895 u66 66),(R (R Z4115 u48 48) u112 112),(R Z895 u66 66),(R Z895 u66 66)⟩,Z1523,(R Z2326 u125 125),(R (R Z3237 u59 59) u61 61)⟩,⟨Z1039,Z1661,Z2601,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3522,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R Z1051 u69 69),Z1693,Z2626⟩,⟨⟨Z501,Z3806,Z501,Z501⟩,Z1204,(R Z1875 u5 5),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u7 Z688 7),Z4049,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1404,(R u57 Z2074 57),Z2847⟩,⟨⟨Z902,Z4120,Z902,Z902⟩,Z1535,Z2337,(R u128 Z3291 128)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3589,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1089 70),(R Z1741 u66 66),Z2654⟩,⟨⟨Z555,Z3854,Z555,Z555⟩,Z1270,(R u6 Z1918 6),Z2768⟩,⟨⟨(R u71 Z730 71),Z4067,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1428,Z2161,(R u128 Z2896 128)⟩,⟨⟨Z937,Z4138,Z937,Z937⟩,Z1563,(R Z2381 u112 112),Z3317⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3635,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1124 7),Z1780,Z2678⟩,⟨⟨Z610,Z3880,Z610,Z610⟩,(R Z1346 u59 59),Z1958,Z2804⟩,⟨⟨(R u1 Z806 1),Z4084,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1481,(R (R Z2222 u105 105) u123 123),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z978,Z4154,Z978,Z978⟩,Z1583,(R Z2430 u112 112),Z3375⟩⟩,⟨⟨⟨Z451,Z3746,Z451,Z451⟩,Z1163,Z1829,Z2697⟩,⟨⟨(R u6 Z648 6),Z4033,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1382,(R u71 Z2000 71),Z2829⟩,⟨⟨(R Z868 u2 2),Z4100,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1508,(R Z2299 u61 61),(R (R Z3184 u58 58) u64 64)⟩,⟨Z1003,(R u128 Z1628 128),(R Z2562 u58 58),Z3446⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3550,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R Z1056 u69 69),Z1707,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z507,Z3823,Z507,Z507⟩,(R Z1213 u72 72),Z1884,Z2753⟩,⟨⟨(R u7 Z701 7),Z4053,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1409,(R u57 Z2081 57),Z2854⟩,⟨⟨Z913,(R (R Z4124 u48 48) u112 112),Z913,Z913⟩,Z1541,(R Z2351 u48 48),(R u128 Z3297 128)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3598,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1097 70),(R Z1745 u66 66),Z2659⟩,⟨⟨Z564,Z3861,Z564,Z564⟩,(R Z1292 u58 58),(R u6 Z1925 6),Z2777⟩,⟨⟨(R (R Z761 u8 8) u48 48),Z4071,(R (R Z761 u8 8) u48 48),(R (R Z761 u8 8) u48 48)⟩,(R Z1451 u61 61),Z2170,(R u128 Z2903 128)⟩,⟨⟨(R Z947 u67 67),(R (R Z4142 u48 48) u112 112),(R Z947 u67 67),(R Z947 u67 67)⟩,Z1567,Z2396,Z3321⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3651,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1130 7),Z1789,Z2682⟩,⟨⟨Z618,Z3884,Z618,Z618⟩,(R (R Z1370 u89 89) u123 123),(R u7 Z1968 7),Z2808⟩,⟨⟨(R u65 Z824 65),Z4088,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1487,(R u44 Z2231 44),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z983,Z4158,Z983,Z983⟩,Z1587,(R u57 Z2493 57),Z3382⟩⟩,⟨⟨⟨Z460,Z3775,Z460,Z460⟩,Z1181,Z1837,Z2704⟩,⟨⟨(R u70 Z661 70),Z4037,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1387,Z2005,Z2834⟩,⟨⟨Z876,Z4106,Z876,Z876⟩,Z1512,Z2304,(R u128 Z3198 128)⟩,⟨(R Z1027 u5 5),Z1634,(R Z2567 u58 58),Z3477⟩⟩⟩,⟨⟨⟨⟨Z187,Z3566,Z187,Z187⟩,(R u6 Z1067 6),Z1720,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z519,Z3828,Z519,Z519⟩,(R u57 Z1225 57),Z1892,Z2759⟩,⟨⟨(R u71 Z714 71),Z4058,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1413,Z2124,Z2859⟩,⟨⟨(R Z924 u3 3),Z4128,(R Z924 u3 3),(R Z924 u3 3)⟩,Z1549,Z2362,(R u128 Z3305 128)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3613,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1103 70),Z1763,Z2663⟩,⟨⟨(R Z577 u108 108),Z3866,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1306,(R u70 Z1941 70),Z2783⟩,⟨⟨(R (R Z787 u72 72) u112 112),Z4075,(R (R Z787 u72 72) u112 112),(R (R Z787 u72 72) u112 112)⟩,Z1457,Z2181,(R u57 Z2927 57)⟩,⟨⟨Z951,(R (R Z4146 u48 48) u112 112),Z951,Z951⟩,Z1572,(R Z2404 u48 48),Z3333⟩⟩,⟨⟨⟨Z424,Z3689,Z424,Z424⟩,(R u71 Z1146 71),Z1799,Z2686⟩,⟨⟨(R Z627 u69 69),Z4017,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1374 u89 89) u123 123),(R u7 Z1977 7),Z2814⟩,⟨⟨Z847,Z4092,Z847,Z847⟩,Z1492,(R u44 Z2239 44),(R u128 (R u122 Z3089 122) 128)⟩,⟨⟨Z990,Z4162,Z990,Z990⟩,(R Z1612 u64 64),(R u57 Z2502 57),Z3388⟩⟩,⟨⟨⟨(R Z473 u66 66),Z3783,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1190,(R Z1847 u108 108),(R Z2722 u61 61)⟩,⟨⟨(R u70 Z670 70),Z4041,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1391,Z2043,Z2838⟩,⟨⟨Z889,Z4111,Z889,Z889⟩,Z1518,(R (R Z2323 u105 105) u125 125),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z1034,(R u1 Z1649 1),Z2583,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3574,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1074 6),Z1725,Z2650⟩,⟨⟨(R Z526 u67 67),Z3835,(R Z526 u67 67),(R Z526 u67 67)⟩,(R u57 Z1232 57),(R Z1902 u69 69),Z2764⟩,⟨⟨(R u71 Z723 71),Z4062,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1421,(R u44 Z2132 44),(R Z2885 u64 64)⟩,⟨⟨Z929,(R (R Z4132 u48 48) u112 112),Z929,Z929⟩,Z1555,Z2374,(R u128 (R Z3313 u112 112) 128)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3619,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1116 7),Z1774,Z2674⟩,⟨⟨Z584,Z3875,Z584,Z584⟩,(R Z1316 u89 89),(R u70 Z1949 70),Z2791⟩,⟨⟨(R u1 Z795 1),Z4079,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1477 u89 89) u125 125),(R (R (R Z2217 u105 105) u108 108) u123 123),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z973,Z4150,Z973,Z973⟩,Z1578,Z2422,Z3351⟩⟩,⟨⟨⟨Z440,Z3710,Z440,Z440⟩,(R u71 Z1153 71),Z1806,Z2692⟩,⟨⟨(R u6 Z635 6),Z4025,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1378,(R u71 Z1993 71),Z2820⟩,⟨⟨Z858,Z4096,Z858,Z858⟩,Z1497,Z2280,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z999,Z4166,Z999,Z999⟩,(R u128 Z1620 128),Z2541,Z3417⟩⟩,⟨⟨⟨Z484,Z3789,Z484,Z484⟩,Z1196,(R Z1851 u108 108),Z2729⟩,⟨⟨(R u70 Z677 70),Z4045,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1395,(R (R Z2062 u72 72) u112 112),Z2843⟩,⟨⟨(R Z896 u66 66),Z4116,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1529,(R (R Z2327 u105 105) u125 125),(R u128 Z3245 128)⟩,⟨Z1041,(R u65 Z1670 65),(R Z2615 u59 59),Z3515⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2454031 ok2454031)
