import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2477971 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 16912449553) (lf 548869) (lf 548869)) (lf 11879686315) (lf 128107132035269) (lf 1144045712428351662)) (node (node (lf 225194276496244755) (lf 128655343566906) (lf 225194276496244755) (lf 225194276496244755)) (lf 4353710854812276670486) (lf 14832672917) (lf 70926889492541)) (node (lf 8117414157133615939732) (lf 103366643761306) (lf 7181459523) (lf 3162383)) (node (lf 56627600613411) (lf 105015911309471) (lf 1117020816129196200) (lf 17046683653))) (node (node (node (lf 319495) (lf 136349643374616) (lf 319495) (lf 319495)) (lf 11879702695) (lf 13826097355) (lf 1007735)) (node (node (lf 47832447049751) (lf 13422510152) (lf 47832447049751) (lf 47832447049751)) (lf 31339772715033) (lf 52233044189259) (lf 69826438225983)) (node (lf 8191210140627843104918) (lf 106115557187765) (lf 129757741613220) (lf 3326257)) (node (lf 127005338427555) (lf 4722659249834531618848) (lf 62129722712109) (lf 13422362631))) (node (node (node (lf 1286289) (lf 139649252048936) (lf 1286289) (lf 1286289)) (lf 106114751783081) (lf 15906480325) (lf 8523800679)) (node (node (lf 88520954912905) (lf 15301640282) (lf 88520954912905) (lf 88520954912905)) (lf 101717107974297) (lf 69825364451415) (lf 70927023841401)) (node (lf 2617548835) (lf 7084401006900703232156) (lf 62129454243941) (lf 1106053)) (node (lf 101716168335525) (lf 9445602264933327044768) (lf 1135037413930598604) (lf 16912449543))) (node (node (node (lf 1302663) (lf 109963377180726) (lf 1302663) (lf 1302663)) (lf 4279914870218672078868) (lf 16040714439) (lf 140754200363192)) (node (node (lf 6241361947) (lf 138553901154406) (lf 6241361947) (lf 6241361947)) (lf 136902151184537) (lf 14832771233) (lf 17249050873)) (node (lf 99517145063587) (lf 34638576148511) (lf 66528037642313) (lf 13422862408)) (node (lf 58827831861283) (lf 56630687948871) (lf 61030076833839) (lf 13422362641)))) (node (node (node (node (lf 10872733828) (lf 92369177608216) (lf 10872733828) (lf 10872733828)) (lf 11879686309) (lf 1044949476249747652) (lf 70926084202545)) (node (node (lf 29139004497941) (lf 139650460008506) (lf 29139004497941) (lf 29139004497941)) (lf 104465954168982) (lf 48934106488855) (lf 4722929499900524331068)) (node (lf 6375858207) (lf 68723839311931) (lf 4280131071041755430980) (lf 3326223)) (node (lf 56628003266595) (lf 140200551833775) (lf 4501501009324950700106) (lf 10200743943))) (node (node (node (lf 1368199) (lf 100066832859176) (lf 1368199) (lf 1368199)) (lf 12819226795) (lf 5436448837) (lf 811059)) (node (node (lf 1253401) (lf 13422690376) (lf 1253401) (lf 1253401)) (lf 35737953542169) (lf 68725718605901) (lf 4722938504900890050622)) (node (lf 10625473221738958618640) (lf 103916399665325) (lf 4353927054535982596166) (lf 3162443)) (node (lf 8486285992611741450374) (lf 141300197744829) (lf 68727060930661) (lf 737287))) (node (node (node (lf 1417349) (lf 109963242962996) (lf 1417349) (lf 1417349)) (lf 3691421747) (lf 6376005711) (lf 7986798647)) (node (node (lf 720660063086346376) (lf 16643981402) (lf 720660063086346376) (lf 720660063086346376)) (lf 136902151184567) (lf 69825364418639) (lf 70927023808577)) (node (lf 11208532131) (lf 9298010295745849426076) (lf 66528037642343) (lf 10201636888)) (node (lf 128105521160357) (lf 55530236715075) (lf 1135037413527748780) (lf 10200743953))) (node (node (node (lf 1695903) (lf 126456051843126) (lf 1695903) (lf 1695903)) (lf 101716973625493) (lf 62127843434569) (lf 140754200363192)) (node (node (lf 6241361941) (lf 138554169589866) (lf 6241361941) (lf 6241361941)) (lf 9150418326558640242840) (lf 122060556337312) (lf 1157564759124410560)) (node (lf 125906229436579) (lf 69823216672815) (lf 136904835916005) (lf 15301640197)) (node (lf 129205167038635) (lf 126457663250566) (lf 69826438291503) (lf 737297)))) (node (node (node (node (lf 303109) (lf 105563317338136) (lf 303109) (lf 303109)) (lf 15906218149) (lf 1044949476249747592) (lf 4169459615997977296944)) (node (node (lf 12147957909) (lf 125357211287616) (lf 12147957909) (lf 12147957909)) (lf 1515577) (lf 531473140380385302) (lf 141304224522429)) (node (lf 12819112095) (lf 68723570860077) (lf 4280131071041755185188) (lf 3227941)) (node (lf 88859811084653856798556166) (lf 9371810785588751548574) (lf 131407546245291) (lf 12080021511))) (node (node (node (lf 110512261243017) (lf 11274993704) (lf 110512261243017) (lf 110512261243017)) (lf 16040583343) (lf 14027432139) (lf 8121131061)) (node (node (lf 3246879172297385738248) (lf 737366) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 66524279119897) (lf 2072797) (lf 141304358756543)) (node (lf 10805829785) (lf 139100906021021) (lf 131407277777095) (lf 3227993)) (node (lf 1384489) (lf 106115557171361) (lf 68726792429613) (lf 15435874311))) (node (node (node (lf 1679533) (lf 126455917625396) (lf 1679533) (lf 1679533)) (lf 3691405347) (lf 14027448523) (lf 4722911483303528562776)) (node (node (lf 828750302635262088) (lf 128658162139236) (lf 828750302635262088) (lf 828750302635262088)) (lf 106115288703145) (lf 139652943691934) (lf 70926889525313)) (node (lf 1351717) (lf 35738356244527) (lf 66527500754985) (lf 12080685108)) (node (lf 8560118009301034123428) (lf 125907840344261) (lf 62129856929871) (lf 12080021521))) (node (node (node (lf 270353) (lf 138550679928886) (lf 270353) (lf 270353)) (lf 101167217803412) (lf 114912858317001) (lf 8389615675)) (node (node (lf 12684861595) (lf 17046683760) (lf 12684861595) (lf 12684861595)) (lf 4501284810151336230954) (lf 140752254009504) (lf 3219847)) (node (lf 125906229502117) (lf 106115691405471) (lf 136904835915945) (lf 15704342533)) (node (lf 129205167022243) (lf 48933703852101) (lf 140203773485263) (lf 15435874321)))) (node (node (node (node (lf 1351813) (lf 125354526933016) (lf 1351813) (lf 1351813)) (lf 4228259887) (lf 58829979639883) (lf 974965)) (node (node (lf 47830433718291) (lf 136352327729216) (lf 47830433718291) (lf 47830433718291)) (lf 66524279136309) (lf 48934106505241) (lf 140754468700348)) (node (lf 14966579355) (lf 68723839311917) (lf 130307497435301) (lf 3162411)) (node (lf 100617059377319) (lf 35738221944865) (lf 130857655943338) (lf 12482723847))) (node (node (node (lf 237585) (lf 128654135607336) (lf 237585) (lf 237585)) (lf 62126769446957) (lf 14027432133) (lf 8523817079)) (node (node (lf 84122774184073) (lf 917590) (lf 84122774184073) (lf 84122774184073)) (lf 66524279021593) (lf 16980353229) (lf 140754602934462)) (node (lf 12953329821) (lf 139101174472877) (lf 127558852591782) (lf 3252619)) (node (lf 3837138962656239321096) (lf 7121298999747529801888) (lf 139104127639757) (lf 917511))) (node (node (node (lf 647185) (lf 138550545711156) (lf 647185) (lf 647185)) (lf 2213861519564692815892) (lf 13893198023) (lf 4722911483302723125304)) (node (node (lf 102815008792731) (lf 139653278580836) (lf 102815008792731) (lf 102815008792731)) (lf 136901614280873) (lf 17248805073) (lf 141304359002305)) (node (lf 55528894341157) (lf 35738356211743) (lf 62129454227497) (lf 12483338298)) (node (lf 8560118009301034107016) (lf 1630279) (lf 62129856897071) (lf 12482723857))) (node (node (node (lf 1319057) (lf 12482953274) (lf 1319057) (lf 1319057)) (lf 4353710855362368127014) (lf 941365585509941392) (lf 8255266907)) (node (lf 14832378013) (lf 105015911211163) (lf 6778806307) (lf 3195149)) (node (lf 8412526040113556504708) (lf 140200686117047) (lf 128108474212521) (lf 16643981317)) (node (lf 4094009387) (lf 128106595147973) (lf 1144045712696983758) (lf 917521))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16912621692) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11611234469) (lf 114912455598217) (lf 62129856946281)) (node (node (lf 1220629) (lf 12483166266) (lf 1220629) (lf 1220629)) (lf 101717107859607) (lf 14765555860) (lf 4722929499901061333084)) (node (lf 1302559) (lf 104466155389082) (lf 7181459491) (lf 3211535)) (node (lf 30239724216359) (lf 140200551866551) (lf 1117020815994978472) (lf 17046741118))) (node (node (node (lf 581639) (lf 138548666662936) (lf 581639) (lf 581639)) (lf 12819243183) (lf 15705161931) (lf 974947)) (node (node (lf 100615985504407) (lf 125357748158536) (lf 100615985504407) (lf 100615985504407)) (lf 66524279136297) (lf 52233044189211) (lf 4722938507100450308190)) (node (lf 1318945) (lf 106115557187757) (lf 1062977070777794724) (lf 3178809)) (node (lf 127005875298467) (lf 106115691421881) (lf 68726792478821) (lf 13422878792))) (node (node (node (lf 1417361) (lf 100067638165556) (lf 1417361) (lf 1417361)) (lf 106114751766697) (lf 15906611405) (lf 8523800663)) (node (node (lf 101715631349909) (lf 15435874394) (lf 101715631349909) (lf 101715631349909)) (lf 136901614297269) (lf 52232909938719) (lf 70927023841393)) (node (lf 3422855203) (lf 9298023808194401697964) (lf 66527500755045) (lf 1187845)) (node (lf 97318121824393) (lf 9445602263833815416992) (lf 1135037413930598572) (lf 16912539772))) (node (node (node (lf 1433735) (lf 12214517814) (lf 1433735) (lf 1433735)) (lf 4279914871868140847124) (lf 16040845519) (lf 17181909176)) (node (node (lf 2214830101) (lf 139653412798566) (lf 2214830101) (lf 2214830101)) (lf 136901614182553) (lf 17248788641) (lf 141304224751809)) (node (lf 125905424130211) (lf 69823216705591) (lf 66528037642281) (lf 704517)) (node (lf 10994736874783114616866) (lf 127007486189767) (lf 69826438324303) (lf 13422960712)))) (node (node (node (node (lf 1089541) (lf 98966247473176) (lf 1089541) (lf 1089541)) (lf 12685025453) (lf 936859236700815496) (lf 70926084186161)) (node (node (lf 10182728842672787832836) (lf 109964048269376) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 101167352037526) (lf 65426915254295) (lf 4612235521360850026556)) (node (lf 3468267126628559306774) (lf 33539064504365) (lf 4280131071041755430948) (lf 3195157)) (node (lf 56628540137507) (lf 140200551833759) (lf 4501501009324950700074) (lf 10201653272))) (node (node (node (lf 1630343) (lf 102265856147496) (lf 1630343) (lf 1630343)) (lf 16040452267) (lf 6241787981) (lf 549504033510670386)) (node (node (lf 18143619768341) (lf 136352864600136) (lf 18143619768341) (lf 18143619768341)) (lf 66524816023605) (lf 68725718605853) (lf 4686022498755334094910)) (node (lf 10625612834976808796176) (lf 103916399665309) (lf 4353927054535982596134) (lf 3342667)) (node (lf 8486322021408760414342) (lf 106115691389089) (lf 62129722662957) (lf 1106010))) (node (node (node (lf 1679493) (lf 12080300084) (lf 1679493) (lf 1679493)) (lf 3959857203) (lf 5302214727) (lf 7986667575)) (node (node (lf 828750302635278484) (lf 16912449626) (lf 828750302635278484) (lf 828750302635278484)) (lf 101717107875993) (lf 69825364418591) (lf 70927023743041)) (node (lf 11476967587) (lf 9298023808193998979228) (lf 62129454243913) (lf 11274616837)) (node (lf 128105521225897) (lf 55530505183301) (lf 1957999) (lf 10201735192))) (node (node (node (lf 1695919) (lf 128655075131446) (lf 1695919) (lf 1695919)) (lf 103915996881045) (lf 62127843418185) (lf 8523849851)) (node (node (lf 6241624093) (lf 139653681234026) (lf 6241624093) (lf 6241624093)) (lf 9150449853405433495704) (lf 140752388325536) (lf 3162371)) (node (lf 99517413531813) (lf 69823216672799) (lf 128108608659657) (lf 15301910628)) (node (lf 102816082649251) (lf 1646665) (lf 140203773485287) (lf 1187930)))) (node (node (node (node (lf 565253) (lf 109961363914776) (lf 565253) (lf 565253)) (lf 15906349229) (lf 1044949476249731208) (lf 4722875450107926020144)) (node (node (lf 12147990677) (lf 126456722931776) (lf 12147990677) (lf 12147990677)) (lf 35737953558581) (lf 4353854988144777674774) (lf 139104127525053)) (node (lf 14966595743) (lf 68723570860061) (lf 130307766132933) (lf 3162407)) (node (lf 88859811120685952352403462) (lf 9371810785588751483038) (lf 130857723322570) (lf 12080701492))) (node (node (node (lf 6198790635083801870468) (lf 11275026472) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8781505959783715651750) (lf 13758980293) (lf 8389566565)) (node (node (lf 3246879176145877778440) (lf 15301640278) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 35737953443865) (lf 1810589) (lf 140203773386943)) (node (lf 12953329823) (lf 106115557138605) (lf 131407277777063) (lf 3277149)) (node (lf 26940786663461) (lf 141300197728441) (lf 139104127639781) (lf 15436144742))) (node (node (node (lf 918828892453732484) (lf 128654940913716) (lf 918828892453732484) (lf 918828892453732484)) (lf 3691405331) (lf 14027448519) (lf 4722911483303528562744)) (node (node (lf 50031738724379) (lf 15301738596) (lf 50031738724379) (lf 50031738724379)) (lf 106115288703129) (lf 14967087313) (lf 70926621089857)) (node (lf 29139809902627) (lf 35738356244511) (lf 57731273269289) (lf 12214255621)) (node (lf 8560081976655523119240) (lf 15369576645) (lf 62129856929839) (lf 12080783412))) (node (node (node (lf 401425) (lf 139650191573046) (lf 401425) (lf 401425)) (lf 103366241058964) (lf 14027448525) (lf 8523833451)) (node (node (lf 14832345243) (lf 138555109113976) (lf 14832345243) (lf 14832345243)) (lf 4501284810151336230938) (lf 6913040483) (lf 3293443)) (node (lf 6641602578041397330052) (lf 140200686117051) (lf 128108608430249) (lf 15704563818)) (node (lf 837765199746654370) (lf 3837319124235667931144) (lf 140203773485231) (lf 15436226662)))) (node (node (node (node (lf 1613957) (lf 126454038577176) (lf 1613957) (lf 1613957)) (lf 4228243499) (lf 58829979607107) (lf 1007733)) (node (node (lf 47830836387863) (lf 138551351017536) (lf 47830836387863) (lf 47830836387863)) (lf 35737953558569) (lf 66526426882073) (lf 139104060407996)) (node (lf 12819095703) (lf 68723839311901) (lf 129757943210180) (lf 3195179)) (node (lf 127005338443943) (lf 4722659250934311747632) (lf 1941613) (lf 12483354682))) (node (node (node (lf 368657) (lf 11275206696) (lf 368657) (lf 368657)) (lf 62126769446953) (lf 14832771277) (lf 8121147495)) (node (node (lf 101715094462613) (lf 16643981398) (lf 101715094462613) (lf 101715094462613)) (lf 94300641436780481776779288) (lf 16980353181) (lf 1153061708313116862)) (node (lf 12953329817) (lf 139101174472861) (lf 1071984270166769830) (lf 3187075)) (node (lf 3837174991453258285064) (lf 9445602264933595545776) (lf 139104127639725) (lf 1106032))) (node (node (node (lf 9961593105864873607174) (lf 139650057355316) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4279914871868140961828) (lf 14966972619) (lf 4722911482203211497528)) (node (node (lf 10604478619) (lf 128658296356966) (lf 10604478619) (lf 10604478619)) (lf 136901614280857) (lf 14966988961) (lf 17249067257)) (node (lf 88253503491431971867082756) (lf 69823350956087) (lf 66527500738633) (lf 12885426181)) (node (lf 1400875) (lf 47834058006599) (lf 69826572574799) (lf 12483436602))) (node (node (node (lf 1450129) (lf 12482986042) (lf 1450129) (lf 1450129)) (lf 4353710855362368126998) (lf 1810629) (lf 8255266875)) (node (lf 12684861589) (lf 104466222637226) (lf 7181492323) (lf 3244301)) (node (lf 8412526040113757855876) (lf 140200686117039) (lf 136904835670185) (lf 16644087928)) (node (lf 3288703013) (lf 110514274869385) (lf 1144045712696983726) (lf 1187952))))) (node (node (node (node (node (lf 1335429) (lf 17046683665) (lf 1335429) (lf 1335429)) (lf 12684992683) (lf 128106595131529) (lf 70926084202605)) (node (node (lf 29138736029715) (lf 136351925076026) (lf 29138736029715) (lf 29138736029715)) (lf 105015642742935) (lf 52232775721031) (lf 4722929499901061333052)) (node (lf 2214846487) (lf 1548349) (lf 1876069) (lf 3244303)) (node (lf 56628003282983) (lf 140200551866543) (lf 1925227) (lf 1105937))) (node (node (node (lf 1122439) (lf 139648178307096) (lf 1122439) (lf 1122439)) (lf 16040468655) (lf 5167996997) (lf 1007715)) (node (node (lf 86871620378758) (lf 126457259802696) (lf 86871620378758) (lf 86871620378758)) (lf 66524279136281) (lf 52232909840411) (lf 4722938507100450308158)) (node (lf 35736342749209) (lf 106115557187741) (lf 1892455) (lf 3350935)) (node (lf 127005875364007) (lf 106115691421873) (lf 68726792478797) (lf 704519))) (node (node (node (lf 1679505) (lf 102266661453876) (lf 1679505) (lf 1679505)) (lf 797232803100295312) (lf 8707854109071898132676) (lf 8523800631)) (node (node (lf 101715094446217) (lf 15704342618) (lf 101715094446217) (lf 101715094446217)) (lf 106115288719529) (lf 69825364451407) (lf 70927023841345)) (node (lf 3422871587) (lf 9298023808194401697948) (lf 57731273498697) (lf 1089553)) (node (lf 101716168335497) (lf 5033730115) (lf 1067481769849749676) (lf 17046683655))) (node (node (node (lf 1695879) (lf 12214550582) (lf 1695879) (lf 1695879)) (lf 103916265447589) (lf 8781650092566125297862) (lf 16712007864)) (node (node (lf 6241394717) (lf 15704391786) (lf 6241394717) (lf 6241394717)) (lf 7084382990303170461848) (lf 17248690337) (lf 17249050817)) (node (lf 99517413499043) (lf 69823216705583) (lf 62129453998121) (lf 1089622)) (node (lf 102815948431523) (lf 113263121064070) (lf 69826438324271) (lf 704529)))) (node (node (node (node (lf 73733) (lf 100065759117336) (lf 73733) (lf 73733)) (lf 15906250925) (lf 8560226109437932765320) (lf 4722875450107926216784)) (node (node (lf 99516339658901) (lf 12885606464) (lf 99516339658901) (lf 99516339658901)) (lf 855785096552431766) (lf 531476438982516806) (lf 4722929496601989447740)) (node (lf 10805829787) (lf 33539064504349) (lf 3984965149814424109092) (lf 3277089)) (node (lf 56628540203047) (lf 7084410014100092207262) (lf 4501492001575335968810) (lf 11274616839))) (node (node (node (lf 1122313) (lf 105564391079976) (lf 1122313) (lf 1122313)) (lf 12819226791) (lf 6241755205) (lf 8389599349)) (node (node (lf 48930482233367) (lf 138551887888456) (lf 48930482233367) (lf 48930482233367)) (lf 31339638497305) (lf 1567303803656044572) (lf 141304358887647)) (node (lf 10805829789) (lf 139100906021045) (lf 4353900032388126785574) (lf 3178833)) (node (lf 8486322024707362447494) (lf 141300197744825) (lf 68727060930637) (lf 15301640199))) (node (node (node (lf 1417373) (lf 12080332852) (lf 1417373) (lf 1417373)) (lf 3557187603) (lf 6375989319) (lf 2039929)) (node (node (lf 828746454143238280) (lf 17046683738) (lf 828746454143238280) (lf 828746454143238280)) (lf 136901614297257) (lf 17114587343) (lf 70926889590897)) (node (lf 11476983971) (lf 1564735) (lf 62129454243881) (lf 11275378728)) (node (lf 128104984289417) (lf 11953832472922519257092) (lf 62129856929895) (lf 11274616849))) (node (node (node (lf 927837191354318982) (lf 12214730806) (lf 927837191354318982) (lf 927837191354318982)) (lf 103366442524836) (lf 12396576851988690042896) (lf 8389615723)) (node (node (lf 10805813403) (lf 16643981424) (lf 10805813403) (lf 10805813403)) (lf 9150449853405299277976) (lf 1153043565163184288) (lf 3187075)) (node (lf 125905692598437) (lf 106115691405495) (lf 128108608659625) (lf 15435874309)) (node (lf 129204361715875) (lf 44535120453701) (lf 131407411994831) (lf 15301640209)))) (node (node (node (node (lf 1122437) (lf 10201251864) (lf 1122437) (lf 1122437)) (lf 8707709976289488486564) (lf 1663051) (lf 4722875450107657584688)) (node (node (lf 810733705035423876) (lf 128655746220096) (lf 810733705035423876) (lf 810733705035423876)) (lf 31339772813353) (lf 531476438915268630) (lf 140754468831452)) (node (lf 10671579287) (lf 35738221977645) (lf 130307766132901) (lf 3211559)) (node (lf 100616656707747) (lf 9371810785588483047582) (lf 130857723322538) (lf 12214255623))) (node (node (node (lf 7379382255801213173892) (lf 125355600674856) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1450033) (lf 14832738507) (lf 8389566517)) (node (node (lf 3246879176145877762056) (lf 15435874390) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 66524816023593) (lf 16980353229) (lf 140754603065566)) (node (lf 106113677893785) (lf 106115557138589) (lf 130857454854342) (lf 3318163)) (node (lf 57727649128487) (lf 141300197728433) (lf 130307900350669) (lf 15704342535))) (node (node (node (lf 253969) (lf 12080513076) (lf 253969) (lf 253969)) (lf 1482805) (lf 14966989007) (lf 4722911483303528431672)) (node (node (lf 50031738740763) (lf 136354743648356) (lf 50031738740763) (lf 50031738740763)) (lf 136902151184565) (lf 17248805085) (lf 141304359002361)) (node (lf 29140078370853) (lf 69823350956091) (lf 66528037642341) (lf 12214902838)) (node (lf 8560118005452542083208) (lf 15369609413) (lf 69826572574823) (lf 12214255633))) (node (node (node (lf 663569) (lf 105565599039546) (lf 663569) (lf 663569)) (lf 846777897163456660) (lf 14027448521) (lf 8523833435)) (node (node (lf 10805813397) (lf 139654620758136) (lf 10805813397) (lf 10805813397)) (lf 4501275802401721630746) (lf 7181475939) (lf 3350935)) (node (lf 8412490009117514285188) (lf 106115691372719) (lf 136904835899593) (lf 917509)) (node (lf 1053937981860438178) (lf 3837319128084159971336) (lf 140203773452495) (lf 15704342545)))) (node (node (node (node (lf 73735) (lf 128653061865496) (lf 73735) (lf 73735)) (lf 4228243495) (lf 12175256455500821782594) (lf 958563)) (node (node (lf 47832447000599) (lf 139650862661696) (lf 47832447000599) (lf 47832447000599)) (lf 35737953558553) (lf 66526426767385) (lf 1153060608667254972)) (node (lf 14966579351) (lf 68723570810925) (lf 129757943210148) (lf 3309867)) (node (lf 127005875314855) (lf 4722659250934311747616) (lf 62129722712165) (lf 12885426183))) (node (node (node (lf 630801) (lf 136350717116456) (lf 630801) (lf 630801)) (lf 91880723694654925561987088) (lf 15906513101) (lf 8121147479)) (node (node (lf 101715631349911) (lf 16912449622) (lf 101715631349911) (lf 101715631349911)) (lf 106115288719541) (lf 1826911) (lf 140203706269886)) (node (lf 7084274890716363292816) (lf 139100905971885) (lf 130857387475110) (lf 3219847)) (node (lf 3837174995301750325256) (lf 9445602264933595545760) (lf 139104127590605) (lf 16643981319))) (node (node (node (lf 1302673) (lf 102266795671606) (lf 1302673) (lf 1302673)) (lf 4279914871868140961812) (lf 16040714443) (lf 141303956185273)) (node (node (lf 12483543195) (lf 15435956326) (lf 12483543195) (lf 12483543195)) (lf 106115288604825) (lf 17248805025) (lf 141304358969537)) (node (lf 88255274378863047984037892) (lf 69823350956063) (lf 66527500738601) (lf 12885991488)) (node (lf 58827831877675) (lf 56630687899719) (lf 69826572574767) (lf 12885426193))) (node (node (node (lf 1712273) (lf 125356808634426) (lf 1712273) (lf 1712273)) (lf 4353683833214512447510) (lf 1810581) (lf 8255135803)) (node (lf 14832345237) (lf 104466222637210) (lf 6913024067) (lf 3260685)) (node (lf 1368103) (lf 140200686117023) (lf 1117020816129425576) (lf 16912449541)) (node (lf 7315267629) (lf 128107132035271) (lf 1076488969238724782) (lf 16643981329))))) (node (node (node (node (node (lf 1335431) (lf 17046839422) (lf 1335431) (lf 1335431)) (lf 15906218155) (lf 128107132035209) (lf 62129856946225)) (node (node (lf 29139004465171) (lf 138550948364346) (lf 29139004465171) (lf 29139004465171)) (lf 104465954168998) (lf 52232775720983) (lf 4722929499901061201980)) (node (lf 4228128799) (lf 35738222026805) (lf 57731139264549) (lf 3260687)) (node (lf 56628540153895) (lf 140200551866527) (lf 61030076604459) (lf 1187975))) (node (node (node (lf 1237127) (lf 98967321215016) (lf 1237127) (lf 1237127)) (lf 11745452199) (lf 6241755211) (lf 1007667)) (node (node (lf 100066162565254) (lf 128656283091016) (lf 100066162565254) (lf 100066162565254)) (lf 35737953542185) (lf 1810525) (lf 4722938507100450177086)) (node (lf 35736342732825) (lf 139101174472891) (lf 61029808365607) (lf 3195205)) (node (lf 6715398561535624495238) (lf 106115691421857) (lf 68726792478765) (lf 1106006))) (node (node (node (lf 1286277) (lf 105565196386356) (lf 1286277) (lf 1286277)) (lf 864788446912544912) (lf 5436465223) (lf 7986798679)) (node (node (lf 101715631349897) (lf 917594) (lf 101715631349897) (lf 101715631349897)) (lf 106115288719513) (lf 69825364451359) (lf 70927023808625)) (node (lf 6644097059) (lf 9298023808194401632412) (lf 57731273498665) (lf 1187973)) (node (lf 128105521160359) (lf 1613893) (lf 1135037413930401964) (lf 17046757502))) (node (node (node (lf 1433759) (lf 125356540198966) (lf 1433759) (lf 1433759)) (lf 103916265447573) (lf 1712209) (lf 140754200363192)) (node (node (lf 4093878293) (lf 136355146301546) (lf 4093878293) (lf 4093878293)) (lf 9150449853405433594024) (lf 140752388325584) (lf 17249018049)) (node (lf 125905692565667) (lf 69823216705567) (lf 66527500509225) (lf 1089626)) (node (lf 129204227498147) (lf 126457260597382) (lf 69826438291535) (lf 1187926)))) (node (node (node (node (lf 172037) (lf 102264782405656) (lf 172037) (lf 172037)) (lf 12684992677) (lf 1044945627757707400) (lf 4722875450107926216752)) (node (node (lf 10537345173) (lf 12885639232) (lf 10537345173) (lf 10537345173)) (lf 104465886920854) (lf 531476438982516758) (lf 141304224653501)) (node (lf 10805829783) (lf 68723570860085) (lf 4280113054993776934948) (lf 3178789)) (node (lf 88858040197222780681601030) (lf 9371810785588751548590) (lf 131407546245323) (lf 11275395112))) (node (node (node (lf 40134926082057) (lf 109962437656616) (lf 40134926082057) (lf 40134926082057)) (lf 16040452263) (lf 7315628109) (lf 8121131109)) (node (node (lf 48932092846103) (lf 139651399532616) (lf 48932092846103) (lf 48932092846103)) (lf 66524279119913) (lf 1810637) (lf 141304358887615)) (node (lf 106113677910169) (lf 139100906021037) (lf 4353927054535982366758) (lf 3342673)) (node (lf 8486322024707295297670) (lf 141300197744801) (lf 68727060930605) (lf 15301927012))) (node (node (node (lf 1679517) (lf 125356405981236) (lf 1679517) (lf 1679517)) (lf 3959873587) (lf 7449862223) (lf 70926621122649)) (node (node (lf 828750302635278472) (lf 126459138850916) (lf 828750302635278472) (lf 828750302635278472)) (lf 136901614297241) (lf 17114587295) (lf 70926889590849)) (node (lf 93469629776035) (lf 35738356244535) (lf 66527500755017) (lf 12080021509)) (node (lf 6789194545579406164104) (lf 13758963909) (lf 69826572574827) (lf 11275477032))) (node (node (node (lf 139273) (lf 136351656640566) (lf 139273) (lf 139273)) (lf 103366442524820) (lf 12396716465226540220432) (lf 8389615707)) (node (node (lf 10537361557) (lf 16912449648) (lf 10537361557) (lf 10537361557)) (lf 1531963) (lf 140752388227232) (lf 3195139)) (node (lf 125906229469349) (lf 106115691405487) (lf 136904835915977) (lf 15436128358)) (node (lf 129205167055019) (lf 48933703852103) (lf 131407411994799) (lf 15302008932)))) (node (node (node (node (lf 1220741) (lf 10201284632) (lf 1220741) (lf 1220741)) (lf 3288719399) (lf 58829979623499) (lf 4722875449008145956912)) (node (node (lf 1237015) (lf 12885819456) (lf 1237015) (lf 1237015)) (lf 31339772813337) (lf 66526426882121) (lf 140754468831420)) (node (lf 12819095707) (lf 68723839311925) (lf 128108474179749) (lf 3227943)) (node (lf 127004935774371) (lf 1581121) (lf 129758144315562) (lf 12214919222))) (node (node (node (lf 7379454313395251101828) (lf 126455112319016) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 62125695672361) (lf 15906480331) (lf 7852564533)) (node (node (lf 88520954929301) (lf 15704342614) (lf 88520954929301) (lf 88520954929301)) (lf 66524816023577) (lf 16980353181) (lf 140754603065534)) (node (lf 10805813401) (lf 139101174472885) (lf 130857454854310) (lf 3285391)) (node (lf 3837174995301750325284) (lf 141300197728417) (lf 130307900350637) (lf 15704580202))) (node (node (node (lf 385041) (lf 136351522422836) (lf 385041) (lf 385041)) (lf 33538930286629) (lf 16040730831) (lf 4464643554372395663416)) (node (node (lf 50031738707987) (lf 138553766936676) (lf 50031738707987) (lf 50031738707987)) (lf 101716973658265) (lf 14967087265) (lf 17249067261)) (node (lf 55528894308389) (lf 35738356211759) (lf 62129454227529) (lf 12482723845)) (node (lf 8560118009301034123400) (lf 1026932878649892996) (lf 62129856897103) (lf 12215001142))) (node (node (node (lf 1187977) (lf 109963645616186) (lf 1187977) (lf 1187977)) (lf 1499191) (lf 14027432137) (lf 8523833403)) (node (node (lf 12684894365) (lf 139654889193596) (lf 12684894365) (lf 12684894365)) (lf 103916399583387) (lf 6778806339) (lf 3178765)) (node (lf 8412526037914533249156) (lf 106115691372703) (lf 136904835899561) (lf 1089648)) (node (lf 1053944579064430763) (lf 3837319128084159954952) (lf 140203773452463) (lf 15704662122)))) (node (node (node (node (lf 188423) (lf 10201464856) (lf 188423) (lf 188423)) (lf 11879702699) (lf 129206509478091) (lf 958515)) (node (node (lf 47832446984211) (lf 13422477384) (lf 47832446984211) (lf 47832446984211)) (lf 66524816023607) (lf 1549304248486395928) (lf 2089087)) (node (lf 14966841503) (lf 68723570810909) (lf 127558718357668) (lf 3178801)) (node (lf 100617059360931) (lf 4722659250934043246624) (lf 68727060930667) (lf 12886007872))) (node (node (node (lf 9887797121271134814212) (lf 138549740404776) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 91882494649641645356941328) (lf 14832738501) (lf 8121147447)) (node (node (lf 101715094462601) (lf 17046683734) (lf 101715094462601) (lf 101715094462601)) (lf 101717107974313) (lf 52232909938767) (lf 2105473)) (node (lf 1335331) (lf 139100905971869) (lf 1908841) (lf 1105925)) (node (lf 3837174995301750308872) (lf 9445602264933595480224) (lf 139104127590573) (lf 16644104312))) (node (node (node (lf 1695889) (lf 105565330604086) (lf 1695889) (lf 1695889)) (lf 4279896855820162596884) (lf 14966972615) (lf 17181909224)) (node (node (lf 1286173) (lf 136354877866086) (lf 1286173) (lf 1286173)) (lf 136902151184553) (lf 17248788689) (lf 17249067201)) (node (lf 95119098552483) (lf 34638576148527) (lf 57731139051561) (lf 13422362629)) (node (lf 58827831894059) (lf 56630687883331) (lf 69826438324327) (lf 12886089792))) (node (node (node (lf 1543675923) (lf 126456320278586) (lf 1543675923) (lf 1543675923)) (lf 4353710855362368028694) (lf 1613973) (lf 2072701)) (node (lf 14832607389) (lf 855787295844155546) (lf 6913024035) (lf 3326221)) (node (lf 30239321546787) (lf 105015911309487) (lf 1049465172316979368) (lf 16912523388)) (node (lf 4094009381) (lf 114912455614601) (lf 1144045712696787118) (lf 16644186232))))))
set_option maxRecDepth 524288 in
private def p2477971 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25322afc55f141220bc2ac88a2941315942ab88348abf157c4694a078a3e1daa502c33b0d31157e454855f1075280e1bc86b894030b7409d80ce93ff0cdc13749fd87c614d24f6c08f0966120a4f5c49713d91386270848293bb19d405749d3832a0a2a4e3c54f0ca126fe33b86a6937318c432949b38a7e194a4d8c63f0ca526b631e8652934f159c32d499582fa09e24c9c20f00a526362ae865293030d6c352477d8ac6194a3b1c35b04f102be32280ae8e870b6c332465985b6198a057c35b0d4d003604b80af001a1de43b1809d0ea6196415c82b1056e1d2c3a789eb0eb519663b1809d0ea600343bc863d015e025c3a1873f0cb21d6c3be878106f226543a78631136e195c35f86b90d6e133c266806d0bee1dd42a4876c8efb1d6c39f800b130218c4316874f0efa0af419b828b04da0524004498193a626da32cc763013a1d4c0068779015e025c4c0862f0c6218b44c987690e9e1df43a5863d0e86002c25886591319266e260898f86aa1a9a32cc6590ac61dd24c0c763001a1de4057898f136d25e619e869692ef18f427d854912d30f74294475f8562270232cc2b70d7e1962384c32104d91bd62b0865a8a23016c37a8708801b02bc04b8763013a1d4c00689690ebe1d3c4bb829105520ab4288875a92ef1d4c4c0875f92d2269416189a70ebe1d6c4d78379137d25a6313861b0022003c4bb875b12d21d3c154825e92d326944dc89ad0ef900363b1809d0ea602bc04b800d12d20a44008800f12f21d3c154875b0dc626bc3be87570c6a092c4ee4979934a25944bc834d0566266c3a543998496260a006c763013a025c05789b10ea6271c00689730eb500364d5874f00220034331865f059a14fc3a581bf0022003c1cc825893631d4c37386e10eb61df44d9874f134a2594161834d02fa26c24afc63512bd27ee1a686a693f30a4433145e78c82179a4bcc6e70eb5121e1618664815f02bc3b1809d090e126c4bc875293ef0cb434d49f58aa2194a4f9c3370d31179e2f386a293e3175435149e1862e0e724bcc77912f227824c0c74f0c4e004430d898093df0f4c28d49eb932626544c48379033a1e043b689eb13a627b631e865093d715243ba49e986f226524eec30f04c11d7e14882a905661d3c3a58965033a19843b686470ebd25a64ee89690eb5279e2ea89e589e614a23afc53f02fa06742bd85770eda1d7c3b483dd13c713cc2964969852226ac3a782ad0a231d2c4b486608a1b143430e851092d314fc009800d133e15ec4b4876c93bb0a44009800d05520acc3a7874b12ca0674330876d0a7e15ec4b449af86da0a224d4c19d0a6d269e0098011001a2594161817d0cc214fc4d781bb13521d7a245c38305f9121e04e8753012e0044007848b0936121c057877913c21b9c37089dd0eb61df41a689a5134d2786008800d0cc6197c16682c90a7e1d2c3ad877513bf08ec0df49dd8d7e1b6c353878093b717d435a49d9833a26224ebc22d00d926be008800d0a7e26ba4eac2d50cc5274e363877493a318b448949cf8baa1a924d7c57b135d27361e9851e9397093c13c49c98af625fa4e3c00f001a02d24e2c63f0d9e270e3168654938318c432a49bf8f0219dc3ab49bd8bb61a8a4ddc337057a0ef24dcc6710cd61d5c1c18780936f18f432a49a7934e1d3a4dac4c10d4d26ce008800f134d26c6008800d0cca14fc4cd89af83761d2a4cdc6db0f02190c0ce899b0ed926b637089ab8586198a4d4c3f30e960f740ce876c934f0c5c12c49a585860a224d1c3090d0d263634c8695067a0cfc4c649a18b7e014a4cfc57105be19824cec6e70cbd266e35f86a50baa1dd24ccc2d50cc1265e1b98926932b0af414449938e7e002c318874f1312065400449918aa206ea4c7c6d30ee926362de805293170ce40294989857e0a2a4c3c6e30cc52616370866292ef1b743718976930700444c0c00f04bd25fe16c866492fb18bc32b497b8c5e143a4bcc6db0dc225de3c0866b0ef91c5e39c871684c70b24330425984b2187c13149758db21a524b9c2c90cc525c61e9841292df15a432f496d8b661a5a4b5c6bf0cbd25a63af896787ba0fca25fc647097e0f84246496585860a2a4b1c3370d2d2586318865692bf092c187825a92bb1b04329495b84920a5412f495989e6142a4abc6db0cc5251621a8944929b11844a649558bee1184036495383e216624a8c4f50b3a162a4a7c6390d492536118806c929718d418b86c50d0925260f583028c4b15043128621128f061c2954945886e1a520c5c18b031a246648c800292870a7c329494182a2148249fc08304bd24f604e827a9277061c13c4939813a123a49bc29f122524d619889288e0716542cc8213086e014a37cc7030de300fc37886f89267173429549318dd6000a497c003007e1bac39d86f6925b1554285492b853e243a494c5bb0b72014a493c32105f92496318825a9247152432849218c8a0d8c352491f8b52247618b86849237191c294491980b61bbc39e8702922f1c0c02d4915849e18aa32dc65b0c321962489c5490c76194a488c19d0a71243e317890d8aaa194a485c16104e12426428854910a9241e155885e920b217c481c2b510512406430849710c523fe47e885f0556210a47ec299053e211a47dc8f911aa237c2a088ec91f323e4467854911a523e62a1855511b9) (ReplayFast.packedGroup 6 0x2b56127834f04f12b4e12786491275275e01489d695a319243154acf8496092442e4acd89e613d446d4a338c9628ca565c1570a151c0639d87009593020c0584ac78c5e1942562c24b04b52b0e1c1828e9583191c2464abf8daa1ad255ec24912792a3e3368a8e957719ac3414ab98476185a55bc5410a112ad6134851e956717342c44ab18cee2482557c6dd0cc52a3e2d18682951b19ac5424a898ce61a9252ec5eb0d69294e2e5860c808312c40204a41865a0e324f3c07b00f20d344f38a530781279e03d807914811fde2a0864113cd1fbe15587f68083010c03e807909de1afc3f588030cde01043f78633094e2a3250cc1970a6d25c61a682868fe715a429b47db893a196a020c04300fa01e427787e70082011631e86430ffe1b6c4034041808601f403c84b109de1afc40184a70082201c36d86df008a1ffc3ef87db0c5a268a020c04300fa01e425884ef10061fac33787e709821fcc35f84a70d0e0c1402047f38d7e18b431a87ff0fa628643fd87cb0fe61f8c2ba89708fe7126449c87d7058619942b48a8880831f9c021807d00f212c427786bf100601043ef86e70ff61ffc31687f312ba194424b8a8f0fc61f4c4b882af14b91fce29f856112e21f8a020c7e70fd61304021807d00f212c427786bf0fd6200c337805d00821a9c1a683550fe61f6a556c07d00f213ba4b8c07d00ee25c2555c6e10cbd1fde3fb87d295531b5c2774aa782de2a962b6851e95470d543524a9f8496097254ec4f50a151c16382805a94c70f742484a5f8ac2194252ec5790f9d288e1b186a694431b645014045808a0e0c3eb83730fbe1afc40186db0ffe1fec14f862d14be1f9a50ec66d143901160228a5c8fe7036c17e40458d220c1435f86db10061ffc3168a20808713543f987d7008601144d587fe80871fcc3eb8a63152212c402e804300821f4c1a58a230fb628d606d848a944712c44018a630fbe18d451a84a713451fce26a87f2943301e403b82db15151fce02287ff0cbe286425384bd0fce12c44018a35008a1ffc53187df153a1fec3f98a230fa52a6e0a8850a9447286402287ff0fce12f454d47f3862e09241498a230f9e1fcc12d4a238aee2a8a3f9c64b02ae2a943f787e30ad2288c3f94a19894e12f43f384b1100628d402287ff14c61f7c54e865f153e1f2c32c87d3062e2862552c57515471fbc2d4868c953f1f9c02287ff0ff628d42588803094e12643f185750fde1fac2d4866f0d052a7631986350fde1f4c54d865f0cb215d43e584990fc52a6e32c8a9a94c72a4402287ff0962200c36e8a630c6a27543e94a9b92721f2a531ca91008a1ffc51a84b11006129c53183730fb619c449886870fa60c1416a8a9c94c72a4402287ff0dba01ec03c83bf060a28d425888031443129c50cca9b0d0d01163fd8a350962200c3f3862d008a1f7c5108a8f14c61f2c31e807b00ee297c32882a5057214fc2a487d714321f3a54ec07b00f20ee435883c294c7288402287df00f201dc5314a8f80f201dc24d87cb14c7024416980d0944328843e949318ce224c2510c4b1100618b43f387fb146a2a4452f829109aa288250cca190fe5297e31e807d00ee26dc4878653092e1fbc29f8a8e8fef0adc53187cb0122297a022c4b1100618b43fd8a351522129c02f804513461f6c54e86830d0e166c2cf83050fee2a7c550c4210b252a7e3598a5d94ba0bf254ec4b110062a6e33787ea938b0a7c4e249a38ce2268a54cc62d152f126c4db4a358962200c51a87ff0d9a1fea549c59b0d1528d635f86630962200c3f38a930c9628d254ac15703752a4e35f865f0fce12f45498a358fae0b2451a4a938d7e2a4c51aca350fbd2a4e14882df13aa0b843e787d30f96092404e8a930fc615bc3f9818704f92a4e04e8499091d2a4602f805d09a12a3e4b887e2951b1fec2d48682951702440684a8993e21fca543c6c5150b0c5c31a86869507173427d852895030f4c48787ee94ff092412d4a7b869a29ec3074a7d869a29ee2e586b694f30b9c04882ea94ef18dc0ab895894eb055c31b825a94e7055c2874a578ce6295a538c2490c5529be36580ae94db055c12d4a6b84760e6a534c1570a19299e279862a94cb191c5114a6380f201dc14882b7019e1f2a49cc64b1271298611d81bc94bf01e403b805d0f0e029405382c101a1297602e804101b5296e11d860e94b3168c2854a578b9e1a8a52ac4f50b3a142a529c2c90fad29462aa865a949f068c29e4a4d834614e2496c62f1259292e2e2869a9493177c2944a47849e09ea522c2c304d9290e317863b0a861942520c34d06c60efc19387da947f177c2954a3d8b9614aa51dc1a3029d28e61a7827a946f168c3424a358da21fea519c67b122928c631784f50b3a155428446ef8e7a1bba37cc6f900b528be04e827c944301ec03c82ab053228843ef4a2d81120972515c307073928a631d8656944f0aac1258307124928962b985348def1bdc01f4931861e1a1a376c6ed1261288e1ee848c94431f5c50fc379078128762cf86828e53168c28443458e761ca21a1c345009a0d0a141c149050609c250dc66b0d0d28661628a17833a075a4c5c33b1315285621e84390a35284e1628286941f283c508c4b50b7a1a52507c9a11415283609c84b709d5282e34a8697096e262a4a2c9450841282635a86b906fa)) (q (ReplayFast.packedGroup 6 0x1ffc50588e6978b288c4384bc38cc60b24167881097830b3c3314bbf81ae24ba5dec783100e23ac505889c977715bc32f4bb389ea18aa505cbb3097612e44948a0a8fd71fac0038724977313cc27a88c30bd623125dbc8d90c8622ca5dac6770cfa23325d9c6950d320cec4944bb185c2198a5d7c8b70bd622d25d6c30515892eae5d582b50556209a5d5c82d055e211a5d4cba905460abc4214ba9904e0a644144ba7855e19523e1c3070f852dfe33b867510f52c265848b7e974b115422f841097470d3c184839a974320b42ac8896973f07c45884b9d81260cd41374b9b973620a415c880c97370a9415188089733194431c863f10e52e5e08c80da972b0f542904b93845608bc0a74b9190de221451188f4971f23543cb88e6971b01ac22d85990f6e07ca5c5ca2310192e2624c8938970f117c1f44b858cde19b44624a3f89f6190451f4b8386aa0d8c42f4b098d4e288c5844b81944621b452b886a8e532b343944b7f90ea02bc42e4b6f96de23942d188d2944719145114b7d8032005c1384b7b8ce219ac4444b79823a02925bbc3cf08152dd62ac856311a92dce03b803696e32dc4414829d10112dc6159829b10192dbe2cf85a911a12db604780dd02012dae337867110f52da6122820d040216525b3c09101952d9633889310d0616a44274b25805600a429e4aa18a421ebe0a587ae935b158c4d64a3782ae257a507c541106d271e43382cf10312576138826f041e05d23e3c56f0cc91f0e12582a714d91efe1a7829b07351eee2ba86648f6f164c10385988f6719243d547af840605ca3d5c24f069e0a6c49d47a787aa2a823d1c63b138d1e7e3728a0e8f371b4448f47978cda28da3c9c62d12b900263bb80088f1f1d943cf478b8eba1e6a3c3c7550f2d1dfe3bf87928f0b1dec3c747478f061e2a3a2c7730f0d1cfe3b087848e7b1d4439f473b8e921cf239cc76f0e751cde3b587388e6b1d3439b47318eb21cd2392c7670e6101b63a3806c8e431d1c392471b8e8a1c82012c0150049002e005871a8e830064592407b843e01ea01bc015006d00ce00a8032806b005401a406d8e8201b2003c00700d900263dd80088f3f1e9c004479b8f3e00223cbc79700111e4e3e180088f1f1efc004478b8f8e00223c3c7b700111e163d180088e7f1e4c004473d8f16002239dc7b300111ce63d780088e6f1e3c00447358f360022398c7ab00111c963c380088e431e14004406380c60022030c061001100ae0158008805300a40044025804a002238dc73f001101960328008804f009c004403f8e4a00fa38cc7250e41000e39a800280b71cdc02d46f38e6e1bca389c7390e611c4639c87108e171cf438d47078e7a1c2a37fc73b0e311bf639d871280b71c1c02d403f8dfe00fa37dc6fb007d1bce37e803e80071bcc0014b398a9214fc2a8883b02de153c4e688a8831700840c54b0f8d9a243a504c02b1411247e319891e8dd700443754afd8c6a2ce257dc64515f52bde31c8af695eb192c57a4a378c6628da4bbc5cd12ed257631c895c95db15045874adf80562bb253bc56b15f928361638ade926318d449849558a8e29da1e6c6e5141908fe0158954825701cc11f412980e204aa045c0710251003e007808a847b01cc11e415b8022056a0aec01102b906460108190831f00840c741938042064a009c013079911b603a846c88df01d4237494b8cd6252a592c20316492d8e3718b2880f701ec5b14b1585a22c521f4c02b07d10f9601583e487cf00ac1f34037804a00da23cc07d08f1025600b8094848b01ec122413d80f204f2019c025006500d60128034929b00ac4a640a5804e02920d6c0290359069e01481a6814f009c053424780f6091a0bdc01902f506ae01481aa835f00a40d741a9805206a21ebc01b07ad05e600c817882eb00640ba4177803205da0b9c01902e51bae27984fd09fe000c0ae86eb0e761c3a5b1c201048d2d86028834a96bf00c40674b5d827613c25adc3dd158313045604b59826a0f0a5abc63112252d5633586a496a70b7c3738b1896a312f42744b4f806203425a6c17d07b214e25a5c5910a392d2626086a2968f0b7c58c4b4581da0ef25a1c11905f92d062cd860e8e031c0402d4b3f840e07d259ec4cd0d752cee18f86869673022418f825c81d303a412e4b378cda2cd62cf868496430924325809d16412cce2bb8664966316a43064b2f8cd61a12377c6ef00052cb60f782fa96572ba434c47278e7a1c9a594c3270d2d2c9e09d83c0964b052c0bc4b23829a0bea590c29704f92c7e23b84e8963b07c417d49c7892e271a58dc4970ca12c662bb8660962f16a434246678af6199a58ac16f0e112c4e1e8851a96230c0c17d80f10e05170e2d985948b83170402885c2961f13cc32085d50a552c360ce82869617156452d492192421a94584c35510bd2c1e58386450c9622fa583c8630c8621ca582c63d0c7e218a581c8e30c8622d2580c1a3051d2bfe027804d0b892bf61f185388723186457a438f8722019c1c74afb86d62be626586a695ef1b1c3294af5813a2bce24c849095e308ec1aa839a95df0bec180838101b52bb61c0894c95d708ac0fa4ae9896a12dc0294ae787660ea41434ae5809e01441a04ae3823e0e4a570c59f0c192b7e1bb8add81460a2256dc64915b313ec3154a41866e290256bc4fb0a55) (q (ReplayFast.packedGroup 6 0x21b444b849f8dce25ca130c20b0489003e632800e83270c3c33b8c3a82a703a42d680378de62f2c39984c50959003e62c87670f9e003c01b82af117500de3be88ba801f1d9c3e78677001e0abc156882102761a9c00782af055a20843fe87bd0ffe1de414888c906ca0d9c33b86a30bb61c143898153010603440658037012e0fac24f848e82a7098449880d7895212ac5e5400f8cee1a9c1b2895f02a62fec125830f04ba19dc3518a570bb6064c5fb800f01ae1f4c011801f0929035e3be87fc801f1c1c38581e305ea035c069800e832719dc3518a5717ee092c57e85db0baa172c1b28367061e09740418bfb130628dc33b89310d0a129c254859b0c06181c2418be700362c940c987ad0fda2f2a0c9cbfb06ca0d9c125898317ce02a41b1834d0f4e28b45e58715003a064a3d3c7f50faa1e9c580806901492fde3be88c88f9f23b4157830f17ee234c125825d01061f3c45483d316d3305424147cf855e159c3c9476796d21d9c41f8be30f9d2fa6260883093f304ec27547cf907619dc3e78be8931f1b84258848309e213ac22a84390cbe100423c47cf8dc21f3a3b3cb69131e1d9c6028c570dc227e46338c5f1119319e2608bd1111d2b1610983408ecf1d9c4f3c8bd0982232a3b3c9e70dce25cc5628c670ece2ac42e78c778dce010c45b8c69985a282a633c0430eaa219c505855918ea21aa3b3c043098221942608ab10b9e23143b38a0a958b319c373897300862b142608c690b9e2ac44314c6990d62ac44ce85d50ad2236a562cc690b9e2ac443249e78dce25cc436829513ce234c0ab86e7158a0c1463049e7897a0f343bb87fb0f3d263e5b489e7131e30164778bd111352fb622c83e497bf12dc34c498f931e2f4433b82ef0dc21a8c52b85d511262eec02184b117da1a545728c0501ee2f1627584f108aa11e24f3cb6913ce1b9c33b8bc493cf279c5ef4c7582ae29525efc6e717bd279e37386770d4e288c4f38a0b12e61d52633c6e712db25b42d980410d29318e3518a570baa236a629c6e717a52f7e33b897317012da633b824b16d220fc41e883b17be20b45d58355060e1a942e585cf1072243c41a85b318a316540ed82f097bf2da441f8bdf17c720c4260883297bf20ec37287cf8e9a1f3c5058a5710712da65b48bdf16d2314c5f18c5118c6319a54ac01d00422a543d64c7380ea01cc30a4c718cee0d9462749a18b7a2682637c1bf02ae1fb2636c13b058e0ef2635c4b109d531a64b688c498cf295c6148bc692db25b4556c5b30032006c290404380862ab2616c017003612c4241404380f201f402184f097c723b445482af17c52da65b48c5118ba30b462c4b6996d2319662b8c639852318c45d4a4989f62922631c4c11191318625886989723008c00f849096d3314c6308c510cee0bbc6318c29104204ec3ff877b0d4e1a8c52b8b91069a172c47382c7077a0f0419d8703043e2da201fc46d007e1cba4b6c96d06761e7a631cc630cee1a8c2e78bc698c70ab43be4c618cee23b447786a70eee1fec1a6836310da318440f813b058e0ef419c898b15d211dc2784c61974e315624d88b898a731546298bdf98c231743be889906aa2f7a630cc5d11da2f8c4544c5998ba263c62c8c5f86aa316a4c7c677131e225a62acc5518a61ba46168c5d855e0a9c44c4c2d98ae317433b86a50b96173c2ea877d1132239c46f87c3185a235262ec3551852226262dc30714d531663be889898af22e426088c698ab19dc62a86a697bf22641838bde98ab0d54629889917561df444b4c538dca31464798c2911dd313e2ee86a4989b0c44625c5af0d0931266188846988f15a428e4c45830e272a616c5b30ad630b42ca4c4388660f5a620cbab0ca530fe2b589ee987b15d44e64c3b9262128e12584a305e530e61e383f2986f26f45e54c358a7e1992619c5690cc9124e011801f092530c61aa89be945b0ab45168bfb0de12f461aa830b860e2f42130c24b06160982617c5210f5e165a616c7af0a3930ae47384f511a930a6157877c984f067c1434c2581de0252074c24b01d10c362d9869a81d30c340744c23860e0bca610c5b30a4128b6125830d14591f4e1b38365122d10be3e980070e790386125830f12621a142178bfb183e03841794c1f895a1bcc3994c1d800e1cd260dc0070f09306604b80b2982f16a44ac426182aa098260ac4a71261304e3ce8bb10f1108de11b860e97872f0c4064c1189ea214a607c8550baa2142606c8530b9e2152605c4f909ee1bba604c14d03e5301e44e834f10e506fe0378073037d30163ae892917f9300e2ea889298032fbc2ea889697ff234c2e788d097fb22542e7889697f70c2c0aa8ac497f316dc2904bf782ae2b125fac9290d2d2fce2e78ab097e317545584b8b8cc62f0c5f882e117152fc6511885e97df22442b4889297db1d743ef88950d2e1a645f5c4bb12512fa64c7882c978b198c1648bc497cf1fc43d886f897cb159c4514181830a060448c4be38ace194a5f0c51f0a3608440b94bdf907a2f444764193837e06f40a0819297af16cc5eb8ae90d292f760c38a3e97b721cc3d9889c97b3222c164886097af16fc34b82050b2a165c22e894497ab0f1c0a8851e97a715d432f4bd184760a9c1cd466985c219a25e7c46107c92f362b4853497970d9c1b286f89793092c3154bc78ef6) (ReplayFast.packedGroup 6 0x143b2864b08be1d643388635198633445c6874499a3093c315827909f605f429e876e999f0f1420e4ccd800a331c3bf83a50eaa33343c2863f199218b466786bf19760022667c3a50d6d333636e86b6998f0e945a386d90d6e0dec1be84cd00d92d1e1d28b470ea9330e14c82970ef61d9c3a44b47968e1ad265fc3ab09d52d1e0028b470e7a1afc36c86dd0efe1e1400486350c7e332465dca070ca52d1e00b801904e209cc5a383a30d752d1e00b801904e20ecc1394a078a7e006c00c8555140d0e961d2877386fa1b7c26786b88637156418d440d802e006466143a58eaa0e9411585f30bee1dcc2064b2989621a524b1c6cd0c5a194a3b9c0050e7232ec3b98963197e172c024801b009600645a38b28998b1b344894b478c9213ec00d80050032333428f873d0a7e331c3bd8b471989331e324863115b110363aa83a5045617dc2f9877312c632fc2064963800a19b433d877f199e1cc2206c76b000a1ce43aa8adb0c6632b21d2c75500920014036846308c2115c2fa85f1035e07d44b1800500121ce420687730b9601240258cbb197e0e942e38ccd198e1cf2206c01b002a001429f854b0819331e002873909f61ae432485cb000a0d34663874d168e1e14664863104f614a432b84890f1d331e3248187198e09e2667c373064e0bea666c0170032332e19b827299930a4414c8cc0998f0a4414a8cc196fa1d421d2c64909f6006c00a80050032148c29f8cc10efe1a5c35c83a50746073c662c9470e69330632484fb002e00643368cc10ef62b6431a875119870b541384cc18c9218b43154cbf800a093c65f83730e6132ee324877309f6001436c86dd0d5e1dfc3c28cbf0c5a19b43154cb986e61ae2594c5c70a41258e03685f10ee600142fa873908c61d54024804b0ed61714594877b0dba001435c83730eb2093c33d8adb0c6618dc3bf89630ea12ca603685f10ee600143b585f50e72012c02485c50eaa07d465d8cc10eaa001465f8cb90cda19ec3bf8b290e6132fe0028cbe9983001436c877f0cda32e465fc24f04921cc43a88cbd86420bea65dc06d0be217d4002876b0ee61ce43aa83730eb2093c33d8cb98c5e2b6a65bc2250489282636c8a08996b1b5c35a49bd899226f2659c241046532c637286989903006c00c8c80995f07bc2ca4cad985a1dfa056c123012e005c00a80ad01921d22551c67715451036206873e9957055c54e4ca98c622632653c4cf00d93296364863905562702651c29b14d5328611d86d1174513de27b84f90dd9327e0248015003207540ec8221048d32760c386490a55326e171866299331afc00286e70db61d743c180090cd6247a64bc23b192b17543074c8f991e0022649c31704b924be27b84f9125d29b618b8a6c8f7f08ec3df4c918dce2752647c7cf0e7131ee1ee84fb18f532360ab85591785322e33a8a6e99130a4463e4c878a8a3216279891b87ba246a641c5a9001132062cd85a90a421daa63fc29d18fb192c49e4c7b8b9a246a63cc5b70b6a014a63ac2db18cf0244137491d8c6a2472632c647092130563238c1498b30f7457a4c5788a60fa261dc3df07c2246261bc33d067e014a4c9c6970d2a147407f8992982b0f74609c5530a590e461ee8390980b0cbc1988ae900a6110434a4bfb841e2fea600c31704b52fee078834a97ef0bf4102830297c705bc28e442b8c660c5c153815717850c6e31b8c74824f0c6c09383a0807f1a14341831b063210ac01f4bc38a1618a412d498f89621a5434c8213131e014c21e84e709e20ec45c5c1130279263e07b80fb131d2da61618965050e0e040524afd87060bea009c42500252bb60b785b70b6a09b413880fb00a5260e319831d0b621a123e7c4f30a8219042ea87cf0a5124ce16182868f9f19ac36185d50c821a8c226893300461a943e781090a8213cc2d4863318e61834380872d0a121134214846c926717542a084f30d8616a4319860d07da14223e7c21d15d91e9e16987088ecf1b745d8475b84f6087413e474b833a0b340ea4715810a093412e47138af200c4207470b89f624ca383c007004d179e09d80d0898b13142f340b987a6120c06280b9051112b600b801b0905128e00b801b16d10fde24e849911750e6603a806f07ee1f820c9c4c50d4503a626088b281c304ec1de40378ece003c01b86770d4e064c419403797c600da06bc555106900de41d867712623134351878d0e961f342ed80d71065003e3b3800f01d2128c01b80e1054e0a5414882ad061e19dc3528b17095a1ccc600866481c30e640708a370fda180c3f8896f0dce317c3ee46038a9a054e2ea8c72806f0d541b184a301d2054c15680370fba1f2430187d4806f0d54156871506c60d54385830f0cee24c43428c4d0b5a00dc255870682a703a40a984a28e0f223c24f886482a70d8c1aa87130e0e1c2c187867712621a1462681528e671b9c5d844ad90221b9c5e144a381d212b425182a7055a0a5444b881f10da180e3738bc089471fe43ba80e1861e19dc49884a301c103a633b86a701d2180a38ac79d0dce304a074c677061e1a142d480e917a219dc4f882ad052219dc5c586650dce2fba074c36317a203a4389c7dd093e1f52074c677061e1a142d68931189a2f441b1870b0e0e03a461b470b8ea6127c3ad47078f3a127c3ca46038cee1a9c256c36306aa)))) (q (q (ReplayFast.packedGroup 6 0x560368017002a006c3b5800500321d4416182bf136d281e2f586b6933719f44cd4019800a281c00c8cac8eef0454052476f822a036a3aec4c114ad006655287770eba1dbc00a801b0ed60014528877b00321cd4215c55908552a9600d876b0b521dda503c00500361dac0368017002a1e2c16482c5136f1e1439a855d0cb51d76503875d002e01b400289b705861cf43928c2d095a1dfc2538cd08f8718dc3e149b780361dac00289b6940f006c3b5801700da001416489b794861e124dac7cf00111d66260848e8eab14fc32d474d80da0e0c35b82870d7208bc6534017802e198c0028b7d0e7a006c3b58c2d19321dfa1d2c6751369005e0028785000a2df43c7801b0ed6001439e8637136e00560028291002a1e145be873d002e0aac3ae40178522001400a878516fa1cf4157874d05620e9200ac29100da00145be873d002a1cec15682a90e9a1e2c00c8739001225cc00d876b000a1b8c36e877f0f9e1e0a00ac06d002e00545e080d109c612b23a5c3dd18c900660368015003215c43a544a38446091a056c30f0d09006e002801b015a1e14616877f0d9a1dda1d1c6bf00da001436986c70f161e0c5108379194e133c35b822f050e0a3c16380a4815b30b4002800900da006c35f877f0da225cc3c5401b985a006a025c23b0a9a183a00dc005015a1dec503873d00da012400d804b00321dfc31a83a30f0600243aa8c810a7e15dc2b487350e7219042ea800f14b61cc43c582c906da0a1c0d4806b045e089c29087590b8d0e8e3bb83a3015a1dec00d801909461482503c06d002e0064161827089471d542b484a300da012402585c7140e0a1c14782cf0cba2de435c4a07800a012c0d4806b045e089c3acc4210b311d5600d80190a3d128e03682cd163215dc36e8c9e874700143bf8c8100da0124023801700320de41c1875d068e1d641398671123a1cf2056c06d000a02b439a83a30012281c251834d185a1dfc552878306f229ac3ae44a3803600643aa876f0a420014024804b094630b43bf85c7154a17ac3c144a3803600643aa876f0a42147c2b58049000a012c2518aad185a07cc3bf85c7154a16643c186bd171a1082556c06d00d606945a344a38946006c00c87550ede147c2b58049000a0c0c55681f500d6089c5a3c3e50a792ab62518303000a2ab40f7877f154a1e0c65386bc954b0014056873507463322251c005015a1cd41d18cc7168e1af43c186390945281e00c801b000a0024290806d015a1cd41d18cc7002e0c14139873d0c62281c3a28aad0efe0c5c187878b0e620db417d82fd0b222d1c35e8aa4968f011c5cb4aa595ee1e0a503c0490096161461685c68ecb05f41474755800a02b439a83a3198e18ec25146278ce21a12251ccdd0ca50e8e14882af198102b600280ad0e720e8c31d873d0c62128c3c586270012281c32847498b9a183a313c76509360e961d28748894700141d1873d0c6202b439c82ab122600221d1c06d002e006410ec2bf04e1051610e83a2828305140a0825a8747085c1cd40ad80360064552406d80da1d54002864b0f1d01b6647875107461d743aa800500da093c39886270efe128c0028c8f0ea21d54036824f0e62189c3bf8b470159189e00b8019036b0cb413940ad80da187c3138c8f0ea2005c00c8687060a09ca036c0ad000a337c670878500da1afc0da406d815a1d541d1875d06b601b43c14ce18eaa0e8c3ae835b0f061b6c03640ad99be0e8c3ae8005015a30b4251877e994f13346534cdf991e1d441488b7c836b323c3a8801b002e001400c8273036a18b4317877f0ed612b43498520836b005c00c8c8f0ea209c400286550ca606d43a682d7132b1cec24d878e836b1574663876a815b02b44ca877a815b1d5413d8279191e1d441d1875d002e00641398305073a0e6c05681b50cb53376002862d19592656647875107461d7400b8005003209c413982d9060a1cd41cd823b0eed0c561248293132907ee18a825b03f60e6a51cc249052628e266dc6790c551326118839480db0e8c3ae8755008e00141a6834f0d721adc39884cd099e01b2246c64b04920a4c1ac80a104f506d611a817d002a006429f81b503a61d321edc4c907b61232515c293069e28aa66cc5cf1511141e283865295272a4c2904cd7897a1ad266ac0cd01a2043c0534cd38ae21992668c66f150901b65cb806d199b08ac1814c8f985a0e8c3ae80050efe12b425387250cde2a141d187618eba128e3688776881b198c32f857705c90e8e0028cad081a1dec3aa83a30f06001425186e70e761c9432f87650982323c5c48760991f006461e876b000a15bc6474b21830e2c8265dc6350d0910362068017003232ec3a8832104e5178e2f1870099931e4c663c01b003214fc28f4c4b863a312a235c46b0df10e9616e83a499771d541d187830eee0a6431886450d8e32ea206c005081a32b2661c3630bcf093c63e44a385c20e92206c75907461d5425187510bce10343bd45e78eaa0e8c25187510f063324360862d0c8a006c00b80050032194c29f827105a21cd428f855d0ed5128e3c180050bce1e1436084a2968f129c25645e78dce18d412a87830c8a001433182df0e6a0024361800e874b005c00a85e687471d5400b800500320e945a38cc70efe33341a6837306f60df40368cc30ea209c41d182729987) (q (ReplayFast.packedGroup 6 0x13b26bcc363049e0a026bbc47909cd35d63e788549ae7065c0ea4d7186c61aaa659c149196605ea6b7c20f05f527ee33589fa9adb113c4224d6b85920a1a6b4c4bd14ad359e56d88529acb211412788429ac721f40ab882a9ac30a4c15388289abf220c2d4887c8e0f01043834d5d82ae29fa55bc4f3156d2e3642a8b8d10a1356e1fd83ff088935660cc82869aaf05f403e4d55871235426a9c5f10d6935462f986b69a9f08c42fe4d4d852e31f26a5c041000e1dfa6a4c11b1299351e01881d89a8b08bc697c0411a5d350e2ac8cec9a8316a44aa4c8d8c6e3232007c1b1001d00de34f803699f70a7467d47298b0a1ca255ec2971579305e2a08c169493190452445fb808203bc02945f98bf201ac2fd4c8d854e3232007c69f001d34fe2d48c8e9a7b18f44e14c3b804630ea64ac6c3192900de12a8036830300840c04b818cee2e0267dc64319f52f0e31b8bc299530abc6544be78eda2f9a490c677124133463688d14999318e46644c4d89ea33423b1c6450ec52af63258abc87b7190c1ed4c4b8c6a312a226c6310899305e3198c16951f19c46264a8d8c662a3a1d2c64307491d663218758898b19d42624a238d8a2a321e2c6771445004e1e280129813089c60441f3829607ca39cc041000e1ce269dc5a91a731b442274d378082001c3c549fd93fa34d60208007154934ce41e819d11bd34c616782cb106218f441e49d78082275a697c007005134b616787ba9a570c9c34c4d29857a0de41434d2782fa272a692c635062e29fe1498a7e9a470d6c690c18717e9347e0c384fb182934762e6860c9a371ebc17d4ba78c622e9a68cc383050d345e0a4851e815b19c40564d1586121efa689c24b15b134462bb8ce49a1f024416b8270815b18d40564ce585c61992670c35b17e92a460a58174950307c42ca4a55812209ca523c195050d26ce1a78a46931b0dcc35b493d8db227ca401c24904f91ffe0178a608ff70adc3ed47ef86f2284a3f3c5550c5e29523f1c3d709051f7e04180b480fb13cc2954079829205d203bc2b500b9017e32284f30a8e251a02ec62f131901162e78b0a8087191449e404180f2010403e84e9008601143ff86db1521011603c804100fa13a402e805f09a21f9c67288030c5a01f402287e30086338403b86df0fbe1fbc3fd89b308251fee02186df0fbe1fbc3fd80450fc61f9c6708a808fcf18f43f34ce78c5a194258dc59f14b5201e18b824904b901160218ce119ca200c3fd8ce7100e1b6c3ff862d0ac21f9c0228b1a9a1b19ac3534d0b859e1992684c29f04fd341e2b486609a0b0a741248cfa9a070b145864d0182d209ca67fc56513bf00bc15989de889f19c4184868488931124227860c99fb173c5514ce580861b5c6724cfb86b624f252fc6390d8e297a67cc6c714ad33de2aa8af699eb15b44884a7b94f60e6a12cc15104b133ce2b087da99e31b5c34c4cef851e071c1444a65892e2992394c6330e5133b611d8c8e99d7153c32b4ce9814e033a673c69f19cb01f403c805d00be134402084e899c70fa42084ce18d7e010a493c36d19be03bc4934cdf857a09ba66ec32d05f533462ce858899931b1c3514cc783e2165a653c27104da03ec6534cc184da32be194832b00a532b6138826d0a3a147c07d8441194f084c0294b998aaa2e6210cc219189d327e2b8897e99330b6416d8032935b18bc36989ac991f1b443074c8186062e5e0788b9698f712645324c79888603fc0294c6d92520cfc34c4c57833614da61bc6d9185b17dc1bd86b68faf1f5c0038786980b024c06d47cb8f96001c39d4bf584920a4c13c4beb850e0a2c5ebc11b01492e7e2098c57081d2e362e6885296fb1ae45bc828e96932b4c325827904f6061c04e881a968f1ecc4224ad3916a2b4c43c4005800a3012595c005186d1c1e0028706934300144d04b25800a31e2588c00517e92bb60028aec932700144c9498f800a263a574c00517ad2ab60028b9e80c700140314061800a0182013c005004d0196002806480530014014402b800a00aa552c005164929460028ae894170014588479f800a1e7a4c5c0051315014e00280528e0700143814929800a24a249ac005126926de07f80f305fd265622083d68f0b152c63d47838cea2d223b5c43308411d8610582468ea3158c2aa873502de1cda0f9c20303e51d3600287508e431b9419b8c60895b03cc06d444d853226c2024c0050e4216ec0248ae90ed5012600285b30e6e12b43c2862f0e4224a419f8009005200ac3a68049089a1e2c3b089130e721dee2f5853c8ed700143908929067e12b43c285b3001211343c5876100921cdc3a38639121d1d8614882b704de023439d47518b96175459287388e9b00143908bea895b00142dd872112521b84002833f16551136390801b800a006a1d1c6d70d2901b623b844480931afc36686d30efe27cc3c5404789221134247401b8dca282a00cc2c506da2c3200ac379058a0a32002cc2d002a00143bf8761000a1dfc00a86bf00da00643c186c112e61dea00cc06d000a002400c877b05922df40368379002a1afc024804705121d341a483bd18da043c0524019802a001436683a30efd00560368005002a00643a8801b05860b044ca87848037330400cc01b0ed618dc00284ad094e30b43bf87250cde1a0c0028c2d154a1dfa00bc5ef195d) (ReplayFast.packedGroup 6 0x21e433e878f0246212c61485070c762c1445a81a3144e024423e8beb04ce33c2513cc5b04e624365288b2b090611041d145079bc62824459890d1171048e2aa878f0556379c0a781230a0d114e2b983e482470aac2aa83071bce18ec58288b5144e055c5be834d04520e2c1ce8007024617d429e845f08a62aa25bec2871a621b5c5be4a9d949a21e40a88def10962a74513888c953b12c46f78a09116622e42aa8de3149a21e454e8df30d321b646f64df3909605445d64a9d9bde212c3c7814902a2282445988b90aaa378c15782991062218c5098cb107521a54634859b153a22da6f7c78f02ca058452888311bde223449e8337117e37cc14882b918ce20526f9ca09116622e42aa8de315ed37be3c78161106205945288149141222cc45c8de30c9a0ad46f788bf121e244c58288b519e22cac132826b050e120c6a48df1879e160a6f7c2b519ed379e329863b160a068c45a4c5b82ca0cf41394c2985220adc51dc27101222052283c24b0556289c283862a9413293443c878f147605a4425816310620abc0a88de302ce29445048bad0d3528260b4884b02c620c415781490c9a145445c8913116a14dc29c8c290c722c1445f823f07162c04143811d014628241764c29906230a445c4a3b9bc622c452688790cfa3784425824b1476379c2d988b718b622d431d8ad898b728ec6f388b90b7e37846f18a4d0f1e316c0a78197034620c45d48b050ef9316e0a68c5b03ed379e34d847b0a41316e0358b93172b14f429b856b07c928ee52688791bc2212c6f1878f172a013419d888d055622e46e48de70b661a3c51d8db9116a316c0a781f7045237ac6f6caf7117d37ae2fb86b698b70aac0cb8c5b106128ee43c834d06aa0d3c45f88630d6e1ae45c9846303ee28ec2fe4de79bc637844258b9501fe22e46e4833b111a0aac57b8dea972b37844258de313422e54290851d067211ec446853f1bce37ae1d188be9bd3068c0ca85809bcf22e46f2c2ab15ed378e3c7862f0c6222cc42581691bc3378419e833f172937861398ddd08fa268434d4a4d8f1e3784526862d0c5e18c445e88b310960cb40b48ddd134237626f0c6bf11721b4c366888d117a12c46954ddf899e001a6eec09304e5376e192832300a5376629083d508f6374634d832f86620cbc0294dcf8d321a5419889a09b9314fc2b08dc89b8f105c37c4b9580a626845ca4c81865e294253cc26d14f209ca526cdc7149a2c1464088b3121e22e2640cc810a7e373c45a8dd10a7214dc23083e5149a2c146e3878f07a6147c0b188310efa22e26e8cdcf116a14fc3c78149032e20c42ae8567116637264e6889e949b32046e788b50a7e1e3c0d18a4d0a6e2b7c640853f0f1e373c45a8a4d034614dc2308b011b9237440a58dd785f637561818dd381e21dba6e8c14f172607c42ff4dcf8a7e1e3c2a785510a86227c41888b302c627326e4c53f0f1e2c040d18a4d0a6e36341f2823f117204542aa83031166052c4e64c819b8e1e3c329865b0c4218e431d8b05117e22d41c18b01034632046c68707023a045408780a309160c0c40a8dc9040a12744258d97113e2c7c6574d8d8bea1af422f853c99030e0c0f58d8d19022bf26e4c3831a3237244468b7d16f21b5c35e88bd11722ebc6e6c3171669372616386df16f9371e6e488630532371c4254dc985221e3c6e4884b055e0aac418888d032a372e1b682869b930a443c78dc905160a1c5f5836d012222346e082b5106137261488149032a1c2441882b51119371e148829f054a223440a832118cd371636388b89b8718cc31a884e98f331e441a8551119d31e62a1855d106d01060208c789933010464c4ca78082329a660c041198132b60208cac94130104504401b8082006a002c04100092cae0208b2a934301044d04b2580822c92588c041162131a60208c6895db010457649938082264a4c7c041131d2ba60208ae8955b010455640078082001a56fc04115bd29460208a5094170104505479f80821e7a4c5c041131508fe020823e806701040194035808200d24a6c0411299014e02080528e0701043814929808224a249ac041126912b618082fb022e12b24fac63b13e914ee1f1853a9b8309c40b080269b7f03dc6334dbd856e126c32d4dbb892e298a6dcc6d30c620aac4894a5989ea29626dbc20f02f136d610882729837010460d4db38d6e35141474db1808205bc5f1851f0882329a6d7c8f106b6225a6d6c635006d26c614f89b0887713ac277843b08f126c6368862d136136ae3248a82995f01046574da9841e369e07f83469b4b084c10882749b470234169826e9b4315bc2044d9f808224a42ca4c1d808230726a4c041051614e46a485369b3b15846cdc2b70cb5248e31d89229b331b3436788969687047c5a14a738a8e13cc31b8a729b2f010425784b300a51aa632086a89b2b364c47b866f1199364e33586751195364602080070e61334e0208c6d19a60cf45284cd3808231b425b8b1098db0104636869492870b7c6698851155e216c42a866316661b8c4a14c13830e304a6c7c459084136362fb86bc9b1703d409e4d898b3e214a6c3c56b0a6d286e2538a1a9b0b177c4294943909e1f3c42c470f854a210a37ec6fd0e1d18fe31f89429b07212424b884a9b030c6411c839a9aff04ec2774d7d86fa0dec2174d7b823e))) (q (ReplayFast.packedGroup 6 0x55c41c4b039cca2c0c45f4e7b8ca239e6316862f11ad39de335867311d139d61698c6694b318cc52c4e739756196a563c63d158d28ee16c8a3a9ce322b473888ee94e7235c470883f14e62162738c8bd1cdf23a43c288e09cdb23c446e8a3f11c939ae46e83dd11512c0e3208b02959b2b3446884fb119d39a647886c5112d399e335866d11d539963238b02995318f46544e639cc6192c32488b49cc7218c32388689cc322ec72fc3dd1505397620084e69cb718f4437864b117539661e9840e9caf0a4414c828b0fad062e0c58278936b26d439b4e55823604541814e53822a029a6bcc6451af139460688b3316e50d8631e854300f90d7e1af8361122d2f7e0b782d104e91e7e3728bdf0f3d33ae31e82b119d506160c285e10a55393e00387469c9b10e421f84f09c9709041ba83c0945318bc5144dc580a61bf46e24e49901a126c4314e478bd61af2722c1971c45390e29a853d0ada069a720cba90cb538fe2b68536977f034c5df4e3d8b36247271dc38b099e1af25a1c11906062d0c10281f49c731f0c39b4e3791c21b3446e4e3583320a3a31ec63d024538ce1658e2c9c6315cc29d4e2f899a32d229dc5f50a7538b61c58e2b81460a32714c59f0159389e1658b730191389670b87469c4715b429c4e21858a34c270fc36d05f938760178c389c3735246814e0b8572382a70cc59d1615385e231811f0462001a70ac37713ae0af41ba87070515384e36688f09c2317bc2f687069c1f227436988f09c1b1c4437d4e0b8ace1f6a704c2bf1619381e2cf8cec9c0b03dc09e478f800e1e3a59ec1a51a5e17d459e4e038ac6196a700c563106d37fe2cd851c848f075c0ea8209048d37f615f8d589bf70d1c02780f701fe11e42744df9841209126fbc16904e137d61c482869be717d42fb87069bdf068c0144ded82e2329c2904de787061af26f2c221048926de22186e3136e0efc07c80531bc7081c17d49b78886083402989b7043e09126efc2df07760ef412180f900a5178e2f285e29b930b1c4d74dc5811a09ba698c19d05151bf619a833300a507ee22080528367023c0294145862e05141cd863504b607ec0d981910dfa057267bc6c50cd60d6c32285270d4933c62cc87b71811317e16782cd006531462588cf0985315ec1668664979f2f3c408829f10192f3e15b82a510bd2f3640e82b711292e2e2788b8b09cd2ebe33d867910f52df64d0851301f6120a5b6c6970d2a2cd625c8b2a960b08140fb4aa98d9a158c3064a9d85aa255a526c1630a3d282609188bb14120d541b1888d093e218a513c6e318d1282609188bb0f1e28244468a27117a0c2452688b90b3622c433e86a50b96173c2ea88b7116a2a6c45986330d092a6e2da8569179a14dc6c7814d0b312936458867d0d4a289c45e8a09111a0c24526867d0d4a22e42e5867d0b9e314445b4a4d8b96048c45d878f049e092c431884b058622e42e785d5116e22d42c981a30f8e2fb429e4a27944e048c4c288ba947705841364a27824622ec513884b0dc20b6c4c74a27824622ec37082911412223409188bb1172289c43182cd18be20c2513c123117628244468a2705c6263a513c831006e1ecc31b88b512de22ca504c12311761b9c39983af13aa0b7c4258dad131e22f24b1c537179e14e231cc291075f1b9c3314123824622e2178c4a709e1048e1d788bf024622f43168a9b15ee0ebc45f8dc50c72048c45e862d1162293443c867d0f1e0a444b1886314120a1c1a68a3b10960c3c1258dad05e2076c0a78163144d28ee5f583af117e371409188bd0c5a22c452688790cfa1e3c6338091060a09c40b48a27962e22ca504c96310c60a441d788bf1b8a18e409188bd149a21e43c78149032a20c46d682b91476212a1d7c123117a0ebc36688b8875f28241d788b912c6218c1bc8a2692c70a443c78299054a0a8c42588151062024448543af9172282409188bd0c5a1e3c4b1837b06fa001c36f83af0bea244c45a49639536048c45e8a27160a258a513ca09024622f431688b1149a21e433e878f144e1a14056830510961b7c4f482bd0d72319c5bc4a278b3e22dc36f83af0d7235542318dde9413048c45e862d111a1b3c50488b91226048c45e888d11722a6c4d88a2710c52a6e3c785550ac622cc41881631b91289e3c788b5034622e409188bd111a1b3c5268879061218b4458867d0d0a2cd42cd85a9116e2ebc45985930a7a30fc5f64a098f1e0aac15a884b10620584614450783da001a091c1230d7e141c634888d0da622e231dc4b10745141e45b88b90246371445f86bf1bc61e3c369888d09620e8c34c859b0676262c4d0843d116613d42aa83af0a0e1ae423184cf000e2a6c5c94507874e1acc27643af8d6a1adc08f84cd06f6001a091ca9d024622341d7833704e611f465843af8246223454e88b9141222cc4588a4d10f219f43c7884b0a0e0ac41578299102a20c44318a0d032a284c0a7837903b622fc31d88b718d2079c57383af14a21a6c5b689288c77173c4a84507949a212c091888d153a22e450488b31bc61e3c28388bf0db231a445b8913116a30dc31d814f032e0c6c418463b83ee0ce410386968a0f33dc45c4123941222cc45c85551bc6048c45f85071bca212a283c123117e2a7450488b3117215546f18c2915ed048e54e8a09116622e46f188b1149a) (q (ReplayFast.packedGroup 6 0x3f4e424829910c11cbe150827c8853144439784289fa325044af446f855e0ae4405442987e60fd4214846e9f9f08ec64a4fcd8d4e1a8c7c685d51f153f2e1a68f109f4f3e9c47a4fc9915a0f7445e4fc787020dfc0034fc589ce0edc2744fc18f5e3f040b94dc585a637127e1c0070f1e125c39f4b2d9d222cb26b7cd6f02e51946328865b0c5a20fc15c88229f83083c17f4fbf91320c5c42b4b839706301a7dec831116a22dc431818715ad3eee475885314462252296c4fb0a593ee610285969f6f20ec46e886d030e39b27dac8ef0c66234a7d9c877105e229443087ab11153ec60f283029f5f0b541364ecb9d9622527d6c2fb043e0eea7d5c6bf09d52e3e5c788f28ca718f43294f039c1e23d447686cb1131383e7818e0e9f531a9c7d08a571f193e9e437835b11313e9644880af10cd3e8e0ab8a58920b241414f82a310593e8644a80af10d53e7e435835b11293e7647388ed166e23ca7cdc3d500a53e6622f84630a793e5e0f2814e9f2b0924436831b10513e4e62c88249f23237436188e29e273c4c41f4f8f91de173c47b4f8d9b5e21b27c5c89306b621a27c4c1f106053e1e2e589e49f0b0c8473a4ae18b9a2b8274cce99000d3e0e45284971169399e7878e670d45010e12780429f03018c032806113693dfe47088d711de20fc4388f7d8baa017a7bdc7cf10f93de60d282869eef0b7c3314f758dc21a525f8c88711c223bc5f888709ee736b442a885117e2210a7b8c5d50a5d3dbe2ea8980928f209c4a3884280870a840214bdb9112238c5ed88409edb16a45344f6b919e20dc44987c310a13da643e8d6310fe305c4414f678f5621c2227c633089d3d9641d88970f5621b27b1c83511221ecc4334f618f661f5a590cb2110a93d7e449834f10d13d7611d8d3e9eb72dec3434f598b9614ba7abceef1e8a2112785c0a30e0d36666cc8f0a9eab17545514f538cee30c460186a29ea30f4c2c04f4d850e02ec1474f1b9e360fdc24d889e97032e047a688809e9f220c01b88549b13362442a4c07980e22227a6ca5711053d2e47a862d11ed3d2642d82ab1139300e60188969e8f0afc1364e6b9272207210dce6b15e907f630a81fd0c19078e17a82f30436078a7a2c31710e92d160788b44938318f44e04ad390f2218c446834f15a53836442883d11be22643d9886e82b738340ad4f43912e0d3c4364e9d9d3a20d27a0c24f10dd3cfe31b825c9e7b164c11585969e770a64158880c9e73057c0e749b59a961ce400389b51c9d3cde0af814e9e6b019c3004f33910624c442a4f318b5202b2797c199050e0a3c16580a49e5b05ac1364f2b90ce1f3c4364f298f9e225a793cf0f0d453c9646c862f11e93c8e46a863710ad3c8643a835b10b93c7e0f385969acb2b3c6b24f1d85120a1c013819f0e0d3c6e40a849710253c661e2886e8ca73ba43294f1790fa0d544484f1591020d5444a4f1382ae2162788c6a51e1f3c3c2ea85cf11b53c3e46e85df11c93c36114822304293c2e47786d311353c264338299109d3c1e08d87069e0b17346764ecf9d9e22fa4fac2a313e93c0e36486c7112d3a9e7348ea69da73b6c7694f0181fa03fc1394eff90f202744074bdf8dfa2f7a77ec3ab075a13ba6bfc6df1afd3be677c8efb9b3223b436888989df3226c47986d311dd3bde1278ada9deb22ec4378857157a2082779c83d11da381c44c4ef1858209c2777c30f0612211a776c8871dd721c444d88e10f6620fa774ce7911aa18cc4794ee79d261a0a772ccaf04e53b8e61888989dc318c4317884e9d57235447a88f31d56237a76fc867054a2062483c649120d05160a081449c5322144738e2911e53b76474887111c22f7441f4e8f910a23d4747883c99cf18f46734ed79dae221a76dce1311ee23cc36388ee9db3221c47b8ed7806e2162606cc0d10b532fe1d68cbe9c5323b471488569dab21fc2ea88829da7221c47b88f3107e216431e800e95a7218c56988309da31bf41394e699cd23a54368889c9d9f21e46d6884a9d9b18f43294ecb911a222c4498785112d308e1258c229d9323dc32088e09d8f01ac1c64c15830e305275fcdc31d7d358e6b188449b0b36144284ec590e2216445e8abd10453b0e439829910b53b0615e895c9d7f235c31b8858938718f44e14ebd910602b442a4ebb9862236275cc8550da2211a75bc87d110a243c4414eb585ae09ba483c1870e1523f647e886f0526226247ec8fd120d3abe31e8eaf11e93ace46b88e91d6323bc41f831b10b1384e70988f50d8623b2757c64311753ab65b786849d571f3c4764c418c7a3102754c04f00a20d1a753c8f711de1b2c44d4ea591220c5c4274ea39d1a21cc32488e29d03217c4358e8110512c8646e883b10da207c59088b89c271b047094e879d0e23b274fce9f1d4318b431a88569d3f23cc31888589d3b08ec4484e9396de3a4c46b4e9b8c7a19144374e9983d6053a74bc385070e001a74ac6c31cd13a4e474859d11dd39de5e78652925718f446c889d11e224ac4394e679cce39da748c23104521652747c00f10ad39de73b88f69d1b190432288689d170e2c1c480069d1318f43284e8791be22ac473878511753a16428884b10a61e144244e838b9a381a740c23b0b9a39fe2cf860e8e5318f439488ba9cfb1bf4732c2bd04d91ca631e864711bd143e287872910a6) (ReplayFast.packedGroup 6 0x197a86cc6c316a93fe67fc88b4a1af206c40f87cf1031426e84d8892a1ab147c108851aa16321cc7958868a0e322f483888e09e673a4c85888d296cb2d947994d7590a2216c42c8d75109d434e027804d0b911be63b887b50fea1be23b4c7690f5a1fb437c50d18886171a349c6e30d2634aa867c8e110b2226c41f8d2310e143360c3876280bf20ac43e805f10b9425e2bb82d9212d432e4b289d7134943264aa882aa18f154c46e88370aca2292862c2cd1631430e18d885aa183224c51f8894a17f0c6c41b4d5986fe356285ec2930536209a85dc86710d61674436417b842205ea85cc213069542de01380290515377e6ef8692a16b0b843dd50b399d62342858c8cf112220d446b88d11e0b153478250a9a152238a857c34d04fd42b6027804d0b8d42ae0b48ffea15323c44758873214f33ac4204ac39a5e1c1c56187d697ef2fdc0fa509d90e234b44564fd58c8e0f7c7ea4cf784920a4c67b909ca14b008c00f8c64a1470e141c38d36a14315ec672509f8d4e1a8c1a685cb155942763358a709ff33fe44594f2b9e5621c284dcf29112142660c3872ea12f05bc65690969cc3152c730509783b2075411081ae9ad735ac6b24e6b9cd621aa84ac82d19d6217a624cc4910b5424e16f8666a12323642d988ea99ef33dc3b1508f8af6197a846c54b1235422e45f86c31171422645b878f1aa30dec6a8473f800e1cfa016c02d07e5351e121816d1a8d256609884ea8b5716ac0ac89589c2b191451c4cb38e0e38520bcccb302f126b615a89ac931f1b844c7466d8da219b25a1c11f16851a4e3498b629b470cd46d14fe18d962f427d6c6c51fc133ae2a68906942318c467549278656249a3cfc6e50f3e28444c54d358bd61b6c35a84cd0d6e047c4eb853d1a6a08a42cc8e91086e363a0c5c64704f6028404f818a990b155c642403f80ea00fa7b9ce8d1ee53d9e3238f669f531a7c7d44f558c8627c272bc6411ea924ae707892a9c2b34bc72b4cb38e8232ca4dec6431379373615e8e148ca318f4328466d8cda3732797c36f1f5939de31e8e769da7019c79749b98c7a26e24d1c6c51345394674f8ed29687019c5a149b78f763942349c693136d2e663178b989a0b192c682400f84aa003a5b2cdc316c9405e80b8d989fdf18cc7f74fe18c663f8273dc63d1cf52df63498b7c830b13ec0c24ceb893a33aa713ce27019536063688d80982719246094049800e01226ddc63d1b751df631e877c961f18f4587504d8a4a4132725c2c51c9528a62a18a2880bb18f402e40778c7a01da5d3c63d174d1d7e31e875e92c318f44b046578c7a195a32ac63d0ca9243e31e890e97070bbc5c15073872e41ca47ec25511f927fe15e89fe9e37193478d4e958d3e3a52667c425199d25b6372896c9c4b1acc7124041842601026a3c2dd1a8d421e0388073074142162d9851c848f291c0ca8389048d06260c4852aa107175c48b50818716364283fc8bf1112209444e8c7f10e541f653588308aa741f42a9854b107541f6454854d105d41ee3738998a0f305bc7a34cad82d232b2131c6e704c541de0c38802a0eb22d445c88310a9a3ef2838c8ad20e221c2839d06b053a202a838cc59104507ce79e81f30b2d41be16d87ba837b061c0de46698dce19a2836c6db0cbd31fe1a78c7ea0d70a4c14b881098ff093c63f5069a062220a833c31b11014196459884b1062418e18d88b6a0c3213c2ce8852a0bf03dc27550439076410c47240458b3a011282ec6d114d5412e417904b10613ef67318fbca0b72af44045059852a0ab44064dab9b56220282bc6c30d0541566d6884ea0a723bc2ea88f6a0a3234c2ea88d89e6b01a479a504f888617227b1cf6310f9413678785cd11d5412e3c28838a093001c004504788a210c423c504585b6023409b8e50a0872f744365041812e319281fc8891ef73dec4414f6b9ed621fa78ec09105b63352021c3630085385670a8f1ca07b1b145514d859b0a216a7b3c887107e3d9c44d49699cc625a47d9503b8412083c1df501786f60df480b80070d9a002281cc29510ad40de410872f813a1cba730c8df0e52398281ac37b06fa306a819c5bf02ce1482818cf6511b91eae3d588daa05f268434d8521041e0d02816c16f043940ae45a85cd11713b1e0348ec6a0530adc40550278a7e3b32812c84f09e62142811c06900ce17f2810c6df1405407e09b84e8a03b0b447ec4ab389f62aca805c6b90462402a80dc1110236033a80cc6830d0e357c2d48309112d320e0038c830e6d405e1bd837d1a95405612183b8a0273a442ca901183e6148248ac91510dd403e0038736a01b0e2435b500b8716352a804c2dd0781189e7778626a00f19dc351500592521a6a801c89305562142800c69b1d6a02344944fff83e2053a7fec2ab10153d56477889b1eaa221a7fdc0f501ee09ba7fcc8b90f9e22f27fbc4a70d153fd62cd89549fe7376c1b783be989331244224ff180ea01bc3f283dd07e93fbe2d88311165d3fb609b80529fd70b7409d83c29fd32cac34c4fe787020dfc60d4fe580e201cc1cf4447888e14a27f1cb2b0d353f862d88319165d3f7e0f480529523080c5484fdd821a03b409e4ded80a237b27edc2b5056e2022558c883156221b23d5c83910d61eac44a4fd982de2bb42904fd78a2a16d46534fd589fa14a24a0c59b1281))))) (q (q (q (ReplayFast.packedGroup 6 0x34bc6e6873503aa00243a8842f053234c43c34dcd800e2e9c151842f1b9a1e1a4e2c0071386271415a8989855626243c351fd892e048a8fdc3d3005601840328063004a12c43f5840f09061e3c2b58575234e1ce40048c1b1c9e19d426085d5199147e642c86cd10a947de3a0807b039d2c7e2578b1ea3eb1afc30951f390ea1b4c44151f189ce13bc8f7c0f9027947b61668b32a3d71b9c8494fb99f72014a7d0c66f10c93c8633a86a2961313047aa442b8b5210aa552c6a70d462c247d0834d0b962ab45524c0786020bec08b84c89707301c5c18f209397272c77f827ea3d3230446585a31189479635584c123ca1a928f3c86506b6223a8f2c8bd0d8a22328f1c6451241478632286a4a3bf024416d84830cca101478e4f4583321fba65dc0ad1e8a32ea8eec47509cd454625891508ec705f43b1492192423c8435251d38ce619d44624f2d9e5a014a497c6d3121d039e4128297049209dc31b825510820b941748157072e096c12f8305010a039c478831b11d624bc37183ad11ee28dc4448b1d0e8d24be18d855902ae18dc40287c50f02474c5de88e311ee2eec18e85a9115e29a428583cb125d476e34c85bb14a147660b88052a3af05244b1425987a6120c04182590a3d47562b7857511c6350446c51d382ae0c6c60b8bbd11ed47463708c818d2e320434a51cf8ae219828e6cc7501221a4459591cb879e120a891c571224525364d48cf506ee25328e4c135169d471e47688df0e16239a8e2c47700a5470e16e809102762d3a8e0c19b0482075a8dfc06b00ce09040eb89d7077146f67fc88bea377197c8dcc6bf0dce46de48e889ca36b15ac28d51b38d2a10f427851b188ae118c27751af8ab2277a14ec29d235e30f214ec093053a09cc8d7c1690e8d0a768228825235622748d68873053a013c6578889180e093c63e88bea35b024c161848704e209bc28b80ff090546ae16a8b9c9b7f024c16d8dbf01a146a63708b6ca0bb0c5c82e41218d5a1abc09051a798a20e8c07d89a0a34b0a9448751a390b615544b04105820e041413d51a1910e220c3688874a33f0a74410519d82e214724c4c7071a5e262239ec5f30e79466e489887ea33315b45f151978b4a169c37d519587061ae23a2c0070e89464e41682b9102146461c486b8a31f17dc35a50098aa2195a097c12f201145e68bc88b8a31b2c2c415418d8bb206328c5c14d034d462631e88e911de152456b518790c60a64425518590da0a6442a4203840607d20c6c18d00f90c2e1a8830aa307172c52d4e3399ea06748c08e33047d46060ce8e3e9a4f21bc1a78d26846f168411b517f8ac2158c417516f853e243a8a6c19721452dd606b88ed22de234a06bcb7501ae20f28a5cbb311da234c2ad88a897672ecc8a588aa976715548a64903853e240a33dc67b176543fe2b490fe931310bc4c48c1ca2fb202449c8828a2f71f0c41d51798c9621b28bbc34f0615245672d8914a2eb0d3c5fa4ac58d322b1434a4e619cc2237a8abd157114a158446e51738a0e166229dc19d0a7531e663c8ecc833f0e240cf828ea2e31f4463787cca2df157441d4f3b907e16a441d4db5808236d247fc8d713ca238247ec8fd11fe215a526c579149938d61c48e348e1f3cec387880aa2db11d422c84e90182102a8b5c56b21a9457e811915e96bf0b745af444d90b211344385169842617128b3c8e909ea235a8b2c8550aaa213a8b1c62f0aaa3a228b0c85310aa2cdc42c515f822e1af25fcc17117f1457636c8c68a2b7158474451598a9e196a8abc5490a9e22a28aac88b055621228a9c54922a509d604882749d2f001c0f58e9705f5454e2b088a4958b2bfc5625151800a1a628a7cbcf0ca945362b088a2a297155c46a514991de155446b514791da20f452d8898a28b156c2ae882ea287066c71f4ca991da234c42a8ca9107545062b7906ca27f0e246f5478b8eee0a3a39ec3890d791cee39a87370e761cf4398878b056628da89ec2a7101144ee18b86868cdb18d4336513989f6304a89bc3591876319289ac5cd009544ce1a68bf4a03318cc80c51318c6622ca84ac893112e425444a512f859a255a896c86d18fe22e27b0cc1d1ec23642895c893111a222c4168c1510bd44a616f8956a24f236c18d885098af17bc62b512587ca43fa891c19d059a3524586512190ea220c41588811c0e221a88fc5ef0b31447616d87c6a2370e146f551198f2e23da88bc89b06b621c288ac45f08c614d2889c8f111b2155c4574bf797ee0c0a6d0c4751b414446478884116162362887c8a90b9e229a886cbff11b12d860278b60a2170b843e3510988ba11645275107a1fe275c4a68536a20b08c42ff4029805200ac29c4da187c63682758ceb111ad440e7cf8bf4a203213c1248866a1ff14e46a28534a1fb117422c8534a14714dc23085389a870e1c1c28e972146403c6a58c1d001216a46a1468d9d261a3287dc2db12ad43e6478889d11b21e6c47b50f7a1ae208a87ac4fb0b1543ce75388f711ae23bc44d883f008a23a2878c8e3113a21cc42d8d21108143be1828b2ea19f433c47b4ec59d8a23da876c54d19d93ca67948892a1d711dc5c550e9912623746768836a1cf11d427450e5a15a42e2871c7770605298e04e8a629d8b226c438835b1d894386170813b19d1437e0f48b250b2d437664d90db8afe) (ReplayFast.packedGroup 6 0x306c003802b1a5e14fc2a485390e71094e00380090016306c20787211a96060636687508287001c392800b18360094260800700921dfc00d87450016306c31e8a57209101260058c1b081e1d42014c7511a95009636390488017001c004878f001600a439c80251c9e1b2c36185d51a6e1dfc00d874509f601248f5908d0e7d012600380090016009472786cb1a6e3074024849f0f0d0126003800900521ce42a6800b004a393c361877f0d9634dc00d8f20804b002c35f865f0f1e00a439c86470016001c00487071a5e14fc024842f0286320c3eb80250e7e15ec2ba8c1d0e6e061c14a815700fb06dc304807c804b34bc383814319061f5c3c780290e72001c01283dd21c213820a1c0070052002c35f80091a6e1b443bf818117821f2c129873f05e22ba40a1857e85e31e3c014873900161afc2fe8cd718f5094e003818104ee2b0c398800b1a6e012421786bf0af62f4c71c8c1c8303001c00580091a6e1b443bf8049085e0604129427f926a476a129cd370fae001c00580290f1e1ce435f840f0e620e3435c84bd12721f2c64d87b31839060629f878f00521ce400586bf000e00248e8859b03020cc449a89a10e8a1cdc56685cd12aa246c39a857b0e7d060634c84ad14a207a459f40498052002c35f800700121c1c8658a9d1a6e1b443bf91a900922cfc2fe86b7071a29042568698805300a472781811a6e27142b88c1d1a462a742174181800e002400586d10efe2aac0c080291c9e001c00580090da21dfc2b88c1d1a4610bc87d898e830300a44ab8e4e8053001c01590ff0016002436586c3005234dc3bf8571183a001c39b8721085e002400d920080171e3c0058e4f000e1c1c69781810f0e0a3c1a683a50e4906066e68d370f1e002c727835b074a1faa005c6db000e002c39a81438286326c3e541438f1e103c331865f059a15ec2b887d71cc61cfc531873880171e3c3f586db1b9a34dc00380090e36002c3838d2f05e21ce432381430f0e2b0c4b28731085e19f412582a70f86403c5e9866317821cfc3e5802f04a606043158635131e1dfa085c0d5024a0d4c261809b0215060615383070a9a08ec30e84fd0a4e09fc38a8181098631ea13fc4690c29094e2a68a608287001c00482f10e7215343c786471b9a34dc36d871b0016061c0a1809d013e02843e58659085e2fd41a683570d6e172c1298c3b09fe3272129c6470a5d050e17887391b9a34dc00380090a9a1e3c11d840f0e36002c0c3829b0c8e06dc13e827f0286094c1ab913685e3373469b8007001208ec36d802b1a5e1dec87f8d310e8a1cdc2ce8e5d0536348c21790fb0cc62eec3e5873f235e054455c8a7b08ce0c144c782731a96362c1788a8c9cbb001c01590ff0e6e34bc38387871586259439887c3085d373672e8a9d085e26747b085711b993d864ce878f0e723d842ba849f0ece1cfc3eb8c590f953d8639c8a9d085e001c00487371ec247ac60e8157182e0c6c3bf801b0e893d860038739133a1e3c01287071a5e1cfc2bf83dd140200543e58af50fad39763c78e4f000e103c1d782c905c21f5c3e5809d0eb21c92584c6751611373660e8d23800e00ac87f8737001234bc3bd920099070b2439dc3790519138657a87ca8857172c64e440fa09213843c7840f0e7e10ac39d84990f961b843738d4b1a6e320c3eb8007004a1c1c06680910106201c2174c83800e42da403c6350526201a39dc42b0cc61382215c73b081e1cfc2708007004a1c1c3c784990f9632cc16d82e3085e3074215877f09621a544d0892924021cda215c73b09c2103c39f80070f1e12643e58bb11a6e0b8c60e82db085e00ac641873921fe10ac39b4c83885e1384207873f000e1e3c24c87cb176234dc60e8bc10fae192c38380251966373429283dd030e3d8486e8bf5069a036c54187451f822c9429083d50ed626d686f80528e77103c39f878f09321f2c27086db1c9e197400380290e7219043738d371a160b6c17187d7085e348c60e440f89c2001c01580251f861cec32e840f15560f4c36d802913691cee270800717a6423c5dd8737183a1ce472e8d4b1f021cec2708a9d24051cee90387cb1cba352c7e184e117a6001c5dd8f810e6e320c383878f0e72191c8478c1d052234dc368873b21961f5c0c3809d1616172c85786b68e77001c172873b04ee2b0a903cfc309c22f4c72e8d4b17761ce48478c1d000e1cdc16d92039a8210ba72ecfc309c2001c01580250e0e39745bb8c51240a263c1978b2b131632cc1a04e5d89c23f0c32f84d1096213ac72e84830186263a900c31b0e893f0e0038fc3216e1e1a7e1c00709c21eec39b87c70e7219942bd8c1d1f863df47274fc392ae1382645c4c119153c865ee87448e9b055c0db44e1800e002460d863d0f1e1fac2708e4f0d8e13043a68f209967023c09b80c889c3306c00380090f1e126c3e59201004a00ac7e18dcd0e0e480c2058cb309c20322659c091085e32cc4dc520598a212c410983a2a407001c0049201004a1c1c1e9847f0e6e0334148890e96ef11dc5bb5201800e1afc36686d30efe34dc62884b1027646cc4c551ff8122033272cc6bf1d99373669887390a7e001c0158025001215042a5900f1cb21cfa698c53f138b001c01447518c5a270c3a889c51a6d1d4674487510e72248c82447518a7e0a4400380250e0e)) (q (ReplayFast.packedGroup 6 0x18aa927c4b51315433612482952199493646c8889249722743e18840a49320ac1258826a48f223c1aa887aa48318dc3154c119822213a91fc6b7023e1ad2864d0c9108948ae1be83be9ed703cc17e4baf975e220433e88c49e7f22d426088c281d303a446046099aca18247b54a759aca3dac53a893b104e3cfc41a4a759086219c53a8828931b1b744c64dc98d96296a6bbc43b009e03e46bb42018c7a209c318922b17560a445d482b124821b9441f86df108200dc415923f101204ec10083051bb60c945068dc9050e036c3188303029a089c0d48bf7083e166c59752458eba20e2100c3b92486080417d52439bca0a1a920c8090276209c318863d247e0f041de820b1bca18f43188287247f0de41b68841006e20aa915c827056220245d58ba9052248ac42086c7107548ae09d86bf06f20f0491e883f0d9a20ea501ca030ee648aa91ec37914421dcc35b84cd044a001a91dc8f11106231c4cd88b8a47311f434d5237866e48d6372869ca46708ec918c2b3073548be2e58702a45b1b849145137867e44da915c4cd000d48a6636871b008246a2913c6e10cb141d68159074a44b1b2c55145a18c3a186c2d081dd0b15488e911833d067e268491052238dae487a910ca510745487e34b86990b7e29428cec5bf233948462669210a43b0b6c619521b812e1d6290cc2d90f75485e16c8b32a42b172c48d4245877a0f0c1118244a42715c46725211899e001a8ddc61d123538ae30f861b05e5117e22f811d000d1d1e1658e2a8b8722243a38bb50b86058c84291bb0a39170e4448bb504aa170c90891bb8b3646ec47b52118a3614740f987af241f1dac22e85948b8716cc842851b03e61ebc3b5845d0b8542462c288d90e8e48441d6909111ed0eb63a39211119a19bc1d6920ea42307c428d92070ed6331a907c89d0b3639a448e520d8dc22f022ebc111021e0a3a223c5410bae111c30644f989e613e40c8520b874a22e2234c06908d148264a5888ea40f165422e8596a40716542cc843708410eb632f8665075a0ecc58e51ff85b647fa900c2e1130d47ee034806b072547be2bd8aaa990b3214460418d8c9206328edc8a9115a228c3e788a4a35f0c0417d8117072945661ad83a4a26f2bfc34b5133870e0e140034ddf9bb61b8c6ef50ff892e39ea85bce671b2a427c85b50df9de209bc4ae8165068d17a60f8830086cb17a41b2894ea197053c17d817d22652936031825387a629320afc15f04a63cda62ac10f020117be62a881e8467001c0d085070bde08ca857cf1b1176208424c88aaa0934124410806307ee05a4455856b13994126824856b1e35423608784e89f37147428d81711f3541260318f1b02d22732807c8250b9e20727e1cedb1d993f0623386149f0329442738c6d0d2a3d8e21e85c4883f38442c98017083e001a6c7c56d1b611f2e2f587cb0ef535ee6bd88c08b1f10dc6c7858e9ec32dac3424f2d823a33a2790c371000d397647a88bb0eb22322727c05304863faa71cc86d1b9b0a9440f4d8b96fe1a8a6bdc555118d2e665cc8edf0ca934be1688d2f066e348a6a9c6e5026635ec1de4d4b8b9e23b269bc8c1118a34c63f388c69a5f01942208443154e10f46978063032e05840a785c10b2214dc29e857307ca3e647e24d2f85a2348e1368cd782c2018e0308062990702743ac406585a22e7437e8f2c80c70194031800698771b944f94c2f91ea23244378885117613041e24c1d9e363a222c7c58f0a69306e09d8b5e98131b944c583bc974f19f44584b4d90fe224c4348b3f98fe206a561c8c10ab220ca55ac8d70ab220fa552c6df185929ee100824494c718b47664a41a3de139a4e2c49b0cad26260a481a68fd729444fb47d78cfa223a29dc389071614ec00347cb981216623c7c01f0042200c3ca47878ae200da3bfc2d3066e0ef23a8c57913dd1d163b986db1aa21cfe00384cd1aa50cc664089a1096e0cc434c473b90e6218c58387828e7315945308b4d07e51cde260875d1549137e2ba87bb07a62f4c64c841309be2ad4241443f8d2a146c21f89928e6b20e4166886a8e63181430383a08e4b0e2c003471b8d3212dc58846098c5613cc7b145279d8e1adc23186b889c3294423e8c5a895b0b544c342f18dc20bc2234c06b072910be1d288c6881f146424142f1865a1a5c34c84ad040e2942015c00700563a5a0c0c8a30b3a229a015c1eb070a009619880db0605001e003800b18360054727802b001200a43bf80251a6e1b4c2344025804a403c00380290f3e1dfa014c0070012002c60d840f0301009600a8e4f000e0024178802b0016306c207862f0cad00560058c1b004a002c60d840f0052005460e800b1836103c2708d370e422e9c21744e1802a30740058c1b056a11a600a8c1d0016306c207800700ba269c80791fb0e7d00ae00a8c1d0016306c38380071a5e0ad40158d3686af1b5c1d18b350d2d01262d98c2e80570a44151873b0f0d00560058c1b002a34dc1ab8d2f000e00ac234900f1c461ce4270800b1836103c024877f23f6456439f44e1802a34dc0d8800b1836001c14f898888d3002c60d862f000e005469b840f00121b4c1788e8886af1b4c824427f84fe3202129c20103a5005600a878e82870a9432b40158016306c20780070e0e34bc0a18e4f002a1f5c0048253085e0a644b082f18016) (q (ReplayFast.packedGroup 6 0x23c42a9842b085e15fc28986db0aa60f5423d8c9b1076154c3f1886d085622a421788dd192604dc02988b907ba002489c88e503ce481c3b58f1e992713ac27884cd08f1157e39987e310da10ac217869f0abe1afc7538c9b0a7e237441d857f17ba2ba4472455f912e21b41ad920a8aa7154c47792010aa623bc2af8ddf10aa1f8c215842f112e21b441d88dd030e19248348bf51b5e1b5419890da92b712e452885bb12833c7c0f392070841154e215855f16e6377c42a87e310da19fc31a8a711cd2154c041848319aa129c1708897062e1a2c4a08a7e8aa7157c6ef88550c6a1f8c436883b052a10ac5b982490aa63354170895a8aa7377c42a86350fc621b42af883b052a092404785530ece256e64988968aa71f8c21788dd1bbe21542af8e690c6a10ac2a9886d107621547db8b250a4205444ad4e699bbe21543f1886d085e237441d8187085619242bf865f0e66225c5fa86db1b5d29c6477866f118d157e17187e30cc62ccc45c88c70abe29c4477455f8d7e1b8c36a855e94e3377c42a88d30c6e10bc46e84f30fc619bc5384ddf88561f8c4d1893a94db36fc02949a38122242e485806292772dcc78e47e391721ccc94788f1085e23743238bc1118e1304906889711e21afc167842f216e48ea346c0911de110ae39990a10855157e4788f8d074910ae3f1867f112e20ec2af886d14da377c73488d31f6a10ac34684a723be268c42a442b885e23742a384f3069a1afc21586b68d1b39a43f1867f1f6a225c2af88c70cde24ec89d868d10a939a6536857520d9377e41d842f11ba157c4368187112e45046ef8bf510a9377e87d8a6c8d1b0b6c837867f18ce02448ef8305195e25742218435198e1a32536c83b085e23742af886d030e225c8a08f8d14da2fd4837885494db157c7c687e30cfe39a4478842f118e0e947fc49a385360924536455f927620ec3f18d2d13462154167855f195734641c186db0d721adc26784cd1a89157e4698157112e0a9c18b842f11ba151c5e1859b16de0b3c217855e934710bc3f1867f127622e416788c70cb21afc8a090fb11e2130485b493b927623c49479141085e41a249dd141085e41a43f1867f1a5a3ed48a088831d2a36b442a848705b6225c4d184a70122437c24184051b7d1f8e47787e3244e21523f1c8ef0dc223bc8508255228210bc46e8bc10cbe21b429f9069127609fc477455f80c607c490385950c023f1c613442f9956473c20fccab0cfe4a44909842f16e6377c42a82db243a024478e91ff1b7e2a2c469855f1de2028c86f84e302a2120c3f183c7132a107c749850c9bbf32ac6ae929111e219ac44b86bf117249d44698569118e342c2608dde885f32ac6ae92910d7e23c445c856f1a163e3421752918dce32aa943c1570c6e29fa93ac897242620ec153815719561afc6ae928911e218dc12a8f4f117219ac18b88c70982377c28282cf1a1614fc5e1859b16de018c0d181f1050e481c7e351cf8dc223ba655cbc110da2ec444b896f11a6198c14882e305b620ec42a82490c6e055c60088ef1776157c943863723a209fc2cd8cab11c935763b386db252223bc8e78bbb16e625bc94a88d3112e20ec93a859b0d2e0c14949886d1aba43ec42a5293a52248344775275a52223bc949827724e94a4e36d91cf17762dcc4b792950abe234c41d8d3511ca13d45659292a52f116c4a9529591a618dc5e092939e3a2152948c6db118e19fc337928f12de34d44698fb50cb2239442a84f514e14a3e36d8bc0a2f3247444b4a71a2f229c4436528d8db625ba945c11f220d45068a0928991e2190c45c5141a282237432388b8a50f1f0c44151418c7a450447651d58af623c46ba91d5108144c689888bca50b236431988f6a23323ac88c88d8a0d741ac40688430552217a941c84706b6216a940c0ad110549fe373899ea4c7013c57f8fe292170b64485526181f6083c13583409bbf02bc436402b975e29f431286d500561d346ef8deb2421473e17191ce9bbf2ebc53e86250daa00ac5b1d0bd0e9b1ae44ed918f070e001a312cb8524c223a2015ca7d175e1b54198862514fa236c5d786d5004a21ac5b1889505e2214c93188d10e9a20e48e8927d15fe00ac1c38385027a001c8d88e2e8e9b08ec0c3854d05261d32312ca7d175e1b5401292630cf2230c43285cd24b649ec64d88c10c4a20ca015cbaf14fa1b5435c86b708c6408c015806296c71b546958b6306e6110c6ef527da142437285ec385242100961c191950d6e118c81185fd0456009457e4a7da3a623ac33c88cc9277192444b88551076239485e8249030e2f7427d88f1127614ac36a8a7ca4f71b841985271908e092493847ab8c5613ec3d58880a4f308b40d6527783e2053c28a9206a4eb483443652738dc2326a938cadb112949be365926d8c923dba4c0c6490a4a211c42d8c0f130149ae1ad86cb07353e467c888e0a4d3426c44d52679cae2382520d1b108ae29026bbcd770877044421d526590aa209c7ae884ea1ef43dc412513da4ca204489e880aa4cb499415682a91059499642382b3104d35de21d8d770279498e463867911c9498633c88caa4bf17c42f98006a0e7474c351506ba0e641ac4234dc78832371a92ec89d0c86223292dc98f0cc549664058c7b1095495e4288647109549563e18894a4a730544255251959a) (ReplayFast.packedGroup 6 0x36e4422516fa536221443a88830da61b5c8b79191231e217443f829f1d6e488c5ab8844a2df4a6c442887511061b4c951882b233621f4952838922de2172952c8851d6e0a7c155885d1bfa211275bc8831d6e22128cdc82b0da61b5c91188450556466c6f58db910fd466e42286310d66450c8cd52a3a536221443a88830da60ad49519223108a18c43be52a390ea220c44282b51d6f1b4c31e8eb6a543158476651f3a536221443a91f3108a18c4155887710f2125c43a92a1110547ce94d888510ee21e424b91f32446220c8b1887ca5431b4c32a5081a27e48444ed90810d714a6e36b929b10fa2f4c25883a30d324a7e4d085bd253b03dc649529b89621b5c2828ac521f6496a646d05f191a2eba82fcb6b110d32362588b7f11121b5c34a801b191a4a549104c8d8b6621f4646888510ba4a6c441892f10e9323682f85b30b361b846468eed24432dfc4444c8d90ea32341c7505f90ea16ec528888312521afc36586d311122214776871b24421acc82f522196d6221c4418cd3108a21d4910859b0b6621f464686d3110a34d443f8955253e20aa646cb6b110e4a5442e887d0e360c144418cd3108a3234415929d110a34d494fd27d24b54a76149890ea4431c6c91082050b294a6e14f801b10e94a661bc82c507754a5e0b68a509bc3378482bc16900c52be61ae8af896f72dec44488831abe415a4a6c56d129a340a94ac6d71aab1cfc6aa9293a4221ae2948c6cb11054a3e433855510d93e6e5928f9aa5071b7c5ae52759a5e2f8a935c17107a23712933cb0911bd496636a86b68e6f190c39b4c018c6a300291dd25910a133de3248cf6959718dc56551e384ee478a03ec54100f9143e319850e93bf431c4ef513b8c6e44ea904c29324d5111e27984469ccf1a7c7334f338cfe3cca767d08b1d9d4176153905ca2bf04648af47b78da22a3a022c6cb008919de2f587b686cb19dc1b2475d8c861d722d5c5410b55473e3218782a34f12c48d3418d8a8206327d5c5eb0b25277e41b881b114a23744ef88929a1336647664cb58dae290465a4bdf92263b342a8883a896718f4684402d8b66103c47988bd005a208c5ef8d99237221c404e85b3093618f459284b3097a123a259c4b31b3204e47d54bdf8b66103c01688ef11c22c942da88bd11e6208c24d85491b7a248c328889b1d3e024c5ef402d8b66103c479802d164944e636f9138a3731afc76d91399aaa280a7e7c08f09660f4c241402d917a23bc4708549011e12cc24183d3115a125c1ee802d012e36ea016c08f0966120c1e3802d19653d4e46388cb0d862332599c85510b62144584884a881f27b42bb906d13da15dc32f86bf16660b7c8f6840f0b66166c2828d9521b63d4c42d8fcda122390a7a9cf531096252c4464f539ea61304904884c9ea7398c7e649ed93da473c8dc85b30b6a2c9489c89ed1f9e170c91d92670b6a2c9489c89ed247646e42d98fcf0b8636542078b031d9e3d4c260884d1b5a21ea7a9cb031dab1a8c7a98ed4a47712cc0319227247613a423c845108ae254a91dc1f1247603c406c82fb09a2385c94b523b9f1237e422d8fc6a44f03dc07685e8a373127c4f651ada37622f27e7c6bf1d4e2f4c7e750ed8012207a2e1c9ed2272103c42d85b311ee36542cd85c312e63a9c8db45c38b3616cc47b885b1b2a46e21d6c5b311ee15d41d685c2a16b273c46149ed93da43b42ba83d3216a46b2876c9ed164a16d47e7c6e70966348609c8bc493db16cc89c8d95081e166c75389ed218e34849059117236e16cc89c859b081e27b48638d21222e3e347538ea31f16479c2ea90ed0f062232690cea71d46365486790f1244e3a8c7e788dd10aa20ec690886c9f9f43c491d88291f9e21a291dc94b13022142878cea321e1489e60186a493db103c4f68b24a22f445c47b520ba506210a876c5d506b643b441449ed87a61eec4f682e480171b746a886b50d7217c41be800aa4031b744b951df81b23e228e7cd2d0aea0f4c8d6c033173d46ae04780c8a28322f44118c59115944e62078b250b6a1b6c3a28eed0e7e255c2598bd305ca437e09b8c928e7f35541c5873e9faf2dc4408882d0542217a7d9c23b17453c0636d8eed070e0e1439f440f881e2c942da8fb30aea14547eb865d1e02324c07b80f504e541160b4814e9f6741b42074eed8db61ae435b85f32421103e77685b5081e2c927b0c4c110c60d6c446440f812612cc2078ee49ddb2c948d58b250b6646b4753829d0126166c25984df242e41142418eed0a2614643328ddd05220c147b0861d1f663cfc834c869116a206c5c488a49f673a8c863906915a63ecc2ea891aa1b723bc47b88bd11c22c2446550b7860a3d821e1c8c71066205c4478cff1141088e1e18223077941be2ea89209f6f23dc76c8643117927f662b89fc9e3b202c6d6880e9cd314540a741a183421fca721c5c310b537e67c48e1712a5377e09d84e893fb001c2f689fc9b5f0db41938d2b12fa1a5a110c2870442280a4bec443077a0eec07c820d00a51f2e31e855d12f91ede3db87ca99ab3914721496b866e34bc34b47e3927a110c34b408d811a27fa111c2231bf1157e69791988aa716f41ea84b9088910be26084948013231c3f1886d0e6610bc46e8649001241b44788675117213044b58fcc8013157c478800908570b8c4ab40098abe)))) (q (q (ReplayFast.packedGroup 6 0x211421c83591776442c35f88751632221c82f8a8497ab054461e4b1980be0d64579c6e117750d6602f83590d7e2ec443a91a125222bcc444435980be05d421c835917620b843718c33110e417c75f8d5f0d050d6643a885d00be484c4158175108a220c11d8359110e1b844b7887d16322224022920911020c1438d4b1980be2bce69a91f286b3323421c805f2276288c43e928d111105d602f817506b2484c348d11d12750d6634882d515e646841ac4af380be220c34882d510ea0b6441584b10daa1b84636888912de2204022887c86b305d434882d500be221c1ac856920da22244418c8d10f61cdc43c4ab984d205c428c8a699b2e120a4abd0570a391d5e0178a6102fa1fcc2e590d886b3323421c901910f904961ac8125073d1a4602f843912ae30cc331887d0dc2221c3198b7a82eb1a4423f805f076e0b0c138826f041e327c6198a6902e90ede16187c724262f043468c7516e6083c6df8a8b00a60edc3708ea88d230b0c02f875717820244348848294d30b0c0d18a688eaf12fc02f469180c611f46f7826f04e22b9c34881651b4d12fe1618ab88873017c25384390eae0b0c25f848301222ae66f78a69850e2f5c4b244bf80be220c21c875713561b8424385690ade21dc891882b093e21d41eb8ea9148a31d40a884be8eaf1d5c53488788eaf21143ab8b3494d310e424f888700be46844228875110632343cd887d0ad241b4444887b239e172c501cdef0fe51d5e21c849f10ea017c4418c8d1a1648342b488870f3621f221cc87908721b9c02f88830db6222435f8c8d0e6e21ea21cc85d00be129c5dd865f12de198c43b8571052220ac3ab893b1922203c01788791dfe126421c8ac9090510e61eb804f08722e2a3abc84500be197c2b8882b12de21f4441875713b7222469a90668eaf017c4b7887d108a197c2b88d631056198c148885d11061a7c3ab88870636220400d871b10ea2e0c182823b25220e6a3abc87900be197c2b8882b0cc60a444b7887d0a7e2eec43b8883191a1d5c3ec8d5f0f362f0c43a831d01d61ccc4078eff13b610b453449db89321d6460f49cf863621f239cc565157105ce0a4817288570acc017873917aa33fa214c6e7177506160c2842880bf017c24f842a8fff15d44f744bf99fe203a215c879085621fc44186db11121afc584887a885721fc215882b00be220c2a68bc1097e222436a873f11021734890473f8e7e3bb225fc87b10fe220c43a86cb161221e202fc883085620ac4e7887510ba0a6c25f887f0a9a061c02f84df10ee24ec3ff880e939f324425fc87f085620ac42e8845139e222486688750e66203c02f86e717a612fc43b49cf8db610ac415885d10fe220c2a681870c92017c5e98877139e1d9c43c83dd1b5621d44228bf5069a3bb24e7c05f17a621dc4ed885c897f316443c442b885612fc16f887510fe2174324805f0aee220c646906d11122e0c4e5c6cb139d12fe25f86bf10fe10ac42e86491106323436d86e720de222225fcb1900bd10ae8f6805f80be12fc897805f0db612fc84788771396217421589db901e21fc32488791dfe0f7457949cb897e44a402f44bf90fe20ac25f89cb10ea127c648885d108a192463549cb80be12fc36a86db10fa25e44e589ab1089272e43f882b10ba061c324839700be12fc4ab82911406220c4ed8eed069a272a36ac6db24b512fe02f86db10fa20ac3b390fb178221d4422885d097e221c36a8920897f3d5c943442989320f743238491097e026c2144a0380be1afc32f887d0afe1b544438a03234131ae14a81871dfe200a02fc88910fe40fc443887f11061754529805f166b1b8492d405f90fe4834215805e94a71b84399925a94071b744ea90931ed1276e43a88810b9a21f42ce918c8dab1b540a1801b252a197c38d887510ba15ec182882b250e211459a8c6c92431b6c86e442b90ea21fc64688830856222432092910baa276c443920d1241276e43a88892522220c444903f0c8217548f68b8316a926ee37089939782496a4bcc88309af221c82f879a82871b5c44089790f3e21f427a88830b3a264c61b837b10fe21e42a08143110a1d9c35c880f097a31ec43b91eb10562a745658844828725e4441879f10fa264c61b887f0dae0dec033806b11021674529814310ba40346a289bb09ae1a641d882869377392c4dd90c88eff04ec16383c0828725e44c98c3710fe1b5c43c88830f3e21f42a0837b1102167427a8143101e04ec3bf8a03108a09044ed4a5392f21e7c43e8993186e21fc36b8879110615041bd88810b3a13d481086bb10ba08945298a0382761dfc1e0884505ba276e565882a932725e436b8a03242221744c989db110a21e4441879f0286203c09d86d718d5294e4078143893621f4317887f0a82050a4edc6d70ece1ae4407834d10f22af44ea8844932748444ed87731b2125e636b8875253622148f9888322de48444bc846708ea11dc6c88a532446463c43f856b0d72264c08885bf14a213aa529d211110a220c36986d7110221f42aa859d14a61ad24bcd16f24224a6c8f988791106221443a86d7232221f4840887f231e3adc4d682911056139c7c084b512f205ac653508190fa220c44285550c5e21d436986d7210218fc42e5191a42221d436b9223231e21fc2b590810d720e3408884ed096e12d44d08992a31f) (q (ReplayFast.packedGroup 6 0x494c41347d78fae25144248cbf108603e436d8cab21ba202c6d584bd1712212a3ebc07f128a1b6c65f8c7b01f232ac6a6927d1b5612f43eb4ad1918e1e6c44747d79cc618dc279805f0fae2194324862a8faf13cc31b87d70db6198c148834f15a2227c63e881295a318dc2798db3174e2b426d9d2410cfa2e2440b47d78fae2b4442f4dab8d763b1c6bb4d4d928a41b407c857e928b1b6c6558d4d24b238bc91f800706f6097436d8d4d24b248fc7178007045225142cc4d4d9b2241b436d8663052214fc65f80f91956017c03f8ebf1b563bb435a874524220b940048db31d4a20dc41f8f3b09e62dac6a64ea58e8a1b6c6558ea51d6e2dac3cd895511253ade4aa88e09d4b1b6c73187451956017c2d488e111363bfc4384db390b23adc4134dab997e31ec07c8d5d8056398c5668ebf0c551cd67498acd1d7e1cd265fc0f90db632ac02f807f0e7e199c0158acd1d7e41b433189730a7e0b347498735997e1cd442c4cbf997e353485f88da9a9b142c4aa8f130f3620b265fd17b112d31ee36d8cab1aca199c63d4cab8d6e42f435a4c7b81f21b6c39f840100be092c42c906d0cc625cc29f82cd0e6928e635a900d24211cd64238b8d24c903e636d8d351b56017c07c861f049635944b98667108e3a4c63d40f99a6a00ac03f86db0e6a25cc33380f910a623a451c88e48ccf38bc91f900d000d03e607c86db0e6a25cc03f86671a6a3afc7498cab108e0c6c44b4cab9b56017c3e18c7b9b56017c42a8d3910b11cd607c807f0cce34d4421886b063621b2333cd350db641b433185710e6a20ec4148973178220b46d5805f104e18dc2ce86d51a7220fa07cc07f01f241b42b888271a6a41b42b8883909ea00ac31b88310c9618aa07cc0f91b5634d436d8c7b1956199c35a4cab9c5e12c46be8ac498f706c413b8dab00be34d403f86db0d6a198c9088aa505ca357418d925481f31b6c35d925920da198c29f829101f2199a55fd063117103e603f8d351b5603e402f4a398f3622523dbc31b1189199e75c885881f33a4c5658a3722cd01fe36d9055109e01fc07c86670d7612f445986630ece480414882df1032219c41a809d0c961edc5dd8b8911451ede83b88ce8ccf172c07c8eed00fe1b6c8368663240214fc16f8867106a3ecc4678acd193903e603f9055109e1b6c1a6837306f60de41be8d6510ce001c07c91b1027620646a688b281f301fc1bd921100160dcc02f88c10c92415442786db157e3afc46b8e93061e198c7fb8cbe80ff415442786db112201fc39f88d10cce0e2490880f9157e235c33688d281f301fc33383890716001c90890550db61cfc44888c10c9246c422b88d309ce129c07c813d241a3afc46b8e930da21a0a333c07f0db62f0440c86db00fe1ae47d984bd1166233c63d88a30f6e0b3433347b78db601fc39f8f330daa235a200c6db070632ac8ca86b7059e133c90884cd045636ca03fd0550db601fc46b906d0daa318425892050f662b141a08d35026e023c86e84f10802120a3d9c4b10db6318436a866322a21bae1978483018646ca324c02b0cfa3c04646425d89622b1203fc8d320aa2244460866f1d4a370c368807f1a6a3ab203fc8d30da2419c02f90551b86213c43382930f6e230433791010f5a233c32487b315a2097412d8a3900fe1baa833d0551b8623043378f011d59415636d89ab0cc6219c16c883511a641546d58f012166233a82ad02511ae324444888d30db6198c16c88351356219c668805ea04b43ec36a501985e21b6c64889ab0a4e46a487d92110d6a35dc7c08af30b7617f20c2d0c711ba231c40f87b91152239441d8647030936ce8718db29cbf397c4174fb7a0b2202c15088429f671b6c6f54f6998b221aa77fc18715a937ae6f592929d731b6c8368571104e198c1488dab00be48446f58eb790aa0dec1c488471d723ecc4214dab8db61d363a6911b242136462bd906c928f212c28288450cfe36446ba8851204a495c8368f010af62e3441385411b56211c90089469b5715047ae4d91908a15bc5dd906d0d7e21346c8885b181a473a6d3c3a51099364642d86430cd6018c4268bb78982427a313cebf1ac6017c34f8fb7176e16a424f8626976f1a7c5db90549ac71a7c9448f4e9abf1a7c423925d006d005e00b8063198e07c48848fc7000e39545804185805e0612635cb6f123931a61608c66987b1ecc02f4b7ba42232e259dc4ab16752c666cb89f8950f126c5144a85892e195a50fc4a71445273e24e865692f31b0454c45a38b4e168c3b4488186661bf41e78a6886ef0dd41bb800690ef484435d46618dbe287a26bc133245510e63188e8886bb35241434359898e0d7435341758dc2198202fc05f06b215a40ba884509ae21d421c906d15562224511888686b3135c43a8175108a10e402f83590ae221dc443905f20da2a1c444487780be0d642b88aaa86b305d46b1882b10fa0d6426b887502ea25e4422435986b2203c26b887500be220c67f8af310ed135e0ba884500be135c3718c691106267c440882b139e276c02f44d780be135c4edc5691339135e441805f24fe21f40ba8845110e017c41584d70d86276a26bc175108a221c2d4863520be10e4341435982ea211421c805f06b20b3c5e08c3310fa18dc26b8767130e2dec44344d7908a21f444188750dc2135a1acc05f02ea) (ReplayFast.packedGroup 6 0x229c41c88db10d60f740c381551eb232aa0aac86b187a225207cc0c701f222da063c00b0db6000c5e0866305c241b42ba896f1e023bb420785271d22031a07cc00b0db6000c5e0886320da15dc418896f116a33ac004407fa0ea22da001c0030db6198c1d59211071a0e144c6822b00fe0ec417d407f80060eac908838d131a08941c2800b24021b6c4b78c9120da15dc2ba8b210f3e1d1473884cd0ee600ac1df8ff3060a0c9472680f902aa01fc36d8003075648441c6898d044a3fcc7268385077e0c94253800319220fca07cc00319221b6c005896f240241b42bb857516421e7c3a28e71005603e425383f3812a120a1d5c7450db6002c331896f0d6a1ae46a783ab23610e360058003240232443b987450f3e1b6c331906d0aee15d429f896f097a48442668e7106f61adc2e590691aca00ac1cb815509f62e9c31a8fbd09f6246c56d8bd882ab229c40e8f69211101fe27d859f00fe2e9a07cc8db10a2167c03fc6350d15000e005906d0aea1b6c4b780031e023bb439f840f1d8e3a449088d7680071b6c005906d0aee15d429f896f000622d446d88dd112620dc11d807f081a488c83886d1169a32ac2e58e7e80ff002c83685770db625bc41b889311ba08ec40d8575114a230c3f8876d0f62198c148853f05861004428805f0216277c0aa86d511c2167c36890e90e720c2c09385d108d5000e005906d0aea1b6c4b78ecb001641b42bb85750006412c41d4003801641b429f86db12de000c45b88b9205608ec1c68cbe8007000c005906d0aea14fc03f80f911523a0c36a88ac871b1b4473f40f9800601fc36d800b12de41b429f85750aee0f7407c41858b3e3c1207cc64715061fe40c2407f801641b42ba853f0db6198c3da87f50ee2231447288a7103a0f74017849918b221ac161840110a6017c085807f11d21b4431a891b03920fcc498842d145901fe836853f0db648543334003800601fc27d86d511d101fe00186db001625bc36a88e080071b6c005866320da15dc2ba853f12de000c02f84011956172c03f88db11ba224c703883680ff13ec43588a7116e316440e40038c521874015829100fe0b0c77780f909f613f427f87b50fea1dc446288e5107222dc44a881d10a61c5408586ef00061c740e48ced0b5a16bc5df81e28393176484140f99dde187445a87b10eda1fc446188db11ba214440d8893106e1c5428085030b3e1b440858ced0dde0c2c2e8891680ff0bbc01586290c4618743d58b4d15a5002e00580f90db601fc2fb85f51f66031e908800700d210ea03fc6db00fe1ae436d866320da002c07c89210afe0b7c6bb8069148101fe07c9211045e08ac36d866320da002c2bf81c91a75002e07c807f0db6002c90885f30bee00ac063906d1b2214fc1c6805f0c92097439a4649871a017c36d8663052241b429f8d91018e03e400592110bee01fc87d89ab0c921b54775438d85de0e3407c800b242208ac11786b300fe1ecc3b38855128e21623b3c6db0cc60bec1328d3a871b01fc31b82550db6198c148906d0a7e364407c800b242217cc2fb8acd00561d9c0ab88371062191c1c6862b080249223b3c6370a16166c7498c810d2e143e5d6805e871b18ac7ca824910d5031e3b386d501f2002c90885f7240232442f9822b045e1acc26780c71ad63572063c2fb06060c9406d400b81f21b6c063800b0cc62eec1c686b8880f2afc418438d9dfa11d46a740c781f23114118834d128a1b6c83686631776364414880c72032143c539873f0e360e3473182e5060a044427784070192020c53a4a738db6353c8118ec7178232d2287c7b3018f41b429f8d910db62eec3318c4501f2172c03f8b3f1e02350c1c38acd08ea46c423091f1018e196420583c70a1e29ca59fc6db0cc60a44836853f1b222eec07c8c4500fe017c63d873f167d31ee02f802b1a9e1cd44d58ec6988b1b6c35c4b3f8c923baa4a2c0f90db6251435c8a3384623c1a4a2c0f90db601a423a91b123e202f433140f981f21b6c4d58c911956017c03f894510be28cc438860910d928ce81280f8928b311407c86db0cc60b6414889ab21f63244655805f00fe251459f8d3518f6223444a84f5146618cc36a889a98f703e487d8c7b194232fe36a88bc994303e487d8c7b0db632ac4d58c45192236ac25e86d5115a2e244114c7b8db632ac07c90fb0cc60b64148805f18f620c465088b898f731ec4048cd121d931ee1a785e6967f017c45a8b3f1125251602f824f0a4a13cc895834f18f60d3c2928944988b03e436d866305b20a44836853f135643ec6488cab00be01fc2b78649197e496444d883f10e20d3c6224cbf8db632ac07c8c91135641b429f866305b215bc87d807f0522192465f86d510e132fe07c86db195641b433182d90ade43ec148834d197d34ee0a78062997f017c1278c4518f7202463e8830988b017c4a2c24f169119265b5863300be19241a68f5f1e863bb43eb834f0da23a023ebc85f1dee2252324ce630c9220b44498c4510bd1926731860910da20ec77f88dc8c1318cc69d40f981f21f5c45a80f90fae31ec4a288a5197e21a436d8cab0c1249f46d5881b097a2e22304c0f90fae230c65f88690c961b6c655885118f601fc31b86490c1131ee07c894520da1b6c63d86628faf251436d866320da03e43eb8c7b85be15fa5d3c8431092))) (q (ReplayFast.packedGroup 6 0x21cc1318003018e21cc2d788eb024a064c2ec848710b51766001866d113916be063800303262aac47b44fd8322361a0e0c53b1c1106461e98d1700c5050628f814917c1049e45f8873160e1cba092c739018f049404484fd11dd02260c98089133a2ff2044c1251172049434f8397011230340c984871f1a1b141d287708113049487682a9062e18d4362839711ca179434f92890ff21dd478785250326199409381b1059a21b47c6880717ea02240a08191018e1c5c8cb4127872e04940c98f0f0cca0c5c12a80090b960b9450185ae824b064c01585cf09fa23a4092866505c20b3c0e08bfd10d61e6c322812717fd070634f81930e863032093c125032619a45fe85cf1e1e1a7c2e5921d0fe6342c606817d220621aa092c5cf0d3e13f44748193133a049c0928fbb0b9e049c09284fd11d21cd40158ee70b9e064c7878665058621ac32282d9107226747cf829117fa1a7c80784fd11d2137c88785650ead049e0c98f0f0b9e1994148899d17fa1a7c27e88e90b96187c319863517fe303416187f30ec621aa092c1930b9e1994148899d17fa1a7c80784fd11d2176c2ee81c105860b644358f9f107208ec39a8d81024e049437c84a9118907060c98665133a2ff434f900f181a173c27e88e9062e1cd478781930b9600ac4a58ead0b3630fc3f9851d221e07040a88cff107113f65558193832613f434f85d917fa1b8c5d887b3201e43b23d9c4fd1e1e064c2ec8bfd0ee215bc88787b30b9e22dc2608499093e22dc3718bb11cd51ece27e8f0f0ade443c3b885d917fa127c43688b90f5713045c445d9832613f43d585cf0bb11eae27e87ab0c8622da3d5c4fd11ca1b2c0c98771116e13043758c3100bd1bae37086630962454463086eb24b51dc646385cf118913f600184fc830322a4453882f114606043b388488edb0c6c421476789ea2b2a27ec1931376064c37088eb11e21cfc2b4910d09ea16742b78571108214fc3318acb181a24ec4c741938e3a15a474985710a7e064c27e88e910721d9c399881c8ecf239439a88d10c6623142e5802b1922214c0ab82ad146e017c4c688eb0bba176c5e1831f063a1a0c472873509521be424f886b116e0dae1b583a48e6b1b0c39a44fd89fa000c7c744fd8006064c38e85690ae214fc88684fd0b9e20ec7d18c9110a913f638e8569032615c442084fd22191d3637389d51596216a27ec8f10636324460641938e3a15a4001874d1f1e064c5fe889c83271c742b48003221a1d347538e93005613f446388f10bca000c94488f10ff21dd43dc863315763eb425584a903261bda27ec71d0ad2000c88685710e9a3a9c01585d10b9e174c27e884121f22334439823b181a2a343cb84a906320a6c00188050f021f14546879709560c143788c75122e0494412474d80063a9c8868e930056239447488c5112a23ac31985db0bba2aec7d684ab09521be445b864315f11d16460831b10991cfe82688e28e3b1cfc787871d0006413239fcf0f0e73000c4784735800623aa38ec00311c51c5647088ef0b9a23a227ec8f70e3a1c5427e471d91e24134471856900561c745e086e721f23034634830522311c76478904d11c600ac24f90f9097e303238ac49f1db51bbe82988e08db723e473c864d1f851b56370827e8d1715a428d464992be017a314c573142d082e1bc82c702761dfc1de820b2485088e19b822304d9188e1698b668bc71b7c616929286b313f477c419386b21c042f181928b5f17642d788ee8bb3002459a45af91ca234c24f84fd0f2d140e24c8b5a8a0318b43178631113622446f0884689fb19fc240c0031d4d11ae34f83a509822e0c84f8fa88877152c24b86c71d12186c7aa433d94a20cf4528817104e629440b884bb13421204290442d8c3218c4437889922ea2212206c843108e209c206885707e6214421d842d10b61b244fa442d887610b442c8827081a215c1f98851108611ac42888470dae2d1c13f8b8c88d7210c0c3884708d613f41b0884e89fb0cc45a3446b8aa21afc73b443b885a209c206885707e621442a888430c3a3b8464e88590b962e3401685950f5e30847a890848757103442b8c0f075510b6413840d10ae0fcc4288551108e3a843678e7687e7103442b8847085a216474f86cf07e510b6426840d10ae202c4238843109631fc422842d10b6482c36483a4885b1b5c3a6440d9096000c423885b2416369c3658854880330cc33186e11d7d0eae34f920b108e1b241d5894e87e7202c8a783b18936048a1d5c6751099002e423869f10aa1b2c005416d82da074a1c6c8f102ab23dc44e860911b103e66ca80ae818f19ac48e400b90a22604421400380161b6c0018bc10012196433182e120da15d42bb896f01f205541c680c70762214433683ab11c10ec629f85cd09f625a2063c38d00be03e4063802b00161b6c0018bc10cb2198c170906d0aee14145f788470fae18d47b383ab8c762df4628438d82aa03e400586db00062f0433182e120da15dc2ba8505071a2fbc445882d1a3e217a1c6c6db1956172c005927b02aa000c004906d0aee14fc4b7838d106e381c470438d8016055407c86db00062f044b78e63001241b42bb85750a7e397c0aa800b0db625bc063927b000600248368575030a39c20aac0f900161b6c0018bc112de398c063866305c241b42bb85750a7e) (q (ReplayFast.packedGroup 6 0x2a4e0d88a030a7e45c2544c6e10e3529d62e5861094e700ec01e805500ae016401c8a030ed214fc3fc862f125e2bdc3ee8a41931a201251dc49b142f02443e44a038ad21ff42b587e1142e47f45014a178ad21ff415c8a170f91280e3fc8a030ff9285e50b85690ffa0a4415a82a30fba1f545068def145b14f4708828a942f0f642b587e10ad21ff429f91fd00de01d41fa4a03934e1afc3668ae9100127d6855806293bf086411e49bb97363b324c9c90f11e11c26168870882ab090c029409b82aa026c8f78d950136055452688d923de23dc47885a923d622744c98ea71239264e0aa809b1392216a4bfc51d0bcb058c031409b93261b9c44e86e111ee026c2f288f102aa26ec4bf885b0f363f3446c49bb93261b8447b86bf0136179447881550aee236494285a91376216c47885a902aa1a141828a3b00c5264e45781550cc6197c2b888e3117e0f744c949bb8d7e1b8437391b711ed264e0aa82e3059a209457a8872931f0f1c24140298dbe3544014498d8dbe17ac35a40298dbe1ad43b985f1005126063b9800692d303fc22b84ec928f251c3de49198f7a1de448c49478d9e1e7235ac6b70d6a0dec9084945a22a4a2a498c6c31e61248636188f980062012475cb07006d229e1e98483094e2a4a3f9c15510820abc47a47d78a3643542e347c3812626823c0cf791e160a223bac833109a003c43d4771841e03ec02945c38b861a8a3b1d1bd01d23cfc26087358f9e232a300c81f225a225a2e1c6a51ec2479a14ec47707a2104a0f6d0850b661ebc28d920f0b2d055647880e78136039c46c838d11ee0554373889d053a216c18b8841054e018c11d86bf075a170c0f687af029218045ed8e43073619744b84601998e165422e860104622cb45fd8f88875b216c46c85691f9907b6031809b01ce236429083d503da07c438e41ed81ce236404d852107aa055428e865d0ad2018c3738bdb0e3a07b40a682870516046c1c9429d80c6055407388d9053a05a428e85210cba11fc6fb429d8136039c46c829d1649055604d80e711b20e3447b8155115e21042b2896f11c6170c45f83dd075a127c5e089ab227a209442d802f0932176402f8c391fa1176603181f10e3a481c2ec43ad82aa22bc07388d912de238c45f83dd1606026c420856510e6061c1d6882512761cd45ed90f1069a14bc2e58757955a018a39ac873115e2ec47c943ad917e3164439438d8dc22ba2073c09b1082039c47b86e10daa006c914805f113a1f0c42d40e781ce017c33f8505071a039c02f88411922127c399885b20b228da073c0e7013619fc282875700c6013c02681f10b921c72073c5cb02aa22bc4208565075a039c42d8c911eba2272073c67f0a0a43e4373849f0e66198c07388728c9307c403143ad8cfe36520aac6490dc236540aa88e3075a1924370873510b6210446c86bf11ee4a1447885a90a8e13cc60b850902a20f1c342830504da197464c8b9e8c93192442d89d5075a192442d809b2452055447b884111c626ac46c88f1113a305c0a885a91d4e2c2c2e58bdb0136018c0f88aad24f2053a3abc063155a1d0c3a6c11701b51d0e03181f10e0617a2324c15511c60eb4324873501361b549264735908223c446c8d4111ed19261d682550cbe026c0aa801b23aa23da1d6c1550136170c3ff4155875a15bc55581550c92098c6ca90f88c93210446c815502ae15bc55588f710e61cd414a864882ab23c442088d90ab215bc55588f70136216c83d8487113a055411d805f00c607c4116832b245e34fa1d6c3ad09be216a1d6c09b075a1ffa39ccba300bd1cd604d856f155621cc5dd86e70e6a14148484735913a23dc42088d902ae3492397cdad17e11c762ca859708ba10822f2c003176a365436a8c8c8bb32d841bf422d85f6301c8d7822d0a6d0dfe17d838106fe001a2d7c06b00ce13420d0c09b018e34b42ba83eb0cd206847539117213a23a43228a88834315d4334809b0012031c696802b0d86137c2d781a10c3218d49058a888b5f21ac7cf91e083431eec17184df001215d43348d2d0342217c336884283430f4c26f809b0d8615d401586450b5e36b402f866d13de2f8428f90e5029649c48d78c070342224a2d7c3d309be026c06385750056211c005903d187e13f428f8da100be43948828d1a832721948f391e0824f479c85a409b8326026c47588d909ea031c64881271392327c457911311c6246c45f4127824e23dc44e88f1013623ac1ac88d90b3a031c88841938136049c47b88eb11b213d4478859d10b619b444e86e70cbe14fc33182df0e9a2102093c09b11b21b84093885b0dd62cd402f87331936492a093c6e10cb22cd204dc09b0dc2264c04d86e10cbe15dc4b790a8813723ac47888f70136216c336889d093e1b9c439865f12de15dc85388e2813723ac47888f70b3e031c26f88af192222741ac92171082159452d40998136026448c4125a1862362063c0c70e3a00ac2e58193024a000c47585d30ba216bc2ec85e5113a19fc1ac866d10b6049c397861f117e199416d8825100a1e043e2853507b20274325859f143a1a1425584a906321bc448b84c30929049e06380030b96064c092871d11d616bc2ec85e5113a19b442d8277024d1cbe00188cc824f000c33282db104a25fc420812702fa14da2f2c1931339176600180c70326) (ReplayFast.packedGroup 6 0x1f342e58a2d100a285c1fa4a2d8dbe0de47a288769407180c44087d1055618c43ee8a030ff2285c74443f58b9602343e6806f00ea17543f8819d0a7a26a41ec857307ea1f8250bc08d0f9a15542a487ed129a1fc2501c29111021f4415587dd02761fe44ccc6bf0d8e1b344028801247a1982440c08d0d161f32301c08d0f9a180c3ee82b705561f243e8868b99ae343a301c7e5052202343e6849b092e1f243f091c3006204ec60d87d101a20a6404787d50c06009c0ca868b00a62c7c23b8b77082615cc5c3468b84863ce2301c3cf00a6009c12181951e710d664408c6883231b1c3fc4153803602d66738800811b064402a80570076016401c803d011a2f9c05a87fd0aa21fe43638152837f0cdc73241918ff206444008805037e1f7405a87fd03621b7c1ac82a305721f5410587c886b302d43fe86cd0c5a015402b803b00b200e401e808d12262f9a0dfc0b50ffa064440086cd0c5a015402b803b00b200e401e808d17ce0ad44894191900a015402b803b00b200e401e80b50ffa06449118769037e280c3ee41bf900a06440dec4b11279064602a80570076016401c803d011a2f9c05a87fd0aa206c43e882af0322168c8b84191816a1ff431882af133102d602a80570076016401c803d011a2f9c3fc854d0322127c64887d5016a1f420c8c7f9000620143ee861700aa015c01d8059007200f40468be70c061fe205ac05500ae00ec02c8039007a02345f3807300de0a540de408d8076016401e80570072015404686f9016a05440c8876909ea06fc3fe87f90b3a24b20dfc03b007a015402b8059007206443b480b502a21a2c1ac81be8d1700ec02c803d00ae00e402a808d0df206443b4807300ea1a2c29f87f9018e24862ce861086b315643fc4191816a054404681910fc20d643fe87f9018e15940df82911a0e1afc639435986b223e62d187f886b306443f0856706b23b343168631100237843e8435986b2201405a82af05460ad43e887d50fba05a401389e886b306443f085670076016401e80570072015404686f90ff2173c639419186b20642309c63d0d4506462b581910a710d663fc808d00e601d461f859b06b21ff406391f517750d663fc83e3016a05442b183588b471b3436985a310010d66039806f037e06e414882a3056a05f43ea87dd06ee0a1a05ac3590ffa02d43e882af0c62184c4008a2d0ff1184e05a87d106b21ff43fc8631055e158c637877d0da6168e3cf87dc86b300ec02c803d00ae00e402a808d0df21fe41ac859b0b3a311c3f64359811a0d6440080c70ff201cc03a86e117761f842b2861086b300ec02c803d00ae00e402a808d0df20d64298807300ea1fe406386128a6324843fc435980b2015c02a803d0072166c62385a2816b02d43fe83590ff2248440085310fba185e36588f88a630cdc7d74359816a1ff404687f90076016401e80570072015437c80c700e601d43098c730b36167429f851d0fd902d629883590106285c0378071057202d21acc6170f920ae41ac461794e61f7415a861704e60c148434a7385a609c2298ca73052214c41384a738a620d6251dc49d142d14c651d87e486b30d64298880104e60cdc520c7dd0c2f1b4c3fc45318d9a1fe21acca4114c620041398305066e421c3ee414196de1a0a046c08d100206c4298814106b2185c539907b0ffa18b474487fd14ea1f845b9849d0f920b4c549c13b151529d63fe87e51476126c3e482d31102319a539c617028214c4520907b0ff929062b187f88c2f14c4046814106b220043ee86170ffa18b415a89998efa1fe230bc5310c2e1a2e14886648c2f05043ee8531011a0d6440090871fca0c14184834d0fb2163e58e806286b320041ac86bf13321ff43608a4082830234400807300b2015c02a803d007201d401d87f902821da42d485590c2e1b0c520835882831a2c3fc8141011a2004298807300ea163c28e85cb0bd6166c54988048b1f0504298851d0b1e1662345c53114e61a2c29b4a73828214c45a5468b829a018a28cc2af0ef905de5a2876e828306c402c805700aa00f401c803b02821da40bb81490ff20234400853100e601d42d4855914ea14da0a0c7f90fa206c43d78519011a2004298807300ea29cc3fe868b0282166c29b85cb0bd6026c549c6c30c25146628c85950b2e17b43b54a738c6a0abc516c6cd0ef91fae3188af6811b02343f685310b6628b48ce87eb210a46742d9851b03e610cc5288fe2945b06c4298808d03da1fb2046c7f9011a006c3ee86d30d96283647c87fc811b14c404687fd141a0a440ba4a0d811a1ff491687f90ab214140d89170811b1fe42ac862f141a1f745168ecd05720a8c15787c90faa1f440468337162128b650686e50fb928363fc8a03856a24ba298c1b114e62a4c29887fd00361b8491687dd227a2f046b087d08a632a4c5398291140606c415a82b905460abc3ee87c90faa1f4419b8da304da28345488def145a14c46cf4a93900229cc01d803d00aa015c02c803914061da454987fd056a0ae415182af0fba1f243ea87d10c662afc2d487f8957f263440286c10cd61a141828c68952700ec01e805500ae016401c8a030ed214fc039807500061fe404d85a90d86185a539c03b007a015402b80590072280c3b4853f00e601d453987fd0ff22a4c91688010b5232440018ea70c2d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33820e3c0730f6206e43d0856f090e1e440dc87a100e61ec43e382910ade000c57987c50f721f04335879b062e288c3d684a704b106e63d280730f62008400e87b903b212643c48733038e484c3ce878d047629840dc82a7053605443c8868d0f290a4e3ac87a883b3000c3e287a503b213043d441c780061f143dc853f0aae15944ce8aab0f5a1e343ce87c112fe166c0e341d98f4a000c3e286430925071e03987b1193e252c3c841919af21e52039c0730f4905d600e801f02de0fd48168d0f0f42020c3c4849d0161039e155863d0f1d01ce00f80230c8e1ea40ba807301ce1ef2039c7a90c8e007c01180730f7a05d624a84c102a7000c04d4075885e1f12039d0a5092e1e8403a86470042008c4f187ad07a601ca073c5490f7101d63238021004614fc0c880750f7a1ee42bb853f0c8e008401180031ee2039a03ac53f0c8e00840118191214a125c3d081750f2215e403a815282eb007c0118c650a7e191c010802302ea06464f187ac82eb126c3c484970f4215e41e980750119054e00f81530af236ec3d041538c621ee4292864d0a7e191c3c68581055e0f4c32b849b0f123f3c2908023164a2a0c3da408d8122120c2908db51b2d01d629f815100ea415c3c840758f1a008400e82af037501ce29287ad173e147c03181510c8e1eb40b481630f221e3401980730f7a1eec69682910f1d01ce010801d055e2642038c56b0a3e2934031878d02d21ee428c879080df067402cce09057e352202bcb6b0cfa232a02ac53f0a3623ea01ec06700d20dfc8d7403b876a075c0ec81971b6d00e63f487f90fca01cc02a80570076016401c803d00e22f9c03787fd00062c24402407380de1ff404687cd00e620043fc86170fba0b7c4c3407380de14c43fe407180e21afc03a806f0ffa02343e6899f0ff21b2c3ee407180de1ff404687cd00e2327c3e84071811a1f3403787fd00e2448c3ea4071811a1f3403787fd0ae201c44ce87dc80e301d4039880100e20d6c14989e080e701bc3fe8073011a1f342b8817480e701d404687cd00de1ff4039807105220b7c16687dd073e1f5203aca0d00df00ec01e805500ae016401c806f0ed201d42aa87f8816b4a0c25b8e4e80eb01d43fc86c7100a1b4c3ee86bf007600f402a805700b200e4037876902a61ad4117888080eb00ec01e805500ae016401c806f0ed218bc03a406f811a1f340378751011a1f343f080b50fa205bc3fc805500ae00ec02c8039007a06445f3854900de054c5f18521038e0f1c37c8398816b1fe402a80570076016401c803d03222f9c2d180b516ad064603787f90b4602d404687cd23321f44318819125421f820c8cc3f00df1fe403785610c061f82037c06f0fa218c43fc85a300eb02d4766406f8ff2168c326808d0f9a016402b8055007a00e401d806f0fba0b440c880750df21f848e19049139a2f9a37cc08d0f9a05bc51d8270832302343e6806f0fba0b440b7862d04e21f0c40040758ff2168c3f1406f82a605f403787d5016a18f403a8ad50fb101d603a87f50b6a064203ac59b0ff2168c04687cd00b2015c02a803d007201d401d819108822a9c5f38b391a39064604687cd02de343c3e487f90b46054c7728cc10126071c4d0851f10020f4c31687e1093a456a0a9c19111f2054c3f080b500b2015c02a803d007200ec3b4862f0ab62a143f2419183221f921cfc35b073d06460a987e100b2015c02a803d007200ec24b819117ce153c7f8419182a61f8424b80b50eaa258a0a9c1910ff2054c3f68603811a29343e64191811a1f3430187f10322201471887f90d9a1b4c40087dd186e2602301c07300b2015c02a803d007201d401d86030d7e064440287f90da6168c2a487dd0ed21ad42e588811aa21be2440c8050d6a172c3b9807300b2015c02a803d007201d401d80070be21be649086f88c0702d44408602939b02d4489499982de09b2440c08d0f9a18c431787d10fda15e40b789cc825f00c416e813b183633a408e811b1632090c097460392261fe2070c2dd01c101be05a806f0fa218c44cc86551332180c3ee80b5011a1f343f2849b0f920b2c0318881148d26663018a4091030d347f247e3816a1952301c7e30c0503f609d82c50af2306c0188b4f1a8e028c14e805301f603f48df800708ea2e946ef47e38fca1f8c04687cd092e29343f047e3807600f402a805700b200e43b4808d0f9a0b1430187f90fca126c3e4813b1332054a3efc6c71225180e03787d1016a258450b87f882a702d4487406f91021f240a9808d0f9a02d403780710c061fb43ef902c8c071f240a980b500de01c460c8153011a1f3405a805900ae015401e8039007627645148be687eb0afc2bc8db082a722043e4849b0fc902d630183f50faa0a64152829f0fa21f243ee808d0f9a470c3fc8153100a1b7c05a86cd0b46200419b801b0fc644dc72740b58fc2158456387ed0f3e02d20a9c08d0f9a470c3f087f90ac21b1c50185cf02a61fd2501c6c7011a1f348e187e10ac231ca1fac6030522280c3e482b1056e1f443ee83f50ff202343e6805900ae015401e8039007628b40ce894d1a521da440286c722c528b63fc8a17011a1f3402c805700aa00f401c803b17ce28b440286df22720de437c8a7304424a62539c075066e20043668ae0945b1fe403980750d8e18521fac7f9011a) (ReplayFast.packedGroup 6 0x58c60686150476209a0e2c9a10b7a1a3c09b8bc481931e7c25886990d36314435f89a110b621543ac808f026e2c2404b8483019221440658e2705ce144c0e289628f23085c3188de11b050cf619e86988ea318c430c832f1891129636c8975249e1a5a250c5611091112e1e98751009111261ea85bd0889085e2588ee10c5e193410b84bd01d23c94213d2050dae3e0210bc2171dc20cb43268415084e314479244279dc20cb434c86bf0c5e186430d86a30b962ffc1e2c95300c5085e770864d078a3c9449e8217084e334c7f49137086b110421e8b8b0122120a213c64d084e0f1631782171dc2112421a88d118da1afc43e86190c361a9c1e28f1713fe219a21ac62f0c3210d2224c62f1dc21864049892911a210d667c88d2883b077c0f0801c842f3b844fb81090d360c1419b841d094a18bc43e861f0c3618ec10b88d8884f1b5c792441d8c5e3b8434d833711221a5435f89f710fa18641d18eba85e70adc15a88190d1620d210bcf1705e5042608481f98c6218bc4268de11181042631688ca8003152400086730baa190422486a281d7112c55940018c82295c2a482170f22042421a872b096618b433985d5156643d4597868301d607e421384a1073e000420e47918ce617543c7c6410d49085e2ea860f042e28fa3aac0c70ea90e061c080068f1b058438447899036126c45a47819032126c4594769813a02c228cc0eb0a310e061c08bf68ec7239c429829910d51d566a588e685cf103417380ca8e0b114427445a78c82355c14545a58b4e16941cc4701975220f481c886e8df7001c4eb822920891be60b487a6843745046ca809b043606c44f88b208def321445046f3919e224441a90cd109d1bc6418905b104d1bb645e88071095192e41b87cf1069086e04d908b0d8643b410d88a88c8f20ec418809910662c2441b4623a37a13043b188c68c2f23843778fc911fd026641d86c3107d00e601c8918803b007401c80988393007401c81c88c0700e400e8dc682b700e40ad418b8072062a1afc039003a0d7a2d1c01d00722efa27bc01d09ed157600e8c0a8aaf007401c87d28a6300e400e8bca8a3300e460f4511803a1bb2259c01d0072245a24ac01d00721c12249c039003a1c0221ac01d0072144202dc01d0072016a217c0390de50ed601c86fa873f00e4378439980721bda1acc837106a1f3c41d4293879e111212cc89b107e01dc46b4247a28a2f9441a421f998e10d438e40dd822e0372010c21f02ca365c1238f0318a218ec1968b2b24c20082123cef9043f000c35f816502d21964753922d14a2198c132869d15fe1714105c43d171506ee87687ab118d06e67a0888483233a2c14341758b32116c90140e78ae627f202bc05720bd01d62a888dc80e7087c53d40718c9a195c06b883b0f96234a02ecb0f11b1008e09d80231cea2c7c37e40238276188c08e80a6803b00740ba401f833a386a00ec01d0522007c02e879d03721ef403987b10f4a126c3c4813b00461e4415782990f1a1e542b98b4f033a35247a6402383721ef43d2849b0f12007400f805d0f3a02448e1878d05460d643ca401d803e06e43de801d0f8218b403987b100461ee4366855500e21eb2011c1b90f7a00743e0862d1d9a1b343dc40218882120a00fc7a103721ef400e87c10c5a1ee4366856104b1007600e805d0f3e1e7200ec05d0f3a1b942588d2b0f32039c3c8824b003a1e343d480210f2a01cc3d8819d00ba1e740dc87bd0c7a007c01181230fde01d2010c1b90f7a18f4010801f053209f2073c01d0f1a12c402e879d00e61ec46979236803b01743ce86e5096234ac3cc87ad03721ef4010801d003e157410587890572039c3c88337127a1f140dd81511cca0642073c1b90f7a0ae4073420b83721ef41058791055e039a105c4b100ba1e74372813b09e2006c91b809105a636947b140e78f5a06e43de855d152901c61e9807080bb082c3e087b903720e5c4a387bd0c5a039c02e8795053e1df2105c1b90f7a01743ca829f0415039e0dc87bd00ba1e5414f80e70f82082e31e8021003e1e3c25989b30f220d6c3cc87c5065a3142073c1b90f7a01743ca829f0f1a039c3c48397128e06e43de8a990245039e073868b0f21039e0dc87bd01ce01760dc87bd00ba0ad415582b70f1a1e44345878880bb01cc3d8806303721ef4091805d0f8a0e5c010801d02ea125c24d87a10f121ee4105878d0ac62982105c57300620b2c123417583721ef4091863d172101763d2805d003e0a4a02ec1b90f7a05d43c682b50d9201cc3d884970f42082c2e5805d0ad613f202ec1b900ba1ef2105c1b90f7a0ad4364820b00bb01743d6420b83721ef424b87a10d9201cc3d88c3f0b361ee42b18a5a82eb06e43de820b0f4a05d424b8a4d0f4105d603987b1041615b40ba8789059636c43c881b9194a1ef20bac20b03721ef436482b70f4a126c0dc87bd0ebe05d43c8420b8f5a06e43de820b0f42156c31786c903721ef412cc9eb0f49082e0dc87bd0c5e01cc3d8819d0ae6082c1f182590f120b2c6a4878084b31e940dc87bd0d920adc54b420b80e61ec42b9891083b31b644b541c78dbe082a0dcc0730f6206e43d0856f038e26743ce41c7838e1e5403987b103721e84010801d00061f140ec8791223a27245b887b90f1a298426f85590f5907663d2864b0042)) (q (ReplayFast.packedGroup 6 0x1b63d080c91176018c2ac861f0c3212e4036817d032e068c41e886f0906024481b406d80c609ac3d080c9082a15646f088d5029e258c3d384b900d91e9e47685370b96076c30d85b912a2239a135c7a100c615640b0814902ca258c52884830122024c135803300a648e421e84128f43032403185591bc2235409983c708f61e840a8814912c60f3c7f1859b0a191e8623f80c90ab218646658273036a09c444c8b2b110a0a441e787391a4e258a2acc0c90c323ba42ac889900c61e4423f8169195a0f4c1ea8ee505221ce44b18d271109156677480630f2211fc0b483d51da110fe06488f510de076630f8cfb113104ce064855903b223b409983d31156159441e80630f6a237c29f83ac826703240ec8133087e16cc2ac853f0a3e1e8447a875511761e9c35f91cf11911e86064855900c607640b1883d02960524099843f11da26843da88df0f4e1a3c35f85b311ce037c3d088570ef214fc36c88c9113214dc29c85cb0d5e08fc17d8103110a0c2c3d847b58a961534455825310791ec62d086028f4f0764064855911da14fc3d383d31156152c2b288df0e9620f23d6c8990c3223d478187a98eaa2a8a3d3c1d9026610fc4d084bb0f4e03ec34c47a783b210fc09989a10976120a21fc1d902661e9c29f843e8f4f04cc25881d9026614fc3d3869b065e0f5428d47a783b204cc29f84150f4e07cc84247a7826603242ac88e70d7e232431d88f511761d7447647a183b2378409945598ab204ca3ccc48314a240cc03141d9826614fc06481d915563c8a0ecc133019215643cc88f511da452c47d80d703b212c43d08c510dae2cac19f90ea8f43024416b80311b8203323ccc133019215643d081330ab21e6420a87a716560cfc25c868b22960f3c23b8b8b0d1e11123d3c0c9026615643cc88bb0ab2226429f861f11f601bc43787a519f620823d2c0911d691e6609980c90ab21e643d0c0d711d91e66372855912d623ea2acc53f155515062a08559141d150641d854711b904ce09985410c661e647748ebf186a0b5416d881900061e7689886331122219c30f8cfb11b11e667748ebf0a7e121a39cc0630346258a13dc09105ae05bc138417f8c3e186413c827b02fe060c04f80a100711506064854102663a8439c883d0f3222ac2b288ec8f3314fc3ca473982661504750853f0f2a14fc3a587388ea331fc442474b875a018a39cc0c90a8222ac46f854b11d915062a092170a823444099863510162d4c4238003013647b4421884b0c3e33ea2a0c1330c6a14fc32f86bf0006026c2a08795104e2154426854d10a213f442585cb239d1bee06280328a83000c04d853f133a1994148865f0d7e04cc31a80c90df6431c2a083d5090e0b6c4ab8ab90e721d44416882906b61d2c02f88090c3220cc50484c1093245f23a8c53f0cca255c55c84870006026c4ce865f0d7e032420a85651f1a21b43a58ab10b961d5467885368e97186c3a547398c3620bc4548861111608ec1ad87390e973b940498f9b0eaa478239cc73911151bee29f87910a83209c424856510a904ce09988e10a8220fc2a688ee8a8323842a088ef0a962934456454191ae15047da4133819223cc0998ebf193e2ad47da4133819223cc0998651819223cc5a9912312de1afc328820d91ee445c45e83a5119505b6106816c8ca3032400188f2875b065c4b14133986620fc099853f11de159445683d313de45ac6cb8483038a1f5c856843d012a031420941c5919613f42e588bd12de1afc28285eb239e0eb2099c53f11de327c41f85650f2a22b2064c62d0192071445681330ac223ba2f1c2bf1b610b9e8ec8e7c82670b9c09985e28c9f365c23e8db5042d178e31680c910e219440e2862f11ae193409180630d7e3a7c76d8ef90c9e178c35a87730bea1bea327c83f115a187460a88e082670b9c32786bf019218b40e288ad0c9a3a7c76d8ef9057a27a46948379012e08841e08133167a048c3a588e08e4b0e243924651819218b40e288ad0c5a18bc46b864d1d3e23bc77c806505a20f547ec8aa71cde048a173c0c90c5a0714456862f11ae193474f82e70ca20f54032889b0d161fec41146518c9a032474f862d0c5e235c173816f0a420324316864d1d3e18bc46b82e711de2a9c47081c5115a00b4474878502450b9e064862d038a22b441f87510c9a3a7c17389a70ca20a4404882708ea318b431788d70c9a415c74f42e7892e22f20e2c62d0c5e032446b864d1d3e0f4c17387510f2a14fc28a8579011a208c0e281228f2b0f4c3c8c06302d2147a3a8c2e70c5a18bc06488d70c9a1d441e98e9f00c605a4139804109051d4635f8e9f1db63be4031847d0d6a1dcc0b48b932422477400342e78c5a18bc06488d707a6193474f8217a0ae14820e2c49b0ca1032608486310c9a105410b80c907a637842588123149a120c3cf8049234e303478191cf10b503260648de1042d032625881c50d3618c410b84b1038a314442d80c9101621243c889a10b7a21542b082e70a021b9469042e78d8e366a0e2c6310192202c4248791042e07144d0833b10aa211c2b086d31b350716318863b1016085c326879f108e21547818d9c819318c425888490f22085c084864d00c6048c3cf80c9038a18ec42a85611e060424318863b10b6130442384b1042e10543a883d5088a2b942908467198e) (q (ReplayFast.packedGroup 6 0x4cc30c83d3149a120c10b883d0126061c0bf41f7a0ae06d46f080c9003a237c34681f707a60fd441e80330906085c049859b164a23b447382051cca226477c9134840b099c6538b77087a2e1c1f48b1f1f8a01a470241f7882a03240fb902d057e3d1c049820511ce3f6457683d51f71081606488ed1156007473041f78192007441e81f70b02147a0fbc0c911561a34410802f003a237c09983c7117642bc4b341b588f6193a0bfcb25238d01b641e827b15ea2082024c61d1825007606481b51192018c10e806d019200740da8f231d3e012435f869516fa1a62024c1b5019200747918e9f0f3e01b40da801d1d3e03247918857043a0814024817f1bde07dc06481b500da007479188ed0ada20f444c823b043a012474f8133082a23d43d687550c2a221452d84670b3611246e841f78dae44fc31d833103ee39a20bfc0c9036a01244738419083601b400e8f2311da15b441e88571d3e21bc1858885066221bc62e88bb02fe1b5c7d3430ba2ee2262102c0510b7e059c34d8dd9131608140a7817d1bde10b210ec1b5003a1562024c0c9036a01b400e8f2311da15b441e88571d3e10542d98ae900923eac35f83d511ea0874258830c843b262c197889917a222120dac01d036a1002103c637108d06d60368569003a3afc32e81b50ade081c34a8699132a084c24180fb0dd60d02103c4b11d7d06d60368569003a294c75f40dd82c2087200ec06d0616007420a8de101ba0324048813300c61a2c62d883d14a2120c2c183cf11da2cac0298fe31fd2371413992630b361afc44c814b2306166206ec30b019222ec064830b1042007403681b5215e12c461d85731132037443782eb0ea23784196826d04de2a440498cdd03f71d3418040dd81920c2c03681b5215e15cc41e801d096230ec44c88ed0266105406e832d13ee3184628859b0d7e23d452d85cb078a1d520dac207003a0c2c06481b5065a07ec6f78e5d04d30e0c3c5848a83f70074258830b003a06d41968c3b01922084628843e836b03241858821003a378446481b510de24e425e84c1084e23d20dac01d0962037606e8e0917ae276206ec30b003a01b46f780dd036a0a3c14380a500ce175c2218063029e09a4132816509061a6c08081fa836b37bc06e8bd700da37bc00e830b082a0a2c15e81b5092103763bb80dd051d081e064830b1042105400e806d012e02744378def13b20a3c14582bd113206d410380dd09233784031814f04d209940b28a510d36120c2c1844107f2014c2e286770202447c0968392840f0324185883d082a00746f088d51fce0e0c47a88ed008a1e9c47341b581920c2c15e8899107a00746f088d500da2a441148443065a06d41c1809311ea081c528900511da01144734207865a081a221cde11522110c13980930922014c103c2072471124602884b9200a07da221c267165612e46f88482803b0c2c03680c91dd215ac2b6883d11da1e74410904900c605a446488bb003a110c1388ed104e63b9414888991df20bac182823b1bde41141028491012e0a3c1a6839a89231864248848f0eb20f6425e8f4b149e17d46fd401d819222ec4648ee900c605a4036856b115615b441e802f0266020c049847f042e166c59288e7083610643b4886f1bde411400e80b105220acc136828711320c841ba8b04803b239c09f88ed0ef2025c00e828b0ba60af444c8ef914b51da615087688f3b0324185806d1dd223b42b688f3012219443c882d3107a2264437806302d229e42218caf19a22212221c3d50906110c10b4791812213f2328c091058213f66fb8062861701b420a86190c3615a42b785710616198c35f84fd0ca224ec34683b71bde2a4414380631a320d347e3809b0f4e031c3524651897e32443ce44fd930a0c2e036865d05b6496c16d82c305aa01b42b4861f061618cc40c8867112244c40018cfb01350c2e036856f115a0b0c43882db104615a489884990006026c4f3893880db01b418584fd0ca2197c332848705aa0b6c35f87b500061e423dac61b10e2226c001809b13ce02ba3ced1310006026c3c888ad104621c44f38b888f2318cc3ce88188ca301b427e8c9f0f2a255c2cd830b0266105430d865f0cca121c35f82d500c6258c3c8814907aa11fc77282730426171c67885cb0bd6026c5c191e110be21b452d882889fb0c2c03681330c363afc001899d01363a9c2fd87b50c6a194444d86e309fa258c03181a310e2279c53744fd8bf63afc3ff84fd0b36460a3dac30b00da17ec001899d1d4e3afc09988470f6a1ffc27e8a4d0b36172c52d86e28f6b1ce4036830b133a211c42585fb0006026c4218c8b0f63232c31a884c8f4f17b42cc47a180d6019c89246e3907e18d441345fb91de18d442a430b955601b2135c8350c6e209a11bc6e305c9042e42686371181037e4338637108501b6064806d1e463a7c3d0851b11da16cc47390d514a216f44d0851f04d6226442b806302c605240a588c9117620f429b85cb0906037c52880c90ef204cc2fd8771011e1a6418088210d7e2214085830b046e180a3d0c0c900da3c8c1e98739019201b479183d51d3e0f4c135889910ae1864437806312c605f40a68149085a0cbc865455989623a7a135c0c900da3c8c3cf8e9e80db1564031826b00da2cac1398ddd08fa48e40298207029e065c0d18c3b14f1) (ReplayFast.packedGroup 6 0x18c0fb840f198e3c7c2c98f3d0b2e07cc0a6852107aa11fc23d8053050a2fac164834303120a3c3bb8c55014906260c485f10e490a161618df683ef00e403180d3019a020400e828503ee0b0c0b48df704da11fc6f680390586198c35f8093003a033404086190c36000c648809b068e2da40a68fcb0527438c4d241f783ee17ea142c82311c222b445e8fc91196087624c8ac102a507de31a8e8481a701b40668081007200740698871185200cc0fb82078aea059a0fbc081007201b406988711d7e3ed44d586bf003a238446591311612054a069c03900da0334040801d0c6607dc75f8867103227244d580d30d7e3ed4031820712ca26940a4834d148a0c141d488911d3a48c2103c01d0072033420a808100da07dc75f863310ce2724031848700660b0c40c810f02661864052806902360fa4143817d02920534141847f0816081c2cb843d194d081e46887b315ad07de31a87bb09be15d44218c5f02cf0f4c5cf406d810201b40b38ebf0dc629340b380cd003a07dc31a88511016212462c884a83ef0204456801d11c2033441188bd1f922bd20b3c03902ce137c0b3803900da09dc066801d006a425c4048837105e316441841678072020403680cd003a043c06989c903ee18cc40c8167114507de01c808100da034c4e4801d021e033441188ad02cf0e4489840d3907e18cc41a406d819a020400e861f0c3201b441188e10542061c51788bc80db059c03681b104ee00e400e861d0c66034c448840f0ffe44aa069c635007200740698635036209dc04080390dce07dc5e989d51d7d07de30e89d5174d059e01c80c70266187464e803900da020400e88e1112618d4069cc9110a101b60408039003a04cc1cb80d30902031c03688e111b62c6c46e406d8266034c01c80c700d9034e0408039003a034c7da810f0c3649bc0a9410f919e18cc47040d380720e5c0408481003a04cc20a861d081e164c2cb85cb01a6327447040d3872e06c413b864900be345406940cd810200e400e81f71a22081406682cf05c2000c087809a819b00e400e808103ee198c066847d09c626da087c6190c36002c31a90ce819b007401c808103ee0334031841508fe08740408039026600740fb82050f76081c00486630d7e344437180c7021e166c0b38635115a46b4470416794b6211a087c0390266007404081f7018e033423f82050f76018c04782070012198c35f8d110dc61054290816700a611142338e710c6a185411d8846819b007401c808103ee081c33286631a221eec5b98205082a26dc0668483021e0f9c03183d50a26145c05382851fda03340878f1f0006139426e85f908ca001c7868c26850b043c1a180f70696036c7cb82851f6108762078597198e3cf48084207875e00e2102c2db0f2107de75f809112163afc16d8665012215fc6338271041e29a4064c2db0cca0f3c2028a6c810300e400e80810192289c0fb922d040a000c3708bc10136037e30d80df001618dc3794205807249cc0fbcb35007106d6103889083133cd41c940c98102032401c40d38c3240c2064c4b10dc21bac6308f7524b6084c57f86590e660d02043d1cd0cb10206024803880970f4c3dd8575173e120c52686fa809312c43708aab243e2df47ba40398192012444288c90072007446f8779010e239c06988ed0b9a1682024c0c900923c8c0258e9f0dae0cc201cc0c90096012474f80810db2226444288571192007446f80870072239a043c0c900923c8c74f85b3019201247918e9f003a237c09984150c3a112c2c988ab0b96246c45d408181922214025804910ae3c8c74f88c9003a237c57488e7010200e444c4081894a268425d8a048073106420d80c90ef204cc30f861d0c32186c1838c2305ea0d341a9834f06a207840ee858710de180c01c852b010e02040be8097051d034e20b841b0266187430c80d50b46034c30185e10311012e06480491e463a7c02586bf02fe26842de84bb1e06262c34c417f8d7e2ca2025c0c911ea232400e88df11762c244764049819223b40da804b00923ba42588c510dae18ec3908b2b067e05fa0dac0c9003a237c47a81b511922c2445d41b580923ba406481b50e4222620dac0491dd21afc669913716da012c1cb84b11fd205fe21e868b1715012e0248ee90192007446f883d00c606d40fb804b11da081435f802119a62db434c8fe911ce10f42e6817f0cce1a348118b931c0a484427642058192012477488ed1176235400e88df082a0a4c10288ab043a321a149c0c903ee226441e80491dd223b411d81b5003a237c09984151fc6166c30781b51fc62cac2e585cd11ce16644948a911bb9081606480491dd223b400e88df082a081410ec5cb0b9a239c2dc8592840b03240fb8899107a23b411d81331682032441e80491dd223b40da81f711320f3c11d8133082a3f04222404b819207dc44c80491dd206d445d883d003a237c099841511ea012c59588ed1e0608ec2ea8c970c2a46ec2cd8467052622aa025c0c911ea07dc44c80491dd206d441e801d0096237a0fbc0491dd206d406488bb1192007446f88ed13e624f435f8b0911e906d6270806280971a6434d86bf0b3623b42ea804a82ff0324437801d11be04cc036c61d19390126064801d036a07dc437817f1156237c45d83dd00da237c45d83dd009221ba0bfc0c911be)))) (q (q (ReplayFast.packedGroup 6 0xc8c494808f067b1e0448785ee864712c435f8698801f12c400786bf0d321afc25880fb13421a52007c00f01f6268423f90270a35003e258800f02461a6c24d89a1011e3c6c5268808801f003c258830d234e048c23f85210a3e1e7c24d859b134214fc0478811104a20742f785cf14b5003e8d384b10c7a048c0318de10d36126c0a589a1011e03bc40588250602003c407430b8f3218c423e8e590d290a5625c894114a1096e16e91c8845b12a4255839e84131554766412780620b2c09380530312063e0ca80628313075410481d6824f0f3c23884128217000c01ec8c70136042c01e86cb1ea6223c64881271512063c462410b8136190c458403d807a3244116403d807a026c0c4813302161dd2116c25b102e049c01e805f0136062441981331182223c92382b3008a2314544822c84b7049c01e809b031220cc09988c10e66223c02288c51512232c31987cf0eea230c88e81ec845b232c1848a6a824f049c648884d045a232c463803d00be026c0998931118108b60938189106604cc46088c7066e006c1854127860a00f402f809b031220cc447812710ca231c36587be824f0c14093803d0136491c44781891066231c906823b0d9648c440b4127911e026c46586c506a100f616c813311820cf4465803d109a2b440938305031220cc09988c1007a21340ab833d11961b9c19188c7158616a45e18291055a0a5440b88651b960db46f2877e82ef055c3198249052a096a093c03d109a0cf446582d902662304463879b111e1b9c09382c9135e0db40bb8e1e824f0d0c093834d0b1d049e19e88cb007a21340c481331182026c463886505b21e6c44786e70f9e230c4588abd102e19a409d82e10ade0ef45b9837121c100f609981890686324444788c1067a232c41988c7007a2b0c2d4823b0c920da201ec03d06860b6c161833d1196026c648888f0d8a0b6446381270c9208b48d782fb0cba15bc03585af1aed00f609981890686324444788c1067a232c41986650a7e231c2d4823b0c920da41378301007a30121b4c32b245e323a1a8c1331182232c31982d9162e231a1a1c343109a0d44648888e86a304cc460833d23d2232c04d818910661b1446380c716150d0e46288c7026623040c4831b10650cf60c488330266230446382f10daa0c2e3db884c85b3026c0158d950daa2dfa142d09f00c507b61db893a8327176c259418f831220cc0998744831304cc4608189102e326c90988c3118e000c37087350135062609988c10006026c0c486e10dce231c465888f0b521f3c4618c9f06150626001809b0cc60b7c16682d9111e2194142884c82a70da462741338266054c373888e82a7054c46381ed106606240c988c30a9a063a0c4c3970312172c2ea88c30ad2487429b8d0b109a05f443291e703ef19145fa418f872e04cc0c7869f0312365435f81931186049c3208d2d059e228445883dd0a5e05f44b8818f02661a7c0c988c30d7e36543c741938312063c34f8d95072e04cc35f85691a16064a0c4c81703da20cc09983970d3e00cc0c48207114200bc46388c30baa063c6ca86410d7e1a941a682b3024e15344658cff14c205440be82870cba37fc67641279186190409341898ad207b41cb81890a3a30fc0fb4189986615a40f68133031e1a7c6ca83970d7e166c19e886523ce0b943228ab90a3e0f540c48f9b0126018c7728a9b0b96478a0c4c189118d0cf6619818f11960b0c185c94b10990c1e3d78d6e85eb27b42ec41eda3da07b4688803505ea213464f909685eb205c43282859a0a22c20f6c18f1196428440b9219109a0aa40f6886504922f5460041ed859a1eea0c7c6e1026719340c7888f0006026c0f6864506b625bc4618285118e04cc4e54285918e000c04d818f111e232c3628d9512de230c93681ed83da232c14288c30ad22aaa142c003013622c443290c5106607b446588c717a622842b283dd14920e34462421d97a2017a0f6c865135607b20fbc151078507b643290c5000622c404d8643118e063c44786c50cfe21343d88775129619b42cd85d91189063e5e98bb1102e276c461849f10ca228462c88b0831333644624133919200ac001827f16fe026a040c4950e2e063a024c96d1bc204cc258830d00922ba435f85b30c32062429083d5065e0204318850110b62134425899b108906260248ae90d7e16cc3d785950b9606243188081919223b404088f48313216c426817fa39e212a099c56d0bca4212087c06b0bee2e52069d1d70a3902062d9817f117613040409266819b17542a591ba8103020441086190c36018c45d80cd01a63a7c2d9817f213d034e47686510df221bc6458898819b1a7c44280cd11e63a7c70986511e3103362d98de1187e03343a581ec819b378442b85b302fe22142b688ed107a2f443cf889881031a7c054808111e616cc574817f187e3784031895b061a033461781a30e722fac573856d05d9033603186190c36427a040c0a90d3e186433f8ea12092018c76d8081034642ac5f58885057a3b8a040c86f127222ea032d01d07aa0192036c98b246900e619b833c803b01b404080cd01a6007401c81330c32000c30b40cd810201b401c801d021e034c09986331146000c82891bb226101b60368189003a0334069803910c221a4406886510c60f7410e4189819a020401c801d082a) (q (ReplayFast.packedGroup 6 0x4a5c84240af85ba2d62044c67f0006026c025808924d21004445804b0006026c44986411d2a18d4044867f24d247b401b805f04aa0bd41f58eca8113012c42f80af1126000c04d86410cd618d412a867f1d2a49a4601803723c2017c1a681330112103c031818583e22c745b0871c815f012c001809b0cfe49a40c2813301133a54449808909822232044c6410cd63c9a025c04b0112233c001809b0cd61e6c46e40898006012c33f8089015e42c2044c0890006026c32083930d8a18d401b805f0096095433f80630bb207c486990b915dd0e4e001809b009619fc1c98c29214242c486b8d0523790e4e001809b00961b1433f91db1ff20f741c990b1059a199408583a516120d34004881f19de12648204393800602be04d867f0d8a19ac31180ae8113012c001809b16de252a025c04b011206162bb840f12fd0226001804b23da3a8c04d86c50cd602247c68f108113000c04d866b0d8a012c8f68ea30cda3e7c788404b8006026c362863504aa19fc0c283930c8200dc02f813305ea0224025866d239e22da025c3930006026c1d581330012207c02588b90a0622a21d5c003143e026a1c9c0030136237441b8fe100be061412a867f05ea237433688da830b000c04d818511ba20dc7c5905c830b000c751809b0d8a18d401b805f04aa19fc1c9886d105217542a6818519da21ac2cd806303e21c742ca8b61180d0e4e31a8cf6871b43f41f242d9911a218c418830919450b3e09880a3019d087602f809b0c4e23aa0dbc003177635d20d6c84b11661e6c44641ab835606b493c822f155906d64cc8aa707a21bf206fc3130a6101fe07c80df007b2cd437086590012326c331829105c201fc0db803d036a20b442381570636225438d86d50a1d00f6004800301361b2c03f81b70dc2437433182e1241a2c1c555853f1936196401e821d0daa4744063859b20ca296c922421d800600f404d86cb160e017c5c1821d074a212a10ec6370f0d01fe370866305c248340018b071936002432c809b066225bc1c6805f00fe0eac84a86cb17a200dc41780cd106d06de370866305c248340018b071936002432c809b106a224442786cb043a000c04d86d511a203a452b40df8006026c07c86e115e62aac33185750af606dc054865905c2483400480df0de6271a06fc00301360eac06f82d9059e217c7be8892859f000c751809b0d9600dc02f86d523a23fd416742d980063a8c16c809b105a20a441b86cb1edd06de59a80f8808b2aac2bd857500062bcc04d8045095a006c16781b7069a1a4c02f83632176210c4338955105106de5798003155615d42bd8045095a006c167853f0136410c579800305b22aac2ba857b0dc2198c1488045095a006c16780c70a7e026c1c9883910d62344429818702ae25548f0860b036d0e4e579800305b23a8c022801b018e026c1c986ab155615ec001803d17d2026a1c9caf3155615d42bd84ad00360b3c1c98ceb10cd0e4e256876d15e62aac2ba857b095a006c67582cf919e20dc89388dc808b000c57986e10cc62aac2bd857501360b94178922900be031c84a82cf119e20dc46e804511b50b3e84a8ea31eca3a8c912420da436169a0e2c1951ffd03e60e2882301f2235c00188f7041a1afc753849f133a198c438853f05be20fc45e809d059e2eec456849908090b3e47086ef0725083620b81c51046000c47b88bd041a10a424f88ad10e2126404e8404841b0b3c20b81c5041a12fc20d420d80060832167c8bd082e071441180030ae2327c891899d10b221c488b8abc838b000c0e292131d92339429f90a101f2185a0e2c2cf038a2f04001803d11c21afc45e800311ee2c2447742cf882a07145e086bf059e342c07c80030ade2dcc20d81ed01221a348ff8dbf15162574548876f09c60c0c2418fc7132a481c879441b81f2000c47b86271d66106600b90d32172018c0f88aee882b127c0e244058eb200f20e2c1c501f2000c7bf88f6838b000c47b88710c8a20fc07c869110b23afc47780631d6223a4399889b090208ec76b920903e20c146038b1d08d2480a07cc00311ee03e445e8643080a226c20a8569038a4874685885912c621c488b8314838b105420288ef0ad2226c45e80f9115a208c24c81c5082a30cc2028003059a327c76244178006436a20ac8e1080a22f400188f7007a23bc2408b08880b276c470800311ee279c45e864301f22d4c41f849f0e66324410d8870838b10ac41f40f981f210142ba87bb18be0b0c1e9829d038a1f5a202c0f908031eec62f820681f315d44ce8871000623dc44d848113ce03e21f3c3d911fd0f162f585370a6a0f8c90183c3844e462a1c9c4f319390e460a481a886e30e0c556426184c20ef21a1c61d003a162213ac2d304e90c8e5da922084b73b84791423f811e096a00fc2c5003d044e34784b101f6084c02991b3087a139c089823f1c0a24f404a423f89ce044c07d805325060244060834116ee32ac11f8b8682bf003c32683230686057c8a58ecc868712c434d415f801e0c8c6288c610dca11fc091806306862bfc0af8351932623620afc3510c9a0dc44698ecd0a7e23ec06b81970062057c8e2841286e30d44048864d121e225c65488c7006213044ee886d032a0b2c8fb8f371e9a2bbc02984a323f62ddc31483e886d3068c1a68f4c86a31e0410485ee8687) (ReplayFast.packedGroup 6 0x2bdc4664155806e205c37280b500720b1409c8477006a055443b837511990556162813900a209040cc879f02f2073a09cc6e5131630241dd813902a90dd608588c90d8e00e442682b108ee33cc45040378dca02d408588c900722134318863d058e04ec3bf83bd181248f4193847308ee10f421888cd10f6228436380370482001c2c98747118a06744618977116102d608588c90072213405a80f505320abc15888cb10ca20cc40b86e506f20db41ba83770276233419188c706720a7422a84ea86731b9425b8a51096a0ce4727429d82162324363813b053a13b2087c8c70216232436084270f2502d646380b5119a042c08788c8884f1df42b0841b9af620cc52688a086fb15844dc427986de3c8205ac34d007221341bc837306fa0dec4328acf000e09e43cf801b04ea231445888c3118e33ac2e68833016a11d437b40b58dbe22c41bc8865069a00e4426841b14a212d455e8339016a205a20dc37b24221b7c27683a70d3109e6432810b119200e442686310c7a232c13c817d082f042c46488c70d9a1df44898ecd1066230c71f8d7a821f105c01c884d0c621f7c461810f0fd5105e08588c9007221343188415821623244638d7b15ed10163be8832807300e446343f3938a205a1e2c10b11920e3e31680651d9904a6082812884eb1b7c55287730d6a06d62fa8006807300e413a88c10216232436680650c5a0e3c4618ecd021623242b185611066228416881b4871f1b344e842758216232401c86cd00ca243a01cc8cb066e00e462888cc8073231c08588c90d8e231c465838f037e219401c88c1066e042c4648275234a205a1c7c8cb00720544460801b118a042c69888c880731b9401c42a380ca270a131c42f0e19019608588c9052203d4061888f00ca20cc15c82a3102e219409d80910f221a345458cdf041e01e45b986fd1b2e2b9c23b8b5c80cb03d4032810b119218b413180c3111e018c3c6829102c242dc1364065918e03d4061888f0b52167c46080651189030e08588c9056a0adc061883281eb213408588c90562205c14c8865055e20cc155888f0522098c07a813b071e0a742d786df1c950e3e45882630276042c464862d071e230c3d188a101fa08fc58f88c1118e014c3e782430cc223321c7c8b1021623240ce82e911420b9446342e9827600c42b9823f163e062402942e58ac227aa14ec10b119218f425e9211119a1a8c353834d118e175468188c284c7042c46486cd118d08ce35f887683b3042c464849b116106866e982fa82ff1b5c94a8cab004a1ae42fb921082e7231c08588c9055618c44878db91d9a2304461810f8ac2043a090c8c3021f02ec45040f58cfe2e1489c8d94818b042c464862d0da63b3415582b7109a030e34588168183042c46486cd0ac60ad453140bb81760f4c8b58a68817729341e9916b0ad6147c3ca81731b0e29dc4f780bb0182023c7a68b250e4a4412060c56b13de29341e9916b0a3e1e540b98d870176101423e87af012a309407d830101822cd465882ec8183172c2cd90ad0bd60304131809b01f21204085805f015a05fa060c2911d3e3b6c7578e511d1e3b3c69e849b1e3a209205dca4d07a615ac28f87950f5e05444f780bb07260684612870102420c0c3cf91a71aca0fcc49f863110de23d445d81d9104102ee2b58795149a27bc07a800318a61eec06082e5018a030c05d91ab164903d61e9916b149a15ac28f879502e6361c65b8a7700c627bc2cd8e5b02423a7c0878edb1b2a03042da8b2504661dc404780f523be0ba476c83b919760fca060ca4d07a645ac2b5851f0f2a05cc6c38a7713de17fc85687d70b5e025414e80c1163d043e2b583d30a3e45ac0b989ef078a043c85687d7012a285420980c124222c7a090c47d149a0f4c8b5856b0a3e1e540b98d8714ee27bc4a29107022213a408881171466172c72d87af0b36119c50a877109d60c0435f8121071e32c474f8ed91d1e3af4554884104be20aa202c56b1bde0d721e8c5970b2a3cd422e8d4487433be474f8fbf1f390b8e0b1856d1ae5097e41888270c8636b2126c11d2119021e93a827b179d0216042823710e2021c436408590da0214001886310e621a4584810a846f19fc03f41a18f8e08dc5dd408590da021403f80878d86000c439408585c610a443681a11052021c406875310c215941d088431f6e01fc31a83d110ce16a40ab8bc3063a0c7c20283cb0732018c09f808507921442042c24d010a097a202c1a1105215947b643d193b60b8a1d0cc9105c701fc00188731f4221b44318737021506860d0857100fe3e844ce8c9f10da217c42183a1034215c403f899d05c6327c421885f1f4238f44bf41a180fe000c33f90b116a6485c0448842810f021c42181a10e66217a043c20513461a4449d8087000642c20d0c39707a2068432e84051866012a202c867082a21c4202886c8343068433244158dc20f42202cfa10f350f4632c88431762217c32f807f00963e8420f856907431e6c43342e390be01fc00186c510e5068655588711f420b8442f82db108621b43cd886720da0b8c4f781a11f9e2c92171c2e305b6210c170885f155621c47d08865009641b4439865f0d7e258c4318b070f4211ac0d341c99fb6464a083c60703920e6c08383a087571ddc17f404b809601fa1c9c9a1011e1e62099c32f061a))) (q (ReplayFast.packedGroup 6 0x42c46480150da6231a00ac039002a231c450810b119215844878ecd118218b46f088ca80b332bc1ea8216807300dc447810b11920aac05f40158072230c00a88c70212042c4648037111e1b4c49b8864802b00e44618037111e042c46488c70da6152403288c10c5e005402c863b119a042c4648037111e1b4c06040778eca0d8200ac10b1192231c2a48015016e16ec03b40b7802a230408588c9118e152403b8d970b3600dc44789290216232431786d3016e120c1e38ab6816f024c075401582162324460862f118e005401b888f0b822bfc25880c30b8a2c7c1e788b1090626b40318833032a175c09e82cb016e0a2a061c10b119200dc44786d3240a2334060c173017e1f7a03bc0c11195019601c88c71186042c4648037111e1b4c526883300c60ad40328077109a1a346f08817119607644e14077821636e446440658216232446181691b72213202cc3c5119500e601c80bb118200dc447810b1192231c36980770216232401b888f118e1b4c2b9819d02e6016442640398216232401b888f10ca0a7c05d88c1125e231a00ac8b10072042c4648065119a484406180150936205c099811f109904ce08588c9006e223c46386d302e5047e6fe80911de20b04634820f050e1e4403c401581860194466810b119200dc44788c70da6005409986d7023d03160f78a0a818300dc44780c5018220ca099c8cd0216232401b888f0da6199c08fc2a31195043e24b865a8187042c464886500ca233490888c7002a030c465862d02a9030e08588c9006e223c14f8065119a231c3698132817f030c42640658216232408788c3116212f4463843b1142152403288cb0d3e16bc01b888f0072005408f8063170e051443280bf02fa053451f817511890516369863e817f0a3c143811d014a1c1c05f82cb08aa104420583d30af9043e03288cb118e00540878063032e14dc29e8f9908a5043e08f8037111e00e4087810b11921b4c202411f821607e4464410f8216232414f82b5055621944198e091099019608588c9006e223c46386d3116218b403282e50f261df420d40f59baa0dfa01cc11f007201ac268810b119200dc44788c7007200541c48865053e0514419810f0216232401b888f0da6450c07a88c31196152406241458216232401b888f118e1b4c14f80c1119604ce07a810f925e230201cc11f006e484457183950072231a03bc077106500e6084810b1192005408780390ac635ec2a488332302230a087c037111e042c464829100ca0ad415582b7119620cc4268817065a09b40a8816f02d629448008d368213042c08488c88073042c0bc88c8802b118c01c8231023e00547124039806e223c08588c90072233490885f7118e230c3698549021e0e3c465410f918e042c4648037111e1b4c45880f51182042c46489ad106618bc2a486d302e621346fe863f10c903d601b888f244603ae0b9884c807300dc447810b11921b242e584bd0c7a00e46c540b5862e07dc1248144807300dc447810b11921b242e584bd0c7a03d401c827f006e223c08588c90d92172c25e863d20e500e601b888f0216232435684d5119a00e41918d9523a602d415a82ab056e20cc4268817065a400205ac6ad0072365446691d30646186c35f88c702162324766877d0a7e15846bd8833026622842d98b1280731ab446686bf0b9612f40858613119100de08588c90c7a00dc2e588c701d612f401c88cd0d8e02d437280f59b261a8a05ac8c70216232401c88cd0d8e00dc0758463097a172c31e85af0bfe1a8c191827f1b2900e607588c7006e042c4648039109a18c490888b10bee230c2a480b507e600dc07592110bee230c2f988c509f6231c08588c90a92089435986df0b9604ec3bf83c110ca0b7464e8832816b00dc0759211044a1acc36f8039109a042c4648291056202d41e040eb8072213408588c9021e233407580f50532232c510886481d7073c08788cd0dbe231c01b810b11920dd436688cb053a497c19c8037021e23340e7810b1192231c1ba86cd11960a7492f88c50f3e23045dc8039109a288443288c30b960e5c2ce810b1192152431e818d13ca3274075859d0a9218c42d58a311566333c212872b068a1c64396823d0c220fb42364375918e042c46481cf118600e45ab884c867332e45d7429d8036408a0e7c10f04ea2332090cfdf0e39043e090810f11950486090819b8dca2ca2090c10b119200e4426810f11961b9409082af056220cc40b833913f1048608788cb118e042c4648039109a18c457b8d7b079a2682087c8c70216232401c884d021e15842a481211af5043e032810b0fd6232201bc037118d02d609d8816806f042c46480b511961b94087879f0d6a23044668a7d0d8e243c05a88cb0dca00dc01c884d0216232414c82af0562219441988170cce04ec19c88cd1c960a72087c0b50036232a05ac10b119200e44268631021e042c46480b500722134318819b119900de08588c90072213431880371196073c466810f80ca043a0e7c10b119200dc46580b500722134318819b8dbe21dc0aac10b11921b340328913082e1df4461819b106500de05a86e5006e1e7c35d801b09a6136c1d18cb1236645a201bc8cd006e00e4426810b1192219414c86310f3e105201bc6e50216232401c884d0c6200dc40b82b102aa20cc2b1866702f3) (q (ReplayFast.packedGroup 6 0x2c03f80030136222c44b8015018e18d442382051022223426080cd09320222063c00b11160024001809b111a141400b805f0982357c102881109322c24044c93917de121c04240098016000c04d807f002e017c004888d1116224484d86331abe07b44088499002a130449c808501120d3490d89a48113000c1d2809a80130024044801700be01fc001809b06aa0c2400a83a520f90026005807f0cfe000c04d801700123ed40638d63090e12fc2bf408980160a44332857f002e017c03f80030136022444886330192357a069c3a50029022600582910cca15fc03f80030136005c02f808904be03260f684bf1fad022600b805f00fe000c04d8355052219942bf867f05360acc0428627076e20543218d0d0073130400a400b80fe19fc001809b002e002c01c808905221f1c93480d30c960a6c159808521ee1a3463480911b52083c064848281a743b4159883a8113002c00b805f00fe19c433f8003013602243e3926906aa034c94486230d4d034e184835514d6192a044c08900720b0c16d80c7802e180402f40898006005c01c82c31706021416d805f00fe026c16c808919a2330c40440899986204201cc00b00fe19fc001809b002e017c75f8f571ac600ac3e38291043a209c5788846805701fc33f80030265002e00b805f00fe19c4001809b09be02ec04484010015005e07480d300fe02243738f770006026c06981811e7e01fc33f80390056005c0638f9102f10606069807f01d218d400b80850492398c01c802b24a20054069807f01d202240c686e70c6a19fc001809b002e021412482551cc600e40158bd30c8e086c31584c109f622da074c0e901a6000c03f809b0cfe060442381a7030a081493441a780fe03a40c088470cfe000c04d80d3242e49a20c2c0e90302204442380d311262234001809b002e00e4042882d030e3164860888b0a8e137c44841818006026c0698039002e0214648885310a226744a1853f17ba209a0bcce630d45047e0a5820281d303a4001807f0d8a026a074c64d01d2000c06040e9802e02141ad80d3002e398c01c802b1e21034e00b811f01d2166c0bc80bb0ad2034c4b187a1034d05e6074803916de01fa0aac85511ca234c3b3883a81d3005c04280030136191401c80c70dd600ac07489db030903a601c80c70006026c375807f02aa047c0158017010a05e429f856f030206b4074818d8e6606320d6c6c30132239442a876711a503a600a80e910161eac42540e9802a191435191cf080e03a20c6c017010a000c04d86450072031c375802b030b12042e14179802e0214001809b0c8a00e4063802b0cbe26740c24155802e0214001809b0c8a0bc464884810072031c01585c2823f49fc2b8865f002e00e401586bf0006026c58380c70b8500e60aa80631f122c7407880db021a05e401c86eb09d213ac373811f195e10f42188cc6823f3e2458e80f1023d061635f85c282f7118c22b84e882e71bb4446415580c605cc17c874d009e1c740aa8a2704f205ec2f6840f21a505ee0aa81730e9a09e4079922705f2254c0ba870482ab05cc17c8117002e0554901800308d105ce03181f10bd205e40b9871d198e2a0474892070862385c003811109d105ce03185e902f207c40b983250752376c1d38703087a385c276417380c617a449a81732172489c5b0817903e2005c00184690842480c6fc815509d23cd486980bb08f105e60f88041043d05ce0b983210bd2018a0b9c01505e203e4337834d002e018c2f4832b0e86172c0aa838701362c1c8f24155a4be1322099c0891ae903fe07f834a823f42e40c240178006005a085d023023a379a075c14d1baa2c8a00bc01700fd012e84f8f26802f19fc04d864d093e012c08591230902047c4488133106a234c0aa82c3186a296c2e58755002e1924869870301d5055644881330cfe120400a8675123a213a08fc0bb0ad21ce2085c49f0cfe026c044810b23da100424090c7023e211c6078855104e0bd411d8d890c1d047e8f6849f0802431c240809b0586081408f80c700c605a413680590b362da4323817d1cda296c860411f881e192403183d12089042e24f804b0cfe026c00a88910d8a234c467809b16123fe2025c505002a026c33a810b0d8a047c025841f097e215448e81338b36005c5b7404b8cfe042c282849f009635d4581867f0216047c04d86c50a0a002446e86231cce0b0c282809b00c619245f5829307a205241a686a921a648bc136411f8136042c3628505093e19fc00a86750f9e047c891804b1e7e2c0c6ba8c6300c605840e2411f8b52026c3e7810b0d8a141400a86750c9a047c32585411e7e2c0c52d82850ea9047e2d48505093e047c24384bf0a7e31a43468091065205442868d97131d047e33f80150cea19340d6811f08321d5208fc6c5239d042e24f809b002a042c35f8f2922462e84891849f0136223492e84c100c6068c08f884713f624ca08fc1a3105a141412a8fa3112a005c0bd8ffe8217141424f867f0cc626ac32f8291059a211c29f882d0112055c44b85a917860c140318fa3112a005c58e85e90213434c3a640eb83f60bea061c05f1109030604d88f4817f0c9c36c83731a561a5c6f18a50816f24a43478ddc80cb16cc14a81691fc60f546104039963a2e5c7c4403781e2036a00ac0150266213200ac037111e) (ReplayFast.packedGroup 6 0x1dba062c383148e0b2c5bc91950d7e0a4402b83050136048c05580bda2920262055c9c30f02126c3cb881c8137000c5c740998006194a03fc383148e0b2c5bc8de701d6284c6eb814b022a3f74079817b1d3101665fb8059034100de1c1828f031e000c1c1828905220a3c02b807f03520534591803706060c1408c91950d7e2e3c044c0031dd231e203fc3831602018a02bc38300ae0a3c03f8b2300c501fe1c18057051e01fc0a6822705ee2fda03fc38300ae0a2414780890426171c22080991602067404d807f0a3d022602b80890132026e1c1828f0a66069402240998706026418140898706015c147818f07060c0c0448099a2be00da044c38300ae0a24580851d00ff0994183405780ae009a03bc0031de6239a02ccbf703ea01343b740578706375c0f58003070603ac68c829100ae48446f391952042172c35f807705820afc03f811502160bf482480bb00b2258c2cd853f1386451a03fc38301d6346403b82c1014901de90890211bce07941c180eb1a3201fc05180bd00ee001a03fd211204201ec6f3814b03ca01fc81180a480ff000c1c180eb1a320bb46f985f51c4615b413483e503a603fc1ff824c80af0e0c02b807f1bce022401b81eb242102260018383004e0a3c0be88f30c7a23a40448e35034a20fc47085510e1623ba044c07f010b48446f3407f80ae0e0c03f8085011233345fb40898ede01340788aeb15f9021600185cb11e60e0c147817d1a8a17d48c488e080ff015c1c18037029a01fc147403785f600dc181407f870603ac68c805703ca08ac00380a5058e0b0405e807782f603fc7b58a3480af0e0c034806700ae047408a80f50146379c805838105fa047c35f80eb1a322b9c811876100ee39142b68e0903a60f9487283fb0a4501de00188ef052223cc45e88230936380c41f405787060a3c02b8de7168604640a6830280af000c1c1828f02fa23cc31e88e90b9601840ca8b01107e23842a88ad68057189402b8d950056497c1c380991b2a00ac92f8119022a018c0018d95005617c402b80150cde17ac92f838700ee235c0168cc70ed623844798a710a921ae435f8521029205a4147844c80ef141400a866f1b2a00ac2f588e100ae497c1c380850b22434c17d8e5506060104109810d00a601dc21e8871013601fc278408580ae3654015925f070e163c05580891b2a00ac92f87730006021400a866f11e629c4497889a810b000c6ca802b0bd614142be805724be0e1c00a866f013621c467781150109026e001809b11e502ae0018505002a19bc6ca802b0bd623844798a710a92172c31083e681370a7c14c889b06422162044c057002a19bc6ca802b0bd623842f8925f0136018c06c8cc702421dac218808908123f2204dc0571b2a00ac92f838701333e240314085800600543378d95005617ac47088f314e2152402b85cb0c420a4404288711aae3462042c003010a23ca03bc0030b9601dc47940898006005433785051b2a00ac2f588e111e629c42a485cb0c4223fa042c29f0532226c4cb885880ff000c35f80150cde23cc4878a7080bf0e0c0628044805700ac0314045a4221af2021d2111c8d00ae02b81f1150200ac2f4870321a6015c0f8920312a636545568373005617a400a866f150210dc6578859113611641a6837110e2188401683150ef500ae00180150cde015c6ca837110e223cc556837311360a7c4a981f1240611641c2845102ea2a0430d874d01e6489c0158109005a29c466a877d107d00ae35f84ec802f000c28088988017002c814884680170aac3af88108013000c45d83f71271000e0048c910012005c005800300fe127c04d908b010a1b0c0dd40178056002493f80090c72005a01ec2610781005e022800b07d6005c021882704d6000c01e821c8087002c1f5803d0112005c02f80f9146e212c004801700be000c24f873301360214021880a81130114427801700fe19fc6e180030439011601589db001100ae00a800b001200ac001809b008a212c39984c124750116001809b002e017c12580091762127c331808505220b7c1b18b490de1002e004800b011202646488009015608dc62980c90d7e0112064c00918a635d404d802b0012005c02f897321263a3439740ab8852002204cc009002e017c36e8a9d155e424c5e98291109622e441888b3146e03e418d8c768113227c005c009002e017c0058003093e1b9c3998c910136021433188131aca0d8c644400b801210a4004800b05be0b8401982070056000c022c00900160b2400b82d5010a0b8416f805f013601fc0228f73036e0264361830f02ee234a015c6e70011002e1d7800980fe19fc24080170006002400580c9005647b46888085170641ac055402b8012002c064801700be000c04d802b22460222055c07f002e3d5c33f80030136017c446884b102a05cc70a80ab0739032603f867f0006327c90b91bc8017005c02f807f0cfe000c04d80090016485c64f80c724d1002e00480030136005c064802b2246002a064c0090006026c00b91ed00172e0c06940098012005c02f80030136002c063c35501a50026004801700fe19fc001809b0192031c41840c9a51217ec7a740c7802e017c005800301363f844254009802e017c03f800b0612000c04d83550012081441888b924662052044c0850c8a2822005c0090a0a))))) (q (q (q (ReplayFast.packedGroup 6 0x1b4c1c481a700be0984489405f8712069c08482a3108e21543698851071602ac4228389034e0424151884710aa1b4c428805f04d6244a055c38910b20b04151884702122154777838d10a602e41ae80aa81730a8c42a838910b23bbc1c6885302120b0442389b11086355442884bd099a135435884d9109629941f4884907a6293420580b900650e3642c81a70212211c3698b3687130a8c42a82c110a2005436b8331108a19f41c488530c76166c425838d003a2aca1c6c109108e1b4c4bb8849149a31021c5c25b12250e2636b8ae886bb0a8c084825b0e7a09a2167c51b0a4215e43d742a3853604241ae837910aa0b3c17a82a31a06071c413856308de3b32167c35d0f3e0b3a151c35d10960a8c160829b1d1204221aec85506ba215408482c105e20dee2b080bb10910d761ae837b02120be490882590e1e1b7c12f824316310d76425837b06ba042417c92110e1e0a6c6be829508ea35fa1bdc29b02123b3400a884305360bd400d827510a6214433c80bf1aca359a1aec2f50036214c13a8b8d10a21e7c6089061109e0bc4425829b021218f4387825906ba35f4284891b15060f1c42483d9006211d4205435d84b20424387813b05220bd436f836102710be612c86df06f6090412f42cf85e20a6c084837910960a8c744865705ea0a4417c8059045e0a1a151c6df0212126c405813b038e0a7672580588537069c3cf823c84bf0a44593870e836b240c08f829b02e906660d1835c804b009444681b51126066444588970a92005c4f54199908e0ac44088bab04b606d4148802503320a7401882cf000e0e241e982a304be2272151c63d1126225c2a4889124223e1c151438988ea102c2098461170e15e4151c891112e097c44e8de705f221d4798889a84bf224c44887f7112d066612d8847056220441488bab00620b3c0da83d916ee097c205871308ea001c0cc82a323ee227493484b100c6120c79b81b284bf06d444983d311220f1c42382b110222eac01883d916ee22340128897002e18f41c48485156e225c2cd85a904be12c431d869b113a0cbc601900710e90e260da8a43112504ae4ef812a84430af41104113822618ea1c0c54d07010e1622d916c810f15b404340018b3e00020bfc38302fd0c5e368867f0056247a03fc635062e19fc03f41078c0a041a089c11318a10e063658c9680770ecc01d431183ee3ea2043c5e3010d037e18880de801b003420e42ef85de2d921bac04f1a410d8625a91b28697462408a434583f2395a19cc1f717010ca649580c080031b34000415b8176059a008c01102b507062b981c0803f15cc00f43278dbe135a191c04112f90c562b9853a860f405c0f643038f0203ca17ec78901e90be636b866685ef4a3c08f4229845207e217ad1f902110bc68b2810885db461c08542eba2920452170ce3701e90b7e7e9810c85b73c2407942d99d86030216acf8301e90b367a480c085932f3409042c39202047a160c9090211080610081748547096c5d58199052237d214ec25b175622340cc82911bea3d24143834d01a500960da9003108e005c31e825b0d7e36647079295112a00945d78d13028506d642382b110222eac12d82910526222c14e86bf0546383c51c913f03690a8e148825b1756211c15888110526222c14e819d1c5a383a14ec88d002e0b9444b4293806215cc0ce86290312128c586426984d2096c5d588471096097c0d392111bce21541498855108e1b3c14ac2e510910a4e4228609149a213a134c26904d7098442382b71016096c148925f07162b72134c5cb108e212c12f86cf1e9209968e7801484c32e34425884704be1b3c12d8015239e216c01b8f570d9e069c8b0425f90b20454155889a8007000c3b1425b800623f212cc0030e0108f6001825a846f000c5ba41b9800606e2118c0031e05015600180548457000c6154229800646e2113c0032295089600190ae843f000c824421d8006471a10dc0031229081e0018bb281af000c06b4205800640d2101c0031f4d07ee0018fbe83f3000c77c41f780063a6a0fac0031dd107b60018eda83d7000c75541e580063aba0ecc0031c51073e0018f24838b000c74341bb80063bd20dbc00314f106b60018efa834f000c74f41a580063a3a0d0c0031cb5067e0018728831f000c6f4418d800634ca0c2c00318b906060018bc682f7000c175417980060bb20bbc0030dd105d6001883c82e7000c3bc413380062262090c00311cd047e001886e8233000c4764115800623ca086c0031155042e00188ba8213000c42b40ff8006208207cc0030b0103d600188de81e7000c46a40ef8006160a075c0030af903a600188fa81b3000c70640cd871a14d2064c63d14cd031652e92110452480a055c6cf14c502160018bcf10de467c44c407f80561a1a02cd2112041015e0018ecd238d00de01b8057033e018a02bc03700d60e0c07a81eb00c500de01b9211232900de1c1808505fa0c1402b86bf01360e0c01b805901d6346404282fd07661afc182829100fe015c06282c1024602ac12c40c580060e0c01b805901d6346404282fd07661afc1488dd700fe052c02b8ee905da028c74c8d8d18f102161c1803700b203ac68c82911bae01fc0a581150ede3a6402780ef1b1a3b94042800300ae3ba423191950d7e31e447986df074101fe062848b00fe) (q (ReplayFast.packedGroup 6 0x27a09cc13502a5027e12d80af046a0b6412c8189011e08f416d8109019e2c1c0858253026a0924148862b0362125438b84b3021605cc115855d09f216e404f8139069a0a02129c227021a05cc2cd802b03da0454129898315761a1412b850d07961462129c115005604640b98241095212ac4c186850732095c28682530a16027c27b4253873e094c2ee85db06d612ca129cb3107e21d62120c11500561a0a11ac0af011e096c11a8015015e068404781890212092411e825b0db245740c0822b19b508d608a80290b81033e148825b04b2023c11a803102761b7c0e682050036413c067423584b202bc047825b0522081400d823503d5081609d82050b8104d633a8014815f023c0c4825b04b20a4414c80b9015e04d46ba8235806204ec60d8ce92036047411a8041202a413a11ac57309d613a401d8477202a172209ac08f04b2096c09a813b040b1b940e685c5087a0fb209ac01b04b502be057825904b604ec37281cd0197294437283ed06ea10f402940af83120a64047918505e202e442d82df0d8e43fc17640a780622d7c1718026811f09640478a4d05bd023e1f582590312081414c808f00061c3c057825b230a04ec05385bf0b7a11e41f640a78172216c42c800103862142047c2050e1e02bc12c825b052216d459285b7026a08fc04784791b2e029c12680ca840b08d408a820503da069c16c859b21de096c12c8189015e042414b80ff040a0b645838119046a07b408a824102760a4480a8253164a014c00190d1087a2d4452b42538312081416c8b07046a00ac0f690ad0216099408580d306c61a8414280c28483166c13c80ad815a030a11ac18902120a5c07f80af04b2096c14889a10b7a0cec11a86e5096e3fac12080071aa6046c60d8478846b096c2de8259052204e2102c25b015e08140c48109052e03fc12c829102761b7c1e083230482001c9088958815f062412c825b015e02e414c829701fe133436f8b19039b090c1098fea835f27c407a40af85b2062412c825b015e0a648c286c70f3e069c52682df05ca212a053c08f014e032a057cb0705b2062412c825b05220464084829701fe04ec05789a1164a07b408a80030eaa35a40d7805321a211cc6ef41af960e014412181af16a9070e2b6874a815f096c0c48109052e03fc09d811905b201a42cd8259052202bc3cf811519d208d401881cd0386043485180f50a963252057c18902120a5c07f825904b6094c372833b015d094e0f6829104b606240278109052e03fc09d82d9035e06ce069810a835f0d341b183b91bb6030a0c4c86d035e096c3cf811f10e21b340c482df0ac2210c31881d6835f047c8c281af05b21b1c0c482df05b6156c421863105863a220d7c1b310e206bc62841b3823e46140d782db0e1e210c12d82910cfe04ec36f83bd06e606cc187885c83af27ac17641af860a047c16d88430c62075c8c281af05da21a40c482df023e096c00d89770005075e0c482c304b6047c8c2825303120b7c0eb82da84a7047c363827510e5075e2ad84391085033e0678f2d09d506ce08f88430c6206be01588710d9a2c5a0c4c11f0e1e0964018811f04b60a4409d81d701a20fa423b8139031221cc36f825f077a090c07d8ddb0691062634f81af023e096412d829107d2075c23b8139006228040c481b3216215e40ea8163004d06ce2b9853883130964018829104b604ec08f81d708ee03441fe8189036506be12c825b023e075c23a82910276094c00381af05f3065c03041af84b2096c08f81d7052204ec1f48477027206bc129c03107e5075e38783e904b200c412d813b05220be416c81d704a60fce0338ce884a700c4500813b1e5a04ec27786e507e606be0d7825321610fce09d8031032e018467441d7806228040eb88690ae64704208845f05d10be6387825b05f248446bf41d7806204ec0eb824307da3cac2bc85e503a90fb63728a5109e1075e0eb83c10af21b9479543e985220964018825b0276280408d8ce887cf15342a4817487cb09541578200879b3a24160875f079a206a1ecc10b056220521e6c2b11246207a0b3c579017600c40b343c58e7e23c21d9c2b112250d762cd835d0546045431d80c10f3e08c43aa83b2876f3f8406143b3802a473c08543af852e03fa1d4cc7d02150e9e137827302de05ea1d0c78502150e761d2810a872b09240618037023d0e3e61880c2871b33ac07a42ad855a03fa1c5c32d18d10e268bf883b0ace22a21aec1210232167407943158dae37aa151c1210b3e0462135c2a3108e04243698854817302e442a426196de113a021cc57008502e602f8261109e02e4134c56d01761d2a05cc2a3108e209c0848bab04c2213c36980b907d61df40d3863b18a212c436b929e8173042441382a31756017c42386d3109202e43be426182120a8c42386d304c2243c02f82a302120a4412d8bab161a0c546c1426182120a8c42386d322c503162f586d71c5e031450340b9817608f202fc85500be213c08482a3108e24bc13080b905464a5412d426182120a8c42388550da6017c427823d10b216a4130829104b62eac1348d591ad9098602f884f10aa0424151892f108d02e6151884700be02e4084884f125e215205cc10900be0a8c13080b90dae097205cc2a30212096c0bf82608157153c542405f90a20a8c423810910aa) (ReplayFast.packedGroup 6 0x5e010801709621afc669823118a23fa40b780688043378400b84b10d7e334c032802106ae3fa489b820a80cb08c400b402182da0d5a00bc017165612e403280af02de37840108123035e125c451890f115102be00b80dd015d02de11b81c101d102be05b8017165612e405783cf00d2018c24185b904ce2fac0d1814d07a103be441881f10da179c45c40b7816e005c06ecb2b09720cfc36b820b06ad02de00b832d1706019400a8123074a41fa034cb2b09720cfc1e7847717161a3c222842308b601a409e8b1e815f37840d9401798a212c40b580af012209cc0a887a5002e3784634869b200a120c031859b078e052411b850d026e224446c88d3106a04041c08dc91ca6233c2e58cb307f614f2057c4b118a2005c80280930d3616e42cd830d19a6120c03180b701de0f1c06e814b02a208dc057850d1122236446988350702233a057c135084202bc09681010eee045c5804135a2121e9a00bcc5102d6005c0488134802f05ac00b813481df018c0778ddc826b12c46f080630906316c1e78a4a809f04e4027888c802f01940108de102be005c09a82370cb5005e01080651bc2057c00a80170245057e181862f02bd005e32d914f05ee073c8ac801682d712c40b541d58a7e089c2f18388839b073444a888d0eba225a0e6c1cd116e22e467e8878839b13041d28c311e2a1d7444141b3844a019401081af844e196a0b5c06500421a6c6f0822702d605b60488995090505ae112865a827319d42608310809f22dc431804f117101960998065027205ac196816c82df02448e5416da52a030c0608355036505ae09c8cd300ca04cc25892950d36401418681190182018c2cd85b90126037405b8175046e2a446e483810b9603d42cc9109084104e62588065027202441c58c6901862cac241844106ae05b209cc13300ca05ac19680c3067e2cac0b686d7027105b609980c103ca1ea20b5cde101e6314406087550242046409a8e1902e904d615f8d2281df09bc0b0817a80cb019466986d704061b5c0d980c0819b3eac2f580cc80cb019407780c1096218ec62886d724c610d45954065a4460304077806500c503be0908119023e04cc0fb804f86b63362010c16b004204d4258804f065a05b434680910ca21a2c0a8823709060f1c2198441079e07cc0778739159a25ec179889082db0a4409a802103360722027c4b102d6013c0108135052231a4136900502a20b240e4816f02da0adc40f87e7103105b644b87e7112105ae010813505222cac634826f04da024c029816b039104e6105863a80430a4409a81330272008407f82b3033605d2010c68d0042018a09cc1351bc20a4409c809702da1a34634820f035e01e414541b58522066a0b6c135026603fc15981750272025c14889d300c504e60998135027206bc0ba82b301fe1a340488c69041e2cac52891ca827304e40b68175035f0a4409a819b80c61a2c0c9c19517d505b60998135056603fc346809118d2083c48641398216030409981350c8600542608759044a0e2c1c74135810a1a2c08ec1b5120a04ca065c0cb1315046e0d18bea819f047c34f8b071ae2030a065c051015b12e4372813b07da10f434a408f812646642b68aa707aa014c031819702d900e61b189be800704d401c80c10006032c12c825b0dbe04ba01dc23f0ae600c409d8139183500e601d81350072042a01dc135019e1a7c0658259000600c412d82910276306c674811b023a023c253895909d211dc05681eb0ae600ec80a823f00a502b60018a4d04b1023e00180cb04b20a4412d8135019e045408c86c303ee00ac04785a901e6029c0d7408f826a033c08a81190d86069c55d4003811e032c12c825b00061b940cd924f0d29000e0568135022a096c0148135023202b412d810d000609d41d080f4815b04d408c8109011e096416c81ed0326172c3aa85d501ea070c16d8115023216a40c480ac832704d416c81ed160e00ac00a86a30982042a0c4ca8100c5054e2ee8192826b0bb40c482990172033c0d38859026a0b7c8c2885b0d820b9209ac18905320734422825902a604d418280cb04b60a4401885730276306c05381d719d2394c17f874105f207520ebc031203633a2053c13b014d073606581890532096c09d9185049e096405c885b06c6033c42c86c1034e054c31e829110960b9416f8031183633a404b811d050205f4174419b8dca3fac34e824314a1054e0c482990172054c0678d7482a7062414c80b910b64614428819b02a6000a0cdc25b12da069c0c4829910a2461412c80b910b61b1c4918a4d23fa0b7a0a9c001019e216209ccce9023a046c58f8053025e00ec80a413582720b6c11e813503120a6405c885b04b6461460686c7003600ac58b8858827304d412c8189053202e442d81390ada303a09cc259011e25fa09ac1890532023c12c81350a7e25fc1784135a30a033c0d3825903120a6405c885b10b21b04065825b052204ec09a813905be00c460d8a4d05b616a43068ce908ce093209cc1890532033c0d388590172216c36081d6826b02e450d885a819f023c0cd825a811f023c065c1890e1e0ebc08440af800e141c88f409f9262030a047c23505b2023c06780af0312042416d823d04b2096c0858253013e1afc0e6813b0195027e057823505b20624583810b026a046409c89bd15f6))) (q (ReplayFast.packedGroup 6 0x9d40024067a2ae3a2201ec3891d99006e0a5803d0036210400286e5072e2ef446c88f100da04ec03390c280db00f403680dc8037001401e801b01ba032c036c3b1104900f60a5803c80cf0494002403d800a006c03680dd000a1b942588135028a04ec16389f909e211541bb84d100ce00f20a2c14502be11bc100413581ba01b40658155028a00542f782fd0d8e057c09a8b0907b1057e2f786c706790556002801f0449032e25880050dca032a092c2d3044501b60a1815f000a1b9425880151a56049411b80dd000a1b942f788b90276125c27888a908ee008c036859b02a9057e0a180dd02be001437284b1002a34ac092415f896200143728695040a17ba0a6c0050dca25aa0a4c6c714be248c32a88a501fa0f32053c2dd014d04963638339098222dc09288788287006c002413781de1b1c5cc41258d8e173c0a140dd800a1e7c002801b0dca12c46958baf0c7a0e5c0a2823d024a03a4566813702922ef446c88e3078a16742c581db01ba1c2c0a8817d1a750526074816a826f001400d81250292005447888d311ca22e409b88dc824b05140a480050dca0e5c0af814d003e05b44208125177905b611b816c829b0514258800500361b940a6817910b61fcc15888250197032c102869c82f3089c0af814502db08f40b5c6c71d11053611381450299057e0a2823d02920054002863d11e222e442a84c1091e025c71083e500e1053611e865681df21b46e680ee829305240a5c79f0009052600286e5096234ac00d8145029208f400186550d8e468c46c4149847a359431e88d311ca19ec44141458e4200120a1cbf30e7503be478886d11060d8c077408b869e28ac1cd808b0472098a09ec35d0e92048209cc2bf1b1d04de2a185df14520a441064135909636148e74131823a3b32096c9130efa20da080c8e301f7244c47840dd89ea24b2024c75d0215005e0d880f8800b005c00286bf009209fc38d8ae501ba12c4902834101ee13ac03184cd099e141c210925f0b31012602480dd000a1afc00b84b10226120c1e9915104b9012600286bf00920cc400b80dd096231449028ae5253a0d02024c0dd009203cc086810b020203d40cf854507ba04845418118809304b406e8005002e09ac02780e9009203ea096c0dd0203001435f84b1002e0c545b18ac481f708944b040dd84620012069cbdf11b903362f585951f5603345f6856d0ef637bc1e140c58ada0eb204ac4f30cfa2f22012c0b90522000c153818d1a31002e1658a46800b005c2588005001631440bf920507461b5c94a8ae500a6171407d80f7004a0f4c3cc402595ca324a010c025056e3ff2005c0050962005c005806300420f4c2419033012a3f3c1c9902f00a6376423b81490aa63d341c28fc6812b002c258802107a6120c52680bb00c6001400b913d02f2309404a8beb01f605341868301018a04cc060811902120edc0ba40c5802a04b442d88f116ae238a010c0c50216005406084c1026607941c780c502160304031801503ca0082062c01700c6005400580050246031406e80d303ca2dfc2608ed5047a040408b8c40825b07940e640c58016079400b80dd01a6048c0318015000a12c433a84c1213e031208bc2cb052503162608675018a3c9a080c53f046e0b2c0cc40c5834603148e784830b96293c1fc853681bb018c002801701ba015611e8055121e0c0c32a40dd8522064c5d540d3859a0d4202ac855103e17bc3af400b83ca002c09980c102160054260838f021600540318021898219d48e7909f0ea9002e0f2800501a60054031812300160084091801710b623c408088ae80432dfc02a84c1039a172c76a85b30b262fb4527400b8016048c0698005002e008403182cb032a058c1438dd91f2e128c1c9851303a100861c48e731882125c31888488017005c112800b0041034e00b823d044e019409140c5898219d479383690749019676689eb22a901565bf91cf129e22341aa8878809f0aac012400f844a1952002c00f0dae12c41d1920518a2013c031811309060f4c1e780050a4e014c2e2842101ee13ac267925f22e5013e0d0800f0dae12c41d18c51002e000c027811f00aa24a42dc929c80ab04cc62886d709620e8c00b8055253e012202ac10b0dae03fc02a8dcf18fe050a02ac015024219e405c8249047a2b6463e80f5069a0c52027c4b1001e0e8c00b80b9000618c402780c50b6603a4766404f801e1b5c25883a300ca01244d085bd21bd012603186d709620e8c90280170b8a2b1457f843d06c2139c09884cd2422036c8998948801f003c08f810b023203040998c8b0029003e024800f002e000c027885b065202ec1e98fcf13420154185404f809e04b4583801500c6048c33a8bb6809f2c1c02740498092042c024820301a60302024c0170006012442d88af06fa23c2024c4b1022e0374024812d970600541d28122809316cc186801700060cbc0318dd907aa058c28d838901f20c2c024884710aa05144214117960e005c027885b115e23c445f81018c620b92027c04f0029037600b8003047a01a61138ecc801f005c0078133023e03040858109049233ec07f400f80d2005c00184b101ba0f4c5268483006610340ad86310a7e003c72040dd847a02be8a78e77060615542f7406980ca080c00b81ba80cb005c00182250043270432d84a110a9) (q (ReplayFast.packedGroup 6 0x23740d3825910aa099c00182b1103e097404a9139039a00dc940409584ce000c42a82b1103e097445c84971152306c46e88d30c7a069c4788015012a3dec025c4c10096009a135c4cb06ce26fa133c04304c7098c45c849702ce22a2131c81f093a097e52688a884bb03f44548497117109661f28bde84af069c069425381d206ea126d1571d99090623782ad021108fe0cf802a847b0c4c2558f5a834726a467a82cb15be2c320bcc0bb0e7103762d280dd0731055e0d386548037010c08480f3022a006c11e81328037075c1cb80430182042407981150216055c1ae8121003604643aa8a570302183c26581a309261c7c18d812a82af010c08580c1021203cc08a817303b204640e885a9003608fc00a824102ea055c5e1831f049a047c00284a902f1093608a80f3023216a4120817502ae2f0c182836d0b1d090608a80f3023216a400d817303b2006408f8005095212ac0bcc39f02a7473c0bc8152847f010c08a80f30212030404f811881bb12a406e423d862e0462006c00d068508e600689f0800b00141204235801a2cea064c00d019100de00280368137001404d404b801a012a114c00521a505060068140844700147e4412b801a04aa10dc00d114d08660028da88423001438a420d800a43da105c0050451082600290fe840f001417a4205800a46f2100c005069507fe006821a83f300145b041f7800a0baa0fac005216107ce0028d7483db001485641eb801a427a0f1c00505c10786002834483bf001418341db800a07e20ecc00503e9075e00281ec83a300140f541cf800a3b720e6c0051d25070600281d8837f00340f141bd801a3ab20ddc0051cf506ce0028ea8834f00140d341af801a33220d1c00d043106660068c4a831b003456d418b801a260a0c0c00d137900fe006803e82ff003448e4179801a2bea0bbc00502ed05b6006858c82d70014474415f800a21c208ac00502290566002889a82ab001442c414d800a208a0a5c00511c1051600288f6828700144564135800a22f2097c0050691049e0028346824b001446b4111800a1702073c00d0d1103760068682817300343424089800a20fa030c005110d010e00281f5000e010c46b88cf198a234a021c005000e07d4030854300863422034c3831da5010e00280b900d2010c36f800700c2150c0fa8a291d9a1b3445c85ef092e04ec04488a8817300140348007008602e403084f30a8607d45148bdf0d9a20ec2f78157038e21b41248acb0d022492034c0050086001c03081f500d2001436f8543117a2a144568a290936208c09d8089853a04ba034c00501721b7c477883f1e2601a203ec0050496092444388711aaa00da034c0050c7a0c6c4748d55121e21c40c3807c80c300140fa80e905c23b32021c005000e1b6a01dc00d0b621a140ff850a806300140444013800a26340fc4007800a004c003827503f1004e00281ed000f001401d800703ea004c2f588d300623b3429f8207143201840734031800a049446940138076001c05c88d300d200c4009403b921e001406e80eb000e02e40fa8ecd0a7e089c01d800d04ea45e201dc59b16de3eac62b80e721fa010c9088111163e1082003c0050076001c02e88f6800f001c00a4069800a0492003c00503ea001c034405590f200644314007800a00ec0fa81270412001c00688b30982015408b8fa4800f00140fa803b026a08240938573000e20644bc88b2826b001401d890f11ad049e002803b024b07d406b8ecc807700ec00a4113892e228a01dc8f1000a00ec0fa86551d9a03ac06e82270c7a22e42f784c1022e3e34686403b81ba00c600281f51d9a14fc1138055000f0b7411f8c1b006200ec8e080a3024e001a075c00511dd037600281f500e1033e0028859109e2c3c42a4099800a0262065c0e914c502fe4b485fc817b001405e40ad8006007c1f24071846e3b32036c00504960e52015c00d0c55006e18e81591785004e002800d112231ac46b400d805600160a580050dca00340098337003605d403880c1096239d469580ff018601b408f81b906c60a841d4406d800a0cdc25892371cea00340df82bd042201e45f54013800a1b94006806d02ea0424079818106360462006c005001a079413a819e801b052c00d80050026003402c80c0801b006c0a1800500260b1413b80f3001a03d427980e9021606c400a84c10dca36bc06181210ce60d7408c80f50baa2a0c2c586ab07c207840ef836701020872009c01b01e6003407a84f301d2042c0b98119000a047c0a1835d0242173405680c1002a19e403881090006092411e8a831236142405f83e107be030c0c58c4d06be1c9c00940ad8036003407a81430242042c339801b0232173400286e50159003600280cf003e032c00d810d044e053400286e5019e0b146d780c304ea03045bf823d01e6042c07f822502860d74090822b0eaa0054260850907b6162c24783c90019032e0a180ca819f006c002827501821b94085814302421d5433980ad802a12c42608d2b019d006e00d806d00e306f4002406d800a1e7c00d80b9000a1b6403680ad01ba071c01980eb14420de435b846307ca0a6c2528c61131610f40388ce304490376002801b015a01667a28058815b000c00d800501721b64252806d01d231842589205131602b42208961044a044c241406d8036) (ReplayFast.packedGroup 6 0xc5c079817f0546166c00c83d3149a27bc1678063035649dc2cb9133084207e417d40198012003c02f800b000a04cc08f82490216096c061834f18fa1234007805f00120454005811f023200140fd813302e6096c00a81db034e05fc11a85ad0115002e007805f0012006c00c8291000a06140ba8133055203fc005838300d20a2402280a324bd002e004800f00be00140998019055203fc08a80c3030a05d408c860901e6059c00d8d5503b605fc03f859b094e018c005819502c61ac43579013029e164c1ea81e7208e407c0294019801203d408c80190a9604341f38a4d01d1006600c801b801e002400281db006e070200cc00f0012046408a80050266017c00c801b003f0c5c07940198012030c2c28009034e04540028133023203d400780150216017c12581fb02e6076c0cc817f00fe08d42d6801907323f5403186ff027e168c0df4009801e002402f401b800a00dc1c1806306e22c747c485f103f203c421089b4801f003c060811901ea1754085800503b6099200cc731020e03941cf400f800a076c0d3800903e60b040078bab10962934032400f801200141608006801300140ed81a7009e00240968005009e076c12b400b8016018a004c005009e010c0ed81a7149a0932003c1db034e3b32002c007000a000c0048019001e05d40e38240803300240028003000e006400d8241129a05d200cc0070182002400280030232042408a80f3003609040ba8019013d006e0f281d7000a000c0048291000e069c054801b00aa069200dc0070232042c0f281d701820024002800304ee0e5c0d880190576030c391818118e209ac2494009800a000c0038109034e03d402c9139024201b427d823e800b001413a8008801f0de46814009833e001c07a80050212069c0048081023e0924007818d0241002600380f50012042c08c8109022a069c061830f001e048454f8785010604344af81510435003e003800500520452004c00701ea03cc0038005034e042400480c30102047c2798249034e00aa004c4f3049600aa002c1e5002a001c060810b03ae473c00f800500b202ec5b98007021a0054060810b0982006c2e58755001e00b408f800900c62a042f48b251ca632ca00fc00504d20162004c00901fd006e00a800500b2075c00380c1034e0694061810b0982473c01c85cb2302047a002c015000e069c08a81d70232006c06b80c100b20424113801f023e03cc2d4810b000a12ac2548173022a054c0c5839e80b3001c025c10b0182046407a81d716120052016c3251bb61c0c59283d51541003e1b68756800f001c13a802c800f00b40d381d7001e05540758007015a050c1728134801f075c01681a7000e003c42d88f1117e02b417288ae801f001c0eb800f1096215401681a7009602ec14a404b909e21543a7802d00060a44025884500ab37bc6e5404b802a16a40c083a5034e0bbc05c84a901bd003e003800303ae00b431e80ad07ca012c0078015098234341a68d02801f00b4007827700aa24c4459400f844e22e410488a8800f003c0eb81a7000e00f2007c05903ae069c0078007805a02ec0034067852a212a02cc02d000e029c0e1404b8ada06744b1402d834e012c0aa814b01d6152402c86bf03ae01f409a806707ca010c04a815f031a02ac0b58143005a195c1e982cf0a42165490385f303be484405f849b029902fe09d903b163102560258067011205541f2805903ae04d40a581a7038e053424d900880cf012c09a814b034e019c001804301560252033c04b026a0164075814b0a9205540d382c500ce04ec0a682b113890256526814280b3012c075814b02aa069c02c83b30299016602580eb02aa069c02c83e50259016602580eb0296069c04a8059026a03f41728142812b012c09a82dd0276010c00180950dbe19847258243039902560a5812501d6152431e81a7028a08e474484850fed016600189128097012c366820703c6016404a883b0aa2207c15881a70bde195a04ac2070d9a207c15880431422097a02cc04b0d9a075c0f1820700b20f9441d81c710da061c10385510d9a22e40eb863d034e200c32b84890a5a00a4472405980961b3409d81a705ba019c001804304c6293402c406783ae1afc10583790102198472583bd048608cc908806680b3455c32b404b812a0a44001805910a20f94158881b0276012c47186df22720de4330808101c2392c121921110ee019e05f812e8097016404a800310a20f9403381a70292016404a885107ca0ac440d88b500ce18f40d3812b002a012c17288a4809722d40258c1a8257019c02c88cf10a224c443f405980b2017c5998014810344e401b4059812a000c02c836d07ca0a44523806280b3025415883e500ce152400181a7010204ac02c8825117e03f44f588ae8257019c04a800301020f9402c88891e622362040c015012a0abc1f280670a92000c13b863d072e069c2ea81471d1206bc58484c5098e0f6443c80fd06ca227c249871f02560fbc040412b83fa04ac30a41478d3e0abc00182770baa152431e903f040a06ec0d7836504d6060424280818a5e14a40a380808293052416a80fd05f9025603381a7025a010c03381a71d9a29348a94067834e237442a8259012a21540d3815700060ac440f825301fa019a129c09504a5055e04a8156839b484458c409590aa)))) (q (q (ReplayFast.packedGroup 6 0x18b43668c1c802f01d413a81d900fa001c074807700aa01bc00b8e391dbe1b34021800700de392467340758006001c041807503920a4404884fd0006001c0418075039224143468c690432013c0018007010601d448281c918d21a34107812701ee0864048817705222a2c241840309e1027e2a48e00812f207c15c883a8107000c03a81d7000e0a44041803300da2e6c3168b9d012e0b9c04c83891839026600184af017611dc5bb8063170e05a47e28e64812f01d40038083173601041488057012b01b486b82b906b1020e03a80070522020c5b9808b9526000a041c0031cea368c199802c80ff3fbc55d823d09520e7a03ac003000e01f403b806f1c7201d40438edf0b5207640eb8291000602e41828d22802f005c0034075800601f40eb800700ee01540378075167218b45268c1c80fb000c0da800680ef1a2c001407583ea0a9410640718336000a037c15f054a0532036c08905720532034c159053e057a030c159056a022202ac81b054a21a2020c8410572209200bc80f054a2172003c63d000e005c030804100d204d40ed839700aa050c24b806d00ba057c127806f011201c40a6809d005e016e05880b301c6011c3ad810500b501c602a8143092e017c036406f8abe000a02ac055029a126c05d806d83b207dc32b406983ae010600b81350082050c24b86f501d500f600191991a5e00f202cc003026a126c634814c8083001c05d80bd002f01a40d68016807b000c09c9199154e09ec0f68441006a014c0478213074d005e00b80410c5a001c01e800304f60162034c003002e010431680070abe0e2402f821f0cad016e02d870d0251019e10b800280bf000c1698790802f010400b822700bd005e02082270c5a013400b406580060afc0cd40138026075a020c0070176010202fc1ad14c5010602081ad0c5a01c4001805f008206b4316868b015d017e02081ad0c5a001c03880030ae601ba020c00704ea010202ec0031bde34a202cc21f13850106001804103ae18b400380bb1a5e01c2020c041000e02ec02c80ef00ba075c316833d026d016600182bd00af046c0314041800e0104001856b236a49ac28e40418006075c8e1823714c500b60018d9702de014a003c041029600b40a18057029a001c075854900b2052c1118143026a126c02f8af502bd017e001904113d100b60208057029a04d424d800701d6052c2a48061005a076c32d402d829a126c075814b0a9218f4016815f049e195c0ec8a4d21320222016c003029634a489c802c80b3076c3ed4057808203ac0a58549000e015c0ed813500b2043c0a140598006001c02b81db004a1a2c0184057809a015600180232386071a020c62d008206b41268055008206b43168a4d025a01545268041035a18b40694055808206b4065404f80060244634848303660f5a022c003057e064a020c0030c5a010402281e30d9a2ce4027804d1152273c40f404f808a1b3402080070c7a2934012804f0017000c01286df13d2002c01c82e6808b18b41268003000e01040228023149a00cc531853f02b5013e46e888310da207c41d824f213222e2022c0030dbe18b431e8d2913d219440058d5502fa0b9c01c915700ad0106003862d0082032c3668044809b000c04882d3027603443458b72808b234c46e888310da010e12780c88083000c07486df0c5a0af41bc89e904421dfc1dd86fd14c61b3440f8039139e22a201cc4af08ee2de4273402d82fa0844100402580060f4c048848300c6085c0208d00804334a44f4800301220a0c760401f84f6000a00dc6510005005e1128656800f005c003814b03c20512003c01f0c5a005c1188007003623743c9812d149a455a00dc003000e2ce43c94017802e051400a81d7029603ac5848134802f18b400b801b11c5007e0eb862d0201006e0eb80fa802f000c31680070d82005c32a8ecd22ae008c59c82fc802f001c00182bd0d8218b43288b9d05ce0f5400b8a4d0066409c5cf401980060f542da8216802f07543c9400f80ea20ea005c003057a013419a8ffb20f20912004ccd70005001e0eb80e90131001612a8003800a00242928007022a042409981190016000c0c28175001e00940608019003d003e00380050212002c0c281750006002409982a901fe046408a80c3001e38cc00f400f800e0014099810b03b6031c060400b800e042408a80050266076c0bf8009000e003c060800b017604542cd80cd0545003e00b800f0012002c29f8178802f002c28280070d3e00140998109022a002429281db034e047c10180b4801f069c00280070d3e002c00c801703ca076c0d28009000a05e46f780631ffe07c493b851506fe003c2cb4019800e1a7c0f280090ada26a42e580190186067467a8adf051e025c0d1810b01760054112875880330014003813303b62a8a00bc007022a00143aa80768017001c08c8115000a04cc00f8108800f002400281db034e002c42a800700062eac010811700cd001e00588550012033c1bd8006801f07e4210400b800a013c02180090176002c29f874b0711001e0028006801700140278006801300240d3800f00be002c7318115000a04cc08c80f5023e092400a831701e607ec0b981db033205fc11a859b0b5a0ed43888019005613fc53f815102ba005c28e40198012003c08a80050266017c0ed800b0232) (q (ReplayFast.packedGroup 6 0x3cc2d481d1001604cc0ed804102ea2c2c2e580388083000401980f501e613cc07481d1004e398c031804d1ffe05f451e803980c62ab454083870452036c3a140338002000c01180f30016003c09940278002008c07a8027021a152c019806300ca013c0858175003603e41ee80ff044a387428f40358002008c09981db2465009e01180010066002c09981db01ea03341e9817507ce08ec09e80d3004e019a019c001001603cc0e881db0066030c01b83830002008c00180f30b52076405c83050b1d00ce0008003004600c63048132801f1824061400b800203d40198121001e002c01a80010062008a01ac0230002047c09085cd09f629340ba83e71939002e01180010066048407a800b00630e84086400b8062002c007c00101ea00cc09080e9006a00e400781748073008c0008907023d003e01886df0086003c03a8f2f16f5003e0008035033e076407a8033024213ec0074035800200c40cf80e90066032c0be821c806700c40148002806300040254027964a365c03e84828047000408c402183fe030a00bc001002e000a00cd159023d005e061826101e5003e0dc802a800f00040b94003822a0006000800301d607dc2b180210111000e00780070002000c05d8388800f000c11b8000800700840008227000602dc003862d002e00240ed80ae800718b40078017000e075c00c80110122000c8a74021800e179400780b3010e11040568017017600d4047401983ae18b4022400f803200048ab8a4d001d00660748001802e00640a68021000202ec0318143018a022401181db1c150096031804f013e16d401c8b248003006409a80190002076c00b814d1b7a0562000c0190296001c00080210122022403b816b006e084427d8c9d02bd00660038001003200dc3168023002e009200cc0230002008400b8007004e0254070807d003202d4592805300aa07a4028821503960322013c0190145008e0108007012200041b980cf00e602f403a86df064e0efc07680da8003000400b802700de0084011801103ae196a013c0010042008c00b8011000601b401382310cb5009e0108027000d008e00080230462056400b814d1b7a04d2011c0010042001c0488145004600840008145002e001c0488015006601d40a5809701a204d402c809916b6050a011c031039d00060eb8a630522008400b80070002035c5cd8027039100065318291002e00040e480710109000653180150042005c003863d012201045cd802300023c3c3c1402780ea020c06389af009e009a000c001117101460288055012500e603e80ac8063001c048802d0047001c01c8075002e031c041836d1c3e0e443bb828c8043008c0928017029a03ac0108159056e24ba010c03104ea008c075801703b2075c01080788063001c0118017029600c4040806f00c204d2018c00703ae00240184079811201b43be40618046049400b8a87029900c6011801700da00c2012c1db1ced008e0038061004a008c35f81ad06e637aa034c09f0bd6018c1148aad0e860e1c06d406183ae008e0ec8017004601844dd8017000e01d404180c706da26bc54883aa80c3008c0ec801700c1011600b8045004202ba022c017008a018a030c1c91d99009603081db004a01a40038075017a0dcc0678a9100f201f4039832701b501860348025002e001c03080371736298a064c0ab012b0e0c2c74061804a01a400b81d900c2001c03bc07506e6163a034c02503ae298c00b8095008101860e48c7880730dbc0f780ce804b00840ed80238042076400b8065015d008600380098012032200bc02101d6005c0fb80230ac600e40444017804204d4030801700ee01a40ed865b004a125c0a14077803601860ec8021002e076c03b80611d9900860108077046e00941c44021804218b400b81db00ee04c204fc5eb0311008603b801b0041000645a88bf000222da011c09f01d1008600b81db000e0084011409fa2ae059c007c09f001d00e601c80d6800704e400140b7816e000a047c08f000503861d3800281bf295400140d79b1e000a069cbf9000503461738002819f32f400140cd87ea000a065cd2900050236046800281931c2400140c79cca000a05fc271000502f64cb8002816b3e6c00140b3a332000a008c21f000500160028010816342ac00140ad9dca000a055c1b7000502a66ee8002814f382400140a3995e000a04bc9270005024e660800281232c540014087954e000a041c2bd000501f6049800280f309cc00140758642000a02ac1710005013e0b48002809b0584001404385a2000a01cc2d7000500b600181ab13e9008e0018247000e02443468c6902a22a441078caf1b2e120c09183c7188611042cb8b6f19ce1434089402180061a34634820f065600b200bc0031f0a001e0038017004202140e482910326018a010c003000e005c01189050ca20082011c00304f600860018077000e005c4828075052202443468c6912ba059403c8219024e37d40c88ffb009e48448734017800601d40038291002e00845cd8d2900461b7c02e800b01f232b40d4822f2019008e00b8007004201b401182470086025a011c00300ea005c003802117360de44f482910dbe08841dd80390df9008602f8003002e01d40108023009900860108002802f000c03e8007002e021c13d805500de38e45268b390087) (ReplayFast.packedGroup 5 0xe6400bc01f0925003e00580bb000b002400181d90282006c0048001004200dc0d0822b03b200ac00d8009002a000400c8003095212ac0108037023e005c115822701e60764128800f0076001452c40218012000411581d90042006c01180030016000406180f300ba00c200bc009000607640a0800b0012000400b80250222129c031800f02ea15cc0cb804d229a053c29c8f97084601ec04d81d3060a356c0548052801f00040098023004a04cc0078b0b01e5005e0008009004a005c099400f8016172c007853f005a08da007c0090036008c0018001004a04cc0798027034200dc00740278046006400180090036000400a8007004a04cc013810b0ba6174407981d90c122a340de80c3095612a41828319006e0e6408f84930986028400080030032042c0798a5902a2037c112848e804f008c0008009000e000c00a80190036002c01281330ba617442e580f303b2182454681bd018612ac1828319006e018c06e849302063a5c03583e3144a14f44c480aa804b006c13a800a803f130c49c401b802a000400c80230182075c02440198012000409040138012000c00082a28013002c00f8009004a000400580130182006c099810b002a00640058009003e02ec0198063031e02c200dc00100160054013803f023d00260008003004600240ba80c3005204cc00d8cd1023d006e000800b000600e400f85eb1c76030c0148133061200240ba801b00c603fc0528b01069a00d2014c003005200e601180030002030c00481750072047c0208cd10265010600080c10072047c00a8001001600fe00f805f01fe0044641810a8073000c00080c3004e03040998355061200240ba801f003600d407f40278012009c5b9800b0106022c02b4027801602ec00fc00b004e01a400580030002008c0618027003e03ca019c7390015009e000800b002a009c06080130216079426081eb00c5009e005802300020054060801302160604000810b01820e9401180010006001c06180c101e616a40ec807f0aad002600580090bd6009c2b6802d9432018a013c00b001201a400080c30046000c000800b01e6002400fc98d0061002600580010182005400f80270026042c00482030749009e00580010026029c1a6839c803f002c00080c3002a03040098065023e0d8c1ce400b800200cc005801f02ea29340e2401f8002008c0908027071a047a005c001004e002c00f80d9005a00ca00fc0010066007c07f8a4d021a042c00080f5004e316408f4033800200cc0e283eb0002008c001800701e616a40058133004e03d40ed80330242173407481d91cc6111c01f8b308067000c01180010066))) (q (ReplayFast.packedGroup 3 0xc003822c804b006400981dd02d900860018015061203541a98e2a803f002400d80010016003c002803d02ea187c30c810d072e017402f811f01fe004404e802f0542016a00bc0190006008c50e80150012004c01180030036002c000801f001e030c00284ab095200f40ba8ced0266017c02e80ff002206e40058013003600040018023000e042c676813300ba068408f809d008e0a845478399002e060c13e4017802e005200fc0010046000c00c80c3004204cc00f8a1c8043004c0118d390005007e00d800b0002000c01180050216030c02f805d01fe004408f8a8f004600640018007002a12a425585d30ba2) (q (ReplayFast.packedGroup 2 0x2400d800100160014007810d000e000c01b811f007a018c0858175009e09d4055811d01460f5404680ff002205ec04e802f159202fa003c0090046002c000800f021a00142b2803d02e9000e00080130032030c08580170c3a007400f81330042003400c80030026008c18485d10ba612cc01280e7002a) (ReplayFast.packedGroup 0 0xb000209d400d400183b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477971 : (runProg 6 (evenMask 217) (s2477971,get4 s2477971 0) p2477971).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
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
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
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
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h105 h106 h108 h112 h120 h122 h123 h173
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u42 := (R u106 Z2117 106)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u205 := (R u173 Z3733 173)
  have u207 := (R u173 Z3735 173)
  have u210 := (R u173 Z3737 173)
  have u213 := (R u173 Z3739 173)
  have u214 := (R u213 Z3763 213)
  have u178 := (R Z3782 u214 214)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u107 := (R u121 (R u106 (R u105 Z2093 105) 106) 121)
  have u109 := (R u121 (R u106 (R u105 Z2096 105) 106) 121)
  have u97 := (R u121 (R u106 (R u105 Z2098 105) 106) 121)
  have u73 := (R u121 (R u106 (R u105 Z2100 105) 106) 121)
  have u137 := (R Z3405 u209 209)
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3462 u208 208)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3595 u214 214)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u171 := (R Z3718 u208 208)
  have good : Claims4 f s2477971 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4011,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u70 Z1086 70),Z1837,(R Z2857 u120 120)⟩,⟨⟨(R (R Z391 u41 41) u137 137),Z4085,(R (R Z391 u41 41) u137 137),(R (R Z391 u41 41) u137 137)⟩,(R Z1348 u155 155),(R u106 Z2161 106),Z3173⟩,⟨Z682,(R (R Z1479 u89 89) u125 125),(R u57 Z2505 57),Z3382⟩,⟨Z902,Z1572,(R Z2698 u120 120),Z3937⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4029,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1142 71),(R (R (R Z1900 u69 69) u97 97) u109 109),(R u57 Z2919 57)⟩,⟨⟨Z493,(R Z4104 u109 109),Z493,Z493⟩,Z1383,Z2278,Z3231⟩,⟨Z735,Z1508,(R (R Z2592 u113 113) u122 122),Z3551⟩,⟨Z937,(R Z1613 u160 160),Z2757,Z3955⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4047,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1194,(R u70 Z1950 70),(R u57 Z3010 57)⟩,⟨⟨Z564,(R Z4133 u109 109),Z564,Z564⟩,Z1404,Z2394,Z3265⟩,⟨(R u1 Z795 1),Z1528,Z2648,Z3898⟩,⟨Z979,Z1638,(R Z2800 u120 120),Z3975⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4065,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1294 u154 154),(R u71 Z2003 71),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u6 Z642 6),Z4156,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1420,(R u112 Z2476 112),(R u112 Z3302 112)⟩,⟨Z873,Z1546,Z2664,Z3916⟩,⟨Z1022,Z1763,Z2819,Z3991⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z4015,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,(R u70 Z1095 70),(R Z1846 u108 108),Z2868⟩,⟨⟨Z433,Z4089,Z433,Z433⟩,(R (R Z1371 u89 89) u123 123),Z2179,(R Z3182 u190 190)⟩,⟨(R u7 Z706 7),Z1485,(R Z2562 u178 178),Z3390⟩,⟨Z911,Z1578,(R Z2721 u181 181),Z3943⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4033,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1150 71),(R u6 Z1918 6),(R u57 Z2927 57)⟩,⟨⟨Z527,(R Z4109 u120 120),Z527,Z527⟩,Z1387,Z2337,(R Z3236 u191 191)⟩,⟨(R Z761 u48 48),Z1512,(R Z2615 u179 179),Z3661⟩,⟨Z947,Z1617,Z2764,(R Z3961 u109 109)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4051,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u57 Z1220 57),(R u7 Z1967 7),(R u57 Z3014 57)⟩,⟨⟨(R Z575 u108 108),(R Z4137 u109 109),(R Z575 u108 108),(R Z575 u108 108)⟩,Z1408,Z2399,Z3271⟩,⟨(R u65 Z821 65),Z1532,Z2652,Z3904⟩,⟨Z992,Z1696,(R Z2805 u120 120),Z3979⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4071,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1309,Z2017,(R (R Z3104 u108 108) u122 122)⟩,⟨⟨(R u6 Z651 6),Z4160,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1425,(R u112 (R Z2483 u108 108) 112),(R Z3312 u120 120)⟩,⟨Z880,Z1552,Z2675,Z3925⟩,⟨Z1039,(R (R Z1798 u97 97) u107 107),Z2824,(R Z3997 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4019,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1102 70),(R Z1850 u108 108),(R Z2882 u184 184)⟩,⟨⟨(R u106 Z463 106),Z4095,(R u106 Z463 106),(R u106 Z463 106)⟩,Z1375,(R (R Z2194 u41 41) u171 171),Z3200⟩,⟨(R u71 Z720 71),Z1490,(R Z2567 u178 178),Z3491⟩,⟨Z921,Z1583,Z2730,Z3947⟩⟩,⟨⟨⟨Z187,(R Z4038 u107 107),Z187,Z187⟩,(R u71 Z1156 71),(R u70 Z1935 70),(R u57 Z2950 57)⟩,⟨⟨(R Z551 u140 140),(R (R Z4123 u107 107) u109 109),(R Z551 u140 140),(R Z551 u140 140)⟩,Z1391,(R u112 (R u106 Z2367 106) 112),Z3247⟩,⟨(R u112 Z772 112),Z1517,Z2626,Z3727⟩,⟨Z951,Z1625,Z2771,Z3967⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4057,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u57 Z1231 57),(R u71 Z1988 71),(R Z3073 u188 188)⟩,⟨⟨(R Z579 u108 108),Z4148,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1412,(R (R Z2434 u107 107) u109 109),Z3279⟩,⟨Z845,Z1536,Z2656,Z3908⟩,⟨Z999,Z1731,Z2809,Z3983⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4075,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1319 u89 89) u122 122),Z2038,(R u57 Z3112 57)⟩,⟨⟨(R u70 Z667 70),(R Z4164 u120 120),(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1450 u157 157),(R u112 (R Z2487 u108 108) 112),Z3320⟩,⟨Z889,Z1563,Z2682,Z3929⟩,⟨Z1048,Z1810,Z2846,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4025,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1118 7),Z1866,(R u57 Z2914 57)⟩,⟨⟨Z478,Z4099,Z478,Z478⟩,Z1379,Z2232,(R (R Z3207 u122 122) u125 125)⟩,⟨(R u71 Z727 71),Z1496,Z2586,Z3517⟩,⟨Z929,Z1601,(R (R Z2752 u113 113) u125 125),Z3951⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4043,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1178,(R u70 Z1944 70),(R u57 Z3000 57)⟩,⟨⟨Z555,(R (R Z4128 u107 107) u120 120),Z555,Z555⟩,Z1395,(R u106 Z2372 106),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u112 Z781 112),Z1522,(R (R Z2644 u113 113) u123 123),Z3854⟩,⟨(R Z974 u148 148),Z1634,Z2787,(R Z3971 u120 120)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4061,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1290 u154 154),(R u71 Z1997 71),(R Z3077 u188 188)⟩,⟨⟨Z609,Z4152,Z609,Z609⟩,Z1416,(R u112 Z2469 112),Z3294⟩,⟨Z863,Z1540,Z2660,Z3912⟩,⟨Z1003,Z1746,Z2813,Z3987⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4080 u107 107),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1344 u155 155),(R Z2060 u120 120),(R u57 Z3122 57)⟩,⟨(R u70 Z674 70),Z1468,(R u57 Z2497 57),Z3373⟩,⟨Z896,Z1567,Z2689,Z3933⟩,⟨(R u6 Z1065 6),Z1828,(R Z2853 u120 120),(R Z4007 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4012,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1089 70),Z1838,Z2860⟩,⟨⟨Z421,(R Z4086 u120 120),Z421,Z421⟩,Z1356,(R (R (R u106 Z2169 106) u108 108) u122 122),(R Z3179 u190 190)⟩,⟨Z686,(R (R Z1480 u89 89) u125 125),(R u57 Z2506 57),Z3384⟩,⟨Z903,Z1573,(R Z2699 u120 120),Z3938⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4030,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1144 71),(R (R (R Z1904 u69 69) u97 97) u109 109),(R u57 Z2920 57)⟩,⟨⟨Z506,Z4106,Z506,Z506⟩,Z1384,Z2280,(R Z3232 u191 191)⟩,⟨Z739,Z1509,(R Z2593 u122 122),Z3581⟩,⟨Z939,Z1614,Z2758,Z3956⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4048,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1200,(R u70 Z1951 70),(R u57 Z3011 57)⟩,⟨⟨Z565,(R Z4134 u109 109),Z565,Z565⟩,Z1405,Z2395,Z3266⟩,⟨(R u1 Z800 1),Z1529,Z2649,Z3900⟩,⟨Z983,Z1639,(R Z2801 u120 120),Z3976⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z4067 u107 107),(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1295 u154 154),(R u71 Z2004 71),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R u6 Z644 6),Z4157,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1421,(R u112 Z2477 112),Z3303⟩,⟨Z875,Z1547,Z2665,(R Z3919 u107 107)⟩,⟨(R Z1027 u5 5),Z1778,Z2820,Z3992⟩⟩⟩,⟨⟨⟨⟨Z35,Z4016,Z35,Z35⟩,(R u70 Z1097 70),(R Z1847 u108 108),Z2874⟩,⟨⟨(R Z443 u42 42),Z4090,(R Z443 u42 42),(R Z443 u42 42)⟩,(R (R Z1372 u89 89) u123 123),Z2180,(R Z3183 u190 190)⟩,⟨(R Z709 u143 143),Z1486,(R Z2563 u178 178),Z3413⟩,⟨Z913,Z1579,(R Z2722 u181 181),Z3944⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4034,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1152 71),(R u6 Z1920 6),(R (R u57 (R Z2929 u41 41) 57) u185 185)⟩,⟨⟨Z528,Z4110,Z528,Z528⟩,Z1388,Z2339,(R Z3237 u191 191)⟩,⟨(R Z763 u48 48),Z1513,(R Z2616 u179 179),Z3670⟩,⟨Z948,Z1619,Z2766,(R Z3962 u109 109)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z4053 u107 107),(R u70 Z276 70),(R u70 Z276 70)⟩,(R u57 Z1223 57),(R u7 Z1971 7),(R u57 Z3015 57)⟩,⟨⟨(R Z576 u108 108),(R Z4138 u109 109),(R Z576 u108 108),(R Z576 u108 108)⟩,Z1409,Z2401,Z3273⟩,⟨(R u65 Z824 65),Z1533,Z2653,Z3905⟩,⟨Z995,Z1705,Z2806,Z3980⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4072,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1312,Z2023,(R u57 Z3106 57)⟩,⟨⟨(R u6 Z653 6),Z4161,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1426,(R u112 (R Z2484 u108 108) 112),Z3317⟩,⟨Z882,Z1553,Z2676,Z3926⟩,⟨Z1041,Z1799,Z2843,(R Z3998 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4020,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1103 70),(R Z1851 u108 108),(R Z2883 u184 184)⟩,⟨⟨(R u106 Z466 106),Z4096,(R u106 Z466 106),(R u106 Z466 106)⟩,Z1376,(R Z2195 u171 171),Z3204⟩,⟨(R u71 Z721 71),Z1491,Z2579,Z3498⟩,⟨Z924,Z1584,(R (R Z2747 u113 113) u125 125),Z3948⟩⟩,⟨⟨⟨Z188,(R Z4039 u109 109),Z188,Z188⟩,Z1158,(R u70 Z1938 70),(R u57 Z2951 57)⟩,⟨⟨(R Z552 u140 140),(R Z4125 u107 107),(R Z552 u140 140),(R Z552 u140 140)⟩,Z1392,(R u112 (R u106 Z2368 106) 112),Z3257⟩,⟨(R u112 Z775 112),Z1518,Z2627,Z3746⟩,⟨Z952,Z1626,Z2784,Z3968⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4058,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u57 Z1232 57),(R u71 Z1991 71),(R Z3074 u188 188)⟩,⟨⟨Z590,(R Z4149 u120 120),Z590,Z590⟩,Z1413,(R u112 Z2463 112),Z3282⟩,⟨Z847,Z1537,Z2657,Z3909⟩,⟨Z1000,(R u106 Z1733 106),Z2810,Z3984⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4076,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1320 u89 89) u122 122),(R u112 Z2039 112),(R u57 Z3116 57)⟩,⟨⟨(R u70 Z668 70),Z4165,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1451 u157 157),(R u57 Z2490 57),Z3325⟩,⟨Z892,Z1564,Z2683,Z3930⟩,⟨(R Z1051 u69 69),(R Z1823 u164 164),Z2847,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4026,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1124 7),Z1869,(R u57 Z2915 57)⟩,⟨⟨Z481,Z4100,Z481,Z481⟩,Z1380,Z2233,(R (R Z3209 u122 122) u125 125)⟩,⟨(R u71 Z729 71),Z1497,(R (R Z2588 u113 113) u122 122),Z3519⟩,⟨Z931,(R Z1609 u160 160),Z2753,Z3952⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z4044 u120 120),(R u6 Z256 6),(R u6 Z256 6)⟩,Z1181,(R u70 Z1946 70),(R u57 Z3001 57)⟩,⟨⟨Z556,(R Z4129 u107 107),Z556,Z556⟩,Z1400,(R u106 Z2374 106),(R Z3262 u123 123)⟩,⟨(R u112 Z784 112),Z1523,(R Z2645 u123 123),Z3866⟩,⟨(R Z975 u148 148),Z1635,Z2788,(R Z3972 u120 120)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4062,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1291 u154 154),(R u71 Z1999 71),(R Z3078 u188 188)⟩,⟨⟨(R (R (R Z628 u69 69) u73 73) u109 109),Z4153,(R (R (R Z628 u69 69) u73 73) u109 109),(R (R (R Z628 u69 69) u73 73) u109 109)⟩,Z1417,(R u112 Z2470 112),(R u112 Z3296 112)⟩,⟨Z866,Z1541,Z2661,Z3913⟩,⟨Z1004,Z1751,Z2814,Z3988⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4081 u109 109),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1345 u155 155),(R u106 (R u105 Z2148 105) 106),(R u57 Z3123 57)⟩,⟨(R u70 Z676 70),(R (R Z1476 u89 89) u125 125),(R u57 Z2499 57),Z3375⟩,⟨Z897,Z1569,Z2693,Z3934⟩,⟨(R u6 Z1069 6),Z1829,(R Z2854 u120 120),(R Z4008 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4013,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u70 Z1091 70),Z1841,Z2861⟩,⟨⟨Z424,Z4087,Z424,Z424⟩,Z1365,Z2175,(R Z3180 u190 190)⟩,⟨(R u7 Z691 7),Z1481,Z2541,Z3385⟩,⟨Z905,Z1575,Z2700,Z3941⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4031,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1146 71),(R u6 Z1912 6),(R u57 Z2923 57)⟩,⟨⟨(R (R Z522 u73 73) u107 107),Z4107,(R (R Z522 u73 73) u107 107),(R (R Z522 u73 73) u107 107)⟩,Z1385,Z2291,(R Z3233 u191 191)⟩,⟨Z745,Z1510,Z2594,Z3613⟩,⟨Z942,Z1615,Z2761,(R Z3959 u107 107)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4049,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1212 u120 120),Z1952,(R u57 Z3012 57)⟩,⟨⟨Z567,(R Z4135 u109 109),Z567,Z567⟩,Z1406,Z2396,Z3268⟩,⟨(R u1 Z806 1),Z1530,Z2650,Z3901⟩,⟨Z985,(R u1 Z1647 1),(R Z2802 u120 120),Z3977⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z4068 u109 109),(R u71 Z310 71),(R u71 Z310 71)⟩,Z1306,Z2005,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R u6 Z648 6),(R Z4158 u120 120),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1422,(R u112 Z2481 112),(R u112 Z3306 112)⟩,⟨Z876,Z1549,Z2666,(R Z3920 u107 107)⟩,⟨Z1035,(R (R Z1794 u97 97) u107 107),Z2821,(R Z3995 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4017,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1099 70),Z1848,(R Z2880 u184 184)⟩,⟨⟨Z459,(R Z4092 u107 107),Z459,Z459⟩,(R Z1373 u123 123),(R (R Z2191 u41 41) u171 171),(R Z3184 u190 190)⟩,⟨(R u71 Z714 71),Z1487,(R Z2564 u178 178),Z3472⟩,⟨Z916,Z1581,(R Z2725 u181 181),Z3945⟩⟩,⟨⟨⟨Z141,Z4035,Z141,Z141⟩,(R u71 Z1153 71),(R u6 Z1923 6),(R u57 Z2947 57)⟩,⟨⟨Z534,Z4111,Z534,Z534⟩,Z1389,(R (R Z2351 u42 42) u48 48),Z3245⟩,⟨(R u112 Z769 112),Z1514,(R Z2618 u179 179),Z3689⟩,⟨Z949,Z1620,Z2767,Z3965⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4054 u109 109),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u57 Z1226 57),(R u7 Z1976 7),Z3052⟩,⟨⟨(R Z577 u108 108),(R Z4139 u109 109),(R Z577 u108 108),(R Z577 u108 108)⟩,Z1410,(R u112 Z2416 112),Z3275⟩,⟨(R u65 Z830 65),Z1534,Z2654,Z3906⟩,⟨Z996,(R Z1715 u42 42),Z2807,Z3981⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4073 u120 120),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R Z1317 u89 89) u122 122),(R Z2033 u48 48),(R u57 Z3110 57)⟩,⟨⟨(R u70 Z661 70),(R Z4162 u120 120),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1427,(R u112 Z2485 112),Z3318⟩,⟨Z884,Z1561,Z2677,Z3927⟩,⟨Z1043,Z1800,Z2844,Z4001⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4022 u107 107),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1105,Z1852,(R Z2884 u184 184)⟩,⟨⟨(R Z468 u73 73),Z4097,(R Z468 u73 73),(R Z468 u73 73)⟩,Z1377,(R (R Z2196 u41 41) u171 171),(R (R Z3205 u122 122) u125 125)⟩,⟨(R u71 Z723 71),Z1492,Z2580,Z3500⟩,⟨Z926,Z1585,(R (R Z2748 u113 113) u125 125),Z3949⟩⟩,⟨⟨⟨Z189,Z4041,Z189,Z189⟩,Z1163,(R u70 Z1940 70),(R u57 Z2953 57)⟩,⟨⟨(R Z553 u140 140),(R Z4126 u107 107),(R Z553 u140 140),(R Z553 u140 140)⟩,Z1393,(R u112 Z2369 112),(R (R Z3258 u123 123) u125 125)⟩,⟨Z777,Z1519,(R (R Z2641 u113 113) u123 123),Z3756⟩,⟨Z958,Z1628,Z2785,Z3969⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z4059 u120 120),(R u7 Z285 7),(R u7 Z285 7)⟩,Z1269,(R u71 Z1993 71),(R Z3075 u188 188)⟩,⟨⟨Z596,Z4150,Z596,Z596⟩,Z1414,(R u112 Z2464 112),Z3291⟩,⟨Z856,Z1538,Z2658,Z3910⟩,⟨Z1001,(R u106 Z1736 106),Z2811,Z3985⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4077,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1321 u122 122),(R u112 Z2042 112),(R u57 Z3117 57)⟩,⟨⟨(R u70 Z670 70),Z4166,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1453 u157 157),(R u57 Z2493 57),Z3328⟩,⟨Z894,Z1565,Z2687,(R Z3931 u120 120)⟩,⟨(R Z1053 u69 69),(R Z1824 u164 164),Z2849,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4027,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1127 7),(R Z1874 u5 5),(R u57 Z2916 57)⟩,⟨⟨Z484,Z4101,Z484,Z484⟩,Z1381,Z2243,(R Z3210 u122 122)⟩,⟨(R u71 Z730 71),Z1499,(R (R Z2589 u113 113) u122 122),Z3524⟩,⟨Z933,(R Z1610 u160 160),Z2754,Z3953⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4045,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1184,(R u70 Z1947 70),(R u57 Z3002 57)⟩,⟨⟨Z559,(R Z4130 u107 107),Z559,Z559⟩,Z1402,Z2382,(R (R Z3263 u123 123) u125 125)⟩,⟨Z786,Z1525,(R (R Z2646 u113 113) u123 123),Z3868⟩,⟨(R Z976 u148 148),Z1636,Z2796,Z3973⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4063,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1292 u154 154),(R u71 Z2000 71),Z3096⟩,⟨⟨(R (R (R Z632 u69 69) u73 73) u109 109),(R Z4154 u120 120),(R (R (R Z632 u69 69) u73 73) u109 109),(R (R (R Z632 u69 69) u73 73) u109 109)⟩,Z1418,(R u112 Z2471 112),Z3297⟩,⟨Z868,Z1544,Z2662,Z3914⟩,⟨Z1013,Z1754,Z2815,Z3989⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4083,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1346 u155 155),(R u106 (R u105 Z2150 105) 106),(R u57 Z3124 57)⟩,⟨(R u70 Z677 70),(R (R Z1477 u89 89) u125 125),(R u57 Z2502 57),Z3376⟩,⟨Z898,Z1570,(R Z2695 u120 120),Z3935⟩,⟨(R u6 Z1073 6),Z1831,(R Z2855 u120 120),Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4014,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1093 70),Z1844,Z2863⟩,⟨⟨Z427,Z4088,Z427,Z427⟩,(R (R Z1370 u89 89) u123 123),Z2177,(R Z3181 u190 190)⟩,⟨(R u7 Z694 7),Z1482,Z2545,Z3386⟩,⟨Z907,Z1576,Z2716,Z3942⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4032,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1148 71),(R u6 Z1914 6),(R u57 Z2925 57)⟩,⟨⟨(R (R Z526 u73 73) u107 107),Z4108,(R (R Z526 u73 73) u107 107),(R (R Z526 u73 73) u107 107)⟩,Z1386,Z2329,(R Z3234 u191 191)⟩,⟨Z751,Z1511,Z2607,Z3633⟩,⟨Z945,Z1616,Z2762,(R Z3960 u107 107)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4050,(R u70 Z274 70),(R u70 Z274 70)⟩,(R Z1213 u120 120),(R u7 Z1965 7),(R u57 Z3013 57)⟩,⟨⟨Z570,(R (R Z4136 u109 109) u120 120),Z570,Z570⟩,Z1407,Z2398,Z3269⟩,⟨(R u1 Z808 1),Z1531,Z2651,Z3902⟩,⟨Z986,Z1693,(R Z2803 u120 120),Z3978⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4070,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1307,Z2011,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R u6 Z650 6),Z4159,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1423,(R u112 (R Z2482 u108 108) 112),(R u112 Z3309 112)⟩,⟨Z878,Z1550,Z2667,(R Z3922 u109 109)⟩,⟨Z1037,(R (R Z1796 u97 97) u107 107),Z2823,(R Z3996 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4018,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1100 70),(R Z1849 u108 108),(R Z2881 u184 184)⟩,⟨⟨(R u106 Z460 106),(R Z4093 u109 109),(R u106 Z460 106),(R u106 Z460 106)⟩,(R (R Z1374 u89 89) u123 123),(R (R Z2193 u41 41) u171 171),Z3199⟩,⟨(R u71 Z717 71),Z1488,(R Z2565 u178 178),Z3488⟩,⟨Z919,Z1582,Z2729,Z3946⟩⟩,⟨⟨⟨Z161,Z4036,Z161,Z161⟩,(R u71 Z1155 71),(R u6 Z1925 6),(R u57 Z2948 57)⟩,⟨⟨Z537,Z4112,Z537,Z537⟩,Z1390,(R u112 (R u106 Z2366 106) 112),Z3246⟩,⟨Z771,Z1516,(R Z2619 u179 179),Z3696⟩,⟨Z950,Z1623,Z2768,Z3966⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4056,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u57 Z1229 57),(R u7 Z1978 7),Z3064⟩,⟨⟨(R Z578 u108 108),Z4147,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1411,(R u112 Z2418 112),Z3277⟩,⟨(R (R Z840 u89 89) u113 113),Z1535,Z2655,Z3907⟩,⟨Z998,(R u106 Z1730 106),Z2808,Z3982⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4074,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1318 u89 89) u122 122),(R Z2035 u48 48),(R u57 Z3111 57)⟩,⟨⟨(R u70 Z664 70),(R Z4163 u120 120),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1428,(R u112 (R Z2486 u108 108) 112),Z3319⟩,⟨Z886,Z1562,Z2681,Z3928⟩,⟨Z1045,Z1804,Z2845,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4023 u109 109),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1116 7),Z1860,(R Z2885 u184 184)⟩,⟨⟨Z474,(R Z4098 u120 120),Z474,Z474⟩,Z1378,Z2231,(R (R Z3206 u122 122) u125 125)⟩,⟨(R u71 Z726 71),Z1494,Z2583,Z3501⟩,⟨Z928,Z1587,(R (R Z2751 u113 113) u125 125),Z3950⟩⟩,⟨⟨⟨Z190,Z4042,Z190,Z190⟩,Z1176,(R u70 Z1941 70),(R u57 Z2955 57)⟩,⟨⟨Z554,(R Z4127 u107 107),Z554,Z554⟩,Z1394,(R u112 Z2371 112),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u112 Z778 112),Z1520,(R (R Z2642 u113 113) u123 123),Z3823⟩,⟨(R Z973 u148 148),Z1629,Z2786,Z3970⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4060,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1280,(R u71 Z1994 71),(R Z3076 u188 188)⟩,⟨⟨Z599,Z4151,Z599,Z599⟩,Z1415,(R u112 Z2465 112),(R u112 Z3293 112)⟩,⟨Z860,Z1539,Z2659,Z3911⟩,⟨Z1002,(R Z1742 u97 97),Z2812,Z3986⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4078,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1322,(R u112 Z2048 112),(R u57 Z3118 57)⟩,⟨⟨(R u70 Z673 70),Z4167,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1462,(R u57 Z2496 57),Z3372⟩,⟨Z895,Z1566,Z2688,(R Z3932 u120 120)⟩,⟨(R Z1054 u69 69),(R Z1825 u164 164),Z2850,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4028 u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1139 71),Z1881,(R u57 Z2918 57)⟩,⟨⟨Z490,(R Z4103 u107 107),Z490,Z490⟩,Z1382,(R (R Z2249 u42 42) u48 48),Z3211⟩,⟨(R u71 Z732 71),Z1500,(R (R Z2591 u113 113) u122 122),Z3545⟩,⟨Z935,(R Z1612 u160 160),Z2755,Z3954⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4046,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1189,(R u70 Z1949 70),(R u57 Z3003 57)⟩,⟨⟨Z561,(R Z4131 u107 107),Z561,Z561⟩,Z1403,Z2393,Z3264⟩,⟨Z792,Z1526,Z2647,Z3896⟩,⟨(R Z977 u148 148),Z1637,Z2797,Z3974⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4064,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1293 u154 154),(R u71 Z2002 71),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z633,Z4155,Z633,Z633⟩,Z1419,(R u112 Z2475 112),(R u112 Z3300 112)⟩,⟨Z872,Z1545,Z2663,Z3915⟩,⟨Z1019,Z1760,Z2817,Z3990⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4084,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1347 u155 155),(R u106 (R u105 Z2152 105) 106),Z3158⟩,⟨(R u70 Z679 70),(R Z1478 u125 125),(R u57 Z2503 57),Z3380⟩,⟨Z900,Z1571,(R Z2696 u120 120),Z3936⟩,⟨(R u6 Z1074 6),Z1832,(R Z2856 u120 120),Z4010⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477971 ok2477971)
