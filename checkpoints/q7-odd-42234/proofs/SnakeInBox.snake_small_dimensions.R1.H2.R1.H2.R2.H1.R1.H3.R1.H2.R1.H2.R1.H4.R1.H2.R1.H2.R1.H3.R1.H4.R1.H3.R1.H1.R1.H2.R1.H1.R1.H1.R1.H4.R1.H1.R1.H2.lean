import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2223028 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3416479) (lf 286739) (lf 286739)) (node (lf 99517413531813) (lf 15436144742) (lf 99517413531813) (lf 99517413531813)) (lf 141300197744825) (lf 139103053766861)) (node (node (lf 1433759) (lf 3457327) (lf 1433759) (lf 1433759)) (node (lf 8560118005452542083208) (lf 126455112319016) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 98531217785703672605851654) (lf 6913040483)) (node (node (lf 100615985504407) (lf 3473751) (lf 100615985504407) (lf 100615985504407)) (node (lf 106114751783081) (lf 128657088397396) (lf 106114751783081) (lf 106114751783081)) (lf 14832738501) (lf 1117020816129425576)) (node (node (lf 14832345237) (lf 1089543) (lf 14832345237) (lf 14832345237)) (lf 136901614280873) (lf 121510330671253) (lf 13577380159482921549904))) (node (node (node (lf 172037) (lf 3244303) (lf 172037) (lf 172037)) (node (lf 30239724199971) (lf 12483436602) (lf 30239724199971) (lf 30239724199971)) (lf 4765294659) (lf 53332690034719)) (node (node (lf 3422724115) (lf 3522871) (lf 3422724115) (lf 3422724115)) (node (lf 1053944579064422562) (lf 16912908340) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 57729259987013) (lf 107598678058756990325784612)) (node (node (lf 18143619751945) (lf 3490145) (lf 18143619751945) (lf 18143619751945)) (node (lf 31339638464533) (lf 125359358771296) (lf 31339638464533) (lf 31339638464533)) (lf 14027448523) (lf 1071986469458493610)) (node (node (lf 12819095707) (lf 13422862408) (lf 12819095707) (lf 12819095707)) (lf 11584834534455804051498) (lf 14899929286) (lf 1675403389523623988))) (node (node (node (lf 40134926082057) (lf 3473689) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005875364007) (lf 15436226662) (lf 127005875364007) (lf 127005875364007)) (lf 46734412161093) (lf 123710025162911)) (node (node (lf 46732801155093) (lf 3342661) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906218149) (lf 117660227125306) (lf 15906218149) (lf 15906218149)) (lf 1044949476249747592) (lf 13208337187768711561254)) (node (node (lf 828746454143238280) (lf 3391851) (lf 828746454143238280) (lf 828746454143238280)) (lf 11437260579666835947558) (lf 5436448841) (lf 1135037413930598604)) (node (node (lf 7084274890716363292816) (lf 2031749) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557138589) (lf 52233044189259) (lf 17249050845))) (node (node (node (lf 1417373) (lf 3211559) (lf 1417373) (lf 1417373)) (node (lf 89464347790445215167578120) (lf 123155503644696) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 125908377247941) (lf 106390194929471084095537184)) (node (node (lf 7822230220957885309060) (lf 3342667) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819243183) (lf 2031808) (lf 12819243183) (lf 12819243183)) (lf 1679437) (lf 57731273269289)) (node (node (lf 1946378261) (lf 3195253) (lf 1946378261) (lf 1946378261)) (lf 31339772715033) (lf 5839151171) (lf 7449960495)) (node (node (lf 1351717) (lf 12483354682) (lf 1351717) (lf 1351717)) (lf 4228309039) (lf 1810525) (lf 1056865)))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1204357) (lf 1204357)) (node (lf 6641602578041397330052) (lf 2031751) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 141300197728441) (lf 139103322218701)) (node (node (lf 1187857) (lf 3309873) (lf 1187857) (lf 1187857)) (node (lf 32438613270563) (lf 100067638165556) (lf 32438613270563) (lf 32438613270563)) (lf 127007083520195) (lf 7181492323)) (node (node (lf 118208171532435) (lf 3391835) (lf 118208171532435) (lf 118208171532435)) (node (lf 864788446778294416) (lf 123159664394326) (lf 864788446778294416) (lf 864788446778294416)) (lf 1695823) (lf 1925227)) (node (node (lf 4228128799) (lf 10201636888) (lf 4228128799) (lf 4228128799)) (lf 136902151184537) (lf 120960574849172) (lf 13577380159482652917808))) (node (node (node (lf 1220741) (lf 3490067) (lf 1220741) (lf 1220741)) (node (lf 88858040197222780681601030) (lf 13422960712) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 6644359235) (lf 6510338127)) (node (node (lf 82814444134824463330082835) (lf 3506491) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7315234859) (lf 116560447045686) (lf 7315234859) (lf 7315234859)) (lf 99135754527523827993837576) (lf 130307766132901)) (node (node (lf 84628054252196339615170568) (lf 3391845) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 93091568007182266614972436) (lf 16913268832) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 13893198023) (lf 7315742765)) (node (node (lf 14966841503) (lf 14362386518) (lf 14966841503) (lf 14966841503)) (lf 855787295844155546) (lf 122060220711062) (lf 17181909176))) (node (node (node (lf 6198790635083801870468) (lf 3195163) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486322024707295297670) (lf 2031761) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 97926090784102505085681668) (lf 1008928926708973726)) (node (node (lf 99516071190675) (lf 3342663) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719403) (lf 126456320278586) (lf 3288719403) (lf 3288719403)) (lf 58829979623499) (lf 128108608413863)) (node (node (lf 50031738724379) (lf 3375473) (lf 50031738724379) (lf 50031738724379)) (lf 11437260579116744491030) (lf 114912858317001) (lf 1957999)) (node (node (lf 1335331) (lf 1187847) (lf 1335331) (lf 1335331)) (lf 139100905971885) (lf 52232909905995) (lf 16980353213))) (node (node (node (lf 253969) (lf 3408169) (lf 253969) (lf 253969)) (node (lf 97318121824421) (lf 16644243480) (lf 97318121824421) (lf 97318121824421)) (lf 8412670172895966150788) (lf 123710025212113)) (node (node (lf 47830433718291) (lf 3490127) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040452267) (lf 119860189937736) (lf 16040452267) (lf 16040452267)) (lf 7315497035) (lf 7047028777)) (node (node (lf 6241394717) (lf 3449251) (lf 6241394717) (lf 6241394717)) (lf 101717107974297) (lf 1744981) (lf 131407411994799)) (node (node (lf 29140078370853) (lf 13422878792) (lf 29140078370853) (lf 29140078370853)) (lf 106115691405487) (lf 51133398294605) (lf 141303956119745)))) (node (node (node (node (lf 1335431) (lf 3178765) (lf 1335431) (lf 1335431)) (node (lf 8412526040113757855876) (lf 10201735192) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 141300197630113) (lf 8265136760400524181660)) (node (node (lf 663569) (lf 3473717) (lf 663569) (lf 663569)) (node (lf 10994520702001000833058) (lf 116560312827956) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 118211393151171) (lf 7181459491)) (node (node (lf 7895918115861830975622) (lf 3277149) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3557187603) (lf 16644751446) (lf 3557187603) (lf 3557187603)) (lf 7449747535) (lf 59930565173291)) (node (node (lf 4228112407) (lf 12080685108) (lf 4228112407) (lf 4228112407)) (lf 9150449853405433495704) (lf 52232641470535) (lf 958515))) (node (node (node (lf 73735) (lf 3277077) (lf 73735) (lf 73735)) (node (lf 100616656707747) (lf 14362484822) (lf 100616656707747) (lf 100616656707747)) (lf 13624713411) (lf 6376087583)) (node (node (lf 84672462880915) (lf 3309885) (lf 84672462880915) (lf 84672462880915)) (node (lf 7315365933) (lf 125356540198966) (lf 7315365933) (lf 7315365933)) (lf 110514274869385) (lf 129757943210148)) (node (node (lf 84122774184073) (lf 3359079) (lf 84122774184073) (lf 84122774184073)) (node (lf 103915996881045) (lf 16913301604) (lf 103915996881045) (lf 103915996881045)) (lf 16040714439) (lf 7315693613)) (node (node (lf 10625473221738958618640) (lf 15033475168) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1423171021246398492) (lf 53332287348809) (lf 2072811))) (node (node (node (lf 368657) (lf 3522847) (lf 368657) (lf 368657)) (node (lf 57727112241189) (lf 98966247473176) (lf 57727112241189) (lf 57727112241189)) (lf 117111478853827) (lf 1843297)) (node (node (lf 117110136283283) (lf 3457353) (lf 117110136283283) (lf 117110136283283)) (node (lf 3154468903) (lf 13423345736) (lf 3154468903) (lf 3154468903)) (lf 12175256455500821782594) (lf 1071984270166769830)) (node (node (lf 10404368998033204142098) (lf 3482023) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 104465954168998) (lf 941365585509941392) (lf 7449927759)) (node (node (lf 3422871587) (lf 10201653272) (lf 3422871587) (lf 3422871587)) (lf 9298023808194401697948) (lf 12765570287955624935450) (lf 7449862207))) (node (node (node (lf 647215) (lf 3522857) (lf 647215) (lf 647215)) (node (lf 101716168335497) (lf 102265856147496) (lf 101716168335497) (lf 101716168335497)) (lf 56629748359235) (lf 123710025113761)) (node (node (lf 47830836371475) (lf 3391829) (lf 47830836371475) (lf 47830836371475)) (node (lf 8781505959783715651750) (lf 128656283091016) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7315628109) (lf 128108608659625)) (node (node (lf 85837127663781805736280084) (lf 3359103) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136902151184567) (lf 64327672045589) (lf 131407076245678)) (node (node (lf 88253503491431971867082756) (lf 14362402902) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 864796144299327646) (lf 12839366271999406604316) (lf 3187075)))) (node (node (node (node (lf 1597603) (lf 3293453) (lf 1597603) (lf 1597603)) (node (lf 56627600613411) (lf 12080783412) (lf 56627600613411) (lf 56627600613411)) (lf 9445602264933595480224) (lf 1826911)) (node (node (lf 1712273) (lf 3408183) (lf 1712273) (lf 1712273)) (node (lf 129204227498147) (lf 125356405981236) (lf 129204227498147) (lf 129204227498147)) (lf 8486430125394151096454) (lf 59930162274341)) (node (node (lf 48929945346069) (lf 3375457) (lf 48929945346069) (lf 48929945346069)) (node (lf 3959840803) (lf 126458467762266) (lf 3959840803) (lf 3959840803)) (lf 6375989319) (lf 13355938164705535475754)) (node (node (lf 10805829783) (lf 12483338298) (lf 10805829783) (lf 10805829783)) (lf 34638576115755) (lf 12617969311018801217558) (lf 1666395640378834994))) (node (node (node (lf 1122439) (lf 3277079) (lf 1122439) (lf 1122439)) (node (lf 127005875314855) (lf 15033573472) (lf 127005875314855) (lf 127005875314855)) (lf 46734143692867) (lf 123710025195735)) (node (node (lf 46731190509587) (lf 3424579) (lf 46731190509587) (lf 46731190509587)) (node (lf 11879686309) (lf 16912924726) (lf 11879686309) (lf 11879686309)) (lf 1044949476249747652) (lf 1892455)) (node (node (lf 101715094446217) (lf 3506535) (lf 101715094446217) (lf 101715094446217)) (node (lf 103366241058964) (lf 16644915306) (lf 103366241058964) (lf 103366241058964)) (lf 53331750412361) (lf 139104127639757)) (node (node (lf 106113677893785) (lf 15436128358) (lf 106113677893785) (lf 106113677893785)) (lf 106115557187741) (lf 53332287332377) (lf 1925307))) (node (node (node (lf 9887797121271134814212) (lf 3457315) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 57727649128485) (lf 109961363914776) (lf 57727649128485) (lf 57727649128485)) (lf 125908377182403) (lf 53332690018337)) (node (node (lf 117110136348821) (lf 3195211) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449468967) (lf 15033958496) (lf 7449468967) (lf 7449468967)) (lf 129207314784459) (lf 57731273498697)) (node (node (lf 837756402579759250) (lf 3424627) (lf 837756402579759250) (lf 837756402579759250)) (lf 104465886920854) (lf 6107603027) (lf 7449960551)) (node (node (lf 11208532131) (lf 12080701492) (lf 11208532131) (lf 11208532131)) (lf 34638576148527) (lf 14967087323) (lf 1720445433782452286))) (node (node (node (lf 1695889) (lf 3309867) (lf 1695889) (lf 1695889)) (node (lf 128105521160357) (lf 117659019165736) (lf 128105521160357) (lf 128105521160357)) (lf 56630151012419) (lf 1153045214564941984)) (node (node (lf 84023517438318590189256710) (lf 3539285) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3288719401) (lf 119860995244116) (lf 3288719401) (lf 3288719401)) (lf 15906480331) (lf 136904835899593)) (node (node (lf 10805813397) (lf 3473791) (lf 10805813397) (lf 10805813397)) (lf 106115288703145) (lf 102762974726248130400632852) (lf 7449747505)) (node (node (lf 125905424130211) (lf 15033491552) (lf 125905424130211) (lf 125905424130211)) (lf 106115691421881) (lf 123709890977949) (lf 3260675))))) (node (node (node (node (node (lf 548883) (lf 3449251) (lf 548883) (lf 548883)) (node (lf 125905692598437) (lf 15704342535) (lf 125905692598437) (lf 125905692598437)) (lf 141300197744817) (lf 123709890928845)) (node (node (lf 1695903) (lf 3522863) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034123400) (lf 128654135607336) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 98531217821735768159698950) (lf 7181475939)) (node (node (lf 118208171548823) (lf 3490135) (lf 118208171548823) (lf 118208171548823)) (node (lf 106114751766697) (lf 16644735060) (lf 106114751766697) (lf 106114751766697)) (lf 15906480325) (lf 1049465172316979368)) (node (node (lf 14832607389) (lf 1187845) (lf 14832607389) (lf 14832607389)) (lf 136901614280857) (lf 14765695172) (lf 13577380159482921549872))) (node (node (node (lf 303109) (lf 3260687) (lf 303109) (lf 303109)) (node (lf 56628003266595) (lf 1572881) (lf 56628003266595) (lf 56628003266595)) (lf 5033730115) (lf 53332690001999)) (node (node (lf 1812127763) (lf 3359035) (lf 1812127763) (lf 1812127763)) (node (lf 1417261) (lf 102266795671606) (lf 1417261) (lf 1417261)) (lf 99135754527527676485877828) (lf 107598678076771388835266596)) (node (node (lf 48930482233365) (lf 3514795) (lf 48930482233365) (lf 48930482233365)) (node (lf 93089501971846011145191444) (lf 126458870415456) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 14027448519) (lf 1941613)) (node (node (lf 14966579355) (lf 14227767301) (lf 14966579355) (lf 14966579355)) (lf 11584834534455804051482) (lf 14899929238) (lf 141303956185273))) (node (node (node (lf 79790579942186610048679940) (lf 3490073) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6715398561535624495238) (lf 15704342545) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 55530505183301) (lf 122610245099727)) (node (node (lf 46732801187861) (lf 3162439) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906349229) (lf 119859250413626) (lf 15906349229) (lf 15906349229)) (lf 1044949476249731208) (lf 13208364209916567142438)) (node (node (lf 828750302635278472) (lf 3441003) (lf 828750302635278472) (lf 828750302635278472)) (lf 11437260579666835947542) (lf 6510223437) (lf 1135037413930598572)) (node (node (lf 8264866511433774596240) (lf 2064389) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 139101174472885) (lf 52233044189211) (lf 17249050813))) (node (node (node (lf 1679517) (lf 3227943) (lf 1679517) (lf 1679517)) (node (lf 89464347826474012186542088) (lf 125354526933016) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 7822338331541218279556) (lf 106390194929471084095471648)) (node (node (lf 1237015) (lf 3375437) (lf 1237015) (lf 1237015)) (node (lf 16040468655) (lf 2064576) (lf 16040468655) (lf 16040468655)) (lf 5436448843) (lf 7047258185)) (node (node (lf 6241361947) (lf 3277173) (lf 6241361947) (lf 6241361947)) (lf 31339638497305) (lf 5839151123) (lf 7449927759)) (node (node (lf 29139809902627) (lf 1572871) (lf 29139809902627) (lf 29139809902627)) (lf 4228309023) (lf 53332555817045) (lf 141304224751841)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 8412490009117514285188) (lf 2064391) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 141300197728433) (lf 139103322218653)) (node (node (lf 139273) (lf 3375413) (lf 139273) (lf 139273)) (node (lf 58827831877675) (lf 102266661453876) (lf 58827831877675) (lf 58827831877675)) (lf 118211393167559) (lf 6913024067)) (node (node (lf 118209782145171) (lf 3440987) (lf 118209782145171) (lf 118209782145171)) (node (lf 3691421747) (lf 125358687682646) (lf 3691421747) (lf 3691421747)) (lf 5436465227) (lf 61030211084363)) (node (node (lf 2080595991) (lf 11274616837) (lf 2080595991) (lf 2080595991)) (lf 136901614182553) (lf 120960574849172) (lf 13577380158383141290032))) (node (node (node (lf 1351813) (lf 3522835) (lf 1351813) (lf 1351813)) (node (lf 88859811084653856798556166) (lf 14227767313) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 6644392003) (lf 6510338079)) (node (node (lf 10134659219) (lf 3522875) (lf 10134659219) (lf 10134659219)) (node (lf 4094042157) (lf 117659958689846) (lf 4094042157) (lf 4094042157)) (lf 99135754527527676485877768) (lf 128108474179749)) (node (node (lf 84628054252200188107210760) (lf 3424613) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 93091568025196665124454420) (lf 126459138850916) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 14966972619) (lf 59930565189709)) (node (node (lf 1318945) (lf 14630469637) (lf 1318945) (lf 1318945)) (lf 1548349) (lf 53332287348821) (lf 16712007864))) (node (node (node (lf 7379382255801213173892) (lf 3244315) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1384489) (lf 2064401) (lf 1384489) (lf 1384489)) (lf 97926681079912863791333380) (lf 1008928926708908190)) (node (node (lf 117108257235091) (lf 3375433) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719399) (lf 128655343566906) (lf 3288719399) (lf 3288719399)) (lf 50033081278531) (lf 130857454854342)) (node (node (lf 50031738740763) (lf 3408241) (lf 50031738740763) (lf 50031738740763)) (lf 105015777091751) (lf 123709085573325) (lf 7449960551)) (node (node (lf 2885984291) (lf 1105937) (lf 2885984291) (lf 2885984291)) (lf 139100905971869) (lf 52232909840411) (lf 141304224653533))) (node (node (node (lf 385041) (lf 3424553) (lf 385041) (lf 385041)) (node (lf 101716168335525) (lf 16912678936) (lf 101716168335525) (lf 101716168335525)) (lf 8412670172896167501956) (lf 141302345490653)) (node (node (lf 30238650343447) (lf 3211601) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819226791) (lf 123158724870216) (lf 12819226791) (lf 12819226791)) (lf 5436448837) (lf 13282128667113555558440)) (node (node (lf 4093878293) (lf 3187075) (lf 4093878293) (lf 4093878293)) (lf 136901614297269) (lf 51132995625029) (lf 131407344877774)) (node (node (lf 55528357437477) (lf 14227767303) (lf 55528357437477) (lf 55528357437477)) (lf 106115691372719) (lf 51133398294557) (lf 141304157438144)))) (node (node (node (node (lf 1597575) (lf 3195149) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 11274616849) (lf 1368103) (lf 1368103)) (lf 7121298999747529801888) (lf 9298167940976811278492)) (node (node (lf 1187977) (lf 3506485) (lf 1187977) (lf 1187977)) (node (lf 10994736874783114616866) (lf 117659824472116) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 127008023044291) (lf 106993846205060452603936802)) (node (node (lf 7896026205551422750854) (lf 3342685) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3959873587) (lf 16913186902) (lf 3959873587) (lf 3959873587)) (lf 5302214727) (lf 59930564976683)) (node (node (lf 6375858207) (lf 12214255621) (lf 6375858207) (lf 6375858207)) (lf 1531963) (lf 52232641470487) (lf 811091))) (node (node (node (lf 188423) (lf 3162391) (lf 188423) (lf 188423)) (node (lf 127004935774371) (lf 14630469649) (lf 127004935774371) (lf 127004935774371)) (lf 13624729795) (lf 6376054863)) (node (node (lf 1220629) (lf 3277119) (lf 1220629) (lf 1220629)) (node (lf 90673421238059478307651620) (lf 126456051843126) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 128106595147913) (lf 127558718357668)) (node (node (lf 101715094462613) (lf 3408231) (lf 101715094462613) (lf 101715094462613)) (node (lf 103366442524836) (lf 128658296356966) (lf 103366442524836) (lf 103366442524836)) (lf 16040845519) (lf 139104127639781)) (node (node (lf 10625756950164884652048) (lf 15301640197) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 1423171020843745308) (lf 53332287348761) (lf 2072795))) (node (node (node (lf 630801) (lf 3178785) (lf 630801) (lf 630801)) (node (lf 31339370061863) (lf 100065759117336) (lf 31339370061863) (lf 31339370061863)) (lf 125907571876035) (lf 53332690051161)) (node (node (lf 99516339658901) (lf 3490121) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243499) (lf 14228652116) (lf 4228243499) (lf 4228243499)) (lf 12175328513094859710530) (lf 130857387475110)) (node (node (lf 87421711769747) (lf 3506545) (lf 87421711769747) (lf 87421711769747)) (lf 104465954168982) (lf 1008921229322190992) (lf 7449927727)) (node (node (lf 6644097059) (lf 11274616839) (lf 6644097059) (lf 6644097059)) (lf 9298023808194401632412) (lf 12765561280206010400794) (lf 210015311741022))) (node (node (node (lf 9961593105864873607174) (lf 3162411) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128105521160359) (lf 12886278184) (lf 128105521160359) (lf 128105521160359)) (lf 47834058006599) (lf 141302345474209)) (node (node (lf 47832446984211) (lf 3424597) (lf 47832446984211) (lf 47832446984211)) (node (lf 1450033) (lf 16644636744) (lf 1450033) (lf 1450033)) (lf 100344827939109294114947140) (lf 136904835915977)) (node (node (lf 10805813403) (lf 3383707) (lf 10805813403) (lf 10805813403)) (lf 101717107875993) (lf 64327135043605) (lf 8657952877)) (node (node (lf 88255274378863047984037892) (lf 14630469639) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 864796144299262110) (lf 12839352759550854397980) (lf 3195139)))) (node (node (node (node (lf 873787397950718084) (lf 3326221) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 30239724216359) (lf 12214255633) (lf 30239724216359) (lf 30239724216359)) (lf 9445602264933327044768) (lf 53332690034775)) (node (node (lf 1204243) (lf 3424567) (lf 1204243) (lf 1204243)) (node (lf 1053937981860438178) (lf 126455917625396) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8486466157489704943750) (lf 107598678076773038304280644)) (node (node (lf 18143619768329) (lf 3408225) (lf 18143619768329) (lf 18143619768329)) (node (lf 3959840787) (lf 128657491050586) (lf 3959840787) (lf 3959840787)) (lf 7449731143) (lf 13355938164705535279146)) (node (node (lf 12819112095) (lf 1572869) (lf 12819112095) (lf 12819112095)) (lf 34638576115739) (lf 12617996333166656798742) (lf 7852564565))) (node (node (node (lf 1237127) (lf 3375385) (lf 1237127) (lf 1237127)) (node (lf 100617059360931) (lf 15301640209) (lf 100617059360931) (lf 100617059360931)) (lf 55530236715075) (lf 123710025195727)) (node (node (lf 46732801122323) (lf 3178821) (lf 46732801122323) (lf 46732801122323)) (node (lf 12685025453) (lf 12886425658) (lf 12685025453) (lf 12685025453)) (lf 936859236700815496) (lf 56631493189671)) (node (node (lf 6789122479188201341064) (lf 3539303) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 846777897163456660) (lf 16913350762) (lf 846777897163456660) (lf 846777897163456660)) (lf 5436465225) (lf 139104127639725)) (node (node (lf 123705863938201) (lf 15704342533) (lf 123705863938201) (lf 123705863938201)) (lf 139101174472891) (lf 48933972287513) (lf 1794235))) (node (node (node (lf 1286289) (lf 3195173) (lf 1286289) (lf 1286289)) (node (lf 57728185999397) (lf 116558433779736) (lf 57728185999397) (lf 57728185999397)) (lf 117111747322053) (lf 53332555800657)) (node (node (lf 6641530511650192507012) (lf 3244363) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449600047) (lf 15302393956) (lf 7449600047) (lf 7449600047)) (lf 129206509461699) (lf 57731273498665)) (node (node (lf 981886983952629915) (lf 3473779) (lf 981886983952629915) (lf 981886983952629915)) (lf 1515577) (lf 5704933443) (lf 61030076833871)) (node (node (lf 11476967587) (lf 12214255623) (lf 11476967587) (lf 11476967587)) (lf 4228341815) (lf 14967070923) (lf 1720445433782452286))) (node (node (node (lf 1302663) (lf 3440941) (lf 1302663) (lf 1302663)) (node (lf 128104447385737) (lf 119858042454056) (lf 128104447385737) (lf 128104447385737)) (lf 56630687883331) (lf 9445746397716005126304)) (node (node (lf 87421443301523) (lf 3359063) (lf 87421443301523) (lf 87421443301523)) (node (lf 3288703017) (lf 123159530176596) (lf 3288703017) (lf 3288703017)) (lf 14027432133) (lf 136904835899561)) (node (node (lf 12684894365) (lf 3506559) (lf 12684894365) (lf 12684894365)) (lf 106115288703129) (lf 102762974708232082422267924) (lf 8657936489)) (node (node (lf 99517413499043) (lf 15301640199) (lf 99517413499043) (lf 99517413499043)) (lf 141300197744829) (lf 121510733455565) (lf 3293443))))) (node (node (node (node (node (lf 548899) (lf 3482023) (lf 548899) (lf 548899)) (node (lf 125906229469349) (lf 15704580202) (lf 125906229469349) (lf 125906229469349)) (lf 141300197744801) (lf 139103322218709)) (node (node (lf 1695919) (lf 3211569) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034107016) (lf 16644374568) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 113812943986883) (lf 6778806339)) (node (node (lf 118209782161559) (lf 3539287) (lf 118209782161559) (lf 118209782161559)) (node (lf 797232803100295312) (lf 16913170516) (lf 797232803100295312) (lf 797232803100295312)) (lf 15906611405) (lf 1117020816129196200)) (node (node (lf 8117414157133615939732) (lf 1089553) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288604825) (lf 14765695124) (lf 13577299093589848621104))) (node (node (node (lf 565253) (lf 3293455) (lf 565253) (lf 565253)) (node (lf 56628540137507) (lf 1573009) (lf 56628540137507) (lf 56628540137507)) (lf 6644342851) (lf 6510338135)) (node (node (lf 3422740499) (lf 3391803) (lf 3422740499) (lf 3422740499)) (node (lf 3288703019) (lf 12886392886) (lf 3288703019) (lf 3288703019)) (lf 99135164195684672269221896) (lf 107598678076773038304034852)) (node (node (lf 48929945329673) (lf 3195235) (lf 48929945329673) (lf 48929945329673)) (node (lf 93091568025198314593337380) (lf 128657893703776) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 14966989007) (lf 7315742821)) (node (node (lf 12819095703) (lf 14228168788) (lf 12819095703) (lf 12819095703)) (lf 11584825526706189451290) (lf 14430027926) (lf 17181909224))) (node (node (node (lf 79791760533807327459983364) (lf 3522841) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8486285992611741450374) (lf 15704662122) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 55531042054213) (lf 122610245099679)) (node (node (lf 83418980732527781374738436) (lf 3211591) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8707709976289488486564) (lf 123157785346106) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1663051) (lf 13208364209366475784230)) (node (node (lf 828750302635262088) (lf 3457387) (lf 828750302635262088) (lf 828750302635262088)) (lf 11437233557518980268054) (lf 6510223433) (lf 1067481769849749676)) (node (node (lf 8265006124671624773776) (lf 2064517) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 139101174472877) (lf 51133398278219) (lf 16980484317))) (node (node (node (lf 1679533) (lf 3309863) (lf 1679533) (lf 1679533)) (node (lf 89464347826477860678582280) (lf 126454038577176) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 8412634141899923931268) (lf 106390194929471083827036192)) (node (node (lf 17044108140563) (lf 3440975) (lf 17044108140563) (lf 17044108140563)) (node (lf 11745452199) (lf 116561655005256) (lf 11745452199) (lf 11745452199)) (lf 5167996997) (lf 7047258153)) (node (node (lf 2214830101) (lf 3342709) (lf 2214830101) (lf 2214830101)) (lf 106115288719541) (lf 6107586627) (lf 7449927727)) (node (node (lf 55528088969251) (lf 1572999) (lf 55528088969251) (lf 55528088969251)) (lf 11732412989545260630046) (lf 53332555817037) (lf 141304224751809)))) (node (node (node (node (lf 1597573) (lf 3211529) (lf 1597573) (lf 1597573)) (node (lf 8412526037914533249156) (lf 2064519) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 141300197728417) (lf 139103053717709)) (node (node (lf 270353) (lf 3391797) (lf 270353) (lf 270353)) (node (lf 58827831894059) (lf 12886376500) (lf 58827831894059) (lf 58827831894059)) (lf 127007486189767) (lf 6913024035)) (node (node (lf 118209782210711) (lf 3490139) (lf 118209782210711) (lf 118209782210711)) (node (lf 3959857203) (lf 126458199326806) (lf 3959857203) (lf 3959857203)) (lf 5436465223) (lf 61030211084331)) (node (node (lf 4228112411) (lf 11275378728) (lf 4228112411) (lf 4228112411)) (lf 7084382990303170461848) (lf 1761367) (lf 958563))) (node (node (node (lf 1613957) (lf 3178773) (lf 1613957) (lf 1613957)) (node (lf 88859811120685952352403462) (lf 14228267092) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 97322144410151951708749891) (lf 6376087639)) (node (node (lf 10403094675) (lf 3178813) (lf 10403094675) (lf 10403094675)) (node (lf 7315267629) (lf 119858981978166) (lf 7315267629) (lf 7315267629)) (lf 99135754527527676485861384) (lf 130307497435301)) (node (node (lf 84628054252200188107194376) (lf 3457381) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 93091568025198314593222676) (lf 128658162139236) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 16040714443) (lf 59930565189677)) (node (node (lf 53328528793625) (lf 14630821978) (lf 53328528793625) (lf 53328528793625)) (lf 33539064504365) (lf 48934106603593) (lf 140754200363192))) (node (node (node (lf 7379454313395251101828) (lf 3277083) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26940786663461) (lf 2064529) (lf 26940786663461) (lf 26940786663461)) (lf 97926681115943859833552900) (lf 1008928926440472734)) (node (node (lf 99516339626131) (lf 3408201) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228259887) (lf 16644522042) (lf 4228259887) (lf 4228259887)) (lf 58829979639883) (lf 130857454854310)) (node (node (lf 50031738707987) (lf 3441009) (lf 50031738707987) (lf 50031738707987)) (lf 101717107859607) (lf 123709085573321) (lf 909419)) (node (node (lf 6644080675) (lf 1187975) (lf 6644080675) (lf 6644080675)) (lf 7084401006900703232156) (lf 12765570287955625001034) (lf 141304224522429))) (node (node (node (lf 647185) (lf 3457321) (lf 647185) (lf 647185)) (node (lf 92919941079177) (lf 98967321215016) (lf 92919941079177) (lf 92919941079177)) (lf 1630279) (lf 123710025212065)) (node (node (lf 47830836387863) (lf 3342673) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040452263) (lf 125357748158536) (lf 16040452263) (lf 16040452263)) (lf 6241755205) (lf 136904835916005)) (node (node (lf 6241361941) (lf 3219847) (lf 6241361941) (lf 6241361941)) (lf 106115288719529) (lf 51132995624981) (lf 131407344877742)) (node (node (lf 55528894308389) (lf 14228185172) (lf 55528894308389) (lf 55528894308389)) (lf 106115691372703) (lf 53332555767885) (lf 141303889002688)))) (node (node (node (node (lf 1335443) (lf 3244301) (lf 1335443) (lf 1335443)) (node (lf 25841275035683) (lf 11275477032) (lf 25841275035683) (lf 25841275035683)) (lf 9445602264933595545776) (lf 9298154428528259072156)) (node (node (lf 1319057) (lf 3522869) (lf 1319057) (lf 1319057)) (node (lf 129204361732267) (lf 119858847760436) (lf 129204361732267) (lf 129204361732267)) (lf 127008023109831) (lf 1876069)) (node (node (lf 1253401) (lf 3277151) (lf 1253401) (lf 1253401)) (node (lf 3691405347) (lf 123159932829786) (lf 3691405347) (lf 3691405347)) (lf 6375989323) (lf 58830516477995)) (node (node (lf 86441664369572614550798358) (lf 12214902838) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 34638710399019) (lf 12617996333166656897094) (lf 811059))) (node (node (node (lf 319495) (lf 3211543) (lf 319495) (lf 319495)) (node (lf 100617059377319) (lf 14630920282) (lf 100617059377319) (lf 100617059377319)) (lf 111063963566275) (lf 6376054815)) (node (node (lf 29138736029715) (lf 3350935) (lf 29138736029715) (lf 29138736029715)) (node (lf 11611234469) (lf 128655075131446) (lf 11611234469) (lf 11611234469)) (lf 128107132035269) (lf 129757741613220)) (node (node (lf 101715631349911) (lf 3424615) (lf 101715631349911) (lf 101715631349911)) (node (lf 103366442524820) (lf 16644882534) (lf 103366442524820) (lf 103366442524820)) (lf 8781650092566125297862) (lf 130307900350669)) (node (node (lf 106113677910169) (lf 15301910628) (lf 106113677910169) (lf 106113677910169)) (lf 106115557187765) (lf 48934106505241) (lf 2072763))) (node (node (node (lf 368669) (lf 3211553) (lf 368669) (lf 368669)) (node (lf 26940786663433) (lf 102264782405656) (lf 26940786663433) (lf 26940786663433)) (lf 117111747289283) (lf 53332690051153)) (node (node (lf 117108525703317) (lf 3539273) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449468971) (lf 14362869846) (lf 7449468971) (lf 7449468971)) (lf 113813212455107) (lf 1908841)) (node (node (lf 102814874558611) (lf 3359091) (lf 102814874558611) (lf 102814874558611)) (lf 101167352037526) (lf 1008921229187940496) (lf 909391)) (node (node (lf 3422904355) (lf 11275395112) (lf 3422904355) (lf 3422904355)) (lf 9298010295745849426076) (lf 12765570287405265141786) (lf 210015311740990))) (node (node (node (lf 1302673) (lf 3195179) (lf 1302673) (lf 1302673)) (node (lf 128104447402121) (lf 109962437656616) (lf 128104447402121) (lf 128104447402121)) (lf 56630151028807) (lf 1153045214564942032)) (node (node (lf 47832447049751) (lf 3473749) (lf 47832447049751) (lf 47832447049751)) (node (lf 26941189365801) (lf 16913072200) (lf 26941189365801) (lf 26941189365801)) (lf 14027432139) (lf 136904835915945)) (node (node (lf 10537361557) (lf 3408255) (lf 10537361557) (lf 10537361557)) (lf 136901614297257) (lf 102762974726248130400632900) (lf 7449976913)) (node (node (lf 95119098552483) (lf 14630838362) (lf 95119098552483) (lf 95119098552483)) (lf 864796144030826654) (lf 123709890978005) (lf 3219847)))) (node (node (node (node (lf 1089541) (lf 3162383) (lf 1089541) (lf 1089541)) (node (lf 56628003282983) (lf 12215001142) (lf 56628003282983) (lf 56628003282983)) (lf 9445602263833815416992) (lf 53332690034767)) (node (node (lf 1543675923) (lf 3473719) (lf 1543675923) (lf 1543675923)) (node (lf 1053944579064430763) (lf 128654940913716) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1646665) (lf 107598678076773038304280612)) (node (node (lf 31338296188951) (lf 3440993) (lf 31338296188951) (lf 31338296188951)) (node (lf 1482805) (lf 16644784218) (lf 1482805) (lf 1482805)) (lf 7449862223) (lf 13355938164155175485482)) (node (node (lf 14966595743) (lf 1572997) (lf 14966595743) (lf 14966595743)) (lf 34638576050203) (lf 12617996332616565440534) (lf 7852564533))) (node (node (node (lf 1368199) (lf 3408153) (lf 1368199) (lf 1368199)) (node (lf 127005338427555) (lf 15302008932) (lf 127005338427555) (lf 127005338427555)) (lf 46734412128323) (lf 123710025195679)) (node (node (lf 29139004497941) (lf 3195205) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906250925) (lf 109963645616186) (lf 15906250925) (lf 15906250925)) (lf 8560226109437932765320) (lf 13208364209916567371846)) (node (node (lf 720660063086346376) (lf 3178857) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1499191) (lf 2064632) (lf 1499191) (lf 1499191)) (lf 6510223439) (lf 139104127590605)) (node (node (lf 123708011454621) (lf 15704563818) (lf 123708011454621) (lf 123708011454621)) (lf 103916399665325) (lf 53332287234073) (lf 138554170359994))) (node (node (node (lf 1417361) (lf 3227941) (lf 1417361) (lf 1417361)) (node (lf 57728186064937) (lf 117657945423896) (lf 57728186064937) (lf 57728186064937)) (lf 125907840344261) (lf 53332555735073)) (node (node (lf 7822122132367603810436) (lf 3260747) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 91277957943850287122169894) (lf 15436611686) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1053955576194228418) (lf 7047274569)) (node (node (lf 1286173) (lf 3506547) (lf 1286173) (lf 1286173)) (lf 31339772813353) (lf 5704933395) (lf 61030076833839)) (node (node (lf 11476983971) (lf 12214919222) (lf 11476983971) (lf 11476983971)) (lf 4228341807) (lf 14967070875) (lf 210014103650366))) (node (node (node (lf 1433735) (lf 3522861) (lf 1433735) (lf 1433735)) (node (lf 6789194545579406164104) (lf 123156577386536) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 56630687948871) (lf 1153045214564843680)) (node (node (lf 100615582834835) (lf 3408215) (lf 100615582834835) (lf 100615582834835)) (node (lf 11215841098488869093392) (lf 125358553464916) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 14832771277) (lf 128108474212521)) (node (node (lf 14832378013) (lf 3539327) (lf 14832378013) (lf 14832378013)) (lf 136902151184565) (lf 102762974726246480931749908) (lf 8657936433)) (node (node (lf 125905692565667) (lf 15301927012) (lf 125905692565667) (lf 125905692565667)) (lf 106115691389105) (lf 139103053766869) (lf 3326211))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3514795) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229502117) (lf 2031623) (lf 125906229502117) (lf 125906229502117)) (lf 106115557171361) (lf 123709890928797)) (node (node (lf 927837191354318982) (lf 3244337) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1400875) (lf 16912810024) (lf 1400875) (lf 1400875)) (lf 118210990497987) (lf 6778806307)) (node (node (lf 100615985488019) (lf 3359067) (lf 100615985488019) (lf 100615985488019)) (node (lf 864788446912544912) (lf 119861129461846) (lf 864788446912544912) (lf 864788446912544912)) (lf 8707854109071898132676) (lf 1117020815994978472)) (node (node (lf 2214846487) (lf 10200743941) (lf 2214846487) (lf 2214846487)) (lf 136902151184553) (lf 14295793812) (lf 13577380159482921353264))) (node (node (node (lf 1122437) (lf 3326223) (lf 1122437) (lf 1122437)) (node (lf 56628540203047) (lf 13422362641) (lf 56628540203047) (lf 56628540203047)) (lf 5033746499) (lf 53332690001951)) (node (node (lf 3422773267) (lf 3440955) (lf 3422773267) (lf 3422773267)) (node (lf 4094009387) (lf 109963377180726) (lf 4094009387) (lf 4094009387)) (lf 99135754491495030974873608) (lf 130307766132933)) (node (node (lf 84628054252200188107210772) (lf 3375461) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 93091568025198314593337364) (lf 16644833376) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 16040730831) (lf 7315742797)) (node (node (lf 14966579351) (lf 14362001413) (lf 14966579351) (lf 14966579351)) (lf 11584834533905444192282) (lf 122060220711062) (lf 140754200363192))) (node (node (node (lf 110512261243017) (lf 3162395) (lf 110512261243017) (lf 110512261243017)) (node (lf 8486322021408760414342) (lf 2031633) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 55531042086981) (lf 1008928926708973774)) (node (node (lf 86321931657363) (lf 3227975) (lf 86321931657363) (lf 86321931657363)) (node (lf 1433647) (lf 125356808634426) (lf 1433647) (lf 1433647)) (lf 50032947060803) (lf 131407277777095)) (node (node (lf 32437539397651) (lf 3285391) (lf 32437539397651) (lf 32437539397651)) (lf 11437260579666835849238) (lf 101553310987325458780586000) (lf 1135037413930401964)) (node (node (lf 8265006124671624741008) (lf 139271) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 139101174472861) (lf 51133398212635) (lf 16980484285))) (node (node (node (lf 918828892453732484) (lf 3375401) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 89464347826477860678565896) (lf 128653061865496) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 8412670170696942895236) (lf 106390194929469984315408416)) (node (node (lf 30238247673875) (lf 3457359) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819226795) (lf 117661166649416) (lf 12819226795) (lf 12819226795)) (lf 6241755211) (lf 57731139051561)) (node (node (lf 4093911069) (lf 3252619) (lf 4093911069) (lf 4093911069)) (lf 101717107974313) (lf 6107586579) (lf 131407411994831)) (node (node (lf 55528894275619) (lf 13422362631) (lf 55528894275619) (lf 55528894275619)) (lf 106115691405495) (lf 53332555816989) (lf 141304224555201)))) (node (node (node (node (lf 1204359) (lf 3227913) (lf 1204359) (lf 1204359)) (node (lf 8412526040113556504708) (lf 10200743953) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115288670369) (lf 139103053717661)) (node (node (lf 401425) (lf 3424565) (lf 401425) (lf 401425)) (node (lf 58827831861283) (lf 109963242962996) (lf 58827831861283) (lf 58827831861283)) (lf 127008023060679) (lf 7181459523)) (node (node (lf 6715326495144419672198) (lf 3195229) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3557187619) (lf 128657222615126) (lf 3557187619) (lf 3557187619)) (lf 6376005711) (lf 59930565173323)) (node (node (lf 6375596059) (lf 12080021509) (lf 6375596059) (lf 6375596059)) (lf 9150418326558640242840) (lf 48934106488855) (lf 958547))) (node (node (node (lf 1105927) (lf 3195157) (lf 1105927) (lf 1105927)) (node (lf 96218610196643) (lf 14362001425) (lf 96218610196643) (lf 96218610196643)) (lf 13356277955) (lf 6376087631)) (node (node (lf 10403111059) (lf 3244349) (lf 10403111059) (lf 10403111059)) (node (lf 7315234853) (lf 123157516910646) (lf 7315234853) (lf 7315234853)) (lf 128106595147973) (lf 129757943210180)) (node (node (lf 88520954929301) (lf 3539301) (lf 88520954929301) (lf 88520954929301)) (node (lf 101716973625493) (lf 16644866148) (lf 101716973625493) (lf 101716973625493)) (lf 14966972615) (lf 7315693645)) (node (node (lf 53328528777241) (lf 15033171973) (lf 53328528777241) (lf 53328528777241)) (lf 33539064504349) (lf 48934106603545) (lf 140754200363192))) (node (node (node (lf 237585) (lf 3375389) (lf 237585) (lf 237585)) (node (lf 22542605918217) (lf 92369177608216) (lf 22542605918217) (lf 22542605918217)) (lf 112713432342723) (lf 1004422578034032798)) (node (node (lf 117108525670547) (lf 3424585) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449485359) (lf 16912957498) (lf 7449485359) (lf 7449485359)) (lf 58829979607107) (lf 127558852591782)) (node (node (lf 10404224882845128286226) (lf 3457393) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105015642742935) (lf 123709085556937) (lf 909415)) (node (node (lf 2886000675) (lf 10200743943) (lf 2886000675) (lf 2886000675)) (lf 9298023808194401697964) (lf 12765570287955625000986) (lf 1153060608667254972))) (node (node (node (lf 647199) (lf 3506473) (lf 647199) (lf 647199)) (node (lf 128104447402149) (lf 100066832859176) (lf 128104447402149) (lf 128104447402149)) (lf 43435608825923) (lf 141302345490641)) (node (node (lf 47832447000599) (lf 3375445) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040583343) (lf 126457259802696) (lf 16040583343) (lf 16040583343)) (lf 7315497029) (lf 128108608659657)) (node (node (lf 6241624093) (lf 3416479) (lf 6241624093) (lf 6241624093)) (lf 106115288719513) (lf 46734814781461) (lf 131407344681134)) (node (node (lf 55528894341157) (lf 14362001415) (lf 55528894341157) (lf 55528894341157)) (lf 864796144299327662) (lf 53332555767837) (lf 3162371)))) (node (node (node (node (lf 1597587) (lf 3260685) (lf 1597587) (lf 1597587)) (node (lf 30239321546787) (lf 12080021521) (lf 30239321546787) (lf 30239321546787)) (lf 9445602264933595545760) (lf 9298167940976408625308)) (node (node (lf 1450129) (lf 3359031) (lf 1450129) (lf 1450129)) (node (lf 102815948431523) (lf 123157382692916) (lf 102815948431523) (lf 102815948431523)) (lf 7896134315035445444742) (lf 55531981545509)) (node (node (lf 18143619768341) (lf 3318163) (lf 18143619768341) (lf 18143619768341)) (node (lf 3691405331) (lf 125358956118106) (lf 3691405331) (lf 3691405331)) (lf 7449731147) (lf 13355938164705535475786)) (node (node (lf 10805829787) (lf 12482723845) (lf 10805829787) (lf 10805829787)) (lf 34638710399003) (lf 12617996333166656897046) (lf 679987))) (node (node (node (lf 581639) (lf 3227927) (lf 581639) (lf 581639)) (node (lf 127005338443943) (lf 15033171985) (lf 127005338443943) (lf 127005338443943)) (lf 1613893) (lf 105784551419033653416149022)) (node (node (lf 46730922074131) (lf 3547567) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906218155) (lf 16644489270) (lf 15906218155) (lf 15906218155)) (lf 128106595131529) (lf 1062977070777794724)) (node (node (lf 101715631349909) (lf 3457383) (lf 101715631349909) (lf 101715631349909)) (node (lf 101167217803412) (lf 16913317990) (lf 101167217803412) (lf 101167217803412)) (lf 1712209) (lf 130307900350637)) (node (node (lf 123708011454623) (lf 15435874309) (lf 123708011454623) (lf 123708011454623)) (lf 106115557187757) (lf 53332287332425) (lf 1925339))) (node (node (node (lf 630829) (lf 3277089) (lf 630829) (lf 630829)) (node (lf 31339370061861) (lf 12886147096) (lf 31339370061861) (lf 31339370061861)) (lf 125907840311491) (lf 53332690051105)) (node (node (lf 117110136316053) (lf 3162443) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228243495) (lf 14631305306) (lf 4228243495) (lf 4228243495)) (lf 120410416455883) (lf 7047274597)) (node (node (lf 120409073885339) (lf 3391859) (lf 120409073885339) (lf 120409073885339)) (lf 855785096552431766) (lf 5839167571) (lf 909359)) (node (node (lf 87650737709102135901454371) (lf 12080021511) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1564735) (lf 122610379350219) (lf 210015311609918))) (node (node (node (lf 1433745) (lf 3244331) (lf 1433745) (lf 1433745)) (node (lf 128104984289445) (lf 116559507521576) (lf 128104984289445) (lf 128104984289445)) (lf 56630687899719) (lf 1013431976714698912)) (node (node (lf 84022336846697872777953286) (lf 3490133) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3288719405) (lf 117661971955796) (lf 3288719405) (lf 3288719405)) (lf 13758980293) (lf 128108608430249)) (node (node (lf 12684861595) (lf 3441023) (lf 12684861595) (lf 12684861595)) (lf 136901614297241) (lf 102762089264516544363790356) (lf 8657952817)) (node (node (lf 99517145063587) (lf 15033171975) (lf 99517145063587) (lf 99517145063587)) (lf 860289795624386718) (lf 139103322218715) (lf 3227907)))) (node (node (node (node (lf 73733) (lf 3211535) (lf 73733) (lf 73733)) (node (lf 56628540153895) (lf 12482723857) (lf 56628540153895) (lf 56628540153895)) (lf 1597507) (lf 6510338139)) (node (node (lf 1812111379) (lf 3506487) (lf 1812111379) (lf 1812111379)) (node (lf 1053944578930204834) (lf 16644472884) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 44535120453701) (lf 107598382910851810972958756)) (node (node (lf 48932092846103) (lf 3473761) (lf 48932092846103) (lf 48932092846103)) (node (lf 33538930286613) (lf 16913219674) (lf 33538930286613) (lf 33538930286613)) (lf 100949364644900102929465414) (lf 16040960235)) (node (node (lf 10671579287) (lf 13422362629) (lf 10671579287) (lf 10671579287)) (lf 32439015923739) (lf 122609976533143) (lf 7852433461))) (node (node (node (lf 1630343) (lf 3424537) (lf 1630343) (lf 1630343)) (node (lf 127005875298467) (lf 15435874321) (lf 127005875298467) (lf 127005875298467)) (lf 55531042021443) (lf 123710025162959)) (node (node (lf 46731190542357) (lf 3227973) (lf 46731190542357) (lf 46731190542357)) (node (lf 12684992677) (lf 116560715481146) (lf 12684992677) (lf 12684992677)) (lf 1044945627757707400) (lf 13208364209916567371814)) (node (node (lf 828750302635278484) (lf 3359083) (lf 828750302635278484) (lf 828750302635278484)) (lf 34638307581975) (lf 53331750395977) (lf 139104127590573)) (node (node (lf 123708011454617) (lf 2031621) (lf 123708011454617) (lf 123708011454617)) (lf 106115557138605) (lf 1794139) (lf 17249050861))) (node (node (node (lf 1679505) (lf 3162407) (lf 1679505) (lf 1679505)) (node (lf 89464347826477860678582308) (lf 119856968712216) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 125908377215173) (lf 106390194929471084095537232)) (node (node (lf 7822230220957683957892) (lf 3293515) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702695) (lf 15705047146) (lf 11879702695) (lf 11879702695)) (lf 1053962173398212802) (lf 7047274537)) (node (node (lf 2214830107) (lf 3539315) (lf 2214830107) (lf 2214830107)) (lf 31339772813337) (lf 6107619411) (lf 7449960527)) (node (node (lf 93469629776035) (lf 12482723847) (lf 93469629776035) (lf 93469629776035)) (lf 4228341791) (lf 999920078253801626) (lf 2105473))) (node (node (node (lf 1695879) (lf 3440943) (lf 1695879) (lf 1695879)) (node (lf 8560081976655523119240) (lf 125355600674856) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 98530627489893313900199942) (lf 1153045214430625952)) (node (node (lf 118207768879251) (lf 3424599) (lf 118207768879251) (lf 118207768879251)) (node (lf 106114751783085) (lf 126458065109076) (lf 106114751783085) (lf 106114751783085)) (lf 15906513101) (lf 136904835670185)) (node (node (lf 12684861589) (lf 1105925) (lf 12684861589) (lf 12684861589)) (lf 101716973658265) (lf 102762974726248130400518164) (lf 7315529777)) (node (node (lf 125906229436579) (lf 15435874311) (lf 125906229436579) (lf 125906229436579)) (lf 106115691389089) (lf 121510733455517) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p2223028 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x182c33c4ca18dd21b7c579848f1669327e2808462993b14042344c9b993629d43728aec99371ba43718a7e99330d8c020812c992f1ecc64ac61f163924fe405893f12aa1c5c2e4879899270e140df814299230f0c19a4c7998f22232647c22f05013236118835491a325444684c8b8e461aba644c2130da5321e1ed8c5a990b084c3664c8387061e9a604cc09124d320640589710fb931fe109835498fb0d6c3d34c7586b61eaa459c6d50df21bcc4594bc9937e2f2463a87a898f71abc3e5858297932f244df4c7992de21a263bc973124d31d608f89870712266a639c62518b631c65d9859491ff25a447f4b6596ca1652637c97311f5319e1c187a898970e0c3d54c47857e0cda620cb97124d22ce45989b6987f06ac0a1411f823e26fa459cc6713650f9603983e51046251c4594c2f8a96141a5e5c4770d792f16419896b10a514462878510904f0ed419947ff80e61ffc4134bbf8ef219925dccc6d0fa52e6e49889731195047e08f80ef179231644c9411f823e2f24478c35b0f512016478896f1235047e5e489a7023e038c4cd8bc11326201419f8bc113260094011801f173616943d487a5133e11b41c386d513162ee413148059892263c5e0880513252e76217849890e31d8c3e9480986d61eaa08fcbcb023e26fa362c80910e1047e4d3811f01c6266c5ce8c49131e2f044c9830b177e0cfc617886710d2202c4008931111a1e94623878d0f3a26cc37685a5136e11b43a786c4977f038c08f8b9d1892263c402c30b100a31025cec7df0fd230fc4d7899f177e169424585a3136e11b430c874f0fa625c44bb880b1006219c49a8bc513262e743618c4b0dbe1eac1c3898a978b0dc45e287ab0426312a435c96910d531b65e7892698d706a417583f298d32f945ca4c67804a008c5e64c6588be1aba631c74f0d4b1a0435e469f8d3e1e343524c618d021d3c36b86be98bf0f9c1a94c5d84721b3262dc6250fad2f2e07789930b6626fc4d78bcb18b31ea41b8899a98af123c3654c558fa6314e5e7891898a30bac04345118a221f4a627c3870f51313645683b0985f008c00f8c4d133e16f44d78c0d0f521b541c38c2e989b1e94625c023003e1b5437f8c2e98930df43d44c478046008419487a906fa263a5cdc023004216943d287a908da123c36a86ff0df20df44db898b1366263c3ce8681173531164b7888c925b18e42d14805937e009401180210b4618643d487a506fa0e1c36a898f1316087c4db86ed13661e74194888b1122202c4028971125a1f5c3ee87730d49310e466892992de24a2620c023003e1ea43d2837d070e1b544c7898b0616098c1a08bf196a6219a5cec5a5091e26dc10f898b173a2fc2421c923108530fe2de89af0fd226fa5dfc5bd177d30f63ac86c49877116c2c14b9d84262e7461d484792d6211a61dc9b70dfe087c4c5457f8dfe2f522bbc5770f1e15fa424c96d109121be43784ac9873116461bc4d5086930d61b887e90f5130ce40589710fad30c61e18365082d30be131898a985b00940108c2298571f8c614c36b0f51309e2308582984b11840334c238aae15ea610c36b06a5307e448826310db20144364c1d8f32222c4b98954983711542c14c198e7e019a60bc37106a530563aa87d298271bd4608c3870f4d303e37686ca981b1fa43d24c0b979e222a604c80b12e2301e3a787dc980b08e41aa4ba7804a00845d34c038daa1eaa600c6ed0f552ffe1be87a697fb1bd45ea4bc99792266a5fdcb5311152fe6400893297ef0d941a94bf58c8a16a25f9c7490d992256404889497e30e1c3d54bef878a019a5f6c57b100f201c47b4beb8fca1ea25f4c7e30f512f9e23685a497cb15ec5f1c92d12a223d25f0c32917bf23dc5eec92311252f6e4668bd992de23c25ebcbcf11952f561c087aa97a70ca43508bd196d622425e7c97312e12f3634086a097971f8c4e14bc98fca270a431c96710c52f1e3f2832d86e21e9a191c3230f220cb2451c80b11452f164c1897f06e20d5c1f683eb010d2f0e3f28bc186e21ea25dfc99f177b123c2d24bbb88be130a5dcc4a910df234c4374bb78dda1e92469c80711a52ed63ee8bb391fe25a44bb4bb18fbe1e925d7c48f0d9d2eb641088c792ce231a5d5c595175311b43674ba78ab215ea5d2c7d717471f7c3d44ba1878610725cfc36b06a92e7624786f30d9d2e6e185835d043e0ca43608b9991162e5e4b98930972b1e6c22286a097271a0434e4b91877e019a5c7c5590f312e3608b834297170b241484b8991ae25ac45d4b878d661ac4281846296ff14c45bf4b858d061c9438c4b8384661bd43674b8192e624fa5bfc2ef010d2df6498897310cd2dee07a80f316e52de653080c1152d2dde1a086bf16eb227449bc951126d2dce112822716e32d340034b6f816615e25b6c0b306512dae402892c96d303bc1a14b67843e0d025b2cb6511f51fd63fa80bb0fe6001a5b2c80b11dd2d8e35a86af0df608225b0c6d50f492d5e00381ef16ad207e40f8b5f80b2204e3fa881296bb1d2c35f4b5b8fe202ec3f7c7ef000d2d660038b5780b21fbc4b5881096ab25ac3f74b5392e6225a39cc73b0e72019a5a8c3db0fa92d3e24785a0969b01cc3f9896d103d2d2e06483389693207c0394b47820a16925a2c2390d9d2d0e06b858696832cbc36b8b34967f2c0c58885ab164d) (ReplayFast.packedGroup 6 0x1a409c2fd00b2204c44248bf92ce22fa6e2c2cd05960d0245ec96d1179370e3928b009b8302b40ba80de9b7f076c1074dbd808e04ea6ddcd330f0536e602381429b6f2ecc67b4db5844a1a3435f4db383c20a126d8c7590fa536be27f84ba9b5b114c3574dab876a105a6d4c6fb0f4d369e3c986be9a6336843d349319a6224c23d6c6ff0f5936962af8af89b47117435747438426038c1ab47418e8201943a148c392d6230a6d0c7e51609367e11c83509b3b0c4c1ed83a29b372d445524d99847e0d626a1c06300c21d121f8c7910f1e03bc6a18d9687df0fc404083ee9a6b34d45a84d9781de16d42cc4d958f2a364e6a687d4926b24d44b489770fa93646307860d00cd363e304860b00cd363631186650a1a16526c5c40907f60d421e6c06300ca0f326c3c377020a361c0a18d89896616926c3c179038a06742d14d8583520fca6c1c5ab19e5360619b833302fe03726bfc3ed02020d4a5c3cb871afb00b43594cb38d0232ca4abc9570f3135ee0fc86b097b72f6c2544d67843e359c35e4c51807a31426bcc029005a161a6bbcabf157a2b145618cf58b6e156467a4d75861a0c2c5514d738f3e1e7457e4b8f888a2e3c34d8b6b12b535be0f68d6f18ed35c650480869a071a043418b32998f331c6818cf6903b25ac40e4d6f97a20c926b6c43109b9310635e8c410d3535ae3cc8d030b2920e603980f71046251c41c4d69861a0c926b3cb750681359636b844509462f6c2ba4d6386162da26b0c6d70d3523ce4b488f2925725a44954cc5998a185241fc969107d35366a68978919f25a44674d5f91360d0a450c8b71141353649b86bc99d7081413e46159016026404a805b00be33ac30886151a9a2922675cceb149135760f683289ab3165435e8d4b926e24024e6c0990126273403c84c10986114424d4ceb9ab229343028a391a9628f451a880b0bc2187c3da87b10f4a288452286d50fc21c943a68ceb14821bcc51485450f02356e4a4897192e625c43e94ceb8e9a1c9434189c90112260c677897712ea25a44b7893512122504631871908da32c42d0855f1461333e04b809507ae333c675841a999f025c04a8cce9ab31f045264d578dae318c68987d699c316c46704d559a261f4a6a5cd4b1499354e37686cc97771be45dd4d4b9a022922688c74d1a6a33ba5ddc09901262eea680ca351016026404a87b1148a352c3768a410d121d2c6a68a391aa61ea43768a410fc2187c3e9897712d224d46808d109aa71f945124d5192f2353e3c4894f92a2253a6a6c7e30cf9352e3e087a49a031b5437d8d010d7d2f7623b8545094523de47b8bdd064d35263928d409a8f1d3c23b8d4598e21f4a6a1cd0506852e8604b809506fa2e826a0c6830d3934fe37886ae904320840394b4d800e086c5a64d3d9a2e0d0a490c923124134ee35786c7086933561ad838919aa0d0a69cc371083534de637891896ab001c5aa88529017202c526413380ea273409980ab021d34d63c08d3392e234c64b989489a5f035c0a24d2d8f4a1eac1b887ea9a5702540498be7820a0ddc0a1480b901601e403a85fd0c0a192a446c74b0d121af2401c0e317cd200648d891d1002200c44688cf065212b4691c0b31a4534a62368d278252349607185a49a4710dc2c34c778f3a07b45c9489798ee225a405c05f00b6202c2ec86109a431c8c34d4d1f972e23ba5d6cbad00e5347604c80931a37123c37984c09a2b03041944d098daa1be437f8a3d142a1a0467fc21f0d7d33ee2db8ce18a8a197a405cd0919fe28b42f0866b0c7228d42ac8a490f521e946708a411a2a28644058cfb142a0e1c5124cfb948228f4340879f0daa1d3c67d8a1d06162fe610f87990d7e2fe44ab480b8daa1be437d8a29142a202c688ccfb1439202e3a7879f0ab2087c5128389142203042dd857911de202c4988d110d7d34661a08d1792ee226e4b4889a9a2b31245124d1392ee343e4b4893499c31e9436a87a90de61bd43768a29142a28f467087251a1d3386512844506fa0e2450c8a1103da03042dd8ce10d3d34463448d0f8f622912686c10506de050a685c1050285342667f805f00b6185c31c86149a0f05943304d059206248c44f4d0391fa25bc4ab4d01843e285267fc07900ea17643274b6596ca339a67ec1ed179933ee1b88a2499f31e7c65e4cf781de165a47dc8ef01de202c47d859699eb11142ba4cf38aae15d2678cbfb068533be3a687d297731a0c392874d0fc22ee434e4ced98da1a72675c371143933a61c087a699cf155c2bc4ce5847e1b4a671c23f0d9d33865f1857699bf1f8c5244cdd88ee336e3ac86bc99b31d3466bc6250fa533560778a1099a70dac1994cd18a8a1e02667c3d707b610641dd8a20999b156c2ae8b5899971a0c39584470d35332644b89731075331e1898798998b1ecc52647f392da1fca40fc81f00e5330e0778344998302f41934c238182308a408c81100b132fe30c867a997b155c65dc0c10af132e6222869a8fe32f9434d47ef8fe21fba65bc4770b2932d606083269967111434d8be30ae932c6145828f0b9e17340a4814d099e13245ac48d792d6235a1e8c43109ee11a21e7c3d100c20f3a657c1d9069a0cda656c32906560d6c1d5841c995708e41414bef878e2fba654c4ff09f61aba653c36d06a1329659786e31682123c5794ca3837a)) (q (ReplayFast.packedGroup 6 0x58406087ef0296214c0d84e0b861a15642f181ed0fae1f4c1ef83dd1c060d8c704891d123623cc47f887b11c615e42ca86850d0e173c04f851b16e138262ac85e30cbe1984288881710ae06c40af81650b9e15e4479890a9c071f5c704891d1236223c4718e031ad138263eb83dd07be0c3432f86610a2206ac5a4841711b20eac5f78d6909c2222c45b88590b9a1a1434184d29c0f21245a44e0591b2134a701c3970b9d38066ff8b150c5a2c226ffc61f0c4a2c1a6fecc97164d37ee18983409bf3161c21785a49bef149429784c09beb1b945394df3937e2c9c5038a4714d2198432f81af035a37c62a1853d103d37be06c83c1066937b6077859a9bd706740e14de985d20bb40ef4de7847a1b4a6f2cab713f22b326dfc52f0a5610d26c3c03f007616926beca5513f2294a6b7c5b519ed2d763448b5c9967283455d4c6387b62a92506c9f9154928264fc8cef156928163a5871694031a0c34d49fd805635f24fcc3db0fad27d62a2804109551dc632385330c9602040d387710d8e1692324c02b00520cda323c6490106191a4f8c07f00f619324f6c1a7022127a65938a690b7a2bca4f2c45b0975278622884ba93bb1b94597404d812601324ecc9c11492019a4eaca5f01de2ab24e8c5870302160a4e5c10b06a525be00a896e93732c9c58885b314d126860318158931b00fc01e86d292ff29441bb8a8892e71b5c540496f81a225b619b8335057e082a4b5c4650b0525a637987aa92cf1eac0828d870b4a0504258858692cb07ac5c949638f3637924b0c6db1add257e3cd8cb292bb1b5c631401b9352006a4adc9a512b925664ce895a92af26544ac4955938a255a4a8c9b112a9251e4e08950924b26f44a349239342249248bc9911245243e4c48916921b26e44874909936a2432483c98d1211240e4cc890691d326b44814039930a23a2013c027007100be4c0802e916b007445a4087805636fa026c0270099012601380488097009c025404581160112021c08b008501160188044808700c402140138026021a008c011010d003e0078086803727c400d495d93da006a4adc9e5003525664ee801a92af283400d495593f2006a4a8ca090035251e502801a924b27a400d492393b2006a48bc9d10035243e500801a921b27f400d490993aa006a483c9e10035240e4fa801a91d3272c00d407d80fa006a03dc07b003500fe01f801a807b00f400d40398072006a017c02f003522d64bf801a80ff01fc00d403b8076006a02cc8b500b1001e45a800680e7245c03947fb922e1fea46fc91711bd205e4a388168ffb251c3fe47f9928e1fe246ec94711b91fde4b387f690bb259c42e483792ce20da407c967101d22064b688808d2725b434948e792da243a46cc96d11b121d64b6887490b725b442d482f92da20ba439c96b10e5217e4b5885e906725ac419487b92d221ea216c969085923964b7895691c725bc48448a592de229242cc97310b122de4b98906905322dc41442b3916e0aca0cac8b7032902a645b80a8915722dc4554845916e2112427c923109d206e491881a9173248c48648839246240a28fc9510a3d0b764a882dc83af25440eb47a192c61e82440c9610f4121fe4b287a08f33257c3cc487d92ba1e6243dc9590f3121664aa879890a3256c3cc4693924a1a4a28fc8e70a3d213e474851e9057239428f44f391c613ca216c8b908590b7644082dc9053220c16e482590fe0b72159c87d0565208e43d82b283af21640eb419590a206520b8c84f02e102a641580a8903720a40544073904a01ca40bc82300e5016640d8058902b205402c47fd902e0162003c7fd000d1fee3fd80068ff31fe400347f78fee001a6b2c79b1ac937963418b8e9adf1e746b74c418d023102659c6d919652dee0198b7a96e700d45b94c3d8d1230f26f1c38b0f59304637d8c109bc30e2c6dc4d7f86de35fa63bc6db18ed328e3f38ca299971e6c66540f9806603e20d8c08d036106ce04681b2818b008406242fd811e0bf20f8c02303e107ce01181f281ef00cc07b422b806a08aa114c035045108b601a822c88ff00dc23f4483806e120a240c0370901112e012844a88930094224444d804a11322a3c0910a8d011600f80448087007c0214ddf8df21eaa6dfc2b51b7d209e1be882697431f945d04b9d807e2e7264fc02d193d32760168c9c893700fc24d4497807e125a24cc03f0931119e0168466809b00e40264555813215522a9c0990aa5154604c855081b700a406d40dd8052037206fc02901bd0c1604b83048613025c18441c1812a07020e3c095038d012601c8048809700e40254b8b854a2e2a0e1c09503852dfe01f8b7e821f00ec087411180760442121c03d0485044e01d811288c700b423140e180520382183c097060d08460158210838b02540e24247807a091a124c03d0491091601e824488d300b42344465805a1192235c02d08d5083e015820e841700ac105420d80560832104c02b041137060148dc09adb13dc6b643d1805a0f426eec6fb0f55376e2a484ba9bb334cc3ea4dd787ae1f526eac42f0d9d25164a889449ba7011c0a24ba984262ea2447c969111d25064b78940903b20740394dd1895612b4210844c9b9f0b6c16c83409b9b0f8c6e5c62b0fad37260b683269033016448b88189b8f18b42af8594910b1a0457e47f38fe6) (q (ReplayFast.packedGroup 6 0x383e1b180e91c1e35a260bc6830abe316c4bb88ff0b2e038c7128683182e38ac7228cf71c6539163d88a669c7707b4186855f0ad238ec42c887d11ca35ac48c888b110622e44ba8597179238c60c88e1b006e0f743e9851b102e207441888571c86173c33081491c61390e18685e70bca20441d6832b1ad202741b180c49c7738ec1ed8e4195c638fe5e08ab89c771a0c7128bc11c730f6c719c7b1156938c61cb81b106c635a2712c7b115bd387637987a4975b00dc1ee87d30a362eb42404e1b81220234332415f96522a5c1868ad90f622c9434188e512ea2f044fc8aae8237046c1eb815e9c170ddc3d44e07946a004c007801111d1380e4908595093f127c32f4965889613ae00388c0893f10a428685790aea02ec24f84eb1c71057e700815f1c062cfc3eb897712ea25ec47988ff12422c9c58e8b2f1622157c2ca85971606238c5d385e30af217342ba865f0cc2059404e842709ca1114048803712ca390c5368d77861a23920afce01158a2afc4cb89df158e2a2c5618ac10bc616ac3eb815f0ab225dc5ec88e311fe35dc6c18ce70b9e173424e843f018602ec70e4e039c02380c57e8af915ee2a4458287d70abe0c344bb8e3f10f5380e7008e03161629e45838a9316121f5c0f685590bc625d456a8e1b0b7238ca701c5571c062c5c54a8b1f0fae0c344bb8e1910f5380e2ab8e03136627ec5908a990bc616ac18687d712ee25d44bd88f311fe21ec47189210aea339c2ca84290b9a197c272849f017638ea701ce310aae380c5368a97131e275c50b87d70bc625dc4ba897b11e623fc47189210aea339c2ca85970b9a19842228447087e059404e89649c071f5c186855712ee25d447988ff10f6238c5d385951c0e178c2e685131c05381e7128b288237382c700811b158a2afc4cb89df143e2b1c5458ac31582178c2ac85ab02be2f644718d770aea339c2e785cd093a10fc06180bb1c3a220c637897b12321f5c3e986610312145c16d8e07029d38762ca85971c86062c472814f061e1fdc425415f957e2b142d58ac30ab2178c50f89df11fa246c4ba85950b2e197c33087d70fa614340c382db0ffe205c464884d02be173c48588f30e9e38720afc1870146057c0a74e1d957e2b0c2ac8ac50bc635dc2ba849d087e12021cdcbc115a9046e700811b152229b454b8a99131e275c50b8a951526178c2ac85ab1c822f6447185750b9e17342228447087e052c0a4814d12ca1654441897b0fae1f4c1ee839b0a2e2d2447286870fe5259649485131c86239418c87f71c3a236c40a86db09a61cb44b24e438d021a1c70e4e4195222a5c54985ab0ab223f44ba859713f21a5e0718a89182e2a3208dc30d1c02046c57e8afb15ee2c1456986970b6638ac52d469795f2157c34b88e51c7f1a0c71ec7b1160138de2898e1d09a61b9c22184e90d3d1a5e57c855f11fa25d42cb89f901c6305c554411b861a380434b89b314fe27ec51d8b2116162c5c2f1855f0b56046c5ec88e311ca15d467385cf0b9a109406080bb0296139471b859518fa38ee2898e39889622ec46187ef0d1a120271bc88318de25ec48c87d707ba382263ec5950b2e144c24f865f12322f3c3eb89f910730f7441c4bbf906e208208dc5ab0abe178c51d89fb10d223f448d89750b2e19843eb89f901c606ac0c383dd15622b6c704837108360d8c08d87a706ae0bcc36a88dd8426099234bc30d1c022efc2ac88dd14fa284c4c589d314f2178c2d58e3717b223942ba8681088a1a5c5408a751c2a1bcc63e4e3794fa29e42d5855911fa38d64ba859713f2038c5378c1714e5237646e8e31161216e456a8e339c562972718c5af0b5638be5308e2d95b238ae1c487a89c531a04713c9f9135323944ba48dd8ab238044d488dd16522b6471288fd12ea165c4fc80e3182e2aba712c30d11ca388e3418bc58f622c9246ec559061a178c46e88fd123616542cb865f0cc214345e481871c460d741b18bc50b9e242c4798e0310f52f160c38149029a06c45e280f69c470244286803703da156471186850d0e380c47788f9116e22542e785cd1ad205240a684e31c1d380e34386850d0200dc2ba8ce7088a02ec7014e23812207b42ac830d10f621f43cc890b100e22542e785cd19ce35a40a484e301820eb4710c1b11c3f1ff442b48dd8bc615641868bd911c623945d3857519ce173c2e686810d0a1a1c3418445088e030c06080bb029638742ca8c6f1232197c330850b0362134c46e88569c3b00dc2898e038902001c46449a983da15644d48b13146228bc4f78b090bc62b5470d891b12ea27e43eb8aab07be0f741b88e0906c6380a70dc9ef145e269c1868bd911ca38542ba868106b611145868ae70de61e9a5dfce01162a29ec58388f1177d38663418e178f622c6a5dfcad70aae07b42d58a3313e626ac70a886911fa246c4ba859713f21f4c0718aad06e21e9c1ab86d50426097c179841b03562efa70ac30d17b2311447283291ad21a1434380c301760eb43f788111c2717b422385749c23134c706c7f711b5382e59f8e01160626fc5938a85140e2cbc58e8acd167a2c4454f85e30ab20c34705897712ea25ec479887b11c624847068ce69c172b34570830d0bc607b45238a07149227044df8de51c160d6c1b78a6901820ca45ef8ce69c1f0eb45ac4e0d8d0a1a1c2e78661013e) (ReplayFast.packedGroup 6 0x39c637686f9166e39a66a38af4946b38041c98a3514da2a5c54a8a931cd216c42d98a8f14a21be470e87af15360d6c1c4837712fe087c6598c631cdf345c6fd4e698abe39a45464e6d8dda1be454d8477151d39a63d88a9d1cd20cb454489f912ee23fc67b8e2b14a139a636a86ed0df22a6c547874d0d12394e23b8d58946b38041868a35162a2c242af87b1164a399c722cbb7164528d67008a351c8a29e472989771a1e1ec45878e690f4939ae1ed8b669cd31b5437686f9161a2b9c5ae85bd043e38ec5554e458b6216cc7228ae91c971be43d24e45861a157c722830d1c76392c4bb889b14e62b446318aa51c3a0d741a0821f15b939167228e670f4a398637686f915dd391672f8e450df2396e1c487ae946b380451a8a79160e394c4bb897912f6248456a894f1a1e233c44d830d0ad21ec45878e610ace159472d830d1cd20cb455583db06ba2d9a734c75913de269c34a86d50df22d7457382190a8a001c32f87891182179412a8dd09cc3399c72dcbb7161928d61868e5b15ae1ec458d8cef12ee226c47f8d0f1cd21e4c51a8b190dda1e9c715835b06e22ab44ea8c3d87b60d0a51aca7b0eb239ac51a8c3d043e0cb45564a35946a11b423b8e6115d139ae36a86f90d7a11dc5744e699cce165c58c86ed0f4e38ac1b889d49cb70c342af8e5b14e61ec45418e6715021bb43d38e2b06e2293c5378db79b6e27e2733c6890eb239964728e5d92ea1f4a72dce5d176e396a731c531092d396e72d868915ba1a24520855f0ad233bc3a6897712ea25e44bd888f11fe238c4a789210b2a165c2368e651cc62bbc730c45f1cc1398e34489b713fe28fc348868f0abe1ba47314e658d1226dc4ff8a3f0d221a3c2af86d50df22bbc731c54508e61e04416870f029a175272ec55f1cba25dc4bc897b11fe253c49085950b2e386c01b846d1792398c374854508e611dc67086651c86179c2f28187181e1d243c482f905f6207a731ce6315a22b7c22f86f90e661aba731ce5f1776117c37c8e618f5e12fc1c480489cbf1ec45784e5d8fa61d3c5db8e429cb7157c1868d6b11ca11b44ba87d30e92303c72cccef0e9e390e3d88b329c63046459e8e31153d20b600387ef119220b42408ce10bce179472181e9102138c67188b109ca71ec46778b0e9c632a147008e311c522c9c58e8a4913821e4c1cd86890d1e1a4459a8e53137216c4579845f0dde1acc357873d058227646c88e5781aa162a729cb35073625ec4908979129e25dc47f889b061a16542cb80e31cae1d34729846d166a1b3c1098e5919c62adc1ae83409cb311b459a86cf0d960bb41cd87b1148e281c4df876f0a1214b472a894701361fcc3f788c509021ba42a28ce10f02179c2f287291021394e4bd892112f2253c36a86ef15e615143328789030e0be47294e5788da0e6c3d88a47140e26fc1eb83df07b60f7455b8d990e9a394c36786cb04821dbc284852d10421fdc04d89471cab116421a4e53948e281c4df897b124225e44a786d50dde2bcc670854508e6179c2f2878116921ca45af41199c0204645988a7f16422a645858b17061a157c597811b12ee25e447f887b129e2b6c51d89fb13661ec459686890d1e1a445958e2b14c616cc67b85950b2e2ac407480ed06e21fdc4b487a715da1b5423988210e9a151460bc2f90f11046e3d88cef165904661c9811b02322cf45888a9f1c02305c718ce31163939461ef83dd103d38c6186855f11ca25d4714ccef0735057e186855f11ca25d43eb887d1172220c42c888b1232057c6b54c178d060e6e3d88b3882bf38c42cb41198ad238040af8b1314f2269c51789ef160e2a4c58481ed061a1ec4587868319de25dc4bd888f113621ec49085670aca0e6c55583db06ba0d041a18d690652085c1d783ad0fee1fbc40a882d0bca031408b81190cc1057e2b4815f135627cc53d8a95163e07b418687b116361a0c6778977111e226c43d85610ac6305c55683db06ba0d041a18d690652085c07783af018a1fe44184c1797822b5a0afc55f02be305c5948aa10b6216cc1868af51c76387455c8e29166d305e2af8c17152e16c42d98a8f14a2387454d86811c162a2472583131351305e2af8e0f0b6216cc1868e3b1c9625dc43d8681182e2b7470e8ad09c970e4c6598e2b1af938ee3d4837106ee295a707c30d0f622c943418e0d91ca1a5e4ba8cee82bf157c0af869707ae38ec5508a0b1496270c543830d03da316c5718977111e23fc43d85970d0a1a1c70685e70bca383c7158a6a9c770f5c2af8e3b18b6392c4bb887b1c9b0c4c723ca8917822a3271dc3d70abe0c347238e3b03da1a1c34283d70abe0e4c62d897712f6383444788ff1242179c2f285950b2e386c01b8bc91c1e305c1f78e0b14ad305e3418e2b1c891a5e2af8c171542392c7268c5b12ee23fc43d859706261a5a727c371151939361ed8a89151a0dc43d88a9d19de25dc47f859701c60d4a725c6831c931ec454e4e35829a2d6260bc55f061a305c5438e3b10fa23944418e349c771a0c71bc7b11505305e186855f03da38ec60b8c5b12ee21ec706c6830d0e1a14340855f12ee25d449588ff11c616542cb85cf0b9a00dc5e4814d1c1a38da60bc30d0abe305c723c8e512ea1f5a60bc5e50bce07b42af86850d0e305c5058a4b1386316c4bb8ae31c56223c47f8a6b0b2e)))) (q (q (ReplayFast.packedGroup 6 0x200459887b11659200672186e51001390e30f8e399c2e2c7a400c1ed061a3b0c71c8b3d15c62cdc70e87a91c560dc457a835b14d62ae42a285bd008227e4400865f12ee17844478b6d0b0938e61cd8e4303da0c342c687a51c3a1ea472f85451d8a23344ba87d70fa60f7c1ee8e390eaa0dc471d8a2313c616f40208821095612b44638ec78842120a762c35b188a0ca405985850b0e18342328019085e37e42d081a70ee2192c3698085069a090a761ce751d86390459e4ec387361a040f6830d0f520d6c63e89750fae38e41b88e249d83046c71b8a868237127c08c811b14fe29ec76086d50f4a2a12760c61f150a1ea47608a811c3a29d4688c7250a8a3442760c35b0d060c343ac87d312ee226c68786bd08da16940718c3d14de0dc4539411b893e046408d8b1f1662187c75dcebb0daa1e9459e411b861a046c30c861f162e2c7434181ed0f4a16843d486d508da0d6c63e89331296336c58c8b4f15d21c9475fc5450e9a1e0208dc11b0daa1e944ee411b82363aee0f68bb89a4728fc4ff881e82372cbc08d87a50f5225dc4bc897b111e226c4a789211a462bb43798b2b1cea2ac41b88ada9a471ea41ad830d0a8a1d343c48adb06e238ac5588a6307b637ec2de8343049a199408b832898fb24a462286a11a460ca224fcc7d093e2c9a75cc1050b45127e24f8c7d19293ad6347856511c9075e49b830d0d1223942b3856513fa1afc3ae88210fee0a3c0f181d693fb087410c8b70893f31f45938c7d02322cf454f89fd1d6a127c4bb897512f6343c4528921150a2c7473a8ab7148e281c52489c1137e0c341cd87590d12399c75d8af30dc23ae435e89e91d7b11b45a34ebb88be160c6c8873f0d5d3ae62b285670d121d6418686e116ba1af410e821908ea1fdc75387ef10420f7c1d183af075a204475bc5e51d5d127e35c849e9d6b27f471489771a1e1b545428e7507362adc3ac86890d7a11b475a845f0b4a27442c3810b020a036a75ac6b90e093abe29f865e93fb3abc4fe8b351c5225e44bd894f12423acc6bc804d13d229245428af315c20e6c3a686e90a8a1e0439186af0d6211642308bef0f9e17846c885810cc607f40d5894701fe04f24feceaf1c5225e44bd894f12422cd44fe8eb3969e2ef462b85331d57069c32549fd93fa29245428af315c20e6c3a686e90a8a1e0432f87230bc23aac3574eb18d661abc16082089d5f3abc1cd86d5061a38a44bb897912f6223c44d894f12422cd4377804d13d22a145798ae10a8a1d343c48eb106b60d7455b81050b4616940a1852f033a192a758c2f3149235e451a85e10c1a198c5f781ab083a10641b783d7156e0d0c1a080e3049a2db409e4eaf873635e436a8b350dde33bc4bc897b129e24845248af315c215143a6865f0f0217843918ead8b063aae3e7846117dd3aa6082835298fb04643d287a90dda31f458f8b2915422a1c59b861f1d4339d474fcab91d3b0dc45714c7d8f4a1bb436a87a918fa18642d0846d1d3e187c59187b10e9e2c9434486bd126e25e45a88e9c9d3f2c643a787b116361a2435e893712f22d44556837115ad31f63d286ed0daa1ea463e8a6d1536127c4bb8d0f151a1ec41b88a9d1512340610f8b5c98fb1e9437687a91d3e31f43d487a50df23a846804ea78ace15940a58b709d431ea47508e751d3216f471d8ea594a63a8e1c48aa49d4329cc53a8e2b0b7a293a74bc035061a3a4410c824d0fee35a41d788149a031bb473085bd14ca0e2456e4c7d861a1e9437c86ed0f5235e424f897712ea25ec44788e3124231f42f08d011b220a8c3d88e9f0cbe3a5c2a28ae89d3f29f45918e751d3b2abc1b88ad89d2f0d6c186888f1d22343c44d86f90daa163470d865f1cb23a4c3c985651d2a1d645ae86bd08da16940718e9706863a6e2a28e9995a20dc45534e978a1a00d41ef83dd0ffe23242a2847e9d2b15145784e9390f617342e78e670d16138c285814909a6235c4084e918042008c1944e598a8a398263ec7a906b61e9451ac5850b0602cc353832707561f3a24fce590fa5046670081190d2a28d424f8b05163e2ca45508a0b13862c4c2f185ab061a380c4fc8ab915c62cf463e832c9c0716ac2ab897712f623cc47f8e0310f538c64fc8ab9065a2b8a24fce31162238c454f8e011c622cfc24f4e8f900a15d2746c9210cbd127e58e8b27061a1a5424f8e289d17399c1cd449f8abe25dc4bd88f311fe21ec49085950b2e00dc5e48b030bc6127a744c7b11d0f1d3459c4e8599de2c02718ce011c622bdc5838b090bc61e9437686f9161a2b9c741c74f18aa33ea718ce011c621e92740cc631bf539fe4fc8aaf065a2b6273ec57b065210dc0f086b29cdb0e2456b4e318df239ec7188a91152e2a547368a8f0aae178c2ca8d3719c139ee73d8afb0b5a2baa73dc5ab0b622b92718c6f90dda38c457c8ae91632155c6a34e7997661f4a718c6f90dda157c63e8b231a8e2baa63ec55f061a1be434a8c7d1cf216542cb8bc91c6139e6441897b1cef1d3c3e94e718bc615e2718c55f006e11dc57285e30e9e1f4c4bb897b11e621ec490849e98fb157c3768aff1cc228fc4ff85e319f6247448d88f311fe238c2bc85750b9e173406080bb029631f251ac1191c0238c451a8b1f16522c4c2af8e710b62392c57a4e719ce21e9273ac9f907b60d74739c21f1cdd) (q (ReplayFast.packedGroup 6 0x10f62ad843d0ae93b7605183a2977f0d0c6e78bbf01f13b6e2ba8ed9886e1ad2288c5110cbd34ae50e8a111a5628c276bce2b14cd3b0e222869e9d771d3c56e4ea18e9e3b3274fc74d165939fe3a68ade9cdb0e241b88a529c9b11142bb49899c562622722ce2b14c539061d681e91ad138c63c1878105f237c2717c55b0d1e21ea716c94f11e9388e2ab85969c2f0c341d780c3064d046e08c811b1c2b1ecc59e4e11833a1062707c013001e00f2274c71909d21c72644cc8904c535f6424887505260e9404f8150999b01042564bd38e5e150c3c049f38362198a2e1c1ed0d3d046e08c87b3160a2a1c2e1811b0c3218ac314862516261e942d187a901c627cc5e98b310dda2cdc3a78b511d3d2f4e36a87a90b86270c5258a0b061a07b45718e2b06e229ac55c83db16a20d0c44c8c4518fa0ca43428687016a1fcc3ab8b4893e70c344bb889b15c60dc461e8ab882372a1c08d89f31661170e1ae85c2971b1f4c71886ed13ef1d3c59b49f38f4a1ea43768ea1166d170e1b18e3b1571046e543811b1609127e02c89130be5046e57181ed061a1e9475d8e2b0f521b547618a6b06b60dc459b8ab91c3a27e41ed8af512ee25ec2de8545111e226c4908665171a0ca208cc11b02322a8454f8a971522170c5488a97152a178c30f849f153227cc54b8a950c3e33bc72449f392f624843d286f919f62a3a2e1c5b90f5229442b5c3891519127e726861f13ae263c24f89f91c8d127e2f1855912ee25d44bd88f310f6238c49085750d0a1a1c34185cf0b9a197c223814d0a16384208cc119164e046c08c8afb162a156453e8b29061a23c424f856b164238b453080c1199a170c44588590f622c943448e448b87156418687b115b22c942e1857911de2f3c42c868916461bb41968aaf0ec31d345a845c3861a0c9c1d786310c5e17a42e18a37135e27dc186832903d22d7c3d88b49164a0f741468761074e1f54455897c8ad729f4186856b1116388c42c456b83da23c41868329018238ba24fcb2914fa0c3424f8b2113e629840608bd312ee223c2b58ccd8b761e9437c8aea97a739fc3e986ed0e9e2c8a2b5c32903c215aa4f9c7a50f521bb41bb8b231cea2aba2b5c7b1164a399c5918cef0dda25dc35988f3086e15ea24fce0f1651046608d81190ad6127a400c5ef0bda2d7a2b7c3290f2615bc350456b8ad62c1458f8b3d0c3e20044fc8e409003187c2f185591386282c186897712ea25ec479887b11c6248465d85cd0b9e05240a6814b09c63b4a2b5c8011afa187c57c8b1d0ad62c5c56b87a50f521bb41b88b19155a26ae3a78b5088971094225465383c607a4666456d91a221022b5c61f061a07b42b5856d1c7a2f4a2b6c56b0c3e194c32b8bd303da28cc4f989ab061a0d8c0608e15065220f44458c9910b22ba43408e1d163115ae30f8619061a15ac2b68bd394be39b43d4456d83da16e41b180c1065222444498937100e15dc2228ae91c3a168458c846d12b915ae3c981ed0ada15ac3d287a90daa0d6c5e94de597a20ca26becd7d19de385a6bec7d707ae0e4c6be8b031bca2b847428a691c6f04141b783529afb1f5c18683931c6e15642f18d7d1da63a162f18559061a0d8c0608cbb11de23e445b88950b9e0e5c1934d7d83da35f271ec36317c135f63d4835b17c238ec6be838919652f860608be1197538de71e87091d0920064ba88e312ee0c344008b03137e281c5238b1d0ab2178c30f887b0b9e17340a48e19829a052c1cd82f5885625d4471897d19621a4426484cd0e1e1fcc3f7881116920eb40f482f50565138e21586830d0e1fcc003885511c206c433184e30a16134a400c30d1002187c315862915f2386458b87a51c2e28cc4f989ab12ee343c4ba86d50dda1be458c8ae90d12336c5ae88e508e215744fe480190022be470c8b171c6e385a76ac55b0aba1fba757c5ed1d5d38de4bd892112ee233c18687a50f521b5437686f91cda2c645748a5f1cce15142db8cfb008215ac2564e19861a38640f6897712ea2394447892b0f4a1ea436a835b0d4215bc194480192ee23cc4008e371c7a15642f18cbb1da71e943d48e3b1da20e245318a530dda39d45324ed19d9a39d45524e3792ee23cc71b4ecf96aa06c271bc30d0f4a1ea471b85590bc6399c65d8ecd0712298c3768a649d9b2b6c3768adc9c6f2bf456986ed06e22bfc73a8aa89003200447881ed061a38dc340879312ee223c18683291d2225d43d48e3d01823b341c48a0f14ca273c70a8e1d0b6e2962766c6810f26288c4f18add1c2a3874765c5b715a13b262a285bd0cbd38de4ba88e50ab238f2400c1ed1001127e5438a7b0c3e29dc2f18559093e38da65dc5b91975127e4e9898b14260c34677897712ea21ec45288e31d6a1a4465885cf0b9a05240a6814b099213343fb881510420eb41ee83a08237046424f811b16522c8454b8b270f521e945e286d506b60c3453e81ed0d0631f444c897515b20dc455789f907b60d0c762c6190ebf038c2d1411b893e046408d8a9915422a547248a6d0ebe2a7a760ceb511ca390e2b387f68ebf187c50b89d7131e1ea4677835b12ee25d44bc889b100207945468e2b06e22944544831307b60d0c6fd8eb501c603ac073821f04361fdc2d28a9b104211b424784cd0ebe147c2a28a8e90031e9436a8bb88237127c08c811b1d82) (ReplayFast.packedGroup 6 0x52c2718b2f0dde117c63d400192ea0c342af88e50d72291c5038a49138226fc4bd8921114a25dc47f85970b2a10a467e835d1aba341c57985451d6e3cfc2398665030e06c442988551066207407b83dd00023b726aec97b124225d447185e11e2217846c882a30429341e7828b2f0f6207b45dc8b3899fb25dc47f855f0b2a165c4bd8921111e390468382150bca2d7c42a88c5105a12042a28f1f0cc920b64bd892112ee23fc0378efa842b198432f81870362150c70f415f8daa1ba44ee8af308be1acc35782c10f961cf472b89d8824b2c7452389bf150a25ec490897511c625dc447886b12560c3408c811506c639040af8b350dbe08544f48cfd0bc21f2c4168329016a0494091826304ce198c74985430aca3a5a416c1e103da2cbc22f86b4842b0c344bb888f06c63304720874f0dbe045452389bf12f624844ba88e31a1e24ac45f8af319fa17846f9865f043a369c749415f950a25dc44783631c82292408a804919822c7452389bf0ad2226c18686b902be085441689e9117e2bca416cbbd105a30f60718c3d156d22fe1b1856912f624844bb88cf111e01042a28eb7199a197c40a84370bc222fc2c48dd11a9f02cc6ae482d977a123c5a781a70216192c292853313c233944a3421592ee223c1b18e41198204545238a07137e25ec49088ff10d625d41868b111372157c2cb88e50b2a03a407684291a9e01c417c882d03c6085412f4d4f86c604545238a07137e25ec4908977111e37cc6f885e50cca204408b8d4f0fdd057e35c8363022a2c745238a07137e15a44bd892112ee23fc4478975061a1b5437489dd15e6117c75986af0d662c444dc873303c2157c59c815f0652165c2ca8eb50d2202d408b8d8d105933f62c18f05086e33f45974f418b623cfe2a28ce102d2199224fc4f1093d341e4bd892112ee223c18683af1b92341c1934f278a821c9c3c04f118292173a5d6c5cf09ce1752417cf2f1c522cf2001c7d707be0f743e98755102e215c0d8855f1e4623644178cef13f20c347938bad00ae0eb40f4832b018a000c0a68f1109a623f447185d49e4f157c1ef83dd102e215c7918f2716be247448d85e511fe238c2e78597029a20e279ec041095127ce6f889f29e7707b43408c7c9e7306c440b88569e6f3334276865e9e6b09043694f3384760d42798c175015a036a29fcb5f036214fc3324f2f9bfa2cf2796c1ed16613b1e02084ab1d8e12b26e4c30d1b9120de75c8ad48d2720dc00086929e571bbc62b4f298bc62c72704c5591c12247448d88f310f6238c2ba85cd084a13942694dc9875e3722793c1b11be219925d6c7d30e9e1f5c1ef888b112631bc42c89210b2a1994214854517593c964008b48977f199c48e88f311363bbc5df4d4f83c60ca2660c30d075e3302149c87510920c340f681e305261d7c6a783a711de054442c80030d2510f61868bd9188a3bbc720832903c610f260bc757182d3c8e1ef83dd169114e629c847309553c861898c3c9433286400780130022245a78fc18703613c7634887ee938f134c4708059138e001a78dc51708562dc2051c18b0146054278cc6810db61a820b1c163074531e60f48e41055a31e41334f178022241a6b8c6450c860fac6b84f158022251a678cbc91d2233c44c94f13914a0e8a788c09d0ac6165a787c1e906553c3642a8b4903623c2e29c86649e13117c35b4f079126210c0944f0588be160a781cd691c823c060f18b589dff158c05185969dfb11642c14efb8362363277cc0c306553bbe2ae80bb0af131c649b88508a2318cc6388870887b046c31485108237207421e8b488233046408d8eeb8f662a82773c683153938f63a78a9a971b1d3454e443d902210f43f947438d0e1a143f9465d8c4a388a08dc11902361ecc59442d58e9a2c9208dc11902363b9c5438eeb14d62b8c59e80c106c6270c5258a0b061a1d0c193888b1126228c5e788070cba07b40f181e916622e3431586291a9e2d241ee83a105aa1f526a7c80119761d7e2ad855d0fe51976060830d06c616fc59e8743064e224c421888b179e228c2dc8a4b141619741d183a118b61f5c3ea818f05aa2c4c30c8629169221246a7875f024d353e0c781af0cae05442ae8e3c8cbb0f6c71f42d99126210c403889111a22dac06085b90082111416c8c990cba12b23a1c0c106c616e41d5874303da2cc46a78eef157207b45988ef79de61e9277acc0f09262e1a779c6ed166e1d3c737c21f1cde1f52777c371065a1b5437c86ed15ea2cdc2a2874f0faa25dc4bc883f129e326477787889a9f0f5c1ed8ab906e20cb420a84170daa1be437682f303562bd459b8c990a8a1d3c6a788408e870d8c060830d0652224c421880711162f3c5a9889110da0eb41d783ab0b72270c5258a0b0e861f5c3ea862b0c522f0455c83430682373c0738ef1842e20745a488210fee2044400843c9ddf06ac179841c8e870f5c1ed8ab906e20cb420a84170daa0bcc0d5825f0e86049a41cc3df10713bae7758ae29ddb222c6228bcf18b61f5c58986190b463ba40828ab89dd738ac59e4ee9913225d41a18ec50fad3b9e3d981189dcb2164493869c9dc704145de4edd861a2d7c3f983ad1db93b8611f84951c1d20de3ff8821119220dc07b80bb090211142bd4edf8116023c13342d9888a1b9c2ba879317290b3e16782d904bd))) (q (ReplayFast.packedGroup 6 0x6ac08286650b622b5212bc11904ae000202bc11900021f9408a8257144a01245aa8ad70c3e288c1b18977111e3904660830d1d22015c56887f58b7a1ba445f405792ea0d8c18680570daa1bcc37c8bcd15b9015e4bc894f12ee24ac3fa80570e462ee25e6cf3b15b5015e3c08537098610dc22f805697732b5c30f8c6515b607b45dc8e2496ab1f944f9c74d1c4921263328eb7106f06b440f47f58dca2b6c22f84c30d5e12fc27f849f8a46154a144c61f15ad095e3f28ad70c3e20b20b1c46d03da322202ac001061a01543d9828912ee25d44bc897b1256223c44d88cf1a1e253c4908ae3109229ac1c4816315720d741a1834101c6087c59b89690f56013477981411a9e2cc20b1c8a51386292c2df8569061a300c0b2883702461fd412b8563009a2bd42a289f30f02127c1d781628ac7270c5058569093a25a46ef8b3716621a046ab8bd318c22394350842104a608642248789117614f446187ef0ac611fa41bc1651806270c52585bf0ad20c3472088370246013457a854513e61e046e4849e93e715146708663162606ac68548499496282c2df8569061a0d8c09189f315720d0c1a080e301de03ac10f8b13166e168c5de861915ea3b24374884893e70dc429fcc0306c61eac29f85e1106e2bd42de80410a8a3b2425586190c4a11b4473c5a1162520de4b48ddf166e3cec598453f86c616142c180b3086e0ca40f68b310df22bd42de854519990a263ea81238e9a093a02bc5c315b50156000811907ae0f7c1ed83dd051225dc4bc897b1256223c4a7892102460d6c1b187b3157229ac601805500ae059630c8625106d015e12b835b061a015c1d7832b016605b40b285870cc610dc2a28af512d2377c59b8bcd1661095e1ad825703da30f43c4405786b61fd44e18a4b14160c3402b853e8feb0bec3c487830a8a1cc457a87ed9bbe2cc229fc36314d62b8c4e18a4b14160d6c6f889f30f12198c42a82f304ae06ac5af841317a60eac598832b1bbe02cc026814480af16fc2b485e10fea161405987ec80ab0f6c55c8a6b1386292c50583d70b7e15a43e887550e9e14fc7918b3700aa015c4738ea912d217cc5898ce115e91fb618683ad1e1d048e08c8001051225ec4908979129e25d44528977119e223c1ed83d70f662b8c55c815f1806048c30c86250fa22c4c3f68eb914d5048e5718a4b141639041868e9107ba0f7c1eb85bf0ad2048c29f884916aa0ebc1938d6902ca07b43318c3d966215144174b559c820c347488df113e638c43c4866310aa0bcc0d58b5f08261c9c1d583271ad2078c6be48499c820c347488dc90feb127c718453f94d60f6c55c8a4b14160f741ef83d70eaa1d3c791881d166e214c754896916262bd42d88f3f0a7d048e5718a4b141639041868e9107ba0f7c1eb8569198237c43fa87891c620bcc24f865f0cc606ac091841307560c9a417cddf15e91fd65258a0b07ba0f7c6f887550e9e3c8c59b8b5f12d22bd42de86e91e6d0a261ed87f50512186431287d1105e1f9455c8a6b106f3ae4589482f94ae20dc6cd482d99de38923fac3db07ae045414486190c4a1f443f68ae31b362b542fe85a30b42042c26e47ed822a1f940af8ab91626168c2d087ab021611b436a84dd0bf617fc06d8587085e12bc2328af50dda16f4020854509560d4459b88cb04262e5c36144dd8b0a160c79880db085e177c03187b70a521372144c2890a3f1ecc57142898fca33bc127c7b71675057e1b880a38fca2ae2000cb27105e00045428b3d105a0d6c1ae8363156e325c5818a47140e26fc5428979129e25d4471830d01462cd436f874f0f662c742ac85e311ca399c2e685cf02be1a34345814d00ae0bec003878911c214f426940a39606291c50389bf150a25d4471830d01462c742ac85e311ca132c3f640a38d7229a457085bf049e2cfc5888b0312ee23cc05185ef0186339a127ca490a3e35c475440a394d22c0c5238a07137e2a144bd892112ea22944bb88ff111e0c3458885570b2a388c472842901c62d541278849014630f41d681e9074a0cac14487f4987b200410a4b55893a15140268c3f0cc920b6000882f1606291c50389bf167a2a144ba88e312ee223c1868e171c2a325458e85590bc623943f6c5cd1c32173a28fc10506de29244e08ea90b5235fc1aa83eb1dc1046e314862b111e385c720889b11e60c341ed8341042e086c5a488011dde046a127c855118a20b424041258aee15ec2f6865280033cbc4178e15150a2cf458e812500022cd473a8ab7061a29a459e89771a1e1b7c3a78e8b0f26157c35e8ebd1621057e4bd892112ea238c4bb88e50996173c749868d0d1605340a58ecf0cc500060928a69150a25e44a78977119e226c447830d02321fb40af800116222d5428f804d15e615144198ab707b60d041a180e30b461694236852f0c96067409e80b3065207840f6824d049e2cbc3c584a70e463b62419c36f020a20cc7544b55950a0d6c1ae8ab7020a3b8c754804d106710140a1451f977a3b8c61e400194d2057c58e8a07137e25ec490897511c60c342af88e5000216c457984cb1a0e17842e788330b99132e2f38f108857157c4bd892112ea238c4bb889b12f20f6c1a083430436163c07980f51be2132c2f285cd13e610ac5aa44cb96be20445a487ef0eaa132c28f4c7b96721a0c5974833829a) (q (ReplayFast.packedGroup 6 0xd8c45f8b03018216bc65e85571c460ca42bd88e501d2078c21284ed16b122fe302839b0f662c742af88e50d063c145974833823220cc5704637902e2d2448a86370ab22d7c22085e90ae922f63028f04907303042bd48338fce2cf2418c5b108ee200635e87930b291fd62de8ec68caf1d5c17c86568ac70bec3c541198002046455085630fdb1f9454646938c3e199e3d98a948caf35443ea46538dda1ac22b1c001153d158634682190d7d14fe3a68e4889c710c427b846489bb1bbc632405580aa128a225c1e11db110f634787f6885717f42c242f58bfa3c12149c94111c617543c9871c80030464000800316521f9456c41658d621ad437c846282bf0d8c65a412591e622f43af887b089615f2091c76308ea3534438411b8ac21652083c5a30b0a02ac26e409d812237c202acc6f1195000e000811900062a1c3f28a728007000408c800305ea2c1402a87ea80af0ddc3d540559386282c1868055163e187c2ac85e3013a25dc4ba897b00ae21ec471892114d6132c2e685cf19f60e240a6814b15ea138c3f6409d8bc6187c5258a0b061a1f5c4fc87d319de0f5c1ef83dd1d0a2ae40af87490eaa1d3c3ff8b3711c2041c04e8e0880ab270c5258a0b00aa25dc479883f111e233c68781230c321894589812515ea16dc2a286e9052629ac0b28ab906ba046a149c5b7061a0d8c0608cc1199a326419484410cae194c65d41258b4211b42478b370dbe1d3c4ae86c31662087c0af8dde824725ec4908979129e25d44bb88ff1136270c5258a0b061a015c5358389024604940268af50b6e15143748cfb1d5e1e2433285ef05f20bec0d58b5f1e1a0f7c0c38e231626050c0828293157104961c4830d024a10a459b8e751572377c5988d570d0211b44728557168e2c4a214c38912d1049668783d707b62ae44b48b370852049458944299bbe0414598835704263182092c55710f61a043f640c58aae165202bc979129e25dc44788f31386292c505830d06c603042dc8cc1065207840f68125166210dc35a86b30e461b5437c86ed15ea2cdc2a2874f0f0101562df89c31496282c18680550c3218ac31486251626015c5358165157216841ed835d16a23bb43ab874f1c82385c5a48b371be2200479c848f177e02762db8af480af189458986290c56270c5258a0b0b72015c3ea87490eae1d343a78b490ffe2cdc464816315ea151437480c5119a3114452809c818b010406241638de6315a02bc5b901820d8c3128b130c5218ac30c89c31496282c18683db07ba1f44791815f02c62bd42a286e900ad058e6ef8b310b4207b4236848f06522cdc448893712b901564e18a4b14160c343eb89f90fa633bc1eb83df07ba2ae40af87490eaa1d3c5a48817166e215c0838af50b6e01545358ea91626155c0b1891d11e623fc43d8e230b2a20e42148692820f29344e286f30d961b34244848d047e09044aa8e0f020e0d4a17ac7e50f660c345698ad71336288c4f1861f0ab2178c215897712ea21ec47184cb0b9a173c0a6814b05ea3892215c5e30c3e278c511830d07261f5c3e98cb319de0f7c1ee8e850eaa1d3c5a48a5715ba23641bb89691d963822149c35d0685095e462847e82c715143328f3f0361031666684ab0872120a04ec0c106c60c3470b8e4105260ca202bc09d0dd215142dc80c106c624744a6878905f6200433381af087a2d7c466805680ab1ba42a280410b720d8c3e987551e46015404ec88f119e094c02bc441199901563748545123a253467d880105f631e43c5400380aa015c571805500ae2c7c30f80010ad204640628a6b0712000c4bb897b111e226c47f892102c6013457a854504ae2c4c41987ab15720f6c1ae8ef31e5a027212bc55f0b62165c33280e3187d027653589c314960c347208329013a02cc1a1814502822ae40d581050cca16c45894163800625e44a789771a1e24ac4ba800100aa015c08c8b1f018a29ac1c4861f061a058c4b48b370dbe377c59881ed0d021d3c2b18c7c82c72c7c1eb83db15723aa44b48ddf16262cdc5aa8b308007000402a805702322c7c0628a6b0712187c4e18a4b141615a44fc87d70fa62ae41eb874f1d522cdc58989690abe2bd42d8800309963cfc45b8918818b187c4e18a4b061a0d8c062897712ea25ec4478921198239040b187f515e9058e44d8363061a058c1ed83431cea038c0778b37177a2c4a0b1c8cf111e057c29f40c586c6187c4e18a4b141615a44fc87d70fa6057c1ef83dd0e921d543a78c030ffe3c8c59b88c112d22bd42de80410a8a0314129889110da234425581631ba1094e1b18cc11c822d7a062c0410b7a3adc48e88cf199a12ac221846d181e2cc202bc0010232015c12b85690fca25dc447897b124225e44a7889b061a2b5c4cd8a2314ae187c1298c63154a0d741a183411cea39040718213042e2b74215804d15a21514374809d03da09347668bf30f110276071830d065235a4059809d075e04f406281ab1062198c2f287fc8857187c4f18a23133625d4471897711fe1bcc5de8ad50abe21ec265842b1755094e30f8d0f111e1f941bb87ab0daa27cc4b3804d15a215143c48781117e02cc5dc832904a61ec456f8b5d0e4a3b325dcc6d503da093476686c308ee11b45a38ad492cf0ddc3d58a2512d2259c37c8add15aa2b6c5aac55f0d0221ea45fc1450282) (ReplayFast.packedGroup 6 0x37ec019859301e6086c10b8821087a21ea406c7b1106618643f48bc10132194448a882d0c5e18c43168bcd0e9a2d444ca89db154e264c50d8aab101a168c3d48aa901c639b402080c10b763c1c1294bcd956a2d44606874f0dda2cca416c80b0e9a2d4434bc7b3155901c6022811900e22b8c34b8adb0dca20b44bb892b16b72ee47124a358cf219fc29285508d2f1f8c34a86971da21e9234bc7e31c961a5434b897511c625dc687888f107e25e4186833d0f4a1ea436a835b1d22390451189e31c763b3474c8ea1008215844f98ad3018216ec64c81290f661ec40c38ad715be3ad42ac81d7099a08b24f9c60514691a5e3e98ea10f4901c6022811900e21a5c59881ed0fd20c345e08ab907b60d744fc8e7512ee2cdc447889b1c3a0ca41a187a90166038c1c48a6b018203bc5828b130b0a161c6fc860308c91a5e3f4812397822ae41ed835d1ded01c64f9812319361ec434b897712ea25e44be892b111e226c4a787b113e61fa41868bc116b62efc3a680711772259c4d98aed161627ec7228ab11e4e0d8c66083db068637ec40880e301ce085c3f7892d1d6a2c5a5dfc7e917822cb455a8ed703da0d7419480b3018209645804b5b97820c345ad8bb915620f6c1ae834301de3b4a5dcc1ed1a912d6e5e0830d156a0f6c1ae83430f5203bc1c48a668d2f1fa434b4b5597be15ea091c7e90f622d6c3d989771a1e226c447897d12f225d43d8869513e61fa45d5894f114a0c345e08b550e9a01c45dc8e750dbe399c3448b5d0ac2276c553899314362ab40918ec1043a3c9c0eb88151d4e0f7c1d783a297731d341868aef147e26dc4ff8b1915661ba47938eb507b60d741a18dfb1da6039c10b8cc116b12eae3f48bb696b728244e286ed065927ce3f48e1d10662f044f981ed0dca1ec44e28d0312ee24ac34e872516ab2ccc73a8ab493e72cac73a8ab0938b1f4c677874f166520ce3f48e4a8d2f2f045044045808a2a1231bc6410c7e383a16ec0b30af50116570804510662cf402681190d2e18644e08a4915e60b744e286371605276629b867c884b07b41868e411c2e0ca45af80bb084a1d0c45fcb6b10a118de58888bf0dd2291c50389bf061a1ec43d98b39163a1d3431786310ab218dc4bb897512f225f44478e2f10f622944a780711c2e1a447938e5116be20543fb8b49029a0a341d346378ab218c4317874d162222fc5238a07137e194448a8b51103a2adc429848114d203042dd82531126201c4218579193217ac0d942538b762d243748e411c2e094c31b8e2d1e4d2716302880d194619e433a82590b0606fc06d84fb002e11924d6c031006a27ec0f6826292cf02440478788922b0f74476c7570fa920364068ca311d71cf460c480b8f621ecc58d469782322bcc3748697101522fe1b1835d14d2120455b46978dd21ec459c8cef12fa01c43d88b390e9a33bc4bc894f1e4e1ecc58e830d12ea3ad447188a512ee291c50389bf117e23ac581855910f61a4434b822d1022394438a87ef029a0e9a475ca491382181412c880d0e461cf439f878113b214dc0bc867e917f29244e087b3163a1ec459c8a47140e26fc29d84cd0f021c8c4068b030ab208b4348887a901b1814756480b965e07b41cd8cef0d061c94676429385260e9a34bc30d075e05241d282938e2a175204cc099052500b6014802d134a18142c54099812a0264405867e890306fc686404595c220cc1868119008a186459e82dd09022cbc4ee81ed0f662c7434b8b030ab21ec459c86830e4a3b9234bc6050736245433a874d0e4a24a429b854792961e02240cb11117a1ec43d98b0316722c742d0855908da32842478b35072f1a24428893719b50b7631687b316390ace2ac830d0176053440d4293812a026433e425d8f6626b212dc7b3160d0966302858484a31ecc51941258d122392022c833167a12741868119052629a40df8e2912ee25d44bc892b10d6223c092894f162224545818251163a156443d80450f622ce47338b351e56123c37786cf05da1dbc31f854d0cf909462fb86390cf1049608c830d072e2c0c2ab8a47140e26fc24e86511252311447188e51c5225dc4bc897d10d623fc4a780450d2a1ec43d98b39163a1d347178e670d2201c4116870f0992133438a82510f061e0417c8547090223ac06185eb024909464a7825104ba096c3c3859d0a8e016447642518aae385c2738e510902096412882dc845b17542e6814d029217a45ac4071875a07a417d828b0e520aca022ca69037e291c5038a49138226fc1868651165e27740f686850d021a1c21284e706b60d742ce869716be2044406886111d61fbc02280bb195a0cac17983ab04c2105c11683d700e2151c32b469785460bec3988d8f0f1614dc33f459d861a0ebc77c448196be20444628b490fde1204078859c89cf0c347208e1706522d6c4084425888e1cbc2e14397873622fc34b4293861a046408a83631492012414987d712ee25d449588f3111e23fc7208cc1084a2c4448a8b0301820ca40f68b2f0f661ec458e8b390ab2399c59a8f2b091e1bbc36784c105da15343b74293948e281c4df8363061a3a243e9897712ea24ac44788e31c82330448a8b0302be0e5c1ca87b30f622c7459c85590526173c27384cd1ca1245630288bd0b060e6c59789dd11c310dc34187250d3510965238a07137e))))) (q (q (q (ReplayFast.packedGroup 6 0x2f940e64e318e923212716c7e30f49387e2af8e1e839b07b40e68795172931fe0718c7e9c53084c1404e1f8c5a165a6e7c9790fa535e607183d706a5336e31687d6997f157c30d8596977f1f943d349c18dea2efa4cec5570b3100761b7810518bd00264e0801d00120dc44ce4009938200243d487e5133932f6175824497c332d466d4b55836e19da4dec3170aba23924dac1ab197d26c62d78cf6803b00744ce49998a8a1e220f4c1e91e01265631984730b2926263a687d4930b0664089400d8dea1eaa005c43f0fed0026006800b001225524c0c7a90f4a1bec1c649178b76393200ec00d0016002400e87b512a923ee2ac879f0b5e32f431688fa85b303043cf82d884bb04a46648344839b07b43738b54805b090c369402b813e053a014c3e301d60d0a00ec00d001600244a38009001600344aa8999132a00a448b802b136200b412e801d1af2256a00ec35f0c3e0f6c1898985130200743cf85e30ab232ec5f088ef179e2d4c45b88590fba0d0c2e681cd1b9e03ac0738f1a84bb0024005800d12aa1f944c4402d8012002c0068d4112a900ae4cc83db062600b40058009001a00a448b87e50f6226f43d287a90daa26d41c3890d120e1d64344802a805b00b42ac825c9c330d0c704cbfb064d0fe619b83f906712ee621184d096ef22841a2499181ea165a324c6e5177100ae10f864916ed00a6014802b07860ce2324c35b06ba19244c84df396ea37ea6f8c74b0d122fe26e5c3df1b9537262ac85789b4f05bc0b58ce6884b18cc2124d8d846a0fac1ab4d7d8fd231226b8c8cf095935a608181c49abf1a1434387ee85b307b416c832896ab11143cf8b9506521e4c5aa4d5d87161ea26a8cf070651353e23b888c9a9b05140a08199038934de2ab8cb71a6e33ea4dac00d0016002436a86ed0dea26d45dc8906893f12fc24f84c29a931bfc3d54d458d1235626a0c7b311d134360f78d409a171cdc39a80669a0f0e0c67ec0d7066933c66a586c0996b2e6c2554cad87920f2c0334ca191421e6241cc5570b5e20e247bc8f70af5325e217849a992b08143584c899252252a5dcc79d0d0622fc5dc4c798f2a0c9261fc19d038111262728448971f1e6c5c74c3d917e1a6a4a8ca390022003c4a84c258d0e0c3c43d4b5783ce2d5a60cc687061e2392601c36b06a12fce1938bdf0af12f360cf810e85af0d0c16b8344977f08e41ba8280972316142c3818318492d6e6f78b9093e71bf402384be93b30044009803a934b1694496c52f173923861948bd11e3120b6048808b095a289a30ac6050c1217dc30a89a517de2b4a406c62d1615202e2ac85ce887b02ac06d44258eaa11cc6a242bb8fd219d2129c7e91c55007e010801f17923a44783898682d304ac422890482470aec182407181060442022c119008a01c454381690245075e403887c82d329cc3f1830d0f622f045418a6f0e9a0f6c3ea8977113605a43f18bc114de186407181d70b4629e20ebc6190c5a03bc53d8a4f0bee06fc33c412394e61f8c3d88a8319de25dc44d888f12560c345e08a6f07b6048c53c8c0d0f521b541ad834301c624b453d81d714ee1564733887b15021a0c3768a7e83af1f8c3d4835b0c0a10f42c188e114fd048e3f18bc114de1ec45418cef12ee226c091816991e20d0a091c7e3178229bc0778e2b149d01c6022811900e2048c57187e30f6623c4129889116d605a456d86e516b505a63f18bb70c321ecc0eb88f104a6222c5e789151126210c40386511446278c56b8ad515ba18bc318874f102e1e946cd88570df2382c71d8ad1084a2b4c2ac80c10b7632640b48578884b1f8c30282590b4619e4055817901b5094e0eb87e315ae18bc318825310162b4c2ac830d1d22288c4f18adb03da1b942128329106a2d2479180c1017603e448a8e3b12ee357c552480b861a2b6c6a7825884a718c431787e30ca2202c5698559176e2b743a787a50df22b441298e3b18c62a947398d9a84a71d3c4f18a23061a3a443d88adf0d12094c43d89771229202e186843d8fc627cc3d241d78c5a2b5a091c7e903ae048c59881ed087a2c4c3f48619061a2f046068e2b0f522ae4535835b07b6202c1948c451dd1202e05980c1160a168432bc5850b0e180c31ac4af085e119221ec62d163e18cc31a87e902462cc44e18a4b141618641868bc115720f6c1ae865711162d4c5e78343122a10f232bc6e503da270c5258a0b061a0ca40598697160a155c060842514d62d240df89d90cad1a5e2fa858482d305a40d9456d8ada33322c9c927072a2e045c241d78fd20c345e081d70d2e0d7418687e91782075c34b83db0b2620344bb892b111e226c405834301c620b449fc6e5177120b630c85a31615203618687e91782075c34b83db0b2618645a8874d1016222c5a9834301c61ec42d18b0e90171ec45df469795621a5c3d886e5156a1d343418725177224fc4934593861a18d4319862d0d2e0f6c678880d12ee226c1a18dfb0066164c079821b042e21ec40586830d1e28ec5b8480d8c5a2d443a6880a887b2d242c980f30e8621620ebc7e911e21fa45db861917820c34406897712ea25e4447889b1d2210f40eb83db068637ec071821f0b462c320ebc7b110661fa45e08ab513b62a9c50d86970dd2303431786310dda075c559443d913618d4319862d04a2202c34b83db0686) (q (ReplayFast.packedGroup 6 0x17402f8cc50e8e2914391808914821b743a58099147201dc03a80790fc21e044a48bcf1db902260998a3d00061abc66286b300ee01e404482550ede1b3413587aa84ab04cc51e86af198a1acc03b80791d6207643b786cc8113017402f8133147a000c3578cc50e8e2e845124003826628f436a80031462292437d86ed142a290423b8099147215142d889c90112260c3f086250e9e200448c894911963cfc33287890f0212ac25182f905f613bc020825516be1b0c7868937031225e43ed4cc5826628f43998a4c983f166c5d98c5a943b04141b4835487cb03040208d2680b7005406d40038b1a331436a8133147a01dc03a807914921bec3768583142a2904516805b129a25dc6848a1919aa000c5128a41043e01e403b807514320c2c04c8a390a8a04cc51e83e50e4629343998a450e961f843c043e580f201dc03a8a19145a04cc51e86b503c2064c50883891e21064e3cf8041183e3452001c58d142a01e403b807514321e7c04c8a390b6e15146958a1d0082210446884ab08ea1f843a780030fa61f543c48193059a0f9241fc7531e49016e36a8a49026628f437d86ed198a160c684805a812b360478080151d9d016e44d883f145a290450a858d093a0254049807700ea016c03c8a1919aa2874185821f1ea20d1450880e3027a037c2d280170931287650a807900ee01d450c8cd50f3e026451c85b7143a34ac060804102522894071837118be1f840008a2099ab0d7466a4edd99de187c76e4ebf8dd23afa7b4c0c106be0c9a438c62910e13d9e06b837f066d3d961028f6386f20cca7b0c5850156168a7afc6c31ebb0c2c5bbcb7712753d4610f830b013228e42a285bd008221ac44d88cf04ca098c1a28ccd09560be40f1842108ea3d427adc23106a13d6600a80de9eaf0dfc06b8dd29eab00540ec8d809ea70c2c1a24f51939202244c180eb01ce2dc2684cf5114490b6647288fc8267292409982d9145a3314512869500b6017c6848585173234725f8c34517e2098a7a8cba1149934767158c4901b5342600b896a939b005c06d413385b228b46628a25013228e468e8a410fc21d3c52687e5199e2f0450e89cd0f4a16142c187a9026612bc2d249cd9482026451c8a31139a18946848f4f9a261f6a68eca251c3a2e663f28a4c85b329345cc8a41144a1f946098a1500f201dc03a8ba11432333c3cd80991472025c04a87e10dca0b6420e83bb008a288266ac3631a550b660f6879b013228e41ad837107122874508830b05b23454514888b1a3a2d4c66a8a3097331e6c512807700ea01e43a78a4d1742286436b8f4f06b60dc41c38389143a2854508821f061607b45cc4f4f80ee01d45128a4d0fca025c04a841b083a0eec5e083f6973334545cc8f4a9e9b1ec45264f0b8c523c2a7a5c6810d7d3d2630f87d28cbb16ac32e4f4783b2082a7a2c79d02313d0e39888109e7725dc47f8e229e6f025c049828503b20a0a797c285050607641074f2d8866126278fc6250b662da46828dec813302645264f1b8abe18b465b43e5939202241f24f11812a024c02d8145028602ac06f4f0f8dda1e9a66fc36d1b3d322e21b86ae8a3b10dc645450f8a1e14743c0409999be02625a2c6f116893c1e36e868910993c0619b80ab1b013bee0d6866084e70d6413983528e871e6c37187429df31b746684ef78a8a11143c08c890d3526a62af89a919b53bce19786b0982b2f3c60a482987c21d5c17c821b10513bb610986ce9dc305140a180ab02253b763d98e069db3035c2c24c978982325c2614ed7878e1ce2769c7250e2d3b465518d0115953b3e1aa8cbd06a53b2e0c08c9f1d8f005c06e4ebd866e0ccc0bf8ebc9d830cdc19986b10d6605fc2818ebd8586019a757c2cd11d920065cb8c6f10013ab61c08383009133e62d78cf89c8722e44bd4cb985de0fdc041876e909b16d472947438e4a32e216dc5050306019a0c6c5651c8505ce2ef87bb032e05cc0ac409f91c61e6c2e6880b0fae145c0c6809f02c20b6c40b8821169221343fb8743029e0c644724ea78f1a1c9c26487169d431f3c74cc5890d5a0ce274bca1d0022003c00989569d272d3c5de81a7021d243e50880110026003c4874b578a8617b45ab4c798f1a31e25adca8f15261b7423b8d590e962a7208dc421023500260048b5a995b00246564637801218da4ecc00913b123ae00488ea9a1700246854b9180122e42748c0091dc1383e0048e0e80fb002403e49f1801227c203dc00900f500ee004803a80ff002403f403d801200f26c3c0091b0d00fe004803e931b00244c64d91801236426c7c0091b1d36060048d8097df00245f74b6380122d8a033c00900cd1ce600487389d170eac1954e898a061192739c62d0fa505de0bb8158928f39cc3f289469c9b00247264e739ce63a241e1800900fa0ccc15c830504ee1e9c4a34e89801200f401d8e7306aa0024744807b00fa3a1272bc3c307fe395a744c3c31ce61052742c7b507ed39d60be81c29ce70df44a34e5782f20cd2675c37919d539363a4874f131a24326d3c5451a692d5e312865e936b111c21f8b56859f087416786be824f165c4da812683cb07ac0f28b588563155c2bd81ed1c8210fc19483230f2a0c446d3869d0fee0ac440a4e4986da0f9c6cf4e4183ce0c3c1944be581822f9271dc62d19dd2f963ce86e7088a) (ReplayFast.packedGroup 6 0x2bdc2dc8a5c9fff2dcc1a04f15801e3c521fac2eb07e90f56031806507a93ff60a28ddd00993fee10e875d0d7d3fe627d85010cfd1fc63cd87f09fef33cc2ba8559160d3eb603383c11f593fd60fb8f069fe714041e04fdd84663f7228ec1f9170d128e4a788d10f0214742514ff184020cea7f7c6f10d9938d60a48e348da3123c3684fed8dde3db27f5ca871fd329ac4fa8b289fcf178c5204fe5820a0dbc1ab4fe38b0e274406d4fe1860209f27efc493007d3f7637886ce9f9712541f683eb1f953f6e33f863f0aa13f661b68c049faf154433f4fd597de1f3a7e9c30305393f461f6898306ca0fac4ec83549f9700447e54fcf8ed21d9c4ec485d90ba20527e6c3671b3d3f2e24984951f93003c01f401b8026003c008801a9f8f0d9c60244d589aa14d427d84349f8b0a0c14082b9060d3f0e7e181811eea03727e1cfbd01ba3f0661380669f7b018c0bc8fbc9f7f0f4c031817b03063ef62a886769b03360406e806104153eee15c83048da31bdc3684fb99eea16127dbc04d02853ed61038ebd0d693ece24585a69f6331543314d45965a2c5c57e8b2b161615643a78d449f5f0b7c1824fad81a60cd21e0c3c1077e019a7d5c213043e28745584fa98b0a160c0bf850300cd3e9e06a80669f4b1bfc1ba87aa987f19fc61f86749f4708c401e4e8f8bc611147478e0e9f4309041a84f9f83f21aca7cec7591aaa2d727cdc1f70665398e3668e630d9d3e663918cd09f2f012425d4f958da61b343778496877308fc1188704876f0ee41db80669f27132440f4f9187ce0d42794c4770c5a2ba276bcf29164d000e0018ed685b7000c16d4ead80063ab275ec0031d793b060018ec08013000c0044cad800632b231bc0030c6d23ae00188ea9a17000c6854b9180062e42748c0031d2100460018010801f000c00740138006004a6c8c0031b21363e0018d8e97df000c5f7404980060122025c00300952dfe0018b7e80cf000c033473980061ce27c7ccdb163d17fe00185ff0bf6019a7c6c55f0c3632da7c5c17b19f93e2616083389e2b000c0098f149f0f14bc2998ce49f0b000c6c887469f07000c1028c950d66140c75e4f81955e087c5914d938f1a1d3c36e8d929eff19e433e84fd0aa13df64468b7506853dee15f818307a53de616182c106753c5e00180131e2d345600183550d9e34543664c4d8b46146e055810e83230d7410f86db0d021e740f686a1124e24bc5cb8b530d8a22547a586c106820d14167825f064a0ca428d8191055605ac40e8c4c9eef0bb41214f758006180c30380669ee716c465b4f718fb63dbe6898f4a9e9f1d3c7a78c609edb000c22f8f050d5e1acc4e885050582019a6a5c3871a961ea27b5c93712f21d3c3f08cd69a971f94550459b843e1b84360414788ee16d451e8d4b0b3502a65af87f30172051c0544baf8dee2eba7a8c10b06b137a60fc8de89e9b020404284971e7f005c08840af833e02ba79cc17903813cde24585a0831f150422184a28057174c2e6818f005519ee0d4867a9e5b042403d4f2586b637ea788c3db06260d22786c235194d271e0b089c697b701045ed4f0784660a02720c4451c813c061ed8ef791ca25d43ee4ef58a5e260a777c2411dbb0dc41a84ed3888a11dc720c6d91881385e54583131511383e2d5861b0cbd382656381ed14e102be057815893b3000c00789d89c0f1a047034d618d023582703c6d70d7937c607f80df028913d629084f50aa5071e0e281c702f2011c0a040558b56155c36b8477088a151402a8cb6824f0c2c2ab80ef018216bc1af8b691132227c5ec8843110615e42f081269b1b38245b44d6380060044009800f12a934ae24d8d23897e130427d84689a2b06945bf4d0d886e12fa684c04705093366023828299ab0bb44984ccf821a168a498c003126131463cd8c50998b1b7c6f8404584960112000c31d00012f363768bcc99771f8466c4a4986be358a49fc72d14911db63ce893e8ed71dac042876c845b156411642159c36085263ec79d18f931463718ef6839b1b9c0e641e5804607924dac0231369309618e804493fb00d44fe4c198e963c1a5ebc08d1e712f367958ef4977726dc6914ba18d063b4a5ccc79f1a2929363ce8c2494931e746864a458f3a3062520c79f197514e62d8853882bf1e7c0af4a3d8dba353a3a1c6830e8528e63ac87d494631e747204a2d8f3e3bba514c79f1c2d28961b68d8c8893108c2244a218a523cb250ac0af1799284625f8523098524360018011001e004c486495980060044007801312b12636001800f002600444c649c9950a08e459a498380063142498c0111c1d04ce582865d1625026610486b4812724c444640798f7e2eda03bc84511f101d61bb8dde8007293403c807700ea260c50c8a49012604cc51e800314522eec516879f0f6a28844c180991472025e3f08118812704cc51e80031452292437c8a2501262e641964093949228941c380931732304a049c133147a000c51486fd012e024c03b82831e6e09224c1cd09149120061ed8dfa89df0e0c6ef4255802a07fc6c0400380062892044c7c30fd5017e3f287a48007000c5248437026628f404c8a3900ee01d403c87e10a8a3d34522874d149a1f9466787b3182238ac7038a151422187c37485bd0fb201765eb8ccc8007292404c8a39026628f400186af0a8a))) (q (ReplayFast.packedGroup 6 0x1614619861905c20bac82283d7086e1b548218703173a0e1c2d2851b026209f40f087d712ee24ac34f8b30a08730cc30c90450daa1bd44f8907d208527c676c85850a3603447ef85a48bbb08441f5907713e230d42ee50798dea402a4f8d0770422419430c8437167a0dc42c28bc107f641ec80584510dfe41e44f8507b986641141eb86d50de61bd43eb897712f224ac4a7907b03c20ccc83ecf451c133824545507b8d3e2bb45968a7f1d7e2c82621cc43199941de1089077167a0dc481785851ada10c4271807f0dfe41e60558ecea0ef084459e86f309c640ba83acb3b15722a845898b3714d61d64839ca4920e3345c3ee506f8c76358a836c477188141ae1b2896ca0d312bc22885a5015601f2833cb310f3a2a82832c3eb0c86358a831c6430026003c6c350618b4616844ec905f8216124401f505d8b0a2e7c76c80d10221416e25790168423020c1085059834202140408d6d205f177c0568584a02f10bc24b49a196761d6459b41a18f7606822eec63b1e29083610682c4805b1bd401642bb8b6e2c220d0c7b305763f4c1dc83d1202e06842ee902f134214d470a86f30ed52686009800f134211a280bc2bb07a2056421b86d50bbe06a41fb83f3167a0dc482c86f30dfe3b3c80b89d8a0b30aec1e885df035210dc36a84670026190c31d905796622cec3418c6ca0ab1e6c59743ff959e2cc459d8b0515722a1c5898aa10626155c324417588020ffa056c0ad02e9414e18990518aae331215dc2eb05de3f4c1dc83d70f661b4c70a851f05761f7c619904f8f520ffe1ff867ea09b1f7c627870298671f8459442bb886e1b5415d86191a0640e4619504b92ee24ac81f42bb9fa60ee421b86d50b420aec8234c33986640fe81f8b30a093169432650479a0631b281ec119159d40be233846b002e26827e9c4b509f611aa380c1730ced0f4e031806507a50ee6257842f08cd05663dd815883eb07ec162415983ea084400882e71306056435581de828f2bd459d8b37162629ac55c80ef028d08460d481a1205e177a0acc7b705ce0bac040870103ea005421b86d51ada05641dc81df03c2385437f85850f663f4c3ef87a9065e08440308d1d01b60ddc1f74fd38c320f5c3eb897712562cc46f3d03d0d3d33763f587a887733f4c2ef41599bce07d46b680810032005421b846500c605642ef83b91c2a33743ef870304f21ea266ece150c321ecc68183d70daa33740f086190f66340c36a86390e0607dc13c87a90fd6352c3eb897712562cc43ce86a09bcf0bbc82384af1bcd411e0fa8d6d05d60bbc0408701003200541eb84370daa11940318065077205640f085df0f6618646f384970c72167c2c28e150dea08445cf832f0f521f7c8219045a07a2cc2821cc330d3e2b1c5588b2d16422bb4820c74d1b4d1c063dd8700a07f1a6c81ec72516751c060fa87010d560ee4817c7b71ad940363eb87d50e9e40327d5c045153d1c060fa902f095e006421b846907a2135c03183b900ca00540ac85df0f6e186400882ef03c2005436a87b31bce40e4681870107de2cf437f821106fa31243ef87e907f6193419a80dd1f561a844938bcf13893eae5968a7f16563eac7ce470185de379c3d983d7207a340c3d990390c32078436a81f70e0230a43ef8c330d422cc2619cc33124d40f6108903b8dfe2cf281ccb310f362c12817c01908ce118c35584f707730ee426bc1a90342177a1dcc01113060b9c0ef41f58f76135c1dc84b7095e117c22d87b7010602141fb81f507e53f4e0ba858483eb021404187b30b0a3e1c81786430c7607d47e98e14a05f16147c387b30b4207d470a8c351fa72f043ef8fa7959e3d165988f45154107d600a823106da0d547e981f51f4e04427c3d02501b207ec033417582ea05621dcc0830f7602141fb83f309ae40bc3558461204a1ecc7c383b90c8618ec81ac7b720150ee63db8083010a0fdc7c383f3206a0ee4819cc3520150ee638283b920660db41aa804b0262161281bcaf3162216c45935035810602141fb8eb9020f041c2d050338e0a0ee41b68fd383be3f4c13e4f87810a020c00a87b7047e077c7c3829d00c205642ef90318a5214b4672502f81061eec04283f700320054232806309ee05642ef87b70f66190c31d8f872015406e59d8f9d166d406654d8a93153a28f454744d780324064355901b09ae40b60b28e14a05705040a1817901bd40a634486bea03f3e0453e501ba0321eec042808307ee406c70a901f0c8618ec3db87b3204f1be480550258782408e1b28332a0432b042ab8abea03f020c00c80150f6e177c3b5815900c6118c25784b50a69407625785a0a0371aac04280190f6e1bbc11f846303be019414e50198f7602140418019002a10dc36a846907a2119c031815907ee0fcc70a86f3202f1edc3d98bc10bbe340c3f4864318d933763eb89771a1e2bd45898b3b19ba2cda80acb2d16162cac6a78aeca0270dec67e5011965a1d645954f9b87023e6a805d00b15e906465988a0b14962cdc5438ab915420c2c0c8500f96261894594500d96461894586500b96262cec5948b371ed628f2636cb1316762cc45828b290e4a1e6c34d8c6d1975340e6818b2d0d122caa804cb110c4a2c9a803c30305894016636869aa0070ccc19c837f01b94006800900314b616cc57d50038b5616bc53050019612) (q (ReplayFast.packedGroup 6 0x402a295c5510106149481744f78b0a034476c86ed0df2432438041659c2a1bb437c80af14421edc6b680830a5614842d085851db203640e08677201501c6610836b066e035c06887b718521fac038819f216a0442038c7b70bb628846b685a100e102be70a86f90df61aac0988165193e13dc03180650f6e430c1ea8ae3015e084486586ed0df641a26f5c7e90f5219d41c490c8815f1be437d86ed06e20d441a98faf015e104c20a85df0fd2402c7548deaa19718e483b50c78f460ddc61f50c38df21bec37686ab0daa2b8c86190c6a19318640a350c79afa43166199086a0ef41dc2d150c386fa42ec6be900a9cf72bc46808a74857739ec57382bb15ed430619c83330706037285fc46d11192f7659b8b1316522f7457a50bd9d761f4a843d0811a26421a85dcea9012942e656f875915b942de2978498a16b18e48178d6d0a521682504ca0919de2b2a859c0b3067142c631c901ca15f3ce433c50ad9596309454e495391a6254a0cfc1a7033e177a7d1cfa30fa542ae1b3833296ab18f45aa50a9961a33dc53250a7961e33dc53350a5998a293a851c789055a1e02850cb11160616bc534509f954e32dc559509d862635aa70dcb2516ba2c8a42ece1b146d07c642e81f0a1370c4c55b5099815600ea7d1c74f159227e45594c2396262c145508c2314d5329e100833284e709cc65380ab1f45425e2ab8c3c98db09cc1b3835104de08c401e80ab18d94256597879d153d07d606c80d10782019c0fa807a9c2f16940558d86815b02b419c4d759aea385a11dc35306a200ec11d89d8a1270f6c55450919a261f72847cb2714d216e4581508d87b62ada845cacf07b62ae24c2c14512de26140a05089896a19d2843cacf166e2cec55c875916a142165638acb1c121a0c35041978bbe19dc0cb902ea0c307b455050518bea3272098c7bb0261413e3a7874d166540fe67d8ad0a0670df419a420d8b42169432189d882631edc09885d9041940b63f08ad8a01b1f8459343f998a633ea150cb050aae2c4a106c20d0d5604c428086d50542005c217845308b21ecc70a86ed0df60fe483285a1201a1f7c5718bc120a14036832907a9bcf2afc6128a9087f30f5c17383f907de0dac04a8eb91c161f7c6f38af516262cdc23b8d929bcf2cec5828af516262cdc3ac84770aae36541cb440186720ccc1b480dc87f30fe41e080dd06f60cca173c18103060ce2150c20d0262140420085f508be17f417386ed05420fdc24c85a120150a863768c3308be1aac1eb82a1201616842368c8115ea364c59b4c818df640f2150d06f05410fde04183f698db0d9c19b4c09958203bc52a4a3996762bd45898a3d166d100610686ab0262140481641279542049c53543cf862633121dcc369066d08363db81310bb208321a5c3c106690cee1e0833a841b04c41dc85ff0bfa16042fa8501079e083422886ff18663e9c150837d078225bc162c33b03f62552150c3ef0fd630a2106c3cf058a04c42808635077216842fe85ff0b0217d423280190696402c15086f5041a32e4016420d978241ac20183fb04190d2e1f983ef0fd6020c3d4876f06960dd43698702879f04c41dc82e78bfa2cf2162c1310a0218d41dc85a10bfa17d417782eb058a1144369900a858b04c41dc85f50a0218d42d085ff0bfa0f5c21b86d508ca12dc59e86ff0de60f3c1f782c51c56312451c42c587de0b84173808107ae0fec2028401058a3b8451c81fb12de01f251ccb291626189483a43cf98660b8417383d707d61fac614900d079e25dc1628b31125607846f343f7810a0fda29ac6d31a050ee63d983b889af1f9471543b98262140423584370772186481c83d70daa2cf43798d03207e302459b43d19902249a1dcc437026214041e883b91fa6327423586d50b42135c59e86f31a061dac29a8c6d0026066c57187e90cf9135e098850108d60ee421b90390daa0bbc17586d31a062cf437f903f124e2e5c57183eb210104c63db87bb026105666898a3882631ecc28f84d702620564819845908be118459e86ed20c20fdc042807d1ada154424c902f210a19343f4904ea10b161405585a4a0c31bb41f58c352016418c830506f86ca002419950338a3e04c435581590daa40cc59e86ed0df61be4837908520ca084431c9050a07b30cc81e50858c32135c1fb83d706fa0ccc1e0845700fa0fe406490850c72051a842cc330fae420e4bb8d0f21032cec55c8b371a022a1a837c4d707ee02145ce8d6d0bbe02b41fc85a120d34194828cacf16762ae45828b13166e2a1c550830d20a14196582879f1541414e8329053152541966ba8c25159640845518ac9198a29c2829ca8b15122a745488a6d20a62a6a768cac91da229c2819c51f07d6135c0988159167a1bb437c903320ca41bc80550338dda1be4819905f20d141fe2aa8534931b1dbc4c6507d959a3eae7d58a84a0f72b3c6128aa089ef13dc2188462a0bf168c82f85a0a0ef02bc2ef506993b22e742d4505b964641665928aaf1a0229f2821c3c106713fae7f58af48bbb2b545688a3d15b9135e0418d6d09ad08466198acf160a2a843cf811882631eec09841a18eb21f72098c7b3034208440ac8ae30bba0fdc65c808505d64164098863920b62cf43f486d30f520e1c0ba84b50e0504c610885dd07ee02143268b3d0b0a41a41fb80850c9a) (ReplayFast.packedGroup 6 0x1bd41ea84650b0217f42fa80190f762b8c0cb837d12d901c63d980ad015e00b4280807108d62cf480e86ff086e1b543dd87b715c60b143ef8bc118920ffa162d03915c6411c61a8d7d20a501c63d98e15005a140405787bb00e2114c21780170d5602b421b85a10f6e0b1430b8ae305ce0f0486042e781be129c0df83891ff90b162fc82e7058919de53c8b0d161e2aac10f90288c772bec2a28ae4894f2c142539061162514ae53b821f155102be01685f50bfa02b4280852b0c6a16843db87bb015e1144805452b88b2347a233c681179510c601f803b0b4d0f5637686f308d5083684189c483832d6c54d41739ae62a443cd8a98826310643d18412824f415458140ad8bb200b60988d1f002e10c470a87b70f66049c2ef87bb005a05cc0568469203a27b2056c42f0862005c35584530dda0b14056819f17ea402a0b9c17315c61fa433c402d886200643dd801702e610bc22c84510b4211540e090790e0640bc0418081033e1dbc016835318420dc41ea41c18a5619da093c7bb0c32347c3db8e15026210dc36a820d010a02040e0812718661934233903908d21bcc640446998664102233c6d50d561bb437d82c5218a0dac85d42c58df60842093c1c1041a186421b8639024e119c37f82c50fbe2b8c6be8bc107fd0b1630c86d515c61fa45e082c488cf40e482284370daa119c37a846912ee27148268ae288d3340c83444678e062b8c7778d7d07fd0b166be82c4824f18e4106808508a61bb422b8551024e1f7c5718bc11bd5049e31c86190dda049c4e241c1841a02040428619085e006400b84370daa11642288455038230cc32685850b4a119c37a863b0fd611a41e08c9e8c771ea46ae8375021d11a604083871e1a0c04234810e88cf30cc04086d50e06119c74e8fa088cf27c4162d067208a119a0e0c20d010a114422a855101020704139c7e915c507060e0867e841b10dc36a863b041a0b1413949ed8daa10dc139c27320ad0b163218645002509ce37684532015083631d842f0862006400b845908a2083413990790fd641d46198703005a382c4f68c21058909ce1069079041a41d46198703005a0dc41a982731db23e9a83ac5330edd0b1683382c48c7718ec31e80128bbb177456f5041a08a2cec57a8b051662410459450699256343c34d90149a3b34745008a9c9a3b28042e18a82841b191410641c1802e16143d481791a3a04dc0e050618b5a16bc52c505195da2bf42dd8a6282ef0d9c19a40ad82ee02b2661caa91986296a825d0b90fa54106341874d18a13f4e54881ed14ed3d1e0778f529adb33bc56f4d1f8f7602ba64fd0671903340c827904b0fa531b62ab8e6696ab2d4c7a94a3999de1d346dd47018a5e14cc3694297852e077a271c30b0eda29ba253d0651472347c61143b58616331211ed061150d07d61da9012824f25dc6878a38815f1ecc0388e15026202bc09381f50dea08f40cb43d5a0ce30cc162c119157508f637984e308ca018c28086f5086e1b5461985851db203443db82c520ee19143218d870c32263411e8c03021e16942368a0912ee233c57a8a8714d62ca42a28041094d0b162c287b7208a034476c8c3304e630845678af515722cec8208b2884e7067c08841f5824e38540578071026207d4271846500c6140416283d515c61c0c1c385850f6e09cc805870120ee19143218d6309320c042d28469825e104a162c4e308ca018c28087030b0a3b643db8c6d193e402a0fac12700e2385437f819715c602bc22d8e150dfe01c41be83c112de07d42c082c50bfd07d657180af08b60f0470a837d024e04c42c28ed901b2019c19982b50572104c0fa81c2832f419c81e41279c2a02bc03884370daa414409386f309c6119427d87b7032e41140b2906715c61fa461a82530f5235d41ad8b311572422c5898b3b14d6280444b8b6888cf28248568977125642145008c251531049e70a8071024e1c0c57187e9189d049e70a80af0d2e01c482881310daa12d437f845b06762b8c85887e9186a2d54844867f0c3218ec0de81bf1ac6019c06d82ff002a091c2348d75052a0bc43a48aa1166e2cc45438ab921161a040f6835d0fba31f44ba40af80e2385481c84670dfe02bc81e80af1c2a01c42338fd3193a40e457190b10fd219fc0df8c35160a2ae48458127162511a68459074815f385403884670de61bfc23481310daa0cec6198065190202bc1be843718063d1c85d87b720ad320661987eb185202ba19dce1502cb35f457140af8f6e421a038c7b31c2a1bec37686ab086e02bc23080710b0217d46198165067628866ba8acf166e2a1c5508ab92116087c3a78b5106ba346219dc5f50df21bec37686d50f6e17648058eb90b4211b4640878d209e2ca459b8af5150e29ac35e85450b7a24e44698ccc82cb2b8c1be833a80e302bc2308e150df21bec37681310daa01c457187b70b0a28846b681650a56065c86247019e621c042ef41978c72065a6b6c5850df21bb480587e904a63cc486485df0cea14846b64a218df21bb461a837120160d4c4e58ea902ca043479885df0c8608ea27bca6d19fe2a220b2ca210bb61682038c0af08c23854355807106fa0f041994071815e385437c86ed0d5604c403881650f6e1be437685851db2036427b8c9fa0ee1c0632286430a3612642d244f78df2118429586ed09ee)))) (q (q (ReplayFast.packedGroup 6 0x814855840b0509433e36e86df14e920be2f88205050a0a04180824889db002457184ed105e417e3f48bfe905f417c2768ae306fa30cc59b8b0516522c4c80785ab0aae351c4174d8d87f6081485545f183fe3b02276cae300124194276832d0fbe1fa45678b37160a2c4c550900f061a155c86744eda0ca2b8c00485bf1aea434432890c3159e270c5258b0516262a8455c8a6b0b5e0d7c077908b1e42363444c83ad075e2f6467c8c2309da17c26c6c0c106be3632868cd7520ca2cdc5828b130aae30cc80790cf9cce093a866c20507023b02865c1ff170d43261c587a6a0bf002482f90c5981a2b8a861c7e91cb541be1b587a6897311b429b84b897cb0d8c5f24e2983c238a2836c35f14ad417e7e1903915c640461be838720793f86589900f1fc13f0e00487aa9f7f0afc0334e4187161eaa5b7c79716de0cd248bcad114ae030448b4d6795321c9454e40098f6600226b2c10b1d9d32d6572879f151d31c60eb857496b71e743cd8a908013002459b405586ba0d8c52940099c2a015437d85f900121b545ad8c7105ce168c61985870f6e02ac7f18eb9210d31c65ad8e1500aa1bec00486d520ca2b3c5438aa120f60c343ef8ae31c5616845e08a6b0f6e11b42d18ab921160d8c59d80e31ef92f7608c8a8a96b7385402a86f90bf22d6c173903496b7385402a86f900121b548328acf160a2bd45898aa1061a11dc2ab8397049d02566388bca80ab385402a800920ce025437f8bdd2079025602a80950b46002436a87b70e82411401682e70b0e30cc0558fe31d722b3c57a874f16b5025670a80550012025437f819717bb0b9c01687b70e8125be0168582812b0154004906716622bd4589868108ee25744998f6b12522ca403882e680ab25bc3288e1500aa1bfc00490670daa16fc3db9045012a16842368b31160a2bd43a78e4092df385402a86ff07ff1edc234405592de015470a83ff00122b8c3f485a108da35d483386d50f521edc1ad8d03208a359c82786bd126624a411e8b9287ff25bc00487b707fd27c62228c3c92df2b8c70a8c3500a905b6833907a812b270c5258b31160a2bd4589874f02d901560cb8009801201542fc8e150f6e1b5404a86fb12dd002670a89f1070201543db8741005a0b9c2c187a90bf617fc00487ea93e3015404a86d50f6e1d04016896f85ce431204ac0551c2a0dac04a85f913e217fc2c140959c2a01541b587b70e8200b417380951f4a2d0c2c18587185225bc2fd87eb1f0e3b3c5ee81111a3e16825eec08107da20fe1228c02812b1edc3a0802d05ce1c0c2c18c290bf617fc3f5820120dd015670a80550df61b543db8095210e0cee0b28c32812b1edc59d86890e9e385402a86fb150e1be457a8b0506761b541b58eb9012a29ac12a8207008216ec767810b107e2ca42a284670c4520fe75c836b1afa417c7df8fc30669188e65a86bc86771edc70a80550df2059480540559c2a40e402a8b31160a1d3c19d86ff15ea1edc8228e4108cf11b42d0433b96621a0402a874f159e385481c86d5150e1edc2d190450b42038c2368e07126624ec49488a10d3a078404a9011157102561b58094855f42644b64055867601520b6c557088a16b4233906d12661cc4397816c80ab40e470a86d516622c1402a86ff21862a1a02acb29162616ac2ab86811496282c4e18af5088a11dc2a2805517ba35943118627119a232c4948b97172a1a6c23382af107d430e3408b291866403c3a787d312ee23fc687813318c233fc0718213173e2ae2823c00f208d261606b8383130931a62228335066602cc0f08c6898e711dc6395011843e3c4211dcfd10475025675c809482db2f640b68cf29acf340c5588ac714fe40441ed8d66a183005c0875093a1262afa0b6c16d0af542ee15c82bf083100260048ca682db05b42f850b986ba2a7a85ac361068942c6186879f072d421668786c2a1072e044a44e1981e602ec70c507995a62a345cc8a56a0ef2c3c5b48a669a9f2b2455e8acb1a9e2b02834caaf15522a245208a52a0af080485550558a6214b421a807e940b1a245025053833606940a1434b86f20d2a826c303082535ce55f852b1bf62aa2661caff0a56330a51fca3f1ae6289a823c0110026242280ec0ff00753ff649b894f0ea63d2c16587829fe71a045c989b50d353f862ab8fb483bb0b940ee82489f6b35dc72e4fad9a2625727d3ceb9143a3aa4321864513053de67bc85fe877b0ef42ff4f9796863b647f9901292270f04209422f845e3f822f8c059122617c2043c08704f905ee0bc817b066938460d48e109e2f0c2c34081ed06ba34042b789329ddf0c3442c4951837e3e5a1f4c01312a10ede1db83e9083115be4948c450ade239275ec01501b93a761bc820104f937ae560830d1525369e562830d152d35ce048808b145e11dc25543bd877a329a6acc385037e10723b1c76308fa1af2690c00f1e2d143628686bc9a3f0d9424584871fa2272c11d4c9f8e461a72360c037006a1b02038c6d5086e34840384c818a2a2ee25fac487007d2d6e55c8da716512d367e8835293e301947da49ed928a25e230bc6a90e6a3af2287c68b0d79024e2878519012517e63538070894f24dc840446b95ea11dc58943d586f63eb2173c5f50b050b162d68e52815f1d646ac40ad842e2d32016c02d0a0201c470a86ed0de6) (q (ReplayFast.packedGroup 6 0x8e41ba8d151b3d44fe55e86e914e1408629484330a5936066c0896c93632b0455f9021154626c452a510fa21e2b4a89ec7230d5e411289dc38312d144e60bd81c49ebf1a0c7af51378a5e14cc36551358e9a2e12174c2e505d21b32899c4950b4144c63a68af0a25f2ca42d58b12a25b14b44c18b7f0d9944ae177876ea2531c5c4f687d4807b00f401f86cea24f1f94609503595ce2bac65d8af09fc32a641858ab09f871b3c36582ed0edd3d3e37a82370d9d33663a68b0097072b4c56d8adf0d063f0a296c6cf19aa1b2a24bc6f5092e2e0c66c45298a5a14a43654eeb8d9a14c43674cd9892e00f4367463d8dfe0e2c66c44ed826618f431c87bb09d918f6099863d0f763f8428f8eeb0fd20df43d990351e9e2b3a892c6890e31448e10f8d18a21f2b545528a5721d7155c4d850858aae0252808c0191d6118f609987bb0a3e30d431e8f4f21d518f6099851f09da18f430c87b320221edc0a343b785fe0eda808d0c3071206fc77086fb00993da61c481bf1dc136266ae87030f49176e1858f6888d31acc16086ae84230e2c6ee413382661eec27686450c86186428f87b7042211a43d98c331ac61d0481c90111a921eac36a802d041a36246b283eb00923ccc4aa848709eb12ec27a843488d3147c09982110f7613b432186190f664212108c7b704221ecc23442118f761edc27686190a3e1ecc108912304770e1c6ee42118a3e1ecc09987bb09da19143218371224a3594108823b221e167c3d585db0bf210d2892c3711bb942166198ddf062e1be41b8837d070e419459b811900921d3c7d18a711546444c4bb821f0dbe11b48424f178db63c5a891cc33219e083240fc9bb1406290c40f5121936627ec51d881ea23f2a8455c830b15422ae4535911d86be2e6288dc2490505440e082837722063aa288cc235050541665918a7d0dc2416288bc10d13b1445688a8ae50b72296288ac5b70b7a296a889c4c1097e13ec2a95111954a3c8455d4fa78df60e046394d89820a0ddc3d58d891f4d443e8878b9e9f4f3e9c08283771aca40aa887c983184144364988fc4a19f433c54086e915dd36a61ba8da8a2172b747ce8ade9ffb190c32280111ff905660ac888c9f873f0c56d510995621c9455a46b784061ada629c66518a636c2883c04101820972882c2030d610b8e1718282991b0414646510393060d52880c03b007a0d5268ccd190fa9075e0eb8a409dbb0f9c76e4f3b9e7636c218bc3891bbd002e479887b0aea0c5c18a800aa1e7413c3ea4b658aae2d923a3c06300c21d1a4fac6fb2199266636e8998861f0c3c4b2477f957201d457a450f88f6143a166c47713e90626166877f1692062433250f18bde06be0d78660a1df1bfc72041338f7604ca81ac6f90f5d3d3e2768c350f66186459b87b316262ae41ed8313160a40e42ab8b310e9e1a0477b4e278626389a6c6c6fd1f0504ce0998e1498e708142f8824f850a0a0416f824882671ecc59b851f21e6093c8788eeb0f6630cc276861918e62ca43a787d312ee23fc687813301c630845cf83d704263d3c35f8b310dbe40d46c68a8698e71ecc61984ed0c322c4c5828b291386292c3a78ab92116155c2d587d318e614444bb8af511fe343c0998cf70b2a03d40798a6b08f62dcc87786bf0dbe2a1a87fc7b1159d40d683786f9206943f63d987eaa1f725dc47f865ca1f329cc7d48aa4a1e738547f0d0f31fc11eb61c387aca1ef1a045984fe1a1e243ac3d98fe0a1eb1bfc3d250d98dba2f2a7f0c30d21b23f8430c831d20ca2b8c5828b130aae23944ba874f0fba30d48454fe19fc243ce3d9824f166d39a63c98e68849f1a243d9824e9fc33f84878c7b3166d43a63d98b129fc343ac87487b318661d3c7f050ef808e1bfc6fb864d034e06746f04923801e004c0088922a1db1d2c58050eb8f662b3a874c7b31609439e27f8552a1cb0c0c1018d089ed31e7c7b450d1928a2142863c45d00cd418e0618578a04f1cc40f78b92813f156404f42b18f3e0ac27ffc6ed204d38663cf8e189e2f1e7c78b4e8f8b563a3a6b2c0151ac93ff632290628d1b1f843464fa98dbe340241cc79f1071380e16d8fa8985b0d0c07a80f31ffd027e010809e856330b4158475f8f3e380a054c75f0151139e3cf84e69fc31e7c7f04ff38f3a3fca2b7c79d0add3a3e2ab8e8e9a6f0d948684b6f8f222dba639c5b118e5308e1b890c6982b4194611419386c6064a319c633182925462db8d368a2311f428846718ce2254211dc36504753ef636b8ffc9d7f06047de4b578fc23afa346c5ab16ad011618e804484471a341114ed38f363b4a709c79b1c252f962dd8be49ff71a247fd418f8dc6063a707c5e31c1d16763cf859c9f4f0da47d34e9d86063a727d4c2c31f51438e2ac8fe69f0b14147c24f8d8b623e32748c2411d2143862fe85829e1b0fac7864c8189ca320286fc36519212ee62728bb89d97160476542db85860b6a684c3851a11088e3a982230d7d43763a88b488ebb1d741139028a1b718946d850d98f662cf4276c7b309d9435e3cf8d76a15342a455944f989f21d127e1cad915be2b447afc72518a12f761938eef111513b62768009218913b627680091f860d6c571837106fa0e1c8328b370f4a168c2d087df01c611b45ee81190e9e2a8c538821f0dbe3d7a86acb750d85434e68b8f20a1a3) (ReplayFast.packedGroup 6 0xb43da91010c963d6c0428d849a5710bc5ce803f010a3d6c3da83f29a1b1bfc37a89a50df633540858d0d0b4218d4031860d01b61612686c6fb0dfe1ecc37a89a519aa043467587a30daa1f8c3f287df0c32192c0428d0d0f821612686c10b0096036c031806108ca0c1c00c820f04fa084c3d8910a99d743d43d287a91aba1bec37a838106ea10ac66a89a5934a168a66ac6d1192f020c0d38c8f973a1682368c51b021e161400b860d08c910ae2c38fe30156005c2d190b70b4909c607785b3197d04267498bbd169e02ac084842b0c9637dc29982710da11cbe3978f42880b2f9c2028ea898a7087c7a94bf5919631bc7c64b5d840e019a4c1c0190f170764731472184722eba326c46d181d18f6238847516e106be2f381ae85ef15147a08665030e2f5c0d8885516be1cc417b878a8843108423f45499dae2c0a27acb1f1652178c58244b3a22a2bac2dd8a60889f12cc02644318d222392204c46d1a19093e1bb8d071c16035c7b387ab04de09ec1a88d8b049e0512200cd0701ae1f34656845b0b150b9637a914085071e6c634424fa0a644e2124d0e5218d08c60238385232e130482984891f9108be3d88b3c833f31745a283ed16fd044e03388eb1b4503fe5818ed7105e15e207dc385008e45d4141403b8076011c64980fb033e03fc81d911281ff03ec81d803b1b72011c1c281410192324c20080d701f6044c0cf81b501fe08bc01f8489086608c40098a25060206ac64b824f050614dc100833113063354172806722b613fc3ef87211c022c4c5948b05166e16ac6298b3a846304cc70a422f8b4e121c218419f822600ec7d9819f0802011c37b848d098215240338201060634220cfc085007636e40da8385008e067c37f8fa51bc610242088f9b2235067e07d8b3c822703ec0238113207637da089c03b1b7206d4023838502820324649864d01fe2fd4023803b1b7206d4649904881ff07dc117801081f703ec3d9803b008e0e140a080c901ae100411889471b7206d424280130602121c244846d192603fc1eb89831c0233ac31e87b116822cfc6a2900d1aae2cd207fc03b1b72011c1c281410192035c2008231128e06d42428013144a0c04243848908da0f0c64987b522b61f947008b3f01fe081409387b11a062c0c417909d159903fe02383850076050406480d70802067a07dc047070a00ec0a080c901ae100411889470786324c07d80670402400a07dc44f09e900ee07d8f9701fe100469582310076121c2d08ff502261bfc70a80fb1f2e100469580ff046200ec24383c302060414023824913b2192c18087e71ab109260428525049212ec74e844f00cd10061c280d3069706e46e940fd966a2d7459c40fb808e0e1408980fb01fa0d2c64780d3025e34ac1e1823108024264100827700ce104c2278fd1090a376a695d03b0225323e07d81130dfe437c59e40fb81f60d2e06b85871db214041a540fb82261bfc1c2804701f63b84097918a81f7044c37f838501f606d46e980d3034a2cf41e1841304ee400a417c5590aae2c1a118c1f7033f0f0c80141139fea0e1402381130106040c08081b5105e3d5c0cf80191a55067e0898385036a374c84c80471fea034c82684bf0866020c0818c970202093c100806709fa067c0d28331082e1f7c2a78f5701c615fc59f8b3d1c021ec48c64113870a044c2bf918a82273fd41c2804701ae0324069812f0462426482684bf090a121c4ec811306024462118c01903ee17c464780110462122c691504da132113c1e080670606464a7fac385008e1bdc8cb8ff513b212348c784c10192149c62e8c5702253fd637b8385008e3fd407d81a5036a01ec6e9848901a6130425f84fb078241340335197846e0c041415195891a152425e5193a3220a0c209834f04914646042808106020a0c4c18412a31f0e140238dd3098212fc0dc84fb07823fc4033518d96722c0c59a8f3b162108c601d811303ee08c4140518b99222cf26cfcd9f047234528c4c6ef0d5d461e22f89d0a30b0df46f74f8b81b20e0c7c58144a3070b0403350058d061c948028cee93e32c1436a86ed0de640e48229155166227c457a5181840e1ac28bfc6f119292496009800f00222492642cc85068145f637a8ce899c708fc67187a306a145ee4a0871aa2f310dc2bb516f8ea645ba8bbc21f04c945d668481d9049105463f787f71022212c14583ad02a20e928b9c2b5053545c6102837f066545be1138f4aa2db08e47f7499d806e00cc4ce89eea2d71ca417d878293bb2774542516996062bcc2228b2e93232b443a18ada8c4f189c4c8516796ea3ea28b2c6ed0a59458e55d8eef151937d66fa8adaa2c31a0c663515f8eda2b6a84ecb11213a2ada8aecb2516422a5c3b68a7ca2b7106409b84149f132cc478c8a8685b70b6c7c450f7966e43dc35e4f9f8dfa3e7a8accb3b140a2cda6dcc3851b71455e0ff86b4971311245c48bb8a2ab2cec3418b30881310242068ee0a2a707f4358515186fe3e0a8a7caf30dc62cba8a6c6a70059443611b8fee82fb07140bc817d0b090b8e8868cd505c53de676c80d707063de41c18b43005a1eaa8a5cadd14ae2b545688a730b362a922a3c9290a8a151a8a4c7410059451e2cd84770f26365a166c5b30dbe0b322cdc477043e0d840778b770b3545165c38eb10412450e0328462a283))) (q (ReplayFast.packedGroup 6 0x4c01e890d0e9e19440078011002600bc491803d121a00fc01380390daa444a01ec6f3007900e681d801b0c4a00bc49186510d721f4c4bb892b00de343c01c406fa076006c0088013001e00fc013878f0f26155c2af895b11d2444c37c89091ac601c48704039a076006c2878625005e248c008800f0026050c01c88b513b224c43e9851112ee25d447f859703121afc5bd8957173e286403789090f3a35dc481835907ce2562037c6510022004c007803f004e01ba0c4c9230ca20044009800f007e009c340904700df1be4889402fa076006c0a1802f121a1b74312874f1ed63ecc5e5402f8022003c009849d207600bc24b8906805f01bc0208011001e004c01f916512121b8c2a2903b0036050c01c88b5005e1894726818f031233342218cd712f225ec4a7892121461e247a0866505f220da0c4c6250dc6151446588d1119e2f3c48f894d0fb63d048518bd30f121e045af8188831f18cc465853880df0044009800f007e459448486e30a8a40ec00d8143007222d43128e4d05ee01bc319847312322524465818f1e823c2c8518e2085ef40ec00d86250022004c007904d007e459472687d30022003c00989090dc6151481d801b028600e445a802f12ee25e44bd88ff129e24848518bd31e82197c17b87fd1c3e24442f9504d8022003c009803f22ca242437185452076006c0a18039116a00bc2ab84450c4a393421287d312ee25e44bd88f3119e23fc4a789211c26333417b865ca007087c1ae830b01de451c7ebcd051ea5361e3da8d628287003c00880131e2a361c00d904d1246050c2d8900307d1050e0a187a91e29050e844904d1246050c0098011001e361c00d85b10b6a0fa448789550c0a09642c181371ff23f5a844d04d1246004c008800f1b0e006c2d883e920063c52826cf150022004c007803f004e413484487a3222638b46b150899ac6050c78a87b30026004400787a513b200fc2d2801b0c9e42241f485b3121e38ac4ac50898c0a42242c1504d9e2a2564824cbeb1ac5050e0088013001e009c4ec895b2076006c2d585af07d2243c8248143037e2562824c011001e004c78a895b2076006c2d7890f0712256281dc013001e00446c350038fc6358a2ebc5830bae10d27fac4771ed62572778c5870a0216126d5c59f034e14b24cfd1370a5a069c2d241218bc615646338e1d222a45f464d86b90b1a04845768a6314fe15143f0861f00823b2448e891b1232233c4718bcf199a12ac2e684410872144c24188c511b233bc26941e5817e15e2090c5e30f3615646338e1d222a3fd470e8c9b0bc61e6c2ac8c67222a296453a87e10c3e40ec330865f035e150c29e8ad106fa048455381e507ae267c4bb88f30af202cc801499f8fc21f5a0f2c37d18062fdc11f8d8082432b440d5861f0fc2279c513899f024225d44fc87d7157a0f5c6d5412186c206b430f87e10bc61e6c2ac8bd90aea15e421f80b70242079404f897710d6099c13182fb05f23bc281dc61f0fc2279c51385e30f36156448e891b123223cc5e785750af210fc04fc09f0fa5400e86f8af49feb11142ba8bd912361f847f1c61f19f5310e22286e70b72151462187429ad30e0c7c580d71ec205040a287e51ad13f261c18be71d52066c89c4f77891e346c0b185271f853d466078f499eee1b3a746cb45092608e43788eeb22da3d4401e8d991bd2445a5d6c3751bb91d6e266875b0e2d27f63f487ac88eb1af435f847508e227f45a4814d0ace2eb45af4bf597ea187c746897a97eb2acc3f0874f1e910b365fa82cc9f671e4c6a34f8da29a0b9a7b0cf8b1ef22d0c76c8f578a02184a7a1c27114c53c7e5948ee18c3e2c7a6c0c96d01563602095c84502553b5e4678ccc9d3b11b478f4df98c4a316c5d980c499d718b4062482f99d620bc57b4c6398c62aea1a3cdfb18120d1a6eacaf5088a2cc26d2c4450fe1355e06e81810f9d33ae4178da499ab01dc09646b7934a2e74041851a860f2abc30f8aac821316142c3850108ca005c2178df9021e069c2d040db99d61f0435b8cd51c8233ac3d583750fc6355c084804b06b62f543f287df0b0616143d98dd50da210bc24a846500c6019406d8f610c32192c040830704fe084c3da87b11aea35b44bb889b154a0d041ed8aba8da316942d081a70da137561358e9d1baa119274ec06300ca036c00a820e8d6f335467586b708c2116474e85851dae080c0fc8067019e361a76bc7bf0d613a766c887cb2209355e66a87ab06ea39046758d570d6e117c4d287c10b0a3a4e64b851a8d6f335467585831b221f2c35b4d5799aa1eac1ba8ceb0fca1f7c74985a50b4611b430c87b5196625dc6878d57158e25745644d5798c62b746ab8ada9d27038c66a87ab06ea0d6c67587e50fbe1ec43da8d0da09e34346edcd9b157534364bb889b2221335667586fb0dfe1bd466a86d50fc61f943ef8d0d1b22160c2c280d500ce140c01687b1209e2b4456c8ddb12922f3c6954d0d8daa1f8c3f287df1a1a168430c87b1209e412c4bc894f15a22b646edcadb19a2368e3928ade9a8b17842c14d0d80ca18d46864d2b8fa60a261448ad899ab33ac66a8d0d8f82160a66ac6f519d61e8c37f86fb134a33546868d2b1b221f346534d2b99d61f9437f87a30dea2694085810d1a5616843f1858501b235146568d85994e019a6a2c50308aa) (q (ReplayFast.packedGroup 6 0x1ec458248a9917222a26e1c78d225136de00c8e629b5f16f46664c6b9dd61b3c7319017202100be1bb8ea9143a31ac01747518fc6382a286c6d70ea214343c0489786ba0c2c63b889716cd36ae5ba8cfe99430c4c6508dfa9b1316542cc861b13a9060e06a81830b09361e24a91370b41126e041808507e5071e02386ff2056378400b81c70106126c88948778d0210fc22380251a1e1564630874f12ba21ec36087d303a225d44bc88e31282253c40585cd12ce029c28987f710ee236c269872514722e146588b8a80df2cac3cd806e9b0b1fa43f18ae282c71f7c4778bd9179e246c67d8ad10fa642f43a4816280df2bbc0378b2a9ac71d3c7394a4194822f6448d903e9a831e7c56e8aa515be1a2418581d69a432fd42c28efd019f033c03d4d018616447266bce77166d20fe1b58ecf0102069441f4c9d82f6070a171cfc501020b8a638c5a10c7e31a62d28dab0b41302e5888a690b6a2bca5facf751f810b6e2c282db1f092f4635886af040e11840334b9581b2181c2c2498d8e9a299a3b4c4ff0e890e4684790a1131a16942d081a70c7e0e44007810f1e6a1da48958fa113b30d945704669959a1ed459e439192b22e5437b8049131a42842d085a5034e005c4ec810b002a2dec5348b030b722c9c3348b3d17a20abc1e1839097a31f3c15787e7072119a664e866909752e564c690a1133f267c2d04b7f834e14b24ecd0a1131a16944ac85a1034e27645bdc6ef0a5927664ec90a1131a16942d081a712b22dec37b852c96f7042c00a83911b01276600a90a1131a16942d081a712b22764024852d0dde28645bd85031b5d2dee055904294330b04105452da26e14b24ecc01506f204bc4ec87410de23e0a4ecd0a1131a16942d081a71f9e1b2c36986f7046e18dc4f4498da142123c4acca69160616ec57949578dea0de43d549558c3e2baa498c6f51c811ce62ac8b1c89f308cc0ef412f8f621efc09742699fbe1b2c82a8fc283e32c440388b1c825f0de40f883c304d208e47e38fcd21be42ac0978d1504ee1072134c925126209a4378812706f207c401d83c319220ccc05980c9058207dc13b807b0e8a13e46ac85030f6610d42368fdf057638042a48b1116ca2c0a134c26907863d8a134c3c306f21ed413441f1878624941bc87bf12aa324419980cd01561ce47ec87b503e209a64ab8959082a0c04134895b8d9a3bac3b7495983360fdc8964957883a105c1348cb90d9925561e18379066a249406e87b112aa1bc46a1495587860de43d883351f06350c06e41f18f6624c410283c306f2092c36a86f704ee10541eb8127063a291c4df8b2f14d22adc59c8b1d16062b3457985bb0d060c4c0f84947955a178c55749318dea19ee3f28bfe80fb1f9c0db867b082d01ee03d807c924b01fc491c5030a0a160a03fc3791bde0f046c2407d80fe01f4007491194d22c7455b8acd162218b42af8db6921f06fc6dc41cd818216ec0f6835d06162e645e881cc90a718b458f471b8fce2fbc20b421596621b9454341b19c7625ec490862d0ca221742af897511c6132c4a088a50e9a0c4c1ed80f501e60e9c0d885e50b8e1c7438d868f0d221ca471a41b18b9a198410a84cf03621ca44298f1d0e3124361b48ea89213160c2c2845b01b2019a483c2131a311cb66828e1e84870764121472b81ae09620f8c55912c631a4222885110f61cac39683ab18e22dac45383a10bd62e540e581f09207336c5d98e1e91d345b47468239168a2dfc0d2835491c31c3c2e648b586ea1bec6cf4837806600d47a989da812b157c04a47db954e0f9655484ed155a20dc5578ab30e9e1b7455c83e50fb60b1455548378a8a1f842f185b717e91fc60f6879d0c0a09642c180b3086e2382162c5590c5a0b121f2c7e30f6a127455987a50f521b543ed83e50b763a923edc6891c650f96551856909da2ab42ac8ab307ca1d3c35e8933154a35f486b8a8887cb1f8c3d4856909da2ab42ac8aa708da1f6c55883e515120df455243e58fc61ed455187a50df629bc3d4835b0f3e35dc41e8aa507ca39b23edc6950fb502be31680ae8fb72a9c558844515661b64340856909da2ab42ac87e30f4a1ea46c4870314a60e042dd8a890f62030488487f08c671fa43d745f398160c9224bc5db1549113e1be8bea87d3111452c42f786d60cd213ac79b0a8a3a3a037c06f19f5063e24786f3169e050e6fb911280df201467a402f98963f2450e810504ea113c2d3402795da1c94578401b9b862bf2009cbd91db5003e0078f148023363c3e7400f8286004c008800f2076006c017806f121a1f843a783e912b225543d889250d12009c4fe89230dba2f2c49c88831e363502013c0110026003c01789590fbe34840138bc112ad009e008800f002601bc48686df005e25543f083e912b21ec44928947143240ec00d8027067a340410f835d1ed224ec48788a11e8d0626434893304be1ddc7a5406f8022004c00789550f622632017c02f12b100fe1c087a8805f00bc1f48011001e004c01f8e2d12a900fe81d801b005e0fa43f48011001e004c01f8d7d1c9a412450c835b070e0dc41c48d211d2e243c077806f1246400c486916512121e746128d87120501c670f862d1cf101be36a80130022003c70e86f9121a242410f8f5d1e9500f62af862d1a8d00e60f68c7c805f00bc4918011001e) (ReplayFast.packedGroup 6 0x2ac71690648ad703bc1b08cf71a0a3c820e3c4eb0f3e02ac549807514a216bc832878f038e36a43d88a890f6a2a2c5c683db10ba0fe63168666858b43ec65d41c789d61e7c05587ed20c901d6055906509d61e7c03a8a6d0df60fe454b82c5038d0fe63f190c8838f13ac3cf8a9309da2a543168e3d15360e2c832878f0ca216ac3f080711a8e038c65a81c70fca378a162c4eb0f3e02ac03a893114d901d608a84eb0f3e02ac54990650f1e0b14544897f0ea201d454b82bb196a1f843128d4715361bb45df8a8c858b02ac275879f15260fe465a86e90f1a15ac54d84ed1c7a0b1454a456b815613ac3cf856b18010fe605584eb0f3e1be41fc842915190fe612584eb0f3e2a6c36f84eb0f3e13b454a8a9b067a1e3471e862d09ee24dc4bc87d30fc22a348618a96830b344c67f40ab815606146ef825586fa2b8a0d8c6f9219906164fa83f9117202ac57a83f9030a2c4c0d8825514d620242758a8700821ba42d6878f15723d44077836108da1664480890511a221142b984a887f302ac0c28b1303622bd43c8878d166e0fe48378ab9190629ac025859b1f4e2a1a1fcc4eb09da2c7c59b85ad0fbe00f2134c61b12a106160558ae309d602ac57a81b1189629ac2dd8d7d165230cc0c28b3704d213d47708ec9123a24644678bcf0fa61d246078bcd08da08147f586e9150d09a60558af513ea2a1c37481b106fa1eec05584eb15ea35f40c28b37165215146198c4b14d616ec12a824b07f23b043db820716761d3435487d507ae30844e58351021a09a403d8faf193a115c48946a992ee25e4467894f199a1e0421b913c87f3092c6258f51211611b47f488cb0f6e2f3c4c48b3a830b1ae42768184836302ac57a86ed09da2cdc0b2818589d62ca4069c4f518663b8474140ab8f6a034c0c283f90dda1bec05584ed009a319c3f287e31f921ec40d843f9901219ec0c28c4b07f1061606987b50df213bc6ef8e2d06b60df4756836b0d521f7c3d985270286122c3d88d0d01c6168c32581a3033a1be44f58e330f861f043df8ef30309050e0a185a08a4f1be468d848f1e56149c88943f98f6602ac71687b50f621aa43ef8ad909d62b5c2f1861f07f22b42354c0ab0f4906c627590cf15b206c42f18ad684ab006486540ab8df602ac1b587b106fa0d6c3da8aa518c613ac3cd879115be3b345398b7521f102ae5f480aa836340b46318254815706c4055425589d61e3482790f312ee25ec687892115b22b4456e8cfb176a33fc18340ab8df61be437686d501a61ed43d889ef07861f9464883330d521f3c12a85e10156316c3f08a61155e2b1453e8f8120b60d841ed8df298b7413c3c88c5b14c22abc5628a7d1f020d841ed8d1898b713b427587db18b628241fc897715de343c73d4c5b8c32187c2d48ac316322c6c23683db02b10fe61fc8a08976b13ac5408a7b14ea187c74149ef8f621bb437d87b5205a318c87989771a1e26c656e8289a1f22b7a0d8c1b1185109561988d5683631bb427686f90fbe1f9414484eb15b22b5c56e85e31d062b42069c1b106d6034c12a89b10dda1bec41f8ecf022230a405589ee936320240d840d383620dac4d885f1176a034c06488eb00f627ac357845700cd2ed61b5906f13df1f0c19a49b19e1606c45e180750dda13b44d849d58d7e2b724d8ce01205a1ec412dd04b12ee343c2ee41b183620e0c5f581b109de3c2c8168ad515b22b4427586250f6a318c62d897b124233ec2f187b315ad06c678587b504b606c48168c6315b2189462d899d92ee23fc88741b184b63c2c80087b50f1e0df41e187e50f661ec470081b105aa29845578ac507b621765da8cf68363380480084eb0f3e1e3c3f08a0912ee25d44bd88ff114a238c4a08921133a19746c489b10d1a21745e489d508da178c2658e0f0cc214f40d584171972303c82781b1156a3a3c1d941b18fc21e3c67b90a7196206c212dcf0b0f6a13ac3cf878f13de28bc4d38b0915821f843d987b104b6380458785e319de1d3478ac975114a238c4a084cb0b9a3a3c75384cd076515ce2b981289e171f8c3d48e2d1afa1be437689f50f221e341b5838322953b6e6be8ad699d31bec6744ea586fa377a74bc0610c212dd65ba8b6687672d7c791881911621e441d983a302963682747c78d0e520a2c38c4da18f22204440c8e51103a22c414683b3074100463f3836506661aa410380109ae7034c1b483349a630f0c3f387cf13d6363a066c0cd00f527ae39f918089d713ac56948b987063002275cb0309d622e44f5906516b71f945db49eb960613ac45c86ed06fa34c245ccb0302e740e422781728a5732ec6998b5689d72c0c56984eb1ae62bec57f8e8f14ee1b7c2768af911722c043f0861f1f3a14ac1b88ddf1d4a05ca4d1c0e300e113ae5818ad31b422c0c57f84ed15f23a3c45c90ed15a635cc57d863b0f522b9453b86df11722c044d189eb0f221e341ad838906fa0dc452d911516b62a44554852b0082188c7d48471126624e449d894111a61b144508ea704c60d146e881e301ce13aa6b9caff1d1e29dc45c8b010fd22c143da87a9186a0d6c55490931f522dd46b94e8f9d1e05cc74b803e9d4b30a474bd0390fca2b4a747c9f520ca2b4c73cc7e5182139de5ae83329cdb34141384e4d882e107417083049c671be40894de18f1a2f2c6898e729173)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36c73c826b09da2b5c37d8e411cf2295c73c826b13ea178c54681631b5235025e6c6fb1c5a39e456c4bb5a0da2a325a5c55915ad296e30f8db082c7178c30f816293b3299c58d90e3153925fe5328b1916463f9c54d42e384662eba135c7b51cf209ac6078f4f0f622762135c6fb1c5a2b6406d86fb1c82123c2498b8703c2081413584951aa6012c171835b06ea35d43d88a5b12fe41e252dc6fb1c5a40b24bfc88b179e1d244bf8ade84d7123c06d86fb09262e1c1358ddc93df2b0c55f8a5521c62a2a4ecd0750b4125fe6778ddb0c3e1eec56b4951899a3e4a489c7b10fc22c9246fca550b7a2b1245cc79d061a21f2455c47719e232da454c62d14f521e61ed8ca090bb18245f7480d86fa0f0c19947ed9632156457f474395d2156457246d1962e156457e46ad94f6156453b46a98b42169436881a70a36161a349c7b51ae9199e3d88d028b4f0f6c5b4459b956a2b2c541856b14cd02c6058807a8b333b9c54c41a187b606822b8c80d162d14ce379848f169e14cc634453f951e1d0c54845158a2a0a4443c88df00e618c464044f78b063fe431a44af950e1f8453e84af09d718fc89944af8fbe1f8453e8e1d176e326c53f8a7514e635f47158c350f6229b45378a830f3a0c2c34187250e9a12bc30c863914f62e3c53b86050b061ed421b8a711a3a0f461ed83d0895f1ec454187250d0629d47bf81b7189a1ecc12c8a7b171e29da23ac3531862066464e43e9837e19fa03ac3e914b5004603a8b3d0f621ed403a8b390e9a00441fcce151639071e3a68d34824f3d2436540a9874e22a42e9401180ea13ac0088b270fc22b3450389bf148e1e7c3c785e30c3e3c543e9401180ea2cf400887b51599004600884eb00ea1e7c54f8b3d024e02a435a82071b1e2b84056c3c301571f9c3e740a980ea13ac3cf8a9f167a049c47580a907ae0f6c5708ab70fce06f461840a980ea049c59e88eb0c16057439180a916721d3405687df15c206f4055897507f102ae03a8b3d024e23ac0ae872301522ce43a6878d114a250474780ab0e2d02b603a80a916721d343c68989225225d445289411d1e02ae03a84eb01522ce43cf8b3d140e26fc52387b3163a133426483b2802313ac03a8127167a1e7c54f80110156363c0548b390e9a281c4df8a47038e2c7405688a7128625dc7478ea70fba12bc31788eb02ba0eca008c3db00222b8455b8d3107860d943568332815b02b403a84eb167a02ac6c7879f153e049c0548b390e9a1e3457083c30fce1f3c39188eb0e2e06f44a2897907f31f7430c867882e71bbc7e140ad913601d427581c7163a1e7c54f8b3d024e02b40b986ab1a622b820b9c07509d6071c58e889b015a02a459c84c9099e23cc59e80ab1b1e10dc3cf8a9f024e1d3450389bf148e1e4435883f900ce117422b8011095e25d445289411d1e11d41478e3507460eac0b944af93122b843ef83c30f9d11d62758075140e26fc523879f153e1e441d083a708ea0eac71a895903922d2c03d401187b62b8455b83c3002111d6275879f00ea2a7c3c883a1074e0eac2e390b30aed0fe644d80ad00ea13ac59e80ab1b1e1e7c54f83cb02e502b603a84eb01522ce426684cf01561e7c54f8b3d024e281c4df8a470f221cf43568cad15c2409455b833307aa0f6c1ad837914d23c841a08a850052039c05641c780ea3852055c4eb0f3e01d454f8b3d024e1cfc4f580ab005a2c72055c4eb0f3e01d454f8b3d0792049c39f80ab02e71f3c06ec7e715c102ae275879f00ea2a7c59e812713d60f24103833301560dec57040ab89d601d4093879f153e081c59e83c906720ccc0558a8500c21e3c5348ecb01ba114c25780151c2e2c44850862d0ad6045e4ec8ab681571bf41bf8eca815308bc03ac07509d61e6c56d817300eb02ac83284eb0f3e02a403a8a5109ae2a32054c4eb0f3e02ac832853f09d61e7c05580a9152e1f844be90650d261f4a054c93b01564194275879f0f1a1f8c71686d50dda1bec3d48a9b1c7a393c27b407589d61e7c05590650f22228403a87df0fc22a3454b8c110f6a38b45368a8b0dda1ea45e08a9b06b639ac5444075838e13ac3cf80ab20ca045c03a8693152d01d630c807509d61e7c055898f142e275c83287e30f6a38b45db8a8b0daa1be437d8009153638f465a8a6d0f622a5454e86310c5e02a45a88e46815313ac3c8897712ea343c4a08561111a3fec7478ea708da11c45a485a701c602a20e3c0ab20ca13ac3cf85b90b762a5c65a81c18df238b208bc4eb0f3e02ac8328667108a13ac3cf80ab131e285c4eb90650f1a045c2b885e30bd62a5c3f187b51c5a2a2c36a86ed0df21bec3d48a9b1c7a32d453687b106b61f4c0208a9d12ee25d409681291f3a343c4718941030e08747478474822f22ac275879f015641943c787b1153a2e34677897511c625042e685cf099a045c3da8a8a822f3a9c275879f131e285c4eb8e8f029605246d04075815641943d884eb0f3e02ac1fc8a970ae6070454e8075038e01245498a510b5e41943c787e119760b144bb897b11e623fc490859508da1ecc54a85e31c1e3b243308537196a045c8bc84bc8ae7189454941c189d61e7c0558a9300ea29442d7878f0f1a07021fcc0ab20ca1ec4275879f15260fe4275879f01561e3c549807514a216bc3c6857303831bb437c81c08ae7) (q (ReplayFast.packedGroup 6 0xf6c24a8493192a3fbc88682130466003c6fd8f2d06b6168c7c181a3153e02c41af80cb14d132563b78de91f92325403d82da9f931dbc6f480810cd20c4c54f8b3d0f663f242d1864b04b2033c475910517e93f26071901d06860d7c5344fc595e61ba454286dd166a453c36a8c5d1f023a34298912a9f83069c7e7416f82de3efe1178b388217042c0584fb386da367a0b7c7091f662c440b7862d07f13ece36a8f6d168232945a791371f8505be36a816f156e3db436a8b4113ba3e4e6cf83b386da2b820b7c6d50cd20fe467789751282238c452897702de3db4597416f8abe0f6c189874d137e281c5238683170a2e8443d828b1962132426685c70f3a0e8c0b783b29f032cd436a86e913921b3a7b1c5510a463d3e31f85a08cd7119c67743b78c063dd4335866d076d335666a85789d0715145944e4f8042393a005c79b00151b6e6cc86da824315a40904d698f3a35a2740c7e11d05062636b818883af1e7c0eb4cb78b1a32da6fcc5ab1bf11436340850c983f189460f40ff967e03fa057c689015d386619e8e8099eb0c2c70c451d803214722d3c3130b4d1d6e344875a979b1e6c67a41558b7243c20a9c6d7204d034636b916e80f7034403d410f82aa01ea085c15300f5037e085807a818f031c03d40cb819601ea064c0c900f5026e04d807a802f005c06f4015802a043a088c01502211cd601085570ad20044012857a8c0f34cc66841798c0e16140bc8bcc84ab1cd447386fb04aa1edc3998e411e9e3d8c5508b1f160a2ca453590e311de3da65e78cd79dc2335a7b1c7df18222b8a7a7c8e70df61ccc8624f35a23e2c1239ac8e70df609546858f4f0e6a39042158bad134a2e2c30385850d6e146c32085a08e6b239c10888e71e9e342c39a87331ec63cd45714f6391ce3d3c3db873318663d72418c6dd10613d7659b8b1f15ea29ac58985b500793d3e37d8f6c91cf239c3998ae291cf342c4738f4906e23d3a6f0cde116253d3e4e886a70f553d2647387331e921f7c5e08ae29e93004439982551e2b1ee483d48e78e6609547a488e71e2a3ca637c8bb091cf3d2439987b704aa433c59b8aa115722a1c3a7830b06ba087c5b3889d113624dc4bb86c30fba11b4794861911cd3c565508b3715722a1c3a78f149e931ccc7a3c7b921153cd63f486071e3b06f451a4f1586160d748914f0b95ae156456944b3a22a12cc57d4ef3821a0d4a773ccd115a13b9637c8f6c996f42a484f8597196e03bc52c4d218c0e3482760ca5714e60d845524ead8c5a2b5230bca610c3e297a12ac73304aa185c753c2550f5539ee5678ab916262a1c2b58a6a85c3107417084169cdb387421487ea91bf237c55e49cb93963d6c03d4e698e9e30cc594900f16262bd47348f6b21b136ee48a82f91b7539ae03088eb04061bf435842e185c23eea6b2c45508692616378812f19291b6e0828377009a35947e4902a8ce7035c1c1804d1f162d0c339898508c233f47df83368ce719cc63343b981ae0ee201cc30b0d020d7436d8038848f07641234e4f8b9e17340b0842316b1391e1e583349be73db46354d69861607b4772467387063b646b486731a5d379e00c84931ea1241e379848f1c3a315c36787df0e92241a6ccc3771d722d1c6f389cb1b31379e5a384951d7206a48814d999fbe167c6cc4de397be33e2299c6f30a6536863db83bc9717036c6c4487391762304439881d0fde01645c586211343159c26543bf89da1eac8a687b30f523e343f58ddf1bba0efc3ef86d513421eec0048fff0c323ff421583eb1fca084c80d49a18daa268449b8979138a18646a6c7bb001126863d99080877f13b43d5914d0b0617fc3d987a90b221fac1df8207066516462768f8d077a1c0a28fc0d71a990ef628f8d310f6641143a08da10b221b5437f802d05ce2ca44d090670702413c57a8cd112922f3c4e286190b060ef400449a185ce26825c4cdb108ce22322c8c7b31a621d046d0851f0f560e041ba906715422ae41858b8905ce041c21b859116252e263d98d8893431ecc59490451a062e245984591a08a340c59d8b3113422cdc36b90051882164461e4da18fbe30cc57182e7070e00b43d741078bea18e47208bd5020d36263d28cab8f560e1c3f54b898f6630cc2b485bf171232ac8074b89966e1b5c4d08b3b138a40144bb897512f2343c4a0894f0a1a2e22655c7b3166e1b5c4d08b3b0ad216fc30c80930b4211b44ae8c411266343c4a0894d171345643c085451711119e30c8466880732ac2018fcc841f1bd41ba820e976b2ed455249c1955e1894555451f801a0e1c28f45338a66315a107c9c119560ae41074d578fbe3872698c51f070e36243f48d571a9234c26c4cc1309d9355e27687b30fbe304c5714d4193fa2b8a698c7b32081343620e8415033639d2678c98915bd32e63f08afa996b2c3c5338e6d20ed32865368cc5153932463f48b289907322434e426b8bc609aa640cabf14aa2af45388be5158d06de04181b70c823dfa62dca57151a0d8c5394c4d8022379a4ecc9d9164930c65578a7d076a2c9229fc53f153127664ec8b00979b3f6c33c4b4b94ce42945324a77802229dc5808aff198a2aa2135c61f1481058e3d880db1cf22b4c06d8e7904d613b45a586fb1c82036c73c826b09da27d40b18bcd151a295c8718ad682c71bec7168e7915b2) (ReplayFast.packedGroup 6 0x35f452a88df158230242da8583086e01045ca8585187e02cc29b856d0251237e6be8583172a30fc430c4fb1ec5217e005814f157e1e9437a8a710f520d6c5db8ac70bc22a2c6ba8e090f3a1614059832911222dac3b689bc8e73002c55d8acf0fca387455d814f157e2b3c3f28e2b14aa2b143d985e10f622b2c39c8a71157a44fc46f854510be333421b858290bf1d34561861f0fc225c446547399576002c1c386f5177e2b3a337c1d90411053e0a785e30cdd053e39c814f158919be3378ace80ef15a4008857b00ee04a239cc00b0e721bcc37686f515162aec56785690f66135c5618559190120ce24786390b411ce65678e2d1589002e0058aba85272d9c3ca8cfe8017002c39c883310ca002c39c86f9052613b45648ac510be0d6c1b8837d070e2a8c6ba89ef14e2012447786df043e2e5c5a989a902861d3c23686c290bf002c6ef87398e722aea134c5e304d11ce65648abd0e722b0423b8293157e16b42768ac319d62b2439c8abd0dba218239ccac9157a1b741498abf09da2b0c2ac801100161ce456287e91afa30447158a8b178229c452a836301822a8c6ba80410b76087c0c9825d198a07840718acb0b4a168c7a4892d0d691ce65648293157e13b4561848d8bc6187c74042938526123235dc0df134912fe26184bf0a46439c632448d957612340058abb0d76217c72546bb97a22b145648a4514e22a8c5458abb0e7229541ae86df043e2af435d88df0a8a10ac21b89a5199a038c5aa88ca97a32b245228a7115462a2c55d873914aa002c3f48e4b157a400c560842b036e269428d8259159d29165228387157529166ee800a937b43fc56549a9843e30241a247f1886e10aa005cacf0cde2b3c4d48ac51592002c55d8ac7186a35f45458d7517d60d6c1c387f114e126a65648acf0e9e2b1c36b861f0fc21f4c4bb89791a1e253c55d87e50f622b2c3928cd1157a2f043d68ed0933f187c2f185590dae1f846b1897711e621dc2ba400b80162a8c149cabb06e20a4a425cc351575053e6be8aba80172b242768ac310ca2b1c0088abf14aa053c00545b9891a2aea0a7c33d157e2b1c55d86d7159e1ec45658725091a2a2c6ba8f1712c629c44fe8abc80172b143f0833d158a187c5648681132e277c7d185b90c3e178c2ac897712ea25ec00588e3137a2484425880b02aa0a040a748658e722aea430c901126e2b3c3d88d4e90bf1f94567473989ae2b3a35dc7e1157a2b042d88acf007a19be3d98ac28bff1e5435d834489f31f3c0bf8c230aa2020c29290ae8457079c1158a44896306fc1b7841a89431b8c39881eb1d8508d650e8eb9046a18da246c37d052510ce2bf804907f3387468d86f3091e050c33785a087ab1f8c567429397d62b3a140c62b1df5067e378819f19bd08ae3c987970add068e432822a8197035447586af08c21164065806682f71ac45e8820701b2161430785ff0f7905be0fc84f881f31b54334816f002203e4597914f168227740bd8b1105020c4c1ed83f913521a0c7df417b891e315c3908baf0e922adc1098b5112ee226c6928f1081f305bc58186d50cd203e454286df0dd22cd457981a3167a1ec43d989eb16722c74089874d00c605ec55b83db16a225dc44d82931622123c09386cf0be2084c79242938e9a2d444bb88ff0c5a43ac53483d515c105ee579817b15c108be2478c7082f727ac08983cb00c60d9481290df0be205ec06682e108a61efc8c441a380223eac33440f982de2c0c00886d501f22cd436e8af3045e2cd43a7866916721a240d18d8d06f20d9c55b8d9b062625dc59e887b0f661ce20d1cb3516721a243a78669153e2cf43d98b1d0ab23ed430c8dfd15c239ac651811281f3092c34a816f1606004436a8669137e281c52386b901f21b3c3658b45042608dc3a48ab716a20c4c1ed897712ea3464479889b11fe22941ad8f111f06038c54f822f16723f0c83a8b3d1c5e14242d487b3162220bc58e862d135203d407986910fee1fbc410893d051a1bac1d085ad063e0314250857a81f308bc35c824b0d2a05bc58180110daa19a44df8a0716721d3407c849d091e1bac588893d0aae068c140cf93156d068e42f8489091a092c18983db16a225dc44d8e2f10f61a443f7843301360d6c7cf81f9046612c414040f996721d3435c824b02de2c0c00886d50cd226fc503851d034616342498fc5170e026c55b81e1040a0c4c1ed8b51153e25dc4ba888f113638bc45288e31a022cf43d98b1d0ab2435c34887f3106a218414980f91e22084c11582c712b50a4e318814b052510ce35c8c851a321dbc163822a83472bcc59c874d08da19a458885ad03462adc5a8897711fe33ac1fc41a38d72092c62e89c91b3e14c44ad83731b2d05be36a816f15e6453c36e86e9166a2a140d1899f18ba27247c08d9f0a62398c1b99017086634ec38f8de992b6365e8958f4d06b1267e3348393156e0f6c4cf846d045e2ce43a687d512ee23fc70a8b1115e62c743de855f0c5a365c2ca8a69206e325612c860501aa3bf44758bf50197454c065499f8cd20f6c1898b110d9e1b2c7ee82130e9234645a8835b12ee3e0c44d8a9f1e2229240718a69045e19a41c98fc3167a020c29487b31caa032c2c280b10c1e056a0d1c16f15e61ba454286dd166a453c36a822f1f8a2adc4cf8b390e9a19a45a889771136))) (q (ReplayFast.packedGroup 6 0x2c7c27687bb227643bc83d47758df21de43ba831715f51de6328831716091a1e24e85690ab200443bc86510fc2187c3438e6d0efe2cec59b830b1ccd1de637c8b290eeb430c571468789de2a82342cc311645166e3f48c10862f392c2cd83170fd5166e7258ddf0fd60e1c02484be82731be422f87ab0272161a076c0ed01d22dc20cdc7e506fa0f0c20a841d0336395c0e142838b760a0a29ac0c511fa2f6467944f796161e7454944a98d66076475842d587121eaa141c0c11b4909863a68b3b1cfe017c40c8e7f0fca38ac4c6904f05aa206473f87e51c561ecc14186f322621bb474f86f50e9a0984587862d0b6a12a41b88c350f6a11d44898b8d0f3a42b2254cb0f0fca38ac3da859a84c3206473f82d504c2413c3768e9f0de605d4489844f171a1e74254416982d2387a16ac8190f660a0c82786ed0de61e3c2ac855f19b21d34587817505aa1f8473f84a98dea113c3da90ac85071d3458d426199b20984545874d0506299a250c30d0f6a002a141d04f0dda3a7c3798af10dea2a0c3ca88190daa16ec5f28b8d0f6a002c1898ab506d60a0c1e18e7e84c33364008904f0dda3a7c37986f510321ecc55d8b8d15161d3450189bb14862c6c5418af114ce11142dd826112522f6447284a10af61a1434380b70fee15d405f85e91029098682786f515061bcc5788a8b14ce01042dd86ed1d3e111440c87b316361b543a48869119a12b425487790eea11b45c7853509ee084c1b08261156a39fc0f083c319a52aee66c904f0dda3a7c37986f50e9a2a0c5788be514ce2a2e40c84d71cfd29c656d8a7315be2b6452b8c4315a529165748af114ea2bb45738027154e2a3c2af8a4494ab2c5453e8b2516422abc54b855f0e4a29163418d6893df2a545288a8911bf09c446ecd0516d111d623a866d07da3272448c5b51c3d21262de861b1e822122430c55f1add20663a68b3a8a3f0e0c7c5851e8f471bb46f34777955e0b545a847738dda1aba363cd71123919f63a68ba08cdb0f0c17083328caf1bb437c842a8c1f0cdc1038b910669180e6b18d1318c112fe22f86f9097d170e66684ab086e11b44e882970b0d148e23b85b51bd913de3a4877911ba1b4a1dbc3b705ff36441e482fe876f0edc475840f81b20f2c74c43b78b06161406c8461195a019c3e7820713d60ccc3d18ae085ff364410383391b22081c30788eb0b021ad204cc0650e7a026215fcbbd02062dec2d0429998021ea43f1906682eb361409a81750b4216943208299057e146c40c429982ea16843208c350cfa0a5214bc9cd00b6385a14ac1350b06161479c867f1ff23d8a0bac7a5026a195c0ba8c35115e3ce433e84f682eb1ea41ad87a50daa04f409a80b3052a10dc2178ecb0c6a1adc744806300ca3fe427d86f5092a1b1c36489ef187e18643208175081e101c00782f10f9e0a1c83382970f7241145988d1d124e2e0489a8b3a852f419c83d8d7520ce12bc5988aa1211608f4194889111162dac5e785c30ee61f7214ac0b30f520d6c3d286d5027a04d421582e70b06274437a84950d8e124c3648f750c0a016c1c69099036e168c0078619076e0bfc3de829505e20f5c0b684af1aea419c5988aa114d62bd411e804106522244445886d179e099c3bb87dc827b04d409e87a50f52237c61483810c063dd43028703057e18d424986c90b0e01ec197829705310afe2d085a50c8206ee28d90c108ca161a09ec7e302c904d609a8c670fc604f209ac253026a04f43f187510f5235740dd87b51aea2a3456d8a730f621ecc56f8f0b0c9106ee3f182590c0a04dc33f88610b0504f61298ae2826b04d471690c4826b36143768211009a38ac09a85a30b4a18fc5ce84990032148c09e81bb0cda291435a8b63057e1f3c5714a4591d62b8a09ec13d0cfe060400b867d8c0a2b8a291c55109fe01945b141358f5204d452286191efe19f429185a0948b38ac3768e0b01c629143da8ae2948b1ea41ad800b18c62b8c3d8904f0fba25dc44d8f2115491d4e3a990dc93df019c7ba867509f6160a4efc46d072d138e495887b09c60c2c55a49bd843e2ddc67f49a9995215424cbc681088a2fb445c49718f622ae202ac05514a20d84544492d94be030457c48e99a6639ca458c4371a8922be3208cce915b0da467e4865861630742ed485f869e1b4a425c07f1e1a0db45fb8f5b021a037c007849108aa30da423cd17190d206630185848863010466a4315862a10c2319c5a50b42040c29645b987d60fb400744c79fa224321e9c00b15990ee63f18e1c87630dd4474432586e218ca0a7ce1d091e1fa40a1804900570e1c006400b9576219452a85b91516053c0058acf0fca1ecc3d88e1d18262b0c5658abd227e29c4020836307722b1c704879d0e4a1db4493892f125222dc36288951296098c13382fb005630d45ab8ac480572a2c1b18997143e277c5518d75042e0c9419480bd016a0ec445688b1115e211c3f78819031a131c01543b980162d6c56741c59262050689d867282030dac4b489311c16035c1dc8d07009a050415f8f8b1a5e0404033840d038a1f8c1e947398e4a14aa2b6c36b06a22e7c0d28f3e87ab0dac11f83d485330b9c7ba87bd03f60a640ef43d586a22e7c0d28110829f1ce4425873907aa2a8c005814f157e1ce42f08e1d0f4a1ea455e86d50dea0d6c538885f0ce6) (q (ReplayFast.packedGroup 6 0x24ec1b389d3006230a44ed403186ce281c63389cf11421b1401a803100660d841a2826306260784413481f927622843628a0706ce00d40188033103e275c67489d3105a098c0f08c2913b60d1418988278016209c4f1482d86ce23c4503481f9276228450383670f520d6c41b837113c51fc631f8eb88ae70dcc6464367940e0bd650587e513c50b3678482031b210afe3f087d285631b544e989ad06c6278c4e784d7141509466508a9a833b013c2ca8b6511fa17a44948bd9188a0ac20bec2391f9a0d9c68a408f8ae62a5a045caa10afe2bd2027ca47009e284c5258a2300f30e1c5f5406d891e0afa035c20500a101a639e80ac80a7035c7b382011f71013e0278a4680a30f0c811404f9446292c5e18a1b009e113c50b404f80f2022c2768a3300d201ac028806d009e014c5dd8a2b0ab20044525830b198a1ec4521408b80d201ac028806d009e014c03c8bbb14961b7c0458a370e9e288c61a87b11afa286c40f8a17043e023c5be90288117292c1288a4b105a022a095c7b104c10236026851f0ce61f94614408b942e023450783630115024675c8be7033a05f2046ca4b09ae288a045c091144e01a4035805100da013c029807917761b7c045808d141e16f41668a2f08561fc44d288d501c604aa048c091146e01a4035805100da013c02980791776292c36f824b0e9e1f844b38949179e287c51d80cd05ea2afc519861f1389287e034806b00a201b4027805300f22eec525874f0dbe259c4a48bcf129a343c125868118c233fc1098a1b147e285c3ce8c25143d28fe6eb8c028123292c0488a17105b113c511409194961f8c0e087a906b601e4028805300d201ac036804f22422eec36f81ed0f6202423f8c82d0fe228fa047c06900d60144036804f00a601e45dd808f01160d748bb465388a2160a03cca4716c60144029806900d601b40278653224201e40f08b710dca0246028806d00a601ac0278069103e023c0488edf10d6253413087250f092dc6028806d00a601ac027806916c6207c329912106b631d436a872514961ecc51987a9011e1f7c3f18a370c3e28e2329c07903c22d8c3298a27148e1bb413086e916e231d476f4b71811e0244435894d0f122dae3ef8bb696d342ec10446538496194c0668a468ca71bbc5b1845f09ba11a47c28f0480f3291c028806d00a601ac027806916c6207c03c87230e4a194c51d407996c6292c1308b6b142e2da403c8e2d146d01e63f0807896d30144036805300d6013c0348b63103e023c04886d50dda1e145b8912080f3292c5b18b6b142e0144036805300d6013c034881f16d22534495876d14761bb403c86b096e332243b64b6b9496291c4068a2296d30144036805300d6013c034881f04c2023c048878712ce1c8c39286d50d6228ea50fc7b5143d2d8e3d88a4a96b7124c36985a11f8216925aaceaf05f92be658f8dc716252b2e18180669593019c7ba8c3a87171abc358846103f2080c690806683070e2c06b8cfd1db23de42c381831ead110e370868908852b1e23b86228163037c0584ac3940e26fc5b84ac196ce087c86a4abd863a0154537835f149d28b61af90d313f1110e23b8be0825b1a7c34e844318f2357c09682ab1021280e50e8cbd1d51271e22889cd0b0d187629e861d0cbd267622880de91cf2d0c2c1858713a2012403d8067090e2af239ac7cf1d420364475451988fe144c28c85cc82d704141ac8241115e003a096c16702d604b21f7ca7b152a0114561414392ee25ec47988ff1242050a187c30f0fa507ae57180a19afa033400883ef0daa1bcc27684ef18662c1459484f51e3e1cd438489c3150e2cc458f8b3713ee335c2ac868112ee25d44bc892b11e6343c43d887711c6253c7c490f70ac215f42e785cd17a607ac21385130142271a39ac0cd07de1bcc27684ef1e3e13d45948b0518661b540088b3116762c7c59b8cd7200a21dc4bb46879dc20832277c37d0fca135c0cd8409878619b41998c9d01023eea1f7c37d0f550f2e27a882f12ee23cc0088579160903360668ea5048d0336066824700220f2c27687bb0a4e40f21e5c0cd07de1a1c02486f91e5213bc1e584088a4f1fa470e44ef819a0fbc1238011160a2c7c59b8ddf0ab20dc41daca8715422cec1da8ab887df1be45d8824709de03341f744ef8df20df42f884b911ce1ac4357820708ba114c1e08a0300cd12e61be8c0088132c7c5828b1314d62cec71d85af12ee23cc47f8c150812371a1f7c0111e290f2e37c8f76861f3ab456b430994e62a9456e8ebb1cdd091e57180cd8f6a03320a1cd830b5610dc32f84b90189046e4bd892112ee23fc4798d830b561cd4346811b145a0c3c3af40cd819a1f9472540cd8022033400581c1021740b408c40cd8f661be4066810b0d61033637c80cd08a61abc37c810b8f7e1e92066c7b50df227ac3d881ff053e38cc1e584ef019a40cc17b83091c5a0fbc631902d021638044ce8cf08217012437c81430a4e122c123876b05e2003c796810a957f1be418b873318c92af627e84ba957713f44f2452f8a5e440a545c7df1c5640b2501c0cd206526ee1be87ea931b069c28d8ef0837716842d281a7037523a601c8932919b1d246a94869886e0b9a429c7df0fd204623bfc31d14411de64298b128eeb23a43c446878eea15a43438b1f0ef2355c27647798022) (ReplayFast.packedGroup 6 0x10f251dc211070e377c0258c1117fa34dc7d34a378dd22b42519caeb0dd229f23cac7950daa2cdc51980110dba3db457a4a338dae2cc23cacb3d0f2a419c5fe82148f2b1e5450bcb3d13ff08ec57148cd962603bc1af878f201e33dc48288ff114225dc7a987d3042623324d0c2331b6d1e5654380110dd23fb457a450b8a26142c25546c196ba4092235caf5162611ac3608b9b1e791a364f183a6881f004417f840e8cc70044032806317e9171e5ce86ae8a93004417f840f0f9d14f6264878f1d1e209c078c5c701e1103e475840f002113a614684dd851e03b2078c791102226b41d3828d051e207407887ee889b004417f85828767139422640938d121d3c04987d312ee25d468789410d7a144c50243a58b4212547bf43118f6e0aae1308e8683a30d541a98213142d059e3af87d681ff0aac3da8acd0ca237f458e89bf114a238c4a080ff0e3213a438e8af30e52133c26681d10fa60c644bd892102ce179c2e389ad074d059e2a28ec90cc6059c0a58149140d059e1d283a702ce26b2155c6511bfa1a3c3488cef12ea238c07f81d115e503fe58e8941170a2cbc4528bd90ca203e44df87b51bfa2b340038b35076614f42a183110e4623ac38c815d0f2a1a3c34880ff14720bec1558a8515c20e840cf908c81ff278c07f4311963a194426e918900222c0c2a484370ab2360c1888574876719446fe8007166a2c744a08b85165e03e43e9897912f6253c49087810e46137458185491c1e197c188cb1100da423a0e8cb1d164e1f8407c8545167a0c440e88f270e4e13248bd894a8623356c85141d18fc226fc3da8acd13c6029c26680ff0bce132c3cb856719de3ec43f9897502ce273c78940ff902226b43f787d9063625d445283a6814f17542e8818d0bce2052003cb270fc203e46d889771a1e22342368979129e25d44a088e31f3a1d3458e849d000e2cbc59e87250cfa2e145e9850d1472133c0e782a5134216840038b3d0f6a2b3459387e101f23e746d8897512821d345978b85039e2c7433e84cf0e4a25dc6878979129e14347de88e3137e2c44053855f104e132c2f0854906223b6454f4007964e1f8407c8db112ee343c44688ff1f3a084c3a68b1d000e2c4407f8a8503a229a44dc827103e22adc07183b306a9074637e8695093a2c9c3f09151153e3db459380111606152408d40ff964e1f846d889771a1e1d3407c8b110a1e2c742af897b124225e44a7897511c623fc479856122d607440088b03167e152407f8d830d1a202c77f89fe83a31f846d8897511c626fc78285e10b9e173426489e30cd1029e58889bf14d226e407681f0800f1274236858d000e117c7b685a50dfa16840d38a850c96087c2928ab709762d1c02440079b6225d44718b1d137e00445818549101615642e68e67099e029c0e88519000e23224d0c619164e26fc3d987b5163a191c566858d08fe23143f989a1105928be54290b9156d28ae3a78c551d910c5e18b80cc944f1fdc4104a239526157c54a4a1f8e9e1f845914885910a2bfa50dc7e10235285e1eb85fe8b1f092c867874f0b1d0a4e5cb8b530525284e3f788108a4729e44548a6d149e29d45248d050a45283e5898af514d6400c5504a0b95de2c3458c8a6501de16d403841478ef2051a2ffd0911e9500e601c8aa08b1f087c3e98977113623fc68786bf1b6a1b0c3c987950b1e269c5738a5d06c2346401485ff07c2039c31e458f843e11dc65b8a590b1e42d20cecb370ef227dc2358d5521ed00c6018819c809f013c561412d809e00c40964a07809e388208dc031023503b6018804f01d92126018804f10911d4e018804f0ea521ce018804f10e52546027803112a127fe018804f1c9d1456018804f0a291cbe027872e83d3013c01881e88c7b00c4027863c813f00c4027809e82a3013c018815093f7013c616496580622592409c04f1025279e02780311fe5278e018804f1c69276e0188d5e831b00c40c649b58062013c4da422d8062013c11644e78062013c27349d780623b524e9c04f00623c0a4e7c031009e3c8a4d6c04f006239424b3c03117ad0276018809c8ff700c43fd40078062001a3fcc0310ff11fce01887f28fef00c43fb47ef80621fba41bc031009e2d22410c031009e208240ec04f006220723ffc031009e1ffa40bc031009e205a039c031009e01ca3fec04f0ff901660278058902b013c40a482d809e2d7a408c04f10211d7e018875e904f00c40278cb0903f013c5b946e195b2189456a45ab8b56267a188c04f00621e74340874f1ac625dc4bc892b1a1e21ec526894f02a6143c1888bd316b11b063708bca8d432cc458291551baa1a82319cf7512110d9e316856a85eb426c56642b196822cd45978a85156e1d3c10f83db1ee1053e0648334806f107415e8e4c806b18fc320800e806300c450340338dee123c319403193c600c44ff82f51826274c17a8c4913ae00cc5e089da806700dc01889ff05ea38744f389fb0dce053c4e78363135a219c5a9803500663d4a0a7c2f51c56278a01fc6f30852053a01bc03113fe0bd45db4031940e0d9c5b08035006e00c434089fb103e1d3c3614031940e0d9c360893b0d8a207c018803f13a60ac44d6836313c6396c4e7403f80621b0449d88a1140e00fc1ad8375106d00fe50383670f5100c6503836713ae00fc50389d70d82)))) (q (q (ReplayFast.packedGroup 6 0x185a1c5c5d900110af615e8ae2865f3a4c4d242bd86c2041c008816f0f221e346be837d1802183c0598af500822ca44fb8b371d0616f410f862304bb200c12e429587b601041b0816f0f2234645a8901f043e086c4bb8e590b7a226c46780290a161fd411bc8c71041041e04585f9027a004414a817508da08dc3d487df020e113c5438ab914d62bd4594816f1d060a261b080410b7a12ac46588cf179e2d4c4a6825500161ee482282610f0109564fc8ec51e41041e00882370f521eac08386b90bf205d4045816f0fd61ec43e083fa846f0df4571813d0bf2022c008817506b60df481687b104c21ed40058c631bb609541098975128225dc44d87b3052a041c24a8493154a3c8407185a30c9602044ad8237065e01ec0ef828715be2e143358a7e84ab1e4468c8aa4820f00440ba808b02de1c0c3d5837d15c61ec43d987b50511022e00885f9027a041c5fe89f5052a2f5411b86b70b0617841c087a90fbe036c59b8175063a022c66e8a6b165201fc51585fb1dc108de00885850c6a161a083c01101b617e4025813d20ce1bec11d884b020e0e2c70182550f7a1d1c5fa820308d20adc15e827f08b208dc4d28b9b142a0fd41d442379b0e08cc11b8637001e3cb42d142558df60e2c68582550e6e1c7c69082331fdd212e00880db20ce1bec6c445f9802204d42fc80db0422060c83345f9827a004433985f920ce135c5b145f9802204f4339813502de17e426b8389165230cc600877f0d0f1eec3dc86868eff2a1c3c6800b0efe2a2471e8a9b19fe0f6c49a45f9802204f409a8ae30f621ed41308c6315161f544bb8d0f13620cc65db86ed0f82032e0658584852b00442d281bb131a168209ec13d175a0134425829500220244715837708090a564258295002204f45d6816f11820dc46198c010f562ca41988a8715ea29ac21584370bf21514282c5bd199a3da4465433180220dc43d584c50352183c06c810d03861b0423085830a0a1ad40ff833101be39542488fd1001e300c16f813091830a54571484b852a1f5e61a8ae2852b00445e187d70c0a1f8c45782948faf1ed400587b104c200445e187b3027a2eb40268695012240b4539866b82de00442b4878f1336295c5688adf15ae2b6402085bd0c3e13242a28cef12ee25d446788e3128237442658e8f00b2230209ec01102de04f43d880db178605d4026809116c6202461487030f821ae41fdc583086e05de5688ad914e6151452b8ecd15be16f4666872512a62d5a09ec01120ce202409e8af50cd62cdc381801118521f7c26287eb00fe212c1eb83fb1b2605dc7cd846d1aca01ea335d067035204145358b290b7a30a43ef816f05ca2a1c3eb904504c22cec668894d1292233c5e7866b1fd11f5e008816f20ce06a40828a6b18521f7c1728a87165216f4741858d0e121ee43db800b163e3b843eb897712f6233c4908ccd11623b223ebca870d7216f4833836b02de2d6448a8dcb0fae145c41b87ff07ae23644648c030fea08fc46882af123e107c75b84d28353168c5cf8c210b4a06a477a4b7d9a1e253c63090a316fa26625c4c94d1292343c5e78b889763037c767483f80f620fc79f4b9b992e26921f8c3f1162518d6280863503752e466f08b3696c72d8c56d4b7f96fe2dd65ba8fa8971b238c2654289a05a0984144893712f234aa144cadd04c21e3435e86bf08da084c2d085a5034e192c24d8c0305112dfe595879d153510062008c668c0f181c67741c18c96323a09cc0db038212fc09c804896fb0b2c40947cd8c0e296a166c6fd1e0a461c47582cc86ff035c6c887cd06fd2dee4168815118a1fdc23f80e71ef92dde3c7878d1ca52dce576879d151d2dc67668b638f3a2a325a4ca9d0f3a2cb230dd0670f62098483387b30fca38ac5a488ff12ee292c30d82be86ff0dfc7f84b6180f6161250bca1707192d7e6f9801096bb187c5accc330fa52d265258a3703e209c43ce8a50958729fc3ce8a6c957f1e9406d87ab0fca0e32525ca950f3a2c5a523cb210f3a2a5a51bcab10f3a2a2245aca9914c607c40778fd68f2b1f8469a41f1962e3d0c558417d88c22fba0b7c17d116a1e54475801103e21ccc36a8a3708be116457986dd0dd22cd4542816f01f20964806416f8022033c119816f05d2256a51bc17d0f2a004445a89d111d522d63ca817d03e222d436a80110d5e118407c900d15c218147ea48b583e21f7c07c41f182fa1e5436a801103e2103c3da87b102f507c60be87950daa00440f888b51c963c143e582cc916b1e540be81f11cf2004410880db0daa38b452b8ad915aa1b8456885bd0dba2b74546821114ae1e3c3f088b5176a2a940778cf7120a23fc45089771ea638c43e941f18f2a1b5402f80110f2a1b54716817d03e2012425f89b9946e29ca0f8c79502fa004436a8e2d14e628dc09cc139097d05f63ca86d502fa42540f887a50fca37d20f8c1f113722bb436e8b2b224e2b6a4dcd0f50fca2b6a0f8c79d0dca29b46a58a8c82fb1e540be8a4715c105f63ca8a4714961ecc58e87b1148e16fc4ee8a47229e2c4436a803b14d22afc3ef87e716820aac4dc817d03e203bc55b4abf802229361e1807f124a18343e74a4b8f2a291c36a8ca5229e2d045a78b7f177925ce372897294931b8c52c4a478daa19ec5ea8df49487038c1a443f188ee0fc251fc5a31d7e) (q (ReplayFast.packedGroup 6 0x40b433541079c0209840b78a4709ee2d2452585b1057e1f842a2852b099a01c44bd87750e4a0ab45e4892105f2212453140f18d7230d45b88e2c80bb0164029808b14d62bd483380f10dda45045438c6b095210dc02e8749181e11b480b8083226e05bc26280110f1e2c4c2da8f3d119631bc2ca8af9201e1eec2fa902e80bb10dc83386ed22822a1c535816f0fae2c4c2da900f1d0601745ac40f1a0ce2bd402c8a6b00a6022c0b789f701e21f7c6d48a8700221e3c3c68b13166e16d4426846b0ef221a480740f193ee2bd402c8a6b011605bc26280110f1e1e345898b371722213458f8619201e1a5c2fa8f310bbd0166029808b02de382c02b87df00b22bd483386ed01e21edc58f89f7172103c6029805700b2419c3768af51c161f7c1bb808b02de09841df8b91163d01660298e0b0fbe022c3d887b317861f8c1308e010fa625dc6878b63028e1772029c08b0022016402980f10f621ecc13084d7205a0704083830e838319cc09bced906fe319a083c9771a1e03c402c84d70f62041c4d88137028f0cc4008413780a6022c52384f70c362d8a083c05901e21ec4045816f042224c480a879d203103c602980590022041c0c1867280a7016400880f100a6041e0838ab880a7014c33940f1802218143f182590b061ea409b8ff91469016604580f121d2016404580f116122aac52e816f160e07043d887e3028e09843d4889d126e2b546be838709ee2edc33b41c1811603c45894147934e1e443d887b50fc62c3c00587a9099a133c1ed835b06820d0c01480e7103e2c345db84f71afa2b52078c059011603c40e0821705321ec43da814704c2002c5758ae907b61f8c31687a90fba0d6c4bb889b0b4d0a6610b81c101e2022c083833b053235f416b8977061e09843dc8c631f1d0b5e07788ff15a2224456b429980b22ca210bc1c101e201643d987b70f76041c19d8b29001635f41308ddb12ee226c2d3835b1d821eac37d83bc838303c402c808b14b229ac0a3c7910f621ecc3da826100160f6c0a3898714c2299c52f87e31c5a1334267862d0f521f741ad897711363c841a389fb01ea03cc53286f5149e085c10d8a26828f1ed400583db0f6209843d980110f1e051c0e0825901660a543f1898116c50a562da80ef17d60d6c1c385a7113e210c441812919ee010445441c1952e380483941478f6a002c3d882610f6605bc0a38d7d0fca066c1be880d0cf609dc20441478b6a1e3c3c68ad7028e18b44268adc828f1e3c56b862d17fa15ac53940f180b205bc3c7878d14a62a9c5578ab90f621ecc7168261155a18b44268ab30dda28dc6be8aa480b301640a38a53154e16cc55c89930c4a1e3c3d887b30f6a2ad41308aad00161f8421284c9099e32ec038897512f6229447189411242132c74780f119c1051e02c86250ca2022c3c7814714b216cc67b88ff12ee07043d8903483832bd40a3c0590c4a022c3c785b1028e041c19d8a6b19ee23fc4bb8c870fa6002c3dc8260828f16c4312878f0f621ecc3da826100160f6c3ee897712ea25ec47f8941124233dc31390a7130e297c26485450fc23a3c7a08a070cc90166328808b14ba2aac57385bd00b2041c27b87b10f661a545878e010a8a1f846778ad512ee39e40a38a7880b3022c5738aab134e19440b780110ad21e3c18e8b130f621ecc3da8b0f04c23804583800b0a8a1f842648cef0f2a25d4392872911c621fc2658058828f01041b0816f002215a43c8889b119e343c0148ccd0956142c21184e5076622ec46188d7103a120c7fd84d2820f419c0838b6b028e29ac83381070dda2bd40458aa1162616d44668299181a285a0a3d067020e1bb409ec2d515c5041e57a90670116041c1088a6b027a002c1ed8aa106be0fc459b413da0ce08443dd87b9028d041e045816f150e2b8c08382531866402c3dc877e820f283c59b408b82de00443c6813d0bf2022c08381c1150e29ac8338af500aa2ae414a842b134a2e6c22c80e3002a026c16b800b166e3c843a78daa85af2ae4543816f0f761ee458f8b3b099a133c16b84a711390b5e3c8802905ae0d1441b821f042e26dc3f9429595722a1c535804100aa419c0b786ed18022edc6c3838d0fbe31a4606846d165216f42a284ab11962f3c5a9825500161eec3dc8b1f04c22d720e0c107011617e409e801102de1e443d887b30f6a2afc130800b03821bb45618175148e2dcc51b8b49149601542a283db0fc2132426787951a323ba439287290e26085c45289b30d1907063da800b020e022c2fc813d00221e4421589a51736146c2c282590f821ea41ad81c112261f845578a7d057a2c8a0e0c011027a17e40838abf01161c0c21589a51736146c2c287c113021f2412c8e750f6a1ecc0e083f702620bcc3d480e300161ec4130858d02de11342078a6515662a0414a8aee881f0d6c3c8840f129a2e2444d8f211569103e130840f0f111136008813d0bf2041c21589a51736146c12c808b157e1c0c3da800b0f6209842c68aaf14c22bac14a8a7c881f0d6c13089991d363a5453a82bd87b62dd2083c5f9027a004408382bd0f621ed417f840f089a16140bd86ed065d0af619d82bc87eb1e3449b89d4857b04f455c808b150e041c2fc82bd07ea35f452b43f587ea29941fdcc0113762eda1fac16f0f1a1d3c67f893712f22d445ac800b0f76) (ReplayFast.packedGroup 6 0x160c84a845b00fe2b82074c00901ca001c58887b3163a18b43da8acd002203743028a6901121e3c2b58ab701d22bcc45e85830b0a4254228845b00f63e1c57040e984960024072874d000e2c443d98b1d0c5a132426687b5159a004406e8605011226fc078909515c2045c05588eb02ba03a470f88fd11fe25044bb8e8f135a1f72074c00901e2425407280dd00221814570824b022e02ac475815d0e4629a454f836300821d340038b110f662c7431684c9099e13343da8acd137e05bc3c680e909d21c644a1894503d221ac4bc82670fba0bec4d641178022018c230809900b61622078c00901ca29a4044800716221ed4566878f0f662c74316856b156e092c3a684c9099e13344df80110ad21e4418e80f11c7601c44ba80e9114a250474781170f4222043fc87fd139e0a3c0a483a6822f002407287b3163a001c5888e3b12ea2504044874d00e2133c26687b5159a29a44df816f0e4a2e146dd84dc81e300243c7816f000e2c443d98b1d0112041c59a849d0022037430287df15c202b407880510e0e0b044c1820a81130024334800901ba004404480e50c0a0964395858301aa42542308176811300240448b1d0012001c6058a690726045c59a874b01ba2c4438480110b7e18b43de860504b222f42c181ad2129045e06e8009000e2c44008811701ca1ecc3da860504b22c7456685830c5a065484a872b14d2302c0d6c63308a20f2403d81fb06660d6c0cd8ab700a22b820cdc3db20e2169a0cac00901ca004406e86050b0609640038fed08c2302c06a8176822f1c2415540dd80122cf40048b270fc2001c8048b11137e05bc3c787b30f6a2c7456684cd099e13243a68e3b12ea25e445288e3128203fc4a784cb1d1e1c4c41389ad0a7a1e0432d8902800f00240b7800715e6037459387e101ca1ecc6fe819519de1c2c08b40dd80122cf4008819b001218142c1846101ba05de4758176833700240038af302de004459e8b2f212a1c940ca86050e56160c57080ad1d12140c00c842f00fe286402886a8832b1d34593900d1bfa181a0c2c58308c21a9c0bbcae101572fbc055414797de401a06ec0110012001c06e8178822f25d438980fe800f002400881171fda385459a8b3d117a001a08bc147002200240b78b3d165e425408b87b30f6a1c9459a8b4f177a123c37b874d034e038c5708f97009205dc31986050b0a02b428d82c100a105de30c8acd15c22c9c3b8864b057e1b4c2928977042612ec495889b086e1a7c78881e100a22ada0a3c00900223db459e87b3022e2cd45a78bbd045e44dc755411780122cf43d98011022e1814003cdfd000d045e35c811700122cf484a80111876160c484858508a201ec0fd8ae1195a1f3c3ef87b5159a01fc02880ad1bfa0ac208bc009167a1ed4566909500221c240b787c50f8e0b6c2c1890908a20b0415b807b0666077c1ad821301fa24ec4508801022d041e23b80ae81e30f0c2a440e580122cf2045c28d05162542044c0091c29014e14787ee8013014c0088ee500121ec43da800b00ba2b7c078800900a6004477287b10f6a002c02e8107205a1ecc045808904c205bc3c78a5715ae266c56d8ad9099e1324392861f01ca36ec3e98a3907be25d417d8b8d12a1041e0088ee50f621ed4005805d011602243028e2d020e12d42c140e58e4a266c3c7902d15b21f546dd861f12ea25e44be8a3911c625044a782fb09962e143c08815013a0a3c3fb81ad029603940ca41078fc618145ca8c3e81e3014c0088ee500121ec43da808b0afe002c02e8a728117002c5b1805d8f222f0c3f2844f17d6387487a8a3716920d6c56183db16fd002600880531dca05bc3c690670afe2a1c02e86f3166e2b8c6be874f00123c7c0458b59030a2ae2004c7b70f760022045c01100a63b9402e86f3166e419c571874f06fa37bc6be8c490afe05bc3c68f1f16b225dc68786bf0d7a084c2368d8b2026408c024808b1576184a045cb9f1806069400889090b0641740fd899c801300443de8741001217644b740898022341c63380d7070602246238fb880bb00440298ee51d4e419a02cc4371dad014e045816f098a0044029805906d6017435c82e501e21bb408387b10f6a04041ea896d00f615b43648435086e1ea45e187e302ed041e029805901160174172804d01e22bd43eb8106823b06641a9410796260dac0088b290c4a041c70588ad0a3e103469741078dda2c4c59485b11d0630cc1728a8706d605bc26280110f1e0f54535896d008201ec2b682130d9210d421b8455199a1ea446588d511a21fac63786c5123e40942cb866503c2047413140f180a6202402c405d80a60164404805300b20dac045816f0f1e1e3402e80f116262ca459b862515ea3dcc2d888ff115625dc1098c0307ae2e92078c05d0fae014a046c7b70b210176029805906d62fa402c805300220174127808c80bb022c3d98e010f62014c02c810706d601443f2819b04ee11d202cc05300b201740788147038208460088c350fc6181412c87a90b060dd438186630d4e13e20e0c0f100ba1ec43d98053011638045e18106828f03c402e87b10f66014c0458e2d178e3804083d02d04b503c602e805305ca03c45b986ed178e2b42078c05300ba03c456186ed178e29ca078c05300ba1ec43d987b501e2002c13080590116041c34a86ed178e))) (q (ReplayFast.packedGroup 6 0x54589831715ea2ca42d8823b150e099455c86ed00b2039461986e905aa29ac13880ef120201c446887490c9a3fa202cc01516260c5c57a8133032a2ca412a82d514d60cb459b8e830696450454387b70dd216c459d8cbb0a5625dc02c913c869704cc0ca8c3304aa0b545358015201e2c4c55c80ef069628ec5508a2d06750d2e55c832d166e04cc0ca825505aa29ac594801516262a1c1b0834b06fa1eec2f8800b21163d441898e9c869730cc00a8b13062e2bd459485b1154223341a3c7bb20f50cb60998195002a0c5c188cb1315ea2ca42d88e6884ab0054589831715ea2ca42d886ed1cd22cda0cacf8d181904ce00a8b13062e2bd458284ed0f7616b437681330b361fa482f90c3150e1e9c1968aa118d629ac1ad8ab91aea084c0779106826706540998aa0832b13b45db87df0f76002c008823b1849045e3db8b1e802b2b8c18b8af5002a095406983470762045c3dd908b00161bb4720804b18662c146098195070e0d2c4bb83110fa90d2e5358ab915420d7c447889b223e38a46fd4117862e2bd400a825501a61bb41a38e4114d630cc5948b05022e0c3c571891d1826065447990e31541034e5948b05166e13b4069434784aa1bb41a387ab176e0e243f54347862e2bd454386e9002a2c1412a8b290b6e3a0c6198a6b00820d1c4a788d11fd212b42368437181e1dcc3a48f98868f005412a8c33062e2bd448f8979061e0d2c1a38ab886971eec005831116a10d1e1328ae2861f2ca458284f51dc233ea132c6ed06e21eaa12ac2550dda431212ac9ff02ca0c5c09a8a6b15ea2a1c02089f7166e005458285bb15420d8c060826501c604a441d8bcf16a6095423685a10c321f4c3ef8ae31782314c55c4255802a2c1418b813514d62a840608a8706c62bd42dd804104ca038c09482551081099600a8b0509da03942ac89f7166e00442d185a50c3211b412a89790fa61f743ef8ae317823d1c1da4255950e0c5c57a8b370dba27dc49b86c3043e1f5c55c41b78b762f6c2bd4015862e2bd44e18ae304762a1c37482551afa303461a81350fd22a8432b86ed1f1a2ae402a8a6b036e11644d28b3713ee039410f830b0082038c00a8bf11ea6026c0f1889d113621b449b897704ca420436182f90f7218f484586310fb9095618b8af515c608ec54386e9009a2ca46198e83068e2cdc12a820d069629ac1bf85830bc228ac7708619061d0dfe21b86a7005a14121a5cc331c563d841c4840514410a663748505116228aa106c7b90f763b841068299203509561a38c3316520c5c57a8ae304762a1c37487ab05aa0dc41be868704a90d1e18b8af51d0630cc5948ae304762a1c37486ed07f630046c38c6905aa0dc42368a6b04aa1ee42de87bb04c23b841a2c4a31b9d09565948a6b0b7a2ae43d5835b18662a1c374800b1442361c634846d1fd2232c5e78b5304a90d0641984ec86771eec567433186e225a218bcae30df2303411d8316865f1b5c499894b0d4a36d428682578fe6095a122c1d904890abe00a90c1055d048e091841684c72a1c550823d06c6098a099c4b902650ca65148810861f1bb46a642db90ea20da16bc0bb0186284a15bca7d0c4a29e2158c0071b85068e3fd81a2855b03540e04229969e123c322852c83830e141a540f18e9628148928bd30f0621cc22440e584522c5415687df163e2b5c6be8229162a1ec458d80f10016070453d80e5162e2a54525830d0eda24bc44a81c114f6039458b81ed0f520d6c1c483290166096449642ad84522c5476d80f10382039452583ee8533084c76e422984522c7a12dc1010ce5093e3aa883684532b5c3f287b5001631243f08651038203945258118822f2c7c0728b170f3619440e087e115ae13bc08b42178b060cbc2c241c18382313c56b420b8fc233ea0fdcf6f0fa9039607281c195ae1f9458f41ad87c223b20cac37d1bbe1bec720804b1a6e255c6394185982e34cc48a417782c604e4123416f9a1e23fc41840e581ca2b5a08bc7b507dd039662480e5152a30447258e2b176e2c6453d8c35155a0c2c1ae816f022e002a0b7ca95182229ec52f8363176e2c6461a8aad043e2ba40b79003160e10ac4d280e30f723d4c8b38b1a81cb304458a87e1163e2c5454a87b501ca0fba0b7cb1d02de2edc58c416f963a38ac6248a95163a304453d8a5f06c60044078800b02de025c58a416f952a002c1868a7b186a2ab408bc3db16ea38e2078c7b5163d03963f08b1d0f6a002c3d88261163639e453d878d0022135c7258a5f15d216f4374854501e22c643768bc701c903c67258ae914be010418e86b90886188c583846d0f4a195c3d489a50b420dc40718619145a2ab2072cae90a8a29ec37480e481d31ba439285470ed9039658e87b500162ab41308b1b0f2a1c945db8b1681bb060472340899042218c11440098f161ac2003c0091f7e002400880dd000e02243958b3c81130374008800700122cf484a8605030a3252003c0890012001c588870902de1e3c53480e50f661ed458e8acd0c5a1d340748a8501e22bcc0838b35022e425454f86f102ee2adc8b689c9168a14c46f4417786be066a08bc0090f1e05bc0038b1101ca1ecc58e808901e22bcc0838b3501d22a143a687b50022045c3ef8a4d15c1045e58e8b11122201c40718fc681e300240748a85002203740728605117a) (q (ReplayFast.packedGroup 6 0x1edc09a904080b300743dd800b06261edc4f84039805a2a8463387df003a2bd45828015166216fc01c8055965213d41878805179900e60b28aa0801b2bd401c8a87001a2b8a01cc01d160a13b40728559002a2cc459b8681005a2ae46ea80110496087c01c8aa103220d7443c4039802a0e0c38187aa805b2ae45358ae315ea00b4006c387003a00343d487e901a500b657a801516621b8c00e8b050b7637545438041039a2a846248d7d0fbe410474184ad11a2247c3db830e803b007453580151662270c01687df18662b8c61a8d7d181a1ea455c8aa120ce1b541ad838706162a1c11e8039162603bc0258e1d15ea01042da8d51016602d405e869701ca157c70f88fd120224144948c4511ca21b442289db04ce1cbc096404b966e27dc34089bc807300b457187df18661ea41c38a87181a1b546be8aa1186a2ae400a8b3102ea149c59b89f7027900b600a802d0072012c37a8d890a6605d2025cae3007200b402583710f5601547e586c906a1015600a801d005a00e4025805906e21eac5e08a6b0092015457a8175165216f47418215166216842d281a701da338c06f8131001e192c12085d716b64522098ca8700821c046df8213086e21bc13140ed87d6217c09885b880b30dc4024805502ea06a40868c9d00b2168407683eb10be3f44098c76720e903b608680590b4246141b887ab17823e84671800f01be36fc22a90250782019c15c813080b33f2c7488c028097005401c802d003a012402a817516522bd47418215150e29ac55c804b06fa01642d085a5034e0aba025cab9002a419c83d87bb15420c2c00a9067166208f4543801d14d60d8457a803902ea2ca42de8e83042a012c07185a500b311b414440558a4e063a025c015042a2a1c01c801d14d62bd40ba80411d062ca46a88ee1016616142c385e1086e1b1c7644039805a0074535801516622c4c01c865100962a1c10a8ae30a4e30d46be8af515722a84833823d00aa01042da80ef061635445f880b3017a086c34b80e50abe240c0b4842507c606cc40b8856809700e401686f5218900e6589802d003a29ac00a8b290b6600e454386f515c6304c1c38d490096268402c8ab901de06343dc87bb04c203b20c6cab90dea002c8458c87183e25dc236889b1dda3c4202cc3870dea100c107403995c6403c589803905561edc02c4141908e3c8202cc02d1626403c01c82ab0eaa1d5c3a4824b003a29ac59485b3002a2cc44e180e50c8e016455c837112d22bd4741811715f232fc23680e319ca317c0b6906b169a01ec26d84d520fd045e372890111fe253c48e88490e62158a02ccb1301ca157c125801d14d62ca42d9900f067a1ee473d4039803a29ac59485b300722ae4077805901db01c40724059803a29ac01c8ab906c21f4c4bb889b0b4e0cea01cc01516621b9400e8a6b165200b44e1837112d22bd474180390fa62cc43728b2912f2253c08b8cd0807316cc0728e730abe1dd4212897b05f60be44908848805b007453580151662270c59b89f70d021b5c01680e500722a1c57180591626358c3018977043a087c10c8d0f15721d8c2878c3501da2ca42d9807080b300545718039150e2cc459b86d713ee016461a8d7d157204f45504059802a016457a8ae3003a00e40248a87005a2cc459b86d70d0227dc5948cd712ee343c7038cff18c211b455c82130b4a16845e083711f2204340cb864b0a4a362c4f089e505ee3e1c06f405980722a1c0168b37003a29ac00a849d1eba05d45948e831e3e0a6201ccae3049600b4072801516622cdc36b89f7003a29ac4e183871a922bd47ae817516523a0c78f8cd7145625dc4bc85e70bca2df2016c03915ea016401690f50dfe32aa016c015005a419c1a3413d8d0223a467f402d8f6e0164594801516622cdc36b802d15c60834843402d8e82202401687bb0716160a02cc01505ce1edc3a0802d218900e600a8b31166e1b5c34089f7003a29ac24e8059165205d41738b13086e16d42358038822f1edc8224059893a005432880591b421c0c6964059893a2cdc3288311003a29ac2de8545002a2cc436b868113ee085c2fd81bb08da188c02080399b422a1a00ec015003a092c8778e411aba24c457a86d50fbe016455c80391652060c55090671b420c2c00a8b31166e1a044fb89c301ca335c4bb89791256343c43d894f02a603446da818d1332221c17e408d9d722d1c30c846d1f5a1f4a02cc01d12622cdc6ae90ef00721fac1888d7f1d7214bc5a34039803a24c46ae87df1c821b548778015026a02340ce401d95c600e470587df06ee015c00a8c35165200743798d9915ea2c4c2d8805902da317c07187bb0f72039440c807080b307d412d401d807230d459480570daa382c1bb801516622cdc4fb801d032e3de406b8cfd1dc225b46c58caf03a1007659b8c351c161f7c02b86d506ee00545988f91003a084c589900f0c06045c80d4039950e00545988ab900b22cdc10f8ae304a638ac59487df18c224cc49b897919ae3de401c413392ce199202ccab902822a841858a8706ba0054598823d20ce04f436a8ae31c56214c567805918fa1ee48aa4059828200548338ae31c56214c567825318662ca44ba87bb1dc21f4c3dc82aa802b2b8c00a831700b22cdc1888059166e005418b859b150e30d41298d7d141e2ae202cc6ed181a) (ReplayFast.packedGroup 6 0x81c6c7412d8e2e1c6426684cf09920a34147828b025a21644778131105a17ac0f24131939e20dc3188ef6825b0c6c1cc87f30fba18c441b41278bd211042a084c909e502de5c088590e2e1c6418c84cf0992049a04ac7b115be0984072802d14ae266c56886950dc61c9434180951e162b4c4c885bb1b4a249c05b80bf170219f45c284cf09920a3c093c28b142502563f187b10d2a09840168a5702ea2b543d48c290c5a0d6c0cd8aa480b703940168a5715a2002c546830d0f62098456f805b012a1a54371879d0e4a1a0c0698ad302ea181456a85830abe10dc61e409580162a340728a5715b602f40088f0b15a603042dd80951c5903b6477888b1cf9025656d8adf04c22a341868a570daa1bec766839718b629cc3448095024a11b40208ad5107a349a05ec7e31c5a18143e786a70b05016e0058a8d061a00b452b8ad10fc60eac1e680bd15b603b456986151c5a3bf436a8ecd0dda26042c185850d1208440bf805b012a1aec56a40ed95b6002c546830d0fc61e7c2ac81271116458c34480ec824f125c0af8da914e503b67668e2c817b2a340168a5715a21a5437187250d0602f4069c559050502f60168ad30c2a16140bf89cd12d500b63f18c67026a1d446ae87a9071200b405e87b301ca2a945398a8d15aa0c2c2af86491c4900b63f187a907120d6c3a88d5d0f6a2edc01640bd8fc61ea41c48ada813f00343f1849d077238b43d486f90dfe027c63383890ea22b6c3d98a8d14e638b436a80e513362a9475d8add06160164712409f801a38b437f8055178629cc00687b100aa2f0c56f8bc318562a342508bc307722b743a687e318b22f0c71686f90daa1ecc072849d15b60166392876d0c92249c2af85650ace2e5c5c086a50ac21d6c12b40558fc61ea41ad8e2d0dfe1be41dc87b300aa113c3d8826100b2027c3da800b1aea0f6c55a910915122ac45378c770b26258204fc3b90f6638b437c86ff0fc61ea41ad8055089e1ec402c82610daa027c5418ab5165a2a74149821f03da225c18588671a321df412f409f87721ecc71686f90dfe1f8c3d4835b00aa113c3d8805904c2340c36a80e5013e262c5378a6d14fe293c561830b0e4a02f43ee8ef70bfe25dc4ba85650ace089c112889b12821fcc014875b106d02f671686f90dfe29fc3928a6f14da0c2c561898b07721ecc3f187a906b601641308d030daa039424e862d0c5e02d4493888b127e34745c9843703ce02f47e986ad199610fc27188e516f6250c4998a290cfa2e143ae8514817b18142c140b5970221642e4867c813f0ee43d98e2d0df21bfc3f187a906b6113c3d88059013e3f845ba8ab0813f0ee43d98e2d0df21bfc3f187a906b6113c3d8805904c2340c36a80e5093a1c9404f8a890eda07b4493892f179e2e5c5c088b70d8a1f7435282cf0cfa1d6c31686310ffe17242e084cf1192146204fc3b90f6638b437c86ff0fc61ea41ad844f0f6201643498b7480b32acc5958a8115362ccc18581ed0f3a1db4324892f0fda22545b6825880ab0ee43f187a906b638b437f87b5005b1ec4005801d98c6005656f8aa515ba29cc1898b74801b003400e8b0500220054598802d00aa2ca4619809f166e13b466b8f1f00b21b5c07284f512ee2a1c0f5823d125621dc78c409f807e1fac70e4059801a15fc550805915720c2c02a8c33165200745828011002a2cc459b84ed19ae1a0407289770ab221ea02ccfa5001901560068d41003a2c14016800d068203942ac8011002a2cc454381eb042a2a843eb8ab90616015459b89f70d022fe202ac00d04e63872018c6810fbe087c478830b11ca0622016c00d003a00545988b13006213b43dd86f30016015401687df15c62ffc3d687af21860c9411e835b14d62ae479a8bfb0b4d00b600e8031001a00540164055803a00c40068015186600b63dd802d03d605b2018cb13003a0a840068b050022005459880e50ef22b8c01886ff13fa2ca427a912f1866267c59b804b15f211b402a81430fa5012e47e88ff17b225dc6798579087e027a018cae30ef22c4c006801d160a00545988a8703d60854550805914d616bc060803113ee02d471f836301de0c2c0254031803a00340f58aa1160a016453580c1150e005459880e516260a8410a85af00221de41b1803108da012457186f300aa02f461983251a46006409340bd9626007458285af0ef203943e98071079603bc1928ab8816b1f7c3f483cb0fa5016602c8ae3071200540728b13166202d459b8ba30c0502d6214800c80b32b8c1c4801d001a07ac0728b13160a004400a8b31042601643ef87e920f62ca48978f91133e2ae459b86f30d9e1b3423687491bf20cfc03840599c562b8a02ac7490d9500e64ba88e312ee23cc2f5857902c2173a006caf5003a00e4072800d002a2cc43eb80548073003457a801d160a004400a8b3109da1eec005803915420c340168a87047a1b9c3db86a1125e225402c8d9914d60d8c5cc40598542016201cc165003a00541ff402d8f6e34c2006c02d001a00e44988a86807300e457140598022455445f86a0807300e43dd805900590156619805480b3039457a801d002a2cc402c825300ab0154582405987122e8a01cc039049600b400e801115c60e24005831d10a61ea201cc00d005a2ae400e801515420e0c63387ab0fbe00e458f80590542))))) (q (q (q (ReplayFast.packedGroup 6 0x4040e242f9859e0be42d98a5685f30be417e82e506d625a456d82cf14e62b7c39c8ad085fb00b417c82cf0c4a2b6c05180e50016098452b827111fa2b7c4a082e885f303942af82cf0c4a098417c80a305fa33dc52b42fd859e189447f8977057d0be613086ed20de1f7c17c89a318410be63ef802d07ae126c0b282f788da3f0a174c55f0d062e840038cc685cf25b441f8ece85b7156416a42d9802a036c66e42d58f660392167c01515b10af656984ed091a03920edc1db22e50a4616d8290855f36d40c742a182c6003214dc23d0b990a6606d800c852b326c5228cd104e50a4e3f08272851303942b88b0b10c2298a141ca7322be2b7a13fc65f0a8a2b42139ca55161109ae56985e315b1099e2af82d90b2d09963d8800c84c71ecc006425fa21609764b98b2b0dbe29fa0ccc1990385096e3c780070b99095e4bb88ff197e2b5212aca9715f629f45758be514c105960b28cda84a7156430f8e81151e290452c42518b621b745bb40238042008c191423d899e132450940cf9b22033a119c3551eaa3b3a10ec369195a35cc73b42158916003a108c16109a1083e1b2890d17ee104c0868c9c841b0d941a840e581ca2c720f9c85b03e5033e32980ce83f33c8401480e7103d07d63f38bef0e3610540de8aca833b182427f87ce821f043c0ce406980ce363c03441f1969e2ef42c286410a3507ae2428c3883d30d942dc8413193a06645a641e58ffa215a0e8c54f07d1073660d8b608277280c08284c7121a3f2c6df85a8818f0e14063813a837708cc0fc819507fa09fa0d4c00d167906761d482e90535065e377848f021a037c2299021086906560fc86f11e0d05e60318178819f160c2c2845b019e019a0c8cab7014700545578ab90fc2028c0cb8aa5089e1ed451b819081472ae40ce8195032e012405181a7802a12fa051c0a315661d3c0cb8a6f0dbe0054557819d032a294c55380410b7a15140d381a9042e1e4c5638aaa83530054557819514a62a9c2de87e1033a028c55981a7042e2aac4e08d46834f005455787e101460674559819514a617842fe8307145506760518197033a03343ed419d95622aa455c80a309da00544a38aad0ab2065c537819512e22ad4552844f151241a45f1876c8147028c00a87e1155d028e552819d014638720cecaa5033a2a240cb8a6f154e2ae400a87e50f622abc55a826101d22edc558419d954a0df40ce4197832e2ae48938aa4832f2a9400a8aaf15720e1c5df86ff154e1bec5588ab3032e0f920cecbeb1571065e06d8ff51555065675187a915721f94552419182322a8a0c7ca050eb6133c078418d80222c0c2ac812483131e34003871680e701cc444417d91d603542c34169899217a42e641659766371a0b0c7f711b504f600b901c826b0094010857c817f22dc40540bd83e22c2a04fccfb123a23cc740897e80eb00343d480750b0600443d2801515a2027c3da87b118520e0400587b315be29c45528a731e161a541898cc51d99027e5698a57001a005456c8a8d0f6640b40728f0b04d501d600687a5002a10dc3d8902d04c21ecc0728ad915a2295c56f861f0a8a16f46b686d512ee25e4467894f199a1e0453987250df62b6a016c7b50019005600687b5001a027c01687e3001600543d887b304c2039402d8d7d00ea38b461a86d50f5235d41ad8387017a2a645318aed13662ac40ba8a7f07b6004457e90510da2010409e80c1028611b407180e7036e168c21c844102c102f63f187a9070e0d6c0058d7d186a35d471686d5005a1ecc07287b10dda02f405f801114ee04d455a8a8914a62a9c5378ab3024a03042dd8041072e20f4694413584c20f6c128813d08da2d2c0608135136e2bbc54085bb008206dc21c84410286038c07385a302c318643ee89770072223c0f48d0082870d0c6648128827b16842d2861901c634f43ee4135826a2a0c57880411582087c2dd825c826b1a241cb84671ded02fe2ac8b011552424c3568b750fd902f60168605042d01d6006809f0016005402d8d7d0f6603943d8802d00ea1e5c2af8b0b1c5a30d42cd86ed012901d6006809f0016005402d8d7d0f66039401680751aea02f454c8a6315da2c2c558835f0b4e03bc2da872c817b1ecc07287b104c200b42cd8bab012a18b405f83db0fba25dc68780bd157a406205fcab514a62a9c60c8ab2817b1ecc072862d0b3600b444d88ff196e41846618605017a02d60be8582812b2a4c5878aab14f22c3455e82bc80eb003404f8bc30029016e6be86950f6603943d8800b005a1f8c02d8e2d02ea181461a86d50b061ea46ba8585086e0d6c1c380b3148a01d45288a2315260a54544407584c21ecc3ce80750abe18b404a8683156a0a5453340958d2a30f477b83db221101d63ce8b0f14f207b46f2876c80b71a543d980e50f62098400587e30022016c5488b0115ca006c371830d0d0630d43d49093070e3f4c34e8927179e02d43ee405b80221ecc07287b1005a156402d8a5114ce01d4524830d0d061c9461e405b8f6603942ac87b10fc6016c5478af1061a313c3248a7480b71f8c62787b301ca1ec413086951936156402d830d17ca2a0c392896280b716ec2ac80110d2a263c54e85991ace14fc4b18da5124e0c6c05f80b6802b1ecc016800b0fc6016c3d8809515b633a46148ec118c600543768e2c8263) (q (ReplayFast.packedGroup 6 0x40b46318c251dd200343c7800716c62dc44718bb7011a2afc065802701c902460378ad1003a015c0518015005a002c35c86dd205a003475d89ab01b625e408c8a73043e0fd2046c01521f901be00e8015005a002c816806f0232023437c8b62811b00b40058015003a40b403781190f4a1fac0bb8b6280df01bc00a86ff171501be046806f15c605dc56d408d80ae007400a802d0016028c8168011023243bc5da8c631aea241a037c02d003a004402b8c631aea0b3c27680e50c3e2b74569874f0d02156477b4057803a0054016800b012215a4008816f00ae3e9408c405782de02441678569023613b407285e300ae007400a806f15ba1b6c129406f80ae05bc04882cf0ad2046c27680e50bc600340b181211d721864037874f1d020234576412180ae0dd408d81348123024456e811b801a015c6cc82e500920fe400a902d067a007416787b30f62098408d86ed1802361c7e1846d059e039430f8015205a295c56889b91d3616f41a2411b951a05044a6892b05050246048837500ae0b64569409180ae007408d849d0d720b3c00a802d219e01348168c4d012210ac21b854514ae29cc2de8ccd001a1ec446587b315be2f3c52d80e482372b4c0068057023604e4568411b80ae036c090405780ae2b4c0e28add15aa015c0e284ed01ca0b3c123812b0022189413485e3217a16ac08d4247848e1f7c705424782de015c00a9001005a002c0e284ed01ca20bc095830d00220b3c7008ad3217a2b742f1897704ae21ec5e486810ebe2b520e2c057002a0b9481680110363007400a8183805a0464005417b84c60392095c01d1519015e00e8a8d02f6015c7d2801d059e0054016800b061a04ac3ef8ae315a235743d98da901ca040456d8ad50dc22d8c34084770abe35aa095c17b00ae0b947d2800d05aa0b3c30f812b15a105ee02b82e515b905964988adc826f278c053405780ae2b5456e82cf0c4a007400a802d001640b409081190e9e3b941288ad080af007409b81210dda015c63584a9086e2b541678101002a40b452b8ad114e626e42a28ccd001a232c3d887b3179e2b7c71d80e4826f3fb4090c02d00160054816801d16c60462080c02f02f62972017c5b10201009e2f0861f0b99007600e8137004e10040904027803a009c09b90ef0706377c63387df04ca340c1678015005a002c00884ed01ca2b4c2ac861f1c4e028c017825f138a084c4bb8b9f11fe038c32e8ad4826f2b4409b8027059e0af456e4137803a005428f804d026e060a00ec01d004e05941c081b1026b0b6409a41b182de099401381b1209625dc68781650bb906c616782631bfd05ee2de8ae682df0054816401d803a0032080c5b314b10076016800b02023b041328027003904060138add0f66039461487df0202059401390cf076e05ba080c26504c21ecc0b28c290fbe04020b2c17b036205920bdc04902ca069c1234165804e2b7401382651a060b3c00a802d0016098c072817b0ad2178c2ac801104c205941b58fa5046609746c081c9205a3d5460183d7034a1eac1f982c70c3e42f477b897712ea0c6c6ca892b11c622cc40585cd0296109c2898a2682f705942bf8ad3185220243ef86d502df0994130836b0b7e009c68182cf002a00b430f90bd12ee343c35f86bd042611b45cf8c030936069432585a102220b9a0b2c57f14e600b46318ec1005a002c051831304ca009c5b3889d126e340c130825d19fd04d627680e5002a09ac16784ed01ca187c00a902d222a42f44bd892104fd04ae3a790bd12ee05bc56a412181ae0e0c3d580150a3e00b425b8cfd066e3dec2c540c9910a178c67d806f00eb1a045764027801a04ac064800d002a009c3768c4b08661ecc03a902d02030b3c072861f222a1f4c4bd892115a6178c13f40a7814e17942e840758dda00b43d887a50f7e05ea013c0c9001a0b3c016800b00ea00440808c4b18ce44ec6cc86d50fbe028c5a8897712ea25e44bd88f311c6253c4908ee7004e1edc0728ad30bc6187c2ac8cfb1016389c09a84cb15da05344ed872e804f1ecc00d802701ca178c7f1410180ea0324006843304ca1ecc0728121019204041674121802a1f7c5c1410182422b4a03ac00d0f6200b400680750fbe032406d81010866326c1678141129a233c5398ad10f8215142c184371b5e295a0a0cc9b1dce368c56d40758192003406d802d020210cc64d82cf002a002c3d987b11852039405180750bc240b430f8b5112f225ec4a789211dce09fc56f8725004e16f4531408b8e32022c38b40c995aa003400a902d01921bb40a040c981921bcc0a0c1410f5503262c681c5002a0324800826301ca0044167862515a6178c13f891d11e63fdc56d844515a1032600a902d01922edc89d826301ca07141678adb15a209d456940c9838a00542c6913b05760e0c13180e5059e1894016800b0fbe0be46318a0d02ca240c4bb897b08da038c479892105fa06ac18387b11f8614a43ef81c5002a163489d82bb04c6039401682f918c60594236882f00220e0c3e18333066a260c05980c9086a10dc2bd8ad2860f1bd47db42fd8cca19842f1863a85f31ec43ef81c5002a163489d82bb070600b413180e504c201c40718b9f18423f1c12083f3009a414a0a0c015205a0b3c016800b06b60e0c1b580a3028203bc52b41c584c6099401682f90203) (ReplayFast.packedGroup 6 0x15643f08255164100ae00d801d001a449c3f287b3003e20bc5db802b0fc22a5c5908a7d005a002c1868649178900ae00e800d0036007c89380110305007e1318015003a007c3ef8bc1005e006c00e801f0fbe304c013849d193600c400687b10525007e00d801d0056007c1ad801d17d6003202acfa10246106a01fcd0d0f9d00f66418cd0803f00bc013849d003a00b400f8a7f007a016c0b6403d805e2b0c53f803114f200b453e82b7007a03943d9816c807b009c2d8855f001a0074016800b0f62135c5e18a83149e4584051401f805e009c24e8c9b00620074016800b007a00343d987b109ae016c5e180e504c209cc08080a31aea151401f80e90f3a007c5878cb514ce0f6413880411202045c4688538807f028c018802f004e127464d827302020984072802d00162a4c6b38a9d14a2023c14a908305d100f6017803d04ca2cb201ec02f004e127464d870904c200bc4d980311616009c00e800d002a1ecc26b8bc31642039453180a30a8a02f4020890111fe22d44a788d1123a086c8518539109100c60178027093a0074016800b02ea00343d880db0fca135c5e18beb04c2326c0518d7506b60f6c01e8ee90faa04644a08977000e291c5618b49119e2e842a280311c8900f600e800d1786006c0168027093a00bc26b810901662fac1ad8d7501b61ec40ba84af0fc22a5c5908a4703da37948ae40318b7a009c02085c2805f00740648bb70037098c018803f005e00f400687b1004e2bfc57e86d901ca2c04130801b0fc21f3201ec01d001a39e4018802f007e00b43f08c4c805f0034016800b00b2028c1ed802f01ca00fc30f8027093a00743d884d704c204042a287e1057e282c2c78977007a1b7429188ff161e1e5473c8725051100be00e8057003a00bc01f80a301ca187c013849d08562694071800d005a002c1ed801d0f622fac130835b21a61f7201fc031007e005457d801d00ba01545e18b2880bb007426b8b2880ab00b400580a307b6369c54b8027093a0074530842b042e0d7c4d2858101c604241a1823b113a24dc00687b120b100fe00a80e5007e0994013801d16462c245928e2b0abe11dc53085b5015e2c8c36e8026807f032400e4031804e0054006803116461b740168da7152e00743f28569002203942ac849d001638ac2598a6116f2265c5908c110f6229f43428b2500820d8c1b886891dde049441d8933025231fc70d403181ca178c00e800d0fca00542ac80270c3e1f84715809e804f0074016800b004e0044018800d002a1ecc57580e50e8625543f0803f151e0154577874f02323ed473c807480ab00b40058031007e009c00a8aeb001a1f8400e8011224e046201fc10b003900c60138031019a08ec00e4031804e00fc7d2803100aa017403784ed105e004400e802d0016003426b80151c02046402f8079078a0f1c7d7808d07ae02443d88d0304c23bda048c02d0fc2369a046c01d06e20d4c0cc8d3880f3005400e837100f21ec43e780371a86070c1f6811c80f334347d780651d2d017e80084ed105e039400e837106a20d541eb80e300be01e470f87e1161101e627688fd11fe2f644bb8c0712fd017e27680e5002200b40058af7110a2a44186826680bb00747d280a080ab0cc400e403f804e00fc00686f300be007201fc031003a003426b80550cce13b4700882f005a002c05183db062600447138a1f1ded00c600e8059007e13b407280a3002200b4005800d09ae01e42278055023232e42ac87e1152e29f459081ed00622c8a02cc0570039009e0138091011a0074085800d003a14cc016800b0f62036c09c805d002a025c02c408d803a00b4046801d1626113c0168deb003a002c3d884d7178601e404a4091803a0244085c44f0019024600e809101931f940064091805a002c547830d002a2bac00e8bc10f4a1ea4051835b070e0f6c53a800d1cbe1f845ba8c251cc22dca013c027012200545754091803a00b402c808d9fda38744b487df0fca0e1c1be816c80b3007402c8371005a0df46ba80a3070e0d6c00a802d00160f6c5918a7d16522dd45e2406f803a00b400587df0fca1fa47a24059803a1ea45f58c90804f0074013805797860032013c01d004e00be26b800c804f028c00e802d001600bc0248027001a1ecc3d887e5034e113c5f582611c3a0d6c12e83db01ca028c016800b062616344f78cb511be293c4c38a6300b22992013c027014500be00e83871a92009e0178a5901de05ec016800b197e23fc4bb87e1190d007600a902d004e2b540378a5700ae028c077801d002a1b84546802d145a002a037c02715aa01bc1678015205a00348778ad10b621ecc0b2803d01c901be00e809116c600b4005809100ae009c6318015205a028c00e82cf151a2b545398c8706ba25dc184889b0dda20041098b5e804f007400a802d0016009c008810b054200b4013808d0d7213b40728057002201bc00e8d75059e0054816861f196625dc4bd892101923c2c43d408d95ba009c008808d012305bc0d8408d804e0044037801d005a015c05182cf00161bd40068163126244545da8adb15a6266c5468ad114ae1114060808d11de222c48b857b0bb628c42f689d7075a0ca2046c05701460054816802d00162f3c5a98d9b1c623862013c29900ae028c00e8a8d14e60d740488add005a002c6ba82cf002a))) (q (ReplayFast.packedGroup 6 0xbdc25240c780ea028c4c48977111e078402c802d0de2092c013813b03223404021805903c201d44c48977111e00b4378813b03223404018889b086e256c109826d0692038c063814f00bd031e22981130372031a0a7c977119e16dc2a280f9095904ee11c895a826f00b410e86f10d5e35ec08781370f6a0f4c1ed819104723baa09bc3d7005a1bc43578137202e3a343da819107b60f4a09bc02d0de23f0a087c3d70de20594229811303220f1c1ed810f07a50466013807900ba042c0b340d5807e001404e80b580ea007c02c8011004e156430f80a31ccd029e02e810b18d9027616a81a8812b024416a85591ccd001600281a880a70b4c14840058f6a01d401383d301460aac16a861f000a3974022c7270e5203fc3898094800b087c016872300ea00740228053003e0aac394858308c210dc05183d305aa03e4013861f1fda017c03c80050aca1a3c267809d011a067c10e8a0900ce25dc4ba815d085a238c07f80d708de029c146814b103902760138fed00be01e4267868f0aca001430f85450e521f4c0c2897712ea10b4471846f014e132c0a5881d01ad025603c88e3027603fa029c2d5013a01141e9801d043e00b401f802700ea1c8c05a8031012a028c30f875914b6399c4ba897b0aca159c49081af00f203fc02980d6816b009c3ac80b514b625d42c2858301963b6406a84610d5604640338147050e03fa05ac7df016a1f3a04ec07507a6009c03c80a305aa02744ba8a5a813b187c003878f0eb21a24471894104b61754265871d09e2052c14682a9051e0e74416809d026e1f7441b897b08f2213a022c3d3043e00b403a80270462187c6c882ff00ae1784391814f003e028c10e808d19de01141318974843b1bc4882414f8462062c0a789748317009c0518a5a829f1d6434480270462187c6c882a30bc2250447180790e4e03fc389825e82770a3c09b411580be3fb400f40f788be160c8ab89d105fe239c032823a81bb070c1e9403f807e007206bc7290e4e204201fc21f005a00fc06b81c3035204241e9830d00ae0dbc18c83130636016408a802700f20f0c86f8051043a45c405981ff029e107c22b87f3027620d402e810b00b60b543cb87910bc6339c4778c6f116e388c2e7818b01ed035e01f821f005a03740e183d302120c341b7805719fa035c1e084610b11037610f802d03860f4c186805705fe06a201fc03f0386042201fc03f035102560668f05012900fe3cb821f005a009c03a87230f6a0f4c18680570786024416a803f0f9e1f7c1558cef12ea238c07f871304b900fe0288207040a07fc86f836507861f0417f80dd007e3b1c84c8faf06a902fe05f88ee843f1a5411141c9843e072400742658bc61732131c8e304b509863da83d284bf1c742e6828f0aca04da12ec39f0ba9095e4718257099e173212bc8e311ca202c18c89e284ab254438e422380ea1c9401641cb88fe231446487f304461ffa0d8c88d188224cc687892911c625044a6869d0e2e2e143ad8bd30f06133c22481cb0361094e03a801f209e1a2477b4251861a2f72124ca1d05d62432123c79f143506c616481b0809718b4025413b803204ea07fc7e101fd069e3f081a6847b16fc327423b8b7e184a11ac5bf0c21056e2df84de82af16fc0ad40e582ae0392118c5fd01c908a630080e4843f1914072421b8c72039210bc5f701c9072632180e4838b136407241c38f6a06a2076c79f01d906c6152887282a30c340a8404b8abe012a011c02313a504ee1b4813a81ff1ecc07f41a78e961f320ccc79f17e5002600c8008831b1e7c43241838dee08c201cc559007105ee1148eb2823f047c27441078abe041a0bbc0a30eed05d60318f1c82df3d8c2aa416d8f3616aa093c727024d051e03281468043008416b41698dfa0922012c02512c9059637b8fb282c70d945a641538ae608d20a1c6fd21c905063ce815282570dcc09541398c1a30ea09ac45313e504ae0828c04824b177c0724123a09e007c03a802d1b6227b45c24121803e023436f80c88017002c0c6411d801628ba08dc00b2129045e00589dc8217002c80440ff801603fa084c00b05e9013e005804e8203002c63d40f9801603e207ec00b181503a6005839081b7002c4ac40cd8016423a064c00b01f902f60059168815f002c8a740a380164032050c00b2141027e005907c812f002c81b4095801627a2048c00b1bf9023e005839a811b002c5424079801626fa03ac00b167101be005838e80bf002c579405d80162c4202dc00b167d01660058b0280af002c54f4031801629a2017c00b0e0900b60058b2e8057002c5a0402780162c9a00fc00b166900760058ae080371ec40d44015801626fc5668b39029a052411e400d87860bfc39a400b803a042c00a801f0022006c00e802d001600348938119004e127400f800d003a00ac26b84b30f66039400d91270fca0044016800b012212bc65c8559005e1ec43768f0f178e0d6c05187a307b62e1c8a281c903b2256c36782c708da00c430f862f0c62185c51989af16f220dc02081b7028610e407387f28063006c013849d003e007400691270f66039401584d7012232e401786ed178e1e8c8a281c9170e0784051802d00160f6c3f28f0f06b61ec41308559095e12cc00887dd12ee25d4479888f11c62e9c4ec81690fc238bc2738a96805f) (q (ReplayFast.packedGroup 6 0x1ac421b845d05aa3eec130805d0c5a155c2b487270e5201e404c8e730fba00743ef83d7135a12c405080ba813318b42ab856900221c9c39480790e4625d4471801d01561784470825680ef02ac00e40198352098403a801f055600bc00080090a9a142402e81a900321a2439387290e460b5406f862d0aae15a40088079061a3bbc7da8ef711de1f7c00e89ad07d217ac0a7401980ea007c34482ab005e0024284805d0aae15a400887270e5206a41118045000201e42f082171b1e1824305862d04ae007449989751cd61b044e287dd011a048402b877b07ae0f7c1ee89ad04260864186850f06b2013c0a480c310fa038c40d40098e4601141118085000206a4017807701c201742b480750556002404c8019206208fc3da80bf03be02a40fe8d8e817f076c14e91430d6902a60ef86ab003a30bc05540998f6a02142ab856900221c9c39480790e460f4c05f86b51f760b5431680d700ae027c04c830d0fbe00740558bef0bc204341eb87dd015225da086c057011a15a45b484b1082a06ac018835b0182035206bc207021902fe1e9805f0a1210dc35580178b5a155c393872900f20b5431680bb135a005c02b8051003902ee2b480110bd6052405f8574802f0c342b4801101763bdc47780d70af5002602f808500ee038404686e90ad2004400486b10d5e256c0f08fbb04261ed41e9813700ae027c104830d0fbe007403280610326118c0188017096206fc1b7834f027d04de4f5810d9b1e02b400e40e18de204ea03bc05d00be16b403a801f147a24e44418f1b05a900be03a8001008a088c0d48077005e3d3a06fc01d015a015a01fc019015a00fc05540b18ad200442f08dc9042d00be2b4846d092a122c248801f00be1b7401783d702b21f7c00e87b505aa0f4c2ac90b100ae0d94028806b0cda395c1038068805f017c00f86dd111a24e446987230162023401787f10062036c6458f3c8163272c1b6801c80ef088c0d4804500021c8c0cf80770162037c070876b09322e7401780190d6a09e413b826f04061ed41ab829f021a0bc400740e19d1a1b24046835906a205ac2cf82d50ab20074018835b0ad21f9c1b28f7f00ae06ac20380c10f9e178406a40df80be11b42b480110b8e3a34357808d086e1ba40b5803105aa156406f81b70182015c1b2801c81bf3e8409b40b18ad201d424380b1091e007c344846d0daa2234499801d05aa1ed42ac83d3115e435c68f805681631abc22e801d05aa38dc05587b51b1e182c45789eb22a6055c07080b080ef088c03b81730e46011411180770002037c046819f03520aac03a856900221ca403c801f0d12007416a87b5168e15641e985a10062186401a82c7035e083402b830d01ba3bdc42883af072a0f7c4a28254835f168401a85a50fce0d3416f821f0ce2106a0b1c08d0dbe027c7ce8213041901de0cf8001008a06a41118723035e0074026808d00be15a400887e705aa12043da85590062036c1e9804102c60884071810d001e09047d0820d06b6015c060830d00ee112c6a842218b520d64120803482c7023402f804105aa1564374802f0d621abc0f0822102c60d6402b8213061a064a110c43701c60434007821f06b60d9403b80c100ad087e799835117620b7c22b8bef082906be00e836d1e1a04da0cfc0450b72007206fc6fd1af616946d680de830b421402e41678ab201e412b8260829f33e401841379de6003a06ec569002203041b1825081af1a3c09b40458386011206ac03100b2004402f80db086102761af8030808b007408483d3008a01640088191000201d403c8723044606a4394872705aa0aac1ed809d015a0f0c2f08d8f0c12182c0548207208625dc19987dd06f618643168ebd1d8e017484c85a2813b0f4c0c8801d044600040d483db0556011402c82d50ab21f9c03a87270e52042400880790e46015c05d888b013a047406e80d7063e035443d8e2f026f1a4401040dd87a606440d483db008a016416a85590212004403a801f04a6002c30c862d12ea01743b0877b13be168206bc21d0de2363c35887cf03c23a2a05dc8a31dde1a3c34887110d1902761ed87270e521c8c51480d7013a0eac3e785e10152229c4a189770ec21f743be86310c5e207414683a7104a172c110871d0d1e278a054c5591c5e21ec34887110e1e278c054409d8ab20c9c05d80d51c5e027443d40d5914e25dc1d183a102960524386828d10221f74317881c818f002c16a409d8d221fba022c01d0446000439181a90087181461380aa800b1b7c0464001843e01d4002805901aa000402b81c307a6010c391802d004e027403282070d6a1ac415586ef0352017c23180910416107c48d804505a9027610f8075000a016406a81c307a6010c016809d004e01e405182ab03521ca4393809105aa1564063891b12ea33ec30e87d900be26b4377815d0225031e16a807911c6209c07f40438086009a04ec059004e03342db805b00da017a000c0dd01460002021c5e3013900fe22b8098800300140088001003a06a4130807501461c8c10f800501aa06a409b898912ee223c479802d0de21ac40f086af086e08746bd87270e5245fc02b8059007e01e42ce8815101e031c0428081008620e4680805d032244b47464043810a01e440a880f12ee233c378824b004e00c40218385232e011c02f85b70a8a) (ReplayFast.packedGroup 6 0x7c3d88075000228144a18d0f01f612ec01590be826f04c400e811d0036000c09985370f9e0eec1e98137004d04ce3f3809d10ba0fa42a78bee8263000c00d811d003a06a4098813d004e06fc3f3809d10ba2fbc16a813f00b21ec403a800102663fe469f413d83521ed41e9805f0a8a04de3f081910f6201d400080f9038d04d63f08d1081770b542db87e10c3e15642f1820b123a246c48c88f311c62f3c2ba85cd19de1f4c05d84410872145c70241318352007409887e7004e098402f8545003e1d3c36e8135032104c600f81a900be064402b830b0036007409b83ab17de0f141dd83d307b604c40df885d027a016409fcff90b0504f600f805f0dba1e7c09e854b027e017423b8557072e023a09fc1bf1efe186410d85590f62094a09ec1bf007d04c6270874f0dba01e401380a30a8a26ac4bb897512f2343c452894f1b3a428c09882d4826f007c3a7805f0dba06a4001801b0322047400e809d004e15140e183d3026b1e543d880008267017c0c88057061600b4057896282631b740a58149029a20b440a87531b6a1fdc34584710d7902ee0d68dcd049e1f4a03ec1bf00f902763f38d590f9e0c0c6c7403d843a1bc46c880ca8007000c00d402586421a8a00dc191013a015a001c1a90f62006c02f801d023a00940d480bb004e15140c8802d015e028c00181310f26015c08d872300ea0aac0e38cd1007a25344a5894903ce07bc4958941179e1a6c38c867d0a2a33ba05dc1bf017602a2098c1a90036017c00e811d004a04c401380a3015e1c8c099894b19a21ec41554133804a064402b830b0236030c4724131837e02a40d480bb8e7602ea001c7230eae06b44ba89791282253c6688783004e0bcc16487e7170a3564001807481871ec4080401b823a009400e80c3003602a60df80a90e81030e24e805700f20094016811b0e46064408e801d06b6028c01381a90186006c03a82ab1a86040408881310ab2157c30f805d200a33bc51c803312ee25d44bc801f0246343c4718941129e3ef415282ae8263011c391812500b208c461d858300ce10dc18182c114020a1413e89270dee084c5cb8c61003d049624e80790aae15742ad805d0066007c049832f125225046b0869d0cfa079c0b08bb882230c2c472885910a230f44a58975124e25143c18cef16a21a7449f87190cfa3abc0f3851481c31a043a78e648187028c07c40a98fce02a43a284ff007d02ee6c787e7007e05d427f806680fb011c6e98db9032a426424481348093011c6dc8103028a003c024817f232100960d4819100ae0d7c0188025023a00741ad88eb0e7a0f1c05d80c30fce182c6ac8301001e01f40d2890f0aa1030e399802501760f5c03a801d0322015c1af803111d606e415583c70e46028c01390e701861f544bc894f0222038402f411187ae064402b835f00620c2c08e801d06b6011c37e800923220164007810300ba042c2ab82530376060a05dc73300ea00740c8805706be00c447581b905560f1c39e830b00f2009434a8723023a092c1ad81f50826028c01382f30602030c00780bb0a8a017c0048059021a25dc4ba897911fe38bc4a7878302060174053865d0aae1bac07983150fde24f2081c1031b7104363b0826081771c8c3c380bb1bb103ee02386fd098502a618182c31ab1009634a87230322047400e835b01521944051805706160d7c018810d00be1bf47b6801100b206a439988eb00ea0aac0dc81110f96021402e810b00b632ec2ab82c5048e25dc4ba831501c603cc2f688f31c5e36f401282dc810b011c04280330916007c07d8dd3098237dc1798dc10a6e14843c381250016252a088c1b9078e02140418e85082d04360868733035104360548191055606a432880a30e4602ec3ea8979129e038607c8cd081bf125477591370426290c2d440d78ca2017404b86270265030e39181a9017f0ac405dc3db04c102a605488eb035102a6013801d023a0d6c03181a9010a020c74281f480e718ac31487d10f12428c757807316a901de1e3811280933d6409e40459b72040c023919101f6003c1818a110916019c27d84c0807f1f9c6c7867e805f072c4ae40178b062d0c2478b4f009212ec27e85250aa5002616681a880031c8c00082230352002402c86050b06118403b400980ea1c9c39482230352011400080790e4615a4008802f00ba155c0048017003e1ed416a83d30c5a00742dc80190ef600fc02b80ad0262014201fc62d0e961a242ab856900220c34858887b1dee11f448589ad0bd60524405401987a61d2c34481631f6a01ac02b401783520b5400081a9015218240328063055600bc39180450446002400c80bb011a017402f85ad0aae01d404c803f0d6a10dc00b40bb968a1bc480b86ae807f092c00e85b9007e01a433782091f2a0d441ac876f06de020408840a9805e01743918001008a088c0d480090032155c05486b50d5e1bc400e87e70b7202ac5f785e11b1e081c15c81fd021902a6155802f00ba1c8c0008045044606a4004801900be16b42ab8075086e405c7e186ab05aa026400bc7b5002e0f4a04cc62d099a11cc29d899511fe20aa00cc6ef23123f0c358843708ba11b416a805d0ad20044316801d0fce16e405585e11b1e14d485d81bf0141002601782230352011400080750e460214284800905560064377918901c2)))) (q (q (ReplayFast.packedGroup 6 0x181400e83c306f21cac07e8ca7121105be00e87e701d205ae1bd81bf0cd905a63168e1f1af21f72034c06902c700741e18f6480fb0e1403e40df81e60aca04dc3db0d722d4c777880101be1a3c34882131f86256c249809b058e068a0b0c985003901a600e87e7078601441b2820705c206f4034415b913623fc4008ba91b8d05665ec8929003a0f0c4728b6f066617840f08c9f0159055e36a822f015d04662c18179023219d433f863f037e2e7414b40d984b2181400e80ad00a203644919182801f22bc12c8605003a1ec427585b9001e09041068fe502ae04e45de80ab1a8610f20abc01d09d616e4457800f04823f9410682590fce05e421e8358829f23ac055414989d62d3c51f40cf8c0a007405689230b0607c423284930d51010e00e8043019e32520a3c8dd19ed0036006801c818b434438c40a78ba61c541d340a5804e01e402e810b014e3cec86d8511014a25dc4ba88f311fe250470980c5224a1c5c23d81d5042102de2ac86890db2018c222895f0d360c6c2f580b7124d05162ac85eb20c504f6377822e82770ccc1008d8e826f1bc48b68e8d05de04ea098c079000201d43a5808a823b02bc02f802d00ea009c0858134819f1a9c0be406180c2033a08cc4fb02dd044e14589e281f7340c03c8027005a01d4000801f0e9606c2072c0590ab20044384800100f2214443d8ef7128a242c1ef8719011617ac413406583220f4c0848f0080c71b644b1403f840e1ad4765833880171c248278063003e019407281bf007e1f9c30481d100be1b7402c80fb0d1214dc27f819d015a0eec02b83d3061a06140df80590e12000434486790c32086c0058559129625d477b878503420f5c17984b10321039601380e50c3e0b52072c0a3004e007c384904f00c6016400080790fa625d44718941224a0b542ac85e3104e0982031c7090002007c30680630e9603940518949179e024467741038dba069a07dc70900020044003860d00c61d2c50289411296039601380a318763be402f40c3812204d204fc0c3013e023a061c3c32025027e306809f1876017a05ac70901460aac65d8fb512ee0f4c495887b0eda0c2c0468e490321027e031860d093a160c21b846101460244016811b015e4012043c7b5013d0216371813480c718343f381bf027d012e377848f0d9e076479582ed0e92009c0ed81a9009225dc025819104862d443e987d504060f4c30f83d7003a044c1dd80e50751012e2478f2b0e92065c2d486190fa50126377848f0d9e076403680311e560bb44478049032e41d42d4404983c206441218d01040a015a022c3e10eca089c0fd4003800606a2012c1b502050086042804880071ec4001401b8ab20382001c04b00b20074001802117de01143e787df004a00b408d811d003604c40998057032201d400081010556021c09b80fb00c6042a043c5590aae049402e8063806600aa025c01d000600845f780450f9e1f7c012802d0236047400d813102661ec404880f900ea160c21b9004808b009400d811d0262011c00e835b008a36441818063056a012c37b8d0880c7007408e8003008a3644012814703c2030c00e811d0036000c0988133004e0114118861f01460094016811b0322018c02e855f1c4e0982031c11b00661ec4015800119da2712022c01d0042047400d8003026204cc1ad82d5046a06e40c08dd2804b007408e801b000604c4099805703221bf47b6805901461bf47b68695004e0c2c3d887b507a60b541ed80b50bc600cc08c40218262009401080111e0a046a010c06500c604c408e80450dee044c00d8131004a0474022803300ba021c00e80030266042c01087df0f6204de0c88057061601d40808e0c81f700b402b819100ea000408082ab0221011600e811d0036000c09881330122007c01087df023a04c40c880570616011437e802d05aa03842ac813900b1021e2ab8c3b00b1012e0ee8086808b0b5400f801d00421f7c0328063023a006c09880470322015c185835b022600b479780e1081610442af804500b9009600e80210fbe047400d8003026204cc013819100ae0c2c2f0860d045213f4280801100b2156430f8025003e038407d802c804b009c30f80590022006c08e804700061bdc0199189097a017402d802d08da012c0624021803a047400d8003026204cc013804703220d6c01285e10c1a13f4280801100b2008437b8033232e12f48ca805d0216016c236800f16ca06d40598dbd034a105c1dd80a307a60f6c6fc4021804a007408e801b000604c409987b1004103ee37e86ae8043007c30680590452156400885e109c2009c0c88057061601d4000874b0d1221ec42c890b128628143da84cf00021c64477855900f20f4c147828b104e005401086210af2022c32c83af02e100960988c3b003a000c3e783bb00c6047400d81310266004402c80fb086e05a40168025003e00ac3d88681026212740c88057061601e403a80010e9630f46b0855d0ab6155c49480a3065d0096016805900220f4c00e811d0036000c099819100ae0c2c019805d00b6155c3d88001020222e442c8807124e00942bd40fb80b204dc00e8003023a006c0988133004e011c28384c501f61bdc01984bd232a0174085805b08da12242ab80c511fa238c09e8265038904f60ad82d481f7000c09b8507098a047400d8131008e) (q (ReplayFast.packedGroup 6 0x403a8101005e1bdc0c88027001e017400e8cbb12ee25d449588ff128219f40038033070a011c04f82ad093e019c21b83031b661a8a019c00f004e0174018827105a900be0c8800f0216017400e80590aae004401382c5016a03bc02b803b00610086007801b0216009c016805f0f62021403a401b803a00840b2801b00ae1ed41e9830d0236003c02e80af005e017c057801b00ae1ed41e9830d023600b4007805d006203f43d8800100ea040415582d50abe18b461e8099018a099c21d811e805f1ec40008101027e00b402c80bd212d008600d811b001e01743d8810105560b542af862d0f6a0192007c00f02c60082012c9410cf9008601287b100ea0084013800f012205dc014c02d00be02bc09a40258f62040400e800f0556000401680210146009c125801100b2314402f803b006200940488032804b1ec400081010042028c013802d05560164628805f0f6a0f4c00880750e420644084876112ee0b6c43d4021803a003c1e181731eca003c00d802b0f620404016801f05aa0aac03a80010b1a004402c87b50ab20f4c010849d02fa04240328c3d018a0e5c317863108420a3411b402187a60164008807900be018c05b810902a6036a00dc01d06f20f0c097813b0159003e12580570036003c34a87b10f6a0b54000807505560f4c186814f002201642ac8021003e1a2443d879901ca03144a188950c5e18c4147828d051604c441b81f30b39008600d800f029e1ed41e982d50f62015c09b8003027a0084018813703221bc4186807500f2092c00880590a3a036c2ac80c1013603b2010c09d02f1003e3d8802d0236006c00080750556008401280590c0a096400785830f6a04fc0a48191086e0f4c30c815707a22802012c021020200040168057004a1c84095805f015e00c406982d4804b008400d8101000200b402b81910616009402f80af171e0b52012c6f7045d008600d8075000200b402b801f0042016401487b507a60c34012803500bd00a601080590056007c00d807502020aac000802d0236015c03c800303220c2c0638899126603446308db5004a017c054803100520b542ac80c510f630f40c68943087e0a9c3ad8a0503f214540298ef6804b018c16a40218056007c00d82ab000200b408d801d0fce181412c813f0b0610dc08c8c41027211b40558d43052d006e00d87b100ae0084012801100b201d409b801f01461ed41e9830d0129009600d87b1026e007c03a8001004e0024081402180361ec415580750002028c0138057003a000c0c8830b004a00f400f802f00be1bf402283850016050c03381b9038206040104045804e007c344805903220c2c061402f855601d4000802e807b01640c8830b0556028c00e86f1007a0b8c5d782130096346435986b10e7e043a01ec0590022064401380bb00bd00960c8801b0f620aac03a80010146009c004805f004a007c017c6dd19a225245e7810c804b064400d87b101461bc40178025007a032c39f8f84805f0aac03a8001017d009600d802700061ec4051805705aa00c435c800900be15140c8830b04960aac03a800100f2187c3da8cef07a625dc4ba897907b628b4447889b12823ad44a78dfb01ce03ac66087870596022c0e981a2803700b43d882ab014601d4013806100b23d7c02f811b049600042c6805700f2007400d8721004a007c0158031019a1ed41e9830d00e615742ad802f124e23bc48c888b01c2279a019c02b005a01d40008079024633bc8028a3905920a944bd844712420554409401b805a1ec415580a300ea009c03080591ebe017c08d81010002163402b8079000606441858033003e00ac00d804501260444092855d0ab600c419780fb045618ac027403383220c2c02c80270066030e01880c305a903ee677900512ea25ec2b7892102aa26d2061c5590bc6075a030c569005a046c3d880750002028c013805700f2007407d80c3093a1c84012801f005601841eb83e707d616e487983d31e6e25dc4ba89790c32072449588e31282253c7de8123200a0504147818e818700b4013805f015e030a07dc569005a046c3d8810100ea0aac000858d0146015c0c8817b003e00ac0888183093a0b540008075003e024c013807901f6187c2b3856508fe3e7446282250fe5060e013810380be040c16a417b83221ec403a80010146009c0bd803300be02bc2a281c704c105ee08d87b102020aac03a800100ae0b5401881910616028c013861f19de25dc4ba897b10f6250449087170b8a3b2402f86f702f5038606085ef0b3a05542bb828103ce18a434c804f122a3ef44bc402f979e2e5c4388dcb005d01ce340874f01c221ec0eb8655129a25dc03987d48037187c00d4133814604ca082cee3020905fe16f8fba820b09241228a1c804b04145a38025144a0852030c01d06da272c7ad8061138d05de00e813900fd04ce504861f02ee2b12054c01d02661ec4054409d803a21743e2809c82f300741c281bf02c6053c3f3867f0cf205d429288eb0aa226a47fc86b504f637c4649414f803a1f9c30288bd0b0605d4230814e806b00d400e836d0fce05e433a860903ea3cdc2dc4035803a3c3401a4179803a0db42a6854f02f105f600e87e70786415c7868d8f006a02b43b4867482f316e40fa413f8c0a00743f381bf015204fc05541738c0a007449280ac82e3) (ReplayFast.packedGroup 6 0x1c3d880750022002404687e70f6a0f4c18682d500b215640058191198a007c1ed82ab0f9e02ac1d5801700360e947fc86190d6a1f740f085f2803713841ed830d00b2004402e801b0c5a33d407287dd0d1e25dc01c888f0045000602b800b000e003c004801d00de000447581bd005d002e00e800f0f6a0f4c18687b1055601d401481bf06de00bc055800b00560f5c016402f803a003c3f380090f8e00da016c01d001e1f9c3da83d30f6201d403c82d500121f3c05583ab002e1384026848100ba18b4072868f0d221f744ba88a50742044c1d1402b803a003c3f3800900a900a600382d500b215643da83d3061a1ec403a8011000223ac0ae8029003e0064344863110f6250c0984029803a003c003800111d606f43f3873f0f8e05d402c8031018200240468363003a003c00382d50ab21f9c3da83d3061a1ec415586ef027a0174050862d01da2f3c63787dd1c3e0f5c07183591f5e1062000c05900620304004808d06c60074007800705aa15643f387b507a60c343d88075000201e400886510f9e02ac1d584e102be0374449888f0d12201c421801f002e017c06d8041193223dc0a28129030e06cc21b88550d6a20b40f082fb0516208a00bc01d078a001c3778076800f00740078009002e0f0c3d882d5011a01d4155800720261ed401883d301b2064408483db06c22dd400f80cf00ba18b40cd4007801e005c3d882ab0012045c16a807502020004016808d00f200443da805907a615640038191021201941e7885910f630f406286310c5e007c4778943087e0a3c146808b02de013c2f580b90af1001e007801705aa01642ac87b507a6004400e87e70f620aac0048117020201d4000802d00f2437c028836503c219b434e8007037a06fc4938ebd00622e046c0812d01d208ca00bc00f0012046c00b86050f621ed40468057005a023c1e981ed061a0b543b68649124e24bc5e78b81112a1614155867d01662e142e4832b072a1f7200bc7b1002d009e0608b9917be02c2012cde31731008600e87e700120fa42a68ca3047a02041828e108037016402e80a10b5a074402f4017805a016402b811b020201d416d8009011a1db44938eef04c1003e3d8801b004a003c0048017001a1f7c3da83d303220234013800100ea00843b0401785aa01d4080802d0002009c004808d001e0644012801d00360f0c30f811701460aac0148cef1472404c4bb8975000e00c447f8d0f128209341388189024201748028437002d00963d882d500b2156401385e30f6a0f4c03a8009011a003c0c880790022187c0518133004a389c4ba897d029a052c347869111c6173441384cd1052013a012c5e30c3e202c7218cee804325dc4bc8d0f129e3ea45ab8114803301d400f904f0d120392007c009003a0234013800f00360f0c028836501461ec4155800100ea0b5430f8cef12ee25d44bc8941129e06245ab805f003204143da80ff01f20f4c1458a390f020bcc2a181e90106327420e87bf01ee0164024801f0bc61a240b34019804e006c3d880750012023400080a305aa187c6778979129e2d5c02f82ab12ea25040c4897711e6003c00e805103fe437c059836500ba157c0108def00f63fb436087b503d6007c2dc8018804301742af802700b2016c738401b804e002405187b10556000403a82d50c3e33bc4ba89410312021a007c02d0012045c013801d0146003c1e1805103c21ec4155800100ea04040038cbb0faa01741eb820f02fe0832003c97712ea24ac4a0869d000e19f2007c11b0146021c004c01b001e017400e8009002201642ab87b100ea0aac0108191004a007c0b086f100ae000c01587b505aa0f4c31683db0fba25dc0ad80a10b5a01f402f402b8616017402c855700221a5403c80270216028c65d82c512ee25d43af80f501e638bc45283150bc617b42f7815104c10096007805d0d121ed416a862d00c9008600d801d06da008400f86f11b3d008600e801b00d6015c3d882ab00ea0024007805d0d120b5431687b507a60c3407240098036003c02e87b10012000403a82ab00be008400f802502c2064402b800306160b542af862d00561ed402183d3006203f41ed814680570174316855f00be009c051809719761514038842512ee25e44bd80ef113623fc4a789210f0e3d046e280d6804b007c3788fb30039008651e8f6b029e009a00dc025003a008400d811b0786014482b807f03ee36440e6401b8f6201d40108569003a00941b6833d005a006c00f86810056003c02e824b05aa157c316802f0f6a0f4c0198057078605c482b8def020e2b2402f403380ea000400f874f061a35dc1cb80c51dee24cc23e828f051a0f7c019402f8c5a01d4000801f0e9e00b4340802b00f2009c051818b1fea3e7409181b1200a024c51c897512f2073c16882a508f6238c4a0894f01e1008600d801f0e9e00b4340800f00ba004402c85570f62000403a8021001e017402c802d0036007c3a787b100023b4c02f8075004a1a0401587b507a600bc16a403381120322017c00f00ba01642ab8011003a0db4016862d01ca0c3402b803b0142056447e897502d1009600d801f0f6201d4016800f00ba1d2c0c8868105aa157c31687b507a601940d08007004a25d2010c02700b6028c0b680a48037003c00e801b00421ec40b2811c804300b400d80210f62))) (q (ReplayFast.packedGroup 4 0x53c00e800f000e0b543f387b50f6200240088079011a015c03a83d300b20aac1868559000217846c782a3000a000c0c88cc507b6007c00581bf00260174036805f074a186407287dd0d1e1a444ba8bcf114a238c09389e3014d004e1ed80590ab20c3403c862d01ca1f74348897712ea25ec44788e301be28a414d400b801e001c3d880750022002404687b507a60c3416a80590ab200140c88cc5003e1784018801511f604f402e4005803a003c00387c510ba178416a80590ab21f9c3da83d3061a1ec41558011001200140df836f082e0b841eb85b90d621fc402e862d00321f74377897500be16b40094005801e363c15185e1000e0b5402c85590f6a0f4c18687b100ea002404680310016017400a813d003e006400284672161005602c8031018200240468363001e363c15180070f8a178416a85590f6a0f4c18680790ca2017c06d80d50dd201040588199004e23d447c83af03c2234442286b5025210dc0c38ccd036615040f2400b86c60f4c186805900ea01e4316802519f203940f188ef0d1e22dc11680151015000600e800f000e0b5402c855900ae1f9c3da83d3061a1ec403a8009011a004400580030322331400f8001002e23ac00d806d02e9006e003801711d6007400787c70e7e1f9c16a802102e9005e007801d037e) (q (ReplayFast.packedGroup 2 0x1c00e800f0fce000400680090f6201d41e18549011a1ed4034810905aa01642ac8191198a007c0b783d300620d9c02e813d0006363c3e2803e80070024046801d001e001c3d880750fce00041e185490f6a01a408482d5001a01642ac8191198a007c1e9816f06ce017409e80ad02ea23aa000c00f000e) (ReplayFast.packedGroup 0 0xd48009003a003c3f3800102d6)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h56 h59 h60 h62 h63 h108 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223028 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3331,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z882,Z3968,Z882,Z882⟩,Z1620,Z2363⟩,⟨⟨(R u71 Z311 71),Z3540,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1001,Z4042,Z1001,Z1001⟩,Z1769,(R u57 Z2490 57)⟩,⟨⟨Z506,Z3721,Z506,Z506⟩,⟨Z1194,Z4118,Z1194,Z1194⟩,(R u70 Z1949 70),(R Z2695 u120 120)⟩,⟨⟨(R u70 Z677 70),Z3897,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1416,Z2161,(R u56 Z2880 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3385,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z909,Z3988,Z909,Z909⟩,(R u1 Z1644 1),Z2386⟩,⟨⟨(R u1 Z376 1),Z3579,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1056 u69 69),(R Z4061 u62 62),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1802,Z2565⟩,⟨⟨Z538,Z3762,Z538,Z538⟩,⟨Z1283,Z4140,Z1283,Z1283⟩,(R u71 Z1988 71),(R Z2749 u113 113)⟩,⟨⟨(R u71 Z726 71),Z3916,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1450 u61 61),(R (R (R Z2217 u105 105) u108 108) u123 123),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨⟨Z161,Z3436,Z161,Z161⟩,⟨Z942,Z4004,Z942,Z942⟩,Z1704,Z2415⟩,⟨⟨Z437,Z3641,Z437,Z437⟩,⟨(R u70 Z1102 70),Z4080,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1850 u108 108),(R Z2618 u59 59)⟩,⟨⟨(R Z577 u108 108),Z3803,(R Z577 u108 108),(R Z577 u108 108)⟩,(R Z1344 u59 59),(R u56 Z2023 56),(R Z2800 u120 120)⟩,⟨⟨Z786,(R Z3934 u60 60),Z786,Z786⟩,Z1519,Z2278,(R u125 Z3187 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3500,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z974,Z4024,Z974,Z974⟩,Z1736,Z2458⟩,⟨⟨Z473,Z3670,Z473,Z473⟩,⟨(R u71 Z1144 71),(R (R Z4099 u32 32) u60 60),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1905,Z2657⟩,⟨⟨(R u6 Z638 6),Z3843,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1383,(R u57 Z2078 57),(R u63 Z2821 63)⟩,⟨⟨Z845,Z3952,Z845,Z845⟩,(R u63 Z1552 63),Z2329,(R u63 (R u56 Z3272 56) 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3339,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z892,(R Z3974 u60 60),Z892,Z892⟩,Z1626,Z2369⟩,⟨⟨Z315,Z3550,Z315,Z315⟩,⟨Z1009,Z4048,Z1009,Z1009⟩,Z1775,(R u57 Z2499 57)⟩,⟨⟨Z513,Z3735,Z513,Z513⟩,⟨(R Z1215 u120 120),Z4124,(R Z1215 u120 120),(R Z1215 u120 120)⟩,Z1958,Z2700⟩,⟨⟨(R u7 Z694 7),Z3904,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1420,(R (R Z2168 u105 105) u122 122),(R u56 Z2884 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3408,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z919,Z3992,Z919,Z919⟩,(R u1 Z1656 1),(R u63 Z2390 63)⟩,⟨⟨Z391,Z3595,Z391,Z391⟩,⟨(R u6 Z1067 6),Z4066,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1823,Z2580⟩,⟨⟨Z551,Z3776,Z551,Z551⟩,⟨Z1293,(R Z4145 u62 62),Z1293,Z1293⟩,(R u71 Z1997 71),(R u56 Z2757 56)⟩,⟨⟨(R u71 Z732 71),Z3920,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1475 u89 89),(R (R Z2222 u105 105) u123 123),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨Z188,Z3443,Z188,Z188⟩,⟨Z950,(R Z4010 u60 60),Z950,Z950⟩,Z1715,(R Z2431 u127 127)⟩,⟨⟨Z450,Z3651,Z450,Z450⟩,⟨(R u7 Z1113 7),Z4084,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1860,Z2630⟩,⟨⟨Z590,Z3826,Z590,Z590⟩,(R Z1348 u59 59),Z2038,Z2806⟩,⟨⟨Z792,Z3940,Z792,Z792⟩,Z1525,Z2287,(R u125 Z3194 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3509,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z978,(R Z4029 u60 60),Z978,Z978⟩,Z1744,Z2463⟩,⟨⟨Z478,Z3686,Z478,Z478⟩,⟨(R u71 Z1152 71),Z4104,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1915 6),(R u56 Z2666 56)⟩,⟨⟨(R u6 Z648 6),Z3861,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1404,Z2117,Z2845⟩,⟨⟨Z856,Z3956,Z856,Z856⟩,Z1562,Z2334,Z3309⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3372,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z897,Z3980,Z897,Z897⟩,Z1633,Z2377⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3568,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1025 u5 5),Z4052,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1783,(R u57 Z2506 57)⟩,⟨⟨Z522,Z3746,Z522,Z522⟩,⟨(R u57 Z1226 57),(R Z4129 u60 60),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1968 7),Z2707⟩,⟨⟨(R u7 Z703 7),Z3908,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1426,Z2181,(R u57 Z2918 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3417,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z926,Z3996,Z926,Z926⟩,(R u65 Z1673 65),(R u63 Z2398 63)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3603,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1077 6),Z4070,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1829,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z555,Z3784,Z555,Z555⟩,⟨Z1312,(R Z4151 u62 62),Z1312,Z1312⟩,(R u71 Z2003 71),(R u56 Z2766 56)⟩,⟨⟨(R Z760 u32 32),Z3924,(R Z760 u32 32),(R Z760 u32 32)⟩,(R (R Z1505 u32 32) u62 62),Z2228,(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3467,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z955,Z4016,Z955,Z955⟩,Z1721,Z2435⟩,⟨⟨Z457,Z3656,Z457,Z457⟩,⟨(R u7 Z1122 7),(R Z4090 u32 32),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1874 u5 5),(R Z2645 u123 123)⟩,⟨⟨(R Z602 u5 5),Z3830,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1370 u89 89) u123 123),(R Z2060 u120 120),(R u56 Z2812 56)⟩,⟨⟨(R u1 Z806 1),Z3944,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1530,(R Z2300 u61 61),(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3515,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z985,Z4034,Z985,Z985⟩,Z1749,Z2470⟩,⟨⟨Z487,Z3708,Z487,Z487⟩,⟨Z1158,Z4108,Z1158,Z1158⟩,(R u6 Z1925 6),Z2677⟩,⟨⟨Z656,Z3880,Z656,Z656⟩,Z1408,Z2136,(R (R Z2857 u120 120) u127 127)⟩,⟨⟨Z866,Z3960,Z866,Z866⟩,(R Z1583 u127 127),(R Z2353 u62 62),Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3378,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z902,Z3984,Z902,Z902⟩,Z1637,Z2382⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3574,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1037,Z4056,Z1037,Z1037⟩,Z1795,Z2560⟩,⟨⟨Z531,Z3758,Z531,Z531⟩,⟨(R u57 Z1234 57),Z4134,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1976 7),(R Z2722 u61 61)⟩,⟨⟨(R u71 Z717 71),Z3912,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1439,(R Z2194 u59 59),(R (R (R u57 Z2929 57) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3427,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z933,Z4000,Z933,Z933⟩,Z1695,Z2409⟩,⟨⟨Z428,Z3625,Z428,Z428⟩,⟨(R u70 Z1095 70),(R Z4075 u62 62),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1846 u108 108),Z2594⟩,⟨⟨Z567,Z3791,Z567,Z567⟩,⟨(R (R Z1320 u89 89) u122 122),(R Z4159 u60 60),(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z2016,Z2787⟩,⟨⟨Z777,Z3928,Z777,Z777⟩,Z1510,Z2236,(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3483,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z964,Z4020,Z964,Z964⟩,Z1727,Z2442⟩,⟨⟨Z466,Z3663,Z466,Z466⟩,⟨(R u7 Z1129 7),(R Z4094 u32 32),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1886,Z2650⟩,⟨⟨(R Z627 u69 69),Z3837,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1374 u89 89) u123 123),(R u57 Z2070 57),(R u63 Z2817 63)⟩,⟨⟨(R u65 Z821 65),Z3948,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1545,(R u125 Z2305 125),(R u63 (R Z3235 u61 61) 63)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3524,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z992,Z4038,Z992,Z992⟩,Z1758,(R Z2484 u108 108)⟩,⟨⟨Z496,Z3715,Z496,Z496⟩,⟨(R u56 Z1170 56),Z4114,(R u56 Z1170 56),(R u56 Z1170 56)⟩,(R u70 Z1941 70),Z2687⟩,⟨⟨(R u70 Z670 70),Z3884,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1412,Z2140,(R u56 Z2869 56)⟩,⟨⟨Z875,Z3964,Z875,Z875⟩,Z1614,Z2359,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3333,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z884,Z3969,Z884,Z884⟩,Z1622,Z2366⟩,⟨⟨(R u71 Z312 71),Z3543,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1002,Z4043,Z1002,Z1002⟩,Z1772,(R u57 Z2493 57)⟩,⟨⟨Z507,Z3722,Z507,Z507⟩,⟨Z1200,(R Z4120 u60 60),Z1200,Z1200⟩,(R u70 Z1950 70),(R Z2696 u120 120)⟩,⟨⟨(R u70 Z679 70),Z3900,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1417,(R (R (R Z2164 u105 105) u108 108) u122 122),(R u56 Z2881 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3386,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z911,(R Z3989 u32 32),Z911,Z911⟩,(R u1 Z1647 1),Z2387⟩,⟨⟨(R u1 Z379 1),Z3589,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1057,Z4063,Z1057,Z1057⟩,Z1820,Z2566⟩,⟨⟨Z540,Z3763,Z540,Z540⟩,⟨Z1290,Z4141,Z1290,Z1290⟩,(R u71 Z1991 71),Z2753⟩,⟨⟨(R u71 Z727 71),Z3917,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1451 u61 61),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3096⟩⟩,⟨⟨⟨Z162,Z3437,Z162,Z162⟩,⟨Z945,Z4005,Z945,Z945⟩,Z1705,Z2419⟩,⟨⟨Z440,Z3642,Z440,Z440⟩,⟨(R u70 Z1103 70),Z4081,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1851 u108 108),(R Z2619 u59 59)⟩,⟨⟨(R Z578 u108 108),Z3805,(R Z578 u108 108),(R Z578 u108 108)⟩,(R Z1345 u59 59),(R u56 Z2025 56),(R Z2801 u120 120)⟩,⟨⟨Z787,(R Z3935 u62 62),Z787,Z787⟩,Z1520,Z2280,(R u125 Z3188 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3501,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z975,Z4025,Z975,Z975⟩,Z1741,Z2459⟩,⟨⟨Z474,Z3671,Z474,Z474⟩,⟨(R u71 Z1146 71),(R (R Z4100 u32 32) u62 62),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1909 6),(R u56 Z2659 56)⟩,⟨⟨(R u6 Z642 6),Z3847,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1389,(R u57 Z2080 57),(R u63 Z2823 63)⟩,⟨⟨Z847,(R Z3953 u32 32),Z847,Z847⟩,(R u63 Z1553 63),Z2330,Z3302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3341,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z894,(R Z3975 u62 62),Z894,Z894⟩,Z1628,Z2371⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3563,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1013,Z4049,Z1013,Z1013⟩,Z1777,(R u57 Z2502 57)⟩,⟨⟨Z516,Z3737,Z516,Z516⟩,⟨(R u57 Z1220 57),Z4125,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u7 Z1962 7),Z2703⟩,⟨⟨(R u7 Z697 7),Z3905,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1421,(R (R Z2169 u108 108) u122 122),(R u56 Z2885 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3410,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z921,Z3993,Z921,Z921⟩,(R u1 Z1659 1),(R u63 Z2392 63)⟩,⟨⟨(R u65 Z396 65),Z3596,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1071 6),Z4067,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1824,Z2583⟩,⟨⟨Z552,Z3778,Z552,Z552⟩,⟨Z1294,Z4147,Z1294,Z1294⟩,(R u71 Z1999 71),Z2759⟩,⟨⟨Z739,Z3921,Z739,Z739⟩,Z1481,Z2224,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨Z189,Z3445,Z189,Z189⟩,⟨Z951,(R Z4011 u62 62),Z951,Z951⟩,Z1716,(R Z2432 u127 127)⟩,⟨⟨Z451,Z3652,Z451,Z451⟩,⟨(R u7 Z1116 7),Z4085,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1863,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z596,Z3827,Z596,Z596⟩,Z1353,Z2039,(R u56 Z2807 56)⟩,⟨⟨(R u1 Z798 1),Z3941,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1526,Z2291,Z3198⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3510,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z979,(R Z4030 u62 62),Z979,Z979⟩,Z1745,Z2464⟩,⟨⟨Z480,Z3690,Z480,Z480⟩,⟨(R u71 Z1153 71),Z4105,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1918 6),(R Z2671 u60 60)⟩,⟨⟨(R u6 Z650 6),Z3866,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1405,Z2122,(R (R Z2853 u120 120) u127 127)⟩,⟨⟨Z858,Z3957,Z858,Z858⟩,Z1565,Z2336,(R (R Z3314 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3373,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z898,Z3981,Z898,Z898⟩,Z1634,Z2379⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3569,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1027 u5 5),Z4053,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1786,Z2511⟩,⟨⟨Z526,Z3749,Z526,Z526⟩,⟨(R u57 Z1229 57),(R Z4130 u62 62),(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u7 Z1971 7),Z2710⟩,⟨⟨(R u7 Z706 7),Z3909,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1428,Z2183,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3422,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z928,Z3997,Z928,Z928⟩,(R u65 Z1679 65),(R u63 Z2399 63)⟩,⟨⟨Z421,Z3610,Z421,Z421⟩,⟨Z1079,Z4071,Z1079,Z1079⟩,Z1835,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z556,Z3786,Z556,Z556⟩,⟨(R (R Z1317 u89 89) u122 122),Z4153,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u71 Z2004 71),Z2784⟩,⟨⟨(R Z763 u32 32),Z3925,(R Z763 u32 32),(R Z763 u32 32)⟩,(R (R Z1507 u32 32) u62 62),Z2230,(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3469,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z956,Z4017,Z956,Z956⟩,Z1722,Z2436⟩,⟨⟨Z459,Z3658,Z459,Z459⟩,⟨(R u7 Z1124 7),(R Z4091 u32 32),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1875 u5 5),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z607,Z3831,Z607,Z607⟩,(R (R Z1371 u89 89) u123 123),(R Z2061 u120 120),(R u56 Z2813 56)⟩,⟨⟨(R u1 Z808 1),Z3945,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1531,(R Z2301 u61 61),(R u63 (R (R Z3232 u59 59) u61 61) 63)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3517,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z986,(R Z4035 u32 32),Z986,Z986⟩,Z1751,Z2477⟩,⟨⟨Z490,Z3710,Z490,Z490⟩,⟨Z1163,(R Z4110 u60 60),Z1163,Z1163⟩,Z1926,Z2681⟩,⟨⟨(R u70 Z661 70),Z3881,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1409,Z2137,(R u56 Z2861 56)⟩,⟨⟨Z868,Z3961,Z868,Z868⟩,(R Z1584 u127 127),(R Z2354 u62 62),Z3319⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3380,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z903,Z3985,Z903,Z903⟩,Z1638,Z2383⟩,⟨⟨Z368,Z3575,Z368,Z368⟩,⟨(R Z1053 u69 69),Z4057,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1798,Z2562⟩,⟨⟨Z532,Z3759,Z532,Z532⟩,⟨(R u57 Z1235 57),Z4135,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1977 7),(R Z2724 u61 61)⟩,⟨⟨(R u71 Z720 71),(R Z3913 u32 32),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1440,(R Z2195 u59 59),(R u57 Z2954 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3432,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z935,Z4001,Z935,Z935⟩,Z1696,Z2410⟩,⟨⟨Z431,Z3632,Z431,Z431⟩,⟨(R u70 Z1097 70),(R Z4077 u32 32),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1847 u108 108),Z2610⟩,⟨⟨Z574,Z3792,Z574,Z574⟩,⟨(R Z1321 u122 122),(R Z4160 u62 62),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u56 Z2017 56),Z2788⟩,⟨⟨Z778,Z3929,Z778,Z778⟩,Z1511,Z2238,(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3489,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z966,Z4021,Z966,Z966⟩,Z1730,Z2446⟩,⟨⟨Z468,Z3665,Z468,Z468⟩,⟨(R u7 Z1130 7),(R Z4095 u32 32),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1890,Z2651⟩,⟨⟨(R Z630 u69 69),Z3839,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1375,(R u57 Z2072 57),Z2818⟩,⟨⟨(R u65 Z824 65),Z3949,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u63 Z1547 63),(R u125 Z2316 125),(R u63 (R Z3236 u59 59) 63)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3530,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z993,Z4039,Z993,Z993⟩,Z1760,Z2485⟩,⟨⟨Z501,Z3716,Z501,Z501⟩,⟨(R u56 Z1176 56),Z4115,(R u56 Z1176 56),(R u56 Z1176 56)⟩,(R u70 Z1944 70),Z2688⟩,⟨⟨(R u70 Z673 70),Z3885,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1413,Z2141,(R u56 Z2870 56)⟩,⟨⟨Z876,Z3965,Z876,Z876⟩,Z1617,Z2360,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3335,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z886,Z3970,Z886,Z886⟩,Z1623,Z2367⟩,⟨⟨(R u71 Z313 71),Z3546,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1003,(R Z4045 u60 60),Z1003,Z1003⟩,Z1773,(R u57 Z2496 57)⟩,⟨⟨Z510,Z3724,Z510,Z510⟩,⟨(R Z1212 u120 120),(R Z4121 u62 62),(R Z1212 u120 120),(R Z1212 u120 120)⟩,(R u70 Z1951 70),(R Z2698 u120 120)⟩,⟨⟨Z682,Z3901,Z682,Z682⟩,Z1418,(R (R (R Z2166 u105 105) u108 108) u122 122),(R u56 Z2882 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3388,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z913,(R Z3990 u32 32),Z913,Z913⟩,(R u1 Z1650 1),(R u63 Z2388 63)⟩,⟨⟨(R u1 Z382 1),Z3591,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1060 6),(R Z4064 u32 32),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1821,Z2567⟩,⟨⟨Z542,Z3767,Z542,Z542⟩,⟨Z1291,Z4142,Z1291,Z1291⟩,(R u71 Z1993 71),(R u56 Z2754 56)⟩,⟨⟨(R u71 Z729 71),Z3918,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1453 u61 61),(R (R (R Z2220 u105 105) u108 108) u123 123),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨Z163,Z3439,Z163,Z163⟩,⟨Z947,Z4006,Z947,Z947⟩,Z1707,Z2421⟩,⟨⟨Z443,Z3644,Z443,Z443⟩,⟨Z1105,Z4082,Z1105,Z1105⟩,Z1852,(R Z2620 u59 59)⟩,⟨⟨(R Z579 u108 108),Z3806,(R Z579 u108 108),(R Z579 u108 108)⟩,(R Z1346 u59 59),(R u56 Z2028 56),(R Z2802 u120 120)⟩,⟨⟨Z789,(R Z3936 u62 62),Z789,Z789⟩,Z1522,Z2281,(R u125 Z3192 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3505,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z976,Z4026,Z976,Z976⟩,Z1742,Z2460⟩,⟨⟨Z475,Z3683,Z475,Z475⟩,⟨(R u71 Z1148 71),Z4102,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1912 6),(R u56 Z2660 56)⟩,⟨⟨(R u6 Z644 6),Z3849,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1402,(R u57 Z2081 57),(R u63 Z2824 63)⟩,⟨⟨Z849,(R Z3954 u32 32),Z849,Z849⟩,(R Z1555 u32 32),Z2331,Z3303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3352,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z895,(R Z3976 u62 62),Z895,Z895⟩,Z1629,Z2372⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3564,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1019,(R Z4050 u32 32),Z1019,Z1019⟩,Z1778,(R u57 Z2503 57)⟩,⟨⟨Z519,Z3739,Z519,Z519⟩,⟨(R u57 Z1223 57),Z4126,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1965 7),Z2704⟩,⟨⟨(R u7 Z700 7),Z3906,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1422,Z2170,(R u57 Z2916 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3412,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z924,Z3994,Z924,Z924⟩,Z1661,(R u63 Z2394 63)⟩,⟨⟨(R u65 Z399 65),Z3598,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1073 6),Z4068,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1825,Z2586⟩,⟨⟨Z553,Z3780,Z553,Z553⟩,⟨Z1295,Z4148,Z1295,Z1295⟩,(R u71 Z2000 71),Z2760⟩,⟨⟨Z746,Z3922,Z746,Z746⟩,Z1486,Z2225,(R (R Z3103 u108 108) u123 123)⟩⟩,⟨⟨⟨Z190,Z3446,Z190,Z190⟩,⟨Z952,(R Z4012 u62 62),Z952,Z952⟩,Z1718,(R Z2433 u127 127)⟩,⟨⟨Z453,Z3653,Z453,Z453⟩,⟨(R u7 Z1118 7),(R Z4087 u60 60),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1866,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z599,Z3828,Z599,Z599⟩,Z1356,Z2042,(R u63 (R u56 Z2808 56) 63)⟩,⟨⟨(R u1 Z802 1),Z3942,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1528,(R Z2297 u61 61),Z3200⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3512,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z980,Z4032,Z980,Z980⟩,Z1746,Z2465⟩,⟨⟨Z481,Z3696,Z481,Z481⟩,⟨(R u71 Z1155 71),Z4106,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1923 6),Z2675⟩,⟨⟨(R u6 Z651 6),Z3868,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1406,Z2124,(R (R Z2854 u120 120) u127 127)⟩,⟨⟨Z860,Z3958,Z860,Z860⟩,Z1566,Z2340,(R (R Z3315 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3375,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z899,Z3982,Z899,Z899⟩,Z1635,Z2380⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3570,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1034,Z4054,Z1034,Z1034⟩,Z1789,Z2541⟩,⟨⟨Z527,Z3754,Z527,Z527⟩,⟨(R u57 Z1231 57),Z4132,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u7 Z1973 7),Z2719⟩,⟨⟨Z709,Z3910,Z709,Z709⟩,Z1430,(R Z2191 u59 59),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3424,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z929,Z3998,Z929,Z929⟩,(R (R Z1687 u105 105) u113 113),(R u63 Z2401 63)⟩,⟨⟨Z424,Z3613,Z424,Z424⟩,⟨(R u70 Z1089 70),Z4072,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1837,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z559,Z3787,Z559,Z559⟩,⟨(R (R Z1318 u89 89) u122 122),(R Z4155 u60 60),(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z2005,Z2785⟩,⟨⟨Z771,Z3926,Z771,Z771⟩,Z1508,Z2232,(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3470,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z957,Z4018,Z957,Z957⟩,Z1724,Z2437⟩,⟨⟨Z460,Z3660,Z460,Z460⟩,⟨(R u7 Z1126 7),(R Z4092 u32 32),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1879,Z2647⟩,⟨⟨Z612,Z3833,Z612,Z612⟩,(R (R Z1372 u89 89) u123 123),(R Z2063 u120 120),(R u63 (R u56 Z2814 56) 63)⟩,⟨⟨(R u1 Z809 1),Z3946,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1532,(R Z2302 u61 61),(R u63 (R (R Z3233 u59 59) u61 61) 63)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3519,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z987,Z4036,Z987,Z987⟩,Z1752,(R Z2482 u108 108)⟩,⟨⟨Z493,Z3712,Z493,Z493⟩,⟨Z1164,(R Z4111 u62 62),Z1164,Z1164⟩,(R u70 Z1935 70),Z2682⟩,⟨⟨(R u70 Z664 70),Z3882,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1410,Z2138,(R u56 Z2862 56)⟩,⟨⟨Z872,Z3962,Z872,Z872⟩,(R Z1585 u127 127),Z2356,Z3320⟩⟩⟩,⟨⟨⟨⟨Z35,Z3382,Z35,Z35⟩,⟨Z905,Z3986,Z905,Z905⟩,Z1639,Z2384⟩,⟨⟨(R u1 Z370 1),Z3577,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1054 u69 69),Z4058,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1799,Z2563⟩,⟨⟨Z533,Z3760,Z533,Z533⟩,⟨Z1269,(R Z4137 u60 60),Z1269,Z1269⟩,(R u7 Z1978 7),(R Z2726 u61 61)⟩,⟨⟨(R u71 Z721 71),(R Z3914 u32 32),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1442,(R Z2196 u59 59),(R u57 Z2955 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3433,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z937,Z4002,Z937,Z937⟩,Z1698,Z2412⟩,⟨⟨Z433,Z3633,Z433,Z433⟩,⟨(R u70 Z1099 70),Z4078,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1848,(R Z2615 u59 59)⟩,⟨⟨(R Z575 u108 108),Z3793,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨Z1322,(R (R Z4165 u60 60) u62 62),Z1322,Z1322⟩,(R u56 Z2019 56),Z2796⟩,⟨⟨Z781,Z3930,Z781,Z781⟩,Z1512,Z2241,(R (R u125 Z3155 125) u127 127)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3491,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z969,Z4022,Z969,Z969⟩,Z1731,Z2450⟩,⟨⟨Z469,Z3666,Z469,Z469⟩,⟨Z1132,(R Z4096 u32 32),Z1132,Z1132⟩,(R Z1901 u69 69),(R u56 Z2653 56)⟩,⟨⟨Z633,Z3840,Z633,Z633⟩,Z1377,(R u57 Z2074 57),Z2819⟩,⟨⟨(R u65 Z830 65),Z3950,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u63 Z1549 63),(R u125 Z2318 125),(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3534,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z998,Z4040,Z998,Z998⟩,Z1763,(R Z2486 u108 108)⟩,⟨⟨Z503,Z3718,Z503,Z503⟩,⟨(R Z1184 u32 32),Z4116,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u70 Z1946 70),Z2689⟩,⟨⟨(R u70 Z674 70),Z3886,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1414,Z2142,(R u56 Z2874 56)⟩,⟨⟨Z878,Z3966,Z878,Z878⟩,Z1618,Z2361,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3337,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z889,(R Z3973 u60 60),Z889,Z889⟩,Z1625,Z2368⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3547,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1004,(R Z4046 u62 62),Z1004,Z1004⟩,Z1774,(R u57 Z2497 57)⟩,⟨⟨Z512,Z3733,Z512,Z512⟩,⟨(R Z1213 u120 120),Z4123,(R Z1213 u120 120),(R Z1213 u120 120)⟩,Z1952,(R Z2699 u120 120)⟩,⟨⟨(R u7 Z691 7),Z3903,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1419,(R (R (R Z2167 u105 105) u108 108) u122 122),(R u56 Z2883 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3390,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z916,Z3991,Z916,Z916⟩,(R u1 Z1653 1),Z2389⟩,⟨⟨(R u1 Z385 1),Z3593,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1065 6),Z4065,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1822,Z2579⟩,⟨⟨Z550,Z3775,Z550,Z550⟩,⟨Z1292,(R Z4144 u60 60),Z1292,Z1292⟩,(R u71 Z1994 71),(R u56 Z2756 56)⟩,⟨⟨(R u71 Z730 71),Z3919,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1454 u61 61),(R (R Z2221 u108 108) u123 123),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨Z187,Z3441,Z187,Z187⟩,⟨Z948,(R Z4009 u60 60),Z948,Z948⟩,Z1710,(R Z2429 u127 127)⟩,⟨⟨Z448,Z3645,Z448,Z448⟩,⟨Z1110,Z4083,Z1110,Z1110⟩,Z1857,Z2626⟩,⟨⟨Z586,Z3823,Z586,Z586⟩,(R Z1347 u59 59),Z2033,(R Z2803 u120 120)⟩,⟨⟨Z790,Z3939,Z790,Z790⟩,Z1523,Z2285,(R u125 Z3193 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3508,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z977,Z4027,Z977,Z977⟩,Z1743,Z2461⟩,⟨⟨Z477,Z3684,Z477,Z477⟩,⟨(R u71 Z1150 71),Z4103,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1914 6),Z2663⟩,⟨⟨(R u6 Z647 6),Z3854,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1403,(R u57 Z2083 57),Z2844⟩,⟨⟨Z854,Z3955,Z854,Z854⟩,Z1561,Z2333,Z3306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3353,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z896,Z3979,Z896,Z896⟩,Z1630,Z2374⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3566,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1022,Z4051,Z1022,Z1022⟩,Z1780,(R u57 Z2505 57)⟩,⟨⟨Z521,Z3743,Z521,Z521⟩,⟨(R u57 Z1225 57),Z4127,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1967 7),Z2706⟩,⟨⟨(R u7 Z701 7),Z3907,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1425,Z2179,(R u57 Z2917 57)⟩⟩,⟨⟨⟨Z88,Z3413,Z88,Z88⟩,⟨Z925,Z3995,Z925,Z925⟩,(R u65 Z1670 65),(R u63 Z2396 63)⟩,⟨⟨(R u65 Z405 65),Z3601,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1076 6),Z4069,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1828,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z554,Z3783,Z554,Z554⟩,⟨Z1309,(R Z4150 u60 60),Z1309,Z1309⟩,(R u71 Z2002 71),(R u56 Z2765 56)⟩,⟨⟨Z752,Z3923,Z752,Z752⟩,Z1487,Z2227,(R (R Z3104 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3451,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z954,Z4015,Z954,Z954⟩,Z1720,(R Z2434 u127 127)⟩,⟨⟨Z454,Z3654,Z454,Z454⟩,⟨(R u7 Z1120 7),(R Z4088 u62 62),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1869,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z601 u5 5),Z3829,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1365,Z2048,(R u63 (R u56 Z2811 56) 63)⟩,⟨⟨(R u1 Z804 1),Z3943,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1529,(R Z2299 u61 61),(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3514,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z981,Z4033,Z981,Z981⟩,Z1747,Z2469⟩,⟨⟨Z484,Z3707,Z484,Z484⟩,⟨(R u71 Z1156 71),Z4107,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1924 6),Z2676⟩,⟨⟨(R u6 Z653 6),Z3875,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1407,Z2126,(R (R Z2856 u120 120) u127 127)⟩,⟨⟨Z863,Z3959,Z863,Z863⟩,(R Z1582 u127 127),Z2342,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3376,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z900,Z3983,Z900,Z900⟩,Z1636,Z2381⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3572,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1035,Z4055,Z1035,Z1035⟩,Z1794,Z2551⟩,⟨⟨Z528,Z3756,Z528,Z528⟩,⟨(R u57 Z1232 57),Z4133,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u7 Z1974 7),(R Z2721 u61 61)⟩,⟨⟨(R u71 Z714 71),Z3911,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1431,(R Z2193 u59 59),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3425,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z931,Z3999,Z931,Z931⟩,Z1693,Z2404⟩,⟨⟨Z425,Z3620,Z425,Z425⟩,⟨(R u70 Z1093 70),(R Z4074 u60 60),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1841,(R Z2593 u122 122)⟩,⟨⟨Z565,Z3789,Z565,Z565⟩,⟨(R (R Z1319 u89 89) u122 122),(R Z4156 u62 62),(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z2011,Z2786⟩,⟨⟨Z775,Z3927,Z775,Z775⟩,Z1509,Z2234,(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3472,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z962,(R Z4019 u32 32),Z962,Z962⟩,Z1725,Z2439⟩,⟨⟨Z463,Z3661,Z463,Z463⟩,⟨(R u7 Z1127 7),(R Z4093 u32 32),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1880,(R u56 Z2648 56)⟩,⟨⟨Z616,Z3835,Z616,Z616⟩,(R Z1373 u123 123),(R u57 Z2067 57),(R u63 (R u56 Z2815 56) 63)⟩,⟨⟨Z814,Z3947,Z814,Z814⟩,Z1534,Z2304,(R u63 (R (R Z3234 u59 59) u61 61) 63)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3521,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z990,Z4037,Z990,Z990⟩,Z1754,(R Z2483 u108 108)⟩,⟨⟨Z495,Z3713,Z495,Z495⟩,⟨(R u56 Z1167 56),Z4113,(R u56 Z1167 56),(R u56 Z1167 56)⟩,(R u70 Z1938 70),Z2683⟩,⟨⟨(R u70 Z667 70),Z3883,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1411,Z2139,(R u56 Z2868 56)⟩,⟨⟨Z873,Z3963,Z873,Z873⟩,(R Z1586 u127 127),Z2358,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3384,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z907,Z3987,Z907,Z907⟩,Z1640,(R u63 Z2385 63)⟩,⟨⟨(R u1 Z373 1),Z3578,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1055 u69 69),(R Z4060 u60 60),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1800,Z2564⟩,⟨⟨Z537,Z3761,Z537,Z537⟩,⟨Z1281,(R Z4138 u62 62),Z1281,Z1281⟩,Z1979,(R u125 Z2728 125)⟩,⟨⟨(R u71 Z723 71),Z3915,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1445,Z2214,(R u57 Z2956 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3434,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z939,Z4003,Z939,Z939⟩,Z1701,Z2413⟩,⟨⟨Z434,Z3635,Z434,Z434⟩,⟨(R u70 Z1100 70),Z4079,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1849 u108 108),(R Z2616 u59 59)⟩,⟨⟨(R Z576 u108 108),Z3801,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1339,Z2022,Z2797⟩,⟨⟨Z784,(R Z3933 u60 60),Z784,Z784⟩,Z1518,Z2276,(R u125 Z3186 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3498,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z973,Z4023,Z973,Z973⟩,Z1733,Z2456⟩,⟨⟨Z472,Z3668,Z472,Z472⟩,⟨(R u71 Z1142 71),(R Z4097 u32 32),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1904 u69 69),(R u56 Z2654 56)⟩,⟨⟨(R u6 Z635 6),Z3841,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1378,(R u57 Z2076 57),(R u63 Z2820 63)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3951,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u63 Z1550 63),(R Z2324 u105 105),Z3264⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3539,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1000,Z4041,Z1000,Z1000⟩,Z1768,(R Z2487 u108 108)⟩,⟨⟨Z504,Z3719,Z504,Z504⟩,⟨Z1191,Z4117,Z1191,Z1191⟩,(R u70 Z1947 70),Z2693⟩,⟨⟨(R u70 Z676 70),Z3896,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1415,Z2143,(R u56 Z2875 56)⟩,⟨⟨Z880,Z3967,Z880,Z880⟩,Z1619,Z2362,Z3328⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223028 ok2223028)
