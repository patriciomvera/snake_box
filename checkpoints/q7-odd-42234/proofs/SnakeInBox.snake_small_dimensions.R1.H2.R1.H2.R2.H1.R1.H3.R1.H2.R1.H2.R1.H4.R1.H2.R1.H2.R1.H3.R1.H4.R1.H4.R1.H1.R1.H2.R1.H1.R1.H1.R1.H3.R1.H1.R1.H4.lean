import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2457890 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9298226494919463764140) (lf 155653) (lf 155653)) (node (lf 55528894308389) (lf 3277119) (lf 55528894308389) (lf 55528894308389)) (node (lf 855787295844221098) (lf 126456051843126) (lf 855787295844221098) (lf 855787295844221098)) (lf 47834326425623)) (node (node (lf 647199) (lf 1728691) (lf 647199) (lf 647199)) (node (lf 8560118009301034107016) (lf 3309929) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 12819308705) (lf 139103053717709)) (node (node (lf 84022336846697872777953286) (lf 140204310388959) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16040583343) (lf 14228168788) (lf 16040583343) (lf 16040583343)) (lf 14027382981) (lf 15504007363)) (node (node (lf 10805813397) (lf 3260687) (lf 10805813397) (lf 10805813397)) (node (lf 105015642742935) (lf 14228267092) (lf 105015642742935) (lf 105015642742935)) (lf 14966989007) (lf 16712016101))) (node (node (node (lf 1335443) (lf 16040911055) (lf 1335443) (lf 1335443)) (node (lf 8412526037914533249156) (lf 3457357) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12685107373) (lf 119860995244116) (lf 12685107373) (lf 12685107373)) (lf 51133398278219)) (node (node (lf 663569) (lf 140754200477928) (lf 663569) (lf 663569)) (node (lf 129204361715875) (lf 3473779) (lf 129204361715875) (lf 129204361715875)) (lf 1153024871049330848) (lf 69825364418591)) (node (node (lf 3825410069) (lf 17249067261) (lf 3825410069) (lf 3825410069)) (node (lf 3557187619) (lf 16912523388) (lf 3557187619) (lf 3557187619)) (lf 58829979607107) (lf 128108474425541)) (node (node (lf 10805829787) (lf 3211553) (lf 10805829787) (lf 10805829787)) (node (lf 66524279136281) (lf 16912621692) (lf 66524279136281) (lf 66524279136281)) (lf 15101206735) (lf 61030076801099))) (node (node (node (lf 581639) (lf 17248936169) (lf 581639) (lf 581639)) (node (lf 100617059377319) (lf 3342681) (lf 100617059377319) (lf 100617059377319)) (node (lf 1564735) (lf 123159932829786) (lf 1564735) (lf 1564735)) (lf 999920078253801626)) (node (node (lf 10403111059) (lf 70926889492573) (lf 10403111059) (lf 10403111059)) (node (lf 7315365933) (lf 3441021) (lf 7315365933) (lf 7315365933)) (lf 15235342531) (lf 6510338129)) (node (node (lf 828750302635262088) (lf 2105593) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 6863008549520194945170) (lf 12483354682) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 5436448843) (lf 61029808136231)) (node (node (lf 123705863954589) (lf 3244331) (lf 123705863954589) (lf 123705863954589)) (node (lf 136901614297241) (lf 139648178307096) (lf 136901614297241) (lf 136901614297241)) (lf 14698586323) (lf 129207851638955))) (node (node (node (lf 1286289) (lf 1071986469257216176) (lf 1286289) (lf 1286289)) (node (lf 89464347826477860678582308) (lf 3309923) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 17114325175) (lf 138553766936676) (lf 17114325175) (lf 17114325175)) (lf 68725718556701)) (node (node (lf 99516339626131) (lf 139104060407996) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449485359) (lf 1089543) (lf 7449485359) (lf 7449485359)) (lf 14295867589) (lf 1859683)) (node (node (lf 120409073868947) (lf 3547567) (lf 120409073868947) (lf 120409073868947)) (node (lf 103916265447573) (lf 16644104312) (lf 103916265447573) (lf 103916265447573)) (lf 15906480325) (lf 66527500755045)) (node (node (lf 11208532131) (lf 3408183) (lf 11208532131) (lf 11208532131)) (node (lf 34638576115755) (lf 116560312827956) (lf 34638576115755) (lf 34638576115755)) (lf 12544200348022960848916) (lf 15906726117)))) (node (node (node (node (lf 286727) (lf 61030076833839) (lf 286727) (lf 286727)) (node (lf 95119098552483) (lf 3490115) (lf 95119098552483) (lf 95119098552483)) (node (lf 855786745484361882) (lf 139650191573046) (lf 855786745484361882) (lf 855786745484361882)) (lf 5839167513)) (node (node (lf 1695889) (lf 16712130743) (lf 1695889) (lf 1695889)) (node (lf 58827831894059) (lf 3457387) (lf 58827831894059) (lf 58827831894059)) (lf 17248542881) (lf 9298154428528259072156)) (node (node (lf 100615985504407) (lf 1153061708850118878) (lf 100615985504407) (lf 100615985504407)) (node (lf 11879702701) (lf 14630821978) (lf 11879702701) (lf 11879702701)) (lf 15638077637) (lf 8634112179769926238370)) (node (node (lf 14832345237) (lf 3178773) (lf 14832345237) (lf 14832345237)) (node (lf 7010591510958326464662) (lf 14630920282) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16040714443) (lf 136904835899561))) (node (node (node (lf 1089541) (lf 140203773485287) (lf 1089541) (lf 1089541)) (node (lf 30239321546787) (lf 3342673) (lf 30239321546787) (lf 30239321546787)) (node (lf 103916399665309) (lf 128657088397396) (lf 103916399665309) (lf 103916399665309)) (lf 104576584825608357357961290)) (node (node (lf 1712273) (lf 140754200363192) (lf 1712273) (lf 1712273)) (node (lf 1053937981860438178) (lf 3375481) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5570601027) (lf 123710025195679)) (node (node (lf 101715094462613) (lf 141304358969569) (lf 101715094462613) (lf 101715094462613)) (node (lf 3691405331) (lf 1187847) (lf 3691405331) (lf 3691405331)) (lf 129206509478091) (lf 130307497435301)) (node (node (lf 10671579287) (lf 3522851) (lf 10671579287) (lf 10671579287)) (node (lf 66524279021593) (lf 98966247473176) (lf 66524279021593) (lf 66524279021593)) (lf 1843409) (lf 109412288176133265261609002))) (node (node (node (lf 1630343) (lf 16040730801) (lf 1630343) (lf 1630343)) (node (lf 127005338427555) (lf 3473755) (lf 127005338427555) (lf 127005338427555)) (node (lf 69823216705583) (lf 136354072559706) (lf 69823216705583) (lf 69823216705583)) (lf 53332555817045)) (node (node (lf 7748434236364146507923) (lf 14020102025499227553884) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15906218155) (lf 3359103) (lf 15906218155) (lf 15906218155)) (lf 55530505150531) (lf 123710025212113)) (node (node (lf 50031738740763) (lf 3187075) (lf 50031738740763) (lf 50031738740763)) (node (lf 31339638579221) (lf 1106006) (lf 31339638579221) (lf 31339638579221)) (lf 6241755205) (lf 13208364209916567142438)) (node (node (lf 10805813401) (lf 3211569) (lf 10805813401) (lf 10805813401)) (node (lf 101716973658265) (lf 116559507521576) (lf 101716973658265) (lf 101716973658265)) (lf 14698569875) (lf 1062978719843958954))) (node (node (node (lf 1417349) (lf 1007715) (lf 1417349) (lf 1417349)) (node (lf 89464347826477860678565896) (lf 3457381) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 105015911309471) (lf 138553901154406) (lf 105015911309471) (lf 105015911309471)) (lf 139103322218715)) (node (node (lf 117108525703317) (lf 70927023595583) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243495) (lf 1187973) (lf 4228243495) (lf 4228243495)) (lf 8412670172895966150788) (lf 6778806307)) (node (node (lf 1946378261) (lf 3227913) (lf 1946378261) (lf 1946378261)) (node (lf 828761849185206420) (lf 17046757502) (lf 828761849185206420) (lf 828761849185206420)) (lf 5436465227) (lf 1621361843598311524)) (node (node (lf 11476983971) (lf 3211577) (lf 11476983971) (lf 11476983971)) (node (lf 94905178124558541550665754) (lf 125356405981236) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 121510330671253) (lf 139104127639781)))) (node (node (node (node (lf 548899) (lf 69826438291503) (lf 548899) (lf 548899)) (node (lf 125905692565667) (lf 3342661) (lf 125905692565667) (lf 125905692565667)) (node (lf 68723570860085) (lf 123157785346106) (lf 68723570860085) (lf 68723570860085)) (lf 8120967253)) (node (node (lf 1433759) (lf 1144050661371723958) (lf 1433759) (lf 1433759)) (node (lf 10994736881380318609451) (lf 3211631) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 12685025441) (lf 69825498701915)) (node (node (lf 819742003801809030) (lf 1148553160883421374) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 1450159) (lf 15301910628) (lf 1450159) (lf 1450159)) (lf 1044949476048404616) (lf 55531981545509)) (node (node (lf 4228128799) (lf 3227927) (lf 4228128799) (lf 4228128799)) (node (lf 9076653869361651826838) (lf 15302008932) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 8781650092566125297862) (lf 1908905))) (node (node (node (lf 565253) (lf 140203773485231) (lf 565253) (lf 565253)) (node (lf 56628540153895) (lf 3473749) (lf 56628540153895) (lf 56628540153895)) (node (lf 12685058221) (lf 14630469718) (lf 12685058221) (lf 12685058221)) (lf 104576584825607806998102042)) (node (node (lf 5570207763) (lf 8389615675) (lf 5570207763) (lf 5570207763)) (node (lf 3288703019) (lf 3473785) (lf 3288703019) (lf 3288703019)) (lf 5570650179) (lf 140202699612319)) (node (node (lf 88520954912905) (lf 17249067233) (lf 88520954912905) (lf 88520954912905)) (node (lf 12550840499) (lf 10201653272) (lf 12550840499) (lf 12550840499)) (lf 120410416439491) (lf 1062975421309026468)) (node (node (lf 14966579351) (lf 3227943) (lf 14966579351) (lf 14966579351)) (node (lf 101717107974313) (lf 10201251864) (lf 101717107974313) (lf 101717107974313)) (lf 5704933443) (lf 109412288176132714901618730))) (node (node (node (lf 6198790635083801870468) (lf 17248919761) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486285992611741450374) (lf 3318163) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11732412989545260630046) (lf 126458870415456) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 68725718605909)) (node (node (lf 46732801122323) (lf 14020088513050138345532) (lf 46732801122323) (lf 46732801122323)) (node (lf 12684992677) (lf 3473791) (lf 12684992677) (lf 12684992677)) (lf 11953940561512599404548) (lf 141302345490593)) (node (node (lf 102815008792731) (lf 3260675) (lf 102815008792731) (lf 102815008792731)) (node (lf 33538930286629) (lf 15033491552) (lf 33538930286629) (lf 33538930286629)) (lf 14027432139) (lf 131407143297191)) (node (node (lf 8264866511433774596240) (lf 3326257) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 16711622809) (lf 125355600674856) (lf 16711622809) (lf 16711622809)) (lf 5704933397) (lf 59930565189709))) (node (node (node (lf 1679533) (lf 811059) (lf 1679533) (lf 1679533)) (node (lf 97318121824393) (lf 3408231) (lf 97318121824393) (lf 97318121824393)) (node (lf 140200551833775) (lf 139653681234026) (lf 140200551833775) (lf 140200551833775)) (lf 121510733455517)) (node (node (lf 7822122132367603810436) (lf 14093889002893577273406) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702695) (lf 11275378728) (lf 11879702695) (lf 11879702695)) (lf 12027664488512300269574) (lf 7181459523)) (node (node (lf 4093911069) (lf 3195149) (lf 4093911069) (lf 4093911069)) (node (lf 11437260579666835947558) (lf 11275477032) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 6375989323) (lf 136904835916005)) (node (node (lf 15235113123) (lf 3440955) (lf 15235113123) (lf 15235113123)) (node (lf 105016045559979) (lf 138550545711156) (lf 105016045559979) (lf 105016045559979)) (lf 117112082825364) (lf 139104127639725)))) (node (node (node (node (lf 1597573) (lf 17114718443) (lf 1597573) (lf 1597573)) (node (lf 125906229469349) (lf 3162443) (lf 125906229469349) (lf 125906229469349)) (node (lf 68723570810909) (lf 136351925076026) (lf 68723570810909) (lf 68723570810909)) (lf 1549291054145634328)) (node (node (lf 1187857) (lf 8658034745) (lf 1187857) (lf 1187857)) (node (lf 102815948431523) (lf 3482023) (lf 102815948431523) (lf 102815948431523)) (lf 1153025970829459632) (lf 69825364451415)) (node (node (lf 1677910037) (lf 70927023808609) (lf 1677910037) (lf 1677910037)) (node (lf 1450153) (lf 15704563818) (lf 1450153) (lf 1450153)) (lf 1663051) (lf 13134568226422340206628)) (node (node (lf 6375596059) (lf 3195163) (lf 6375596059) (lf 6375596059)) (node (lf 31339772813337) (lf 15704662122) (lf 31339772813337) (lf 31339772813337)) (lf 14027448525) (lf 61030211084363))) (node (node (node (lf 1613957) (lf 16040960233) (lf 1613957) (lf 1613957)) (node (lf 88859811120685952352403462) (lf 3424599) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16980091037) (lf 15704342614) (lf 16980091037) (lf 16980091037)) (lf 121510733373595)) (node (node (lf 82814444134824463330082835) (lf 8255266907) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4094042157) (lf 3219847) (lf 4094042157) (lf 4094042157)) (lf 13624713411) (lf 1144037465621381278)) (node (node (lf 720660063086346376) (lf 17249050849) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12282388643) (lf 12080701492) (lf 12282388643) (lf 12282388643)) (lf 981897982156300482) (lf 61029942616103)) (node (node (lf 53328528793625) (lf 3457321) (lf 53328528793625) (lf 53328528793625)) (node (lf 12416639129) (lf 126454038577176) (lf 12416639129) (lf 12416639129)) (lf 5839151123) (lf 130307900334251))) (node (node (node (lf 368669) (lf 17248886961) (lf 368669) (lf 368669)) (node (lf 1384489) (lf 3440993) (lf 1384489) (lf 1384489)) (node (lf 12819325087) (lf 139653010145376) (lf 12819325087) (lf 12819325087)) (lf 68725987057749)) (node (node (lf 83418980732527781374738436) (lf 140754468831452) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1433647) (lf 3211649) (lf 1433647) (lf 1433647)) (lf 15369543875) (lf 1153045214564941984)) (node (node (lf 120409073885339) (lf 3416479) (lf 120409073885339) (lf 120409073885339)) (node (lf 11363446580124630417428) (lf 15436144742) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14027432133) (lf 9076843046387410583718)) (node (node (lf 6644080675) (lf 3473717) (lf 6644080675) (lf 6644080675)) (node (lf 34638710399027) (lf 138549740404776) (lf 34638710399027) (lf 34638710399027)) (lf 6241820741) (lf 68726792429645))) (node (node (node (lf 647185) (lf 2023635) (lf 647185) (lf 647185)) (node (lf 8560118009301034123428) (lf 3539303) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 12819341489) (lf 139103322218709)) (node (node (lf 30238650343447) (lf 141304358953151) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819226795) (lf 12214902838) (lf 12819226795) (lf 12819226795)) (lf 15503777987) (lf 15772459235)) (node (node (lf 10805813403) (lf 3326221) (lf 10805813403) (lf 10805813403)) (node (lf 11437260579116744491030) (lf 12215001142) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 7449862223) (lf 1908967)) (node (node (lf 55528088969251) (lf 3277117) (lf 55528088969251) (lf 55528088969251)) (node (lf 105015911276715) (lf 12214517814) (lf 105015911276715) (lf 105015911276715)) (lf 6376054855) (lf 16980484301))))) (node (node (node (node (node (lf 286725) (lf 1957999) (lf 286725) (lf 286725)) (node (lf 55528894341157) (lf 3309887) (lf 55528894341157) (lf 55528894341157)) (node (lf 855787295844221082) (lf 128655075131446) (lf 855787295844221082) (lf 855787295844221082)) (lf 12617996332616565440534)) (node (node (lf 9961593105864873607174) (lf 135255098540210) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1400875) (lf 3359083) (lf 1400875) (lf 1400875)) (lf 17248542905) (lf 139103053717661)) (node (node (lf 84023517438318590189256710) (lf 140204310388927) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8781505959783715651750) (lf 704517) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15637995717) (lf 15504007331)) (node (node (lf 12684894365) (lf 3293455) (lf 12684894365) (lf 12684894365)) (node (lf 135802505322663) (lf 704529) (lf 135802505322663) (lf 135802505322663)) (lf 16040730831) (lf 1908965))) (node (node (node (lf 1597587) (lf 16040911023) (lf 1597587) (lf 1597587)) (node (lf 8412526040113556504708) (lf 3490127) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12685107357) (lf 123159530176596) (lf 12685107357) (lf 12685107357)) (lf 51133398278171)) (node (node (lf 1187977) (lf 1153058410315186360) (lf 1187977) (lf 1187977)) (node (lf 129205167055019) (lf 3506547) (lf 129205167055019) (lf 129205167055019)) (lf 1597507) (lf 105784551419033653416149022)) (node (node (lf 84626873552489231146975240) (lf 141304359002337) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3557187603) (lf 17046683653) (lf 3557187603) (lf 3557187603)) (lf 12175256455500821782594) (lf 125909316706469)) (node (node (lf 10805829783) (lf 3359011) (lf 10805829783) (lf 10805829783)) (node (lf 31339638497305) (lf 17046683665) (lf 31339638497305) (lf 31339638497305)) (lf 15101206733) (lf 61030076801067))) (node (node (node (lf 1122439) (lf 16040927441) (lf 1122439) (lf 1122439)) (node (lf 127005338443943) (lf 3359067) (lf 127005338443943) (lf 127005338443943)) (node (lf 34638576148527) (lf 125358956118106) (lf 34638576148527) (lf 34638576148527)) (lf 990912328639266970)) (node (node (lf 14161207443) (lf 70926889492541) (lf 14161207443) (lf 14161207443)) (node (lf 11879686315) (lf 3473789) (lf 11879686315) (lf 11879686315)) (lf 14161633475) (lf 6510321745)) (node (node (lf 1269787) (lf 17249018081) (lf 1269787) (lf 1269787)) (node (lf 1482805) (lf 14227767303) (lf 1482805) (lf 1482805)) (lf 5167996997) (lf 13208364209916567371846)) (node (node (lf 10805829785) (lf 3260715) (lf 10805829785) (lf 10805829785)) (node (lf 12416622761) (lf 98967321215016) (lf 12416622761) (lf 12416622761)) (lf 14295916739) (lf 1071986469458690250))) (node (node (node (lf 1417361) (lf 1153052362329948336) (lf 1417361) (lf 1417361)) (node (lf 89464347790445215167578120) (lf 3375461) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 17114325167) (lf 139653278580836) (lf 17114325167) (lf 17114325167)) (lf 105180088500219139439820828)) (node (node (lf 117108525670547) (lf 1153060608667254972) (lf 117108525670547) (lf 117108525670547)) (node (lf 3154468903) (lf 1106053) (lf 3154468903) (lf 3154468903)) (lf 15369609413) (lf 6913040483)) (node (node (lf 837756402579759250) (lf 3383707) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103915996881045) (lf 16912449543) (lf 103915996881045) (lf 103915996881045)) (lf 15906611405) (lf 57731273498665)) (node (node (lf 11476967587) (lf 3424567) (lf 11476967587) (lf 11476967587)) (node (lf 34638576115739) (lf 12080300084) (lf 34638576115739) (lf 34638576115739)) (lf 121510330785989) (lf 16980484331)))) (node (node (node (node (lf 548871) (lf 69826438324303) (lf 548871) (lf 548871)) (node (lf 99517145063587) (lf 3178821) (lf 99517145063587) (lf 99517145063587)) (node (lf 1548349) (lf 116560715481146) (lf 1548349) (lf 1548349)) (lf 8120967255)) (node (node (lf 1302663) (lf 17114783975) (lf 1302663) (lf 1302663)) (node (lf 58827831861283) (lf 3178861) (lf 58827831861283) (lf 58827831861283)) (lf 12685090993) (lf 9298167940976408625308)) (node (node (lf 100615985488019) (lf 1153061708850118846) (lf 100615985488019) (lf 100615985488019)) (node (lf 11879702701) (lf 15033171973) (lf 11879702701) (lf 11879702701)) (lf 15637979273) (lf 1876069)) (node (node (lf 14832607389) (lf 3195157) (lf 14832607389) (lf 14832607389)) (node (lf 9076653869361651925158) (lf 15033171985) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14966972615) (lf 15638241449))) (node (node (node (lf 73733) (lf 131407411994831) (lf 73733) (lf 73733)) (node (lf 56627600613411) (lf 3227987) (lf 56627600613411) (lf 56627600613411)) (node (lf 139100906021045) (lf 136353669906516) (lf 139100906021045) (lf 139100906021045)) (lf 104576584825608357357961242)) (node (node (lf 1204243) (lf 8523849851) (lf 1204243) (lf 1204243)) (node (lf 1053944579064430763) (lf 3408249) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 5033746499) (lf 140202833862863)) (node (node (lf 88520954929289) (lf 17249067257) (lf 88520954929289) (lf 88520954929289)) (node (lf 3959840803) (lf 1105937) (lf 3959840803) (lf 3959840803)) (lf 120410282221763) (lf 1062977070778040516)) (node (node (lf 12819095707) (lf 3178789) (lf 12819095707) (lf 12819095707)) (node (lf 11511308765289750265880) (lf 100065759117336) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 1728595) (lf 109411845445267746617638954))) (node (node (node (lf 1122313) (lf 17248919785) (lf 1122313) (lf 1122313)) (node (lf 127005875298467) (lf 3490139) (lf 127005875298467) (lf 127005875298467)) (node (lf 69823216705567) (lf 138553095848026) (lf 69823216705567) (lf 69823216705567)) (lf 68725987057755)) (node (node (lf 1220629) (lf 14020102025499227553852) (lf 1220629) (lf 1220629)) (node (lf 11879686309) (lf 3383707) (lf 11879686309) (lf 11879686309)) (lf 55531042021443) (lf 141302345490653)) (node (node (lf 50031738707987) (lf 3195139) (lf 50031738707987) (lf 50031738707987)) (node (lf 33538661834789) (lf 14630469639) (lf 33538661834789) (lf 33538661834789)) (lf 7315497029) (lf 13208364209366475784230)) (node (node (lf 123705863938201) (lf 3244337) (lf 123705863938201) (lf 123705863938201)) (node (lf 136901614280857) (lf 11274993704) (lf 136901614280857) (lf 136901614280857)) (lf 981901281160872082) (lf 1071985919098699946))) (node (node (node (lf 1679493) (lf 1007699) (lf 1679493) (lf 1679493)) (node (lf 101716168335525) (lf 3506533) (lf 101716168335525) (lf 101716168335525)) (node (lf 140200551866551) (lf 139653412798566) (lf 140200551866551) (lf 140200551866551)) (lf 123709890977949)) (node (node (lf 117110136316053) (lf 69826438225983) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449468967) (lf 10200743941) (lf 7449468967) (lf 7449468967)) (lf 1630279) (lf 7181492323)) (node (node (lf 4093878299) (lf 3260681) (lf 4093878299) (lf 4093878299)) (node (lf 846776247694688404) (lf 10200743953) (lf 846776247694688404) (lf 846776247694688404)) (lf 6376005711) (lf 1621361843598311464)) (node (node (lf 12013854883) (lf 3277113) (lf 12013854883) (lf 12013854883)) (node (lf 94905178115550791936065562) (lf 126455917625396) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 120960574963908) (lf 130307900350669)))) (node (node (node (node (lf 9518817198302440767492) (lf 13503516619794991923246) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229436579) (lf 3162439) (lf 125906229436579) (lf 125906229436579)) (node (lf 68723570860077) (lf 125356808634426) (lf 68723570860077) (lf 68723570860077)) (lf 6510256153)) (node (node (lf 1695903) (lf 2039929) (lf 1695903) (lf 1695903)) (node (lf 96218878664867) (lf 3285391) (lf 96218878664867) (lf 96218878664867)) (lf 17248526513) (lf 69825498701911)) (node (node (lf 819742003734659206) (lf 2105473) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11879686313) (lf 15435874309) (lf 11879686313) (lf 11879686313)) (lf 127556637982856) (lf 59930430971941)) (node (node (lf 6375612447) (lf 3277079) (lf 6375612447) (lf 6375612447)) (node (lf 9076653868811560468630) (lf 15435874321) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1712209) (lf 16712016041))) (node (node (node (lf 1122437) (lf 140203773452495) (lf 1122437) (lf 1122437)) (node (lf 56628540137507) (lf 3490133) (lf 56628540137507) (lf 56628540137507)) (node (lf 12685058205) (lf 15033172054) (lf 12685058205) (lf 12685058205)) (lf 122610379350227)) (node (node (lf 1812127763) (lf 8523833451) (lf 1812127763) (lf 1812127763)) (node (lf 3020251173) (lf 3506553) (lf 3020251173) (lf 3020251173)) (lf 6644392003) (lf 1144037465621479630)) (node (node (lf 101715631349909) (lf 17249050873) (lf 101715631349909) (lf 101715631349909)) (node (lf 12148170915) (lf 11274616839) (lf 12148170915) (lf 12148170915)) (lf 129206509461699) (lf 1062977070777794724)) (node (node (lf 14966841503) (lf 3309863) (lf 14966841503) (lf 14966841503)) (node (lf 101717107974297) (lf 119856968712216) (lf 101717107974297) (lf 101717107974297)) (lf 5704933395) (lf 131407546245323))) (node (node (node (lf 237585) (lf 17248919729) (lf 237585) (lf 237585)) (node (lf 8486322021408760414342) (lf 3342687) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 11732696719070832476190) (lf 128657893703776) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 51133398294557)) (node (node (lf 29139004497941) (lf 14020102025498287898684) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906218149) (lf 3506559) (lf 15906218149) (lf 15906218149)) (lf 11953940565910645915652) (lf 123709890896033)) (node (node (lf 120407194837147) (lf 3293443) (lf 120407194837147) (lf 120407194837147)) (node (lf 33538661720085) (lf 15301640199) (lf 33538661720085) (lf 33538661720085)) (lf 13758980293) (lf 9076870068535266394310)) (node (node (lf 1335331) (lf 3375413) (lf 1335331) (lf 1335331)) (node (lf 136901614182553) (lf 126455112319016) (lf 136901614182553) (lf 136901614182553)) (lf 51132995625029) (lf 59930565189677))) (node (node (node (lf 918828892453732484) (lf 679987) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128105521160359) (lf 3424615) (lf 128105521160359) (lf 128105521160359)) (node (lf 140200551833759) (lf 138555109113976) (lf 140200551833759) (lf 140200551833759)) (lf 139103053766861)) (node (node (lf 7822230220957683957892) (lf 14093884496544365527102) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819243183) (lf 12080021509) (lf 12819243183) (lf 12819243183)) (lf 12027736546106338197510) (lf 7181459491)) (node (node (lf 4093878293) (lf 3244301) (lf 4093878293) (lf 4093878293)) (node (lf 11437260579666835947542) (lf 12080021521) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 7449731147) (lf 15638257893)) (node (node (lf 8338730055520019054755) (lf 3506491) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 105016045559963) (lf 139650057355316) (lf 105016045559963) (lf 105016045559963)) (lf 990909030104334484) (lf 16980484325)))) (node (node (node (node (lf 1204359) (lf 16040943823) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 3195211) (lf 125906229502117) (lf 125906229502117)) (node (lf 11658617006051033448476) (lf 138550948364346) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 1794139)) (node (node (lf 139273) (lf 1693423836756508728) (lf 139273) (lf 139273)) (node (lf 129204227498147) (lf 3359091) (lf 129204227498147) (lf 129204227498147)) (lf 1153025970829459616) (lf 69825364451407)) (node (node (lf 1677910025) (lf 70926889590881) (lf 1677910025) (lf 1677910025)) (node (lf 1466419) (lf 16643981317) (lf 1466419) (lf 1466419)) (lf 58829040083011) (lf 13134550210374361710628)) (node (node (lf 4228112407) (lf 3244315) (lf 4228112407) (lf 4228112407)) (node (lf 66524279136309) (lf 16643981329) (lf 66524279136309) (lf 66524279136309)) (lf 14027448525) (lf 61030211084331))) (node (node (node (lf 73735) (lf 17248936173) (lf 73735) (lf 73735)) (node (lf 96218610196643) (lf 3473751) (lf 96218610196643) (lf 96218610196643)) (node (lf 139100905971885) (lf 16643981398) (lf 139100905971885) (lf 139100905971885)) (lf 122610245001371)) (node (node (lf 10134659219) (lf 8255266875) (lf 10134659219) (lf 10134659219)) (node (lf 7315267629) (lf 3375485) (lf 7315267629) (lf 7315267629)) (lf 15235326147) (lf 1144036915530023070)) (node (node (lf 828750302635278484) (lf 2105597) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12282388627) (lf 12214255623) (lf 12282388627) (lf 12282388627)) (lf 1053955576194228418) (lf 61029808365639)) (node (node (lf 53328528777241) (lf 3522857) (lf 53328528777241) (lf 53328528777241)) (node (lf 16711622839) (lf 128653061865496) (lf 16711622839) (lf 16711622839)) (lf 6107586627) (lf 130307900137643))) (node (node (node (lf 630813) (lf 15638077617) (lf 630813) (lf 630813)) (node (lf 31338833174565) (lf 3490145) (lf 31338833174565) (lf 31338833174565)) (node (lf 17114325179) (lf 126459138850916) (lf 17114325179) (lf 17114325179)) (lf 68725987057741)) (node (node (lf 86321931657363) (lf 140754468831420) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288719403) (lf 3309953) (lf 3288719403) (lf 3288719403)) (lf 117111747289283) (lf 9445746397716005126304)) (node (node (lf 102815008776339) (lf 3449251) (lf 102815008776339) (lf 102815008776339)) (node (lf 11363464594523139899412) (lf 15704342535) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14832771277) (lf 9076870068535266164902)) (node (node (lf 2886000675) (lf 3506485) (lf 2886000675) (lf 2886000675)) (node (lf 34638710399019) (lf 139649252048936) (lf 34638710399019) (lf 34638710399019)) (lf 6241820693) (lf 68726792429613))) (node (node (node (lf 253959) (lf 2023603) (lf 253959) (lf 253959)) (node (lf 8560081976655523119240) (lf 3178857) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 12819341473) (lf 123709890928797)) (node (node (lf 47832447000599) (lf 141304358887647) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040452267) (lf 12482723845) (lf 16040452267) (lf 16040452267)) (lf 15503843527) (lf 15369789635)) (node (node (lf 10537361557) (lf 3162383) (lf 10537361557) (lf 10537361557)) (node (lf 105015777091735) (lf 12482723857) (lf 105015777091735) (lf 105015777091735)) (lf 100949364644900102929465414) (lf 15638257833)) (node (node (lf 55528894275619) (lf 3309885) (lf 55528894275619) (lf 55528894275619)) (node (lf 105015911276699) (lf 119858981978166) (lf 105015911276699) (lf 105015911276699)) (lf 6376054807) (lf 16980484269))))) (node (node (node (node (node (lf 548869) (lf 69826438324327) (lf 548869) (lf 548869)) (node (lf 88253503491431971867082756) (lf 3350935) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 855787295844155546) (lf 136351656640566) (lf 855787295844155546) (lf 855787295844155546)) (lf 6510272597)) (node (node (lf 1302673) (lf 17114800375) (lf 1302673) (lf 1302673)) (node (lf 32438747504683) (lf 3391851) (lf 32438747504683) (lf 32438747504683)) (lf 12819243169) (lf 8265136760400524181660)) (node (node (lf 87421443301523) (lf 140204310257855) (lf 87421443301523) (lf 87421443301523)) (node (lf 1450033) (lf 1089622) (lf 1450033) (lf 1450033)) (lf 13356277897) (lf 15772442819)) (node (node (lf 14832378013) (lf 3326223) (lf 14832378013) (lf 14832378013)) (node (lf 135802505322647) (lf 1187926) (lf 135802505322647) (lf 135802505322647)) (lf 13893198023) (lf 15638241449))) (node (node (node (lf 1597603) (lf 17114718415) (lf 1597603) (lf 1597603)) (node (lf 8412526040113757855876) (lf 3178833) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 16980091067) (lf 125358553464916) (lf 16980091067) (lf 16980091067)) (lf 52232909905995)) (node (node (lf 1319057) (lf 140754200477880) (lf 1319057) (lf 1319057)) (node (lf 129205167022243) (lf 3539315) (lf 129205167022243) (lf 129205167022243)) (lf 4765294659) (lf 123710025195727)) (node (node (lf 88520954929301) (lf 17249067261) (lf 88520954929301) (lf 88520954929301)) (node (lf 3959873587) (lf 17046741118) (lf 3959873587) (lf 3959873587)) (lf 12175328513094859710530) (lf 130307766132933)) (node (node (lf 12819112095) (lf 3391779) (lf 12819112095) (lf 12819112095)) (node (lf 66524279119913) (lf 17046839422) (lf 66524279119913) (lf 66524279119913)) (lf 1712333) (lf 58830516477995))) (node (node (node (lf 1237127) (lf 16040927409) (lf 1237127) (lf 1237127)) (node (lf 127005875314855) (lf 3391835) (lf 127005875314855) (lf 127005875314855)) (node (lf 34638576148511) (lf 126458467762266) (lf 34638576148511) (lf 34638576148511)) (lf 999919527894007962)) (node (node (lf 12013756563) (lf 70926889361469) (lf 12013756563) (lf 12013756563)) (node (lf 11611234469) (lf 3506557) (lf 11611234469) (lf 11611234469)) (lf 8338874188302428700867) (lf 6510321697)) (node (node (lf 32437673631771) (lf 2105569) (lf 32437673631771) (lf 32437673631771)) (node (lf 33538930286643) (lf 14228185172) (lf 33538930286643) (lf 33538930286643)) (lf 6241755211) (lf 13208364209916567371814)) (node (node (lf 123705863954585) (lf 3309867) (lf 123705863954585) (lf 123705863954585)) (node (lf 12416622745) (lf 100066832859176) (lf 12416622745) (lf 12416622745)) (lf 14295916691) (lf 1071986469458690218))) (node (node (node (lf 1679505) (lf 1153052362061512880) (lf 1679505) (lf 1679505)) (node (lf 89464347826474012186542088) (lf 3391845) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 17114325151) (lf 128658296356966) (lf 17114325151) (lf 17114325151)) (lf 123709890978005)) (node (node (lf 117110136283283) (lf 2089087) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228243499) (lf 139269) (lf 4228243499) (lf 4228243499)) (lf 15369674949) (lf 7181475939)) (node (node (lf 981871590655615122) (lf 3178761) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 846777897163571364) (lf 16912539772) (lf 846777897163571364) (lf 846777897163571364)) (lf 8707854109071898132676) (lf 66527500754985)) (node (node (lf 12013838499) (lf 3473719) (lf 12013838499) (lf 12013838499)) (node (lf 34638576050203) (lf 119858847760436) (lf 34638576050203) (lf 34638576050203)) (lf 121510330785941) (lf 15906726093)))) (node (node (node (node (lf 286739) (lf 69826438324271) (lf 286739) (lf 286739)) (node (lf 125905424130211) (lf 3195205) (lf 125905424130211) (lf 125905424130211)) (node (lf 33539064504365) (lf 12482953274) (lf 33539064504365) (lf 33539064504365)) (lf 6510272537)) (node (node (lf 1433735) (lf 17114783927) (lf 1433735) (lf 1433735)) (node (lf 10994520702001000833058) (lf 3309933) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 12685090977) (lf 1826911)) (node (node (lf 711652314142883974) (lf 1153061708849987774) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11879702697) (lf 15033475168) (lf 11879702697) (lf 11879702697)) (lf 127557309087940) (lf 57731139264549)) (node (node (lf 8117414157133615939732) (lf 3227925) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9076653869361651925142) (lf 15033573472) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16040714439) (lf 2040041))) (node (node (node (lf 172037) (lf 131407411994799) (lf 172037) (lf 172037)) (node (lf 30239724216359) (lf 3391829) (lf 30239724216359) (lf 30239724216359)) (node (lf 139100906021037) (lf 138552693194836) (lf 139100906021037) (lf 139100906021037)) (lf 104576584825608357357895706)) (node (node (lf 1543675923) (lf 8389615723) (lf 1543675923) (lf 1543675923)) (node (lf 1053944579064422562) (lf 3424633) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5570617411) (lf 140202833862815)) (node (node (lf 101715631349911) (lf 17249067233) (lf 101715631349911) (lf 101715631349911)) (node (lf 3959840787) (lf 1187975) (lf 3959840787) (lf 3959840787)) (lf 129206375243971) (lf 1062977070778040484)) (node (node (lf 14966579355) (lf 3227941) (lf 14966579355) (lf 14966579355)) (node (lf 11511308765289616048152) (lf 102264782405656) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 5839167571) (lf 109412288176133265261412394))) (node (node (node (lf 9739988966106397196292) (lf 15906709713) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127005875364007) (lf 3277149) (lf 127005875364007) (lf 127005875364007)) (node (lf 69823216672815) (lf 139652607492186) (lf 69823216672815) (lf 69823216672815)) (lf 53332555816989)) (node (node (lf 29138736029715) (lf 14020102025499227422780) (lf 29138736029715) (lf 29138736029715)) (node (lf 12685025453) (lf 3408255) (lf 12685025453) (lf 12685025453)) (lf 55531042086981) (lf 123710025212065)) (node (node (lf 10404224882845128286226) (lf 3219847) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33538661834773) (lf 14630838362) (lf 33538661834773) (lf 33538661834773)) (lf 7315628109) (lf 135805324288167)) (node (node (lf 15100813469) (lf 3260721) (lf 15100813469) (lf 15100813469)) (node (lf 12416524441) (lf 119858042454056) (lf 12416524441) (lf 12416524441)) (lf 1744981) (lf 1941613))) (node (node (node (lf 1417373) (lf 1007667) (lf 1417373) (lf 1417373)) (node (lf 92919941079177) (lf 3539301) (lf 92919941079177) (lf 92919941079177)) (node (lf 140200551866543) (lf 136355146301546) (lf 140200551866543) (lf 140200551866543)) (lf 121510733455565)) (node (node (lf 117110136348821) (lf 14093889002893577404510) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449600047) (lf 10201636888) (lf 7449600047) (lf 7449600047)) (lf 56630687883331) (lf 6913024067)) (node (node (lf 6241361947) (lf 3293449) (lf 6241361947) (lf 6241361947)) (node (lf 846777897163456660) (lf 10201735192) (lf 846777897163456660) (lf 846777897163456660)) (lf 7449747535) (lf 1621361843598295080)) (node (node (lf 15235080355) (lf 3359035) (lf 15235080355) (lf 15235080355)) (node (lf 94905178124557991190806554) (lf 128654940913716) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 990909030104334484) (lf 130307900350637)))) (node (node (node (node (lf 1204357) (lf 13503584176538449985582) (lf 1204357) (lf 1204357)) (node (lf 99517413531813) (lf 3211591) (lf 99517413531813) (lf 99517413531813)) (node (lf 68723570860061) (lf 126456320278586) (lf 68723570860061) (lf 68723570860061)) (lf 8120868889)) (node (node (lf 1695919) (lf 8658034793) (lf 1695919) (lf 1695919)) (node (lf 102816082665643) (lf 3309935) (lf 102816082665643) (lf 102816082665643)) (lf 12416589985) (lf 69825498701903)) (node (node (lf 1253401) (lf 70927023841401) (lf 1253401) (lf 1253401)) (node (lf 11879686313) (lf 15436128358) (lf 11879686313) (lf 11879686313)) (lf 127557309087880) (lf 59930162274341)) (node (node (lf 2080595991) (lf 3490073) (lf 2080595991) (lf 2080595991)) (node (lf 1515577) (lf 15436226662) (lf 1515577) (lf 1515577)) (lf 53331750412365) (lf 1925227))) (node (node (node (lf 1220741) (lf 140203773452463) (lf 1220741) (lf 1220741)) (node (lf 56628540203047) (lf 3359063) (lf 56628540203047) (lf 56628540203047)) (node (lf 16980091061) (lf 15301640278) (lf 16980091061) (lf 16980091061)) (lf 122610379350219)) (node (node (lf 3422773267) (lf 8523833435) (lf 3422773267) (lf 3422773267)) (node (lf 4094009387) (lf 3539321) (lf 4094009387) (lf 4094009387)) (lf 97322144410151951708749891) (lf 1008928926708908190)) (node (node (lf 101715094446217) (lf 141304224751841) (lf 101715094446217) (lf 101715094446217)) (node (lf 12148170899) (lf 11275395112) (lf 12148170899) (lf 12148170899)) (lf 129207314800843) (lf 1892455)) (node (node (lf 8191210140627843104918) (lf 3375401) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136901614297269) (lf 123155503644696) (lf 136901614297269) (lf 136901614297269)) (lf 6107619411) (lf 131407546245291))) (node (node (node (lf 368657) (lf 15906513073) (lf 368657) (lf 368657)) (node (lf 8486322024707362447494) (lf 3375457) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 12819325111) (lf 136354475212896) (lf 12819325111) (lf 12819325111)) (lf 68725718605901)) (node (node (lf 46732801155093) (lf 141304224653533) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906349229) (lf 3539327) (lf 15906349229) (lf 15906349229)) (lf 13758931139) (lf 1153045214564942032)) (node (node (lf 102814874558611) (lf 3326211) (lf 102814874558611) (lf 102814874558611)) (node (lf 11363464596172608782372) (lf 15301927012) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14832738507) (lf 9076870068535266394278)) (node (node (lf 2617548835) (lf 3391797) (lf 2617548835) (lf 2617548835)) (node (lf 9150418326558640242840) (lf 128654135607336) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 51132995624981) (lf 68726792478797))) (node (node (node (lf 253969) (lf 1666398938913718322) (lf 253969) (lf 253969)) (node (lf 128104447402121) (lf 3457383) (lf 128104447402121) (lf 128104447402121)) (node (lf 9371806279240076607646) (lf 139654620758136) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 139103053766813)) (node (node (lf 1237015) (lf 141304358953199) (lf 1237015) (lf 1237015)) (node (lf 16040468655) (lf 12080685108) (lf 16040468655) (lf 16040468655)) (lf 12027736550504384708614) (lf 106993846205060452603936802)) (node (node (lf 6241361941) (lf 3260685) (lf 6241361941) (lf 6241361941)) (node (lf 11437233557518980268054) (lf 12080783412) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 6375989319) (lf 128108608659625)) (node (node (lf 1351717) (lf 3522875) (lf 1351717) (lf 1351717)) (node (lf 103916399648939) (lf 102266795671606) (lf 103916399648939) (lf 103916399648939)) (lf 120960574849172) (lf 15906676941)))) (node (node (node (node (lf 1335431) (lf 16040943791) (lf 1335431) (lf 1335431)) (node (lf 6641602578041397330052) (lf 3293515) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11658900734477227884572) (lf 139650460008506) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 52233044189259)) (node (node (lf 270353) (lf 141303956300009) (lf 270353) (lf 270353)) (node (lf 129205167038635) (lf 3391859) (lf 129205167038635) (lf 129205167038635)) (lf 1153025970829394080) (lf 69825364451359)) (node (node (lf 2214797333) (lf 1729453183866994784) (lf 2214797333) (lf 2214797333)) (node (lf 3691421747) (lf 16644087928) (lf 3691421747) (lf 3691421747)) (lf 58829979623499) (lf 13134568224772871192612)) (node (node (lf 6375596055) (lf 3277083) (lf 6375596055) (lf 6375596055)) (node (lf 31339772715033) (lf 16644186232) (lf 31339772715033) (lf 31339772715033)) (lf 15101206735) (lf 59930565173323))) (node (node (node (lf 188423) (lf 16040960209) (lf 188423) (lf 188423)) (node (lf 100616656707747) (lf 3490135) (lf 100616656707747) (lf 100616656707747)) (node (lf 139100905971869) (lf 16912449622) (lf 139100905971869) (lf 139100905971869)) (lf 999920078253867210)) (node (node (lf 10403094675) (lf 8255135803) (lf 10403094675) (lf 10403094675)) (node (lf 4094009381) (lf 3391869) (lf 4094009381) (lf 4094009381)) (lf 13624729795) (lf 1843297)) (node (node (lf 828746454143238280) (lf 17249050849) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12550824099) (lf 12214919222) (lf 12550824099) (lf 12550824099)) (lf 1053962173398212802) (lf 61029808365607)) (node (node (lf 10625473221738958618640) (lf 3162411) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 101717107875993) (lf 136349643374616) (lf 101717107875993) (lf 101717107875993)) (lf 6107586579) (lf 131407411962059))) (node (node (node (lf 630829) (lf 1153052362330144976) (lf 630829) (lf 630829)) (node (lf 57727112241189) (lf 3514795) (lf 57727112241189) (lf 57727112241189)) (node (lf 12819292335) (lf 128658162139236) (lf 12819292335) (lf 12819292335)) (lf 68725987057693)) (node (node (lf 99516071190675) (lf 140754468700348) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719399) (lf 3342721) (lf 3288719399) (lf 3288719399)) (lf 125907840311491) (lf 1153045214564843680)) (node (node (lf 120407194820755) (lf 3482023) (lf 120407194820755) (lf 120407194820755)) (node (lf 11363464596172608667668) (lf 15704580202) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 15906513101) (lf 9076870067985174806694)) (node (node (lf 6644129827) (lf 3522869) (lf 6644129827) (lf 6644129827)) (node (lf 34638710399003) (lf 100067638165556) (lf 34638710399003) (lf 34638710399003)) (lf 5704818709) (lf 13429720636300764741676))) (node (node (node (lf 647175) (lf 1859795) (lf 647175) (lf 647175)) (node (lf 8560118005452542083208) (lf 3211625) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 17248542909) (lf 139103322218701)) (node (node (lf 47832446984211) (lf 141304358887615) (lf 47832446984211) (lf 47832446984211)) (node (lf 12819226791) (lf 12483338298) (lf 12819226791) (lf 12819226791)) (lf 127007486173379) (lf 15369789603)) (node (node (lf 12684861595) (lf 3211535) (lf 12684861595) (lf 12684861595)) (node (lf 101717107859607) (lf 12483436602) (lf 101717107859607) (lf 101717107859607)) (lf 14027448523) (lf 16712016103)) (node (node (lf 29140078370853) (lf 3162431) (lf 29140078370853) (lf 29140078370853)) (node (lf 105015911211163) (lf 123157516910646) (lf 105015911211163) (lf 105015911211163)) (lf 5839052823) (lf 139104127590605))))) (node (node (node (node (node (lf 155655) (lf 61030076833871) (lf 155655) (lf 155655)) (node (lf 88255274378863047984037892) (lf 3547567) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 846779546229620890) (lf 138550679928886) (lf 846779546229620890) (lf 846779546229620890)) (lf 8120885333)) (node (node (lf 1433745) (lf 16712130791) (lf 1433745) (lf 1433745)) (node (lf 58827831877675) (lf 3441003) (lf 58827831877675) (lf 58827831877675)) (lf 17248542897) (lf 9298167940976811278492)) (node (node (lf 100615582834835) (lf 140203773386943) (lf 100615582834835) (lf 100615582834835)) (node (lf 1369121227842879504) (lf 14630469637) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 14027382921) (lf 15772442787)) (node (node (lf 12684861589) (lf 3522835) (lf 12684861589) (lf 12684861589)) (node (lf 135801968320663) (lf 14630469649) (lf 135801968320663) (lf 135801968320663)) (lf 14966972619) (lf 16712016101))) (node (node (node (lf 873787397950718084) (lf 17114718383) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1368103) (lf 3211601) (lf 1368103) (lf 1368103)) (node (lf 103916399665325) (lf 126458065109076) (lf 103916399665325) (lf 103916399665325)) (lf 52232909905947)) (node (node (lf 1450129) (lf 136905708339384) (lf 1450129) (lf 1450129)) (node (lf 837765199746654370) (lf 3252619) (lf 837765199746654370) (lf 837765199746654370)) (lf 5033730115) (lf 140202833862875)) (node (node (lf 84122774184073) (lf 17249067257) (lf 84122774184073) (lf 84122774184073)) (node (lf 3691405347) (lf 139271) (lf 3691405347) (lf 3691405347)) (lf 120410416455883) (lf 128108474179749)) (node (node (lf 14966595743) (lf 3457315) (lf 14966595743) (lf 14966595743)) (node (lf 66524279119897) (lf 92369177608216) (lf 66524279119897) (lf 66524279119897)) (lf 15101206733) (lf 109412288176133265261609034))) (node (node (node (lf 1368199) (lf 17248936145) (lf 1368199) (lf 1368199)) (node (lf 100617059360931) (lf 3440987) (lf 100617059360931) (lf 100617059360931)) (node (lf 69823216705591) (lf 128657491050586) (lf 69823216705591) (lf 69823216705591)) (lf 1810525)) (node (node (lf 14161240211) (lf 68726792364093) (lf 14161240211) (lf 14161240211)) (node (lf 12684992683) (lf 3539325) (lf 12684992683) (lf 12684992683)) (lf 1613893) (lf 106390194929471084095471648)) (node (node (lf 50031738724379) (lf 3162371) (lf 50031738724379) (lf 50031738724379)) (node (lf 31339638579237) (lf 704519) (lf 31339638579237) (lf 31339638579237)) (lf 7315497035) (lf 13208337187768711561254)) (node (node (lf 15100813471) (lf 3178801) (lf 15100813471) (lf 15100813471)) (node (lf 16711622837) (lf 102265856147496) (lf 16711622837) (lf 16711622837)) (lf 14698569923) (lf 1071986469458493610))) (node (node (node (lf 1286277) (lf 1153051262549885104) (lf 1286277) (lf 1286277)) (node (lf 89464347826477860678582280) (lf 3424613) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 105015911309487) (lf 136354877866086) (lf 105015911309487) (lf 105015911309487)) (lf 123709890977997)) (node (node (lf 99516339658901) (lf 70927023726655) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449468971) (lf 1089553) (lf 7449468971) (lf 7449468971)) (lf 125908377247941) (lf 6778806339)) (node (node (lf 1286173) (lf 3211529) (lf 1286173) (lf 1286173)) (node (lf 846777897163571348) (lf 17046683655) (lf 846777897163571348) (lf 846777897163571348)) (lf 1695823) (lf 66527500738601)) (node (node (lf 15235063971) (lf 3522871) (lf 15235063971) (lf 15235063971)) (node (lf 94905178124558541550665770) (lf 123157382692916) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 117112149942421) (lf 15906726061)))) (node (node (node (node (lf 548883) (lf 69826438291535) (lf 548883) (lf 548883)) (node (lf 99517413499043) (lf 3227973) (lf 99517413499043) (lf 99517413499043)) (node (lf 33539064504349) (lf 119859250413626) (lf 33539064504349) (lf 33539064504349)) (lf 8120885273)) (node (node (lf 1695879) (lf 16577781943) (lf 1695879) (lf 1695879)) (node (lf 10994736874783114616866) (lf 3342701) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 17248526521) (lf 53332690034775)) (node (node (lf 819738705199775878) (lf 1153061708313116862) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 11879702697) (lf 15301640197) (lf 11879702697) (lf 11879702697)) (lf 114362498449544) (lf 59930162520101)) (node (node (lf 1302559) (lf 3277077) (lf 1302559) (lf 1302559)) (node (lf 9076626847213796245654) (lf 15301640209) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16040845519) (lf 16712016041))) (node (node (node (lf 303109) (lf 140203773485263) (lf 303109) (lf 303109)) (node (lf 56628003282983) (lf 3424597) (lf 56628003282983) (lf 56628003282983)) (node (lf 139100906021021) (lf 139652204838996) (lf 139100906021021) (lf 139100906021021)) (lf 104576584816600607743361050)) (node (node (lf 1812111379) (lf 8389615707) (lf 1812111379) (lf 1812111379)) (node (lf 1417261) (lf 3449251) (lf 1417261) (lf 1417261)) (lf 6644359235) (lf 140202699612367)) (node (node (lf 101715094462601) (lf 2105599) (lf 101715094462601) (lf 101715094462601)) (node (lf 12282405043) (lf 10200743943) (lf 12282405043) (lf 12282405043)) (lf 129207314784459) (lf 1044961022799544484)) (node (node (lf 12819095703) (lf 3211559) (lf 12819095703) (lf 12819095703)) (node (lf 12416639157) (lf 116558433779736) (lf 12416639157) (lf 12416639157)) (lf 6107603027) (lf 109412288167125515646877738))) (node (node (node (lf 11342651529) (lf 15906709681) (lf 11342651529) (lf 11342651529)) (node (lf 6715398561535624495238) (lf 3277151) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 69823216672799) (lf 125359358771296) (lf 69823216672799) (lf 69823216672799)) (lf 51133398294605)) (node (node (lf 29139004465171) (lf 114852675792889672121417788) (lf 29139004465171) (lf 29139004465171)) (node (lf 15906250925) (lf 3441023) (lf 15906250925) (lf 15906250925)) (lf 11953868503918561476612) (lf 123710025113761)) (node (node (lf 10404368998033204142098) (lf 3227907) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 29140480991253) (lf 15033171975) (lf 29140480991253) (lf 29140480991253)) (lf 100344827939109294114947140) (lf 131407143526599)) (node (node (lf 15100813465) (lf 3309873) (lf 15100813465) (lf 15100813465)) (node (lf 16711622825) (lf 123156577386536) (lf 16711622825) (lf 16711622825)) (lf 5704933445) (lf 68726792478821))) (node (node (node (lf 1679517) (lf 811091) (lf 1679517) (lf 1679517)) (node (lf 101716705222823) (lf 3359079) (lf 101716705222823) (lf 101716705222823)) (node (lf 140200551866527) (lf 138554169589866) (lf 140200551866527) (lf 140200551866527)) (lf 139103053766869)) (node (node (lf 6641530511650192507012) (lf 14093889002893577404478) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702699) (lf 11274616837) (lf 11879702699) (lf 11879702699)) (lf 56630687948871) (lf 6913024035)) (node (node (lf 2214830101) (lf 3178765) (lf 2214830101) (lf 2214830101)) (node (lf 1499191) (lf 11274616849) (lf 1499191) (lf 1499191)) (lf 5302214727) (lf 15638257893)) (node (node (lf 12013887651) (lf 3391803) (lf 12013887651) (lf 12013887651)) (node (lf 105016045559987) (lf 136351522422836) (lf 105016045559987) (lf 105016045559987)) (lf 120960574963860) (lf 139104127639757)))) (node (node (node (node (lf 1335429) (lf 16040943847) (lf 1335429) (lf 1335429)) (node (lf 125905692598437) (lf 3227975) (lf 125905692598437) (lf 125905692598437)) (node (lf 68723570810925) (lf 128655343566906) (lf 68723570810925) (lf 68723570810925)) (lf 8120967193)) (node (node (lf 927837191354318982) (lf 70926621024313) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204361732267) (lf 3342703) (lf 129204361732267) (lf 129204361732267)) (lf 855787295642878112) (lf 69825498701855)) (node (node (lf 13745439023113) (lf 70927023841377) (lf 13745439023113) (lf 13745439023113)) (node (lf 1450157) (lf 15704342533) (lf 1450157) (lf 1450157)) (lf 127557309071496) (lf 13134568226422340206660)) (node (node (lf 4228112411) (lf 3162395) (lf 4228112411) (lf 4228112411)) (node (lf 31339772813353) (lf 15704342545) (lf 31339772813353) (lf 31339772813353)) (lf 1513254010252525584) (lf 61030211084387))) (node (node (node (lf 1351813) (lf 9372022478413690945710) (lf 1351813) (lf 1351813)) (node (lf 88858040197222780681601030) (lf 3408215) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16980091053) (lf 15435874390) (lf 16980091053) (lf 16980091053)) (lf 122610379350171)) (node (node (lf 5570256915) (lf 8523833403) (lf 5570256915) (lf 5570256915)) (node (lf 7315234859) (lf 3187075) (lf 7315234859) (lf 7315234859)) (lf 13356277955) (lf 1144037465621479582)) (node (node (lf 6789122479188201341064) (lf 17249050873) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12550856883) (lf 12080021511) (lf 12550856883) (lf 12550856883)) (lf 129207314768067) (lf 61029942616163)) (node (node (lf 1318945) (lf 3408169) (lf 1318945) (lf 1318945)) (node (lf 12416639145) (lf 125354526933016) (lf 12416639145) (lf 12416639145)) (lf 5839151171) (lf 130307900334283))) (node (node (node (lf 630801) (lf 17248886993) (lf 630801) (lf 630801)) (node (lf 8486322024707295297670) (lf 3408225) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12819325103) (lf 138553498501216) (lf 12819325103) (lf 12819325103)) (lf 68725718605853)) (node (node (lf 46732801187861) (lf 139104127525053) (lf 46732801187861) (lf 46732801187861)) (node (lf 8707709976289488486564) (lf 3178881) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14295802051) (lf 1013431976714698912)) (node (node (lf 120407060603027) (lf 3350935) (lf 120407060603027) (lf 120407060603027)) (node (lf 11363464596172608782356) (lf 15435874311) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 15906480331) (lf 8781695141208057757862)) (node (node (lf 2885984291) (lf 3424565) (lf 2885984291) (lf 2885984291)) (node (lf 1531963) (lf 136350717116456) (lf 1531963) (lf 1531963)) (lf 46734814781461) (lf 68726792478765))) (node (node (node (lf 385041) (lf 2023651) (lf 385041) (lf 385041)) (node (lf 6789194545579406164104) (lf 3506535) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12819341497) (lf 139654889193596) (lf 12819341497) (lf 12819341497)) (lf 123709890928845)) (node (node (lf 30238247673875) (lf 141304358953183) (lf 30238247673875) (lf 30238247673875)) (node (lf 11745452199) (lf 12214255621) (lf 11745452199) (lf 11745452199)) (lf 13893165251) (lf 15504023779)) (node (node (lf 6241624093) (lf 3293453) (lf 6241624093) (lf 6241624093)) (node (lf 11437260579666835849238) (lf 12214255633) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 7449731143) (lf 16712016103)) (node (node (lf 29139809902627) (lf 3178813) (lf 29139809902627) (lf 29139809902627)) (node (lf 103916399583387) (lf 116560447045686) (lf 103916399583387) (lf 103916399583387)) (lf 5839151127) (lf 15906676909)))) (node (node (node (node (lf 1597575) (lf 17114718439) (lf 1597575) (lf 1597575)) (node (lf 8412490009117514285188) (lf 3342667) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12685107381) (lf 14227783764) (lf 12685107381) (lf 12685107381)) (lf 52233044189211)) (node (node (lf 401425) (lf 136905775456441) (lf 401425) (lf 401425)) (node (lf 102816082649251) (lf 3424627) (lf 102816082649251) (lf 102816082649251)) (lf 1153025970560958624) (lf 69825364418639)) (node (node (lf 1677893641) (lf 1729453183732744288) (lf 1677893641) (lf 1677893641)) (node (lf 3959857203) (lf 16912449541) (lf 3959857203) (lf 3959857203)) (lf 58829979639883) (lf 13134568226422339960868)) (node (node (lf 6375858207) (lf 3178785) (lf 6375858207) (lf 6375858207)) (node (lf 66524279136297) (lf 16912449553) (lf 66524279136297) (lf 66524279136297)) (lf 1712335) (lf 59930565173291))) (node (node (node (lf 319495) (lf 16040960177) (lf 319495) (lf 319495)) (node (lf 127004935774371) (lf 3539287) (lf 127004935774371) (lf 127004935774371)) (node (lf 9298010295745849426076) (lf 17046683734) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 999920078253867162)) (node (node (lf 14161191059) (lf 2072701) (lf 14161191059) (lf 14161191059)) (node (lf 7315234853) (lf 3416479) (lf 7315234853) (lf 7315234853)) (lf 14161600707) (lf 6510338141)) (node (node (lf 828750302635278472) (lf 17249018081) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12550824083) (lf 12482723847) (lf 12550824083) (lf 12550824083)) (lf 1679437) (lf 56631493189671)) (node (node (lf 10805829789) (lf 3195179) (lf 10805829789) (lf 10805829789)) (node (lf 136901614297257) (lf 138548666662936) (lf 136901614297257) (lf 136901614297257)) (lf 102157552558725185994768402) (lf 131407411765419))) (node (node (node (lf 9887797121271134814212) (lf 1153052362330144944) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 89462576903014139050622984) (lf 3195235) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 12819292319) (lf 136354743648356) (lf 12819292319) (lf 12819292319)) (lf 68725718556749)) (node (node (lf 117108257235091) (lf 1153060608667254972) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228259887) (lf 57349) (lf 4228259887) (lf 4228259887)) (lf 125908377182403) (lf 1153045214430625952)) (node (node (lf 120409073901723) (lf 3514795) (lf 120409073901723) (lf 120409073901723)) (node (lf 103915996995733) (lf 16643981319) (lf 103915996995733) (lf 103915996995733)) (lf 14832738501) (lf 1908841)) (node (node (lf 87650737709102135901454371) (lf 3359031) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 33539064487979) (lf 102266661453876) (lf 33539064487979) (lf 33539064487979)) (lf 51132995510293) (lf 13429788191944845393964))) (node (node (node (lf 385055) (lf 1859763) (lf 385055) (lf 385055)) (node (lf 8560118009301034123400) (lf 3228009) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 12819308721) (lf 139103322218653)) (node (node (lf 47832447049751) (lf 141304358756543) (lf 47832447049751) (lf 47832447049751)) (node (lf 16040452263) (lf 14227767301) (lf 16040452263) (lf 16040452263)) (lf 1035941177349128326) (lf 15772475619)) (node (node (lf 14832345243) (lf 3244303) (lf 14832345243) (lf 14832345243)) (node (lf 105015642841239) (lf 14227767313) (lf 105015642841239) (lf 105015642841239)) (lf 14027448519) (lf 15638257833)) (node (node (lf 55528357437477) (lf 3244351) (lf 55528357437477) (lf 55528357437477)) (node (lf 102816351084699) (lf 125356540198966) (lf 102816351084699) (lf 102816351084699)) (lf 52232641470535) (lf 139104127590573))))))
set_option maxRecDepth 524288 in
private def p2457890 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33bc47d8c53116631644568c57117231045c68b0d19ea328c217807319f621e447a863d19fb155c46c4cfb91f6314c4598c59115a33cc62b4cf591f6314c4568c57085a328e67788fb18a622b46518c5699df23ec62988b318b222b462b88b918822e345a88b0d0ce619d4039842d19de21ec67a8cf919f633dc4864cfb99b218dc14a840499f311bc236809699ef23ec62988ad18ae22cc4908c5899eb33bc19f8b51161a0cf4013888110f623ec62988b9188222b462b88b318b21abc298864507f633ce490890c99df23ec62988ad18ae22e46208673171a2c3433a8073085a22cc62c8cef08020b246624cef91f6314c4568c57117231043398b8d161a19d4039842d116631645a8846f08da025c66c8cef11f233c63fd88da99df22b462b88b318b233b64908ceb904a2422674ca6519cf2afc5554ce1976a03545f34cdd86e21d1465ec9e514eb2a6453a4cbb846608d464bcc97002532ce0fa873091f723ec6708c5891f7337462b88fb19660a8c152829d171a2d4458688b5197a310429b85350a5e32ec013809700e6058419f867519bd338666e8c57196623ec3dd829d171a2c34670842f00e615546604ce199ba315c65988fb0f76338449088de99cb032c1ac4ce199ba315c65988fb0f7e1eec151829d171a2d44586855500e605fc6708ce508de025c2c389211211339665988fb0f76337462b829d171a2c342aa807302fe33843df8ce39242242a66ec8fb19660a8c152829d171a2d4458688ab115e316462085370a6a14bc65d8027012e01cc66e8161067e11bc0c5840299c321ec46d88f90805337e20181b30c7d337647d8cb305460a945c68b51161a22ac4578c59188214dc66c802719b7058431f4cad88b2100a47dccb3054a2d4458688fb10fa32ec62088af18ae32b466e4cc792ba29a265fc0fb06e532e61188370995b2c345a88cb3054a23ec65d8cbe91f732cc151829d171a2d4458688fb1972316445588b518ae31040af816102b2025c65687ef00e61f0c339858f0c7932e647d8cb305460a745c68b51161a331c62b88af1882057c0b0815919b232e465680730c7a334e2b187c2998f331c66688fb19662e34586817f07fa1fbc66948fb91f6191462088af18ae1f8c66388fb0c8a310445a8c59115e331462b4cbf988222d440c8c5891f7331c65982a3054a0a7465f8c41116a22bc62c8c5719b623ec66ec7e30f8523ee3da88fb11b5336e43f87b911b623fc2014cd7880621ec4854cbf971a2d44586864319b231644558c57197e19d40394cc799660a8c1528b8d16a22c341fb8cc718b2335c62b88af188232ec3228cd98d621abc04b4cd7998e316465983f1171a2c346678cd299ab25644ea835699a7248440c890b19a321dc3e14ccb9296004a663ccb307ee0a9414e8b8d16a22c3445588b518ae31042178073197f19cc3218cbb8b92171c0134cb3971a2c346598cbb10fa21fc2038cbf198e316445588b518ae3104217842d0c8633263398072998f32fc6598cbb10fe101c204887d171a2d44586846f08da32e404b87c7199e315c4578c410d5e191265fccb3197621fc2038409171a2d445868cbd18b211bc23680970a5214d46634cbb99662e345a88b0d197631646688cb90f9632fc2038405067a0cfc6658026997f2d445c68cbb18b2334465c87cb0f8a32cc5868ccf1992315c4578c410a6a025c2368cbf0811334665d8c5919662e345a88b0d08de10142048881067a0cfc0138cc90f92333c62b88af18821ac43224ccf885e1fba664cb8d161a14dc2968cc7988222bc62b842f085a01ca65dccb3171a2d4458688ab116a315c6208cbb0a6e32f42038cbf867a0cfc0134cbd9156315c2178cbe99771f243f7842f0cea101c440864299672e345a88b0d197605f4659815f02c232b46618cb918b222ac65f8c570fde32f2661c7c50f960b542ab8072996732ec0be8b8d161a310466188af196532ee5c68b0d197605840aa8c41116a22bc62c8c570fde331649088da99772e345a88b0d195a33140af81591976009c19e8401198e1f143e587ef0a6a315c04b88ab19913316662816502fe31044578c57199b1f8c4704cc5988222bc62b88b518b22c345a88cad171a05443f78cc499772e345a88b0d02be056465785370fde1f2c62b88ab1975332e5c68b510a6e14cc6208097116a33262368c58998f06ac5c68b51161a0c0404b882f0b12316465e88ab116a315c62081590fdd330e62088af18ae32f45c68b0d02fa10b403985551985331640c87c4998731044578c57116a3164660c92111b132fe5c68b0d115622d462b8c41085a14bc0394cbd971a2d4458687c90f8e1c14383802702c2056c62088b51977316465cc831105e025a65bc97d196b017c4a6897099671fbc62b4cb1928e004a657c7050a6e1f22656c7050e0e009a655c01300be251c55b896e99530dc45548ca79596277a650cca112f532963fd8072994722cc3f88c5899432adc51247f1924223723f7c7f10fde01ca64fc5350d5e18f264ec331083e100a64dc87f10f6323264cc44711dd325e041894b157225f264ac97d0105324e4648c9192b62b02647c4bb09721f0a646c2450eb1322e1058368991303ac2f84c879902321627285ea990730d43058c4e990331ec63fcc7d183e182c6114c7d8c22181c6194c7b985631e661d860518a9) (q (ReplayFast.packedGroup 6 0x111c24e842516f9393e40287449c9b0ebc2504e4b8b6e2522724c8ad0f9e232a665c2310e8d252e55c894a929b25342658cca996f32dc0414e47863a0dca722c0d306ad25be4b7805e9c871d7c4334cb18d1a23ca649cc93155925264a48cb09c831104205849c9c7f029c05288c911a224542058411174a127422d8b7c9c7b03541ab4e3b8106204c4c18a51152938e6143828b0c5618a40a3814b0a4214746554a19956e286271bc4b90aa613a21bec1e106fa0da271ac5c10c7d359e49d8e331a7e1fe46b34e3391ba236c3418db69c631b8c3728c67102e31b2564c8ab119a2aec4b18ac9193136e62d38db89a7f10e469f4e2f8aba15643954e2d904609243aa4e2b876e0e2a712ce251c5319f43fe88d89c4b35ac7124e27839a19fc36c4e2591b2236c33f8d3e9c47158c039867f100138862af84e89c37208c4324e179c2e1ff43ff8e1a9c3f1bdc3974e1d9c2e1fec3fc8e1b999201cc70cc43911b9385e46c88db086e332270ac1a3035e1272664c67519912a0e2c4857d10c918964688abb12c62a0c54d87a70c4a21d2709c8251c23167c4324e0f88c22432706c3cd1c17073c09f4e09886a0d9a703c4fb0ea5381643e85f09c0716a436f4cfb904633ea4dcc7790ea925764dc895d1c032ac444d49dd81d604ea4b0c9dd12c2226a652c1850ac632926ffc4d90e5d37f62d485149bf716a436a4df990ce0bd442e4df785a601ca6fac81f0ea937ce2238da89be32c5c3e78b0e9bcf0b440394a69963629a46f3878d1bd937be4b18ac911e537b61ca88a89bd723246bccd39157529a658d8de71af22bcc6d38aeb005e00b41e88deb1112221c57b8b13063a0d644ec895d14d222a43af8dbf0f0e2c3a6f5cda715d637a61e888a49bcf250458d4d5b9ab623b26f2c78d114d360e5658a6294732abc51c4d799b4e2bac4a08d78946b2b2c51a4d79879622944548889110e2bdc58987931b0635e26f1c2d106d137365378a629af31d7c3c3877d1b9a35e26f0cde1162537365898dcd161d37866df8b0e9403020c2288981152628026efc8770adb08643c2872c8ad715ac2b64ddd8786358a6a4c3c31a9125864b08ab49acb0cc420f836494a70f0c6b2498594a6255e04189571309376e20883e89bb3371c4764dd78b6a1a3c3154dd590fe1f126e9c80f11d9374618e83589b9f1a344784da79b4e2c0a6e6cda11b7d372e3fa80729b9310d446e49bb92c226ea6e3cd3914c537166d988cc9b87274c1ac4dc194c61c6a6dfc031005e34ba6dec7f31b7713943954db98fea219a6dbc7f9194936d644684611a9936ce64889d69b631b8c3a14daf8dc61d1a6bdc4551af536b612287549b570cdc23584029b531a4c4784da781f62bdc307860d16362c2c6d2c93f1b4722246c74da194ca26da419c8331211367e4a08d929b3b0bf404b4d9b8d36202c4794d99876a22922b6c56d11d9365e4fb841c9af300bc015875f0f2635e26cac3c71149275655f89d49b271e3c4514a65957e29924caca5d1329364668d8cf69b1f1e344504d8d89ca1cba6c5c8050e95362633b8d8789c217aa6c2c95b1559265e55b89969b0708c4577457991e215e44774d818106053c4be8999957226626bfc337084a100a6becd3b11e135ee19b838c9af309945774d778d5633b26bac781114135ce27380729ae325744dc4d6f90ea274c5658a9a9adb136c2f54d6b8ffe01ca6b4c81f1215359e34088d89acb0c6424b4d638632127a6b0c8cd1abf2aac6aecabf1579356e69c89d29ab31ddc4504d57924e22826aacca713a5354e22d8c9c9aa325645384d4f92321a444784d4d865e0ebc1c64d4b8b521b72696cd2d1371352618c84a09a8b17046a24d478a6e19126a2c6650c7d350e4b089dc9a83207c4844d3f886e01ca519caab157e27541ac495f92be28ca518ca69153228c2516cabf145934f666389d89a772aa469ccacb159134de18c82789a6b29bc5544d338c962332698c31904fd34be371871a9a5b2a6455849b1954e26c2695c3bb114534a61f38d2792c627b2692c7f311b5348e18f8d21805e00b41ac4d1f8f06139428b4d1d8fd2236a68dcaaf159d34661e389411145285e5538a169a2f1bac43a4ce799ce275268ac4350941344e49f88a093872a4c4e14d11863e10441aa4d0f922a226a686c31d072e08c41ac874713a629be5658a6e9a171b8c38c4d09910a24a44524d07886201ca67ec55519f90b6e16d828c9a0b286455b8a0a9a071cbc39685610fee01ca651c58d1945340641a858d012d33fe15287ca99f7208404b4cf9902e1f2a67bc91511dd33d637287cf0f4d33be55d8cd995962a0a651c301012d23f64428927121123ee37287b091eb155c16480728fe323ec62988ad1166315c62c8cef0fe223f447a8cef11f6314c4598c59115a315c45c8c41171a2d44586842f085a01cc651863f0c8221e42938cf91221328e47d8c53115a315c47e88f5116631641f98921121d23f647d8c531172310447e8159171a33bc4568c57161a328c216807319ee1fe446c48fd91f6314c4568c57116631645868b8d1172310467788f516a23364236892119ae242c46c842f085a21e403985570c8523d647d8c531166316447a8b51171a22e4620882719b123d667788fb18a622cc62c88ad18ae22e46208b8d16a223d447e8cf90b1219041f988dc91eb) (ReplayFast.packedGroup 6 0x18f416a817d19fa01ca1c8c6f709f61d621c4c39110f60e226d6c88f1b593bfe22786a111e1397e381888f1cbd3bf62348ca29df70bec1544ef999ce0d5277bc6830d0201ca77ac67d0cfe01ca779c48f08fa0e2a6abc8851aad3bc63b0889b1a6a1d1a777c36906ca061c0784eed88be04241c64eeb80721cba774ca9d10e933763758cdc9dcf08343964ee584623372771c92711a936760238d9c9dc3209c236890a9dbf0c3c41388649dbb00d401c85f09db71e043994ed988e6243276bc31f063a2fd2766c2011d9a3a2276acb61012d3b4e4428c3a898718fc32084c30a753b4637186e518c93b3e6d0826492f72adc4bd4ecd9a7a0d52765c4b90a753b263a18dcd0e2d3b1e01a81871b6d3b1601a80390be5264e0c385ee8203020c08089811526264a761c31f06a928c6518871a9d8304fc0a080bb0225018604380610cde2e045c286691cd93afe56088d080c3019403080a38f1a028a75ec8ad0f9e232272ac8ab1ca93aee45588c89d730cbc1b3406180c6018275bc0a9014a1b7275ac8170ea528be5578a2e9d6320a44844eaf866e220a533caaf14cd01964a088d480c302a4052806100ca3abc3454ea58f02229a743c6e30ec63a1a74bc6eb100a39fa732c0e506cd279e50389e69ca3110424e4d59916623ba68dc7c108112cb6197888292b70f3424b408780c602a4052806100ca021c3428ea50d11021e0438b9d1d6219e44ad40a38152028c59680890a2a145c26b84fe9a2b34ec47643418682220a043ceb100c63ad40438ba5110a243445288a1121220e423b88da810f3ac475a8679171a23547428b890d2222d447280a711e6346c04340a7814e02942208e511cca127a46ac8871ab1021e5338eb51d6202a405380870f1a219a043cd1516ea029c05280870112235c3f184a1106e0f3c46a8b71113e3a5a742c0a9014e200c4318e850fc62e544028b989ca3029c0528e509d6b24cc7584eb39cea23b2758c0630152029403080650d0e251436e4d5f9abe226a757c93f0db93ab6220838a9d571be44414ea99a76226a753c7831b753a9649c86dc9a2b029c05283c71a29172e01080250b953a8e3c188669c7f1b9438c4d41911635024bfc97f010533be3b7872a96fb200c4314a5b94ba296a4f6c0cb0be1277e01181611cb5256e4ad8b8c92c733bc3d443ff910214dc65783ff0c89256e3058b8492b322c420888cc822324043e140639d462e1403186cb124e2e343058b9c80c704447538ea3170a191c03148d388d6242a467c78f1141018e5d080a9014e029471f8b7900c6234c24f84a1120e116c205886510c62df43e688b1119e2af44ac8aab12b61e345ce495b8ebe226c1cf879116e1234e1e383c513d9018e71f8b79174202a405380a500c601845ba88d3120e241422d886316fa10fc3e688b1082212844688ac11d4a256c5ce8a67079e3a5c5b848d39c7e2de45ba831d1742029c052849f093a0e5420588d315763a944b18b9d13be22141e783d112162dc45b6881f01f62e54118837491a702a405388cd11a622b43e68b991032218a752c68d1576258c7548b890d4e182c5c64e3f814e0294230849f07760ee44f6cead173904467538ba11d462e14088868d0c8e244c7528b9d12362e343328b890b6a22bc4f68e3f12c63aa45bc83b91d593aa645785b51d523aaa71fc0a9014e2aec7578b751c7e1f34433886310322e643e7878317213abe1e28ead8c1e2db2755ca43153618ac43a8143063a0c945ba8d5316f93aa6754881f10322e543758b989d5302a405388650ef21e0c5ca86e3172127b6457868d0152029c052849f09421104483845b08c2102c4318b7d16f21f3419288d11576258c4f68a4315360f9c314887505061e9428c86e10f962e62752cea3110a3a92753c1110112021433786790d693a964898d8e9d47044404480850d72199435d4ccb8dc6332a750cd4306a93a7e19884029d3b35e44664e9b91923a666bc88ec9d2f02a405388a10ebe1ddc4318781172a1f347448b909d2b26ec1344e93863a0d52748c33708013a3e220890a9d17032c7454e8d81ca0daa745c4c70be139a673488829d1308046854d839b06277a743c2010e35235605480a710ca23544304e858152029c499877710c93a0e3e687169d0303541ac4e7f84621d1273ec31d1aa308c443a87451aa22a7273dc3711cf32b3c73bcaaf13c539d65678e71955e29ca737c8751536258c4e98a6306b2177438d4e6b8fe61cb2734c02100461c22088cb81170a39a45c28b81014604440528e6f027e39aa737c111170a2e0405480a501460224596806115d239bc3658e710c122db409c80f3004639d4450888709fe145273ac0a901460224596806515d21e1c274877d09fe143a739c20106b934be1008d2e9ce30f2c7354e6f970239b45c24111970a2e040888e6d8c0a2e32088cb81170a39a45c086cb02222e1473580a5014601845748e6d020e0f0407981409cdb02940518085165a044c05d83d10281044605280a3010a2cb47368e6f173a366408883cb028139be3038b849cdb2e140428b2d0176044c7348d9991123662735c60916d939a63038b9c9ccf079c4414e6587762de2731cce90e313986125875c9cbf092c3ac4e5d8cd2237272dc53b0c89396638488829caf20143a14e558d2623b2729c8d1192332445334e518882))) (q (q (ReplayFast.packedGroup 6 0x269656589a492f32b2c4bc4a079596290a4c0ca07130102e650380b893eb281c4fa457b94ba15ea25aca5d0969288652e8a4a9413297451e454f9532153a0efca9903bd21d6552887493532a8c43a49a7953e21d24d2ca9b10e9268e55088748deb297c37a498794c21bd22dfca2b0b7d15ee511857a8a9f28842a744b5941212d20efc9a703bd260e4d281de930326a40ef49799346077a05cc9870171020e4c1808292eb2604041405f92f2017a4b9c97300bd25564ba805e80272554009495392a6004a4a8c9510025253e4a7801299ff1c1c67f4625915a189271cc8bb1c7139a63718ec8997700fc65d4ca5814a3292062c0c51cd1277e2e489de9c3b24ec70e4c879126321a4a3c02f128d3bb63718ef086fb0ce41be4df3916e37ca6c5c6eb1b150f4e1e987929ad3222c6b44ecb80923bf21c8c77307213b0619c8f049d13223c7844e3787723bb2716c7631d11389e3818e2c9a0324f47134cf980923402081c03d02050c1e04f8306837b1bfc67c409d813a06f206cc02d01b1326645b8c98840b00bc1024207805e081a11bc03f046d08e601f823889e3010427844f5808213d2279c04109e5134601884d0899f00c426744d38062134a026c02b0099165e050859699ef22ac67b4cf5915a33d2710c2c51e7536461e38d6499f70f0c79244ff8072388216dc04909fd03be01a80ee81e300d407840f3806a03ca028c04300a10ac615882da83a302940e84ca38092328a086c0450219043e022810e84ab011c12a424f808e093a089c0450225089601b822484a7011c1294257808e095a128c04704a113a601c84e8844700dc111421f806e087a110c0370441087601b821c957b029478f4aad8aa63b2a4f1c0391c6d251e37186ed0dde004c1038947156e26aa467cb8116023cf422d8c2f119e244c18c89e3185a109446e88db1f1a36dc1e7867f1856246461149e3922624547a98c2a919f3cf45c08b011eaa30ac46783cd090611dc5d789e3185a237446d8db70cfe3c824f1cf3d08b630bc4558f551856233c1e18be108aa2fdc18e83cd175e0e542208f471b22278a467c31917022c044678c2d12763e32467c319119e21e479e845b185e2d145c0845708b2025c2208aad184e33ec3bd8c1f1d82217c4328a831f0e1f342d08abd18453b0679e8f551856115422c84891d812ab67aa8c2b1e3a2ab47c58c229d83307c5a2860f175e013c7604e118a6a18f268bc5350f912af64558da9159a2afc55e88c90c8e192c7ac48cf9e7a2d145c0845708b2025c78e88cf063233ec3bd8e109963073c36f48cf9e3a3cf422a8bf708b630bc5a28b8108ae116404b8441184e0c6478688cf072a0f3c1e68481078630ac5d78be112320c7461185a119622abc4f14cb1922a30b47bb891918462e045808acf1f0236dc3f1867f18521b6c4598cb0953b2afc54e8d169eef200c40288630fc630a2467cf0d06323c7479e845b185e2d145c0845708b2025c5808f77184616844678f89185624546168db71f031e444334f779232364c6154f0d984e3c7479e845517ee116c61784411eee308c4678c2b1e1a2ab41e683c308ee2ebc5f0831d1e8e278c5578acf1f0623ba4f1c9e306e603ec60f4aad9e1a2d145c08f3d08ae116404b85a10632116c61784411f123e447c9889b155a2abc56788ef115630b42128f809f272e04580875f0ec23e146e58c249e1b3cf422a8bf71e1a0e845f08baf083e073c6a44f9197022c04401880510c63dbc6144f89884607342504f779f120f3c1e68f7718553e3e3f188da9f1b109465284a09f133e247c5c6bd19013e2678e8d929f0f163c2c088649f0b217c2c188669f0722ac6168f8191de22d472e8c209eff14d437f882b0f853df602785149ef714d42c84f79873232fa544ca9915113d96027814093af2abc4eb4a85957e2a124bec179093525c64558f691016020c4be8ab912e23d943eb87d500bd3dde30b8bae9eeb138c3994f73835a100a7b8c5b5183d329646d8ca511b93dbe3f287e700e53db614e840092f725ec0414f6b85920aa27b4c65d1ecf10644664f659196232420c84170cb6017a7b1c2ed05d60dc27b0c44f1ebf1a5c4784f5d81a610641ab4f5b82ea0d5a7acc63d184125de02f8a5112ed3d5e3258c209eab25047a9c78f079e22a27a8c85f0aba219279ecf3d079e0f346158f4f9e8a2eba7a6c1cd09393d2e45588ca9e931b8c6124f4790060c643c88f171e41252e4a580129e8b183c60f4dd59baa1002507caa7141d3d0e16f82dd06e13cfe20584009e7b307c79f8baf1e863cf2506cab914193d0e78e87929e7f0c6479f4f41884a236a79fcf1d0f26127c0e78c808f271e4c4544f3d8c1e30aa79dc1e304453ce602781369e6f07ac0f484009e6b21fc37c86fd05521002799c04f027d3cc6457864b11913cbe16284009e3b250478e4f2d90062442795c5a30dad3ca640288ec9943165c65080829e4f0a942004f2584323592791c40b09313c8630b8c229e3f06840bc81d09c1b013c7064f1d928a320278dc78911453c662da8c209e2f251478ac5a910c93c4e3f287c29e23138c3954f0f881210040be8cc29b971fdc6e54e69818e39a2786c39b08aa2fda785c8e110962372509cab714253c26122838a94e72abc53987449e0f0c9422383e89e0b092c1c94f038b8219bc46e8e351e03) (ReplayFast.packedGroup 6 0x31345838b4b16122f345c48be51896080418f8feb188e1b947f48acf13ae39dc4d385b70b72368c5fd8447072e0dc41b98ec306b208a407d840f01b225444c74fe99f0623b45fd880511120eec8068c449f373fcc2da8f9b17e231dc18f8da311aa301c7f48c689f3716d48048be70c1a2ea446a8beb0dc6405c5f98ff317ba3e6c1928fe4a01316d47f990190c1a40245e083d120171e344545009863e3fcc6d18f9b159e269c3729011202637a40308879110e3b748054f9b9fe60f5c4788f8311da40247cd88051bd2221c6005019863e31645868b8d1fd6314c3728a2b159a23b440288d518a1405e44483c11149404e37290131bd2404280ac14b1955404e3718879110e3b145ca900aa0232eec5b68aed1fd5403e4c68972a01b1ddc4515009888e4024601500b9fd63b42804caf916f23faa802c7e311b13fae7f886830d021fbc69f88da9fc73f8c22090051fd5401e5c4801f0036007452150059902400e4428d8e9fef279c1b84feb9fee3fac6405001863e28aa7f5cfd51fe63fac6178c251846308460f8be111e216d418f8acf134e1b8c61388870c1a22941e88bae9fd73fcc7ea8feb186a30fc6188be3186623c42d7831f159e269c3718613186e2ec44438de89fd73fcc7f58605189d3fae2d686051fd62f9a7f1cc811fc63ffe442890c9ffb30b462b8ffb8c0a30f27fcca0719b238e43d44fe39fc63fde6088c0b0c0a30327eecfdd02993f8e7f98fe317c23fd65f3860517c53fce45b88bd18993f8e18f8fd51fc630bc6128c231842307c2da860d175e0f4445288871112309c7f48bf69fe3236446e84390fdd3f8e7f18c4f0c0a30d27f7c6ef09e5040622481009fdb26444bf4fe39fc616bc18f8fd51fd630fc619861317620f444528887111230dc7f48bf89fd70c7c3048605176a31641e888a5110e22246288bfd1fd31b8c7f3cf831fcb28ac5664fe3988218146184fe18dc628aa7efc9a101393f6e3738fda9fbb266464a4fdb8dd2325a7eccfd9073e0e945ee4fd997860e6c5e24fd7916e22d46074fd59faa3f5c620869918653f5e348869318613f5662c8c3f0d1e31327e9c32506e13f4614b87c69f9f31543258c489f9b16042c585149f970a947874fc99136320c3b38fc7979e3f163058bca9f8703b421983669f373e6c5e04fc19f822f141d48baa9f830e841cf8ba69f7f21e42f484b90c853ef660187cf17fd3eee0d681649f7331643258c4c9f6f318c3b38bda9f6b069c0e84fb39b9601cc27387309f630bec17f81f29f5f09243ae4fad98be39246364fab854a3dbc3e24fa99ede1f0a7d3c7830e553e9604a85871f471f2c58c82a69f431de43a94f9f916222b460b4f9d8b16161c2624f9b975a3e0c5d54f998b160b6a7cbc8af115a311a727c6eb1c9d3e56629864b188d02260448f9398e21f3c6314f91835a058a044cc711f12318a042c089010a1ae27c6ced11f171f3c38b4f898dca1c5a775c0371dd53e0e22388f09997318c5ed8c6b1996302235bc7070666220a359c6b701261aca7bbc08f01161ae27acc84110961f0a7a3c8b11156307279ec5c30e0a220a79dc1b102193c96270850e9e43135c2874b599c422d6278fc1b102253c7638087529e1b0ccc44181e706c93c261b3836d0666087a782cb1d173a01ca77ecc4f0c2e2eda778cc4f0c96310a774cbff167a2f72766cbb301f62fea764c64b186538865b28c330c1e2ed2571cd7f15c638844644ec18d0e17aa72ac5f1031217aa712c3350b8a220a59cc0630cda2ce2710c8cb08222f9c3258be49aff22bc4588c0e96d30b0c3e24b658c16185c5d84b619536182c0134b5d9486192c54d4b3580420cd459a4b5998aa30ec3068bbc96ab2f9c5f1860b17dd2d460378162969b0124023875c969328ac3a38b458c020dd25a0cc05153207a41c54ae983c62ba259ec2011a212ce631a8671163201ca59ac0e516630da41b382d1043d2b8e5718c0f115e2322595c77d114d2c663e182c90f952ba6162821c95c730443258c0e959707fc6854abf8ec63b3255cc93d1c492ade48b8e54804f2c140134aa396022a8a550caf915412a7e5908a9e95372c3454d4a99963a2a62549cb25152529fe58c8a7e94c32bd45304a5f95da297a52ecb1514b929465888a5094972bc45254a4595fa2912521cb0914852abe4478ec0954f11546bf409795d2025a502cae71409010e0198042954b00dc710405180660142026c09b0076013204bcae3012d007e00f8096803b007404b401b8036025a013cb49004d2a8e5a2802695432cf40134a9f96ca009a54dcb51004d2a665b0802695272da40134a7f96ba009a530cb39004d297e598802694bb2d640134a5196aa009a525cb35004d29165a0802694872d340134a059656009a046c08d004d022e0458026809301240134047808e009a021c043004d023e0478026808b0114013405f940a017a009ca050025274650289d081072944041495394a2254a50eca51143925b6528896c92eb2a4c4ba4955952625524a8ca9312a1273654989cc92d72a4c4b545bf954e16fa4a7caa7129d28f65538a7e935b2a9c4d64991954e26424c6caa7131925a655389688deb2ae437a4a1b9572286a4dfcab9137d262e55c898a93fb2adc4fe49bd956e26f24d3caaf134d28ae55f8ee893072afc4c14a23957e29124f7cabf13dd)) (q (ReplayFast.packedGroup 6 0x42a66db8cc911b137de5b888ed159e275c18f88dd11b6018433a909f06b2428c3af8d2b214e36dc01b803916222be470f8df71629429e3b18e1d214b235458a50a38f9a2b3c533909b2143177438f509f8402426a84ecbff15f2385a84dcdb721331fcc58850978b621bc44d3507b8d262f2a83ac70705361f12810d02717892e9618f840f01ae0d5a5b8caf116e1021635983d7010a22dc5d2907b18ed0216359808520ea408284ac1a70939424e00f801b008d42461ab816907d1423e3d485470f6126664cc89bf051e0fac057814ea1071bdc3f09082a11b1f84398508b8df21fb439850878dee420e3b7872ca0eb420c83a505b84021b8c716881120b54066372880d2031420e2e0866f1d8a420c84483a5210d4226841866f11ba102c46c908912c21fcc2e0866f1d8a2e4470e496184021d9c4b08ec2a11317043378ec5210f2e7470e508584021c7a840d081159d420e33785c11d8a2dc65b88e1ca103275c83fc35720fb032c2f740858d66021463b907d0d2630f283ecbd91b46301c46a8df718d102161eb8085174a41ee7818c2e810b021483a50798d26307a83bc2e71b013c0646e88d91e0218fa83acb0117023872839c7ef11b5021618f83d7010a3c0a56ac5871559021633788dd08162e140428e35014e050c6d48ad507d13c0e33788dd11b20b542e08ec51e0641c40c3807319fa190c05e8f90a0e3170433785eea0df28942cb506d8ee6387a835c6f312963254224880d11dd2b564fa8ad4a0d30e94820c31f2081419e1ac85d790de175c38d505f8f86417c46f50658b6216cc4a45063914222946d183d1176e2eac3b88df7177141862de894ea0bf1464827505d84021b8c7168dd320b71c6c64a854b196941663ef805f151d415e1458982a0ab2e4c5ab8cb6a0a70c1c134505184023a2a827c6470c59413644d8aab1d1729944ea871b1d160d620efcaab03be2ac2825c6f1209316ec51541df94ea0c7c3758a2b0b7a16ec8238745101225fc4a7828b03ee077a823c22f0456325a822c8051a2b345444d50438e5e1cac169821ca08310340fe83548ad3269c314862b205e1bb42a08569028e348e2928b89943225ba359c6b31712348c7fe503f8f0234aa691cd23190140ee37b8bf7111e1fcc42f87550e5a0c5c125821c9a47348c81acc59187e18146174dbd93e2291c71c83e69a473f547f99035183e30c45f185af063e1e046918c39205e36f461b50358f0240d45f0860517cd40d66918fd51fe60c7c46a90350b5a1814629902f18a140d66108c27185216d48174d238df21fa446c88db0e56157c0c5868497131acc7ea8ff31a462e245f88bd918ee1e1c46a8d2b18d2301c6fbcf83088e0e5c118903a97132e245928ba51bed2e265c48be717c6183481a8ba8a07739e47e94b899faa3fcc18f8b89188230cc2da903aa07b1e04396503b971a2c347f58c53205e314481cc7711b7b221c4504b89863e3f547f98b89179636f45678e770f0e22a44508d2b072a221c5fc8c37206f111c65c50119b462fe25c4c60d20222c245c48df789ca1e1c450887710f21cbc3958e550ffa37da808c31f1fe616d4808902f0f0e22a445083d1110e2ee2808d011206b1e1c819c3d1115134ae4448d2aa063111c1b9502f8dd62014515902d959a23b2814c80310b92e5658a8b951fd63192691c6b320462d54691901d98ea404e62c90098c1630fa691cfd51fe6348c61d8bcb074a36f45678d8511361d7c3b284e5205230da6decb85160a23b47f58c39100a402461b4d23a03a3f5481686e11a462b3c6c2901318aa0e9444d875f1b79404e3058b9d163a1b8480986eb18ce2d6427287731c3e1cac3fe82d31e0a3bdc815c0e90be940963b787529a473fcc8158a2313aa4094691860b1881348e1d28d2311e2112422588ed10de182c5a78b8b161a2e347f58c530de21bcc3d0880b0c6225fc0a5894ea05b40b480ed01d179d40b618f8ff3205628ac2da8c410c163122815caab159a40941d2889b0c161d7c3b284e518a240a63f986f70e5540964769013100a319c804c7f31fc71dbc7cdc6f71b751ace7ea86b31fe60f5c7f18f9b18c2313c5f48c63186a310c18f85b51906317c8048acf204a269a813c889114940965888b911fd631743758c5b110e37a43068bb6a0132c445c88f8311da2ffc44483bb1fd6228c62e88050eee316a7cdc6b307ae3f8c7cd90092047315c810cc732037182c61e50099faa3fcc8048c3b160a30fc5e58b03170a2e0c5a38be3074a1d9c7e48201063e2aac5548a6513aa34e47f5835511e223b461c840f081a112c22486e51016406638c8c950fa232d2804cb551faa3fcc18f90092032406c6268b0716962e1c5848bcd1712312410083a50ece3f245558aa91fd629944ea8d39188e1c641aa88f111da202c3e887d3081e407e2258449196d406e80d901d8c162f5a80dc31f0b6a26945548fc9173a2c746b34fc9874a3f2280cd0090dca182c809cb1d173a3fac6365009863e3fcc5868b8d179e310462a85b5074a3f247f58aab18a61b945154f9b8b9a3f547f98f9b160a30fc61e8bcb16062e145a38c3117c6080418f8feb18721b948048acf13ae39dc4d385bd0b76368c5fc8447072e0dc41b98ec306b208a420789491312046406c50099f0623b45fc88051fd322241dd900d186d3e6e2e68ff31f36) (ReplayFast.packedGroup 6 0x1d7c305869511d6020c4bf89c5129e0a3c37889a709621e9c3e68c81186a1b0e27287328d8330ac62f85c10b2b13942f844d38c162d1c2088ac113ae3b0c0fb8b3d063e0d5c8208d21158a296c55d8d391a4e2b0c224844b09a6196c35f909b196a25bc47683eb192a26f4405828e89a7185c224844b09a632d44d08c95013a1a542b586c689a7185c224844b063e104426988ed0a9e165440586c713323f7a2a7c975192a263c4cc80d9016202bc4d387a307d5134e30b844908960c7c20886950d8225d44ab8c95131e28444cc80d90faa003c05880af09a6269c1f587a50a9d13d6224844b063e10444ac8f691196191c32d90c9190e275c6c28d211d8641041ab8b3d03ee32d44bb8955019628544c786bf0d86261c30b80d9001e02c44d3800709ea32524c3cc2b0af717042f744f59a1e182c3b284f5130e25c43ce88ed0af62b4a864c41117362dfc4b085c1190a2e3a643cc87218f04545ac50c1959e27c44ac865b1ed21124225831f08223b0c820909b03ee32d44bb83eb192a271434a828f12e223b2643cc87218a43043058b1aa18b182c5af50c1959e2adc401869312b2196c323841111963da42248447089625c4640860b0b8230146368c8518be080459e87db13b232d46b889671392325402683071ba609a412f8c670ebe089c44786ff0ea942fe7619041217307dc6554c8792b2191c2088c1f187617044b08c87186942d626f85eaa1370c7c820835712aa02bc4ce814e850b0a147fad09b18b10a1618f808508220f5c7a38ff521722c2c5c5828500fe30cc2d686a1218223c246bc6a118650a1646b8bcf171a2e2c585861b063e104485f82d9216a0e541cb83a317fa2ed44448c330b5a43144778acf159a269c6ae89ef0dc2256446583e907ce197c33087cd0f3e0a0c142895518a632bc4ce87c5029e1f24055858915360ce471b801ca18b2224408900d18a142d65c58b0b063e104486190b511dd430e18f8411101a20441738c5318a20f9c37f877713e227d44eb8ac71d862cf446581f5189e1f3439650bf91ae2f3c5c58b0b0c360c7c2088c330b5a42fc860cacf159a269c6ae89ef12b2232c1f3865f0cc21e7c0ee82b712ee271414750bf969e2c2c5c590bf072e2ff420888ef0af225d4041897b133a271486089591196197c330896f0fb640fc62750c1863e2b0455d89d7134e349c1f483e703ba1e8c147805903fa053c068835aa17f0c7c20890bd0af242d65678acd13ae35744f78ba5208225641f4865f216a265c4b750bd863e10444ba897b133a42f44ac88cb0cbe19844b78d29a0820adc69489d2a17b0c7c5608abb13ae349c85a83e8a1730c7c208865912b22aec6938d3907d20f9c47788f11b521a5c46b8bcb1582186c20890b921770e5c80850b985ce275c18f8ec320820d5c85a81f70ba226744d389c30f460a3a85bc0d706b542d618f8ba506ae03440a74ff5888e235c7fa8da317f942ce53a89a29feb111c30290108d670a3c1f5408587ae1acc0428b7517e23fd47818be0a1631b945f650af943632524a6c0a7134a1c6c195894c814f1ba4373894a810b1acc04280a718ad42b637b86f918a242ae4028c52814f2e345868e1c810b02140538ffaa15316c42d9894aa1471be439650a183d20a9a080c44b0201427e4db8260814f021435980a7116e426a053c0a7213542762d68c3ea137181461f4fed86b21b946b74edb934a298c38c4e85998e1c625ccc33906762a4a5b8c09b013e09a2170c2e105d60982053c0a711ad2ca61b98f631fda040a46bc5cd1901029e0538b71072e235c6d18b7891af181459440a796e2235c5cc80a70d263a14594cb051c39029e76d8b292136018405388dd11e2102c56789d71d85426e5b88edb213623c42208f830f9a42ac4ec8cc71c5a428470e509b8f9a0c7c5678a6713ae426a76dc8db11b2102c21b80611d8633244e98d391f0642a25ccc1f504022ca45cc4df78fe630d2594d0991d0a387246bcb7116521a34349909f1bee23bc64c8441014e235c84e8d2b21461e0458848d7863e3b6c3e690ab13b2274c6638e2d11ae428657c8b150eee34aa46bcedb21421fbc46b8f010b562694853c6e51871235e46b8cc9059e126430990a6a1570c7c76183590816035446e90a709320b3c66490a99b462be2853c3d107762eaa76dc8db11b210dc76d4df7959e275c761840b11ba236c0308df7159e275c761840b11b61f3446e806114ce0c7c84dd09b06b1428e70b8c34a13f2dc41008b290d26427c84c8b851c39428633a8e18a13f236c46c843700c23b6e5828cc896532dc418f88ed159e299c4eb8b291db63b0c1ac840b11ba236c03087cd2136181461a8b051c2d426e85390a09db7112c4768acf063e2b344f78e7703ea08045cc8edb11ba102c1f4819506e6368c5bc909c9db708040308df78fe62c4470e4b9991b201845cc4b2996e223b456789d7063e2ca422380a71bee3b0c1ac840b11ba236c33a90a30ebe429c695909c9bef07d41008b991bee237421c909a9bef19d484d4b9991b6236421b8cc900723b6c5884b298c362dc44768acf159a27bc4eb8ba5063e34846fb840b1d860d5c1f4820103ee03440a7899b086e10e484f8b2900c22e444a788d9212e1fa45cc509fa15207dc10081f5159e275c18f8d2100722b84588894f0b62269c84f86e10e61)))) (q (q (q (ReplayFast.packedGroup 6 0x418a142c5730966325a015c02b17b60a1483bc397074a0e8c6048c75202e2f02059c1950166053a7dfc6470bdd0a16142802b185e17045ed831f010a10447df8ac113ae0d5c59e8c63019616546174fbf985e2f6c2e085bf18ea10444ac8fbf13b2331c3238c2f0bd6131c64288d518c63a1c63550218dc61d8c38d4fbf8c8e34a22dfcc2f063e10444b08c631f7e10444b08c630b7e30ba694c31f20fd293605780b107d628ac1728ca080570a1430d83d7010a3d1c0158bcf184617045268d29072e0e941d18d81a0422ff2694cb8b16162d3c18f841113b631546948ac11576275c6938d3906ae0fa447788f10af205a405790c303323602694c31f08222564465854d1a52198c0b6817507d20d5c4eb89f0949b111c5fe8a4d074a0e8c810cc55202e2ed2526c44717fa276c6d18c548cc7198c4aa8a4c93b7308c18f841112c2313c4ed8fbf9582275c1ab80cb0b29276e611841112c2313c2dfc9590c8e3212015c2850c360c7c042841107ae3d1c01585bf1792276c1ca907b11e22b3c56689d71aba27bc4ac83e907ce191c0a182831f8a2f5c7df8ba7073240827dfc5c1114a17bc2f5887710f6221c4448fbf0196037c71a8643149643241ad500f803a292a4edcaef16de0c7c208903f13b623c45678acd13ae35744f78ec306ae25641f483e70566075c057865b12e625dc4aa89ad138a2674103814f1c9201fc14749dba07e2ccc5b7831f08221a5c34a900f15822aec4eb8d271a720d5c1f483e711de02bc83b45bf863e10441eb8f4713b616fc1ca8397074a0e8c4e188f1159e2b344eb89ef07d20f9c6ae82830286170418f841107ae3d1c4ac8f691196191c32d82b7218222946d185ef0bd621dc43d88871f7e2eac06580df1c6a190c1ad8aa12193161c0fa86b903e6024412a50c18b822c6c5cd8973131a321462f820106b602bc06c5091803a2a624e1c6932022048a2dfc9db0b82186c18f8411207e42045608abb13ae349c69c8d211d8641041ab83e907ce36a447788f103ee02bc1738697029e266c4ce898d1386036414787a3134e16fc0058b831fd1420618f841112b2191c807908111e140fe18f8411207d1b0630d831f08221b045608abb13ae349c69c8d211d8641041ab83e907ce36a447788f103ee02bc1738697029e266c4ce898d1386036414787a3134e16fc0058fe90c2e2e6a360c31f0822256446586470cb634a4864900f11e22b3c56689d713de34841ab8b3d07d2255406580af131e036430b86c0a01f1afc4ac49db9902403c1ca839713b5403e18f84111b462fdc807903f9ed22b0455d89d71a4e4242807cb7f15fe186c18f841120f223c45678acd13ae39dc6ae89ef06e625641f481950cb6426a7f4c6950d2e0c7c2088fdf15822aec4eb8d271a720d5c1f483e711de033483b4fdf8d2a1a5c18f841112b2232c32d8d29196a25dc64a8a8d1fbe23bc5678acd13ae27bc84d83e89fbf0c7c208880d05ce0f9c3ee89f113ae2cf2694c31f1a5128a680780d88057111c0158bc51f8a164e6d18bd680570a141eb80851e8e00ac1ca900b0b25276e8138bf68d6740fc6124593810a0f5c7a3828500560e8c1d28449088e112c18f841118562c745ce8b5f1736301409186b315822aec56289d71a4e34e452d88ed1b4e191c33686710b2601cc02d89db12ae28a4643820106b605be0b785970d8d321e6158c5f0d821394065835b03ea422c636880520da319a2c9c647074a111c6028c2b0892112c1eb8593190d369e2e08c8518be080483e835a990f048c5cd8b5f173a2c7458d866d0ce201cc1578cb513b632522c9c53f00ba0e946158447180a0e8c09188ed13ae2e6c5af8b9d163a112422584410c360c7c1eb867100e6276c2a7835b0402164a4edc8ed101631b43f386f48a9f25d42a7898f001a03622c9c3a5072a317c2c986c7036e0c5c24f4593973a2c742c98dcb0f06268618b8866932b201463346b39856111c60281230b822e6c5af8b1b0892112c18f841107ae25647b488cb0c8e196c3e68c8518be3eb41008e490fb632d44aa896f192a263c4de86f5159e2b344eb89ef06b6036400680af0d651bd64768dd31006319c44787790dfe217c3aa87c505e20c5c12582a682471a4c61d402b888e033c0158da316ed00ae067812300551b1659d8b5309eb0eec4448ea48247104418f89d706ae032c22381230b8217c46d184e51dd1048e6d18bf68057186c4f88ac1159e13d44ac89d913a6276c35f86c51ae226544d0860d00562d1c37a402b805a00ac6d381228deb23b4223861b0dea374c4cccfe91331268622389a1088e321c476861b0dea374c6d1899991aa300228dc44908960c7c208869511d625fc64a894f196a266428d87d50de21e9a650c79f051d1bd6224844b12ea32544ce86f4990f2cec80b8b2e93432bac80b8af68deb256432d841111963da4224844b063e32d44b881fd056e1f6c15d83eb029e02dc006800f134a1bd439b873d04c113d656089590cb610444658f69159e27c4224844b063e348476190412182426c0fb896f07d626f41478b470f362ada067c0cf1736134e3058b82819f104418f84f51582275c1ab80cb1d8607dc0fa8b3d208234845628a5b157634e46938ac315121124225861b0d82182c269805b0cba033c0b7816907d62d1c4d086c70ad632824d0cd851a1e) (ReplayFast.packedGroup 6 0x1b044bd854f144a016c0b746c1862e23b440188f108822e7458e856b1ba6202c3638c6718da06dc37f8f6f092e0b1c3e246b381422f5c04280cf072e315409188b711e23014208831f0c8e196c32e86b31582275c6d346b38b82321462f8b9b16be2c6c45b88cb1f5a1f6c65a8b411ba6319c44786ff2011033e63d8b9b16be2c6c62a8bd7082222dc18f80cf18923f3c348851b12b22b0455d89d7140e34e46888357167a23b40fb80cb18be16542d589a50c5218ac25985730296252c5a040a1810a1acc5e783a501421b047cd40a1916e02844cc46c18b9a0e942e089da8d671acc1d28fc48d67021420888b70c221b045678acd13ae36146ae8d111a1e232c0fa87130ebe1f343598bc90d862f42359cc81010a1b045668d5d12b2192c35946c19f8e3204042899f0d221ace35980cf8b9a22dc067903f0b9a22dc06786c0933f17342088961116e0c7c47880cf133e192c4ac8ac113ae3614688835703ea032c7e4501195d21cb2735c76f0dee39aa326c64d20213f7e63686e518bd34be2f58c85098e34bc62f4085810a3f7c62b501986721c1c4415011828e18aa7fac62b0a8a18c2042c02b1fea0212804c8830bd60cec19c84d715313fd67ef901a9fb7202c7ed4fef835a190a7f4c17b017a03ba7efc93b00553d5e18f8f569fb708043b390189f37315463e8c229eaf103c7ad4e458c222fda6c0c611173522960fb83588bef0c7c2078e44813b18445e44085927631ca015c02b010a0f5c7a38bf317ce2f0c452809d159e2b3473b85f696eb104c46582b707cd2d062258449192917de2fb860d17c517de5d490171bd20f445ee8be3110e22a4192844717d608c41bc85f714561e1c3718be8813b00ac04283d71e8e2fcc4528be7013a3e0c6d18bdc95c71f6c56549c3864a40c2452c02b16a91b163c1872c8c3f2b0455d8a070c5618a40a583e30ae63f6c4d3410196ea006c00f801d14c102763498be280570214015809d0201047644d875f0eca15a4635410197b641dc5ed8ff5185e3ee44ac8ac113ae316418f841106ae2cf40658c63201231d40808bc10c1a30fa080c11d0b29027601583d7010a3d1c04e839502022f3c5e6851b088e2f147e3902717ad040604e802b010a0e5c1d283a3020236041eb8f470a36187c6244101813a0e8c1d283971b0202741d18397072a00ac18f83d7010a3d1c080861f0c9625645608da32022229445485b5110e269c60087870dc62ffa30fcbfb202e2eca080c09d072e0e941d180850056270c224844b063e0f5c7a38c491f9e2c6c5af8b9b12b22b0455d8a39140e34e44768c3b0b6a269c314862b0ae612cc0a58c9512fe04044a58a171fde180a2c9c6591ead0276015808507ae3d1c04e8bcf179a146c2238bc51f8e164a142c5af01a2269c31481d905090276015831f010a10441eb8f47013a31043628ae313a6350c6938d39158e0fa4478861f12b12b8e362899908220f5c7a38ec320822cf40fa81f7189e3e6c6208b8b16162d3c18f841107ae3d1c57189590f9a153432b89731faa30cc47885b5159e2b344d389ef0dc20fa4396814b0ee2253c3768c509333310418f841107ae3d1c62a8961189e32047cd89591682274c69389989f372aec69c8fd511e12d06208831f06ae032c76181f507ae2b8c4ac87cd0c8e2934687875f0bde21f43964a4d95562aa44f789999a720fa430f88f08d8b0f5c7a3844717fa368c050c41107ae31544b08c4f190202846a18ac7156a2b8c68787cd0ebe1d947cd8c508143104462a8961189e320476181f501422b046c28d0f0ebe1d94628856989ca387a050c4111d8607dc0fa831f06ae410462a8961189e3104224844b17162c2c5a783d715c625643e6854d0cae32d44bb8c95138a2a3434d8569014242fc82587dc8ad32aac5668d0f11da1d7c856872c814327bc526409d80560f5c0428f47014240fc28d8b0716962e1c3598c49013a274c6a18d39158e3f7c478409d8a362e1c5a58b07207e027418f841107ae3b0c82081f70ad22ecc7f488f1159e2b346ae89ef15c6256484083e907ce15342d589772136269c4e2807f194115a628d8569157634e46d48c308ad3420408ec8791bd102862238b410142350c56389590c9641ea050c09d16821124223844b063e10446908ec320820d5c59e81f7217a192c348895915822aec5628a071a72296c83180cd0c1a047436286c7014215ac64a8999129616ec2b4506381962cf46d190631dd221e42ca50bd888e41ee6d18bfa9683111c220809d063e10444cf864b12b22b0455d89d71b0a281c69c8ec306ae2cf40fa80cb1f92317c8638c050d2223b44018bbd0772165443e85ab10f222042e285c30c52269c5a085190f421f2c6364fc99a1e182c3af907b10fa36347e4507b8b2a30d24cfcc490d67182c618409d863e104404e851b160e2d2c5c38c210cb2256455d8d271a720f9c47788f10af20b9c34b90bc8a37192c34889591af223c204ec447190202746108bf70c96256456089d7167a1aca04ec44908960c7c208865912b22b0455d8ac513ae281c69c8a5b1a423b0c5d2904106ae2cf40fb80d101aa146c34885af11da18a44d385730f4212cc04e85418a4a287c02f8b270025027602b85410d8e181404e899f168e25ea28dc0d501a219644ac8abb1a4e2b0c544844716962e1c5fd851b1112)) (q (ReplayFast.packedGroup 6 0x27541ac80cd11be19a45ca8c20815324e45808b8115fe2d0c5bf83a50896110445b80a91c2e30a461088e30d363bd418b849d0da6219c3af876f1136077c6134099874a02644b08b9121be255e34c8c3c81331a341d2844708820c7c205840f081a255c4bc809904021d9c44d8aab156229944ea8d7106b22dc44528b09128a03346fd90d5172b1a6c5a0901f014e262e38c854b0e35026620588a5174231844c58b08810f021c5738099173e359c5bf4a419556226a043c3a5088222dc015808712c229046168b81160230943f990111272238c77a8317093a1b4c431886710061d7c68a4a41888e110401583d714822e446038945172a2efc0e783b9093e0b3421f867b01d21b7c36c8e5d0276168408486ba972b0e944b08c611742262e08a898a972324e40528b2180c6359a520c447088229044528b09980e2efc4a28d1c94830e944b0860f1481262e02883dc8c330c5c43143dd8b52347a043c3a5088e110418f840b081e10341ee83db12ae25e430c8d8511361d943b380871e8a2a5a043c9571316186c5848b910cf219ec0438b2118d231846e58fe29723435c86d4b09916e200c4768acd161231ec5c8851d203d2c265848c69102e31ba584c67916112e4628f8c7a948330f449c86791bee238a4c5d0d521ae437a4bcc3a5163e2bfc69089390cf2350c4718ab50fe6226c3b38b0e92af2d8c5a188a592724202409c49d10aa1b7a30cc8b7159e23b452383dd081a103c20583a50892111c22584410d7a25e454b881311361d943b38ca12076407c4ab8ff5148216d430c48138882111c2058979152e22dc56788ed148e0f74206840f074a0c7c55589d510262e445a0901f13163fd42de85bb01b222944a54b91874a202c2b986310c5a16ac2da86471722080483e8358972330f4584c93911c61fcc5c848138882111c2058979152e2b3c5ca8812952f30b45d78bf712723472409c40d0892112c2078aab14ca22dc56788ed08160e9486a88131fb64222409c957152e2aac53288ed10262c243b2905d21bd2e5645b88ed1006111c220880f1016102c18f8b95185a24e471e4b95955627541d290d5172a080486c835892f322dc56788ed10062a1c52383db07ba1034207840b074a1124223844b12f2226c307875f0eca1d9c82f8fef2076407c4ab8ff5152e21bc804503b9006202c2b9904f17293fbe6168c27184a24e481d4b95a1b624e45ca8fef1721417e60f8ca1a1aa42224bcc8b7159e23b45438a4707b60f74206840f0892112c18f8aab155227548708ca11682407c4ab8a971fea21bc2de85bb129607dc4bc90472013204c28e87af0a9a18b2650c8b7159e23b44018a4707ba102c407880b0ae618c431685ab0c8e328406585ef185a309c61489390fc61bfc82f4ca1874a0c7c1ac8201201230b46138c2919423092804d0db074a24e480450e18816183c60f90e121b3032c86c50e1983e435455589d508160e9418f83590402422686f893911c642243f98c42a1bf312c08e8c60a1bb08e41838260a1b731a47f78c60961324e40318b08a1b3435472e8c4b21af24e446e50d58cf2199462550d38bb60d5a673cce706ad43460eb82b3051d07660ec8206a19f03444a750cd9b4a2fea865cda517ed431e45b89f1159e431a864c1db04c1431e1f3879b11dd430e55d8a070c5143064fa8ac6a17f1b944d3509b839e1b6272ec5c10cca17ba4c2c9850d452c265848e5d188d2c267f888dd0cd22c22030c94301521fa403088d89fe33fc433f909aa17b331c4d150b7807600fc5a98d6b840209923fec7fd1ad542b65b88201171d3ade5d78d1d839e0ee424d40a99a3a1be43f4803700721cc2031c0631d6d029601a8039160219e42fa4063814a02a403186dea1373fc483984371de9420633c88dca0f725ec83bc9650099418e4b389c9207f013416ec26904ca0b7418350318c6218a40a581470c9e32aa80dc31f081e42da68ecd1d202310e455c4e3d874a2ebc71e8bf7039e30941dc89610816126a804c679172a3fbc5c88961081623725c8cc5d16222e447f54fef89ca321437b87731c3e410c43c81e10ea938f66148ca1184d04763328e3c805700ac4a0811c9f9319747e2c41511993ee615f88ca9f3708c47e94f058dde08ac3a24ca18dfe1fa43b990110f8904765aa802b00b632845ed811d128231d271ec5c1190916fe52d86c6823b104462c83a512c218446318c2f0b7e256456089d71b0a34440fa811c8b7f31641d28611185e3ee42e085be9943016c0158c77126632826d3c6f1129d328602d901c820702b40814c8785be099a63dca85144618c443787b0965707746504a258aa6190a4edcdb312b1267e1d18e3c933336cc1ab46c18b823f52359c8890782379230fc02d005e0d6a279c88711123002257c4af09e5153e4438b2a82df28ac2d58e8a81433e44321405b8056250402d40859fde18f202dc0a118f602840428b9b16be2c6c62a88b7063e048c02d8c491f9e146c4ac844b08922aec5038d39187623b42da89a50c52187c37087a118be31b42728783019f1f84395405b814202145eb805b159a35744ac864708222b3c4eb831f1b4d016e30d80a117ae02140678c550746048c2e6839517362d7c20888b7063e23c4476844b08921acc4ac8ac115762b144eb8d2714b6369c33686711e0a0abc643820106b6) (ReplayFast.packedGroup 6 0x8c41e78bda913f2224604831d113e21dc1ca835903ea1cbc63183cf04022f6a7fac403058e10227f7c0cb01aa17c46174fed85c6076c1464fdb9d3e101c17c8f6a9f5b08643964fa394ce275c7a2c7191dd721c41aa43b5876a0ecc5ac4eb788d6100275ac543099d1fc63f888bd182138f685e87169c2f22c46fbc7f11821370e5c6801d00362a6a691ca23145618ac31784b30f3a1a6c2a38d229ae71ba419089a69ab71bfc75a4d2f882e1f6c4654d1d8dd20c845154d07808232d45ca4c7b878a35925cac575033e3252590c37305d20dd2563c0cd06460d5a55cc5ef0be2062c6b948e39f86341a37ac04f0a250f9643f8fa287bb1d9c44d4285803a007c022408780560f5c04388bf050a2514208844708820f7437a896107ca301237ac3dd00560f5c04388bf050a2514208844708822ffc1f2c3e5157234ba1f2c3dd010e00ac37a8b9487bb00ac1eb8087117e0a144a2844708820f941ee8c0515722ef21eec3e5010e0a141ee802b07ae22fc4a288b70b521e0c5908abb1a72181c5d881cf0dbe1b740c5868d087e23b43fb902887bb0e941f28087050a111c22083dc9027073c0a043dd80560f5c45f894500c6104418f85a916422b044eb8d1106ae07d406583dd17ee2ebc1dc81cf093e1b7c30fc2cd031610fa1eec78307ba139401985f50e6619ec6e543e58056021c4a2806308220c7c08a80510c3e267c6a18ac707c9187e015861f128a018c08a805107ba30aa30fc02b128a018c08a805107ba3d121f2c411116e31ec015428587ca021c2088447088200ac14286f51026258430f4813928a238a37ac411088e22dc18f83d70c2a267c58d8b5f1736301462f89d31a86251469c8ac70b5225644658fad0c8e197c33087cd0fb61b5480f868d0de90a161f28447088200ac6ad82850c3f251468e4285874a021c2088449088e112c22088b7063e00ac5908ac11576275c5038d390c3e34441ab90d30ba2269c37081f5128a018c3c185a90e5a3bac4098dcb030a19ac24d86dd0d1a23b46e183b916762ddc1428bfa9b872cbc5b5828517652c86015894500c616a420888b712b2232c32387cd0dbe073c0288b209ab70f940438411116e0c7c01581150c2a267c5ce8d4300a22b1c63dc9591196191c63d4d2f977a2edc4b0c3a512c1349640b87549a3f07d468843e5805625140438411088e11041f28b9511c6347c4b08d1c972b00ac4a28063010e10442238441022a0e8c0288d2f172a34943238ac112b134be6158961184934961d189d7167a317c650c60f18692e562d483a3128a018c20888b71a021b5436f868d039a071c5ca89d913a6350c6638d39158e2ad447688cb10061f3442e88630ebe1de418b8d0f18ce01cc6978f250b863e625cac68d1a020e8c08a8411116e0c7c59e83571dd2032c72e85f50bde135c43e85ab0b8a1aec79d8a510b1e161c5578fa918b640bc62e43e580562514223844107ca2e546504d1d980a34745de4d1f872a0e9424d81cf1779340601a80390be9328675b8bf6972b1e0c2d4894500c60f740198051172a073c43386df062e19ec33b807287cb00ac4a28063022a01441f283dd16010f96015894500c60454028808707ca350c56389590c8e22dc20888cb18f71f345904ba18b421b52590c94500c616a43c185150dbe219c42e8b210b1a071c1888317003a08721f2c02b128a018c08a80510746021c208831f1a22187c1ab81f503ee03341f24b95928a018c6e5867b10250f964a280630896110445b85a90f060f7428a8b7f16862c843e687e11b96204c1f288cb185219ac0e6864715822aec61086dd134e281c69c868d0de218a4476857320d52c86843886710ba1cb4188858d0df220da1f2cb4316fe25140318441116e1f343f08dcb1026232c614866b039a2aec61086dd1a7216ec346894b11da202c5a04087888e00ac04383e51b4a301a1f2c3e5088e0294865893f16412e461ac8d3d20410f9649f88d500c6111c45b831f1b462be459d8af716ee300470e8ff1219a300c2d786eb100a40bc4d289a70d361a644e98a47150e2d0485d9041174a32d4327851d211e0f9431745d789ce33ba043c447088222dc18f802b010e175c58e8b9d18e624e45c8840b1a7e19f42d387f90daa1b7c3468491039e218c5de88031ab6267a5c8cc05127234745de80d507462e7458e8e1d1fe2312463685af0152317c1008fec935f26946e145d7888e11041eb85d70c2a26bc6038bbf128a2ae60e783b9093e0b3421f818b1c0526be1d2840b0c2a258422389af1272018c5888bb7086e2ae40e78ef51613169c36f49af9272018c30a8447135e19f455ccd3f006600d457c8aed152f073c1dc8140935f24e43f988d8929b124436f45d7874a111c22085d712c2185458489390152238e5ff8d1d176d175e22384410bae18545844813928a204c6e545d7916e111c224840d0bae238a409c1cd1025175e1d2831f0e1608043b3889b15562ac45548a6513aa35c46908359216e03442eb894d145626bc4e486e90dc643724bccc430d3230d2471c607186a02a649c8d24813316bc3154087810e2c745ce8c731ace30aa043c02b074a021c3468099185a2e045808d011b6e02a44b08ab91849077e2d386d4815330b449c8aff16862dfc1d2844708820c7c205840f081a2a5c0548c2504021d9c44d8aab14ca))) (q (q (ReplayFast.packedGroup 6 0x1d9c6878aab13aa0d5420c835907ae265c75f8d231d8b02bc0a64d23915624541cd8d0f155635746978029063a27541aa841915ce23243ec8973131a2aa469c8ab114ea006400b80150f9e29fc87787cd08160d646538975007200d47628b0d0c222a8c06c80b1015a28ac69183730dc2290c22087c30b82100c31c85ec9d8b434c5738039006a006400b8029002a2a8c06c80b11a46290c3328afc9d7f0e6c100831d0ece343c55589d521ce0d6205cc31d15c200a45158d1d0dce252407b80cd017103e622780f906e52ca600c8017002a1e4485d83cd1652297a019c03900664382594c0390066185c8714b01807200d43378afd8b8217ca578c691116a23c431584410286100a08cc41d12aa27e2030caf900d22bf408c8061002a005c00c8a9f15e22bb454c90d3002e005400c90ff14c20e6c5928447064a00d40198aa3014a2c3448c805b079a43945928b0d123222dc73b8acf1f061b0476e4af18032005c00a8a99153e2bc430b90fc95e3005400b80190c2a2a62030c015002e006408c8a9f00d22c9457c806115932c34564860d004d2b265768035006600541e88141032b04f40e1811280c32bf445b8447064a065400b8015003243fc5308ebf0bf6297c0308a2b13c24222030c017002a006449b8ac914fe018458886e321492b2637286eb162240e458a45fb87a2204a0cac0a50032005c00a90de82332bf40348af915e2046457a819521f62c720cacaf900d2046457a8b25032a0e541d0881315d9065648a8975007200d400c8017002a00dc0ca8aa911361d7c1b485fb078621f4525872f0ece2c422fdc975006a006400b8015006e0da476e83c521b62c020cac8b7088e0c9400c8017002a34e46538f8306e617ec0134119964a22dc223832515ce2b8400c8017005200542088ebf1d8a2a6448a811906ae274c4eb8d39194e349c5608cf71f0615e41b98f6307d22dd44ac88cb033a25ec2a6816d12dd046620888b7088e0c945738ae121ce25645648ac1157639dc69c8d2706e63e0c2bc83e9015a04640ca85fb1651439e00c8017002a191c2ed8d0115453b164a18b25088e402c00c8017002a0f3c1e88a5f0f1a3b12844d0e706e53b1600c8017002a292c4a18ebf06860c9401c88a1160a21dc07d904306e62c444f089d51679204e01a803310253afe01a8033072a0e644098aec95e301a45928afd116e2be42238019002e0054586891715e2298428d8a431d8a3afc4ac4ec58032005c00a86591d8a17045514ebf957634e46d4802695e325d401a8019002e005401b90fb06d22a641e280978c2e297a034caf912ea01a401a8019002e005401b9089221a443c54f90ed088223fc22d846308ca2414153809715e22bd45aec36908ee0daa578c0150032005c3578a43160a16d43558b5d0b0e162c57e88b1064a1a345788411222a29fc7d287c70dc21f344d38ebea22b0c945738ae1005236f473b89a706e21b8437582270eba2c52888c4a70a4543b64978015002e006484491111532242c43c90eca2270c4424e5111910a24ac485510fa112443400a89250032005c8888a9921da21e48875111960a2494442890b08c6119404b86ab161a18346f48aeca21f242c2318465012e1aac5b0510da11224bc00b80150032364c8838885153243b68768b049b2721e44844af1872a0e6c1cb8b1d15e222146c95107925e2422881c95513f2106a844c019002e00540139089220e440a885ce1f1629440e00b8019002a440c87451098d6218f2883d0890032005c00a91031532119449886ad121a21e4876c039006a006400b80150c0e43b2882c6ad1219440e2328019002e0054442892b121a1ab40d881a7161a2c14881860d14bd440e01a803307a204da87dc975006a00dc87d5101884a100287fc975006a00dc21a836aa1fb029458650fb878e0da287cc41f08013d7e45b844b1ebd43de1fa82a6a1eb090c1868302a1e7090422e8388a1e311347b188eea1df2b9c00c801700520054401881711de23b452e844d1a0e1d846d850ed8be22a8a875c2a30f893b1600c8017002a191c32c8ec5154543a65b08a98a1cf03ec01345df8bbe0d62840c5b50c5125d600c8017002a22048408974a1cb0dcc07a813ca17700cc01b90baa1c72c34870c5a90a2d437e2d680269cc71d9c1008e63113543760d981ad0809436e30a8a5ea103006400b80152102436654c8a4f8c0e009a4bacedd15451a8e4ba8a4f0c0e1a8a86acb0121a7181c58250cd8c1e297a844c8272111432e3a987591046093a85ec6e70dd225225c8c201172142ee18c8280a10321ec6c7893f160a220476e9081161942264128096a1031814580507d899a41ee2658caaa0d7269455d4e3f8b0e190a3f6c2031c7d1fae3f687eb00e5417e11886ed06ea03f44a7505d81d60d9a827c06f00da200281dc78d0a2d12fe25f857f05b540a627684ef192d10f621d843d00e5379e46d88d90e5a062c6f3501193ce21d2665c1590c85227e6658c63113e30fc2728c2f07a240263048bc09997227c2638889110e30fc1ca83cf19953fbe25b82da999731ac371870b18120c745d18b6717b608c410087632042298c5368a6f194e26ec665874506ea09942778f6301fe03ec83d489f87a2227a66accd513c1227e43c8bc11fde30fc4448c0901f60c744438c6b072a227c4e98ca706ea) (ReplayFast.packedGroup 6 0x23ba5c2c6591d75018e0318b84a2df087c1b2516d8dc61d128b5c7cf0dca392438c840b03ea0d928b4c1e1043d459e140827f1cdb0784111406380c639b28b2c1611c69458e33088cca2c31de440f8f169c1f2234707515f8ee2228a8aec3b71d11336e2e48cdaa2b7084c1b551598a6e18f2646c7751919455e69c8ca711e221b465f515589820b6a139c39304e60e328a9c161080d45463e78718973b21fc43b83b707192e365ce8b8d1709453e5138596a29b12ec274514b82c2190a8a4c397157d451e18f83a3157d45163c88516a28728ac4f08cbe9fcb16d47f28936a283050409f80bb02251d6e43b875aa27f223c441513d81d617ba89dc71b10e20d6289cc5151fde145a5c6c60b171a018e4a28062a26f115489a817b193944d61d78366a2670c6442f443988721fba846c88b21192d164398b44a2632fd460e8e97182d2c461c78b11071944be15287c8a24f0da41b28187224d44b619883652257109c2148072a2530ccc37e836906ca1cb439781870ac2449e16a8072a24b0cf419f8aa0a2472444890c8770f89447e43d84030812062c1638072a23b158c0c58072a0c316ec830511b8662417288cc17902c9443e887867f1dea36dc88bc42d11b544563188629032e05b47ee510f91ba23642178db6a21b299c4eb8eeb0e35442e3bd82430ea927f6208841708a227f44b750ff88ca24327fcc8b91ff12de65bc801d0036007c55050fd927643ee18c8866a1ef16a44a286dea1df00c4017871ea1db2bac5b58976951f017c54787dca1cf1c3c7754e3f8b8238fc71a50e581863cea5b6cb6d003a007c00d8a5ea1c7220443c838b071e06bc08644bf8a2e12fc28950e19dde0dc41b9823101f62ee2777cc371f363032471c8bd145502fe1b480bf1ddd005600a88e2887b005421e4285802a0a123fec0150ff91fae00a87eaa0e700548394feb802a3faa6f3c0151bcd2ae600a8ab89e0300547805093802a424a7d9c0151f653eae00a8faa9f9700547e5408d802a02327bbc0151eed3ea600a8fa89673005459c408b802a022a022c0150089023e00a808e808f00540234049802a01225a6c0151699329600a8ca49def005477b4dcb802a372a77ac0151de93c3e00a8f0e9edf00547b74eef802a3bba719c0151c65388e00a8e229b6f00546db4d67802a359a69fc0151a7d387600a8e1c9993005466448f5802a23d2681c0151a0501ce00a80729987005466147ef802a1fba667c015199d437e0c5817f0809436e45a869911d943662a98538a1ab0b1c87b50d382fa058a85dc679217324e446c50a5858a0a9a7f8c18109393be60c281d0963b05fc0b24b0587360c7477c889a95db1bfc445875c806b005401a48139246236215dc6ff102e1d5a019c6e3006600a43c982ba8053342c56580288577411c64a8261057632d23c9c22f05c21d1201ac93d1fe100ce0ff802983f232aa00cc1fb06420d6200bc3bf0f25005600c8017002a00a486c80330053005400b801915462c1401a80290032005c00a89451b462a643078aed0772204a4edc9db1a2100d600c8017002a2d8401a8b1ca1331bfc41690eaa11b20a4485508983520592836c83d0db540e62d4850ea0170c7c55f50038d3a23c27fbc41901a60d7276ec69f1ba5340624d8859092d2ca64028d58964b168442e4937916a1a6447840358052368c49b8034964318f42c787c2832706440c988f0962b2444420890c96230bf41284b0d8772073c24b4b01864628aa57ac92f15e92be60cf8a0095eb11844854ae7865216cc5154ae18d562422564c8ad15392ad632888af1199290e49f88d493ef15d43a1497590ea08c47fb4929854611b420445fb9252400a052c6470db101ae0fe90b880cf23c42bc89848053006400b801500522c740338a9f00d602942fd8a5f0c12009a035c015002e00640148ac91639019e00b8015003200a458e88bf12ea2a8c4fb8034807323342058af0806b019c01c803500d617c468085c10d0d27de01c8035128617c443c8d8e92eb00a458e80338032005400b806914be184c586878d006502b643b88a080d30f44030c941201500de4cc88ca805301844ba8035006e00a457a841f06d5017641182f70ea900a60308af900d22c9400c8017002a2ca45258029162201740568a9e914b102c32388cc8173202c4bd40ad807200dc056906d162902b61cd80ad1a1e2ac453a80390032005c00a80370462393c53f86f9211902b601c80370ebe1d94885405d8032005c00a8a4b0052109449d909911b500a61eb8019002e005405c8a9f084a02b401489f704021d9c1cd831d11362aac5588a6513aa35c41ac835502e6107402e82b9058209a473190850dce282c4b2804d01aa133a014c39b114a00a44348ab51cc5229600a801700322a7c056c919161a229486a4029802a005c00c8a9f04021d9c1cd831d15ce2b84014889b15562aa44ea8a231a72329c1ac819d156a398c43786e90dce252405780d1015a2a8c0528b2116022c344bd8a430d2223b4691c5730c612ad600a801700322a7c3e6893b11b502e6100876707360c741eb8ae7005222ac48a8d0f15562aa455a8a651aba275469c8ca71a5e0d641aa84191d7e25bc4b98997141e067469180d5019a053405c886f0e3612a4267419d889e0dcc0ce88f09d7f1f6484285491191348e1cd8201063a)) (q (ReplayFast.packedGroup 6 0xe540f08d64a2370e541d08bb1083e446a934c9151ace30f271dc8ef0af238ea933c81b103a006a932d2650e0a1c1c52552658f861f2417d881b201d34ce30d8d7f1a65498e06f85eea4c349845e8876518b549863b0876717a510e6630876717b1018e0318438a23b018c88e511f80c6447a893c063224d44b6031912ca21f018c887512980c644a201ac063006900560318014887b018c21e47fd80c61ff23f5c0630fd541ce03190729fd7018c7f54de780c6379a55cc06315713c060318f009e07018c7814fb380c63eca7d5c0631f553f2e0318fca9f53018c7d4401d80c6007200dc0630035007e031801e9def018c77b4dcb80c6372a765c0631d953bd60318ef49e1f018c7874f6f80c63dba763c0631d8d38ce0318e329c47018c7114db780c636da6b3c0631acd34fe0318d3e9c3b018c70e4cc980c6332267cc06319f123d603188f49a07018c681405180c60142651c063194501ce03180729987018c66147ef80c61fba667c063199d497e1609102963b101c20081ab163932a63b282311952226a92ec35506b21c6c0b9854b12e5496e3b082031a160b041aa52598ef2208427d8756a4af018c849801b003e00740248756a4ab1b8c3b08716a4a7018c338866d00e549461d99242a2a31b948a8524f85a2088a848c063003e424276ac0630d5e1ac476a524d8d1a1a3c769890ca497242c8d88392a493018c10c8fad0e5e1584893524797fa08c4628524590ee21e4912512b80c644aa921c063002a4172920c2d505a60db2784c0e7078a3c2291fc6591d7948f603187ef0f8941b641d906ca36f245c5c2500f80c6007c8074f7380c6223c1c78759236e1d52767c1b31ee5365e767902085730e5c11887630dc6080438d8a6314da29bc65389bb1a8645b43a3837106ea1e4c130835506b215dc0cd82b902e625ec6cb4f1d90f621fc3ac8f1d05fe093a91dc0630cee19ec03952399cea45b291bc66d0c8548d691985c90b8e2a7c4558a92a46748c463b88af189948c645588b5189548be3e487c305f60a9a522c063003a006c00f8a44a4571f0c91587c6920721dc48187c2a45b018c40c8fa90f8e242c915c70724530be4153522780c61fcc7888de6a44b018c2728c850e561cbc72a856305a601ca911c72b0e66145c37e804f043948862c284bd0a71487e012853305514876031852f00e619ac0a9863ea39706a48e5521b8db2214436b52198ca23aea90bc60717c148560bc86daa42748345d45211862a09fa907c7910a2948363078be2a41720145f651b38f2246ca904c3a117b9481e4a29132840b08c41198204a40b073c36e5203937a25ba762c62f0c5206647625201a3fa2f828ffc317094147f63038be2a3f7018c42f885d062e169c77a8d3f11bd47e65668c98a3ef111c1928378a3eb071c36c4e9b91563a6a8f9c02b17bd47c603186cf039a3dbc43151ef816a05328f6c2830f5147ae11f827ca3d309343aa51e7888e47965158acd11e53a664568e991d79478e2c58d9ca3c30b4420051df8d4223c40cd8602a3bb34e450388f111da18a417685731c75476e3048ba89f171b947c551d980c61e342d480610daa0f441e780512076145425b84fea3af2f7c1928bdca3ab155429d51d38b5a474683588c8a39f304c1008bc69dd33ba45e251cd80da1a2a8e5c0c102c50a16031801b050947262c98c230ca23102282c5050a0e15928e3c9e30c8a18f40bf855f0d1547162638e86a38711c48df51c1905e24228dfc8311215335666a8cbea37b018c00e801f00362a7a8ddc2db2373144c28a855909d146de0d78ca2a36b013c14051b3809e09fa8d8c2ff212546be3098bb0a127018c84951938f9e206461c5031917a40c2043c343010d146e48b851a80b70d0c02d4f8d8f2a3e323f6c7d30fd91d6e031817b00e51d5e3ad8756a06316bc81849fd883227f2043c259010d293645b8a4ca05301048144b7591622dd228dc8b10a35016e472805aa05f22cc8175047807e411a731c3a51cc5415658990549f9322c47e445d78fea175a326c8bd0c992b2e3b18acaa09722e48254fa58b1e3e9272bc6eb1cad44be458919295c71d8c571510b9046442a5cac04117293ebe3818fae9f0722dc7c14f07916e3c1a879c707225d2bb64148aeca1ab0edc8794eb5894e3ad275bc3371d6d227e442889e96570adc59550a185ee42820f7c1ef21a942960f190a4a35b144c2bf85169c0f018c00e801b003e29725a6ce07169946ae27d8fa0969b018c00d801f003a2d326cec0631b39424e00e9092878322241e08ea4a353109446e51a7864a0dd28d2c3af08c20e2a8d1c4471fa5468619e8882a33f223419b846b0715467648b8eba8e771cec55b519b9162104401b519981aa0e641ab51978d2a374a8cac0eb07920da28c9c411119546464458882a31f0af415c8260a31b1dbc3aa518b83d6093a8c4c771110e229a6f4c941206524ae442892b1bd1461e0f1821e885710ac4705185854a1f12700ccc71c01460e11e838a81e700840795181879203ac7b24f4594ca27547a2517f903224bc22d890aa2fb135c2f5517b863a0dd28bcc77b04fd45de445881f13713de62128f78a2eb25ec5c6c81119ee0ba48b6406380c62e328b9ca650e2d3de649d88de9b2b0c747bc4b819bd2365407740a3804603ba031c0631702019405151719d3a) (ReplayFast.packedGroup 6 0x3ac6454fbba20a0e546b38c3d0a0a30342e285c3004e1704618888110f221f44b18c330c9634cc798895908162f8c7dd905d06ca11841058fc0a20b359c61e85c11862141460688bd0b8a170c01388790b5621f44978df512c630cc3258d331e62256420587cd17c63eec231846108ca2fe400e8325113620945558d93144628ac34685870c521f0c3ce8c389f771f34497890d1216163c4139193003a30d40d38213093a21143964963925e21e44b18827104a007423291049e5b01442874ecb9b0a226a6fac87910fa1d7c9378d8d1bea30da764c82500390a86150801c9d2719e4409496390f2364c48581b30d56118c00e48579102083c21d836a8bc720d448545058a0a49a461f89130b8a170c01388790bc63b2c61e45e392263b8448d8c3308b6242c48688250d5a0072282c5c118622e0c5a38b0310fa14145558aa91aba288c69c8963186a3b2461f88b50bc6102c42b844107e223bc2bc88f11ace200c34e8c3d119623343e6854d0cae1f1461c87d7101a32da42bc5051556288c5548d3912c630d47648c3f0bc6102c2e08c31116a2ac453a8d5d0b8a170c0138b831606220443e885702ce10bc0be8c3d0812232c46682a503c61f342a68c390e5a421c3eb875f0f0a30dc65a8bcb100a393c72b8b2911da08bc5ca48578a0a2aac4ea8a23155234e44b18c351d9230fc2f1840b0b8230c445a8d5d223617142e18027110221e479684091ace05947dd8c3d0352068446686470c9630cc42b81f503c2084c1c98be31d262fe242bc87d1a061b5c42b86d89e5b21f48ba45e3987e17142e180270b82220443c887d0bc63cb4200917583c60a647d94f2d986222d422088ef10063cb420381ab02c9178e2e08c31187e22d42e285c3004e220443c887d00da178c22088ef11e2200c34686c124763cb420381ab02f2486c844c45700393cb615281e918722ca48ba45e38b8230c445a85c50b86009c440887910fa10042018f37053e0a940f1817f02a205e461c801d0bc630f47968c332436163c84445e38fe6178a90dc5a10dad4226346858b11da1d744028c369e5b22042d5864b15e13b264b18c350a0a2aac51185c50b86009c2e08c31110221e42d590891e5a49ac039845b0802100c14f82a5028605fc0a88c391372007445c8c3d104a244434686ab1d9218aa8bad18d186d3cb622d840b12c630d48448505156229d45558d5d0b8a170c01385c11862220443c887d1e5a10bc0c5817d030630f420488af119623340f187cd0c961cb4619892d1216210c36f4f2d804e372c039917504220b1c61c872d210e07cc204875f186e089c7dd86eb1e5a1d12844c5c50b86009c2e0888110f221f403780710bae3ecc61b81f503c2078c109926f24362f8c2058b0517f211ac1c99089081149ae036829924371004203846f02c945d615287c521e620bc29c511988461084039510f8ee62d322f1c87d0e62139c2f188e1221710bc58ec42d00e51ff646e88d9085e1ff2570c51d196d258e5708c3f0b8230c445a89630a0a2aa469c8ab114ea2aac5428d5d17062d1c58185c5110221f46b38c3d1e7e102c58e8407080206ac2208165223223bc2bc88f102ce200c34686c10d3a442c61c86e50f9e3af440686550c3a25ec3d782b512dd442e43e921b0f893cfe45a8b83168e2c0c72488cb119a30e43e687db0fb2195c3e2896f1006205c47788ed186e067c34d876122e92b865708c3d12423b2e4dc8e331cbf10b477b4ae192c614145558d5d0b8a170c01385c1186222bc4408ae1104a209c8c9801d119611bc79f4ae19862220443c887d15c230e43e287e519fe1f3429c85871e62364c4968c3295c339243e7840b1e62101c2008c33035611b44968ae10039258e2828aab150a35742e285c3004e1704618887905060a7c1528c3911721b944b18c3f1cbe30f43e78f310f5230cc401892d1216242423786ab0039397e4b18c3f0b8a170c01382991dee26e649091a892c714145548d3915562a144b1887d100617142e1802703d221e41528c39100a26e461b496391ca17142e18027054a30e437285c1186222e414187a911da1f3c3608c3d0a7b24e48874505a236224c2e285c3004e1704618888110f216ac43e926b0ebe49bc61b8e5f17f236343aa87591d9616349398c3507ba2f2c885881f102e007461f8c390a7a22d4372927503e60a0c14c850508063b3c0a881a100e613842d28517009e49c45ac45059006102c4b18c3d085e36dc77b88d900e6141442384e10a2d258e3728e490f9e258a93ac1f503c6082c2008be308160c744d289d306a949ce935875f24de30dc43e8d8d0b863b2c2e28027110213947f1872f03c61004204817d1b9536369378c370ebe17142e1802710fa078411f8bcb0ece3632765d26b24de30dc3af887910fa1d543ac8459194536366c68c349cbf49ac9378c370ebe17142e1802710f221f41258e5f0eaa3b2c935875f0b8a170c013926f186e397c43e824b10f21d542c688930b822204557927303c61004204817d211149ce440887d03e63ec414c82850362068c0848b590b5249c691d86d6a4df1d7c2e285c3004e21f43b28761179630d41068d8ca4d7226c88dd26b17f20e6c88d8be2a4d70e542e285c3004e220443c926b17c60e945e5823d24d949ae1ca85c50b86009c440887924d649b622a838aa4d7))))) (q (q (q (ReplayFast.packedGroup 6 0x24b436a52eb8f1a1e0c9755311a5b230ba975d30d004a278c274855925d6210436a8c80a61f30f43058c56a60f4c1c63b530d8d4a3202985c91718a94c266368f8d18bd4c1e62c8c7517b6318c7c98bf31236398a15ccc6116c62e7c6348bd9180e2fc418e82b8a60b31dc61e869318ad4bd697a8c34a60731443498c36a60322cc6c64ed19da231743758c5aa5ff22ac4568c708e9b0cf444186430e9a0ff40f952fd98761a4c62a52fb9906317a97cc8f11b8e1c5a97bc23d03e54bd63498c4ea5e7196462751afa35e4bcc5d7860d18454bce30292f18c122ed28d7cc33235e307a977c64107e62382976c31d195120ce4458832a5d718f42e084e90ab2140c2c852e98cca4b9e4a28dfaa5cb01cc2978fa8a5c706bc0d48408a5c306a40608112a5bf31a43288c44a5bb01bc038843ea5b725149024d358ec245b469a889aa5b3184462c52d78c0e30fa8acc5c722b14b56221844519294b4e11788090e894a8e00e92a29613251458452d18ab2157c36f517988ba127a678c31922f110ee21d8cf0a59f170471f8aad0c8549e693c836aa59b206c40e8284a59701cc8c9926aa3d7082c8f552c99756183c5fc52c7865a2692962c87f06d14b0e10a836ca5831bdc3ba8754a02b051c80a510f8dee443a95fc6f70ee6489295ec1ad066e102476782c705514aee208912f21820fa295cc96f132e053295bc3b90711338e4138ce2a56b17c472a80ee99371dfc27c8c9aa5630ef495852b3861a09da958c47302120e22957c5370f85323637b8c8ca55b115420152ab9f6a1272954cd3f11bd4a9e7b9915ca54b0bcc43150d78a3218a239ec8d90e7a435a951c01b003e2a4a950c58f03660c0400e529f88be367419783af08ba0a141c7529d9042208c142529b935a25ca93fc81f24fd4a6629b922ea52f0cbc1d88e88a52b007c00d801d004d4a4e19783b124d14a46496890ea51f014428a528d80e64a2e27385eaa5131c0c3808044a50f357479852858eaa09345a65283a47617ba940c21306d149fe497890ea4fb11ac488521d8d52487293dc3cd039e04ea0f5c1eb03ca09ea93cc33506662a4a93bc7c70f8607c415340b9901a02e293ac3b91af549ce232890aa4e3246402d526f9dc2242c4128284a4d7039c1b35269848a223c1c7521b8c0e30d2906c85910960b5a8c9c433086201ca7ddcfbb0c7d44162e08e351f7718f40ac852f00e53cfe58c90a09de722ec45c8c0e9d6738cc39e8eb29d931e346ab4eb391b62364340843c85570b1c1554e27878e34226fac20d0e5d36364028eb31c9d353e33d8f6e9917082c1b2473d8ff210f2282c2130e6100562e08c310a0a30346b38c3d1bea30fc9348d8d002a322c7648bf908823bcc8828fbb17c500566c68aa91a722ac453a8aab1aba37d461f92691ace30f42828c0d112617142e180270b8230c4440887d0e7a07a40f08015088e2fe411e8bcb010e2f8c1d783651f86102c2188f3f1f6630d200ac5c50b86009c2e08c310a0a30346b38c3d1bea30fc9348d8d155234e439e81e1044e329c45e88811a9e23c48828fd318661a345f18bf9128a0ebc1b28369002a17940ef473d9b1a2aa46538d39155637d461f92690b8230c42828c0d117a2e0c5a3888110f216ac43e8e2710063bcc5fc8325088e06741b88f6314561cf461b8e3b0eaa1b943b78c349de736345548d391bea30fc9348d67187a17046188505181a22f444985c50b86009c44088791de6110422e845f1a9e23c400e8c330d1a16844a2910517c60ebc90290e2a20b2aac6ae8411063e29344ac4ef39556357461f838b1c560ebc5e58be308220c7c4ac80871499389e61f889311de32642208bf9071638ac1d78bcb010e2f8a6c6cdf5187e49a46b38c3d0b8230c42828c0d117a17142e1802710f221f47798d0f0ebe49bc6c68c370eaa389c4018821003a441455d8d3911da1a34360894522eb16a488dc1c70db944166fa8c3f1ace30f47798d0f22362fe443c85c50b86009c3af926f186e389c43e8d8d0eaa208400e92691102441461a83dd1796117c7155105a4de30dc43e875f0b8637d461f92691ace30f42828c0d0b8a4414013511ba4de30dc43e8d8d10f21d7c3aa88171872170c4018df5187e49a46b38c3d0b8230c42828c0d117a171401385ab064a32645678acd134e35743728c35220b3f8c27287cd0e5e44bc1098be29de7322c5fc8ec908ba17142e1802708be007422083951bea30fc93485c11862141460688bd11023bcc55d8d391a9e23c4619868d128a168436a86dd0bca073c23d8bb106ce0e9c9064ef399162fe4764845d0b8a170c013845f003a11046fa8c3f24d2359c61e8505181a17046188ef317c60e9c28d8959176230cc32389450b4232c2779cc8b17f23b2422e85c50b86009c22f801d072a37d461f92691ace30f42e08c310a0a303445e888110f23eec871905d08163bcc23d8015119a34cc2cd86470dbe30ca7ddcc8b17f20e542e285c3004e22040f0823d06d22f2c07583a917613b266458bf9072a17142e18027110221e41c5838d047a2f2c1d283a917c62ec4075837c9beb17142e180271ace30f48828fbb158236146fa889b125e17142e18027110221e41ca8c8b17f21184707838b071a242c12381b11d91441648d89631865322e1ca85c50b86009c440839b07420e7c5f18bb11796) (q (ReplayFast.packedGroup 6 0x190a9d4c301191e02329cec63d0c8221f41fe87c8a67b1e0c99e537d8356022c2e4863ea67b4cf405083fb273a4d4c2e093a12752006c9be8e3ea7534cf405083fb273a4d4c9d484750a16142426b808f008a3ddc94a93671b4a424430793ad9c16297a9d5c6a716c14ea605083fb273a4d4c99e85c1193e007c00d93a10d4e4e949d3c78d15314e9600f93a380362d829d0c5c126fa18fa99ec0a107f64e749a985c1012a14242f7936d1c6a4cf435c82f306024d229cfca671b0a1c6c44d8bff07422eda9cec9e326764e6c5a893710c7a3e942c7914d00e248aa5a8c9e316a2007c32184e910fa01c4917539b86023f44915539999b64e1431e53978036161c8a5c5c92295293e54c8a4f15454e5663a937f11353a368c983351d194e4e5948c15063e1044863912ea72331bc6038c691d2e2f6295dc31f257544c660a9131178d4ce660e8c09064a4ce29bcd3270d4a4a8c00f801b26f246f29c7cc810d4a007c00d938da52a181c551538ba61a007a9c3c61900e53bbe5fc8eef17954be68c9836aa5d730645f7831f07d10fee3c183fa9bdf1a9c6404b81981a24d63078bac913b30fc3038c7486f704e41bd814087f7028422084c70ebe24d42e0935325d64b3c0b083f302b20fec47093850c7a1a3422b845b1f5e4be444e86a512864a8c00f91bd0bde2e0453f8a51110e3e347038a63100a37ba44ec6b91eee163c2c084db097601cc44e8618a5f33ebc34684c7270e1a94951801f25f14e2640288f2a70f135c7bb5385955a12e40475383865e0da29c0d1cf17bd482e9058beaa6ff30241cd8bf2a6fb4db42f752f9a37a29448488a7f122a1b943e792f8a6d30ebc5985341a59e4db472e5309922a4c22977cc6f100a31a2975c935259e06ac9b6857a926b02844f192eb26824bbc46c88ff26fa24d447083f326d2171c321537da6824dee46c893919014dce11082d6a6d3278c9b485c91eed4da632181611eed3abe4448eaea683028497593690f1a4d044f1933b08821154263875f26e61a3498692a3003646f48488b79122a4c8c3c8839f201d4de648a8a98a6e7278c66d863d0b8e4dc45518a990c0e4a529a0c9e326764dcc00f801b15464a54303878d21214c8e7d79341011223c45678d8511364c8a44ec89d11054bae050936925d54dd61978e08a5d7278c99d92eb08ea4dd45a893710c7a4dde3c6930ca6eb14244f186430c8221e444085c70b9201147bb804726ce0e3a975c9e326e62d4497553738d5e18f49b8c5c70b92023a975d2eb0c82007c00d86a71546009c3028dc296a3007c00d8b5109d1368e4a08da2a6df24ec431536ba6d622dc4598c16a6d7307445d8c70a6d3278c050936926d618f29b3c48326cd4db605e93329f3f3e7c60d88bb18dd4dae04882f306020254284886311fe4d1a9b4c5c70b9202329b3c4810dbd4d966058c1126c7184c5d65361985a184462b535f985a181c61e4089811231da9aec55910c54d6e3038c2ca663486c612508994ce1c5a1c1c20f05ad028699880a107064d4c8445359959e36149925331870602849a9933100394d4e0d981ab1c694cc69a980a101224cc29abc61717814d560e68072a66317040109331259d4d4e383933e81431e0c0505351853e07ca9a7c46d08de0072050c0a10706278c9a781b321114d3e320815f21114d2e5e88c5b18ba2ffc5948e751d2d3ebe97f934a814300940108faf10fa1c8427489e300de028431e4faf8f063eba9a6c02b264a30629a1cf47116e306a99fc30105f21f1299ccbdb18ea2fcc1d28bdb18d631d46548c089f5f0e0c2848503004a131c27489e3267601bc99c8021003a058c18086410f864cfc32188791f5e1ae43c690b905e60c040fa84410ebe4d349a1891310c54d367a3934b9cce31da9a3d3490d714d0e7689317268e4d0a9a4c94510c54d1e346871b14c634e44789345a5ae30ba98bd31718e94d0e6128c3518c6181c98b534194c6331c69c8ab111e2226c63a533f8042058c320801d267b0bcc18088ff10c54ce699c933b836606ac3205339804200746ce816305f2190c44081f2a66f016c60d8bc718264c6460b533586724cac076820f00e54cce0bd8162a64f4c2c63a932718ed1d3663b8c6f1b1a31a21c1c74d0b820e0c04980211c7e4cc60b1817b0bdd376e18f8ddaa65f220c0f9888d04a94cb63758744a48f491c5e7532ba3264ca61d783648e9b1e0c3a65327923631623a6c78d0e994bce9798c248e9b0e0c0498021004a13a403781630e994bae35786408e9b278c98686408707025419e92eb1c7e17041fe874d0dfa1c9c3c2876f03e6220c1c182548e9b1e343a6531f9da2371e38d8f8d17da08045ea474d8f224bac71f83f311c24c7c2c390f30ebe116c352901d1cce4c2c2c0858f0d1a05641fe833d0882115423f88f1159e36143a681f51b8e2d6482e93259fb2226a991cc6d18be3e2c6394e67915622cc637474d8b821d342708e668e9b1c0c3a6447f890611fc431530ba6464c2c6395323922a246462b5321878a41726e3cc6d18be31cc61d8c55116645446e38da8a63f4bac71f83f308b605641fe85c10c7a149c3bc8e66a63b251436a531b98ea2f6c6388c7718c62fcc98cc7cf1cc5399e039833d08aa0c5c4488e6705ad4c5e6368c5f18ce31cc5948dc71f1926564ca8c6ca62b31744028c5aa627) (ReplayFast.packedGroup 6 0x23b41d7920aa7c73b4427f84e913c6190c0378f91239606b401086b9012a09441c483af27c54c1e63a9307227a4d129f0d32727ba31d49abd35718b14f769b5931727b63f0444d53db95562aa45328d3927ba3e2c47853ad9836111c6034f8ba7b6111c7c541958e121de43c88195128a4f149ef41959da2142c263875f264e471c9f093ad0c8e17a49f293d916b20f140a08b3503294f966318c7118ee02246488ebca7c74f6498353e1a38e138480e93b927b2464c1d793ad0bd20d9a9ecd32727b14f7e28486d4a7bb306c6348c6f180e201464c4f8b9f16304a9edd3db17fd3e2e7c58c16a7b7300c7de8f88a7b32d54015933718314f5e31e93ad13c54f5689e8b58a62f30646028447262d1c26050870910f217046f78b14a7a708045f847098e1233049e5c66f09fd1c2628493c70e12028449793cb279e209c9e8c31110c54f3e35786b127794f2e49787910a16471c58a890f09c221ec4138825108a4eb455686710bd2191497093cb279a068424f813907a94f3600d8162a797464c9908abd09394f1e353892d0daa4f1633284fea75b18f49d0809315591c260508779111a2c5435886af0e124f1242cd3ad1da91c2638481f1003a07b4413890b10b20c0a9e2c0a1111a2c54353888327734ee419c833b1532023404593ba87df4c7c1f740a18f1a028298fc3312795028605084d9263d4ed65ff839b17d1028605084d7263d4ce619b913e818b0a743e440a1818a02841f9c66919010316050855f0ef2031498f84b9096e14249e287910b8e1104263875f276a471c322866b02be0ff41f98073195e3b449e381f508aa4b6c99c93cd18be31d46368bd718ce301438d8dcd9b9a3a5a9e6d39f122a4534616539fa29a30ba99cced1262e4e7c567914d26714f1e90682d7254a21142c8801ea76b031498f84b9096e14249e280a103664c349da801ea78b11b4237801f0d5e20942c8531f8f224c7a47cc1b311f1429e8538c34a63f4f1427280a1278a19bc33293c7264e494c0628441098e1d7c3bc845708b211542108317263e0cc49a5d32116b14c7e1eb82b9263e0a7468b9372a63f3b4498b931b264a4d2c5558a65263d4f2e19e8220a6ef21fc3839376a79330f45f88c071b2a2efa9e3c45b01890fee19883faa78b02849e1c78309fd0fe60d7828487df0fe41f782d6a74f22449d353c1983225645f7539b8b8e4e6a9dfc61115454ea61cf8ca8a74f220c35b833501154e6e0118537274d4da65ed8bf3133e2f0299ec66b00e54ce66148c2f1652309a995c093277d48161d893828907303407d8bac818b1e0c06244818902120c36e5157865e4caa8a6c6150c0e2ec27d2c93124093ae66158c3b11ff18245de448987664e0a062c0a1018a12240d98635273623fc647858f003d23fe06280a1091218d49cd81b31d72494c2f486650c6e18cc28481b31a2e1e3447f86b908ea3ddc9dc80c9020e2d6247fc8ff120e186275cc55f09fe45340128fa5003d122606280a10a06142c28493a90bd2135c99e84889a2f0a6c00e87071a2d1226929866f0cca1704220875f0f1a1de43c893271d722244244881d08ea06bc0d281ab027219143de93c100564ce49a68c0d18222fd45d68c1915521a4c1d0915689131994929861908fe12240a08b589d734c9c75c881d1036117c522801d00563dee19793689d734c9c7bd90752786117430c847f148a11f475c802aa78706bc0d5808b067603229e0ce250d6e022a9bbc0c901154cf605080c50a12157c40c8c8f09d2494c7cdc92f0c310dee73b8d85113630645eb8c671f363012062c0a1267a199492980c526ee06cc1bd86b90b02163c9e1437ba6ee06cc06280a1267a494c2f486650d7202542c0858f16b211d4285861909120dea952c30125494dde3c6933d09ae031405085c10ebe131c3378665203a4c9c9e085e908821de43c88ed1262e4cdc5aa937711f211d29bbc55f23264ddc9dc9134a787250430c53c181424cf4332850924a6142c3c683010122117430c847f091245045ac53bf812a11d2062c0a1267a199406285090f1a1abc48388ff03664a949deced52777007c9d6c01d2745031699e85c10142494c28480c5275a4dda9dcc3390676023a9d6c92f104a18629bbc8f9155a006c9d348f9812606ac5568644818b028499e85090ce2170404a809106020bcc556864502c623e43bc80c491f323e4431536f862e4dba99ec0a109fe14244f1933d275a06cc9da9377003d4ede1928e3ca76b0bcc180809503661ae43658862a753278c9d453b39852181c61c53b1985a30f43038c72a75b278c05093a989fe171c01193a7a19a191299ec023219a171c32281b311fe241c35792a5003d43360bf81ab02c5289642282d681431e0c05043fba2560daa050d33d2752170405088e1085a10bc1f98a2500e502861fd93a926a64cf486693b1272e0284220875f0a16135c04780270d721e345498a9f11560114047868d21224de44788acf1b0a343c307839527590fee9d49353267a43349d8939707f6028448386a7191e2d849d353b188ae4cf29d7cc3f274b183c5e050cda7524d4c2e0933d07f602848ac8cdb220a38d4046808f053a0fcc013878d0f2242449d2920d044244f486653a59bf64e929d4d33d07f602844f1933b22964e749d493af0b1e007c3c68a4ea75f1f0c3e3887d07fa))) (q (q (ReplayFast.packedGroup 6 0x1a349bc83a920894f0e9e1878d27ed501e32c8c28a7ef1de49fb54059f1a32447244fb1803a4d447d882f110c5500e00e824726a14fde640878309d201c40b180a10f224fdc198821f03c643e29fbc16301424fdc8a5878309d21424989940300de0cc487b8945083e073c9ef840101e21a941b6849526920bec41b5403a1e6293aa00c15f0d5219029ffcc2727fb181c61b53fba662317a9a8d35100394c4e3539312a7f3206497253f78662154c4f1912b0e4e100474f83fb02c21d6c14e829927093b5e2e08ed6a7eb09341c553f3978639fc5ee53f18b821c249678aad01264db20b1c78d02c54fbe24c849d07a207429f6ce8d25f20ccc54c53eb9e8e23329f4cc0b0c0e30329f3c10905094f965e5860717914f8e07d89c2a7bb39d464c4f9b982e2f547cd8c02a16730646368bd718ce30ac6028c3b064a3a5c37585ad21654f6e34686d8a7b30e2c0948392a7af184462840c1818201129e5c3d5093d4bf697e8c74a13b427461753c58d9e12729dcc0e925052c8629a8b20a76f0a5c9d6c30905ad3e6e192839f1f354e9e29a86a50c794dee1f583e7229b065c0a74eb99d723d3e8a68f4ea6ef0fac1f482e5051d2de64588b78a2131ac404980a1162a21e4884863f0aa62ab440c8ce8a6ab3854039534d9032243a9a3cd2115e525f60be897c82c71e0c0b15341923646f27f8c1871fe10446088863ca66f126424e83cd15794c8e55683e50d5e243a98dce7713e14c5e1928c0499cf339c44d40bb81760112966c7c305f61f22933c39b074e2eaa921cc1319322ffa8ebc20904ed42e64188fd09eb308240f94e1590620a5c3e24b51992244ba36bc91107ca18f2285c21506c90f962c48aac82c738740b183e510fa170427f84e913c601c43e187c91eb248bc40d82a119021aa49ef437b86f62b3a1f2c1630142131c3af86d70a16157c27f85e924a64f143c88317264e1de45be919307ca2d44420849d1c2a12640d09377075e4e9a5a8cb7d232641d4045833526950f962af91930ef213fc92983170f224f140b180a107ca210424e8499078a3be21f2c55f23264f1427f92530bd241d41f2853516a21f1443f934a96a3464c14b82c500364a8c7038a4525f20db48ab8a9914960c6c1ca8f9b15410f967e887c707ca429497c450b8dae058c263875f16a2021429789e30f221de428588450f7e45045be90b90bdd45060e390f6a17303b4072919300e60e0c045450b82c62d4404287790a5e1e444f186d7098e1d7c6748e350bde1aa45be80ed01ca142a5becb7d1e474c9c0154b7d9832304c5e3938118362f7c60a8c1d074a2df25a8c79116a12de620883ea96a31b5c0b180a10ebe3c8c401881d24ce206c8d892cd003a4a8c8de8a4b15322d449a1891527421a3468a8395073e0e245bc4f2382c6142436b8f2309c24e842f787090a6a1ae44a290f70c324d527cdc44719513cee38382a10f893c8e27489e300e218f43e187c70e0e0a9c04a8311268d2df65be8d0e9e3f1c1c14d87c89daf1c242f74ce982a60574285c50b00e52df667490208e1318f459a86428daf058c40c86d709fe494c2848f9a8daf058c40c80a1193e1424497890f1216186443186b110ee0c443e2801d054d142e83a808a832b3b5c8eb41638142131c3af8709032a16ac43c88810b82172427f84e90a12278c28587790f224dec768806f26d6058c34686d71e3e2df460c8c5f18da31cc60287cf276d2df698d8c8126464c6c64093dd1e760e5470546d78d1a1b5c64086a90d4a37345be8a9921220ee4123810d07252df61ca8b7d07724c5a5bed36b1a2a251487b924316f937361c6838b008a091c14246d7a03a1aa43528f2282c719040b181a10dae32020cac195279642e46e64dd9888e2fda6e6c19527964f5c64092cf20e22cd60d6936c832b1c2405084c70ebe06543468b35278a1aa428585090ef21e446ec931b2282317c6368bd718e630146338dcd1f19450698d91412647244c36f81cf262d450698d8f3b27ba0e540e79140a6373b449b58c63183a31d461f8c7701123e4c6358bdb18120c945318231073e38f4984ca6f194e2d143a34dd99da21a9435493c50d1a4dac2638f231bb2244c36f81cf262e2c6c5af8b9b1832317c6368bd718e6319c61d93090f9e20145318e691a7229bc66c84ed09de23cc78287a916820f844a585b91c794c5e48a9307987a3b2e3078bbe9bb3131c9e286a90d4a3c8c346936b1d96317c6368c7318ce3e344028dd89d974f143549341098e4f1435486a51e462ab42748ecb0c8549460e790f69d9701bc346936b23964f344a2831110c6200c8d888ed07122b3c1ca8ecaa4871254188828507193c8e7688c75187e4a8c79189130dbe3e2e0e793a49e4702246638ac318ee31c4631931b1c920ebc4a283111e453cee991889b275a2aac5328f8a966b0654346870926d60284263875f264e142c3bc87911da23cec9f0925109c24c1c98b93db269a226c075839524862cd409e833300894c1e99393e50c8e4c1a928c4c70d1a4f84768932726d613fc27489e3260e01bc321931727b63e448e5889b017a0e5409e4f3b9da21a349f184e1203a4cdc79d93b924a24f6299bd327266e30641d7802aa66f3b44993933727cd3cee80e93b927b22cd47bb8f3b071207841b485e901da3e4496753e7a6d60e5444d8aa91a72) (ReplayFast.packedGroup 6 0x1272050c78d0141058e1fd8331058a448a050c4d709ca022433292530ce2157c05081630f22446431984030802058414c90e88c674c7c19e833f0e4e023c04593bb15310d0688c829d1e4e088418b911905ad0a563c6920d19021a9c044855f0cd601cc36686c90d963e446e686a9241a12ec01280230c660284185886310464e2c14a849f23260d041dc8eb8868322441a0538b8112157c7c88dcd0d961b2433580730616218c17d863701424de688c8404a6bb3a645f6530d99224542906c4d71f23022405081630abe3e443c184e89f2318dc929866521a63fd419f8f90a1a70cf414c84089f2302349e78f769b9b1a94354801e9a032ff432c8bf696fb501c6294b1d88020bbc24c4727a2324d7403940978056306a044c78d012e12e42e3863d012e12e42e3802301121c9c321808521a623822f1c88b0bc51c9e39386a7241a025a393c0a1012e022425c84bb0e9a13642e3864300463e440bc808521a6131c346875f052a34043bc879116fa0ebc1e293e0852b2514352849d0622007a044c08913720a5226dcbe104022f2214ac0970972171c0448085052a136c986853d0d710a5604b84b90b8e190c0ac8089163a2382044c0970972171c3218159010a0224393938f004a13549bc891306223734050807322324e2c3c882948e4f4e3c012872709ba4e2c039538f8d5e007c28488f6a7174de488c935c8113025c04486a7241b135c6405123a256100214ad31f0801022604b84b909761d342e380850c86448c3bc81590112135488c40898142131c3af84d9241a0cc4200829518ea02246638ab111364d141ca84db06ca0b1403942958662100414184d91da23ebc263875f052a31cc6368c6718be3e343e7880514c633643d442958662100426a802500e60a5426b938ea41b1e4426c80250442135426b8073241a0a549c553ab84022f5a891c0970972171c321808502b20284891833109aa01cc8958401052a0b0c74f801ea247025c25c85c70c86021426c81590a1213543c88073223200941109123003e4d7614a93aca247163c30c4e9f8b02163c4314dcd852a0bec9ae8072953f181c617474d8b8e021459092cd003d1c861868dcc8daf245c62992471c9e314231dc885124e3b82246cfaf0e990fd640c890a812f1e3404b848d27ee058c05083f50dae02840b193f7091a025c1fa891323c218ec8a58643010a02341fb87c711b220649bc463b8aa644621fac9131e4e237c1fa8cdb1f762a6454f829d122a448c54943f59e4e0fd48a5808515322a7c046891b26f21a9c54d43f59e4e244c31d8403080a0cfc15187bf0116335c9bc40978f223a7c0508163091a1c848f0878327ee025c3af83f4a3c343cc31d8f2e87eb102c1fa887710fe346c8a58a9914c2011c0228a4b14a20e4c1008b051541346e43f863b1a350fd68f0855322160fd440c93ab0f890fd68f0863b0d1a0fd420493ab853a108c0394e9f891a058c0508f270f223a7a793c33d1e4d3a7e390848d02c6028474f887f0802100c767829d054605840ac8a9900e613849c74e9f8e4212349fb8163012e02843af88e11d3e20643e1863b125e335a74fc68d1d3e154c31d8403080a0cfc14e8f7700e649960e690f69d3f452c04287c324ca2a645308a93153e200ca0543f5867e0cdc1fa8a9915262a7c7ec87c511563a7a8f0c64307ee1f22797c33d1e5d2896358833f02c224a49cb47218f221c84246816327ee3eec14e80a1084210046ea931f1449448e40c91228e43058c24693f71f760a7439087c50e4e2894246816327ee1b5e2108fba891b123448988d902c64fdc8f08ad50c860564042848d0dae4eac19e80a1264e1a9400e829f08021084039932721ee13849e3c1cf1d71373611d8302891b12347bc8162891b1e4436b8783012e058c9fb91e115aa190c0ac80850ef24eac19e80a10ebe12342008f3715d20a640f8935100e61a942708c80891b2b543218159010a0cf41eb84c70842089403984e1091a21dc19e889119021a94a01448d8042320420586a5161212346e682b9281250149fd51e182c64eac19e93f70142503c14c842108011b5e3c893ab0f061de428486d7278e23dc9e75109994e45ea47bc827125e4f4236bc163067a4fdc05086d7281e21dc14c91e111ed3ec66368c73280a317a47bc16327ee0cf4441910928221abc47b85091f61504619e863d281e2ab414c8095265d503e31e863f0aa6056403953ab8ef24fdc0b1809701421d7c9cc868d15aa452c0428a9914c2023452e8a7f281e4eac54988051166345448988d926f14eae9d58a98a81f0114023839507360e24550540d82be1022a05c8ab074a3452a04cc6d18ba2fb45ea8c0304022c123aec58b0b1e1d72a00c29903e54fde3c681630f0617042748071012e1e4411289e30a125024640940127ed4f4e9e98bd8a7ef220443e93f6a81317042e48a4ea7ef251436a86a51f614f0e54287a89e5f0a94204409782c6028419893c3012e157c2f4925322563cbc1fd40978f1a025a989c331083e4c8274fc8031a2910ae27383fa812f058c9e185c1014244f42f780ed01ca10ac2708331225601cc20082991532025c54d442ba786058c21580a10ef2297e2e085ef01ca03b489e83310ebe14242708791262644ac03984011d3e0a7414a829902be3ebc54c8a7f2732297c52e8a4b1526)) (q (ReplayFast.packedGroup 6 0x3e3475e8e4903fe131c2a4817708362b3c6c2889b0bb20ea46138c891771106e4aa89f9116623b4478880b203e106a39ecc5b0ebe186c6c68aab151631a47598c2727ae19a449c873c9d673acc49c93029b1b226c1d48bb927fe44c49814a8b8d1a2c4c5ab8b9314ca357454291511f1a3af472482bd0c8e15240bb805f12de287c35f8cf501721a5c9738c508d7f15c4888425b916603bc3c1875f0c362014545825b15de2dbc35f88ed159e39c472b8b891c3a2f625c4c8b311da2b345428d5d159e299c74c91511f1a392467a8549057a05dc2b78b8922211afe70e86be9a0f2f2c3498bce8d7f1a345b78aef100a2f6435f889b072a23ec5388e570bf22f2a47dd16b1102504235fcaab15622aa45328d5d14ea34e48a88f8d1d7a392472b8b8d16520af42a481771a0d096e76890471c3a0e7c1ca8ed104b61afc5bb8b9f065e45ac5388e570bf22e0a12dc3a9100a22cc4768d8d159e096c53391510e362efc2638c8926bd1afe1cf880511663b4430d86bf14e22b3472b8b2925ea298c6638cd911f51afe1d4861b14ca35746df86bf177e4d7c89893048d7f3e345718ebd1c92152435f85d902ee198a47dc5750bf2512417288fb211e12ac278852314362852a24c5750082067c041897f1406285c22884ad09e2268c25583e10f614bd67278e5704b617e48a88c3ca2d729946ae916aa08f387444d8aa91a722ca45588a751cae2aac5328dbf1aba201469a82311166345497a819f0aea2a14118822f007e020c4bf8a03142e11442569047145512b62ba85ff095a13c297acb77173e0cbc1d7916aa08f0cb41f09047095623ea545c78317a2201445980ef0ebe4cc4545839f07522ffc5db832f24bb4c8464490cfa32615840444a8b9a2a1a3497492f48fbf073c6a5405984020e9444d8aab14ca1c6c2658ab114ea35c43c989d51cc63c14a24886d24b6433a019c3a512f62a2c3ef805924b60c8c01950cfa4ba433c1ac5449874a226c5588a751e0a1d0c3a28aa91a722aac68a88ef0aea067c5ca904721522c02077ce1d01dd511649c88dea88719a449c8dfa9f370c745154dc7811217aa077c7830ebe3ebc0778b63173e31a46308c6f17b24bbc5f883a51136345469a8ab1155208bc1188a751a72511472b40ef9f5e1e0c768875f288617347cd8b9718ba31945f68bd51cc608041d287cd0fb2343c0448aab156229944ea8d7114ea371c59e8793182e30e4252880301de182c62954479422133a077c5c1128a16a4332914121ee4d246fd85ed039a073c188939701dd4c663328dfa894b343c5548d39156229d468a874319ee2e542528a0d941a133a7cdced126323e6c1b785cd1f5e3b4430d8805288e1f3ca248a71159a395c47685f91796398c5f1544994ca35745428dc722a236fc75e8e4919ea152415e81771d6a282c5088a1900be01e48885447900a2e3c5a98bd117d20e946878d1515622aa453a8d391cae4b4ca22cb290aea067c0438a00a887510c9d9505b901e416aa21ced128864c665e98beb2632316aa21c8051f363ebc768933107be2b344768c811d725106346943f8b524b6a1efc7cf14ca35745428dc722a23af472484db08161ea42e9828314560c6c1a583df17be4d6622a84009f373ebc9928f9b155629949ac8bd317d6316ca05c20122a14d669928ab114ea2aac5428d5d1fb23b444028d1526b21a34a1f8e490f9e504420587a91102502aa1fcbd11cfe2ffaa08ca851aba3af4a088cf4a87b4a7c1c6543b81ca2bf2261c0930d52130aa1cca8915a1251e4a38a2aa86f041c0225435990232245ac543397062d1c4c254318dda1d0a644c5c1191150be0bf8644996727546ae912f1a221f34659542d97c20e6c5fb54138b8203b4a09542988220c7c1f3505f8dde417a9c9c3a507522ea2643c22f190d382e60c8bd718da319c60283251d2e08c42238a7913ce0dc41bc8395073a03d47058bbca2631704332913c9f374c945558ab1155236146ae8a751a7244c47cd8bed17d62f7474b8bc29f373e6c5e9942918c93e6e7cd8805272632640438bc4a85716b461d5429810e4e4aa13d1192559293e20387bb149d509688c8a4f0f7614dc9bc840722a6110419e8a4a949f452c32188810b8e170420382a5149d508e7dd864111021eec203542188420b2420052ad866e4ab2a0fd2531c6950764138311060533ae3578ceaa83720944315419904a243a2cdc59b10c5505e23484670039454e19f9152a82b4cfc0d993fa9bd737ac4775413a4a617caa08c6470a3218f2a07c16119b63fd4201864524a64cf40c585550d15502e1418400a80f4cf436c5359888223bc22a9358a41b2ba4906821ca80b0f149655403867e2a629fdc01b212143ae40e90eaa67b199c99e53f78a6a206c3e152b788aa4ada9f0c665275b17042f5538f88ae444a9c5c3a9177d4c7e20b88cca5db3fd492949c792f6271c18351cd8b82022433285ea954314c400f4a6180e2473252ec6931535292e5308aa114ba2a64525839f25d948361688404852b319c72b8c6c8143171c00f815f0c8902263c680a101120fcc14a4e8798ce2f5c62f8e8717dd0a563c68294a38f209c48742958112157c050878309d2171c14a91c70a124b6c75c5123979630dc61c8bf904624cb2874c8430db93e46369849c8e4f2f241188bf68d97181c6134633a78e) (ReplayFast.packedGroup 6 0x1e0c077803307fe02248e68985012e226c1d28b54812f00ac2288aab15622aa44ea8d711a721c9c47688f11006110450183ef27022f7c04b83a5156229d497386e316022aac5328dbf1ae235742528ae30d463da408a897711ae25ca1f7c451223241e41f783411e4e21fc19f91050f8614dc7bb4a0397ce304410083a5223241e41f7831b19ca2bf24c2c08928691a8e351912491af273c4b4804d20a512b60ba835c87ff03bc01984510d1a4ba41ff930288a31f9429785a509c219b42b243ff81de00cc34685c107fe1f9c929941f0eb617ba1ffc0330d1a4ba41ff88ab26090ffe019868d25d2341c04480330d1a4ba43af83ff159e361444d83a5286a2d521ffc0890f0603bc019868d25d21d7c1ff889b072a0e94228943523e5114634692e92232009c4018841108a23bc220849887ff0224371878301de00cc34692e90ebe186c5558ab1155229946ae8a751b7e2c0497383ff11ae23ac78287431cfe4c1457184a508a22e2c3498b8288a315d40cf808312fe280c50b8451095a17644d28985065a40a246bc6e3156229d45808aab14ca36fc6b88d5d11de235c01580970e4e2f7c6088ae31ed21a5c82d48d791de200c5588a7525ce1b8c5808aab14ca36fc3468c8914ba191c92982af260a235c5c591658c2e2daa46bc5791aba129446688d70d2e325465a8fc9224b185c5d648d79822105465a88d719290ffe3469119004e200c4778e7f088241e419b83ff2249009e88c868d004e0fbc8828317053a41d49b943efa232494c92e8341062e0fba52ece3522b250ec57e8ce92665009e346912b066249748ac9165220a41d452e8026a4bb494c14e925d0f8d00ce9ff80ef27ae00ca666d10b199951260158c12a887006c80753d79952320292ec639080d423e0158c10887b10f4470426983f209a2654c66912724012019c783266200cc9f246a391562aac5548a651aba129469c8ae31f92374c80f88f08bb33f2480f4059a08e423c2208ca9180d00ce64080ef0b523a0c0198395073e0e941d486a300b21aa435285d88d472f845d789452326073c87b84a1062e4cf22ecc9450c0e3ae45fc8be3252a073c22e9193093501662d48e830d4500ce07785a91d061b8c019875f11362aac5588aa914ca29d469c8dbf16024b9c02c86a90d4a458c92e8d151ba623c42ec8803185a1294571894525ea059c80f8cb5181632540ac844f284e2fda97acf6f270d411e8c98331208e327292ed343115646f44a29119230f2074188845723e212722ecc89b156229d43718b01155234e468a8dd311e2200c2208607252a251418891f1093a30f42ec919317c5458e5bf8df78c0e2e0a02cc7830ebe226c5588d7101de16a474180331bee016461688ab22c501663af86e311362ac453a8b01155629946df85a91d06461c45592f521c62fc44018058a30f1d7c2d48e8322c7458c68a50798806411e2008159208d37de2d48e830ebe461c393403380661a34a218c8085c322dc6fb403380664ffa16fc2e119ee0b7c1748260914b229436d4e838fca02247414033a7ca00cc63e907918453ace5bf8611171500ce34680ef0ebe16a4019889b0752251435186670da91a8e2d4894521c64b6c36e881b103a071c5b640338f0616a475986e30d1a03bc5558ab114ca35c452f80331d064974351935ea5eb1d7c4a2919321c6200c422881b103a39fc8de8c07038e3932973c22f102245b250ac54d0e2d1a8e2d48e830ebe1a8c50a525d8b52461c1d492db16d5461e04f809b0ebe2dc413381f50462455c5bb46a3955234e43af88ab0d7a1a3430d86a311de458e40190e38b52251486787e70c31433e03981cd280d423e8c9832f08aa44dc2009047853a01ca013c29d20ea32bc0134e838fca14bc3338564942b2aac2528aa91a722ac453a8b8d14ca2b8c6df86bd0dc6186c50a88ab155234e447788030af22dfc5588a75160216a460f86a1192a32d40b38f6f128a186499e8e82942b2dfc45586e3156229d45808aab14ca36fc475819f1cfe3c143a18575130a020c81485ff140628ac1968450894b357453287d924aa152475d40338ebe1b8c5588a7516022aac5328dbf1ae227543ca8727094a2fc461693d3074a016473187930e36203c2a584cb00661a8461e44a58ebe1b8c5588a75160228542524b01808200fc3a34a1591562aa469c861b0d7a1a8c2bc860717c617663718aab14ca106c5718dbf156229d46ae820115161c6c65a896f12e6132c50a85d920ca2c044a746a38dc62aa469c8ab114ea2e34475819f22da1d0c01f86a28e4f2dcc1d290ac894b2aa469c875f156229d45c688ab155629946b889d51aba16a4371868d17c2136c5bf83a51cc62cf475f871b0f9a302c2528803128a4d2430c8305267a501c1308fbb19b6073c24a822721c61c9a759c78326613a0e039852f0ac936363038c248d4715d43514a8b8832458a12dc6d50fce4cf2077c7831da203bc12d8c5d27662a2c5ea875f11360e541cf83a918062eec1978c89219e4172545caab14ca297c6448bbb27c2185c6294a5f8ebe131c741808893f3170433285eb09ae297a39ec2c5230d1766008822b09e21d1a20dc4cd0fb21c5a12dc0ef0f061d7c12d8bd318b61cf42ec841b1c3a31a22ecc75f1556226c1cf83a918022ee4197925d27fd106e5898b5717260d0c5328d5d22a2)))) (q (q (q (ReplayFast.packedGroup 6 0x3f4601393271d0e244c50d90e3103620748ba93fa9d0f009c4898e871fa2411e3378ec79c66401446c8db71d8e05f49678afc9fa33a1c013891512264c9c33285a90dbe30f40e78eca9d0f38747434f2d839e3cb27e5cdb7039a1b7a79dc7fb086e237a794c01f1b853a1e013891526bd3a0e7b7881d1fa1393688c8457093935ce53289d520ce28aa683c02101e133364598f28999750ac4d34ca9981a0c7c5f14b9598220c7c5f34b898672460a5c2cce50b8235cc54c87e71ede14dc9298cca96a3332c7b74af9a23241e2527c1fb26ed176626685d8944f0c641e189452326126250dc5a71d05009e3c8802691f71fb46488d2e91af196c3ec8eba84b7213412d4727a2da0ba44774597884e08541988364899b1f6c2098f4a870734bc4b742958e0e4fdc14a801c86f700943829298852b207479d41b7928a3522077c3cd039e128202cc7050a6e2c62019c1830db500a60c48072804f3874019884b004e1e0c62f875f0c3631cc02c82950d1a00a498c92fc80b3009c1c18c1918e61e0c0198839109e212c3e68bd718be319c5cd8b1b0ebe1f9c7b787e502ce133446b8c5500560dec0db80590e4e30aa02cc8ab0dc62e1432c80ef00b22aec5628cb51a72296c51386c71ba6165a46bd33d24c917b65f78411228d0dee60c84331c9a128424e8c05072a11041bd8f82899b4bf434690e28707009c639878317ae317c3af861b099a0a5401485c107051336013803310961f9c7b787e5099a494c39388d6899b1e0c6338c5f17ae31cc266816711561f343718b9b16be2c6c3af8c2b0bda31545c2865901de01645608abb158a32d47388d3914b6289c9738dd3199906460c886c68bdb056499e88d7066244ac52744cd82b2059c3e686e317362d7c58d875f0d1a507c61584cd18aa1a5434b8b8501de01645608cb51ce24b9c64a44cd82b24cf4a038183284512a62e0866f0bd500ce70e803287df27541efc5dd06b100ce013878318be1d7c30d8c7300660a5468380288707186c14a868d18ce31b440286e307ae50445388e9707050a566338c6d100a22ac5cd8b1b171223b473a8294805330ac3c18c5f18e631b43e78bd718ce1d7c1ef8c1900522fbc5a88e2c80531a3458d8b5f1736319c6368029180a1f3c40288ab0dc6186c1d788fb14e22b3414a92d31e0a2ca45ca90a9033e286c61d9029065a38f44d384cd0d7e2a1c67a43df8d1a2c6c5af8b9b18ce2f5c6368c2b0052301440288ab0dc60f5c1c183df075e23ea1c1cc6d18ce2e6c5af8a71159a0a549698b290aea2be2014c7cf11561b8c74b8a7114ca35745738f8d08363af42658661005100ce0138c7311561e0c0448bd718be00cc5f782010706170468383ef18323c8c208831f0cca32a42f68acf0196275c1ad43ef8f06009c0198bd718be2fbc1c18d0708a2173463988ab18ce1b8c5cd8b1b0ebe473488c8c5507de2b3c5668a671aba3a1c5718f691d7e017c50884cf0952269c18d831d20f211546024f77a7f636fe0af8ff5283d35ce6728a990e0a4aba683c68d25d24bf21c1c38319013396383833d1f95333664a859703261b1a1c1c0330f06009c633838318562fbc63988ab18be1b8c5eb875f187616b46548acf14ce2b8c20d8ccc995323c46548087183133365f78c5f18ce1b8c5cd8b5f16362b3c5668a671ae6269c6ae8e8706462a2c83d4ca98b523a0c88c88ed11e2200c220934921c6478483c83111b9a500a1c1c38325f931e68798f2714bb14bc88c4a03867e503a1c1c68d0b523a0c4a290e31036207488d93fa806702241c18032887b203c277874287074f84a1a4033804e1e0c62f8c670dc62f5c615803318f1016657187db00b10d0622b845927f500ce2d48033128a30641a086a90d4a4fec40e93d0868316a47419193128a1d7c86790e3062e200c40d881d27f6071c7268c0527ba39fa019c5a91d0644ac82380330d521a949fd941505461c1c3829153153103be3ec841b00b332445c24033a256411c198803319b645649ce8a990a6a1c1c15290eb080e057c8484033a67a0a746579153080e2a6431c90f2804f1e0c3af80ef0066114402c8bd1004e1f343f187e71ede3184929872717d20e9444d8aab1aba44bc46b8c12804f01643c180ef00661144013866f195210f46669448804f1e0c02c8bd1006603bc3af8c61239a22ac1c18be900560e94609889b155234e41f787830ebe01645e8838317d20e9444d8aa91a7203bc01991cd0056304c63084510d1a009c4018cf708820d044c2d25322090e0e02c8783006647340448c891df9025e14d838280b303bc01985c100b219bc3f18dc680b303bc019845100b21f9c425884d1ede494c04b87270056261446b8c14930b1c9c01592530f9a1b8c46b8bdf1cc62f1a46bc15908464ab4a124727a4a61a8e2e083ff81da17ba04bc6df0302397202cc3ff0f0603bc019875f239a01645e98c691156025c0158beb182a0e9444d8aa91a720fba04bcc510112322430b8bb880b303bc019808908a21d7c371809710da4d0c45b88ab163e2e7c5ec805917e24f4c1d28e6311362aac53289d52042496c1ac83550a9605cc08c405999124e2c02c40978ebe1e0c077803308a20ffc04491cd012e2f3c351802b178e44641f78acf1b0a4c9422a833720f10fbe47688f1100611041f746a39912185c5d340978ebe) (ReplayFast.packedGroup 6 0x382e013892f104e242c43b831116724a647b78e1521c52a86371890f1c1620647d28a708b231e442c848f58cca292a2c8c11118e6317c013846508c64fec4978ed50e9a33ac43b900f18da1f3c2308c051832319c371875f17ae08c48a48bef0a4e13ac281874725ea29c2293d3fb0b3e009c4978ceb10ee403c43d88251daa17042c8905b1542149c431880111ea0b4c9978e8d011d452619284112291403e7b793f69f4b4c146364e21925a4ba2530c2950a6a4dc49158a610c79382e3af890f162a200c4468745180a08c44fc4b49911a11cc2388ceb27f522ee45d8e0a8223009c5a486a7022216a47d28eb896933204088c027125e044497492fa95eb2aa46538ab114ea2aac1cf8231064a2d22502c88d15e90446013892f25d2009c497875f0f2238840888aab11364b1c7ec888d1c1e0cdc67586b1249504460138e210f22470c497904702223b445328a5f261e3574532802708b60f5c2e0892f0ebe1f3c8a88f8d1d7a392487786470a9205dc20582bd260a1abc3589303272e007c00e900f140a08048815305a822200c4874e218f22009c3af93051556226c7108395212224bc992888d1c1e2bd467586b1104e4eea982c027125e411c9878027125e04447688a6514be35748e18ebd1c924bd4323840b0d5e1ac49dd9303804e24bc23183112532126424e8fb502662bf297acd5d1d7a191c2e09411100647b452551c3804e24bc974811123854bb61d28b3ca5d31a9c98c524b88d62234937924aa58f17047109435227a03ac044856124a60b4c1fd4cc9803a007c528442d937233243fd842d19894ace3e98acaa4fb18dc97651c398a6182c61c4b7d96fa31ba72dc88d24f933069e6801f1cb5213e42788791e01213e484883919812136238890a8223009c40c81111096213c4268f6f0fca4abc8e1845b22fe446443d9078a55f1a9c3359215839a1b6a8e1c02723da470c35792152776118c64092998b823fc42f7525d879a127a92dc01d16c148563388c80a38732043a6c6710e9942e6494887b1dc1370e2368ce50119286e44691c28e9b170431f815327410446013881901120444497874d242a116c6e193ac8e9b04442e0808914361d342f54a4580362914080900f14a210444b04a4b8b8218fc9b685f28e9b009c497874d103247b414a86650ce2494c97a87910b3e292c31a8b3921721c149d14a4ba3da383c487844108c64e6c5255215930a242414e91209b87494c31b829d24b91d36037807121c51a2e92d929886f71c1429b874c82231e4450d8027242a387440c892f23da0a54088837b0d162bd4675890b0882118c525468b925e20648f6829510ee1f149148def121d044640c892f23da0a5430c92410b3e044457a890b0882118c00f8a4a822301c4036868b10ee21e40888e150a6e370c00d93bea42b009c40c845b22fe485443b887b0f864fe4297842320f14a666648cc0868316a41a0525d8f8a21fc204525b80da206443b923d058e3312920c8190d4e24b42d4890910c621dc5b45215804e206483a829d195e1f143e385351a361104236846b08de292e00d8a4a9a3721dc68d8b149437286c2e092151ede19c41ff522d80da504a90aca1b01124f846448e20a3e721ec1b351f188c65072871d3f921c601ca8f6c4650d62243a871c8770a5e48b250dcc81004e20643538a1b21c54786074857aa2a70a748a98caf1525460e5ef83a71759454e14e9152a2eb0bdc0f48256a05b22dc800902ca28f05840475001916e4002892ce711c9d0b3616882cd04ed446e0748e5ca20b2c644c250918b8244f40758c892122494a867c23b256542ce55282769c8f0e6c72350958302060c1b341df8cce077a7c5c0b101b1009e013901d004e31d461f93450cca3e2c87b5091a482022283dd065258e2522833c3a71781414e19e94009fa33dbc14a4e87867a101a4fcc79117ad009e70e8026806721340198db691ff06cc84a45ed85f2100a1a0d2150c7d009e3c18e8718be009c489932718e617b447f86a90d4a4fec61d840b1156319c37187910b522f5c4fc8c6d0f9e0d0460c8fd121ee073c5de8eb920a6451c5f75053a32613849f04fd18816191c332866711a230ac8c98abb0b5a2fbc705c31f13490d0640283110dc61d7c2109119083e0d0499e8bef1c5a298c5378cd91c9e1e9c3d482270a320a0c1818839011215924fcc5a90d521a949fd8a1b103a25d497a866b21ed23fe013932712264c64319d3c71a9517b601393270f063a1c62f89130c6623fc35486a527f60c4461d866518e6319c3af87910b522f5c36f81cf00a22ef44ba8c6d0f9e27e460c85ed1c160ebc22e849893f3319c4028c730f9e2ef45eb88ab0dc61d7c7e889f909322fbc1ea8e2d066e298c2008cd923d925d6188881d23e123fe01393270c66244c98c46339d0e31cc4558027264e1e0c62f8c6712261d7c4ba8c6d0f9e23fc35286a927f61e441888bd70c663064859845d09320e541d790528c671a941a0863291ff3a1c0139327122623fa82dc84506220c5c9fd80730a4e1642829cbef0822402a47fcc2b1876352c0e788fe9fa3110422a8c05073a3a5c11880fb14f2279c1bb49759d0e30ac63988ab004e4c9c3c18c5f18ce1b8c4898a1b1fa21a943548c3b27f616b4188881d23e21e44250849d1c9a2f5c1ca844108ba3064602832512e9)) (q (ReplayFast.packedGroup 6 0x1fec9b74b79863e2de26edc8b11bb5487e2e292629cc31c0c730518d8dee46328edc5c1246d44de19791369f571c1c7d54f3b92763cea70ac92f1c291afe2a186bea36b0ebc9ba4c8d911e3232894c3332501447604a921ea223150c88845d78dee175a86cc4b921b1438616a911ca0130f348da4fff8fd2428a7fec69319993e96057937692232234488838d104e20949f34eef8b0a14521f9ce1d07e539e63068ba89c974dc46054dc786ae22ec4e94d579846245c6174d559cf2270a66ac73f04324e5a5aec5b91c951cfe109912886f31cfc1bc43f3a696355427a8d5504b63ff48198fa504b640cc0ca8d5716ba0fcc60f8c0d17f22f8c61f8bb1088e104406a839906ae274c6538f551ddd2d7681986f90fc2371c39585a91fde3d5494743f384b640cc1f9936318150fce12d90331aae40240ca83f319aa2fac6008bb90822111c5ae4cd584b640cc6ab900907e606548ed825b206633543048baa99ab10442d6825b2066250c2238b5d17762b244f088a91eaa0e548708ba696bb03541cc8cd48d3f20145648acd1ab10fce7a38195184e2bfc5bf8b4317c22fdc5ae8c2907e62ebc2088d950732278473b89d513de2b245678ac71a2210b42db88f303ae0a2434f86a1192d3ff67fe825b1ffe37a47aa936500564bc49208c32a5e340249cd891725e14e6e6118be117ee2d745d789171be639e46ca5009a01230ba7ffc941110a3ffc70a88a319d611941e8801f252a007400d8b6d0c122a8a9cbc28104fa0c3c12b538b8fee1caa9c0d2cd214a1f22819c943206535566aa91d9927e47629b8cc0d26c718245d64ffb927e22a265dc6e313c2279473b8a2b14ea2b3c2db85b9087a36bc77f8cba9aab355412d8d569aab4d2c9b18395079e0eec1e88ffb18ae313c6088c5917ce2f3c5fe9247167a111c6aa8fd2a6c725049b1534b92824d2a078c0bd02f603c29b6c76322a142462b19090a6c7096c45450918ab6219a7fdd0911ff64d8c0159241922e4902848cc2d18164244617534b84b64d0e1e388a8a66711046ca5305872e0e8c5d552e995762342921c2fd04ad3e967d28bbea48330bc8048c3ea173490c6314cc98036332212dc78d04b5424648b802a9bb307840234c8395823d2a5aecdd918152d269058bf28d174c5463143f398522014617425b804e0fcc345825a95370b2c168849c84b7009c08883f31032244c6c9890910ee297c12d85039226243c70a91ed2172007400d801f1536246c9fd425b9032364c484887714be243c12d85a924824cfc99e8b5c87e70444489850311ea0fcc01348f58b8219bc78045038222244c013850316921e44974878311ea149c3a692f52606320c5ac860b18ae2f3c62987cf22922d541e29090a60730f448d8c32a5eb301c48d8bfca5d3044448986331901492e3038c0a9693244c707474d9836246c608452798a2246c63445039f3e044448980270ebe30646338c6d18e61bac61d879117ae2d243c18c5f0f9e383c6028325046245245f78503100620e473f808914f232244f392e88a07009c08889131c2a17043a691ed27f6149c2818585249617c2705c39717dd2d263c88bd7004e04444898c3b18ce1bac6398c190ebe30ac2d6878318be2d2440188251c1630141928d5096931f3c3758b9b16362d244878c0508820c941188ac9134627845388cc706f24b4c6d78d0b01fe03f40fc9028a5d32ef4963c0fb073a0dd295dc46308ca4fea8e9c65923a5492e9b68644a40b08649024a158a92285291fcbe90dc62faa87fc93121fd1fae33892530fd6422c16287c4a38714d458c48f58cca35149ef86d9034223d2882c1a5035e04fa871c3c304160db2669c52f19a542e623184652379416e18984969f6322c495d4fa5985a182461e41118f0604425a4c88d1692242a746c921208d38564138463121d382e4468e0b162a11cc9fd4e0b911a11c458a4def9caa372a501c46f011617245014dc78df24fda68dc49f09360c5c21f4b5d8c7e1b6c550c1a102f24f32530c5550c8916467778bcb073e2fe2216c8b1285104460138591085a04440138a611daa24bc3538591154211b4770887b190249f443c8b5d284220045c2c5610bd52d76013859114c2044476a846d125e3b8443d86a7190249f443c8dc695432a844258f6f02b242e2550c2a3104e11b48758d1b0f8d289676a882708da2e14512833f24f929860888c730b22317c6338027125e116c5304a5f8a6a403ca178c9e909f14d48824591804e164449090471bde009c490904707e70fcc427468b924220643f1868b121116460888c6718be1b8c013875f18e624bc61d8591185616b452f8def14c32c5443c8aa094bf24bc60c8c73116211842328463180a4fec76a8325104a33ac4d389a51b2621dc43d8ac114c6297c2d092af201e31b43e78ebd22a244bc32381f517de18fc9b68b5c94bf306463988b1134e2b046158c550cb248fc8e88c6d0f9a29822c8c111004e24bc6398c5f18ce17042c88aa10d4e044460c802718ce317c639892f187617042c88aa11daa209c5028c05064a242c43d88b10dc61d7c7058c6d0f9e297c4f08a710f222f5c11891490e8e2fbc70a840b26953856633823118da31cc62f86e31f6239242638ac11912269c5de839d1689297e0888c5f0f9e009c76a8c670dc629946ae8a5f1c92232420586472605) (ReplayFast.packedGroup 6 0x1c8635786b109c2135c046947f0bc72b5476b447184920c0e76494348527372c75342498d621abc76493bd0492135c2728ec91d1a209c04694890c8e494c31b830b05260c0c2388f9f0bc624bc231872102223b4442f87cd19262fbc60c8c5f18e6434e6028bd72292319a649d261264a324ca33447188da434a181c471048e0c0aa44c82704922b5427084e51d1a3b242f1892f0622118c088890b10be21ec40094211dad496e4468471048e0ce41c942498d621abc76482491daa451c92d4249904e3b242e093ad0ce2494c31a830b049204444978463290f217c8708499093a3ed409985f0a8f30ef402793f0849351e4124548598ba2fa463088ad133142b65b990ad16dd0926a3d917704920232a41c04f227120c635886af0e0e00744188b38a6fb31846d88c68909f213c9be801a9beb1e2c6fa5209a4ce48245d45481842e09e2a34c7730dee4e2a799c3cd1e654446237815f1fe91eb6a348c148f571eac3d64d059d6a3414888547fa2564d3aa3ecc6f0dca3182a3dc4f90989464637091911da151e63808703011951de3bf827894bf140c484887714bd456617790a4930b336c4c24ce9a2b218f431f852f02a63dbc674508b8436422aa3ac6f92715213e417853519fe213a9bdc9251fd54536141937a9b7f45341f548f5922623d470a845b121e2434412887b1b7e4d028e3c46d238d3dde7648ceb10f624bc70a845b121e20947bb5473862a085414054718dfa0844396546f81d60db2a36ced526834d04794534f867a007414f934f080151ae1e49248a8d32fac2088c68a8cf31845f88e6317b105760ae91d48f5721a43d5426b8626125c13582d68e4b1c9404445e3925e178a4adc1c312b551966368c5f0f9e31ca47ec81f11f9451e35786b1003d213e2e086af105e14d442786450e0a451aa31c01b003e010aa30c6f92449517e06f85f0a8bb1f3c55f545b8d5e20ca2f1c4630bc550aea1584bd285d20b641687ca9a572504695545980ca077aa2bc09101160cfc9e34e9d91563a74476545585860aa2a29c58b0b1e1d4aa28c52b0c854f1e9e38408a89f0bd41788754a89b40cc4a185151ea6014266dc29d0fce1f124efc16113be336a714c75110c129862c485851c51277e53089dea89750bc6ce8ca30ea950e645987a728723562a24c04700921d62a1dd199176950c65f4831d17fd3c7627c8f1ca85f1d648d88752a85716242c28752a6df446424d43d3927e0f4a1f9c5850a19077e8d783f3235e0184034878d0b520f1c9b786a523b212040ef536592863d4c819936483bf250c3c388a110f621dc7a981df22325044200815915d201cca10903ca8531bac3d454258b421a944328317090a4cf436d54239e9a372aa0ec8ab11e235e47a5541590f621dc1518f0ea2e322ac8b8541385a6088aa08c879223e18fa184c3091c99503e4558deaa3330c748cc4fbba67a3eeaa03d0e1080d500e22d890c891b31a45ec8c0704621232a00cb1716b62e5c65b53f5961e2d4c5c78cb69d030e647404d9f879e367a9f8c30f048209fa8d0c6fd234117b62f68406a5e71f3c5f64b7d919a3d2c5be87cf25e53c6e1df8f1aa3ab19148ea863e8977144c25d91b8a7bf0b441124e7b9cf623ba4ccc99911994f7675a871c9407370c00e934f14053c463fa8f10a7af01b410d8d029527452c549512d866244ac89683670436039c03953d18e62022439653c79fea0aa29dfc4ed28614e8e3c080cea7431ac49cec46f12194e6e18e89a6a6fb11bc5014dc39b860cfc0b089289407057c79780910d62280c29b80a09b8720c41518dc30e0a14dc3e5537191e223b4220880319c90fce9b883f2a6a322c445b8c769fcf22dc1928fe699d724bc9be8ceb1daa4aec9a8537d925e243467592ba819f1be406753758f1a25049a14fe580d22efa12ecfe526ea30ac6338c1926fa1aa435286a727f6009c12e86e30dd6317c63684ef928a0c443f0881d10bd09763538c75116e009c18f8c3b18ce332c5438ac11c3a1a9c63a86a90d4a4fec3468c73082216b4800831f116e26944e98acd14e20b645af8b9b1636251418885a91e2e219c401881d0f9a23cc63688d10f52111c32f8661050e0a2c4bb901f136613bc21e85db0e960d6c12e8236a6fb4dd4640489f913e22829bacfe5235e4dc635280690f1a4dbe2d48f5526cb014489c489f913e22a29b1c93f0f1a37e62d48df8a37f118c8df51af80d246ba9a8c82712154d2e189821720113f967f283f30c654bc654489a28c67251431952bd89c601ca7bec5a91ef949c64968819244f16a442e4fe587e632024b8c80d12e1212e45a8fe48067212c01944a5922a129289bc6bd24e13f6e0d98fda9e131e0c9134e6188663c22714c88f1cc110a62149136887724e421d8ef51b9102a649e80a91c5234fa8eec8b523b9176648b85d89b7b22e46de4971922e25c257ac76515e9365e3b18d96810f23940434f2d8d9e3cb2019d0e10065271e04f89c6963b115c58e4fdb81224af2784c06d1e112e363b08b8c92eb0cc47ed46d18da225d247dc8ad11f51fae37c87ea94bf1abc52f52e78ec64b9a0b1c07102c54b4e2f493f0a55f06cc9be528f867a4d42940c6eb25a53c760128f1ca3f725148fd519b863e466a931c931255d478633891e09d0701b47414dc39062370a87fc6ad21fd490644793f4a46f))) (q (q (ReplayFast.packedGroup 6 0x4b435388f50986289409686a7148a2ce412d88191212364c43b8b69267a0d049fc4b698fce2da442f4b39825a1a9c40c89091b2621dc66d8fba95fb0b3c16a849c94bf086c3964a4591163ac241ac14f26ed1ac63ba8fac898704b435384c3144a516c412890f0d62096ca1246b1944a04b43538afd09872ce441a93fb144a297c60c86b1180a0c942618c73006e31b4615812d0d4e30ec2d68a4504b6319c12e86eb15922fbc5388ceb2576071c8f688771bba200c5eb8e7f0ec6317c2d48f1127ae498c0394b39944a04b435380370fbe3d3a522ca2514892bf622d941895431f543eb897295332234235890c94ff007c00d801d14fd297e09686a708de057c9d0941110f2199c31f4a45825a1a9c6a044c3825a1a9c522890d0cd206ac99d8cfd098520d609686a7144a297c41a825b104e243c1798f14906b222c41a890894bf289409686a7238d291643c812d0d4e19a47804a25925a04b2501c1c324b9277e9818c3a8d6322343588ed89203209c08848fd88b635a247ac8fd03bd21660af91d4909f1bdc812484d925e4d32418c1e9049d1fae11882668d5f46cc80481e104ad18d65fc839b17c5140e0a783ea88e3222c40f910688a31c0c59843f3858a0aa21f2c88b191a09141f292b119f10f9612292c086c3181c5a3430b9a06085c03943038932127c88c919305aa09260c1843e825b00dc0968ee303bd04b601b8c808223223442640379c423a3476485c1006e20640888913025a11c452f412d806e2064088891308a238541888463237e21dc59c92990605044601b88191d920444096867124a63dbc4978248825b170401b8c9f1d920c2c096881919d24eec9fd430b825a3852124c31710bd04b635886af1d924ef401b830b025a3b242e093d4825b00dc09682490617494c31a8e82825b04b426b8ec90d621abc42c43039ede4d52124c12d09ae1ac401b8ec916b2487c8f08fd1011904b635886af1d92044401b88191d1a04b49d6867124a620c43f586351ede016474187c71daa424c8de9463214a0b0c13d8a44825b1abc76480371d1a28946e18a03109e451c5b040378b8200dc48983f304923854096830309ae13841f291930c7a19143389253062e240464943039d9250d41f9424987e600dc489830b060621ec482847106220d842708249232619c499092aa86c348b46448fb5093a127c8c983610cda2bf2238c6b10d5e3a34764946c87e73a3476480371226170423884d709c223d470a812d07ca18f4322867124a60c5c480850319822a841f9881f11f2022c24e849f13be2432480cef91c250f9627084e51d1a2ab477c83e491eb11c427284c71d923a3401b89130b821abc3588ad511ea3e7c1858a05060609240ca887b11162414338925323220c5c54c885f0f9a4384164849d09323ed41ca83cd1eee4984981934125ea149c8669255120247c254cc5c108e2139401b830b060621ec8c8824924a6222c56a88f51d1a3b2450281951f3e131c3af80890f224f3c3e682c91eee3f648f8930325ea149c86692551203089c71e930914c50c2e35886af1d1a3b241854249806e2b5412488f58d621abc27084d71d1a3b2488c88f522964d3c0469341153111c6480803712263a3476485c1275a19b4338812d1c2a11c44128cc108ca243492983171c1e207c12d887727163b5c95a83f380460fca866cc4f1236318276bc9130386127c1e68ed688e300dc0968e8d1d923854489850308e23be6a2d825a92033a3476480370d5e1ac477c830b9202209c1854ef9806e4eb447a86b11d1a3b2492983170ce2244c2e08a050606222c482948712261e0c3c88ed71df24f2a76bcf77122617c4099840b1dad3dde5f78c1918be31cca3290d29daf065498185271fb24bec9878b550c16314ca2e8bce82671274099849891eb18dc35886af0cda494c7468ec91226116c2109379223e335c17d830ba68233aa181c6b10d5e3a34764891319d6242c2319340825b23d47bb40379d1a3b242e08111025a00dc70a892f0606139426b84e10616464c1f2863d0c8a19c492983171c26324e1f98aa1219a1272525d26111350c0e1818037825a3b240888e8d0b8200dc27284d709c23854497830b07ca18f4322867124a60c5c70993cd15420fcc47c808b093e49fc486849d13bf21dc43d82ab05a24cbc1e68b588e4327848bd43e5925e0f94556859f1c26217418b8800861724bc70a85c11eee116c4879323104a19140af93ba84934b4c2bd4037825a3b240888e8d0b820924185892f1c1e11c440f8825275a191c33892530cda0c5c6608465121a21dc9c585c116b23b440ca8f9f038617c424f849d01960e541e6840b290a00dc9308c9328121f3c987403797de31cca32803688e324bc2e091ed149619c4929866d062e384c66043f382ba3302185c249025a3b24088892f08b60c2c487890d104a21ec9d69253084244449a7801f28c60124289430b8b82277c0b086450b3e0fca124ce15025b1c8435786b10492006c4138ec902221704238867124a618dc2f4830b125e118c42f890b21c221ec24e8499019204b47da45e3809e09ea088c779022111c635786b10492006c39084710bc51c861248ec90b82517c5ac44718046452c29d85a50aae23da124c6b10d5e3b249de847109c2135c12486b10d5e0234199947f25a61c84929820f25f1) (ReplayFast.packedGroup 6 0x205c37f87e510c215443e1413782a6190a00ec9450ef6205c63a8f15062a0c3c1378073003a006c2d08c3f0c1e09c40e58bc0803b3c5418a88170ef609bc0398c750dfe04dc00e875510f230fc8f081c10f862154138c607185e48ec36f426f8fca169c42e41379e2a0c543bd826f04e231d440b92271ede21540e086dd0dbe06c491d8189026e3d3a78ac77b102e3c528f5d11908b212728f0d21d2441475644782450ef612ca8e4cc2b0ca231228e3c8231042006a79fcbdd17863f641188eec9a4b1bfc410892f111629148bf85870eba3cfc0de44b38dfe34920eec8af13e2291c56083e907ce18a446881dd0966151c15b9014a38331cc74e8c74a37703b40394049809e01228dcc7832449466e0f0824ea30316bc8e8514ba4a644f265ece97197a2942514c1fb001a00641aa81731451451e85087ca99ab0f24027878b043251ac39f8cd51c3e21ec19a84d9289141de01e803f22f62cea703c8ed05da23c26b1c3cd1ac5332600d86ab2381321e60490db17f12db61e38ffa90af2364395855f1bcd1796239801a811f3bdc2f28856811b17ac2f785610eb5022e047808d0116006a5b0c76728152a8e3eb84171e9504661ac835502e60b0408c4a9d884a3e3a528c39f0462468a2bacdd3101e15d43a448e191722a722f3caa9194e08c41cf8ab114ea1d943a2887106ea0dc40cd86ed0e923c146b880fb01fa40a44a49077190d0aee0fd9061145509ee161827a850b1fbc470410191020a12024c5a9241d010e18c87911e2d00763bd82ba8037006c5b680690201006e00d801d003e040494a80490086183479485098f1a37f2142c45b080504e62d18f2482034fec00e801f00364e349fd914719924fec00f801d00362d8400e801f00360124021903902022db430792948203381c00f801d0036010c14285090202179c09c4509803a007c00d8043050a17a409cc1cf02710406263801f003a006c89e81010f0614243c88a5128860e941009021198e2ac45518913196133269fd801d003e006c02480430a2a16a45b04aa391361d7c00e801f0036012402187611992144c28a84e50b522a8c3088f28a28f007400f801b0092010c5b085a90ef21452888d03312864d0c7f4510780da0a7491e4f8f92763e3a882c5b70de228aa77ccef918ad43569198faf24a61bfc40b8cda8ab315642af86da9e5719dc79550d3865e4922867c0510a2d427643d887707864922849c58d0a29409600a85ee9fa3147c40387a69f7b250c7a94d619ac2226a7ddc5c309be17cc87087308b2f0f0c2cb4a9386f62a4a7d6c03717f6311c40c8a049f472e1c01b8ba29f2722bc7c94f9f8d261a3c7c9cc09006e2fea7bbc0730aaa17aa641cfa319051a1e03686869e73102c74e4f1985120f9a780cc33187a192c6184d019a02301a77ccbbf0c1a30f2771c60d17593b663068bb29daf4274710c037024b38840928c1e9dab3ef46034ec79f2631da746cc4318961f3c6234e299d9a30c268cc7771a3138860928f189b2739540394d41a89e386a68cc8871a3134c63528ba099e30174418450b8a1601ca675c21b00e5045e18e8a6314da329c4dd8d4322f6099408b8358994725046c74649a392312c62b86491859323685e86f10fb921463798a2a8d7341844bf46af83621ad225dd34b257909fe37b8dad191a09ae22f8ca28447013c1e68ec7063233c480490930386088c16982c505a244141354223809e011c18c83cd19e2402411f827f038601cc11184bb1bb213e426c85110d5e280c25081af030e04da357c851193d12ee1e680db19d509fe03780710b4a088c2718dcb1c521442096c319236504161e686ae808f0f3402784bb008e09fc35c827f008e041479981c3009e0f3409e80eb0efe04b4763801f23711ae63c891390a261564a39807284ff1e440828f33009e0f3409e80dd0976011c0e186b9009213e400f90d522724e5c10a85a500e5011e082804f079a04f406e8791079a013c18c859f04fe402428a81e109ee011a35cc20b219e007235ac6b5006e1ae267cc5630d0912ee1e680e703923d92082c79102090c3627b850e804f00dc01341258b5e16b46184105820a0f340278125012604240e18cd523020c3401291ba861b0f3409281c31eca0414084804f035e4e5c1b18a52824b04141e6804f024a3884186828509ee364c010810704ae34c2186ce21020a0f34027830d201209fc105824119f1049608283cd009e037407381251a8202ec25d851309ee0a149f88112897702ec26a919300e60c4c7464105879a013c3bf91eb1d8e041414284fb1c42145428980eb01ba02ec2c184d9097636b408941058efe0f3402791eb020a06bc0e1808b1eca13e407385150a2615648c9905b00e53b1e121830d04fd3ac64978d489d1b3a3413f84970702095a746c09501220c3413f8d9d092d38861e6804f1eca145428981c90ab2370e8c992c300e533e612b8095012233e26c9c0451a83044c13ec20b047a09f267cc2db19df008c0894ceb820a070c79c4cc194ca45440fd87ed1aba1b9475e8e49142a0d2c20c8a2b12e641843314c9f8dee33ba649c1f527021b8438d4c898b06163c36e4b39878e3f0a512c787248923d62d78c4c8d4f303c8978be4898730648cd8bee868311040e7925c84b724f43348ec6825b1bdc3ba83c9249221eca174037806e)) (q (ReplayFast.packedGroup 6 0x49be0d8926ea0af08ac82b529d988a16bc613468580e201b43428f3a815b1e340564d7797f216d45fd4ce3987e16d462649339da223d451545e58126024441b448b9aee338c48085e4815b122c6db8933015a3862064c0c90115338e67189f319e542c68588be89de7119424e410b983a0c7c5f940458216011247acef3182e22f4623485791ea30ba056c48b0ff63bdc05687e310ad379e223938890af388c8d7448b9266236446d8857212224cc24588a890af24cc69f88da815b24cc3c087f3015a215c43b88a30916236a42bc7f30f0224cc42b40ad92661e0405687f312661e044338e2f1bcd287617f82f110bd15c62b8828d138a2874041869d0d7d4a5e0e7894509413c463c18f10a527158c1698f6f1b96200285cc9012171473e1888463093d3f1e8e78fc689272184249885ca5132f543e78bd0a43b158c87092b0a3ff3a2448551cf97860e9c7ec8395128a2e9c0e7915924a24f9491d83170942127c870845f0036168474f86dca2f345e477a50bfa17e2f528bcc43723fd45661889178a173223470790ff217139860e7893b078a10d46a484a11cc20c5c6db8ef5220d452633c9444a27f1bfc89f454f87da153c3175107886a5112861c0c5220e162486c4cf991ba33e446d50b98d56006a19ac333066a022a409cef510250386070808a93e71aac4f94e898b1e1ad25ccc6f90fc240f24f9c6ad0035153e51089f2867f0cfc04545078b160efe0d8801a820f42e45cc810707620efc63a83bd275d0ec6122877b1d1249a40d78f73253a1c0c122877b0eae496400d830f27e251dc283941310c1041e85c8b99048a1dec1d89293252e153c7b98c752512041c9d750b98ef6223c1228701201b13e43ac4ee5927e227a754c85d10be168486c91590f8d360e40d881d0035279690e80848f6b430c46447ad910e4032264c94b099232d223bc7e10fca1f8c3e68803103a1ed440d8817107220ec41f883d0f66206400d81ab034a11dc22f87ad18c231a47548bf1180e31a463081a5088212841ca8d8317b227941e78c7293cb11046308c69180e2fc41ca8d8317b20f349e48c6918c21d844f089e514ca29d492a937d098e13ac2864d83863a38b46c18cb89d531b8c6038c771bd6306c6a48bd90ec639fc53a84a1078e27945288c729bd70cc420347ad9032205c3f187e10f66207440d801b0fca11dc22f81a5036620f441f883b10061f3422087ad18c631ac60486e309420e546f58c1d064a3aa46a48bdb0ec63b92754cc1d181231ac631844117e645245ed83cf1d5212049934ea99e8e42e48974deb903a206c90747ad9032205c3f18f6f0fce1f843d9881d1036006c3f2847708be1eb445581a5036606ac41f883b10061f34220845909420e546f58195239e3aa45608abb13ae39dc69c8d2711e633dc99786e3134e16ac322934f079e2fbc9a68c48a69f3ba465c8bc3179a4d363138ddaa65f0e545ff8c5f19720f3c5e84ea991561f347548be9082244bc46889170c8e41b46274ea9872a22ac41e88030f9a3aa499783cf17de104489788d12616191c90a532f90061f349a68763265d4d3645587cd1786104489788d1122e191c8368bcea65f1b8c99793f32687104455f532f94e229e44ea89e719723ba28e7c39518262fd45ef8ea918320f3c1e891cf178e2eb43b18e2d0462045a754c9150ec23aa26f5c83f10760694250839508b222ac0d9883d10061f342208d49078e4cbc6f5891526162f5c6029215046248ec99e8c2b1892317c71885af18324cee19290111fa54cbe0d281b30356191c0c6933b20da03b432447ad834a06cc41f883b1006110462d8459094230541ca932f0f5a35241e38bd318ce1d9c48a8ea99d5233da3d6cc1511561f345f587ad225e234448b864720da3142997c39515822aec4eb8d3919ee319c1e383cf17d62cf45e94477834a06cc41d883910061f34870933b20da117c997847711514d06620891718994cbe919840b08824c9c8c991192172232c63b8c4b18e6315c6308c69180e2fc4348839b265d42e65608abb1b0a34e447790b918ea31ac3b09394a65f1d8468a53258f8a16243e453238f8a1f2c2ab85388abf17bc2af85f09e37222478d5309922e1a4474d52c38ce2077a958c403284205fc03940e381c6022a955c5eb0bde13847f4911908053a0618e8e80a12b42540e84d478b8e351a743c2a51d0d37661d7832f1126320499080eb2326122427085f110f217142e18dd907154a6632590c31e614a565fe8f83182148564a29214a0931bb48244f5988ca118c00d4df58b8a170c045887d09ca37d213dc20904f63d62946d23b2519498e396872b0436139c039525d81da48f633d85ee8ad317142e1808b042615a23aec01b049e1d728a3c2d3043d02fe44080be95db1bfc414914715d93d3e37f855724423d3a914c87b06c9487e22c840085f348a417c920f88b2006a8f0cbc10742302278ac5c90b8e022a2b0cf150a1615842b1920f0786478469bc23f04161dec69b520f81ca17142f951ed911e4a7c94b51e181163c5428585610ac6170c2f5450b87863f0c8c9850a9e2b21fc43d8333066a1deca2484d70ef621ec19a833310fe51244408f151ace1dec18c887b066a0ccc43f944911020f0c8c984f928f61d4ca15883b094206941814f4f8f661d4a78ac55728f5007600e901c84e3) (ReplayFast.packedGroup 6 0xcbc4478e37238e1f3494f949702664a246ec9465073e3b543598d99065e0e544a2847d20ba32022afc1330abe37928b8d0cd123645a63e78c528abf0e546cc81330d663764a329289073e3b542af832f1132181c30582f1279e4174075840b0862464c8b484e1071617d422084610c8e48ec76390ab22e1157e1978879237a4174075855f232546f66f2860705e1409e3e787db172e32dc6324de598721f3c61a4dd980d23662359c13325124bcc1d2946512820e541cb90271da90bc661487cf184904ce1ca8bd902662fc41cb83a51daa51944448de482672f646cc81331daa0e7c123c06928c904ce6cc86b328ca04cc4a2930e82670e546cc86b328ca1f346ec8133021246f48ac81cf261d04ce22e935b111e0e24099809104a207849e7935e826711741c4832f236246f412382f1166204cc43185a52325117622e845f00354d6e197943c9bb352846cc86b328ca10e46ec86b328ca529ca514dd98b3e52846cc86b328ca10e419787cd294e4d6c30c8385280a37649af86771961528e61e859f1d8e0e543599465065e31bc3e6949710ba218c63480271d1a1a64a518227071211e482e935ea6b730f42cf8ec7072a1acca32832f0f9a529c43194a5044e0e2c23c905d26b5529e2c787df261d52962cf946518de1f34a4b885d004e31a474686992947226498054a1872a36643599465065e1f3444684611b6a38dc1c594a1012a2094a4c930ea94346c48de890f239e23dc36786ae9b33528476a8d99293e4a241d48da328c94bce9798be89b33528476a8bd9177e0e8c1d48bf128ca25046cc54a1a9422f641ce8bbea9434a241ce949f97761f3c5db549d928a464c24d8499039a526e18b8072a93327cc48754978ef2167c42e48fd925e23f250ec88b103e1dbc843892f231a28748cd5495a92a06a40105495818206a40114ef3838e3bcaa49d2db292323dc4f9548f8fee3a9a4fbcdd3101e27daa46cf730715522e3bf8026a9131dd4013548783f61c6aa42c39b063a06727adc31d073610647ad8d60a8ff12cc5b490a0a8f7032c2fa547792121aac7ac54738c8e43da388c1cf128a358a2efc7110bbd5136230908c9ff70eec7fd4ee3835e043274ac6b70115120e03284829c97078410e4d8f9d2a29b2241c069175a120ca3947878f0e36ea689c7811a25120e24189411aeb28946ba4afb8df6022a241cec91c96304c60a8c1d015a306c6d18bf515f6244c48b8c111eaa2f1c034848317be32ee3c68b6c89070e5c118848322f627846c7887920a12bee7aa8bc71dc630446d18c1d1826305449f878d11520e542d48bf504621d8c60680ad28da2bec5bd8069289a2db424184eb17be065465d917a9dc730340348ee29c9701a4725547398161824606486b83f621ac68e545b839e0ee424f536b815a516c60c48f5a6d623d2a36cc1b26a200dc6bf546b848a223c19d8392a8c711841db8498a8c30c642d487910086219c3f187f30ff636dc711945fa42a07342c7945d91fe1274180801aa8b7359c9f4448b911a122a65bc4a5171a32da13fc27f22b94dae01b936aa8af0c8c068835890d721ac43788731ae5029e05387190e2e07ec264544f8e021c0c05d54498332067c97550c1a25e43042165443926232c278cc325129e252c4bf92d51e31399e946947101bd32ae2f785c501bd32360168caa800b00146464117873a045a5bece6716f9417e438905e952700dc5495153806e454a6f3c8b31bcd50d6449808695db20a45764cbd8eca32f27e8c6eb1fa1435686a9350a85f056ca2b53999e2a4e628a5c5c12295326e01b93448b8b170c85a433b993603920b2c5c30675039619c816481170394045415582aa022a0adc15b0115036e06d808a81bf037c04540dd81ba022a0b0c1610115031e063808a8677171404540bd817a022a0b2c33b0115030e061808a815702ac045402380460592087c023021d00860108164821b008408641138042044aa15cbaf17662ad45df54199bea3212a09c0e90cf613942fa5411867e3aaa9cecdf528c133269ce801a88e7286c2398cc8a81335fc4644e259c4a3cf404552dfa5be309a9fdc4410935279699e89e482af055c04553f98e7e03841b35351a6a23d1c60d52a19e5e4a8467f53f38f9a14dc3dd833f0812101c220840b28390cfe19e833e8ba721bc43588c90ba61c5a9f8c563093612640c282cf00e52bb637f8b1915d94f5643b887f071e07b458853cf81d61222984c64b2611414618e86e3072e1d8c82845758ec608c44db89e114e22b34130819d25ce15d44e34d6b84620e5c3b18d6aa79b052465b4cab8c5618a40b484a719554f2e56688f0a0e7237434190729db70c741008edaa793116c24d515f910e457a6e2cdc506a94ef60d9944aa743170492985eb0bde4b3c270875aa15731448558c589ddf2ab42be804f1ddd399643f8e6527414eee5da839917f94e168e387569f3f2ff47cf8bf8a56b2f0461f860d18b105762e0815d0c8a4e1495a53ada59e17aa2e4c59f0a2905762e48023012605729d0c7010e06022a9c6d38d006e02b47d7539797da22cc5f9538d815a4d567cb935518dd445e20584048fff101c2f682a88ffb1ff477b87ff222d095617e82548a37111c28d5389862e0b1c47f53559172312a9a7c15108114d364128f5895c3147c570532f863e26a2958c67d1a7d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x57c3548e34a6c7037c2f84b0d88ba2c329a1c0250e0e11a295ac2d1030e01ca7ffc81d0f8a0a5c9724f1d988e194461447e98df23ffc3f493810e56436427184d9012a4294234489f8f1a250444f4de3865e3c7419a43cb8796077c8a580eb1bc641725b6c06916da4ad2108c21100e54c7e54980c524a52ae60758ab8a13f08c41cb820120a2427a8ecd1d918114c6e3e688d0a60b037c2f74ee5838e47aa5b6c78d16d906ae0d5802096db2db45f9878d1dc94bce1cb842d263632e2234c7c50f92162429c4467880211a4233801aa533235489c5289991220da8ecc31d134945a6443918d257e13940b281e11c3d43ee0458366914f0f4445350af88224662835c8170f8940ee38588931f6e1d8400e8c6a99bf337c2f6863f0c86161c00d4cdf82be337a7dcc4171f723baa813c8810bd50b3622e801b20b6090416649dd878a277255ccfbb04362ae42f8836709be0cd27ddc3691f760db27d2c0d9001a3e927e2d459110e17044414fbb90fe3eec19a4afb8dfa2bea7c0c64b263d33264f98cc88fff1cbc39986fd0df6372c3fb842302aa1ffa792c1eb047e09ea76ac2c908093b2632b89729cb3031c72c43f986020fe2763c5b522850446484811113e53abe0e3801a9cd34c145d4839d17b9298637f83371d5e42640b290f3054a2984a0b801b25c62aba713c91715822b3c7b089709bcb192c2da92990f424742684c58f0d5d18ee034824717fe300c6f28a4318023d540288bc50ec618ec60488050b52142481d84eb098e39a231dcf55178a290c6008e270c763b1c6844de5928223544a08c011bca1d8c7a98bc49bcb37947aa8bc49bcb30046f28bfc9d8f120c0ca8bdd072a4d0a6f2cec900c230241e3891717ba3794532940a9bcb2b346f24e8d89d614226f2cffd17f115ce5668ffc896f15cc40a427d809e09f42d48f7d0a2e12dc06e9437027934ae2c6883685d71d1c175874285e30ecc82e424785e24bcc45f847d28ca091c2c1938d294252948b4878d00d23b246518d2b293e3b1c43c8f551bca3b54944813301f608c48bd89e11cee4144567868b11d90bc645f847d26ea5192123c8bf08fa51949ba82f1117e11f4a32916903be3a342d78651271a528476892f3048e3b1ca51855f0c76120c4ac831f20d518ee44289410c7627cca014247917e11f4a3288e5048e157c3c688bf08fa519417889410c2622a41e8949e848f22fc23e9465048e3d547924247917e11f41234f25917e11f4a32916912821f34028878d0b524d8c8ec885d1f9a20da2c1c8bf08fa51942c1943d0abd229618e82010aea28ac2d590508b0722fc2c18ec70d2637922c1c8bf08fa3b24a3244b181be04f223ed0af0f9a11f42d494910f9a45a44a285a921f6528445f8df10266226c5548d390b06014423e868d11263b1c97f88ed10064d2442e86190622009c74684b105e248ec36f9141039a006c039858b1e4911f645f847d006e4d542c1949f128a52848b487cd0b5243ec6f8813311362aac6ae88a5062e409a452ce15128a506c00d81c7114a3bca6f8c94506323e0223ec94511265284a5291691da21f3445f8ec725fe52ec944813324c2226c5558ab11552357453a8d39160227dc2d494ab062e18644338803004e345447787451cfe3a346f8822f08fa014c32b8fc5140152ae2c1949f128a409ea5f94bc9be3224c3e6819f0d3a23bc7468803004e217223ed1691da252945808df1295611f4813928118b952fe91d8dfa9f0316a47c054bb8b5252ea7b3c6571ecd52968b494a4a9770c644a287cd1f01160e4a287df0f9a160c483d4b913e5160e3e69169128a073c2c1868d29760bc4a5088bf1d8e4bfc48381331a2a200c2d486df0c3248ea483d2ff117e3b1c3e69169128a073c2c1868d29420c646b18e9f01de110422e81b311e23b5400d8acf254a36142d38d0f23260e6c97945838ebe498487d8d632266160c1808907106d12c62d78651294252ac45f8d39140e23b44788e07013218a440181970ae6010c23e8133096152ee3038de4a94322fca509465122a3b1c8b894bb062227cc18b89130b521f7ca4f86d5247652f630a82f0a97722fca509465122a3b1c8b889130f9a506ca5c89f30036071c36e88bf294251942d49170a97316a447b54b78036506e2d0941aa96b17f43a354a1a87a5282a59c763063a08041aa89d913a629d465394b19cfe239c65c54a18abe22fc48b94a09adf0c746b79198a2d322fc8b49465128222fc8b488d528c952be49691bd9dc227cc4845169a15e1de48b491bca95b071c4a288490b4e47aa6ecc6ad1bb142be2af860b1bc932760af8c9c8963014c32b8d6102d618b431584b10ae61e642928b5b215d52ae3ec87d518b952a6234942ea83724bca0d54a790be3e1441b54a598b61f3c632543d948650f47aa805112821f343c685a90a124d942c6885ca1f71d7c87d9260a87b224ca1e54a385e218146f254a19d923b1aa1ec8bf048d45a63e68b25038e25142d488670dbe366618b923a964b25148e38b251b313766232927e9b33471c00d831110bd214619388508d67471c430455fa2d2313a23ec47d18ba1f6ca00447d8fae1f3c9fa4133872a366409992890d663764a32839f1daa0cbc2af888f1c6e471c23e8d4d24820e2c00d824b286e1c048d5447d8abe366409992891bb251941cf8ed50d66) (q (ReplayFast.packedGroup 6 0x227a313d45327790b8e14181e91d5a0f9a00bc0170ee2290c1e989ef13aa22c4208831f068636947aa8069162634441ab81f5019639746aa8b3d12f2310c3138b531dd23c1c22382e3085925e63c08d1310ee21e491e8d028c4f41248258c5b17323192171c9d51b4a3d540348b1306ae02bc0b481f7019607d46908d5d00d6253c32a89c111a21f343ea90d105c60b9c1b88e77159e23cc3138a2b0dc240f472e89789aab2754208831f16260d5c6888d2107a627bc6ae88b1178a2e9c5998bd3179a3c1c22380cd209210b415981d7202a252432a89ab11a21f641034b13868639a45e28399174d005e4ea84111cce25045898c4f16fa3b0c6aa8bcf0f1e005c6f493ba9aab0e8c1cb8bb5202e2ff25bec2011bd92c4e4a08d750ee124ae1cc8d551f051eb603f814e8ee327546ae84111256077c58987710f5a2df44acc659122e25625bec941189e13d48af8bfd07a250ea3d6c9411aba2c4c385892b03be275420888bf1aae1bfc3d6891716f9355e49581df1aba1ddc3858b13110e355c48b8d9f1bdb3d545e74d9f93aa37b459e47ad910e1eb46cf8395167a2f3a6abc411117e0f5c8978b7d0f9a205c78d4771962624ac0ef888711ca357420888bf07ae355c89787cd0ee21c2c5be86ff102e25043bb8f1ba8fe1f123b8cd5d082244bc3e681df13aa30943b886f70e5a07d4761839523112c4e4958a4303bd24ae58988e51aba22c420888bf1e36192449588d112b2245c6ab8b4f161616bc80d8c4f0dee42d278dca43162723944ea8d5d08220c7c589911b1842310c495894324062ecc857899f17f63c6c5e652038f0240ca495c8bf0c9224aa88dcb1313aa0c7c88d8c25184e1e0427a8bf70a36308c8198baf024a0e644708d11185207d45cc511b8b5e400437090b58822357455a89130ca242d44ea911b1b462ffa88dd19900d22eda85acd5d082222c446887cd13aa1e0439681f51bda3b0a589cd5d1162104445f90b51626309c5ab8c4525be4a74468901b8f9e1f643ed83d313de27544588411063e400468e86e70e1e40549bb901b240542d6458831f0dc60494515492ba6822562414d0d90bd51df637f906a87a70f4c5bf877d173627544a088291a223d545b782011aea2e3a414c829174624ac5c58e67922e3d5402d492b9b4a2ddc034839916d520a6442892b1b3e2dac1d18b6e8efb2754208831f1052032c1ab8e671226245448d8ba30efa2e2a733c9d508220c7c41480cb06ae0e9c5b5839b16ee015c029807700f2015403a8e6727ea0d6c0fd81f5072a4bb45b7889307a62dfc5938ae513de3574458912f119a39243e682470e1e191c5158319216a2e1c311906113824dda85ac37b2916037c11e82789f7f134c5c5482993aa015c029807700f2015403a8e6727ea4bb45b78d5d11620c7c41487cd225e244c48a891b17463e8c5c58b830b6a28ac37086e30dca2e4c5cb8d250ef6222c6ec944b211920a64ea805700a601dc03c805500ea399c9fa92ed16de22c418f8fbf170e20a41cd8b77170616d451586e30dca2e4c8ea8b96905335747df8b8713aa015c029807700f2015403a8e6727ea4bb45b788b1063e344441490ed145520a6371870f0dca2e4c8978b97122624545d188291ff71dec8994fbf87a62dfc6ae88b10822186c2e08fa3122a3efc4664e6791260f4c5bf89d51aba22c4208831f07ae3fec5c38fa30b82245489788cd0f9a191c733805b291217bc065835b03ea4f4439986f925a5399e6ae88b108223fec7d18915119a191c89787cd07a62dfc5c385c1112653141d283a716de2daca4490b52236399c72e54c587a62dfc7fd8b871aba22c42088fa3122a233432385c11a53275469454c3923634ca7fdcffb21db16d45c14ffb87a62dfc4ea8d5d1162104418f8ffb225e244c48a891b17462e2c3be8d1106ae07d406594bc9ff722c418f8a2b0dc21f341e98ea716fd1df61d2839b074e2dbc5bb8b6b06321184a2d43d39aba22c4208831f07a623444ac877d173624547d185af145643b45c78ffb0f062e3a876c9d51132439a7fdc77d173622c418f8d5d07a6256448a8fa30b5e28ac370841111a21f344ea872d03ea2264761477d8efa2e2c30987dd80d22daa3bec77d170e16bc6ae83d3082222c4468807900ee01d402b805300aa0c7ca61905511c228ac3718b8f0fba1e0454690331ff643b2a61c77720662dac7fdc60917051df66ae83d312b217344ea861b03be3e8c48b8b8b29861ddc06a903316d50f4e2e689d50cb219445c58b871bee2e6c0ef8887298603545b583d31a262e3a1e9c9d507a62dbc59e839716ee1df47fd54c38b9a077c03c807700ea015c029805508220c7c1ab835b072a46249fa820129833d545b741d98e1e0762a5ec4e50be217d443e864726361cc2a55c54b0a922342a52cc4d18ee48cca51c6571ac1528649e8feaa93f0c444a281cf252e127c87092a49f4f13647d34d5f9abe2322a48c4d7014617c2a2cc2c502c20cfc203427f8eea0cec13f53e796da2f6c1d28c74a7332db463a4ad59e2a4e6456a8642a6531dbc0134cad82be32b2966c40f26ed41ce19793289d8b115c966852f15f1397e04286b50c79333e19589a491bb237472f907291bb236466788dc894f25544b9899d129e129c76241379e2a062c0c381370a6e0322920c88f24824f9c1c6543d8cca) (ReplayFast.packedGroup 6 0x225e6aa8c488d8b2d7c58d8c968c6b2a144f788b116be2c6c6248c0518ce412c0a4814b202a3c643ea8fd082230924095892d11ca005c4ea8411063e0d0c08887a510f2222c3628c3b186e18d45648357112e3b5a362c12b125a1e944458017006e0c7c3628c6712f23122362c12b125a1e94445887b10f2044401b88e513aa104418f86c51dae35dc1cd8357112f032c44b89f311ee1b242f74897925a243c7ac941b0b420c5c242923b0db51b16458831f025624b4088879513aa2b2451586e1232230041cd8d1103ea1b123d2d477121504464468110849304ac01b801707a627bc4ea8d5d1162104418f83d70492225c6368247188e2d6c58b8c5d0f4a4bb44688d1117aa195432b820312e61dc4499877b1bb22c9244bc12b125a27bc40c88972972526244bc44108c610b44f9828322422422124c12b125a005c4ea8411068609240fa8ec31b4a1e964968c6d0f4a0e9c0e78bba8f4b0d0c63683a507360e9c7e38c03177611846b14249825624b4124846508c6006c4f9941b0b42164e24286dc849304ac49682491c2a2134487882514fe0aec39683e590ee243215dc92d038e43a2124c907025700dc00b89ef13aa22c4208831f05760f94489889f18aa313c12487a50256314c37c8819112e1f1414183e708823484426412b8f4a2754208831f002e227c62a812b179e0e9468881f720820f9445f82bb189e09245858b4f006e164c1e98d5d11622e7446887d50fda28ac2da89de973b2c2c5a783d313de0c7c32a865712e6421c3b88ac918a11e9644f812b179e275400b8c55074a34440fb90410576313c5858b4f006e0f942c988bf07a6288c4f78d5d1162104418f87cd0fc2372c4688f9502ce19548258973202a1dc41f48b79159228ac22085270f4a49fc34686308257005c44f8c550576313c5858b4f006e0f942c988bf12260f4c4f789d51aba22c4208831f0f0a0c64095844108ca1184231842d1bb64bd4794814902960e6c2b38f851a221f343f081d711a23e548258f18825722fc00b83e50576227c62789d518aa092401b89131aba22c4208831f068604ac1ab80cb173a1f3446886470c9213946fa85f2973b0c643c291331f0a32cc4138f291846280c670412b86321e14489839507360e9c140849f25ea2ed409581c9173a340a124c913082222fc1a183d703ea3b0c1d2839b074e3f1c97a8bb50632085c23094630492358a44fc017006e0f942c989130576357445884110686246c3258c5f11a21f3444f8d9f18da369637c88190f8a2ba43c291329b3f357420888b1002e00dc1f285930c96234448d8913063e1f543eb8da5002e00dc1f2859312260c7c2b38de90882367a6f4c01716362d7c1e989ef085a376c14481472799227e6ae84111162005c01b83e50b26192c46887cd0576246c62f831f113e31b48438d549b4b4aec6cfcd691aab319c4bc8c3a913f357420888b1002e00dc1f285930c9623443e682bb1236317c48986f9113e206442687c31a43161c86c873099671e1436148299592319a2c9cc49123631021f2c2bb006e005c4ea8d5d1162104445f831f225e23343e686470c923bc47e7892f07ca20a46598d1106ae07d48438c451592032c2c94cb3806e0d0c1d2839b074e3f1c5fd8bb30f0a0c6423091331f0a280c413900690533574458803707ca31047b48017082223347e782bb1de222fc3248c471a4220a437c8b071aba22c420888cd225e15343e683d313de275418f8d1106ae32cc15f80b109ce137c4b78469132e4532690c2bb006e35744588411119a0f946208f69160e005c7e7912f0a9a0f4c4ea831f145620a47dc8a8e90530e6c7d643e5925e00dc00b8d5d116210444668fcf05763bc445f8649225e1f344f7831f06860f5c6998829074a0e6c1d38fc717fa2ed41f2888d18a23c042da8ac91a423e52414c41107ae35746998b0b169e22c44668657225e15341e989ef13aa0c7c68882bf12e61dc451586e109ca32ca3f6c9ef20961e7c6aa47718c4641840eb8b788b2716ac2f742bb925e00dc3858d5d002e0aec6248c41123644bc12388191162104446685930c8e1f344f7831f112e1fb4220842d05061f1443b87708fdb00dc485890f10f2161c41442bb8e16288c4f78d5d1162104418f82bb12261fb448d864b11a21f341238819112e146444f890b249a4204769489f863e104445889ef1032225c01b801708824aec21685330a520a0c3b8887708d1225e3e387c3050621dc74783e68fdb22fc00b82bb122600dc4ea8d5d14ca22c42088c551b3e234444f82031d860e6c44b92f50fda342c2308f95211a149a44fcd5d082222c46cf88d10caa195c5858b4f006e0f4c542831f12e6227c7ca86e514561884830828b0f5d227e5858d5d082222c46cf88d10caa195c1e98973131a25dc4e2896f0ca2005c62a8b4f117e0aec4f789d5063e1e5440c8a0525ea0e6c688835703f63e948308ac7113d367e00b82bb13aa31549768bcf12261c2c3e682471032355e3c891329aab40541f542bb806e1c2c00b83d313aa35744588411063e0f5c89788cd1a5e34cc123854d1f9e195c585881925da25cc5e7892f16162d3c3e689d5140a44cc5fe875f07362c1487382ba9a4320643b849798b6a2b2244fd0bd1455076615f929b03b11dc6484890b088206cc21686b50506161c3e34017802e))) (q (q (ReplayFast.packedGroup 6 0x44400b831f116210444ea8ec306b6032c05882b7117e4c9c489839507ae20a4602839707322f5c5de8319039e127c99589e9173b06bc93d49e9977a073c18c849f1b3a46cc5de4829863e22c400b811108222754761835b019602c415b8c5f18ea2d7c45f9327122600b41ca8d5d14ca20a45eb83a3177a073c8ac813b0212006c2d08b9d19621d7c323915111a231b43e68d830c324cf491d89e8973b005c08889d5063e10441ad88bf01624c9c4588ec3056e317c4148bd707462ef463a8b5f122600b41ca8d5d0b4225e418b8cb10c8e4cf491d88d113d331246158125203525e60e78121252d20a60888017063e22c420889d51d860d6c05882b7117e4c9c35e8913005a0e541e989ef1aba29941a183d7063220a45de80d501a627a453f85a11f0a21943e68979103638c4468871d088231b451594ab085a376c1438b758c46198a53fc31908ba25e46f849e9a9161dec6248c670dc629fc5154829802e044405883190822275476188bf264e244c1ca850392a6073c94b845d0f22048215bc8bf264e244c1ca8343074a0e9c48a8fc726fe2f0418c8953039e4a5c22e812129161e143bd8ce318c63f8463541218b423e144328f8721c241b2058c9d5063e10441ad802d1d860f4c4f78d5d116244bc466854d02ea048438580b1056e2554547899d131e140c1d38a2b0f3e0f9c1f58197015e2e740a7450387a635744588411119a44bc2a689d5063e0d6c01681210e1605d415b8a8f0162044400b89ef18ea20a46028a2b088e140a414c31f002e02c41e98d5d11621044466912f0a9a27541ad802d02421c2c0ba82b7151e20a43e689e9177a03547f18c2a93d304541b78111002e31d46ae88b108222334897854d13aa0c7c1ad802d02ea0f4c15b8cb513d204843858a8f01623b0c1d586499aba44bc00b89ef11620c7c51580870a071e7c21642b793aa0c7c208835b1aba22c446685db056d0b8e1a183a51f8e0e6c32442b793aa0c7c208835b116227bc6ae912f056e0fac057814316ea065c22087d70162048446681750f9a032c7618395117e0d0c1eb8503074a0e6c1d38a2b1f8e03643708989132e053c30d8d3305c619265fe871124cd0b8e1718baf0c92254e18c8951928a516a171c78507ae0b8c396872b041a137c07280c9286e01145da8bbb1b0625147544503802e30ac6ae912f0f9a048400b87d718da0e0e37c8ea68163275418f841106b6357445888cd02ea191c89780cb1d86005c1e989ef0baa02c41c182b716ea0fac0cb8623029e266c4c680d9074e261c6244383816217542d581750c8e1534065802d12aa263c06c83a70bde30aa090c9d5063e10441ad8d5d116223340ba802d1d860e0c2ea80b10a06048406c47ad92aa267461585ab0c8e050c3118663029e312435e818f0c7e38fc35a45039aba22c420888cd225e153408883d313de0c7c4c4898f132e255469782b716ea318c1f5844b0c46053a1c1c9d5063e10441ad8d5d116223340ba912f0a9a00b4761801707a628ac28183a7019a2d7c62f90bd0705140e458831f1456357489782470f2a2754208835b119a05d42a6802d1d86044400b83d313de0d0c3d68c5f16a6318c54783a5276a0adc5ba8fc723aa0fac62d80af0dde1bb44a88953133a263c4e28503173b2ad406c47ad9aba22c420888cd02ea44bc2a6802d07a627bc18f8d2f1a3a25544bb899d131e27147d293770ca21eb2171c87d10f222040b2820d05c64bda595c6bd0cc524ce37c93d08f5b35744588a8b0822233489789ef063e17540688a2b029e065c3d645038892112c59585028f5b10b46ed87ad16551dc66ae88b10822233432b912f0a9a0f4c4f7831f0ee224ca58bd0d1085924ce0ec8a2a85770f4c6ae88b1082244bc466865705762a82421cda714551fb66ae8411116223343238d28857715341e989ef1162104418f812b0ee228aa0e0c1650bd504ae45886f30fae1fb2088c8430382357420888b102221f344688647025624b445f831f06860f5c15d89f308c60c444bc8395126529fe2da8c3a92f3126496e8302926716ac4ea907e8577357420888b102221f344688647025624b470a82bb0abb38542ae48439c4207022aec8251d5e41b20e0c8b1063e044451583d70256357420887cd11a207044968037117e157442192df11161e92421c6eb0dc63c743f08c250ca2310a2aec8b1063e044451583d70256357420887cd11a20704323892d1086157470a82bb921e119415d455d925a27cc2ae89330dbd258e3718c3492671b440e68dcb1da115764f984630aba2154367892d15fa01cc7f885ef120f258c0b248438256210c4f98463025624b46b4484382560f5c18f81111aba104445887cd11a20704445892d12110aee5d0801a8493319c44b8c6d14561f843718c5e8383191c49680371032207c4128827107a27cc00d86db0382372c4994111806e005c18f82490222207c44b8111104a209c00d84651086044441288270036207c1248795025624b401b89d508220c7c1a183d71266071c15d81f51d860e541d2849f06323f1a15dc92d104e27cc1f2882500360aec3964843822209240958825104e006c0e3892d13e60f9401b88e513aa35744588411063e241c6bb839b1a3e3b5c2d5879507360d5c0658842920f04ac44fc92d2171210e36e85ef1086191c396824711a1) (ReplayFast.packedGroup 6 0x7d430d86490e1e32cc00b88bf26160972324c61b016635744588411002e22fc124930b119a192412e870f8cb218545da425d84ba2eba324cd5d002e22fc124930b225e091c3ca861b016622c420888cd0a9a02c415f802f07a627bc4ea831f0b9a192493383571eae25544bb898f138a09747d246498b9a357400b88bf04924c2c89787cd116210444668647048e0dec059805b2916186c18c854d01620afc01781f507a60c7c1db8279047a02ac12e8b2f176a2edc7b481fb0e1e25cc4a78a2b0b6e2ec212ecd5d225e22c420888cd0a9a02c415f802f07a6275418f83a71eba185c33140b39aba005c45f8249261644bc4588411119a153432380b1057e1f3401781f502220f4c4f7831f177a3f3c62a861b105225647b48c2b12ee271412e8bd703b20c6451580b3180a0edc13c823d0d86317ca3281fb1c920dec9bb80ab0f5902ce058802f1aba44bc4588411119a153415f83d312aa267400b89ef06860f5c78380b7029e02cca24892a84bb0d0c12c8f228493005c12e8649177a1fb412448978fc224ca3f6c017082222c46ae80b103ea080462f89d5063e267c1d1835701962b1c7ae83d3112e251c624865511a21f343ea87ec928f30ac3328986912f080462f81fd16be1af401781f51aba01ac44b866311a230ec8828a8e912f41248258c67210631b2124c0170c922ef412488bf06860f5c5eb8947180a0e6444b4947928a0edc53f48978c92005c5de89d508220c7c1ab80d5158e3d745af86bd016200bc1e989ef1aba22c46028f07088e10b40eb82b3112e23444a389730cc626b44a78623040e1b9c51549479aba1044458831f002e02c412e864913aa2ef47ae8ac713de30147838447085a075c159889711a22f5c18c834307ae19544a3899b029e512407c8e77159e23cc4018f16928f2d7c01789ad129e081c3738a2b0b6e30ea44bd4bb17ad1fb68518c6c8d7300bc4aa897303b226744a78a2b0b76053a324c2490d7a27546ae88b1082222fc1eb8915119a0adc3248f570c6919264a28343072a499c53f8fc68c6b22c418f83d3016200bc6ae8411119a44bc2a681d9145616ac15f86bd13aa0d5c2ea866308921fb45a142b78162357448a912f057e22c420888cd0a9a00bc1e989ef13aa0c7c9769435074a376c1ab8f57151e19242ea8b7484bb1af4058802f07a627546ae88b108220c7c3af825d122a44bc466854d057e0adc9769435074a3d5c6878a8f1b0a431a15bc915002e0adc5978ba70892522c5d944498162357489782bf11621044466854d005e0f4c3b88ec8856f02c46ae8915225e0afc4588411119a153401783d313aa0c7c1d386151eba18d4331897300fa1dc212ec01713f2005c05882010d71092635e80b1002e357445884110ace092415b825d11a211246248829a652522c9d58c5e8893005c5af80b1005e0f4c4f788b108220c7c32b865508920fa45bc82b3203d112632a8657002e2d7c05883d311620c7c311814b08922f5c3c2877b18be319c101894688932d7c017820100d6317c3b7904918cd09764a285a104921af415b8897002e2d7c2b38093118209746248449028e20a43ec86b98f06317a224c0b1005e0f4c51189ef1162104418f83e916f223a4225844903ae1ae4315482981620afc3e6801716be00bc1e98828912f005c5af8567012602c401783d31aba22c4208912f119a1f342a682bf04ba312432b8829a03e37a46368a8f1b060804431831917ad0ade3af8567016200bc00b83d31aba22c42088915225e23342a682bf04ba0adc2e68635165e2ecc15d8657151e25cc10087708c6b02c46ae8915225e0afc4588411119a15343af802f002e0f4c4ea831f074e3d7468786631562293453a844b010e407c22481d916022ccc3bd9054856f02c46ae8915225e0afc4588411119a153401783d313aa22fc18f942b074e18547ae8d0f1686308480f8a4c84bb1f3499480271efe091a124c5a1128a357445884110492245489788cd0f9a191c42e858f0da909262d08945016207d400b89d51aba22c4208831f07ae2ef41248c2b01aa267c857835717ae30141ca831904f2219c12287cd11a209748e44249802e2ef42d08093128a02c40fa83d313de27546ae88b108220c7c1248c051e0e111c1cc8143085a075c15982b71052317c59e8bd706322a0c43388650f9a206c8e388d118da191c3208634856f25142c58f87063201446fe42498b4225140fa82b717ae080462f88290d4a163c624885d187616d451582490dc2223ca2948298b4225146118f850e660c5c273923b242a01ca15bc5a1128a0c641db8f8704f22194122881b2632225c63640b18222005c4ea88b1082222fc18f834307ae3b0c1ad83950162244c99382b7105227a45de839901aa0e8c6028c2b17ae0c643c28a7f1f0a3e1c2d08c238fee372c91d921493d320a40888017063e22c420889d51d860d6c06580b1056e22fc9938913072a073c4f48bd702760e5c60291590212006c3c188b11aba2e762d087df1962163c323931b10b927a645f8111002e02c499381cf10520c7c458841113aa3b0c1ad80cb056e2d7c489839507a627bc6ae83190f0a358c4bc8441085a376c0b480af13d2006c6ce830109de520413c885f18da08343e68287051623444218c2b02ca4a0a421c02d0cbe1754421897293d3073c5ce8d629053)) (q (ReplayFast.packedGroup 6 0x28ac53a834b06462334a5288cb0caa1c5465a896f1522252427693bf096a0bac25b41f799c602cc61781fd03ee2a940fa88bf2466318c43d81d70492131c38d8a63134a042c88c9358849330fc0fe88790bd617c491d92b5049209761de81cf1c1a0e1482d424996da4e9463a41fd90f236220fbc87924ba08540ecc0732476361a0ebcb6d17e64e548ec8aa8829f21ec43c840b082230740ac8cde82571e2c9228125985e02ce5b6889c816343cc54940a591ba3c0a017c64319be14dc19f4017928a16a43c184e510ce0c5c911400d9b961fdc9dc40059162104418f8d5d13aa005c08880b103ea01ec63a800d17b64f9c976835718c6032c0028ba5024900164ea8411063e044403d800d27ce0d5c065801718ea2f6c9768c63016207dc8348343117e3c8c5b3802f03ea0f4c5118d5d11620014052897320c228ac05988d10ca20496a5e8c2e816704ac54740a58c3625149f3835701960d0c32a88d10a8e52f4617885726d218a434687de80ff15f486c400593aa104418f811100f600349f383570196005c63a8bdb25da318c1a188bf1e4602c40fa8d5d11623134002807f11a2197c052407f8faa225c6384005822201ec4ea801718ea00345ed8c4d08220c7c9f38357019602c48348343117e3c8c5b383d31aba22c403f88d1000a029672e8c2e800b00bc4bb8a8d12de07dc83280d114560014035407f816200bc4ea8111002e01ec63a800d17b641a41e98955133a25dc4e2896f25da318c6269329068622fc79186bd08220c7c9f3835703ee2d9c4f788b10cc641940688a2b00d6210c3768c7126ee31ac3f0814f031e2c92006c12501660964088801700f631d4058802f07a627bc6ae88b1082222fc18f83d718b24c9ca61912f119a0afc2a6895503b2267451580a500fe00340eb8dbe824b044403d8319002e31d41a18945024a0e541d3937f0a062f02092c11100f6005c63a80b103ea27546ae8a651162104418f835701960c646f8879100861f3480488d11782191c06a8c2f297a318c2fa9141098e471c92a8c6a81e737c487090f68167044403d801713de27544588411117e0c7c0598913264e0c6407983570bee05a45e0834107d103ce088807b002e02cc18c88bf264e244c63a89ef06860e541d3937f1782254c220845d1bb625e40a3948b189902ce088807b002e31d44f789d51aba22c4208831f068623347e4816d1eae31641f483a726fe11044a98bc0814b35744588411119a02c44f7842d1bb6075c311807e80f702c40fa8111002e22fc059807b0492244c993812517ae0c640528c5f0f0a4022052c9ef002e073c5eb8d630882376c0a183cd06324a5c05881f51aba22c420888bf06860f5c38581fd014a059c0b68147087e234462482d528ca20a44bc827910be11746ce83f9102e49ec0d992431a8a03ca0fec9ef088210b41418ddb002e02c40fa831911620c7c05b814b1456312437086e51c621b8c4148c6d284a1f1463382791b3a0b5411f8f1513c9029605889ef002e073c5eb8d63088210b415981d71bb604445af83d31aba22c4208831f07ae07f412e818f036609d405288d084eb1f6435c425d839e2f5c6b182fd079a0c646ce847512f20e0413a813e83fb005c5eb812d879a04b2092c4111aba288c1e98017016207d401780b300f6092448988bf02224c9c10081fd13aa0c7c12e839506ae032c4f783b9180a3c1c0b48447085a317c0e78b5f116216a43ef878321ee52f4346864711a21f344338317267a312409286291c72151c547425d802e044405880b300f622fc12493270402317c0e7891313aa35744588411063e0974602839706ae032c09d85a90fbe1e0c5ce90f7293e0efa12ec017016201ec1008c5f0f0610444588d5d0166005c1248913117e0444993834307ae073c45f8b9d21ee11744a8861f0935092600b807b16be02cc058802f07a627bc6ae88b1082244bc46682bf0a9a092412e842d03ae0adc12c8201151e1e7c058802f1aba44bc4588411119a153415f83d312de044400b88bf063e0d0c15d8a2b1e46419459542b79aba44bc4588411119a153405882bf005e0f4c4b9801716be0c7c0ec877100fe28aa12ec0b1005e357489788b1082223342a682bf07a602cc03d824912aa27ac4c78017022a275418f8447010e07641d58357145617547c54249802e27bc4ea88b1082222fc18f834307ae059c32e816d1eae31541f48395128a073c2208d1a80f702cc05881f5002e27bc4ea8d5d1162104418f8343122a233403d865d0cae05b47ab82b707d23f1c220831905c62544620948b201101ee6ae8915225e22c420888cd0a9a02c415f802f07a627bc18f895512e625dc4ce89ad138a092402d825903b228ac03d844900fe00340eb83e707d6112c0a7407f8162357489782bf11621044466854d07a600bc4bb89c512e626b44aa899d13de0c7c1038e4926ee02dc0a7807f032e2c5a03dc8b107ae001c03d8009169e081ca618e4910690926058802f1aba245489788b1082223342a682bf07a625544ce896f016627bc18f83430d7a25140e782b703b218d45158fc71ac611042168ddb03ae02dc3118663029e01ec83240b3802e357420888bf07ae092498580b300b6096412e86491a662d3c22446499766185c620425d8492005c45f930b0166016c6ae88b10822233489787cd0162) (ReplayFast.packedGroup 6 0x2e7c3bc86ff04b20d04259805d214207a4127838722fe2e8a1c3c779054e2e7c20583410966089c1c08d71156226dc6ae88170dfe0e145cd8fc5170e0e1c4898917171609bc88c43879e962ad43e68a6116fd0e161d2891507b90d061008386837b205c5b982a7173e1de437f807900ee01d402b805300aa0bbc9fa8201037a0d0420583850702089c2598387910e222c4478b9b17462ddc3b3891516090e164db83d316f6108c66141bd80aa015c03a807700f2014c3bc82ef27ea0a9c5cf887b1ab612cc0de84bd044e0cfc1c08b7b000a26da1a0c05500ae01d403b807900a61de417793f5102e2dcc1538b9f0dfe0d041138381136e288c1e98b7b080e06f40a185190f8a3dbc1c2815911162e1c9198ba3170616d434c8630870b3dbc0ac8f4e8703080404f809b04be0e941d187dd17350d0602a805700ea01dc03c80530ef20bbc9fa8817044a0a9c5cf8b730dfe0964259875703e621e4443888b111e1f140de8b9b17463f643e687e51ede488425e8767115624546af815705fa191c66f8b7a844b1bfc12c8ae906820894169906a8683096457482ef8dfe1f8483542bb9a5a2dc215bc5550f910a9e3bc893b052f1bfc40b87e30f8621742a88d3f1f1d0a5626b85f083ef2e0c085c60f0c0e2dfc0758b6a81672d2c86d8b46816331dc977937c805f2db463a802f275d025e2f984c7192500be017870710fa042c15b837b260a0492017c09702160adc1bd80b1183a00bc5b68c75052a2fcc0028aab03ee0a5c631903b11364e541ca80e5024a1704590845d22ba2e2480e80b318d50a5e10693d083ef02c460e829517e60014555810b16da31d40fb829717820e9c44d89332076318a14bc1f70162307414a8bf3000a2aac04b810b056e0dec5b68c75052e0a9c3af903b18c612ec39942a796da4e5480e94371c190a5e1e6837b052e0a9c7b241f7821602c49c0852f056e3c545908c1d052a2fcc0028aab012e0dec5b68c75063207dc036821705a23ffc631801b20764abc4ad9067113507de78a810b056e0dec03982a70bde07da153cb6d18ea038c06d939e852f2db463a81cd03924d5a14ac09702160adc1bd80b116da31d414a93810a5e0acc64d4295856e042c1538f151642025c1e1837b16da522c18c801d04f20a5c21893b724520b5c14a8256852f042c04b82a7056e0dec0588297245d0a9e04b83c302160adc1bd8b6d0416522c18c827903d21f2414bc52f056607da14ac335075e4a7c6a6836d071607a405d409797b6042c0588c1d16da31d404b86ff102e1f1414a8bf315d20bf43af872d1f6d0a5604b86ff0216205c3e1852f0f8a3dfc15b80b1117e2db463a829500da41d414b8f15003633a435482bb26890a5604b86ff102e0adc97286a303ed025e5ed82b7021602c460e8b6d18ea31ac013876505fa2fcc04b81f70b820a542978709054d0a561bd8073232648b4076927906820a54272821e854f0dec19a8085052a360c91787c70df20a9c177873d1662217c2479278868301cc8c98153037e063204bcb6d18ea02c460e8bdb18d61d9417e8bf302160adc18b809703ed0cf637c8a5e85fb00141d28a40812f1704038837b2326025c175c08b0bdd0afe1979134857730745b6801d0dfe205c79187c51ffe41d402c9193214a022c93c42b783ee19945b6901c85670cd428542759e0a08ac6d7857709e109760e386d31b064d22095c3c5252d042e0858b6d18ea3dbc33586712621042e3f08c630f9a02c460e802f16da31d47b7903b02562fcc0858411000a44bc4b08aab15822aec5ed889b14ce00741d38c6b17821b8c92a89a5098e173c8158c2e82572db463a812b0b824d12095c12b03ef2db464d8c7482570ffc7b740b1805e2db463a80b10f9a1f84631812b11020cdc198833f26fe14dc0fb864716a107de5b68c752076357a095c0b1025621f438287070f6e1ee40b094070c8504ae09582a308ae2074787412b816204ac3f28af8825704ac78a8b6d18ea1164951853503ee2c643e583f107fa337c124d253193507de23b80b0825702c4152812b19fe360c22c940c82571ecc29a920f19c902c6058833d0e0e31e48798ec508b214d495140b1825630bc5b68c7501624b620a7c535029e43ac00d40b184ea3c5412e933d067e05840588a5d19bd00be45f8f4725fe48cc0fb802f0566097419f824921e602c413a933c856722fc7a392ff03ee00bc7b74277853a101a017d2330cd605642118e87246a00ba13ac42122a50976382853706f6031499e41f783ee40d2124c52f029e44640398ec5195a345c8a941f7917e48cc97f8f470b8204ac7b7867102b2108c01741d787863592095c12b0e0a1c1c0b0814f0162476c929911922a5053e382870702c221fc3e0852f2232101a095c12b1d8a053c2978535223232b400d414fa1e64c7a095c33f067a14dc98f40b38256318ca5d81d70dc62db463a876110f602cc61781fd0cca4f8428584c717e61c5c6638ab11586226c9ca88cb074e102c0a78bc104ba01ca0ebc12510f607f428585cd02562db463a8c630ec21b8c0fb88bf24661af45f98ce303ae30fc13a889b04922aac53294bb1a1509d65f981fd16da31d41ca83a71782073c706804f1eca0e1c0748277062601ca124c20303f622fc9198c4d0dc62db463a876116462d9c5d1889b15562ac45598d5d1982)))) (q (q (q (ReplayFast.packedGroup 6 0x11c02781cf1c1a2dcc0a0839b01d22ddc08481e50176494491d82cd0b3a0c3205dc1e5017608f40f780731e56168c09c85170efe3e620f7c31323ad079627084d700e602ec0dec313047a475a085c0e509ae409a00bc1e51736005c0f783a5073e0ea45b98b7716d62e0c303860b02162dfc5c5809f85760bc204dd17921ed005e00b81bd16d5017619b926c802f2e0c0fb81e51736005c5cf891500ea01dc02a807900a6015c02e90550eca343c5548d391156026c478868d0d2650fc5c5409b80ea01dc02a807900a6015c02e9055013e026c0f28b9b0eca07dc00b8b9f1a1e2ac46b8826704421d041188b77044e2aa451a844111d62e0c1dc860707122dfc07a86030b6a182c5c38b8b0b5219944a28cb0844301d403b805500f2014c02b805d20aa07945cd876503ee005c5cf8915115634543468b830c162e2c0de943f16d506f60f283d2802f005c5b9838103ee01d403b805500f2014c02b805d20aa07945cd87651232257400b8b73086a01d403b805500f2014c02b805d20aa027c04d81e517361d94133823116ee0cbc5b881f506ca0ecc8b2401780ea01dc02a807900a6015c02e905503ca2e6c3b28259068608845588d71215a06f40fb81e51736096400b8b8b226e2dec3fe8eb2802f0d0c3f981e517360efc5b58b830c0e005c5bf422183ca2e6c1a181f700ea01dc02a807900a6015c02e90550eca096444d89191716387401a853d170e50045bd831f044202a4856422180ea01dc02a807900a6015c02e9055136e43b447041f783ee2e7c6b38b7f04422e2c0f28d80844307dc5cf8ba31ace2dfc490807500ee015403c805300ae017482a81e517361d9412c809b0876122c0548b7316ee3f649fa90ad04620c7410089b707de365a0fbc1e507a62dac0f28b9b07d62dcc1d28ba300ea01dc02a807900a6015c02e90550eca2c9c572822107722ddc118831d03ee26dc4da811114de329c8bd837108a627fc5c1905f29690fae0f283d316d60f1411043d397360efe3078b82844307945cd8ba30442244c48d8b8b0757073c131d1cf13e61f7a110c1e517362e8c03a807700aa01e4029805700ba41543b2822111360e541cf83a916ee2dac49784d31c1e2e2c4f981cf22b108865d1807500ee015403c805300ae017482a81e517361d9404f809b156235c41108b7307560e7c1d48b7716d60e1c1138b8304c6181c0fa93cf16fd0eae1108b73156235c45d1807500ee015403c805300ae017482a81e517361d9404f809b04ce089c1188b77070f223419791a484432ac46b88ba300ea01dc02a807900a6015c02e905503ca2e6c3b2809f01360e9417e81f704ce2dec5bb822708d60cdc4468393125e49bca0141e5a6ea07920fbc07500ee015403c805300ae017482a809f01360e5c3f541e596e6250403a807700aa01e4029805700ba41546d18b77072e08c40348ca316d62e0c43c860901f62dfc8bd8d7513c241449fa41bd92723efa02ec1f716e606f402a807900ae01dc029807500ba500412c806517360e1c9fa83eb173e0eac0f28220870f07dc5b98065173606f443d887f04b21dbc1df81e52086087439484d905960cfc0728b7b143a432c5d1850107a6016c4a2886683ef06f412c87791bc507be1d2839f16e60cbc5bb41bd87fa2e7c02a805700ea01dc03c8053070e4fd40328b9b0ece07bc0fa825903ee2dcc9ef83a5037a244c6fb8e3316fd12d630b8615171619e45bf41f787fa2e7c02a805700ea01dc03c8053070e4fd40328b9b0ece0174a0086e503de07d40fb8913086a12d45b889b714ca1c643e684d311be2e2c73086791d7112d670e843512260e541d48e0916d603ac0738e6119f107de02a805700ea01dc03c805327ea1d9c0de839f16ee07dc8da43fd80aa015c03a807700f2014c1c393f500ca2e6c3b381ef03ea0174a00809f0136454453689bb16e2098c1cf822716ee223c92c83fc8893244c48c891517162e7c33c87f325510ffe54d821c87fb027c04d8b7104c60e541cf822716ee11741c543d3922624547848b9e870f2e0c1c38b9b14862e2c1dd860516fd0eee3b988d522d220ec7f14387a2c62e0c7f18dcb0c1e182c5b59413171507be02a807900ae01dc029807500ba50040f78b73070e2e6c1dd8b9f07d60f4c5c743eb874a08043b38b611b422dc21e9c38717361dbc1dfce1f09ca458a1ddc1ef16e60e1c5cd83ab874a015403c805700ee014c03a805d280239ac9fa82010ece1b940de8b71122626dc4da8a650e321f347a0805500f2015c03b805300ea50043728a650e36131c4ea8b7b11ea0c7c45d8d7306b216ac4f68b7e870f1ddc5218b8b1706221c453860d16d507be0f78d19173507be0fb81ee870310ec5c54341903e1e920f7c3691706183c1e28b6a80bb09643bc805d1a322e6c7df8b9b1bc607bc5c1810b0c1e2dac1e2905d0577464c33b822589c217d20f7d163173506f615d889a80bb089402e9083171d01760f781bd16e60a9c5cf82590e160174443888b17362e8c3b383a5070a34b4856405d8ef21bfc12c84b300ba07a412782a7173e1de42598227070226dc1e98b7b066e35c455886ff11fa11549568ba3070a2e6c7e283bb128235ec4be949483df06f41128b73054e2e7c3bc86ff00f201dc03a805700a60154205908327ea0d041c3805d03dd0e1e163840b054e) (ReplayFast.packedGroup 6 0x8345af82bb16c624e48238312857708345af82bb0627181c5a142bb8cca170401b8b67057620145ad93a7041a2d7c0138735007e010408e85a916a644e43b08daf14ea2ac43078b2f227a013c59b838516650aee1068b5f006e2d9c48a88ab008204742d48b530ec236c453a8ad111da183c34692db165d08360138735041a0a9e49f81df0cca16a46989364841b2d3c3068069165d009e013878d16bd009e39a8893004e2d2c2da875f007e00f4020860b0c1e2d3c597878316a636bc53b8a092882180a0abc6fd0df64d8a0a7c87910fa1cd45a984bf0e561cbc0a78165168618143038b4f1a262d7a0a7c8790b562d4c109820d166e01440a78b5f1d4a1f841e0839516b64e3459d90770dd60c74808414f8c0e182c5a18b4f2826372a0a0c7791c360bcc6b440a197ee181c5fc40799e2a055c06440779afe22f46254075854a0a740ad81510a5a01ca02ac93b0fc602b403b8bef11b634fc49d87e3015a169403a8c5f054e319c02a8bd70f2243f203ac6f91e1101560568d3f0b4a028463a84251832387402a88bd12763fac61585af063e01d4100876300f226946e040a1886e34fc212893b0fc6206447b8cfd24ed01e603a80ad12763fac212840b187602b460c88b704020c7c61585ad134a274c2ee835a80ef10d446d4075927602b437186e518ce31b402bc779052d01560568c4880a7183462b401780a62e6c00b94c080a73efc02a805700ea01dc03c805308924fd4050876117261d7c25d801716de010c3a88f7d062502ee44584d28143028422484bb002e2dbc18c80bb174600dc0a08b8b1236160c5cf8b7f0d0a0aec30a879116d639b48044141802e2dbc05089130baa02ee1fe80a18976005c5b782270176226c0a7831915562aa4653845302822ddc050844106e20ddc18e8b73083e2e0c30580fb171604ac5b540a181422e7c6b39162814312ec00b8b6f044e02ec02a805700ea01dc03c805308924fd444d8ab114ea053ca0083bf1c9e2e4c11f824311662aac5548ca708a634e45428d5d1d7a15344018821238e23b467a942f0d1a146430e80a1170d153602a805700ea01dc03c805308924fd4724840b002e2dbc3bd84bb04860c647df84b9928a127443281c70a990efe05d889b15562aa4653814f08a62e8c22d83be88a7015402b807500ee01e4029844927ea500437284bb044e05045bb80bb16f623d419291a3145643b47d1414f8176015402b807500ee01e4029844927ea226c5548ca70976089c0a08b770bee415469a8803029e2dec8d18fd317463e8c220892f08a6242a0a7c05500ae01d403b807900a611249fa80bb0976089c2fb90551a6a200c0a0917511362aa46538b77002e2dbc0a7844124860dc47d5831d08462dcc6f5817b21c5053e02a805700ea01dc03c805308924fd405d84bb044e17dc82a8d35100605046728257282a45fc5d18a9d173e22ac02a805700ea01dc03c805308924fd405d84bb044e17dc82a8d35100605046728257012202548ba889b1556357425c840b2232108c6618d610fca21f432387c7029e43645c385eb156a2dfa25cc05500ae01d403b807900a611249fa80bb0976089c2fb90551a6a200c0a086e322ea226c5558d5d14ca10142008dd510fe220418d833f0f9a1f947b787e70f9628ac25c875b21be174c2f98b7e8bef02ec44d8aa9194e12ec113814116ee02ec2fb8b7b23463f4c5d18441125e35a22fbc01716de1dec18c8271102e1bfc25d824319b601cc7df8945039a21948f5854c8893005c5b78fbf128a11242eac4f1174511267df8df716fe005c5b78785128a0c646dc85d5173e112445585f70fee372c30fd23b24c9185e5558aa91aba34e47a58e4119ed17de4a2801716de0c6425d822702822ddc05d91331f0a219c40191b1295a2dec19284471cf517563f98d3f229116762d08f870da9160e48d8d67173d154638193628a9b168400d45038cee2c22278c7910b523b7c4f980431be20c64412801b038e3bcc87086da89a724b4a578ee1104a332225dc01716de04b418944b78f1608641b2887f096b37fc19a445396f622f45c185b5006e05045bb83250176005c5b7845311362aac4708a2b172e1b8c5c7878b213a1fa45b98111173d114e5c1875f0ec22e3c303924516fd0ff6489801716de246448a8b8b173e0fbe6f894610ff234fa1f5c80300850f4e212887b2352487446d43bf802e2dbc5c1860b0c1e2e2c3888b6a8703100c1bfc15500e505065c18141002e2dbc269860f0c0e2e2c5b58b7f282637d43c5934b251905061c08fbf0282220407283d3002e2dbc1df837f1c190f4e5b5861516fe135c72a94908703134c5c58381077f005c5b7895306250e0602a805700ea01dc03c805327ea134c5c5814116e602ec00b8b6f08aa118422e8b7b17460e0482a87610dc616841e98aab1a1e2e7c1df858f00850f4e2d0800520022e7c1df86a5170616d45c343bf928a4b6c36a84b516d50e060a0801716de0edc1d8414182820c4e1df8b6a82830cbc00b8b6f1706182c3038b8b16fe07940a042cd916623c205dc0bb1f7d0aee4978435194a3ac2110c82123d907de455894506322aac5548d5d1a7223bc47684411bba527424c81c70816360c7a5858303df1e146dc41e5a32a082c0b2414181d6465410a928281772e0c1ca801716de183c3038b6b16fe)) (q (ReplayFast.packedGroup 6 0xec1cf803f17fa182c5fc403f928a00ec1cf803f0fbe02840e780eb2642277421881b119de4a0c08980c2823b24c41d5409d839e244c48a82631811026e3088bfc807f00ec1cf809f014100ee0238899007e00ec5e7809f013900ee19a83311102011c5e283c5039e027c5e4803b0816464c219843506be2f6409d91cb023a2f6c04d8bcd0cce514204dc331178e2ad455d8d3901363e0a08ec87b21fe33ba01dc5a906620f1401d80b3839e251487b92db293e126c4f9932b03661aea04fc335110203ac14a409b8d322f2a01dc03b066901f63e685190f8d00fe0238899178a009c9f2403d839e0f1449e809a807704ac2d492db06223732013c047078a03ac9899321179638241b48bc708160b448c98bd911620c948a584e1179a17c42fa85b510fa059432385630aaa084c466938117a242fc560400780760e540138b5f000e2d5c5a3860b0c1e2d3c59781cf007a2cdc1d2839b16662cec3bf8e0d1eca223c19d8245289e3dcc9ec403d804e2d7c5a3860f165e182c5a7803b007a03ac0238b33073e2cec197809e80772d1c01d80b3169d00ee0988aa9194e2ac46b88aab1aba009c5af816f16c600f40038b57007e00ec2248b3300fa1bdc7f184e50ee60c4c92292bf023a1f343978165169607d410981e1115e099412f88950c1e2cdc1c888cb060a2cbc83b840b161901f62248b3302622ac46b8803d004e2d7c01f803b16a608343b38b3704ca099c0fa830508a611f41df807d11022cbc07583c506d111f60b78b63004e2d7c0038b57122a45845b3445382de2d8c0138b5f000e2d5c23e8779102e3c5a1dfc131156235c42248b33041a2cdc5558d5d02de2d8c01e807d165e44f498991310c8e5022098c3bf166604c45a78449800e2d5c18c894501e716a402191c7038e03cc1fec8ff0db90efe1fe875f004e2d7c01e800716ae1d9c5a986f71b760c4ca478dcb077e187c01e43fd804e2d7c0b78b63000e2d5c687889b16ce222c0b78b63004e2d7c0038b571226245448d8b6706822d3a1f7c2471e610d8619a93f882df00f40038b5702de3f8c3f9816e8627009c5af803d002a001c95f8b5685831fcc46f416f82de2ccc0988b4f04b724f41f7416f82622d3c49e803d0cf246a459f8b5329422d6c372816f165e096c6e48b3684b7009c5af83a916a61d9c01e831f040208344db860f002a3a2a0b7cb53004e2d7c3b38131169e24f401e867923522cfca508b5b0dca096c5a588b905822cdc1d2831f040208340b789b6858304c47308b4e841b2d4c0138b5f0ece42da098cb470167009c862407d968e009c3078b5e80cb223c71b91c72509010637b8de31e224f5ca02403d9686009c1b08b5e804f001c0328b568017206c6724009878612dc3c2821923261fd47ba4007968e001c5b38009124e00240038b67110a009c4504009800e2d9c098820d169616d401e804116be1d845a9807d00161fdc00486030c16181c3468b4f297e2d0a004c13116be1d845a9820d1696001c5b38765166601f400587e116b61bac3fa85b5146e238418d80b3166e0c7459d888d001102ce5af8219224e0f241fe407d925a0efa005c1310ec22d4c3b28b33004e181c5a186c309ca37d410b860b169e39549464009841a2d2c0048b63115e001c5b385b5007e010451b8a3b1456001453a831d167e1d2c59d880311a50026098876116a61d94599800716ce009c49087f311b20c4c36182171ded001e098820d169616d401f803d00821a643018a3b14ea362c5ad800716be1d845a986f90fc23a9c1894007808200fc1068b4b0b6a00f434c8603147629d46c58a371446357445a807d001600240038adf01662d3c0568b63122e192c314862b05823cc446687db0fb205ac2a042c1841a2d2c2da803d00821a643018a3b14ea02cc5a780ad16c600fc6c58a371446357456f82c08167010401f820d169616d401e86990c0628ec53a844901661d2a224c041007e08345a585b5007a1a643018a3b14ea362c5ad8131004e200c49f844916a61d8c7a98b32889324fc37c87e1274621742d090d90f8502ce020803f041a2d2c2da803d0d32180c51d8a751b162d6c51c8acf147e279c098802710e21b8c39b8b5301661f84489903309ea2cbc59d8375072a0e641ce88a3166e377c5994131841a2d2c2da8027007e00f456f804102622d7c2248b6308a6180c51b8a3b1aba288c53a8daf0e8e1d245a986e10dd6200c5ad87e109762d9c1608b4f127e489a160c017115e245c3258f31119a18a431582c10a8e05ac54744bb915e17ec5a787c30c96435a229c6990d1e2db42fd8b4e889304c40568b5e82630c4c0988449169e246c22944498262244c1068b4b0b6a00fc01e804108922d9c34c89150c062d8c51d8679200a29d46c58b5a88a7359c5b144498262244c15d83fd8c1e2cba15dc1cf0fbe16a487b89f3292648ec0a7c46315f904c61068b4b0b6a009c39a803d00820d845a1860b0c1e2d3c59782bb14e229dc53a8a6514122ac4301868d0d322d9c0a78b530dc60ff492a84c702622d8c4578d5d11360e544658a2b08160d1418d905d166d04c649186790db217ac2fa8131097d0ff63e683fd1d262d8a1fec7cd24e2091a0a7c0270e1613940a783c182ae489215dc027007e01046d7874716a61b84272814f244908361068b5f05760efe3058b4e8577) (ReplayFast.packedGroup 6 0x77c9f082b710f24e9c7f780510a11038e44381df02a2221443d887926ea3d5401584832232038c2f78cdf030301a47f440e381c6221c0ef815126ea22147aa802b0906446443d8cad20f2115c00d88772586403a0a8c8790cda361a071d37500d21e3444381df274201b4038888510f60c5c4a08f5500a200ac2419119195a0744184801b0b3e424c43240b580d23be203cc3cb1df1002e444820d11122fe4279888516da21e443b88ab06be06045fe8f9f122e0d8c5ff863b0dc6002c03c8bfb1aee192c05a851921b218a45238a231442269c5668ac51b522adc46683d91006120c66d8e551eed02d600b888903022ff403c8bfb0c9635dc00584f306c62ffc371863b110a2db448b8f9f11562fe457b887701c6120c163829d0546006c0c781511f5201cc401853f156e3a745678acd134e35745118f310c561f6c05a816b25710546005888906c618ec0718483058e0a8c00d82a5053a06045fe807917f6192c4428b6d122e22ac43d81510702233420582f908050e06444818117fa01e45fd864b1aee22145b6891706be21ec43c8abb1a72281c578818b13250b1e43d88770f921f2c7b78477269e360a071c88903022ff403c8bfb0c960d8c1af863b110a2db448b8f9f10f621dc7aa802b01c62ce47b787c881c722145b6887b10ee00ac39e8b39078e3ea41b288031e7101e6005888906c60d7c31d888516da06045fe891710f221dc1c780791cbe1f24929829d090625047a98061078e00aa03cc35f11120d8c03c863b1b0621ec3df80e326a60b1ca068482858f222403c8bf9100606045fe888516da2adc566888710f600145ee83cb0c1a2eaa071c88906c618ec03c87bf17f2200c0c08bfd110a2db455b8acd1aba245c455887b0c8e18e4466840b080e120c0028061078e2f7203cc38f11120d8c1af863b110a2db40c08bfd122e21ec43b87c50f8614bc29b807900e641d416282c7053a120c1c0836b01c50e062418b6d17fa245c04580e39eaa00aa03cc88906be0d8c31d8877071e1f0c29b87c50016060403c8381090501e643d8877130a0a9435780e300f10e3e005888906c60d7c31d888516da06045fe89171f3e21e47b786711cbe0e04241815927e50e06444888516da06045fe891706be21ec7aa8b390055002e444835f06c618ec43c88771036002c9fb900f238614d4338808d0c85002e00b800711120d8c31d881b0ace13cc5ff86e3110a2db40c08bfd122e3e7c4558bf910ee2fec6bb864b00163ea43e181670f9a46748e88abb1a72281c6d48e070c560f8c05a81971fb9002e0038017111206045fe8bfb0c9635dc1b1863b1036159c5ff888516da245c7cf88ab17f22bdc43d88770a3214cc29486290f6a288c51087d9159a2b146d488cd08821764205848319b6002c1c04363944a0d7a0c0c35f144a0d8c444893f06be21e431d8f6f0cf617bc0c08e0286c7222449f835f110e21dc3c687870b5218ec42e881b26c90d7e4448bf917ee18240348baa8627163c35d42b78cca077a155c41f243d079e0f381e3056e4d0a14acbd718be319c9b68c6c84c70e3c771838a84bf223440c8a1b08e65262106c0ad180d07ce98b8c1882271e4428640c398ea30646338c5f180a1b8c7f3407780ee51b204ec92f239d026e2d2850c807f4fec478403da4d601ca01dc92f006e0f1420f83311aa6116c01d897d0386008c01080dd06cd00ee20f93c8804f00ec01f803d004e0f1408e8c7e804f00dc02383c501d64c4c04f836902de38240fa919309c217c42fa887d0b56059433b90e10aaa44a40f0938126aa009c866874d22ee0c949308ed1134a298c38c9171261d009e07583c5013e38240b7919309c217c40b291290bea438443e8369262615549c086770c8e16ac205802701662aac6ae809b064a0272059c89307ba4bea04dcd5d14562334a3e403d813600f48a5843102dd00f601e8c7e813b102c20f88cd1835026e01e88931faa320401d8047078a224c0759313013e05bc704840b23264c9c91984e10be217d443e80150c8e3c4404d809d18ee3edc6b0409d8c164a5204dcacf159a36146ae889b27d610e201ec945078a027401e80c30b46044c059809b196215542b181cf25a21b74038820d0926143464485070d7604ec0f9881722aa3e64012922e83e70d7c1b182ab0bca13e43a7875103e60372106c113078a026c04e803d0186168c6588677039e1b7434685550ac601c4919803b0ebe1de410692771b0621140d9849e82270f1404d803d0186168c0e786dd1962158c33b8071013a011c449841f0936116400d858f292e217444887830225083612f8607185a30bc613820d1851097e61f8c3d186e30e4106c9152089044e20f83c518f6087c2e58f0c8187464c0b7809d039e011c1e285a921ee02cc344912d01ce030a04ec09d287d030e198836d02761cf49708406813b0f1435286a90036026e0e785a9293e43da01fc03b078a026c603809d007e044c0618d61081602840b7c09f2641030e0618131839e51ca061c09b180e2ff406186470c96340489e85c117f5030e5fe809b180e044c01d83c5013a00fc6b0840b0186027c722411391563e4a01fc047178a1d7c3b28767007d030e99080c2813b301c04e92f4813710d404d932117ee184401e8bfc8137027c5fb843b0135030e7228bfc807f2ffc0208c008077))) (q (q (ReplayFast.packedGroup 6 0xd0c1cc80531aba184c7c08c1f144a045a029cf550072221c61b888516da01e40569233187a018461989171faa2b344768c310016146c241880311e2110443d8877199a30e4787831d06863c045e58ae9173230d41008dc5082e15d201cc0ad00723f9403080ad00a500e6442806116da1b4c01c89170d7100e61e3888500f201847ea86c500160c745b686850b6a40bc3698693015a48cc4498469007229a407f80fd06ee381c6e9835f12d23d540268a25001621e40348ba7176e35ac82889b686ef2b3c56689a71aba288c82486ef11922334314838f0832105c2a3825480730f1c442807900c23f54362800b063a2db434285b5205e11a41bc83971bda16d4005831d110a01e4056923316da21ec28d848306ee28ac4d489a7159a2884560803886ef16d4442807900c23f545b68377146e2b3439d860286ef16d44428079015a48cc0308fd500162db443d8d5d14462334315840b02862bc42018acf088239dc51c837686f30f1c442807900c23f54362800b063a2db434285b5205e11a41a180ad246621ec253851b090617146ae89d5144628ac7b48f31119a3e049a3862b0c52151c20581d102862bc42018acf08820de22e2c9e1146e2b341ba86030e822ada253c3c7110a01e403086c500160c7434285b50d2602b49198889110e129c3718a2b1eaa27849238374894f018425344698da61b1434983c70d0a16d4005831d110a01e4056923300c221e443b86471f2a192c2f785eb176a03a426386d9189e1f842e284e708d2037c376c29b00e51b6637189a51eaa2df45319021179d1b5e82889e08da70f1c005839901f61b1434986850b6a0c744428079015a48cc0308889110e18345128c4f1eaa1b8c9238a2b0e411b16030888718a21834443806917711a4e03091ae8d0b01e40308c4100d23b621e3d375078d142639e87c4878f01845f380691cf10de651c8e770dde1bb41c080fd06ef0de430141519e92309a05ac963186d018603480b504b2221c02889430f1a16a4030850902a24d942c584950db902d605a83771f7a2f221bbcfbd179618240348ba6856f0e040e841df85f2074205aca25197601a405a923b1eaa0c5c0288151927e1e342d485091e2e163494c4117986a2f8c5d8800b07321b8c0568c3d110a01e49198b6d1eaa2f2c11882010ec6198c08b94b3118638b205ac00b110e21e42f584c7016a30dc61a8be300d23d545d88bcb046208043b18117204102d603488790bde3fa444388890016032c05a85b5127e038c43d8f5500a205445f58ba9178603ec1ce823103be279c1ba8377032a1104955415180a216d40058889110e2c4c15b8bb901f6054215bc8891626002c18e8051110a01e4056923302a203ec5d38bb704021b8c4d7415182a2077e51f8e8d0c050546005831d110a2db443d8d4313ce0d5c1b989c3081611042018482816b01e40058889110e21e46218c4517ca01a47aa8b131c522f3411880b481c71a346fd40a590f248ec5c280728113446424c4079811205440718913110e077c04480a5110a2db47aa82b700d201e215bcbd9122e2f3a03cc88703be038c4428f5500162db4444887900f2245c6198c51248e2ed407d839d144a018462783c7016a2f9a03cc0e31226221c0ef8089014a002c61e8bbf01f60e74005888701c6244c0ef8089014a31a4118887b10f2289403c8c6117e202d682887208113221c0568089056e02d40718885110e022415b8f5500162db4444891718662f3c923868514f2279c34988e90d461ae60348bb48d4703ec1ce83768d271a1453a8ad1110e022415b80e3110a2db448b8c53215631440ef9253062e19b4961938d1226002c4798de70882120c88f815f08424fba342c0e3110a2db448b888701120adc7aa8bcf18a2077c44486d70ec6129e5128c4e802f005c3624007800e005c2534067800e005c0334663800e229232fc007002e389a324c017000e2b82053c017000e029a2bac0070ae918ee0038017140118d600b8007196d188e0038017191915c600380170ae1132600b80070991187e00b8a2880d7005c003806a83bb001c00b81dc8bcf001c00b85e68c3b001c00b907c8c23005c0038cc08233005c08c45fb802e2a822fbc00716b9176600b90588bab001c83d45cb802e001c2ec4583802e440a2a6c007138d150600b80071c7514fe00b800725a914ce0038017202913d600390bc8173001c00b80b889e7005c92f44bb800e005c8ee44b7800e005c88a4493800e005c7fc447d800e418223bc01713f911ce003905e88a7001c00b90308893005c8144435800e42a21ecc007002e2d021e8c017000e407a1e5c0170cc5004e0038012877f001c4a543ab802e001c6de438f800e253a1c0c00712910d8e003801719290d7e003801712fd0be600b800712f5020e003801701050b1e00b8954854f005c4bb405f802e017a12ac01712e5083600b8cb483a3005c4b74181802e001c4b8408d800e005c71c408981c6244c44381df10f217ac2f792cf011a022445483c707a23fa2046c88703be21e42f585ef25a64b3c04682d31b220602071c88703be222443d887910ee038c15b8e5d27c2074496792d3041a023416a82d3059210049f08f5504aa414c26b8160841b221c0ef80e327c20adc0e892cf1cba473488841d181c6054644381510f1e0a9a0a8c069110e) (ReplayFast.packedGroup 6 0x2f2c2cc87670402032c05a8c3d20e20904812904d1dee1a0c37090a70fde430c606937b005502d608a8bf904ca30cc18e839b038607ac5e58c350b3202d40598aa91a722aac5118a650ece0804582840b0196005417e8b61181a30e437f881711fa0904812904d19b630fc26b864724a621bc19f84c8816b30d461b80b50462040a0f5c24106a6032c0f543538f22131c5fc839b038630d413281150aa230dc05a876111362aac532871b03ea07ac81283530c8e040c11385e3062a3bdc9298c3d186222bc6b0410387361d8444d8aa9194e2ac453a831d0e8e34d41b8917b1ec615dc0cd810313220d7a2a8c77f04f7013c11fc4fb044507ae5fc86af186e1e4402784d709c200542a88073062a17242f780df03d608fc381827a8b9313845fc839b04ca154403986af186e1e4426b87290ff61d4227dc4fb0b911d46111859f21f91ca63238315063a30f4343803721aa26642058411025a4024606823f28b11abe0e1879109c230d43b082650d5e01cc2a8c0e9204a0614260c3cd1ec909065fc831d0736070c61a80150be2032c2cc82410f22013c37a91ad098215448aa424197f20c741cd81c3186a00542f880cb0b32013c2f58e5504821bd428b855b00e60c5413286af0ec230dc27c8f2526c51abe18a839b063a226c55589d506b207d48044265912609922ccc89317961d9c100835913aa2aac44d82659ace277a120c0150be2032c5fc831d0736070c61a81150ebe1e443bc8bcb186e02d4118820120a2427c68689b713c229c47a18265197245ec73f804d033615dc39441c3802a04d627281572371049e4498c81002a2d6408a81c303162d5412084e5257e1e0c2f89245244a12fc43f86fd026a049c58842419796359c12044c995e230c2120cc3504021d9c1d28015160630cc61e930305fa226c6068aab15620cdc5328d5d1ae2502c61c913f186e02d457190211d1621b419083231ed21324831418ba27a0ed4342809f01d641742448b310be2062c10784e100e5070e3c881c2837b0ef409e81bd286d070e2cc8893190200545ac81c3048116664498b59190203a43a881852049090602783bd0962006c120921100e6138428b855b0bd5070e4498b59027f013c1de8109038604fa258c04f077a166403991ad09ae484411e94370961166627085990a2d069e7e686af0d6a069c09f4751877a3d923a5c607186109f63c8827c8e4348cc9aa91bd0e421d26a0a9498872f1b8c100831d072e0d5455f94b313aa1f6c2ba4741a69216842d38ee500351cee0388317053a4d0c9b9400b8016328a39bc91711ad1ca64b4835e8e4b48e447746b98dfa1bdc35c4721917e48cc22d8d7e8e1f1f843c287c30afa2172384c33121f11bbe04a80910d691b66445883325762432369ca45211a116c95d85870b162bb211bc35f136208da362cd3f288915fe14482870c91144e02f8a10867306cc8f142638672098a25fc4e50a26145c2bf9155097e4892361c73d0f95023e04781648d731beca1b93d48d270be4837468780e21a1a347c32f05e11a160758ab9225205920f2c88103c9129e27384a68cc7223c3aa461399d6455a2f3c7830e5d141643e850502c917163c186c28b0303a40c645578e0e1f222a3c6fb0dfa0372253c7f50e6512362c0886088e7082c0eb43cf9772183c61b415d99422eda09bd12b0bd904a60bb83ca810b21ec43f84f91f4101e609b802502be116464e808500f204a40e1815c878f31b45f6839b180504a622c8c9d02be01e471a866d26f2507c1618085012617043228aad084204dc01281b5092e057409485f080f3021409b802502be170403c8ad50bd501e609b8025010a3f6c0d3845902be02449e3887b10fe327403c943d0c8e19bc92986710cda0abc2109379058647ac24b83c723160f3c4ad8b58878f069c24b81b10d1a0f1c3bc900c878f0e544a08ed1122600dc7d785c129223ccc1e3824707a631d46028c5f18ce2fbc3318bd687a749846af43c798e610e4246408588b204dc0af85c10a6e02148ed9253053a4de20d7c247119104de0af8137283e0cfc22c8ff4826f06bc19f85c1036606c493e8137010906be2e0833f012621640d9927d02be4eb2064cc731c92317a03cc15f0126170403c80c9035e0cfc2348ff5081221dc929941f010a06c409b853b285e155c0f193d0826f057c2018ff50a5e3cbc09b8072835f06bc3f08caf06f60a7492941af89be1bec01280790192057c04893c706620f1c0d7941e878f4e2ca4483c6835f009404885c124a60aa404290dd0a56446203cc15f0122170403c91a1035e494ca0f808503660f4c2f984690a5614dc03982a9030e4372234d1a1282250ba1e9c5c109be504496741af80f2057c2e081af09be0cfca0888f91fe906be2e080792342057c0d78ff510fe0cc49c58789078f483439882d51da906be2e081b30f020f1a064c5c107a617c40af81b3283e06bc2e0872511f2137c3f0833f28e203221e9c15f036638d4a0f85c10bd24ca41e3c093271651d437d885886f33c540b0864286ef07cc4d241178fae1f540e840ad98aa30ec97e868f006e3122034cfd917ae382c6024061842631ea029c92508b60f4a01cc8711552329c1cf85e708e63d8c1af400b80d200e4005937517c5002e01c8bb1015a30f44428b6d00c230cc48b8079110e30dc61892330016)) (q (ReplayFast.packedGroup 6 0x105c3ec8ab1054e08346b88157939e259c81f413589ca3a9c43e815681bf01fc449808f16aa02d43058b0b16b2045463e8c8101be04d46298d67261e385c09e8c4f09ca3814753413d8dca2d845318a6d134a350c2dc818a826b224c6408d67013e01fc449808f16aa02d43058b5918fa3204987813d02ca042c09a8c4e821702ac0b28e17074a2c2c08a87670402062c4ec810b198e1b8438d84c726c5062e1008767074a0d641aa8173082e03644c4898f09ea27344b582c7009a1f6416e8da10e3104f670b83a50e0e3a9c627820102160d5459e840b18223a1c79390f302fe18e40d5410b84b2224c4e989d515560f740d3932718a200dc371813c81bf027c449808f16aa01fc1d28259016a182c5ac8c81019603a406f818b189e1d9c10081bd06b2244c4ec89d3198e329c08581c318a6069c0e08bfd03ce4c9c230888d07e9079e3408ef70cde0a6c9a141c380fe1d9c449808f16aa02d43058c8128161b94987866f188216d43f889a4821701fc449808f16aa02d43058c4f04021d9c64086e10e0e1c642af8d67261d027e449808f16aa01fc1d280b50c162d64640809f019603a406f810b122622540c58c4f040208241ac89d9198e08fc0f381c30e0e314a11fc07f1126023c5aa80b50c163dbc6db8c5316c24c3a104c913063a2e545fe91a903d7244c99383b908c2383c4468d7b1a12242a0e1c07f1126023c5aa80b50c1632045ac809f01d2037c0c58c4f0402042c44a891301960e9412c835913b2274c6638ca703ce314c0d38c510382070c5fe88d9264e11841fa41e780fe224c0478b552816236498741c186de080412c8c51248e1b8c68685fd06e9062e37e82928217224c5ac8c8101d2032c03f808f16aa02d4305810b17fa0c740c581bd0526313a0dec3a5040228cc1ee418b874a0964370887d0dfa1c0c627926104024132085c893011e2d5403f83a504b202d43058b591902042c0c58c510eca226c5558a65038606f443e86fd0381070e43c8c85038317ac8e28c4e837b224c0478b5500fe0e9405a860b16b20964640810b031631443b2889b155603a406581bd006e31042da81c1172a30444708ce70822314c2058285261d070605a860b1126320408581bd006e31043f8808f16aa01fc1d28b5904b2062c628876511362aac4ea8d5d019611ac4dc93d9261e3cdc205835d1196233410087cd1d4e3bc20dec893011e2d5403f83a5016a182c5ac8259031631443b2889b155234e45588a75190203a480e802b05c230440de844127b2089c7278c531ede3eac9b88ea7100617e46d88c4e837b0b8459488ef18a6200c7d5418b8e06223c12593d924b245dca0b908e813f224c0478b5500fe0e9412c80b50c162d6464085f5013e131c27284e1189e1d9c100818b10d221c437186e518a2314c3bc81a701662aac5548a6513aa34e4653871f1dd61f34205877d037a042c03241bd912601fc12c80b50c16314462981a70ef2205c0478b55074a2ff40de901d00563bfc8788c110a820cfc84c82a50882093c3e1907924421d5a0dec779111633c48bb41a78ef2205c4898297264e349401b888b22ee4c8ca2691bf1061062e03f8893011e2d5405a860b190217d42728c4f04021d9c27084c7074a09645ac871b198e2ac41ee818b06360c745ca8bfd12260ee46b3911908aa4c9c6d58d69006e22348cf897d292a3cdc588418b80fe224c0478b55074a02d43058c810bea139462784c704021d9c38d8cc715620f745318d67261e4c9c70b8037027b26942da8c40813f21f42f7407f80fe02d4305889319022f3c04f8b59009e04f42fa80e900e607040c58c510efe169428b418b809e062c39a802505b61e4437a418b8f2246b20c2c8031b6104f603f80b50c16224c6408bcf16b21384039812781d20724260410384ae45d440e87c480ff02d43058bcf02064c3c4498c81013e2d640478b5518fa01fc093827b00da224c18a813d12264c9c1e690091c260b447ac8498827b50646278c510ec2314c70b804f161618445388aab11360e541cd91b3034e2ff411384b1021645b422e89112155049e3c88bce80ff1e44093807111262d64027813d24421bd403f8514827b224c6408185027a05920c2c8931902027c8be889316b2320409e80df1126320404f85ee827b01b47b78f1e824f01c404f889316b2013c64085c12916049c09e8fcd1c2104f64498c8116b2027c038948b024e170472f8537062a15ec06f82092011049e2e081271cbe14ec55684bd0de9049e02791ad1f9a3bbc31e41039e76027e4498b59079a224c5ac804f1902027c081807309c2156c8a2410391262d640278791047e02d4305889316b21e449a58c4f009e040c16982c503ea04b40f082271902023c5aa8c510dc61d846b3930f0d0e049c26384d70bd21c6c0de813d14c62ff492182e301ea4422093cc51189e013c37a91ad09d60b6c6d78a7114ca342c657855e82071e4418a8280813f03a40c28f64811f02d4305889316b2023c0238bce811f224c6408b5901d6027c05a860b04b2040c1da82f10912062c3428b31081607d42e08c4f18821d9c3f881270bea191c870808f03ce4c3c2af8c53261a2342093c89319022d64081809f05e213848c941039126009c5ac40b591262d646408127016a009c5aa40b584ca2fe400a8343063a0e6c0e18c3503d6) (ReplayFast.packedGroup 6 0x232a2e4c4410e21166e610859980161d2c624457d86324a5a260c78b043213048698cd48a27002c6248bcd0c1e2ecc2be8395074a2f9434285128afb002c6248607113630843b283bb188915ae2b58c308af727cc02b456b801631243078607176604d4610456981fa11222afc78b2739156e0c584008a77002c02b8c488a27181c61044b58a2635fa23fc761188511be0058c490c2a009c5d9446d8e963082209d1c7221d0eee3b986f7244a104c43c8df509ca51a43b98e1f0ad2392c8c6880315d21bdc6dd87f31b960eec8bb85f511021f34323923b21c205fc3608f23264e101c60e8e9b1835104e43c8df509ca51a43b98e1f0ad2392c8c686f71b7613946e5883d01d2433a1f8c3c309690bae0b282ea84e30c6440b82710a16021415941a5863212646a49133034a471a0e9c3351c4901ae3158629015e148428e806a821722348ff8e0e80fb22e41f840639b96186202ac91303a631b43698c67257620bc031845b08c207cc6028c1908c6110402a8c7300fa1b843718c5f0e1e1f845eb87c50f860a0c85285870afa4bcc085847f24522fba03ec03718e63f3c62492bb03a631b461d85b508c202b4417806308b630640f98441075a22f443a89a9134e27d45108ac107ce18a4468828300f90eb661d8c5508222fbc3068bbd02de32020e9c063006e312422d8c19117a11840f98c052576159c23284630882244c62a8b1b187602b42da846d1902359c6398fcf0a76291c54383ab0c9a0234314862b0822104c461846f0f52148428e814914562fbc29981d113d60be44f081d31ec620243068395075a319c12c86d9111639943ae453b806e31242da845b183222f423081f3134d11be45e8415082626a41638a210a3a18a2236c7950dc211ba031c91300c61b842368c6d08df3f7c3758c670db2222c3b7862688db018c23c92bb12261b4c4178c670dc6317c3f0846e80c711e420580371892116c60c88bd08c24aec489846d18da20bc61d85b500c631cc7e7846f0f9a23441bb8aba88df167c43140639a7e10dc0318529245511b601b8c49187616d423080ad08f2116c0f98c192576244c412846d1a7e1fe42cd446d8816312445e8441163631cc7e783f1934e0eaa170c46f08da006c41287e307e233b42c382e10f8d0fc63f188770f8a0b861f888da801f30ac2d788e08003003c00082e08a2722fc9198f97125a206439044c9839e0ecc20f8455128a126a25ac219096a4922260c547258912f64968311107e5262258c87b0f4912b618b91ea895316a447b89f3297e1b7418b81c7296d085e3c184e50b52122428b821700a112263c184e50b5248eca0c90ce87eb12c4a3c801a878314743278628876b0ebc2d385a108ba52721c8c5a921ee0d4e91b8ef481df0c64077433d892e214c24d433b928a1e1418c942322650cce5e98ccd17a90bc632d87d523390b8e381870101ba1142170c51309a10b166668bba85371a4469c8a0711e2381c8cb862b032e18ea14bc14325590a4e13286c6850b22dc19683e1077e23cc34e836284f70e3c4e0415b82b6100a132c56b0d25095e27a871a848348ec2fa423f863a1b5c65c420989ca0f020f5cdcb0269079e9028b108387078412841c1812211bc9e341ab8666456a0d3c9bf06c5062e0be949481a3034406b82b6827b1f9c19e410b921a4d3448440df88ca280a05ac819109a240c48440b3878a51ba04fcff31fae3072047c3b70676091495340579126023c5aa807f074a02d43058b0b16b231f4640809f0946135c2e1810b026a313c10080df0be2032c059891300ae29b46a1835d081638ca02bc07f1126023c5aa80b50c1632045ac810b026a313c1008767013e128c5858c7d00ae21c44c5813c80af31f405a860b1616224c0478b5500fe027c2518c8116b2042c09a8c4f0b86135c06f85f1019602cc48984a918821fc42da85eb04020e941ac89d3134a070c3718c5300ae314209ec87106420c8c38d8013288d02ce1008767074a02cc0de8aab10e20c841918a651cc61c6c1c0854b1416133a06fc13d00fe224c0478b55016a182c6408b59021604d462782010ece027c1d28b0b022a31f49878e1701be062c0598aab156229946ae89d51ae234bc75f8157083212b44664157854e08340ab418b8e0a170c26b9327006e20643e1852d1d81037e70b8c4f161604544498c53048e1b9406f413d9126320404f85c309ae3952085c8931902027c2e184d71caa1f3403f8893011e2d5405a860b16162d6408a8c7d1b963dbc6db8c4f18a64c3c3728e1701bf398c09e831d172a07ac5fe409f80fe224c0478b55016a182c5858b59022a31f4640809f01be069c987818b1c2e042c6e58f6f189e04f4629410b9c2e069c2b190e10f9a191c1d2806d01d219c40bf8c410b6a042c608841111a22b044eb89a706aa2cf437081f5189e13942f3410b84b20cfc0d58c4f10023a1c08541ab89ca1e0c2f8887d0e5e2ba4203418b9126320404f80df034e4c3c87087cd0c8e023c5aa807f074a02d43058b5910da0c6c18e8b9517fa07ac0c58d5f09ca1e0c6e58765248a05fc72a8c5102ca092c1c894170805069e3418db681bf027c3238893011e2d5405a860b16b2320406f886d063a2e545fe81351ace062e03f8893011e2d5405a860b189e08043b383a516162d6408a930f03d635846af80b30832))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4384a2e421383ee00cc0058c49039a071c6e591c70d0107de0058c491be22f340fb87670ad6310a0fbc3130c8e084c6258df10b5225140058c4903ee2f9419d8aab1aba0014607837f058212a491d8c4d062e108448a8ebb10ce1e0c39d824686ff084c62584b5001631240fb8be51be22f341d285a90066200ca1f94930d1a313448a8d148677084c625800b189207dc5f28df1179a0e942d489451a1e31342549493184218545d943138b5225146588033058212a487b8dfb038e0c4a160cbb300160b046244213801631242d48945042632c45d98d670583185461042138016312433c846c83df06cc23a413f863207ba060c31d21e100ce06089450066027e2d4878310b901d63b292810dd624544fb8e97165233340cf863a806700cc09f80c106762f340058c4900ea19bc23640758016312403a8c4b0066251409f80c11b96073424e84bd189a245442a87cd096a166404f8d5e8183310c160813f00ea312c25a8599128a00cc0058c4903ee2f9435e8b070b52010c5e6820104262aac5588aa914ca35744ea80051ae234e4653940b181e311c79382f3189a245416f8ebf1a5e0dfc209849d060a098406087cd1e8a1c6484288c910e2177c09440c1844e3c9c42e8dd50ef231141188bfb066e4ab403387c310ee1c1406083928827002c62480751896245402185a9096a16644a2803303ee2f9458381cf039a071c5d98f6f00363fdc4318619292e159c106849500e609441b18529290a3ea45fd887710fe0e2a1bfc94506224e3c2a9934885e7251448791872931084e09f80751896251401981f717ca002c6248385189a526461883110c1e084c24e42c1801631243b38043179904fe2d4813f21c22514135c00b189230c430786df0427073c5d9413f881601d462584b50b322514019800b18922174431875f09220c44a4c8c4d122a358404fc6470dbd01d60198075128a04fc109809f0d9e215424e4213827e25141a98fcb11bd04fe4a28d3f0cfa169c3fc894d10c501d64a280751a7e19f42d387f90db612444314075928a01d404f8db710aa3d3204fc5a7128a47ec362885b1f2101d64a2835311be48546db406785460a7403a801b0a5244741bf403383ee04fc2d48945001631240198c4d0426312c48a9233013e11040fb8be50d7a4d2443287cd0ebe357c687864715562aa46ae8d39194e1a9c67b88f108aa1a345fd86db063a06747238f63039e3b340334213813e24f42d4934906a63f2a088c457241d00ce04f844108c2116c232846313e6303c00d811112621684a0d886506a600cc785411197f6002c62481f717ca312c08889e11c8e168496d8e28813f16a4242847905e6121c22081f717ca002c6248319179a084c34689f3189a09ac22a8c0f013e104c62182c11896245400293ca85830d4c1604413801631240fb841317c909ae10982f313e606cc35d8c31189a1a3418c8bcd090a121c22081f717ca002c624932b04d6310c209c41318960d4c36f4413896a24546be838484d731340058c490a7a312c919891511e234ec2894213890a121c36e41f7928a002c624826b03ee24546268213104e20944f9801b038e1b742d3884923263bca109c9450016312413581f7122a3134109846508c608844f985930016312413581f7122a313423189f308ca08844a284b1217222fc9a4846f0daa1204610867b21c24a4c1b24213928a002c624826b03ee24546269499186217c41e281cf013907de4a2826b096a16640058c4903ee313485c8bfb04262f342098c450eca08c444d8aab15622aa46ae8a75194e11fc2cd89f31862209c188864d025617c63078bb28b37243c4268803265a311a23fc44108b63f4c6074413928a07dc626881f1bb20884209831113e6164ca4c441383ee31346ec8221103e25143bc8864844325142d085a70036464c70a846306224f12109c94503ee13c462641f7928a09ac25a8599001631242f88bfb076a08846878aab1552357469c8213063207dc9a488650c9a1dec32781b7188a11040e68b291ede311a109c26b0be2084c5fd4221876a0ebc4a2800b18921d7c1108bcd0eca1d9c6228c430dee223c7888d410826117ca4e42218016312418c859b04423114004847e8d03310c3b08c448cdf002c62487650ece31141dd8c428c9f0c641e1849883ef0f0c0fb464d8816464c46585a70f9a4d2231cc7d9041917c60058c4906de009c2f88bb28b371d7c78b4553839a3dba1a0c0f125590b2e4458931068109ae21d8c4a844b102c6b042138b36084c29d41a3875e0cbc22e8497212a068c048935b0712223c0e14213875e0cbc7e18bcd044a417415f836500a2084c99a861300e6022c8a382cb09ae0ed49a4903904d65272109c677075e0cbc7e18599001631242fe81e103c6084c1c38c43189a1d9c48a8d0f155645ac62382630cee01c443c80a50bd6154c2ab4225844a2ecc0058c490be3183c6184225886248ec8c980eb0449166609f853b0b3230841ca800b1892179c5d983a107522fec5e6847b865e142c33b83b50bce251458486d5038e17c423d85fd047a04341c445fd82ca35b417545f1865e142c18c849906ca11741058e9f02ca2e122f3c1cf0a06464c0b741f7900607da1fac6e313ee18d209fc00b18922f941d2839b074e2f345d9859b17f6049e093813f0f220fd22f1c71906a2) (ReplayFast.packedGroup 6 0xc4404e849d02b61f0c7d490e10866002c0be925107a905f649684f082b724b440c9499109a1aac16580bd006e52e43f287bb0a7247c401284f104a50316062892d10321f8404f40c580162d6400580c51901031e0058037006630ec2da80ad003e31cc7e78628818b1f8409a40bd925a097a05dc00b204500be05e846b066e223401b802f012202ec1c9925b05ee093420084091cb205f401140bb805e00dc04a846b02b609aa017c02f018a02ec54c81b113e63a22062c337006e11ac01780c7090e467c062848f0805031619b803708d600bc0638487233e223406281f11106078c0d4928f104a396c1dc90e4825f3b445258aab150a1ea45ea8c5d1cc62fb2063d3c7025e156a017c18b111a0cdc2358393005e220c0f688fd04a100be005888d066e11ac1c683950726089c05e80370066031c1288ed103d23cdc0178409081606b42698e5b1532200c48981c118da317c6338bd701921d8c5398ac083833b44525926115562ac46ae8a750e8a31a41f78c50818f0cdc2358037155e4f1c06381e1055210040be81c08493168c28841e188d62abc19b803700da070601181c106fd02f605e833708d622341c981e11e6e3adc17b8f6b055201c403682c3066e11ac4468393049209cc185887d0df611a400d8825091a396a0f0c33708d6223405e839303c207a417b83f7278d078619b846b081205f405e8dcb03162234269833708d60e4c0f0824905fe1bbc72d41e1911a0cdc2358409072600dc37e81e1005e06b458a872c84932234128881f109e1dbc72d858b1fb6495a0c5c00b111a134c19b846b071a0ef45ac40bd88d60cdc01b80bd0316100205ec037066e11ac05e812f02b70bec72d86ef111a134a097d3c7055201b4a4a40bd88d60cdc01b80c5053e02f2062d2e3005d02f644684d3066e11ac01b8487233e02f472d8a9900162d64640812f0776210425f40bd866e00dc2358487233e06c400d810d025e1e0c7e6402f88021194204401f803e4d5401b8fae803f007c9198819005d01e6263917280ef0cfc0ad402f8016007c9198077057201e401787050f8a0a8c4f98248805f002c01782b9003e00cc4578c7300ee48cc19f89290af500be005801f006622bc6398077005e01e40338705017a21f415c9233018a1f1c2c3849126bd019e3e280670f850ae600f923305820ae448742c1803e01dc22d92328573002c01988af18e648cc496930e849300cc4579022818b0a8c2bd40798fc2007c01988af005e22f403b923300f2244c05d917f111621ec43c88771ede116c211884d00b250542018ecf228e006c0aa817b1f3a0dac26382b88177223446940798016007c01988af18e601dc9198079111a52bc02b40798016007c01988af18e601dc919807901764c3a03cc00b003e00cc4578c0718c231cc918879510da31a4062807904b20e7c1188a4b1dda34d4554857705da20546538a9506ea066c0414079803e01dc919844100f10316005801f006622bc6398c69180e3dbc03b923310da4ea402c8bd880f301e40058033115e01fc6394079925a1d242694059925e116c211831905e64cdc66b402f803e01dc919845b19c9007e01b9351003e00bc19f8161054a1c1c02c87cb1e1e14d40884059806e4d4429d801e805f00dc9a8801f02be00bc6c18058805f171c29b8705006e4d4400f815f02b201cc017863d1b06334a017c03726a2007c0ac86371ede0dea00fc03726a200bc29b85c70aa6190c45593990492351c29b801e805f002c01b9351067e00bc2038e87053a3c5466f933d24a63202017c079006e4d4406288ab001600dc88c802f0a5e4c9c67f866706f1031603c803726a2108488c852f19fe03141bc4079806e4d4419f82c10a6a1ef43df87b308124cfc00d8079001600dc9d888ab02490b0601b9351058219143208f15054a155c8708e868583002c01b9351067e0b04401868d25420de4323933d264e0c4c201840b00ae4702160c29d1fea101c18082d50f9221f416086448aa700dc9a885370b8e351c32180c5003f007c02c40c5801631cc99e925326c1007e2c78705053a031416a840521ba0c0400f453b82be360a296c00b276114a6413801a8297002c58d8c1918da052c0a382b68a3b00dc01945138f5215fc3d342e390fe0b8a1f9cacf0cbe2ada146c1e307e5069e0d3828c897b07ec15b44b58ac62e12258c7c3191e14b46c944918a7243642aa85f2890f07a40c58f36890b03641ad44838906306215bc5210a3a0ada23fc103248621fc2004315862a0b5a23cc20d229d0e0e3f0838288df1c1c8c2442b95f61c8c21541e78dfa1bdc43b8547286e0ecc0f3442f921633f466842e1903224843f18cc505c2242c885842f10ee33f47d4442586460e3a029c93b084a116c0298cf312163a2447f883f1e8111b61988eaa843f107c198836b06ce0f0c10f446781723262232c17d0041104e8788540838306b40e04033806614ea1bfc81f1cb50bae0b2917d05d509ae19b84670317062c20442138b521e0c43241f787720cdc9204033806625140fb883d0676312c109864704d50cee41e883f128a1fe46db8d3f0cfe517a189c301058306cc2c7801a842700cc0fb883f128a002c6248213122a3134413882513e6006c2ae90e11de5084e25a8599006607dc41e883f0f9a25140058c491abe084c36f8c890dba)) (q (ReplayFast.packedGroup 6 0x3421f4c5af212e269c379879f0f3a14cc2a7414793e22b3c1f483e70292051c3cd828903a223cc34d82f88a8f18240f8442b8f0a10aa280c441093a12640e78252861f19b43e6830f21760e32187c1eb0cd9042e78893d725950116446892f10fe1bec37e810b12020944022839284871dd437b882304860c3c3ab88610a021caa06ec78510ce529c42f830105f61014200815910fe38bc185409b849a0a7c1ca839d00d2078420f8331225a0d9c2a38f1080c30a7c0d4824d0462002c12f88b3165239ec5678395073a01a473881e1083e0cc474b8d8b00c244b41b3875f09d6026c06e463784624b1a172c6fd1dcd069e17281a68adb1bec26f872a885708642b6842b0e6518ce31b86328d2705842044689863a120c017824c8cdb05ec15c866d03161f3409a46838ebe1dbc3414687875e3f0c94586128d0b1154200805d163a126479b94548c6718cc03946839d2e06a2340c8db11b218cc69f46718dca0a2c0fd8233130119b6338866c8ceb0e8c0f046738b5a07c2338c2730cdf18140f8466d8e160e346b381ec8cd707cc8f345c58c7a2cd40194489866e09cc12f81f11ffa06a499c87030e0205849e386ef0c7d0ece2da81f083bf05240a381de85c713f442742ad8e061c0419783b3286e49a4171421785f60ab20f5c217282607aa10bc21709121fdc2e242c1944622e442888e106520adc06242bb85760b02334cd6702f5199e3078ba88ccb48243888068857707a44988be30c1e181c5d482bb17c1053e0a789f28cbf0d0c1d38491000a2efa26ac31f1b8d026e26a809a85c71bdc171464d911e1c0c125948c80d722e403541dd90e20772258c70509610e5e455839684eb1d8c13a40038642000a062c873018906963bd81a480831dcc020406788de019a1e0c8b90781114643f845083cf1bec0f3461b8c361aea321c61b0d11008630d80208047186c01145398c3614e2019c643006518f631e80328c7f18fc019416182c200ca298c5310065191633680328c8319c401946378cea00ca0a9c153006505660ac803282bf057c019452b8a5600ca319c673006518be35480328c3f1a94019461d8cd600ca30bc6690065184633380328be3199401945358a6a00ca29bc537006514be29780328bbf3c5401945c18b8200ca2e5c8bf003e3da2016c8bf003e2332003c02d000d01ae016806a8b8722b430845139172144a258c5c3096109d600882748b8f245430b40038006187a062c86d01890fce45683f281830e6c06041a5878606922d1c0cf0ffd029e87780a68b3722bc3da45998e6e172a138c79104e115a607f856882171184085447b878611ea1e4c94512f101061e4804080cb1de403245939e7e07a22c8d467043d15fe2c881f086171e1418543c18b5e0f02068c02d01a112fe1dd84be84fb0ecc13e457b927a45e2111c77f044500c6018861c88a31bdc22841e7866a079a029c53d00a507de22e81f689f71de427d408f8efe023a2bbc92f1c1d0aae19882aa8ad72084a4b455da1c24fc22adc88f23d1155e41091aa8aa722e47e8453b8786370a184c0710611130637f882c87930f24260415d82ba062a293c3cf03510286050824c89172484245401d806e0072278c6f70d61130e866818a8923460c241448f8e9a120a246c5270351121e9da818a88e350b40f6446ba6fe4e6221cc439043d11a67db939888cb3bf40c5442f9f8e0a7a1f7d1c707dd0fde01b802e87df1dec122888f258236b41d8c87f07610f5609a84e51bea37ba1e3c8b711e101ee7c1807b1599002e005899480ab002c02a400f8016003a1dec00b078d01a60058068815b002c05640c9801603221bbc00b06ed07ce00581f2802f002c00b40c38016030a14ac00b05290eb60058fde803b002c00e439f8016130a1c6c00b28c90dfe0058cca86f7002c95d437980164fb2189c00b264d0bde00592ea85e7002c79142ed80163ae2170c00b27810b0e005930a810f002c04341238016048a160c00b16a90ae60058b58853f002c5eb427380163152135c00b1635097e0058c6c84a7002c1ea424d8016301210fc00b18e507c60058c3a83db002c61541e980162fba0f0c00b1779070600588908353002c633418b8016317a0bdc00b19010316314862f033247ba05ecbf10c962f9a05ac00b008e2d6202cc5b523a100de00580c50382007c05e8819006e00cc0c58c7318be28140d48c051876319c2da86e3016a1f347b781e102f601645f78bd703c71d8c76d41e180163f3c60c83771576234420583ac816b002c06281c10316317c0d48c670dc600dc0198c3b0b6a02f440c8a05125e007c0f181f303c226a430c8a21018e14642cf8e83016a1f1c9c4801a83c7002c06281c10316317c0d48c670dc600dc0198c3b0b6a02f40568819140a30146398fcf003e45fc0bd887717de1f0c18e85191352288431441e1801603140e0818b18be06a463386e3006e00cc61d85b510322814497801f017a07cc4d48a21018e146405a86ef24ed070640c82e112421f8c8028cc5086e34fc2178555245505ee40c917f10ee336c22d8ce5018a354c10f806702f63dba0d4c92f017a206444584711a4a49cc35a418b817a015a0adc791290502f649688190f4a02f44828f591742056c6a784a882b7002c49680bd10321e944828632817b24b440c87a510ee02f442694990da2) (ReplayFast.packedGroup 6 0x94e0e782ec84870e8c88381e8800300042f0422d999e1752036c07100da190a0e1c1c30e610636308861d00e5051e28a858d22710186030830f03d904fe0e391c680c3173403086a90cd90186336894500c21f3409f838d028e34fc33e88d8828f251446f8ef50d9a1b241a983170b1e117424e413f8f0601843e6866d128a053409f81471bf2006a0a6c5a10b1e21720a3c9450d5a179404f413f928a1bdc592888f0c4e071c0d88d4d155e51ac1ff872c81bb251409f409b86220bec43140618cda1f340a3809b029a018420f8783031a184430e949b01b906363c1894503aa16a404f886705ea006c30f80f70b12125431e873f0bbd0186336814701360534054821f128a14749cc8467049a097c3e681e9063a0b0403086110c3a4464039831701ba1d7c3b7878503520a7c118850119b903764a28f8510ce04447c84061849a07a404d851d273219b40a3814d04be22cc18781ed0f9a018422080dd031a07848cc89d914ea07541168b2503521bac3398d6e845b1e1435241d5928a18bc8fa418d928a073c07b818d003618bc07a86db0b4e44620c6c1cf128a0c445848e4c81ef168430f86da81bb026c28e9399049a0184227844d088207a43368147029a02a410f894504be09ac3e6840b0832045c17c856701ba073c9c7801b01eb057c3178403110218fa06ec94501ba006c1f481c704a6126a06ec51d06221264129824301b901863e6866d028e053404d80a9043e0b0412681e9063a14749cc846704be1f5c459830f03da09ac0c6827b0816230c20c8d591cf6045c5678e771ce2425c1b980f500c2078474080f703aa0e02030c9450a3a4e64126825f039e03bc14f80610d062c940af862f04590b060f48945049a01a41cc8785063207847c281110e2109ee18e89450152087c3ea87d70a3a4e6445987cd031a46641ab81e1039e099c339831d27b64792133c6f10a9d063628e939911660f5c13589d913a62a2469c8ca711e60dc41b9868d01ea06344d286eb03521dbc592815f038e08b622c81b4831b16ac43785b30b6218f428c87b11fda076c13d414d8136051c33687cd071a185c7bc409b828e026c10f853d0cd905269c7801a81370c3c0f685af028e0f5c126866d04be09ac3e682470fae19440a49399031a0a7c4a28409022e265c26e809b039a071c59281a904620b045388d8b09d616a4433850d062e4af204dc25f049a0c3c0a383d703da16bc12387d70ca205249cc818d053e10241358117132e137445c866d0f9a13c4592818f0136288c0f886990c5618a40a6879d15cd026e4db809a81a3113417c409b8cda097c126830f028e0f5c0f685af048e1f5c32881492732063414f840904d6045c4cb84dd0f9a13c4592818f0e6a17ec51e8969128a1f3c45c85a901361da443383050a8e07840268041287e099c0f4868d045a0c7432480d10c51151e2a381ec89e3097c12683d70b5e19449cc829f09ba25142ac9119271e4a2404f44dd84d61dbc34181a9058229c2204c1490cda063412387cd02ce102426e807309e21e0c2acc5a7128a219c42e83110bca006c2c7858d0ab21432278c5a7128a071c0e780510f06138c04f886704920c442c6801a89bb251418b84ad8b523a8a204c1670cda251412381470f9a1dbc59281c7081212b403944098cda091c3e681470ede2c9422c81c7012225148438c9f051a13742ac833f035a1022233c66d128a091c12f826b0f9a200c005876f164a217c42e818f062e169c05c807302ce045a0c6c18d03e10fa63c289450632071c6dc91ea831b091c0a49399061e07b412f88b9028e09343368699031a0fa40d486eb08ce33ec0f444678d3216bc18e860923ca17240f043e9a7321a640f686510b5e22e412687cd09e207a418e860903c20344314879d0b924792068c1ed0ca21f543eb85af11721f345238a2f212e269c37980d10d7506360a49399061e07b432882470b5e097c45c824d0f9a002c3cb879909e218a40f4939b148d05ae401809e829319b418787cd0291054e30481e0828f0c3c33687cd028e05262d488f713e61aa20a3c25f0292087c3ea87d703e6120c47a830f03da09341359399088e054c32883e9159e051c461841519323e0c2bc8117101a1a7417c4153a732052410f838d03e6120c47a830f049a19b412f87cd0d4e1ac43b78b250d5e1bc437987970f3e1bdc3e6876f164a18bc0e3818f088e1f543eb894503da09ac0b58467193227c44608a2f0d76032c06881e927ae1cac2ac919300e618740a9818c8d7707b42f084c7193d05ae0f6826b0f9a2b3c5668a2f13de0fb41f3816b118e1cac08b84c7070202bc2f046af831e111c1358875134e27d456784670f361aba233c44707da0f9c0b588c308ce045a358c6a7090609349cc844704be07cc47a830f0cda06a400586eb0d5f479434686a9928a1f7c17646a7861e19cc0f646a58d060a7a21bc39903c10526336894503e6120c47a830f03da093412f87cd0d4e062c1d686810f9a10dc2d78148886f111c9cc8cc5086e204a0a4c9a7159e21d44fa87d30fa222fc35e826b0f9a1a941f683e702d6052420581d1041a2b6448f8cc508ce4e62352c87513ce22fc35e87cd0d4a4e6421d81e903e236540f085a929251a963cd89a723ca2b3c34e869b0d491a9e054866c8d4b1e6c1448c9905f22b5c48f454f8de6))) (q (q (ReplayFast.packedGroup 6 0x2f82229c33f284110362dc83be87cf1e843d18453081a0f9a280c5af1ee113fe97887a889e308cc148898289bb16a40ad44c182a2238c60544af9b1e1c620e5c6e50fa607fc38c41c592720bb42d487790dbe07140e591c71b6e217224bc607195109f613e82ec892b30d434590da890f2f8c5a490da890b30a43728c2488ff057c317863e88eb223c2ad8753169a13e4a54446f916a1a6c2b7862888d718bc00d4425854a01da1f1cd0701e225d21eac32108490ef618f847d0a6627049668254830b13ac0c243a58a5e00cc03fc07f02be360a1c9ce010e3d098e29883a4847b3cf474a836a83cb21e40b281e5047a098a1c5c52b01150dc62fe807286a3073c281431ba4a23664a2d42fb891631c216cc87307c618aa16bc1ed0b5e22e43ca806104d6268c4d391e51512291c22587a90a26194c0464285849a19ac2414243848606a43bc85a91dea1fec49c89a084871cd40fac1a906a207843ca806103ea090c6db833b039a0e42121c25b053e24e488388df1ef202a412181e90816120c805818a83eb06a41a8825b00a20a7c2d4893911662014472879500c21bac13586170cf23bd495883530cfe07b418b87fb0bca16bc43380a90ebe062c1b8883705b20c0417d82d703ea342c5318d3914de33644d28e571e0a1e9ca148553063612ac142910109050dc60c581ed0b5e22cc402879500c21bac13585670b1a143c26384ff1f1238f4251802314c634e45378cd925ce3a5c7829429049a0a14553848286a324e445988050dd60d4469f80ef053e49442d48ef506e20c5c3fd8e4286e3359c0f681cf0c2e15ec2d783b9078a093473e81e886a3073c33e8b08867b14d431e42ff804a0cfc22a888f04960e2c1c983b902190b460128fab19fe01bc29c42c18df21c1c8b742898c2206348c983170fce097425042878f5e1ea4405852284f31e4413c428190fe1c1c38290fa847722046458164820b14bc3e440b78ca2460203fc15908e23eac0b04069872a01a41b88289016e01fc13581e9063a0c640f882810a3a11ac1608273015a0bfc0bd83d508de013c1118791025a0414804833d090e459c1a881a9047624ec168801f043e01ec241847f077a01841438ffc88df244c34082c285ff01fc16080ad05021474235837103d20c7405b828900d221bc370822305fe04b419e81a922ea244c81787c504bd0b0605b8df100d10a06034807f016e0a24140821f12760cf2140c069063201fc05b8289090a120c14082230f220bfc0968105035221848ba823b0dd6169412f911908fd0a0603f8069051202dc140822303510a0603f8485090601a414480b705020b041f9c3d502f50a0639a807f03d20dc418e81f10b6a22bc4d38acf158212140348289016e11d423588bf063209ac1ca8487009e1e446f881050502459c139831305b207d415783f30b961cdc8cb846e890b01fc0f88069051202dc1b881e9115e11d42358699000a2b34223851b11e60fac1394475863224bc06f879109b911c629b87050f8508d62268811046a1c92237c2a704aa08344e2836305223d845678acd134e11f421bc23313050f2600291f8850f0a1c566439b90fe1c140b0840686a345d485940ff86a214bc91780330c7a06b407f43998a6a04421c6d0990dfe11bc3e185350a6e14bc088801b06f7446403b43518dfe20ac24a42238446024c1c6430f8f86336c297807280ff0c3c034825900fd0cf617f8d56816f01a41448395016e0cf202cc05903e10cf618c82a1809e1e448b382d305010a261b89209086e07a207fc01b0542130207ec0ff01fa005a143d1d314ca35745158d2f11961cdc2e585b700be0d4450884cf0e39081e50b84af0c0506665328d5d0bc502de3f0819900d20dc405b839b05762fcc90483c90446482a0ccc0b7241201a40cc83d508e106663f08371016e0e6c03482bb24120e549cb8199016e0dc41cd82bb17e60e549048441088e2f7c0e4cdcb0392108c19e419985762fcc3e683190fe62fc448a8cf7281e2b3432c8d5d17ce232c2059296816f1fcc10f837b08d60e54034870b079207a41b8831d0732372c3fa87e1003e0c640f081c90a520ef405b82c3122603bc8709250816f059c0f0826b0f9a096423a811109060014208912f1f624304566941d15820664143828b051235642bc89d705f20d8c3d189891356269c1038435016e121223ac1c906321f3424b8711081602b4a0e437b8fe60f241bd8069072a0c643fa892f06050f263e6837100d20e5418c87850fe6372c3fa87e109e211d428081e904e60e641e481e08a0301a418c8371072a48241cd83c917cd11d623583bd003e01a418c83710d7a0b0c280920907362fc40e4846b012a024c1b8839517c614545668d5d1d76232c8db8647081611c42c0849708ea4a1c0ac45159b5237cc2208bdf2232125a280c6bd0586007c1ca81e9043e0c741cc81e10392140428a85298882111c24b91190905145635e80ad03e223c4a0e8acd081610446ae860509063aec0f681590c8e1602280c691261237940f844f1925e384a26ec92f063244cc7c28528892b14d43e14467831a177c204c535074b187c31e437186e20e9217fc12d0f220c6417f81051042088a1d2c05704990e363c88319012a167c359810486e30934187d20900d21994a1f8049067204b217ac159006509ee1a183a5085d) (ReplayFast.packedGroup 6 0x614089404f809602ac001818b035207b40f482ed009e0a7c0a3c1511be1013e00f86e3040240845c88a630ba22692025c003015606a40c5804b0ec60a7c3af85a905da013c0a38042837f251422a8df100860c641db8e2b0aba146c2ce91b0809707a4191832103521b8c0f6826b0096132c1c08965037e0bb408a804d063a093418f8483128a1154388945b053e0c1410084ae837f00d4190832304d607b4265838112ca0f544e585dd043e1f343ed8715006210641ae89d91ae237c414f82dd009a0454176404b83d221cc0d486e303da012c0df871714d6257c2f0864705f506fe0f481ed03521b8c02588730f9a0bb406bd2511be2191c14f85e1040228c2025c01f006a0c74126821f04d6032c06b80d50bb60d3c1a681e10e3644345368ac1137623443e687db0fb208346f88a9713920a7c02582dc82eb00d418f868882a30c641e682a0825b007c20c866101ae266203fc4170406320a024c01f10221c9a001c12d17c202ac0a88049184a309c00181bf185d000e01a801f0ec230b457f89151a1e2aac6ae89d5094a34bc03f887302ea074460f860f000617da03fc035003e1d846168d0f155234e448a8ab114ea27dc5558a2b063a0c8c01a801f17ee1d846168d0f1556001460589150d7a2bfc2e18c29156229d45548d39146a307c176824f0262357c6b087cd081601fc956424f803e34745c689151aba34bc252800514461a647b3893703a218d425b83810956477a024cbe10092140a0bac01f083235840ba8ce683bb00d415d9431063e00bc609412d825a06fe01a80370b5214741769443292601b4711415b82b2055e7b7807e825b486c8fe82ed009202ac07281570ec24ff2024c27b287e012409683390e21055e96b85a91a1e2aac5328de104ae181c5e58945039e010c644815a81cb00d429640d9928a37c418c80430f9a3dbc4018d83037e171a055c141015607b40f4818b05da07c42d687790b520394034824d04b61bfc40b80d903da07c42d69399006a0a7c10088170dfe093418e85a90ef207b410f826b128a4944a1f81f51e2e09bc42e86470d1a0c4432187cd21c205fc0ab81dd09063a1c12792590eaa044488f41dd88222cf422389d703b9055e00f89a514c6274c0ab425b806a007c18e818b043e01841d689a514c62aec4e9894524a2191c468840b01de0a7c100815787be1c72072c0ab03da07c43bc85ad05da223c0ab86ff102e356c2ad84f9169a039471b4157815607a4176806104be0eb401a801f043e49440ab86470906104445d92e882af251492883b903ee11542ae856a815702ac0a0c92d103e00dc3bc85a90282219442e89f3059e388c36a40ab84ba2f8412d8c2f184a0bb408a87790b520d4c37f88170156036602780490a2e13e44f18f1309d102ae01a801f185a24545f08aff1792136c3b3838505fa2aac5588aa9181629946ae89d51ae234e451a8d2f1d7e0b7c0558bf71eb6055a055c035003e30b469788170dfe307c57f836f111e0cec2ab8fa10a021a647b3893705a213ac27c860304aa066c23b80ab131a03647394353806a30b448a8c25090a091c73185511791097601a860723fa096c12e88170a5a30d461f8b0304ae010c5e54257803e24543b38201070a2aac5328d5d13aa21ac6978a8b1d7e515c0e8803104ad0cee44788170dfe1de47d084b309f2092c07285df227d097617691fd006a181c9d9852d186a30fc85387cf122a398c2a88bca84b701a40f1827a848b078c14f42438846144a0fac945102e1bfc3bc85a91e2e09bc5b4831100e606340e6921501ee11aa0f1c94506320edc28d83ee8153057c0ea8ff50319014e3bc89450632091404783b70086146c3a79384803f007c01ac669015219a421d8d6700a600d433441c584ba1272029c05303160eb428a825f00c207b40f486690b5e22e40f1939903ea090c0e241e384b60a7c334848b059609340f181a880a719a4029861705f74944176425384a61b7a029c25b26624f9419d835305f64ecc18e876704b609ec33488b90dca14a46178aff00a60b2c76b8c1f26d6309c2608875046219c46a889e114e245ec3a388090ad10bee12d835304f619a4222839105f6300a222cc2f113e2fda1c8c8b90cd218541c8853d092d0e465d5848b17810d4e15d8bf2867719a449e825b11ca0e445e485a90c2a2e9c0e7925106764ac433f8ef506a636dc18b8c89106e4a9424e439187224cc2221c1110036071c24d439188860dbc03488b507220f5c900850127660c741008767117e1b942948aff1db626943e889d302310e46334844305da073c1b788b5032a11146148c170b5e111ca1f839106761a344018ed123c911161b781950cd20bb403488b5240214a46058cbd184e0cee0e7893d24a216a43bc83911dea0cec4d044438cd2096c17681cf088a110c5e244458cd20bb40e7844508862ffa222c6690a7a19a417681cf088a110c60144458cd20bb445a825b092e09ec22244978cd2073c222849708862fda24bc4970a5111160e78bdd08870ee42bd925084d31114221853f0a9a09a41df42d785ae097a294c5af04021d9c3728e6e85af06a400586eb05ad148e5f98bdf123200aa12dc25b0cd1145649d85148a1f143c5f641f583ea097a28dc1c708be127a28ac6810ff636dc3198e188a27044424e450f874e2eea281cbaf074e)) (q (ReplayFast.packedGroup 6 0x31a43718bd9187a04644f08a71052a301c18e94b0823300d461e8c691226067c5ec8b1f14ca275471690210a96046418e8295180d067e01a879517b2067c4f08a51180e30f414ac0350c1e2efc149d43f24a20c6c91d845d0fce0c5c74f419f806a2c7c53289d51c5a40848348ec30a96103c2ec40b1806a02bc48993d3003a2fc400180b1006a306c6378c7717b231a49308c3d052629c40cf9390852700d460d8b1f14ca275471687d102320c74603819f88aa0a4a058c03517b2498401a801f18de31dc6348cbd180e4bbc58f8c3d033e29c456680b10c1e17e45df88f308820c6a0cfc01f063e1b8c53289d5220a400471692b31d8616e43e8840f04aa415c1c740af806a007463486e317b22fc49308003149616445558ab1155229944ea8a751a72067c01a8bf117b231a49e990210a961e540578c1b163e046418e8c0708aa00d461e831d180e2514149c31b1d9502be01a8b1f015e41a42ec419f806a007c63486e318ee27dc02492ef1a2a23bc73f819f286a18ea00ec01d00ad0a3e5e58c0d18722cf469e8b60803b050401a801d1226000c18980f384a20c64079425d800609463bc85a904a2090c91d82d5059e21948e381c707f9007602b81410039096e01a930e8483207c4978ffa837b00d461e40af881e258200ec0af003a015c0b8c0030be205c201fc7cd007e091a057c0af00ad041e00f81fb0e1a0d2c2fb8a2a815f007400185f104a10076057801d186a023c05ec60f176d007605781bd00ae02f40838c09063a007463886e5187e00d400f8c77003a091c2da81710c8e47420dec1bd015e015c1128241157634e44a28319008637c40b88803238e438467b81c71ca1090600f88c90473191c0b842258ef61f341238817240d06f601a80af011e4c1a057c003015e318c11c81bd0ebe015c01a8c6104a2191c91d8ebb062e2aec78b8d391006436c61a41bd806a007c6308d5f0c8e192c1288c4e815f00d400f80bd000602bc63b8bdb08d208041128e631abe0e4c4388647098e51ec0de42258f9a090c80941738c163162057c0bd000608e40b980af0ebe1d9c02b82510c8e48ec75d831715763c5c69c880321b62f2a057c01f0e6a17346af86470c9600441288bce8023007c6af865711362aac53290ef0caa35746978255141e0a9c4e789b303a208345548ca71a722ac46b88a2313aa0804731801105be21bc27a94851ba20d8c057869b1a4634520b9c035047202f421c8bd927a6164444d839310de21c437286e90dce2aac26381bd14463d141128035019610e444d8aa91a722aac4f78bd9048205ca112c01f006a15242a182248483000c1578241017700d405d4173806a007c0b98b1f054e07444e289fb07021074057943507da23bc173828e847308e40014229803e1f6c44d8aab1aba3d9c3ec82a7139e0c1c12a8a0f136608343e78aa9194e34e45588d7114ca08040088261160a521411488c706c611f434d84ba84731f3412180568023080416f830704c208e400886e9099e1c6a121c9450ef209442d489a1247508964ab86288397007c64c87a9056a160a0bbc4411e9902f605e808f242505c687b813f0085055e2d080f5839a090a05ec035003e000c05e85c117d22f0c1ee8aa91a722ac46b88aab1aba29943b3815717ba2fcc5798bf10e6a05c46af88cb0c8e102c0bb80f505e62f9c5ef865b1ec2160c15e81cb05be2fb42a0881708820e347b7815905ea1eec20240f5806a007c5f88be907ba2aac6ae88cb08161d9c6af86471552329c69c8a6515e61cd400185cd0d7a251412d86e110e242c4372819d21e2205c2a08441088e2f7c1c68cdb1e4e03d47b78467003607349c74171806a007c6538d3917ba2fa45f887350f9a091c3e78817071a2f7c0ca8447033a104a05ec01f006a2fa45e1876717e205c405e8d5e82e300d400f8be917860f745598a5b155234e43b3815717ba2fcc5798bf1048e1f641128d6104ba0bcc5f384f30d223d840b88e070525097640b87cd128a0542112c035017b191c12880bc830b183c026415797d2012c5e18767006a007c44d8aab1aba29945f98be915e62fc45e1818505e62f9c2918737066e11541128d5f11963cc432e840b0b06100c0e5815902ae2fb2112c035003e2fc43e682470dfe205c1c68067017a08949564185806a007c5f881851abe191c128425b82ee1c6450a82bd079509463bc9251228201448e384fb1e2e088e188801a830b00d44a28bf10f9a091c40b81518b521de442e40d7803e0eb40ba89a48157007c1fa408f80960544111404b876e0ec40474003800605ea01fc8170719000e06b804b072a000c0f681e9031602ac0c2829f074600fc08e81e0807f00d400f9399128a0e540d486e3043e08043b183a303c250fc0e7868d03e20dfc2d68acf134a298c4e9871b0e3217741ad840b118600fa06bc00303d2012c03481ed0156061401a801f063e120c22a8945068a0d241a388730b520e540c581a90dc6087c14f876307460784658943f039e191ca4f855d0936035c88c84c70aaa094487980611ca60a52128c25100ba4adc43b88790a0e1314a1b425782fa0a7a025c04b000602ac0d4818b0ec60a7c0c2c14705d9013e00f83571b662342025c01f009616a400180ab031606a437181ed03d2013c26385cf0bba28ac4d28a7113a60d64100829f0086) (ReplayFast.packedGroup 6 0xc7c002841107922afc5388acd190627dc72780491ebe07ec11b40a7803e1a4469c88f1140e1f643ed864b00be00e450f83631ec2065c097829a8107007c163899d04aa1a44371808314ae29c456689f7009223c423c819106c5020e00f8a0f0dc6299404190491456133ca43847c8107288c4ea8a65018a0d341a58eb52275007601a801f0dc607a410f826b09060c7c002841114e22b344fb80491ebe0d7c0418363131a271400e80a711960e7c6418ac1157643444d38d2716f205a47c540a7803e104418f87db0072172c32e8abb133237146938169149d007601a801f043e07a4241841104d6007401c88cb073e320c56080cd0406299c05340398fb618e200ec01f08220c7c32e80d31331001e0038039006e007476881dd0006007c01a851d18c200dc1238c350b6a269c5608275125e057425481cf06a250fc0a7880084eb00d46308c4f09863cc2115c5c10be218f201cc035000e3184631891517d22c3c00e822b00721a2c7688c5d092a09845664039806a015c0038c63003a318400182751a1e00e45554275a4c203666f88d4f002100e601a801f000e31841158c350b6a318c34c8057122a007462d8b0f0006343c68a8aa9101e34e449b80d917a209d45ff94311dfe00e451542758882251418d815c84c3007c1238d5d150a3d9c0d78aa30f4e195412a85210c420f54515423f928a09d2115c057000e00745f48003186a08ac9308147017908ae01a801f0be225146308c63122a343c5558005182608a434580e31a2908a62e0815b023a0e64019411d823a056c88c937908060a7419f80730a6e1904019419b823a056ca134185863a1b8c12a82a708fa27140fd84f0825f007c2dd864b0a4a18b208ec6450fca0e92058c01f0c960a6a057cb451dd9001e02b80070006007415d80af02fa00dc12380b1006a04bc53889e1136e241c01b8761023a2f2c61c828f040238b494083f714da2fe48918d43063a08fc118880706aa463c1ba82610336153208ec01f125a1b8c3b0851d0b6a183c08e84d308b621ec1148edb030a2e9a114c03509a621ec22d83f7125a2eac0c2c4a9243a494208ec01f0c1e14742da86e30ec206145e38bad1db604741dc8bf4830b007c371831f0822269c55f8ac1174e04c4468412f806a007c371851d14ca00147168bc707ee2f2c5e285b51f3502be01a80af006a001c001801d057602c43b088e50d7a2f649e9812f136e2aac525891d15b62b744b689d1187a00d4307804d177e0b7492882af247504be01a8bd9125a02c45328e2d0f9a12a2058c17d006a007c01b8c6518d2091c768851d24c22f4c5b08a6d1a864bb460a83f7186e30042da8eda800f08a40978761030a001c11580b084eb4d243a085a7054644646ea424f803e1f6c46582bd0e3108be00f87611a1e2aa469c8ab114ea2aac48a822f082a528a117c01f1aba245426687610dc627dc252863507a2400a115c91501b2226a089c945022506160588185122a08a60038c3f0c1e051c5e0411381de0d4488c40a3806a000c2d480431be2051c08985f50b1a413c05182da830b007c0588247003a3b4435e80030b9a04bc3b08d5f11362aac5588aa914ca357453a8d39146a37846858a1511960af4094818517e6170c6384185803e1d844fb84870452170c61c412f800e00740a38526816300d400380af987a00d43078147177d004602191411b05001e00e800324c202bc058812f0022244c48a8c6b17b61b8c0038a71187e183c5e085a9287e494491d87e70c32200c6c18e7f03660c6c6044007803e24545ed820118d629944ea8a23000a38b45719021183a230446187d9033e0d54739887306420c8c00386231fee1a34a1f8bc0802304bc05880af003a000c0088a4b155629945ed9261000a30746f08ab11ae2067c61f801f14ca08046ae8ebf1a5e3d9c10689671392061416e4011815e04bc058801d0022000a111c9451b06217442f85a10445004600f926114962aac5328de1155228d469c8ab114ea35c400280110dc627dc1158bc7179608a40cf422b803e292c5559261156235c45548d3914ca378400886e314ea27dc117801f14ca080481084c7094a35746978a230b9a08ac7b380ab03a2095434e8a13141e23c413a8eb5032e11f4318422f955629941009021098e49846f08aa9146a34e45588a75045208ae2f885c10bd508a600f86e30b6a28ac191824e802300142e68bd3182a080416f819f04520042097c0b1015e00749308003247e2fac0978be317e624546878ab114ea2aa469c8b8d155234e4555801f17be2bcc0cf89370b6a28ac1158bdd0b263bfc1948327089108ae22089450636199a0cfc9450b8217c423f8dfb21ee187c368801a825f02bc00e8beb24c22fcc0018be31a1e2aa448a8bc3194e29445ee8d390cce2514a1f831b0d1a11041e34119803e16d42db85b90be20efc6fd83d91b9d02c6057801d24c21af400185cd1da2091c0588119122624546388bdb16c229b46a192ed183a30fc00f860f1782073c92883510be248ec88c85b5062e128476d83b9181104661238ed124c2292c7318aab15de170c5ea40b1803e091c00e926117e62fac5f68bc3241624546878d351a2a04bc5558aa9045e08ac5328d5d150a34e492a8acb1e9633d46ac83db0ae102be01a801d24c2000c5f893d318ee02bc05880351226)))) (q (q (q (ReplayFast.packedGroup 6 0x2784538805481af07a410f826b09060b8418f89db15822aec0fd83751a4e16ec14240a786b60e141a989e714ea015656680f9090e0be200cc00703d20064053803702ea0eb412f806100aa244c139821f0a3a192c0f885b5070a0e0406b8a8914422aec26681dd0286102c20883f7080a335c1418803051d029e0038273043e006428e864b03d200dc03083ad02ea016200ec3990e6e172c1064019803a001c0f880ad06264e6413981e90316087c13580030b9a029c39a8083090600fc033825f075a00645678acd14ce275c6ae8a8501920e6439b85cb0816017c16381d11422263c083871d023a093418e835303020d6208ec0030b9a115419b840105063ad41824019800e000c10f827327320c4c05681f103d2007405387350106120c01f8067075a097c0c5826b0b9a0b3421c833b1006202c08e8ac115862aec53389d71512281c0a7824d063a0d241ba81b906be16dc2dc8989071e07ec00c8355083206063068f8a829f11041d6825f09061d7c0f881e90316087c00185cd06de012c31d829f031e065c10082ff0e3a053c32584cc829f0cdc6828475060a1c041418692823b4e6418980ad0676000c10f827303e21cd4041848303d200fc033825f059a11040c5826b1d7a3cc40c086470b820d24244824c814f07c40568313273209cc0c5821f04d617340d486e3014e018412f800b1ffa3a645678acd0cb619745338d5d150a03241cc8cf503a2017c0838a1127b9029e0cd84830ec60a7c37181f1015a0c4c9cc8273043e09ac2e6829b0fb61f6438980a7159e2b344eb8e771aba172c163898f029e093418e835306b216ac2da8f8b26660472053c2e907fa11040b280a7023a172c20c865d0b6a2aec148847683371d8c14f83132732087c0c9824d029f049c15c401d800e07c40568313273209cc0f4818b043e09ac001801d0e6a020c241803f00ce097c1d680d115822aec5338d3922a2502c21c833b03f60a7c405804b049a0c741a4835706c616dc20640d1831607a410f800303e21cd401f806704be23ec1d6826b01921cdc2e581d101a22b3c5668a6722a207ec1a585f706a5034610f818b0e6e07a400181f10e6a00fc033825f11f609ac2e581d114323cc4064840b075a0b3419d80d108820604126818f00960cdc95682ff053e10040b0940b0506128c5318cd9050d019e3ca819b157634e417483fd0882059408e864b0b6a12ea01fc21f0f9a018401f86ff102e192c2da8cdb00ce1f0c28c82fd144628845668ac505d200b4220840b080612c419f408386264e640f4821f00f60bcc025824c803b07a410f826b0b9a06a4371801d07ae020c14d825f00163ff49848acd0b8235740a7429b87ae066c55d8d3905d20ff42208165023a192c2da83bf05230c7414d419ba33a3cc4323822881070f5c371821f04d601840418abb1a720ba41fe844102ca029c08e865d0b6a0a6c18e83568107087c3ec87db0f9e01841eb86e304d6172c0e889bd0106093418e82350522066c5678acd06ea17dc0fd8436833712141a482f88107172c01c87d90fb60f5c2e680c50c96020c01640c58b82066a053c7cf07ae0ff40b280a7023900760f4821f090600743e78805018906e605c82f9089a0ce2068c34f03020cec19c869501a1064e00289e107921ce48d14081810206e423c86c6814f00e4348864b0fb21f6c242843908f2029c1b18a550325133e52c8acf090a10e423c83630327064c36344bb940e12ec0cb8328803f007c6cd43e7803e0f9a1dec01f09fd08d600f823485b3007c16c40b7803e02da142c01f077908b600f822c8333007c142406d803e066201ac03500d9133600f8dd6850f007c1434059803e0162262c01f1ecd130e01a8642898300d432f44b7806a3be2063c035018d00be01a802e8183007c0604265803e099214dc01f053512ce00f8ec68957007c4284497803e354203ac01f00e9032601a80c887a7007c1e94377803e0dda0d7c01f035d125600f8d5e891f007c878448d803e5212245c01f228504ce01a8132890f007c4fb4485803e465a23bc01f1b8911a600f857488cf007c3114449803e3b6a222c01f265d10fe00f933a8877007c8f24439803e381a181c0350605107600f89988827007ca14440f803e39ea1fec01f26e10fde01a848e87eb00d424643ef803e2bd21bfc01f06fd0fb601a92ee862700d418942f7803e0bda179c03505e50f7e00f8d1487bb007c9bb43db806a4b72161c03505850f3600f91de877f007c8e843b1803e12da1d2c01f15cd067600f819c8327007c0c9439f803e3b721ccc01f1a5d026600f80988727007c71e4391803e425a1c6c01f0af10e1600f89a28703007c4d44375803e269a1adc01f10e90d5e00f89a486a7007c515434f803e3d821a4c01f1dfd0d1e00f8da88677007c4764339803e23ba194c01f0c550c1600f87ae85fb007c31442f5803e23ca174c01f11e10b9e01a8c06843f00d410f42df806a2fc216dc035177d0b5601a8c2c85a300d463442bd806a31da15ac035087d0a8601a8800853b00d46304295803e2322147c01f0f5109d600f87a6846f007c46541dd803e23420c8c03517b105a601a8c1a829f4c2447d86e30e6e3af42e58647054e08344e2812f0d1a1a5434b863d06c61464a1c8cf505d24494543412f803e33349808acd1fda4f0a062c01f0dc6) (ReplayFast.packedGroup 6 0x7a418e821f000a111c4f08cbf03e101fe00c8df10f9a010c4018319000e062c37181e9043e000c1db808d0a36120c6c1831f000a104412f8acd00fe191c2f8855d0c4a110417a407f8032010c1db83190a361674024d1b100910046003821f03d24e6400b81a900fe09340c98483063a0064001818b0ec60a7c371826b128a010c401801104be028c1308acd21b607c2008cdf10f9a087c0cf80110c8e016203fc0190006001c00b818b03521d8c14f875f273207a403f8483011b0cdc4a28df106320edc22a81bf03fa0c0a03fc5a9043e00145668945008637c41db880306760ce434684410aba1b5200bc007273200640f48003002e244c053807f03e2035c046824d04a20c7424185b50316087c11281070226097c1d681e1096601541c288e7089e080c0fd8a89051e069c28f8cf4811b005c489808d00fd047622a81cf06a20ee49b740d7800e07c400c8003011a0934128808f800e087c0f4800513c24f8c04781e0811b006400181e304a101fe0039399002e029c489801903d2062c10f826b000606a4371807f00c2097c005808d053e0804a058a6314da34e45378cd9140e350c74b92811e0a154c20982751a220934290848308aa07c434c85b505ea015431d83d50636065c4e081e106520ac446284af023e0d72046c007273201fc005825f00c2062c0d48017014e244c00c81e900060c640f886990b6a0234241811d049a115419b83b7093244643c881fd037d023600381f10b6a1a64005825f00c2062c0d486e303d209ac18f80d7088a0ef43238a210119047618e86e300aa10ec1de8385040607ec22781a71512154a03fc007031606a43719399002e029c10f8913003207a4001807f053e07c42da811d090605141268455066e03e490e8180828b1b8c1cb88c3089103e62d490f7228249446fd81cd00a2186c2c58f6f1e4203e208ec31f167a350c1ad407f8032000c03f923b0fce37c208cc09510361d02053c9130032000c0538251021b05c400c40a7800e0064053825f00c2000c2f8891303d2062c10f81a90016043414f82011c5a298c5368a6f19b2350c72b8e9708263444275824d0506120c87b8dfb1e5a138488c814e821b029c0038019000617c448980d70906028e00185f121ee37ec6f880a3039a187c26b84e100e6044422940d78632001c0d481f104be00640f4821f000a27845388e4f044e49443c8859d03c201249f1824c814f000c00c85f1000e067c05381f50351029e003821f03d2120c208831f0032062c0538abf00220a7a053c00703161b8c10f81e90906001453881f1087a26dc18f826b000617343ec807f053e080459e879313b2274c6638d2706ae40842db80a7141a087c0f4848308220f641b1814505ed029e59e89d31a4e08043ec87db000a26dc01c83d103a2272421685f7060e432203fc0110031012618c83b708ba516c13c83890932146c086924e802f001c9cc81f10092000c2e6800703d209ac00c86bd0316087c12f85c3159a2784030807f075a005c34c85b5126e436c21c88030016202c06b8483023a0a7c100940b19060154531841906420c8c50382b70761005e00c89450006173400381e904d61af40c5821f04be170c56689e1136e018403f83ad0b8217c40538119090611fc8e3811d053e0804a058c8314c6331c2058cd915863af4094854504ea0c14406880b0506053c1268449069216dc2dc854d2192005a0a7c4551d21047600c8945000e07a4001811306321dec0258ffb03c23d4412682a11b2a4464164844121ea12e208cc94501c6035a053c25f0352038c6664049800e01249cc40559d0a0e12024c00703e2006400189450092015434c80a701ae120c1288107902e251418c877b1ff621940ab8f6e81af07a410f841100f6507412680870489029e10f87cd044a090a02ac1f50031012600c8945000e07c40f4818b043e000c0d486e3014e035c241819f0d3216d40248655052a166c56085432111012600381f1000600640c581e9128a06a405380d70906067c2da821f00fe1b8c1358055053e080471684491906298c20c8d3914de28d41ab8255126e0e7c02483d50c7613b41e64055800e07c40018019031607a43ca89450352029c06b8483033e087c03f826b02260c640a781e11ede059c0e6842300aa12841db824c81af087c371826b063e0014208912f14e22b346418ac1087a07ec08c8374814f001c0c581a90dc61e540f8801903d2087c00187cd0fb61f6405386990b6a035c08e814f053e0804083838106a611a423b8a21049a102c14b8328820f0a7c10081f10b6a1a6410f826b063a0c84191824d08aa060408383d504aa10642628ac11576275c8868a0708ce39ca0c0c94524760c5c21081c4829f37c400c411d83e216d410f87d90fb61f340d486e304d6191c463865704aa37c414f8201020e0f54750835a820f128c07cc9451bf616a487b914124a23e640e68d8300a204e49c340d78b6a1a6437181e9043e09ac24180d7063e40b432b884b101e0f42053c007043e062c3ec87db0dc6006435e81e9000617342f8822909060c7c0028a71159a10f402480f9053e080459e808713b6274c1e380a706ae17fc3a340f9a9760062053c21f03d2120c208831f04d60f2c7ab816d13a6349c1ab8b7905ee16dc2dc81db0896005a02ac1d1046a0c7437180a7030a)) (q (ReplayFast.packedGroup 6 0x6328831d145a357451184ab06a607741e082fd0832105c1338001056d028e328859b016e1e8474d40a181ca24540e789450a0202849d990f7287e191c34680cb0c0e2c0c5f1831d018204b44f08acd0676028c08b859b0f4202da065c50117c2307c18e80c1159a436c40181510f9a166c3d083be8183357451183531d761e7417e407b819a0bb4003801900c604c4049800d019a04940ca8501287e4944346864700f6087c13581e9090607b4126806104be1044002844703ba0eac566807d15760e4417a86f31a4e281c1f3407b81ca245405080c10c0e303403d8be281832f8403d8c0a812700640038063010e03341764087928a073c1dc9159010e024c22f81090a36126c09d8317030e07dc15a4087911e1dbc37b91c70036198c42785a1049613f442e94371b96036c09d4075990e436c64c8c0c80c701d4031800d0032001c066807785da1e0c2d481f10b6a25140d4939903d24944a1f81cf01ae01dc22c81ad0182097c030800b0bca1bac42e90e1010d030622c87830fc23cbc1ff873309c613641bd4077a87e49443c185a903e216d49cc8699128a06a405c861b04be0184005814d0b161bac6e590e10a1a05fc2638077159a0bd422080878aba10141dc8283049a0c741de4077843e07b43288a2d1aba003c2f0834d03b901d600c80070152006400381eb01ca006400381eb00c6003403a93ff0032116400383e9038e24543c1894507ae021c08f8aab1aba2ad490c840b0f9a127404f83170bca3c9c03b821d09b21cca043c1eb128a307c0538bc90d321f843b2809f10060f7a03ac1eb27fe1e0c05c891503d625141eb80870ca2030408f8aab15622aa46ae8a751a7248643e6816b21b630e403a8bca8183251406e8df10632010c88c87cd1b96200c0bb940e810f0f5c46780a680c7021c9cc8063001a00640e389450906087c0f4800513c20c7c0d48093000e07ac0f681f10c120784928943f09ba00d40d881b3053e40dc12683b90276126c0c482b4810f00640038087015307ac9a240878032021c0609200810f018c00c8007010e07ac072891508220c7c0e389450b52450436e864705da1a340d8841d00f6032c05083b90275021e06093e880c7018c2418007003200340f4821f08220c7c0d493990f0607ac0f686510172097c030800b05ae1bac31240638032001c0f580e50032001c0f592010032001c0f593450032001c0318647001a24540f58783128a02e4176943f0d1a186c9d9814d0b1e1f340218ebb157634e466682cd0666021c60a40638032001c0f582fa801b003400380d500320eec0f881ed0c12018c0f0400d800e035400c800d021a05240e3862f08b2057c05481b5067e0cdc0874149928a1dbc8e38149039a05520a4c9450ede471c0a481559b96217442f85a7293505264a2861d084603dc0a440d7928a037488c80ee801b035400c800701ae30fc30786071782003461741478c1e0b6a074c3bb05d900362eb85c10be200342f79087195603a410840638b522514a1f92510c5e18740c691c700c505161dd800682631dbc17787e109de4294843412f863a18da08fcd0f0c0e1d945e540d5819a035400c811385da04364a2943f039e494430f862f031a0c2400d40a785aa2f246148765014e343a06ac0cd024a033400c800701ae07a40f680d50905041e4a287850632146c05c40d5843e104418f81a901a607c412f80610b5a1bac1bf84d5158203540ee813103c1035e066801901ae0392069c9450f0616a43f080b9095a071c317831701a5035e003891501ae480400293e881af25142d48acd05da50fc928868d0c3a063419d8dcb10061862069c18d0db5033600c80c183d6001a05cc7e1044500660bd800707760062051c0c1091a02e417c869b067501fe1778ae92105013e03a8ba6803305ec02b8313000e07a400c802b090609cc9cc821f070601840059309009d006612c81a904e64e64135821f06261c2c06683d703e202b400c825f00c2002c7fe86eb159a35742e582f1154601fc10689bd14fa1db4097401980320704051407f8b960bc403f40cd835209cc10f8483000a2b340f88ffd0abe097a027c0cd03821e0c0278877019b1e0c27285c12342410c43f86fb0b460584574821d0842101a053cab1155229d469c807481471e143f080a30ada0cfa051c7850fc23aac1728164811f1904322807280ff2a8c0e8404f9b763c446e58159284d00663c286f90fc2033c172856d09ce0c2c0aa942680232aec0ee4007800e004400c804f059606a2027c007002200dc03083ad03d200640c58257006e05d428e82010ec60ecc02a401787660dd2008c017000e4e6400c81e90316087c00180110e6a023c0278259009601fc1268483063a041c089825f075a04340f881e10b6a12cc1c288e7089e11345448cf50ed6147c17c8a7a811f004400393990032001c0f4821f0006013c112804b049a0c7403f8483020e0eb4086823900b101fe003804b049a023c0f8404f928a0942008c0170ebe001c9cc801903d2062c10f826b000606a43718763053e004448980431be2051c40187cd03c201fc126831d014e120c06c825f0146179406b864724760abc027841903e21a642da84b306ea113c2268a470c920bf2027c1dd009e2b0456180cd01a6275c5448355097a33d206bc3190b521b542ce861a814f) (ReplayFast.packedGroup 6 0x3dbc4a283b50c3248ec07c406d8002001c61a85c100ae17c489e80bc805711ec9304007800e30dc365800100da00041d7832f11362aac8b58c650a4e00ac02b406da4c2011c2934007800e30fc54f8007187e05cc0008069987e179c9d2404b800217042f8840908ba0ebc1978fc31ede527400085c10c8a14bc2e2809706d1001e3b0889b155629946f08069009600043b0889b1556357453286e3049e2ac453a8aa91a72001c0bd84a5045e012412383af128a0ed4144825280d7198420a802c80971d8444d8aab14ca378411784a5155234e43718d5d049e2ac453a80070092091c2e080570be201ac00082470b8217c420483af00965274188852f003618bc115406b88821174174868d067901a6606805724960004033c5e71269016622383251a72329c02c8f8280c70004613861500bb009c5dc4059891e0e3402c405b8002302c30a8027175901660ce9432809700041da8945075e146c3e682471b06218a024c76111362aac53286e31aba093c5548495046e495420a8129099607442e9822c807f000410a820b24760dc2014c47b0001007e0b68f06803b00041e18281003a21ec914850b0a5e4e0200ec00107860a0418c88830d6e0cd40818537270209e200cc001065e406479e808b1ef5005e1a18000802310847b6400588fe102400d40038d42112c1e3400180060014000806903c610bc00893930cea07a2008c00100d2001400181e3128a021c12e4003800201a40028003103e2812001c057000200140348011085e07a41d181e1111e0e54001876f002e120c19b81f724ea193441082e3286d005e02b8001000a01a400881e927320c4c02d400380ae4e641898001000a01a4008842f03d20e8c0f08273043e223c39a83950006062c09182010106120c0fb805d24ea07c4410824b286e00fc38084fd00ce1d4c12f875f22a23244068401184fe012a002c011000a000444f8068802300440008069000a00dc01782bb0a3a006413d821f02ea06a4139825f00c2120c32586eb0822005c0ee4019800201a41ca892f08c200dc017831928c6127c1ed818306060c2c00c8fb507c9005e00b8ac0802300040348005006e00bc15d851d072a24bc2308011043e06a413980610906062c325841103ba2b045338e2d053e0c64a31849f07b6060c18180191f6a383a00cc319125e15dc06f8e9f0d6900460008069000a0aec13d8003074e049c5b28bb4800b000403483950032007c0f4800503c20e8c14f8319002203743c28df1128a372c18181cd08ba048425040118032007c00281a92732062c371800303d200040f0894507460a7c18c81f104d6087c034839501b2010c6f88791011a097c248831f082200442ce86470be215742da8699088201f2008c001072a251403483190a360122002c00100d20e5400c801d000a1ae400f81f1035207a410f81eb24a207b432385ad00b2120c208802904be018437588bb002100a63c1925103d6073c05c80d3021200d409d8f110051016600c800503d6007c03b810c800b00644a2801f273207a410f800100d2000c08e8483000a2b344a2831b287e00ac220868d00160bd200fc059003e484a02cc01f17c6006402c81eb242d016600c8945003e2f8c5f9800300b21a3434c85f12135016600f8be90006000400c8bf305be245403492510056191c5a4935c80572514149401f803200041d3827b003a2ee45e08001074e09ec00e82db128a0c640348395122a007c08380dd0a1e00ac2608acd165211041818df080571154044401f80020e9c13d801d05b624545d8894500d2000c5db85cd0dc61d84015801f0d1a1a642f88dfa80570e9c57582db072a251413d83190a361af426085c300da11545dd87cd1b0608fa00fcacd07d60cea00ec94506320004034871101de073c22e85a119121b7c870934880330ae400c805706260004034839507e600ac2418455039204d40bd401980ae06a405681f103161b8c0018273273207a4135821f062600040348127085e00ac3b18483003204cc12f806d0ae50066371836f018a0a6c32585b501621f643ed8abb0b96007401684cf068a0dd2003cd5d1f923d7c055400180020aec003801f003207c41268059059614742da803704be05d40d488e113c201340f0812f04ad016602c83bb02f5016628e821f04e6192c0f885b5006e018412f817503521bac1ba80590f06291c560860d099a07740f08143081610441fb817b0202082200cc0570002006402fc2ed009b073c49785a924a250fca4990e10d5627cc7ac9112803f000400f805f03e207b430481e1009a05ea02fc001003e015c176804d8aee0ee40e7809d13e5007e0008037005e0aec28e81450032087c0d481f102ea097c03084830b6a1bac208835715760774325889f04e50066003800d83d6015a000c0cd024a0334176807b01260034066850100c61cd400c80070e16035c03f80a103d207b41268061053e097c10f831d03e21a64051865104d60454a1f8001136e278451b8acd009a1bc4379805f05ea0dcc00f880d01f9017e37986f103e21a6410f844111ce113c226805f0ace147c30d82fd035a29245108a89158a1eac0ee8283222d017e07e820706bd013610f865104d60dd41c08a471582257c1e082fd03ba148420c8417054e017c12a89cf150228444b4876909a201342f0806b05b9))) (q (q (ReplayFast.packedGroup 6 0x184c6e585d709ce01140e14003803a0174001806d1f82227c02b406d803a01b402b405f80be000202ec05d003901d65e483a9175d010e00081cf293a01cc1fc80e70275007600080b7000602ac05b801d00060e5402b808523c202ec48a80010106089403d8df10086102c8c985631006471c11b807503a90216000894506321dec388857d2326169c7a89091238e06cc98e40759af201d2016c00101720c64041877b0ac209c4123802d2326142c1598e65034a21ec27c808509ae211c3ac8511042e09b418a91bb06d900b600081650b4a138443088032612191401640bb85ce0e8416d40b99a6e000205bc0b705da019400e40b7803a0246043805680c7360c7b78862803b0074001806305b60ea40c883a105ce024401480a38c2a0b52048c01d096e018e00e800100c602ea00ec001000602440558003012200740288057072a0bb4012c001076a009491d8677086252748ab82bf08ba083c2f4830d0115009600089451bf600ac0128f990272464c99a82be803b000405180570bce024400e9344816349440e789451a96456428d92970036438474f401d8002179c92880350c8e00740e789451a961a34001839522b2140448a80b71d76166c9f48ac11576146469c8a0705d2110416c849b0aba0dd40588ed0816f00042f380350c8e25141ca81cf22b21f3409980af0aaa02c424d845f1b0649da058c40b1d3a200c93b40af8002179c01a832f2326527426182c108ba039c992873d06d9028e00080910006028c055c0271f81028e001839500ae027417680a1800217c42e0802b0bd617bc2709334813b00041da8945039e456404b86db0c2206348c983170255025e30f846a8123015c048809d008e0bb4025c319128a16a4021879101b2025c848859d0daa012c41b409d80ae011c04982ec812f00048c98a27036e4cac1808eae812717c42e080011be200ac25a80250565024602b804700520bb2023c0470001023e00085c101d63eec10d808f0bdd02360008f6f0a5e4e042e2938281130004197850b0c8a07946c34087928a03ca041c0010ede1bdc1f840678cae019a03fc0010ac20902029c0010dfe014c3e284710e7a0cd497c80ed0dda022a038c0010bbe082c05f40538b821bfc038864501fd012e04a80910c35000e0008057000625140798053009501f6188821280f70004021813f036d014e02b89450006014c032825105d901de176806580020cbc156806480db000444f802680d7000427280eb0b2a17d40b2850521c206aa02fc3871b6a0004075837d1ef5000e001805f00b60004031c5e701c9017e00180ba803b0074000400380ae017c00181eb05d9017e0008003003b0074013400380c6000c02f805680c7000c031805d24c1018e0008003006e018c123851d00d6179c293406b98a20fd4325849480c7000400180371da2091c28e806324c2015c2f3889f00a205745c092c9064a01ac03484c724aa0e4c53185b5194e15fa034c001120e49740ec8431125e12a416985a9207201a42318f5913e613dc240833506c901a6000890724ba0764218892f09520b3c034849c80d700042f3889f25920c94483925d03b210c4157892f09520b3c02880370a3a110424e8069098e49541c98a6314da16d42de85bb19b2329c4dd8b03179630e45d8855304d208c408d91a680d316a42f585170d9a20e49484067882a0772031c00300bb05f402b405b85b6183c0de404984fa0002001c0010006015c024804b00ae016600083b5075e00243c1801d00a20164037843306c2527426c845d09ee144202cc001001200740288783076a25146e58613013e12b427183110a22033c695404983d6000a00fc049003d012e01382ec809300044a283af00de073430e949d01ee117200fc00100120074028801f0f060ed44a28dcb0c2612b404f861109c60c4412485650b0a20da016c565071617ca00fc001075e1e0c39f85df0df204f40678f11165a01cc26c919301c247ca00ec001075e1e0c19781e70215001e00083af065e17047e186130c8a1a1a001c001000606f4003860f004e0b6a003c00301ca000400181bd000e0c4c2f38146800f0004001829d05a21d8437181bd057a05a444d8aab1552288c69c8057000e16d434c893721b60d4c1f6847b05b2251432380f8800f000c14e82bd00ae17c4168876111362aac532894500960fb407183de8007000c48a8c3f153e00040018313122a01a2001c001000e000c61a860f004e2eda001c017000e000c6358b23187e307460486e30ec20c9444d860715562aa41f78c2f14ca35744f78353194e2f6c12785ab0b7216d42db80af046617dc1c789ab1382081468591510f9a091c3ec801d03a2102c016816d07b9000e003804900c6000c02480070ec2226c5558a651bc208bc02d40038092001c0318049000e1b8c3b0889b15562ac45548a651aba27bc53a8d391bc2093c243817b0d7a016c02c80030c6a1054035802d003e2fda024c001000e012461b860f00b90126000804900ae1d8444d8aab14ca378411780671819012600085c100ae17c489e83cf0002015c2e085f10d7a001c0e0876111362aac53284a51bc201b402482470d6e00aa02cc05917f101b6000913d170100ae1758000800f001c61a8d8d0002001c0368057005600046318c3500ae1a641d7832f1f860f7c0148803262a) (ReplayFast.packedGroup 6 0x2a141d28ad126da3e3413a828f03f2132c14180130266287c22086bf05e9013e0028083016e251402e831901fe03bc0a18b1d039a01c408880970f2237c454181590c7a18440854047800a020c05b894501a24ab404e868501e2040a015c003003207b400b89450352062c3719399090600ac12681f3088e011c14f8763046207c42d68497087e002c1ca839d029a49440f040478032011c176402b8032005c068809d05d900660018017128a062c9cc81a9027207840f88019000a016c12f806100160a7c0948763049a08c474b8a7114f22a144f384130d460a0c22081328033000c00b81f1027207842f88945273206a424180a1049a07cc00c825f01c6379c5678e770c6e024c14f4019802e02840e085f10b8203640154017800609cc00b866f03d9005e0018019062609cc0c593990352013c1268057053e1d8c0a4825f1d2e39c45678003004e008c0c58ac10e6e2a1c0d486e304be018400581af0192197400b405780ae0062027c0f30106115495680d5025100660018019049a120c189827303164e640d480b5053e1d8c11881f1015a37cc0618acf1cee39c48fb86011b5d00660bd800306264e640d4804f0006062c14f87630b82031406880db04e601b40f8807504be00647b7887700f6039407380730e7a0c5c992813e80f71704322808c80eb008c080857280db170407080ed0c8a0392027c0d10111009e001826a8047087c001c02705da02440014021957a013a001c02700060bb2006c6fb1f4d000e0068002802b170403d4011819e048c6e581148007000c013815d0ec2149a001c0030022116c099811d0106005401380b7006e24bc01080f1025e02fc07e8efb051a243c04a8311271e1bbc36780f51b9623da010c011125e00dc001845b0266047428e8015004e013c0bc81a1157a372c01080230276026c154808b01f9013e04180b7093a4e3c18b8f35051a02fc0678fb28023009c00882db009e028a019c1c10065013e00a81eb04b6004600a8011122a02a41894011809e004400a80270006035c0558fc0809f00441ca8015004e000c05b804f1f8203740418dcb0176048c7534011804e00540748010809f01b43c28155094e372c06780ea8023226c00a800301ae01d40088615009d02ae0018083004e0d04098401180220052053c15b00664ab40e0407580ea005203dc07b0be501d6013800301ae014400880750f0612fa027caa91a722ac453a802700060f5c5e08bb9009e2eea008c02705da000c06b8010800b001405580b702b609dc00240a583f211f41ab403f816e00fa02dc0830b8217c40528137028605841318110802b0054013805a814b02dc2f680970c7d015e05b81370256043a00ac02705da024400a8164805f03c4099873d017d00560868015005e000c05b808308b604cc39e80bf019e244c001845b0266015c25484d305920292017c015006e091c0868027000600bc7e08a4b155635745328de10a3a0f4c32b86551da200dc12382370006009c1eb8105049e057200ac165004e005448a93ae80f317a49b38132802b029c0938ed1048e043401380570a4e05740a78079028a4e9400a414f804e01441ca80251f81051601380791a1e0054554860f0d3234e416240a7828a059203ac02700060f5c03a8c2f014e309a0a2c5c10006049c7688247021a009c0948fc1028a17c44a281171bf6076401580970532115c0994145804e0c4c0a241498b8202dc04181290382058c0a4873d02bd049e013812705d900e601c8362824f043400841198106049c22c84248023000c05b8057033e251407c923b062e1f9c0088119022104a6041814f0e7a04a20b2c02705d90436013810d05d9055e22b82a30265051603c8464821b0174001808302ae043405b80db03b2015a095c645028900fe02e812b01b600fa03cc4951136191c55580790bd5035655e80d480f7191432080eb00f601ca0b1c0b70b82220a0afc7070735005e00b81ca80030b04000415987c600020abc23b000105562158000829b0a240004149847a000205ac0b50001051e0e98000828b17f400041438c9e000209fc1a3000104f626480008277088400041398bce000209bc473000104d6845800082671c240004131857e0002097c1ab000102ce0598000807b00f4000400980120002096c16f0001010602080008257075c0004129a0e60002093c2ab000100ee01d8000824b04f4000412395f60002090c68f0001047ea4e8000823b354c000408b8116000208dc3350001045e92e8000822b498c000410f8a160002086c5970001042e29d8000820f11440004105802e160a081d1f3000104068b5800081ff06dc00040fd82c6000207bc379000103ce989800081db44f400040eb87f60002073d157000103968c9800081c34c8400040dfa80a000206ec4290001036e7e1800081b31adc00040d799f6000206aca53000103461d78000819f03b400040cd81d60002065c0e700010316197800081830d9400040bf86d6000205ec36d000102ee1b3800081730da400040b786620002055c4270001020e20f800080f7086c000406d8432000202ec3c3000101161e280008067000402285df08d900160c680010662056c02285df006600142978136808b00040ad82a51d0e1c1c89587e50209009e0008003004e132402b401d80020e1c230832f1f86)) (q (ReplayFast.packedGroup 6 0x50401a868d273200041d68e23164a05440d988030936020c0cc4001800e00141768045001216a40e790f7293e0504a1f8779010a2514006800b102e000413781ef023d003600380770009002e00382ed001201142d4943f24a2527c04b400982f6001e00283bb000e021c00240078572000c066818b000a04e40798045000e0024445881f006e01fc1d6829f020e0034005875f0eaa462c8cd80b88013000c0118007049a03cc241813904e60114066800527320c4c0048107001e192c3488f83159a357494393eb035e1f3420588170a1202ca007c00300460024003824d01e6120c9cc844702720c4c00780ad283a102c096400f800600143e68061102e014a004c0030046001409c827327320114079802c800f0194002c003000a00dc49780070022227c0f5800903e600ec041811d08b604cc078812f01fa3bec03e82a88013000c0d4800700120a7c0088005113e09340f8851d03d600dc12f800f009a2784009401182f6000c002800d000e002414f892f006e097c0d48011049a00540f9803b023a116c0108132802b1474011800303e216d456489e100d6004e31b81e08023034400e400d8dde3852003c0030352001401b825f0dd614740f885b5000e227c126800d009a05f40f0829f01f608c41ce8011016e020c08e845b005d0046001824d090607cc8d389e706b500360018005000e227c28e81f10b6a062c49781a9006e097c3758061120e04e4006829f00a21d8c2d484a9022e01a425a81d9098e135c07282c905a60e4c08d80f7018201e40f9400d800a05f4003c17b000600140c581a9006e097c37580b5053e1d8c003800b00760ae2005c02300061474139864b03e216d403081f306ea015452381ff03f213340a580c6800f02d4002805f057100160028011002a02dc00387f50fee004a003c02300064e64003800d00c2002c9848273000a2514008809f095a1794188801b0b1e1aa200ac023000600442418007000a4e640f88699001a018400582d7261207cc02c8272801b001400887e10df21e0c788800d024a046c009c0df05d900460118003002e001c00293990032018498481eb04e5001e0018011000e4e640d48015003e097c030801302260b0a009c0030dd6020c009811304e5007e0038083014e001200ac003000e00149cc880300161be401987e101ba0c3a008c007000a1e0c2728011002900661c18004802f000c9cc80050706002a003c003090607c400293990352002414f801904be002c375800703da16b400b82c3003e09340cc8447046210fc346839d287e078200bc003004607c400381ed0b5a06a400c825f2732002c0308483002e09cc00f824d03e6111c34f401f803e0012003c00327320064005800500120a7c24181a9000e09340f984470462009420781eb058500960018395073a023c0f0401980320014069817a803300143f086f9000e17040e080d9028e137c29b8135245d004e0018023016e07b432c91b7281e2b0c2208a890026100200bc003004e008c37581ed0cb246dca078ac315762a2469c828f090a0a2c1f083d9086a0efa009c283051d0016001818b273206a40028013128a005c012829f0ec600640f681f10d3200a412f800b02a6000c14f8083008a073c09e849b049a11040188e9680530bb4000c1570b52020c05b8945008a32c4a1f8443006a163c2c380011f5201bc01e40198006008c0d4818b000a004c00b8025053e1d8c1eb86e3273204e40f081f10b6a006412681c1046200a412f806100163a5c24b8a7114f20c9c5328a8513ce2b8c14785530d46113c0d340298b5202dc4a280f91e7a48ec33d8119062e018a012c0030106251407781e1007e151a00bc0030046009c00980050352062c37193990906005c0f686510b5e009414f876303e21a6401582ed005207cc1bb819906fe298c4078811148e2b8c20d81df013100c673a82f4805303442d48945196202c4a1f8035005100ae0018027004606a40c5876303da16bc32886e32732097c03082d70016124c196832b14c62aec5718f8d00ce00c2014c0d1018a00a46c1881b107e38dc084845f008621dc1c4855521421f22014c0d1018a25140148f6f0aba4384065845d000202f42c386c28053251406881cf22b202bc2aa9276804b000c002801703da004c0d4939903e21a6402480030b5e062c37183eb0331005e0018483002600140d4818b0dc64e6409c81e103e216d400b829f003209340f98447073a122a00cc13900a203440124017800a004c014804a8027004c0bd80f30571004e0bd8003273200141398691062602d400983b30185004e0018023053e120c9cc82730d22192c18981a903161b8c00981e1024207c420585b51a662b0455d83751a72281c16c83468027000c011802703161d8c24186910c961b8c00b930906763a743ed87d9159e2b3420a8e71144609549738f050e8611f42378012802f000c01184830d22192c40788110026000c01180271022203c0c587630d22192c3718f31250e2b0455d8acd14ce281c7af82e91a160b64052835e8027000c011802703161f6c3ec8013159a2b4c6ae8a5b1f92020401c40138046009c3ec87db1ebe0ba4132859907a22b140dd85be800b000c01180270352062c3719399002e00640f6802b000a097c030800b008e0934027829f0ec63a5c5388a7514ca) (ReplayFast.packedGroup 1 0x2001c002804105d900060018009128a003400381ed001616bc00282ed008a073c87b8779287e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457890 : (runProg 6 (evenMask 217) (s2457890,get4 s2457890 0) p2457890).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h58 h59 h96 h100 h107 h120 h122 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u36 := (R u100 Z1799 100)
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2457890 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2804,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z860,Z3610,Z860,Z860⟩,⟨(R Z1476 u125 125),Z4071,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2185⟩,⟨⟨(R u7 Z296 7),(R u121 Z2944 121),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1003,Z3799,Z1003,Z1003⟩,(R u96 Z1619 96),Z2372⟩,⟨⟨Z495,Z3254,Z495,Z495⟩,⟨(R u71 Z1156 71),Z3918,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z1826 100),(R u121 Z2528 121)⟩,⟨⟨(R u70 Z670 70),Z3386,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1365,Z3994,Z1365,Z1365⟩,(R u71 Z1993 71),(R u120 Z2684 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u120 Z2838 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z895,Z3675,Z895,Z895⟩,⟨(R u96 Z1509 96),Z4114,(R u96 Z1509 96),(R u96 Z1509 96)⟩,Z2281⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z3099 u108 108) u122 122),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1043,Z3839,Z1043,Z1043⟩,(R u96 Z1639 96),Z2401⟩,⟨⟨(R u44 Z543 44),(R u120 Z3292 120),(R u44 Z543 44),(R u44 Z543 44)⟩,⟨(R u57 Z1225 57),Z3936,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1869,Z2570⟩,⟨⟨(R u71 Z714 71),Z3470,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1385,Z4012,Z1385,Z1385⟩,(R u120 Z2045 120),Z2712⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u120 Z2890 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z929,Z3732,Z929,Z929⟩,⟨Z1534,Z4132,Z1534,Z1534⟩,(R Z2326 u125 125)⟩,⟨⟨(R u65 Z405 65),Z3172,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1077 6),Z3876,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1682 65),(R u44 Z2440 44)⟩,⟨⟨(R Z579 u108 108),(R u120 (R u96 Z3308 96) 120),(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1263,Z3952,Z1263,Z1263⟩,(R u6 Z1909 6),Z2613⟩,⟨⟨Z769,Z3521,Z769,Z769⟩,⟨Z1411,Z4031,Z1411,Z1411⟩,(R u121 Z2096 121),Z2745⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u120 Z2908 120),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z973,Z3773,Z973,Z973⟩,⟨(R u96 Z1567 96),Z4151,(R u96 Z1567 96),(R u96 Z1567 96)⟩,Z2348⟩,⟨⟨Z453,(R (R Z3209 u122 122) u125 125),Z453,Z453⟩,⟨(R u7 Z1120 7),Z3897,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1730 100),Z2488⟩,⟨⟨Z625,Z3339,Z625,Z625⟩,⟨Z1307,Z3974,Z1307,Z1307⟩,(R u70 Z1950 70),Z2649⟩,⟨⟨(R u65 Z821 65),Z3574,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1439,Z4052,Z1439,Z1439⟩,(R Z2142 u58 58),(R u120 Z2780 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z2819,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z872,Z3629,Z872,Z872⟩,⟨(R Z1480 u125 125),Z4076,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R u44 Z2227 44)⟩,⟨⟨(R u71 Z303 71),(R u121 Z3029 121),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1019,Z3806,Z1019,Z1019⟩,(R u96 Z1623 96),Z2380⟩,⟨⟨Z506,(R Z3258 u125 125),Z506,Z506⟩,⟨(R u96 Z1191 96),Z3922,(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R u100 Z1837 100),Z2537⟩,⟨⟨(R u70 Z677 70),Z3412,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1369,Z3998,Z1369,Z1369⟩,(R u71 Z2000 71),Z2688⟩⟩,⟨⟨⟨Z35,Z2843,Z35,Z35⟩,⟨Z900,Z3696,Z900,Z900⟩,⟨Z1513,Z4118,Z1513,Z1513⟩,Z2297⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z3104 u108 108) u122 122),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1053 u69 69),Z3858,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1649 1),Z2412⟩,⟨⟨Z556,Z3296,Z556,Z556⟩,⟨(R u57 Z1232 57),Z3940,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1881,Z2586⟩,⟨⟨(R u71 Z723 71),Z3486,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1395,Z4016,Z1395,Z1395⟩,(R u120 (R u100 Z2054 100) 120),Z2722⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u120 Z2895 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z937,Z3738,Z937,Z937⟩,⟨Z1549,Z4137,Z1549,Z1549⟩,Z2330⟩,⟨⟨Z417,(R Z3179 u58 58),Z417,Z417⟩,⟨(R u70 Z1093 70),Z3880,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1699,Z2463⟩,⟨⟨Z596,Z3318,Z596,Z596⟩,⟨Z1272,(R Z3960 u107 107),Z1272,Z1272⟩,(R u6 Z1923 6),(R Z2619 u59 59)⟩,⟨⟨(R u96 Z777 96),Z3546,(R u96 Z777 96),(R u96 Z777 96)⟩,⟨Z1415,Z4037,Z1415,Z1415⟩,(R u121 Z2109 121),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u57 Z2923 57),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z977,Z3780,Z977,Z977⟩,⟨Z1572,Z4156,Z1572,Z1572⟩,Z2358⟩,⟨⟨Z460,Z3221,Z460,Z460⟩,⟨(R u7 Z1127 7),Z3902,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1744,(R u57 Z2497 57)⟩,⟨⟨(R u6 Z638 6),Z3353,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1319 u122 122),Z3978,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u7 Z1962 7),(R (R Z2668 u36 36) u56 56)⟩,⟨⟨(R u65 Z830 65),Z3582,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1451,Z4056,Z1451,Z1451⟩,Z2161,Z2784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2824,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z878,Z3641,Z878,Z878⟩,⟨Z1488,Z4082,Z1488,Z1488⟩,(R u44 Z2235 44)⟩,⟨⟨(R u71 Z311 71),(R Z3050 u107 107),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1028 u5 5),Z3820,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u96 Z1627 96),Z2385⟩,⟨⟨(R Z525 u107 107),(R Z3263 u125 125),(R Z525 u107 107),(R Z525 u107 107)⟩,⟨(R u120 (R u96 Z1198 96) 120),Z3926,(R u120 (R u96 Z1198 96) 120),(R u120 (R u96 Z1198 96) 120)⟩,(R u100 Z1848 100),Z2551⟩,⟨⟨(R u7 Z694 7),Z3425,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1373,Z4002,Z1373,Z1373⟩,Z2005,(R u120 (R u100 Z2692 100) 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2847,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z907,Z3712,Z907,Z907⟩,⟨(R u96 Z1518 96),(R Z4123 u107 107),(R u96 Z1518 96),(R u96 Z1518 96)⟩,Z2302⟩,⟨⟨(R u1 Z377 1),(R u57 Z3112 57),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1060 6),Z3862,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1658 1),Z2424⟩,⟨⟨Z564,(R u96 Z3300 96),Z564,Z564⟩,⟨(R u121 Z1249 121),Z3944,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1889,(R Z2592 u122 122)⟩,⟨⟨(R u71 Z730 71),Z3501,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1403,(R Z4022 u107 107),Z1403,Z1403⟩,(R u57 Z2072 57),Z2726⟩⟩,⟨⟨⟨Z188,(R u120 Z2899 120),Z188,Z188⟩,⟨Z947,Z3756,Z947,Z947⟩,⟨(R Z1555 u32 32),Z4141,(R Z1555 u32 32),(R Z1555 u32 32)⟩,Z2335⟩,⟨⟨Z431,(R Z3183 u58 58),Z431,Z431⟩,⟨(R u70 Z1100 70),Z3884,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1716 u36 36),Z2471⟩,⟨⟨Z609,Z3323,Z609,Z609⟩,⟨Z1280,Z3964,Z1280,Z1280⟩,(R u70 Z1935 70),Z2639⟩,⟨⟨Z787,Z3551,Z787,Z787⟩,⟨(R u96 Z1420 96),Z4041,(R u96 Z1420 96),(R u96 Z1420 96)⟩,(R u44 Z2121 44),Z2759⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u57 Z2927 57),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z983,Z3786,Z983,Z983⟩,⟨Z1578,Z4161,Z1578,Z1578⟩,Z2362⟩,⟨⟨Z469,(R Z3234 u59 59),Z469,Z469⟩,⟨(R u71 Z1142 71),Z3906,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1768 u36 36),(R u57 Z2505 57)⟩,⟨⟨(R u6 Z647 6),Z3373,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1344 u59 59),Z3982,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u7 Z1973 7),Z2675⟩,⟨⟨(R u65 Z837 65),Z3593,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1456,Z4061,Z1456,Z1456⟩,(R (R Z2167 u108 108) u122 122),Z2788⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 Z2834 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z886,Z3661,Z886,Z886⟩,⟨Z1500,Z4087,Z1500,Z1500⟩,(R u44 (R Z2245 u36 36) 44)⟩,⟨⟨Z315,(R u44 Z3071 44),Z315,Z315⟩,⟨Z1035,Z3830,Z1035,Z1035⟩,(R u96 Z1635 96),Z2394⟩,⟨⟨(R u44 Z531 44),Z3270,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨(R u120 (R u96 Z1207 96) 120),Z3930,(R u120 (R u96 Z1207 96) 120),(R u120 (R u96 Z1207 96) 120)⟩,Z1852,(R Z2563 u58 58)⟩,⟨⟨(R u7 Z701 7),Z3443,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1378,Z4006,Z1378,Z1378⟩,(R u100 Z2038 100),Z2703⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u120 Z2886 120),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z924,Z3719,Z924,Z924⟩,⟨(R u96 Z1523 96),(R Z4127 u107 107),(R u96 Z1523 96),(R u96 Z1523 96)⟩,Z2311⟩,⟨⟨Z391,(R u57 Z3122 57),Z391,Z391⟩,⟨(R u6 Z1071 6),Z3868,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1673 65),(R Z2433 u107 107)⟩,⟨⟨(R Z575 u108 108),(R u120 Z3304 120),(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u121 Z1257 121),Z3948,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R Z1900 u69 69),Z2601⟩,⟨⟨Z746,Z3512,Z746,Z746⟩,⟨(R u96 Z1407 96),Z4026,(R u96 Z1407 96),(R u96 Z1407 96)⟩,(R u57 Z2080 57),Z2733⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u120 Z2903 120),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z951,Z3760,Z951,Z951⟩,⟨(R u96 Z1563 96),Z4146,(R u96 Z1563 96),(R u96 Z1563 96)⟩,Z2341⟩,⟨⟨Z443,(R (R Z3205 u122 122) u125 125),Z443,Z443⟩,⟨Z1110,Z3888,Z1110,Z1110⟩,(R u100 Z1722 100),(R Z2484 u108 108)⟩,⟨⟨Z616,Z3331,Z616,Z616⟩,⟨(R Z1293 u58 58),Z3968,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1944 70),Z2644⟩,⟨⟨(R u1 Z802 1),Z3568,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1429,Z4046,Z1429,Z1429⟩,(R u44 Z2128 44),Z2770⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u121 Z2937 121),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z999,Z3792,Z999,Z999⟩,(R u96 Z1615 96),Z2367⟩,⟨⟨Z480,Z3244,Z480,Z480⟩,⟨(R u71 Z1150 71),Z3910,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1775 100),(R u121 Z2519 121)⟩,⟨⟨(R u70 Z661 70),Z3380,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1348 u59 59),Z3986,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u7 Z1978 7),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨Z849,Z3602,Z849,Z849⟩,⟨Z1465,(R Z4067 u107 107),Z1465,Z1465⟩,(R u44 Z2175 44),(R u120 Z2793 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2806,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z863,Z3611,Z863,Z863⟩,⟨(R Z1477 u125 125),Z4072,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R Z2196 u59 59)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1004,Z3801,Z1004,Z1004⟩,(R u96 Z1620 96),Z2374⟩,⟨⟨Z496,Z3255,Z496,Z496⟩,⟨Z1158,(R Z3919 u107 107),Z1158,Z1158⟩,(R u100 Z1828 100),(R u121 Z2529 121)⟩,⟨⟨(R u70 Z673 70),Z3388,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1366,(R Z3995 u107 107),Z1366,Z1366⟩,(R u71 Z1994 71),(R u120 (R u100 Z2685 100) 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u120 Z2839 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z896,Z3686,Z896,Z896⟩,⟨(R u96 Z1510 96),Z4115,(R u96 Z1510 96),(R u96 Z1510 96)⟩,Z2283⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3100 u122 122),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1045,Z3840,Z1045,Z1045⟩,Z1640,Z2404⟩,⟨⟨Z548,Z3293,Z548,Z548⟩,⟨(R u57 Z1226 57),Z3937,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1874 u5 5),Z2577⟩,⟨⟨(R u71 Z717 71),Z3477,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1389,Z4013,Z1389,Z1389⟩,(R u100 Z2048 100),Z2713⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u120 Z2891 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z931,Z3733,Z931,Z931⟩,⟨Z1545,Z4133,Z1545,Z1545⟩,(R Z2327 u125 125)⟩,⟨⟨(R u65 Z409 65),Z3173,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1086 70),Z3877,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1684 65),(R u44 Z2446 44)⟩,⟨⟨Z580,(R u96 Z3309 96),Z580,Z580⟩,⟨Z1269,Z3957,Z1269,Z1269⟩,(R u6 Z1912 6),(R Z2615 u59 59)⟩,⟨⟨(R u96 Z771 96),Z3522,(R u96 Z771 96),(R u96 Z771 96)⟩,⟨(R u96 Z1412 96),Z4032,(R u96 Z1412 96),(R u96 Z1412 96)⟩,(R u121 Z2098 121),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u120 Z2909 120),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z974,Z3775,Z974,Z974⟩,⟨(R u96 Z1569 96),Z4152,(R u96 Z1569 96),(R u96 Z1569 96)⟩,Z2351⟩,⟨⟨Z454,(R Z3210 u122 122),Z454,Z454⟩,⟨(R u7 Z1122 7),Z3898,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u100 Z1731 100),(R u57 Z2490 57)⟩,⟨⟨(R Z627 u69 69),Z3341,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1312,Z3975,Z1312,Z1312⟩,(R u70 Z1951 70),Z2651⟩,⟨⟨(R u65 Z824 65),Z3575,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1440,(R Z4053 u107 107),Z1440,Z1440⟩,Z2148,(R u120 Z2781 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2820,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z873,Z3632,Z873,Z873⟩,⟨Z1481,Z4079,Z1481,Z1481⟩,(R u44 Z2229 44)⟩,⟨⟨(R u71 Z308 71),(R u121 Z3036 121),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1022,Z3810,Z1022,Z1022⟩,(R u96 Z1624 96),Z2381⟩,⟨⟨Z512,(R Z3259 u125 125),Z512,Z512⟩,⟨(R u120 Z1193 120),Z3923,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u100 Z1841 100),Z2541⟩,⟨⟨(R u70 Z679 70),Z3413,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1370,Z3999,Z1370,Z1370⟩,(R u71 Z2002 71),(R u100 Z2689 100)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2844,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z902,Z3701,Z902,Z902⟩,⟨Z1514,Z4120,Z1514,Z1514⟩,Z2299⟩,⟨⟨Z368,(R u57 Z3106 57),Z368,Z368⟩,⟨(R Z1054 u69 69),Z3859,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1653 1),Z2416⟩,⟨⟨Z558,(R u96 Z3297 96),Z558,Z558⟩,⟨(R u57 Z1234 57),Z3941,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1883,(R Z2588 u122 122)⟩,⟨⟨(R u71 Z726 71),Z3488,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R Z1400 u32 32),Z4017,(R Z1400 u32 32),(R Z1400 u32 32)⟩,Z2064,Z2723⟩⟩,⟨⟨⟨Z141,(R u120 Z2896 120),Z141,Z141⟩,⟨Z939,Z3739,Z939,Z939⟩,⟨Z1550,Z4138,Z1550,Z1550⟩,Z2332⟩,⟨⟨Z421,(R Z3180 u58 58),Z421,Z421⟩,⟨(R u70 Z1095 70),Z3881,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1701,Z2464⟩,⟨⟨Z599,Z3319,Z599,Z599⟩,⟨Z1274,Z3961,Z1274,Z1274⟩,(R u6 Z1924 6),(R Z2620 u59 59)⟩,⟨⟨Z778,Z3547,Z778,Z778⟩,⟨Z1417,(R Z4038 u107 107),Z1417,Z1417⟩,(R Z2112 u107 107),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u57 Z2924 57),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z979,Z3782,Z979,Z979⟩,⟨Z1573,Z4157,Z1573,Z1573⟩,Z2359⟩,⟨⟨Z463,Z3231,Z463,Z463⟩,⟨(R u7 Z1129 7),Z3903,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1746,(R u57 Z2499 57)⟩,⟨⟨(R u6 Z641 6),Z3355,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1320 u122 122),Z3979,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u7 Z1967 7),(R (R Z2672 u36 36) u56 56)⟩,⟨⟨(R u65 Z832 65),Z3585,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1453,Z4057,Z1453,Z1453⟩,(R (R Z2164 u108 108) u122 122),Z2785⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z2829 u56 56),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z880,Z3642,Z880,Z880⟩,⟨Z1490,Z4083,Z1490,Z1490⟩,(R u44 Z2236 44)⟩,⟨⟨(R u71 Z312 71),Z3052,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1031,Z3823,Z1031,Z1031⟩,(R u96 Z1628 96),Z2388⟩,⟨⟨(R Z526 u107 107),Z3264,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨(R u96 Z1200 96),Z3927,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R (R u100 Z1849 100) u108 108),Z2554⟩,⟨⟨(R u7 Z695 7),Z3427,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1374,Z4003,Z1374,Z1374⟩,Z2011,(R u100 Z2693 100)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2849,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z913,Z3713,Z913,Z913⟩,⟨(R u96 Z1519 96),(R Z4124 u107 107),(R u96 Z1519 96),(R u96 Z1519 96)⟩,Z2303⟩,⟨⟨(R u1 Z379 1),(R u57 Z3116 57),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1063 6),Z3863,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1659 1),(R Z2429 u107 107)⟩,⟨⟨Z565,(R u120 Z3301 120),Z565,Z565⟩,⟨(R u121 Z1251 121),Z3945,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1890,(R Z2593 u122 122)⟩,⟨⟨(R u71 Z732 71),Z3505,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1404,Z4023,Z1404,Z1404⟩,(R u57 Z2074 57),Z2729⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u120 Z2900 120),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z948,Z3757,Z948,Z948⟩,⟨(R Z1558 u32 32),Z4142,(R Z1558 u32 32),(R Z1558 u32 32)⟩,Z2336⟩,⟨⟨Z433,(R Z3184 u58 58),Z433,Z433⟩,⟨(R u70 Z1102 70),Z3885,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1717 u36 36),Z2476⟩,⟨⟨Z610,Z3325,Z610,Z610⟩,⟨Z1286,Z3965,Z1286,Z1286⟩,(R u70 Z1938 70),Z2641⟩,⟨⟨Z792,Z3563,Z792,Z792⟩,⟨Z1421,Z4042,Z1421,Z1421⟩,Z2122,Z2760⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u57 Z2928 57),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z986,Z3787,Z986,Z986⟩,⟨Z1579,Z4165,Z1579,Z1579⟩,Z2363⟩,⟨⟨Z472,(R Z3237 u59 59),Z472,Z472⟩,⟨(R u71 Z1144 71),Z3907,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1769 u36 36),(R u57 Z2506 57)⟩,⟨⟨(R u6 Z650 6),Z3375,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1345 u59 59),Z3983,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u7 Z1974 7),(R u100 Z2676 100)⟩,⟨⟨Z840,Z3595,Z840,Z840⟩,⟨Z1457,Z4062,Z1457,Z1457⟩,(R Z2168 u122 122),(R u120 Z2790 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 Z2835 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z889,Z3663,Z889,Z889⟩,⟨(R Z1502 u32 32),Z4088,(R Z1502 u32 32),(R Z1502 u32 32)⟩,Z2276⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z3074 u58 58) u59 59),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1037,Z3833,Z1037,Z1037⟩,(R u96 Z1636 96),Z2396⟩,⟨⟨(R u44 Z536 44),Z3276,(R u44 Z536 44),(R u44 Z536 44)⟩,⟨Z1216,Z3933,Z1216,Z1216⟩,Z1858,(R Z2565 u58 58)⟩,⟨⟨(R u7 Z703 7),Z3445,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1379,Z4009,Z1379,Z1379⟩,(R u120 Z2040 120),Z2704⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u120 Z2887 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z925,Z3721,Z925,Z925⟩,⟨Z1525,(R Z4129 u107 107),Z1525,Z1525⟩,Z2317⟩,⟨⟨(R u65 Z396 65),(R u57 Z3123 57),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1073 6),Z3873,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1676 65),(R Z2434 u107 107)⟩,⟨⟨(R Z576 u108 108),(R u120 (R u96 Z3305 96) 120),(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u121 Z1258 121),Z3949,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R Z1901 u69 69),Z2606⟩,⟨⟨Z752,Z3515,Z752,Z752⟩,⟨(R u96 Z1408 96),Z4027,(R u96 Z1408 96),(R u96 Z1408 96)⟩,(R u57 Z2081 57),Z2736⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u120 Z2904 120),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z953,Z3762,Z953,Z953⟩,⟨(R u96 Z1564 96),Z4147,(R u96 Z1564 96),(R u96 Z1564 96)⟩,Z2343⟩,⟨⟨Z448,(R (R Z3206 u122 122) u125 125),Z448,Z448⟩,⟨(R u7 Z1113 7),Z3891,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1724,Z2485⟩,⟨⟨Z618,Z3333,Z618,Z618⟩,⟨(R Z1294 u58 58),Z3969,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1946 70),Z2645⟩,⟨⟨(R u1 Z804 1),Z3569,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1430,Z4047,Z1430,Z1430⟩,(R u44 Z2130 44),Z2771⟩⟩,⟨⟨⟨(R u7 Z292 7),(R u121 Z2938 121),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1000,Z3793,Z1000,Z1000⟩,(R u96 Z1616 96),Z2368⟩,⟨⟨Z484,Z3245,Z484,Z484⟩,⟨(R u71 Z1152 71),Z3911,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u100 Z1778 100),(R u121 Z2522 121)⟩,⟨⟨(R u70 Z664 70),Z3382,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1354,Z3987,Z1354,Z1354⟩,Z1979,(R u120 Z2680 120)⟩,⟨⟨Z854,Z3603,Z854,Z854⟩,⟨Z1466,Z4068,Z1466,Z1466⟩,(R u44 Z2177 44),(R u120 Z2794 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2817,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z866,Z3613,Z866,Z866⟩,⟨(R Z1478 u125 125),Z4074,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u44 Z2224 44)⟩,⟨⟨(R u71 Z301 71),(R u121 Z3026 121),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1006,Z3803,Z1006,Z1006⟩,(R u96 Z1621 96),Z2377⟩,⟨⟨Z501,Z3256,Z501,Z501⟩,⟨Z1163,(R Z3920 u107 107),Z1163,Z1163⟩,(R u100 Z1829 100),(R u121 Z2531 121)⟩,⟨⟨(R u70 Z674 70),Z3390,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1367,(R Z3996 u107 107),Z1367,Z1367⟩,(R u71 Z1997 71),(R u120 Z2686 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u120 Z2840 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z897,Z3689,Z897,Z897⟩,⟨(R u96 Z1511 96),Z4116,(R u96 Z1511 96),(R u96 Z1511 96)⟩,Z2287⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z3101 u108 108) u122 122),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1048,Z3841,Z1048,Z1048⟩,(R u1 Z1644 1),Z2410⟩,⟨⟨Z554,(R u96 Z3294 96),Z554,Z554⟩,⟨(R u57 Z1229 57),Z3938,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1875 u5 5),Z2579⟩,⟨⟨(R u71 Z720 71),Z3479,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1390,Z4014,Z1390,Z1390⟩,(R u120 (R u100 Z2049 100) 120),Z2719⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u120 Z2892 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z933,Z3735,Z933,Z933⟩,⟨Z1546,Z4134,Z1546,Z1546⟩,(R Z2328 u125 125)⟩,⟨⟨(R u65 Z411 65),Z3174,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1089 70),Z3878,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1687,(R u44 Z2448 44)⟩,⟨⟨Z583,(R u120 (R u96 Z3310 96) 120),Z583,Z583⟩,⟨Z1270,Z3958,Z1270,Z1270⟩,(R u6 Z1914 6),(R Z2616 u59 59)⟩,⟨⟨Z772,Z3524,Z772,Z772⟩,⟨(R u96 Z1413 96),Z4033,(R u96 Z1413 96),(R u96 Z1413 96)⟩,(R u121 Z2100 121),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u120 Z2910 120),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z975,Z3776,Z975,Z975⟩,⟨(R u96 Z1570 96),Z4153,(R u96 Z1570 96),(R u96 Z1570 96)⟩,Z2356⟩,⟨⟨Z457,Z3211,Z457,Z457⟩,⟨(R u7 Z1124 7),Z3899,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1733 100),(R u57 Z2493 57)⟩,⟨⟨(R Z628 u69 69),Z3351,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1317 u122 122),Z3976,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1952,Z2656⟩,⟨⟨(R u65 Z826 65),Z3577,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1442,Z4054,Z1442,Z1442⟩,Z2150,(R u120 Z2782 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2821,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z875,Z3633,Z875,Z875⟩,⟨Z1486,(R Z4080 u107 107),Z1486,Z1486⟩,(R u44 Z2230 44)⟩,⟨⟨(R u71 Z309 71),(R u121 Z3038 121),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1025 u5 5),Z3816,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u96 Z1625 96),Z2382⟩,⟨⟨(R Z522 u107 107),(R Z3260 u125 125),(R Z522 u107 107),(R Z522 u107 107)⟩,⟨(R u96 Z1194 96),Z3924,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R (R u100 Z1846 100) u108 108),Z2545⟩,⟨⟨Z682,Z3415,Z682,Z682⟩,⟨Z1371,Z4000,Z1371,Z1371⟩,(R u71 Z2003 71),(R u120 (R u100 Z2690 100) 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2845,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z903,Z3708,Z903,Z903⟩,⟨Z1516,Z4121,Z1516,Z1516⟩,Z2300⟩,⟨⟨(R u1 Z370 1),(R u57 Z3110 57),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1056 u69 69),Z3860,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1655 1),Z2418⟩,⟨⟨Z559,(R u120 Z3298 120),Z559,Z559⟩,⟨(R u57 Z1235 57),Z3942,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1884,(R Z2589 u122 122)⟩,⟨⟨(R u71 Z727 71),Z3491,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R Z1401 u32 32),Z4018,(R Z1401 u32 32),(R Z1401 u32 32)⟩,(R u57 Z2067 57),Z2724⟩⟩,⟨⟨⟨(R Z163 u36 36),(R u120 Z2897 120),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z942,Z3746,Z942,Z942⟩,⟨Z1552,Z4139,Z1552,Z1552⟩,Z2333⟩,⟨⟨Z424,(R Z3181 u58 58),Z424,Z424⟩,⟨(R u70 Z1097 70),Z3882,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1710,Z2465⟩,⟨⟨(R Z601 u5 5),Z3320,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1275,Z3962,Z1275,Z1275⟩,(R u6 Z1925 6),Z2629⟩,⟨⟨(R u96 Z781 96),Z3548,(R u96 Z781 96),(R u96 Z781 96)⟩,⟨(R u96 Z1418 96),Z4039,(R u96 Z1418 96),(R u96 Z1418 96)⟩,Z2117,Z2753⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u57 Z2925 57),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z980,Z3783,Z980,Z980⟩,⟨Z1575,Z4159,Z1575,Z1575⟩,Z2360⟩,⟨⟨Z466,(R Z3232 u59 59),Z466,Z466⟩,⟨(R u7 Z1130 7),Z3904,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1760,(R u57 Z2502 57)⟩,⟨⟨(R u6 Z642 6),Z3357,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1321 u122 122),Z3980,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1968 7),(R (R Z2673 u36 36) u56 56)⟩,⟨⟨(R u65 Z834 65),Z3589,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1454,Z4058,Z1454,Z1454⟩,(R Z2165 u108 108),Z2786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2830 u56 56),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z882,Z3644,Z882,Z882⟩,⟨Z1491,Z4084,Z1491,Z1491⟩,(R u44 Z2239 44)⟩,⟨⟨(R u71 Z313 71),(R u44 Z3069 44),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1032,Z3824,Z1032,Z1032⟩,(R u96 Z1630 96),Z2390⟩,⟨⟨Z527,Z3265,Z527,Z527⟩,⟨(R u120 Z1202 120),Z3928,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R (R u100 Z1850 100) u108 108),Z2560⟩,⟨⟨(R u7 Z697 7),Z3437,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1375,Z4004,Z1375,Z1375⟩,Z2013,Z2700⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2850,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z916,Z3716,Z916,Z916⟩,⟨(R u96 Z1520 96),(R Z4125 u107 107),(R u96 Z1520 96),(R u96 Z1520 96)⟩,Z2304⟩,⟨⟨(R u1 Z385 1),(R u57 Z3117 57),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1065 6),Z3864,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1661,(R Z2430 u107 107)⟩,⟨⟨Z567,Z3302,Z567,Z567⟩,⟨(R u121 Z1252 121),Z3946,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1892,Z2594⟩,⟨⟨Z735,Z3508,Z735,Z735⟩,⟨Z1405,Z4024,Z1405,Z1405⟩,(R u57 Z2076 57),Z2730⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u120 Z2901 120),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z949,Z3758,Z949,Z949⟩,⟨(R u96 Z1561 96),Z4144,(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2337⟩,⟨⟨Z437,Z3198,Z437,Z437⟩,⟨(R u70 Z1103 70),Z3886,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1720 100),(R Z2482 u108 108)⟩,⟨⟨Z612,Z3327,Z612,Z612⟩,⟨(R Z1291 u58 58),Z3966,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1940 70),Z2642⟩,⟨⟨(R u1 Z795 1),Z3564,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1425,Z4043,Z1425,Z1425⟩,Z2124,Z2761⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z987,Z3789,Z987,Z987⟩,⟨Z1586,Z4166,Z1586,Z1586⟩,Z2365⟩,⟨⟨Z474,Z3242,Z474,Z474⟩,⟨(R u71 Z1146 71),Z3908,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1770 u36 36),Z2511⟩,⟨⟨(R u6 Z651 6),Z3376,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1346 u59 59),Z3984,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u7 Z1976 7),Z2677⟩,⟨⟨Z845,Z3596,Z845,Z845⟩,⟨Z1459,Z4063,Z1459,Z1459⟩,(R (R Z2169 u108 108) u122 122),(R u120 Z2791 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u120 Z2836 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z892,Z3668,Z892,Z892⟩,⟨(R Z1505 u32 32),Z4089,(R Z1505 u32 32),(R Z1505 u32 32)⟩,Z2278⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3083,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1039,Z3835,Z1039,Z1039⟩,(R u96 Z1637 96),Z2398⟩,⟨⟨(R u44 Z540 44),(R (R Z3288 u32 32) u56 56),(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R u57 Z1220 57),Z3934,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1860,(R Z2566 u58 58)⟩,⟨⟨(R u7 Z704 7),Z3446,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1383,Z4010,Z1383,Z1383⟩,(R u100 Z2042 100),Z2706⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u120 Z2888 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z926,Z3722,Z926,Z926⟩,⟨Z1526,(R Z4130 u107 107),Z1526,Z1526⟩,(R Z2323 u125 125)⟩,⟨⟨(R u65 Z399 65),(R u57 Z3124 57),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1074 6),Z3874,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1679 65),Z2435⟩,⟨⟨(R Z577 u108 108),(R u96 Z3306 96),(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u121 Z1260 121),Z3950,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z1904 u69 69),Z2607⟩,⟨⟨(R Z760 u32 32),Z3517,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨Z1409,Z4029,Z1409,Z1409⟩,(R u57 Z2083 57),Z2738⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u120 Z2906 120),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z955,Z3763,Z955,Z955⟩,⟨(R u96 Z1565 96),Z4148,(R u96 Z1565 96),(R u96 Z1565 96)⟩,Z2345⟩,⟨⟨Z450,(R (R Z3207 u122 122) u125 125),Z450,Z450⟩,⟨(R u7 Z1116 7),Z3892,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1725,(R Z2486 u108 108)⟩,⟨⟨Z619,Z3335,Z619,Z619⟩,⟨(R Z1295 u58 58),Z3970,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1947 70),Z2646⟩,⟨⟨(R u1 Z811 1),Z3570,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1431,Z4048,Z1431,Z1431⟩,(R u44 Z2132 44),(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u7 Z294 7),(R u121 Z2942 121),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1001,Z3794,Z1001,Z1001⟩,(R u96 Z1617 96),Z2369⟩,⟨⟨Z490,Z3246,Z490,Z490⟩,⟨(R u71 Z1153 71),Z3912,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1784,(R u121 Z2523 121)⟩,⟨⟨(R u70 Z667 70),Z3384,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1356,Z3988,Z1356,Z1356⟩,(R u71 Z1988 71),(R u100 Z2681 100)⟩,⟨⟨Z856,Z3606,Z856,Z856⟩,⟨Z1468,Z4069,Z1468,Z1468⟩,(R u44 Z2179 44),Z2796⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2818,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z868,Z3620,Z868,Z868⟩,⟨(R Z1479 u125 125),Z4075,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R u44 Z2226 44)⟩,⟨⟨(R u71 Z302 71),(R u121 Z3027 121),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1013,Z3805,Z1013,Z1013⟩,(R u96 Z1622 96),Z2379⟩,⟨⟨Z503,Z3257,Z503,Z503⟩,⟨(R (R Z1187 u32 32) u56 56),Z3921,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,(R u100 Z1832 100),(R u121 Z2532 121)⟩,⟨⟨(R u70 Z676 70),Z3410,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1368,Z3997,Z1368,Z1368⟩,(R u71 Z1999 71),(R u100 Z2687 100)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u120 Z2841 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z898,Z3690,Z898,Z898⟩,⟨Z1512,Z4117,Z1512,Z1512⟩,Z2289⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z3102 u108 108) u122 122),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1051 u69 69),Z3854,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1647 1),Z2411⟩,⟨⟨Z555,(R u120 Z3295 120),Z555,Z555⟩,⟨(R u57 Z1231 57),Z3939,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1880,Z2583⟩,⟨⟨(R u71 Z721 71),Z3483,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1391,Z4015,Z1391,Z1391⟩,(R u120 Z2051 120),Z2721⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u120 Z2893 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z935,Z3737,Z935,Z935⟩,⟨Z1547,Z4135,Z1547,Z1547⟩,Z2329⟩,⟨⟨(R u65 Z412 65),Z3178,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1091 70),Z3879,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1693,Z2459⟩,⟨⟨Z590,Z3317,Z590,Z590⟩,⟨Z1271,(R Z3959 u107 107),Z1271,Z1271⟩,(R u6 Z1915 6),(R Z2618 u59 59)⟩,⟨⟨(R u96 Z775 96),Z3545,(R u96 Z775 96),(R u96 Z775 96)⟩,⟨(R u96 Z1414 96),Z4034,(R u96 Z1414 96),(R u96 Z1414 96)⟩,(R u121 Z2107 121),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u120 Z2911 120),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z976,Z3778,Z976,Z976⟩,⟨Z1571,Z4155,Z1571,Z1571⟩,Z2357⟩,⟨⟨Z459,Z3220,Z459,Z459⟩,⟨(R u7 Z1126 7),Z3901,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1736,(R u57 Z2496 57)⟩,⟨⟨Z633,Z3352,Z633,Z633⟩,⟨(R Z1318 u122 122),Z3977,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1958,Z2662⟩,⟨⟨(R u65 Z828 65),Z3579,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1450,Z4055,Z1450,Z1450⟩,Z2152,(R u120 Z2783 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2823,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z876,Z3635,Z876,Z876⟩,⟨Z1487,Z4081,Z1487,Z1487⟩,(R u44 Z2233 44)⟩,⟨⟨(R u71 Z310 71),(R u121 Z3040 121),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1027 u5 5),Z3817,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u96 Z1626 96),Z2383⟩,⟨⟨(R Z524 u107 107),(R Z3261 u125 125),(R Z524 u107 107),(R Z524 u107 107)⟩,⟨(R u120 Z1196 120),Z3925,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R (R u100 Z1847 100) u108 108),Z2548⟩,⟨⟨Z686,Z3417,Z686,Z686⟩,⟨Z1372,Z4001,Z1372,Z1372⟩,(R u71 Z2004 71),(R u120 Z2691 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2846,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z905,Z3710,Z905,Z905⟩,⟨Z1517,Z4122,Z1517,Z1517⟩,Z2301⟩,⟨⟨(R u1 Z373 1),(R u57 Z3111 57),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1057,Z3861,Z1057,Z1057⟩,(R u1 Z1656 1),Z2422⟩,⟨⟨Z561,(R u120 (R u96 Z3299 96) 120),Z561,Z561⟩,⟨(R u121 Z1246 121),Z3943,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1886,(R Z2591 u122 122)⟩,⟨⟨(R u71 Z729 71),Z3500,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R u96 Z1402 96),Z4021,(R u96 Z1402 96),(R u96 Z1402 96)⟩,(R u57 Z2070 57),Z2725⟩⟩,⟨⟨⟨(R u100 Z187 100),(R u120 Z2898 120),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z945,Z3754,Z945,Z945⟩,⟨Z1553,Z4140,Z1553,Z1553⟩,Z2334⟩,⟨⟨Z427,Z3182,Z427,Z427⟩,⟨(R u70 Z1099 70),Z3883,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1715 u36 36),Z2470⟩,⟨⟨(R Z602 u5 5),Z3321,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1277,Z3963,Z1277,Z1277⟩,Z1926,Z2632⟩,⟨⟨(R u96 Z784 96),Z3550,(R u96 Z784 96),(R u96 Z784 96)⟩,⟨(R u96 Z1419 96),Z4040,(R u96 Z1419 96),(R u96 Z1419 96)⟩,(R u44 Z2119 44),Z2758⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u57 Z2926 57),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z982,Z3784,Z982,Z982⟩,⟨Z1576,Z4160,Z1576,Z1576⟩,Z2361⟩,⟨⟨Z468,(R Z3233 u59 59),Z468,Z468⟩,⟨(R u71 Z1139 71),Z3905,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1763,(R u57 Z2503 57)⟩,⟨⟨(R u6 Z644 6),Z3372,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1322,Z3981,Z1322,Z1322⟩,(R u7 Z1971 7),(R u120 Z2674 120)⟩,⟨⟨(R u65 Z835 65),Z3591,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1455,Z4060,Z1455,Z1455⟩,(R (R Z2166 u108 108) u122 122),Z2787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z2833 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z884,Z3645,Z884,Z884⟩,⟨Z1499,Z4085,Z1499,Z1499⟩,(R u44 Z2242 44)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3070,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1034,Z3825,Z1034,Z1034⟩,(R u96 Z1634 96),Z2392⟩,⟨⟨Z529,Z3267,Z529,Z529⟩,⟨(R u120 (R u96 Z1204 96) 120),Z3929,(R u120 (R u96 Z1204 96) 120),(R u120 (R u96 Z1204 96) 120)⟩,(R (R u100 Z1851 100) u108 108),(R Z2562 u58 58)⟩,⟨⟨(R u7 Z700 7),Z3441,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1377,Z4005,Z1377,Z1377⟩,(R (R Z2034 u36 36) u56 56),Z2701⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2858,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z919,Z3718,Z919,Z919⟩,⟨(R u96 Z1522 96),(R Z4126 u107 107),(R u96 Z1522 96),(R u96 Z1522 96)⟩,Z2306⟩,⟨⟨(R u1 Z386 1),(R u57 Z3118 57),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1067 6),Z3866,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1670 65),(R Z2431 u107 107)⟩,⟨⟨Z574,(R u96 Z3303 96),Z574,Z574⟩,⟨(R u121 Z1255 121),Z3947,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1895,Z2595⟩,⟨⟨Z739,Z3509,Z739,Z739⟩,⟨(R u96 Z1406 96),Z4025,(R u96 Z1406 96),(R u96 Z1406 96)⟩,(R u57 Z2078 57),Z2732⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u120 Z2902 120),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z950,Z3759,Z950,Z950⟩,⟨(R u96 Z1562 96),Z4145,(R u96 Z1562 96),(R u96 Z1562 96)⟩,Z2339⟩,⟨⟨Z440,Z3204,Z440,Z440⟩,⟨Z1105,Z3887,Z1105,Z1105⟩,(R u100 Z1721 100),(R Z2483 u108 108)⟩,⟨⟨Z613,Z3328,Z613,Z613⟩,⟨(R Z1292 u58 58),Z3967,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1941 70),Z2643⟩,⟨⟨(R u1 Z798 1),Z3566,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1428,Z4045,Z1428,Z1428⟩,Z2126,Z2762⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u121 Z2936 121),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z998,Z3791,Z998,Z998⟩,⟨(R u96 Z1614 96),Z4167,(R u96 Z1614 96),(R u96 Z1614 96)⟩,Z2366⟩,⟨⟨Z477,Z3243,Z477,Z477⟩,⟨(R u71 Z1148 71),Z3909,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1773 100),(R u121 Z2516 121)⟩,⟨⟨(R u6 Z653 6),Z3378,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1347 u59 59),Z3985,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u7 Z1977 7),(R u120 Z2678 120)⟩,⟨⟨Z847,Z3598,Z847,Z847⟩,⟨Z1462,Z4066,Z1462,Z1462⟩,(R u44 Z2174 44),(R u120 Z2792 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u120 Z2837 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z894,Z3670,Z894,Z894⟩,⟨(R u96 Z1508 96),(R Z4113 u107 107),(R u96 Z1508 96),(R u96 Z1508 96)⟩,Z2280⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3087,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1041,Z3837,Z1041,Z1041⟩,(R u96 Z1638 96),Z2399⟩,⟨⟨(R u44 Z542 44),(R (R Z3290 u32 32) u56 56),(R u44 Z542 44),(R u44 Z542 44)⟩,⟨(R u57 Z1223 57),Z3935,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1866,(R Z2567 u58 58)⟩,⟨⟨(R u7 Z706 7),Z3469,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1384,Z4011,Z1384,Z1384⟩,(R u120 (R u100 Z2043 100) 120),Z2707⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u120 Z2889 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z928,Z3724,Z928,Z928⟩,⟨Z1532,(R Z4131 u107 107),Z1532,Z1532⟩,(R Z2325 u125 125)⟩,⟨⟨(R u65 Z403 65),Z3158,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1076 6),Z3875,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1681 65),(R u44 Z2436 44)⟩,⟨⟨(R Z578 u108 108),(R u120 Z3307 120),(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u121 Z1261 121),Z3951,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1905,Z2610⟩,⟨⟨(R u96 Z768 96),Z3519,(R u96 Z768 96),(R u96 Z768 96)⟩,⟨Z1410,Z4030,Z1410,Z1410⟩,Z2086,Z2742⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u120 Z2907 120),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z972,Z3767,Z972,Z972⟩,⟨(R u96 Z1566 96),Z4150,(R u96 Z1566 96),(R u96 Z1566 96)⟩,Z2346⟩,⟨⟨Z451,(R Z3208 u125 125),Z451,Z451⟩,⟨(R u7 Z1118 7),Z3895,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1727,(R Z2487 u108 108)⟩,⟨⟨Z622,Z3337,Z622,Z622⟩,⟨Z1301,Z3973,Z1301,Z1301⟩,(R u70 Z1949 70),Z2647⟩,⟨⟨Z814,Z3572,Z814,Z814⟩,⟨Z1433,Z4049,Z1433,Z1433⟩,Z2135,(R Z2777 u56 56)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u121 Z2943 121),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1002,Z3795,Z1002,Z1002⟩,(R u96 Z1618 96),Z2371⟩,⟨⟨Z493,Z3247,Z493,Z493⟩,⟨(R u71 Z1155 71),Z3917,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1798 u107 107),(R u121 Z2525 121)⟩,⟨⟨(R u70 Z668 70),Z3385,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1360,Z3993,Z1360,Z1360⟩,(R u71 Z1991 71),(R u100 Z2683 100)⟩,⟨⟨Z858,Z3609,Z858,Z858⟩,⟨Z1471,Z4070,Z1471,Z1471⟩,Z2181,Z2797⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457890 ok2457890)
