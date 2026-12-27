import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2452929 : Store4 := (node (node (node (node (node (node (lf 1335443) (lf 3391803) (lf 1335443) (lf 1335443)) (lf 3288719403) (lf 14027448523) (lf 1071986469458493610)) (node (node (lf 101715631349911) (lf 3457393) (lf 101715631349911) (lf 101715631349911)) (lf 11363464596172608667668) (lf 136904298930329) (lf 17114718415)) (node (node (lf 14966595743) (lf 123157382692916) (lf 14966595743) (lf 14966595743)) (lf 33539064504365) (lf 9298167940976408625308) (lf 8389615707)) (node (node (lf 11342766243) (lf 136355146301546) (lf 11342766243) (lf 11342766243)) (lf 11806208975238511067168) (lf 130307766132933) (lf 141303419248833))) (node (node (node (lf 1695903) (lf 3211601) (lf 1695903) (lf 1695903)) (lf 16040452263) (lf 15101206733) (lf 68727060930637)) (node (node (lf 1270064574955225115) (lf 3187075) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 66524279119913) (lf 122610245001371) (lf 141303419363537)) (node (node (lf 10625756950164884652056) (lf 2064508) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 106115557187741) (lf 140202699612319) (lf 141304224653501)) (node (lf 101716168335497) (lf 141300197728417) (lf 1108016365787955366) (lf 3227913))) (node (node (node (lf 46732801187861) (lf 3277149) (lf 46732801187861) (lf 46732801187861)) (lf 132503030849709) (lf 121510330785941) (lf 132507057823917)) (node (node (lf 1946378261) (lf 92369177608216) (lf 1946378261) (lf 1946378261)) (lf 864792845361676440) (lf 68725718605853) (lf 2023651)) (node (node (lf 11476967587) (lf 128655746220096) (lf 11476967587) (lf 11476967587)) (lf 9298010295745849426076) (lf 123710025179345) (lf 115457101795695841518534718)) (node (lf 129205167038635) (lf 14027366537) (lf 15638241449) (lf 3162391))) (node (node (node (lf 954862087519273109) (lf 3309929) (lf 954862087519273109) (lf 954862087519273109)) (lf 12148170915) (lf 5973385241) (lf 1648379043718709294)) (node (node (lf 14832345237) (lf 102265856147496) (lf 14832345237) (lf 14832345237)) (lf 105016045559987) (lf 139103053766869) (lf 1693419988264484920)) (node (node (lf 99517145063587) (lf 131956025983066) (lf 99517145063587) (lf 99517145063587)) (lf 140200686117023) (lf 1876195) (lf 141304359002305)) (node (lf 7315267629) (lf 128657491869899) (lf 16712016041) (lf 3424553)))) (node (node (node (node (lf 11342651529) (lf 3277117) (lf 11342651529) (lf 11342651529)) (lf 7449468971) (lf 16040714443) (lf 62129722712165)) (node (node (lf 119309428007061) (lf 3391859) (lf 119309428007061) (lf 119309428007061)) (lf 101716973625493) (lf 52233044189211) (lf 62129856946281)) (node (node (lf 12819095703) (lf 136351522422836) (lf 12819095703) (lf 12819095703)) (lf 68723570860061) (lf 8523620447) (lf 8523833403)) (node (node (lf 1384489) (lf 138554572243056) (lf 1384489) (lf 1384489)) (lf 106115691421857) (lf 1062977070778040516) (lf 9482770506746634698944))) (node (node (node (lf 10403094675) (lf 3424597) (lf 10403094675) (lf 10403094675)) (lf 35737416622121) (lf 1080987069898670284) (lf 110016382146554406048989228)) (node (node (lf 102814874558611) (lf 3416479) (lf 102814874558611) (lf 102814874558611)) (lf 66524816023577) (lf 999920078253801626) (lf 141303419347153)) (node (node (lf 123705863954585) (lf 119859250413626) (lf 123705863954585) (lf 123705863954585)) (lf 139100906021045) (lf 1144037465621381278) (lf 140754468831420)) (node (lf 8560118005452542083208) (lf 9445602264933595545776) (lf 135255903977638) (lf 3260685))) (node (node (node (lf 99516071190675) (lf 3408225) (lf 99516071190675) (lf 99516071190675)) (lf 106114751766697) (lf 119311307415701) (lf 139104127590573)) (node (node (lf 6241394717) (lf 105563317338136) (lf 6241394717) (lf 6241394717)) (lf 1116998273120665752) (lf 68725987057741) (lf 1859763)) (node (node (lf 12013854883) (lf 139650862661696) (lf 12013854883) (lf 12013854883)) (lf 35738356244511) (lf 123709890961617) (lf 141304358887615)) (node (lf 129205167022243) (lf 127557846040772) (lf 2040041) (lf 3162395))) (node (node (node (lf 87421443301523) (lf 3441003) (lf 87421443301523) (lf 87421443301523)) (lf 837768498751226002) (lf 66526963769429) (lf 132507192090831)) (node (node (lf 2214846491) (lf 123156577386536) (lf 2214846491) (lf 2214846491)) (lf 105015911276715) (lf 123709890928845) (lf 141303956300009)) (node (node (lf 125906229436579) (lf 125359358771296) (lf 125906229436579) (lf 125906229436579)) (lf 1144019871287689390) (lf 1859747) (lf 141304358904033)) (node (lf 11879686315) (lf 7315628109) (lf 13355992209000642732074) (lf 3260715)))) (node (node (node (node (lf 147339658756124) (lf 3350935) (lf 147339658756124) (lf 147339658756124)) (lf 11879702699) (lf 62128917192781) (lf 68726792478821)) (node (node (lf 7969822190145161576596) (lf 3252619) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 828761849185206420) (lf 1558312547588464666) (lf 13577312605488510992464)) (node (node (lf 1318945) (lf 1572928) (lf 1318945) (lf 1318945)) (lf 68723839311917) (lf 69825364451359) (lf 2072701)) (node (node (lf 89464347826477860678582308) (lf 139654889193596) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 141300197744825) (lf 1062977070777794724) (lf 3219847))) (node (node (node (lf 12013723795) (lf 3408215) (lf 12013723795) (lf 12013723795)) (lf 62126769446957) (lf 119860996235410) (lf 132507057873069)) (node (node (lf 120407194820755) (lf 3539325) (lf 120407194820755) (lf 120407194820755)) (lf 136902151184565) (lf 53332555817045) (lf 9445818464107210014896)) (node (node (lf 123708011454621) (lf 131953878499386) (lf 123708011454621) (lf 123708011454621)) (lf 106115557138589) (lf 53332690051153) (lf 2089087)) (node (lf 58827831877675) (lf 9445602263833815416992) (lf 66527500738601) (lf 3211535))) (node (node (node (lf 117110136283283) (lf 3539297) (lf 117110136283283) (lf 117110136283283)) (lf 864788446912544936) (lf 990910679573217428) (lf 9298240007368015970476)) (node (node (lf 10805813403) (lf 125354526933016) (lf 10805813403) (lf 10805813403)) (lf 34638710399003) (lf 105180088500219139439820828) (lf 8523817079)) (node (node (lf 1351717) (lf 128657088397396) (lf 1351717) (lf 1351717)) (lf 69823216705583) (lf 141302345441489) (lf 1153061708850118878)) (node (lf 1053944578930204834) (lf 127557846040712) (lf 16175145189) (lf 3178785))) (node (node (node (lf 1253401) (lf 3342701) (lf 1253401) (lf 1253401)) (lf 33538661834773) (lf 15101272277) (lf 16175194287)) (node (node (lf 2080595991) (lf 136350717116456) (lf 2080595991) (lf 2080595991)) (lf 855787295844155546) (lf 139103322218653) (lf 141303956054201)) (node (node (lf 125906229502117) (lf 138553498501216) (lf 125906229502117) (lf 125906229502117)) (lf 1581121) (lf 195720318353509) (lf 141304224751841)) (node (lf 11879686309) (lf 15906480331) (lf 131407546245323) (lf 3309873)))) (node (node (node (node (lf 13691617436) (lf 3473729) (lf 13691617436) (lf 13691617436)) (lf 11745452199) (lf 132505178595533) (lf 68726792478765)) (node (node (lf 1269787) (lf 3449251) (lf 1269787) (lf 1269787)) (lf 35737953542185) (lf 121510733439131) (lf 13577312604388730732592)) (node (node (lf 53328528777241) (lf 1867876) (lf 53328528777241) (lf 53328528777241)) (lf 95507501207548606221221916) (lf 123710025195679) (lf 1711436586065559612)) (node (lf 101716168335525) (lf 106115557171377) (lf 16040927399) (lf 3482023))) (node (node (node (lf 7748434236364146507923) (lf 3391835) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11216124835161333678124) (lf 1531274456747122708) (lf 139104127639757)) (node (node (lf 981871590655615122) (lf 3441023) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288604825) (lf 51133398294605) (lf 9445818463007429755056)) (node (node (lf 1008911880453079196) (lf 116561118134336) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 139100905971885) (lf 12986944728738600452128) (lf 14093884496544902529086)) (node (lf 102816082665643) (lf 125908377247941) (lf 1621361844068098088) (lf 3326223))) (node (node (node (lf 117110136348821) (lf 3457381) (lf 117110136348821) (lf 117110136348821)) (lf 1080969475564863656) (lf 1540295950055702550) (lf 69826572574827)) (node (node (lf 10805813397) (lf 138548666662936) (lf 10805813397) (lf 10805813397)) (lf 94905178124558541550665770) (lf 123709890977997) (lf 2040055)) (node (node (lf 55528894341157) (lf 139652204838996) (lf 55528894341157) (lf 55528894341157)) (lf 106115691405487) (lf 9445746397716005191840) (lf 1148553160883421374)) (node (lf 4094009387) (lf 129207314784459) (lf 15638241449) (lf 3195173))) (node (node (node (lf 48930482233365) (lf 3342703) (lf 48930482233365) (lf 48930482233365)) (lf 11363464596172608782372) (lf 14564368537) (lf 16040943823)) (node (node (lf 6375858207) (lf 102266661453876) (lf 6375858207) (lf 6375858207)) (lf 35738222026805) (lf 8265136760400524181660) (lf 1121531562716496056)) (node (node (lf 1026919682631073957) (lf 136354743648356) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 35738222010401) (lf 195720318328868) (lf 141304224555201)) (node (lf 15906218149) (lf 14832738501) (lf 131407411765419) (lf 3473717))))) (node (node (node (node (node (lf 1327250) (lf 3440955) (lf 1327250) (lf 1327250)) (lf 4228259887) (lf 14966989007) (lf 1062978719843958954)) (node (node (lf 119307817394327) (lf 3482023) (lf 119307817394327) (lf 119307817394327)) (lf 103915996995733) (lf 16711884953) (lf 17114718383)) (node (node (lf 10671579287) (lf 125356405981236) (lf 10671579287) (lf 10671579287)) (lf 33539064504349) (lf 1826911) (lf 8389615675)) (node (node (lf 11745435815) (lf 138554169589866) (lf 11745435815) (lf 11745435815)) (lf 11806208974138999439392) (lf 130307766132901) (lf 9482770506747171700960))) (node (node (node (lf 1695919) (lf 3342673) (lf 1695919) (lf 1695919)) (lf 16040583343) (lf 16174948557) (lf 68727060930605)) (node (node (lf 87421711769747) (lf 3219847) (lf 87421711769747) (lf 87421711769747)) (lf 66524279119897) (lf 120410684874907) (lf 141303419363505)) (node (node (lf 10625756967207516225564) (lf 2080894) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 139101174472891) (lf 1144037465621479630) (lf 141304224522429)) (node (lf 101716705222821) (lf 106115288670369) (lf 130857454813350) (lf 3178765))) (node (node (node (lf 1243022086335823893) (lf 3342685) (lf 1243022086335823893) (lf 1243022086335823893)) (lf 106114751783081) (lf 117112149942421) (lf 139104396091597)) (node (node (lf 6241361947) (lf 98966247473176) (lf 6241361947) (lf 6241361947)) (lf 1116998273120764072) (lf 53332555767885) (lf 2023635)) (node (node (lf 12013838499) (lf 131954281152576) (lf 12013838499) (lf 12013838499)) (lf 9298023808193998979228) (lf 141302345490649) (lf 141304358953183)) (node (lf 102816082649251) (lf 15638143173) (lf 16712081641) (lf 3227927))) (node (node (node (lf 1237015) (lf 3342697) (lf 1237015) (lf 1237015)) (lf 12148170899) (lf 8120967257) (lf 1648386740300103726)) (node (node (lf 14832607389) (lf 105564391079976) (lf 14832607389) (lf 14832607389)) (lf 105016045559963) (lf 121510733455517) (lf 1693419988264353848)) (node (node (lf 125905424130211) (lf 136354072559706) (lf 125905424130211) (lf 125905424130211)) (lf 140200551866543) (lf 15772459235) (lf 141304358969585)) (node (lf 4094009381) (lf 1679437) (lf 1925227) (lf 3457321)))) (node (node (node (node (lf 11275534473) (lf 3162431) (lf 11275534473) (lf 11275534473)) (lf 4228243495) (lf 16040845519) (lf 68727060930667)) (node (node (lf 101715631349897) (lf 3424627) (lf 101715631349897) (lf 101715631349897)) (lf 103915996881045) (lf 1558312547588472923) (lf 62129856946257)) (node (node (lf 14966579351) (lf 138550545711156) (lf 14966579351) (lf 14966579351)) (lf 35738221977645) (lf 69825498701855) (lf 8255266907)) (node (node (lf 31339370061861) (lf 139654083887216) (lf 31339370061861) (lf 31339370061861)) (lf 141300197744829) (lf 1062977070778040484) (lf 9482770504547611443392))) (node (node (node (lf 12013707411) (lf 3473749) (lf 12013707411) (lf 12013707411)) (lf 62125695688745) (lf 14698586323) (lf 132507057873125)) (node (node (lf 120407060603027) (lf 3441021) (lf 120407060603027) (lf 120407060603027)) (lf 66524279021593) (lf 990912328639266970) (lf 141303419347121)) (node (node (lf 123708011454623) (lf 123157785346106) (lf 123708011454623) (lf 123708011454623)) (lf 139100906021037) (lf 1144036915530023070) (lf 140754468700348)) (node (lf 8560118009301034123400) (lf 9445602264933595545760) (lf 1908841) (lf 3293453))) (node (node (node (lf 117108257235091) (lf 3440993) (lf 117108257235091) (lf 117108257235091)) (lf 132503030833321) (lf 121510330671253) (lf 9298240007368016167116)) (node (node (lf 4093878293) (lf 116558433779736) (lf 4093878293) (lf 4093878293)) (lf 1531963) (lf 68725987057693) (lf 1728691)) (node (node (lf 15235080355) (lf 119860995244116) (lf 15235080355) (lf 15235080355)) (lf 69823350956091) (lf 141302345474265) (lf 141304358756543)) (node (lf 837765199746654370) (lf 118761216049288) (lf 16712016041) (lf 3195163))) (node (node (node (lf 10201784466) (lf 3457387) (lf 10201784466) (lf 10201784466)) (lf 1482805) (lf 53332287332377) (lf 132507192090799)) (node (node (lf 2214846487) (lf 125355600674856) (lf 2214846487) (lf 2214846487)) (lf 105015911211163) (lf 139103322218709) (lf 141303956299993)) (node (node (lf 99517413531813) (lf 128657893703776) (lf 99517413531813) (lf 99517413531813)) (lf 1144019871287689374) (lf 15772442787) (lf 141304358904001)) (node (lf 11611234469) (lf 14027432139) (lf 1630363545496281130) (lf 3309867)))) (node (node (node (node (lf 1417373) (lf 3375425) (lf 1417373) (lf 1417373)) (lf 11879702695) (lf 184724396580940) (lf 59930565189709)) (node (node (lf 7969822186296669536392) (lf 3375481) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 846776247694688404) (lf 122610379350219) (lf 13577312605488510992432)) (node (node (lf 53328528793625) (lf 1736788) (lf 53328528793625) (lf 53328528793625)) (lf 68723839311901) (lf 8523603999) (lf 68726792364093)) (node (lf 89464347826477860678582280) (lf 106115691323553) (lf 16040927459) (lf 3350935))) (node (node (node (lf 14161207443) (lf 3424599) (lf 14161207443) (lf 14161207443)) (lf 62126769446953) (lf 1744981) (lf 139104127639781)) (node (node (lf 120409073901723) (lf 3359103) (lf 120409073901723) (lf 120409073901723)) (lf 101716973658265) (lf 53332555817037) (lf 8892402629997261095088)) (node (node (lf 123708011454617) (lf 136351925076026) (lf 123708011454617) (lf 123708011454617)) (lf 139101174472885) (lf 53332555735073) (lf 69827243532351)) (node (lf 58827831894059) (lf 14295867589) (lf 66528037642281) (lf 3244303))) (node (node (node (lf 99516339658901) (lf 3375461) (lf 99516339658901) (lf 99516339658901)) (lf 1080961229026328744) (lf 972894631594852500) (lf 9298226494919463764140)) (node (node (lf 10537361557) (lf 128653061865496) (lf 10537361557) (lf 10537361557)) (lf 33539064487963) (lf 105181121531399715726917660) (lf 991351)) (node (node (lf 29140078370853) (lf 131955623329876) (lf 29140078370853) (lf 29140078370853)) (lf 69823216705567) (lf 141302345375905) (lf 1153061708850118846)) (node (lf 1053944579064422562) (lf 1044953874766004360) (lf 132506789388457) (lf 3211553))) (node (node (node (lf 18143619768341) (lf 3162479) (lf 18143619768341) (lf 18143619768341)) (lf 29140480991253) (lf 136904298930389) (lf 140203907735759)) (node (node (lf 4228112411) (lf 138549740404776) (lf 4228112411) (lf 4228112411)) (lf 846779546229620890) (lf 139103053717709) (lf 1153058410315186392)) (node (node (lf 810742502202319010) (lf 139653010145376) (lf 810742502202319010) (lf 810742502202319010)) (lf 35738356260921) (lf 1603340847951945764) (lf 141304224751809)) (node (lf 12685025453) (lf 14027432133) (lf 131407546245291) (lf 3375413)))) (node (node (node (node (lf 385055) (lf 3522881) (lf 385055) (lf 385055)) (lf 12819226795) (lf 15101206735) (lf 68727060930661)) (node (node (lf 50031738724379) (lf 3473785) (lf 50031738724379) (lf 50031738724379)) (lf 35737953542169) (lf 121510733373595) (lf 141303419363565)) (node (node (lf 53330676293661) (lf 1917034) (lf 53330676293661) (lf 53330676293661)) (lf 95509714816837451367415836) (lf 140202833862863) (lf 14020088513050138345532)) (node (lf 92919941079177) (lf 141300197728441) (lf 16577798311) (lf 3514795))) (node (node (node (lf 1220629) (lf 3440987) (lf 1220629) (lf 1220629)) (lf 11216124835161333661736) (lf 186922882998292) (lf 139104127639725)) (node (node (lf 981886983818403986) (lf 3473791) (lf 981886983818403986) (lf 981886983818403986)) (lf 136902151184553) (lf 68725718605909) (lf 1007735)) (node (node (lf 1008911880453079192) (lf 119859653066816) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 139100905971869) (lf 12986944728738332016672) (lf 14093884496544902398014)) (node (lf 129204361732267) (lf 125358554316997) (lf 16175145189) (lf 3195157))) (node (node (node (lf 810733705035423890) (lf 3506533) (lf 810733705035423890) (lf 810733705035423890)) (lf 1466419) (lf 1777753) (lf 62129856929839)) (node (node (lf 12684894365) (lf 139648178307096) (lf 12684894365) (lf 12684894365)) (lf 94905178124558541550665754) (lf 139103322218715) (lf 2089207)) (node (node (lf 1315079681447624741) (lf 123159932829786) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 106115691405471) (lf 9445746397716005126304) (lf 141304359002361)) (node (lf 7315234859) (lf 129207314800843) (lf 16712081641) (lf 3227941))) (node (node (node (lf 84628054252200188107210760) (lf 3375473) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 11363464596172608782356) (lf 136903762026649) (lf 16040943791)) (node (node (lf 10805829787) (lf 105565196386356) (lf 10805829787) (lf 10805829787)) (lf 35738222026797) (lf 9298167940976811344028) (lf 1153058409375531192)) (node (node (lf 1368103) (lf 138553766936676) (lf 1368103) (lf 1368103)) (lf 11806208975238779568176) (lf 128108474425541) (lf 141303956250849)) (node (lf 15906349229) (lf 15906480325) (lf 129207851638955) (lf 3506485))))) (node (node (node (node (node (lf 1122313) (lf 3506491) (lf 1122313) (lf 1122313)) (lf 7449485359) (lf 16040730831) (lf 1071985919098699946)) (node (node (lf 119309428007063) (lf 3506545) (lf 119309428007063) (lf 119309428007063)) (lf 103916265447589) (lf 1117015867454554264) (lf 9372026984762365821102)) (node (node (lf 12819095707) (lf 128654940913716) (lf 12819095707) (lf 12819095707)) (lf 68723570860085) (lf 6510338139) (lf 8523833451)) (node (node (lf 11745419427) (lf 139653681234026) (lf 11745419427) (lf 11745419427)) (lf 106115691421881) (lf 128108474179749) (lf 9482770506747171700928))) (node (node (node (lf 13825851550) (lf 3375445) (lf 13825851550) (lf 13825851550)) (lf 8781505959783715651750) (lf 132506252353741) (lf 68726792429645)) (node (node (lf 102815008792731) (lf 3375485) (lf 102815008792731) (lf 102815008792731)) (lf 35737953443865) (lf 999920078253867210) (lf 132507191877809)) (node (node (lf 123705863954589) (lf 105565599039546) (lf 123705863954589) (lf 123705863954589)) (lf 103916399665325) (lf 1008928926708908190) (lf 139104127525053)) (node (lf 8560118009301034123428) (lf 141300197630113) (lf 135255501324454) (lf 3195149))) (node (node (node (lf 1243039678521868309) (lf 3318163) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 132503030849705) (lf 121510599237829) (lf 139104396091565)) (node (node (lf 2214830101) (lf 1245208) (lf 2214830101) (lf 2214830101)) (lf 1116998273120764056) (lf 68725987057749) (lf 2023603)) (node (node (lf 15235063971) (lf 136352327729216) (lf 15235063971) (lf 15235063971)) (lf 1564735) (lf 141302345490641) (lf 141304358953151)) (node (lf 129204361715875) (lf 15637979273) (lf 1974505) (lf 3277079))) (node (node (node (lf 2080579607) (lf 3359083) (lf 2080579607) (lf 2080579607)) (lf 12550824099) (lf 6510288921) (lf 16175194347)) (node (node (lf 8117414157133615939732) (lf 116559507521576) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399648923) (lf 139103053766861) (lf 13872496543862660726840)) (node (node (lf 99517413499043) (lf 138553095848026) (lf 99517413499043) (lf 99517413499043)) (lf 140200551866527) (lf 15369789603) (lf 141304358969569)) (node (lf 7315234853) (lf 6241787981) (lf 61030211084331) (lf 3162411)))) (node (node (node (node (lf 630813) (lf 3277119) (lf 630813) (lf 630813)) (lf 7449468967) (lf 1071978771065200842) (lf 62129722712141)) (node (node (lf 6789122479188201341064) (lf 3473779) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 846777897163571364) (lf 12765696389844770185242) (lf 62129856946225)) (node (node (lf 14966841503) (lf 139650057355316) (lf 14966841503) (lf 14966841503)) (lf 35738221977629) (lf 8523604059) (lf 8255266875)) (node (node (lf 57727649128485) (lf 138555109113976) (lf 57727649128485) (lf 57727649128485)) (lf 106115691389105) (lf 1044961022799544484) (lf 9482761497348356702400))) (node (node (node (lf 14161191059) (lf 3490133) (lf 14161191059) (lf 14161191059)) (lf 62126769446959) (lf 14295916691) (lf 139104396091627)) (node (node (lf 120409073885339) (lf 3473789) (lf 120409073885339) (lf 120409073885339)) (lf 106115288703145) (lf 999919527894007962) (lf 141303419314353)) (node (node (lf 106113677893785) (lf 125356808634426) (lf 106113677893785) (lf 106113677893785)) (lf 139100906021021) (lf 1843297) (lf 1153060608667254972)) (node (lf 8560118009301034107016) (lf 9445602264933595480224) (lf 66528037642341) (lf 3326221))) (node (node (node (lf 99516339626131) (lf 3490145) (lf 99516339626131) (lf 99516339626131)) (lf 132504104607917) (lf 990910679573217476) (lf 9298240007368016167084)) (node (node (lf 6241361941) (lf 119856968712216) (lf 6241361941) (lf 6241361941)) (lf 34638710399027) (lf 68725718556749) (lf 135255098540210)) (node (node (lf 15235113123) (lf 123159530176596) (lf 15235113123) (lf 15235113123)) (lf 69823350956079) (lf 141302345474257) (lf 140204310388927)) (node (lf 1053937981860438178) (lf 127557309071496) (lf 1908905) (lf 3244315))) (node (node (node (lf 10604445847) (lf 3539307) (lf 10604445847) (lf 10604445847)) (lf 31339638579237) (lf 66526426865689) (lf 17114734831)) (node (node (lf 4228128799) (lf 128654135607336) (lf 4228128799) (lf 4228128799)) (lf 855787295844221098) (lf 123709890928797) (lf 141303956299961)) (node (node (lf 125905692598437) (lf 131956428636256) (lf 125905692598437) (lf 125905692598437)) (lf 1144019871287591070) (lf 1876069) (lf 141304358772929)) (node (lf 12684992683) (lf 13758980293) (lf 1630370142566047786) (lf 3178801)))) (node (node (node (node (lf 1679517) (lf 3408193) (lf 1679517) (lf 1679517)) (lf 12819243183) (lf 184725470322764) (lf 59930565189677)) (node (node (lf 7969822190145161576584) (lf 3408249) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 846777897163456660) (lf 122610379350171) (lf 13577312605488510795824)) (node (node (lf 53330676293663) (lf 1785946) (lf 53330676293663) (lf 53330676293663)) (lf 68723570810925) (lf 123710025195727) (lf 1711436586065690716)) (node (lf 89464347826477860678565896) (lf 141300197744817) (lf 15638225063) (lf 3416479))) (node (node (node (lf 12013756563) (lf 3490135) (lf 12013756563) (lf 12013756563)) (lf 11215908654132681343016) (lf 51133264076821) (lf 130307900350669)) (node (node (lf 120409073868947) (lf 3383707) (lf 120409073868947) (lf 120409073868947)) (lf 136901614280873) (lf 68725987057755) (lf 9445818464107209818288)) (node (node (lf 864779649745649816) (lf 138550948364346) (lf 864779649745649816) (lf 864779649745649816)) (lf 139101174472877) (lf 12986944728738600517712) (lf 69826438225983)) (node (lf 1342104577880981547) (lf 15369609413) (lf 1621361844068098148) (lf 3260687))) (node (node (node (lf 117108525703317) (lf 3391845) (lf 117108525703317) (lf 117108525703317)) (lf 1080969475564880044) (lf 990909030104334484) (lf 9298240007367613317292)) (node (node (lf 12684861595) (lf 131951596797976) (lf 12684861595) (lf 12684861595)) (lf 34638576115755) (lf 105181121517887267174711324) (lf 1040503)) (node (node (lf 55528357437477) (lf 136353669906516) (lf 55528357437477) (lf 55528357437477)) (lf 11732417495893935505438) (lf 9445746397716005191888) (lf 1153061708849987774)) (node (lf 1417261) (lf 120410416455883) (lf 16712016101) (lf 3277089))) (node (node (node (lf 31337759301653) (lf 3285391) (lf 31337759301653) (lf 31337759301653)) (lf 33538930286613) (lf 123709622493337) (lf 140203907735727)) (node (node (lf 6375596059) (lf 139649252048936) (lf 6375596059) (lf 6375596059)) (lf 855786745484361882) (lf 139103053717661) (lf 1153058410315186360)) (node (node (lf 1026915284316102818) (lf 128658162139236) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 35738356260897) (lf 1603340847951945764) (lf 141304224686305)) (node (lf 15906250925) (lf 14832771277) (lf 130307900137643) (lf 3391797)))) (node (node (node (node (lf 18119770142) (lf 3547567) (lf 18119770142) (lf 18119770142)) (lf 16040452267) (lf 16174948559) (lf 62129722662989)) (node (node (lf 50031738740763) (lf 3506553) (lf 50031738740763) (lf 50031738740763)) (lf 66524816023605) (lf 122610245066955) (lf 132507192107217)) (node (node (lf 53330676293657) (lf 1966192) (lf 53330676293657) (lf 53330676293657)) (lf 106115557187765) (lf 140202833862815) (lf 1711436585126035516)) (node (lf 128104447402149) (lf 106115557105825) (lf 16577847463) (lf 3547567))) (node (node (node (lf 29139004497941) (lf 3490139) (lf 29139004497941) (lf 29139004497941)) (lf 97318524526761) (lf 186923151433748) (lf 139104396091621)) (node (node (lf 1286173) (lf 3506559) (lf 1286173) (lf 1286173)) (lf 136902151184537) (lf 51133398294557) (lf 1007667)) (node (node (lf 1008911880453062808) (lf 123158187999296) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 7084401006900703232156) (lf 12986944727638820388896) (lf 14093884496544365527102)) (node (lf 102815948431523) (lf 14564335813) (lf 16712016101) (lf 3227925))) (node (node (node (lf 954848893111279762) (lf 3539301) (lf 954848893111279762) (lf 954848893111279762)) (lf 3959857203) (lf 6510288981) (lf 69826572574767)) (node (node (lf 14832378013) (lf 98967321215016) (lf 14832378013) (lf 14832378013)) (lf 94905178124558541550600218) (lf 123709890977949) (lf 2039929)) (node (node (lf 1315106069726691365) (lf 125358956118106) (lf 1315106069726691365) (lf 1315106069726691365)) (lf 140200686117051) (lf 9445746397715736690848) (lf 141304359002353)) (node (lf 3288703013) (lf 119860593524939) (lf 136905372803241) (lf 3309861))) (node (node (node (lf 84628054252200188107194376) (lf 3408241) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 11363446580124630417428) (lf 16711950553) (lf 140203773485263)) (node (node (lf 10805829783) (lf 116560312827956) (lf 10805829783) (lf 10805829783)) (lf 35738222026781) (lf 9298167940976811278492) (lf 8523849851)) (node (node (lf 19730382887) (lf 139653278580836) (lf 19730382887) (lf 19730382887)) (lf 11806208975238779568160) (lf 130307497681061) (lf 141303956250817)) (node (lf 8707709976289488486564) (lf 15906611405) (lf 1071986469458690250) (lf 3522869))))) (node (node (node (node (node (lf 17717067785) (lf 3522875) (lf 17717067785) (lf 17717067785)) (lf 4228243499) (lf 14966972619) (lf 1941613)) (node (node (lf 88520954912905) (lf 3359091) (lf 88520954912905) (lf 88520954912905)) (lf 103916265447573) (lf 1794139) (lf 1974385)) (node (node (lf 14966579355) (lf 131953475846196) (lf 14966579355) (lf 14966579355)) (lf 68723570860077) (lf 69825498701915) (lf 8523833435)) (node (node (lf 95668787273890) (lf 136355548954736) (lf 95668787273890) (lf 95668787273890)) (lf 106115691421873) (lf 130307497435301) (lf 9482770506747171569856))) (node (node (node (lf 10134659219) (lf 3391829) (lf 10134659219) (lf 10134659219)) (lf 1450033) (lf 16175079633) (lf 68726792429613)) (node (node (lf 120407194837147) (lf 3391869) (lf 120407194837147) (lf 120407194837147)) (lf 66524816023593) (lf 999920078253867162) (lf 141303419347177)) (node (node (lf 106113677910169) (lf 116560715481146) (lf 106113677910169) (lf 106113677910169)) (lf 103916399665309) (lf 1144037465621479582) (lf 140754468831452)) (node (lf 8560081976655523119240) (lf 7121298999747529801888) (lf 135255904026790) (lf 3244301))) (node (node (node (lf 86321931657363) (lf 3375457) (lf 86321931657363) (lf 86321931657363)) (lf 132504104607919) (lf 121510599237781) (lf 139104127590605)) (node (node (lf 4093911069) (lf 102264782405656) (lf 4093911069) (lf 4093911069)) (lf 1116994424494424216) (lf 53332555767837) (lf 1859795)) (node (node (lf 11476983971) (lf 138551351017536) (lf 11476983971) (lf 11476983971)) (lf 35738356244527) (lf 141302345490593) (lf 141304358887647)) (node (lf 129205167055019) (lf 15638143185) (lf 16175145129) (lf 3490073))) (node (node (node (lf 152834129723415) (lf 3391851) (lf 152834129723415) (lf 152834129723415)) (lf 12550824083) (lf 8120901657) (lf 140203907735787)) (node (node (lf 1302559) (lf 119858042454056) (lf 1302559) (lf 1302559)) (lf 103916399583387) (lf 139103053766813) (lf 1693419987324829752)) (node (node (lf 125905692565667) (lf 139652607492186) (lf 125905692565667) (lf 125905692565667)) (lf 864796144299262110) (lf 1925347) (lf 141304358969537)) (node (lf 7315365933) (lf 7315529805) (lf 1630370142700273771) (lf 3195179)))) (node (node (node (node (lf 630829) (lf 3309887) (lf 630829) (lf 630829)) (lf 7449600047) (lf 1712209) (lf 62129722712109)) (node (node (lf 7969714099905612644488) (lf 3506547) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 846777897163571348) (lf 12765696389844770185242) (lf 62129856913489)) (node (node (lf 8191210140627843104918) (lf 1523770) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723839311925) (lf 6376087583) (lf 8255135803)) (node (node (lf 57728185999397) (lf 139654620758136) (lf 57728185999397) (lf 57728185999397)) (lf 106115691389089) (lf 1062975421309026468) (lf 3187075))) (node (node (node (lf 10403111059) (lf 3359063) (lf 10403111059) (lf 10403111059)) (lf 62125695672361) (lf 14698569875) (lf 132507057873101)) (node (node (lf 102815008776339) (lf 3506557) (lf 102815008776339) (lf 102815008776339)) (lf 106115288703129) (lf 1810525) (lf 9445818464107210014928)) (node (node (lf 123705863938201) (lf 128655343566906) (lf 123705863938201) (lf 123705863938201)) (lf 106115557138605) (lf 53332690051161) (lf 139104060407996)) (node (lf 1400875) (lf 9445602264933327044768) (lf 62129454227497) (lf 3162383))) (node (node (node (lf 117108525670547) (lf 3514795) (lf 117108525670547) (lf 117108525670547)) (lf 132504104607913) (lf 8117540287063797563540) (lf 8855504637150434525356)) (node (node (lf 6241624093) (lf 123155503644696) (lf 6241624093) (lf 6241624093)) (lf 34638710399019) (lf 68725718556701) (lf 2023543)) (node (node (lf 8338730055520019054755) (lf 125358553464916) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 69823350956063) (lf 141302345474209) (lf 140203773386943)) (node (lf 1053944579064430763) (lf 127557845942408) (lf 136905372803301) (lf 3277083))) (node (node (node (lf 10604437650) (lf 3309933) (lf 10604437650) (lf 10604437650)) (lf 33538661834789) (lf 66526963769369) (lf 16175194319)) (node (node (lf 6375612447) (lf 131952670539816) (lf 6375612447) (lf 6375612447)) (lf 855787295844221082) (lf 139103322218701) (lf 141303956185273)) (node (node (lf 125906229469349) (lf 136354475212896) (lf 125906229469349) (lf 125906229469349)) (lf 1144019321196232862) (lf 59930430971941) (lf 141304224751857)) (node (lf 15906218155) (lf 14832738507) (lf 1630370142700265514) (lf 3211569)))) (node (node (node (node (lf 1679533) (lf 3440961) (lf 1679533) (lf 1679533)) (lf 16040468655) (lf 14027448525) (lf 68726792478797)) (node (node (lf 7969822190145161560200) (lf 3424633) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1515577) (lf 121510733439179) (lf 13577312605488242360368)) (node (node (lf 35736342732825) (lf 1835104) (lf 35736342732825) (lf 35736342732825)) (lf 68723570810909) (lf 140202833862875) (lf 1711436586065690684)) (node (lf 97318121824421) (lf 141300197744801) (lf 16577847529) (lf 3449251))) (node (node (node (lf 14161240211) (lf 3359067) (lf 14161240211) (lf 14161240211)) (lf 11216124826914795126824) (lf 186923151458389) (lf 130307900350637)) (node (node (lf 837756402579759250) (lf 3408255) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614280857) (lf 53332555816989) (lf 9445818464106941382832)) (node (node (lf 1008894837821505688) (lf 139650460008506) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 139101174472861) (lf 12986944728738600517664) (lf 14093884496544902529118)) (node (lf 1342130966160048171) (lf 15369674949) (lf 1621357445551783976) (lf 3293455))) (node (node (node (lf 117110136316053) (lf 3424613) (lf 117110136316053) (lf 117110136316053)) (lf 1080969475564880040) (lf 990910679573102740) (lf 1957999)) (node (node (lf 14832345243) (lf 136349643374616) (lf 14832345243) (lf 14832345243)) (lf 34638576115739) (lf 123709890978005) (lf 17114800375)) (node (node (lf 55528894308389) (lf 138552693194836) (lf 55528894308389) (lf 55528894308389)) (lf 11732696719070832476190) (lf 8302034753247350751392) (lf 1153061708313116862)) (node (lf 3020251173) (lf 129206509478091) (lf 136904835899561) (lf 3293473))) (node (node (node (lf 18143619751945) (lf 3309935) (lf 18143619751945) (lf 18143619751945)) (lf 31339638464533) (lf 16711885013) (lf 17114718443)) (node (node (lf 4228112407) (lf 1474612) (lf 4228112407) (lf 4228112407)) (lf 1548349) (lf 9298167940976811344076) (lf 1153058410315055288)) (node (node (lf 1026919682631049378) (lf 131956697071716) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 35738356228129) (lf 195720049893412) (lf 141304224686273)) (node (lf 12684992677) (lf 15906513101) (lf 131407411962059) (lf 3424565)))) (node (node (node (node (lf 1433759) (lf 3178833) (lf 1433759) (lf 1433759)) (lf 12819226791) (lf 132506252353743) (lf 62129722662957)) (node (node (lf 1270046982769180699) (lf 3539321) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 31339638497305) (lf 122610245066907) (lf 132507192107185)) (node (node (lf 10625612834976808796184) (lf 2031736) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 106115557187757) (lf 140202699612367) (lf 141304224653533)) (node (lf 101716705222823) (lf 141300197728433) (lf 135255904026850) (lf 3383707))) (node (node (node (lf 46732801155093) (lf 3178845) (lf 46732801155093) (lf 46732801155093)) (lf 106114751783085) (lf 119311307530389) (lf 132507057823949)) (node (node (lf 2214830107) (lf 3539327) (lf 2214830107) (lf 2214830107)) (lf 136901614182553) (lf 68725718605901) (lf 203417839386674)) (node (node (lf 11208532131) (lf 125357211287616) (lf 11208532131) (lf 11208532131)) (lf 9298023808194401632412) (lf 141302345490653) (lf 14093884494345342271550)) (node (lf 129204227498147) (lf 15638077637) (lf 1908965) (lf 3277077))) (node (node (node (lf 954862087519248530) (lf 3178857) (lf 954862087519248530) (lf 954862087519248530)) (lf 12550840499) (lf 8120901717) (lf 69826438324271)) (node (node (lf 12684861589) (lf 1376296) (lf 12684861589) (lf 12684861589)) (lf 94905178115550791936065562) (lf 121510733455565) (lf 1693419988264484952)) (node (node (lf 95119098552483) (lf 128657491050586) (lf 95119098552483) (lf 95119098552483)) (lf 140200686117039) (lf 9445746396616225063072) (lf 141304359002337)) (node (lf 4094042157) (lf 128656686547147) (lf 16175145129) (lf 3309863))) (node (node (node (lf 119307280507029) (lf 3441009) (lf 119307280507029) (lf 119307280507029)) (lf 11363464594523139899412) (lf 15101272217) (lf 140203773485231)) (node (node (lf 12819112095) (lf 119858847760436) (lf 12819112095) (lf 12819112095)) (lf 68723839311931) (lf 9298154428528259072156) (lf 8389615723)) (node (node (lf 96218610196643) (lf 131957099724906) (lf 96218610196643) (lf 96218610196643)) (lf 11806208975238779502624) (lf 125909316706469) (lf 141303956119745)) (node (lf 1433647) (lf 8707854109071898132676) (lf 1071986469458690218) (lf 3359035))))))
set_option maxRecDepth 524288 in
private def p2452929 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28025cfca0115392e76154811d0dc614dc55dcabb112d2e6e08e8536940b281422c4827905e224a3cac439104e1e5444a86e2973308cc3494b978cae1aca5cac6590e6d2e4e21780b69723209421d4add8c12196456e857296ef1c145bb4b8f8da62d165a286de971b0ad437a479791561e5c42b85789717044c29d4b05960a15ca5c4ca170ae52e1e36d86cc970b136c3954b83904a1e7e3cf8b81906e122a5bfc64f0e5d2df61ef84ac96f71d743944b798eba1c9a3fac2810fea1e545a8481b86fa1e763ce881a96ef196436a8b6296eb184438d4b738eea1c9a5b8c6130ae12dbe2e1876f0de92db637f86110e2d2dae3048b698b5a15c24ebc9d700392d9e01e827a96cb0a7412e82f904f12d8e284873696c312c421b4b5f8b9a167a5aec6090ae12d6e3728b599126221e3cf88870d7d1e8e3d1801096af1b4c3724b5585462a725a9c29d169e2cf25a8c89515392d3e5458a9c937326e444b4b4d807e10e25a5c2a30dc52d263088570968f00fc21d4b45912a1e54413843a9687184438a4b41886e209c3ca88950dbd2cfe44e8a7508712cf61878718967700fc13d4b398dfe182c38a8b3791562cd63cb8829086d2cce00e86610f6e211443b4b3187da0eea597c42b094d2a3e3bb8b2d14ee190c5474b2d8e561ca427a8ab294ef0cdc53b4b2b87ee0fcc2c44b298ce22c9e0c285a096472c8c592c4ef0c8e1c9a591ca950e4e1ca42788a7696430ff400c84f10ca52c7e1fc83ba963b19c435b4b179626191c3248b16963715842c64b19962619143218b1793e2006458ac3370e552c4e3938729066a27c627389f090cb1e7c43285e6962319cc20e86b6961f0ae40998094961b11fc2ae4b0b86660a3a584c6c708a52b8e2e285a08ffb1ff457186e0960f0a7454e4b05942e1b7a581c8b915561b7a580c17b0b512bfe1db845695fb29b444a4afb83ee006257cc5670b3d2bde38a8af594ce2292579c66714712bc6303869495df1e7c4598ac290672264419482f916a20ba576c01d06aa1ed443a880c95d705bc2e9858a95cb0cec19c8ae495d3158c3664ae782de174c2b1862b0b1529f61568a7c95cb190c00c4ae38f3a227a570c25f063a0a323dcc2ad049e0e9a3c9c01d0f261ee256fc30505b52b76566873695b714142464ad98d9217fa56bc0b509592b5641388a910912b4e05a82f495a318fc00c4acf86661caa3f0c8990fc12b3653388529597214c2bb4ac9876e1622563c6430d712ace3218ab2936f26dc3fb4ac5936e20a2561c5090daa1cea560c6810ea12afe5338846957b087c0124abb8f2e212a3cdc82d0e321e6c45749f793ee22ca55cc815156f22a43fa4ab591522152559c64500311f1e42787c69563176c3794aaf89d22ab61d9844c95571e5c44b4aa98fda1f2645087c8954f225c44c881694d717845354aa5821a0db2551c01d01421ec43e5c8a30f952a86534873a953f0ca41774a9d8da61b8a54dc28b0b1d2a661dc80188fc70bfc38c47998f321f8a54bc6bf0fe622d44434a958c920062549c5cb05761bd2548c66d0ea52a3e2798726951b1c64545c895151322a44534a878efe1bca542ca670fe52a0e15886f495030d744e04a7f8a0e1cea53ec24f076129ee21584d7094d29e63ce87fc94ef0cd400c4a758f3620b242cc859110620aa539c27d14e320b4537c84f0ff529b6454882694d70ad437c47f9940e1fe2534c89314cf22d4459487f912e226443f4a65896a1c62531c2d90fff1e7c3ff4a618ec21c9a52fc6330e51297623b86f294b720cc44c88b894b30ac43be86f494af15842df85a4942b28543fa4a558ef61bca529c76106661ca23f4c7cf10ea1fa2528c25d060a09e2527c293149b0cc4525c32f003128b61f78a2c949316342c583fb0c820062523c1c90c09291630485e8948706042e585a494831b643664a3f8da21ce251ec6110bcd28ee45a886494731b5c3b18750946f0fc40f78018946b051c2d44a338db61d62518c6db0ea528be4f981c305e928b61f8872685cb1b2c17284a694571a0c0124a298aca000a513c0b3004928961b28a2386c60092510c0b50005287e36d8003143b15a43664a1b8aca1b3250cc6730eba1d4250bc855142b22a444a4a1393e612b2508c03b08711f0609e810e8f1f1e3c3e08066941f0bbc08684a6941b02d42534a0b86b60bba504c4070049281e3cc8858940b27dc4174037806e000a501c6db0ea1280644a89ff8f2a209c21b49fd8a4227ee28f802493f31b6c2b386cc93ef1e7c41249f5895627ce217800293e3139400c49ef865a27124f6c32d065600624f5c2f313d309944f3c267000527962ff860503f6278e1f8801893c302b44e249df8cee17fa4eec3d90031276e33f89d98cfa00924ebc7b113ab00443c8c7910f49274e110802493a316b42b949cf8dae1d6c3a849cd912a272e3ca88550ae127260e18002938f099400149c58c7618e400c49c387b6147c25249c184be0c7417749bf8c3626f6187871693771ec400e49b98e2a26de3cb88aa936b06042d249b38b5a1b824d8c161052126be36986e0935b015c22949ab93261b8a4d4c16f0b1926964d28998934f0a7448849a5933605bc4d1c91113430a9c46f499f88b6264c4cec3b70899266e14b828d1333244414e88f6932f118c4b449939326265622f84631299264e4aa845d12dd) (q (ReplayFast.packedGroup 6 0x9840ba4d0791be0a944624d058c16186c4ba4d0388ca14da675c8f11266242467589789a0325a423788d099ff246466a88f699f3118c23388ce90eb33dc43a8cf90e2933f622980e1089933ee131842d0d992c8e26f8b2299f31c5c1828901096a23fa67bc7010e0624a267ac25303ea33ce0f485fe99e3015c0484a438002098c5214cef92de119446b4ced9202118c4844ceb860a1c0c30d8cd5136e1c5a674c5fd111a1952444c1411111339e2d989ae99ab055c5284b238926138c44680189487014445ac291051e07dc0ba487590ea24a43808714915311dc451c5c90df1228612e82991133055c13c489188ee223e2ea86f8911b17f40f78604911704741528382911307ac0b94875925612d4494484f8ef22c8a422c6d9148520461088cd48023204400847d7908a1f5a00ec87500391ea643a87a88fb722443ed47c391221f0a3dec8910f791e8644887a08fcf228c3f347d991461f623ddc8a30f75202e450880a8fcb22843f247b591321ed241cc8a9111120de4548838900322a4400481d916a20da403c81d100d20f6427883c906b213c41a46bf911e1afa3dac88b0d7d1eb644686be803b1ed400e40118f5a00423d3c7a700211ea63d48010948f15ac5234ce58e1a122a56ec70515b926ae4d5896e97df1b445f74b7d885e2df259fc2a3167d2f2e2178bca96331ddc58c499f8dba267a5b1c6d516c5338e36886e099070afc6414a918db62a4254fc25f153d2ca62b48b28960f118c5834a438ad2290a670c6fd1379337e37e8a3e947b1bfc51e4c7783d631da66ec7731909336e1588ae098b30ab462c4cd987da0f7a66bc5d70df133560f4825499a7047414d837c99a3038c2808ccf802e0d0a666c0090129332e1ed84a49993143439d4cc790f61ce2662c62d0e51330e09683b09983102c20186b6997f1ac420286b8997b29a454e4cbb87b6159c33c85fc91070f6c206486b910621aa453c8a70dc532e60cd83cc996f002404b4a938db22a4a65ac5f509551fde44c87f6996315846584cb382da162a64dc89510cf22a443348978dae1d4a3d8c8ab1132225c4d547a58dfa327c00e87b111461e9464d86190c2e0042658c6350bfa0fb42c448a7914e2252657c6d90b3d32b62b0859e9957041c1774ca98c5e18c400c4ca783820bb2652c0cd0e31328e1eb85fc994307bc0e64c9f8996327618b871899371c5c38a8317062a13240084c998a161cea01ec03d062e09ea64bc0cd04f51eae00888450f55325637f8c938c161c5a648c4b51295323e35883f70d6d323608083ae99172bd45e747ef8dfa1c5a3c8c23500221e443f74ad995b20bb2644c1c705d9321e20b83cc990b0c8c3944c838bc2120c37d4c818bc21bd263fc60912a131f62e681ac98f700a4069805e98f31f443d7c8a10f5e007263bc14102ed31d6004808c98e712bc39747b7908a1edc00e4c71881e0f42637c149028e0bb2636c6570b3d31ae3808c69896a1c52633c6df18cb225442ac8a910aa15da631c6790b3d318630d8572914f22a4453871698bf07ac1764c5d8842155a5f7c50717dd316e0e482ec98b305bc5704c5781f6034409b4c558f02109c35b4c538a121162628c6930e2e313e544887c989b0ed42c44ad185ea0bb406a89e48c9b1904568464b8c96005c3264c4b8dfe2912624c5af1731311e39c8c4586962442621c6d51245310600a80130c9d30fe21584e10e562cbc61ec4a503f630ee06a8c39945a00621b5c5610b490da61b5801f06d130de455884b09961c640638536986b144c39d4c3391d225b44b9892b04660d2c1bd4c318d761af43718a1504f130be27a84f3003130b627784f1003130ae00a8017067930a636b87630de5309e22e8436984b0a4414680df00b9308e49782ff128130862ee8b8c9113222435f4c1f82c6162a60ec67506c61d4a60dc2450cea1ada60cc5cf0b21305e0f9833c982b09744874c1387be12a2608c0df1565303e22f8b40981b1d643a8835d0f1921ce4508872981712bc5a047c5803a019c3da88750f89302612e827896871bfc5a14b638dfa2d8a603c6fd0e293016119869898070a242c64c018ece0d9a414c89910512ffe33b875090af226442b4bfd8ece1bda5fdc77d17d52fe6028828e96fb00bc5be4bf7868a0eb25fac7050e712fce01a80b697e30d141c04a038eba19b45014bef8e0e1b7c5f6ca690e6d2f8e5f1873a9033220440c4beb8db22ac25f4c79f0e292f9e0c085a097cb2f4445b4be394d21b825f0c893170322d45c04881910622025efc2630d9929be2b0816f0b821632416c82d14de09ea5eec34b0e712f6e00084308f671ecc00e4bd993721b7a5ebc5bb0b112f5631e8b7a97a722545e8c8a91072122a55fcabf0a6d2aee08e853715761b9a426c84f10992f3e37f860b0e292f3623186e2979702d45be4bc98c1215ca5e3c61b0ae12f160a885729787181c2c54bc18e060c1438c47e38e061f8a5dfc82f108d1e7e3cf88a4916726cc30d89b890f722cc45a887a977b097c1774bbb95ea1c625dccaf50e6d2ede29b8719176b2a244244bb380a20a4a1bac3750a6d2e762378b9c97630b0c02b82c8975f055c2bb4bad88d21b7a5cac70517292eae3038570975311ac5cd4ba7807e09f25d2c8bd174729d421b4b3f88da00fc59f86e497031c1c5c040858112021401c4ba188ba) (ReplayFast.packedGroup 6 0x97441c88b70e760d2c44388931a9a25146db8b95151e261a6a6c2a11a9936e6577889297a72254449889d156e20dc4178a67109a11645e9873a9b6f2e8c4c048359ab620d448a4db58b861bd241ac8351b67116c6cbc6d91b2d369646286d9107920d641a89169b1309746c4483591ee367412e883511ea23cc41c88b70e760d2c4718ba311da2a3c6c2cb9511dd20d66ce88351b0936266bf8ac29b0b097441c88b71b031cec4914d738466262a41ec47b1b6520d60ab825d0866367444386bf108e1fcc41a883d114211644918bd381ee0d4400e87af0f7e1f546b9848d0a6e026c5e94d7384ba12dc25987a3060209fc604829f0089358e4c28ba312912f4e168811f053e30225d1cd9b09ea13cc3d6c9c514ee1ca204ecd63068a02743d6892b124e238449688f9125224d4258845d174636244994ba39252273c5d1870b0cee24ba5d1c92b124e117460a892712522e8c49547ad8f5a35cc6c28d9f17a6264c6c0870f11ce258c0ab8db69b0336146da85051b492f4e6c0870f0e1a25945e9895e9b3f25a4282895c9b0336146cf825d1b7214144738d8112c936e612e897111d236060ab8d808f5b1eb4387870d1296256c4ae88e711fe25944af815708ba2f4c4b18db7854216c463286e297a719dc4e747ad8f5a264c5e9897911d636344814bd393262f4c47288fd1b1a25526c8c2a11b152f4e6d28d9111ba24245e988fe9b2336446dac8e71b1a258a6d2c8e912de363448047ad8f5a367e22d86d71b2f172437947ad8f5a253c4b489031b2e25725d1c4b117451eb648987ad11ce23fc4b2815704ba36064438853104a360421b47ad9b3e1eb26cbc4b104ba2e8e5d186be8f5b25c4474890102ae097435f87ad107a281c2458d81895e1c9c3038578813b356c6d28d9d1b2e264c6c0873b117222dc5558db51b6e36e4472809d12a936e641b8d769b6f264c4738963013b02746a64db5932623a44b7809d135536966ad8da49b2f356c6ce8d9712b236c447e4d979ab6365a6d9c2bd0ded365e6ce8d9712ce36c447f4d979b2e240c4be8db184ba36b66bf873a9b2f36b422e88e91b2e24026d6cdad121a240439d8daf89622e926d6cd930e7636444b94d9384ba35fa6b1cd631b2636ae36b87549b27356c6c98da59256249c49b8929096211744ff8da49b5335e404f4da5924e24ac22e86d5125235842588831109222dc22c85370e761cdc075820f003a1f3c6d0848d166a20ea6d0c0eb017e027a6c9cd5b1b3a364c6d28da11b4f1b544ac4da19b421b5422e89729b4b1b544b34da38daa25f26d0c6d512e6367e2588b83086d364e6ce8d9311ed3676384870f12cd364e6c989129b371c9c3958337138936661a887c49b27364c48a4d9788b6118422e88cf12e62a1449e82bd1b2b1b6437b4d939ab6245c6c8c4b104ba1ed441d848a9b1f1ea43ea4d87898610da6b1cd871ac536361508d709b172d643714d898b622d026c3c6db0ea936164808d7b8a0a23fa6b9c94d0a0a252a6b1c91f1b0235846ad86d11af636043688d611ab6264c6b182971ae5360e25884389b03264c4c789731a7625644b38d678da612c45a04d63932635846b3895512de23c44bc89631266242436a825d150a25146bf8d629afb1f4408f4d638daa2a1412e84b102ae1cec1a983511ac60a7c6be84b10a6e00743ea811f017e03142468439105220ea6b1c73b1b02212c42487f7106e358c6044d8184ba14dc08883ab05ee2a5c6044a8586962284542873a9acf35843688d671af724ac49388e1125a24a45e9c5b109622f4c5d64d798f9626ea6b3c6d11ace35e404e88e911e623ac47288dd11ce09746bd8d7f8f6a22e26bdc4b10da21cdc32b8b590dbe16ac2d688ef1af635f63da884a9af714d429b840f02221abc1d58d75866e2aca04ec6d1054223f4480890311fe16c42588bad112a224c44e8a6d106e20bc533884d091a1cec04e83511ae935e63688d738dc62254449889d14da20bc533884d0e760d4c1a88d731ae935de258848a9aeb23f448088ff096210e429b8459018a01cc4dd87bb008535ce3688d718dc635be44a8d6d84ba20e26b5c5370986275a6b3cd671ad335a4153829d11b935a647182a111f5359e36886e3112a224c55b883714ce1cec1a5893911c623ec49e893f127609740ab82790962358a6b2c8df054223da6b1c2d10919228617c88a09ac31c2438389289abf1c246ac4d5b9ab63576284850d12b5356e4b9850512cd3566690890e9aaf06ec3004d5592de12d44b14d5388060f426a8c8e30b5e250a6a7c1c915a1353637186e1132e16c46a5c46311d1044e4b7898711ae14dc29a81190226352620889d69a8f0ef41e186b29a8b0164198828e9a87237c15588c49a83246c30889189a7f1b7c36889229a7b25cc25a89669a7725f42d888f49a73040409b4d378c9a006469ac3b90b1d34ce10e8221029d34c60c285a89a5f072465485fe9a5b32a42fe4d2b8046101c302888d039534a62e2859e9a4f1c0c37f892e9a4b1b4c36f4d23821601b2690cc450e75345e68b8d1f930a18444be4d1d923a346e5ca891a9a33041c05b4d178ae225f2682cd0512fe18444bb4d158ad6149e13086cc8a47149c01085229a271c0c37e89369a230ecc1e54cef99f233ba687c10b00dd34362d785b312f1342e13086cd028a0a32684c28f052a))) (q (ReplayFast.packedGroup 6 0x261a70ac1571ae23852710c4690dc622545368dce9a43121c6904e15962e25e26fac8f11ae311a46b84dcf9376130c21b4dc784ee371c2848dce9a431b8c44a8ab71c26200412e872905ee34826e7cd9304ba1cec1a983510696251423486e3112a227455a8ab7109a384c41d8d6b18f2047c01f8e3904f6388417b872a9b8f097424388f111c611a41a582f91bea1b8c39c873b112a142c55b88011c26348616d8dc105b109de6e38d210532244412e8dc71b9e0a7c13b8b131c6e3854672c88710a509de0ab82771c6e1c9c22e84af19c9373e2848dce9c2b181c7144d219b8e38546908e3b0a122c4c71b8dc7162638ac71e8b191b36347271ecdc7162638ac39d834504ba12bc392845d14e638c41d581110a6e35b44244e2b8c0e097445c88570fee38ac13e4e3b9c2a14246e38d211c7638f445c873b069638fc273872b05ee30243f98e4184ba221a71fcab3138a38ca71ec8570fee302417b82f91c421caa71dc2cb0e520bdc60487f314ce3562690c1571a4238dc5894d219b26142469047e981421fa40db4e398e521c9c17b84af007e09ec3fd8a751bb938de7168b171632271471ac9770cb225d2719c9410cb2250a70ac5091c2938c615e88c49c5f17543794e2d89ce2c52715c03f1c5315cc2d78b1911aa389e2418d969c4b2c5c48c4e238d261a441158d489c43181c27389f1156619244a1893f1c3f055c2d785729b8f14246e34e1d807e334c55c827a9c2f15ac0df85fe9b8f097470a8e171b8e238a6fac8bf0f3a0d2c2438e1b1be9385e58c88ef0cb2385a70dc2f91c3304541be4df591721fdc7098df49c2f1eb44764e159b261cda709c25d06063846020827a9c1f09743da4df5917e1e7445b880104ba0d2c17c82db05b20dec05082011af12a1604e82cb150a1c2438688f5132225644c284e11bde1cac3938d63131e0bdc31982990ffa25f2542c09d1bea2a144904e0d82020eb2705c27b01820b6a6cec58d0b1204fc6ce4e098f961f9c0db8e0781420b7a702c2df1c0706dc700c7e7137537f62b0862b187d37ce2b186370b1d36de3268d858ac230fe2dd858a95bb1f345614a8585962a1447a8959131e10ac27082a10e561c9c61e82f703f61ff44be8b170c6637cc19e4a85950a10ac2708d85187e0a8414c89451b6e30f458b8b190a0625e44c381571a1a2b7261fcd8509c21c9c6fe8d510a0630fa6a8cd8509c21cac17b82cb0e760d2c6a88e010ffa2c5c5d18b1912ea2e544bb47fd82ae16c43fe8c089c0336dc58c8b95130d3546270872b0e4e07ec303842b128a0cf461e80d501be12ac2288455080e116c66c86e30c6618b444a893f1aa22ad46ffc1570ae937f6270872b05ee10ac12e848711721f343fb8dfb128a302458b815712f13616270872b05ee1c9c215825d059623c461e8d85117237ec6b48ded866e29dc51683fb095637b422a4d8589c210ac61e85030e760d2c4718ba3163236144764dfb8fee2aac13d86e30076116c2284df5813a37d449047cd917e1e7445b880111721fdc12e834b05f21f326fcc5370a760f94008884309a937d61658df51bde25626facdf5150b23942848a849b8308245514c3d8e561c9c61e84a6950b09742438a85129e2c5c49c834b05f20a646e0873a950b055c54289391632254c2d78add12a21eb66cd84e509ce1eb26fbc9c50e5137d61658dee9be7035406f84ab08aa37c62038cd89bcf379c16d4def89c21cac39381fb085630fc6f580df003228b42558ded805234626f5c42b09c211dc2284de98cca167a6f3c807117d2cd659a8ddc8987131c26189d49bcb0a8441dc25d107529ce14f803f14e637726f1c1410b1d378637986f71bbe0af42de88d09bbf16f449f4ddd88d62d325f1c34b054e2f8a6edcddb0dc12fb65f686e09bb706341bd4dd985421b8a6e9c58d0b1236760fc81729b1b08cc1bd483b8602054c13c419382fa064a291c2331115027604e85231242367441d89931ba6263c47a8d8d1219374e47b8d5b1076264c2df8dd3122a245c12e8d9d1afe367439b8657122612c468e863d0d5e103c29a8ad5086d375e42685349bab2d6436f4dbb92a22e544a9483b9ab636ec4b385bd1ba626144ac89730962117441d4ce588722cd6443882490772cd441d8ce49b7736ec47b4dd38ac618cc39387290b120fe46e8c0e309f1373e6bf87369b9b296c39b4523813a37242914dcb8f3a22fa6e4c5bd0db229726e3c34b1b593716119829906f5370e15e86fa9b77356c6ce8dba9b8322e445b88bf0fee20043ce87cd84f60b6c669837d017e03a405080450f7a1f326dfc8b70e6d36ee12e8839116e1cdc6dcc65717a715842de8cae8a4702746ce852312e2242c4c688f304ba2f4a291cd9d0a46243446e8901121223fc6768dbb11f635a41a58db90dc536ee5d18905151e241c2d9865917dd2f4e150883588c6362a291c25d1b3a148c47488f108c620e444a8d650dc5148e12e8d9d1072225448f82a10dc61b8467384630b5625b41db863d0ac2162204ec09d12310b5e1158696813b148c165809d0866356c6ce883505ae25944b8890b131a23cc4c884631a9a055c5428bd285af356c6ce8dbb121a237448488ff19da16c436f8895112620dc41c8a670e760b5c2484dbb9ab636746dd4dbd86a60d444eb4dbb84ba221c4498dbb131e353447a4dbb91be) (q (ReplayFast.packedGroup 6 0x298e12e8a62801f003c46f4c61915e213429b4c3f86960d441a9801d0f261f54411811f0a761a3c20a48618a1209741828bc1193e1c5c26488610e6e22e43fb89bb0f7627540f287e090c3181c64f86570f4a23b44dd89d50c46189c47788eb0ac617fc4448c3e80ef0d441a98463060a1b8c44a8a89156e2f0464f8717181213240f289d6801f38fc165809d1a2601dc0078913053e369462247e1808a09fa007c09d0596344c71f807705420d441a9825d060a255428487e110c222ac45688a5115e215c3fb888114ce213439b8e57095e137c271800f003200343c98823031e15b40ab827f018a14e420a8d0d18c1063e4aa89791cd20edc01d827f02a237cc4c08659130e174458d400f895e0a844aa835106a6003c0c74e5788b610ac4ce897902ae09fc01d8450831f137c271801903aa275a007c3e3001e0a844aa829f0a121fdc1a5835106a60d1412e84e30032007473287d504fe047c0ab853907ce0a844a2829712f239a401d827f031e062c72b85390d3204444c3824d075d395e2078d49130e19342e88e2f849a1ae2430c45b12aa10ac1a88353060a2f0464f8717095e132472d47e1813a0b2c6898e3f00ee0a844aa829f11ae14241a58945052e0d441a983450e22064c42b8e41115e213471784af0992132c43084790fc2055c2bc4e418596344c1a88353060a2f0464f8717095e1324430c29f0542235c4aa847910c135e60a9827e90c339043f0c2a112aa10ac4ce8978832714241a88353090e09741828803115630dc4dd8bc10e2e35e42648e5680ef16d403b8e59060a09743fb827b0076116c489842b08a60edc67f4077890e396472f830504ba1fdc13d803d19aa20ec3f086dd06a20d4c73088ad114a22bc43587ff109a398c4eb834b06a20d4c26485370a6a1edc03b8d490fbe1fc443081929cc70d441a9825d060a1cd44dd89d51c12185c2f34e6184ba1fdc01e883b06a20d4c5e084c913ad397e3fb830504ba09ec72f88af109a39841a88353060a1fdc12e8e6504f5397e18287f704ba09ec41d8bc1193e13243d48e629cb322ac72c45b5860a097472f88ab0fee09ec01d8cd5115e21344528a670ffe2aac3f085b508c639a2735c3b70b2139a622d895512f210ac733c3b708a5399600e8e638f7e01122dac30504ba09ec2da8e618996031428485368b6b1b8c1828cd504ba09ec41d84870b6a132472a45b586960d441a9825d060a00743db89bb0faa1f7c3f888611c12142429b8b95023e01dc0c9c2390b6a064a72fcbc1193e132472c87f71ca939761a88353137539561a883531ca939665e084c9060a1c5c64f84871cb1396e4ce8e4112f13966401835106a609746bc89bb1caf2754703c1db1c0d395641d89d682fb05f40c84e5390761ea43e780a09ca33794727ca150dc53936078845897870974182865d0cbe08244b6896b05b2159c2e18803100e1fdc4588c0919aa1c5c0a88bc312d1392612e8305003a1ebc3e78e4917821c5c26684cf0f46298e41d81db14c61fca724c25d115622943fb87ff1c920b6a725c4c517822bbe57788a49c93384c0504e47898a2cdc5e04e3f859602746898e3f122d39165e08e438f6a22aa720c62713ad38fe2628bc11c7b39044524e3b898a2f044558e399052309a6b7cd6f135538de0db82de9c5f14dc08883ab075e1ebc0f987d1068202f408f4e2b898a2f0445588291ad610da6f6c4690dc5027604e88f69bb71384393872b085637b461e4dcf9a9214d26c4c6d90b5135464828659120d348639587290c9227c240dc5610b1509de2348dce813b0274165825d04ee25cc4b888e90e12206c4a6842b09c237bc3958c3d12de0bdc28182a11aa237ec45c481b92e623a412e84871b1224f417c8299103630cc450827b12d200fc46786d91c2930ce14c82f906961c2412e87f3156e1ffc533881505b60b6439c873b06fa03d410480bf1545206e47489731b1224f414c82f9069625bc7158b65103622e445f8aab0f3a376a40dc8e912e6362449e896f0e120d2c14c82f90ffa25a421982cb0e721cec4c989ab1036227c31e879d1865206e17c86e31a42227c077881a9c5710cc53c889f13553626384825d162e25a40ab8b19162625b430385af1b1136666cc88929c5325b432c896a9b331c24443427784ee24826b9c4c31bb934ee2b1858a9817051c0e54a8586a63662445c5bd0db21bd213bca8504ba027413b87090e1a23d44c28c0b11b60a7c01f8d3b0ff62adc53a88151bba12bc3d6872b0e4e252417b862d1ae6222a69dc27b04fa0bdc0ab8a5f12f9302e3848c0b1c4e263a605c7090e1a261447a82a108d21b8c44a8ab71a7625244508b6512fa054431985630b161c9c2d58c0a9a771c2447a82a108d21b8c44a8ab5162e25f469d8bae84ef09dc4914e1d85f2387270ac4831c5d20b641684389b13221c4298572940b028416d427784ee28146c488f11ad22c5c475846904ba2c644778df58b5a37526c4ca0504ee0a8414c894504ba14246bf8d890e6d371e22c8839106136267168b191626261c4e28d718cb226026b5c4331325281613b8dc71bea35c45024a9788d231e408f8d6a940b10cc6c4835306a2264c70a8d930a121cdc12e87b30f862a5c12e827d1c5200fc0338a05184d0836102820d032138a6257883b1812130c17b89bb0e5a197c32e89810c5a) (ReplayFast.packedGroup 6 0x1e1c1b8807705420a8c43088e5098a11a45e088a5115e299c4268509187d218603b800f02261c443c1878706e210cc15082a3060a1c2412e8bcd117222dc3fb8aab151220045e08c9f0e2e132443081db05b21e9c3de87db1cb12186219870906a60d444304bcd854214241518687179a2f04457884d08c630fe384873b06a20d4c29a85370f5e1f4440f811f001a10525e6c7090e760d441a9873708661324265846310c222ac4578aab109a30fc36f407780ee2f3445c407782261c2403b8ac28f632a2c5e045b58e121ec471585b48f7f10cc38485b51be610cc38485b50f7d363e444858a8227353408944118a6e14d4075811f0822363a6a6c7091b2520d61a582f919a51f3638482990f99044e089883512e225bc7468d5b12e223a4384825d1b22138421582a108b6267c6dd8d4c9d1f15ac3664e8d92de23a4150870904ba003c39d834b127a1ddc4b685b316b21b8241ac835123d054e0a987e0995b16ec6564e8b820e00e2744ce81095520d641a88de9d0f041c2554e8598f2047a741c53b07ca14da41ac2a10e12097441a4e8181a600a402d4e7f900220526e7c9110eee24726ddc50304ba0b2c44a8ab71ab610ac270844d08a22cbc252803b01a600a405b83ed04f6008417b83df150b2714397430384ba0c0a089c113150a25ba6b9c8951ad71c246b64a8591d2253438487fb84ba117c6c84113801e044c28488df0e121cec1a5835106a612bc542829f0ff6255c4aa893908de2d2c7288777112a254c6dd8ab5156e16cc5b389bb13aa0f8c1f48a77192e37fc4a74c978c661cba3fdc29f0e121cec1a8835308d600fc4dd84c310761fec54bca7508752a16384873b06960d441a9825d150a255c4aa893905421ddc4a985b319c6007444a889d0faa2adc42689931bca2a5c181c303192d2a5e08f8d490a752a16384873b04ba35ac5428dc694e70fa44ea42778fce06da089c00f0a12247c46f891308d22a5c384873b06960d441a9829f0226255c4aa893908de2d2c7288777112a22744a98ab7109a2d9c6e741138e121cec1a5835106a6097413b898d128a1ddc72e811302a629ca089c46b00e2044c42588291ae539f6319858e96cf09741818b669cf7097470e427788d62d2c72882769cf30b7c73bc1af0bfd2a5e384873b06960d441a98e511cee376444e884d152d39de15086e3142a384a728c2a11ca1076e183871703b60b6216bc65d05ad003e00788f69ceb1cec1a883530e321c5429a830707ce275a739c073087138e671c88b89cb72a1422c4277912a29b413b409d898a10da007c09d001e396c69e8bc1114a0b2c6898967103a356c2454c91898a3242722cd551c8939c629b807308b1396e72d89169cdf356c6d64e6392b6097418282cb1a2625bc3fe89691cc639cc5e08e710fe61ffc7374e73914a299c6ad873a9ce30c1412e827b007630240a882cb10ea2f0430384af1ce21b8c671845b0b561144363858a9ce3225444988011cdf299c16d84890e75398e12e894d097639124d5c95b060a0b2c4b787fd12d226ac7318a791162227c43a8ce30c0e16ac736c5611591398e182896f0ffa25a44ad89ab1812054473188ab1556338c2d58e69876e2c6a731c83b12b60d441a982cb10ea2f041f484c113ad26ae4a684bb178222ac55589aa9cb7003c165809d1a26396a730c4b51229396e72d89149afb14dc3d780c51af9396e25a8bc11cb6229272fc0dd012d2f365558bcc9c8f12d42838bc115ea1cea3d8ce471296255425a87b11781391e2628e47178211a445289631cb72074283848a801f003c4914e3f88ee365a03dc0f701da01ea703c0f31ca537ee1db8454801f003c48b4bc384ba0c146fd896f14c622ac45287f70ffe299c13d82db0e721cec0608bc301ea2a8a531c25d060a2f0438b83e914c6210406180cd05b609ec3fb88029bf7253412e830515de37ec45287ff14ce0b6c07a873a9bf709741828bc10e2e12bc1f48a631bf6210440180c305b5210626887a910812bbe4a6825d060a1ff44b48aef11561fdc555827b0dc600ec22d8e6695df253418287fd12d209745e08717095e37ec4018aef019a09ec53c889f0dc6116c4ce4aef87d2097418284d1107e210c3e48e070021003e71f809d001e2bbc46f4e598546396423186de9cb3076c022827f0ade05726cac01b036d2bbe12e83050596344c4898aef052e0a8414f85090e7622e445b87f71066200416d82d91512121c12e83050596344c5e08c9f0e2e12bc26481db1c9a365422d8e0b8f521f3c7054e4d8856121c3d387a90f7a1f3c705845b133a25e40ab87e095df244c215848715de37cc12e830517821c5c25784c914c6142439d88b9116e22f43fb8801109a09ec16d82d90076114422d89d50f56394c41087eb003603a40db860b1c9937ce12e83051be533562378b4a8f7f2bbc243825d060a2f0438b84c914c6142439d88b9116e22f43fb8801109a09ec66a82db05b227543d187a90076394c41087e50f7e006c0748045036e182c726846f1cd1393620a853a9c1739340504df3993e22ac45287f70ffe382a6e0cc9f136e00f26d2c50b04ba0c146d288a50ffe299c16d82d91b821ce26d2c50b04ba0c145e087170992298c4ea87ab137621bc6d28739117222dc3fb88011ca60b6a6d2c25d060a197c104865d05b218a440187f719a9)))) (q (q (ReplayFast.packedGroup 6 0x399440b881510261fdc4008a6704f620ec16d8e9f0e7203044dd86591c1130ce12e894305f23ab4240847311aa254c6dd850d18653ab63b8850305963a44755c4db0ab21c9c39580db1d5307ec19e486590ca2482712c42b09ae1142432c91d0efe1c2471288649d4716bc3ee486592323a6c2d7891b0cb218243ee886510a538963bf850d0ada389448a4e918a1a25826ccc1d7001e36646cb89891c06251a6cbc47d1b2d39ce278872a9b2f1dc46cb4e03853239ca6ccc1d717931f5c00747dd82ae2f223ebc77f0dc711f46cb41d78e12003c2968d9911e623c44778e9111c635a41a581d70e763a7c39c86570cb223b43718d8f11d51b8e17c825d1366225455b880116ca0b6416d815901ea380a0ebc2f904ba22e445b88bf0fee2aac400879d16ca09ec4d986e305b20b6c1be81d7018203a403c815d02421f5c3ee4e919b3223cc007877911de23c47518e909d4f207c2094ea391e61c2412e82cb0a1a239c58b8ddb11d623942d6845f1ba93a464778e91001d3a6e6cd84f11d353a4e5b58acd17293a463bc870904ba3a4c472845f1d4623ac74888ed172a22e441488331556116454e8b4b00c60a5c460813308fe0244752c03b08753a8e3848df49d271de45d18e9311d939c67388e649d4322043484e9f8e120d4474ec65d0e712a563238a949d37366c6fb8e99866a30b274bc4eb0e55366648e8d99123d3a56209801110453a4e41c88b71729366612e82a11b32395a748ca5f066e213a746c03f08c210ea743c3b7133a15842df8b1b1ba61b0c09f85a09cf7117c4a94e6d89d60edc73684570c8e192402a80189ce71c241a58e651b961cea738c817102a204c3fb880100ef299c41d82db00ee0b62732c2f91b19398e6ec850d08be258472c89529cb711c472cc4d70856267272bc5b30dc139362df859e9b231b646c84e4b9c8239143d184c90c421c52722c4cb06121c62720c3071c57188c38b4e0f906620a473984589c0f131461348a3905220cc4268e7108711f0e36c88a2854b0a9408e83808f67396c39d40678f661f0c03384589b1f159c31985bf1b1e17fa007c00f11ed37ce0aa85729baf3a0422a4dc58b7e39b26e0c5af0c361c5c4558da590ae37fa6cacc6117812c2623b85d5076e2c242c6400f801e248a6bec45d12b11e863d087a69adf097463cc70d110d2b7608d80cd0a6d26ae0ab8854900b101c1ef47eb8856138422847e198f204823e6c7f704f5063e12e83051b7613342678dbd031e10d472d42778906223a0edc7ab0fd60c1412e8804801f003c48b40778e7203d410489bb0cb209da007c8df135601dc384800f0f9a35bc0ed877d1c961c24723893905322b720edcd7d0a120c14384825d0e7622e445b87f7151220045e08c9f0e2e076c26484c50c0e1e9c4a987bd0c16186c4a8894f0ac636540a887e09b2b17542c54d7d8e12391c6be8d950e7526de4db8bc09b2b0a7c384825d1b82391c6d24d7d853e09746e08305117222dc3fb8a89100236ec41d8bc10e2e0b6c16c89530992182c3d58e530fd636526b7c30504ba0d4c1a8834b1ade24e42628bc1115622bc41487f7109a36ec22e84390a1235f26ddc29f167535be3be8d6e9b6f26dc13d4d6f9ade2bbe57788aa9adf0c143848bc1193e1c5c26484c51ade254a402ce071c6d1f364d588050a121f326c9c42b1ab51f362198709188a391c39d87cd122136462e186f8900b14244024d79845e188c3494d4d8b562182402c9ab100a353445b8a891cc22f026a6cd4d0e121cec4d5880504ba390c38482cb1782327c43a84c91adf188c6de4d4d801e01dc3be891c987f2f045da8534978712d45e0480580ee20145e14bcd8cba06dc3d587ea978738c445448618db21be2402c70904ba35fc2438077001e1df44d587090e76119448e8b95100a1fdc5e14805853e20ec182825d06a20d4c3848dc11cba35244308e090992375c4024bc386a20d4c384825d053e370418288ab17821c5c3d784c90c461e8a5b3c29b1cf526ae03b800f12421dcc6a689aa9147120c4514aef8e12383a4d5c709188a2b0a454c6d91151218614f8b67107627523dfc34b0b6b0be46e2453986961cea0c9c3b7079d063e12e83011af1047e23b899c82273a1c2524077822601dc08f89551c5625ba08fc07702261c2412e8e4500ee23c408985b512de0a7c2848433060a1c2412e811f117222dc3fb8833151220045e08c9f095e13240c781db1c9a0b6a0c7c077022623c42da811f116e2a244b784331c81054e3de8044823f01dc4788113001e1c443c385b512de0a7c28484330f061a1c1b883050e12097439d873706a60d440a98bc1115622bc3fb884d023e395c26f84e30032063c0ab827f0f5e399440f800d018a105429c411f8e121cec1a8835304ba35f429b827f0f5e05440ab87d112f2047c05e8db682a701dc478811312de1424384873b060a097425784c90996054c22d819311561fdc72b4193885626744bc87090e2e189c6de415380ee044c47885b5053e25bc26584c90e12142439d835106a610cc182825d032626ec3fb87bb02a627522dac96f11e21c243df85b512aa13145e088a514ce142439d47bf92de23c4384825d0f7e391203bc1130e1201dc47482a1135621846b749ab9356398a430c43305421c24243842b17860d4c5774077801e044c38887830d0e) (q (ReplayFast.packedGroup 6 0x25c04980fd0271396631685fc95ab117408e8b4d15aa14da72bc6830ea5395601183669ca70d743b387549ca3178437c4e49880e12aa71ec10506cd38de2848d5e9c3f0aac54e4e138c4e0c4438e4e0b8c6e18d400c4e0980ae0a3a702c0150026194a701c2f7052537a619c833b00312bee39487270b16038c57d4de786560cb461780191bc30fec3934ddf9bde1384395872706560cb41fd80189bb3109c1e84dc1884e157a6ddc0d705e536c617781ed05e936b6348887f0dc1366607d85569ae72ef4179821b194135360b7858a8d2f08cc2d9869699d716bc30d8233116e22ec544888119d61a62672c5af0cb215c443ecc49156a21f23eecce50fb9045e1898117070533ae30d8ce38e2e1c54189831107ca3a52619c10102692f362b38de895ff0c54313871695df0c1425d882c94f30abc5704a638d021d62525c569000528166a28a4a90df160c2c283fe907b12bc21c48038b621b823fec2a10ff91fee33285a08fcf171435747e589da13a400c47cf88fa1eee3bd8bea8f670ee45eb44898a1a25721a8c24d07590c0e12686b484ff1dd439541d7807a237a0dbc46d007e2d2c0c7ca1504f5062e22f8458813716b4475407788be1b7a022c1590ae500f60eb800f007a026c48e804508fa1c2471e807705320a5c14f818b0e1209745e08e41099a133c4ea8513137635fc74f418b860a1c246e088c512261b640db8ddf0df101de182870904ba01dc0c5827f0fe6063a13fcbc109761eca0c7c18b1782133c26684bb0fc9062e182870904ba14b40c78077915622943fb87ff00ed011623e891d008a2bbc3dd4045923a026c022829f052e1cd4281830504ba23144898d4d060622ac45687f71102143448a8e2509ae00ec13f818b0d2e103c622877f0aa90c0e2818bc1095e31143bf8b3a808b026c48e830504ba244c02288ab0fee09ec01d8e2505bf143448a41b78efe20f20c7c7090a1a298a04dc47d0e1236c448e81b70136380c0c781db8c3622ac42b8e1e836f1c2418287170c36026c701818f8db20a7c14b8de10df21dfc6ef409b86a20d4c182870904ba011445588a50fee1ffc40e8a6704f620ec5ca89bb0fce06dc16f80c113aa366470440458e120c1438b860b0c422f047208dbd06a20d4c384825d0606030c3f987ff1c0900f60eb800f007a01140ed818f0a1a2bfc0ed809b0f9e22943d984888f9f076c3fd809b860a09743e788ab0fee11c44aa8dbb01351f3e3dd848988e225520c7c18f0a1a01140ed87090a2638f44b183050e1209745e087171c82188430d89790912133c3d489d50f9e26ec74f88b7100228123fdc3050e1214b45e0871714c6188426787b30fe61f9628983050e1209747248e531bce3a7a3d9c3050e1209743ff8a6705b63a7c07a8e48831f01140ed8aef031d179630d8690831f0c143848bc10e2e390430d85e5031e25e22f2c43512c5063e0c784899cb225520edc3050e1209741508e57112a224c5448ab71002299c5e087171c823a7c18186210c16076c16c8bcd0e71076e181825d060a1c243d181db0fca122471b4045860a1c2412e898705421ff4022845b1bb2394444a889315122adc4008a6717821c5c18183e90f5621bc31487b305b2179439c47b3912a2a245e08709060a1c5c1f48ab705420c0c6de4045930e0a8418287fd12ee011453c889f1cc5011638480450ff6254a022c2a104ba0c1413d803b1c4a3a4201ec1d70e120974007803d08b6200c6d687b3008a2bfe14f809b88fe235a022c04508e2026a3d9c7090542395c022889314ce1ecc39d4803860a1c244c382a11bb2394444a889315122adc5338bc10e2e1cec18183e91b791ece41d83050e12395c44a8a8917821c5c18186211b7900f600781d7007a1eca3ddc709178239040c7c4cf099a36f201ec18f007910d625f84c11b79063e150891e807b0c14384825d008a09ec41d803d01361cec45c88b710662aac54488011cae2f0416d8955099e133421a84bb1c15026e04d87091ae6395c4aa84bb0f3e2f0204dc35110760c14384809b117222dc5558a891002395c5e0871712aa133c266860b03b5026e3848b9506a20d4c41d825d060a397404d8831112a395c4aa8e13031e38245e087b1900e22c204dc25d060a2a244008bc106063822022c3050e12097416587f314f21ffc53388b1113e1cec39b8b9517821c5c7208e570cae2604303862119d6158c6de80c31cf100f6182870904ba09ec01d8e251b5a0974182827b00760b2c01e88b9116e2aac5448e57178233ac2578afe807b0d4441d825d060a09ec2198709172a00f43d88e5d0f761f9c0db804505be1ed44014045813601123d8c83b04ba0c144b18c331cae0c0c3d8403d8e122e5441d825d060a00f46198ce3114a20746de8d99897e122a671c25d007a2f0425f8e5498670d441a9870912c6395c72e8895100238223d9c987060a1c2412e8c3312a6117c6ec889511262adc4178a671b761eca619c2a1060a1ff44bb8c330e121fcc53c8a6711621cdc5e08657095e3a1a619c2a1060a1ff44bb825d14a209ec0a8803b076e115c22984af0d8e2f042c688ab0b562aac67141d783ae237a59dc1330ab1219614d8b3a83af075c384825d001e36644328c331312251c1a582f9053239c2619c47d18661dc428182cb1d561c2412e85130a1a24ec1a582f90532) (ReplayFast.packedGroup 6 0x387e2338e1e9a57102c695501b8e06406a664c6d519913c3636a8f0c83171b4c0c54d318ad234c27c8c56b1f21302e10c8c0a9e8305047a04f319e6222aa817c681157a1692797c6771e5d40b6191872a984b00040b48c24a057099436650298a0e12d429a5027827e1692812c00100b5408e5558a9c9d93131460386d11d91228e45588a3115d40865ed86cca03f1c0c1828db6a03b015c1598290a0370c1438b501983c6077c0c850178292061a430c5bd10c140563be8dc2a02700cc037501188c63bfa807c14102e92026194872e8637202418d500d88f21142805c1c90bfd402602b82929b4b055c6d288ab0ae626f450386bb11361b82803c00100bd4016159847900ae32da801c37d0706080c11b500186ba1d4a7fdc0011ff53ffe3b08ace9ffb12141e54ffb827e30923c9cab50ae5198e3c98662960b16b43048b0495c71b6c3368ae29ff313146034ff7976a301a7fac47b1b213fce0f081e707053fc61f483e70a79314e22e8c529fdf18445b685731fdb0bdc0a8828c9fd704fc0ba4fe9854e200a7f3c61f0f453f960f18572998f19646638c489fc706b40d5813f02ed3f8631687269fbf03241be4fdd898212fc4ea4fdb8e763f6607b84588d131b4437e882514da20a4533889511561cdc36f8689180d3f5e1898fd5899e1c627afc22d1ebd3f4e1b6814705e93f461888623114d3f3e01f828080cb01942898458941b10bc5064fcd82d20a4a5ecc61b0b5a2f627e5c70305fe1c5a7e4c05d05252a86384834b15413f1e11983829f733ee42b84fc58fa204827e1c5b317313f062d686091f7f1b4c5824fbd83c20dea7ddc75f0e553ee6303868d0e5e0bdc1bd4fb7816a0bca7dac6110ae5329655b8a89062e0a046188ca49d271b447494fb3861e09ea7d8c82108293eae30d8fab0ae10186241847700c13ebe2628bce9f5b02d42554fab940e22b438a4fa986da0bb27d3cd7f19913e9663781869f4700cc01886cc9f43025c04a802700dd3e7e30386b28b4f1b042d34f9d80ae11427cdc181034d3e6617f890e9f2f093c3584f6d8b823db27cac32904be0bb278dc6db1e353e4e30485e69cff39fc16c4f918392180a43cc291051a037c43c4f8f84be0a347c6c325064e00627c5c2610aca0a44146858b0b1a037c1fd887983f600623c9c79310f134fe2d68d3e9d3b080c74e43098e2a1c6431083090f453e2636282ef05ea038c0f680189f0f0ad415b800a969b11845a64ce78466339c43f86929f0b0ff407180189b53097c70444919f0613c46168ab301e70cac39440c38922122c07980c31b513e0e3958727065a2aca7c0c9c506761caa7bfc4550b0e0a4a7bec8570aed3dee21384710aa93de60c185a09eef1b646da480b860a0c541aa880b0f453dd61b087549ee71d84341835f0ea521b63b38a92900f16cc53788de85bb1ddc12786b8836318540d885ed05ba201c4364f718e7203b410289ba9edf09840014f6d8b8e19527b5c4270f02157a438c5c5179918a600888710c513da678989b29ecf014402c80b89c9310ac7248b2e9ecb046c26385369ec7037c02d4f61852200b46124f5f8462275a78ac1591e293d762b38f5b8cee167a7acc03f087629b45a84f5781c6035c1784ea19d42226a7aac7070a1a1cda7a9c47900b53d462e685a49e9f27346924f4d8da637527a5c479011d3d261f683dc9e8f07cc12a4f4581aa02da5b9c4eb16e53d0e19c8c2e9e8307ac0e54f3f88d210e279ec1eb05253cee5ac89b29e730ccc06e872a9e6f1914394413781ba04da79ac0d701713cce45c8f3190ae15c2797c5670db616a2796c28f05260ad40ba4f2b8a260d3c39f4f298a1214d2793c75f0e4d3c96187871c9d371de474d4f238bb63c8623e86f28df7177437d4f1f8da622ca4dbc9b714a13c762b3867b1d213c6e33b875297c71b4c387850d17c53c663ae87529e2f31943734f1595fe0c546184f13912a2ad45b54f118a1a2e52787c69d0ab526ae2d886e713562252287c0650a1e1162786c50d08b13c2e20f86ae9e1313146ee4f07845a3522782c6770eb13c0e1a789d699931c1c6644f018eba1d5277fc50508b13bf63b986f498a71b546294efb8b62349277cc40b0bf903be33e851f0eb103b607680ef0e753bde5558ef588be2a72779c7030e2d3bc637f87189cfb158c73e4eef8f7a010c21d4eed86520a4a775c4bb0e021c62185c4bb087109e6185827903bb07741bd4ee98b8e1682773c22306d93b960e3836305e93b8e187837a9c230c347084ee1953a2a9c1be4edf8cb22fd276ec77d0bb61bea6dbcdb70e2d3b6e0c385a09db3061c2d44ed78cae16a2715c6251bfd2a5e18a8e2a8d7f2a5c35f4ed589c23b4e21584549da3141c383873b091a0d1404c82ee90131ea44044ecf899a1c52766c2911d970e141494ec9951637b2763c38f0ab10c663d488090631392e3818e4a8fbb16bc3ee4aef807e2bba762c32305d93b0e18e82ec9c370d2470d4ec18e120d4c64c41b7854606da75fc45f08713af63af87509d770f9421b4eb99d6e0df406480c508713ade06780cb08713ad628285349d67090c1124eb18a2e1d52757c7790e553ab618288a69d57056418582789d23071c2ff4bdd8e122f72743c70b107139e637e8b3c9ce304cc1d74e658b62055c5c4cb890dc1398e2d28671030d3976119819081fb))) (q (q (ReplayFast.packedGroup 6 0x39ce0b782ad0529213e3bc8e73109d45862368436a2bf093c2e381aa9e6f0ce479b4eed84be3bb28aec42b1c923364255515ba2260a4a727c6d308aa113401d845b1c9e09ea8acc4e1085634843938633152a035406f8e490956336422a515780322934539515582c24142586c4271619454e23388c4a2a311c48a14807900e23da8a7c6c9052145362b0859f0b5217040c3480f82d60a521abc80f06ad452e2b085c10b4136361538d8ca293087c0c3514796620f32882c75d220945162b08e4ca28715842df908e90fb3a8c304887ca28323a42d9896c8f630c1480d87b105b544fe3e4809ea27b2984395833715293c6633a8f18a277150c29f844ca273173489b4ebd8a363af289bc68109f53ba63368ee8a26b0c3c1be513393a61692898c40b021a44be1118024a25b19ec33c8024a25719bc3388024a2531adc35781f504a11f6e3ed87a6a24f19b43b58756a24b036c09a512385fa3522553c46f0b662a9c87c51219512299288fc0e100b9447600c83b90899446e0f88252a23311d43f2845094571a04515486f85220a3c45a886f14992a9e55386e6a113146484451178cd6445612286b2a227098c7b751118426094a887c3fd0ee6443c1d683a901ba0af400c81ef05e20bb462b80fb04ce136c05c510f87fa07d400c80d71eae0bbc108826504a618b40e64f718cbe1eba5a5c3610ea529ce029828e86eb0ca4404828f00a62aca1b9c4630a121bf42628a730e320dcc77a8893113a299c426837515850dce284837306f22afc5614a73898a1bf428488ab114a22bc5558a67109a3bd456183770a6d27762368b4a8d5b008c010801901720f6c35682570c9607f2356c6ad0d4e07f20f0c4a7094a02b44ee40c9861e1bf440b88ab11723b8c1be8ce1167a07847b880c914e53b86154811d1dc144363638605111a302a885c32b194d3eee2758fbaa2132314883c2a9122130ce2af8c330aa924a6386870b125144165968ae51e85440e23b85db18513d0e3948f430e4d440619986c5051a1ca456781f907fa193a87fc6d90b923bf287ec1630b1943ee3b98ba2a1f308cc15250f782c20a327eec72b15ca1c9a368c1690b1d10d6368889511262a245338e9f1fba0d4c720870f086a1ebc1844fdd9126299c74f889515123904387873b0a221ebc4dd8fdd061143d60e28024a1e713ac79350f18d96059419c8292a1df1b0c72b4d35a1de0ce419d8d34a1df1b2c14990eb08822a5439750ed85e6041405c50eb8d96016414950e986420c7c00c50e793da1cba872c72b0e4e0cb454a4d358d8e006454a8d34a1c70cac61750e18eba3e0a5d8c28d17620a4a248c7750921437e36186c70d0216a2531c6c30a36298a7dec1e71f7907760f181dca1bb02e400c8105065606f4176509585d6425286dc29705223592532c48719ee2992806c04b201943664bd85b111e5435e4b784b112c543560f383189e6b0bcc17681051e69434e5ac8ef4a1a3171433784faa19f138c26f8018a19b1b2c2168291219705840014a0580ae2812864c1f702ed431e6f48729218b07e414950c38a420092860cc2f0ca142fe0b78d4d0b1a0fec43c50bd8d821b0c84750bb9992119c65e4a059c120a4450281f701c60cfa85cc1fb03f20a5285bc053055e342285ac4c5168142ce2628b42a16317241e683c90906002a857c9c50bfd42b6196832b05c600644f883d909513c3e34d8f0ea157035c81d4cab821a32aa854c221030d429e00083bb002e05da852c6d318cd428e2388450a143137c255509fa13e26443808966a13f1bf43838964a13b262437e898a971316b45c4509b8c0617f410e81caa12f17f484b8600a1331b043a685fca12f15ac84ac21b0395424e7c0891509ca139c6f48df69f033e0439350918ee61eb2847c3b7133a16242c68cfd07fa42360fc8018a1171b647284bfd8dae2ff237dc2bb0efa1bea745c6c90d8e042c745508987b2006426e80a7094d421e36c85cb0b4142160b18d32a1071a0c3ac503b820640ea840c345199141fe2dd85a0a0fb12ec603507b8b7e168283ccabd0b5141de05682f2a0eb07042ff4e378bbe38da839c0091f4141c60868105094d41be5338cc8a0db1e047cb506b8962309a834cf691209419e099855ca0cb002424250638bbe1ae21e5c009079541861b0835f0049417e12683b08dcb2bf4372505d821200e27fbc6b70d62103c3038ff70a69416e15f8cb6a0b301a4001505783d2094282ace0f0a6d414e5ee8af51f9541460c081a8a09f20e445b8740a09b1bfc5dc8b429d6704fc7598178a0973f2c57a8538a0930fbc1ef4eb588ba3ad2823ce430e294116496815711c133fe67f88dea08704241b35041895a129406b80b6a07f004c280503d9262186c496503b805e02da648cc91129a12ec4ad503988020fac214503781be0d0a81ac3cf07a20fcc1dd5033801206b271bc0090355202e187880a807b062401e4ce58c12339255dc3711c6d075e39881d68b4f11bc55d40458c2a01122d1c0d3003113ee2d385a289ef13dc00a84fa90170c5c405403d8e6200f2756c7031d5938de36a8e369c1f118470741d784d6075a723c7031c8d06c638681b095df09745774e65854239926afc2cb1abd311e3848c4695770aa455d50318da21cda032c6d500c914e638485389c8b1c0c72247b38c7e1eca720c7031c81) (ReplayFast.packedGroup 6 0x12ac25285c5239247342e4801f0786140c01183bf188614a41c7801f0b9a45fc68291cb1d96087c11183450b5621bc2d486c5116a248c39d88b9116e215c5558a892312466c484438f87220e3a765c029232121be1df8b31068a16ac36483bb0006005c0148175230a3b2c4375185a30a1cec45c8857155615c48c48978a39b2cc44f984a506d2472628b85c92391472e69389350e1a260a8e4c5ab132645ac8e386df112a2ad454491c51a0a15c44a78969098a349c38a51c793260e4e1c9898c871f0e3c2af51c592f6260c5ae8988a37b341438b51b9803e008c29451a1926a242c4a388a111e5339603b895085d7005400b833e85c70bac67291c3004a46848da91b905c546d62b2858523690b8e8d08ce50856099468782e2959b24fc187890285c746841758ce5238600941b1915d05c61cbc356842b19b2129428180ad04ca086c11183450b5615a48da8151076617142e68d310032248c3679179237a1cec56688b915564622566c979131e260439d8acd1f6946861758ce52386468401251c3821a041459751c1846624fa8dfc60b203546de68291b712f546f64c6897b13063a4c4c451bb8e2e24b41828902a34346848dcc56b2359468600f8ce5085600048d0915c99cb16fc67251b584ca087c8d5c1c3029d33968d582eb068a0eec59880171f2246d40869131004a2af41ac836319c946de4c186091311469e88486e099cb070c28182650b5617142e48d310ad217348bd86cf029e05e40a888090d5a469c39d88b9155601dc4c3897911e226046728944a34f25f48d3898ea36b12a425280b30d8600948d4c2231a611ab635691a8a35716fc8d551b39aca1b9a8d8cd130e1224d28d7c933124e06dc46351ad8446086c2ff51ab85d60eec59891a3002a000401280b7044612ac3618d30a353461c4c851a78da6140c2bb8c6710a6299c39d91a588be25628d1c10d020a12a28c8c0d3016d0bae8c8842b05d600840008e49234302dc069919f878611428cec97b233a262256fc25d15bd46765b58982a337341480d88e11bfe24b28ccc6db0b52052436651979262250c483896d16ce23528cac953120e2d1c46a519394ee1cba8c8c5bf2321462e8c5894ea3230bac0118021166200041dd8015016e0dbc8c7c51f095146266b286e0a30f1bf438289829c130abc7045185931e23d44c2899112fa24343088e64a16b263c4c88959216a25ca175c5c505d54606369815718cd45de3698e64a2d30ad487b509d856a0a326bec9910a1225c268bc98b0a1225b2687c56914812c166e590f885d7172417548b3959a2dda3a2cd7d12e51ab637e86ff13090e4e1c9898685d716fc175452f92e6381c4ac4393930225548b9896e85d71d145828e491a1e128420083c305d615542ab83970d590bae3a28b050856392417582e31a1e0f54056801907860f1420483db0e5e09942e69179072626244c6898312f6242c47986d30c1239921c9c569068a16ac682909d1a2e33bc6b886fd0726054409f85a90d9e460437e852f0a1225ba297cd65132e45dc29788b28727008c01081fd04ae0e341c98fa09a2f341484e8569068a16ac68b91850b52053c367815122d2463a8c2c5690b3542764c588ef12ee261c48386d51cc9343e5828e4905c61cbc05682eb08561d140118f91094a140c28a840b07860f141d9801922fe0d1428185ab1a0a42746828503068a16ac2e685691a2e33bc6878151027e16a43678d710dfa460639d88b910ae15d48bec99712f135c64b98463131d343e00081fd04ae0e341c98d0f0129345e2b48d7102a204fc2d486cf22d2345c2ba86fd12f22c0e581873a9ae307f41138c4322d2345c37e873b117222ec55588811a4a35c434951798ad205948c0509d931625dc84e86d51e661cea8b4c853140e299c44d8d2513023b7c4c74b058e8a2cc47c88b050a0614548b491718e5e1c9c191878aa2d345fc4c9917b068a16ac6219179086e131448b4b058e8a2cc41dd8017078645f43638f9107e609942d59171095245a417582e30cae17342cc814f02a205e458285550aae0e5c3c24b05932646144c48991131a260c4bd86d5160946164c98345230a4624429918714ce25645b1894ca313341468b918f0daa46228c3c85b14ea310c8c3518f9a2e15d48c6c50912d146164c586d5230945f67c884a50956145420582eb05c645f28c5c4c512d1460e1468293056601728bec9930a0609941a285ab0b9a15a48c1815102f204fc40485a90d9e46148be9189932646148bd9179230f10ec21b803b098a0a3c14b9176a30b25dc6338986a30715a41329181829e166e2cd86cca2ff26248bec991131a260c749897aa2f7253c4ac895112a63a4c4aa5179904a20ac5338a071a2e1bf439d517792d225ac7b4896ea2eb45d44658465129945d622e8461119d21762b890f90f3a21728b9c4c5167145c68b883d521cd45c625482e30e5d1d162df851f0e8a2b028b7c8951a4a247a8b6c4c5127945ae369891e95831b6c56047458a3e1d243a29169894a10ac1dd83f308191d163a28265166210ac50e46e98da626244a3898312f60a747b446ad87aa09940009169094e0bac17180ad0e5e1e1437485d50bc21b340a286aca2d310ac1dd85d521ce1e128b3c32d003145961f28840a0ef3e3483b4103820600bc03751638ba22b226f6c6d31bd9)) (q (ReplayFast.packedGroup 6 0x247c86d922897db1b4c5f64d05801e47622cac5c50786472c12b85ab0b2a34142579211212d3416907915d08a2148476545958db616ac58f83bb1662005400b84a5095648dc089851713fa2fcc4c991c70d0634c436683930dbe1d4c0e881750b2a22543c690db044a2ad48eb839f238a0a4c68252458a12245a921c12b1ed549062b590f50bfd48fe2b581bf0c05385e70b8018a47b35fc6ac523b803248e60278002a46f129491584aaa46b129c2d180291c2f385c00152339d960a4a918cc1511ed48be4b59219158548b68ae87eb2457041c76552298dc2248444a9227956a4882912c96f11ae11ac4aa522387860efc2aa5221923235042b8521f894a483c598521d925a0d2c49f521b926a0d2c4a35219925e0d2c4a0521782ae242a90ac4e1163d1ad612386b4a423135c58f520f894a467c8e7c02119b147260e882250b2a1b328dad1f90e322d0c6114ad785620a3a2fbcad70005095e2e482568b27086c10a81fc85c7473c171894f12aa254c2bdcb6b12a10b8e8e791ed181e4722170c1c10c05095e2e6920f076e164c2fb825705c6483c1ad83590b8a138426b84af0b56220c65d802484af17142c982e3241e433c26b842b0bee0fe4908857b0b0a46d40e08f1d0bfe095c2cb82e115d146d68da836d23ef04348fb51b58046007c8da852924272f2c001521185c617dc90790cf0b2612bc26b84e10b8a10ac2d588830382159c2ff859713b327a43664883a2fe1ab44cb45938b26170490785930b0a15ec2fb835d06c60b8c867842b242216ec2c9c2e3241e135c2fb835d09c60d9409c8363219e138422583f9095e16ac1e283bf0b2617144ec9213110600924ecc1eb03ee097c0b5828f05e60b240818f4a8b270d8c1c789d90b8a164a441c51f0cfa220a2c9c6c10b2627f460649d986ca0d741b185ab0b8a484c0e089d90bfd484e8b588f7134e265c90989810dfe2632909d1b70dd21b8437f8895139625d2908c25705c22e1a1c7c25f071d483e171920d8b7e2c7a174c91b0c162472170c2e905c207f2905ca8d1a4948263668d15240f098c0014b178ee62c5a902c00f126d480e26e8018a4032f044838bcf120947d607080e3052547ae01091f4a2df2f3c4975067949a39ca821c2230ea117de2df85f69f57249c4ac81d711f91b963728436954f0aa45534ecd8eda419a6abc46708be232a4fdc2631d991d3617f89388bef3eac17185f70926355c0868b1f09ae1d3465d85288e9b04344fd45f79f560b8c1e183c5163e112c2fb85c50b92310c26b90cf085616ac821810901fe04140478cef22de000c01c82630b9a4784007874d125945be6218e170b9a165c68a9099801e243a821d1eb06dd1d368ed90a48bef0b8c7d58b1f08960efc1e283c30b8a17dc1b0835f13b2220c01245f78b56172486784e109ae10ac25783450f1a4264111874d06ce410c07f8105011e12b42fb916f19f63454001516f99de45bc49a8971128e263448588d905f23b828b7ccef22de24ac49288c7126623e41878ee0a2df33bc38191ff0e322a248b751ff860a0bfc47d50999c2e1d4436086c5213246b424d904323f700e400151f9925a1f8c49f51f3949a0a3a7d5c2e323e6135c7d584e1095e17248e5917f0b5617144cb51f580460dba7d5c2e323e613848e584d7095e16ac7d583bf0b92147c3a7874b021a009410a86b5212f45ac4cb4faba3e610ac8fb82e3219e138426b83bf23ea47e42e491cb095e16ac1b3916b23f6265e8db8fab212e225436f89970ae2281c456871523fb118c4b85097a36e425a8fdc76b0ce60c0a8fcc02523ef00840828cd9095947d617191f309c2135c111835f0db61d442e485c50f193eae4bc898d1f56261a8f9cb1f05c547b64a78b4112f1473e42d8a0714ea226c36f843712a9425e55a8a890e2a4712665c0d7020a02da171c5bf05c50e3e7c6829285c7332c8e1838f212e47b48f482e30005425e17191d1071d332e8e7838f871e425c2bd91ad05c6332c0868d2b0049332e1c790970af646b417191f1000610bc6658024a3e30414001842f094d425e8f682e3071e425c8e1836f05c60e3c84b91c30856270c8f7cabd1e5d467e215919f094d47b61c791eb8ace46b284bcb312346355c01289f3094a102c1dd8017212d355e1118d57212d0e3e2df838ea3d300942038fad885e3eb28dfc933130226344c391bf1211479e5268bb384c62eca3d8c25d0f6147968bf918923c135466a8890c9d8f0e4476351e3926a26444c688f312161b4c01e51e19266263c0eb8908a3a72614305898a85b7097417c82da87271b4c1c9438f871e474c1718a2122b9477e1e187eaa3bb15c448c51dba08a23e28ecc92f125a24cc49589310a123a4a834c659184534166828ead120e41a4481519f9d96467a8ebc92f125a24cc7b48930a3ab0acc14751d3871e45740828ecb0856467a76cc5cb0db23b628e8ca0d00050e3e1c791cf96620b8c8e6c9f3144212aa4d3c9a7123d0e3e171838f1662468c1b78b31004a147c437c9f309490e3e1df8b3105c6008c00f89f3094a0f0c1c7886f239a14a43bc872d0712157a8e6cb3105c627cc1c784a510de0da28e4c98116ba261a8cdc98f230a285c03b5191a3221c24382892ea32324dc3868984a30b25f44c2898b16d6263a8bfc6d30daa263a437c74b0e4d0e3e59882e313e6) (ReplayFast.packedGroup 6 0x25fc4a08fc711d928d60e482f484b3073c12b825f04b228d41fc844b219e3e3462f838e946b0f0c51a4a6387720e3a51ac257039e0964215845100a2016412f83b31f1a006493e82ec84b3483412c417f804a05fc8d542598b9209622c2c4c512a10e4e05985211aad09662df81cf04ae16147d688090b8a09641c980031f2216ac4cbc6ad22fe265a36fc5690042007c05992550d0a28d417a43938b7e17140e7880904b20eec00a82570b0a3eb412f85ab1e0a264c8e391b7212e0e4c36f86c723da22547e48a79156a2f1212cc5bf0b8a0eec00b8015039e202412b85851f5a16ac8c7928114c60964001825f063a0bb47d6814114f109662e685c504b21e1491185150006097c2b48025030a070c11282f50b2e127c3664a6394c6425a940c1cf04ae16147d6927f9f22000a8f6c99312f6462c8f6518f8166146425450c385ce070c6ab918f218546ae8d58024a1df1b0c8cf859500493f2636d8b8714c61e34518875521de1a048614a638db6145c53184a92106289a53cc25f063a29e47e4458584be0fb45988f8d0b0a0bb45de838f016a168c93ec1bd000522d645a914ea4f7003c92b9259125a238447c89250cb221f293cc42b246e114293bc91d11be16d44885275885648dc8ae8cd924e7008476541cf8b92073a45ac145116949c64c484c512d949be149828d056e0172936c6cb0956044c5f94eb18dae1d94758526b9a261c62934cd130e3247fc49b88f91cf22492930c6e1054e4982933c71923fe23e459e8924a4cb47fc5e388f8a4c71c6438a8c230c1624c43f18942a4c301dc472525f88ea3e7292ec98312d602744a8525b8c161a4a92cc93103ae241a92bc92f03ae241292ac6c30225494649a892b098a249a927c937132225248e98fcaa493182c7e5521f8a3212a407d855aa423015422851c180aa446211fc23f03f93be61ed8ef8a35f1424495517ba2320b2285ac3db0a2a12926abc75923b212a2682c94d12022d1c46744619aae255423088d698cf1b6c9144bc7861e2492171c2e3124d16563658d3313e5073e2df81ce878b013452742e3860a23f20e7c5c505c648542ca842b085e1c9c39783bb077e2cc417b801507860f148bd90b5039e45fc3c5833307360e842e6805f012e48c400787dba35e23e20e7cbc7039d056e3ed815a968b2d140668b40839f0b8c90a8595085e10ac1df8b31077600541e1917b216a000c36586c30d8e17140e785ab0b9a1cbc393878b066645fc6828faa839f007c00b81cf04ae16ac2908f270eb2264c2cc814f22d60544633891ea33747044754c6798ce24628bdc59508560eec00b8015166210bc36382e3242a45ec2fe86032422426a8bdc2e30b2a10ac5989215085e0eec00a80b70952140c2e285ab243e466c8bd521f85c616542158b31242a10bc1dd8015016e12a439386c30a3e1d1c8cfc0251b3334c4001459585c648542e285950042044c66c83d90e5e29dc1e183bf0e4e467c3c585191b32129a8cfc2e3242a1654089802119b22f1e12b8f04831f063c370459585c648542ca8bc7243e467c39385431c4a48dc1ec851524a116562ca8bc6804f009c001521f978e0b8c90a8257197616548cf8f050a51466e8bf8e932335477e16488b4978f0b8c90a921f0a0617145e391c992463a4e48c891b123e3a4c48e4d05a2fe1c9c397878b23360ccc6824bc785c6485490f85c504ae147c66c84ab246e477c36d83bb004a005400b85cd1ee61a0c5f982591a6247223c9cb4711a50b8e2e282e30f261b1c215842f163e0eec1df8b31002a005c1e185fd0c06426c9088bc7216b14649244bc78cae10ac2d5867722fe264c85a891f23621b7c44a8893156a299c39b89191a2e2f1c4905211816e43d420584a88f271e4c908924f0a32129c1e183bf1b31494e2fe821d0c05493e1718793249e1454908859507860ecc928c0250ace19ec92085ff037648ec228524f8f264844252919f1661493615188c48f2717343c9524ba482000a91ac95712162d1c46c51e582be053a86dcf4b01260ae409c4f3d8e3a1c64381903c9a2b24c45e089068f270b8c2e282570b2a345422590cf0f263c168f28e168f27159c2d5879321b6000c1318cfb0b2e17fc0f68f3c9c2f1b6c7824d1585c617141e185950766095c2d58d1523ca1e4c2b384512412014402c85971c2d47962b38cbb1e3614843a38f2f0bfe08640124d1585c6129c2e283c30b2a0ecc2d58451246a00a400185970cee34543c9d17f23ca478c0078895207a24b48ed87928b2b159c65d8b1f07762cc400b8603022643d484d42e38b8a16542158b1f07760efc598801507860b8a924c4a90aae03ec05b4997a36e265a171c42f08561b0c8e585ab2492140c17185170a3214548bf802522f627cc698919b0cae1cdc45c8aab00ee247a171d1b705c549268db84a9016e03ec2ab82e2a37746dc8e586df112a2ad4544919d0ae246ea923c683030616a2914c75923b2129284bd1b71662129428b82e39326471c1c9909705c516562e68594a41f05ac1465179a03624024cbc993238e265c84bc6df112a2ad48e28d198ae2462a2cac5c50786165468c920f095e48442d591cb212d436e130917902ca436a907d20f22ba48ac22851d98812336286dc1ed052534662d58b1f07762cc400a8017094a12ac91b81131a322fcc000817522fe))))) (q (q (q (ReplayFast.packedGroup 6 0x3b2c22a40a181422aa411b4b7b96f64cda975c53525d54cde4f88b7896f7004c33386c1215e07b45bd529180264a4299ac6c5051d3ff60058ffca6670d842908756a66314848f8532f80763afa996c93d0fc624aa84ac74b212a12b2990d32100054cae8168ddaa6531384215872b0e4e0ca46f483fb07e248dc7695327938a139c4f7c9ef0e554c96740915ca64711bc236894ca64307047db531f835e291298ec47908994c6e02a8e248dc32734370531990ce3e4a65ac0ad196a41da98bc47f0566014c0978cb6a62b014c4e24843812e009c04a44d38022210c26953138392053a988c621261f1324603530d918e23243f188d89f3b11e47ce530b83c6133c18c53098e561a9c3974f0584ca3c12983c26505e538360868e0c8437086c1774b93894a2e4c254530583720bb2981c4e1165a3f843938ab3182203548ae8ed2a603000402e52ff8856113297ec09905b54bee17c829d06f54be6495825d12014bde47c853911f54bd62648625180d4b9631892e4a5e70c940b5825f05194bc631383070fdd4bbe38a901b24a14bb63c08a7ca5d724ac5e08900a5d3057c0df81fca54b0ae409983b0a51f02b490192a501b6156a82ec267251e417401252e7a0ee0f64301507784be41dc00c52e5864a092c0e092e382d607f26a7c56b04ca353a970c267251d3c0e37e88ab01922e2e1a68f02904700444ea8823137610545c552df86b20d6c012420b84be3e3410552dd88460ffa8b3c20b2216459a96dcde90e5d4b6640f841484170bbc17680ad25a506461068cdf0406082c0c852d78c4e0c443f744cb8dfa142c4dd89d509960c4c38c52d587d215c2969c1c100313f7e44f879d112a2a241898fdf0e3107864f881e0a5a30f641ff4fd5862e3f52923c42b08e2491a70cc9d5063638644dd500f83d6403a781cfd71e054b3e2678eb70e314b363c08b0d82662c32965c7750e594b2607d80d102694b1e76984791d014b1626b8f7aa587055c7da52c1854e0aa446052bf80a23b4a95ed2bd02e227c464b52bd83ee18cc2b181691bd20f6484d52bb82e227c439752b9852e4ab46a14d8d923a237c6c68910a56f008428c8c12a56b21ac45d52b3899e13343d149ad88f226b2958c45b132626b467752af8b0618d443c52ad80a60a524d6c42b13592f7e2178bdea52310ac94852ab93e62f7c001529180b24a42954c30504ba0b62953c2a10556230a952c1e109521b2c951c5f505e54a8618f81ef05d94a7e72483dea53b2a244de529ba19e2cba94cc3df1f5947a68f48a0ca52f0cac4f84fb784ce3eda94ac80902e227c2949cf8d05dd2bde57b8738a523433c22a425984be02d412c8a0ca51f02d45068db105de12b4867920301c60fbc280528d8856433c22a8f53089949fe0e7858ea35b0c7c6378f04a2af0abc8ab4f579eae1402748c66b1d2132268d68c88a407136490151b386b246ca923c4d7089948360b8838ea07f36c48674883802e40fa12cc4ad07de3e3412bcbbd05e6086c0e641cf8b92095c93f88831c2e1b6c3ac91d90d02420c12c85bf039e2c7c2158a27944e12b2441c259110613849064883839e096412b928d219e491c946842b24fe09642df84d7219e12bc25680b50b8a292c2d582e111054a362df8b1f04b13116622892286a30d4400c528b8d9612646d852899f1a097c9375287930a241473c8940a50b05ac1485195871e097c0f59194a5070bfc49b52478936491a940d0e905e149ee93d920496271dcc589527f84b2095c0e783f924fe16fc1dd527f892a433c923d24713ce36c2923c265037a0bd2919c6d5001d488e2058684a42f245c8f6c4c5122516162c2896aa367091c1d64f459e8a48ca72bc6db1cad46ae36d9246a32b3e34176423f863e06e411f50ef8dae1d8c60e42598b92096262dc26518b5437e1738602946b099451a46b58cea1dac35a4393894a129c1f680ad003109660e7825704b232ec78e839304ca0724861c025212f02cc17a439384b216fc0e785670726095c1e191d11f921b142cb91cd0bfe0fb459884a10382006422880df05dd3f26001859b84ce1b3212cc5c50726073c12b825922ba02d42cd80029ccb102c2d4459b8ad209948ae80ad076600640de82ed03ee166c78242598b7e0e4c0e782590b560eec59880170b9a3eb408984a502f239940018fc91f8f09947e34fc98a2a45c44cb4fc78ad246ac0c280249ccb1b6c28f8fc70d9239927e3c0030ad246ac2cc919e9e0b06f40a74e65938e2e1a1c9c5c90725355e48e87939d46237a36fd21711e50e4e21585bf0776005c59883bf039e09642e285cd02f21b7c39783930f2645c262fcf1d00491e4e8c7842f0d8e000c877851518bd1b7e2df842b0776005c12c85cd02f217141e18b31077e10bc0e782571aae49fc21786cb0d8e000c36f90ef123e16ac2158997236e45fc3c9897b11e6399448547938d5a10ac36585ab0a2a155c2aa8c5f0f0a0bb409981af08c246cc44a8a6d10ce1e4a6abc5bf0727096421583bb002e17340bc8b31085e073c12b8f050726000a3c9cd5712a21e4c4824d57a32a355c6a8865912b22d1c46d4d578c1617a2649d27112a5317e20686cb0d8e1664205814f05ce12a21c9c6cb0d861b1c1c98c5f18de437c8d54c5f8d961b0c36390c305ea053c24f85990eb12f161878c9282ff1b2c363817e94f3) (q (ReplayFast.packedGroup 6 0x2b945bc53d9917220cc6294c81856a32029ebc4c50fc64f5645588291c0d4f4e08e8c60a2db1c0c7e5916d0e294f463c082470c5619ac35853cf89b61dc43198726991b1df415d824f198214a40868c8ca79b18cc69d8f410bfd3b7615e84831db94f2e5a688daa7931d8c33a8752a76f1dbc2ee93b6a78f0fdc21453c5849205b49e1537b88fe04a42ac4e21876a0062563c423158d349e3698e208f4b197c3d243099c820c225bacd2716e9436e00490da9b4b0a646d24cc78c12331a05dc00101753ace759817699cf0a9c6734fa78e0e3e9a9b9d37b26e548b6270922c8dcb1b4c37247258e4a337285bc331216d39b62df8e6c878b098c1e24a7f8da629fa592c7751e6e30b47ee484f8ef2213c5928a76a51f19dc36b87650ea2159c28d8753021a2af46c44b8b8dfa2e2a184c70306111afe36986be996b32d400c505d816a417286dc47921b536962d88da4998f1c14663526380264a3a682d1751a0949863699260a36b349c93150dd9a4e46d205dd0dd01753ace63b8eb299cf16bc6734fa78daa3e9a6d6c6d31b5920b622e882ca58f13849634ce58da633925e2c6ff1789095e12f8256a35b09948d651a78da6469a8c4c6d3231148b691692fe831f1b4c0c746e588be1b928ccc6d324092d163698b449dc3118c770510f8ad246625c4c6d317110dd612f83748e4b1c9488750c7802e431a85bc013216d434e36990d29fa31b4c7e84ead8da63ab2453c6d3114d35ce12f8d729cdb11e4736403d84d600f23cac6d30f292d063698b40a6cf14649b3537ba6f6487a95cd2b91ac9465600b9194878b00541e25275889649d2607c6d3181d47c608691f094ff1c1c53f4eb589623ad2817c6db205d407e12e901e9ed31b4c7b44bd98da62f62795c6d51e551ff636987fc95770b2c55d41b78da606da59fc6d3167d2e763698b9ca63711d498d53398cfe4ce27bac51d1ee92b7e3818adea2d309848b449dd8da62772774c6db1dd14036216900ca0f7158483d50c187fa4302842c565210901de3698076a14310ac85050838db6420a401c6d310053fa63698fe89e730e5c79c4cd58da63352697c56b1a5d2eb63698bac93671b4c4d953558ed64d529bec56526f94bfe27092fe8b2b1b1c2ca4f738db63dca3d9c5610f6546c639891b09f0b07ec7c253c3857240ca75fc041098e3afa69dc6331a7520b602084c71059390e7219266a737158c31992bd0b154e5e1f8864ea32f0d2c8cb4e2d89b64e5c5c2872703f638b4615939b0679387648988f7122e387446253c187e216227c5c1691f154efe88990bea77b0fe42c453bb8dae1d9c37a505b97822b165628b4c90cb120c82d47cd86961f32118c2f904ba117408e803f05362d9c432882d06920d1c55b8815070626ec11884c2a773494c7a08602a76f0afc37a53b5929a24e44ac88fd11960d2c9d9c8351b962b0a9d8c2b704ed4ebe72a87588277039407f813aa75b0afc13b51ff820a41226e1c77f0902370a3e6c2ff04ba1f325bac925127e25048ff8b748f9b0a6c01f87cd01914dae9d5828f05220bac9b553ab8052034c02e53a9857e1be2508ca11051d4e9e5628f08a74b0ff41fa86b8a74731ec04653a18662038499a539f925a238447c892510fa24ba9cec9030c1224128cbd19712a54dd6217937509594e6e06a80db182612a4200855aa43f348491f8de89c5b2e1426d8e2d14ee28b41fb921f17254e6649f892d120625f44a7896911a20d2c5b353978ee2136c5c287271bd20fc41fb921f26b14e5696892daa72307e485c939105194e4e3b78f3713e23f72572cae50e554e46015805ca71f0a7c462538d82ae0a644db538b926a255c4c8897111b2251c485921b16cd4d5e9ab88d8a7130ff432a45278aca149a942d2bf04c6014494290cea70f10ac26b8473089930961308c24a70b07c40f98292991725dc4ba89692316322c5bb5383827e000a7f7cab515123fba9c0c1511f694dfe21584e1187948fe32384e50e4d42ae25290ab0959125e4f884970c7648fa823c4c5208d4df632481670b1d4dee4f8871f02e2163a9bcc70d0bcd4dde4828b6512814dd620483dea6e73b4c9488a9515361cba9b8c96b023a234a9b7cc410e5d39560108e54a6db325c253936b83ee035400c52c7a58e4bfa3f4c37b06fa080407487e89bbb245c48988f71bba23123d6c7610f594da63698838911b1b1c4f8849711193dd63b68f74a6cf382c2f884dd26cd4cbe536932ea6cf029c2544b7d805e2df425683ef094d4d262fc814ea403158c9a4516fa40245bc68a536587b622329b1c0ff021202529b0d1f90e2a1c6481e861b05fe250a9afc2ad02c20a528f9c2ad23e54d763818714a6b70d84012507384920e9a67cc45b20e633e23d8c7030f614d6600a83fd17254d5e4ab8b4d12154d5633a835f0ead4d4e37f8714a6a30d949a7c00325c310bc97040fb81f600929a6c3ef0959412625390490959379615386d31bca386c71052a98e064aa29a5cb2f1da6041476553498bfe3d042c7534784ce40fa5bdc75d0cce18b45bd87509cef0bfc3818a8910023f2c16c86071ced4d1622f8956a07f125481f45858b0a260a9a1d23110714d0649f8fcb12594cfe8e591b524a2462c2c286111f9624e4859893ca67b04c42ad533b85720eba99cc363266f353c0014ef3a3fe3bca554c42b094e) (ReplayFast.packedGroup 6 0x27b49f0c1bd05e53b6624b80230db24d342048ed9285d4d364f985f6a2cf05e424b8e15804600841b64497892e1b1c2b389c99496272405a8bcba69a2f2a24bc5c902f2459c24b86d925121b6443780b306b609940e482f31c2a468c7c286029c2b1e2481c83d91f1a385459888452161385636c86f51c2a4d3e42282c0a56b4c9c9f0516782f24b7c2e484970db221bc0598003085e4c9c25384ad19a20fbc280800301c2099c82ec21b20b9125e8b385c9092d42b61118684892f1b640bc859b04ca343c24b92888bcf1c142f349e18cb21c1430485e78bce4ad45fa449784ca42b424b81c90e5e2784179459b8db2000c172c42f0b3505e60bc93e525c2170c36c8a4b05ca4856337859e85cb170c36c82e504ca2ca401280b324270bd47abc1470b491f0603587c085cb4f949a7417982f2484c9708a4b0db20b9490a8f57000650342e485a4a81b2c7c637818121d20fd48584f578046220c36c85bd0b4a5034a0a858b0b1204fc1fc81cd1ead503633c8bd2a42b48542e493378db24a22993c25f148148560bc921524271c94627c77315250b960bc86d9141a05fc4e48c4f05ca1ab400192130b921694422938318de336c17b932712b225cc3a2940ca64f46dc48d892119164e9c45588571aae15c448385af11b9484e50686d90b7a16949c18c6f0b1a0ed48744c4f8db2313c9934fa5a42e3772627c17902fe2834909417f8ee640b20bcc1790d9215a400180b525c228346d889f082f305e40bf86d90b92167c2028c4f1f4a4b840018845163e42c27d2cc4f02f21b6401185c90b4a27c47d2928b108a3f22627c1790db217242cf84050cf2195c2d2817f141a000c637884505ee42c41dd83fb266e2024627541392b225cca06c98b130a45cc4c84c4fa36e313c48c5337a81a2462172ca0d0cf24cda0bcc17925c2292c0bc86d90b924a24970918f05c94c9e2e492898b4a167c1108684a42b4b84909c6d9231e172417251339a9e430e33d802485cb44cc8cf417982fe0b940bc89c91c53139490a8429216127262b491d082f31b6499381788b2b19644a841e19c5225ca0bcc2e502fe1b6450681e10b9227643658003212e1a144e4859505da0cac7ca8178a12f16840c281472185362636c8d89233e051c84b42e585ca459e2b4856723a2139490950dfa0720f32172c6d9264e283439141e183c21b2c8b3863907b21cbc86f84a883c31b340f082e50c761cba437c5a513a6167a391c845000505fe2de85610db21c8c3c492e10dea05fc2d28e150006167c422813f0cf24a24160417f8b7a1b6439187890dea4b842b08e1502fe0b04968820b10de0ed4a0952d18b7a1584944908582d2000a437c20b076a18d459592d082ff1c8c3c486d925c216f42b08c8102fe220c668886f282a162c0b1800290df4b8462d800282ff16f42b086d902fe4b848c78025210a000a391c5bd0ac21b6439180230b4a50bc8a2840510de3e948588a0d076a000c4f68c6e90df1584a03818110dd50be204859e9f4b13944f68fa48e4716f42b086d9286250bc94a8722a85f16f42b086d915e24c9e4f8928b13b12bc69e080ad152a1624a16872e8e474c9c3198d3b285e1c8c4448af10c0550c62b09407285e05fe9e080b3004a05fc81591d0a85f18cc64b8589285b0ed44f653c18952304c1f693c0a85707bc7db417f803e008c4f9816302fd421613290851a9d50a69fd8342a80b000c569c26715a53d1e7a381ac87471dec12692030ab612941d19404a84f1bf439d8af50fdd2b4636286c1038e2b42a12c1f902ed508e3618f89094d50862128549256d272650689c8a83f158c0e08e0b0c05278e94b89e30b11507637e8af6a83703b41be52978b1a07e42c4518f81664b8451a8002970b1dc426d8b85252e40b419689ed07ee28b42ad8555231e120409a4c4f9242244448e88df242e313c38e54199316186c4be5417802a004c32a541587fa19422eec2bb0efa177437a541387fa1622392c7730e4a40b2815c5652055086e10d82f2a8231ae4357821704a139e626288f71cf223129d3c7190fde1614308918a848b09140d54e8f84ca3a3a73cd3a71cf101f601f807ca81f0f441e783f30851503647b891b1222247443e88dea73b4e74483540b9232502648d86091239501e27389f1152a32ca1a1c1fb06854c9e9939296a80b1b0c37a49f78dfa1314284873b13ee10e2a01c3db13e909de15e8276a6e305bc84e4a7992824dc453c4c4f989e3122a00c96912da25ac66388e8a7ff1cdc37e8920a643252408e88da996b0ca499089f1101218e465a53fd8c7e31329fdc01527f54a262c5858d07f64a249fdc0130ca14fe6009817114914fde7c68019015a095a2ebc5d7056a42fa83bc63520ed4a562b18633252a4fd62c781cf0b152bc624d82f08a6712bc1bd838105ee14cc578872ea12b18144f99094a7e736c40e653f18a424fbe1b28754a7db348491f89ec898f131c08cc1190a6d4fae08a853aa67308b434952978e4e4a5c3944ee5a672099c05a8ee4a7d314849a853e789064ea62f093a8a713220c9c453e58ede3e0c27284e713da2acc394503784ce32ac6d8903700714f8e39d8737068a195c6a753e1803e02cc25384ad07de334428082f301c241741ef93df8392000a9eec47d111d4f6e381870913213cde5368e0696f31d7479b89f115cb))) (q (ReplayFast.packedGroup 6 0x12bc8a185c911520a5c43786c90072348c66e93a9124245bc4558cff8fee33fc4874fb3852e11dc215844d08a612bc26f803b08520f4c7c38fb31241409e36b84770b9222a42159433284250d477e902700421a0489b859f030e1b248e880032752068405a806d079e112c01c50278856409aa1ad421085650cc36b84770b921bcc3a5800304ce02d481f9429a2ba113281dd0ab07be412400a903aa84310ac4fc86d71d1e279aa02c02b04d14fce1b393e5843e13ea9e5c11b06f94ebe12f838f064a07ac179535182921692993d1ff0eb14b4634093ae9b6b1b5c3b18db4a56b060c27d52998cda28e291ac42b04ce02d49a8806d141a111c01c521586ca1f0605987c0a26b0f6c2fb4adf8272036406e84508fd30c3c89a92a915be046c3f452138096114a8fcc47714d534568fc8d150c363c927d9cfb3124a407c47d4fb39e4a48c445587f71f6623da792cef31e4a23e25bac2b525e51d3e1b3874f23fd1c6e45588f716ea0c3c38d4ddf9bbe4bfa8d4c42b09c24ca43958ddf1ec611528c7c4770bc21bca856c767215a459e28f8ac0a15b1d9c84b8f790049425e1af8e5694bb175452e4f798ece14841b08daa9db319ec7bc4eb18ee21bca716c7711c59394e33d8604843b1b640bf821d004214841b280b327e2394c70b8eb10eb64b849f4826505de3b641938cdd0f8108762e4817f043a147c36c8cd100060094341836315a6086427d4cdd856e1f0a668c56904ca00945128683212d087610e817f1dfa33742e48cd099bb05fc77e8001085e02d45068025095a1a041ed83d5139e337277ec3632105334600180250db215a40bf86810b3d0b968cd837a843b05fc3b285171d622b04511417f81160b942b4856702fe02cc0868fc882ff05fc172856901161b6410e8cd10bba14a48dc818721a1334610e82e50ace15a4364808b149602d48564685999e334494c421d8f9e05fe2e48685043a0b942b385690d92022c36c85292372000c20580b523d213ec7db818705762a4c77e838b110605fa342c5c90d0908762e4821ca15b46e46464edb945a3eb210ec2e50ace15a4364808b043a008c00180b5191b0db47db468585ca159c2b4808b0a2a087610e8abd215a13ea10ec21d004a166e27d800304322b4a10ed223043a5012172c08b0d0a14642cd85c305ca323408680b3003e1b648b38665146a3b6a8b3c59b0d0a022c059810d0b861b647e4826524253f2600f800304ce3eda6c4cb290049166e0458685016604342cd8a3513e6022c342810d0166166c51a86d91f912eee37e8bbb0e6d166e34282e50b3600846c45037a01e0bca342c5c90d093f4e0c38e648d0b1b64342808a85cb022c36c82e50b860e8c7e9826516520094059810d24253f4e17289f3264e4f940458fd30db2170c342c86f0747102c2cf42e581161b641d182e50b360994687849f206e007c0868a350d0940de36c8025038646a417a4fd38166000c085810d206d3ede9f982f4970b146443745418a82151437949c9843208742d043a381161b640118e650816167c2e583a3202e1b321d1c02300421b2c4f9849f1fa505fe0e68fb682f3170c3bd8f20811705e404585670ac215a4363817f0efe2a4c8138003141a2c7c8b3417f8116159c36389c902f22e1404585690042008c001836d25c1022e0bc86d902fe022c2e1877b0cde107ca1786b70d5e07d4901855b0aaa12a424083a32591022e0bc87d7011531be945920289331dfc36c8f20870b05942d1408b8b92463c2cd8265000205e40bf8385004600845c286d90b4a060409f814706da0bd4637849901164b44a14858a81171b6423e841b0df240d42ab808b0015463ea19859a8b2b16544a95167883642c2391d3cb12b10e16a0683db0cf24d944f99203094905fe0bc86d902fe170c3bd849722ce00041328b29004a02cc37a86f30902508439185a5028e0bcc17a838501fe0b042ad84d91f19459e0bf849713e6409a899c1c10c6217fa6c4c2650002007c1ad86858d0a36220bfc5c902fd409e1f780029eaf15c45e5417f82fe4cda5e5ce3512f905fe2e48179170a166c0bf81c904ca1b6443780b305e60bdc657865717960d14621892112461bf439c88b715121fbc66dc9191943186c48e4bcb8db221bc9b38745a04e162a0bfd18f226505e60bf93e502f21b1c2b48567149602d450683ef095a220c01183d519b50fbe05a8bcb141905e60bf85c30db2485465086d902fe170c1f793e502f20d1443780b31eae1ab413285c30db2167c2d28657027e051c17982f7064e29248b3895912e61d144c88d1f098a2cdc38b516798861ab439c88b715124e9c4904f5787de05e40bf93e504ca1b642e1886f06b602cc6508ed91eae0bca76cccd11826333e00a8cce994305fc24bc5c30db22f321f7c17f0b861b644f9921502fe4f940bc86d90b8621bc1ad89e7256905fe24b802302fe1b1c2b48567000602d450684ad07de328466ec88319b714040e680e31f6d328624b817f0d8e15a400180b5095a28341f78567004600840bc89ed1f6e328466e836c82ff125c0bc83451db205fc8b385c9281a1ab462186d90b4a04fc66d859f0cae48d4a09c2bd0f8548d68ba941322ea1ce445c88291f4a48d2a06c3db281950ce1328d0ea86319642f3540d8cf2291a0bfced904ca1b64366916702fe126413284e513e2) (q (ReplayFast.packedGroup 6 0x50d27a8c7ff263a13840dc94370db60b148e591b70c96433c257842b1ea2000405880250052074c3408ac108a61d643c6845b08f20e541c5930503fa22540a88a8928753d4698e86db058a13848e584af0ffe10ac52586cd04d205247a893e9a36e51eca3e917ca63b06e48b753059a4a2a74926928c999b0ae4666516f88564c74a3942c583720b148b782c5076606e421584e1094a474494bc3df0812443a606c36326090b160dc82c504be1ffc21586db1dfa2e1c2b49297181a4fa4963c68100494a5e27092bf000548d623c8001246946761b280b31b6145be3ff842b0db63bf460691d90d02289a7a9c7150dfe246a162c2c5037213843ff842b0db630343408fb31dfa0092162c42b0372129c05684a5141a0b148e891d9221d1d0e1338cec837306e41db87431d67433c3a3c5610e8d28a65ce89468e8f16fc94b474383720edc2158ed30e8628a47598747246d3ace0dc842b0e86097c676c561170d28a61db92bf14524dca3a1c1b9076e3b4c215899d08f23a0425587430e8f1b6c2df944e8e8706e48ac87470e864512593d2db1882193c5f9947690231a0c374c5cd256906e60dc87ff123d06e6290851f004a1a0c0dc43cb84be40fa11ec4e126521c9c39592c703f6193a0dcc5210a3e009411e81b909c2125426f84af085645bc8e583cb04c6014401c8d23140a0a5c15986e9112a2a744d7846322811ba68db8ab515121c548ce43cba8b608f60dc84e10c96147c26f8429219e12bc29087ff164e000401293470796073c8e5881119de45f4676947d0da608f40c180090356069c14b82b902a2475c4db86e89023472c8db92b528f50f2e408845b079633ba408d1cb236e3acca20928d0e2a22ac5558a9d10224932593c5210a3e00940dc84e10c96147c26f84290ffe45bc7a981cf00061b6c5258b269ea712bc8e591b7102233bca3d86db1ea5204623c83cba39620448be83cb28fb46dc6b28d151e3e5162408d231239646dca3d800907a616ac408547b9aca2a7444a8a890e2a51628b7c49509be1ffc1b1916f1f121d4a0dcc5210a3e06e401254658b5a3d3a0dcc5210a3e1ffc21581b91f3a519413192bf00a20ecc8ae845101560f0c00c9477236e33bc27d8abd0306395c6a1878d153a293c44a8151156a15e448c5477a5b637a486254658372516e21586db27ef292c7b786cca3772eac3974f538b9a060c00185690b4137562d68b51939a26ca50fc53512e1204636991cb1ba906e60dc86d30ffe10ac408900d19de287c93a845107862d446edd1bb236e1b4ca20928d249a3ab48eb4b518ffe376ca268895156a2464a0585710b5a13ec0c18d14943f1ffc8068cef0a3e10ac769923707be0fc450f91cb1d665104946924d1ea62d42946c9070b5a240a7a9ca89237a1b4c182924d23ad3ace36991ba9b4b2a246d24a1f9bb630ac39748118856443c00141c380160f320dcc5210a3e0094290851f06c6070c12f88111f1a519417681b927ed2046215825f07664afc50f444f809611e422742c5885611347a98ed28387070c1b185210a3e1ffc518878d058a0f7c8749476858b1e348db842b002e0ecc7598fc70006099c05a8ad30436086410882f7073651e4162890519da516a162cd65236e51642268e4f08b61af445341c383860d8c3ff842b14c2202439789ed06560cb41d9928d089a00048068ad308b605dc4088219058a513444a8ab512362464a3c8d5711ed51e62e681a483870d8c32594791f2a2a7c0e18a20a8f3148428f92c707be27b4a3bcfad28ca000a963c42b07660fc496384aaa8eb158c94b54738856129c7408ed29c971ebc72554718ec22e8a59dc475167551be125816b03592e5e2078b96a8db15940b3858aa8d72a5400c872f03ee162a173c2e7146e1cbaa34c76126fd519e12581ad03f21acaa32c265004a070c51282eca8c70acc85f54618e4e1cac9948ea998823aa2a2fc1fb272d376e3b08ddaa8bb379c395545b9aca516437f88a6a8b325ec485917711e5515e0589048a8ab19dc36d87511c2e159c3ff90cf09c24d94a1b935b0f19514e33b85671e5e2af410c8f1b0d4e17faa28d0170b49513e2b0942f19b216249fd89e2a89b442454e544b9ad22d429f9c6db27e61d62a24c6db288f008499354459496510e4da8002a88326242d6897aa87f09241d3819903f950f64bc88f1128a21f448445818b02073a8ffc02123fd50ee38a94399312260c7e0897aa86f1b6c34190830ea20d7c3c65341a36e472c5448867286a46f46118a3d268150d64c489831f2625eaa15c75f26fd50863b59096a3432adc54490dd234225ea6d2cef3124a24b44708da511f14c0e3ae9302a2f345e44954ea18c123a84692534786c64d1c001516fa19e137c270849503724a043c650ad894a28348134401800602d4256840109f6061c12586b303f650aa813c6db149650ba7d9c0b3209134564c38977120e45dc47747ff8dae17247ae8fb28fd3245c68a88a511621ffc3ce88f7061e334c3f488c69f67409c85686d71f664b447d9842b0dae1724824916f01620094341908326a32af427d516f88561724001856926a2343a7d9c42b08ee1b5c2e486f30eb6440c8138765215a147c29087471f66000c2b48d0f029216827d9c477085617244549143236e3ecc93a8451092a45ba3fcc8a10ff23a8a8b7c47708a2) (ReplayFast.packedGroup 6 0x270e05b85c50796270a502c0b306ca3e243ac49c388f21d2a401c42b094e02cc3a5c025092b10741e443cb8ffe02dc98180810856008c00f935501a212bc27190cf079612545be90491d9608f467787470d6b113c48f423d827211e411e44958796034426f801f0046020421583df2081113ea2688951512437449043cb81023bf2068d16f010302dc2e2851f0a4203440128675089e37c4040826300a21ad486783cb0482376c3b586b087971ffc05b80d10a3e1484012844f0cea37c404086b5079612bc1db8503260612544e146b5876645747d69279015600641208b231a8d1256068808100a2098c3ff80b72606113c1db83b30a3e148401286750a06171421584791f3a2b7c25790cf079640141208ddb140a1acc14b840f18ee45f448f91fd21ba22ac55588028103113c05b851f0a42034401286750b8a10ac35a84e3219e125422582410e961dac1af86b10ea63e1436283ad075200e40408d388e971ffc05b80d10a3e1484012844f0d6a00049a384af076e140c98189c30d6a02dc98180d10002147c2908025268e433c22784af076e19d428187ff0b8a4ad43a588f1121224cc4bc898d271a25123a5cd690e9645f48d088951007200c6a54a1f8012069a3a5c241153a225451491a1081e060c00486b303f2069a35ac44f1be20ecc05b851f0a42034401286750b8a457435a80ab003209043a5876b0d6e0ef493c474b816e147c29080d1004a113c1d9915d0156006412086b50ffe4c0c1db8df10cea403493c8cef077a0f0c6a386b70c0e07bc3a582250306247ca2694591b4a2252227c0d1016e113c2e88a1f04c64afc02890cf1bb6431250fc7ff085603442278b2719de02dc2e8851f0a42009433a80010a064c0c87e84af09c6433c9a3864d0482472c2c886b30d6205b42078c3f0ed6287c8dfcd691539287e44a889d151221349338a1ea1fb02dc2e88675000210ac35a8ed3009e48dc32683df0b22005c211911502e5113e068842b089e098c95f8051135a12546918038889f02dc28f8521004a50842274c3f92de24244998c3f1319333e8bb88de889f02dc28f852101a200942278001268e12bc28193030ffe10ac59389c2889f02dc28f8521004a508428f80d10a42009435a87ff085603442278cef016e4c0c16146b5816e4c0c05a8fad04ce0d8c17783df08460fc435a8cce938733bc4e140d18a42147c0688024a18b05c42c850798cda171427d4c7794522a744b7898d0a6a2ed486e4a29912a2274544884d21ba287a4e1c91f289a2254544930d21ba28a44b843cb86c60f2a161c919123e513444a8a891236248448786111f962442068c0d1016d08f686d82c30121034652580d08373069463b822481a32b8c0c28002816f06e428b8a7b08e202dc0148e24816f03440dc851714f6396ca15842b09ae270c05b80252386385a05bc01f0cfe08f405b4b2383f607e45d941b98372034421586db28aa385c2b386771386470c83c49a78b6223ba0dcc0d1134e06e428f8521004a19fc21586db0ace27e4591802b08a20f0c2cf49a7934e034421586db28aa385c33b89c32386467a4d3c9a701a13d4644d89ae934f148428f86db0cee467a0dcc0d1134e51540dc4ddb9f0a4312593c479242527ee01083db208102de00f8ee5016d269e28f852103720094068867f0ace2c8a162c9a71332242211ec0150026195492541fd8bb243f20e9d24d11ed06e606886770ace1b6c2158ed313f200ac00181490b51066e8ac823c81a310ac0cd84d70a2e11c453d8e5b2856129432581b919b2073c010841b0aaa155c1e8876d01a204d40438e248373491c0cdc7ff123e07f416281b903a61ffc1db83b3164e50dc36d864b039e49d42158cfb09c611146ed903923b2336494b875925a244dc00183d113f6066c0c34ddb8db610ac25691bf085612b436d9041004a2fcc00092d1226e47cc0c34cfb8db6129491491d919b247dc1b38751204e29341c88cf984c60a3a593d2750856138425384a5239e2c9a0e9c1fd03a610ac36d8561074b149c1c5ccfb0005074e3ff8cf90c960b148e581fd135a06e421586db286e4ac46ed84af219e137c1c586570d0200947a8832f06c21d54942849b252e4c149ba81d3112a01ac54e810f1a860e949715285895a46fe05893f69ea31ffc67c81b9058a07f41c58657256226b4a26934111290e2e3ff86db08561d443ac878d07220e2c6858003250a290a6edc6db03fa10ac95f93f699f307f416281b90856138476a87ff25624d2c95f9469135a1b6c52587590d9a195c14191090e5e181c54e889510ce243c9bc891a83fb1ffc0fe890913020b148df8f5083fb06e43ff91bf286e1b6c0fe931d095e0edc32581cf058a472c21593e919f21a0401290490162511267cc7ff03fa0edc98e84af237e0b148e581b927d250dc36d84450da649d421594490eb21d441b38391072e33e465b8ddaa63b10ac0dc84a503fa33643ff91bf076e192c0e786d3058a409c8068cef1bb546fe0fe842b037213842528cd9058a51a4759c6db25a107f60dc81fd1d6645ba0fec7ff03fa24244c0931d09c20b147a8d1bf114a24cc8b58d6e83fb06e42158f51095a40e43ff931d09c250dc36d82c52396192c26f90cf095e4a5c0e9800326ea0f7c3a887590f1a4fa41ca838b2272173465c81fca60b46dc54488670e2a)))) (q (q (ReplayFast.packedGroup 6 0x170c9f24a2381d601cc74249ad9ade24aa42ecaab1a491a160ff85210a3e1b6c34285bb0d491a1636d8081132607fc3428b790b8a2ca4001885d144625e449f897b267e26b445582a72045288e4c98913144625bc4a2898d27ae24ca511c6750dd2248499f88ab155634942d888e911c64f5c470485d8cea0d8c05a8ad3177a08447c684230d663e141f88fac90232254544933f12411ff601d8b8e8d0b1b6c0ff851f0102171459480030d0a217440889932462243c48c87fd128a25046b4870d21a51ff68b58a23130224143fe88ec94471c3441c944b123d217633a86e88d0b02041b180b504ce3c64342821a9023255449c8927129e23f447287fd85f21ff20ffc91d03fe288c42e8811144f237c2d7891890bb07fc511891d123602040ff821d1466289c0ff8081043a28a4519850319ba20444888919122e237c462811d10ba395c3ad8921267e1314630485d8c120d1442e4a33921e2044517c9110ff3246447b87f911bd28a60408912944f33748ba4a238d062f4a502c4c526a5270e040899307dd07fe48f81ff10071b6c290851f1386200c35a897690071a0c2d8880293871b6c290851f0b6616b435a89ad8d061ba447547438db6148428f808112a616b43a141ff923624740ff808113261b6c3418d3113e6148428f87ff0ac21b34131919e8fff0fbc48c47438d6a253a1f7cf131a4907fe48f83ef0db60204290851f03fe1ad62df86a58ac221ba0ffc6d303fe4a3435a896d12fe250c35289308d6b1b4c2d6897512d224b449f86a5960e35bc44941ff8da6264c692889303fe25fc4838d6f126107fe4c98d25112a1b4c34186a5093e07fc48288f90e1a4d0a0ffcd25113e1e7444a8ab714da07fc35a894112ea24bc9bb8ebf053a05646c389d51c3626ea35acd2503fe1ba444f879d112a2adc35a892d127e379447546b591261b4c7e08d6f20890fbe1f786b5123d0fbe1b183ef0db6148428f85bf19a21d0c00146b586c61a0c36d85210a3e1ad42d587fe8d6b020434189930d6a241c4bb918110071ba447746b58102264c35a47ff99a2166a35ac0810a061a941b183ef0db61a0c6928893105e225453686d308b210ec031803b1b3202d41338038893f225455a86e9093d1a964a8893911fa253c14e8f68893f25ac4b489011d4623a2223c72b1d521c9a1f7c6cb093e28ba1e5c18b129902de21c894c810302dc04085170ed24b12040c0b701020f062e286db17990d4636d8af88687007c01186db0ace21ba161ca071ea1070e87a860482731aac10885fe81f73c6c068c21f1e5d020605b93030856171404080d102724d543b581c3076e0ecc1e58a4d07de129425690cf049a2c4422780fb19960eb20e1c081016e04e43b5935501a217144d681c3219e09341a1832f04be0d748ce81370759070e04080b702721dac06889ad2522171421584a5094e315c0e1934b058629341a842c388460fc435c83cd049e002a0e1c9ad016e1dac1ae831d0f721d5c1d6800b0d4a0f3209cc0d10386433c26f82c308961ad43ff80b726060edc2578447016e19b404080d10386433c26f82c308961ad405b85c50272107472a87590d8a376c9c286b28273020406881c3219e137c161844b0d6a02dc2e2842b289210ac81d90490896433c271813917e600947a58ddb04820f0435946b5871e4ebc0b28a208587070c86784e301a202dc2e282c30c9a4312161c7ff016e4c0c16180d1135a070c257844799de1ad2161c0d1135a070c26f90cf0ffe02dc2e2930304be3e348ce8c0d004a19cc12f8f8d181a009420e82c3071e376c0f886b2858733bc257844707a6002c12586b30c0e0b0c3a5d44d123d0b0e44a8a891ea624820e1c0d1010202dc2e281c3058649d421584a519b2008c1d98cfa858710ac04084a50386336405b85c52159070e05b866d01a210ac226845b252202042528f9d0ffe02dc2e2930303864d2c3ac86c113c60b0a0e1c081085602dc2e290ad0856129c0598a231465034604080b70b8a4c0c21580d1076e0ecc0e193550ed60fbc25290cf049a2c4401291f7224d0fbe3b591d919b2107458886af049a194a1e5c0b706ba449a0e1c0b70cda070a11ec0091e95070e0e180d1076e0f2c25783ef01a20f2c27181c324ea02043ff842b0db61d648fb842b1caa40ec11e4495883a0f421e5c081085603442528cd90386395463341c381a2020405b842b0386476433a8673144d070e06883b3016e02042e281c3219e28145198363016e10ac36d859f004a15a420041c38102034405b85c508561294506902719b1034604080b70b8a0f2c0e180d1068719b405b876b26662aa4867824d16220092068c3cb010202dc2e2842b01a2138c86783430c9a51b42c881f10006113c339841d0d65113ea2b802486870d0c06884af03860fbe05b930323961ffc9188cef22d6113c721898c868702dc33683cb010202dc2e2842b289211e43a580b683870f2c04080b703861dac1ae87570eaa19cc362916f219e467401241c38796020405b85c5092a03442718343038619cc90a8024838702dc2e2808101a20d0c24a84df07964c0c50281c2868702dc981842b246a0fba0e1d0cf09c61714012841d0386107412586b3068607bc206849b260e000a24ac3cb010202dc2e284791006137c4e180b306ca28147c487550d420f221f7c49507dd) (q (ReplayFast.packedGroup 6 0x281625393c10952304c365858107e23edc6f182f4935b1b4c6fa48118db619b43b587508e1b19b4352c6db2289096612c891e880302cc1b282ee84b31c3404081dd1326147c06886db04b24b4448e866d0eb20d9c71e89131242100444a8811151216ec2b08f37278212bc99644018db62a7469285ab264e1b1c4f985a10302268a12cc6db0d4a19b404081dd132628a44d691451242246c12c893d127e4f5485942598dfe147c33686db01a21d641b285ab004a020490b891916a616c447b88df0f8227cc001840104b126b6040899303ba1a94692889514da497451486db0cda4514692889514da26b47038920935b2ad44b88b4912d121660b489f28e1b0774343878d0102264c06886db0eaa1a94489870d135a16ac48d89170102244c42c9173128d216648b851f06ce02044898859153a0a5c4cc89a11f1629bc4f991f690b3216444a49ad8d0e264c6928895151226b42c291b5130526b64c98d25112a245c42cca891f5e2482386c81113863492352c1dd0f1a034436d87510a3e4fc496345ef83d607322dac6930d223aec7af41dd81a21b6c0ee87610eaa2b0483042d585aa17ba166c2f904ba1c341a381b31cfe16d212acd8710b22dc20ffc5ad07dd07760688a03123a247c068851f03ba1b6c96881ff004a0b344cc825513450b3616689108bef183c1178692859b17dc514808113262a7444f879d11362204068851f1406077436d92d103fe00940738561135a096c91886cd122e246c12a89f311be05a41668d8d154e0bdc46282930076014c3ca8a9518e50b3611985b3068a0d1c16687590706195c08d86a4935b17dc0408993153a224c8b58c79123517de0ee890e84ab15842e094071a9a4f040538a9483ff0344501891d123e07740688a03123624440ff808122d6264c28f8203052e44244d0890f12321c342d68fc11a4a054444a883904b60a3400485cd1e8d080e7b4891883ff020406886db25a245ac4c9851f2462266412a81ff0cae009407388f712362a7444989ad153a227c3ce889b1102225455b8ab51c22080c13c85f6935b35bc49245f7912626b42fb89c38b5a24622fbc89b110224643048ea11e0e1a4a101c917123216b448d86091d42011434982031a9107fe04089930db6147c068875906ce0c6c8ff86c71222026c4cc8a9d160207fa18dc6db0b9a51243638be713e509564cc8a9d1126249c4a88d6f11f9077636d825503ba4fb43a4914483bb09541b2851f258e034450182550bee02041a2891305961c444c989c312da261c4a1897f12ee23bc4d08fe90b62225444f8ab514da1e745b88eb9140a09ac18d861503ba3efa18dce19063608a41bd4a0592ee25fc55a8d57120d270e48f891901a2280c2fb809b1386246a4fec91b13323da22fbc6db01a202042e6859f0f821b1c35a85f69007054401d8eec8fff061c27d47c18ad226d212ac6db01a21d6434087ff0d8e09542df8af1251627c212ac7ff085e1b2c36d80d10eb2195c50180811326147c96380b31f92467454f82f505de09540d78141028e0cb43e089fd143e200c4d3c09b130e269c4bb409b9a1a026c47849fd932616ac2e68803923a246ca1e8d25112a219ca0585ea8fff1b6c06887590d02147c7d992c68a3f147c34180d12106087c2e484fa8e87158483f46b5966240e433f90650791147e040851f1326007c06886db210650dc77e868306be087c83d874310221ad448f4743803e008ca2983428d6b34942d593f28d4b2e6434b860f1a9119fe81c91468a430bec4ea451f81a2420c10f8a030d061b6c040907b123e264c48e89190b5a3cbc3ff891a837316f435240d193fa147c29081b901a21b5c2b385c910dd127e2628895112622745558a6d105e213461b84390316288c29b40d1923e06e42b386db0102264c290851f01a2127c69240d1945206e42b380d10f5a19fc772889515123cbc10c85ff0c0e243c48b8921098a4d72342c921242e1f8a07dc63324fe34ea068c0d103721b6c290851f28a62f32068c1b901a21e3407d459b9f96249a068c91f0372159c36d8081132619fc0688d250b563b642d091bf030a4aaa068c91d0372159c36d85210a3e034424fc5ab10dd03460dc80d103723c6c0dc85670db619fc77285210a3e34c479791ab13e605ec10c90af0bfe004c31987211fd61b348cf92b904c624440ffc89b0f32225455b81ff123223dc45088de83ff23848ed8e5c837307fc0dc8767212d10461d483af21d229340fd80db068106e604081ff1ee650848e38411037202040ff94211326127c0ff8f732396508436d85210a3e020444a8a890b3621bc2b08921236e1c5493885852316200c1f7459b9ee6472c2d585bf236e248438a92710b0a0fbc8c5449f900601da208c1ff010250844c9895512a2254c20887431a49104604086db0a42147c44a8ab50d6a2dac4a741b9810207fc7b99421238e28a40ff835f0d061b6c290851f08223bd403b82970b5633440018ad3016a086410889c120f606e46b24411945202040ff8f730d06508436d899306be34c42cd8503112620bc374818b112a29b444e884d15122ad416583710b5616fc8db8a331a2a51643428905093e13144ba88ed1d7e0a8478a8b3f08211a165028684946734c451089c08d0b25b44b8896911d22f3c64a8fc11d462dc498541ff83fe19d434286d72792) (ReplayFast.packedGroup 6 0x964353836701dd09661ed867d01a2145c523934c810303443b4891d05d603443b4876d0ebe020412c85171c2e0d142b3867712422444487891305fe0d0c44a889f151239dc3ce8fcb24623634303861b0fc224621a1c76d1dea01dc2d585ad0686210a3f0c5c11a99096606885171dca0962200c0e9017e1f82175c91f0802459c175891a8ca31b4c5ac431b82da2922175c2eb01a20c6c36d89111eea0092175c31b0ca2020420088191452034428b86db0ea219b422f83710e2214b4175856d123a220c4d085c11085206618d8401105a2062200c91b08022812517c8e305562322502c0d10eda2442115c22b0f5d100620080d10ed22472200c31b0ca2100450280d10eda034428b8eb2940b182c0688081140a244c3b6890f1f9622ac55580770b5616b4421c297004a266488489a1123204a4004847f1f16210a502c0d10a5a020428f88838c161c448e588a7153a3f4418982ff112a226c49380251512220407387c10f46182c7af87af0cb6338c34a47c18c423b3a200c4010102147a200c91b0ca2100451480d100421db43b487c1095e1364901854f0a96220c14b91091f42244400489a091071bfc3888a9d0f2a225401d8a89179e1c547788943236e0c3c90689068f830344200876d1106268c18d802123d2000c36d85cd0f81220e20080d10ed224743288a9d112a1a0436d8883228a2462441c60b0fd120ee09083808fd32ad45b4474f88be2542200c6510636009448d808101a21da41b280b312261c4428b92e11496247420088ab155601dc2d585ad0e9e2462200c0b301a2145c64a8bcf05ee12bc20086cb094d19463f48651124120b6068851706ca02cc9f894230d86136425346518ca20c6c40cd1670049194606885170ca21d5426d8105234628b495b47f982d24fd23f4c0d10ebe2482370c6d30dc11d3e06885170db61d7c3b48a05289e31bc256431b81a2145c18d86db0d061d42328c6c301a2145c26d8c3c86370204068875f0eda1da428b86db1dfa1a0c841821f20f60c6c48f451f88be244a18dc91305d746dc4908911121e247448c8fcb0b5a0b364558299955601da0eec127267503460ee82990cee2f4c04081dd043a147c06882991c2e1b5c33b87510ece1d3c94c83671c7a0d142b385c90b420bac8d184a726620f64365842f0302051c09f85ff0c0e19540ea801303f649bc10e85e3090e2444490921712420b343e1829719fe22ac79242eb91064e2460585fe859b341c3f4429981021d3c38d81dd0e9e034494c829905d2248214cc0d103ba0bac18d88191ef2244404081dd0e9e034494c82eb0b7a0c6c40c87f90d961b5c4f98651145e195c7bc80e7043a472c48989210e2a22ac45688b110521fdc440879d154e0bfc14c93b122ea24746838b3914f10a66918891d05fe245c48d88df11ee0a64119883b059a20b46a48694954f381c49546518ac206040b181fd0b16053c1fd81ef0ca128be06881dd01024a6417588190ff210bc36b874f0b7a513c2b0875920f6468c9c18883282a162a40cc6d703711fe604081dd0dae1d3c17585bd289e158406884a5095a220ca0a80a7277a006218dc6d7010208748b3876725a10bae0ee8aa91ef21d3c36b8081043a03441758dab0ea20d1418d89f30dae19b48db89111c4e245c48e865712262114490933f115a220440c8aa712590c6e0ee80d105d62aa48ff8daa85d71d3c040871b0102077410e874f15523de43b18913160202040ee821d0e9e1d8c5548f7912220c6c175471b922e244c26289208637195c8db86d706364f9c48e939f0ff2246a18dd1cb12421c6c4148fa485d7077404085c90ec62aa47bc80210e9e087436b80d10eb22b4c18d8345020a1b1c365842f0b424e0c48e8af1095e16149288c13002a0bac9378a2e95e3244c5788b0199ba45d44908b3723692bc68d08815121e49dc47b4adfa3ea49ba569c6d7288d2aa6554851f01a22b040124aa995520774040821d0a3e3002554c1dd0dae147c06892c70eb11d3e0ee80d10eb6273c6d58ac10cee2b4c082874f0b7a1584690923f27823e1457d474f95a6077406889cf0cee1d6c5608dab14061d3c2178003108a38a4554474f81a207743ad8dab15a63de404089cf0cee2b0410e851f0e9d2b4e0ee80d10eb62b0428f802495531c9c395945f23452066488891d1232502c4628b6711ee320446f8c49103243e2553cc4911c128ce32086b29447255c4a98bd9129d27ee99188cb08d2233a408c1811dd11eb6498892d126a49445ec41dd83ba247a353c3db0d821b0c9b2860513f600040e541dd83ba204435383db0cfa1b6c2b393650c0a302c2d443099c824acc18446a78f5a077428f80d10db6385c33b80250ea20d843c68bcd0ace19dc2e386a70bfe3cbc446c147030d1eb60ee86771022077428f85670f5a18cc9e6858124011eb60ee85670db6167c040899303ba03445bd8a23123a24642d68d25113e1e7406881dd0f5a147c40883671c7a28cc0408b3116f640e41a285cd03ba3cbc408890f0ace1b6c06887ad16f6147c0409277202e363447b8ffd05ee4824217888d27061cbc98a82929467468c44684ac944707740688e16902303440ee851f04b31b6c70b86770ace0d943a8802507b650349b2909483bb077451482590102264c0688811143f245c48d84c5167224720eec1dd1241))) (q (q (ReplayFast.packedGroup 6 0xcc4041847908fe120c012802f149a0dbc14a81970b4a1b248f9436f949a17340198025145601bc1318b0b07760ec41e6841d0f0500be2e68009005e321a019c183048606aa017c07f145621943cd85cd057200248aa808308f211fc24183fb07f2000c1318069006600bc585828f166245fc2e6845b05ee0c748d889630356060c1b783af0f0644ac6a3496380c6093c2558962945728ac83348658b9a11e403f847f0906116c03182b9010245ac432829527860bdc199831d149a093c1c3839f1e36472c4b18a2b876a29ba4b1cb6712c625ec4c4898d0b5a3492432c4830b9a45ac15c800922aa11e423f845b02a205bc5b682f706660c745268a2b0486065c4324a2b8102173403181ab030628ac1b0810b224e385c8e58b6912c732445ac88ab10662de45bd8bd912c63bfc4b74b7b92c23bfc4b64b7992ba3bfc4b44a2b81020094515841706a20f348e583fb0d66471ca1c8c9116b22cdc5114b6d8b9a01fc15c800922aa020c4cb8865032e0e9c1b08b6c90cb44dc4324b6f89622e825b6ccf900dd2da6a1c898c96cf22544498a89105e2d644b88eff12c92d666488f3c967332442588964932f008c00f824303562af41d343f38572002465b83d1079e04b41f986b5949a203c00c433185724cd4004833103560e7465b847f011a40141cf8c830486093c362829102c20c7417b8b0b0d8242fc36786c30db61e6c35a8865a0b2009235ac67f09f6195c33c840b2156265c8e38d5b288232445dd433185721b141488161266a0c748f98b0b0012065c1988865196e11fc36d81830b3a000c034836f004a0ebc20b8783079a0fec6a3433185721b148f98291032e04cc093933507422ce419890db0d8242fc641832f063a302c36d81830b3a1e6c01289e5191e1ad420b840d0a063a4a59cc0090106060c012841707a11e6e15c80090b9a45540018cdd0572173459c897d0012098c0348b0b051e47cc4c882f7063a344c5ac8183004a105c1e8847f08f225cc4ac852f098a1e6a5acc991131e17348af81ab1316089c30d85ad18a2195c27d406980d2049c63a4b49956a3ed45448b6d04df09bc41c4b3f8ac216fc2c44b3982de453c9df4b278e4e0fdc2af4b0980b211dc1db8b0919fa2c8e0b48b07885a000a580c5d508ee42f2578c3330ee61ca2569c7710e521c9c554c4ef1bd12a9e36c8b6e94f3097c1478f8f00b242324e3cb2d0d361cba4e1c6d920f5267e6ac8af524d12666487901b11ed145e0a486c50d9216921c9cfbb1e4e037c54a42e78892034c74089c527290346490891d01a2145c21584e1094a4dfc59782e7138602048bf845b25fe1fac1f69275072600a48c989c70c0e4a841a289232862118c4b5451781a24dfc2708b2f0856129417389c30a2e267c4b5850926fe1384597842b094a0b9c4ba85ad138626624cfc51701a24dfc2708b2f08561294173808122fe0204382865914f2270c8c6899e94f334fc64d8f92933f02045ca88b91556151e69f89188a2f02044be85171a7d0b9e040878b09c2020423892470fd633641f6927501a600a4010802313da271c1738fa88a2f225455a918481a3247c48e854701a2145c42789208a2f24844cf854701a2140c040917f0a2e16ac2d98923122e246c48988df172a11a42b09407117246e45559223153a0a5c2cf84fb14f21b0c0c088f7249a00245538113095614a42018003079a02ac1da946a954f37c486f4a798ac20ccc5378c591ce6501c85f8df10d9648da28bc503010245fc49189171236145c489499f9242151c06888190856140c040917f0ac229e44cf891b11ee2e548a188b908f22aac9268a9c933f1384215899e94f31384215833326e61cbc1dc8df122ba161c54a91e70006044c05682611e89151e2a389810102263c4c3865912f21c148bf8503172a19f698c88b68a8f140c040917f0a8e26444c1898912f651040cd45478a8e24740688503010245fc40c8919138616b40cd867c93871de426d932a8a2f145c5ca4547923a270c2818547133302048bf891712362e54231885d90ba22e22a3c081130a25f40408d7107dd145e5348bac81a3247449080d1123e151c04085610a2e45fc2d98a790a2a146428188191a3a22e4555891311be3bd44cc8a05221129e604085610a2e140c8bf878b243e26644918d1d11722aac4c98a9c8a8f151c48f4a058ac2170415990bf0d8a21ba2a3c5610a2e140c040917f140a487c3c585470a86146440c8d1d11722aac4d791a71a4a0a5c7d08a2900124982514c45f127128164cc89af1126299c68e892291072aac416cef51225145e040842b22b213843c58543227648b41dc915d0b0202b4a3540d1923a246428b80d11232247c281808122fe20b44c2867d8cfa3392416c0811059210e77b88b8905b45fc281819b10330204491467d94d23472318c3a32511145e2d6891e86871c145f640d181a22484040922d0686150c3c5434389c25182068c0d11242135c21583432652517439592ff1daa27b423a8a2d1d110d0e28c851509ae10ac89d85431be245747128fad076627b42d1872f03f23f1c001419b8c123ccc5ca40d1924202043c5819a81030d0c06880810eca1b5c79043438b920206040891e85d718c467986b081030bac04080d10a2e03ba12cc1710b1503be36d8bfe81030bac06885170eda020401080230cfa) (ReplayFast.packedGroup 6 0x2afe3808abe968714242828abf9246296604089148fc711cc71246a18f9e245c5b686a10a064a6449146a196da2a9c15b82b50d42170c36c8a590fc6236c3b18c290cda116c55f88af109a14d420784fb2252084c35b4abf954e0adc2e185d711a21a8436c8b43179a234a3f1c5c30db22964488846516da2a9c15a86a10f9e170c36c8a59023a14dc4248a890fc6248c48787630cda43bc55f875296db175c5b6850912322db455382b50e621a1437e82b70d42170c36c8a5918862444462811d08ca14dc42488471512299c5a18c1289fb004c27e4c138e761cdc6ac891b068a195c2b38d4f07152db655382b50e621a1423b8b6c8a430bdc5dd42fd85fa14820d8c2fb03612a9e2e186d914b21f3c3508d911b6a2a9c4548c1318ce31bc639850912b131ce5538db50f9e304c6be85c30db229643508d911152319c6378509129224dc3f188ab1052170c36c8a590f9e1a846c88aa71152319c7038c6f88b625c44a68b372659319e60988a91b6a1f3c630c21d1ab5304e66e87cf122e170c36c8a591222175c3e786a11b6a2a9c45489211246231437e8c1298a3292c2cf4c4d9a7a264261fc6c715cb10bca2146a18d421b6415a8aa70f9e24848fc9216957f28e4894836508061492350c4af15ca248461f8b6d096a24542578abf187e36447c38beb0b861b64215845100a2000c2b4859f0d420f425b6c5c316d930fe23b8abe987b343c0014c0da5062522572c76f1fb92afe3e78685095e02043b18ae507291a163428cdd11891a16342821d0bae2afc84f87cf072a170c36c8a591ab630344888c13823a01c48ba8537108e299c4248a89109620a448c8913124624846c38e1317162b0a55fc25f0ede3e0c1948729156647d406b90368d0b1f3c2e186d914b233743429393122e231448791751222356c489811d1246245455d84b1157d1a162e186d914b21f3c3428c0d8f9e245a342cbc7124646c456188b71512243c3428910980324447cc892097ff0bcc17681051dcd2fce1a282ed178f31144874ba1800209842188d0e96fb347c4c84b0985be1cda2ebc5c30db2175c0b48d85195a1a6c379847d0db232b433685c30bae15840b48d850c7a195c5248607122e2c2449189210a12310c9ff88b715123fe44894b7b928e12ec49c45d78b86158436c800304c6175c7318cac96f324e408e88ca96db1b64379877b122d2da680f8bc71b6d2d9e25a848a963f22fc3ce8834956327b4515c9e905dd20d641a8916940b311c487483591ee23144888835121d2596382870712bd258e13293e08f5b483c00c479b8c3a3f9a391d199131d19fe1db8477023e115c363803b0b1a054414043f389761c8a1cbc77d1561046625b8118872b32444b289710962255a1c3c7290e4e0cac61643319f0a3d0a0bbd42f07bd020e085852480d34f14710405f80120f4422d847908fe017c00482b900660094093806904924f0c0fb83b080d3002415c803300d20094082810d06c2017c64183a101061b1c2b3904902ed020e017806900120ae40198331004a0d6c0e58105021a0d8402f8c830742020c361859d0cfe181425681779ab64722041c02f00d205dc9e1838700120ae4019802506b60424093808d06c2017c64183a1072e00ec082810d068a00642cf916b0cae19fc1e683fb163e1cb4254909f122e356c1ca8a6d0f36020c3d688fd1296255c7238958866306ac0d4824902ed01a69e28009057200cc012800300d20cc21cbc02500d2000a198c33100310e5645b873f1245017e1d08009057200cc0178395072e06ac9e1802526c604241b0848308fe11e4046878300be05dc2b083f310cb006454a8c4c80bf004c0b6805f214e0f323cdc95521ae10e21d0c009057200cc017824f22be4f0c0c08025024e0e843cd801303f207ac0fb816d287e0ec49b1810906b60d843bb878108b611e4046803b00be00b48538501188648c40868345079a103c3508865179a248c22791cb1cdd219662183450d8217fc8f889232396356c39d88b9116e22f44148a89109a21944ab808312e1219664892ea8f370024017824f0572457c9e18181074200641f9d38300d30ae402380688743005c211817706630ed41e6402f8572002401789630b9a00cc8aa886500320cc41278389004a049c59c808c8713108c643866f07f61aca198c3f308f2120c5b3896310ca0064017916b00120ae42e6803308fe116c5b48263009201a40128a2b18ea0cc45028417190e19fc0a883fb16da06ac5bc82f7063a0e241d08c0b16f6180420691cb238e140c3a994390f3646f457a8d1c96f700242e682b900662da40248069004a28140a88a2b07e611fc2418b6708f2116c34086790f36471c48d943919163f0448e4b7985722da40248cf896db0e741474b69857200242e69155000521962e6886496cf258c1f9847916ce01fe024807e96cf0ccc15c8b0b16b34d7c9034b398092000a502c02f057231d414a839d2785258e01782b900a604b463a43f387e600bc666812700120ae404980570b9a281481a43f387e600242e683d1082e0064432c16b04924f0a03fc07f0005149629280810a51209e1fe84f887e70ae4029836f825a32da0c5c8270315020e59c843880ff05841308333230500be01782b9001217348aa802707e500be15c80090b9a455482c800905721734019886500fe)) (q (ReplayFast.packedGroup 6 0x3d72111c50318c21b5c3a8875504460d949634f99843a313c27b4f8785de4a8406b80189ec311cc7b0923908a13dfe0e493069ef312d43cf8c6a9eeb1e0499e442d885a000c36381fd876e07f20d3c15f034e47927b3c46711a90896012818521ea19ec1124d338ad2061469985a09ea716fc7a94f618fca44727a9c46108b63d448a14a998b1616240b88a9889db016427684509ea310b400181691cd13d2e46d865911a53d1e46a846d12a527ee4fd92249e8b3f4c0124f3d83f205d2792c5c11e493cd63658f609e671b141464f2d8302053a567c35b05d906762cf819d0b5101fe156833300fe444c147407f959e3c1c029807e809301248654b598d9215a459c8b0a959f0ccc1568b591e5a098c585828d009a07e400c83fd159d3cb61998f2d26be000a796cb591e0e447c5674b598b9a2d6278cc9151e2712c448b4b5986660ab47898b59051d3c4e78989c5009a3dbc78c4f218a8e247278ccf13138a013419982ad1e313c4e789877706663c1c1568f2122263c962b090be9e4331049c8864e9e273c1c78983f707f61de424283c89e271b642e58a829e0f0ab488987ad07f60ff47838f1306663c66865828c95071dcc5414f158cb2261a789d1130f5a0fec1fe8f0714de0ab4001818102c215a40a78f0d0c9617cc2e684fa9e1b171c12781a49e0f014421684549def0a3402890ca8f5b0ab46a28a4d0f593bc61fd84549dd319942b3862f0d660fae1f585fc9dcf029c2554ee5912a3b3e25d89fe9d9712ec4ac4eb38c5e10943574ea9826611fc6664ea1884e156a749c77914ee0eaa602c3e518091fee2b387fa982b1cc46ad8d61182a48f2696c5671a593a264b485af11d139fe4a785ad12a539de02c80189ae311fc0048d709cdf04fc0c34e6380ae397623a8cfe9cab41bc4494e478252155a70dd0cf1f3938662348b409c272524040893a9b53302c3024d7785661764a318f8b240d331e39b820f0e75304e231853698070e1c54a84f1065a1caa52ec92318863d522a6c50d1e22304a08fc5d511220edc5808a5d1f0e0f4c2a6811f08ae1b1c6014cb588ce2a725d9c5630c66290e393858907f22bea50dc6030bfe10241ee473f9caa1d4c2058754888330bc22090f08863286c39f84311c36097c194842d00a22ecc14781710de230bc228473f8652097c6d48e1b0ee21d6c5ba8d5b1246290c14793ab177a0d1439f4a438652097c70d843114364dc400086ef1995286e70d87710eb62dd4218876f0ee636a41948e1314860d1450d892296eb10c40008e1b0eb605fc2158e3d141a3eb495f8cb51be1290e218800104be0ca454f8029232a3cb250dcd5b14361cfe48b873f1229286e36a800104be10b40288bb3051e3cb415a86f1002e07e40f593af08a22ffc04c80af095e0db401183dd0c02500448d891d0e0a1b545bb88b7117e20dc3ce8a1b091a239a50dccc721f2234239fc707199222dc41b8d77122510c670d876f1b52097c194873f1012290c2188a1b051e2dd402e4a1b9c3610c4521821d0e7e20243b7875b0ee636a412f8329056a286c149926f16eb4eac62093df05e5286e12f832903f2403c0ba8f9505e62ffc39e8145020a0054620836d0c0a008c1ee443196ea1cfc40486490c660ca412f8a43043a386c6d493ab04ae3094376843114352dd68428eec94871cfc4048e1b0652290c54a864700b229e477686f10b0e115a521cb750e7e202470d876f04be0ca4723847714860064327805903923cb2521ce1b1b520fec1fb92ff1c32002c52186ef07a5391e70d873f10121dbc3ad87730ee2097c1948f9505e60414723828f14f23d9c1f8842b094a46e41b64e4784be0bcc0828f870dde1bc41b68023278e0f42714c44d08a20fec2d14b758e7e202470d876f0eb61dcc3b88da904be0ca400b801303de2dd453c8f9505e61cf400586ef0de202cc1b68023281d1cfe70d875b04be0ca471e8f350e7e49f4617473f8e7e2b7a70dc3290e5638a470d80811c7b13840bf4e2986521ca439583fd1c0e097c0008e211bee00646b98029218d388600980e11e59386e19487290e560ff4703825f1e6a07bc617801915be03840a08f2c9b53097c19482b7051e01241468da9043a014c39e873f8282000a39ec25f0652386a35dc73f0d761cf2521c25f06520a341478a43201e016470dd0ed1f29386612f8329056a45a4907828f14f2014402c86391ae602e400f8105039a3e52709c7731221381e12f83290e521cac52f8a950c92035c8fa816904ad37d630d8c6a9bcb141c29c4de386721ca263fcc7f129d37662d892c29b9b13346d2c617180d36662388dd889a31b6c1b5c5c106d50fa641f83e90f4613440f28fce9b23143406141a783d2069a68fc6cb1a3d35c621385df07a135a612785df18a9355e36a8f0d0a1a37326a5c4bb1749351e36c8477072d34f62758fe091232c044484d3180aa04bc0474d1f86ba0bba68acfbb09d607ec7934d0d8842344267fc4eb08a133ee2df84fa99f311c4275899c99e7004c0e090ae998b1ddc6624ce58c6e41d2671c685154f0ad4553418b83163bd262ec4e918b933464ac84c513210e9e88d83a699971b642b08bd3193742a42d24c798d8a1b0c02c8f7e98ef0ccc31e87770e5131ce1fc829323ea112c27c4c6f8d8a4a4a546ca8d135d319e2d88b57142e3ed25b6c2ad25e5) (ReplayFast.packedGroup 6 0x21144f984ab0226129406a83a31a421dc4292444780c2016c52583d5010205fc37884470ee226c4620872f01aa12a48dc80032446310c3b7927a9363020402d817f00c21bc4223877114960f544d88c4324f526c602d85cb010205fc93686d915ca1b32378c06113621bc2375c6eb000526c600a8c4125b51bc600183d50b92018402d808102fe1b642b4933700420e8c5c946eb856a26c21eac06101021b642e4826707aa0a0e00185692511099e525817680b71384215805b04ce3b5491b82830e5e0fc497f847b0dd63a0494f46eb84ce4bfc02d8def09c20a0c21586f10dd64afc68580028507099c97f847b09c210ac02d8ed51bde1dcc5ba92bf050630f25bac4e1085648dc7408c2b253d28e606f81f705160cf2133c05b24ea37aa05ac0ab0005012e025800280b728e43b88b7509c210ac0308081182211ec37580b51daa51cc74091b91c9214a4838826700b63d8c60a801305e240ac0e6426789c200041334c1580b63d8c9b740b589c210ac05a4c1189c210ac22680b5a2ba02d4a198002963f25043828948941b2414382890c92cb25940409191043a10ac356943314721dc471e800304cf10ac04080b504ce283472491b90a5241c47db4a39810238f410e8ddf0e5611ec4f68edb235128663ad8e2692cb2454385891a92534014665483585e6086c0e640f3a1ca30bc32480f2900b25944c2870b12cd076e0ed89be8f7f20543df476f8302421a392c96912d618244b646859e3603bc08685418e7e14920a2cc11076101862e18060810b310c0074061828a1dbc0428fdd0db21bd40308ab30e560cdc3798483058113de470825d11b913be56188e8828b1b640a243f99d16292a1c6c4ab100a129a0a2c76f1e460184559876f010a1cac19b8f83028a2f1c37a8297276e1bcc7ee84772462244470e890e842720d449141458ede02147c1806115661cac06d83370e7e24a40a28f0f1471051628d85411835021603086450c5a0fe43b78b21185e021434f81450dae1d4c3a888990dea0e3410a852504a213dc39f4145810a01843228c2f13e20fe43168b21042613dc12786d9028a2862109c3f900c218b43228b2113e230bc042869f095e1dbc7bb868509de094410984fa89df0e3462187252462113c47b89171c622cd4489414b89f6167c0a58186810b01843228c2f13e20fe43168b210db2051404284f70bba13bc50ccc4311ee305449144ef80c218b432283f916421b643b784ef125319d433688998ea604343a84675804a149433a8a388a930d841d644ef99822862110c93704ba2432042c6d9028a1dbc37a80611566037406b8645185e27c41fc862d16423e1404282c1075a088469484fb0ad24522110c3450cae19b48958d5b18860d6c918844f209e248a042c6f30dea088427786c70ad2021400144ef8d9a2f6c64d42218d9216942cf8221202d05160308645185e27c41fc8f851566444c0a2444f925224bc387895e828b47d471081452041018636c8060873323dc48c889911bd0186030876f0e4e1ca407186f50de60e6400c8de914ee27b40f986b90d6232fc2a48657090611dc6e88bcd0ce2169422784ef0d9a4d3c4f944ef829209a2227c081232210bc2278bc71886140c4918b1f0e8101863b787270e52038c36086c70de60e6400c8de903e61ae43588cbf0a9211dc0308dd1179a44ac3388a4b1d16113a1ccc76f0dea038c00b93a509de13cc1fa8399282213dc610833c87f31dbc2e7863d210a423436086f50e4e1ca407181f3073200641fc83f51832068ca08508d8c7a173c3b78a42a10b18f42e7876f0d7242145958afaa10b18f42e7876f0d721b0437987270e524e940718019077a07dc60c50838442084c35850018dae1d9c800507f84be0ca477682f30052034c39e5075a6b61d52837c5d127f90ebe123835f075d419e2d58d24a0bf1acc1cf86ae9f0f0ff47c28f86866b30b419a905e9cfb04cc23f855e8693143429c434789d64b2a17dc34706920bec8914dcb8c66158c73e80fb18e5326e64d859e854b372c1524f5d85664ab2054c0a90005366e4108412904f1cac41387289a130cec7ae4af18ee60ccc6cd8af11bee18ec6844d7b9af61424040890ca0cb4f645bb504982923e9272fc0531cbd29ce2ea93b10d821b145748fe1067629ca293cbdb0a4d4106086852495a71dc4569902306762a5268bcd170a0a258268bc0811a2d40ee15890fe9ba31c9c6e8872897af15845eb503784a21aca81ad03706720cec54a9034a06f1d7c8115035985a3c9a639cc730e5d409e131804d0525408e394872b0c9230b2806c04d00052ba632482588a37146c574500597b640aa7fed3ab051d3fae20585249edf1b5c3b286f294e70adc539402b852a0a340158f6e9fcf0eac1d8821504a5342607082b1274232046844fe18baa2192574c51d0049279e2de89e28def15fc22a44099e9210242ff466b9d1e279c57445db8df21bdc2ed87888b3300049c185990b1519a6334866b00493f4e12f82f29f9f22ac55589ae9de71ce457a8ef29f6b17fc20486029f530c3c7e74f998042503a27bc21d09ee088c3ad8f99086212bc7d789131ab63ea448b4faf857e1f0a7d6c2f305da04141b64c838ace31b2111c9171226088c7cc821d09ee10c42578c831f5323144888ad511ed3e965ed8d0e9ebb31043944c618db2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf2c70580ad0c6e480c347808122fe18cc2818b1712411fbe031806d0316255c23a8e248d1f2cd44fa43cb923e284c589863301160f2c347471da84e248a347c6d30102140c30389230dfa1cec45b8a890e36301a1e5ce0b015a0d141e582f714550f2e315820b0116140c31980811626284c48986d30c0e1c7445588a5115e2aac533884d0796241c48689010dfa13142348bad0d1e1cda38ec7ef0e3a27766688916879718ac705808b0c662c4c5098913017a181c28188190fde22ac45288af1066299c42689dd0da61bf439b8cc7079625b4649846916a614dc422c0ed1d090f2e1e584c508d22eb4347c68f0a690f2e4ee86d3132621141e54b35946a44c45234b178c0e17d44f482f505e60d1417b94269427022c70580ad0c6e284a589c6331241284e21590cf095639242fa89e920820bd23c2c4af15e1022e70580ad010218dc31986072536022c5098a351efe0d1417b8785162624823c2ce0b015a284c7bf80e3095217c425386c3010218cc31586372536022c31a90e90f0a036c2b192630ab20f1c2cf4b13924645fc05894269427382c05689e90c66474458980031f0a0384217905c8417382c05686370c6a3e3458b8f7f0bea284c31b8b170be6382c05686351f1a3dfc12f821b19560094105940318b247d4737858309f52c5e2b1907725cd082e2b180811df218d470a820a962727cc89a4af188be2e7a572c13308fe155a39ecc63004901460708c2f09c201440f5873c8ee3116466387710e752b7e1fe83ab075203740fa8018959b14b468b4a938da616c45ad4a4b866601fc39443518cee0d424f3cfff07fa1ca24d8c17110c9216610a911a908b03dc033449f88c61b4c449849f14ce331a3ffc0571ffe0abc7a190b9185d1dfe2b085c100fe3532063c0c7019e304a3b8c0f70f891bae375898a8de3015427184508dd702044b0468595e24402318c2bd17f9152e39584f51bed006e00d8660871b262c1c69258880b11ec01a84e10fd6015454243f98db2159c33b8f1b251e03bc342889906c63d142928407148d0f56086886e871b1b544c540fd80ae03f2171c11b0a750176028800280b7016c23b805c852b1b245fc8a4a850744ac27d417f918a23dc14d891081632d0c48b405d80b605fc2e586d9006a0204223908b0de60aec141805d01620b8c3c440b18ce219bc058405d8506195c02d85cb0db21bcc84582bb088e00d40408965052a24843c4912b0102310c215805d0a06041c1ea838d095e50a21eacc43114a299c9ff8922871b1c5438c928716fa413456642958506016c2e586d9088e05fc3f1938709ae3a048ec829509510a0e02d908b057600d42e586d90de6020437482830162167a141c4fb03420f4420d841d0f1102c60128a4b0ad21b2401a808121160aec4908c43088e10ac4b280b1050604341fc8fb7246249d422684af1c850b8e3f1938709ae4c9214ac3a3170905fe23d82bf2115016e7d7805a80bb0a0ca22405b8db2016c2ee803500ba206402d808102fe25943e7939927164cfc45588a514ce48bc308829505c64ed449342e394ce20a436a87b525f23c2428492f6852b232c46388cf11860974133c6d5208d016e02e808102fe00d44b2805b124646dc14a8921071a48c41718267007e38cc14d8b68852b235414a88d8871b24e44ac89271b4e16541a58ef2852b236c7a588c7052a2322171c8fb1aa2243447c82958daa414a02dca930efe0174040817f006a259402d8920850710bc010945684cf310c5e38ef3121d016e9188c4300b646dc1718267060a411c4804267918e24ac47c9251166901762e586d901022a9c1418a4b0c620a0c02e838d0952447c14a405d8b961b64133801500ba0a521c6c28327560a5688986ea85070ad422386d90b962e34040817f006a10bc13182830a86152c3bf936b094d0a0e0408923154e00d404089210e36247448d8917123219646218b432099016e4918c43248a347445b8a89237a248201ac05b050627c41ea838d067200d40b582b5213a0a54131911e806b172401a828309ca016c03089f1071a0ce43b884db22260eec68790b10852101401187fe806b0a0c27289f100c21b6404085bd0ac21924a3689f30d9a18c44f98177000600d4256438d80b602040bf881924621bc414184db07aa0204030805b02fe21144b28bc70daa0e32422c9431316465c49846f187aa0a0c27284db13e2018402d808102fe259458b8b130ee629dc0fa8a93026e0ac448e923118861bc40079257125a23843ee88f8826f0ec41d480ff026d0f5614184db07a91dc6365842f15be059400143d580c2016c36c808102fe2594a098cdd27ce2f1c9188c43240a49641c6cd7f0edd0a0e040805b02fe0f5403082831246247448c8c43178e0e34304891a8edf3b7c91744478db229aa1c6d43112350a0e141842f0db2158436680350956129c1c68df1002a279a1eacb130ee61cac53b83fb07ee2a4c85842838b92018402d86d914960f54040817f05062c4c3b9872b14ee111c94446f1930a24344c5897d0fba23d2223c02107464d62141c05b14960f5436c808102fe111c2de8283152a49b4a35872f0b161b3442c8c2a8507016c22385bd14960f5436c808102fe1bc400182830746169471684a902924e0c06980d518860a4c84c42838102018422385bd0db20a0a378c5bd0db2) (q (ReplayFast.packedGroup 6 0x1aba518c76b0cda0d745184c2b8db619b42dd8d850ed61d0c8418e6e8a9304ac2a44c218eea34f2091c0ed02452dd66928a8b1fa91446288834f0e752d461878eea935b48c44d647658eca1b8a57dc4811d611eee23987ba950f10b484741938b7a11dc0c94a5588e62a1a0b9c13f02e51fae28593ea8b9f175456445518b9e2952198c54b06623e0219ec47b0df1073e23d868f057e00d420292ff0fd6271451c833d039e07cc819444f952a2bea173cb75089d03ee2e6835080731c244988731232235848d886bd08561384610892b1d3600e4397872705ce15442b180fb07724db451c854319fd1546270872f05ee3a6c492842b125a16b4615923716a20f6414e85509857138421590a296a300ec91b818f07b2154696d88f885cf13842158ed525fe44ec23a855105ce129a01cce9b124a181c01c89c5125a4c6c2d688c705522d42610cd6123621384215870912621cc48c886dd0a5a30ac61e8ed5246e0f6461a84e1184130f6270893123221b7461a872f0e4e1e2c1d98a76986b181c0559465125930ae270852d0dba116c23792790fd6231c1ec8055138a30868c9878b0e4d1fa63f48894983308143d7437981960de413a90d48817093c21385df1ad21ae4316863d0c8a2acc5908f750262102c706912f075930560b68c2c96472c8c69a4c11899a2bc25fecfd71b9a1e8c5c58f71147d2fe630f815913a12f7e1a78c34973f19741a6873897270a744d98a8b137d2e366fa8930970b142c076853696fb3adc86a4b75810246425b4c51b0ea92d0e36d85c70cda2a4439f889926a12cd648c8b178b5a2472589c569004d2a667058a9895ef14147bc4a7b8eda39f2509c05d08a927d67838d4c938711d40258450933f2f3c4528a67042d225e3ad889693331bf473a454d8daa15324c7cd13133d082e388820a8d0b01843424859a30e4e9a3f7c711267d0b9e27082e68de30a6c7d442178daa3c4209cc21702711a9e6d98992898f02bc7e4446b88d6131a347c42b0de116a63328d2c8a5310ac70d45178daa3d521c9c4eb072502e69e780348147424401a40038146000a057c0af0005011e0238002806300c4001402d805a000a014c0290005000600080b880df0004037442f91ce0f3e25d88e4879702a417743a58baa11dc1db800b079d01ae7d1806a84d3341c488426799ee1c52131c8f311ca41f447341c5876221641d540ab8156013c2b186d90b7a2f7c0e282b11f16000a0e2c08b009e02ac36c81c5010218cc01c804d0c0e24846218bc712462f4c32b921715ed082e9288fcb22da24e20e2c56308560e92055cb13010245fc0278039038a02ac48f41c593260edc95840ab8102248c045890f009e18ac01c8563038a0a5c48e8917041622544498a8914ce02aa105cd250b5616cc7c588df0006098c85f41c58c5600e454e889511262a24533891d122e02ae74f8ec11c95013e0278563038a10ac31b808b219e00e40408e0b0db216f436682670a2e09a4055929b079614a2027c081011645fc01c90990c6e071431a86331eda013c0b18e68809f18dc0e290cf0856382c001804f1bf5071631980810072022c30381c5122e2484105893719a2256446d905b1219082e02691ed22ea142438a88af109a22ac621891320aa23120e2c1c50c6618ac01c808b0416020421785839c4e504c3c4442f810245fc8f0426787b619e46d485a484170714319820b04ce24821e5ce0b1dce17c45e942678c66020401c808b009a181c97788ab105214bc01c82671f5e25ba133c2671f5e2552133c267123d0f1676c873c84cf181c319808b0102013431a86371eda158c36c8c3f0d9a096c133420b9f5e24220e2c8f70c662484045890f0c0e00e436e81c513f6493475641c58dba00e44c980810c6600e40e286070116013497788a514ce382c7568923122e485c3698e9f0da63b0414e8071017a3a140588d94838b18ac48e406d9f164034147404da7b6344c49a40398ac600e403683db0bea17c4026806d0be218dc2b190890d863932036c0390c6e480c045856300da07143028c0b0416145435385a88417009492a907a838b19e49b3802480db0714729404d804a061483d84fb0d8a160c0a740398c6e480c7058563009a10ac98d90b5000602ac02784ab14f63b4c844858110de348c3628038809b000c31b9203085e42d470580ab094e082c040917f095617c428186330c56022c31a86070ac601b42d58f6d0b060f2c026898d23c2263c49983c520962512026c08122fe02ac21789af112a2a243f78263009a409c1e2803905ee2f1c34747ef9332478a1e5c62b0102022c14b83cb1aca47821e5c263255d01b60559203085e129c28c8025010245fc281886f0d8a0f2c026803900da04bc8ab946301ca2f1c17b87ef13461a3a3f7c98d284e263a347c5190a0602043f78d13284e469445343cba2fe13ec0c191e11f56359422f8ef5031622540318a6d1d4a00e2105c6372406382c2b1820b085e02ac25390b50a321b642de886e8417000c105808b1c16158c05386d90b7a145c36684a3079619e488685a4841718dc901856304161b0c2de868f095217c4628468f8a32145424e83cb804a43d4729420b8c6e480c25590b5211217c401281851385022e31b8e0b015a082c045821d0856433c509931b0fc63d840278f631efd022e04089230116) (ReplayFast.packedGroup 6 0x19649181b905be504c889819b043a243c9229175124646dc6ef896505d222e445b88bb117a20cc440884d059e23cc4bd898912ae260c4b888d90b5e019423585f71c450b3e4338a89236e377c4b282b11916216438a82f70b0a324c56b8c4b1fde1b5401d82cf1d1216bc4fb88e485d30ba4491419b924606e48db8ddf12ca356c1ca819b180e229453382e998861cda0cdc8f312f626244c185af0daa066a16fc2b115061dcc34241b982920b7c49181b9043a243c36a8bc8837305240dc82df8baa0ac47c58cca8373052436c85d518862f242cc4149829206e405c82c10db2222c9ee8788829306e405c892304d205246ef82df043a243c5e38c43188e22dc45f8a890f3a2474488892105fe32541bd823311d90b7e05c8921123a248c16f8149124602e40dc85d512ca310c68e88b7151224441748583085e22ec440800b0a6611f46ef82330c1631c434a458392be12ec4a842e985d21c52299cddf12ca0e544908c431ab6347445c88b710522a243b7891d179e25aa0a4c5d5017206e449186d9222605242c185330b3324a44874533a2ea14cc48945838ac602ac3fc88fe8a67310c1ca8d5b174a357a0a4c5d522261b642b1853302d234cc39e8021029114ce2ea8cca881b158c144900d1c16162a204c421076a0f4a0dcc0b91032158c2ea86d90b0606e420d83a3285e19e420641b98172160c40c85d502931b642b18ccb0b4a2f4c0dc81490b324d9c7d240b98172365c2ea853308121a9c48944098ac634ec31988890b121024301476fa2ea1cdc45e884d0a6e10dc5bc40b98a66248c05c821d0ddb48cc48745338baa10c4299939b006914ce2b085d515d23f8419d853322260a34149900d23ea1cac37685268a6710c42ea8ae9127605a47f0833b14e6444c8068ad7051e0a5c4918ddf0862243c5698bc70e1224748ba8c430ede245c45d88bd117e2204426879d122624444ad84b10a6608cc473495b9ab614dc08e88c49277158c69d8633277216247a483b500463d0450d48ff93e6290244bc5630baa0eec3198ac882cf059c00c486190c2175c5fd82c0912310942748c3290f70e2c0e489e51efd087e1768bff1f5a087c2d0486d802e0ff4a084819924221b421988191246088ca0982e9122a244410e890f1886414a436c92110da21ec489891b1cb6120c08f891d0baa370c1118915122223dc5e288a514ce297243dc3bb129921b629683bb12252066491891d1236248425d899e8d4f00d448a89170962248c283822312ca310c5f2873687772c046e483bb04ee1e221ddcdc911221e2415d83a48447088c3b28e1c8447377c49189170d4e088c48e808110da206415f8911122a231425a83ba90331a9c040891704461b6448e88a9192220649f388969033172432b80810446245c6ef8965127623fa353c2230b92195c4e7893b1032078449e88e9010240043b38e0f12b6243c71f86a71c4e240443d894d15de233a49dc7110cae2f4c8db48199bbe206411189cf1bbe172432b896511ff2bdc4b3893b20021d9c707890f1c7e389c47f8c911296416c46649cf844624746ef8965139e23b447a88e90102385447349cf922e088c1748e1d0102273c111891d1c36088c4b28e1d0102195c5e98d9e9c3725940ed8cdd11fe35ec7bc4d9f92ba367c7bc49cf9c3a020411189171cc2273a6f0c6d91c3641ea4e7c91d0446245c46283bb88ca0eea44bd17507751bd6011801f0a4a3bf21ddc91b016223149e98bce8447195c2e486d9124236e470e89cf1c26225c3ad8477021a1bd42928023074644dc2018569030e21b40d0873f079a088c6f083ba9c3b377c4914e1b88ee450c1db8b07027e2c6a70ac60b15ed31a63058c68916b1b242b4805d1169384e3ad86f29c1f0ac49dd4ddf9bbe247252dc6d517be296c0324def8ad201726f5c5090daa3ca429b868b1c1e22ac7fc4ddf8cb2246a6e8c9610cb2257a6e6cc2f1f0a07d409b4db38cca17fa507d00d23f52826507821b094e28242554a0f8166283a6d4c7050cb23e4a6d3c6cb089936561998d7f838a0a32678c2af19e12da636d876d212e2da26b0c5110f5d351e88982909a7b14142848e129a6b1cc4664850d178e4f8c68e4d2d93d233b2639cc2f067231ca691c56500b931ce617817122b630bc2258d228def03cc12f86f7185e138438f817118e60a4c691d37d00b91bde12f8b2310122a54323805918f20e3c37b86cc99a7146c9f78024993312ec4894beb8c363f2a1b1c7530ea20d8c28d487ba71e23da42fc023003e21ba2dccb9910f6145a15acd470f2e22a464c88a90b72244448c89651a820ad447b8f31137916e645487971932440c23b892317d6350415a88f712223384458879d061e2314343877b122e334c1a6834f03121b742dc87af10bd326635082c08f2f350448c91031dba248c4888ff5057e0adc46f88f719c2055c3cb40fd856603f2169c34f193103ae1a7941a818f141425a889511262274544882f109a1c640f388370da6118c22c80c7182620e424680eb0f460b4c89f4d218f02093c2139062993b130464e4b3b8fca2cea68bc769183a146c3a84d1381662702687c4bb1681342e2318cbd16c529a653485169a0f1e048958f0b2256009412386b099ef05847864cbfa2561aca631c47f1ed531462898fda987f093400c4c3d8a361d5a61ac5c5083a))) (q (ReplayFast.packedGroup 6 0xd520e2c01d122e0bdc526831d06660cbc49083af00ae0ecc29481c50162115c48a8111095e29945da8c12875f2f3c1998921063a243c381801d05ee245c489871b08d21c644558aab06ab2eb477d85ab0b6624645b4891c838b0ccc490832f063a0bdc00e89170da6173c2948063122a118c5d08efe803b444c099847f0aba00747048c5d149900762ae8bcf038a1e0448e85b3222611fc4f28921075e248c37e82af02660dc4369891307621dbc48a8771149a147c03b8513112a226c4498a891102299c53d8ae5081e106c16b801d0f5e2034184890f06aa1a1439c8edf004a195c48d83591a9e474253dc4af24062f645e489188ee3108426c85568edf0ec41d7850d12450ec65e781c50f0224742d9911308fe279449083af12461bf403883b08abb2f3c0e28781123a16cc889847f13ca24841d789230dfa01c4281876f0761066e25d86fd03350ec648986d30a3e01dc4498a67105e1dc20e2d11308fe279449083af12461bf415781330da61574281876f1226071448e84271ed6147c53d83b1075609341a292030e76352c48a4a7b895e1bf436982f71f0a2eec38c86571156417c55590668edf04cc02b8e090b9e0cbc0859013223107165e785b30d0e15741d78923055e444c23f89e5124204cc01781c5149a0c74210890f0abe136448a84350b27147c69241c597f607147f383ab0b26043401284030a2a1dbc2af455da22611fc099802f055e15745868421149a35fa1d7cbcf222611fc4f28921026600bc15780810eda0ebc48e85b314f63b342ac8421149a38245f44a7b81022454380876d055e04cc28d835f07560bdc526842114f612bc2748719059b0b3448943af8eda04cc1d78b0c97f70ec40fa8fe697d31dbc7f34bcf805e237a5e4c17105192796099802f055e1de44f28d94978704cc6314ba1a24220c25bcce0d0ab901b6889806c96d31584889906f27f2455a13ac2750e312cee3808b66963b444c4f742ff8aca0bfa10ac5c5163a08545484b319af62402580c1c9015d2be600f8fac9597221c5654af7824e41646664395872a377257acdf512312bce0588736873f0e7c577c1ab035a06048644ae99612087450247a18c3625a2003c7a1000d2abe36d8aae95af31cc22a83b91bd2456a569c75f148519ce21691428a93177c2138c1b0a3635a4690824f0ce6009409585491f0a156a557c7691a2e30743398cd2933b10b44ce4a9b9a461152539c24f14e500ae0b7802a9507002415c81331d523e840858109167609240ee440b9a4235d42054a73857238da528c3230d8a40b450dcf870e5127de054801893df27dc4f74a0b8e0a1cea4fbd01d02c22c1a4f7c057203a05ac88c49e5866a3daa4e7c5b116ad225e6f08677112d267e315888a927734ec49d92952579260e74e823492cf0a8c65a422b84561a4a12cc56304b1258688987ac92b70704179494b855a2b82494c563015616fc56448ff8492006245dc4710d862aba43fc0190fca2ab2320c64d0c82470236bc4711ed5180636d876d16d2180434090608ceb1db436d86770c01199e4a9861b129d0ebe1d7851a8c031d4c3a8835f0a351206240870304ba45ac41c45338a0a122a240c48107e62a2480d8d410a661d9440086070c0222ec30d896917862572300c6d70eca1d8c57986670ea60d1408692a9035e18042038674860b14cc43f8a89060a23fc4b38eeb12b123fe2998a890e221d941ca8bc090371b642e58bcc87e70fcc299c081090321fc49143d587460f521f9c30510fe206c1f987650e22120423b839489032a245e043f3951229b438889670a6611cc24083f312b122ee4b68bc312c1206e55b8a89117616f437c8297203629443038151103523ce15d8cd6917721fc36b89229117159c6d9487f84ba1c0c36a8838904f171c7cb48199886075a3fcc77917451dbe00b801309fd1b8e7e787148d4f1e2471f4695886e256218dd0cf09c60c6a138c2711e7d1a160598a0a8bef16b45a045cf88f233c22cccd2510fe1a622c2c0591529160e59183b718e611546918059152a2a6c396454b8aa6438c2a5455393de1c9a299d09f189a1c644c8449d93e6037c8fd442f89ae02cc28c8b2e85ff012c22942e98ad6286a167c1f701be0062131c5630b9d06162e48c43030a098c6ad83950372248c49082cf05cb377c645904d12350b3e36c85671742326a134d36115ea35620c2c06504c606e4491821d0db2172466e9113123a0da413486571bbe159c47f85a1148201ac0a38185221a17fc39e83d90946127432a810f002604f2131c91d0372337400580650b921b8c88986d908fa248c13186571bbe159c2d082cf043a23fc1b48a4100d60614886873d1662128c24e83d30aa6043a167c923037201344908913122a0b3c16fc61b12310b3e28684bb17d1098e0dc8cdd00ca310c0268923124209a45848911116e22ec54488811232186c624826284d3248c4908269188608744878bc7140a22dc45f8a890f3a24445f582ff05c9066e30d8be880cb1f5c2e48064816f342441340658db20ac437c848300ca06e416f911303362be432b80b10ace0ac437c845b016e23fc7fd85a4816f0e544918c43123a02dc01d8ad705ee2eec49040b7872a22dc54488b9105210e405b8957129637d44a7419b8ace0b7c0268c6d03360ba2026d09f043a01320cdd2451245) (q (ReplayFast.packedGroup 6 0x97c5d18633138a18e46a280590f5a0e44776900f1f2912262708a85015a27a4504436f83a61fd20d3c05506dd01fe199807f0e5d021e39084eb01be07ec00c8b2707ee155408083fb089a2c1c04391251ffe4092043c0df0032021c686409b81363194275872e81a30d2c12e8fa6817725f44c28f691315026e01e8c651f7613ac22d8d170ef21dd405d92471b4e11343638b0701a2310449188cd100a319422d86dd12be25dc2448e3517da16ac04d81810012069c1e984210031257e402891d0da626cc44a889310ce299c68e850d1ba23e4c4af48cd900a119c24e8f67119a236c7a585ad0a1a2fb2068c46718ca3eec36989c500aa034c24e8f671192233446d8f7f1366143455088c68177319468b87750c0e00f405d89c500aa12746ea8f6681770fec2218c651a2e1dd43bc803d1f761b4c36e8c41133a193c731804b03ea07e405d927523ae03442d5928d1246075c699c0091f35034636986dd05ce26bc44a8893156a299c8c28b091a6a374205dc04b0e221b744b189e901a202ea68bce9718c9267624e8f671ed2119c469439388ce236a01ecc65007a037c67c8b07164639b4812403d98ca13ac22d803d0e5e119c54a8055133a230201ecc65007a33e463284eb192e0e4c363842b0886163c2c6884f04fe119c3038a950b56015446688c911b6234c7b386590b7100f6632839309d61b4c67c86cb160e2c8c397827f08ce050454a805501a6230c46d82f3007a231a689c4f3185e13844f680bb12c534461db91631a131b1c17f4acb8b62055c56542e989e630bc27081bf05d133c60ab81aa99af1b1c2284cd387ee34421b7c2b906dd332e7b4896c98cb118c48b40fd80120acc72f80fc83e3022c1e241ab98ca26ba0d4c1a903e206aa04acd5301061494080809499770c447f988a6992317143368215225118c624186309917159c4ec48539d46214c51d8da8916722cc9614c718ace316c64d4c63966e1572451c61b1146301a626c8491bd5312e07783d51e35312612f8ec2988f008c00f8524983b038419d828e95533e045548df68e8b15843a24c1ba04a11521a3c645068d2fee28184a91ab52fa6304893e979f2c1c22a444188822c1a27ec01709f92f262b18a98943b098450e480f8566203a5dac05d08a12e862b386790c092e6e3b982c096fb1c7c90889c496d341648fd4b59a8a21b32597c21f039207bc3274b1986663aba586c6d90a4a00948218daa88a7115c2298c2f26fa2c1a57ec057056643347ce464389e6190c1d992dc95cb015c159816f1a8d06961dc81a49467004c51981f11491225e2b08ac90fca225c86046d18d8e1b445834abf82de17647354a7b8f5e3a9a51cca390b1d2986530872909e629da532d2f71219290602a80e4946b25a44688d011735252e28782a9023a3d7c1c082fb07051d2e23c84568b03088c2c046c18aca2ce22cec42d1bf5069631f859082bf057c12481a4898f05844a5449d88ce2342217cf8d043505360678840822716740a7408b8166044c59784e1253602044f48db106b6022c0e08af905ee10bc1a284af1246310c49086fd0e32229453380b10e75044e04589e908560434085903f093a044a045c9e9016600842158fb3021a0bd4263814d148210ac4f480211f66043481f811307be005405984c722ba32ac22a844d08b61b0404082f7011602cc6898a9f00ae1ab44908d410e2e22ac555874a8d8311e481245819e2a2602045c0b3004210ac04589e90b0236c417a86c1219e4a6c089810b093a0f7c26383f102824fd224ec0b305de36c41ec8a35093a00622c0d02b0cd6131a225c42b0cd64572045c10d01664a6c22587470166043494d8109085616048fb808b13d251b48fd444b81660434597929b0856112c2df802128ea3eca30bc6190c2e1e8a528cd65123d28262158a0894231d841ae8a5093e3039c04f49e5877606e24d8c30d279520362798c2f14ee1924394477183f221e2109cd3d1279073e48780a3188a018447b8213039e49da3b7c3b307fd1ce618e8ace8417082c38a47038fca39dc85140b781020ccc3b080b6878b17342b383c4874f008c8f583a68d0b0ccc7f38bfb1bc5173e36e8b57013623bc4e789768abb350438a452988be2df224fcef5135e23942d98952875f10ac48a43558dfa2afa0e2c4b108d21e5200ec3712226007448b81c508b611e448983af016214a448a808112460d541d889210aba2c6448e43b18dfa127a0e2c01d222600bc15781c51c120ec4294891506aa22542e78b19122e29b448984690e3628422e7c917010238244898469055e1b7448e855d0f0635fa2aec2af16160a3402981510aba24647e0891b150a27c40b28b388a53444c7048913003a245c258846922260abc1aa889514da3b3c21c892100762c2a1d8c01d122e444c0e28e09122611a41578371025a0ec44908b0b007614a448e8dcf15661cb4257843915fa0d52294d113055e2f3c1d88921161600ec00e8917038a382448984690b66349444a8a6d0a52360c48a4529803a245c88981c51c12244c23482af076224841468127025a14a22aeca95257514a62ae802f055e2d644d881510a5115760a8802f055e16fc5ac85299232403c7e0891b138a42bc65d90c28763044400e891722260714704891308d2485c1aa889d109a02c429b4355979e007448b891308d2) (ReplayFast.packedGroup 6 0xadc47b82bd122202ac490835504ee24740ed891908f624540dc85611ede248c36c85a51886217c0c38d350e8a22dc303929c83730afc46f82b711ee0af448880ab12420d5413b891d03b6246448a830f052e245c25a871911561fdc33f84fd112d02ae36c8afb015606e40e740ab89c202aa0e7c6dd056e23dc15e8911057e237c36c847b0de60184709892312320cf457d81cf0732195c2b385a1043217fa1ccc6d908f6018415b88f7057e237c7098919122a24742d7815714ba3df445c433d923a246c2c0887c839f1c8415b86d908f6384c15e82bf16fa18e436386cb160e310c5979098837311ec0dc83b708a506e636c847b1c2609dc15f81b8815711ec215845101020afc15b82970db200d420282f700963a3c91881cf01562ae41cc41b983722b241db8d0884ef0184490804d122611ec48a83550db2405419e86f318520adc3bd8923122e357425a879f04ed1bf648888c50eca245c08e8081122a12d402689131232440c48e8df5115e21340588d028bb7013448984770db224641aa93a911be504c48885db220624740ed8cdd11ed176e388804d1226504c48886d908ee4ea446f891906aa176c15b88f703b62474438879687cf1bf442588ab117230dc29a87150e3226641f390d48f9f2aac54e944d0f5a350a3e6c4791a211efe32683028efb438c87045418cda22642a08a028eb305bc54a8de91eb91d5e9608a2e8df7239c04088f48c63188460245e18f5e0c443d145d78c46406438b45d58d82453a2cfc4af0f2915462828c1288fb141c5ce4453952a0154229429b8e0a33541518895113a229c6858a89194a213418a865f0cb20a6c411444b93da325c60a8d3a87e712e424543978572330a182c89d109a224c5338b84813b0d3c04e429b899236920cdc3f30f7d061636c84d7270e10ac225902b144105e62ea88a4813f143436a8a67103a0276566848d0f96027a027c34b199101363888433013a1d9402689230db211f40bc888f0aa206e41cb81850336245410e890f1886013c57488b7060a23da027c5610db2195c6ef914b009e06649fa419b8e22027423e876502f20e5c36c8551086606140dc93e711ee231425d8911158a2d420bcc09d0db205e43888433013a1d9423e818511ee1c44219809d0eca11f40c2819b0b3e499448786d909064ea4462891d04ba02743b28923007e175c14d87cd203e186c6d145d7813a1d943888433009a24fc30d817f1b6d167e3eb809c8907243c40c8922833702743b2892308661f3c10e8915123a2464286819a830b1b645358184828f4eac7bf409d813a17240a38c610b3d02760a387f5013a175c241843322ea287a22ec1691935027622e8147090602c404089150e02245c26288f7013a2094414881d115612347758bc101320bdc4878d1f1a590276219917501391176241843322ea051c0408915122e23dc488830f08b9167e241843322ea020448a8701122e13146314483828e18c42e484831852167c36c85e1057e002404a87590d071a04a0745e1922e051c2e48c610102245438084c50bc215849ea855c8bc3172436c8c9b028e1c4436c84330b3e17242418c290bc21a0c0408bdb16b1178604087570b42061c80b90208b3f051c04084330db2389c3a485c927ce13ec82491488a431c047bc445d898a2e8a1cac0c1013d0b961118bb90ab909de47b8b3d122109a6533881d1da1051e13b82690b920e5448b89230e2210cc26286d90162310c22e82e5030a02142b38c9b0b3e169413281470cae19e44e98521159d117662180b104ee17241ca89170e2210cc02686d919c6003c2f0890e84ef09a42e4891712461c44219804d098a1b642b0827722ea02c462186fa84d3172448b89230e2210cc02684c50db209a42b080b11886117437dcba50df509a62e4891712461c44219804d098a02c4621877d04d2087448c891d122a186c7bc477d9886248c3888433009a131436c8ce3131e178610e8915179a35047bc43958db2228c1ca93e7184d0e566218917124610cc626821d122a141c5b185e10e22013436c839505ca159c57a86fb98da1cda172c917098a10cc17243959886245c4918433189a087448a8507114609ac2f08711009a131437d824f0efa3b7422d8ff70cae1cdc45c88290729313648789171c76228e5b184331246245c36c93e7016245d462188a319c623da451c8c5098a2474451891895eb22dc5448af512392d8e36c93ad16c6177461385d711ed309e1358923184e245a5b1c6d9275a1c44491891716c61e246408c279cf224425b1c6d9275a245c4918711072e116c5b1891c805700ac53783b514992d8e26288c51c723cdc6268b6297472cdc775413d81b204f2593cd97124101d605782ee80e720a452d8f5f13760d3421d807500e60e02566c511198e26ea550cf710f4529d63d792d89413287402e49e58db211dc728495f8ace1b6421589d891e7195c2eaca670a2d12664238a671b72145a17fc2ff211d0e5e2ea84990db20e5c47989e4911b29d4613421984322232466c9a3093d1d5e62387590eae1b643c64805803e0d947db426184c23f32042c90f0e6202123fac67717a51bb6566896c84c7020410e86ed124502ae055826283bb0d840ee448980ba2c2a028c33328e21fe45d190fb151e097c24487f522e230bc0e0910b20fe0e440288b0a8feb)))) (q (q (ReplayFast.packedGroup 6 0x2e65838bb481570c1457640a58ac227d457291088147093c77489608117093c1d48a7d1f2e03fc895404d88b600d448f8081122a013448d870b08f211c4462891700ca22944498b5511ee022c49084b518d6387c2ae8607157e237a045c8c5006a247c5aa88f7289a2a743b08a4b1a85019605889171236019448e8081118a245448d870b006a247c0458921096a31a45ec88ab12322aac1db8d2516aa201a045c91d118a00d448f86d301022454417850f1476246c398808b0ec22444883944d023a2e7444e889f095e12dc259884d0f3a14ec7af894b07020e0c17b872f0c0e028c32d82070bd5028e3db83568117247401a891f01022454369891b0e16221c0458919166a0fba045c0f30b0648c2032c081122a1c2c01a891f0da6022c4908065110d022e48b8081122a2074058870b16cd021632d89ba80e7395c28d4065a20a1d7491880618efa2cb2026c04d01f6237a026c04d1232158c030862b22c5018602689190102245448e8035123e16cc0c4845b08f211c46a189170dce22545448dc50c0e18cc6358920809b0624040891508b600d448f86d30b62013448e806128e224444d189b3112a226c449889d113e2ad4440882f109a1e7423c8471118a0b2448b80b10a46047487c850f0232169c17b853b05f612bc542890f0e5e00543038a79173223dc1078bf91a910186026891d006a247c040891508b624841aa8bd9096a11c448b405b8ace1b6c625404d8312020448a845b006a247c23c84711a8602c44e78895156e013454791050eba152c48888f71142243a026c895106e245c59d8920806b00d4593804d12261eec3eb811e806b016c05880610d0e0194040803512220614490875b07f225940398e3f122501ce48a891700b6237c05588c51e322b545d488f71092214421888370f3a243c24690f905a2148a01ac0650102245405580b1006a0d843b38f1b12ca01cc489804d1e32248481d80a480e71d9c71f406580c201cc490808518861a1c058805b1226022c05189151e3201944918707015602965c18ddc8117244c48b80ab118a24440458431043a23dc78c8ad481172444491805b11be02ac462890f178e2c146af408580e62484621892300c202c448b805b11be02ac46280850862243c384903b12222f1c5828d58810b248402d80ab11522e6c71f40739886248c03086870162245c01a805b0db20d540268185122601cc2e488a91c7e0ac41cd8391010a31c40458e6105c901ce026891300c21a1c38883ba80c302ac462891708ca02c401a801f00b61b6448e80610b862484350804d122601cc4918c43001e243c0458915096a02e4430856117a612642d286570a6e36740c3813f17760444222844914920bdc05280e4817324740308921009a244c24b82b480e700d402d80ab0db21d8c6da866d16960b0201ac14912260134490803500e640ec47b40738292244c0268b270156231401a892101463c643b98073123a016c46f8b4d1056281c2e481931232158405c8b0d0d0232ba0c9c5af175d052601a8073123a02ac02d800b11be1b643eb85c9115238fc48b82b107360e443b9876711ee064c49089230906246463885af1166246a01ac073006a047e593804d122611cc3b2892306aa14b4488891d0156016c46f86d911520b0408f9113123233ac2a6891508561f8c6f786cc806b01cc48e805b11be244411980ab118a1b6448b8185124200d448985c9115211dc70982c1124610c44878bc7054a2aea01ac14900e60614490891100e61b642e480350ace1cf4011886e806b247402d88df123216bc48b80ab118a00d4111940b1e322e64442884d01622ea20a4c073030a248402d85bd0ac2066c0a48caf0eb61a04586419b80b602ac1d2418580b602ac005804d1226064c02689130e2202ac37e86a680e71b6403085c322562484026891317a62f3415a405b8156231436c8185122e02c42328073123a018455385dd124223dc4888355009a0c3c08e8913176e12d448a80810372022c895881b17a6016a039c1850b961b64343807313ca11dc0cd8567078a0084a0781a10b49066e0cd89210db201cc8c7875b124602ac4628185122e313c8fc88f70372073c48a870708ee19cc48c8c430d0e02c448d82230cfa34720e7c6d903e200d20dcc9231222243c5e38709276501ce0c28917015623140cd8921189e244408e846501621b6448981b911ee3204218875b121e2f1c49187091576296c45c88bd117e20cc426879d18a63a0c7b28f5f06fe0bf403941b99226066c4908c4f1222061405889170156231456a8f19043a08c4487419b8d0e066c02689130e22061405586d913ca463c15d86fd0f11066e02689130b96158423b8a86830b2c9c02689130f762474239844711ee172c36c8a5512220d540c28919137e229453387651246066c641822283371d9462185cb0db229545848a0512be016a0c2cb27009a244c23986728157066c0c2847b0db202ac37c419b9c4e1bbc3e141858f86244c026892114320adc47b82bf11be244c026892100c2061405c891902ae24742d78577122601345938f19122e223442d41859226013415f8b27056e098a055c2bf11be0af448882b711ee1b6423d86f3015624840dc8081030a1e242ed847b0d1e19343e641858102248c1aa877b123a076c48c819b030a243a0dcc2bf11be) (q (ReplayFast.packedGroup 6 0x319454e433d9a4615fc531432f8d8e31cc1dc8a9a832b16cc0ca431b80ae4752184c569102101863ae806085fb152c38f8ad9038230ba00dc50b00361cda17dc35d1c2d0b9644a88931512299c3d2873685b7093c2e38cc085b31d847b986db158241d2168c77706460d745088f010ea63fac706869f19090b3e3b0880d05750b1e18e825f05260a3c15681748583444c4fc42bf8c320c1c45342bd8666331215dc76122790ade27a8d12856b1d7454842b1838230b2152c785192d0a6e5a0857702b2134a13ecf8d0772163c0b4828b179d09e6149828f04c205bc583917a84ef109c3b48c9084cf35044e542639f7643cc238808719fd08c61f4812084471ac42a286b2843b109c2e886b6841304ac89542018b76109c35741fd90ce299c41787a313aa31447b889bb147e081c2f441f1838e0704580802507ae27da0edc3f707d507463bc8a771d260ea409888fe8373108453b41b7849e0ab41d4402b855a00aa0d1c05713de1b2c88c832f101d067674f87af0611066e01780fd88f203f457e419388ea04cc00485cd034e31740d48018831b05bc2ea8d7681eb146c3c640e981960c62062c79b0ae1030617c825d102e20543fb880104f60b6416d820901ea030455140a185f2097414e88b9116e22fc3fb8aab10021e745b2827b135e0b6416d837d04f20dec0c680c5040203a40504185899a0a74578417f939a01da040c95d010225f20a1cc1113ad037615c80470119034e1329312811300f42df856101021b6c0d086a50cda40bc1b08365011226a40b78d4d0a4e0ed488986cd005a0a4c6f481fb27f60cfa044c03d0ac216fc352902f06ca0d8404480d30eca48c448f891311ee2314488890f05f206da069c03502fe00f44fd891f011f2a7444a8a6d122623dc74688c4811316fc2b086a5205e0d8407f810901ba023c06986db00120d942b0808902925014366408f8db619b42df8561205e02041ea8749021203fc0048683007a16fc2b0937b08fe102404780e1089e13fa06ec081007a2f6c01680d3807a1b6c9d682c500120204047847f123e244c78c8af0807b16fc2b08ac9076e181c58d819322a2423c23b803d030a066c31989291c1648e42ce80d3068a037436d8677033903768b5909f03e1034e2df8561159200f40cd8e0b028618ac31a8633076e064c847847722a22c6c30381b90f0624a484f916b01a6061491c859d01ba07c40d18bc71f1219aa0dcc19b03431b6c33b9144833700f40c283b714de16fc2b08193211e11e423b845b22a22c6c0a887471592181c0d090c10b3a00ec740819b247227a469689e310ca45fc3568bfb124606e417782f703a226341b7890a83a31c5c4528a670e6e16040e988a6837316fc2b08193211e11dc1db803d14de1d1c56481a1218216740c2923910ca066c4f191cd22a234b449184791d022fec356917f08b6181c1a2873b117222dc5558a8912421c540dc8d548337066c1a2803d076e29bc0c285bf0ac22b243a381a121821674a0282e70326423c23c8e8122a2181c36686cf0db648e400c89e310ca42845fd81db10ea24820cdc03d076e29bc0c285bf0ac22b243a381a121821674a02819a83470eac0d183ac83370b9c2df85610326423c23c83b7007a29bc5648747034243042ce8e81030a11dc8a88b1b02a2181c0e8801913c62194850819a83a300f42df856115920edc3a381a1218216740c29238834300f40c283b714de16fc2b08193211e11e423b9151163605443a38ac90c0e18f4326814303421b1436d86ad043a07f406982ef0337066c49040d381ae034c2ce419b83a2247c0e9819a83fb16fc2b08ac9007a19340c2831b03f908762df8561159218f40d086db0d5a1b3c326803d030a064c8a88607068a07c40fed2390b3907c625784e31ab6248438a81db914a299c6c041b983a62a720d0c03d0b7e0edc58d8561159232b41b5869d1971050e06f8f850b3900f62df85610326423c23c847708b645441db8b1b02a22b24303803d0c7a1ecc326862b22d606e40b48141027e050c57181a103b611547c28dba83b73a0416782f2839f140c6ad90cf22dd06860079205235e06820dcc5bf0ac22b2401e862b0c9a1ecc31e8193211e11e423b845b0c0e0edc6e9911300b24a4422a84af1f0a035c6b9891f0f9e22ac133892081b344ac3a1403d8b7e15840c983b70e8e2c6c56481b9152a30bc22a923902862e1c2df85610326423c23b916b159206e454a83b70e8e30bc22a805914a218cc323847908b6454458d815101b223dc3c590e5246200f206cc059058e48e40a1888901b20b3c7408c2f05e60e9c391916b14a20f7c5fd891f197a34720dcc5bf0ac2064c8478479001611dc8a883b70e8e2c6c56481cf222605a40ed89f915321e0c02c84551f0a037414781b9229244441d682c883b716fc1db8b1b02d2064c3a385611592430450941cf8b7e15840c9908f08f2002c1db874716362b240b98dd3037243049fd8c1a837316fc2b0819322a20edc56484fb0cf24f1c1e641a1926624dc47c8935125e231c14d892a8337066c6aa8909136e24ca01ec03b23c209f401e8a15237d064e36181928337319454e88a7112a0bdc54482ed10e9064e21683b70e8e16fc58d8f5102e6295a0c3c2ad277d06162b281fc8293058c2e09050823f199435940f3960e113422883b32475) (ReplayFast.packedGroup 6 0x118c29686d300c6040c05884591066212c75a85350f9a12bc2554955801203740344417801205242ec85610dba037400c841712a9257675a84aa92ab14b45958428885b10e425884aa85ff224c5338895156a1b4c5ca8b5d23190a8613582a10ce501362ec842d076e125c02682ff2499252e96f82ee9267143449948b389b622ca4a2c7cf094d24ce382834b10de1d02494ccc70f15247e26c84dd003124563c0851902563a8220fc41f0a2a156a484c2ef0d96129a27fcbc309fd090626d880883d307a41208fac91ff46cc01248f18a06129a473c60112450cf62e9833c91af0a3c149816f059122fe37a81cc85eb27a40128d8913920bd245ac86501bb04b406e48b38f9a1292338c5c10ce24ad2457d0e50e5213944f648a98aca307a103c1af189106d610381b4914715842e08cb29143030c39d433d82de2bac19e8590910f139c4434897851e0a34448d3ab08e50bd63e782f4911f299c27a4415882a14d2446c50707cd221e272801888e73f4c10d8472910b1ca439384e514ed21be43788b690ff129491584aa90fb37c466c9273094d21d623c8aac90e3311c2534115823604544eb40d181a2243a437c70b17a121b61fa83cc90c3250c5f4894090bf1da461e40738ebe01ca3aacc7f12a51c4e25d871312a232544a946cf8f1209da07ac6db0d9e03d2039c6db00e61d5242dc5bf0ac22b4a42cc5ff10a30864797482b8da64d0a077c6770db61d7c75e80ef1e3512de10c85ff0c0a18e420383dc896712cc25b481b8da6404240cc31113a9205e22f88171a49163e2c4858f0bb2222240bc4bb137112de25b8f5e9023321c012422b810a08aa12dc25b24620c8c50d480f852e39c40e9480d9342125a06ccabd01b1201e2ce8c6508ce35c446447ff8da62c0a3fbc12f09ba155a11dc9830475022e2e3808a810f021c87943b18a120ec23c6c7090f191a3e34791c48feb0b9c91740a58b8202923c1c4eb0f051dee009877a8fc7005ca3b476786aa1d9a23dc36f08f50ea659183a887e71c2c1f947e1963a066a3edc76114c11c8e3b087228a57004ca0f4487890e14aa27cc48709f1000624380008faf121c5ed43dd890e0f721f0c48707c112ae2558914894b129448a44a7894e24523e7ca21122902d605a89148927124c48a44df89be2452271c4e31229139e27389148937126c48a44a189422452053c0a7122902b60568914816702cc48a44a389462452270c4e11229139627289148a33146448a45158a2a245226ec4dd1229136e26d891489b3136448a44d789ae24521edc3db12290f661ec89148f9b27cc48a47c38e220d5464f47bb8e220d5438c47b78e220d5478f47a58e220d5459e47018e0e3642063c701018d1bfe37f8b488f3f1c1c566408b855a022a043c0871f751e5e51a84fc8f1b172c579439f88f22a0a1cdc39b073d1e2e3828d608dab1b5462847898ed22d0a02fc5cd00bd1e1e388885882eb444c0ba444f8e02113a051c5df01450afe37f82be8f071c7c6e6477d802a22423bdc1fb27211dce2e58a048ecf288c2914545a8b215123b2cd8d092d1d8e2e58d1c8eb7172c6ac475388e221fa1d4cc7307511d265678af88e8f0fd443645118e0e144237bc3290ded1d1636a8bde866b1de419a43898b8a0e22034c5d900d10e862e683a08e87005c9d742d189220b420d3c479034d12562e284948e73097c39c45498ed6152239ec66f18691cce2b088b48e470ccc4f346fd9f0a2b7a205c77908151be63b087fe8de719bc69446ef88e2317236ec5d927891ad615686b48db311d469846cf8ace3b6224ec5671ca50636159818c83e307240f842b7893a13f2132c265056d18de28f849684b318dc12c46c5966a125a356cf470afd1a9e1e089228d4b39fc29146a18ac21f8234fd28d0a151a76514859c8d1f51042a24683a68a15122d7d1410b5d19fe86c85448cfb340427e43bb87760d52339cd650b7912a62548914895b12b448a46638f9a0edc23c842d19fa193232dc7090e7509e61aa8921242e1c520bac019201a293c8f98174806b00d413c42c5806a0b12328c03514a117be01a89a68bd700d48ef45dd806a3d4a230c03508c1176e01a87da8bab00d45d845cb806a45aa2e4c03522e1170e01a8cee859300d416445bd806a23c22d7c03512dd167601a89448b0700d43c54485806a12122c0c035130115fe01a89868aef00d43c1454d806a1e1a2a2c0351319149e01a89928a4700d44aa450b806a242227fc03511ad13f601a897889eb0b4c66387ae89ab0aa42378a9c821b3f2c635892a81df03bc08691ee893300d4884891e892f00d448f448380120252222cd41088901d64f4807488f717fc0f885fc81eb00d478d80f51c2d0d561aa892088ef31cc3954137826e1cb2239c1410bdd06d670081b4889f141c2278dbe88cb26d45834453927212c449e40d38ad6034a227c83716cd111e7c68a78888b31ac38b8901061e24f2218c7071aad10ae6518018881304541a7837c880b348c1d443f98ca22a721f7cc2f01e50fae6448fac87d30a74755430d8d7a0c344d8827b0e662b721ebc65b26710eee1948de90c720b9a106c20d0cc50ea622a8ad70772161c96d43a793aa3ec21d2c34d13ad0e661a689ba86ff18ac2b1916286df15ac80542e3882a14d417184d486d730dc74187a286af3fc4987433f9556))) (q (q (ReplayFast.packedGroup 6 0xeae70486cb24bd0e8636590f7160d0e761ec8602873711ec4e04397863a074478e92df004a02cc5de42f3815a34bc3e741a78ad22f9a085c479034e17340048133021509e613c8fb505c109e636487cf05e506e63bc82791d3206e473e41dd83a20f6484d84ab094a041c0ee42e183820b8496f849b2501058e1ed92de81a7058c0c080d28683494c7c880250f9a1464252409387b614ac7c88092866f3c742b3836f0bfa0f6c1ec92df004a43a403a42dd8cba26ea0e8c5670cf20742151c2430bf90526099847f029109e63bc92a50e5a092461642758bfa44cc121c3d90031042e7548fa1021604243778019073e0e6c83941a98352209a11ac737172e14d20d6c0090bbe3f8c0fc81ac83bb009487a849c83a7197411a41938266064c3254047825a139c02341938ef2037432783f7048505ee45c885716d5011e0568f7f008e03920a4c009196e33340a48026824f05ec67d40a7814e129a06ec24903f64a9204bc6710049025605684a68127247c3e6806f87b614542524069815a2902026c5030ec500ce24b81d30ca20b1414b80090066173402680dd073a2bba026c49703a6025c32880b118ca173401982f7012a247448b804d124623dc15186d3058a0dc436e8561007a244c02f835512421c6c3448bbb176e38e475f865d1089017e19b886480670b1424b81d300be04b4093865100120a5c019849703a6025c0588c65058a017c0968111012a247448b804d1246194400489191a7e224c44e8a67109a2ddc29b853b123612bc20785cd150a0f4423c871a80bf024c04a804d092e074c04b89170ca2002416282970b9a037436e80690ac2052401e8019190e2194037857700be0eaa06ec49703a619442e68095012e002414b80dd08f23e647d040dd809a125c0e980970ca2319404a891d122e248c48c8d3f112620bc362829701ba244a049c497012a24740e98097122e01344918651058a0a5c0d3891308d2024c48c86c51a7e224c41780dd98a6018c3fe8c748127125c0e982c50ca2002414b85d9132e064c24b81d3058a19440d38913012a247404b8917009a248c00482970ac2052402380dd0126018c82c9065004a246c89681d187b617f20c9c49703a6194400482970c0e052424b81d3012e245c1628651034e244c23480090da602c402380dd0126018c081845901ca20c42738a8904f1025624b81d30ca200241628297049e177c0d68193028a19342c38095072e1aa41e64095892e074c04b86510326198c14b82c5028a18f43038279115620cc326812d012a1b4c06f8c7500c602c422c41458352177c12781450d65064e1628651092e074c0d482970bbe002412781931fc506a633783a0832700242ef9467028b10741d0409598ca125a026c49703a6194400482c5052e013412785df14e61dac0ee8b11035a274c6478abd027e3e5c208863d2849013624b81d3012e319424b81d3012e245c52c8095124212d41aa82c5009a04b4093891d0ca2002414b8bd9123200ce36e85d900d200640198810812b0b1424b81d3009a044404b89170ca2002414b81450d8a064c489847905b2173404a419394b2125c2588bad113a21342a84145825a002436e85d9057601a44368018809b125c04b891714b219441628093007601340a2891308d212c421c8a6d112a2eb42d586c50dba0aec2b080e110c905160268497123a025c52c88f70da619441628479059e51c466689191236018c3858c6501623f041368dc6809b296424b8097122e024c48e865111ee0d5449084b5028a013448c8c6517b1051648b8a59124212d41aa803b092e247447b8651122631ec234843917b220a448c88ab17821c6448782f7011228aa049c097122e125c47b8651052e32dc63a845b08f2018c48980b10962206c049883106aa24845368a8904ea10e204bc6510012125c1628297026611fc16e8097028a10840e8819312461db440783ab0492037c874834083270f1c24b8651058a0a5c16e8421001211fc58781331f42042c0818063012e1734589819309f606a42d286370cae0064361843101c2129a1e3c651058a11fc24b82dd08360a5c09983c7004a060457b43c780120f1a16ec1d305ba19421e3c01f1f410b7623f80090b9a0f42121c779185a157a0a2c47f052e194400482c502662c3c0848fa08127125c0e986d3122619441628297181e10dc2d5882514da20bc4248459182614d40318111081e002463a83cd01261ddc127814505b9024e24b81d30ca2002416282970d8a05244aa408d815a12aa037c9130ca2074c29682c5052e103c81c806f0042049c214801507ea0024049810b020e0234803802d0486212c4ae424383a614b4162806f024e19440108009052e103c81c842907ea024c085808d002a401c016803b020e244c23188290859024e48981d308c6024c031810309523ad45df881a8127244c14b808d048600ec63d884b095220a46c1406f8126100c489840f0a5a40e448e806f0ca2074c23180090486212c5558d250b5a105c48c424392260a5c75a8a5912461424794853b095e04449d184a88127244c207852d20722474037865103a60b1414b846308520094292801707ea0024121895f12323f8c2d683c71a4a024c44e8c7b109a3ad4254495f882e244a037c06f12bd105e2969039081e19440e98009058a0a5c0a4841712bf) (ReplayFast.packedGroup 6 0xbdc60b818f0b5634cc2f7428b802a310c01982e9075e2c1c383850d05164f8a174c54b10ea2df4873427f802a23da132c0df08ea310c00a803309d609fc132828b0ca109fe00a803304fe1b1c36183af160e161445c8aab135e16ac4da85ee84ff037c23a84eb1cba21d44f684030e5e07e40f789e90e96012a06fc4eb08e2037c3ba84271866157c06d827e81bf125c01e8923002a0ce444982e914ce0cc42388c4309d60cbc38380df08a22c1c28693e281bf3a041a480df065640941f74349950a3dfc00983ee85d3299c198847109d600541d78cff1d0212ac25383db0a06146401282e9124600e43ad42e985d20cee4f4821a866311c400a8331007a1ff419cd44d234e0adc2d68f66866313ac1d7844d19fe3a0423b431b9126299c44a883706350cbe5e38cc8863733241658517041e1c02174c3af09d627b41f68a2d1bce375c25540bb836a291200ac0151bd213cc29280ba8587047453a853a827f231c1a488da826b33244c540bb802a37a4279832f05ee125c36984310176296488281350b86244448b8919118a247409f85ad023a224c44f882f0f3a0e0c05885a70a1e12ca09fc9b3123104d605d80150ebe0cc409a40bb802a37a41948497086204fc19880bb0b06190c2e1873107b102ee09f801506522f1c6f484f3065e125c2188c210176248c160ccc9051722e448c8aab1366247205dcde909e60ca41d783d910fe02ea09fc01506522f1c17b849708620b9c09f85c3153a224c53389171586252477088da84cb0ebc3b68450827f005409acde909e60cec19c83b308e21d4c21083af18661c841ff83e1080e008409a86ee81770ebc279845508360fec7a14015802a444c09f80bb088227e205dc0bb00ae0ea4889831b027e44142f7829302a2125c218872f0c0e026c48c413f8176444c18d801500ae0ea4149900f066204fc275871f1116160a09fc0bb2226015c1498151063600541d48479092e10c47ce872f19ae02e436183af0c0e18b409f85ef013624fc4be897711d63b5c2dc40bb817631cc6178719002a0ba405dc0bb002a2a1402c8265058102ee00a8a8500b21cbc31683310b0611c42028cfe81370b0c2ba4015892e10c400a8a59220a0a2c7dd809b2226066c8048151017612bc20785ef18ca1b9c852889512ea20dc38585328177444c02b85250e5e1f8c327409b81360054145910501761c6461740bb84ca1cbc05d845484cb1b2c2a98b0681770ecc38c864e8137005404d84410db6282204dc72f222637bc04d800b002a0a2c88285d5170e07e421f8cd30c9d026e00a91130db637bc2e68465170d005624b84310136015c88980bb0636402400a900f04ca13842828c651246150e65e8cc88a0b0d147ca8bc684cb026c889900900ae11e42828f9d19ae02e4361813f138e4c242d0409b8a86026c05d85c309c2125c21882650e632a745e388930def299c66489228b0f32f428b4543813614144e3930922260a4c14782c9033213ea202c6cb160e101487545058176161a23bc4ab1be2129a05dc4eb08e202ec05c845108ae43c41d98b2516fd06f60de89630e9200021fbc707199214341a2848d01322ef21e4c3f70b0d026e04d85c3092e513404d85c311262274533884d079212bc2708477122e2f1c2828cc90e6111de04d86f70793224c5338059092e0d1c48b8bc707920fde559872e87930eec49143478a86202204dc09b01772c8c67c409b88ee13ac238876d00b2125c218809b017600643978b2507f60fdc1e440bb868e13ac2388431092e026c23b876d0da602ec32888b915563c823b6c3af10fe21f422644778862125c275880908ee026c2488471017201643b6864f0ea60fec1fb83af07931ff437385ab07911ff64498a670b0a248a3b6d11302ca06f43a5c7491f5a008c7e342e9985e18ec174805c8e634c8429b4719a2260a4c0b2871884cb31cc2798c2f04ca1cc238cc71905251cc612f838f0e3305ac2f546f784ca0172354c92b03c22f72331c5391c661cda328c6511282085c4a146518a1a332429c9219042e24c22c2c50d0ec511de2c283a8802b11dc00a85828a4b015c292432f9bd20ca4591864707720cbc51c84548c73219c98f8f948b0f160c395455385261016147816105910a2e6398b23206a0ea420286f700b22a5496d872f077228e200ac63d18e62c8c96d83a9080a1cbc00a8017051634da2a1c72b1566160a292c3b30e95118e4a18fc1127d10c624c87e1085b20344d1859c84db1b4c42b8aab0f6a15cc13689ae885303e47ec43ed875e106c74084ab094e0fb489d441b875e114422a854307da129220bc7070a0e2fb2207c96b199625a2201c64f003230bc22880df0e5d0e1e2e28427070e243c616864509b612bc3ba86b90d5e093432b859d0e62310c4994387985a19143ba8386877729fc1dd8403064600e4561440394fe0eec27087310da61cbc30385090e761aec505840f007210444bf803d08062f2a178c4ab146e0bc2208c4e10e5e0ebc5428639015a023420392df1561103e53f84e1075e1cbc30384a70e621b4c39d86bb141600e40568a95150a2f2c4bf84038b5a31947a743bb89c20ebc39886d30b061cac39382f70806140c39d86bd077600e4162945d0aa6393c50644038e4e1cac0fd84a51876129a1fac3db09490f466978a47002a0f721e3d1131ded)) (q (ReplayFast.packedGroup 6 0x1dc6648895106e1c020dec919123a09b40ae82170e0e097c29685ad037a2024616910b068a117c28687fe837b16b430389c5037a02f4194825f0cba310c28887af04f60a5c154828f00a6231213dc5ad1366225444d8a6d11020c6c25c809b100610f2136c0151225090628b832c842f0ca426d8241042e2a142f980ad1fa508b672a8ef4842f0ca412f84db04822a1431d80ad05c6086c6558515004905764918c4302ba085c2ce85810afe13f4487834b13c1085e0ae8015123a1b1448d865912261dcc0dec299117105762968015037a02ec0ae8985131618244be415d837a1c4400a852d01764e74162875510c2310c10b822d092e3bd44498a671136220444a8ab714da117c4ba8bcb0e0a183c3068f2b173e275c4dd87af1d6e01043ec881f0502104c34b815c845b125c77a8895156a224c22f852d0e2216b430f861d168a08b4383829a845b299c5cf874513ad085e24b8ef5112a29b44498a67156e117c4bf89770c2a184c21b82171d6e2d14020856f0501085e38287a309a6143449440bb8596085c24b40458e0a22544498ab510ce299c02280ba842f248c621891d042e2c7c4a0893f0d3a23ec23185ad02b209b443488b90175085e48e89190b5a08b410b827b12a108b61e48594842f117c03b88951136224c536888114ce1a443498f2b1d7608b453d41bd8652097c1978809048212bc61681bd06621604491857f042e14344374331802a0cc44c28959131625f422f85ad1f8234940a88895265e3bb2198c015066238cc4a1893f0d3a0cec28b433187da0cc41a28a9f00524652198c5ef0e0e00541f4850d0ffe117c63f833087db0ca412f801502d63bb41468913133600ec15984610f290fa6383801512a6117c28686c50ffd0cbe24b80150c0e0cbc4ac898b12fa0f2622f9464865f310c00a832f1c662c7c4a08943127e1a741e485ad1a4a0d1431c8894865f181c197891d1236246446f865919cd0f267198941128624fc34e8bf5067716b442e43318b2a253c67388e48637207c18d432f98820ca412f8015065e0ce40e188931dda299c23981610b0a1f3a197c5cd04be0acc8ea800922aa2ce2158c25f0652202415883ea865b159c26d8331065e146428a8cf30546009419680ad06750cbe33d867906c60cba1d4c7af0f3616d21b1c51900490d262b182a30f9a02d4253433189b6159c1978cf305c50cbe33d8679004a02cc25483d90be2439a195c709121d0c6e3cd84131ebe1a62186c5130a72243a179c90f0e121d12151c9c505450b8e26d82e307b227b400c80d105d302b47bf4075839201d2171ca4711650b0626d872e837b1cbc61684f1037909ee38286d318fe253c47e82c5135e2e2444a889302b2219c53380ba81f32a5439080ad121102ee5ca8edf0cb203e405d423d92a2085c4a941c3a6024eac6b940d18f9a2512031c6db144a1a041b14015807a0052030c5630cee17fc36d8f5b0b822142025cc650b0d005624b801500960b14369806100c623dc52c80d1125a1c3c12e8c651b150346068801500c2018c918804b058a23dc63283c1123a16b454e88950ace19dc36d8a5907f21c3c42a8b5f2089034600a804b058a01846328a9d112a0b9c41540698db61d742a04061892e01840348b070d861b1c031801500960b146328a9d112a2ad433b8d4f06de291c5128607285e16ac8ee4061892e00540318061123227f448e406598ca0192034c49701a20054162806300d2047648c81119ed2246a068c06300c22472034c6db1915018e4918069002a012c03183af01a20ebc3838d93058a319454e889314ce1d6a031c497002a012c16286d300d2319454e88951126299c03187070386332428b81111ada2492088c20f0e6a1c1c41b86d30a72030a031c01500960b146328a9d113e1e7444e884d112620bc533889510022adc369806908661c4427082e90582299417186bd0072245c384862d124a24b43978459061a0fa417b80631bf230c413d8111023a411401d823d118d0b8e00a804b058a319454e889500d2224c533880109c20b8a160d1af0e120b02174c4e10096005417382e38eb60b062818b31042646bc253834b25f901a6491801500960b2c0348d931886125c1d78707058a319454e8895112620dc5338cc7114101a64918497058201a20e7c20f0e6a20dc0e742c180960054162828b98ca09fe18d8a9c839f1c1c0614069809609fc0e7828b00d21c1448d40698096319400a82c5153a2274426889314ce1b4c39b891b0cb22444270804b08661c4427a881f107e0b8c1f18e8313da044408e83c900d2231213fc4e10a96160c316827f0e5d0a2e025891684ff09944f641cf89c2005428184a7015a0f2419589ed0766073a132c3d90956098e17980b30cd107de2e3818109f503462ce892301a2142a0e1cc430a1a299209fcc43027e23220c7c18f13660adc54e418f920e23547b38b54810f24344828217120d012e275804b1f763c9c3af80871566036c2388dc0810f012c3af84eb1e4e34547dd8a5908e20fbc131808708ae335c36183b70766379c39f80190c9e0f7406d85590a3a276c0e140df8e1e243a025c4eb01be11d40258775084e157c0978ab316e5012e24b892301be11d400a803309d600f4132827f051648c45e3804b05820eba025c4eb002a397443a803b00aa006454281f70096) (ReplayFast.packedGroup 6 0x19c3538040804f009c1628a9d0082019c2f18687027a2f1c0a0413d80ce010431686650ace17f41ec82631e3a0dbc13a89e913da0bbc55284e701a1009e02080670c5a01ac332856703a239642ff83d9222637a496d84e70926126c1518275037e07ac0dd83690526009459c8027027a043a033c067092d0b0e2588a00858336bc53f406780d600542938066813f2544234896a80cf246c491826d00ce027c16082c5153a22544498a67105e244453687050da60b4c2848cc711ee314c74687c48583027c020863d0d4210b454e889314ce1c14284875b0f0a2022148d11316720a42033c067092d06c653686d3107210ec13990a480cf019c49141158c2a37ca033c9110362005408a80670e0e244c369809f096211a46f68be509621c1c39d85110a720ddc3cf85370f96212c4248829106e10e41ca848c8363019c38381150da60104343806b002a2254449889d106e299c4268cc7036224e449e894108a60fcc2348535060a29d20d8c89300ce01ac08a8015036225444b5829d89622e020d8c6d30e0e224c5338cc7112a20dc02086870f16207c13683f3013e03c644e884d096211a420a406792222464136809f022a11a436980410d0e0b0426a8fe91bda2eb4a2688df052e0b1414e891b0b560024382946f22aa0b0c5e3890f0eb622e445e8829106621346c38f6500ce179c30a8eef0f4d019e629865f00ce1fac07881b1074d0b0e1ba832904be095c27285a3051d0b0648d8469113a213444a8a6d112620bc53386d30e0a331c1698c531b0e0b0c3e241ed91722aac2938a9c822b01ac05840418082125a071c6330e4e297c07185630bfe17f40f68c38808301040358583022a16fc5d941159222027c00a811511722aac1588912822b045404f826d123a0ac444a889b113a29b4440884d123211a403589230b5a02c435d8f65069e0d341d44115813e09b4158891d04da246444e884d1246197404f84690fd2187c30e868b0fd60b7408a84c30a790ac63628bac813f01ac48b4041892e1b4c0358015013e010449c893d128611a415888b915562eb454e85b3058a44240c688e2856301ac17940878b66105a020c91d013e158402086d300d60054632808711722aac6928a9d0b5616cc16291090176353446640bb8c8e1d6446f409f808201ac3698c65013e250c49f833b05e5027e63286d3010e22e4555809d8d8a3492043c9230d521fd45bb82e70dda198c498404185961b4c035858312463194158831b0e0e027c8728e07095e0b1454e8795112a224c41b8a670a2e021c66482f30e6a010404e409f85620c6c03589230e0e319416586d30b060b0425780bb06560b1454e82e3197a1e544498cc905e601041a7809e86570ca439440bb858231041fe80ba863701ac2c1831b21ca22bc2738a94863701ac2c182c109ce13944f6872901770b0425782b100d6319400a8607017600640fc89ed04be0a4c43c803b052e1e52160c2b100d631942c18923002a0b04404872d058a0bdc4f68a9d07c6224c533831b0da631941628a9d1126299c179892305c6225444f879d105e29b405d87250812314c75f8b47065625fc3c7879a865714243828615111e1e8a160c06b002a181c62082c101750c6e4b4897716ee25d2179c9231c662c7c109873685c71a7c5068d5116622fb205dc92318ca00cc54e889314ce02ec16ac91d16ee246a160c06b06520d1a158c06b18ca160c491801512a225344a98b7711722aac6928a9d0d4a381c16242a983820faa14dc707112a224c433883914ce0b543a0427b929e249c47285b117c501ae0358496840b0f7430141419126227c533879d0ee6244401982f3166608141bd88f705f2243a07cc297006642fc216406b924603e44888c4300d605045e392311f4e09ea14cd2c9094d09ee26d92310656109c3ba8687002a1cac39382f71566036c2ad855f0a0611fc3ad88f70142176a0dec0b30a32129a0a0c49100d503e6592806a81ab3aec74a40bd92a629a477a406b817a01ac0198499031a10b2035c497124600540de827b06560da45e380bd01f21dcc3ad86570a0633242b186330bfe17f426d82c107b20f6c0f68de900320d242c780db01aa49040a084a7021e34ec361806b077e0f0c3fb427b81f202f42b18633056216fc59f8d3b076a27b422589e911120faa07cc0f91246005448988431bbe1dca07cc923002a03e42c281bd910622e207cc0bd037a136c48e8c0318860054489891b1dea224c5338edf172a0d1428180f8837b0b04a168b3e82bb086467d40bd9246125c0de80bd065600540ae894f243a0a6c51f415d802a05743b940bd923224440de8c43002a02f40aec8b915562c5c2c940bd962e0cac00a80bd0a1a14e4663827b124d02f6186815d123a197426d85670cae09b403b8895156a0a6417180bd05520b12171c7af01890aa64e282a3002e4b6a14cc91d04da136c03b889f0f3a225455a8bc71f7109067088a711d7106f624b815d002a06f449c8943127e1a742d680771126299c12080151272250c2d68077112620bc53382cb0cba0cb43838cc9042f1b5457641bd82ba06f4136821708be0b1414c8a9c842f09b40de815d042e0a6e45c8aab0d8a01da10bca5d042d0a664498a67048106f648e82cb02ba19740de826d08be0b141968a9d0e0e143444a8893106e299c0618cc884f7))))) (q (q (q (ReplayFast.packedGroup 6 0x247448c8027006e17bc0288d430da626cc44a8893113a2ad4533884d121e245c4628e9f1d821ebc0478913016211ac062408f804e245c01b8d431366224c5338051121e1b4c7608e9f0f5e2314237889d109a225455a80150bde023c19980b1023213848dd411982320312047c6d3001e24ac49688f9118e411423790a480a324740478051006e350c36980151232246c4d9889502f6219c05e41c59126299c03340db896209a205ec7051dbe19641a28207148902564d9889510ce36a4476408f923a00dc2f79189112a2ad4028891912361e4c47b4067a31a2e52028c051004e4912028c05100ce023c00a832304be424c02684e709ca00640e0910b1fa60e447fe408f804e01448ba80370bde349444a8ab5123223dc5d788de80cf00dc2f7802700a245d4692889314ce1b4c38393e30e760d14033801504be270488593ab058d019e033891280a30144270804c80a3009c00a8051006e17bc8c48893105e299c16586d306e21c1c39d8cc718ca231403fc50f15d900de03f8027006e45d404e889314ce011203fc91d004e00dc047807f012a45d42a3889314ce243c3c68657017902568ba8913013a2254536906b122d01fe00a808f055a009c01b91751226097c06d8b0b00764eac4e08345012a1c1c28686d3002a1cec45c8829107a01fa0ddc6d31a35023e01b802722ea00cc047417387ea129c059802480cf45d40198a9d00ce245a06dc0150666097c5708891161502f600a82ad0666159c03f84e72226483c1514095812a013600a8323009a2a1417487cc812b005419184e709ca271400c81c104924ba413c404d802a0c8c3978a85011a0f6c2fa89e925be3b1201bc02718ca00da022c0b10ec500de01b801500fe13cc4b04037806e00e491886c51e9900de00a8037055a131c12f8488806f009c00a8033006e011427083af0b9227a448e8a9d1126299c369817312350116019827e806f0054191803709c20ebc2088095150900de0198a9d1126299c28b8cc90cae0d1400a83231a9e0bf454289e90795009e06d804d008a4694026897d131600543bc86d306e213ac0138d63205a1c2c05e88f5006e243411087dc817b005402687f9008a116c05e8392809b036c0264193a54e19ca05ec4eb002a1de40c98726809b06ec05e804c83730abc0998684809b17bc022845b002a1de40dc8461026600748c4889314ce071426d804d0ab1071622f823c837317bc00a84eb004e161445c8aab231226bc19983ab1a8502f60dd80450372116c00a80bd08c106e60dc80150ef2009c019858511722aac1cf818e837300543bc8a4a82930ae40a441b18efe00520c5c03f1ade2e42022c015109e011209ec9530b2a145c45c8aab1a4a2a742d988e5005600ca05ec193037102ee2868953017a08b40c5820f01ee2cca022c13d017600cc0d884af008a25644c5897d0b5a1b92022c13d00661b4c48e89190d8a2d5c0dd80448363005474d81b083773a6c00a41b1923a04f400a877903622462022c895123623dc6b58044836300cc0d882e7135906c62d68a9d112a2ad400a832317561cb20b9cb951dbe140c1a284a525424e5a09ec0151d3604f426d892301df24740778546827b2c6400a40ef9126299c2c240df8bde25dc4778571142e273a05dc0bb01b7213c00a40bb802a1fe401b891d123600cc1014037802a13ac58c4027802a1de4275902d0ff20ebc442884f1d2e07ec9cb8a7710fe3bc200ac0bb092e009c52c8037058a2a7444a8a6d04da2d8400a891680e73a1c4a84015804e01cc3af8015180600dc81186db14b2037c9188561058a216c3248a951f0a036c9b4889516ae16ac1ea85590ab60ef404485a502e6163200ac015092d01a638581b080c709cc5c7401580c60054293801500c6244c0138037058a296454e889514da2d8448b4063892e04f401b802700c648c422f8015004e03bc03182e7006e0b143678068827b009c09e80ef00c61b3c48c94090792247209ec02700c600dc9188015129e009c077806305ce00dc162806915261e2447240638ebe018c03940d784be0b2444b4037892e00dc05dc0150c6d01a6369894f1e76254a01bc02701ae00dc31985630cee1a8442c40379222009c06b903504da06ec01b8069027a00544ff8895153a513446682a701761a8201bc02714b20ca412f8037134a00ec0e241bb804e035c81a8916806f1584194825f170e3bb4130803708e504f606b8027206a07aa06bc919027a035c00a81ff1226009c1e081bb0bee25b20ffc13d004e07ae52c80151e26244a0ddca01056105060a889d081af009c0a0875d01ae04f4034802681af3f74194825f06562acc8fa80d708e5050609e802714b200540a08969129e0b0c1584141804e296409e891d0b5a05040dd8d6712d506ee0ff891c8283005448e85ad1a4a225455a857a827b009c3af813d155213c47c0413d92322c9448e81ff123501ae2588ba50a0e1c1c3698511198e2ccc39b4067896201062838be0804f009c035801500ce010424b8c451886248c4ca8913027a0b0449e413d8e1e245c28384b117ca3792033c4970093248c019850d0a4e2a744498913053a245a020c497121e248c12f832900820a5c21684991336012414740418082019c3168809095e0ca4013806b002a149c54e8cbd112a20dc1fb4027892e01ac00a8527004e) (q (ReplayFast.packedGroup 6 0x2394460846d007e1afc24884f6809b011c0c98049092201344ba8951120a24bc46985b108da055c12e8b57142a2e9a026c04909221c1c02688c311a2231c12e8aca809b0124248804d1206253c496846d03150136023819308c216c44e78895156a29b408a89ab11fa23e45b89161097a1e8c449882f0a1a143c7b8829a8093013424b801500920ccc023801300b63ffc5298bd5095e2acc85b8d4318ca237c48c89131402273a02dc0150026012463b80150092004c15e80270d0e011c46f805b1245017e00e917480b71c1c48b891b132a246448985070b6212c45d68bef04aa0c147b8881f01e1012624b8015006e2a3c01b8027006e00cc023801518ca012416883c124620b9c36d8f730cda052c2d58b5a808f172c02380150816011c00a877700b60b6415a82db2081016e4918047002a102c24b8047002a0dc4632805b0066017c03282cb151e244c48b850d0e0e12c477a822d197a331c0554065808e016c019849718ca017c91887071b15017e013804680b700543bb8333055a29f40db8f391566005412787770bbe2b1c0d48a77026d009e00a8777004d01360238a8f0029011e009849680731adc374841d0049009e44286451566221c58a4013802a009c3b080371ffe12bc0238013109e13ac0dc84611a86173c44a8a6d122645844624013806e009c00a8fff14a61c8c52c804d09f200e405b805b01c20ccc1308013008e1d847b982d90db6094c7068f448073011c01c802680b71b242be91f4809b011c0138037002a294c7ff8c2f03f207d422083330ec23dcc16c86db143a38347a286c91bde0a4a023c015004e00dc3918a531ffe1d8452c82ad008e013427c801901ba1dea026c015004e00dc7ff876114a60ab437e835f06c200941ae83332742307407086c91ce64d7c6208d2b13b61d42023c01514a63ffc37c8782806f00540138037059e213c7b982d90ac2013402d8361006631940238a9c80b71b6c52c8feb1e8a1f5c8874047804e296400a8037059e213c15d8047122e319444a8a6d0ec21b4c12d8b6100e5013600a802705b200dc2b086db1ee60aec3b085c107aa0e8c0128101009a1bf47c283ad033e1342026c0150ec2290a023c0150ec219dc0714037802a009c3008036808311c41e94037804e23dc01b82a1002a296463285cf112a29b401c80410c0e1c943ed8b610ea90106667891880731b6c00a82d91ee61d8452c86770ace226425b8e65004900de01b8033004e005447b8a590c02319448b8a9d112a29b401c804116c21a92020cc65153a225448c8069122500e600a87610b9a016a01bc027002a180416c80370572173423c8482806f00cc01380150c023194a388031953a019444940279246011c013801d0029009e0188033018a009c01c81ed05a900c601b8031009a011c01386d300824262026c633002a013444384e502f501062b180150dba17640474031804e00c44b680c512a612c4234804100a300cc54e403180a203140138031006600e402f809f08d2196404388e480bf141c3698a9d1126299c68d4051806200dc2b186330b7e363c59f8d3b0cf20ed44448204806300c40628037004e0054019805118ca2a745b7813c80a300cc0288031806e158c3198015008e0ae401386d3006603dc36e85d9001222a402f8865116a325c0969059006212bc4cb8c65004a2a747da889304d2072a07bc033006e158c0628047004e00544a686dd0bb2017c1524051804e07840254047923a009c0238d43018a45d454e889314ce011400a80510666009c01b8c9701ee221c0b891131b9503de01b801500a2158c3198027018a45d40238d43153a224c533870701ee141c53f9031068a195c1cd85bf127503de01b801500a20ccc64b84af004e03148ba8047129a16bc5a04051804e03148ba80471a862a744498a6700a203dc28481ba81ef009c06280f680a3011c01386d3001e00dc00a863300a2046444384e5121e05ee2b182e107b614aa08cc04d121d014601b8633018a011c01386d3001e45d46a18a9d1126299c38380510a0e40c432b8d8e80a3009c8ba88cf12022534495803f0b3e1722023c0370362009c6328051018a03dc284804681ef31940198a9d112a29b468240c5807a00da028c02718ca00cc01b8039153a2254449883714ce158c31980150b82228c028808f910e017c64b4051802a1c1c28385170cae32c453b848b095e325a023c033153a224c53387628073009c48b4037923a246400a8037003a009c0238033136622544498a67156e245c3698039121e23dc4898e9f1d82349c1808159181100e60238027007231944d64047923a005401b801d008e01444ba802712d22f2c01b8033011e17bc2848342811f25d4013896917961b4c025808f122611a40e28a9c811f005415c832309c20ebc397800910ea193c12481f918f901a6034891a80a300dc00a801d008e00dc0198027059626cc44a8ab51126299c48b85ad00a2023c4898e19095e15c430385c8811f0054191802709c20ebc1dd872f068a310417884791c5227a49504051936622544498a67122e16b420b81cf14fd011e48c8037002a023c1658037004e245c02389b3112620bc53386d3002a0dc43838050808f011c4e280150ace17240e884e505c20062023c0150646011a047c01d006501462838a7f198e2bb407b881a806f) (ReplayFast.packedGroup 6 0x20bc53386d513ad021e30380871a81006e009801511ee1b4c05f80cd0bde2624477896d135e055c44a889b11262ad4544879914ce4b0c57f813d0f8606443d1887300361eba066c6d3017e003c00688f7019a042c096413da5ea38ac474412d802a319454e889515121c5c55a86d3024715e400a826e821700546328a9d112a2a2457f889314ce2aac36986071a8218443128665066e24ac8d78c371a16331c3d588770cc103360098015017e319454e8893105e299c369800f1afa331c39d801506e2085a05fc00d017e004c00a8037001a135c29683af11ee1b4c21985ef13120e3447789af02ae225455a8a89156e1bfc57f8e2b12fe03c43038c07019a2102078c3371e3a44b428c8172817f00dc03cc4d70155003648c8923025a2a74632891d002a14b4085812d153a0134078818911ee109c403813d137a22ac452885702b2048c00a86d3137a22945338511061e22c43ce881d115a21ac0a287d10fda02fc801800d024228f42f680790cbe407c11b81b51dc504f600a804d11ee04b44d785ab021603c454e8807061e00dc21986071a82184431386250ade047c1138123114a204c3f98c9d07060a043d3807902a5048e3698a670a2233241a68b3314b9042e0968a9d009a03c46328123031e042c01b4123806e03dc09188a514ce1e041278d691a42038c32b912b1f0a337c0958bf682470054091412d809a03c447b889511262aac5448a67025a04f40a5417b98ca40a448b414b802a2bfc64e86d31286338406485110c4a0e9209eca89002a2bfc64e882f14ce1b4c0a589bd0e2a201c25f813d0a2e33242148aa08297184409ec01515fe327453386d3027a26f440380c4827b1b4c31287ab10ee143400a814b0e6d04b602688f701e22474096824f0b8e224c53386d30a2e31946648735122e005444e884d1126299c44a8a8918d612d43038234825b2254544813d025a1b1209ec8951512224c36986ff025a1b4c01b80c51ece042e15c810a825b005401b80f702471c5425780e2818b00544178a670a1a145c36a80c481ef171c3038d410cca41b2061c0c314fd03c648c892311ee1b4c01b80f101ee048c2d585ef0b6204f4296812d11c60c3c67088ab114a22c442b8aab14ce20743ce851102f61f443f68159200602fc0068967024105660ac857882f7005447186d310e6051428685170297331c33040bf802a1fb43d19003098202fc286848c828b1b4c288878b1ee20d3466f413d91d204de6358133867e22aa096c0ab095e1f94603824d114a23cc62a4123802a26bc3718895095e12d454489bd22ee23a447180ab11dd03de009854501e323dc07b810101e204662d888de81e3005431286270da626bc44a889315562a245338c9d13aa03c40648511073103c600a86270c4a26bc44a8a89193a1eac3f887df1126299c44d879901e2238a080c0130cfe040207bc8f7006e0dc407b811911be005431389af112a2a2464e86250f561fc43ef889314ce226c3cc80f08233004c080c6df035503de00986070cfe17bc2d8862501d6319406388e881e3055c0c8823902f903ae3c085c50156109c71787e48083171421380408187141c06140cd819a033c14040e38dae08246b440c7818e2a7206ec61b016d035600a87b70c3626cc44a8a890e2e033c4498a670da610d425f80d506321e8c5cf85110f5d03564d98895156a16b47f240c5998e2cca05bc0cf0ae64b540f18840815717142388bc32486002c895849518aa091c012409f884e1f9a01bc037092d023e00a80ea806f00dc4894073802a048a01bc0371231011e54e889b1102225453680d505ae016a01bc45f11ee00dc3628046806f00dc24b406380c6051201bc033122600dc2938072810f199419b4073806e2a7444a8a6d009a485c21b40659d9223a2031c24f057206b2023c0151e9a018c8524037892e00dc032804680d3005441c40658ed219b41e085c508fe109c10a86b70d5e146c0fa8b210aa9011e489845f008d016e00a8a9d112620bc53386d50285011e02688f7008e246400a8033153a012444a8aab007e2a2457f892300a31b4c6088f03122101360098920808f117c019804680933b9454e4047802a01246a080470da601344ba897d18222a74453889511260c5418b81fc809b012402380371ae200546a08a9d114e22541878ab5151215742578bc3128237644714049806e00cc6b8801312f619fc36f8f16808f243422f803700a2004c00a890b120a240c44a88931512299c417855d0daa12bc5e188fb25ae2ff201bc037092d00fe3c086650ace17142138c551d660bac1238019123e04c47ba841f06c500de47b891308c200cc7ac88c4804f02cc48a8db1123d00561aa80138b96012400a884f092e009c0248b250025009e24b8027002a2a3c01b4027802a012474d8027002613f428580150092239c009857f008e16f44298580804f00540248e9b004e13f42c085230a16011c2de8049002a01344918387007e0a7c27f404d8092180400a403f8b02011c2de801500920e1c01f8491121d00fe0ab825d1ade1fcc5d384fe804f009c0248047002a00fc02d804d0c0223d202dc03f00920054300897c809b011c47b82a100b500fe02388df1232012400a803f0266016c14b804c80b7147c2d889cf112a2ad45d788f6809b0cd45e1403f8e0e0124023804d11ba))) (q (ReplayFast.packedGroup 6 0x44cc21542c18ace0ebc26b81bd00de44b401292df15a2276215ec00d092d005600a8ada8577005464e42b9802a205a15ac0150ffd0ac600a836a855f005417240c1802a0302152c01506090a8e00a85d68143005405040138026505a150c01519750a7e00a855c853b0054371420b802a082a14dc015259d0a6600a8b748503005436a427f802a0b4a13cc015241509ce00989dc84df00543a2426d802a2e7a134c01517f9096e00a84ee84ab00545464253802a331a124c01316f508f60098c008477004c668423980261c6a11bc0150f8108d60098766845b00545a9422180264d0210bc01327f508460099356841f00549f1420780261a0a102c01526c1080e00a8fde83ff00547ea41fd8026324a0f6c01517d907ae009924e83c300548de41d78026486a0e9c0151fad073e00a8fd0838b00545ec40ed802a03b20ddc015152d06e600a88a6836f00544de41b5802638120d8c0150eb506b600a8a3e8357005456141a9802a1cda0c9c0150bd9064600a873a831f004c2bb418b802615320bec013128d058e009890a82b3004c46c41578026255a0a9c01312e104f60098990826f004c280412d802a123a095c0130ca5048e00986548223004c3254101802a1c5207ac0150bd103c600a871681d7004c49a40dd802625ec635896881870ebc13180c3018f058c25540c3812a098c8748a2a8157005431284c90dc5025626f826480ff0314449407b802a189c7f28716809701fc664403788e2171421380ab01d61f940fd81f50d6e44ac0958b78801b246400a800d11ee296436980370b5a26cc44a8a8900962e4c6fa86ff122e01ec33a89108107004c36d85cd078a0d9407a407b8c022502025c037001a040407d80131366225455a8082806f003452c804d006e012c4b6813712da29643128c65018d012e025800c806f2474006804d006e1b4c1e08aaf1a8248c403d88ab002a1ed203dc0150e2e15249324037809a003401b807b0bde012e099804a80f7005401b804d001a1b6c47b8a59135e225455a8a89106e120457f8c9d009623bc498896d258638ac25a8c6b12fe1e8c3d286070ace19dc3e489431e3a0dbc17d85031e8a27c4247404b802a29641e08d41088a31ac5189178806f003401b85ef0c0209da01bc015009a003447b86d3135e225455a8a8909021bfc01b89bd009625fc33a894280970f04557892e806f35041e08baf11dd006e336876b104d0036491800d0d0e23dc025804d0036025401b86c5002a25a44d788951512120454b80f0806f00dc47b800d0096013403d801b0f6e26cc44a889b11262ad4544888114ce20bc00a861b0e2e0c5c54b85ad17260624369843318ca037497a87ab13aa1fc411d86990d2614c47ed82dc812b1a1c08889691796342a00dc919002a012c296804d001a00dc21985ad0c361edc00d89b280f70054026804b001a1a1c47b86d3144e075c4d7889515122a5c03d8095018625a4078c92d0f8600544b489af1126299c44a8a890da627a48c68cc70e764f8c1a287cf05de0bdc54687170992181c4eb80e7001d030e03d88f7001a013430d812c812b004c03d88f7001a289c4d78687236e025417f8974812b26bc44a8ab51bfe025203dc04d006e012c1d7800d11ee10cc29684d70186005400985670a5a289c4d7889515122a5c34386d303ae01ec49681bd13d244b40078607137a1b8c38b893f029a0f8c091407b802a004c2b3852d144e26bc44a8a89152e2ad434386d303ae186c3db807b0e2e05341f183e51c5636b4470865701e227a4091cce90caa0f6c96f92a08187004c00a8a27135e22545448a97156a1a1c01b8433236e46f42ae831722ca3d5c6d640838d0e1a3a025c00d0106013409189690096319432e8a9d197a225421a88370185048e3db84b5122d030e00a80c2817f005431084bf0dc5020e47b800d0a5a013448c85ad002a26bc44a8a89152e327444d8881156a2e4c30d87b7097e1eac4ea87f11042104c2b985e50d32055c0e9400d92462464006891c801f074462f400d802602fc007800d11ee00dc026813d0a9a00541d78c65153a2254449848114ce052c09189e90106181c65488a709c6023405682f72545020e3328567075e1cf413a847b06de138c2539239010647ea091c01518ca2a7444a8ab50da6350409188a6829700548d7875a827b04f401b83af09ae06f48958d7108e2109c09c85150dd2009209ec0370da649942e38d7108e2109c5e381390a06146428a9427004a181c88b8d408273135c1d782990aad02fe05f89188217181c03140bf91ee02fc2f78cf111dd02fe009800f001a23dc05f854d009a04b4071c6071a82159c33285c5019b17fc17586b10422094205fc52d11ee00dc219810100f2046403dc015135e1b8c44a8ab51512338457f871711c638ac0a640798c0e3504031c5670cca17fc2e28427013e1acc09c9056801f2464007800d11ee013448e801500f2319454e889515122bfc06692f5002a319454e88951512120405f8717062e22743e3889314ce06243698063000e005405888c50e76331c03d880a819b01e448b40bf810e243a03cc91d006e135c071401b912a2ad454480b70e2d003e0098037001a23dc369801b12f625dc03c800f125a021c009801512d225ec369918d18ca2a74453889511260c5418b8a8914ce301c66384c9002a) (q (ReplayFast.packedGroup 6 0x308c4a48213141505f602f8c65153a224c5338bc70d4e06ac48b414b829624da02fc00706e205f402f818482bb19940ae899e830b2a740c1c92305ae245a0bec007007a00746328a9d113a1b4c4498a67121e2314426889515121a1c4918917123202c497892f51c8a094c411417792a639ec767416d803a001a0b3c9af151607820a4c007076e015c23c8e6708ae2c1c3688f8504c1036610280d9096a25b449e8beb12d104f63d0896c81d3119c46340c98042245a049c0e504c202d2010c00d0041023e00384710171020e006850d0da625a463284b5153a2aac1f3407d8a4e059c4a64069801a3bac074830a80ab001c0b581610fca02e2028c4cb0f5e0ac2023c00d12fa25a433e8021896a2232006c26b000f125c47b804d000e0b14010813d008e014402a800d0b66248c03e8a59061e00840038a8900d22f145a8895101062392006c021027a011c0288055061e001c162800d135e095444a8a89036e2f14303808f14b21b6c25d806912a219dc78e8092811f0144491405580aa1baa028c047000e0b14028807d912a20b2028c0470c6e011c03e800715120b140dd8a9d15560144489407d827a0c3c00382c50da600844a98e7b1dea06141b9822d03722254449889f1556133c55b8a670f3a03240478f03069a01f209ec0071221024e1b7914c808f001c162804680ab254c73d805480fb0a840f287af0de23f12039c31f194d00ce58389c2802b13642b1863507b2024c1a04007892e001c3008014800f01340198006808f00f4006400791ee248c0b68015000e0034010852d007a127c44a8a890376237c31b89130b660a64023400791ee248c0a48015001a05b40c4852d0da60dc401e8461153a2254449889d1512299c3e381bb122604f411b81ff0fa6001c039807d118905b6010891c829300340a4801482cf0a6c02d4015802a01320b1cc6b020212ec4a6401582c623dc52c80210066003401e8c65153a2254449889d151220dc2408167105e213448b82bb096a00520b3cecf12a5058e019892306e2245c6328a9d001a00f416b415993764c444ea4157817e275a0a9c6230d26077c078413d837608dc0ff89d480df06f4037802481d7144c1a9865a802b06ec63586210f461f2436980151dfe36842a840d9925a2e3449540c189be0ee41ec81db07fd008601980210e1a0af2044c66d0ed209dc2138089042a30f2034ca891dd601a2046c4b512990086621802105aa125c026863700930124489406985a223f202ac4bb0459008624b82bd02a60154034808d0166146401082bd0142109c01e8461153a22545368a89018212bc26c84dd123e08443dd864d05ee258c3e684ad01b2018c1ef40d98b76092c0b6811f19b21642060c0b30a3216ec2b081bd09521b0c3e6906f02ee18ac0698062812f060c122408da25616ec2b08427012e03ac04640978d861bcc09e408d884e44ac2dd8561012e41bc16c8a33003202b404680c1094d025e04b90d10a2a06040684069814201a409480b30a3200842dd842708fe1fdc2ab89e90c9a136448f80d9023e0f7c256946d0f9904f63618d890f9903ae519891e81b307cc0f44069a25616ec2b0842708fe35c403486c320de28cc16c891f00321fdc04680c18a2a0f7a034c5610de601a2050c0a106b627a401340a18f0216ec89580a102620302050c7810b7644ac05080c18c9a1abc3588425187d02863c084dd0642107c47f40698b76158406c82f480ab054c15e8069027a243449b8481112a32d477a88db00aa2562034c153057a15b4343806902c623e406088fb24ca00f41a5816311fa304422f8ef503722254449889f040629b4544879d01423ef431440c191f20af411889050182230c2338cb5112a224c5368a89007a02864178a6702c60afc47e8c110141030613882bc81430a6c14081431b7a197c66f406982a60af434381a902ce05f407581d705f2028429c8bdd04de097406092fb06fa30643e8815702b2119c54e80691129055e296807100aa04840ab82070481059e0a981a9057a499411382bd007a118454e823b112901563d983af09ae11d432084511b0a270c02a8166844f01c42dd852d084e00f423f82270c560744031811f0ce2092c012891f0a32391a113c2e10902205444a88b7153a1a743a7834b25f60df45ee865f044e100432b8f9f0f610b864938925125e304422f8ef503722aac30c8f02835306a40264271884e1e049668bc30a32137448f912b0f7d06a615e82d5035208ee240890e846316ec4cf862b27a23d046c241a98f02109c44a88b7153a11849668bc30a06137448f81a90c9a195c18141539886125c138823b1202054c49e823105aa253425d8527045908c611d8153120209c449e830f12e60b54293894d153a08b40dc88951126227c55584cf156e299c3ce80c9011e0d340a187af05421f4411842d38cca033211dc27105aa149c170813d04760b4c48642e185aa09c402682e111fa0dcc47d42e18a4e2a7444a8a891556244c2628051062a1eea16dc6170f4612fc0804271922e09c402642af896a224c5338aab0a0e06a412982a516660abc1f342d9933e22246fe427185aa149c54e889514da2a2416c8959047624343dd827100d10b662938a9d06e20b5e1d8891285ab00f415e42d3845a2522168c1570902249a167c263095a0f6c4f4894a8587) (ReplayFast.packedGroup 6 0x249a00fc01f02da03a200fc01f02da000c01e8089124626740774089800e007c01e8d4102da000c1d7808308e2135c276808f0ea602244ce811d01bd022600382ad0b9a06040af4083966a022200fc16d0006178c049808308c22a7400f804f01d623d44ac85b31a1d007e0038003153a2254544802b009e243c00f84351d960402041c093000600f404180ff8bde26bc491891d01d710d44874083800e024c1b880832226001c23885cd0ace1eb445d84e90766108405c805507fe06049a481a6810700f40018923011224742d68082812705b404980e988c2000c05dca9d11262254544890f016b248c53386d301d624740ce8912814f05ac0ba409f800e1f340b08f348127001c2b38003007a0ebc88986cd00be1eb42f7808908e21c0c26b80b9037e059408985fe811326bc44a8a891246247416f829d01e2033c48789af1126299c44a8a890da6390474f80eb02b2245a02fc3af0ace005c26f81dc809f02ec4c5403f886a254a00fd03d0c3610d44be40038b8a017c213803f00060f0433687690112085404f86b70a36217c0fa836701fe2c847504003807e000c30380e90296000c30380e9007e007c31b8a9d112a224c5448a67009e040200fc00700be109c01f80e9014e444c001847f016a181c0db864d025e014c3fb84dd0a06007c0dc82f7012502d63038bc70c5602d40d581bd020102d60038ca900a604bc315860706d21fdc26e85030a3214542af86ab044a3cf400f80919c0606e200fc6d30d3a04ac8258922800703a401f800308c22a744498a670122013c00f4091800e00fc074800308c22a744498a67014e0b2402f80630b8a0244491856120de05f47c581b10032247c3e680b511e1000e02f803f014e018c07485c5000606dc0bec0070ac24fe2048cd4102f9000e003805f08fe00fc053806301d2109c2e281b70ac241bc5eb8d85003205a40ed8003095e18dc00fca9d112a29b4544843724d61d344934003800e04bc59c8557003e0944359912b20b2000c048828501c9007e011801f090d076e48f87cd016a11da0dec6f7114906de6a0863702fb2a740dc889518462a2408080f5181904ae22f8926814f03a401f805f0b8a029c303817d0296001c213847f031a0acc004946f07a60fec095417d800e029c30380e9007e017c65493170297118408fc23d0371029e00380e9007e017c35080a71a8235c42308a9d037222546118a89023e4372094c2490976166a08fc03f01d2118407a8922814f03a401f805f084e171434386d30bc61a9c08f824b0252118454e889314ce06c428180c5123e047c12586650ace07442ff85fd036e302c1ec87fb00321b0c0534129800e1714213811f0496445c159800922aa072c44540e9800e00fc02f803d222603a40de8129036a052c00582c900820ecc3b8812a8297001c0a581f903f640220a5c0070fca149400c412980be00fc07481bd007a35042e28bc70296041e00384270b8a444c36981d70d66195c8958129020e076c257817c83b7001c238808f0aae059428181db2011041e003812908e21f9429285570032140c0838a4103b70bdc38e41d7800e015c2e29113270a1f9488c8251011e1b0c5944139800e109c2e2847122260ebc26b84ed011e497c226875302ca0b2409c83b30baa21e428c81f3197d06f60de8063000e19942b385c508e218bc65484ed0d861fec37983dd221906f60038471075e13b4654806281d3001c02f84270b8a444c01e803f13de06cc6a0814f01d2297432b81bb0fca05ac12586b303de376c6f78f2d00b906ee0fb808e81d300fc45c88b715562a2454e80e91f96201a0dbd12b222a00920a7c007084e1714238911313de0ebc26b813908a213b404785191bde01543a981812256053c12581ef044506ce00384270b8a444c3328143011e01743f293851bb6047a0a1c0070ace444c0c081a702c21b0c45d814f037e1c0a027c24909762564027892681eb06e40678a9d112a224c533886715121b4c0db8fcb060e24e407581430cbe06cc07a41b794ce1b4c4928927125a0c3496b82688357092425d827b12b105f6a0e89228297002c6cc412588e2109c7bd8c330abe0494243403f80be180401f4131800e17142b093f920de006426e8130807f001c02f801d0f0200dc2308a9d112a224c5368a8914ce00fc0a58607020212bc64c8131800e17142b093f920de00640988781122a107c8958025048e08720a5c0070b8a15849fc906f0032293403681310f0200dc1008d071b0a195c0b4828900060394257891f0a2e1a5201fc00700be00743c0803708c22a7444a8a891126299c01f83711a820a7c0dc84af019e0bdc099800b02960c1c0aa80e7122a12ec25f89510f4625647b8851682ab17148958d0718aa06d4123824d003200941fd8c8682970034493892f11c224b46088c6702aa0c62099c0071ad20824976403f8f0200dc332803f013e181c64c8100806f001c01b8f071a41017e02f8a59078204cc63281a90e1a3502099c14b00be0f0452c803d1a8204ca0a5c05f14b231940a5817d03532a740c2ca8b02c505f61e086071a82006c615414b800e017c1e0801d006331940184133826604360868c6b1279017e02f814b18ca2a7444a889314da299c29780b10361052e02f8bc70da600f46328a9d112a224c5448a67029605f46a080f11f96)))) (q (q (ReplayFast.packedGroup 6 0x3f4c10d8bbd068a2a941b68cdf095a042432b80b4812f248c00385df05660024a37816d01fa062c001825f05961b4c29380a7003a025c8aa81cd1f5a0bdc3c388ab114a02c44198a67122e0644129828106e62bb200ec0070006098c01d80070006098c12f87cd003a3f4c10d8bbd154a0db425681090bf202d62fd85f5027e09d2053c00702da03f4489403b83923dfc2b58f8d0c5e0e7200ec00700060bdc7c6842300061b4c131862f07b2099435784ad095e195c2818bba8037001c69288951512000c17b8f8d04f21e1c25782648007000c00e801b0931007600d80031346001c0c6801b0006268c00d804d003a296401d86c5123a246430d80b5014e0b3406f40b5800e013400e8a590336017e4ca80a48077001c00d804d003a29641e08d711a82066c08688ab1052007452c8995122e2d84489402f88be253a00dc003016a02ec00e8601000e00bc48c801d14b2013402f8913097645d40e2891d07821dac1278d41053e029445585ab10520c2c00d866d007606d464786b4814b0614692405f800e000c052801d00be247448c8601009a007452c891718ca12d40e240f7800e00ac7f68fbe8193044c49c401f92860a9c477401d8006007c4d1801f00061264003818d01920074362801f0c6e013400e891d1232186c11e802a8193001c00f8b1d0239007e001801f016b05b46a1408391ca0aac465404581de129a00fc371003a1b4c0c4801f0a5a01140178923009a244c487891d08c202ec48c809d0c3607142d688930056133c2668a67060e3a7c3c889d51b361662022c0070006007c022804d003a247405289190c36248c14b808311562aac8a98d3e8107001c60380f1095e0bdc04783c726bd01160d180068057349454580f0803f001c0158c65003a248c1b8804d122e007c48983b10139007e0268c65003a248c1b8809d1126020c5338045000e3c1c00f408395561b4c064401d8006007404189a31ae21262053cb1d000d020e00e8923000e000c4d185c7009a126414b819b031a0024058809722aa51bc0d881cb116e2a2410587ef0c0e222a00ec0070006020c00e8d428107029c491804d000e020c07b81331a4235a417b8a4d07fa195c89580f102f22452017c02f000d029e0418003052e1b4c491804d122e02d40a18665014d050e48b804d122613146328b37053d029e12785c71dd2159c09580831a52001c52680a71e6504fe5078006816b001c095824f0b8e3c1c4b08007160e108c1d986b30cae113c05a41358cde1064359412b800e060467b41299672001a08fc021129904760038003093203f44d14113854e239207fc8e311d20dcc47240cd8ba2033207dc93d076224e207ac8eb05562342077c51506c503ae00382ad1e4903a632f81ac806f1e0401b400380060132019c033000d0216287808481bf04a4080403380ae09840194091800e1704572816f1792177402c809081b314440ab4091a226024205dc02b000d017602e8006816b137c509408d868a06444914083800e16ec2b0818680bf001c783801a806331942a140298976023200fc05f12c1000e001801f005200f40418a59034200c424f8895151246d425d824912a2249c9248952810700a401e8003003e2f1c018849f113e1e7411e87648063001c00f80290d42063430385dd023d00a6001801f0052296405a80831a82000c01885ef0dc22462018c007010600a436d8003003e17343f08031067211c444a8a89040a12bc05c81a70cae0882041c02914b2007c0018083016b02d444a8a8919320812041c007005219dc2b38a590006007c07d85ef123226bc44a8a89040a0364257808f2226328407882f70baa403c0b285ff0c0a0fc409140298006007c0148d41010602d444a8a89040a07ac0f080bb01ea308a041c0070006007c014808322261f842f78919135e059c44a82f718462ad49c0900881070ce444a88931512299c0f581e10ee641a448e40298052000c05a80830052000c00f80b5112a2a2406f40b5953a26bc22f86a48107000c81e8029112a224c54480b48053001c00f8bc7000600a404187e10bde24644d7889511262a2453381350c36037e11e80f08107007c5e380030672224c533813f2176248a014c0070006007c1d79113010617bc48c89af112a224c5448a67040a12bc7ce82c9123a248c30d81b101e2140c17b84a5094e175414783d9070a00a2041c0070006007c3f08339112a224c5448a67040a248c25787730cae020c2e68143011d02ee34e8fcb025502de30d81fc812703144c540899ece186c15b401f800e0224001801f007a16fc015801d0bba0d4452c86d3153a225444d88931512220441780930372040426084bb097e249c4a988cb12a22394183850f05b616cc4ea822a8127001c2b086db0c0e11742c54089800e000c00f801d0112118452c8a9d112a2a24049867519320a7a049ccdb03510226001801f14b202242f78601135e2254544891d05be31ac48b4089800e007c00e8601006303ec018403f98ca06a200fc0070006007c3038089012600f400e85dd007d024e0038089003e181c001801d0126118401fca9d112a2a2408084bb007d024e0038089003e000c78380fe8113001c0448003003a118405d4089800e007c3038003086600f478380830a5a17bc4d78895151203c455a829d016e246201fc959007e) (q (ReplayFast.packedGroup 6 0x9446688951126299c54489a314b21b4c33394190c36188c49f81d304da117c02d401f80c6007c01286d308be01dc0158895112629b45448a67105e3adc11b8281013a117c0b68077112620bc5338281112a2a2411b802b14da3adc44d8881005214b400182cb11c6069c1178d790b32197453d4081971603b41c04063803e0094014806514b214b40b6800912720324472894f12b2127c14e889511362a2444080f125ae18c40a6401f804a00a40328a590a5a05b400480711316250c4a988ef003e39ec03b829d182200ac44a8893113e133c1888a8914ce1e7402d87a9171609bc1148062804b002400189e9004a080c362800313d2009410180d9021a04f40a0817f01010506369845f00ee00ac44a889314da2a24533882f1d6e08dc140809d02da01dc44a8ab50ae224fa09ec02900ca244a086c0d9000627a4012820300520194004895302fe25da06cc00313d2009410180d585be02de004891c813b09b42f0406b84da2442031c7d51075017e4d7889314ce1b4c06c402982da000c4f4806b00c602742b08c650052017c0d485ab01f100a6035806318ca0274014816d0012181c0e589a3119a225454481770f761884311804312250276031806b00120274362805e813b002409e86c5001201ac031802918ca359c11a406380d605b4004800313d2027406a8063020222ac55588cd004a080a031c09d18ca00240b68a59124601ac30381cb1346018c466409d801202dc06a810111562aac632809c81ab01ac90b40b780122964491806b027a029c035800918ca08d404e816d06e60432053c0b7231501ae0a480a702da01ac4d18009000627a42f789af112a2ad45448c6501aa0374635802b12da0bdc0a0820a81ab000c0b6800900d617bc63280a713d2181ca05813d0ace3c7425a827905ee082c80789df1f59029e05380028197181c007940a817b27a41d786cc808701c43ca80cb0f4e1ef402140639126299c44a8a8902da00243698911122e24744898239054a073c13681d302b10026004870d00c5003600680d4800f02f400340d781ae001a0e1c1c3000d08961d08006844711cc0034221867a001a10fc397000d08761cd8006842b0f1c003421391ae001a108c38b000d082e804800684132b9c003420784fa001a051c0a3000d02e605c8006840b0b1c003408b8116001a01ac035000d080e79280068403131c00341ff9bde001a0fecc49000d07ee2f5800683f3098400341f7801a14a2036c06d000d07d64f7800683e71ce400341ef881a001a0f5c87b000d07a6399800683cb2a0400341dd9792001a0edc295000d075e2768006839b3c1c00341cb8d42001a0e2c5dd000d06fe3d68006837b2db400341b798de001a0dacc79000d06c6223800682b700340ad41ad8e86001a0d5d463000d069e006831883473fbc00341a1a5ca001a0cec257000d066e8ca8006832f47d40034191a4be001a0c6c38f000d061e2ea8006830b30940034179a172001a0bacf8d000d05c67c7800682df35cc003416b98b2001a0b4ca6f000d0596570800682c71ee4003405980b2001a02bc057000d014e029800682c32704003415f851a001a0abc287000d052e149800682870a3c0034043801a010a096c325000d043e193800682170c74003410782e2001a07ec165000d03360b48006817705bc00340b182c2001a04cc2ad000d009615980068013000c0318aaf009a001c0b6800300c60f0452c825f1a82319437a80bb0052058c02f81a9114a16ac14b89a3016220741848009025a51bc04c8835100a3e3401291390712065c14840bb800e319403183c11a8205b40018a5904be01ac4d181b9153a0bdc44a90091512054463580dd11d2319c4b5406b800e05b407e4063809a018c0b6800300d6109c00385d1031a15840be906f1f1a00640298261015202ec33282568177001c2b0906f1f1a17440be8257000e18ac2b18e9104b240da03cc91f017501ae003800302da018c035818d13460524632804880d7001c0c5818d04be01ac31585630076098c06687cd16722da4334406b800e062c2e8818d04be01ac36385650d821f3c3a191fb04ae41647c68c8d0e8e21c2035c0070ba241bc9fc8f8d003202b4029826104ad018e031804c80cb001c26b83af24bd018e032806b0216018c0b689a3193201e414e810102862d3a031c00700ae01ac0b68065084e000c12f85c503ae052c3f284e91bb60e3c03186b30d7205946a0912b0a9e14fc08380af20b20d14087414b800e015c23f825f0a4a497c66b8f8d071e1b0c807821e82170194035814b02da268c54e88951512055c080810b053d055e0b689a3153a225455a8003095e02ec9108119123102ee003825f0175052e00180a70c6d050e22f811d91ca16c44a740bb84c600ec05d4065924601ac032816d13460a2c001406582da062c0358003014e268c0718527153a225455a8a890202462c2b885b100ca2392089c0030076006a086c3b11279029e0038057075e3e7427184df00320e3c0b287cf0e8501ae035804c812f051416d406b9ae2025c491816d014e245c283806b1a821482035c6870bc631940358910812f025c02640df800e097c97282630076247c05dc7cd095601bc1ec842e812f35c404b40b5953a2a2c14f403b800e098c01d401b800e34944498a670006098c12f87cd0036) (ReplayFast.packedGroup 6 0x5940778ec6809726bc4498a671a821b4c370897500ce25da014c0310036000c0148919000a0ce413388948063006c002800313d20b2c36985e3006202340258d43011226bc14e88f512fa236c4c588951136224c26084bf08ce2a244408799105e00ac2878093034e0dc416480f68127078c10681528113006c48e8919000a350c006404b8036001400182cb0da650640448d251126227c533882f01261e74310861b0c4603d446885170a1e197434689d7022e012a046c0310006178c00d8005011a00a419c8499112a224c14e8a8914ce1304078891d12220c44491805f8da609b402f408d8036001436980891a4a224c16f80928063000c2b3801b000a0ebc04680311a8626bc14e8895095e2a2407882f701360b040c780951245026e001800513d20b240c3900f17fe0fac30283d9036102566328567000600144f48035043e05cc009850319563fac69c82b519ea2fda018c003012a006c0468030812b073410f408d8ace02f41d789e90c0e032c10f8f1d016601d426f84e302ea0aa400c407582e612ac55283d9036d01c6471893f00ea2502032c2c91232068c48d4047824a0f840a58f050d3601643a9801908860ffa00dc01b008e3504018c005234e225455a91dc80371a1c00286d30bc600c42308d25112601c400d403b89820c4c12a401b80ca001401884611a4a225454480030ace19948998047007601e40c580e30202006c1394065800a00c4230804700ca022e687891280cb1a9c00284610006037c089403180061994023800500620b240328005000627a41b7805d03f501ae2b3866522661f94238808f092a0f42031c567000600142e282d305920192018c04700121a1c00286a7234e24640d9889d109a224c533800509321b4c488891702f600c428880ab069a29d2004c0030012018a023c00500060b2c1b8804708c2349444a8ab5151201ac6a0829f0056033c045808d1a1e12fc4a7895100ea2392046c005008e01ac045800b08c2349444a8a89053e12bc046891502a90236023806b000a11846a08d25112a2a2414f8ab51a31022e00284611a8200ac692889515120a7c067800302160dc41658099122604ac68784cd034e07543e7819c80d7001402384611a4a224c34380030da6178c2b38665226601ac03c80719a1e03144ac406b800a01c4005804706e2000c035848504c601de0b0849525bd01c6002804708c234944498a671226343c0214047806e01c40078d4106e2001400182cb0da63194692802b112a2aac55a8a89053e033c023800f000a002c001810b13d201dc96f8359010317148688495083a39bc1e68449029501de001800f02c207f410c805381661714141404798d612fc029804712d601d608a81a6801f000c085800513d2171c0df824f039a04d404592df0f02003c17740718006042c00289e90ace199401a91330146350c038860719520a7402c84af029608140618e6f21a20f42038d133043a0dbc96f820500b20b0a017c0050cce343c356861b005d01461ab805080d7001436991751a4a343c555811f12b1019631781b080c727a41d7809504c605d44f5900f030d015e08581f306b601d2029c8f5004223a2021c003000a026408586d3013e098c16781610a06023201ac359038e07f2019c4c1097e01ec0ad85728053042c04c8201042a06f4102400f98ae058a004c3af000600144f480df034202541318175037e0064177805909c604ea002c04d02da002400189e9001e00142d58033005200d42b081ab119a22545448177020216cc1e74029806600142d5800f005205b4004800313d2181c01a8561035603e42c4858b119a0ed408380cd112a05d4094801902ee04bc05485b301ca1e144724035800a00243624033800a00a4004800313d207d40a485ee800b003c01a80050572244a002c035001e00a40b68009000627a40fa89a3135e0a7444a889b095e2a243cc819101e22c1c17b820b00660544807809b13d60bb44bb919b11d6040c08281950002001436c4035801e00a40b680090006181c05b860b0c42188c02980d50ac2072c4d189af112a2a2401a805700c225443a787130085015e0b689a3001e188c31089591932117c021c0431dd500d602b8035002e041c0c6403593d200d43f2820680a702dc3118607001e05b4004806300a6143406a81cb134623340f688951226197454481d300bd018e05b861b001e00a40b68009000627a4369805703ea268c4d7889314ce16142b389190a1a145c1078657160e339488c4053816e1884007816d00060b2c124869d127209e4286868903ed009636d85670cee0dbc108400f804a003c05b801f8b66237a007ca591246000c014816d001200944d1800f053a12bc03288cd112a2a2407882f700a602dc296889b1102018c11b80cf003e227c3ce889314ce1b4c035831113aa237c7e1823301020b72035c2cb11c6069c0ea8d79003200547194053815a014c09780e480c7033c49c88e50c620c44420400f816e007c0148065001205b401288cd112a227c3ce8a891346000c52c852d00e2181c31086231226018c4a486fb23a6074c1198015001e1ea40ba80e701661f54515812117e1018e369816d001200a403280251346233405b89130c462254536889314ce2a2422f829b00d6016a00fca59016e018c00f892280c700a4032800902da))) (q (q (ReplayFast.packedGroup 6 0xc76780128003013400a8001000627a46768005038a296400b802b005a12645ab889515121f5c019802f05ee084c06b93ab02de072a019c0150e1a0002016c02b002e0054000800313d2001408581e506ba180417693ab03f2066c45f402b802e0054000800313d233b452c80050fae00ac0308635005a05d4109402b802a005c300802a805f1eec38980f08057005452c80010ac6000c1ae800522ea0294303821d00ae276a00ac015009900860508002802b005414b8001000a000c4f482031a85005600b8001002a00140e2808a802b248c0108001002a00f40008005135e07144498a67112a2a24488891b003609bc48981d3005d0086000800313d2005400289af038a226c3cc8881112a2a2453682cb06e203ac010898511ea005c4ac829b0056262c64a8237034e35e41518657024d00ae4ac8f37026225ca010c00300020dc400a8005135e071444d8881112a2a2453682cb002e008448e8913046e0a6c48d8c950cb2054c0d34021800204c400b8371030626ba00bc03d0001005649180010bc600140e289af004200540158017009e267c2dd82090089005e4d78895151229b400182cb017e005c49c8eeb03ee41f200bc9af1126299c01d8016805700044d78021002a00140e2889314ce244401d837f123a005e0e7805e802b00140e28003006600d402582c9030a005c3e68051002a247c0ba8019015a00aa028c89d109a224c5338895151229b455586d3123a03ec13681cf00fa09fc028811b02b1012e4f480bb0396034c31a8e0b0f9a05d405681970cd6086c03a40358006158400289e9017a00d416480170096043c02c82128097158470581dd0032165c06040358122181c0e540338ac216ec104862b0026062c16940218002000c00289af038a22545448a6d05960dc40258033123a02fc0108035122500860198001135e224c00186d306e200140e28aab0042245c5339081021615844f48c5b00e608443f28065036a382a032c9e902160bb40b081f118b615842fe80af225900ce001800100ca087c30386351c160a7401980ad095e031a025c9e901d60572022c665043213ea01aceeb20fa079c034403382ea27a451582ed015a4b4a017c7af1376185c14e81b9099a206200bc017020e05c2014c0bb0ba608840d2864d004f01640c64025896a11f200dc34d01d1004e03c812d13d2098c4ad8078800300040264007800600241d780c302160b3c27184930b510006002800108c2001c0458a588003000c003801b0026296400289e9004a12640b382f7004e0624164818703d2050c8078223170e01641768001160d009e0038a590006006c0098d41000a009424c829d097e059c06791a7112620bc44d88810da6009c468897512ee0adc49f850f06220f5c4eb40278006001c00d80131a8200140128499053a29648d3889515122ad401940258006001c00d80131a822964002835d0c0207f40d780251a8626bc14e8895096a219c0c9896a804b042c4f48099044a076c5c340138db629642b380250cee08440098d4f03d600061b280008037001c52c8005000627a41e08aaf146235048d38499112a0a7455a8a89096a03744b581a305920624019400d82aa0d6c0134007800a00a42308d25112a2a24006801b03c20bdc017800301ae000c006800500521184692889314ce2254433801b0da60dc401a8959129e25440038952806b001400d802908c2349444a889b11020034544829f03c2033c00182cb099a069c0ef8035009500ae4f4821b00890036017801b000a00a4230802b1a1e020c4ac894f001a254a015c02f000a00a42308d25112a2a2400d800313d2019c16480710056040417b806f0f9a051c0a1406f895e000c4f4807b047201bc0e3821b0942127203dc003000a129c0b984a527563c741ec8179024501c60178067000a006c01482c90eae159c00189e90c0e032c78e81d1016601c412a82f71f5a32ac7bf81c10f9a03440a184ad01c2090a038c607095e029c03883410f9a0f640ba8f7e80cf000c002802908c23494018c895151200c4032c10b0f9a07247bf8c5b09462e8496f402f800a00a42308d25112a489c0328005003600a42308d250932224c5338067005e24744888d0f005600ec188805f12b1019e00180670ace00a400284611a4a225454489e90f9a01ec015810105ee12bc0688cab225a08e403781c704361284302407b8006019c3e68065000a006c014849913d2181c0658f1d016601c412a82f71f5a32ac17781c101a212b4084891f07b204fc09b4071895e01bc05340678ace27a405881812625019600d8005005211846928895156a226c4408a8900060b2c1b889130132343c04f803103c20a7c06784cd034e077c03d804b92ea2f2c92d8976806b349403388948063000c01a821f0c0e0404257806f047100a600d800500060b2c0188d41009600a403283711a8602244d7829d02ce25f444a84c1097e069c033cab5151201ea032c029009600c46a0801b000a000c16586d30eae26bc14e8167112a226c44984c1097e2ad4440882f00e20c444ea87a300ca23d446d898513162e64233808480cb299c00286d300be05147b380c4809700c4002800313d200a46a189af112a0194018801b000a00a46a18d41053a0444033804b1245019e25783af000611c404781d70ad21d4c07e823f235a) (ReplayFast.packedGroup 5 0x463280b5096a00564b485b111d1004e0048005001e1d5c0038d410002248c2f7800313d204e463281b9153a0bdc449818714ce403c48c8bf30b62096a007c0090002248c51385ef000a002c00189e906e2042c01b8d4318ca00940078013016600540118080802b000c96f8fc7201e07f2009c0010bde000c0858005001627a40b0821b01024b7a007c00300ba08143e781ac800f002400089230bde00140038461023a003c3ab8015153a03fc44e80fb0b6221348c5918d0f2d003e0048001000e047400284610bde000c4918a2706e2350c00a8a9d004a00c2003c009000217bc4918a27000a002c00180071a8601ac632802506e2062c0314009801e00f400180bb039605a41fd818d000a00240ba8013042e070a009c0030176072c0b483fb031a27a410180010b56034c0f740118036016a007c0090d8a0002004c003001205ac0e58005038a513444a8a6d017618fc0c68029002e244a004c0050006002452c8a31155e0f046a08499007e000c0048a31000a0f0424c8d41155e1b6c18489e9160e1b3463281ff03720bdc0a1814b033241e2004c009001e00440098d41000a118424c944d016a06e444a88930976092426083111512299c4ac809712a1004e008800f00121a9c2f186870da60014230802c8023004c6a0800f000a002423086870312000424c944d016a06e444a80cf156a244c266801d0622004443185b702b615e200ec005093202d4266944d112a219c6a081b9019e000c1658941034e07640c94013801e00042d580030d4e004c0c5801c801f000c004891302160dc4002846113d21b4c099800f0976009c14f88a51246036c48b402789761a1c00189e905961b4c3538025122e036c2838825114a211c29b8d8706163bac1bc8c06804b1b4c54e82af122d003e001810b026602640048087242e04044528a670086000c085800513d205940a193ab044500260138009001e001400189e90932009405a845b18ca00ac01787e500aa052c0ff805d03023c12017c02b084e003c002800313d202e40dd85690162060433780468057003c002800302ea04b41d9877d09d2015422b80f30376055c0c086a328f1009600780050d4e00ac48880251189009e0138008805b01fca264027896a12bc0078005000600ac48b8427011e06ec2b480b1030219bc1f08f05024a1a6c3b78027003100ae0d989168013003c0028009093200ac05a814f18c900ae00780091a8212bc007800509320ebc001814f031631940dc82f70056000c01680b10f9d00b600180b3225600042d589e902be014c0cf8038805727a410d8a2b154a129a00bc00508c23a9200aca9d112a)) (q (ReplayFast.packedGroup 3 0x2c00085ab000e05f42b0906f0032000c0ba8009000a0b24036400b8016003400280091a86001c0e28048801700042d5800702fa15848378019001a0014004800b00060084056848500ed003601e80078012000400280030bde001c52c8a31155e0f043ab8016800f002400080051246001c6a0800f08c20474006875703722a7405a8893019e299c00e8119062200444ba400d80120004007811d000a11840038d41124617bc005800313d2350c76480b50976003400a8000801f002400085ef000a002c00189e9001e0b240098041076605d40b8814300b2110c02e80fd0ea5004e0098009000a003c3ab8007002f) (ReplayFast.packedGroup 0 0x497009a0024000801f123a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2452929 : (runProg 6 (evenMask 217) (s2452929,get4 s2452929 0) p2452929).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  intro h27 h33 h35 h43 h58 h64 h91 h115 h122 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u3 := (R u33 (R u1 Z11 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u97 := (R u33 Z1640 33)
  have u34 := (R u35 (R u33 (R u1 Z1644 1) 33) 35)
  have u37 := (R u35 (R u33 (R u1 Z1653 1) 33) 35)
  have u41 := (R u35 (R u33 (R u1 Z1655 1) 33) 35)
  have u49 := (R u35 (R u33 (R u1 Z1656 1) 33) 35)
  have u99 := (R u35 Z1746 35)
  have u36 := (R u43 (R u35 (R u33 Z1748 33) 35) 43)
  have u39 := (R u43 (R u35 (R u33 Z1757 33) 35) 43)
  have u51 := (R u43 (R u35 (R u33 Z1760 33) 35) 43)
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u100 := (R (R (R Z4065 u27 27) u36 36) u91 91)
  have good : Claims4 f s2452929 := ⟨⟨⟨⟨⟨⟨(R u65 Z31 65),Z3591,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1113 7),(R u71 Z1988 71),(R Z2750 u125 125)⟩,⟨⟨Z559,Z3829,Z559,Z559⟩,(R Z1295 u58 58),Z2268,(R u115 Z2849 115)⟩,⟨⟨(R u71 Z721 71),Z4055,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1486,Z2381,(R u57 Z3111 57)⟩,⟨⟨(R u115 Z928 115),Z4159,(R u115 Z928 115),(R u115 Z928 115)⟩,(R Z1612 u64 64),Z2579,Z3310⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3690,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1155 71),(R u100 Z2048 100),Z2767⟩,⟨⟨(R (R Z602 u5 5) u9 9),Z3866,(R (R Z602 u5 5) u9 9),(R (R Z602 u5 5) u9 9)⟩,Z1390,Z2317,Z2893⟩,⟨⟨(R Z761 u8 8),(R (R Z4075 u27 27) u91 91),(R Z761 u8 8),(R Z761 u8 8)⟩,Z1510,Z2424,Z3199⟩,⟨Z985,Z1629,(R u115 Z2642 115),Z3353⟩⟩,⟨⟨⟨Z440,Z3746,Z440,Z440⟩,Z1193,Z2150,Z2792⟩,⟨⟨(R u6 Z638 6),Z4015,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1422 u91 91),Z2339,(R u121 Z2936 121)⟩,⟨⟨(R u65 Z824 65),Z4097,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1532,Z2466,Z3237⟩,⟨Z1039,(R u100 Z1838 100),(R u115 Z2677 115),Z3422⟩⟩,⟨⟨⟨(R Z473 u66 66),Z3799,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u121 Z1251 121),(R u43 Z2227 43),(R (R Z2829 u39 39) u51 51)⟩,⟨⟨(R u70 Z677 70),Z4034,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1455,Z2361,(R (R Z3074 u58 58) u64 64)⟩,⟨⟨Z873,Z4136,Z873,Z873⟩,Z1570,(R u121 (R u115 Z2516 115) 121),Z3294⟩,⟨(R u6 Z1073 6),(R (R Z1904 u69 69) u97 97),(R u100 Z2693 100),Z3510⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z3602,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u7 Z1126 7),(R u71 Z2000 71),Z2754⟩,⟨⟨Z569,Z3835,Z569,Z569⟩,Z1309,Z2280,Z2860⟩,⟨⟨(R u71 Z729 71),Z4060,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1491,(R u43 Z2388 43),(R u57 Z3118 57)⟩,⟨⟨Z951,Z4163,Z951,Z951⟩,Z1616,(R Z2588 u122 122),Z3314⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3710,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1168,(R Z2061 u72 72),Z2776⟩,⟨⟨Z612,Z3875,Z612,Z612⟩,Z1394,(R Z2326 u125 125),Z2899⟩,⟨⟨Z772,Z4081,Z772,Z772⟩,Z1514,(R Z2433 u107 107),(R (R Z3206 u122 122) u125 125)⟩,⟨Z1001,Z1635,(R u115 (R Z2646 u99 99) 115),Z3376⟩⟩,⟨⟨⟨Z450,Z3759,Z450,Z450⟩,Z1200,Z2158,Z2797⟩,⟨⟨(R u6 Z648 6),Z4019,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1426 u91 91),Z2343,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z832 65),Z4101,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1537,Z2472,Z3246⟩,⟨Z1048,(R u100 (R Z1846 u99 99) 100),(R u115 (R u100 Z2681 100) 115),Z3441⟩⟩,⟨⟨⟨Z501,Z3805,Z501,Z501⟩,(R Z1263 u91 91),Z2235,Z2835⟩,⟨⟨(R u7 Z688 7),Z4040,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1465,Z2366,Z3083⟩,⟨⟨Z880,Z4140,Z880,Z880⟩,(R Z1582 u91 91),(R u121 (R u115 Z2529 115) 121),Z3298⟩,⟨(R u70 Z1086 70),(R u6 Z1925 6),(R Z2722 u49 49),Z3522⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3613,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1139 71),Z2025,Z2758⟩,⟨⟨Z576,Z3854,Z576,Z576⟩,(R Z1319 u122 122),(R (R Z2302 u37 37) u41 41),(R Z2880 u64 64)⟩,⟨⟨Z739,(R (R Z4064 u27 27) u91 91),Z739,Z739⟩,Z1496,Z2398,Z3158⟩,⟨⟨Z973,Z4167,Z973,Z973⟩,Z1620,(R Z2593 u122 122),Z3320⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3718,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1178,(R (R Z2112 u97 97) u107 107),Z2783⟩,⟨⟨Z619,Z3879,Z619,Z619⟩,Z1414,Z2330,Z2907⟩,⟨⟨Z781,Z4086,Z781,Z781⟩,Z1519,Z2437,Z3211⟩,⟨Z1013,Z1639,Z2662,Z3384⟩⟩,⟨⟨⟨Z457,Z3764,Z457,Z457⟩,(R Z1210 u72 72),(R Z2166 u122 122),Z2803⟩,⟨⟨(R u70 Z661 70),Z4025,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1431,Z2351,(R u57 Z3000 57)⟩,⟨⟨Z845,Z4118,Z845,Z845⟩,Z1549,Z2478,(R Z3258 u125 125)⟩,⟨(R Z1055 u69 69),(R u100 (R Z1850 u99 99) 100),(R u100 Z2685 100),Z3469⟩⟩,⟨⟨⟨Z527,Z3817,Z527,Z527⟩,Z1275,(R u100 Z2260 100),(R u115 Z2839 115)⟩,⟨⟨(R u7 Z697 7),Z4045,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1478 u125 125),Z2371,Z3097⟩,⟨⟨Z889,Z4145,Z889,Z889⟩,Z1587,(R (R (R Z2562 u34 34) u49 49) u58 58),Z3302⟩,⟨(R u70 Z1095 70),(R u70 Z1941 70),Z2729,Z3550⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3617,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1148 71),Z2040,Z2762⟩,⟨⟨Z580,Z3861,Z580,Z580⟩,Z1386,Z2309,(R Z2885 u64 64)⟩,⟨⟨Z752,(R (R Z4070 u27 27) u91 91),Z752,Z752⟩,Z1502,Z2412,(R (R Z3181 u58 58) u64 64)⟩,⟨Z979,Z1624,(R u115 Z2627 115),Z3335⟩⟩,⟨⟨⟨Z417,Z3735,Z417,Z417⟩,(R Z1187 u8 8),(R (R Z2140 u41 41) u58 58),Z2787⟩,⟨⟨(R Z628 u69 69),Z3883,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1418,Z2334,Z2911⟩,⟨⟨(R Z789 u72 72),Z4091,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1525,(R Z2459 u64 64),(R Z3233 u64 64)⟩,⟨Z1032,Z1736,(R (R Z2672 u36 36) u51 51),Z3390⟩⟩,⟨⟨⟨Z466,Z3780,Z466,Z466⟩,(R Z1215 u72 72),(R u43 (R Z2193 u41 41) 43),Z2808⟩,⟨⟨(R u70 Z670 70),Z4030,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1450,Z2357,(R u121 (R u115 Z3027 115) 121)⟩,⟨⟨Z863,Z4122,Z863,Z863⟩,Z1562,Z2484,(R Z3263 u125 125)⟩,⟨(R u6 Z1065 6),Z1886,(R u100 Z2689 100),Z3489⟩⟩,⟨⟨⟨Z540,Z3825,Z540,Z540⟩,(R Z1291 u58 58),(R u100 Z2264 100),(R u115 Z2844 115)⟩,⟨⟨(R u7 Z706 7),Z4049,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1482,Z2377,(R Z3102 u122 122)⟩,⟨⟨(R Z897 u66 66),Z4150,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1599,(R (R (R Z2566 u34 34) u49 49) u58 58),Z3306⟩,⟨(R u70 Z1102 70),(R u70 Z1949 70),Z2742,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),Z3593,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97)⟩,(R u7 Z1118 7),(R u71 Z1993 71),(R Z2751 u125 125)⟩,⟨⟨Z560,Z3830,Z560,Z560⟩,Z1301,(R u100 Z2269 100),(R u115 Z2850 115)⟩,⟨⟨(R u71 Z723 71),Z4056,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1487,Z2382,(R u57 Z3112 57)⟩,⟨⟨(R u115 Z931 115),Z4160,(R u115 Z931 115),(R u115 Z931 115)⟩,(R Z1613 u64 64),Z2580,Z3311⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3696,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1156 71),(R u100 Z2049 100),Z2768⟩,⟨⟨Z607,Z3868,Z607,Z607⟩,Z1391,Z2320,Z2894⟩,⟨⟨(R Z763 u8 8),(R (R Z4076 u27 27) u91 91),(R Z763 u8 8),(R Z763 u8 8)⟩,Z1511,(R Z2429 u107 107),Z3200⟩,⟨Z988,Z1630,(R u115 (R Z2643 u99 99) 115),Z3372⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u9 9),Z3749,(R (R Z442 u2 2) u9 9),(R (R Z442 u2 2) u9 9)⟩,Z1194,Z2152,Z2793⟩,⟨⟨(R u6 Z642 6),Z4016,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1423 u91 91),Z2340,(R u121 Z2937 121)⟩,⟨⟨(R u65 Z826 65),Z4098,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1533,Z2467,Z3243⟩,⟨Z1041,(R u100 Z1839 100),(R u115 Z2678 115),Z3425⟩⟩,⟨⟨⟨Z474,Z3800,Z474,Z474⟩,(R u121 Z1252 121),(R u43 Z2229 43),(R (R Z2832 u39 39) u51 51)⟩,⟨⟨(R u70 Z679 70),Z4035,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1457,Z2362,(R (R Z3075 u58 58) u64 64)⟩,⟨⟨Z875,Z4137,Z875,Z875⟩,Z1575,(R u121 Z2519 121),Z3295⟩,⟨(R u6 Z1074 6),Z1905,Z2700,Z3512⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3606,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u7 Z1127 7),(R u71 Z2004 71),Z2755⟩,⟨⟨Z570,Z3837,Z570,Z570⟩,Z1312,(R (R Z2297 u37 37) u41 41),Z2862⟩,⟨⟨(R u71 Z730 71),Z4061,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1492,Z2392,(R u57 Z3122 57)⟩,⟨⟨Z962,Z4164,Z962,Z962⟩,Z1617,(R Z2589 u122 122),Z3315⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3712,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1170,(R u121 Z2096 121),Z2780⟩,⟨⟨Z613,Z3876,Z613,Z613⟩,Z1395,(R Z2327 u125 125),Z2900⟩,⟨⟨Z775,Z4082,Z775,Z775⟩,Z1516,(R Z2434 u107 107),(R (R Z3207 u122 122) u125 125)⟩,⟨Z1002,Z1636,Z2647,Z3378⟩⟩,⟨⟨⟨Z451,Z3760,Z451,Z451⟩,Z1202,Z2161,Z2800⟩,⟨⟨(R u6 Z650 6),Z4021,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1428,Z2345,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z834 65),Z4114,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1538,Z2473,Z3247⟩,⟨(R Z1051 u69 69),(R u100 (R Z1847 u99 99) 100),(R u115 Z2682 115),Z3443⟩⟩,⟨⟨⟨(R (R (R Z524 u67 67) u91 91) u107 107),Z3806,(R (R (R Z524 u67 67) u91 91) u107 107),(R (R (R Z524 u67 67) u91 91) u107 107)⟩,Z1269,Z2236,Z2836⟩,⟨⟨(R u7 Z691 7),Z4041,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1468,Z2367,Z3084⟩,⟨⟨Z882,Z4142,Z882,Z882⟩,(R Z1583 u91 91),(R u121 Z2532 121),Z3299⟩,⟨(R u70 Z1089 70),(R u70 Z1935 70),(R (R Z2723 u37 37) u49 49),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3614,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1142 71),(R (R (R Z2033 u8 8) u36 36) u39 39),Z2759⟩,⟨⟨Z577,Z3858,Z577,Z577⟩,(R Z1320 u122 122),Z2304,(R Z2881 u64 64)⟩,⟨⟨Z746,(R (R Z4066 u27 27) u91 91),Z746,Z746⟩,Z1497,(R u43 Z2401 43),Z3178⟩,⟨Z976,Z1621,(R u115 Z2621 115),Z3328⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3719,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1181,Z2117,Z2784⟩,⟨⟨Z622,Z3880,Z622,Z622⟩,Z1415,Z2331,Z2908⟩,⟨⟨Z784,Z4087,Z784,Z784⟩,Z1520,Z2450,Z3227⟩,⟨Z1019,(R u100 Z1730 100),Z2665,Z3385⟩⟩,⟨⟨⟨Z459,Z3775,Z459,Z459⟩,(R Z1212 u72 72),(R Z2167 u122 122),Z2804⟩,⟨⟨(R u70 Z664 70),Z4027,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1434,Z2353,(R u57 (R u43 Z3002 43) 57)⟩,⟨⟨Z856,Z4119,Z856,Z856⟩,Z1550,Z2481,(R Z3259 u125 125)⟩,⟨(R Z1056 u69 69),(R u100 Z1851 100),Z2686,Z3470⟩⟩,⟨⟨⟨Z528,Z3818,Z528,Z528⟩,Z1277,Z2261,Z2840⟩,⟨⟨(R u7 Z700 7),Z4046,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1479 u125 125),Z2372,(R Z3099 u122 122)⟩,⟨⟨(R Z892 u66 66),Z4146,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1588,(R (R Z2563 u49 49) u58 58),Z3303⟩,⟨(R u70 Z1097 70),(R u70 Z1944 70),Z2730,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u7 Z295 7),Z3619,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1150 71),(R u100 Z2042 100),Z2764⟩,⟨⟨Z590,Z3862,Z590,Z590⟩,Z1387,Z2311,Z2887⟩,⟨⟨Z755,(R (R Z4072 u27 27) u91 91),Z755,Z755⟩,Z1506,Z2416,(R Z3183 u58 58)⟩,⟨Z980,Z1626,(R u115 Z2629 115),Z3337⟩⟩,⟨⟨⟨Z421,Z3737,Z421,Z421⟩,(R Z1189 u8 8),(R (R (R Z2141 u34 34) u41 41) u58 58),Z2788⟩,⟨⟨(R Z631 u69 69),Z3884,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1419,Z2335,(R u57 Z2919 57)⟩,⟨⟨(R Z790 u72 72),Z4093,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1526,(R Z2460 u64 64),(R Z3234 u64 64)⟩,⟨Z1034,(R (R Z1744 u66 66) u97 97),(R u115 Z2674 115),Z3413⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3782,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1216,Z2223,Z2810⟩,⟨⟨(R u70 Z673 70),Z4031,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1451,Z2358,(R u121 (R u115 Z3036 115) 121)⟩,⟨⟨(R (R Z866 u2 2) u17 17),Z4132,(R (R Z866 u2 2) u17 17),(R (R Z866 u2 2) u17 17)⟩,Z1563,Z2485,Z3291⟩,⟨(R u6 Z1067 6),Z1892,(R u100 Z2690 100),Z3491⟩⟩,⟨⟨⟨Z552,Z3826,Z552,Z552⟩,(R Z1292 u58 58),Z2265,(R u115 Z2845 115)⟩,⟨⟨(R u71 Z714 71),Z4050,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1483,Z2378,(R Z3104 u122 122)⟩,⟨⟨Z898,Z4151,Z898,Z898⟩,(R Z1609 u64 64),Z2570,Z3307⟩,⟨(R u70 Z1103 70),(R u70 Z1950 70),Z2745,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z3595,Z141,Z141⟩,(R u7 Z1120 7),(R u71 Z1994 71),(R Z2752 u125 125)⟩,⟨⟨Z563,Z3831,Z563,Z563⟩,Z1306,(R Z2272 u107 107),Z2856⟩,⟨⟨(R u71 Z726 71),Z4058,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1488,(R u43 Z2383 43),(R u57 Z3116 57)⟩,⟨⟨(R u115 Z937 115),Z4161,(R u115 Z937 115),(R u115 Z937 115)⟩,Z1614,Z2583,Z3312⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3707,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1158,Z2051,Z2770⟩,⟨⟨Z609,Z3873,Z609,Z609⟩,Z1392,(R Z2323 u125 125),Z2895⟩,⟨⟨Z769,Z4077,Z769,Z769⟩,Z1512,(R Z2430 u107 107),Z3204⟩,⟨Z999,Z1633,(R u115 (R Z2644 u99 99) 115),Z3373⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u9 9),Z3756,(R (R Z443 u2 2) u9 9),(R (R Z443 u2 2) u9 9)⟩,Z1196,Z2154,Z2794⟩,⟨⟨(R u6 Z644 6),(R (R Z4017 u27 27) u91 91),(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1424 u91 91),Z2341,(R u121 Z2938 121)⟩,⟨⟨(R u65 Z828 65),Z4099,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1534,Z2469,Z3244⟩,⟨Z1043,(R u100 Z1841 100),(R u115 (R u100 Z2679 100) 115),Z3427⟩⟩,⟨⟨⟨(R u43 Z481 43),Z3801,(R u43 Z481 43),(R u43 Z481 43)⟩,(R u121 Z1260 121),(R u43 Z2230 43),(R u115 Z2833 115)⟩,⟨⟨Z682,Z4037,Z682,Z682⟩,Z1460,Z2363,(R Z3076 u58 58)⟩,⟨⟨Z876,Z4138,Z876,Z876⟩,Z1576,(R u121 Z2523 121),Z3296⟩,⟨(R u6 Z1076 6),(R u6 Z1920 6),Z2704,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3610,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1129 7),(R Z2005 u99 99),Z2756⟩,⟨⟨Z574,Z3839,Z574,Z574⟩,(R Z1317 u122 122),(R Z2299 u41 41),Z2863⟩,⟨⟨(R u71 Z732 71),Z4062,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1493,(R u43 Z2394 43),(R u57 Z3123 57)⟩,⟨⟨Z964,Z4165,Z964,Z964⟩,Z1618,(R Z2591 u122 122),Z3316⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3713,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1172,(R u121 Z2100 121),Z2781⟩,⟨⟨Z616,Z3877,Z616,Z616⟩,Z1412,(R Z2328 u125 125),Z2903⟩,⟨⟨Z777,Z4083,Z777,Z777⟩,Z1517,Z2435,(R Z3208 u125 125)⟩,⟨Z1003,Z1637,Z2658,Z3380⟩⟩,⟨⟨⟨Z453,Z3762,Z453,Z453⟩,Z1204,(R Z2164 u122 122),Z2801⟩,⟨⟨(R u6 Z651 6),Z4023,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1429,Z2346,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R u65 Z837 65),Z4115,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1543,Z2475,Z3255⟩,⟨(R Z1053 u69 69),(R u100 (R Z1848 u99 99) 100),(R u115 (R u100 Z2683 100) 115),Z3445⟩⟩,⟨⟨⟨(R (R (R Z525 u67 67) u91 91) u107 107),Z3809,(R (R (R Z525 u67 67) u91 91) u107 107),(R (R (R Z525 u67 67) u91 91) u107 107)⟩,Z1271,Z2239,(R u115 Z2837 115)⟩,⟨⟨(R u7 Z694 7),Z4043,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1476 u125 125),Z2368,Z3085⟩,⟨⟨Z884,Z4143,Z884,Z884⟩,(R Z1585 u91 91),Z2541,Z3300⟩,⟨(R u70 Z1091 70),(R u70 Z1938 70),(R (R Z2725 u37 37) u49 49),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3615,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1144 71),(R (R (R Z2034 u8 8) u36 36) u39 39),Z2760⟩,⟨⟨Z578,Z3859,Z578,Z578⟩,(R Z1321 u122 122),Z2306,(R Z2883 u64 64)⟩,⟨⟨Z749,(R (R Z4068 u27 27) u91 91),Z749,Z749⟩,Z1499,Z2410,(R (R Z3179 u58 58) u64 64)⟩,⟨Z977,Z1622,(R u115 Z2624 115),Z3331⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3722,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1184 u8 8),Z2130,Z2785⟩,⟨⟨Z625,Z3881,Z625,Z625⟩,Z1416,Z2332,Z2909⟩,⟨⟨(R Z786 u72 72),Z4088,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1522,(R Z2456 u64 64),Z3231⟩,⟨(R (R Z1025 u5 5) u17 17),(R u100 Z1731 100),(R (R Z2668 u36 36) u51 51),Z3386⟩⟩,⟨⟨⟨Z460,Z3776,Z460,Z460⟩,(R Z1213 u72 72),(R Z2168 u122 122),Z2805⟩,⟨⟨(R u70 Z667 70),Z4028,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1439,Z2354,(R u57 (R u43 Z3011 43) 57)⟩,⟨⟨Z858,Z4120,Z858,Z858⟩,(R Z1555 u27 27),Z2482,(R Z3260 u125 125)⟩,⟨Z1057,Z1880,(R u100 Z2687 100),Z3472⟩⟩,⟨⟨⟨Z530,Z3823,Z530,Z530⟩,Z1281,Z2262,Z2841⟩,⟨⟨(R u7 Z701 7),Z4047,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1480 u125 125),Z2374,(R Z3100 u122 122)⟩,⟨⟨(R Z894 u66 66),Z4148,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1590,(R (R Z2564 u34 34) u49 49),Z3304⟩,⟨(R u70 Z1099 70),(R u70 Z1946 70),Z2736,Z3564⟩⟩⟩,⟨⟨⟨⟨(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u39 39),Z3620,(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u39 39),(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u39 39)⟩,(R u71 Z1152 71),(R u100 Z2043 100),Z2765⟩,⟨⟨Z596,Z3863,Z596,Z596⟩,Z1388,Z2313,Z2888⟩,⟨⟨Z758,(R (R Z4073 u27 27) u91 91),Z758,Z758⟩,Z1508,Z2418,(R (R Z3184 u58 58) u64 64)⟩,⟨Z981,Z1627,(R u115 Z2638 115),Z3339⟩⟩,⟨⟨⟨Z433,Z3739,Z433,Z433⟩,Z1190,(R (R (R Z2142 u34 34) u41 41) u58 58),Z2790⟩,⟨⟨Z633,Z3885,Z633,Z633⟩,Z1420,Z2336,(R u57 Z2925 57)⟩,⟨⟨(R Z791 u72 72),Z4094,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1528,(R Z2461 u64 64),(R Z3235 u64 64)⟩,⟨Z1035,(R u100 Z1836 100),(R u115 Z2675 115),Z3415⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3783,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u57 Z1223 57),(R u43 Z2224 43),Z2815⟩,⟨⟨(R u70 Z674 70),Z4032,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1452,Z2359,Z3052⟩,⟨⟨(R (R Z868 u2 2) u17 17),Z4133,(R (R Z868 u2 2) u17 17),(R (R Z868 u2 2) u17 17)⟩,Z1564,Z2486,Z3292⟩,⟨(R u6 Z1069 6),(R (R Z1900 u69 69) u97 97),Z2691,Z3495⟩⟩,⟨⟨⟨Z553,Z3827,Z553,Z553⟩,(R Z1293 u58 58),(R u100 Z2266 100),Z2846⟩,⟨⟨(R u71 Z717 71),Z4052,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1484,Z2379,(R u57 Z3106 57)⟩,⟨⟨(R (R (R (R Z924 u3 3) u17 17) u27 27) u51 51),Z4152,(R (R (R (R Z924 u3 3) u17 17) u27 27) u51 51),(R (R (R (R Z924 u3 3) u17 17) u27 27) u51 51)⟩,(R Z1610 u64 64),Z2574,Z3308⟩,⟨Z1105,(R u70 Z1951 70),(R Z2747 u125 125),Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z3596,(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,(R u7 Z1124 7),(R u71 Z1999 71),Z2753⟩,⟨⟨Z564,Z3833,Z564,Z564⟩,Z1307,Z2276,Z2859⟩,⟨⟨(R u71 Z727 71),Z4059,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1490,Z2385,(R u57 Z3117 57)⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z4162,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,Z1615,Z2586,Z3313⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3708,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1163,(R u100 Z2054 100),Z2771⟩,⟨⟨Z610,Z3874,Z610,Z610⟩,Z1393,(R Z2325 u125 125),Z2896⟩,⟨⟨Z771,Z4079,Z771,Z771⟩,Z1513,(R Z2431 u107 107),(R (R Z3205 u122 122) u125 125)⟩,⟨Z1000,Z1634,(R u115 (R Z2645 u99 99) 115),Z3375⟩⟩,⟨⟨⟨Z448,Z3758,Z448,Z448⟩,Z1198,Z2156,Z2796⟩,⟨⟨(R u6 Z647 6),Z4018,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1425 u91 91),Z2342,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z830 65),Z4100,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1536,Z2471,Z3245⟩,⟨Z1045,(R u100 Z1842 100),(R u115 Z2680 115),Z3437⟩⟩,⟨⟨⟨(R (R (R Z495 u3 3) u9 9) u27 27),Z3803,(R (R (R Z495 u3 3) u9 9) u27 27),(R (R (R Z495 u3 3) u9 9) u27 27)⟩,(R u121 Z1261 121),(R u43 Z2233 43),Z2834⟩,⟨⟨Z686,Z4039,Z686,Z686⟩,Z1462,Z2365,(R (R Z3078 u58 58) u64 64)⟩,⟨⟨Z878,Z4139,Z878,Z878⟩,(R Z1581 u91 91),(R u121 (R u115 Z2525 115) 121),Z3297⟩,⟨(R u6 Z1077 6),(R u6 Z1921 6),(R (R Z2721 u37 37) u49 49),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3611,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1130 7),Z2011,Z2757⟩,⟨⟨Z575,Z3840,Z575,Z575⟩,(R Z1318 u122 122),(R Z2300 u37 37),Z2865⟩,⟨⟨Z735,(R (R Z4063 u27 27) u91 91),Z735,Z735⟩,Z1494,(R u43 Z2395 43),(R u57 Z3124 57)⟩,⟨⟨Z966,Z4166,Z966,Z966⟩,Z1619,(R Z2592 u122 122),Z3318⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3716,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1176,(R u121 Z2109 121),Z2782⟩,⟨⟨Z618,Z3878,Z618,Z618⟩,Z1413,Z2329,Z2906⟩,⟨⟨Z778,Z4085,Z778,Z778⟩,Z1518,Z2436,(R (R Z3209 u122 122) u125 125)⟩,⟨Z1004,Z1638,Z2660,Z3382⟩⟩,⟨⟨⟨Z454,Z3763,Z454,Z454⟩,Z1207,Z2165,Z2802⟩,⟨⟨(R u6 Z653 6),Z4024,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1430,Z2348,Z2999⟩,⟨⟨Z840,Z4116,Z840,Z840⟩,Z1544,Z2477,Z3257⟩,⟨(R Z1054 u69 69),(R u100 (R Z1849 u99 99) 100),Z2684,Z3446⟩⟩,⟨⟨⟨(R (R (R Z526 u67 67) u91 91) u107 107),Z3816,(R (R (R Z526 u67 67) u91 91) u107 107),(R (R (R Z526 u67 67) u91 91) u107 107)⟩,Z1274,Z2242,(R u115 Z2838 115)⟩,⟨⟨(R u7 Z695 7),Z4044,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1477 u125 125),Z2369,Z3096⟩,⟨⟨Z886,Z4144,Z886,Z886⟩,(R Z1586 u91 91),Z2554,Z3301⟩,⟨(R u70 Z1093 70),(R u70 Z1940 70),(R (R Z2726 u37 37) u49 49),Z3546⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3616,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1146 71),(R u100 Z2038 100),Z2761⟩,⟨⟨Z579,Z3860,Z579,Z579⟩,Z1375,Z2307,(R Z2884 u64 64)⟩,⟨⟨Z751,(R (R Z4069 u27 27) u91 91),Z751,Z751⟩,Z1500,Z2411,(R (R Z3180 u58 58) u64 64)⟩,⟨Z978,Z1623,(R u115 Z2625 115),Z3333⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3733,(R u65 Z412 65),(R u65 Z412 65)⟩,(R Z1186 u8 8),(R (R (R Z2138 u34 34) u41 41) u58 58),Z2786⟩,⟨⟨(R Z627 u69 69),Z3882,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1417,Z2333,Z2910⟩,⟨⟨(R Z787 u72 72),Z4089,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1523,(R Z2458 u64 64),(R Z3232 u64 64)⟩,⟨(R (R Z1027 u5 5) u17 17),(R u100 Z1733 100),(R (R Z2670 u36 36) u51 51),Z3388⟩⟩,⟨⟨⟨Z463,Z3778,Z463,Z463⟩,(R Z1214 u72 72),(R Z2169 u122 122),Z2806⟩,⟨⟨(R u70 Z668 70),Z4029,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1440,Z2356,(R u121 Z3026 121)⟩,⟨⟨Z860,Z4121,Z860,Z860⟩,(R Z1560 u27 27),Z2483,(R Z3261 u125 125)⟩,⟨(R u6 Z1063 6),Z1881,Z2688,Z3473⟩⟩,⟨⟨⟨Z538,Z3824,Z538,Z538⟩,Z1283,(R u100 Z2263 100),(R u115 Z2843 115)⟩,⟨⟨(R u7 Z703 7),(R (R Z4048 u27 27) u91 91),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1481,Z2376,(R Z3101 u122 122)⟩,⟨⟨(R Z896 u66 66),Z4149,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1593,(R (R (R Z2565 u34 34) u49 49) u58 58),Z3305⟩,⟨(R u70 Z1100 70),(R u70 Z1947 70),Z2738,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u71 Z311 71),Z3689,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1153 71),Z2045,Z2766⟩,⟨⟨(R (R Z601 u5 5) u9 9),Z3864,(R (R Z601 u5 5) u9 9),(R (R Z601 u5 5) u9 9)⟩,Z1389,Z2315,Z2889⟩,⟨⟨(R Z760 u8 8),(R (R Z4074 u27 27) u91 91),(R Z760 u8 8),(R Z760 u8 8)⟩,Z1509,Z2422,Z3198⟩,⟨Z982,Z1628,(R u115 (R Z2641 u99 99) 115),Z3341⟩⟩,⟨⟨⟨Z437,Z3742,Z437,Z437⟩,Z1191,Z2147,Z2791⟩,⟨⟨(R u6 Z635 6),Z3886,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1421,Z2337,(R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58)⟩,⟨⟨(R u65 Z821 65),Z4095,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1531,Z2464,(R Z3236 u64 64)⟩,⟨Z1037,(R u100 Z1837 100),(R u115 (R u100 Z2676 100) 115),Z3417⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3793,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u121 Z1249 121),(R u43 Z2226 43),Z2821⟩,⟨⟨(R u70 Z676 70),(R (R Z4033 u27 27) u91 91),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1453,Z2360,(R (R Z3073 u58 58) u64 64)⟩,⟨⟨Z872,Z4135,Z872,Z872⟩,Z1569,Z2487,Z3293⟩,⟨(R u6 Z1071 6),(R (R Z1901 u69 69) u97 97),(R u100 Z2692 100),Z3505⟩⟩,⟨⟨⟨Z557,Z3828,Z557,Z557⟩,(R Z1294 u58 58),(R u100 Z2267 100),Z2847⟩,⟨⟨(R u71 Z720 71),Z4054,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1485,Z2380,(R u57 Z3110 57)⟩,⟨⟨Z925,Z4158,Z925,Z925⟩,(R Z1611 u64 64),Z2577,Z3309⟩,⟨Z1110,Z1952,(R Z2748 u125 125),Z3589⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2452929 ok2452929)
