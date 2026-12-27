import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2223028 : Store4 := (node (node (node (node (node (node (lf 141839281733636) (lf 3309873) (lf 141839281733636) (lf 141839281733636)) (lf 102816082665643) (lf 1468216364308684806) (lf 136904835915945)) (node (node (lf 84672462880915) (lf 3408231) (lf 84672462880915) (lf 84672462880915)) (lf 91882494582086001678942224) (lf 14027432133) (lf 69826572574767)) (node (node (lf 6241361941) (lf 15033491552) (lf 6241361941) (lf 6241361941)) (lf 136902151184537) (lf 5973286937) (lf 2072757)) (node (node (lf 95119098552483) (lf 139650191573046) (lf 95119098552483) (lf 95119098552483)) (lf 140200686117047) (lf 106390194929471084095537184) (lf 3187075))) (node (node (node (lf 1220741) (lf 3391803) (lf 1220741) (lf 1220741)) (lf 7315234859) (lf 44535120437257) (lf 1925227)) (node (node (lf 118207768879251) (lf 3408241) (lf 118207768879251) (lf 118207768879251)) (lf 8855301943827363070096) (lf 14027448519) (lf 140203907735727)) (node (node (lf 4228128799) (lf 15033573472) (lf 4228128799) (lf 4228128799)) (lf 855787295844155546) (lf 121510733373595) (lf 141304224522429)) (node (node (lf 56628540137507) (lf 131954281152576) (lf 56628540137507) (lf 56628540137507)) (lf 1581121) (lf 9445746397715736690848) (lf 3293449))) (node (node (node (lf 110512261243017) (lf 3375433) (lf 110512261243017) (lf 110512261243017)) (lf 15906349229) (lf 128107668971721) (lf 62129722712109)) (node (node (lf 101715631349911) (lf 3539327) (lf 101715631349911) (lf 101715631349911)) (lf 101717107859607) (lf 101553901283135817486237712) (lf 62129856913457)) (node (node (lf 1318945) (lf 100066832859176) (lf 1318945) (lf 1318945)) (lf 103916399665309) (lf 139103322218653) (lf 141304358756543)) (node (node (lf 8486285992611741450374) (lf 131956428636256) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 141300197744801) (lf 13208364209916567142438) (lf 3277079))) (node (node (node (lf 1695879) (lf 3490133) (lf 1695879) (lf 1695879)) (lf 11745452199) (lf 129207314800843) (lf 132507057823917)) (node (node (lf 102815008792731) (lf 2031621) (lf 102815008792731) (lf 102815008792731)) (lf 35737953443865) (lf 761877) (lf 141303419347177)) (node (node (lf 1335331) (lf 125356405981236) (lf 1335331) (lf 1335331)) (lf 35738356211759) (lf 140202699612375) (lf 141304358969569)) (node (node (lf 101716705222821) (lf 16644915306) (lf 101716705222821) (lf 101716705222821)) (lf 111063963566275) (lf 57731273498665) (lf 3424547)))) (node (node (node (node (lf 1204359) (lf 3473717) (lf 1204359) (lf 1204359)) (lf 129205167038635) (lf 127007083520195) (lf 132506789388457)) (node (node (lf 3556974613) (lf 3539303) (lf 3556974613) (lf 3556974613)) (lf 132503030849709) (lf 15906480325) (lf 69826438324303)) (node (node (lf 12684861595) (lf 15704580202) (lf 12684861595) (lf 12684861595)) (lf 34638710399019) (lf 136903762043081) (lf 17249018041)) (node (node (lf 8412490009117514285188) (lf 125356808634426) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 105015911309471) (lf 141302345490653) (lf 3260675))) (node (node (node (lf 188423) (lf 3522875) (lf 188423) (lf 188423)) (lf 4094009381) (lf 99135754527527676485877768) (lf 13355938164705535279146)) (node (node (lf 100615985488019) (lf 3506545) (lf 100615985488019) (lf 100615985488019)) (lf 1387141674337476644) (lf 14966972619) (lf 140203773485263)) (node (node (lf 6375858207) (lf 2064401) (lf 6375858207) (lf 6375858207)) (lf 35738222026805) (lf 122060556427418) (lf 139104127525053)) (node (node (lf 88859811120685952352403462) (lf 123158724870216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 96716463925156082222497824) (lf 57731139018789) (lf 3260685))) (node (node (node (lf 368669) (lf 3490121) (lf 368669) (lf 368669)) (lf 3288719399) (lf 8560262138234951729288) (lf 62129722662957)) (node (node (lf 119309428007063) (lf 12214255621) (lf 119309428007063) (lf 119309428007063)) (lf 101167352037526) (lf 132505178595529) (lf 111225898279995991999184944)) (node (node (lf 53330676293661) (lf 125355600674856) (lf 53330676293661) (lf 53330676293661)) (lf 139101174472885) (lf 69825498701855) (lf 1153061708313116862)) (node (node (lf 26940786663461) (lf 126459138850916) (lf 26940786663461) (lf 26940786663461)) (lf 141300197728433) (lf 131407277777095) (lf 3473689))) (node (node (node (lf 927837191354318982) (lf 3408225) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040452263) (lf 1679437) (lf 9298240007368016167084)) (node (node (lf 120409073885339) (lf 17046683653) (lf 120409073885339) (lf 120409073885339)) (lf 101717107974297) (lf 1531274456746983444) (lf 141303419314353)) (node (node (lf 1306066984232058915) (lf 16912908340) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 69823350956063) (lf 140202699579599) (lf 141304224751857)) (node (node (lf 8560081976655523119240) (lf 16913399920) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 6778626117) (lf 62129454227529) (lf 3211559)))) (node (node (node (node (lf 1597587) (lf 3408183) (lf 1597587) (lf 1597587)) (lf 129205167022243) (lf 118211393151171) (lf 136905372803241)) (node (node (lf 810733704834072708) (lf 3457387) (lf 810733704834072708) (lf 810733704834072708)) (lf 106114751766697) (lf 5436465223) (lf 132507192090855)) (node (node (lf 14832378013) (lf 2031751) (lf 14832378013) (lf 14832378013)) (lf 1414164371881811994) (lf 123709622395033) (lf 141303956185305)) (node (node (lf 1368103) (lf 16644522042) (lf 1368103) (lf 1368103)) (lf 140200551833775) (lf 123709890896033) (lf 3449251))) (node (node (node (lf 1237127) (lf 3408193) (lf 1237127) (lf 1237127)) (lf 11611234469) (lf 119311039013063) (lf 131407411765419)) (node (node (lf 6715326495144419672198) (lf 3219847) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11363464596172608667668) (lf 16040845519) (lf 9372026984762366017742)) (node (node (lf 14966595743) (lf 109961363914776) (lf 14966595743) (lf 14966595743)) (lf 35738221977645) (lf 6510321741) (lf 69826438225983)) (node (node (lf 100617059377319) (lf 16644636744) (lf 100617059377319) (lf 100617059377319)) (lf 96718788228421268019740704) (lf 1603338648727093284) (lf 3211535))) (node (node (node (lf 1417373) (lf 3244363) (lf 1417373) (lf 1417373)) (lf 7449468971) (lf 181424653697099) (lf 132507057873101)) (node (node (lf 7969714099905612644488) (lf 1753221) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953558581) (lf 132506252353741) (lf 141303419363565)) (node (node (lf 123708011454623) (lf 16644374568) (lf 123708011454623) (lf 123708011454623)) (lf 9298023808194401697964) (lf 140202833862875) (lf 70927023743041)) (node (node (lf 57728185999397) (lf 16913301604) (lf 57728185999397) (lf 57728185999397)) (lf 9445602264933595545776) (lf 130857454854342) (lf 3195163))) (node (node (node (lf 663569) (lf 3514795) (lf 663569) (lf 663569)) (lf 35737416622121) (lf 6241787981) (lf 1957999)) (node (node (lf 120409073868947) (lf 12080701492) (lf 120409073868947) (lf 120409073868947)) (lf 136902151184567) (lf 122060287959238) (lf 8892402629997261095088)) (node (node (lf 93469629776035) (lf 109963377180726) (lf 93469629776035) (lf 93469629776035)) (lf 69823216672815) (lf 1843297) (lf 141304224555201)) (node (node (lf 1400875) (lf 17047715966) (lf 1400875) (lf 1400875)) (lf 125907840344261) (lf 132506789404901) (lf 3522857)))) (node (node (node (node (lf 172037) (lf 3522871) (lf 172037) (lf 172037)) (lf 1053944579064422562) (lf 7896134315035445444742) (lf 9150666052579048063144)) (node (node (lf 1252017190694215686) (lf 3309933) (lf 1252017190694215686) (lf 1252017190694215686)) (lf 7084346957107568115856) (lf 6375989319) (lf 140203907735783)) (node (node (lf 8117414157133615939732) (lf 12080021521) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399583387) (lf 1117012018962432152) (lf 17249050861)) (node (node (lf 56628003282983) (lf 123158187999296) (lf 56628003282983) (lf 56628003282983)) (lf 9371810785588751548574) (lf 9445746397716005191888) (lf 3383707))) (node (node (node (lf 40134926082057) (lf 3162439) (lf 40134926082057) (lf 40134926082057)) (lf 12685025453) (lf 119310502125705) (lf 129758144315562)) (node (node (lf 84628054252200188107210772) (lf 3408255) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1396149973103861782) (lf 62128917192783) (lf 9372026984762097385646)) (node (node (lf 12819095703) (lf 131951596797976) (lf 12819095703) (lf 12819095703)) (lf 106115557187757) (lf 123709890977949) (lf 14093889002892771967038)) (node (node (lf 127005338427555) (lf 2031834) (lf 127005338427555) (lf 127005338427555)) (lf 106115691421857) (lf 1062977070777794724) (lf 3326223))) (node (node (node (lf 647199) (lf 3342673) (lf 647199) (lf 647199)) (lf 11879702699) (lf 129206375243971) (lf 139104127639757)) (node (node (lf 7969822190145161560200) (lf 15435874309) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35737953558553) (lf 8855446076609906966672) (lf 132507192074449)) (node (node (lf 7084274890716363292816) (lf 102266661453876) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1564735) (lf 123710025162911) (lf 141304359002353)) (node (node (lf 97318121824421) (lf 16644882534) (lf 97318121824421) (lf 97318121824421)) (lf 9445602263833815416992) (lf 130857387475110) (lf 3178785))) (node (node (node (lf 1712273) (lf 3457381) (lf 1712273) (lf 1712273)) (lf 62125695672361) (lf 14027432139) (lf 69826572574823)) (node (node (lf 1946378261) (lf 13422362631) (lf 1946378261) (lf 1946378261)) (lf 136902151184565) (lf 122060220711062) (lf 2072825)) (node (node (lf 29140078370853) (lf 128655075131446) (lf 29140078370853) (lf 29140078370853)) (lf 106115691405471) (lf 53332690018337) (lf 141303419248833)) (node (lf 58827831894059) (lf 1026932878448541828) (lf 136905372803303) (lf 3260715))))) (node (node (node (node (node (lf 1204357) (lf 3375413) (lf 1204357) (lf 1204357)) (lf 129204361732267) (lf 1468229558850871302) (lf 128108608430249)) (node (node (lf 1220629) (lf 3424615) (lf 1220629) (lf 1220629)) (lf 91882494649641645356941328) (lf 14832771277) (lf 69826438324327)) (node (node (lf 85837127663781805736280084) (lf 15301640199) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136901614182553) (lf 123709622509769) (lf 1876149)) (node (node (lf 125905424130211) (lf 105565599039546) (lf 125905424130211) (lf 125905424130211)) (lf 140200686117039) (lf 106390194929471084095471648) (lf 3195139))) (node (node (node (lf 1351813) (lf 3440955) (lf 1351813) (lf 1351813)) (lf 3288703013) (lf 57729796874249) (lf 61030211084331)) (node (node (lf 100615985504407) (lf 3441009) (lf 100615985504407) (lf 100615985504407)) (lf 1482805) (lf 14966989007) (lf 140203773485287)) (node (node (lf 6375596059) (lf 16107044881) (lf 6375596059) (lf 6375596059)) (lf 103366643761306) (lf 122610245001371) (lf 16980484317)) (node (node (lf 56628540203047) (lf 16644571200) (lf 56628540203047) (lf 56628540203047)) (lf 35738356260913) (lf 9445746396616225063072) (lf 3178765))) (node (node (node (lf 6198790635083801870468) (lf 3408201) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8707709976289488486564) (lf 8560262142083443769540) (lf 59930565189709)) (node (node (lf 119307817394327) (lf 10201636888) (lf 119307817394327) (lf 119307817394327)) (lf 105015642742935) (lf 114912858317001) (lf 62129856716849)) (node (node (lf 53328528793625) (lf 102265856147496) (lf 53328528793625) (lf 53328528793625)) (lf 139100906021045) (lf 1135030266232406172) (lf 140754603065566)) (node (node (lf 8486322024707362447494) (lf 16644833376) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 106115557171377) (lf 1612345848116068390) (lf 3375385))) (node (node (node (lf 1433759) (lf 3318163) (lf 1433759) (lf 1433759)) (lf 12819226795) (lf 129207314768067) (lf 139104396091597)) (node (node (lf 120407194837147) (lf 2031749) (lf 120407194837147) (lf 120407194837147)) (lf 11511056563710617518104) (lf 565269) (lf 132507057856721)) (node (node (lf 2617548835) (lf 126455917625396) (lf 2617548835) (lf 2617548835)) (lf 35738356211743) (lf 122610245099679) (lf 141304358969537)) (node (node (lf 128105521160357) (lf 16913350762) (lf 128105521160357) (lf 128105521160357)) (lf 1613893) (lf 62129454243913) (lf 3457315)))) (node (node (node (node (lf 1335431) (lf 3506485) (lf 1335431) (lf 1335431)) (lf 102816082649251) (lf 118211393167559) (lf 136904835899593)) (node (node (lf 3557007381) (lf 3359083) (lf 3557007381) (lf 3557007381)) (lf 106114751783081) (lf 15906611405) (lf 69826438324271)) (node (node (lf 14832345243) (lf 16107044871) (lf 14832345243) (lf 14832345243)) (lf 34638576050203) (lf 119311441666201) (lf 16712016089)) (node (node (lf 8412526037914533249156) (lf 126456320278586) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 140200551866551) (lf 123710025212065) (lf 3293443))) (node (node (node (lf 319495) (lf 3178813) (lf 319495) (lf 319495)) (lf 7315234853) (lf 99135754527527676485861384) (lf 1630363545428901930)) (node (node (lf 118208171532435) (lf 3252619) (lf 118208171532435) (lf 118208171532435)) (lf 1387141674337476628) (lf 16040714443) (lf 140203773485231)) (node (node (lf 10805829787) (lf 2064529) (lf 10805829787) (lf 10805829787)) (lf 35738222026797) (lf 120960977551514) (lf 1153060608667254972)) (node (node (lf 96218610196643) (lf 125357748158536) (lf 96218610196643) (lf 96218610196643)) (lf 96718788228421268288241712) (lf 59930162274341) (lf 3293453))) (node (node (node (lf 630813) (lf 3539273) (lf 630813) (lf 630813)) (lf 4228259887) (lf 8560262142083443769480) (lf 13429734148749316948012)) (node (node (lf 119309428007061) (lf 12482723845) (lf 119309428007061) (lf 119309428007061)) (lf 855785096552431766) (lf 132506252353743) (lf 111225898279995991998988336)) (node (node (lf 53330676293657) (lf 126455112319016) (lf 53330676293657) (lf 53330676293657)) (lf 139101174472877) (lf 1576312652513787934) (lf 140203706269886)) (node (node (lf 26940786663433) (lf 128658162139236) (lf 26940786663433) (lf 26940786663433)) (lf 141300197728417) (lf 131407277777063) (lf 3490073))) (node (node (node (lf 139273) (lf 3440993) (lf 139273) (lf 139273)) (lf 16040583343) (lf 5167996997) (lf 8855504637150434525356)) (node (node (lf 102815008776339) (lf 10201653272) (lf 102815008776339) (lf 102815008776339)) (lf 136901614297269) (lf 122610110881991) (lf 132506789224625)) (node (node (lf 11208532131) (lf 139650057355316) (lf 11208532131) (lf 11208532131)) (lf 69823216705591) (lf 140202699579551) (lf 141304224751809)) (node (node (lf 8560118005452542083208) (lf 139654083887216) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 112713432342723) (lf 62129454227497) (lf 3309863)))) (node (node (node (node (lf 1597603) (lf 3424567) (lf 1597603) (lf 1597603)) (lf 837765199746654370) (lf 127007486173379) (lf 132506789159081)) (node (node (lf 810733705035423876) (lf 3506539) (lf 810733705035423876) (lf 810733705035423876)) (lf 132503030833321) (lf 6376005711) (lf 140203907735787)) (node (node (lf 12684861589) (lf 2064391) (lf 12684861589) (lf 12684861589)) (lf 1414163272302936090) (lf 136904298930329) (lf 141303956185273)) (node (node (lf 30239321546787) (lf 16912957498) (lf 30239321546787) (lf 30239321546787)) (lf 140200551833759) (lf 141302345474209) (lf 3482023))) (node (node (node (lf 1368199) (lf 3440961) (lf 1368199) (lf 1368199)) (lf 12684992683) (lf 128107132035271) (lf 130857723322570)) (node (node (lf 7895918115861830975622) (lf 3416479) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 846777897163456660) (lf 8781650092566125297862) (lf 9372026984762366017710)) (node (node (lf 10671579287) (lf 123155503644696) (lf 10671579287) (lf 10671579287)) (lf 35738221977629) (lf 6510321693) (lf 1720445434923434078)) (node (node (lf 127005338443943) (lf 16913072200) (lf 127005338443943) (lf 127005338443943)) (lf 96718788228420168508112928) (lf 1603340847750348836) (lf 3244303))) (node (node (node (lf 1679517) (lf 3342667) (lf 1679517) (lf 1679517)) (lf 4228243495) (lf 120410416455883) (lf 132507057873069)) (node (node (lf 7969822190145161576596) (lf 15033475168) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 31339772813353) (lf 132506252353737) (lf 132507192107217)) (node (node (lf 106113677893785) (lf 16912810024) (lf 106113677893785) (lf 106113677893785)) (lf 9298023808194401697948) (lf 123710025195679) (lf 70927023611969)) (node (node (lf 89462576903014139050622984) (lf 139653278580836) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 9445602264933595545760) (lf 130857454854310) (lf 3244315))) (node (node (node (lf 1187977) (lf 3375461) (lf 1187977) (lf 1187977)) (lf 62125695688745) (lf 7315529805) (lf 62129856929895)) (node (node (lf 837756402579759250) (lf 12214255623) (lf 837756402579759250) (lf 837756402579759250)) (lf 101717107875993) (lf 122060287959190) (lf 9445818464107209818288)) (node (node (lf 1351717) (lf 123157516910646) (lf 1351717) (lf 1351717)) (lf 69823216672799) (lf 53332690051161) (lf 141303956250849)) (node (lf 32438613270563) (lf 918844288368394372) (lf 136904835916005) (lf 3162411)))) (node (node (node (node (lf 303109) (lf 3211577) (lf 303109) (lf 303109)) (lf 1417261) (lf 8486430125394151096454) (lf 8855486620552901755048)) (node (node (lf 1252030385236402182) (lf 3342701) (lf 1252030385236402182) (lf 1252030385236402182)) (lf 8855234388183685070992) (lf 7449731143) (lf 132507192058063)) (node (node (lf 1302559) (lf 12482723857) (lf 1302559) (lf 1302559)) (lf 105015911211163) (lf 1117015867454455960) (lf 17249050845)) (node (node (lf 56628540153895) (lf 125357211287616) (lf 56628540153895) (lf 56628540153895)) (lf 9371810785588751483038) (lf 8302034753247350751392) (lf 3178761))) (node (node (node (lf 79790579942186610048679940) (lf 3211591) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 15906250925) (lf 128107132035269) (lf 130857655943338)) (node (node (lf 84628054252196339615170568) (lf 3441023) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1396146674501730326) (lf 53331750395977) (lf 9372022478413690945710)) (node (node (lf 14966579351) (lf 16644243480) (lf 14966579351) (lf 14966579351)) (lf 106115557187741) (lf 139103053766861) (lf 1720444884026638398)) (node (node (lf 127005875298467) (lf 2064602) (lf 127005875298467) (lf 127005875298467)) (lf 106115691389105) (lf 1892455) (lf 3277077))) (node (node (node (lf 9961593105864873607174) (lf 3375445) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879702695) (lf 129207314784459) (lf 139104127639725)) (node (node (lf 1269787) (lf 15704563818) (lf 1269787) (lf 1269787)) (lf 35737953542185) (lf 8855446076609906933904) (lf 132507192074417)) (node (node (lf 8264866511433774596240) (lf 105565196386356) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 35738356244535) (lf 140202833862863) (lf 141304359002337)) (node (node (lf 128104447402149) (lf 16913317990) (lf 128104447402149) (lf 128104447402149)) (lf 13356277955) (lf 1908841) (lf 3211553))) (node (node (node (lf 10134659219) (lf 3506533) (lf 10134659219) (lf 10134659219)) (lf 62126769446957) (lf 13758980293) (lf 62129856897103)) (node (node (lf 4093878299) (lf 13422878792) (lf 4093878299) (lf 4093878299)) (lf 136901614280873) (lf 1777753) (lf 2040037)) (node (node (lf 55528894308389) (lf 131953610063926) (lf 55528894308389) (lf 55528894308389)) (lf 140200686117051) (lf 70925010329681) (lf 9482770506746634698944)) (node (lf 58827831861283) (lf 1026932878649892996) (lf 132506789404873) (lf 3309867))))) (node (node (node (node (node (lf 1335429) (lf 3391797) (lf 1335429) (lf 1335429)) (lf 102815948431523) (lf 113812943986883) (lf 136905372803301)) (node (node (lf 29139004497941) (lf 3457383) (lf 29139004497941) (lf 29139004497941)) (lf 97318524526761) (lf 15906513101) (lf 61030076833871)) (node (node (lf 10805813403) (lf 15301927012) (lf 10805813403) (lf 10805813403)) (lf 9150449853405299277976) (lf 136904298930391) (lf 17249018089)) (node (node (lf 125905692598437) (lf 109963645616186) (lf 125905692598437) (lf 125905692598437)) (lf 140200686117023) (lf 106390194929471083827036192) (lf 3219847))) (node (node (node (lf 1613957) (lf 3473723) (lf 1613957) (lf 1613957)) (lf 4094042157) (lf 99135754527527676485877828) (lf 1630363545496281162)) (node (node (lf 118208171548823) (lf 3457393) (lf 118208171548823) (lf 118208171548823)) (lf 33538930286613) (lf 16040730831) (lf 131407411994831)) (node (node (lf 4228112407) (lf 2031633) (lf 4228112407) (lf 4228112407)) (lf 104466155389082) (lf 122060556427466) (lf 16980484285)) (node (node (lf 88858040197222780681601030) (lf 16913006656) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 35738356228145) (lf 1876069) (lf 3195149))) (node (node (node (lf 7379382255801213173892) (lf 3424585) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1433647) (lf 7969930299079227113608) (lf 59930565189677)) (node (node (lf 101715094462601) (lf 11275378728) (lf 101715094462601) (lf 101715094462601)) (lf 104465954168998) (lf 123709085573325) (lf 62129454063665)) (node (node (lf 53330676293663) (lf 109962437656616) (lf 53330676293663) (lf 53330676293663)) (lf 139100906021037) (lf 1826911) (lf 140754603065534)) (node (node (lf 8486322024707295297670) (lf 16913268832) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106115557171361) (lf 13208364209916567142438) (lf 3408153))) (node (node (node (lf 1695903) (lf 3342687) (lf 1695903) (lf 1695903)) (lf 16040452267) (lf 981897982156300482) (lf 139104396091565)) (node (node (lf 102814874558611) (lf 2064389) (lf 102814874558611) (lf 102814874558611)) (lf 106115288719541) (lf 5973254165) (lf 132507057660081)) (node (node (lf 2885984291) (lf 131953475846196) (lf 2885984291) (lf 2885984291)) (lf 69823350956087) (lf 140202699612367) (lf 141304358904001)) (node (node (lf 6789194545579406164104) (lf 139653681234026) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5167980613) (lf 62129454243881) (lf 3522851)))) (node (node (node (node (lf 1597575) (lf 3522869) (lf 1597575) (lf 1597575)) (lf 129204361715875) (lf 127007486189767) (lf 128108474212521)) (node (node (lf 10182836931263069331460) (lf 3391851) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 132503030849705) (lf 8707854109071898132676) (lf 69826438291535)) (node (node (lf 10805813397) (lf 16107233392) (lf 10805813397) (lf 10805813397)) (lf 11584834534455803985946) (lf 136903762043033) (lf 16712016057)) (node (node (lf 8412526040113556504708) (lf 128655343566906) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200551866543) (lf 141302345490641) (lf 3326211))) (node (node (node (lf 581639) (lf 3350935) (lf 581639) (lf 581639)) (lf 7315365933) (lf 128106595147973) (lf 131407546245323)) (node (node (lf 118209782145171) (lf 3449251) (lf 118209782145171) (lf 118209782145171)) (lf 1387139475112755220) (lf 14966972615) (lf 140203773452495)) (node (node (lf 10805829783) (lf 98966247473176) (lf 10805829783) (lf 10805829783)) (lf 33539064504365) (lf 122060489179290) (lf 2089087)) (node (node (lf 100616656707747) (lf 126457259802696) (lf 100616656707747) (lf 100616656707747)) (lf 96718788228421268288241696) (lf 1603340847951945796) (lf 3326221))) (node (node (node (lf 9887797121271134814212) (lf 3162443) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7449485359) (lf 8560262142083443753096) (lf 13429720636300764741676)) (node (node (lf 101715631349897) (lf 12885991488) (lf 101715631349897) (lf 101715631349897)) (lf 104465886920854) (lf 123709085556937) (lf 111225898279995991730552880)) (node (node (lf 87045020344130017658339344) (lf 128654135607336) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 139101174472861) (lf 123710025195735) (lf 2105473)) (node (node (lf 26940786647049) (lf 131956697071716) (lf 26940786647049) (lf 26940786647049)) (lf 141300197630113) (lf 128108608413863) (lf 3522841))) (node (node (node (lf 270353) (lf 3473761) (lf 270353) (lf 270353)) (lf 8781505959783715651750) (lf 6241755211) (lf 9298226494919463764140)) (node (node (lf 120407194820755) (lf 11275395112) (lf 120407194820755) (lf 120407194820755)) (lf 106115288719529) (lf 122610110881943) (lf 9445818464107210014928)) (node (node (lf 11476967587) (lf 102266795671606) (lf 11476967587) (lf 11476967587)) (lf 69823216705583) (lf 8265145767599913156766) (lf 141304224686305)) (node (node (lf 8560118009301034123400) (lf 2064632) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 125907571876035) (lf 57731139051561) (lf 3408169)))) (node (node (node (node (lf 873787397950718084) (lf 3473719) (lf 873787397950718084) (lf 873787397950718084)) (lf 1053937981860438178) (lf 127008023044291) (lf 136904835670185)) (node (node (lf 1237015) (lf 3539307) (lf 1237015) (lf 1237015)) (lf 132504104607917) (lf 7449747535) (lf 132507192090831)) (node (node (lf 14832345237) (lf 2064519) (lf 14832345237) (lf 14832345237)) (lf 1414164371814563866) (lf 136903761928345) (lf 136904835801273)) (node (node (lf 56627600613411) (lf 139650460008506) (lf 56627600613411) (lf 56627600613411)) (lf 7084410014100092207262) (lf 123709622460577) (lf 3514795))) (node (node (node (lf 1630343) (lf 3522881) (lf 1630343) (lf 1630343)) (lf 15906218155) (lf 114912455614601) (lf 130857723322538)) (node (node (lf 7896026205551422750854) (lf 3359103) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1499191) (lf 1712209) (lf 8855513644349823500462)) (node (node (lf 12819095707) (lf 125354526933016) (lf 12819095707) (lf 12819095707)) (lf 11658630518499585654812) (lf 123709890977997) (lf 1720445434923434046)) (node (node (lf 127005875314855) (lf 2031830) (lf 127005875314855) (lf 127005875314855)) (lf 106115691421881) (lf 15638241477) (lf 3260687))) (node (node (node (lf 1679533) (lf 3178833) (lf 1679533) (lf 1679533)) (lf 7449468967) (lf 129206509478091) (lf 139104127639781)) (node (node (lf 7969822186296669536392) (lf 15301640197) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 31339772813337) (lf 8265082710607389065360) (lf 132507192107185)) (node (node (lf 123708011454621) (lf 139649252048936) (lf 123708011454621) (lf 123708011454621)) (lf 9298010295745849426076) (lf 123710025162959) (lf 70926084087873)) (node (node (lf 89464347826477860678582308) (lf 128658296356966) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 9445602264933595480224) (lf 1071984270166769830) (lf 3277083))) (node (node (node (lf 1319057) (lf 3391845) (lf 1319057) (lf 1319057)) (lf 62126769446959) (lf 7315497029) (lf 69826572574827)) (node (node (lf 1286173) (lf 12482723847) (lf 1286173) (lf 1286173)) (lf 136901614297257) (lf 118761685827734) (lf 9445818464106941382832)) (node (node (lf 29139809902627) (lf 125356540198966) (lf 29139809902627) (lf 29139809902627)) (lf 106115691405495) (lf 53332690051153) (lf 141303956250817)) (node (lf 58827831877675) (lf 8412634141899923931268) (lf 128108608659657) (lf 3195179)))) (node (node (node (node (lf 565253) (lf 3309881) (lf 565253) (lf 565253)) (lf 3288703019) (lf 8486466157489704943750) (lf 9150634525732254580904)) (node (node (lf 87421443301523) (lf 3285391) (lf 87421443301523) (lf 87421443301523)) (lf 8855301943827497320592) (lf 7449862223) (lf 132507192058031)) (node (node (lf 2214846491) (lf 13422362641) (lf 2214846491) (lf 2214846491)) (lf 104466222637226) (lf 122610379350219) (lf 17249050813)) (node (node (lf 30239724199971) (lf 126456722931776) (lf 30239724199971) (lf 30239724199971)) (lf 9371810785588483047582) (lf 9445746397716005191840) (lf 3211529))) (node (node (node (lf 79791760533807327459983364) (lf 3227975) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12684992677) (lf 128107668906181) (lf 1941613)) (node (node (lf 84628054252200188107194376) (lf 3473791) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1396149973036613654) (lf 62128917192781) (lf 1974385)) (node (node (lf 14966841503) (lf 16912678936) (lf 14966841503) (lf 14966841503)) (lf 139101174472891) (lf 139103053766813) (lf 141304358887647)) (node (node (lf 127005875364007) (lf 125359358771296) (lf 127005875364007) (lf 127005875364007)) (lf 141300197744825) (lf 1612349146718330950) (lf 3211543))) (node (node (node (lf 1302663) (lf 3391829) (lf 1302663) (lf 1302663)) (lf 12819243183) (lf 120410416439491) (lf 139104396091621)) (node (node (lf 32437673631771) (lf 16107044869) (lf 32437673631771) (lf 32437673631771)) (lf 35737953542169) (lf 729157) (lf 141303419363537)) (node (node (lf 8265006124671624773776) (lf 109963242962996) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 35738356244511) (lf 140202833862815) (lf 141304359002305)) (node (node (lf 97318121824393) (lf 139653412798566) (lf 97318121824393) (lf 97318121824393)) (lf 13624713411) (lf 62129454243941) (lf 3277089))) (node (node (node (lf 10403094675) (lf 3539301) (lf 10403094675) (lf 10403094675)) (lf 62126769446953) (lf 14832738507) (lf 62129856897071)) (node (node (lf 2214830101) (lf 1753223) (lf 2214830101) (lf 2214830101)) (lf 106115288604825) (lf 6510288969) (lf 2039989)) (node (node (lf 55528894341157) (lf 16644489270) (lf 55528894341157) (lf 55528894341157)) (lf 106115691372719) (lf 106390194929471084095537232) (lf 9482770504547611443392)) (node (lf 10994520702001000833058) (lf 1630279) (lf 132506789404841) (lf 3178801))))) (node (node (node (node (node (lf 1597573) (lf 3424565) (lf 1597573) (lf 1597573)) (lf 129204227498147) (lf 118210990497987) (lf 132506789388489)) (node (node (lf 1946361877) (lf 3506535) (lf 1946361877) (lf 1946361877)) (lf 106114751783085) (lf 14832738501) (lf 61030076833839)) (node (node (lf 10537361557) (lf 15435874311) (lf 10537361557) (lf 10537361557)) (lf 1531963) (lf 123709622509721) (lf 17249018073)) (node (node (lf 6641602578041397330052) (lf 123157785346106) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 105015911309487) (lf 106390194929469984315408416) (lf 3227907))) (node (node (node (lf 73735) (lf 3506491) (lf 73735) (lf 73735)) (lf 7315267629) (lf 99135754527523827993837576) (lf 1630363545496281130)) (node (node (lf 118209782161559) (lf 3482023) (lf 118209782161559) (lf 118209782161559)) (lf 33538661720085) (lf 13893198023) (lf 131407411994799)) (node (node (lf 6375596055) (lf 2031761) (lf 6375596055) (lf 6375596055)) (lf 1548349) (lf 999920078253801626) (lf 16980353213)) (node (node (lf 88859811084653856798556166) (lf 139650862661696) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 35738356162593) (lf 59930430971941) (lf 3244301))) (node (node (node (lf 7379454313395251101828) (lf 3457353) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3288719403) (lf 8560226109437932765320) (lf 62129722662989)) (node (node (lf 119307280507017) (lf 12080685108) (lf 119307280507017) (lf 119307280507017)) (lf 104465954168982) (lf 123709085573321) (lf 111225898279995991999184976)) (node (node (lf 53328528777241) (lf 123156577386536) (lf 53328528777241) (lf 53328528777241)) (lf 139100906021021) (lf 69825498701903) (lf 140754602934462)) (node (node (lf 1384489) (lf 139653010145376) (lf 1384489) (lf 1384489)) (lf 106115557105825) (lf 1612349146650951718) (lf 3424537))) (node (node (node (lf 1695919) (lf 3375457) (lf 1695919) (lf 1695919)) (lf 12819226791) (lf 1053955576194228418) (lf 9298240007368016167116)) (node (node (lf 120407060603027) (lf 2064517) (lf 120407060603027) (lf 120407060603027)) (lf 101717107974313) (lf 6241689621) (lf 141303419314385)) (node (node (lf 2886000675) (lf 16644472884) (lf 2886000675) (lf 2886000675)) (lf 69823350956079) (lf 140202699612319) (lf 141304358772929)) (node (node (lf 8560118009301034123428) (lf 16644964464) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 6778593349) (lf 57731273269289) (lf 3178789)))) (node (node (node (node (lf 1335443) (lf 3359031) (lf 1335443) (lf 1335443)) (lf 129205167055019) (lf 127008023060679) (lf 136905372803273)) (node (node (lf 86321931657363) (lf 3441003) (lf 86321931657363) (lf 86321931657363)) (lf 132504104607919) (lf 5436465227) (lf 69826438291503)) (node (node (lf 12684894365) (lf 2031623) (lf 12684894365) (lf 12684894365)) (lf 1414164371881812010) (lf 136904298930377) (lf 16711884985)) (node (node (lf 8412526040113757855876) (lf 131953878499386) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 140200551866527) (lf 123710025113761) (lf 3350935))) (node (node (node (lf 1122439) (lf 3375425) (lf 1122439) (lf 1122439)) (lf 11879686315) (lf 110514274869385) (lf 130307900137643)) (node (node (lf 118209782210711) (lf 3187075) (lf 118209782210711) (lf 118209782210711)) (lf 1387141674136010772) (lf 16040714439) (lf 140203773452463)) (node (node (lf 12819112095) (lf 100065759117336) (lf 12819112095) (lf 12819112095)) (lf 33539064504349) (lf 1810525) (lf 70927023595583)) (node (node (lf 127004935774371) (lf 131954818023496) (lf 127004935774371) (lf 127004935774371)) (lf 96718788228421268288176160) (lf 1603340847951945764) (lf 3162383))) (node (node (node (lf 1417361) (lf 3195211) (lf 1417361) (lf 1417361)) (lf 3154468903) (lf 1663051) (lf 139104396091627)) (node (node (lf 6789122479188201341064) (lf 13422862408) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1515577) (lf 132505178579145) (lf 111225898279994892218925104)) (node (node (lf 106113677910169) (lf 131952670539816) (lf 106113677910169) (lf 106113677910169)) (lf 7084401006900703232156) (lf 123710025195727) (lf 70927023743073)) (node (node (lf 31338833158153) (lf 16644866148) (lf 31338833158153) (lf 31338833158153)) (lf 7121298999747529801888) (lf 131407143297191) (lf 3162395))) (node (node (node (lf 401425) (lf 3490145) (lf 401425) (lf 401425)) (lf 1450033) (lf 7315497035) (lf 9298240007367613317292)) (node (node (lf 120409073901723) (lf 12080021511) (lf 120409073901723) (lf 120409073901723)) (lf 106115288719513) (lf 122609976533143) (lf 9445818464107210014896)) (node (node (lf 11476983971) (lf 105565330604086) (lf 11476983971) (lf 11476983971)) (lf 69823216705567) (lf 9371954918370892693662) (lf 141304224686273)) (node (node (lf 8560118009301034107016) (lf 17047683198) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 125907840311491) (lf 62129453998121) (lf 3457321)))) (node (node (node (node (lf 73733) (lf 3506487) (lf 73733) (lf 73733)) (lf 1053944579064430763) (lf 127008023109831) (lf 9150666052579048063176)) (node (node (lf 30238650343447) (lf 3178861) (lf 30238650343447) (lf 30238650343447)) (lf 132504104607913) (lf 5302214727) (lf 132507192090799)) (node (node (lf 14832607389) (lf 17046683655) (lf 14832607389) (lf 14832607389)) (lf 105016045559963) (lf 1008925627905540248) (lf 1153058409375531192)) (node (node (lf 30239724216359) (lf 109964048269376) (lf 30239724216359) (lf 30239724216359)) (lf 9371810785588751548590) (lf 141302345441441) (lf 3547567))) (node (node (node (lf 1122313) (lf 3547567) (lf 1122313) (lf 1122313)) (lf 11879686309) (lf 128107668906183) (lf 1071986469458493610)) (node (node (lf 1253401) (lf 3383707) (lf 1253401) (lf 1253401)) (lf 1396149973103861798) (lf 53331750412361) (lf 9372026984762365821102)) (node (node (lf 14966579355) (lf 126454038577176) (lf 14966579355) (lf 14966579355)) (lf 106115557187765) (lf 139103322218715) (lf 1720445434923302974)) (node (node (lf 100617059360931) (lf 2064598) (lf 100617059360931) (lf 100617059360931)) (lf 106115691421873) (lf 128108474179749) (lf 3293455))) (node (node (node (lf 918828892453732484) (lf 3211601) (lf 918828892453732484) (lf 918828892453732484)) (lf 7449600047) (lf 120410282221763) (lf 130307900350637)) (node (node (lf 7969822190145161576584) (lf 15301910628) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35737953558569) (lf 8855378520966094717072) (lf 141303419363561)) (node (node (lf 123708011454617) (lf 100067638165556) (lf 123708011454617) (lf 123708011454617)) (lf 9298023808193998979228) (lf 140202833862871) (lf 141304359002361)) (node (node (lf 89464347826477860678565896) (lf 131956831289446) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 9445602264933327044768) (lf 127558852591782) (lf 3440925))) (node (node (node (lf 1450129) (lf 3424613) (lf 1450129) (lf 1450129)) (lf 35737416605737) (lf 7315628109) (lf 62129856929839)) (node (node (lf 2214830107) (lf 12886007872) (lf 2214830107) (lf 2214830107)) (lf 136901614297241) (lf 999917878962077846) (lf 9445818463007429755056)) (node (node (lf 55528894275619) (lf 126456051843126) (lf 55528894275619) (lf 55528894275619)) (lf 106115691405487) (lf 53332690051105) (lf 141303956119745)) (node (lf 58827026554915) (lf 1026930679425286276) (lf 128108608659625) (lf 3244331)))) (node (node (node (node (lf 1122437) (lf 3359035) (lf 1122437) (lf 1122437)) (lf 3020251173) (lf 1646665) (lf 9150666052578913616040)) (node (node (lf 100615582834835) (lf 3375473) (lf 100615582834835) (lf 100615582834835)) (lf 8855301943827497287824) (lf 14027448523) (lf 140203907735759)) (node (node (lf 2214846487) (lf 15033171985) (lf 2214846487) (lf 2214846487)) (lf 104466222637210) (lf 122610379350171) (lf 141304224653533)) (node (node (lf 56628003266595) (lf 128655746220096) (lf 56628003266595) (lf 56628003266595)) (lf 9371806279240076607646) (lf 9445746397716005126304) (lf 3227913))) (node (node (node (lf 79791760605864921497911300) (lf 3342663) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 15906218149) (lf 128106595131529) (lf 62129722712165)) (node (node (lf 88520954929301) (lf 3506559) (lf 88520954929301) (lf 88520954929301)) (lf 105015777091735) (lf 62128917192777) (lf 62129856946225)) (node (node (lf 8191210140627843104918) (lf 139648178307096) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399665325) (lf 139103322218701) (lf 141304358887615)) (node (node (lf 6715398561535624495238) (lf 126458870415456) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115691323553) (lf 1612349146718330918) (lf 3227927))) (node (node (node (lf 1433735) (lf 3424597) (lf 1433735) (lf 1433735)) (lf 16040468655) (lf 129206509461699) (lf 132507057823949)) (node (node (lf 155033153011739) (lf 16107217008) (lf 155033153011739) (lf 155033153011739)) (lf 31339638497305) (lf 729109) (lf 141303419363505)) (node (node (lf 8265006124671624741008) (lf 123157382692916) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 69823350956091) (lf 122610245099727) (lf 141304358969585)) (node (node (lf 128104984289447) (lf 131957099724906) (lf 128104984289447) (lf 128104984289447)) (lf 13624729795) (lf 57731273498697) (lf 3359011))) (node (node (node (lf 10403111059) (lf 3359079) (lf 10403111059) (lf 10403111059)) (lf 91880723694654925561987088) (lf 15906480331) (lf 69826572574799)) (node (node (lf 4093878293) (lf 15033171975) (lf 4093878293) (lf 4093878293)) (lf 136902151184553) (lf 6510288921) (lf 2072805)) (node (node (lf 88253503491431971867082756) (lf 16912924726) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115691372703) (lf 106389051217826615441096736) (lf 3162371)) (node (lf 10994736874783114616866) (lf 56630151028807) (lf 136904835915977) (lf 3211569))))))
set_option maxRecDepth 524288 in
private def p2223028 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e5602080ce972705bc18e4b91916a1b225c7c0410a2a035a5c6c1a10b7d2e2e30a85090e2d2e263418732970f084418e4b85880e13d25c1c5610e952ce61fe8b38970304ac082815a96ff05042c24b39896a111243fcb3910fd2df630a871696f71de426986f48cd30c9418e81091439198602d87af0f35197e330865e8ccf199c02a8668907322bc41c4b798cf216fa5bbc1b505892c5e2f58b1696eb0dac1884b73940e1cd45b8c35f12dd2dbe0dd82cc8733014c028866a872f0e64031839696772cec5034b6d928e27044e3898704fa0d7c1d54b6b8832128425786f096d30e245204b678a7e150402b434f80a601541a740a386fe028c1634b65890a13525b1c2d706b60ada5b0c19b146616f254bc033152d2d7e350838d0e892d6e0bd8b5b16652d7648880688f5f22bc3d74b5b94be0aa25acc3dd08cd21962de88650b5928ce51982b696af1d5c3a14b5584fa1b3a5a9c5dd0b59217e456885e90ef22b443b47c7915a1f1a5a8cb5111792cc62f08b30908b22b44224819906e20625a8c8850b792d3e008807f16192d360088415016213e25a5c5dd15562c8439b4b4996421cca5a3c1af0ba52d1645388a4968712fc2124b4186be1cd259fc63f0b5d1ece3d9805a90e31d74567486f90e221ba59ec01101e22c3259dc6c7116b22d459cc8b7113d2cde35c8632966b19cc2de4b3382f616ba598c17b0b612cbe31e85ac965b13fc0a58580965702241564b29833616fa593c4fd097e15f2592c75106ca2af4591c2b71176204e4568812964322ec441c8ad11052c7e0bd82a914be292258ec0a705de035a58dc0a701ad2c661fe8444962f09f43644b158cea1cca589cab50b5d21360a185848f470134228884d0f452c460dd85d8961f06ec2eb4b0d88ce14b241ac8c1075a1e5e3cb88349617119c2954b098d0616f2583c6830b7d2c161ad82b8960714cc5094b018c860fa42d6480f901e22dc3e1478391621e0a57fc1470171286650c805a88df18ac313846f08a10d8e0a283630761021604282aa95fb0ca41d64afb92561be44934af98f4601323c0c3e70b591dfe3c0877e95ef02241554af594be16ba426c8af10990d4e1ee847b07f10d461a9805106a12ab62688aac95e70bb4578c1b503d921861a6886095df1a740dc85d295db0bb41624aeb881e26c2574c1550a821672573c7430e8e0e145204ae58bde17944d8840f13b12b1620b8ac495c7122c02b85410cd92b8620a8ae10ba213e434e869b015e01a2570c013082a17442eb869d037d2b7e24383f895bb1a7437a4adb85be00e405e4ad995ae26b42f6894a95af177c2f0894495ab14b429284f900fe14f4079443189e610c427c4ad3825a04e41ea4a218a7a2882568c4ab093e1bd2567c3810e8d2b3617e815701ad2b2e28885a0957f10342e84805957e2012564c29707a12b1e0d682c8908f229c4234ac58d361742561c1910bb11e6643986790f3222d439d4ac183220b2255fc8b30fd92af61b2873690cb292c4394495892612523dcc8650f1f016c3c787b8957721fc45b8840952b2a542744aa9803a005c25f85e30cf22aa42154791900e0c443c8882295731a343994ab781e20c9232fc65f00ad1fc63cb87f0956b29744394ab3881e13d2558c01d003616c2557c6630ded2ab632f86f69513198c5444aab8cf216f2554ca630e692a9e1ba82c6954b06d42e94aa38ad22a863568742953f103c2e84a9d8e662a6e52e88668563006c00c8017017a0ac454cca910f892a5e1338068952b217c2c3879110d5288e51188b495270ff42de482b952220c224ac4950e650cd64158334952322cc4024a8f8a0613ca546c54d09e52a2e52e873490eb22cc43a4a898cca015a3e5c8710f952a1e2ab8746950b103c27b4a838d06171a540c80f116e20ba3e7c8af0f9d29fe09e839c94fb1cdc24e87348f63016c06f87b10fa322c43e84a7b852e0f5a3f7c343063d1e4e3c987ee94f3157c230852c94ef0cf418f4a7594ba200a539c1b5059129c6507880294df151427942e585ca0b1a536c56309f129ae17a82c894d3118c296480d8f2e2032533c2ff052e07b2430c34b00ad1e563ca886094cb2184438880a90bb22cc42e4a6394ba2102530c5b114bf21e44044a5d916e22d252dc56109f129661ff85bc94af238437c88e494ab0c3c40fc799103d294e00d8019055921263ca884894a3103c2eb483d915620f23fcc7d5113a1fe2527c2d303360ab42e18a4d9006292e45b887e94930f9c2d84a41895e2902523c2110c75291631f8626948706bc30085d6911722dc4454a4184d601a251fc75f0e8528f623f852a947708041904a398d3e28de3ac8742946b0adc2df8a33902a22164538884946306840d189fd93fa0002517c31b0a5928b61c7856b0e9528ae078852894530de418f48798f2621e2513c19b056d289638d874294471e6442d4a11800205f45084a218a76015a50fc3471419287631a863b048211fc02b4a1b84ce05c250cc7b10f4b01343c2c7850f491dfe3bf8000942f118c31c4a158116284e0008a11809a1dfc45787a2941f22dc4074a0d8cb6196402b4a0b88c228262b28524940f0dac39a4a05881e13c2501c9c50df2270a500c40513ff11741f049fd80b61e0c45887b093f71ec402d49f987ba18ca4fbc0a709e927d60da85d693e7273c4ec85dd13cd) (ReplayFast.packedGroup 6 0x2f260448bc910560aaa61ec2070c6930ee1948145075930e61978c3781160aaa5bcc8c10f2e22e43ef835f06520c4418783ab01be091c5bc4c3582620f52619c00d001200ca618c039085530be32384bd0d8d30160bd8adf0d1e3012616c723144218cc31a852108c2118c1178203040e23140048ad3010130ae12887b0985312a45ac4c2792d21be44b34c258d221742611c7d7118130864f88c1f8df227ba60ec5330a621e9260dc4e30b61306637d89d0982f19e450347cd8f9a222260ac17502f2284a609c3fd114d29961568a6509d1304649d8c0f814e0bbc1634c0d8df226e25fdc53117f5302e2f68a48981316c427182ac980f254c37c8950980b16c44fd84750f49300e325804d1135300605384f297ff05342c34bfd833206544fe4bfb897615f25f4c95117d2279a5fcc27d07552fde05382c697eb066c5834bf38dfe1bec4f64bf193ce19d44f04bef8cf22a745934bed8f2e23025f5c8df06d60b4c0cd8b2297d309f416d83aa97cf0dac15c4be58be617425f1c36f06da28625f0c7870fee07fa5efc4bf08512f76038806d0b092f6e4c986f913212f665cd89b497af2e5c4dc4bd58df227c25e9c6f912d12f463df87b2979f1be44a94bcd800220fa5cdc6f9136d2e5e37c89ba971f0d7c45b8a750e6d2de63e889fa916f0ca445b48eb91ee23aa5b8c4a3095a112a5adc2110cd12aae47089c3121e24944f3893b0b0215f40a38143097312f425c8a18950304c40ad4a7784ca09a40b8491583721762488c97d1322237c4f7490d84222ea431a4909975218ca482c067095218ec4588212920317ec2e848fd806a00c427a48fb86be0dac4b748f78e6e237c5b848f18ce61892476c13701e523ae4c18abd12d9237e1b5873691b7018c2b748d780c201742b748d38dae1b8431940738bd6273a023c073008d20560b48814809f003c1308213009e0022468c0ad058d233e03b823b119b08bc31a48c780a603ca462c03500661762461c633116219ba457c16d115d22de16d817b055122ce23183e0916318cc11a863a915f08c40c348ad86b60b5c0cd82b715020eaa455c5e116b5229e2ee8aaa802b237c00a489d91a222aa431c8cd114d213e473889c906f234c431482d91c6213a414c8db106d2086467882c8feb231c41447f39186208226cc8d70fe901a646287f2805f0dd453b401f803e00ba011c02309b1011e00f80468087007c0214045803e011201ec06b007900ee035803a807f01ac01f403d804e00f201dc027007500fe013803e801b0034034400b801601a2004c00900d100564868014915723f400a48a791ee005244ec9150029218e4808014909f244400a483792120052416c8fb002920a64788014904323ac00a47f5920a00523f9c8ed0029017e02f801480bb017400a4035806a0052019c033002900be017801480c3018400a403180620052026c82d00990006416800080b7218c02d478b90c61e2a3d0c8630f411ea644e87a88f1b22743c64789913a1e223c3c8ab0f0d1efe45587be8f3f22ac3cf47e59162213a3f1c8b10fe91f8645787f28f6f22b43db47df916620823d6c8b70f591ed641b87b48faf20dc41447cd906e1f320b4c8a70fc605a23dbc7e102d11ed63f281688f5b1f7c0b441038fae040a02dc7b700b51ea63da805a809b1eb402647a78f4e01323c6c7a9009900063c680008f171e2c00047898f1200023c3c78700012c7e2f68b1e95c300345704aa98e9e2aa2518c02b14612dae01a8b6a969b00345a64ae7806a2b9a5b4c30317352d962ee8b78966700d45b44ae986062e3a051c2ef01452b7e2f08b3289b71dc4574409980520262140c06f05010a0e0378282829b01b40a6427f80de09fa0bfc01b02fd026e014809a834f00ac0d341a5805606920d4c02b035110060168400880700b4201403d802e00f201dc0170075130603884c0807f005c01f408d8032023226cc231172d01e603c8b64804b009456f44d780f2136a20ec0350839106601a8418883700d420d43f7804a0fda023c02f008d135603c84d4853701e426c409180f2135a010c021012101de03b829a853301dc14c429f80ee0a7a150c077054105663a78a0280eb01d40ac415f80ea057a021c02f00850116017804482b701d40ad4a41806a2902058c031016102ce01880b2838700cc0e141bf806606fa05ac03101690fce01283f281270084049429d80ee0a720c7c023031d057603a815c838b00cc0e241c1806607021fcc02507f10fd601283f487f700941fd418d804606320c4c0230311062e011818a830f008c0c34b8180ea2e025ccc02117312d6623d8b5886a700941a94bcb8a0a13c25e4c14b05ba0eb25e3c1170a862f1602a83569787010406b4bc1882e176228cc59f0b32055c28c48b5916a1cd25dfc15307b12ef625884a30de92eee37784a50ded2ee623086a50c652ede23084b2976b2a6c2c24891914e22425d9c04101b12ec6317852a900f22b4403488d916622325d7c10507a52eb609b831e975713442cf4ba98ca2194c02b4ba784120c723d7c7af00b5095e12b8255056d2e961b98ba38a921cda3d5c04d10c61eaa2cac5950ded229637784850de921b645288a710d92e8609883d6973f05541ea47838f0600023c2c27f009a1e143ff4b9d841e0c725cdc6150a2a1c5a5ccc07d020e02425cbc16d0319)) (q (ReplayFast.packedGroup 6 0x29c49d4bff8fb22ffa636c36f06da27ea402c47909a9075e2f085b082f305e46218227100a075a635c00b00d131a62b1855f06fa2d72633c00b1059319614a86f698c71a0c4ec44b78fb627ec0a682b1896e1612110c36d06de151c2bb87a913f60ac43ea87a50442318606f831282d30bbc0b44c5f8faa037a52aca551005317604582ae98b314346004c5782ea1e0a624c9fd1823151c624403d807a309a24ac3e7084d074e2fd8a9e807b280c5eb803d12a627c4608893d05be074c4d2835f15fd074e4f68c2d01120b7c4f681d30556202c3e5880314ba207c404879309fe24a4489849506220c3c39b8735024609444db85450a8e27ec3e88b7f15b602e44d980950a1213ca5bfc123028e037a24ac2df1256239c183835906d625fc17886fb058a0b1c4e88191012a02e40a083d307ae09bc11c825b03aa0d542f081170212276c2958529037604ec2548c3284ab202443c8c0a83a730b4196832f064e022416f84ff11ca24a448982ad1012200c405879314ba1e5443786fb13a2125439b8735136e15242a3867104ee1a3c340824d04aa276c4f481d30bf200e454f89b2892b2394494891306b20dbc1b5836d12fe09dc1788547092a2dfc1e94c5382de084a608c953182227b4169897f05b626944958c53136d30464a989ed182226941af8c55116e306262ac8031522297439b89b70a8a14342798a6f014e25fa608c95313da3044616c17b183130466088c2d055130464f68a91136e0c04495850d1822314c4bf8a6f902222e415c8737012a29ba629c3010a1a307c38b4c2d92a627b437d89d1065e0c0449588e51252244c4db850d0e2e176c6088c1f12fe30b44398803181130b6507881f14ba0adc39b8735174a064c2a38c52983f028c05384f309ea0b1c164855f0b9a0df400581c098230d641b58bf712fd00f65eb803d183d2bfe1948bc89567269c1ad89808353037c188403d8df200f44a840f7814e137a01ec03d059e1be416982db05be268c0d4897d1276313c0bd80f70e6e22ec49388e3136a029c6078ab306fa0dfc33882c915fe30163f681bb09f2157c6194ab3910621dc62780a71566302c4d84ab38a16137c27a89d907fa17842de44df8a162aca07bcc4f124e238c2a280f7136a0df41bf80a709f213cc520850b1362137c45d873505921fb457fc9d903821a0c005816f13c2118431d47ed8376105c61944df90ee302a0d4c93b12fa05a61ac80f797ee26d201ec6f901ee25440b4835906de0dac1b6897d007a26d427f8c10807b25f449388e318a231540d487330ce200f455c867f0d1227644f389e10c9e18cc22d88610e5614f45108c2d052a024c17783d0807b314462a81a90e661bfc62787ed1012200c40588790f261e543e5886f103e249448789fb0fa21ecc4be88e1136a137c01e8049065a037c3c3885583e60c4a01ec7af10aa1e6c4fd8c1d04ee2bfc605857d009600f426080730d86075a3f6c97d0fda26d20d4c97d189e2494487892711c623842a2854700b626d43f587ed1012200c40588790f26207c3ca87cb181e24ec57f821b065a2884294852501b60c4c10e81f503e608844f08adf08b606a443081d50e5617ac62b4aff81121ecc3df8277028e026c05c47ed855a137e0448c1082d3313c628816909f626d427e84ff136224ec26f87370e6a15142a4854709e613c405383fd081e25f44ec8bd10bc20cbc1968a4f124a243c47084f118b2103c40889d910ea178460244df9176201c26f82ac82d3314462a87370e6a15142a38549124e238c3f68803103e05a410d832d14420c4406d852882d3313c3f6880910f2202c3ca8c0b13621f2c401881f141e26d4492890f11c2317431e8adf13b2103c62c84f109f2142c04a893b15fe05a262ec671189e249448788e118b205a4197830f03e2094431a87b313c207ec3c3416984ee094412a816918a531664da8925121e022449d82570a1630044be47ed936a19c46278925121e238461c8c43055a022449d8c590fda2044421825712fa029c27984f90a160ff44d883e70bda109425d87a513f6316e126825503a93166627887509c616c42ed85ed0bc226c454f89d898af193c4f34c55989e249c47188bb10ee201c15684e3011226d42d8893b0bb617ac2f685e113ce26c462a89d898a71e243c387d50f66037c6294c558a16103c48085d709e22b1434e8563001630ca629c251062931363958529064e036c18842778f5e27ec57c8c1d07d213a207bc6f913461be44a88c4d0a8e15242a28a5306be0ca439a8bc901ee18f462788b7115624ec4da8bd112fa200c54889d9014e207c41884f906222fa420a841701b6193c3318b0c81ef0d7c1948bc90df2254452987350ce231342a385490a8a314c15488031522207c4188311061e0eb41d580db01ee0944036826f04fa09dc4f388e1121e24ec4da8bd10de61ebc4be8af90a5a029c234849f08621352629c6f912a231460bd8c4f8dfe273a5e8c90f124a2f444018a0f04ad2f4661c890f124a095c627881084af0ae412b8bd10131313e3ef831118560c3a626ca530e6e312e1af89a2989312542be4a5393461f4e45d88071872294c460879711721f7c1af832918760c4418782a902ca037c48787870fa51fe606f87f903fd311e1f384e8988b06445834c43865a31060bc82a8987f1b2436382730971) (ReplayFast.packedGroup 6 0x15243ba89e911ca24a448984ff0caa1cd433886810cf227ec3c789db107e21544d984bf0bde1b3c4218a910b891b3e01c86ce90ab17fc54f465589fe022416f89b70a8e15242a2877513d22394494891306da1cc46368855136612fc2f7865490ab1bec28489d109e205ec1fe840f055a276c0bcc809110a229a0a6c77513d2239449489130e6e237c399835912fe0534338867913b621544d98179127a23e65fb89b690ab24ac47385ff0ba2174c204840d037606f44278c3301520b1a3ecc0950fa70b4c15c47b190761002367c4030851171604482df0b89195632a85ef097e13fc04482df10d6228c3668279183a161c0a38bff0f4a210c36741798bde12fc01c84ff05be1ccc33f8c6d02f2195640388450caa1b3e1f28c3082f317bc25f886b11462c9c60e827902f21b3a365c5091409195616f808518861e92138c35f0e6d073e2a28c59136d0736253846682d31954292414d85e21dac4bf40499386012401e895113da053416782d305b60b7c4be89a30ede05a449d89a313ce276433c88bb11061f620b4c9b91276268c4da892710aa31a45fb414d9372012445d803d12a227b4409814d0a8a26d43c8893b02d213f40e889b112fa1b2c1b58271056d05a601e804912a227b445d8a530ede05343c8893b136a15143e98925121e238444187dd12fa07340b481cf0f62215605382ef124e238c5fb84f901460b241be87ec8fbb151c2a4881306d60adc0c9819713f91f6e20a882c829b2544529876f13ce22ec441814d13b22fac33c897d0f2224ec3ecc9b50f630bbc4f3895113b217940538ac10b7d05364a88a530ede279c45d88130f2224ec0a684fd136a1b2c4d8414d927625443e98a531176201c61c8c43124a249c47188e1117e21bc40987b113622c9c25f8c1d0b0a1f6c0a6811b06de047c15c897d05de26d45fb80a706fa301416447b1927622ec40986cb13691e4645d88070112314415646cb89be03dc04a8be712f9195609b852a8aef05343d487dc88e3161423885808ae706f42ec4313836e0b12138c19b13b1088636386cd044e09fa013c02d004e2f7c47c40498092270a0f9c311061e048c6154049937200f4024822112a209c416f873706be0db41b787330a6627b4470890f124a268c3b789e70cfe27ec3e88c1d065a310c401881f18c2243c47081f30f0509c639b88df18e625f2110c95104e2249416f85470a92151429789ed11c2243c29480db04421cd457f89a30ede279c34089fb183a0cb43c88c428443243c47085310a660b7c2b985750a8e1cc46368c4b183a1dbc1968c4313ce20244018279168a207c11086ca84ef1f8c0ff4271839a24942a3854913da2384487897d06d60b4c5038bd106520cb44d18c1d0ede27ec34089e6839b15dc2a2852f127626d4053852909e6036c5cc850b008e31c40e689a306520c4440f882f05b60eb20e6c0a705de033c1e08bf6809300f418380491222254413882df0a8e152427f808914ca27b4470890f12fa0dac0e68a0684e324942a385490a8a27b4470890f12fa26d41b582d3140e2f44194832f065a268c3b789e70cf21a044ec87af09721f640a681cb09f613f457584f08397161c435881304ad012601e82710396254416f873706be0db41b7873309fe022453289ed11c2243c4d1876f13ce19fc63687d104ee0cb462188030f06207c0f983130092037a13bc90f11c20b7c27f8089016e2aac42a886a8397072c4a84085865e02120e5c2df0a8e152427f808914ca072c39a89ed11c2243c0e6caff13461dbc4f38681039a201c156817513f907362a282df09fe022453288e111c6249c48788230a92151c4fd81cd0ce219d44f0827701ea0cbc50687b1061d09de4f0890f05be13fc0448a6513f61f44435882311c212e42c38c57055a2dfc40583150f2a07c413b86350caa273a532c07100da01ac2c380bd0f8e21aa0e5c35f01120b7c2a389ed11c2243c4d18c6d0ede279c0e58855900e171662b82ac8397151c2a4836d121e1ecc3df808909fe0b7c15a81cb028e30e4405809b0f9602e20e5c5450a92151c1b688e111c6249c4878c6d136a208c0e688a310d61cc404484ff05be0c1c5ff87c51102072a0e6c21b065a2884294878301b621520e5c90f11c2022427f82df0f4a12e46248095015e02ec01c89b103962b542e286cd187e073423a8a648b8b249c47185db0bca27642e88b0f0bae09a42558c3283970ff4572840f0d9a27640e585c4989313e45728c2f189d2ffe54882ad02ea3122138c95104e231cc39b47b183e218d2138c545007a07446398735039f24940e741d189f631bc4da41cf8a8a09c4403884513da24ec4da80a709e613e428583fd13621ec4197808b18720abc16d81d1039e268c214876f097e279a3d8c27113da201c3d888b7189d1ec613889b51276151405384f30a1626c427c83fd121e23844f688450a8e15245ff89a310d21dbc3ef89e70d022b9425f89fb084a1f441f280df0f4a0cb418842718ce215144118271065e0c3c18889ed127626d40f880db014e14a429684f90e3e14ec1ef84a70c6a119a138c93b10d620cc41185470a922ffc19482db07560c44138890f0f612ffe4da85470a92151405384f30a1627b448789a313621dbc4f38681097e1ebc5ff4169934605a449d4c73927626d4638c35917ee0bbc6254c6f89e6))) (q (q (ReplayFast.packedGroup 6 0x321661b8af8990714442224c818eb21d1a63fc525096218ca63ec6a90aca1d2a63dc74b0dae1d1a63cc2ef014e2a9a63bc267038131d61778157079d31ce1298249075531c625f86cc98830cc46204c6f871a0c72634c3310552318611183aa98bb083c1924c5789de11121f2c3e50075315624c85bc98a3141c2794c4f841e18ea625c4af09e13126135839c988f083c1c68324987708541914c37866630da57ec2d106b62bf2618c501188d09560448254985b1dd43078716985705ec6054c1f837e176260cc6890f5d305618e826104292ffe1b9809705712b263b78ac8800f206415d40058df220b2001c007000a000c5ff882c980b03bc296863106492ffe003800500061be44274bf9867a0c7203bc25f00ed2fae1ae8c3a97d30dbc5d14bdf8eba2b9a5e8c75b0e852f3e28584f296ff05dc3c14b7985fa2a022f7c1570b3a167c28885ee96db15443a34b5183620df41654b3f841e18d258fc365056d2c7634881d28fcf0ab42d584e882ff1dfc3f3817e84ab05ec12a82ac95ff0dec3b1874695ef0fa45094aeb826a0e52572c13102b92b560be85ae9577014c028866c88532aec2144aab8c1e1132532c31f04660c920fec24f02ce07f22f5c5eb0cea16b4529cb17143b21d44504a1190ee16ba490c38b063920de490800b001220da502c5290a5a045c23e8056928f05dc508492b95ce13c2493c1330161247e09489fa923b0ae412982ba91cf002c00680308b730fcc2dc48e38d22174a42ac507136901ae038806b085624723dcc4d10b451e4614a83d48ed70a5437944e38a9a2152213c165043e07fa0bac42702ea2f3a24ac2dd15ed05d6213827709c6125437c8913125227a44d2835f06520b6c0ba45ef893e024224ac5450df227a42f786fb13a205ec2f589b709e20ff43b5893d05be02241568809108e221445389db081e26cc01c850109291dae3bb8157060216742d08717090610cc25080908d9f10b41ed83f48b8b17ac2e2454b8f72152a271c42709c61be44f486cf13491da62ce85a309460242367c2db0ed1138e21382770df2138c2f7c505136d138e25e86fb13a217ac3bb85ef117621dc403817b125616c427189b713760ab416782df05a61c5c49e8c1f12fd17be49588e70eee0c1c39b88df0e662c541ac897f0ce219e44f182f113b60b140de88cf07ae0f440aa8355046628722e2c17b167d12f637c89e8884f109c4a844b9956a2c52213c427097905d60ba85c4884f1e4425c89e713da011c13b8427136217bc4da876b0dfe273c0bd86cf13c219d45248b1f10e6222c52e8a4506121cd2367c92711c615144dc85370d9e14942cf845b02aa2184506872a8d9f1b3c292491180e201bc366436d86da23fe3408734884f26d44d886ff139e05ec2f783e7084e22ec43b8a488ed70b7c169893b11f225f2213c9b10bde011c13b83070e662444338867911f2276449d876b05be00e4044850107fa0ab42138849101523e60ab850716391e4625e84b904ee0c1c3c8854513da26d428189b910ab136c29b882f0a520544079807f15191e4625c89e713da09dc3c8893b02ae14444da89b9105f14dc2a6859c8fbb013442c47d3865e31723c8c2df0fa61e4439947d98c7e16b23e9c2df0ce219e44ec86ff0112273c039817b055a202443c8793136a103c2ec819103aa1afc2d744b984ee12e425ec6550fa612f44f347d38caa279c3b489a28ed7174437f861e8ed30d7c2e28bed0e6d1b3e230845b0121195616d89a2897b312c4878925134612f41948175906620c441788070fbe297462182a9062205d418745c586522fe22bbc503140912f64d1832917d112e63b889ec84ef09dc4b486f904ee259a25bc1950b7d11d61ee847b07e909de01e89f10df209da1f2c79f0f4d09de01e89ee829b12f423a86c6809305240808580807b00f4024814d04ee2712196c807055509de4a3891f11fe0c1c3b58769133227041af832905b62db44198831105e201c3ef8a5d18860aa4188830f0e6e05d653e873502ea048c12889fb0cea09da139c2df15ed07ce34683ff16a22ae20e7c0710971072e16e8afe829b01245e78049007a1be44898929029a26941af832905b62bfc49e81cb0a92151c4db8c55039e143461c897f16f2281c53787df03e5072e5c78c18829b26ec3ba89e911ca24a4489814d1176201c4228883039615144db8273136612fc2f7832d127a073c4bf82d30fb90cb627e82df0112021461882ad07ca3052139c77513d2142427883fd081e276c4538c18839722fc43788bd168a22e43ef88bb10260e8447289291226072c49e8301065a15dc02389b309fa12fc2f78b2717f61b342c2853304e609e40a087a5096e0dbc08f89b70a1a035c05387d312fd15de18088130a2a17142bb89db17d625fc37d89d116960ff44fb89b68aef26dc07b84df0fb225fa196c93d11ca24a448986710cfe1a0433a867913c6276c32a86cf008e26cc27e84bf164e2fec2c28533028215dc08e8311062a26dc19681f10a1a1eac31d80d70ff6118c05081ff02c2213a367c855136d195649e85c586b20dac47c897e839722ec40382df011230b4156414d8eea27a41d088e51252244c0a685450a92151c4db85c5127a073c286897f09e20dac1698a0718aa1a0433c8c43187227ec4ed84b9183a15dc20781cb09fa26ca2e2c9b70a8e) (ReplayFast.packedGroup 6 0x347c25383df083a13cc3188529026601fc68e801f1a56014c02a80f306ae34a2695c1331a3a01fc23386ab0e9634ac1c6866f00a203ca318c70709e61be43b189a50ebe1d344e286fd12d21bec23e854308ce01443378d2b0e7e1aac3188ca71a3a264c05780a50652340c49e82d106b62f22695c74b0c6a04e41318d1c9a3f14b42928bc7021634ac68f89b69a5726dc2798407026601fc68e80f3003e34a61c68d2584160c72691cd190a5a149408584830a85346624f8479053532261a9852d0a4a042c243854298971be46918b9a925706c4162484b81120b74644415f82ba057c086804101a919a657d820f0cd11e4e089835687031be42ab89db0f260e043a286a1189626da1c0c6f90dfa25a41c08d29125626941c1884a925734a41948993071a212e68e869f12561d0a1c0c6fd0df225a437d89d1138a0e04681884b0e8619c4135869f1a3a0e1409c89a505a226dc27984f90a1a14241fe893d136602242ef82ab149a16f2495c569136d212e69189b687030d6437c839307020e441c58d1d134a264c68c89b68f271be449589db0aae27144f4879312fe212c5cd4d1587223232425cd271a2a1d143558c4a8f271bec37c89d10bba1bf44b489b71a4a212c4a9819b05a605ec45582a910121e4c44281d50d7e16fa692cd270dfa1be44b48d2518963474694c385071e269419489929a4b1aac692874513260e0c19489a490971be437d89d10dfa25a44db8d271a521aac692874513260e0c42589a49a531bf437c89690df627446258d1d070a0e3c4d2884b1325349e2b486a90e85312e37c8747189615ac68e4d25871a3236355874490971d54168835b039624f42868b69136613f41f384bf10960ff469184f09097177421288431082212c43a8a4b0f2e16b42de86bf075524ae37c892b136e348c3a3492b8df61be44e889e913c618fc4ed86730aae271437e8969191a26dc49589a50eaa33244d985091a3e34843a18d238ac226ea690c26b0d69347e2b48ae7881613c2495cafb070a0e0c68e85690e862b9c49584ab09f21434493852d137532361ac863f0ce60e041c589a513261d546468cc90396254c4d98b691279155e37c8557136d347657d800b001a00244274d1b8892112c24083f88aaf1d842ab8a869a3315a437e86f912d234642788c01095e24f43a1874d039534662b486fd0df225a42868707127a1d0c0e5869f0eaa27a22abcafb0a0a155c279874309e2345e09c8a409a2b2bec1c98391152e002c006800911fa239c38782c8989715a43a3874b0e0e312a689c04103dd344602081ec9a1f09a46194d0d815e13ca619cafb1865342e37c89da82eb071c0ba425585be09522f5c63f0bd51cb63968d0a807b0a8c01e46b38c8a2b52358c6b100ce1aca664c5e9199105d63968174928f006c4a345eb8ea217aa685c2a302e900f6396803c83a313fc0e84bfd80562ff2646c2db1919310616d8c4097f713f45fd49058962241265cc6830e69247e34e8cb880e301c448f4d098d4617625a8c2ed16a1314e1308c5299b7129c66d423182da08c2493c07f124d341e22484a10899218e57d800b001200344314abf957e341657d8009001a002c4624d0392fe1be44be4a9795f62a5a619c00b186534061ac873499ff0dac15b4cfd85a20aa267dc01101e533e6285844c99ef022416a82aa99eb151c55c4007800e2222549ca93088933ce108863499e321d42d64cef835a0b12676c00f004133ae0b185ae88ef2c8439c40b38166286a239c47708e6161a674c22505010ac62a382b099cf063c0b84ce585ee02ca671c64915f133861b285e10336337e66385be916b19d445a8b1699bb07bc0f6816b0319336e1ef841a8f3b30743ce4cd9801e03ca502c2751409335e1768b7699ab22ec3994493892612743634cd382e616ba668c4630a4927d62fb89f48287050c2c04ccf844e0eaa666c0f106451f763ee84c08f0317a43c04ccb81e214aa664c4bf07ce1b1c50e85ac998f2c8439a4cc581b2035c03d80b499870a5c3774cc1869a283257ac5ed02f62bd445b4c778c7e189250dc2c918ee0b1a1a0c2110c710cfe19f834100ad23fe316823f143619a2125c24b11fd32fe135839f00ca1ada3c0c63f0f0132f6245811700ad32ee43b85b0997317f465bc1b30ba532d61c2874699670e0c3a24cb18ede0a5c37b4caf89a61de42d14cad881200d2561c36b140e0adc3388ac299570b4415b4a19829214cc2c048ad84fa1d544564a0584f62862001c0031409239e00188e68fdb000c3f64c33800630ca486c00312192d6e0018b5a80bf000c02f48d78006235a484c00312110176001805c8063000c018406180060182019c003006523f600188fc806b000c01a48c58006231232fc0030cbd2d9e0018b668cd3000c3344ba980062ea2571c00315c52a260018a8890c3000c4304a218006288202bc00300ad28360018a0c943f000c50f4ca98112052c64f80bd0f061e7401f4ca7822e042c1904ca5821203ca118c2310425328e088815a923f124c48f494787d2251a62dc19918b616fa650c1410b3d327e0bb82ac993b0bb41654c9b8c221c5a59fc6a7167d32663518744992f1d643a24c958da6167a552c5fd1549324e2b184f29923106c27c4c8f812a0b32646c3291155322e05782cc800b00144274c89829602e2643c6710c69)) (q (ReplayFast.packedGroup 6 0x98c31a4e0582ea259a6fac01307f20d4c0298df49c071de43794e0190e6297439b89ee9beb37d46ffc13d026a149a6fac00f1be937f613b89929bf7041c0794d738b6a35ca086c0d501ae04340104df9931e26844b289c1039624e26fbc43d085a13c26b9cd7300ca0d4c007801307f2014c6fac0f30a5537ce1ba8def8dfa379a6eecdef18c7318c4f04d739bba004c6b98df18c1e18141fb4d738b6a377400985db07f20d4c1fb8055090217ec3098d729bdf1cd46f1c8bb10ee16c44e74d738682019c2958525063615142b284b11ae6378c0b84d7386b206440e1837505321bcc3a689ef1ae627626f6cb49139535ce6b9868313c1379e4e889131252276c4a9897f01fe25a26eecde70df6379c6ee80130bb60fe41a983f700aa120421685ff0c2a37b42a783410a560c6c6f786fd031d37be2a2817103221be44f489f113c6276c0ac8b489bcf16d46f34ded86821ac42594deb8522090a6f4cab50b59379e1a985251bcb157c4da4de3831e378638089ec9bbb004c2b28ddc9bbf0d4c2924ddd8a4a114c6edc5b507f137661a380569baf03a4089832298b7002462d4dd5891618ca6e9c05708b624226e8c6350ca22ea419f8d609b9f04e409983249b9b099c1ce4dcb826601fc05a435580a601541aa4dc983321a1c2df47b98ef21ee26e3c481090e168a6e2c28b06fa0f5a6e1c2970bfa07b26e0c3e710ea2174580841d949210742744dbf94420d2c29e8537005e0dd407783d107aa0bbc0ad4dbd8d2a1a5c2174acb89a62b2a6ddc6a30e9536e62e885d90bee06fa1f2c14902960f926dbc5f70ba5361e2078d869b6b0d4c2234db38ad615a46194db1813e0c126d7c5c50c7e294a6d6c137064a049411982149b57029c17782ca992f1a8464b4da99b1e1762054c39301520b326d3c4630c65369620a803499170e4c6454b33882e2ccc1c383891a09368e68785d69b430dd418f4d9f90c21caa6cec25d0de5366e05684f89b3310bc1644d978d4e1a942174d958d361a742174d938ad602bc2e784f8810f021c0e74d9188c635ba6c7c415082e002401a4d8d821e01d244ec00d0012002c44e4d8b837a1fb427c4d898f5e1e6c01f429d83da07ac11b829c85cf0b9c4954d878c0617526c2c4a10831165e06a80cf020a05742cb87429b070e2c3a54a9d953a160a6c0c2ff07a20f4c148811100ad30663458c188dd317f465846e18dd21b841214d7f8a521494074845b00ad20ae1d5882b05512e9e1a28ba6950f1d6c5434b498d062d24583420d841a002a6bec6af0e890cee19d833900ad35ee1a3834500ad333e1ba82c4845b08b46674c618452318216bc2d703262c7a660c20506392bee57d8cc0997b2bec65e4bdf95f62f7a001cafb0005239e57d88e68fdb2bec3f6490d95f624325adcafb16b5242657d890880172bec005400995f60022006cafb0019197e57d865e96672bec5994b6795f62d9a5d4cafb17512b8657d8ae095c72bec5714a8995f62a22430cafb10c1288657d8a2080872bec021404595f60112520cafb1481015e57d8056941b2bec5064a1f95f6287a6bccbf31aef274437c89ce8e072f4c4b38703139d345e57d831d063e08240748056992b2bec6198009001a002c01a85d496370bcc58d47a78f4e03743d94c6b847a0632633c2f317ed316e57d800d18cd2d7657d85650ace2d725d6c9eb06ca26823eec59d0b42120c048433f95f60cfa024c57d00921f72221cafb0bfe111c221851500851fc657d8a0d0c691b4627884f90a1602c22e1cafb00ae288422b852489371b4464a43a395f60034635433595f60b242eb8d170ba50aee25582258a5a296c29281d58216312a092c13d175903fe169819b0bc205ec2d8887310fa292c50787f1101a16fc2e182b70576316c0ea82a9055a126c0928225074603fc3d783349aeb09a40df4d738e722c842df44778cf211dc5b24d718ea20d9439c4d6f8c7218cc132821299370bfc3ba8c9a88cb129c1ef846488bf004c22f82149adb18042e94a518c0629426b5c0ad0599060e0c18a769ad31abc3a54c4b8266312a6b3c54913f5359609e81350a51358e082859e9ac303a41914d5f8c2634426aec77919851f860fe87e115f1356e34f87429ab3184c37b4d5785121bca6aacafb0dde1bb414a84d116ce21843954bd38dfa2f4a6a9c0ab00b9354609c80809a9f0c0c5d94805893e20126a6c70b0e0a16626a5c13b027a0b1a6a4c22f0531351e38683d69a8b06c45764d438a12336a6a0c0ab01da0202698c3e71a6134fe0de85d29a7b08f418e48ff95f6118c22d80e901e2015c47f805e9a771a0c6704d3985e20b1269bc1b902e134d623184189a672bec30784d30a1e30b42cc830105fe010c555caab08960f6c0124d318bbe2192697c47d08cd34b64c4817b1285250616882db128134ae09c83949a5314b4292810b01e5347e0288542989701fc0794b4395f61d1c68b87428c6326b42abc5e907ce13f45a144358bbe17744d7442f95f6002447344258142008406c4381885e10d4246401f8df61be437e89d113b625a447289131252155c4e283810ebe1c1c4f485dd189626ec00f89b309fa0f9c25f89b709e20ff466d84250a4a210c297887510ba33c452484e90c92191c20ec1771429007e37c855707021d7c62587050e0e1d8c4dd8d230df6322437e8443089a) (ReplayFast.packedGroup 6 0x1c04258818b0a5a0c6c36d40b38d3e1b84731839d002600441c4815d0e020084068830501651b861c38d9d0e9a273c4f789e112a227644be8d3b13451b6e37082431b3a1b6c259800c8d3f0e341c7800d0aca1a7c2594799827a1e62731ce61073a04e409e84f69cc30e24278855f1cbf002c6f74e5d8ac213c272dc0291cb316d40124e579c0e082431a863908c21ae272ac139085d0fce2da83f29ca7147431984b10d71393600884631c9939467288e5313821d444cc4e538e9e1d4c4d04e51938e27ac3aa89a69c9f14e402b4e37827a157c54b800d04d617621cfc065073d382e4e189e70eaa268a482c4b100190fce1f980291c9e1474725813d004a004c482800c915b264c4d28969065222b26cec26b1b39378e4e2875313490e7e033839e915b264c4e2897f134a276c4f488ad12a51e66032813516b214b21f9c029090e0f8c1a98e191c3e00941fd8011087a10fc1f987990a5a1be4705813d0a8a14dc5108de3001a0e6c2588e371c630a5467d4de38a6e28842ed826b04ce09742ec8e310c3205642a2825d04c60d64728839710c2090c0b989ef1bc61cda728c26b04ce04f4033856f0bb209741ac84f5057e07940b98ddd13dd38c638d86f29c17158437c89b48f3300a424383fb004a0d4c1f18e311c9e15141ac85db13da183c2ff89f113d2385c3cc89da9297252c70589c89c9f00a41a98025002239361f9852c9c6300441f98e2f0a5937fe43a8e1687e7042c09a80f2805316d41f9802906a618e418d852a87e716d401483f31bfd0cb619688ba9bff0d4c6ff8e4b1c6224142924e3186a638c2725c26b0c6500a62da80289c0328ac70085249c9300242548cca9c8f332c4164e459c4e37f2721c9e312fe276c5fa895296c30b4c5b04e4189f213c428689269c7f1adc6824e05932227bc70289509c7b264c4f8872d12d1231e27988c709e138ee2b28d1c86230c444c84e39839624f271acb21161138ce194831081a3034415f80d89c57019c1ca4e118d061cea700cb5907ba0182696cd2d12b137be2af800d001223f2463c0ad0e83104401a43b593c61a0c4ed41898876120426a402986a606241da83bd0e0a06241a983b50a4a0ef43a080291bfe0fcc4638e010ee214ac0788def07ee235c21e88fc9c0314941de87411bfe1df42a78c5a918f06241a983b50a4a0ef43a080291bfe0fcc3b688c71bdf37940064ddf8316090a463c35307ee10f429580f10fb323f446b43bd9c221caa1dac02903120d4c6ff83f306b20f8c2ed83b513da1f646ef8545118e37bc006854f0779307e3008c1e9bdf0c1c1f183f70bfe18546f748c793da377c1a98dff118e37ce712800c918f0d4c1fb85ff0c2a14ac078870d0062286a3ecc189005227b418383531bfe387c1f1860f0c2217e41fb83fb001a015429284b10e0a1bcc6f98298876b0d4c6ff8a091a3900a60c483531bfe38641ac83e30bb6019c135826706ee0e3412e83870a56149418b8545076a1c0439586f9184e1d342ec8df50fb21d342a28e190bb61db42b788c7012a00a452b84f5087a0fec2348925139e27bc4f0897d1346276465c8e01169222ec35981a10efe201c6424df592fa0b444d148c793de231c45d8736918f204c15c897c876b387c1f18545076a37d21dece271ae50ed6379870513d906261a98dff1c3e0f8c0c48e2b1c660e6c4638e21076a10f41de85250a8a12c471a86f91c6f0d642ed87d902b327bc0ac89e69c6b1dbc67d83b70e5538ce1a98dff141238c61da852a9c570d4c6ff88c7076a1494712c55f136d231e1a9852a876b003400488c707f1062670f8e1906a60fcc033806304d6099c12e852b0a4a388421e843f1c4a38ac0c4837d19f60ef42b786f907690ef63b8872b0772168a1dac5d90c320ef4380872b18d60ed40f243bd877a0f0471484f499f71dbc37941899c4a1be4031835307e614ac7128cfb0e9a149471583971c4210f42a2825d04d6019c70f8e1906b20f8c2ed81890fb327bc39b88bb10ee273c4f087d913cd0ace0848c4a831301f437986130e9a1db42b784f5057e312c028810903120acc7044e2b80c60e0c3a08cfb8e561c041a7810919f60fe2712c06306a614ac71085250a8a0d641f185db1c5638bc712837d13da17fc30a8e0d1c4e37ee2a689b680fb01f46fd4e2586a61494717854506b20f8c6fac5db13e237d47124e2f8ac226da716c9e9134a1d544e24e2b80c6388430789ec9c5301fc4938dfb01b1389e4f889e90e9e2712712c7371c4722ec43b8e179c2e2742710c3f707f600444634e1f887612041fd4e1d89021bca70cc42d07b60fda70ac9f11beb27a43a889a49ae7274470c89f099cf13ac20c45f59c2a27421f9cd73002637d467385b71c26387400580ef027a149c5ac845b04220fcc31a85f50c0e1ae270ec2671c37082c0b84e13871a0e3c0054ce79bea35cc00983e307f20d4c1fb80550682149409e800b152e082c1bb838d1c26185430785eb0e02339a2f5c9f113a2278c4a989e90bd62692706c9f11c1a386639b88bb10ee385e2d68e1593c618fc4f44e13827a002c1c6837704162a5c4f6870102e2063c30989b50a9a14ac3be83170e55384618b852a9c1f27bc4f389cf12a227842f589a29c1b25244e489cb12ea32e45908bf49c17275c4ea85eb133937d62da8df49c1309dc4c84e0784d6)))) (q (q (q (ReplayFast.packedGroup 6 0x63a5afc75f16bd38962168ddb1d5a15141f185db0dc216d4711c9f10166388c3994e01858a379a660cddb085a0d5401486f91c4a38046608ed09c4b30a40b4843b063a082c712800a887730a421d4ddb9bb610b437c8df180520d546f2843b19ab16d41a946e19be210b221dcccb109d10b62168355005210ec3708cd49bcb0d042918eba99ab10b41aa8029170e10ec1aa802919a91b86420847b1082148c75d83250412083c02b8113105a1b847244cd59c8e148c18f48418a560c6431c46e18276020221dc42d06aa35fc104852901de14942308029063a28ac11e882d16b629dc005442d86aa3adc2da8ec9085a10ec3a686e1185205a44f6872b068a0cf41fb8e1f0c26063c75a806709620a64379443b885a16d473c843a8b9706ac136443b8dc2172c21d85b51d6e176c2a283e313de259c4f08951139e33544ec46e186aa3b240148ecc885b16d41aa8ec91d6e00a47668c2902d210b418e8b930046379470d442d86aa00a475b85cb0b6a3b247668c290a5603a4007861702d227b4010833d063210b421e86191cda057436d89b50abe13d4005892703562ecc0f18e1a8db706b416281e302e110fe059873288773b242da83550052210407786e10876184c23a8a0900161a8410581ab051a09b221dc6e106aa21040778ec90b6a172c75b80290c3a10ec73d8565087e325c005443f908203a418383e3087e1a84105831d0db60d5c1448ed384da06dc6f346db8d421d9436d4e7b805239ea370c5b50b96185c21e842d0dc13b367668ed18a4a14a423d80e900ad3b3e4bc8365133d3b36102831d068a27b2764c3551c0230a472345cb86aa00a42e58bb9167e3b24108800b1d9703bc1924ddb8a4a11ec6ed4ec98b6a0d5441683531995172e2da85cb0bf60fda5c8cb150cea2e42707c4ad096217622e5c5b506aa3adc01483e307f20fdc1a98e1900aa180c66581690a4a063c2e5882d1d8e12c44f685d917260cf47074ec79c3606e400545cb8aca20b470d85cb1d213b1610281709d871d1c3a2856514ee1ad266ac17b0d0632ec66a41db83b609b23ccc79912a53b0602f806100ba38fa75fc9e90cea27c25d6cbad12f514663bc85189d7b26741b289769d7708441924eb986ca268a75bc6fd1bc1385e2fa8e169d6b002c70d8a7704b61bca759c00b036e386e70d800a9cd718cc74686b886ab39ac37c835491b7019c46d4eb193e23abe4ed89d113d2254c4d2897f1bef19e46704b37837a0b121aac5b506aa39ac1fb860f0c2a2cdc72285b507ee37dc4db4b378dfa39aa530ce8d18fe2cda1aaca6106a93ab62f985ff07ed298637c8e6a86ab00a47358b6d07c6176c2da83f907ee014c02a860f0c2a29843b186fd0e8e1d141aa856700ee0f441ea830102b529864c986fd13a2254c4d2896902f6298445b4e179c5a276c4f48953134a278c70b827d0ce621d445086c896db1d845b64e6b8b6a39aa5b1c19b16c5390e2a685249a77390c5908d3a9d5326141af8996931b1cdc754898c9d5730cc21782ca9d531a0c7524df78a9a37da396c98f0e5a2592753c07f006122a642488a895672acc4ca4ea593160d7c4ce4ea386ca260a750ce890e6531fe2308c7e9d3f080c74ec28704853276018803319393a0e0328e830ac614a274dce990aa63a0c2944e9988c2153c29248418a5214ac2b28b58861b0c3440f8840844f1b3411386c6975f04245d741df83be0f3a74bc1b705993a561e883d505fa2e02749c9a106b625ea748cd05122a231203dc07b00613a3e2b089b49d1b18cc13286389d17262450389749d133a1c33c897b11be263a743c98b11be25da742c18102e13a0e03186b91ce13a0610186349cff03b402e4e7b8e9639ec2924e7d9bea259a73dc4ab16b139e630983f69cef260c1b2896c9ceb308c187420d841a18d2738c0e301da39c402b4db1859a0b146d880309ce72c845a04e698a4a39a42954e71987a0172737c2c7058a00c40db842e9cdb15344da4e6b804a0fdc21e83f906a614ac029842d136a312c27a4e69826e01f2733cb210e75399634e828f1c05398e0de82cc9cc3270c27f893a9cb7264c1b5897e9c1b10f421d85989a77264c4ed89e312fe1a0c5034d2d931234b42d849df93260d7c4d2498d931a0d7c4cf479982f625a236dc28f0de510fe2b285671a390fce00480f2805316d401440b3816619e433a89d48167275c34189de80530fcc72d86db0f320f6c1ee8013016600a424383e30bb60fec70f860f0c2a17fc21f86b11a76014437c85431cc20e1c7064e61801a38de2a784b29c1b27c46ff88811c8534ee1ac8a2100ae03a429c81170a5a241471385451c1910fe009838d06f610fc14f852d02160c6c18b805704861bf40c54c3b87120e1c68e43f58c0a183c1fa40b38b6a02ca4fcc26304ba090a482c387187502ce1f98e5b01661b6e1ee86391c0e27e418d852d027a2412059c029090e0fec21e8e1f0166396c1ed83dd07e61e644f686db0dc21ac469d89b51c6e0ddc006855f096538de5108345073a098c278851f064534ee1c38e6113691b8672e89b48db726d471b84f08d3f16b443a88a10d9227a221fc38d0aca0032059ce5b07ba0fcc01489ed144202cc068c2090c7102ce4f683f3005228841a2853d0a6e121c1fd86130bf610fc21e8e1f1cb60f6c1ee80130f3202cc1bb8e31001a) (ReplayFast.packedGroup 6 0x76c243807707f610f436784f1136903fe487892513b2254407f89ce838327644a889cf1662259a014c5b500ee00a44f681c116da32220e0c33703b6121c2da83fb13da18541ed83f90026004421e8e1f06a601dc01485db191214b429c8c4b01e60194031812b1cd607042d0874d0e2627c41658d3a866f076c24385b507f627b430a83db07f2387c1a986cf00ee00a41f185db191214b429c80ef00ae034435884b3001a080434f8777066e16da34fc6b10bea38544f88dff0166252c44088a10b7e0644136826f0d3e1b244e6460b91f62aca2f5c79100ad16462c883d48b1700d401884f687bb0a5450b88d304663a52143c33b04122e1c0c582950676090a0c4c5f30bfe0fea03bc1db090e06241ed83dd00520a1c5b685b507f6185437c85431c5a0144088811700ed0a1e0ed848703120f6c1ee874d005217ac29b85390b16385402b85b507f2376c1438d468bd71be471343dd8312076c28e854507c6176c1ee85eb0ac2157c51d860b0bfe39ac37c8e229477076c24385b507f523b619d83208bd72e6c0c443dd8312076c24383db8c0a183c1fd418983b627b429b8189136a15840ac83dd136a15840c483e30bb616d42a28cd486ab099413085d8851321841ea8b7907a106260ed89ed0a6e14f4510835507b6121c0148189136a37c414488ed0e7a1bfc2f5843d07f523b61ee81890052076c28f89ed14420d544da8df107ea0a2429b853d07b6151424383e30bb616d41fd843d0bf6184c2f589ef0e0232922f5c76f10c20f541e88a81018213d21fac345147506260ed89ed0a6e28841aa85650ace1d640c4800d0d42355a07fc0ff12f90f761aa81db0a3a3a346f889b486ab39640edc35507ba076c37c83f50a4910b660a896887eb38bc1fa40778ec60f5403b874487eb2b94216854506aa0f741fa81db00520f8c2ed85eb1c4e16d438a85ff1c451c567138d388bd737cc1ee801107c616d470f88ed0c2a14ac38a85ea91db018c710852a8e2b1ddc4768ab5020a1c542d14df3936e37c62af85630019378e25886b69bb7153c2a9800c95cb10b46fd8ae51c5e389a572ce2f15c935ce3828d7c982b26cc4a989d104aa24f2572cddb1bf60d541ee852b01d205a4216854507ea076c01483e30bb6378c2da8ae50c2a305417a892a982b27c42fa8d73182a2eb2572c0670ade2b941ed801107c6176c6f885ff1c2d37c61fd804700aa1c2c38686fd09ea00841ab80d9063a02c413082c49bc70f740b48df29bb738bc6ed45b78b6e004c0c5861b07d630a26edcdfb06aa0f7429580e902d210b41fa81db005237cc2db87050e1a311419d83eb1a7327c4696c5f513d230564f189b313a230544e24337866e0be4622c31d04b20f422dbc5b707de30a619d8c2900ad10b61aa83dd085a076c307860500223112652c28504ee22ec43b8d2c988b0fec02988ed0a552ad65d788ec885b076c37c842c8b97378c4f8442d83b6181430783fb00aa0d541ee8169194a14ac0748c45005234e42e5855f001a1c1437e842d1569172e308856f00ce1c142e54d39988a076c2fc860506aa0f740b48ca50c22004c70f830700520f8c3ba86fd1a72157c006828f0e1a1bcc6878e009a730c1c2b78067038234e46f34ca58aca2d7c0064c4583b61be46fd4ab586ae0c724c6c8851889077e17681df15d9076e1aa83dd0a4a0d541ee801103b627b4295816907ea329439585b50e023a3c1f181690a5638844c6874d156926363a687590eda184c7044285931a1cca0edc35507ba00a4295816901d227b42da82850e9a1cac19e87a30aca1d1400686af03b5371e4f789e70ea2268a3d1ce6d0e7b27bc4d1875313850a1674787a283b7325c30b861907d6015c1a282850e561cf40ed4c158cea33223d1c35507ba0fd42da87a307c62ad62a285db19a91e8e1aa8ab500aa0f744f685b51c3e0fd40b483db002600a43d185fd182a371c34e85d904b61c743794dc7867a1c742e54c158e561b5c60a85d8956b0d541ee85b507ea15141f185db07f62ad466ac9ef13c2273c4f3863f19a92ad62fd87a386aa0f744f685b50e020fd42a285db156a11a41f587a3067a39b4470890f124a27844f789d9139e26c44b389a313861a0c27e8733117622fc43b886f14921acc50c817714251e8e1aa8ab507d611a41ee83f513da16d438085450052176c395876f0eda0c740f888e1124a27844f789d9139e26c44b389a313861a0c27e81f30e6622ec45c88bf10ee223443786b30c5628643d14ab586aa0f744f685b50e020fd42a283e307f6184c4f789e113b2273c4a889670d0605ec3998ab503ad33564f089cf13ce12e625c85ac99830ce4614c2011d391b8675c897c83b708040ed82428b97003414c8474885b09642164475894612c4379443b933e2af44bc442d8402099470e805687eb05a463f8e8d00190d56014842d08761d3437c83550a4a11ec1fa87471c4e38342da847486ab0d5421686f91d6e00a46f88c29199605a42e58565109e002c1058b5f1c8e0c722e5c355085a10ec3a686f91be230a40b48ccb060e3adc01483e3109e3ab43708e151c4e1ac42a7800b04160c7419d85b50b96186c21e8dc7078e3b4a2e5c28b0b9510ee21d8cd50a4910ee21686f906aa33046ed8c2902d210b475b8029087638942b2800b16be391e2da8ead0e0a3b0c11e83f70c2a)) (q (ReplayFast.packedGroup 6 0x23436b8e710afa20b403f84f8811b149422d852919a2193c3958861021213e45c38c4a8097184c4d8854507ce249448788e1038e176c297853b144214dc10d89c30a8e152427e8ecd1322012c04681a986b20d7c1b589a31aa225f2046c735117622e443b885f11061f7c2d884e90b7e215c0b18789054e022c3ea81a8809715145108613136214dc4e184fd0a92151c10d852f07ce249448788e10c42071c35e85db0ce21cc434787a90f1e016c4fd87d50f76226c40082811d72268c1d78823104e21dc42f886f0b6216b4274864b0f06012c2398177029602321d7cecd1322184c4d883e7121e23842ed870112ce2dfc41883ae9d7314dc510853b0c9e3ae21d7c3291c660ebc0a480de96ff21d45bf85b09d9b0a4c3278199068a2e3a762c0db1c653ae6718869f09a9364610187f09aa321841768ac8987b194c399873711be19c41ac897d187a0bb4468882d08c624221fcc7330e6e09c446f867106b2268c1fc897c976f0cec68b43f985da0a5c3098bb70ef20f5c1e8815502a2055c02b83f9008a08f426581e518bf06c46194bb789a23b1220ec3e710ea217420e4a15942a13a25c7c209199a081c4164a2f80c2119a42bc17f02c605942df87310d1e0c5418787a901f6317a2bec69f0afa002a2c1c0131b2115f634b820c840f0604103824289cf0bf40ab83d889cb116c1a041c1973a3544004419988c61a7c4a58336818b03a429640079c9e27644e78951000e18f44f6864f13c21a0c0628733117621dc56f80fe818b27b4003866514422a243278e4f0c3a1514062804981d214a2003ce4f0c3a27b40248007018a25444c889cf09ca268c3b7870104ee26d428184e2818b15144c88951139e03144d1876f0e0209dc4da85371cf103164ec89e10d062d0445d8807116e03fa003c9d90092278434189ed00ee2544727861d0bb6001c5a487330332066c45d88bf12fa21dc403888310de0624062876f067a1cac51082951b7d03161fe89cf160225444ec8925121e238420f86bd134603144e1870112ce07040bd86550d66139c27d89b509fe27dc49d44e78afa139c156457d943215f43d2849110ae160a062c4d30e02205c2a9854f1da60312003c04913c227b44a889d91c9e18742ed8545145e1dbc19e87010e56259c5108295136a36fc21b897d012a2fd4169819b000d28be2a28e4f13b201244f0868313da273c4a8861d134633844be870112ce05ec32a8817138626d40e88437012a029c49d884b0f8a2a4459548178a6e1db4269859f0e56166408785110a5203bc03a40499c9e18744f680771d9a01243b788610e021cac34f8967144214dc01e8edc8093393c30e89ed176e25444e789a300922644272cb8f01ff1c044b340499c9e18744f68bb700ee3b3420f86bd060e1c044b380ff09ca270c0248dd9027a0e1c34f8c5a89cb154c2a78ed681ff27b4727861d00ee3b343808967060e2edc20f86bd1d72270c0248a2f1bb101264a88655139e05ec4d189d9124a23844be86e101fe066c6708cab07d21a344088817152221bc1568c4109ce13940244bb78a8a3ae44da8bb700ee3b3476d876f10c21c04395827714423b7614389909db7151475c89b500ee33545c389911db31c0413b4b879d860d141048ccd105a2e1c61e8a2f064603bc6244da796b6369c4164a2f87120e1c62d84610d2a28bc31b4ed79296316a42cc0f1173a29e41928563041e0022426c341170e116c19d42879daa0a1a260c04d0f4a21644fd84c11099392e725813518b53b561bb837918b52ede34a84c908162eda769c38718b5160e4fd84c1028a160a66ac46319a901be036806f07610e8e00483a29da312442de4ecd8c9e116c267853b0919376668b8ba71bb10fe65d483f89d8b194403b8ec49d93066434785be9d8b194422d853509193b0e5108d7e9d73193c29b876d09a61cac5728599021e144429485250256116c4308074965f116c24640298bb60f8c5978028893330740a485868253126401681290f6620f424c84009d6b0cf43954ead86660eb274ec5111d1f04ac73dc10500e939e626985030b31320e4a48b2912e903165838b0903220ff416282cd060a03146414e59815a101c01a4e4f8dfe27b2724ca0712f9391e22786249c5b224445e4493892612644518883161110de27c843709e5321e41188bb061e1cd40f88c86944f25fc72d8a26949b29341554a3393b227844a8896712fa26441698bf503360dac5194da186763682712c9e913b625fc4d286791ae1388e36d882c9c3f0ce411a831c8dc31b844f74e1d81d20d5a70bc52307c2017a706ce49145538262b28d5a9c030e241c3800a9bff0c9413680ef001537ce703813d18b5355e23183e10c6612bc7354d47868208440b884610c6a09a435c4d3b87fa347e441818899ab101c1f04ca58a521494074845700ad32461fe8b34973b03c45158a65063e14b451d811708fa150a598ca6516612806500806096f30ce45c98ec49663000c18f4ae58b3e11042ce4ab59c0e2e7251dc5351c9d252e703879091a7336c27c47918d2e19a2367c00d085e324234fc4610d2a18ca2dbc45d001916d602a8d1e87f31dac02b43db847a0d5a0edc52d01e20814100803508220cda0c4c9d91612278203bc1db090e00a40c48076866f0034077852c859713c42838b4c805300a437c80778b6a) (ReplayFast.packedGroup 6 0x13c2234c50309e10f7662488c286df14d42668598800f001c4f74271867a0ddc74a831e81fb19442724007800e27b407e82710f462184393872500ee0dbc25484a309190dbe00389d91c9e273c4f6827101fa1e8c4308727067a26441a48c270e9a0ebc4f086831cda270c2348545124a243c47085db06de18744d883dd0e760d641b5897d05da2bb46a58c5e87bb13f41f388bb117221dc359808d0b610dbe0038e4f13da09c407e87a310c21c9c19e83490e9a0ebc736872500ee0d2c2ed8613099e063c519848d08ae0dbc46d856f0d76352c1e18cfa86df158c62d828f1b3a1bcc6878a771ad6017a138c0fd13da09c419e834b069a1c9c0018525189615ec1ee427181fa27b4003874d1c9e1cf41b785370a521494084827118960f7666d84f913690dbe4e7870112ce14dc4d183270bb60d146bd834714561c942e180030a4a205c4168319062e03bc229861d1362002c0d586db02e20f9c4be8173051316c452f8cfc81fb27b472789cf13b2001c3a685db0dce1c0461380fd0a8a0a2439583af0c7a198c54489e10d060f744c8836f12a2184c0d489b10e760f9c6f4436f93b22784341892511c22b7c4398a5d1496222c39d8189160e18941b7849717f90f76074852b09520f72144c7010bb614ec510853d0a6e147428f8723052a11d41ee864b0f3e316c3c48a330c260a2426a8d9c8f3f04f461a478998b60df41ea83d105de328a325ce8d1be630d462d43dd9daa0c7a07ec9ed000e276472789cf0e9a1b9c3808c27124a243c2ed80fd0e560ebc292863d1512278422780f50d06189444782bf90ee0a1e2d689470b5d03f607e80070e9a27b472789cf0dce192c4e18701184e249448788e10bb614bc510821b052a0a1c4f082bf0c3a26c427e89b51b8222040c483fd09e213e428d80c305fa0f6215fc5db0c2628cc4da843715a6029c65183d9057e0f52143c9ed1442001c727874d0dce1c8c29e864b0d3e0a1c2bd861d136a13e466d841b0a5a392c1ee457b886e26d2143c29515a636f46c8842e81fb27b4003874d01fa1cac0248a8881fb276472780070e9a27b44e786e7050e2784341864b13861c046138925121e23842ed852f1442086c14a8dbf12fa1b8c4a8861313620f9c27e89b51b8203f4421888111720624583873b07fa0ffc0d185490af613c43d9842b0a361e7c05b803a8dc705ec1698bf508e7012c44042878e02193c1d7869f1d8611cc29d82868c9714dc39586e30c962a22373c74d0e7a14dc39586e3151239b432546d99ac203a436bc263063d192e29b8d630a510fd622783f48a33080418e43f990220ada1d7c64f0d3e0ebc395852b02d22104746834d07e50fd631283bd911621ca1d7c64f08b6367a138c4d315ca1664095851100e908ae006883682c70cec1bb83d4809721d45488c08800f012c4f089d9000e184c4d88e4f139e249448788e1038e176c1f3822b0a8a2e245a488bb117221dc5808a490b5a058c32289b50a9a270c27e83f48457176c72780070c2627b402582711362273c1f389e113b2249448788e1038e08ac4c883af138613f41de88bb117221dc4418b01149216b458381630c8a0fd6046817e877b26443418b411972281c4d18359035225f402982ed0a52312c16343af93620f9c4f089d9124a243c470876d0e02259c1d788bb117221dc44187df16fe16b40c4863d07fe31b462643af8d062d0465c8a0713460d640d4897d00a6015426882ed0b8614644688cef105908ae2ed8e4f000e184c4f6804b04e226c44e783e713c227643418925121e238418383af138613f41158b89169222ec45c887710be22345808a490b5a058c322870112ce149450a844f0a661f84315422b9362270c27e8271139e0f9c4f089d90d06249448788e1038e26d42a385490a5214942278cdb0e02259c1de8cb91bba22ec45c817d110622341158b070c56307412789fa877b0d641de86e10ede0cf414b8e94877b319c28d84f0875f27b43b68049151214a439580ef067a35ec268859f0b32215403a427193c226c44e789d9124a243c47081c70a5e14ec51085370436270c27e822b06b226d40d4899101fa147c2af856307ea316a115c3e71972377445d88b910ee220c5808b07083a058c0bf40fd8a7635ec51082930a6e0d6407e86e10ede3a5459840fd98ce299418e851b0a42076c278408d82ee2c0c20e404f83fa11ba025c9ed000e184c35e8e4f0bb6188402589cf1362013c046899101fa09c445d88bf10de1c044b3887707ce29242d6822b121e23840bb877f112e26d4325854d17f6270a138c08d1322193c13888df0e6e0fe44d1897d06b21dbc14b82ed1a961cac23a83d70ade2fdc1a68a80811b193c03b83af011a116c5978ccb0dce1b641de8da6811b193c6bd8d170d3e37ca027c0070c2626c472789cf009627b42ed8473132203f402788b90fbe26d4294852501b6336c380808d12ce1dbc4d1835f1c65013e66889910c9e09c446f87330e6e268c4be867106b21dbc14b82ed19de0f5c162869f0c6a14a4416812b009d03f61f3892511c2188435e852f144214f429b821b138626d427e86d7117622e445f885f19e221bc2748bfb0b0203f460146d784e230f44d144739d9a3b0a1d7ca210a3a0342153cd7b0e55012e4da8e4f139e27644f685450c9e001c309804b19a214a4292845b19b6))) (q (q (ReplayFast.packedGroup 6 0xa44f38de112ce069403b80491386278431f89d90cf224ec492890f083e1df44d182dd057e1cac2138525089e31dc447831710ee201c5088991086616b218bc3171369109e2a2832d9712078c45c4317868e0d142948a2b086e170c18c83171c46249a15fc14b05ba19e4492890f0a5e022427f81e30f8a21a444088a11172212c05e858116ca1b246088127007e092433041e385ba21d45488cf10b5e30dc4a3404993c218fc4ec8679121e238429b80490ee21cac430833d099a12344c8844f18ee223c448888d10ee22f445085af06da1ccc39a86c702ee01c63c18070809324ec04489d90cf2268c16e804913220ca41968b40809314dc4f089d90cf226d42a6804903bf18fc721854d0a06113c2948c7701de223403a88a10c96166a0d2c9d9000e279c6f0896713da176c21389c3034a283429e80f50c7a19e4492890f050e21cc52e87330a8a3344492890f11c215142a385490a4a14a423080e301ce316c416824502c227f20d2c9b51c9e001c30c89ed1bc2109c03b81a5094627644f3867912ce249448780290c2e176c66a84e303c6014c07a834d1d06077c2a282bf0e65138e00389e70c92191c25181a5074201dc21389d90cf22494470802913da393c30b841f0c32071c2ed8cd503c6014c07a834d1d0601343d581df107e200463f854518b61ccc12288bb117a09fc4418b45114e1b34248840083c727b400381e310c2116c53041e39c9e001c30b807719aa18645308c7f08b63a0c02b815b03be316c1488df31d3e078c1e744a3805224ec0d2807713b2001c4f386791bc2259c4f68e4f0c2e186429d8a210a7a128c40b88610522024c4c88207136a249448785db09c625f416a8a07117622e4403804b19e210ce0428946834b109c310800713ce27646f089ed1c9e18640e386170efa268c3d1832708660692251c0291276109c4e184ff00ee276400389e70cf237844b389ed1c9e185c30c852f0a76288429e8093094621841488817040e26442c6897d136a138e66a84e31059163604482d5140e22ec42f88070fcd138e05684370a3e0202251c4270c42001c4f389d91bc227b47278619038e1df44d187a30f760c9c0d2442793b2001c4f38de113da393c30c81c70c2e109c506865b136a18844b3854d0a063b0c26d899113460ca40d2442793da14dc00380291c9e185c21389b4887f1534251442780ee10fc21341df98fe14a421b8b81124e10bc70381de88eb14c4274443f8ee21c9c281872b1af6138a213c07719aa1c9c2a685031d3614a473d84750b35041e1048ccc805327b472780070c2e18642ed8041084e0bf43c589d913ce19e408389e10c7e10fc2a289b50a161f84600858d12fa32e4503835913220cf44178525089e346463b888f10ee220c014482f94421c7c14883d0887f18fc21f8b49172222ec0c8826f105d1f863f08077000e279c08389e10c7e276433c8e4f0c32185c4f684270f1601042ed850b0b1a2e242a28525089e346463b84451a76223a3f0c00713ce041c4f089d91c9e186430b89ed084e0bf429d8a2110c20a443f089b4905f21dc66981e48fc301dc31f86790082176c285858d0fc22e240b9854504860794600882784c205bc0e24107820e26d240bc33d14420a446ab8b8e820f393c00386190c2e27b4213878b05fa010428581071c9e001c30b850b13ce276430c89ed084e1e2c17e80411bc201dc4138817105e21cc5308a4b1a322c64453482f800e393c30c861713da3784213878b13b201dc4138cd50a16279c33c82fd0082298463f8d1908b600a4741888518b622f455a8e0713222fdc724482799aa142c4f3867905fa010429d8a2110c20a441038b8f105a264405080d501ae2e640a78a7900120a6c5a8844512fa0ff450387fb9642229a083c659141a14f40a980d901ae041c53c87fa902f0cf4430834d08b614ac7348c4b01a91fee14d852b0a520d4c62b47eb81e201823c5c2fd008214dc3b881570a222b34572882f0a9e154c6628dc5085d109e72780070c2e109c28589b4884f001c4f3842713c218fc4ec80b31c9e185c30c80410b1a2e2465c8545136a3004370458d8bb6205a272c367039d109e6f089ed1c9e001c30c81c70c2e18844ec89e71346163419381a5143e10ca0d2c67912ce243c470899106be2d0445d88b9100e220c3ef8b65061e059c127878b0fd61fec0d2842719f910ce03b8d7b0a76116c2728b2f199610cc1f0882c8b1b001c4f389d90cf2268c6f08967124a243c4f685db0b1a1df43d1863d141a03d429e882713222d0415fc2bf11751e8e00389e713b219e44d18de112ce243c470862113da1cac51087bb043626441af832916821e8c45c88830fbe2d941878167049e2f822c6c00713ce276433c8e4f0c2e186402089ed0bb614dc288858d0c7a283432d883713222d0440bc8bb117a21dc4418b45102d20de0748d7f0a9e154c62d820f064516364f6853713b237844b3800713ce393c30b80770e561c9c6ab8e991d36316c55a89910f4621dc44188a700520ff42c684691369209e0748bb11ac1205e36384b50053176c33c802915251f8633c85af10e621d452588a10b7a2ce436347bb9442196c29d8e571bb11e8e1af8329190d1e2672489908e4f133459746e789e2101c17686db91a233bc427464b896a1b1a2bdc02303c9128e2cc84758866) (ReplayFast.packedGroup 6 0x24f44d281cb12d120ae415889b0a8520ae245882a9137045c08883d89057120c37b45e79732033a0eac5e7129104a609486f903a91e8e7288bad1bf11a4e6fb872c8c37266c4c4896113a626f449a835f039518165118c30886f262c4ee89bf0e9e09da01ec98912c2274c4cd89bd0ea600f20eac1d513b509f613e882a83ab04a437d81d4821b10bc004810c857f05dc08e41d58d261814094861b03aa26dc15f8615086e14242788b430ec21d8c45642bf857e04a2389ca71116d075630d8605136e04a40ea84370a1202b405784f10816101c5a1842f0b161c4c1c8831283ab04a40ea832d0e221d1c68a8d2707261b3a30dc1290c361854385832d136d186e30281290bb61e8c30d89b717960ff45e9895313e225fc72d884116c1186e09486050c361e8c287869310ae0bc44db846915ce2a3420380ad015e239c1be8e6e912f14a42928cdb1c81215e70a8e3c8e5b1cb44f5484193d219e44f84837939a19e44e94835932627c44e2893d134a25a44ef81ca905f122c33747e182f6022452747a38d2618147224749816619cc4f241d582520cb438881d4885310a42de42bf865a1c443a381d50e860afc693826b0d9d0e6600483988c0b04a4302860f0c221a4c4b48c15136e143419646938dfa04a2325c16b00650cb619684f28c331bf46fe458d8dfa10b21d2c505151a0cb62788cdb039d04a600381290e9a0cb44f68235070a1e8c1d24385846a279c4e1875513461e2c0e886a9070908de11b823d07a90cb64f6858d065a1bfc30c458d82521d34003858d0c2607544da458d93da0cb41d2c6ff0c2d07563a181d50e8d0d7651c8c5a84470b4c4b341d5857634820e7c52503aa14b2094ce4f13da0cb40e781290c2e001c3ae8693136907463ae8746839f001c196864b0bb6279c4c889a313da20b44e189cf13c218fc094867113b2243c47081d10a52149406d844f095623c435a888f112a22341228877100e1f5c45085af0d921b1c11180ff1c660d741d28c39039d07464f68701065a268c32589ed0a7a14ec003882d02521d2430b896703a216344da41d1865a279c4e189cf13c218fc30b81d1136a249448785db086e0254053893b03c61f14425464b93da1c044d18129000e1aac3548c5b13da259c4da8129065a185c4c880070c9610dc0528a87015e24ec4e1897d0f770d6c0e54129800e04a43c589ec8253001c196899113ce04a44d189ed0f76273c4f0863f13b220bc294852501b6113c47888950fae38cc07f47bb86b21d2a094c00713da1e2c4f68701000e20bc50589ed0a52268c4c8832d17a21eec4be835b19a2270c4e78617124a243c4b38df5039624ec4da85db0fc210dc094820d012a312c31e82b901ea204443a82868f771eec3fc8c5a905f27b45128006870b0e0c1c28c5a905b2f4429b875b0a4a12ac69087468b1b0aec2c6481780ca38aa2c6c4370b1a142c5a780b08ff30e443a547e1857e2e0a3ddc3930e951e8e29b8ae517a21aa435581050a5104761d583ad048e04743fc478b8eba1d0a3c4c9a1065225923b3c4af09560f84030474980ca018c35a47298ece32d215dc4af057501fe03f8b4f0a5a11f42944727889e23c2359c46111611a4e32587468cc31184461464b84d60afc21b8a41057610ba2e1c12f0272035a2cdc45b1ba9163621b8e5d1896101c58644e385220f3a251c48b0a49109e21389d887e71a841c18748820b04ac08283f2888311f4296432d800e0cb44f6443f8c9e381a196c759065a26d211ac759046910ce5d4869e884f2d8c4be43998016003426c432d8ac20cb40d284371c1231ec3508e54865b15840d28e0918f61a8415f86ce862f0e443a242bf8ac204e409a852d086e234a129c1550b3d090e17e83d684770e345ad805e846b1a4c3a141a58ac21d0a0c4c0a1006104a62b0850b0b16028421b4007800e27ba038c885168a19f42df82490d9100a6323802915f1012622080d88053327c3bf400780521d344f68e4f000e185c4f3874f062e270a014ce4f139e27b472780070c2e107c30c81c70bb6378401489d913ce259c49d81a513c20124094818900e20e8412940718bb6393c00386190c2e107c4f689e71bc2259c014893b034a0124094818913c227644d1863f124a243c038832c8313270c4f0863f13b219e448788e1038e288415f821b1346090c2a38235117621dc44185af031205dc5e68400846b288411a823b0e3e1ca439a8359105e3a5417683210f1104a64f681290ee2001c7278617062f26d429b8503087d04a601489ed0a6e001c72781a500920e644f389e113b219e430b85db025226d20efc835197104a64d18e4303be113c4c88c771c5a2d02024c00713ce06944f080291bc2259c4ec89ed1c9e185c20f8619038e176c03b804913860c5c1d0812904a718fc48788e100e22d245c48b911176092443b86b319d609fc3c187fe80e318fc33c890f11c21514292844f18ee223c448888d10ee220c45e88a10b5e2d9439a86c702ee094c0384129874227844ec890f11c2071c29d8a2110c2086c1488129048718fc5a48b89172222ec124827f10ee1ff4675877e8253278431f89d90cf224942a382430b5e21cc52e8a4b0e6a06245b282530251090e4f089d90cf2243c470817302ee090c3c181f1107629142008d1f111d0c5e2ed8e4f000e185c30c81c713da)) (q (ReplayFast.packedGroup 6 0x2e2c419886b114622ec17a8c2f1c4a340c2a4854706ca09d44fd8127146608b45a4449987ce12fc6648a950c8e19242998499100e00a25beca9705912dc60e38e51016e0c0c37c877b13a226944ed896911ca27c4494891313d22e2c2ee8841136627143cec3e709fa12fc66486470c92126443b885f108a2924215817700761e7450a4b6196c20342087c3d707a2043c0ad4b2396461cd2565cacb0fc128f64f883b516e10cfe059873881fb084451e8dd10d2a002c077832301fa0cfa5b8c9db134a27444f8895319c225fa34fc0f1073a0024706831f125a1a7a51ec697041e3742337c66f105e28f2530c46314c2355c7468e5319112d8e13081e696c314841904b4f8bc631c25a4c3330f492d0e532821484eb0d8413a83b09673372c06a4a5381d20c92272c567071e1d1a1d9c75505ba052c2c286c507660ec4198833306d213922bac533028e160224cc86b11461b3413a83a70a92151c4fd849914090e9e45d88a310d6161439c83a70d99049e16e85dd0d8e1b242ba8275024d13060a584710981078e5298ade824f052c04481e30b021f1442580bd024e3622597c7c7100e29c2590c2750d9108ee11d80f1188d2c66231833684771aac107823b161b118c31d4b038b6a20ba3c9c12514ca1e4c04040c588c2031421946d99296194c5d48d7f178e1b620aec15d021e1b62576c06301de14a4296847d178e16d42a18323022a0704576846700260852576c4630422017243fc5dd162e21fc594443f887e325a572c2ff16f90bee17f82fb19352b563ba82ff052e2ef42b7813d174101e637a80790ddd2b361c18c8c8a2b0c0428a8c2c95971454020861516e215bc09d813115d12abe339885695570024006800b10412aa6634801695470a440c2891895270fc402b4a87899e2aba540c64915a922d631f88b480db158c6f7401780da005a47fc13d11fd1d2635e874888ff1a8c0d28c9915461d0c2b58a970bb23414131863b1c0e11fc23240298c9200a2538c2dd195113065ee84c0949f244461f459780fa165a17dc77905f5070607881c094670b745e44271851609c20bfc701184d01c62ee80708037006c0bf42cb882a0b2a512c37718890f960998e28802f005c1f248ff80c636b2317c62f11fd0a8e3ba8d3282eb0a8c0ba4a238bc23b22425c4ff109508962b082248e531de46aa43af8ede0eba11dc6ab047515762ae87288e9316ec3a44a1f8cca38c2509ce4d19a11fb60de87ec8c170c1c305441d8a9a10721f9c76507e528462a88bd0935312b4673445f80ce117a235c46b08a124b61208cbc92330bf4689419f8cfa067c2df48ef86ce1a3c39c46878d0e0bae0d185be811b1be4175406b8cf2332432484bf0bba1cd45548027117a22fc477891912b624b45a2886f02961b342c38585056209d460e8d66804f19e466486470c920f9c2ee8735155222ec45c8877108a29240358027011924c675489a9132e25740e5893093ab26fc4eb89d510ae26b24cfc35f1682308c719498189e6350c27c48e78a1213cc72c84f091a726644cf8857132d226e49f896b0396269a42bc63f19911f3e37b8bbb09a91b9e3e780de85d71bec17546db8b9620d2336c1fb08dd165668781ec8b1b14546a745838a260c0c38b42319d1a08c431c43a5902e1d2a088c111027d0bae09482eb13b627444db8bcb0a0a0ff41d28777065a1bf438b893d17a60bc417f808912fe254c3cc85e1149d0e9620e8bcb07fa141427989d113b6264c0948583019a0e922c1c9a513e227a470a88411ce6229a066c77309a6033438b441d8a0a13cc5e5876116850cb63bb851306021c5a066c0cd0b421664088812d00e903363b984d3159616640668aaa85f70a5c0f681ef02d631ac0c683d9047e1652175c01f0b1a0cb417c89c51c4e264c4f889a513be0bac42b866d12d10bae17582fb1d5d0cb6094858d138a0cb43bd87171c4e1bf44c989f1134a277c4b481cb136e143449e42f985f20bfc722432d93b6163471386fd1c8a264c4728913125227444f889e9108225a42ee89b7065a24f4044841d12fe0b5450388bb117222f4403804b168a327c042817d185e284a20ec58d1c4e26dc196893d09fe27a44f889d11252244c47286e71a5a26cc6648c891a4618f43248647083a33442928b2f0db61184741889a883b389c29785b5083a160c45c8d010db50cb6094850d0fc20cb2373c50909e613c437380af0816226e1be8d1c8fc314540208c891a461132336c1cb060624f22c6c9c5136e1bf433685cb0b1a264c4f889a513be25a40e5893d18b214344bf82d114de14a43ef8ec48cdb163437e866d05fe0bc418089b70fc213cc49385288fc31424216466d8b1a26dc09487750e2e14242948525112e336c27c80af1896014c0288baf06fa10bc23084ab093e19b4376458d938a16343ba874d136e1bf4383870917a60cb427884f315ce101c0e7847d0a860454088899304ee2ecc4f8889b11f61f8244dc4f3015a02bc73783590fc338e44d2458d8b1a1bf43f081290e2e27144c985cb04ee0c0c17a889b13e11f865e989b70a1a27144c985cb13e226944ef8e388b1b2f4c37e81290b1a0b3c17f82f106021c3c4ed89b709e20ff43f08d7912a61e6451385e1115b012c40847e193a6255449f89810bc21f822c6c71710560a5c4db85090a1a163244dc5cb11f6) (ReplayFast.packedGroup 6 0x22ec1938331066602ac2a288ef0e721a3426040ab89e62e442c580ab10b21a7c1318ccc80db1be44f886fd00d90726720852c80db01b437d80270df2172c5cd8249039214345e989db051323946bc89a512fe26cc4948913076a278c2ef836505a22c8c537804b034221d4548817d0efe2c0464241c993b601142e580270c222e6c144852f13c6225c341893d12d226942a2855f0ac61ccc16e81c8851324f44b489d1134a25fc4d983b501120d9430287348493184437c8b9b17a60cfc2a2855f0ac6276c144830304910a266bc89a512fe26cc68e85df07ce1e44107828d12962a5c5d481e71ac205cc1938288867f1b641d34249808a24f44b489a512fe0b740e48abc80db1be44ed8b9b035a025401382f512561be437e829b074e01b437d89c5049222ec3e3833e835b0a6c17a8a6b09f2260416381ad0a5a0e2454b80f10e810a6e17a892b05362eb21d3c0c515da1b3a19fc9a5127a212c4b4429b85ea24ac1d94249934a172c1da893d12d227444d989e30e6a212c2ef83590f922634162406d85ea126403641c9917625fc1b28813100e24f44b48d1d19560a34595819102e607a20dbc4f109e62e44205833e824f13c42798cdb171d01ae5c4843a802f17744888ab1185e12fc5a78b2709fa0f9c52482270856161412485330392005c3c2403d89fe052c2c286c5076100ae225844909020a6a013cbd5004e171c01586fb0dfa394439681b7007a09dc21b89430d2625b2013c5c7005602342a28e511736009c28486fd074e1e8c44d861911761f1c4038813110620dc37d861b00d60b3c0938b8a80d701ac45383fd09ea025449782b917ce3a8a44dc9951566226c4e34837930e2664499895f0652125230cce8911ee39dc39c43a796d2049e37c877a804f1be44f886f9173600ac04685450b8e0e9c37d89c5038e26cc37e8e5109fa049c3d1806b0bd2009a1d3c77b038e394405b850d06061bec37e8717138a1c542ed86210c3227c2093c9c9106e273449a899b13563a2c0a584bf176901ae093899c804f01ac4c1899712b623ec013406b874e24c41af806a83eb223431f8a450b5e07d400d43a78cf226144c4896d09fa0f9c25f8d71074e332445f88450c8e192443788c908551e7619484fd106621ac5f583ab17f6286450246198c32260c4ce89a1132e266c4ad88fb0f1313f401346198c3227247438ea513ae25dc4d68963117622fc46082d109fa0f9c25f8807108a21bc3cb858508562fec55446198c32263c4e68e930f12248c48588dd12f626bc4b288f705a20f9c0f988bb117223045bf88130f2e32ac5f58c7313f5186633c861911ee22ec45c88bd117e2304403884511061f7c5a2886f0f2e24443ce895d12c213f41f384bf17f610ac11388c9802e16123cec35f0cf20ca44cf830f0f3a2bf467e8b8d05a20524630811c8f3b19e44ba88f311921e744b846198cf2232c47a891b130a25643ce89888b8f171c37c802b1ca218622e3c6f90ef62e6c015808d0ac6157c17a86fb0b8e347438a81b10592029c02282c504c609741358e070c76079411f85230cdd2366619829c836f09dc4c141279d4a24dc4b181cb131500ae5cd81270df200ac28486fb0e2900ae37c81271ca206dc37d802b14790cfe493802d8a5a34bc294402b9ca2049c37c86fb0e2a107c4e281b70ef62e6c0e38b690dfa2f4c1508545005600b44f8833f13a22694472893d0e9322ec2f2c4ff165d0a862798ae700fe29820dbc1270df21dec3588e5117361bf437d87150b8e08b40db85450abe30ec15089dd134e274c4f5895513ca25e44b542a181661794136c9e312d226944f48daf12a506de27884f311ce102c0578e010016082c0db831d054209b22e3c2f5171513b631f8aaf162e251221ac14b15310ece2af856309da30cc535402b9ca2071c01589dd134e274c4e388e9122e27ac49f89e50e92177455786fd0b7a25ac440888715221f2c46a402b838e0cfc45d88bf11821f1c403888310de1e5c37e80b3076610d420f88d90b8e229c01589a1138223744b288d51271236646c8907137e267449b896311ab13fc538443593aa10d42de43b393922354481899b137a27344b089350b7a13fc1d945e59392266c4de89cd12c2272c4a489351712179445d8baf0f8e0644647884a975f37b44e442a184720a825d6c55f0ac6397a495c38712552e8631f8b1692f31d246d7497392f225d44bb897312f62abc4b848d39342234c4cd4a9b85a20ae254cc58515362e224b7c0f1045a02b41c38081063e044c04949579532212a497c95712de25cc425892e867f0cfc75e833f17123b3a5c8c4f109e60f7c5c7c9270a59049e37e8126970f351c55a8b71847a063a5a4cb030a52149407784610c5e1b3a563c23f031d2a562788cdb0a4929862798ae715da02c250dc25f03d90d5e1208356908309043374499814e2b1a036c50d18b22fdc1c3806c824f1bec7288b9b024e1be44e289d1134a276c4b488e513e224a448989e91d62254c2ee884105b6078c31e822d127a022427f814b093226cc5cd8a61143608446a383410c6a063c23086b9047a2ad250dc509109e239c036838710b108b662c80a705ee2fdc2af8e011435049e37d8e511736071c5b886f9138a1dec4e889a513b625a447289f11252244c4f4893d0bba210404482dd09fe052c24c89b3165e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3aec02e402980c6019458c4003803e000a013c37b0e8d00860328aec80072e6c0108003011a157c2b186f917a61bf406285090052009c64d89f113b635e44a985e102f100a628486fd17a61be42a282f91a3a043c722861513b627c40148d790bba27a2014ce451c4e3a844bf88bb10ee201c4418d7913d200a4453804107fa00aa014c8e51af2264c494891313d224f404482d5010a00a4143410f8a1204341be82c7058a13bc0d8825b008600ac382810e818b1bf45e986f91736000c04685630abe0084062802701fa276c0cc8ad71af106664f881799af225fc4a9879905a622b451340fd8eea0bfc64d82970c22143403c80450b29009e3ba82f1021a009c6198d98818b1bec5e986f91736000c04685630abe008417c8d1d0e2a03141be88d1058a39bc1308269161903164e28e2713b627c44e889e91366396c3c440ab81120aba013c28f06fa043a001c02702f21be40018bd313b627c46bc895313c625fc03dc5e10dc500c601a803109f1000e37c802700422e6c001850901fa145403d855f0ac60a8405580c511f901ee2798ae71722249c03d8b31001e0de405840fd9736000c28486f902f2008407e855f0ac602ac37e86fb1a3a0ddc1078669176e343c02a845b031e18e470d848919aa1f6207ec50909e213cc205840700f608446e786fd0df634741bb8b870cd2387c0c78a7680f7162c03d885906ee0702001c6f902f2009c0108b9b0df60924001855f0ac60a8405586fd00d2031600583770f2101a63ec850d00d102ae2b1855f10b20ddc004406980d2208426c87f304aa1fd2001cb9b112e16d414480ab0026084407e80c5031e106c0b88e410386000c19f40ab973602ac22d86510392066401a42498df21bec0108b9b06821be414d40ab973602ac44b41798dfa2e6c01086f905fe009c37d83130abe158c0bc83a70a12185461686b11a3a0ddc14583b30492082c0d58dfe849309240788a65064a06345b143b3808224640f6802302d60e6a1d3c2ff0e2a326c14b86110a1a01140f681ef152e30cc13081ab073731ac18e417997360c4c2b1855f00421be417f80270736142430a8b8b185a34741bb828b041e19a418e83251a1e0f2c5cc81e70b1a05cc49384f507fa276c4f88d7913d205e421a439b97360c4c2b1855f0df6008437c82ff0682326c14b86110542143402281ed03de2a5c42c864a8683158c2af89c51a3a0ecc1bb8669074e3792189c6fb1736008437c82ff004e0d0444b831307350d0637d8b9b00421be417f80270a1218545738c2d09e61f844938b3106f20ddc68e43139736008437c82ff004e225c189829b8df600845cd829b169208441a0884d0c6a11841bb86b8886b25a44bf893d07d70b5459543b3938a34741bb820f10b2213c2318a170c760e9e31e86711c4e27444f48cc913650e6e38a83138eea0a5c308882a8553019403180ef00ba0cdc10a847d11d90a6e5cd8c89004e008444b8b031aae213c144c85901e20de41bb8a790d9d02ae2a180e90a5a26042318030804f1bf401083750df22e6c1788aa7015e23441628bf70df6009c2af84ef1d56343c737825b04c219a418e83250676148c5c083e107ae0fac3ba8714804f00841ba80270df21bec1788b9b154e02bc5fb842d0a12239c57383130015009e5cd802105e22a9c057837511a20b1414d892b19de30cc64e845d082214b429280e90df2150c2418487091612cc45986b10eea0a5c30886f68043008437c86fd0b9637f45cd8021011a151437e86f901561b6c28685cb17a6158c2af802706060aa44ed89f113be26941da897f1a3a0a241688b23051a0e6a154c5cb0c420aa21cdc1911abd0aa64f88d7913be264c4d2897f11d60ca4168822d917622e446088070fbe1e5c61c815d855231a471982bf061d02ae37c85cb0dfa00840558dfc821b029c17b8b7d17ed02ae37c85cb0dfa2e6c010808d0ac6157c17a80ab03620b24053883481570e6c7554021804e008437c8bd30dfa1bec2e580ab13e228f431083070d7a26944a0815c81571be42e586fb0dfa009c086860f17361424010822d008602ac1d38545175a0e1c4b783b3080e112c25a89f113b627144d289e3127a13fc21a43b39a3623f42778e96874f1bec37e86f90a12239c5738aed1c023acc0118d3d031d02ae0558bad074d0cfe36b83228543118c6f88697189d05764ed88e512d226944a9892912fe379c4e8819b07d22c7c408887515222b7c61b8c411805043601083070df21bf437d806b0df21bec37e8021173608b421640ab870e1e42036c6f70dda097c14c406b93a226cc1f38de680432f545cd802700da107c0e380ab0df22f4c0d685cb054215142af8563004227144ed88e51af224f44d289130e9201aa010c5090dfa0c0c020810d051a05746af8ae901b209840508dd700410a8637c85090dfa0a8457384f109e60c0c5768407014210bc47e828d0356357a055cb9b004e01b428486fd083e1bec0e386f917a6172c0d6833f138a0e9c2b1893d134a25fc0558365042215f45198ba9064e35821d3c6d915ce13cc576842e867f1be428486fd0606010419f86d915ce2bb4086433f8082157c2b1810d0f220a3454b8d5e835b142417a829b035a24ac5738331815e10ba124c8fd01622e12055c6bd13b6239449e896913a226944bf891309fe0d945978a3310d6) (ReplayFast.packedGroup 6 0x3c451585b5178e241218dcbb908c22c0c292403188822cf2010c025004200c41bc8377001500c637c8003063617cc2ff8e271a72000c18d85f30c02008437c80030dfa00c40058ec7158e2cfa18dc0250df2000c0dbc36f06f200c637e8aec80430094001802106f20ddc1b780311c7d008637c8003004217fc2f987150063000c2ff85f30df200940db80ef01e20c6c0188cd11606285a0dbc0030bfe17cc37c80250a5a14a423e84631606150c703811503820174018c031036d008637c802500060dbc37e802086df033454b8a410ba50d5e13586b6855319d431f86251c5a1cd2124c2670bb1009600180250bf2092456282a88493009437c8b9d000617e41b7806500ce1a6c042808d157e174420984a100c206bc0b78b93064a03a412487750676128c37642498bf209245b586fd06ad0dbe00185f905530dbc22e87750df22e7400185f9076a00cc22185b5055203340068409051e1a7403c436f800617e41b7845d95de002c224c0ef16610dbe37c8b9d000617e41da803308860dbc1ef83370a5a1a7407485d30a86096c24584830de100ce01980350bad110e292852901de03341ef8034876b2e740ea8691175223140748a6886df1be42da80030bf2175c2e8869d1a1e085407786fd178e0c82012c003004a1be45ce8b9b06de019420b84f109f2143405882f1058a1bec38581bb19121d9c2e8436f8006009437c8b9b0dfa389c37d83b506de2cc40778e3f1d8e082c0dc831d0672063c5288d3886df000c37c8b9b173a1bec1b783b5973a000c1da8b030a4a33443168b5b006110ee38283d0885f1c542068442880b000c7608c8907bb104c4ff43cb8bfe34e20f1c2ff03660a2c0f3402580061bec01281e30df22e745818c8907ba019420b8bb909e213e41e5850d01621c2c58743dd8006009437c8b9d0df632240f18b03076a0f2c37e8aed178e349471f43cb8b6a3b046d283e108fa150c653835504290ed65ce802b167e0ece006800b0061078e51585250a52078c20b82fb09563904588803083c728ac29486fd0df203a407781e31c7e05e418e83db1d8e0dbe6d284f10e160a8a0f1c52901d203bc2928a2b19a2116c0188d17021f0f6c763402583c6019c03286fb0006043c2ff840d157e12941b786f9173a0ecc0098a43004a110a1d9cc8914010dbe0f18003021e17fc0468524855f27c44bf89a506ca0d02087c1e30df6394400186f9055e043c69c42af8df20aba087cbb9021e2c0a157c6fb0006078c157831393e2394469642fb80ce01942db8524855f28ac3528cd116b601820f1c6fb00061be437e8b9d15da0abc2ff81e316062f1c0ea831d1c7e0a8c1058cac83c7000c15785ff166203a437c86fd15da2e740f18e3f054605e42048035063a0f6c69b42af8df21bec72882fb16060aba17dc6f90df639440f18d3883ab2e740158b3f001a002c01a81d4855f34e45ce800300562cfc00681b68547175c2e882690d6d097630081b30bad078e5ce8003005633440db85ff03aa00d40edcb5b0d4e002a0eacda31d2106de20c8e91035b1a9c68e41ab8d6e307a093c5d3037205bc7658c94821f14ec6bd8a210a7a28341048b60819b175c68785d0803f180420c8a43003d023625584a70ba102162e984af0bad007e20c80330bad000e00f800280d70e3468e4003800601ac5cd854d011901ae37d86fd0df2000c5cd854d0a0a2f2c27981ad00d61ddc0428ae705460dbc2178377062502162a684f3035a2a5466d853514760cec0ed831d06ea0ddc09386cf02ae12842d0406b80062e6c2a6850509e61bec03580850c1e0332042cb9b000614142a6806b15ce13cc0d6842f021e2f2c20386fb0dfa1be470a80851b9a312412e81ab036e0bec30a83031a2106ae21b80c51cae230c02883570875021670a854d09e606b42178b9d010a00c4358820b079606ac51e41ad81de04e4598410f8dfa1be447381ad015e380475988af055e0c72035cb9b000615345e583fd0a0a0c1c37d86fd0df22a5466d8535021e049c035852d01de0ecc1ee8084821f000c5cd854d1796336c29680ef0a0a2a5451d81db0a720ff427986fb0df2316403a81e30ee610142d084b50996043c0ea89b313b627c41da8953127a00e4280842883c7000c5cd854d1796336c29680ef0a0a2a5451d81db09e61bec37e86f9089230ec52082c3118e22c474281e288931be42a68bcb07fa1bec37e808507650c4e19d8b31173a112418e80ef01d21ac43338312889310dc5db410f889210bc087406b80d61dcc308858288930bd449541e38bea38540f189f0887718bc19f4085886e2cc45ce80e91a2e02141ab83db1a8e213a21bc0550a6a35fa202cdbd175218da1e5cdff063a0c9411c8e1c876717d44f883b51366276c69889d08627008c02b8b791982213c1898d1c874f2aec1ab831c868338544f889d113d226944a988b513c5078e05989db13a227a44d2896903c6254a189c4c7080a16dc71b42fb93a227c4059826c85f3154c01542af915e0a8652983da83ab2b640ea89aa85371dcc30882fb0b0601120eac1d513910a262a98d1c84930a641178239063907a611f818c838728ec652419980c6019c1328d0f064a0c740f480e907b505e6515820b0402329402f410f85ea29ac54b82c6818b28ec6bf408588c6334451d892d01a100ae01480ef173a)) (q (ReplayFast.packedGroup 6 0x8bc10a401f803e1be4010800300ee05a42f981d502da0c6c005416d80060084014801f0df201dc0b485f303aa347437c85f303aa180470784a909622ee435981bf0c76233c337837505e20c6421d416980560dbc066856f082a13ac42c88fd0df60754005407780061be42a6854f00ee17cc0ea889c80ef153c1b780cd03b6153c0d5818e803f1be4001801f0be617fc38a8dfb0041007e001802100560dbc71f816d156e062c06680290dfa01dc0098ec703720c9418e86fb0a3e148c19d866716e20bfc0f68381003e0fdc2a684d7091901de001802100560dbc71f816d156e03346d289b68053008400180290bf21be4015807700262bbc005855301de04f40928ebb0dfa2f1c1e58b0a80ef000c01080290bf200ac37c86fd00ee1a4461280311ba603a40b48553038105a61b781ab192901de0018021005223fc2fc86fd00561be41b780770066002405ac16d156d01de2fc802b06de004400681ad0d3a05b40c587730df60e9c377402b895a12c42e840298df200a401080030dfa01dc37d802b0c021c3405a80ef027a352c75d82ae816b000c01080290dfa01dc37d802b0c02002c763820b03aa2dc418e8e01055d00ae015806301de04f475d86b7024d00ae1b7800b1d8e082c0ea82a1005501de00186fd0052008405a85f3038608040ea8d1d01de06ec02e846302d22c0c31980770b9222ca100c1c3000602d42ff85f30625070e00180b50be600a401081c30512075659f86a7041e18ec2918841067d070e0108553000602d42f98601005238fc0e185cd055e1c341c382c4838702d400185f30cce01dc014802106aa070c55b8e170649070e1ab8248835b15bc6d280cc816b02d40148021000606b40e1856f019a0dbc42c8da4838706b405a80030dfa008407781c1827a06ec019846302d22f1c18f41bb827604f43c941b78ade363c06641ad816a00a40108003054606b403188db02da0dbc55b8da4835b000c01480211c7e03bc09e8b43064902d600180290042154c066836f031e06ac37d80b483571a9c107863b156e118c01a418f8aa6376c0048032816b000c01480210aa60dbc2a68e3f02da2adc05a82af166e3394731418b84be096c2e9416d84c209942e940b58042000c2a980291c7e0dbc06686fd036635b41328ab7006a1024132839b016900a637c8003004212c425685d10c022f947078029063605b2014c0030dfa008425684b117ca1744254854f00ce019438580291772230c58184891c1a0f743ec40298abe153c03380650cce01dc1ee88d71c1a16d45e382151999008601080030052041c5cd416d83760aba083c4171795031651d85248053008400180290bf20314083801315de002c087c0ef0059041e00180290042031401281991735031634880c5006308243298634805705ac0b685d306ae0c72014c02b0026008437c802900061bf437d802d01de002c763820b00621804382870d031e08f418e8a2506b20d02018c013005a03bc00581b904163b1c37d86fd0df20a8c1b7812704be0c74018823d0eee0cb40c782ff03da1c5c21c80448063004c1e584670a4a14b429c80ef021d00ae01086f90052000c01585f30cce180437e802503163b040cc80310386015466083391c7e03bc6d08106833336945e54031806200aa083c0251d8218042f986fd03161be4333852d0a520f7c51d81ab040227e419040318332000c37e85ff0c02011c01480210e0a1c2c38687dd0062041c5cc8b391d1d041e598833f025e38fa018c031020e2cc20ccc0030bfe008437c86fd0796024401485f30c021c14385870d1a9a1f7451d8233055e00c41928107858a2cdc0778c3280630d5c1c3812f1a0900ae01480210df2000c15186fd004a00d422183df081214d451d833700c60dbc01886fb0cce00ac3bb8cc1067636040c5402b80421be451d82010a720c7400185d30ce21bf41ed802b016b097c0cc81e706060112018c6fd037a06cc37d866703163304157402b9c2a09b46bc40298042000c01480310bfe1be401580c50e0a1c2c3ee812f00163b1c11f8b3e805700ac0ed40318052084401086f90006031437e8bd3016a0d641b7838906f203bc70a8323064e08f40b881af006102d601581d5047e3b1a014c003016a17fc2f980210df210dc0628091005206b45158107001224b459f41ad835a231423188c28053031402886fd0df2018c01482f900ba070409780930e0a144c2d040b580421be40018437018a1bf402880b500c600a417c805d038204e40498b9b0a1a2a3205ac36f173a0754019865708c6003435388c2806335e44f48d0312a626943cc82d104f9009607880311455008600180210bf200941da800f00262bbc0db80650d362b140428abf0ba206bc0dd816f1b0a011c1ce80b50dfa1dd437a83bf07760edc38b83230bce145a202c5cf0de10f2e0298bc4876b000c01085f9036e1a6c04685d10a5a104c3f541b780421be401280030bf206da08bc5b50a86085408b8ccc8637118420240218df2389c1da802100060c6c37d83cb1912348c0018085035e10ba202c6a5148d0fbe25584a716210ed60108067004a000c1da837507de12ac04684a7183d0fbe01080030df20c6c292852d0b6a03a4078805700c210141f7841307c10c6e00186fb06350ed6001802500421be437e806700ca0e7437d831b080a) (ReplayFast.packedGroup 6 0x2f64012831318b60bac5c18c810d6a021c0578d9314b62dbc05487da810f0c4c5ec802518b60bac3a3875d13462e0c64086b513ce19c44f08027138635e44be811b121e238442b89b105e2103c49d8a5b044a13fc16c814b012a249c227852918ee14bc510888f1126225410d87c710de1e5c05c858704ea021a013cbd9004a0c4c01389ed07161d1c6c1822b014212ac09440a19b06316c1338d931915009e4f689c317b2009418982490dfe08ac4f089cf13ce18fc0878a5b09e2009c62d80a113b22abc4d8850b0191028662d81270142249c38d8528804f025401389a3071e28b407784e5014a19c429685290fde24ec227872112ce0c8442581f10f8a2234314410f93ce08ac4f0810f13b208ec557840b1361043e20b8415021e316a0b6c065082e05b42298224834b0aec40b8b8281931b444938a2b0a5a1c6c25581a48143105c2788a5b0d5a28e403280a10a16032430f85d085f7275c31889c885e302945e742eb827204d41578a5a85cf00241d941bf8cfa0baa0b7c16f037d09ee6dd86a307263412115c27b18b60e3c602822a84f71aa43a1846114123b0c38f82090c6d071648c816b038909e64d9885713a108063a5839304022822013c75d004d099e6c1838b19021ad2124c75909ca0d7211dc6b50456316a117c27b0c821b22115c38f0e95082e0da8db683eb190413c86c8802b002400a4179835e0212064c743019201840d785d902d3129c094c71b0a49032617d8169038501ce4f3807312a1017e11789b0808726c41f389ce802b08ac006800b15560e6441488570029009601280030626008403186af1ad21d0c1c883830e0a0922012c9ed062600941c181d0804b00944c88313065626d44e1806300ce268c02f87f907221aac3578d0f025235ac69480c91a322d641ef8a5b09e20254053893b0a36111c02182e712ce0ca44ab849481ff24ec0e580fe80bf0c4c4da805f0d562e0c3a181638e32381a02fc02513460c4c19589b513861bfc4c889e112fa0d6c4f3890f00c6019c4e7863f00be27644f98673155e21fc4d880c70382296c27983fd0a162cd449d888111120b640e5887510320adc0d081f4818f00441a0405f93c2018c0338d690d5e017c13389b1066e1e040e0887b14b62124035c3fd0aad017e03180671ad21abc207826714b60cdc0e0402586260e343a3874b04ca009438e8920804b0c4c0bc89670672268c4da832b138637d40638809186e1bfc035897d13ce276411d89e10ce6019c0128925121e018c4e789f30c7e2abc4d883410da2017c1fe820b10ca0c9c4a38cfc818f0c4c03589d9067226d419589c3168a221437f80c68193019c0e082f100bd031e1c68b830ce2019c189823b004a01ac03189f30b7a0ff452d84f10da202c44b988d30c2e031c0648b2902c6253464184ed129d0d0620386d086730e340e8432b8d4228da0bcc34302f10a8668c8db482f305e41508a2080df01bc50287a506560eaa19bc0110bb20f7c69443358c0203f2131c0030d56159c2b2856104ce098c1b78d090c7617fc69a431b8eba2b3218cc1b31ad906ee30181ba862715845ec42f999460f52157c2af0a590bc61c88e96855f129c1ef802c81e70bf45e1405d80a6115c02e80f285430e3428c417982f231ba144ccd10a4a14a422d80e3175239c213eccd10a52106c0998a5a8417002c1058e13063905b62b08067082e06ac6cd816c84db03b401642498e9606ac1b742018e9608041c881b5192a129c2ea420184020e5211fc9b113ce08be2f489ce843322344f489e318ee2742100c6af196d076e3ef89931c6626920eac5650ace34120e1c3dd001907060e78467005a014c62541bb836617520dcc149075906de3a58135005a14b41ef85d0835b018c3a58135005a14b400983df183d06ae35683a4831f1a6451f418b8432377a0b6cd290b6e0fbc517416391b2343c50d41278aca2a8208bc02b011a14b207ec6a7196d02d63528660806b10640664029836a0bd419a8b768043007c0108567071e1122010c01f000600842fc875f16be382434c8c948043008400f80030ec60dec37c8aff1afa38ea010c01f000600a42b08565016a17fc01a802100120e346b940358026002c20c86af1229008600f80290ac2000c05a85ff0c0217cc2ed8565004200d41c68d7d0eae26da01ac00d045630cc431839915560e8c00a8035097e1d5468488290c7e1e0450e8b54816b007c01485650006045c07e8009071a02d208bc00b1c261abc09340fd803e00a42b28003022e1d5c07e838d1af9045e00f8e2f005103f600680328053008400f800300d603f4014811700161c145504117800617fc2f9802101fa000c00f806b022e00341158d0510c60e6455580150ce21a8c3aa88571051045e00f80030d5a01841ee8b57191103f6001801f00d6003c0788a2b001214b4356846108a62d5c08b406b871a35a2014c0290016000c00f86ad0ba2105c5ab89b68053007c001803300520dbc6b4800c80531ab420985d08043007c00187610aa22db455086f900d5007e00f816d0041007e0018021003e17e4015802900d32bbc00540298052000c00f85f90eea008401580cd02c615bc37d840f01fa10541b786fd036e02d403441638056058c005818e82c71a741478add114a163c0b1401f8042007c0b6c563173505a624383fa80ef))) (q (q (ReplayFast.packedGroup 6 0xd2042cc6b010902c614880c480c7002400180631736004c3008da5072a09742eb81b50709018e00186f90c0200240028179035e290c2e986b704be018c058839d081e26da1cec6f905eb002438a40b1800600140d78601136e14145288a8d008a02c417a81ec873700245ea439987b20f440978ca2872b10542e84233852a08cc3cf439384d606da1c7c5691ab50e364d2893d12fe25a44e287bb13250e2e0d78a50870b0e1435b806516990e166d98de2870714fc430438194be2caa1bdc2950f9d0d7603280630d750206040800486af0dac70843558a1217fc20786cb096206921a8cdaf184d0d0e0ab877907b10c860058acf0aba0c821a0c157067314442d141838306174219bc34906571dc439543218ab606da18dc75116810c5e25880a086271a5434b81b685b70b6c0bd8a9105590c362ee867b1da21b1a0e8c06503a10bae31a84ab0c710ba63528bc085cf04f40db42d9870e3172161c323063a04d41ce42bb84220c8a129c77904a50abe1dc8d8c853f10542788555034b13d40d284f084fb00ac066427b927614044d8413b8276331213cc6a50d4e06da13ac379036d021613a827907a20a2c0ec85d3010a1ada13cc12f073e0dba13ac3d907a6076465f85d284cf13e4279840f0a35098e34886510de211e431942498ca213443764243836a17f4471423d82f60b4c5958a5f185508ee180850d0e2d08d634e869b036d08ae53c84610abe149408586a5177222c42198a0d105d0896206890084370ba45fb415f808230040538b1b0262057a105c56b0ad206da100c2fd14f507561c981b683a3019c1ce41b7836e316a0e2c2970c262dea0e1c61114cd06de37c8d1c835b014410487f08357140c54241a589de04ec066418f8a12103c2ff818b89e200ac066813b09e9060e6ba85d682db137c0e980a51b2900ce4fa8415036a17dc042820b1ad600cc5b78183066105a63bb850f15c904a6559860b1ced049e4d983e713a101b6268806c8243182c15b41138ab21414279410f96e639dc39a40ff8c8e338a073c1b514a1033e1ff89fc8193300416482c70ab2155454b40298c0200a205ac08d08cd02765518a9280c307b40f582910319005602082fd013a145414b8dc3123230cc0a78015047a0f643b789ec802b010475b829705fa370c48c81af016a053c579809d00ae0634030864b08120fb422380c9002a0f6409c8113019d032636e8db880c30bf40478060816b014c02a84cf031a0fc432f8405088d02a617e8041038a07b2050c56d001215ba04fc1531765001e0048006813b06cc14581ec810f019c031828b03da2a5c1e74061813a053c5ca40278242047c15c40258c7e12e2004c02500121be420e89b6804b002401280270d5228444f6405d85b224ea027c653119a1bba012c025004e013c70489e6809f009c01286bd13da049c00485511059009e0138c5b004a27b400485510e8e14dc6b2402d8fee21440274027804a27b40048551142209ac3a3402580121d6c4f6400980121d34012802700063264351874304c60752013c02713da00940048b5d0709009e4f6802500120c6c21f8e0a804b00243a68bd90ac21d0c3a3826b05d60b9c15d8e0900420dec7054015829e090a005c6a1062d002601386fb004e0c4c00180090d461d0c3b18dbb031e021c0108025002a2bac695800b0a5213cc01687110ba5002e0138021004a0c4c00180091b761a8c3a18763010e063c00a8aeb001617fc2e98529005b16d45818c530c69005613d84611772128c05a400b804e0c4c00180090d461d0c0108dbb1426002c20c87050ba1002601386fb001100364038cfc8017008400181270ec606aa004c02700060c4c004801500161a6404386cb0019005604389b6801b19c44e289e904f2278a005c74b0726019400181ad036d002601380210006009400a80090ec61cfc016816d1a0900260138021000600941898aa1001a002c004402d802a009c00180250e7e00b42ff8abe805b009c0018025010e0c4c64481c30ebe348c01080150ec60e5439f80a1162202a400484b300c2114c2908543022a1bf404082c3013e1754300842c80130024016805d1a5102a633380210a52149402e806108a6039c02b80c90dfa0d4405440c98042000c300820081530a7c0c5405d8012017423340a1804e00840438003004a0c4c64481c3002a1d8c1ca873f08320abc25381cf0dfa028404380270042000c1898a73008e165c21640a185ee0bd42164015804e000c01283130e8e1d2c3af86710d5a0054004800d001617fc01940878df2009e4f680271322270c5ec8313010e08d44f380a118fa1aa42308d2714f2282c38083590f16089406d871f12ce268c1fe840b0c6e0ca46bc89b103e20c342ab40a1810e009c4e18bd9004a0c4c62d80a104f61bfc1c98b830ce202bc52d83fd13b221c44d18235132227cc05482f112761c0464582c712ce06441678329011229342e040a987261d1c38d827c8143316c4c8897d0142296c05281391276074438089a30f76259a050c6ff12fa26445ef89a306b60ff405489d918b608d44f389cf13e6028433885bd110e21242ab89b105e203fa050cc5b170602843a140a998b636ec23f80a18e363592043c0271322270c5ec8313010e0aec5c1874306b21d744d181a50142296c05380fe81430aec0b48742810f) (ReplayFast.packedGroup 6 0x7e348801e806b2184606853b075d00ae3098cc2803f1dbc2fd864f1986013a008cb9b0df2004400f89ba80231804015803500521bf437c86fb00ca2f5419a804502220ff420a8417036e00445cb80210ac6044c09681310ce2174c0d78e7f0a5a14a4040845b022904c625e86f91c4e2f6c4bf8d79138a26cc5038a630aad04b603286fb0dfa00d4300802b008a00440888417066a06dc5ea8029172e158c08986f91c4e008420a82ff1aa606bc6b681eb0ce205cc72d843514ea1cd2089c1510225004614d8010822714143bb87dc8223180437c8029066a290c2e886a5036e26ec5368563124e29a46a940358c0200d461285d10d4a2e6c0d285050a1a04c201ac6f9136e00d419a8601082a105c01581b7008a044409885590a0a044c6a9812d035e1f74384829c826300a403286f90dfa38544dd80210719044619a81b700521be403286010d22238c0d78d5302262e5c0108563039239fc1cb859b0222150a01ac065066a1804181822b0ba606bc09c8b9b072a363c2868035014a13cc09b81310102035c04781dd1212098c2324139973604e46c7422b8df21a4435281b7136e04e637c850d014a1c5c089877a80cb18043518065066a04e44db40658ba208ac03241398d46082c23f87070271076e14b82368287076c0a1866310c108de17e8d5e800b001402b41878112140456d410b846e061a027c6910c9e18d431986ef0dda013c12c849f08f20a640db886100ae1cac0858a29031907be49286f91251070e0578d9682d7092c13f401185fe1dd414b861103861bf40f7816b00210c660ab834309962eec37a8bbd125a126a17bc90f11c227f217ac5fd19850a8e004839b13dd0a260778a2884db217467886471429097e0d98c7484bb1a5c31a82031ba50936511868f06ce331a11dc31d020f0e241c381b680cb2d5c0328106845712b45ab41398ba2105c279874b02720dba10cc6f91376002475f89e28393180419a8691158a072414481b6842f19d463b41ed84d639520f4c7e30ffd078e1b48ba283c3156468641db8ef20a5c0ecc4d31ab1045608a85428393158c2af81b6838b1bbc5dd86ba838313d427880a504f906fe24184d483670df41bf81b6835317ec26486ec83332ae43468c5480f3141c03c418d8d22238c0278c5282f3055c3bc820080f30bbc03c417182ee012a0b4c15705de0f5a0afc49d049a1eba0a1c29709a6184c0e286f70c9e19743328a8915c6094c0aa84b10f3e0e4c1ea41298d020d9c39a41218a92050a08bc2f30a16057a087c807092904362838c00820f1d5c3a240fd8eaa1e7201ec755007903c63a78bee81db0ad409040eb8df206a2072c4ff0ae9034e2ee8a80819317740df400581ca0012062c0eb000902b60568004811f023c00240b181e20012049c1550ed1023605782c680fb03f403e408591a233bc002407f89e613e4281841a80fb06dc3528abe80f3029c064406985ee143460089f700f2234403440798a1a27dc20b8c01027a0432034cda509de2dba032c13d06dd018e25e89e6803f1bec0018035001e08ac19a81b6802307a40c680550f9d003e0018601001e00ac5cd400f8006004418c8009003e000c300800f00c606dc032839d0df22b144db40658c020c0c28985830a9e023408b8525039e01f42c980d280c7003c01a8b9a8023003c00186f90ce2004411a89b7006b14340528c928023000c0148011001e000c3008009003e0e742c18bd5001204a437c8e1517a6043c45c821903b6113c06d852d0b1214aa008c00f0006180400486f9065a0044286823b17aa326c3a68d2d00570d5454f401180061804007832d0df200240088acb0df2003c00880030c020cb417a40118006180419683030012007c3ba829710562b542928529123e2b4408281b7026a0802007c0030c021be400486fd001e004417f8775052e247c015803502d22b5441585290a4a2e0456883d7026a06da01acc9b0536145a015c003123e00a414b877505fe326c30085050a122b144158045036e01e40e185630b9e39042944011801e000c5cd803500221b2c6c385630469004600186fd173600a4007860100c60a340088063008a00ac0f0800f051a002400f8293042e00d40b84063808a00d437e80031736003c30081ed00c6004c0bc80690ac6002400f870f038213ca031c00300c614142a68a8d00ca0662031c009003e1be436d403580061bf45cd8029001e18040d781b3002100ae00186fd173600a40078601051a00d40f581af0023000c004801f0df200445628da50056069201ac00f0012007c00186fd1736180437c81d91ada1b7c38b802b8a0a1b6a007c6f9136e003c01a80630dfa000c01585050a9a2a34032c10700fd00ae37c8009003e20d2007c063001e1bf400186010012007c17f8065010a2e6c015809303de078c02281b70ac61b2a049c2ff001e1bf4001860118d6063402880931a820dbc0ad83ce810b0bfc300877702d20114014808503dd00ae01a80030abe1b2c083802a80cb0a2c03180030c021be40148011136d00ae00486f91a7100460078011036e363c01580648023158c0084065811a0722008c01100ca09b201ac0630022003c37e80030c02002400f86f90e9a389c70a82ff02d200a438b80450a0a02140f78035005626a41514035852228ec0b480110c0202c4294808d01da)) (q (ReplayFast.packedGroup 6 0xfee67983fa894b14ac5eb44a38a4a2f5a24fc52917ad127673f8bd6816302c45eb44998a7a2f5a249c52117ad038e0718bd68917147c5eb40e981d22f5a077c0ef17ad115e22b8bd6891314ec5eb44878ac62f5a23fc55317ad11c62a78bd688cb15345eb44638a6e2f5a230c46117ad116e2af8bd688a7114c5eb43bb88c62f5a0c1c45b17ad004e009841503050e8e35e8406832f0dc40cb43518cea0d421b1c75306c50c663bc83188127014c049437b80aa0e8a00cc0190775078e3a981e282531d44094409d8c1a027200ac6030029007600e837a86430df46a241a98d3606a20a1c7710285089634d822485e71d9419042af85e61192002c211000904be09782ae88cb029c539445f8a4e2f5a22ec52d17ad06c608681110362116605382f3059111560318a0307ba2d3c20d42219aee30841ee867914ae005c12e87ff107610042488220823b110c5ed80631406309c2148d0311ee0ca459288b911821f7c3cb8311061e06e41d5821d02ce0472224c06318420f746bb8d0306d62d2a223c3291ce900860108c628013008400443ed80420fb2221c0211cf9088e010822280e7008403942678042099a0f7c02103dd11060108854887f00846e3423f804208fa13dc02104f510ee0108e6080870084021405f8042017a21cc0210dc110de010873c886b00846fa431180420c420acc02102b110ce0108db0885f0084702442d80421952182c021060910a601089a2884f00843be441d8042278220dc02113611066010851a8827008449d440d8042185a204c0210c39101e01089f2880b2d441be82e504ed0176010897d00ba268a1fdc635000a18ca02cc05901bd0a8e1518bd685870ff421441f38a8e07ca11dcab50c7218d416184ab0475040633b8b20819730bc09c40c588e2160409c810106660aaa040c0a7180213e420a8b3317ee0b345b780cb010203143f643f7881606da1f9c09516090ba60c78450836b06d417481b319ad031e063818880cb1d94032820b0d4232ca032c765196a01921bbc6d30daa1de43318a8910c215040aa83d50b3e09ac09e84b1036d0b463bc8bab065509d65ff812c803f1de400f88610a7e1344331859f078e1bca00fc779003e09d454486e5173d09d626887790e520cac3758590803f1de4168872b04a62a22002c20f0412007c0db845508be0012091c7710e56167c0aa8a0c81f30ddc13a4029865220cc41888070fbe0aac1878e3304a2048c07c802887e31ff414041d5990228e40ea43ef881e13e2001c00313d90fb6389842680131cf400489b886c3068c1b082b687cf140c20785fb161e0a7c05684f487bb342c4ec405b80b6200217ec2fd177d0f6e37c8c62877f134c65782d1943e2d9a11ec29709cd063e12c885080db015403641278c6a3524379411587ce17b42d6408382f60faa034c36505a229ba014c0df0fa208ca010c6f90005003e15c880f0175000e00789b7031e000c4dd4011818a0c7a007cbd700061bec00780110dfa10b403489b6802300a4001400f801e004428689b6801f1bec1ed800f002225fc37d8127136627440e385ed008e2f4c37d89d102f60b4c1df89f1009616c44dd881110fa00844068bdb055a22dc5f38083134a025408a401187b600445e941978d02065c591401192fe24f44d986fb13a208f4007c9530022003c5eb43db80062f5a1e5c30102710c3660089f70a8a0ff43fd873284c3177444088a10b7a2e34186825d0f6105be130816e877f00244dd43bb81160e121dac00917ad0ece454842a8457106c2578632813f0bf404f41338f7e08aa095c12b0266035a1cdc39b08010ebe33f823286c7078c5f68362874f01ac56143a587be1044735432b90c20caa1d1c8611bd50e76331872a873720f41154391835e226432642c18e9e2cea040c2c1010107561c881d4872f2b1411a8d3f036d0e4e33c84930e6622ec45c8883111a16f424b88f0843308645f8422392a2088c4be438f829205141c6c6e7027106e619981b8870b08dc09c42f783ba04e2136ce670b7d07be0f782f6806b07bc01a826c82bf07bc01a815e81ff07bc07f40cf806a07bc067437b806a07bc57b406f806a01ba07ec03503de03f21b7c1ef0f090d560f78c02868700d42f2428783de00d41434335806a235200dc03500350cb60f780350a950c0e0f7803514290c0601a81ef18310bfe0f780350f4d0a7601a81ef128d0a6e01a8a4e851300d40f78c6c84c707bc01a8be284af00d40f78256800300d4000425d806a1e0a12cc0350f0d08de01a877e846700d40f789fa845700d40f787b283bb07bc01a87ae839f00d40f7878e839300d40f787a880b700d40f7805a838307bc3c641af83de1eaa026c1ef009906960f787a4827307bc57c413183de2ff2096c1ef1461045618080d482271bcc6ce829880fb180c03e40658eca0e3c03241118aaa15640db406587e606da027c603081e142c0e04035921e1be4489401f8422082406280e108b2015a003c76f0c9e007c00380350e560194319863906263034510804f051208cc5ec81cf08610196606876f0c9e007c00380350e56288429e843304ba013c28e8295036e2b4c2188bd8803f1dbc327801f0d2218cc01a872b08fa30345dc8a210a6e13543b540078df21dbc32780350e563034003853b144214dc1bd404f8ede1be40038c651441) (ReplayFast.packedGroup 6 0x37c4448885103222f415e82b719721cec04a82cf00121c042a2833d035e088c24c84891592015c27c80f9094212bc50f40df8c862a0c58385df0b4e100441d883f0fca09740e7845103ee18ac3da8894815701ec681404d97b21694001800117b60ed40ea841d0c8a190c31e8701009a0d64055816d035210e419e81af17f2037c18f84990912008c0b780ef00ae30a45bc82351b5106a604080a71cc60162055c63d0e02309c52b8413015610a4158843881571c04613876f067a06a420d80df04aa301a026c5a503aa000c0008bdb076a308420e86450c86280c31e8c27009a20cc45d80ab001207e2158c1bd00b200343e28245952207020dec91f070e06f418282c483f310a46138a570e6a29f40fc86710d160bdc09c84a91d5907e60f183010e6902ae61380dd0b4a295c3b7833d035e14bc05581a90836010c06f8c0718160954439887b0826283c3ca8c790606340c1118193056d06a60e981a9046a03e40ebc0ef063d02ae0d784990912015c14a833d0ede05cc0bd8c29180e016406f828507de2b4c11a404d81ba1914321863f14ae18f4403804d082602240e084290ede0cf40d784990912015c14a80aa8383022416e8c37037f327c1c2404d90ee03746108a0314ae05b420d804d0a5e14cc09c81af01d60abc6158c06835f1dbc75a410380b21a7469f40eb900e10d42708c9f046d01362d28043083602dc409885f10ee280c52b830309d205dc0458c0b038206bc60387c110020abc681804d0502037c214843515360d8c04c40df8ede0cf414286e90e561a6c0df40dd940610ec27e816d083502ae297880710be169427487e700860b3c0b68398809b07dc0bb819d0f6d0036501841304ce025442540018b4a10741da8c2103aa000c32286431406295c31e800d0a8a2f642a485470e02309c06e80eb0156201c08181d7046607e4000804d0382214c3ea846f01be12e444a4001865e1f4c1878177104a0004448885308dd075e40381a50fa605dc12e4103900e1a2c0a340ab984e107452b8823111e02ac1878245065e0f2a055c0ab083903ae1b581031a0503766138bd9140630842a385490a8a107452b802101ba1dbc0eb8823111e0ac41b5872f1a0603ac13b42b18a8e15242a2824503f207ec12e8232848b0c5431580db089e11720ebc41d1842008406e83dd100e220c0a382451446301c14b81c50bb6184c34385bd0836340c1fe84ad032b1064278414794ae08cc0f781a502ee1f4a06ec00908522d041af832911721f7c18780ab83f207ec0f7400d883a169400181d5076a0654006817e80b3121c22d81b6801b003461080ab00b22f6434586890ce21914321863d0206295c06e8809100621e452e881f0e6e0c543a6800905fe0bd412c8c0702ee074c0a340dd8b4a295c0d38285180e05ec0e987d30836010c09c85ed04aa08dc2d8841310e60bbc0538ac10f590166055800d184219143218a5717b2040c06e873b02ee22ec45c88070fbe22343e98315009a070442987d500b211ba0a3cc0b0835040e1af842906b203ac6038c0f0826095420d85fb072e121c05782668157003461081fb03ae0c241858bd906be10a41ac80eb180e05ec60786450c86280c52b8413011202ac11b8807027214cc0a3810283af07ec311800d1842191432180dc834f280c0048429039622dc20982af180d03765018a570e7608dc45d8bd90272217c40385330fa616ac0bd8303180e0abc21d400d8b763084322864314ae18f4681836b0e02309c00681d703f2188c39d825d046e22ec45c87bd0fd204e440388130fbe0cbc61c8b7519ee0b4c06e81a701320af20ebc00d184e340c1b58a570236075c39d8671050a301c0bd8385065e29543e941d791721f7c11b830f065e04e208dcd0306d60c1c0048429088e23aa006cc271a060dac1838a5703f605dc08d81d7050a002421488eb0652003445d42858ede0bd20ebcd03180e088c0c98815056d046e33882350e76046c45d88b9100e1f7c3e9838d0629065620e85a5000607541da8c2107ba00840ca87011a060d5c45c87df1176220c403836b118219143218a57184e01ec60381d7046e006409c832f0fa62dd467b830f0b4e037420981f904da16f40c880cf0836076c25941d783f605dc0d087b4832b1694001841d0c8a0ed4610864303aa00841ee8701184e0a141d082b514ae280c322864317b2065400c825d046e206c41d81390a66075c60380eb0e7622ec42f88070fa630e42d582e309fe13a20ebc53317b217840bd87d31012200c4058879110a297443781d7149216fc2de873b09ba06442008359092236ac2bf8147082506560fd81770562301c2f08195096e1ed444442b183f61dbc14b80eb0e7622ec45c87b70fbe22340c8862b089e0ac2075c2ed052e1dbc1ac80eb07ae014c63382c7015e056a158c2ed062a0c3c06d8327094a11641cc4285984e295c20e8a0318420084183800908520a1413b835f0652267c45c88bf03960e3c5ec87df10de104c08b830f083607e40fd84fd0562096417f44b98fae0c52259cc2708860aaa256c5df17b216fc0c8845885ef05240a282f68953309c21a842d154a301a105c40b09f1075620e80630c7e35da0cfc401107620fc12e819f039d002e3ac81d50016082a253c68514b10a0e088810c82d705ac14143a5882a0e921a8c75106a1)))) (q (q (q (ReplayFast.packedGroup 6 0x8fc20d8063016e35dc31e8223038e110c001809302b2280c25f8043199216b433c867f10f621242ab842b080600ec41c879a8127055c28380930231035e0ab85070232000c049c65b0125023e1da822300822fcc22182cf011e144408c800302ae1dc45068afb05fa1c8c26d828b0222035a08cc1570232199a047cc2100c6309c5f98d771a06088c0ac824b011e107410c863d031f107c52b8bd9009e0f741c9826110ea22345a985af042e05dc0c7846a811f110c1118bf300060b3c5068afb0932054c020808f17b2142c11c80d907ca094e277849e8497088c5f9824580c60e8c10dc04f17b104663b8821b0cd612140f0408f81d20aec08c808f07761292049cb670ee20784049848500ad090605282398a1603ca119c0410c1a33e210dc2910482139a0fdc34d05f907e6230863283b703a424f416b88c211c4251405b8a92151c39886cd044e092c02d816a827f060c251413b8ef221841a6833d15120e0c268839f1b3a0b9c16840d781ae04ec2ce412b814a053c2e1812b090e04fa054c52f0945021e28580f3014a010404380a9036e0a44683840b00ae120422540d98a1603645cc84a506a63464222401583b6184c14b826901521a6c00a41f7829e08d20f0c77116ce168a0ecc4e907c60ed42228c131841067e0cf88a6830f1dbc14b8cb10cc62a2443082fc82df03a42524039807207da099cd7b063d04be23184a2823f0b8416f8429066e309a085c0b1093d041608681e11b1a1672060c76d09a6367408281d90de609a406041058eda134c6ce828d04b60306269876d0e020b34162830501820ce2046c5df083500e601c800280cf06dc11a8572807300e431e80010eda1cac019810517b2119424f810d1d1e167c2688d7b0211011e03384cb0d361bcc37682390bfa0a62019c0010ef218f401981fb00730004231800280670004122810517b2086c00087790c7a07e401c804707ce0e5c1bf8151015e00cc2cf82e516de2b84268810b0b71011e01c80010ef2041431e82f3008e0df41db81c4808f00e40828bd900021de431e80470dda1bbc265828f078602340db40478c7a000408281f905e600e43bc835d008e0a3c5568232808f2f6410d8105000218f40db8c0f026604ba01cc1f90b4a2f641938001020a176c2f886090c0e301c023841b11f2104c099827b00722f6c381808905be09cc40587cb030e02ec08f8c0704e620244488885083a0f7420d8065094e3724610802102dd04be3bc84cb04a6167c09783c5078e0b1c7018c4b0956117a0fcc10517b2086c00087790c7a000c1a4886105a213440a88157025e0f141e38599003e1bdc2818235081201146778c6b03ca07e468742458706000a119c32b0005086e000846517b107ee3958002826718f409941f98956128a082cbf3020907560db81a5899611c42cf419d88822f64232859c820b067408280010c7a000c0ea8463035d067620e83b5020a340c000863d085210e475b8c2708862fcc0018d7703aa118c31f86430c8a1db439583271af613440ce8c371006283c15c809517b21194279849f0b3e1104747419d94ae04e40d287ff046e0ed4610817719fa200c5488a0f10620adc16b819d17b20a042328ca1075104160828002839f0b5420941cd87be0732084c4650946127c0848c4b151e13e41ef8cdb082e119a082c1cf000207dc3bc863d08c61cac195834d17b2119416884a3093e0ee422b84531896041400f869d00fd07de5f981d4839f000c5ed84291d6e309c19484431a060d6c000841d08c635e43218645039e07dc0bb81fb14aa33f20e7cc270556200c40f8bd9062211940e741f78032309a0e7c0db093d0026501842900122cb2081c45d093e11f405a40138026040c57041c180b2127a0b7c1cf03de214c3364133835e000a05cc4990171031e60084f305e2031a000c00300021bfc6bb407786ea0c746678a2507a22e4c03b404d8e6a1a2c02640b98912015a026c1e314fa08ca016c4fb18022f62000c5a5000600045ed841d076a30840ea86450c86280c52b863d009a0f740108bd9005a0d640a48009085210e41b2836706d205bc209843b02fe052c12282dd01121f1445c80b919ea04cc04d416f814e319c10d8bf7059a301c61382cf032217840bd84730b7d05263b78701067a06bc5fc831f0932122401180ef0916015c6148b79052a06dc05883d107aa10440ad80c109f100b65ec863d0b4a000c0008bdb03aa00b468181490ede0cf40d78c79005e0dd424c8489170217aa0a4c02d1a0610741da8c21000201341ee80210c8a295c0048cb9117622e44038883111a052460385e1096e16fc2de82590fee21440fe862b092e11ba0a4c42917b20ed4610804d00420f740a48117095a106a0a4c003083a19143218a57082607040bf402d876a3084026802107ba00045ed841d0b4a075400186450c86280c31e82b5005a151c39d88bb1172204c441888d029209b415b85db0bc2301c06f8701088505266108a030a8e00841ee8bdb083a295c0cd81a1180e08dc12c81390fee14cc0fe862b092e123c58485db01be002421481491539037e3b7829704e20712016cbd917b619145018a5701be152439d88b9111a05bc0d08259005905be50185490e7622ec441881304da0af454185df012a025c1fe841b0826142c27a40df856a2f6431e8a57025a) (ReplayFast.packedGroup 6 0x1bdc3e7805b0401008e5ec80158886008c032844300460054003800280930eec319404186e21a3c0d18cde802b110c1118093011e008c024804105ea07dc16784430446024c0478023009201542fe8015052e0bd437b87cf040208d4402805b890604f409a845e80ab17f414b81791aba0c6411a81ed0ab23142024c0150092008c04780930446110c001805502ae09a409d817880ab2f6c50180230886000c20e83dd18420084019841b1a06295c37f8d790086177c2d6887314ba292c030835680930f7461080210046110c01980150836088c14b8093059e000c3b7833d1af20f641e88d3101f20ff422d84f1018613e200ac2230886008c0478093002a00ac020c76f0005008e0118002806b053c12040238126088c011808f08860b3c01a804910c22fcc02a872b0eba016c5ec80bf0a16010402f8153013e03cc06c8b9904a5017e285804f0e9a010402b805f05220f0404e8207010e18e406a83bb031102fe020854517b2128c24f850b025611845cc80c7036e027c55a8cd880b7110c047804910c20154395875d18421d345f98d770446024c0118c271a06107401c821900c609140c740558886088c049808f004600d41da8c2102b22fcc22180490446024c047802300820b3c24c805705222f64027850b00be02740a0837b030201542a280c680ab088c024849900ae023c22182cf0126008c020829117e62f64027809d06f605cc6bb83dd00c619e41d1850b0a5e00d45018733153a22ec25a887710be220c2d88c1b09ba0762029c2eb019d012604980230446086c02d844300921d74610874d0446024c0478023006a01040318d03184e0f7433c80530a8a2f6428584a31a3211ec0c1844d083a00e46bc85db031d014e22180490eba308404982230046340c04782cf00aa176c3068d7717b20f743ae874d00a600d4501804100c6071c1d0805f07820f3404e8bf917b6237c1b58449117622f445f847710ee21145a2886f03460684110409d904e15ea043cb99017e0c7c27a8bdb07fa112202fc50b0082109411c405597e6110c024805500a6088c049802300820b3c66e83c9079a021c5ec405b8e3601262448443011e1cac19e805500a6088c0498023006a0104167804907c6027423d8d7700b60f7402f82310c7235bc4138ced03d6079421e83c71765017e011841f00c6340c52b841d007219cc5a98875076a0564130405b8446086c04940498446024c011821b011e0124246844f0446024c011804100c60f740c1841d007223c4447888317b2142c119844507463242024c4430446024c0478023006a12d468c84c300b601240a781b71d1a110c04782230126008c01a805f1a05012601184430446024c04780351a3212d468182cf00b6012402fc41d07ba018c33980390e560cf45ed8a030dfe0e8c16082a280931cac19e805500a6010411886391ade209c676804903d5016e04982230436008a01ac77104d20e0c1a084cd10c1008e00180231406110c1118093011e09a41c1877102ae0672011c3b51842018c3a780230006106c01a805b0886088c24c848900ae0a44430852f011e024c16781f9019e2f6c02f8203036e053c38d83d880bf106c27e874f1a06023c111844306f61fc40b981850ce235dc02f8043140e22ec43b885f183613a2067c20901a203e424988ec806b15c40118003011e024c1118443059e033c00881f9006a135c39586ff10c2060c25284a3091a04dc71040cf876a3084031874f0836016e20e821910ae35e201ac71d03f200d414586a702c63a0474683cf0306054c02b4035836e053c01a849f00b22f6201ac13701c604d425184e303f5004619e8011167e1a9407c81d7036d008e1da8c210006106c031808f08860f74011874d0ee2280c01a8bdb067a016c6bc8aaf083a2f6455a80590946127c23086b907f5016e25f86790bc6295c6818223038e110c1d0852f01e2033c43588bb164e016c39a40f19146033e44186790bc603c4030c549019d00d620d84bf07ba19e42f18d03184e295c11181c708860e841b58c17058222ec45c88bd0072217c44187df168a18845c68b4f044e018418a830f09fa03ec1528035019314c40a684e8806b0dbc064839080470f741da8c210006106c68180930886008c193886106960cf45ed803503c213145ec81570a0e11943ee41e182ae11040f0406196761b341138039048e09fc31081e903fd00d603186790bc6280c0ac84bf182e0b0445c80390fbe2dd406d848903061292011c3b51842018c1ee86790836178c0018c2714ae023c0498d030446110c134872b14060564297802317b6305c45d88b90dfe21dc4418d770086034c5c684fd0069008e031841b0886088c049808f000609a450184bf0e5614bc1da815918420f7433c85e3059e1bfc6bc840d00862abc27e841d04f603e417588270422008c0f3806104de00dc1d9845484f7018c20d8a03097e0f4c1e8814104de161c4368454819f2e342df85bd0346033a008cb3f19e618cc23083bb030603e40db833b002109ce34083ae83f31a940fc426d83f618ca134c77109ce1cac1488b66849718cc01881fb8306015a0e7c015005504663b884630e55023e22182230126023c00180d7852e2a243b781fa8127340c0e78c26811f024c5ec8bf3011e106c111844309fa035c501409397b20ed46108bf3011e)) (q (ReplayFast.packedGroup 6 0x2f6c023803c805335dc03180150852007461084370ce219e433f870100da00a403383dd17b2309c00e8621002a308421b805f007a0472036cc2707ba10a4011842d05ba301c20982af17b1019e1ac835f17b606b406c83470155017e0318015140610a452b801d086e00f45ed81cb034e104c40380f701fa106a014cc2700c619e41ee86810cfe19c45018a5717b21524398803d04e607745ed842f0f360ca40e58175005200ec1d583ad082606e403786c10d861afc2bc804f07d2106c67888430855011e04086a70d4a0cc4133403d835a036424c834701d2127c19f8058803b1bfc20e801d07ba005461082190072018c50184371aee101c42b8393007a22ec45c8877110622342d68b3511e2100441d87e508d500f600a8437184210a400e8bd900c6107450182191aee215c20d83dd0072101c1c98a57006204a40f181dd0e021e6c613835101aa00fc08b84130876052c1a182dd0112223c05e87cd00bd007637f80151842107410c803900c6280c21484371aee215c20d8047117622e445e88bf118221dc4468b4510de1e5c3128ba1089e301c00e8bd9009e10ec07384290826052c02e8439076200f436285450152161a00ecba1180e223431286271406215c20d85ad0b5e08bc08086c702ca123c5ec804f087607bc00e85491431011e00a8a0300c6308420e8bd9086e08640188d7710ae106c0738701025500c621c8734802b00543b680751842019c3278031008e2f642318105017e1194395850319b6127c15984f880d305f41aa40318dfe10a40188bdb06be03ea033cc21085201d40238bdb00ce107401080390e02309c1948bd9017e1194227810d0c4a104c087888e80cf011c5ed801508c600e421480750eda1c0461380b10dfe35dc5ec83e708ca106c24f810d15ea04247478c070e56126c5524047802a118c03a80470dfe1db4033808f018202cc39584d100da2f6423280691b1a167a023c0150dfe011c03a410588c61194082872a819f082411d40c38c7a2a242d785ad01ea0a72060c4630eda023c153406d881201b2033c4630eda023c3958d7b09a202cc0678471018206da023c7010eda118c0598235154a023c39583451af6011c5b884d100da3acc03381130b9a386421984570919023e059846315121c94074833f0186127a03ac015087201d437f808f01f735dc3808c270c9e10a43b68691006218d45ed81f1031a0ca418785db0bf617f44118043180e05ec65d4075802a01d4047c08f17b101d600a807501f62f6203ac07517b1023e3b6846308ca02fc24f8e7919b6023a07dc76d0e02118c23280bf093e02c40e6808e81630d3c1ce408f823e13e4283892680eb00543b6846308ca02cc24f82cb01d202c404784d10b32167c283807480631a44327876d167e00c45b3872b1af6134412485fd024d033e2cc859f1d3a127a059c46301de11fc24f40158dfe0052034cc67070e0a0a00acbd900d200540bf842905ba10b420981b1180d00560348bd90e020052034cd7700c63084214806901662f64281843f025e033c1ee867901f62f6c5a088bb1106229c1fe811e825f35dc0318c21085201a45ec8503016610fc21c8d03027a2f6c09783dd182e22ec4098883160a229c04a83fd08ca13da097cbdb1842340c0978735164622ec0c8881307e604ea097c671025e04d209ec0b301f62f6208fc46509e1033e067813d023d04ee0d5813b027b1a9c088413b881e176208fc0cf038606aa067c40f0ae6033a07dc0fb0cb6047a09bc3b119d20eb209ac701085d030e23881b6816702cc5ec8c2108522f6c1af8d7700c6107421f80c3055104be20781bb019f04442bb40b3984200e40348bd90e02033c2038063083a0f7405980d1117102ce21f841d07ba0e4c21480b30ae21cd458a812906d20cb2067c0cf0257018c06ac429083a35dc1a88c06819f103c28185770716180c2ac8111053e13d40dd8ea7015a0994624832480d31bfc6108429019e2f64034835906be2f6c5d380fa80d32f646bb804300c6308421480cf087e01a41ee86790e02309c2318465093e036c4cf8bdb01aa047e23180bf01f6119424f806107760d1410480ef036e02c418e826b0419035633c863d16a62a2c439406997b235dc6108429087e03545ed8701184e0ca42318465093e036c71988230fbe201c45b8495180e104c28381b100d2340a06ac0cf17b2119406a40fb96ce119405f849f030603a402b40f388fe06da06ac46301e606b406a40f38d4e1a94078c1b701de127a06cca0d04d90356231812f03060eec6bd8057021603a415d40d1911a030c47840cf8dfe3084031841d00722f6411f80431aee16b4063c8731116085c061c44f017f119409740ab81d20c7a04fc2af0825027621184210b59024e0c184a500b7016c0778312811f015c6bd8205063a11940e884670945021e1ee808708c61bfc20d8d770bbe1a0c3108039008616b45ec887308ca222c72384a2810f0f7404384130c4200e4231808f15120ddc0aa83bf0a062f62047c143180e1db419b872b0dfe047c6138327115635da043c76d010e218411e8c0702ae118c395808f0cba1b942658d770e02097c0558c26811f11042d1408782ae14fc22087b880c31184251405f8072107461083dd00422e242df8b090332189c2a4824f0735016e0748049121a02c202ac14f052e) (ReplayFast.packedGroup 6 0x5646108a0300c6295c6bb8017009e106c021823f00122f6c0268875152205c461c823701fe16b2026c811108622e41d340179aee340c0ac8c211406295c2098089002e002420d8043047e10645ed836b14de21d442e8a9102e216c46188c3902fa14c41c24017802e180c2078049890e09f2023c00106ea2fe201ac0a7008e00d45a883f6807b029c4428847180213e428583fd0079011e28589f6800b00041ba802f174e2fe4107800501de03a40db8a0d00ae18cc258806a807b229c17d4011941a0044000400980020cf4004401787160fbc03e89271aa60eec22e4009807a005c55a804700b2049418b8009035a0362023c06101e100361dd83a507c10026000833d00a203a40b7800d08c2002200bc03d00021c645068271002e05bc23081b6807b000424c8489141a015c1048052806300040088719002e09e401e402d80021dc423180bf08ca047c2cc8479039900a6000877108c602fc232801b093e060c1dd85ef124e01fa00ec00108c602fc232801b030615dc04888610245006e231816a802b0054000401780020cf41bc872b063e0384506401588fe01ac24f832b01c62832000c3b50001002609280a080031bfc0008621002e1af400a843714ae10a45018c211aee002400d8bdb06be1c0461381cb08260074014842d180e090c1ee8737117622fc5ec887710de045c20d804309fa2fec2ef8a190b6201a42d6402980362f6c1948c2106be18841168736803b00545018c210852005c000800900362f6c1af84370e02309c0e584131aee15145ec85470a92029c60084f90a16010c20d801b17b630841af801d07ba336c2ef845d01b6267c719868f104607bc0bb8cba803b006c0148bda801335dc61084290002188400a84370872340c3808c270046002400e8bdb06521cdc08d88bb1172230440387df0f2e33f461b8c69057e2dd200ec0170002193c00e8001002e193c02d80470266381c53f40099a061c046138023087235dc6108015140610a452b8001002e1af421b854517b2151c2a4803100120f740238bdb07da0ca40168823106622ec18783ab1682094410e815f07e1011e327805b1af6003410483228013005c000864f002a10dc3488009163a18d43198bdb100a09dc2fe891f168e1bc4149821280631514035402d902604b4076402984863b6200dc64f00b6006c00ec4890125006e16c8d7b063e0c8c1c48209036e015c230849902dd0036035849f0932015a004c001002e193c34886330306012402d8b3f19e6092c6bd831f14fe126408540018dfe308420e8d77002a0004501842914ae10dc00483dd0042003427f801d0872340c0188ce1117622e446084dd10ee204c44687970b66189c0b2821f04ba096400d87bd0fee10d454d8cab01322fac0fe401d940613f420d8bd9087613ec01689f7022e15141fe8c071712178471a400d9842002401083dd1aee107400a8001140610a421b8bd9003a0ad43808c270052104c0068545171222ec45f887710de2b7c50c8c07050e045c046402994ae052c16e8089008e00a45c48a99117622e443b87c7100e0b6c05e809d066900a62a385490051011e16e814b06ce093465c81df11760ccc43b83430bbe0a1a014c08905ba07240f787c1193e026c4ab401d98420054501842914ae005c35e84370872340c0188ce1117623044098797003a02dc3808c2700462a6c6558361034209743de87ff0132051409b401d9a0610a452b841300ba052c5918361026e068412e87fe801b029c60084f90a160ff4698841a8013005c00a800901ba2f62004c41d002e00540008429086e2f643808009001a2f6c00e845b00b2041c014400d984e3084501835f04ee072c04f4009984e2f646108d77140610a452b84370872008c0068737117622fc4608877100e21bc3cb8c3718d20024209816d0836010c5fd85b3027205dc11b4009900e280c2148a57086e052c00480eb01890036681843917b235dc6108a03085210dc2a285470a92003405b816d0086011c0bb85b310e6297450782570061011e52b825d03de1ef402680991176204c48e400d801a099c3e18095141e2a6a014c1a9037900760408267037a02bc11a81b703a6105c0ca40178dfe019c5ec8d77008e0f740148063002a280c214801d0c42308421b8701184e017c5ed842f06be0c6c0e58477023a22ec45e88bf082621dc4228b4510de045c00b841a80bf011c00e8015084e00f40368d7b00be12640b7862d0e5501b632c818300d6116c7354067808e101c6bb83dd0052018c00a8a030852007461084370a8a151c2a48701184e019c5ed806b00be12640ed405f9af60074506805e80d7122409f406786be0c6c19488bb117222f443b880711061f7c5a280d316ca0c3c617824f028d011e37f804700ce22ec42288070f8e1c046138d7700c600545018429003a18845ec806d007a1a9c13c805900d60032036cc270852308421b8bdb06be069c08e404780ce22ec42287c70e02309c6bb801d00c6005450184290a8a2f64006806b04f2011a035c0a505e213e4035841a808f00545018bd9008e019c460879711721f7c45d88070e02309c6bb85bb08520074310843700da00f40dc8bdb06520572014c6ff0051019e0148015184210dc3998029002a308421b80470e69017e0678056808f00546108bd90a8a10a400e843906be))) (q (q (ReplayFast.packedGroup 6 0x8d40048c0702f600e45ec81d3005a106c28381150702104a005c46300021dc408c8377151205540d281b307aa007c14780f2800b1c0437f83b517b2000400580070009002e6108d77001e2f646138009180e002c6818023083a004403d80dd07b9003e37f83b50002003c003800517b1003e6108d77184e002c6818a030012301c0118039083a01ec1ee8011001e2f6c5ec801302f6176c2f6841b02da103c20985d707d606444018a0f19fd004e0bd8a570b5e012c43e881110d2203467f8be70106310c1568193012a104c270825d0032137c3de841b013212ec2a480270afd0046610841d0072301c6bb817b1406295c031807302b208640cb85c51626012c5d2873310fa22842a381ef101a07d464f808b0535003e0058d03184e35dc0048c07083a01ec1ee8bd9184e00246038d7702f6002c68180230002003c1ac837901f208d420b8ac50bb2176c0c8804b07f1003e000833d02920c7c0748a8880171c0437f800f184e35dc0088c2100162f62008c00f0002001c0198a030012301c0088bdb17b20084009841b04aa104c05380a305de303c16481b308b6362a009c2250bf6103c0668013161e121c24e81028043107452b83dd0042178456f887314ba292c44585bd096e16fc312825d092e04c414485490e750046000876f067a0dd4017803701d203bc1778a8902b606bc1ea82950171003e37f83b50e0230840ac8d770012301c0318c27085e011c0f88bd9000a086420e85c5077a2912006c47f004900265ec87010dfe002401d8c21001a0044007800107b600243b780d7006a00c4019841d140600ac1ee4035806a073a015cd7714ae106c02185df1a6216b41ff887314ba292c583819108b2340c096854906e61cea007c00900763084004803b001a00c401e804100562a2407a866500020a5c309876f150e218420f80b9009200fc5ed843b1aee003c209403f85da0c841ec80591702127a007cc2700420f745018a570046340c0078045007d012600080e904e20702022c08910ba2a4467b82ad193e08a42d4823708ea04e201fc36b102222e415b82750a8e1cea015c001052e184c3b78a8710c200ac0e2872b06ba09ac17c400f838e280c20e802107ba00040198a57001e2f6c06f86651512030c05c83f502dd003e044836b146a068411b879b007e003c04b812d0a8e0d5c45d8877100e30e4143404180020a5c309876f150e2184327802b19620c4c569879f086100f6004803b1842003400480010022295c6bb8c270836010c019841d08260f7401085df0b5a0224698887310f60ffc525888b0f2a2c1c31386251862059c23682e8806300c4151403b80ca000201bc001067a01da018c00d0012004400bc001010e1072008c009000e0002006c011001217f400082970ede0034027840f150e218400b82350dea06ec26481b6802f2b4c3cf8266801b000400485fd00221dbc00680d7030e0a144028055046900360008009001a0a5c2fe8017083217f448f818b00b21054133892702050096000815108c6127c16880e31511005e17682af008a2bc2008c0010012003423185fd0ede247c5628111036e05442cf82d109a20ddc1ca80b509450036000876f0d22193c17a40098e021bfc004800d003a0004004800d00220c842318015003606da008c009005200360068009076a308420e8d7700c6004420d80c70f0100462078010801b0f7400483b51842107401c8d7700c6034444088a707fa003420d801188ca11a2006c78110e602fc445872680130ed437f80631aee3084002821902b210745018857083600e46138a5700020024073803507ba101c209843b001a2f6c026887310b6219c4018051050d003600082ed067a0dd4017892b19de2fe45c084e3042900260318d771842001410c8159083a280c42b841b0072309c52b80231a0600341ee840700820e4c0c7841304c200240b8854903dd00366bb8c2100c6013c301840f08260224024843b081e099c04a892708ba113c1508217006e223c3e380ba80132c5401288b9117e012c43780e50539001637f800902b20034002842e801b309c0048c071aee05ec0398c2100c6008c681800d07ba066c2398b64801b00240ac842f0022126401840098dfe018c6108001001206d41ee8679056a071c0ac8a03074235dc203800517b600f400680b7006a029c18682e30836101427d881d097e01643d084f900760b0a006cc270012280c6108159000206d41ee8d77000a2f6c203806305da295c209843b002e107c026887310b6219c4018051050e03fc31e823702c205dc19085b100b20f8c0068085015a082c0d94051811214cc3e980e509d204840bb85470b5607bc1b68071117900f66108009184e280c0ac8001036a0f746bb800517b6101c031867914ae014401a80a70836101466481f300b2191c324803d101222f461c82630e6901466138009140630840ac8001036a0f746bb800517b6101c031867914ae104c21d8089002e107c026887310b6227c40180d3019230e40df404d94ba292c67a8be9033d005e5018c2102b2002400081b507ba35dc031867908361064664863d064201642788cdb074a08aa004cc270046340c00b86ff00c630841ee867902b2280c52b8d77080e00245ed836b182e2c8c45d88bd034221dc4038b4501a630e411b80ca802f008c61386ff1a06) (ReplayFast.packedGroup 2 0x104c595880917b221e405f85af030618f4195400d85de05a412d82c48017001c6bb8c270546018c0048c07083a1714439888b000a085c22780bf17b1001e0008007000200143b88009180e309c6bb83b508c600346108017001e008c16f800b08262184392815709a239940ea400f800a00341da8c21002e)) (q (ReplayFast.packedGroup 1 0x1c01182df0826000403c8bd8800f002c0038d77184e00240398005001a2f6400e8028801b001400d8463002a06dc0008009180e05ec3b881b3001a) (ReplayFast.packedGroup 0 0x186ff0e0200140048c07184e))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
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
  intro h41 h42 h60 h61 h62 h122
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u105 := (R u41 Z2064 41)
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u57 (R u41 Z2917 41) 57)
  have u59 := (R u57 (R u41 Z2921 41) 57)
  have u49 := (R u57 (R u41 Z2926 41) 57)
  have u25 := (R u57 (R u41 Z2928 41) 57)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u43 := (R u57 (R u42 (R u41 Z2067 41) 42) 57)
  have u45 := (R u57 (R u42 (R u41 Z2070 41) 42) 57)
  have u33 := (R u57 (R u42 (R u41 Z2072 41) 42) 57)
  have u9 := (R u57 (R u42 (R u41 Z2074 41) 42) 57)
  have good : Claims4 f s2223028 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u9 9) u33 33),Z3550,(R (R (R (R u1 Z18 1) u5 5) u9 9) u33 33),(R (R (R (R u1 Z18 1) u5 5) u9 9) u33 33)⟩,Z1032,(R (R Z1768 u33 33) u43 43),Z2682⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3786,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1186,(R u70 Z1944 70),Z2815⟩,⟨⟨(R u6 Z651 6),Z3964,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1420,(R u42 Z2238 42),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z872,Z4076,Z872,Z872⟩,Z1567,Z2458,Z3318⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3591,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1067 6),Z1812,Z2700⟩,⟨⟨Z504,Z3827,Z504,Z504⟩,Z1215,(R u71 Z1991 71),Z2841⟩,⟨⟨(R u7 Z694 7),Z4000,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1478 u125 125),Z2311,Z3200⟩,⟨⟨Z913,Z4098,Z913,Z913⟩,Z1587,Z2486,Z3357⟩⟩,⟨⟨⟨Z187,Z3652,Z187,Z187⟩,(R u70 Z1103 70),Z1842,Z2757⟩,⟨⟨Z559,Z3886,Z559,Z559⟩,Z1356,Z2034,Z2866⟩,⟨⟨Z739,Z4033,Z739,Z739⟩,Z1513,Z2371,Z3247⟩,⟨⟨Z947,Z4143,Z947,Z947⟩,Z1623,(R Z2617 u49 49),Z3427⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3713,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1148 71),Z1892,Z2792⟩,⟨⟨Z609,(R Z3933 u60 60),Z609,Z609⟩,Z1392,(R u42 (R u41 Z2124 41) 42),Z2896⟩,⟨⟨Z792,Z4056,Z792,Z792⟩,Z1539,Z2420,Z3296⟩,⟨⟨Z988,(R Z4159 u60 60),Z988,Z988⟩,(R (R Z1687 u105 105) u113 113),Z2651,Z3481⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3568,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1039,Z1775,Z2686⟩,⟨⟨(R u42 Z437 42),Z3792,(R u42 Z437 42),(R u42 Z437 42)⟩,Z1193,(R u70 Z1950 70),Z2820⟩,⟨⟨(R u70 Z667 70),Z3970,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1430,Z2257,(R u122 Z3091 122)⟩,⟨⟨Z894,Z4083,Z894,Z894⟩,Z1572,Z2464,Z3323⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3596,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1074 6),Z1824,(R Z2724 u61 61)⟩,⟨⟨Z512,Z3831,Z512,Z512⟩,(R (R Z1291 u25 25) u58 58),(R u71 Z1999 71),Z2846⟩,⟨⟨(R u7 Z706 7),(R Z4011 u62 62),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1482,(R (R Z2325 u105 105) u125 125),Z3204⟩,⟨⟨Z924,Z4105,Z924,Z924⟩,Z1608,Z2557,Z3376⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3658,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1116 7),Z1849,Z2766⟩,⟨⟨Z563,Z3909,Z563,Z563⟩,(R (R Z1372 u89 89) u123 123),Z2043,Z2881⟩,⟨⟨Z755,Z4041,Z755,Z755⟩,Z1520,Z2392,(R Z3261 u125 125)⟩,⟨⟨Z952,Z4147,Z952,Z952⟩,Z1628,Z2626,Z3436⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3759,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1155 71),Z1905,Z2801⟩,⟨⟨Z616,Z3937,Z616,Z616⟩,Z1404,(R (R u42 Z2143 42) u58 58),Z2903⟩,⟨⟨(R (R Z814 u25 25) u49 49),(R Z4061 u62 62),(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1544,Z2425,Z3301⟩,⟨⟨Z1000,(R Z4163 u62 62),Z1000,Z1000⟩,(R u42 Z1710 42),Z2659,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3574,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1048,Z1783,Z2691⟩,⟨⟨(R Z472 u106 106),Z3806,(R Z472 u106 106),(R Z472 u106 106)⟩,Z1200,(R u7 Z1965 7),Z2833⟩,⟨⟨(R u70 Z674 70),(R Z3974 u60 60),(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1451 u25 25) u61 61),Z2267,Z3095⟩,⟨⟨Z898,(R Z4087 u60 60),Z898,Z898⟩,Z1578,Z2476,Z3333⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3615,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1089 70),Z1830,Z2742⟩,⟨⟨Z521,Z3868,Z521,Z521⟩,(R Z1295 u58 58),(R u71 Z2004 71),Z2853⟩,⟨⟨(R u71 Z721 71),Z4020,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1492,(R u42 Z2340 42),Z3231⟩,⟨⟨Z929,(R Z4110 u60 60),Z929,Z929⟩,Z1612,(R (R Z2565 u49 49) u58 58),Z3384⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3665,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1126 7),(R (R (R Z1874 u5 5) u33 33) u45 45),Z2782⟩,⟨⟨Z575,(R Z3920 u43 43),Z575,Z575⟩,Z1376,Z2051,Z2887⟩,⟨⟨Z775,(R Z4045 u60 60),Z775,Z775⟩,Z1529,Z2411,Z3273⟩,⟨⟨Z966,(R Z4151 u62 62),Z966,Z966⟩,Z1635,(R (R Z2641 u113 113) u123 123),Z3443⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3763,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1168,(R u6 Z1920 6),Z2806⟩,⟨⟨Z625,Z3948,Z625,Z625⟩,Z1408,(R (R Z2217 u105 105) u123 123),Z2908⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4065,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1552,Z2435,Z3306⟩,⟨⟨Z1004,(R Z4167 u62 62),Z1004,Z1004⟩,Z1731,Z2674,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3579,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1056 u69 69),Z1794,Z2695⟩,⟨⟨(R (R Z496 u9 9) u43 43),Z3816,(R (R Z496 u9 9) u43 43),(R (R Z496 u9 9) u43 43)⟩,Z1210,(R u7 Z1976 7),Z2837⟩,⟨⟨Z682,Z3983,Z682,Z682⟩,Z1462,(R Z2273 u106 106),(R u122 Z3195 122)⟩,⟨⟨Z905,Z4094,Z905,Z905⟩,Z1583,Z2482,Z3341⟩⟩,⟨⟨⟨Z161,Z3642,Z161,Z161⟩,(R u70 Z1097 70),Z1834,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z550,Z3882,Z550,Z550⟩,(R (R Z1345 u25 25) u59 59),Z2019,Z2857⟩,⟨⟨(R u71 Z729 71),Z4028,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1509,Z2359,(R Z3236 u59 59)⟩,⟨⟨Z937,(R (R Z4137 u45 45) u60 60),Z937,Z937⟩,Z1616,(R Z2590 u113 113),Z3390⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3696,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1139 71),Z1884,Z2787⟩,⟨⟨Z579,Z3927,Z579,Z579⟩,Z1381,Z2061,Z2891⟩,⟨⟨Z786,Z4049,Z786,Z786⟩,Z1534,Z2415,Z3292⟩,⟨⟨Z978,(R Z4155 u60 60),Z978,Z978⟩,Z1639,(R (R Z2646 u113 113) u123 123),Z3469⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3780,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1176,(R u70 Z1935 70),Z2811⟩,⟨⟨(R u6 Z638 6),Z3955,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1414,(R (R Z2222 u105 105) u123 123),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z856,Z4072,Z856,Z856⟩,Z1563,Z2442,Z3310⟩,⟨Z1019,(R Z1744 u106 106),Z2678,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3563,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1034,(R (R Z1772 u33 33) u43 43),Z2683⟩,⟨⟨Z421,Z3787,Z421,Z421⟩,Z1189,(R u70 Z1946 70),Z2817⟩,⟨⟨Z656,Z3965,Z656,Z656⟩,Z1421,Z2254,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z875,Z4077,Z875,Z875⟩,Z1569,Z2459,Z3319⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3593,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1069 6),Z1818,Z2704⟩,⟨⟨Z506,Z3828,Z506,Z506⟩,Z1269,(R u71 Z1993 71),Z2843⟩,⟨⟨(R u7 Z701 7),Z4007,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1479 u89 89) u125 125),Z2317,(R u122 Z3201 122)⟩,⟨⟨Z916,(R Z4099 u60 60),Z916,Z916⟩,Z1589,Z2487,Z3372⟩⟩,⟨⟨⟨Z188,Z3653,Z188,Z188⟩,Z1105,Z1846,Z2759⟩,⟨⟨Z560,Z3904,Z560,Z560⟩,Z1365,Z2038,Z2869⟩,⟨⟨Z746,Z4034,Z746,Z746⟩,Z1514,(R Z2381 u106 106),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z949,(R Z4144 u60 60),Z949,Z949⟩,Z1624,(R (R Z2618 u49 49) u59 59),Z3432⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3756,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1150 71),Z1895,Z2793⟩,⟨⟨Z610,(R Z3934 u60 60),Z610,Z610⟩,(R Z1400 u60 60),(R u42 (R u41 Z2126 41) 42),Z2897⟩,⟨⟨(R u1 Z795 1),Z4057,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1540,Z2421,Z3297⟩,⟨⟨Z992,(R Z4160 u62 62),Z992,Z992⟩,Z1693,Z2653,Z3483⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3569,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1041,Z1777,Z2687⟩,⟨⟨(R u42 Z440 42),Z3801,(R u42 Z440 42),(R u42 Z440 42)⟩,Z1194,(R u70 Z1951 70),Z2821⟩,⟨⟨(R u70 Z668 70),Z3971,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1442,Z2258,(R u122 Z3092 122)⟩,⟨⟨Z895,Z4084,Z895,Z895⟩,Z1573,Z2465,Z3325⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3598,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1076 6),Z1825,(R (R Z2726 u49 49) u61 61)⟩,⟨⟨Z513,Z3854,Z513,Z513⟩,(R (R Z1292 u25 25) u58 58),(R u71 Z2000 71),Z2847⟩,⟨⟨(R u71 Z714 71),(R Z4012 u62 62),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1483,(R (R Z2327 u105 105) u125 125),(R Z3208 u125 125)⟩,⟨⟨Z925,Z4106,Z925,Z925⟩,Z1609,Z2560,Z3378⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3660,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1118 7),Z1850,(R Z2777 u62 62)⟩,⟨⟨Z569,Z3911,Z569,Z569⟩,(R Z1373 u123 123),Z2045,Z2883⟩,⟨⟨Z758,Z4042,Z758,Z758⟩,Z1522,(R (R Z2404 u43 43) u45 45),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z957,Z4148,Z957,Z957⟩,Z1629,Z2627,Z3437⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3760,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1156 71),(R u6 Z1912 6),Z2802⟩,⟨⟨Z618,Z3944,Z618,Z618⟩,Z1405,Z2201,Z2904⟩,⟨⟨(R u65 Z821 65),Z4062,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1547,Z2427,Z3303⟩,⟨⟨Z1001,Z4164,Z1001,Z1001⟩,Z1720,Z2660,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3575,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1051 u69 69),Z1784,Z2692⟩,⟨⟨(R Z473 u106 106),Z3808,(R Z473 u106 106),(R Z473 u106 106)⟩,Z1202,(R u7 Z1967 7),Z2834⟩,⟨⟨(R u70 Z676 70),(R Z3975 u62 62),(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1453 u25 25) u61 61),Z2268,Z3096⟩,⟨⟨Z900,(R Z4088 u62 62),Z900,Z900⟩,Z1579,Z2477,Z3335⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3616,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1091 70),Z1831,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z522,Z3875,Z522,Z522⟩,(R Z1316 u89 89),Z2005,Z2854⟩,⟨⟨(R u71 Z723 71),Z4024,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1493,(R u42 Z2342 42),(R (R Z3232 u59 59) u61 61)⟩,⟨⟨Z931,(R Z4111 u62 62),Z931,Z931⟩,Z1613,(R (R Z2566 u49 49) u58 58),Z3385⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3670,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1127 7),Z1880,Z2783⟩,⟨⟨Z576,Z3924,Z576,Z576⟩,Z1377,Z2054,Z2888⟩,⟨⟨Z777,(R Z4046 u62 62),Z777,Z777⟩,Z1530,Z2412,Z3274⟩,⟨⟨Z972,Z4152,Z972,Z972⟩,Z1636,(R (R Z2642 u113 113) u123 123),Z3445⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3775,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1170,(R u6 Z1921 6),Z2807⟩,⟨⟨(R Z627 u69 69),Z3949,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1409,(R (R Z2219 u105 105) u123 123),Z2909⟩,⟨⟨Z845,Z4069,Z845,Z845⟩,Z1553,Z2436,Z3307⟩,⟨Z1009,(R Z1741 u106 106),Z2675,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3582,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1057,Z1795,Z2696⟩,⟨⟨(R (R Z500 u9 9) u43 43),Z3817,(R (R Z500 u9 9) u43 43),(R (R Z500 u9 9) u43 43)⟩,Z1212,(R u7 Z1977 7),Z2838⟩,⟨⟨Z686,Z3987,Z686,Z686⟩,Z1468,(R Z2275 u106 106),(R u122 Z3196 122)⟩,⟨⟨Z907,Z4095,Z907,Z907⟩,Z1584,Z2483,Z3351⟩⟩,⟨⟨⟨Z162,Z3644,Z162,Z162⟩,(R u70 Z1099 70),Z1837,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z551,Z3883,Z551,Z551⟩,(R (R Z1346 u25 25) u59 59),Z2022,Z2858⟩,⟨⟨(R u71 Z730 71),(R Z4029 u60 60),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1510,Z2363,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z939,(R (R Z4138 u45 45) u62 62),Z939,Z939⟩,Z1618,Z2594,Z3417⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3707,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1142 71),Z1886,Z2788⟩,⟨⟨Z580,Z3930,Z580,Z580⟩,Z1386,Z2062,Z2892⟩,⟨⟨Z787,Z4050,Z787,Z787⟩,Z1535,Z2416,Z3293⟩,⟨⟨Z981,(R Z4156 u62 62),Z981,Z981⟩,(R u65 Z1670 65),Z2647,Z3470⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3782,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1178,(R u70 Z1938 70),Z2812⟩,⟨⟨(R u6 Z641 6),Z3956,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1416,Z2223,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z860,Z4073,Z860,Z860⟩,Z1564,Z2443,Z3314⟩,⟨Z1022,(R Z1745 u106 106),Z2679,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3564,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1035,Z1773,Z2684⟩,⟨⟨Z433,Z3789,Z433,Z433⟩,Z1190,(R u70 Z1947 70),Z2818⟩,⟨⟨(R u70 Z661 70),Z3966,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1427,Z2255,(R u122 Z3089 122)⟩,⟨⟨Z884,Z4078,Z884,Z884⟩,Z1570,Z2460,Z3320⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3594,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1071 6),Z1820,(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z507,Z3829,Z507,Z507⟩,Z1281,(R u71 Z1994 71),Z2844⟩,⟨⟨(R u7 Z703 7),(R Z4009 u60 60),(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2323 u105 105) u125 125),(R u122 Z3202 122)⟩,⟨⟨Z919,(R Z4100 u62 62),Z919,Z919⟩,Z1592,Z2541,Z3373⟩⟩,⟨⟨⟨Z189,Z3654,Z189,Z189⟩,Z1110,Z1847,Z2760⟩,⟨⟨Z561,Z3906,Z561,Z561⟩,(R (R Z1370 u89 89) u123 123),Z2039,Z2878⟩,⟨⟨Z749,Z4036,Z749,Z749⟩,Z1516,Z2382,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z950,(R Z4145 u62 62),Z950,Z950⟩,Z1625,(R Z2619 u59 59),Z3433⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3757,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1152 71),(R Z1900 u69 69),Z2794⟩,⟨⟨Z612,(R Z3935 u62 62),Z612,Z612⟩,Z1402,(R u42 Z2132 42),Z2901⟩,⟨⟨(R u1 Z798 1),Z4059,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1541,Z2422,Z3299⟩,⟨⟨Z998,Z4161,Z998,Z998⟩,(R u42 Z1704 42),Z2654,Z3486⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3570,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1043,Z1778,Z2689⟩,⟨⟨(R Z442 u9 9),Z3803,(R Z442 u9 9),(R Z442 u9 9)⟩,Z1196,Z1952,Z2823⟩,⟨⟨(R u70 Z670 70),Z3972,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1449 u25 25),Z2259,(R u122 Z3093 122)⟩,⟨⟨Z896,Z4085,Z896,Z896⟩,Z1575,Z2469,Z3327⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3613,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1077 6),Z1828,Z2729⟩,⟨⟨Z516,Z3861,Z516,Z516⟩,(R (R Z1293 u25 25) u58 58),(R u71 Z2002 71),Z2849⟩,⟨⟨(R u71 Z717 71),Z4016,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1486,(R (R Z2328 u105 105) u125 125),Z3211⟩,⟨⟨Z926,Z4107,Z926,Z926⟩,Z1610,(R (R Z2562 u49 49) u58 58),Z3380⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3661,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1120 7),Z1851,(R Z2778 u62 62)⟩,⟨⟨Z570,Z3914,Z570,Z570⟩,(R (R Z1374 u89 89) u123 123),Z2048,Z2884⟩,⟨⟨Z760,Z4043,Z760,Z760⟩,Z1523,Z2409,Z3264⟩,⟨⟨Z963,Z4149,Z963,Z963⟩,Z1633,Z2630,Z3439⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3761,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1158,(R u6 Z1914 6),Z2804⟩,⟨⟨Z619,Z3946,Z619,Z619⟩,Z1406,Z2203,Z2906⟩,⟨⟨(R u65 Z824 65),Z4063,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1549,Z2430,Z3304⟩,⟨⟨Z1002,(R (R Z4165 u60 60) u62 62),Z1002,Z1002⟩,Z1722,Z2663,Z3509⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3577,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1053 u69 69),Z1786,Z2693⟩,⟨⟨Z474,Z3809,Z474,Z474⟩,Z1204,(R u7 Z1968 7),Z2835⟩,⟨⟨(R u70 Z677 70),(R Z3976 u62 62),(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1454 u25 25) u61 61),Z2269,Z3098⟩,⟨⟨Z902,Z4089,Z902,Z902⟩,Z1581,Z2479,Z3337⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3619,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1093 70),Z1832,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z526,Z3880,Z526,Z526⟩,Z1322,Z2011,Z2855⟩,⟨⟨(R u71 Z726 71),Z4025,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1505 u62 62),Z2357,(R (R Z3233 u59 59) u61 61)⟩,⟨⟨Z933,(R (R Z4129 u43 43) u60 60),Z933,Z933⟩,Z1614,(R u122 Z2581 122),Z3386⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3689,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1129 7),Z1881,Z2784⟩,⟨⟨Z577,Z3925,Z577,Z577⟩,Z1378,Z2059,Z2889⟩,⟨⟨Z781,Z4047,Z781,Z781⟩,Z1532,Z2413,Z3284⟩,⟨⟨Z973,Z4153,Z973,Z973⟩,Z1637,(R Z2643 u113 113),Z3446⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3776,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1172,(R u6 Z1924 6),Z2808⟩,⟨⟨Z633,Z3951,Z633,Z633⟩,Z1410,(R (R Z2220 u105 105) u123 123),Z2910⟩,⟨⟨Z847,Z4070,Z847,Z847⟩,Z1561,Z2437,Z3308⟩,⟨Z1013,Z1742,Z2676,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3586,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1060 6),Z1798,Z2697⟩,⟨⟨Z501,Z3823,Z501,Z501⟩,Z1213,(R u7 Z1978 7),Z2839⟩,⟨⟨(R u7 Z688 7),Z3991,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1476 u89 89) u125 125),Z2304,(R u122 Z3197 122)⟩,⟨⟨Z909,Z4096,Z909,Z909⟩,Z1585,Z2484,Z3352⟩⟩,⟨⟨⟨Z163,Z3645,Z163,Z163⟩,(R u70 Z1100 70),Z1839,Z2753⟩,⟨⟨Z553,Z3884,Z553,Z553⟩,(R (R Z1348 u25 25) u59 59),Z2025,Z2859⟩,⟨⟨(R u71 Z732 71),(R Z4030 u62 62),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1511,Z2365,Z3245⟩,⟨⟨Z942,Z4140,Z942,Z942⟩,Z1620,(R (R Z2615 u49 49) u59 59),Z3424⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3708,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1144 71),Z1889,Z2790⟩,⟨⟨Z583,Z3931,Z583,Z583⟩,Z1387,(R u42 (R u41 Z2119 41) 42),Z2893⟩,⟨⟨Z789,Z4051,Z789,Z789⟩,Z1537,Z2418,Z3294⟩,⟨⟨Z983,Z4157,Z983,Z983⟩,(R u65 Z1673 65),Z2648,Z3472⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3783,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1181,(R u70 Z1940 70),Z2813⟩,⟨⟨(R u6 Z644 6),(R Z3960 u43 43),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1418,(R u42 Z2234 42),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z863,(R Z4074 u60 60),Z863,Z863⟩,Z1565,Z2456,Z3315⟩,⟨(R Z1025 u5 5),Z1746,Z2680,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3566,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1037,Z1774,Z2685⟩,⟨⟨(R u42 Z434 42),Z3791,(R u42 Z434 42),(R u42 Z434 42)⟩,Z1191,(R u70 Z1949 70),Z2819⟩,⟨⟨(R u70 Z664 70),Z3967,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1428,Z2256,(R u122 Z3090 122)⟩,⟨⟨Z892,Z4082,Z892,Z892⟩,Z1571,Z2461,Z3321⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3595,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1073 6),Z1823,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z510,Z3830,Z510,Z510⟩,Z1286,(R u71 Z1997 71),Z2845⟩,⟨⟨(R u7 Z704 7),(R Z4010 u60 60),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1481,(R Z2324 u105 105),(R u122 Z3203 122)⟩,⟨⟨Z921,Z4101,Z921,Z921⟩,Z1595,Z2554,Z3375⟩⟩,⟨⟨⟨Z190,Z3656,Z190,Z190⟩,(R u7 Z1113 7),Z1848,Z2765⟩,⟨⟨Z562,Z3908,Z562,Z562⟩,(R (R Z1371 u89 89) u123 123),Z2042,Z2880⟩,⟨⟨Z752,Z4040,Z752,Z752⟩,Z1517,Z2390,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z951,Z4146,Z951,Z951⟩,Z1627,(R (R Z2620 u49 49) u59 59),Z3434⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3758,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1153 71),(R Z1901 u69 69),Z2800⟩,⟨⟨Z613,(R Z3936 u62 62),Z613,Z613⟩,Z1403,(R u42 Z2135 42),Z2902⟩,⟨⟨(R u1 Z804 1),(R Z4060 u60 60),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1543,Z2424,Z3300⟩,⟨⟨Z999,(R Z4162 u60 60),Z999,Z999⟩,(R u42 Z1707 42),Z2657,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3572,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1045,Z1780,Z2690⟩,⟨⟨Z448,Z3805,Z448,Z448⟩,Z1198,(R u7 Z1962 7),Z2824⟩,⟨⟨(R u70 Z673 70),(R Z3973 u60 60),(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1450 u25 25) u61 61),Z2266,(R u122 Z3094 122)⟩,⟨⟨Z897,Z4086,Z897,Z897⟩,Z1576,Z2470,Z3328⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3614,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1086 70),Z1829,Z2736⟩,⟨⟨Z519,Z3866,Z519,Z519⟩,(R (R Z1294 u25 25) u58 58),(R u71 Z2003 71),Z2850⟩,⟨⟨(R u71 Z720 71),Z4017,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1487,Z2329,Z3221⟩,⟨⟨Z928,Z4109,Z928,Z928⟩,Z1611,(R (R Z2563 u49 49) u58 58),Z3382⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3663,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1122 7),Z1852,Z2781⟩,⟨⟨Z574,Z3916,Z574,Z574⟩,Z1375,Z2049,Z2885⟩,⟨⟨Z771,Z4044,Z771,Z771⟩,Z1528,Z2410,Z3272⟩,⟨⟨Z965,(R Z4150 u60 60),Z965,Z965⟩,Z1634,Z2639,Z3441⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3762,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1163,(R u6 Z1915 6),Z2805⟩,⟨⟨Z622,Z3947,Z622,Z622⟩,Z1407,Z2214,Z2907⟩,⟨⟨(R u65 Z830 65),Z4064,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1550,Z2433,Z3305⟩,⟨⟨Z1003,(R Z4166 u60 60),Z1003,Z1003⟩,Z1725,Z2666,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3578,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1054 u69 69),Z1789,Z2694⟩,⟨⟨Z480,Z3810,Z480,Z480⟩,Z1207,(R u7 Z1971 7),Z2836⟩,⟨⟨(R u70 Z679 70),Z3977,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1457,(R Z2271 u106 106),(R Z3103 u123 123)⟩,⟨⟨Z903,Z4090,Z903,Z903⟩,Z1582,Z2480,Z3339⟩⟩,⟨⟨⟨Z141,Z3620,Z141,Z141⟩,(R u70 Z1095 70),Z1833,(R Z2750 u125 125)⟩,⟨⟨Z527,Z3881,Z527,Z527⟩,(R (R Z1344 u25 25) u59 59),Z2016,Z2856⟩,⟨⟨(R u71 Z727 71),Z4026,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1508,Z2358,(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z935,(R (R Z4130 u43 43) u62 62),Z935,Z935⟩,Z1615,Z2583,Z3388⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3690,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1130 7),Z1883,Z2786⟩,⟨⟨Z578,Z3926,Z578,Z578⟩,Z1380,Z2060,Z2890⟩,⟨⟨Z784,Z4048,Z784,Z784⟩,Z1533,Z2414,Z3291⟩,⟨⟨Z977,Z4154,Z977,Z977⟩,Z1638,(R (R Z2644 u113 113) u123 123),Z3454⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3778,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1174,(R u6 Z1925 6),Z2810⟩,⟨⟨(R u6 Z635 6),Z3954,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1411,(R Z2221 u123 123),Z2911⟩,⟨⟨Z854,Z4071,Z854,Z854⟩,Z1562,Z2439,Z3309⟩,⟨Z1017,(R Z1743 u106 106),Z2677,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3589,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1063 6),Z1799,Z2699⟩,⟨⟨Z503,Z3826,Z503,Z503⟩,Z1214,(R u71 Z1988 71),Z2840⟩,⟨⟨(R u7 Z691 7),Z3999,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1477 u89 89) u125 125),Z2306,Z3198⟩,⟨⟨Z911,Z4097,Z911,Z911⟩,Z1586,Z2485,Z3353⟩⟩,⟨⟨⟨Z164,Z3651,Z164,Z164⟩,(R u70 Z1102 70),Z1841,Z2754⟩,⟨⟨Z554,Z3885,Z554,Z554⟩,Z1354,Z2028,Z2863⟩,⟨⟨Z735,Z4031,Z735,Z735⟩,Z1512,Z2369,Z3246⟩,⟨⟨Z945,Z4141,Z945,Z945⟩,Z1621,(R (R Z2616 u49 49) u59 59),Z3425⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3710,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1146 71),Z1890,Z2791⟩,⟨⟨(R (R (R Z602 u5 5) u9 9) u45 45),Z3932,(R (R (R Z602 u5 5) u9 9) u45 45),(R (R (R Z602 u5 5) u9 9) u45 45)⟩,Z1389,(R u42 (R u41 Z2121 41) 42),Z2894⟩,⟨⟨Z790,Z4055,Z790,Z790⟩,Z1538,Z2419,Z3295⟩,⟨⟨Z984,Z4158,Z984,Z984⟩,(R u65 Z1679 65),Z2650,Z3477⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3784,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1184,(R u70 Z1941 70),Z2814⟩,⟨⟨(R u6 Z650 6),Z3963,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1419,(R u42 Z2236 42),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z866,(R Z4075 u62 62),Z866,Z866⟩,Z1566,Z2457,Z3317⟩,⟨(R Z1027 u5 5),Z1752,Z2681,Z3546⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223028 ok2223028)
