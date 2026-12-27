import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s2438095 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 495453140528185382) (lf 155653) (lf 155653)) (node (lf 106113677893785) (lf 3178773) (lf 106113677893785) (lf 106113677893785)) (node (lf 833265998702641304) (lf 117660629778496) (lf 833265998702641304) (lf 833265998702641304)) (lf 14966989007)) (node (node (lf 253969) (lf 62129722712141) (lf 253969) (lf 253969)) (node (lf 100617059360931) (lf 3285391) (lf 100617059360931) (lf 100617059360931)) (lf 69823216705583) (lf 47834326425623)) (node (node (lf 7822230220957885309060) (lf 140203773485287) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12685025453) (lf 13422362631) (lf 12685025453) (lf 12685025453)) (lf 46734412161093) (lf 1810525)) (node (node (lf 87421711769747) (lf 1144052859522465978) (lf 87421711769747) (lf 87421711769747)) (node (lf 4279914871868140961812) (lf 119856968712216) (lf 4279914871868140961812) (lf 4279914871868140961812)) (lf 128106595147913) (lf 140202699612375))) (node (node (node (lf 873787397950718084) (lf 57731273498665) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11208532131) (lf 3178789) (lf 11208532131) (lf 11208532131)) (node (lf 12819325099) (lf 131954818023496) (lf 12819325099) (lf 12819325099)) (lf 114912858317001)) (node (node (lf 1695903) (lf 139104396091627) (lf 1695903) (lf 1695903)) (node (lf 3837174995301750325256) (lf 11274616837) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 140200551866551) (lf 53332287348821)) (node (node (lf 100615582834835) (lf 132507192107217) (lf 100615582834835) (lf 100615582834835)) (node (lf 4058562945784431853606) (lf 16107044871) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 125908377247941) (lf 105181121531399715726917660)) (node (node (lf 2214830101) (lf 17114718431) (lf 2214830101) (lf 2214830101)) (node (lf 34638307581975) (lf 123156577386536) (lf 34638307581975) (lf 34638307581975)) (lf 58829979607107) (lf 123710025113761))) (node (node (node (lf 1237127) (lf 128108608659625) (lf 1237127) (lf 1237127)) (node (lf 99517145063587) (lf 3260721) (lf 99517145063587) (lf 99517145063587)) (node (lf 68723570810909) (lf 128657222615126) (lf 68723570810909) (lf 68723570810909)) (lf 5704933443)) (node (node (lf 5570207763) (lf 9298240007368016167084) (lf 5570207763) (lf 5570207763)) (node (lf 8560118009301034123400) (lf 14630469637) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691421857) (lf 6510288921)) (node (node (lf 31338296188951) (lf 958547) (lf 31338296188951) (lf 31338296188951)) (node (lf 35737416605737) (lf 12885426193) (lf 35737416605737) (lf 35737416605737)) (lf 98531217821732469624815622) (lf 139103053717709)) (node (node (lf 8117414157133615939732) (lf 1024065) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1515577) (lf 126455917625396) (lf 1515577) (lf 1515577)) (lf 1679437) (lf 6913024067))) (node (node (node (lf 368645) (lf 59930565173291) (lf 368645) (lf 368645)) (node (lf 56627600613411) (lf 3260747) (lf 56627600613411) (lf 56627600613411)) (node (lf 139100905971885) (lf 139653010145376) (lf 139100905971885) (lf 139100905971885)) (lf 4280059004650550607892)) (node (node (lf 83417800140907063963435012) (lf 69826438324303) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1053944579064430763) (lf 139271) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 5033730115) (lf 1008925627771322520)) (node (node (lf 119307817394325) (lf 958569) (lf 119307817394325) (lf 119307817394325)) (node (lf 3691421747) (lf 15704342545) (lf 3691421747) (lf 3691421747)) (lf 8486466157489704943750) (lf 69825364451415)) (node (node (lf 12819095707) (lf 3326211) (lf 12819095707) (lf 12819095707)) (node (lf 3825639449) (lf 138550679928886) (lf 3825639449) (lf 3825639449)) (lf 15906513101) (lf 130307766132901)))) (node (node (node (node (lf 548883) (lf 128108608413863) (lf 548883) (lf 548883)) (node (lf 7084274890716363292816) (lf 3162391) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 34638710399003) (lf 126456722931776) (lf 34638710399003) (lf 34638710399003)) (lf 16040714443)) (node (node (lf 647175) (lf 59930565189677) (lf 647175) (lf 647175)) (node (lf 6715398561535624495238) (lf 3187075) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 96114251527134608588390430) (lf 423386749323493398)) (node (node (lf 47830433718291) (lf 140203773485231) (lf 47830433718291) (lf 47830433718291)) (node (lf 15906349229) (lf 14362001415) (lf 15906349229) (lf 15906349229)) (lf 97926090784102505085681668) (lf 53332555816989)) (node (node (lf 120407060603027) (lf 8389369917) (lf 120407060603027) (lf 120407060603027)) (node (lf 103916265447589) (lf 128653061865496) (lf 103916265447589) (lf 103916265447589)) (lf 128106595131529) (lf 8265145767599913156766))) (node (node (node (lf 303109) (lf 7047274537) (lf 303109) (lf 303109)) (node (lf 1351717) (lf 3162407) (lf 1351717) (lf 1351717)) (node (lf 35738222026805) (lf 119860995244116) (lf 35738222026805) (lf 35738222026805)) (lf 132506252353743)) (node (node (lf 139273) (lf 130307900350669) (lf 139273) (lf 139273)) (node (lf 92919941079177) (lf 12214255621) (lf 92919941079177) (lf 92919941079177)) (lf 7084410014100092207262) (lf 53332287348809)) (node (node (lf 118209782161559) (lf 132507191877809) (lf 118209782161559) (lf 118209782161559)) (node (lf 16040468655) (lf 17046683655) (lf 16040468655) (lf 16040468655)) (lf 8412670172895966150788) (lf 139103322218715)) (node (node (lf 6241361941) (lf 140203706269886) (lf 6241361941) (lf 6241361941)) (node (lf 279253966913847318) (lf 131952670539816) (lf 279253966913847318) (lf 279253966913847318)) (lf 12175328519691929477186) (lf 123709622460577))) (node (node (node (lf 40134926082057) (lf 132506789388489) (lf 40134926082057) (lf 40134926082057)) (node (lf 125906229436579) (lf 3277117) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115557187765) (lf 123159932829786) (lf 106115557187765) (lf 106115557187765)) (lf 5839151123)) (node (node (lf 10134659219) (lf 9298240007367613317292) (lf 10134659219) (lf 10134659219)) (node (lf 58827831877675) (lf 15301640197) (lf 58827831877675) (lf 58827831877675)) (lf 106115557171377) (lf 119311441764505)) (node (node (lf 3246879172297385738248) (lf 679987) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 106114751783085) (lf 14227767313) (lf 106114751783085) (lf 106114751783085)) (lf 127007083520195) (lf 9298167940976811344028)) (node (node (lf 6375612447) (lf 925793) (lf 6375612447) (lf 6375612447)) (node (lf 3825655861) (lf 139650057355316) (lf 3825655861) (lf 3825655861)) (lf 5436448837) (lf 1876069))) (node (node (node (lf 630829) (lf 58830516477995) (lf 630829) (lf 630829)) (node (lf 56628540137507) (lf 3244369) (lf 56628540137507) (lf 56628540137507)) (node (lf 9298023808194401697948) (lf 138553766936676) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 121510599237781)) (node (node (lf 99516071190675) (lf 110620845065368920025317422) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288703013) (lf 10200743943) (lf 3288703013) (lf 3288703013)) (lf 5570650179) (lf 51133398212635)) (node (node (lf 6789122479188201341064) (lf 860217) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959873587) (lf 16912449553) (lf 3959873587) (lf 3959873587)) (lf 3246987285079943315464) (lf 69825364418639)) (node (node (lf 14966841503) (lf 3178765) (lf 14966841503) (lf 14966841503)) (node (lf 3825541145) (lf 116560715481146) (lf 3825541145) (lf 3825541145)) (lf 8707854109071898132676) (lf 129757943210148)))) (node (node (node (node (lf 1335429) (lf 1071984270166769830) (lf 1335429) (lf 1335429)) (node (lf 1335331) (lf 3162395) (lf 1335331) (lf 1335331)) (node (lf 34638576115739) (lf 139650862661696) (lf 34638576115739) (lf 34638576115739)) (lf 8781650092566125297862)) (node (node (lf 9961593105864873607174) (lf 62129722662989) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1384489) (lf 1089543) (lf 1384489) (lf 1384489)) (lf 140200686117051) (lf 119311441649815)) (node (node (lf 30238650327059) (lf 9372026984762366017710) (lf 30238650327059) (lf 30238650327059)) (node (lf 4228259887) (lf 15033171975) (lf 4228259887) (lf 4228259887)) (lf 117111478853827) (lf 68725718605901)) (node (node (lf 981871590655615122) (lf 16980484285) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103366442524836) (lf 98967321215016) (lf 103366442524836) (lf 103366442524836)) (lf 8560226109437932765320) (lf 1843297))) (node (node (node (lf 1351813) (lf 7047258185) (lf 1351813) (lf 1351813)) (node (lf 29140078370853) (lf 3309863) (lf 29140078370853) (lf 29140078370853)) (node (lf 33539064504365) (lf 128657088397396) (lf 33539064504365) (lf 33539064504365)) (lf 132506252353737)) (node (node (lf 1187977) (lf 139104396091621) (lf 1187977) (lf 1187977)) (node (lf 101716168335497) (lf 12885426181) (lf 101716168335497) (lf 101716168335497)) (lf 35738356260897) (lf 5973401625)) (node (node (lf 118209782210711) (lf 132506789224625) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819226791) (lf 11274616849) (lf 12819226791) (lf 12819226791)) (lf 56629748359235) (lf 121510733455517)) (node (node (lf 12684861595) (lf 8523849793) (lf 12684861595) (lf 12684861595)) (node (lf 101717107859607) (lf 102266661453876) (lf 101717107859607) (lf 101717107859607)) (lf 129206375243971) (lf 1013431976714698912))) (node (node (node (lf 110512261243017) (lf 1080992019110461640) (lf 110512261243017) (lf 110512261243017)) (node (lf 125906229502117) (lf 3260741) (lf 125906229502117) (lf 125906229502117)) (node (lf 103916399665325) (lf 131956025983066) (lf 103916399665325) (lf 103916399665325)) (lf 1744981)) (node (node (lf 1220629) (lf 62129856929871) (lf 1220629) (lf 1220629)) (node (lf 10994736874783114616866) (lf 15704342533) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 7121298999747529801888) (lf 123709622493385)) (node (node (lf 84122774184073) (lf 958549) (lf 84122774184073) (lf 84122774184073)) (node (lf 132504104607919) (lf 14630469649) (lf 132504104607919) (lf 132504104607919)) (lf 118211393151171) (lf 1826911)) (node (node (lf 6375596055) (lf 3187075) (lf 6375596055) (lf 6375596055)) (node (lf 31339772715033) (lf 116560447045686) (lf 31339772715033) (lf 31339772715033)) (lf 7315497029) (lf 59930162274341))) (node (node (node (lf 1679505) (lf 486447590205374506) (lf 1679505) (lf 1679505)) (node (lf 88859811120682653817520134) (lf 3342685) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 35738356244535) (lf 138553901154406) (lf 35738356244535) (lf 35738356244535)) (lf 990910679573102740)) (node (node (lf 117110136283283) (lf 140203907735787) (lf 117110136283283) (lf 117110136283283)) (node (lf 7315234853) (lf 12080021511) (lf 7315234853) (lf 7315234853)) (lf 13624729795) (lf 423388948615282714)) (node (node (lf 7969822190145161576584) (lf 2072795) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3959840787) (lf 92369177608216) (lf 3959840787) (lf 3959840787)) (lf 3837319128084159954952) (lf 123710025195727)) (node (node (lf 35736342732825) (lf 3293453) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115288719529) (lf 125356808634426) (lf 106115288719529) (lf 106115288719529)) (lf 7449747535) (lf 1892455)))) (node (node (node (node (lf 1597575) (lf 1908841) (lf 1597575) (lf 1597575)) (node (lf 6644080675) (lf 3178785) (lf 6644080675) (lf 6644080675)) (node (lf 279256166205636634) (lf 123158724870216) (lf 279256166205636634) (lf 279256166205636634)) (lf 62128917192783)) (node (node (lf 1302663) (lf 68726792429613) (lf 1302663) (lf 1302663)) (node (lf 2066251531580122365960) (lf 1089553) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 140200686117039) (lf 118761685827734)) (node (node (lf 84022336846697872777953286) (lf 1974385) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7449468971) (lf 15435874311) (lf 7449468971) (lf 7449468971)) (lf 125908377182403) (lf 53332555767837)) (node (node (lf 1286173) (lf 8523735135) (lf 1286173) (lf 1286173)) (node (lf 846777897163456660) (lf 109962437656616) (lf 846777897163456660) (lf 846777897163456660)) (lf 1663051) (lf 123710025212113))) (node (node (node (lf 188423) (lf 7584161833) (lf 188423) (lf 188423)) (node (lf 88253503491431971867082756) (lf 3309867) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 68723570860061) (lf 119861129461846) (lf 68723570860061) (lf 68723570860061)) (lf 8855446076609906933904)) (node (node (lf 1204243) (lf 139104396091565) (lf 1204243) (lf 1204243)) (node (lf 6789194545579406164104) (lf 14227767301) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 4362477601) (lf 5973385289)) (node (node (lf 7896026205551489900678) (lf 1085498367919390896) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1450033) (lf 12214255633) (lf 1450033) (lf 1450033)) (lf 56630687883331) (lf 139103322218709)) (node (node (lf 14832378013) (lf 8523751521) (lf 14832378013) (lf 14832378013)) (node (lf 104465954168982) (lf 117659824472116) (lf 104465954168982) (lf 104465954168982)) (lf 1053955576194228418) (lf 7181475939))) (node (node (node (lf 237585) (lf 1080992018976014504) (lf 237585) (lf 237585)) (node (lf 8412526040113757855876) (lf 3260743) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115557138589) (lf 126458870415456) (lf 106115557138589) (lf 106115557138589)) (lf 46734814781461)) (node (node (lf 29139004497941) (lf 62129856897071) (lf 29139004497941) (lf 29139004497941)) (node (lf 129204227498147) (lf 16912449541) (lf 129204227498147) (lf 129204227498147)) (lf 869299194036617376) (lf 1008925627905638600)) (node (node (lf 119307280507017) (lf 8389566517) (lf 119307280507017) (lf 119307280507017)) (node (lf 132504104607913) (lf 15301640209) (lf 132504104607913) (lf 132504104607913)) (lf 7896134315035445444742) (lf 53332690034719)) (node (node (lf 10805829783) (lf 3252619) (lf 10805829783) (lf 10805829783)) (node (lf 35737953542169) (lf 125356540198966) (lf 35737953542169) (lf 35737953542169)) (lf 14832738507) (lf 4280113054993776934948))) (node (node (node (lf 1417373) (lf 1071986469458493610) (lf 1417373) (lf 1417373)) (node (lf 127004935774371) (lf 3244397) (lf 127004935774371) (lf 127004935774371)) (node (lf 69823350956087) (lf 139653681234026) (lf 69823350956087) (lf 69823350956087)) (lf 990910679573102740)) (node (node (lf 117110136348821) (lf 132507192058063) (lf 117110136348821) (lf 117110136348821)) (node (lf 11611234469) (lf 12482723847) (lf 11611234469) (lf 11611234469)) (lf 55530236715075) (lf 14967087323)) (node (node (lf 50031738740763) (lf 2089147) (lf 50031738740763) (lf 50031738740763)) (node (lf 29140480991253) (lf 105563317338136) (lf 29140480991253) (lf 29140480991253)) (lf 119311039013063) (lf 140202833862871)) (node (node (lf 123705863954589) (lf 3244303) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115288703129) (lf 138550948364346) (lf 106115288703129) (lf 106115288703129)) (lf 7449862223) (lf 495453140528414790))))) (node (node (node (node (node (lf 286725) (lf 495452590436827174) (lf 286725) (lf 286725)) (node (lf 123705863938201) (lf 3195157) (lf 123705863938201) (lf 123705863938201)) (node (lf 864792845495894168) (lf 119859653066816) (lf 864792845495894168) (lf 864792845495894168)) (lf 16040730831)) (node (node (lf 385041) (lf 62129722712109) (lf 385041) (lf 385041)) (node (lf 127005338427555) (lf 3309935) (lf 127005338427555) (lf 127005338427555)) (lf 69823216705567) (lf 423386749323591750)) (node (node (lf 1237015) (lf 131407411994831) (lf 1237015) (lf 1237015)) (node (lf 15906250925) (lf 13422878792) (lf 15906250925) (lf 15906250925)) (lf 55530505183301) (lf 53332555817045)) (node (node (lf 102815008792731) (lf 2072701) (lf 102815008792731) (lf 102815008792731)) (node (lf 4279896855820162596884) (lf 123155503644696) (lf 4279896855820162596884) (lf 4279896855820162596884)) (lf 119311039013061) (lf 122610245099679))) (node (node (node (lf 1089541) (lf 7584161895) (lf 1089541) (lf 1089541)) (node (lf 11476967587) (lf 3195173) (lf 11476967587) (lf 11476967587)) (node (lf 12819325083) (lf 138551887888456) (lf 12819325083) (lf 12819325083)) (lf 123709085573325)) (node (node (lf 1695919) (lf 132507057873101) (lf 1695919) (lf 1695919)) (node (lf 3837174995301750308872) (lf 11275378728) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 140200551866527) (lf 48934106603593)) (node (node (lf 118207768879251) (lf 132507192107185) (lf 118207768879251) (lf 118207768879251)) (node (lf 11879702699) (lf 16107233392) (lf 11879702699) (lf 11879702699)) (lf 7822338331541218279556) (lf 105181121531399715324264476)) (node (node (lf 4093911069) (lf 17114718399) (lf 4093911069) (lf 4093911069)) (node (lf 279253966913945638) (lf 125355600674856) (lf 279253966913945638) (lf 279253966913945638)) (lf 12175256455500821782594) (lf 123709890961617))) (node (node (node (lf 1368199) (lf 132506789404873) (lf 1368199) (lf 1368199)) (node (lf 125905424130211) (lf 3309873) (lf 125905424130211) (lf 125905424130211)) (node (lf 95507501207548606221221916) (lf 131955757547606) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 5704933395)) (node (node (lf 1812127763) (lf 8855504637150434525356) (lf 1812127763) (lf 1812127763)) (node (lf 8560118009301034107016) (lf 14630821978) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691389105) (lf 5973286937)) (node (node (lf 48930482233367) (lf 958515) (lf 48930482233367) (lf 48930482233367)) (node (lf 62126769446953) (lf 12886089792) (lf 62126769446953) (lf 62126769446953)) (lf 98531217821735768159698950) (lf 139103053717661)) (node (node (lf 1302559) (lf 8389533793) (lf 1302559) (lf 1302559)) (node (lf 35737953558581) (lf 128654940913716) (lf 35737953558581) (lf 35737953558581)) (lf 5167996997) (lf 6913024035))) (node (node (node (lf 630789) (lf 59930564976683) (lf 630789) (lf 630789)) (node (lf 30239724216359) (lf 3342667) (lf 30239724216359) (lf 30239724216359)) (node (lf 139100905971869) (lf 126459138850916) (lf 139100905971869) (lf 139100905971869)) (lf 4280040988602572242964)) (node (node (lf 83418980732527781374738436) (lf 69826438324271) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1053944579064422562) (lf 1187847) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5570601027) (lf 1794139)) (node (node (lf 119309428007061) (lf 958553) (lf 119309428007061) (lf 119309428007061)) (node (lf 3959857203) (lf 15704662122) (lf 3959857203) (lf 3959857203)) (lf 1646665) (lf 52232909938719)) (node (node (lf 14966579355) (lf 3350935) (lf 14966579355) (lf 14966579355)) (node (lf 35737953443865) (lf 139650191573046) (lf 35737953443865) (lf 35737953443865)) (lf 14832738501) (lf 128108474179749)))) (node (node (node (node (lf 548899) (lf 131407143297191) (lf 548899) (lf 548899)) (node (lf 8264866511433774596240) (lf 3211543) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 33539064487963) (lf 128655746220096) (lf 33539064487963) (lf 33539064487963)) (lf 14966972615)) (node (node (lf 385055) (lf 68726792478797) (lf 385055) (lf 385055)) (node (lf 8486285992611741450374) (lf 3219847) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115691405495) (lf 423386199232135190)) (node (node (lf 30238650343447) (lf 140203773452495) (lf 30238650343447) (lf 30238650343447)) (node (lf 8707709976289488486564) (lf 14362402902) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 97926681079912863791333380) (lf 51133398294605)) (node (node (lf 102815008776339) (lf 68726792364093) (lf 102815008776339) (lf 102815008776339)) (node (lf 103916265447573) (lf 131951596797976) (lf 103916265447573) (lf 103916265447573)) (lf 128107668971721) (lf 9371954918371161129118))) (node (node (node (lf 565253) (lf 57731273269289) (lf 565253) (lf 565253)) (node (lf 29139809902627) (lf 3211559) (lf 29139809902627) (lf 29139809902627)) (node (lf 35738222026797) (lf 123159530176596) (lf 35738222026797) (lf 35738222026797)) (lf 123709085556937)) (node (node (lf 270353) (lf 130307900350637) (lf 270353) (lf 270353)) (node (lf 128104447402149) (lf 12214902838) (lf 128104447402149) (lf 128104447402149)) (lf 9371810785588751483038) (lf 6510288983)) (node (node (lf 100615985488019) (lf 132507057856721) (lf 100615985488019) (lf 100615985488019)) (node (lf 11745452199) (lf 17046757502) (lf 11745452199) (lf 11745452199)) (lf 8412670172896167501956) (lf 123709890977949)) (node (node (lf 6241624093) (lf 1040509) (lf 6241624093) (lf 6241624093)) (node (lf 279253416822489110) (lf 138549740404776) (lf 279253416822489110) (lf 279253416822489110)) (lf 113813212455107) (lf 1013431976714764496))) (node (node (node (lf 79790579942186610048679940) (lf 132506789388457) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 99517413531813) (lf 3309887) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115557187757) (lf 125358956118106) (lf 106115557187757) (lf 106115557187757)) (lf 6107586627)) (node (node (lf 10403094675) (lf 1957999) (lf 10403094675) (lf 10403094675)) (node (lf 58827831894059) (lf 15301910628) (lf 58827831894059) (lf 58827831894059)) (lf 106115557171361) (lf 123709622509769)) (node (node (lf 3246879176145877778440) (lf 63778251751474) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 132503030849709) (lf 14228267092) (lf 132503030849709) (lf 132503030849709)) (lf 118211393167559) (lf 9298167940976811278492)) (node (node (lf 2080595991) (lf 925761) (lf 2080595991) (lf 2080595991)) (node (lf 35737953558569) (lf 102266795671606) (lf 35737953558569) (lf 35737953558569)) (lf 6241787981) (lf 59930162520133))) (node (node (node (lf 9887797121271134814212) (lf 495455339820105802) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 56628540203047) (lf 3342673) (lf 56628540203047) (lf 56628540203047)) (node (lf 9298023808194401632412) (lf 139653278580836) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 119311307415701)) (node (node (lf 117108257235091) (lf 110621361578709332567638062) (lf 117108257235091) (lf 117108257235091)) (node (lf 4094042157) (lf 10201653272) (lf 4094042157) (lf 4094042157)) (lf 3615931174303144902723) (lf 52232909905947)) (node (node (lf 7969714099905612644488) (lf 729145) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3691405347) (lf 16912621692) (lf 3691405347) (lf 3691405347)) (lf 3837283095438648967176) (lf 69825364418591)) (node (node (lf 8191210140627843104918) (lf 3195149) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115288719541) (lf 117660227125306) (lf 106115288719541) (lf 106115288719541)) (lf 1695823) (lf 1062977070777794724)))) (node (node (node (node (lf 1597573) (lf 127558852591782) (lf 1597573) (lf 1597573)) (node (lf 2617548835) (lf 3195163) (lf 2617548835) (lf 2617548835)) (node (lf 34638576050203) (lf 116561655005256) (lf 34638576050203) (lf 34638576050203)) (lf 1712209)) (node (node (lf 1302673) (lf 62129722662957) (lf 1302673) (lf 1302673)) (node (lf 31338833174565) (lf 1106053) (lf 31338833174565) (lf 31338833174565)) (lf 106115691372719) (lf 122609976533143)) (node (node (lf 47830836371475) (lf 8855513644349823500462) (lf 47830836371475) (lf 47830836371475)) (node (lf 7449485359) (lf 15033491552) (lf 7449485359) (lf 7449485359)) (lf 125907571876035) (lf 68725718605853)) (node (node (lf 981886983952629915) (lf 16980353213) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103366442524820) (lf 100066832859176) (lf 103366442524820) (lf 103366442524820)) (lf 8560262138234951729288) (lf 6510321697))) (node (node (node (lf 1613957) (lf 7047258153) (lf 1613957) (lf 1613957)) (node (lf 55528357437477) (lf 3162411) (lf 55528357437477) (lf 55528357437477)) (node (lf 33539064504349) (lf 131955623329876) (lf 33539064504349) (lf 33539064504349)) (lf 8265082710607389065360)) (node (node (lf 1319057) (lf 132507057823949) (lf 1319057) (lf 1319057)) (node (lf 128105521160359) (lf 12885991488) (lf 128105521160359) (lf 128105521160359)) (lf 35738356162593) (lf 53332287332425)) (node (node (lf 6715326495144419672198) (lf 1085498367919587536) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16040452263) (lf 11275477032) (lf 16040452263) (lf 16040452263)) (lf 47834058006599) (lf 139103053766861)) (node (node (lf 14832345243) (lf 1040497) (lf 14832345243) (lf 14832345243)) (node (lf 105015642742935) (lf 105565196386356) (lf 105015642742935) (lf 105015642742935)) (lf 129207314784459) (lf 1013431976446263456))) (node (node (node (lf 6198790635083801870468) (lf 1080992019110461608) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 6641602578041397330052) (lf 3342661) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 103916399665309) (lf 138553095848026) (lf 103916399665309) (lf 103916399665309)) (lf 48933972369429)) (node (node (lf 29138736029715) (lf 62129856929839) (lf 29138736029715) (lf 29138736029715)) (node (lf 96218878664867) (lf 15704563818) (lf 96218878664867) (lf 96218878664867)) (lf 869299194305118384) (lf 123709622493337)) (node (node (lf 101715094462613) (lf 958517) (lf 101715094462613) (lf 101715094462613)) (node (lf 106114751766697) (lf 14630920282) (lf 106114751766697) (lf 106114751766697)) (lf 127007486173379) (lf 53332690034775)) (node (node (lf 6375858207) (lf 3195139) (lf 6375858207) (lf 6375858207)) (node (lf 3825655849) (lf 117659958689846) (lf 3825655849) (lf 3825655849)) (lf 7315628109) (lf 4280131071041755430980))) (node (node (node (lf 1286277) (lf 495454789460115498) (lf 1286277) (lf 1286277)) (node (lf 88859811120685952352403462) (lf 3318163) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 35738356244527) (lf 139653412798566) (lf 35738356244527) (lf 35738356244527)) (lf 120960776315028)) (node (node (lf 99516339658901) (lf 132507192090831) (lf 99516339658901) (lf 99516339658901)) (node (lf 7315365933) (lf 12080701492) (lf 7315365933) (lf 7315365933)) (lf 111063963566275) (lf 423388948615217178)) (node (node (lf 7969822190145161560200) (lf 2072763) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1482805) (lf 98966247473176) (lf 1482805) (lf 1482805)) (lf 114912455614661) (lf 140202833862875)) (node (node (lf 53330676293657) (lf 3326221) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115288719513) (lf 126456320278586) (lf 106115288719513) (lf 106115288719513)) (lf 5302214727) (lf 61029808365639)))) (node (node (node (node (lf 1335443) (lf 62129454243941) (lf 1335443) (lf 1335443)) (node (lf 2886000675) (lf 3211553) (lf 2886000675) (lf 2886000675)) (node (lf 279256166205571098) (lf 125357748158536) (lf 279256166205571098) (lf 279256166205571098)) (lf 62127843418185)) (node (node (lf 1433735) (lf 110016382146554406048989228) (lf 1433735) (lf 1433735)) (node (lf 3837174995301750325284) (lf 1187973) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 140200686117023) (lf 999917878962077846)) (node (node (lf 84023517438318590189256710) (lf 7584211025) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4228243495) (lf 15436144742) (lf 4228243495) (lf 4228243495)) (lf 117111747322053) (lf 68725718556749)) (node (node (lf 1946378261) (lf 8523735103) (lf 1946378261) (lf 1946378261)) (node (lf 1499191) (lf 116559507521576) (lf 1499191) (lf 1499191)) (lf 58829979623499) (lf 123710025212065))) (node (node (node (lf 319495) (lf 7047028777) (lf 319495) (lf 319495)) (node (lf 88255274378863047984037892) (lf 3178801) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738221977645) (lf 123159664394326) (lf 35738221977645) (lf 35738221977645)) (lf 8855446076609772716176)) (node (node (lf 1543675923) (lf 139104127590605) (lf 1543675923) (lf 1543675923)) (node (lf 8560118009301034123428) (lf 14228168788) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 2398355985748246003744) (lf 48933972287513)) (node (node (lf 7896026205551422750854) (lf 1085498367650955440) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 26941189365801) (lf 12215001142) (lf 26941189365801) (lf 26941189365801)) (lf 56630687948871) (lf 123709890928797)) (node (node (lf 12684861589) (lf 8523751489) (lf 12684861589) (lf 12684861589)) (node (lf 101167352037526) (lf 119858847760436) (lf 101167352037526) (lf 101167352037526)) (lf 1053962173398221003) (lf 6778806339))) (node (node (node (lf 368657) (lf 1925227) (lf 368657) (lf 368657)) (node (lf 1368103) (lf 3342663) (lf 1368103) (lf 1368103)) (node (lf 139101174472885) (lf 128657893703776) (lf 139101174472885) (lf 139101174472885)) (lf 51132995510293)) (node (node (lf 46731190542357) (lf 69826438324327) (lf 46731190542357) (lf 46731190542357)) (node (lf 129204361715875) (lf 16912523388) (lf 129204361715875) (lf 129204361715875)) (lf 869298094524989600) (lf 1008925627905638552)) (node (node (lf 119309428007063) (lf 7852564565) (lf 119309428007063) (lf 119309428007063)) (node (lf 7084346957107568115856) (lf 15302008932) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 8486430125394151096454) (lf 53332690001999)) (node (node (lf 12819112095) (lf 3260675) (lf 12819112095) (lf 12819112095)) (node (lf 4362543157) (lf 126456051843126) (lf 4362543157) (lf 4362543157)) (lf 15906480331) (lf 4280131069392286416932))) (node (node (node (lf 1679517) (lf 1941613) (lf 1679517) (lf 1679517)) (node (lf 100617059377319) (lf 3342701) (lf 100617059377319) (lf 100617059377319)) (node (lf 34638576148527) (lf 138554572243056) (lf 34638576148527) (lf 34638576148527)) (lf 1761367)) (node (node (lf 6641530511650192507012) (lf 132507192058031) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12684992683) (lf 12483354682) (lf 12684992683) (lf 12684992683)) (lf 46734412128323) (lf 14832853147)) (node (node (lf 50031738707987) (lf 1925339) (lf 50031738707987) (lf 50031738707987)) (node (lf 33538661720085) (lf 109961363914776) (lf 33538661720085) (lf 33538661720085)) (lf 128107132035271) (lf 123710025162911)) (node (node (lf 106113677910169) (lf 3260687) (lf 106113677910169) (lf 106113677910169)) (node (lf 101716973658265) (lf 139650460008506) (lf 101716973658265) (lf 101716973658265)) (lf 4058707078566841499718) (lf 495453140528414758))))) (node (node (node (node (node (lf 548869) (lf 131407277777095) (lf 548869) (lf 548869)) (node (lf 123708011454621) (lf 3227925) (lf 123708011454621) (lf 123708011454621)) (node (lf 864792845361676440) (lf 123158187999296) (lf 864792845361676440) (lf 864792845361676440)) (lf 13893198023)) (node (node (lf 647185) (lf 68726792478821) (lf 647185) (lf 647185)) (node (lf 127005875298467) (lf 3342703) (lf 127005875298467) (lf 127005875298467)) (lf 69823216672815) (lf 423386749323591702)) (node (node (lf 17044108140563) (lf 131407411994799) (lf 17044108140563) (lf 17044108140563)) (node (lf 12684992677) (lf 14227767303) (lf 12684992677) (lf 12684992677)) (lf 55531042054213) (lf 53332555817037)) (node (node (lf 120407194837147) (lf 8389566573) (lf 120407194837147) (lf 120407194837147)) (node (lf 4279914870218672078868) (lf 125354526933016) (lf 4279914870218672078868) (lf 4279914870218672078868)) (lf 128107132035269) (lf 140202699579599))) (node (node (node (lf 73733) (lf 62129454243881) (lf 73733) (lf 73733)) (node (lf 11476983971) (lf 3227941) (lf 11476983971) (lf 11476983971)) (node (lf 855787295844155546) (lf 139651399532616) (lf 855787295844155546) (lf 855787295844155546)) (lf 123709085573321)) (node (node (lf 927837191354318982) (lf 132507057873069) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 97318121824421) (lf 12080021509) (lf 97318121824421) (lf 97318121824421)) (lf 140200551833775) (lf 5973401685)) (node (node (lf 100615985504407) (lf 132507192074449) (lf 100615985504407) (lf 100615985504407)) (node (lf 11879702695) (lf 16912449543) (lf 11879702695) (lf 11879702695)) (lf 8412634141899923931268) (lf 123709890978005)) (node (node (lf 6241394717) (lf 17114587327) (lf 6241394717) (lf 6241394717)) (node (lf 279253966913945622) (lf 126455112319016) (lf 279253966913945622) (lf 279253966913945622)) (lf 12175328513094859710530) (lf 123709890961569))) (node (node (node (lf 1630343) (lf 132506789404841) (lf 1630343) (lf 1630343)) (node (lf 99517413499043) (lf 3178813) (lf 99517413499043) (lf 99517413499043)) (node (lf 95509714830349899919622172) (lf 138552827412566) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 6107619411)) (node (node (lf 5570224147) (lf 9298240007368015970476) (lf 5570224147) (lf 5570224147)) (node (lf 1400875) (lf 15033171973) (lf 1400875) (lf 1400875)) (lf 106115691389089) (lf 123709622509781)) (node (node (lf 48932092846103) (lf 811091) (lf 48932092846103) (lf 48932092846103)) (node (lf 91880723694654925561987088) (lf 13422362641) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 113812943986883) (lf 9298167940976811344076)) (node (node (lf 2214846487) (lf 8389533761) (lf 2214846487) (lf 2214846487)) (node (lf 31339772813353) (lf 131953475846196) (lf 31339772813353) (lf 31339772813353)) (lf 6241755211) (lf 7181459523))) (node (node (node (lf 368669) (lf 61030076801099) (lf 368669) (lf 368669)) (node (lf 56628003282983) (lf 3178833) (lf 56628003282983) (lf 56628003282983)) (node (lf 7084401006900703232156) (lf 128658162139236) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 4280059004650550493204)) (node (node (lf 83418980840616371454885892) (lf 69826438291535) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1417261) (lf 1105937) (lf 1417261) (lf 1417261)) (lf 6644342851) (lf 51133398278219)) (node (node (lf 101715631349897) (lf 958521) (lf 101715631349897) (lf 101715631349897)) (node (lf 3557187619) (lf 16107044881) (lf 3557187619) (lf 3557187619)) (lf 40136939708425) (lf 69825364451407)) (node (node (lf 12819095703) (lf 3178761) (lf 12819095703) (lf 12819095703)) (node (lf 4362543145) (lf 105565599039546) (lf 4362543145) (lf 4362543145)) (lf 15906480325) (lf 130307497435301)))) (node (node (node (node (lf 9518817198302440767492) (lf 130857454854342) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8265006124671624773776) (lf 3227927) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 33539064422427) (lf 131954281152576) (lf 33539064422427) (lf 33539064422427)) (lf 16040714439)) (node (node (lf 647199) (lf 68726792478765) (lf 647199) (lf 647199)) (node (lf 8486322024707362447494) (lf 57349) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 106115691405487) (lf 122610110881991)) (node (node (lf 47830836387863) (lf 140203773452463) (lf 47830836387863) (lf 47830836387863)) (node (lf 1433647) (lf 14630469639) (lf 1433647) (lf 1433647)) (lf 97926681115943859833552900) (lf 68725718605909)) (node (node (lf 120407194820755) (lf 563013732344234044) (lf 120407194820755) (lf 120407194820755)) (node (lf 101716973625493) (lf 138548666662936) (lf 101716973625493) (lf 101716973625493)) (lf 8560262142083443769540) (lf 9371954918370892693662))) (node (node (node (lf 1122437) (lf 7584161893) (lf 1122437) (lf 1122437)) (node (lf 55528088969251) (lf 3227943) (lf 55528088969251) (lf 55528088969251)) (node (lf 35738222026781) (lf 125358553464916) (lf 35738222026781) (lf 35738222026781)) (lf 132505178579145)) (node (node (lf 401425) (lf 139104127639757) (lf 401425) (lf 401425)) (node (lf 101716705222823) (lf 12482723845) (lf 101716705222823) (lf 101716705222823)) (lf 9371806279240076607646) (lf 5973401673)) (node (node (lf 118208171532435) (lf 132507057856689) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819226795) (lf 10200743953) (lf 12819226795) (lf 12819226795)) (lf 1630279) (lf 121510733455565)) (node (node (lf 10805813403) (lf 8523849841) (lf 10805813403) (lf 10805813403)) (node (lf 105015777091751) (lf 139649252048936) (lf 105015777091751) (lf 105015777091751)) (lf 120410416455883) (lf 8302034753247350751392))) (node (node (node (lf 79791760533807327459983364) (lf 128108474212521) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 125905692598437) (lf 3350935) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115557187741) (lf 126458467762266) (lf 106115557187741) (lf 106115557187741)) (lf 6107586579)) (node (node (lf 10403111059) (lf 62129856929895) (lf 10403111059) (lf 10403111059)) (node (lf 58827831861283) (lf 15435874309) (lf 58827831861283) (lf 58827831861283)) (lf 106115557105825) (lf 123709622509721)) (node (node (lf 3246879176145877762056) (lf 1024117) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 106114751783081) (lf 14362001425) (lf 106114751783081) (lf 106114751783081)) (lf 127007486189767) (lf 9298154428528259072156)) (node (node (lf 6375596059) (lf 794689) (lf 6375596059) (lf 6375596059)) (node (lf 35737953558553) (lf 105565330604086) (lf 35737953558553) (lf 35737953558553)) (lf 7315529805) (lf 59930162520101))) (node (node (node (lf 1286289) (lf 495455339820105770) (lf 1286289) (lf 1286289)) (node (lf 88858040197222780681601030) (lf 3342675) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 9298010295745849426076) (lf 128658296356966) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 121510330671253)) (node (node (lf 99516339626131) (lf 110621361578709332299202606) (lf 99516339626131) (lf 99516339626131)) (node (lf 7315267629) (lf 11274616839) (lf 7315267629) (lf 7315267629)) (lf 13356277955) (lf 52232909840411)) (node (node (lf 7969822190145161576596) (lf 2089213) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3691405331) (lf 17046683665) (lf 3691405331) (lf 3691405331)) (lf 3837319124235667931144) (lf 105785658228184424664121374)) (node (node (lf 1318945) (lf 3244301) (lf 1318945) (lf 1318945)) (node (lf 101717107974313) (lf 119859250413626) (lf 101717107974313) (lf 101717107974313)) (lf 5436465223) (lf 127558718357668)))) (node (node (node (node (lf 1204359) (lf 1071984270166769830) (lf 1204359) (lf 1204359)) (node (lf 2885984291) (lf 3244315) (lf 2885984291) (lf 2885984291)) (node (lf 32439015923739) (lf 117661166649416) (lf 32439015923739) (lf 32439015923739)) (lf 53331750412361)) (node (node (lf 1433745) (lf 68727060930637) (lf 1433745) (lf 1433745)) (node (lf 22542605918217) (lf 139269) (lf 22542605918217) (lf 22542605918217)) (lf 106115691372703) (lf 122060287959238)) (node (node (lf 47832446984211) (lf 9372026984762365821102) (lf 47832446984211) (lf 47832446984211)) (node (lf 3154468903) (lf 15301640199) (lf 3154468903) (lf 3154468903)) (lf 117111747289283) (lf 53332555767885)) (node (node (lf 981886983818403986) (lf 139104060407996) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 101167217803412) (lf 102265856147496) (lf 101167217803412) (lf 101167217803412)) (lf 8560262142083443769480) (lf 3579091739248066953248))) (node (node (node (lf 1105927) (lf 57731139051561) (lf 1105927) (lf 1105927)) (node (lf 55528894308389) (lf 3195179) (lf 55528894308389) (lf 55528894308389)) (node (lf 68723570860085) (lf 138552693194836) (lf 68723570860085) (lf 68723570860085)) (lf 8855378520966094717072)) (node (node (lf 1450129) (lf 132507057823917) (lf 1450129) (lf 1450129)) (node (lf 128104984289445) (lf 13422362629) (lf 128104984289445) (lf 128104984289445)) (lf 35738221944865) (lf 6510288981)) (node (node (lf 7895918115861830975622) (lf 1085498367919587504) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16040583343) (lf 12080021521) (lf 16040583343) (lf 16040583343)) (lf 56630151028807) (lf 139103053766813)) (node (node (lf 10805813397) (lf 1040481) (lf 10805813397) (lf 10805813397)) (node (lf 855785096552431766) (lf 109963242962996) (lf 855785096552431766) (lf 855785096552431766)) (lf 129206509461699) (lf 1013430876934635680))) (node (node (node (lf 7379382255801213173892) (lf 1049465172316979368) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8412490009117514285188) (lf 3162439) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 139100906021045) (lf 139652607492186) (lf 139100906021045) (lf 139100906021045)) (lf 51132995625029)) (node (node (lf 46730922074131) (lf 69826572574823) (lf 46730922074131) (lf 46730922074131)) (node (lf 129204361732267) (lf 16107044869) (lf 129204361732267) (lf 129204361732267)) (lf 869299194305118368) (lf 119311307448473)) (node (node (lf 119307280507029) (lf 8389566565) (lf 119307280507029) (lf 119307280507029)) (node (lf 132503030833321) (lf 15033171985) (lf 132503030833321) (lf 132503030833321)) (lf 127008023044291) (lf 53332690034767)) (node (node (lf 3468267126628559306774) (lf 3219847) (lf 3468267126628559306774) (lf 3468267126628559306774)) (node (lf 3825655833) (lf 119858981978166) (lf 3825655833) (lf 3825655833)) (lf 14027432139) (lf 4280131071041755430948))) (node (node (node (lf 1417349) (lf 16040960235) (lf 1417349) (lf 1417349)) (node (lf 96218610196643) (lf 3342687) (lf 96218610196643) (lf 96218610196643)) (node (lf 35738356244511) (lf 131957099724906) (lf 35738356244511) (lf 35738356244511)) (lf 118761551593620)) (node (node (lf 117108525703317) (lf 132507192090799) (lf 117108525703317) (lf 117108525703317)) (node (lf 3984766962290204688420) (lf 12214255623) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 1613893) (lf 414381199000682522)) (node (node (lf 1269787) (lf 2089195) (lf 1269787) (lf 1269787)) (node (lf 33538661834789) (lf 100065759117336) (lf 33538661834789) (lf 33538661834789)) (lf 119310502125765) (lf 123710025195679)) (node (node (lf 87046201075363972919820304) (lf 3162383) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 101717107875993) (lf 128655343566906) (lf 101717107875993) (lf 101717107875993)) (lf 6375989319) (lf 56631493189671)))) (node (node (node (node (lf 1597587) (lf 7047274597) (lf 1597587) (lf 1597587)) (node (lf 3422871587) (lf 3244321) (lf 3422871587) (lf 3422871587)) (node (lf 270248416591036442) (lf 126457259802696) (lf 270248416591036442) (lf 270248416591036442)) (lf 62128917192777)) (node (node (lf 1695879) (lf 110016824881924623630434348) (lf 1695879) (lf 1695879)) (node (lf 3837138962656239321096) (lf 10200743941) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 105015911309487) (lf 122060220711062)) (node (node (lf 84023517546408279781031942) (lf 4169459615997977296944) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7449468967) (lf 15704342535) (lf 7449468967) (lf 7449468967)) (lf 125907840344261) (lf 68725718556701)) (node (node (lf 4093878299) (lf 8523604031) (lf 4093878299) (lf 4093878299)) (node (lf 34638307680279) (lf 117659019165736) (lf 34638307680279) (lf 34638307680279)) (lf 50033081278531) (lf 123710025179345))) (node (node (node (lf 581639) (lf 132506789404901) (lf 581639) (lf 581639)) (node (lf 88255274414894044026257412) (lf 3211569) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 68723839311925) (lf 125358687682646) (lf 68723839311925) (lf 68723839311925)) (lf 5839167571)) (node (node (lf 1812111379) (lf 139104127590573) (lf 1812111379) (lf 1812111379)) (node (lf 8560081976655523119240) (lf 14362001413) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691421881) (lf 5973385241)) (node (node (lf 1253401) (lf 1085497268139327664) (lf 1253401) (lf 1253401)) (node (lf 35737416622121) (lf 12482723857) (lf 35737416622121) (lf 35737416622121)) (lf 98530627489893313900199942) (lf 139103322218701)) (node (node (lf 14832345237) (lf 1024113) (lf 14832345237) (lf 14832345237)) (node (lf 855785096552431766) (lf 123157382692916) (lf 855785096552431766) (lf 855785096552431766)) (lf 1053962173263995074) (lf 6778806307))) (node (node (node (lf 630801) (lf 61030211084363) (lf 630801) (lf 630801)) (node (lf 25841275035683) (lf 3162443) (lf 25841275035683) (lf 25841275035683)) (node (lf 139101174472877) (lf 131956428636256) (lf 139101174472877) (lf 139101174472877)) (lf 4280059004650550607940)) (node (node (lf 46732801155093) (lf 61030076833871) (lf 46732801155093) (lf 46732801155093)) (node (lf 837765199746654370) (lf 17046683653) (lf 837765199746654370) (lf 837765199746654370)) (lf 1597507) (lf 977398781112287384)) (node (node (lf 88520954912905) (lf 7852564533) (lf 88520954912905) (lf 88520954912905)) (node (lf 8855234388183685070992) (lf 15435874321) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 8486466154191170060422) (lf 69825498701911)) (node (node (lf 14966595743) (lf 3285391) (lf 14966595743) (lf 14966595743)) (node (lf 31339638497305) (lf 128655075131446) (lf 31339638497305) (lf 31339638497305)) (lf 14027432133) (lf 4280131071041755185188))) (node (node (node (lf 1679533) (lf 62129722712165) (lf 1679533) (lf 1679533)) (node (lf 127005338443943) (lf 3162479) (lf 127005338443943) (lf 127005338443943)) (node (lf 34638576148511) (lf 139654083887216) (lf 34638576148511) (lf 34638576148511)) (lf 52232641470535)) (node (node (lf 7822122132367603810436) (lf 140203907735759) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 15906218155) (lf 12885426183) (lf 15906218155) (lf 15906218155)) (lf 55530505150531) (lf 14967070875)) (node (node (lf 10404224882845128286226) (lf 1925307) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 2213861519564692815892) (lf 116558433779736) (lf 2213861519564692815892) (lf 2213861519564692815892)) (lf 114912455614601) (lf 140202833862863)) (node (node (lf 123705863954585) (lf 3293455) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115288604825) (lf 109964048269376) (lf 106115288604825) (lf 106115288604825)) (lf 14027448523) (lf 4058752127208773959718))))) (node (node (node (node (node (lf 286739) (lf 131407277777063) (lf 286739) (lf 286739)) (node (lf 123708011454617) (lf 3277077) (lf 123708011454617) (lf 123708011454617)) (node (lf 1531963) (lf 125357211287616) (lf 1531963) (lf 1531963)) (lf 14966972619)) (node (node (lf 385031) (lf 59930565189709) (lf 385031) (lf 385031)) (node (lf 127005875364007) (lf 3252619) (lf 127005875364007) (lf 127005875364007)) (lf 69823216672799) (lf 396364601467912214)) (node (node (lf 30238247673875) (lf 140203773485263) (lf 30238247673875) (lf 30238247673875)) (node (lf 15906218149) (lf 14228185172) (lf 15906218149) (lf 15906218149)) (lf 55531042086981) (lf 68725987057755)) (node (node (lf 102814874558611) (lf 8389501021) (lf 102814874558611) (lf 102814874558611)) (node (lf 4279914871868140847124) (lf 126454038577176) (lf 4279914871868140847124) (lf 4279914871868140847124)) (lf 128107668906181) (lf 140202699579551))) (node (node (node (lf 172037) (lf 7047274569) (lf 172037) (lf 172037)) (node (lf 93469629776035) (lf 3309861) (lf 93469629776035) (lf 93469629776035)) (node (lf 1548349) (lf 117661971955796) (lf 1548349) (lf 1548349)) (lf 132505178595529)) (node (node (lf 1187857) (lf 139104127639781) (lf 1187857) (lf 1187857)) (node (lf 101716168335525) (lf 12080685108) (lf 101716168335525) (lf 101716168335525)) (lf 140200551833759) (lf 48934106603545)) (node (node (lf 118208171548823) (lf 132507192074417) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819243183) (lf 16912539772) (lf 12819243183) (lf 12819243183)) (lf 8412670170696942895236) (lf 123709890977997)) (node (node (lf 4093878293) (lf 140203773386943) (lf 4093878293) (lf 4093878293)) (node (lf 252231819058266134) (lf 128654135607336) (lf 252231819058266134) (lf 252231819058266134)) (lf 12175328519692063703115) (lf 123709890896033))) (node (node (node (lf 1122313) (lf 128108608430249) (lf 1122313) (lf 1122313)) (node (lf 125905692565667) (lf 3195197) (lf 125905692565667) (lf 125905692565667)) (node (lf 95509714830349899516968988) (lf 139652339056726) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 5839151171)) (node (node (lf 3025491222364862709779) (lf 9298226494919463764140) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 58827026571307) (lf 15033475168) (lf 58827026571307) (lf 58827026571307)) (lf 106115691323553) (lf 119311441764553)) (node (node (lf 3246879176145877778452) (lf 811059) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 91882494649641645491191824) (lf 13422960712) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 118210990497987) (lf 8265136760400524181660)) (node (node (lf 4228128799) (lf 8389402689) (lf 4228128799) (lf 4228128799)) (node (lf 31339772813337) (lf 138550545711156) (lf 31339772813337) (lf 31339772813337)) (lf 7315497035) (lf 7181459491))) (node (node (node (lf 630813) (lf 61030076801067) (lf 630813) (lf 630813)) (node (lf 56628540153895) (lf 3211601) (lf 56628540153895) (lf 56628540153895)) (node (lf 9298023808194401697964) (lf 131956697071716) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 121510599237829)) (node (node (lf 86321931657363) (lf 69826438291503) (lf 86321931657363) (lf 86321931657363)) (node (lf 3020251173) (lf 1187975) (lf 3020251173) (lf 3020251173)) (lf 5033746499) (lf 51133398278171)) (node (node (lf 119309428072601) (lf 860249) (lf 119309428072601) (lf 119309428072601)) (node (lf 3557187603) (lf 16107315312) (lf 3557187603) (lf 3557187603)) (lf 3837319128084159971396) (lf 69825364451359)) (node (node (lf 14966579351) (lf 3211529) (lf 14966579351) (lf 14966579351)) (node (lf 4362543129) (lf 109963645616186) (lf 4362543129) (lf 4362543129)) (lf 15906611405) (lf 129757943210180)))) (node (node (node (node (lf 1204357) (lf 130857454854310) (lf 1204357) (lf 1204357)) (node (lf 8265006124671624741008) (lf 3277079) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 34638576115755) (lf 138551351017536) (lf 34638576115755) (lf 34638576115755)) (lf 16040845519)) (node (node (lf 647215) (lf 68727060930661) (lf 647215) (lf 647215)) (node (lf 8486322024707295297670) (lf 1105925) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106115691405471) (lf 122610110881943)) (node (node (lf 47832447000599) (lf 9372026984762366017742) (lf 47832447000599) (lf 47832447000599)) (node (lf 3288719399) (lf 14630838362) (lf 3288719399) (lf 3288719399)) (lf 112713432342723) (lf 51133398294557)) (node (node (lf 837756402579759250) (lf 16980484317) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103915996881045) (lf 139648178307096) (lf 103915996881045) (lf 103915996881045)) (lf 7969930299079227113608) (lf 9371950412022486253726))) (node (node (node (lf 1220741) (lf 62129454227497) (lf 1220741) (lf 1220741)) (node (lf 55528894275619) (lf 3260711) (lf 55528894275619) (lf 55528894275619)) (node (lf 68723839311931) (lf 126458065109076) (lf 68723839311931) (lf 68723839311931)) (lf 132506252353741)) (node (node (lf 663569) (lf 139104127639725) (lf 663569) (lf 663569)) (node (lf 128104984289447) (lf 12483338298) (lf 128104984289447) (lf 128104984289447)) (lf 1581121) (lf 48934106505241)) (node (node (lf 118209782145171) (lf 132507057660081) (lf 118209782145171) (lf 118209782145171)) (node (lf 16040452267) (lf 10201735192) (lf 16040452267) (lf 16040452267)) (lf 47833655337027) (lf 139103053766869)) (node (node (lf 10537361557) (lf 8523849825) (lf 10537361557) (lf 10537361557)) (node (lf 105015777091735) (lf 100067638165556) (lf 105015777091735) (lf 105015777091735)) (lf 120410282221763) (lf 1013431976714764448))) (node (node (node (lf 79791760605864921497911300) (lf 132506789159081) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 125906229469349) (lf 3227973) (lf 125906229469349) (lf 125906229469349)) (node (lf 139101174472891) (lf 128657491050586) (lf 139101174472891) (lf 139101174472891)) (lf 102157552558725185994768402)) (node (node (lf 84672462880915) (lf 69826572574827) (lf 84672462880915) (lf 84672462880915)) (node (lf 10994520702001000833058) (lf 15436128358) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115288670369) (lf 119311441666201)) (node (node (lf 88520954929301) (lf 958565) (lf 88520954929301) (lf 88520954929301)) (node (lf 132503030849705) (lf 14362484822) (lf 132503030849705) (lf 132503030849705)) (lf 127008023060679) (lf 9298167940976408625308)) (node (node (lf 4228112407) (lf 3162371) (lf 4228112407) (lf 4228112407)) (node (lf 4362543159) (lf 109963377180726) (lf 4362543159) (lf 4362543159)) (lf 6241755205) (lf 55531981545509))) (node (node (node (lf 1417361) (lf 495455339819909162) (lf 1417361) (lf 1417361)) (node (lf 88859811084653856798556166) (lf 3277149) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1564735) (lf 131956831289446) (lf 1564735) (lf 1564735)) (lf 120960776315076)) (node (node (lf 117108525670547) (lf 132507192090855) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094009381) (lf 11275395112) (lf 4094009381) (lf 4094009381)) (lf 13624713411) (lf 423388948615282762)) (node (node (lf 7969822186296669536392) (lf 2072811) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3959840803) (lf 17046839422) (lf 3959840803) (lf 3959840803)) (lf 3837319128084159971336) (lf 123710025195735)) (node (node (lf 35736342749209) (lf 3260685) (lf 35736342749209) (lf 35736342749209)) (node (lf 101717107974297) (lf 123157785346106) (lf 101717107974297) (lf 101717107974297)) (lf 6376005711) (lf 129757741613220)))) (node (node (node (node (lf 1335431) (lf 130857387475110) (lf 1335431) (lf 1335431)) (node (lf 3422855203) (lf 3277083) (lf 3422855203) (lf 3422855203)) (node (lf 279256166205636650) (lf 119860189937736) (lf 279256166205636650) (lf 279256166205636650)) (lf 62127843434569)) (node (node (lf 1695889) (lf 68726792429645) (lf 1695889) (lf 1695889)) (node (lf 57727649128487) (lf 1187845) (lf 57727649128487) (lf 57727649128487)) (lf 140200686117047) (lf 122060287959190)) (node (node (lf 47832447049751) (lf 9372022478413690945710) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228243499) (lf 15301927012) (lf 4228243499) (lf 4228243499)) (lf 125907840311491) (lf 68725987057749)) (node (node (lf 981886983952621714) (lf 2089087) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 103366241058964) (lf 105564391079976) (lf 103366241058964) (lf 103366241058964)) (lf 8560262142083443753096) (lf 123710025212121))) (node (node (node (lf 73735) (lf 7584161865) (lf 73735) (lf 73735)) (node (lf 55528894341157) (lf 3260715) (lf 55528894341157) (lf 55528894341157)) (node (lf 68723570860077) (lf 139652204838996) (lf 68723570860077) (lf 68723570860077)) (lf 8855446076609906966672)) (node (node (lf 1712273) (lf 139104396091597) (lf 1712273) (lf 1712273)) (node (lf 128104447385737) (lf 13422862408) (lf 128104447385737) (lf 128104447385737)) (lf 4362575905) (lf 53332287332377)) (node (node (lf 7896026202252887867526) (lf 8892402629997261095088) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8781505959783715651750) (lf 12080783412) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 56630687899719) (lf 123709890928845)) (node (node (lf 12684894365) (lf 1040449) (lf 12684894365) (lf 12684894365)) (node (lf 104465954168998) (lf 116560312827956) (lf 104465954168998) (lf 104465954168998)) (lf 981897982156300482) (lf 6913040483))) (node (node (node (lf 7379454313395251101828) (lf 1080992019110232232) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8412526040113556504708) (lf 3227975) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115557138605) (lf 125359358771296) (lf 106115557138605) (lf 106115557138605)) (lf 51132995624981)) (node (node (lf 46732801122323) (lf 62129856897103) (lf 46732801122323) (lf 46732801122323)) (node (lf 102815948431523) (lf 16107217008) (lf 102815948431523) (lf 102815948431523)) (lf 869299194305052832) (lf 123709622395033)) (node (node (lf 119307817394327) (lf 8389566549) (lf 119307817394327) (lf 119307817394327)) (node (lf 132504104607917) (lf 15033573472) (lf 132504104607917) (lf 132504104607917)) (lf 127008023109831) (lf 69825498701915)) (node (node (lf 10805829787) (lf 3227907) (lf 10805829787) (lf 10805829787)) (node (lf 35737953542185) (lf 123157516910646) (lf 35737953542185) (lf 35737953542185)) (lf 13758980293) (lf 3984965149814424109092))) (node (node (node (lf 1679493) (lf 15906726059) (lf 1679493) (lf 1679493)) (node (lf 100616656707747) (lf 3178861) (lf 100616656707747) (lf 100616656707747)) (node (lf 69823350956091) (lf 138554169589866) (lf 69823350956091) (lf 69823350956091)) (lf 120960574849172)) (node (node (lf 117110136316053) (lf 140203907735783) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879686315) (lf 12214919222) (lf 11879686315) (lf 11879686315)) (lf 46734143692867) (lf 423388398255423514)) (node (node (lf 50031738724379) (lf 2089179) (lf 50031738724379) (lf 50031738724379)) (node (lf 33538661834773) (lf 102264782405656) (lf 33538661834773) (lf 33538661834773)) (lf 128106595147973) (lf 123710025162959)) (node (node (lf 106113677910173) (lf 3211535) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115288703145) (lf 131953878499386) (lf 106115288703145) (lf 106115288703145)) (lf 7449731143) (lf 61029808136231)))) (node (node (node (node (lf 1597603) (lf 57731273498697) (lf 1597603) (lf 1597603)) (node (lf 3615787041520735256611) (lf 3277089) (lf 3615787041520735256611) (lf 3615787041520735256611)) (node (lf 279255615845777434) (lf 128656283091016) (lf 279255615845777434) (lf 279255615845777434)) (lf 101553901350691461298487312)) (node (node (lf 1433759) (lf 132507057873125) (lf 1433759) (lf 1433759)) (node (lf 3837174991453258285064) (lf 10201636888) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 105015911309471) (lf 1777753)) (node (node (lf 87421443301523) (lf 132507192107241) (lf 87421443301523) (lf 87421443301523)) (node (lf 7449600047) (lf 15704580202) (lf 7449600047) (lf 7449600047)) (lf 125908377215173) (lf 105180088500219139439820828)) (node (node (lf 6241361947) (lf 69826371108926) (lf 6241361947) (lf 6241361947)) (node (lf 30239992635415) (lf 119858042454056) (lf 30239992635415) (lf 30239992635415)) (lf 58829979639883) (lf 123710025179297))) (node (node (node (lf 1122439) (lf 128108608659657) (lf 1122439) (lf 1122439)) (node (lf 95119098552483) (lf 3244337) (lf 95119098552483) (lf 95119098552483)) (node (lf 68723570810925) (lf 126458199326806) (lf 68723570810925) (lf 68723570810925)) (lf 6107603027)) (node (node (lf 3422724115) (lf 9298240007368016167116) (lf 3422724115) (lf 3422724115)) (node (lf 8560118005452542083208) (lf 14362386518) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691421873) (lf 6510288969)) (node (node (lf 13745439023113) (lf 958563) (lf 13745439023113) (lf 13745439023113)) (node (lf 62125695688745) (lf 12483436602) (lf 62125695688745) (lf 62125695688745)) (lf 98531217785703672605851654) (lf 139103322218653)) (node (node (lf 14832607389) (lf 1024097) (lf 14832607389) (lf 14832607389)) (node (lf 104465886920854) (lf 125356405981236) (lf 104465886920854) (lf 104465886920854)) (lf 1053962173398212802) (lf 7181492323))) (node (node (node (lf 237573) (lf 59930565173323) (lf 237573) (lf 237573)) (node (lf 30239321546787) (lf 3244363) (lf 30239321546787) (lf 30239321546787)) (node (lf 139101174472861) (lf 138553498501216) (lf 139101174472861) (lf 139101174472861)) (lf 3394597273064513765396)) (node (node (lf 46732801187861) (lf 61030076833839) (lf 46732801187861) (lf 46732801187861)) (node (lf 1053937981860438178) (lf 17046741118) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 4765294659) (lf 1008925627905540248)) (node (node (lf 101715631349909) (lf 7852433461) (lf 101715631349909) (lf 101715631349909)) (node (lf 8855301943827497320592) (lf 15436226662) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 8486466157489772093574) (lf 52232909938767)) (node (node (lf 10671579287) (lf 3293443) (lf 10671579287) (lf 10671579287)) (node (lf 3825639465) (lf 131953610063926) (lf 3825639465) (lf 3825639465)) (lf 14832771277) (lf 130307766132933))) (node (node (node (lf 918828892453732484) (lf 68727060930667) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 127005875314855) (lf 3211631) (lf 127005875314855) (lf 127005875314855)) (node (lf 69823216705591) (lf 139654889193596) (lf 69823216705591) (lf 69823216705591)) (lf 52232641470487)) (node (node (lf 7822230220957683957892) (lf 140203907735727) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879686309) (lf 12886007872) (lf 11879686309) (lf 11879686309)) (lf 55531042021443) (lf 999920078253801626)) (node (node (lf 10404368998033204142098) (lf 1794235) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4279914871868140961828) (lf 117657945423896) (lf 4279914871868140961828) (lf 4279914871868140961828)) (lf 128107668906183) (lf 140202833862815)) (node (node (lf 123708011454623) (lf 3326223) (lf 123708011454623) (lf 123708011454623)) (node (lf 864792845495992488) (lf 116561118134336) (lf 864792845495992488) (lf 864792845495992488)) (lf 14027448519) (lf 468430992672604198))))))
set_option maxRecDepth 524288 in
private def p2438095 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x12e654b8a8f0046253c4a8895309722b2455c8aa519f201522a0c02b004a150455a856d0bf714b440944b9929e254c5648aa5049e0fdc15f44479542096c030805f152a00a40138a8d070e1034566826b012227d44e88a19148a07d425c8417070626fc22344b980c2017c4a9894d088e105a206c02b004e00944208541108a2b2455a8ad5129e34b44a286630ada15c455c852d0c3a17ec34c438793762b3425c8d06800b2ac455e8aa104b62a5c547806100be2a54011800500062a3418a840d19fa2a941fb8387012227d44fb89f913a227544ec8a19146a28b452b81f505a209bc3df8d2d1592093c68982bb057e0d6402a8ad50ac6233429e87f89a5b00ac0148d2b929e1f62689c84b13922b5267cc24f146f147c3f644b9909a33e44a78ac8870f0c54030805f152a000c0008d130972274450c81f5070e2b040bf8a1713ba28dc16887bf11ba1fe429685f50d3a267c3c08adc870f0e1c568896f1a2b26fc56c4d1384b626ec5664d018a6a1fe267cc02b005233ec55a884d159229863db87d88973018402f80030002284451984b902fd26ee2a08d0689730b441c3c8dd0f7e1fe42968535156a342455c895119d109ce0818273070e043c25c48d7933e1d443b089bb13622b0456a8ad90e5216a631487b089732aa440c825b152e2a3c41c882910762b545668ab51026203c2a688f711f6029456e83bf092a26dc558449d950e28b21c3c27304b62af44148d1515990df61be8943070d0a5e24e83be84e705040148025054612e408781430396017c54a800300022a341878297155a05f450989d513ee28ac04882731a2e25fc560449d952e2a3c24f849d01490a5e18784b9021e0a5c0a181cb152a2a342d480911a0227d23adc953129516a60e58d130b5212cc25a8417128e252469045a9861e072c031806100be2a5400280011a2e05fc5088a13142e27444ea89dd143228ec5058a2b14c207d41a38cf911ae16a43ad4d13861e344a694c8f71029347e24b83be897305040e58001151a347c08e8a09141e27444ee8a2f0971349e55a8d238a9e342225cc029004a348c13284b905453496424851f0b2d348e014802500062a34139830f0545347e08181cb0286096c1318267159a2af42a08ab519f6186654a802b004a0014546809113f2276452b85430ad915060158029004e153c6848ab912a2198c4a287d90c310a5e14b8d1f105205042a04d218a761a0c2fc87f89a3f0a5c0e5831504b6050c0a0805f152a000c0008a8d159a346c1398a2b145a28bc4ea89d913ba284c4fc8a0f02fe024408e875f0c8a150440c88131a3b14b43414d1b959a096c0a0810f157a150468ac8191076340e55a8cf78a9e204a2a0c029004a0a8a209ca8714ad0a5e0e5831519ee103420a825b02860504081806100be2a540018001151a0a5c681817f08262aa42a08abd0c8a345468b809113ee275451a82d10f7e252c54a8a8d012227d44e88a6519fa2a944a78951129a2b2455c8ad90776018c54a802b004a0fac55881f306862b1456a861f0e7222c42b88995156a0e2468cc51f0fdd345e322875f0a761a0a682c3eb1a09345618a8d1380062a341398d011451344643d886a8a830c540008a8d0cf604746808a088827017c0e58001062a33dc681817f052e104c0a18103152a00ac0138025000a2a340878267157a2b342a0809113f2276452b85430ada2ad42a78d0915722544687c63f0cc5342636386988a830c5403080030a820b446808a328a83043c13382970672096c0a181ed020612e44e88a550a82341e67d8ab48bf71b1456245418b3e2af45668005151a158c2a785411a0e34242fd4619959220fc40945fb8bf6267c56e86131a162b1430c8ad51086343647b893a9a171b2c3bc87b29a13232c468881510862b52683c7510eaa1a6c3658ac499f700ac0128cfa9a0b116c26d4d03862a2844680c9d1097133fe4b68ad8897328ec50c806100be2a5425c81f513920d1a67ec029004e0df267dc56d0bda15c267cc00300022a3408e82730a761efc46e87f899ef018402f8003000205f41678a17150228da67ac363086a0dfa679c95b0a0a1f62678c7b70fa933be078867299db1484335839708b233ae22b807e99d318fc4a54ce78fda1fa42f288b500fd33963f687e90bca148a66dc60d19b5338e486860d0149338619a88f90149337e33187d901a208a41cb4cdd8f7222144354cdb866a029266cc7b910e5335e08b8115195533565c180dd1779334e068866099a308a43f74ccf81a20e0a666c4ff0fa5332e08783a49993099c1d14cc781ae1982662c00d046e32da399c73300fd330e3678698998327dc65fc06b13aa27aa65ec9cf001932ee06f8cb9801a32de03589cf151227a265ac82d0fa932ce29b87f8915f22bc456807e9963254c1bf4caf8a9e1a52656c505183132ae134826b1953003404889d3151627da653c9d5194b27dc0484ca386d2252a650c3f502e1327e29687fe993b04a434c4c9b84fe204a64cc0f70ce91d6e29d875b0c3217ea64bc24f0fd932565e088231789324e1ed8bcc99232f34647c3e5172532366468c3b0d7e3052646c6ab0d5a3062645cbcf0d5a2f4a644cc87179a0f6c5d74c8787920f3c5d94c85990a318c4118c66990b20744168c6e9907320c61386ab1855320e35a86a5187532064a789511859) (ReplayFast.packedGroup 6 0x1992001c1cb02060504001810f1a5e2ac455481ed14222b1468a849719f134b62d584f29a2b2aa45588ac51a2a34b44a98d51154934b66a88aa51a260d8c4b98aac9a2700a4013838294232ac455481ed00be2a54000879103ea28644e88a1102fa344c24b8add1a5a26ac56c4d2d83da34b44a98ce1154934b60f68029004e34b4670ca97151e124c24a80a50046116c1f584db07220eec17f8221054a09541ae828b116218a441e8ce11265344e5548d1315b2253455880291a7233d45524d1395622aa401480271aa22a944a98d129aa3116c1f584d49a9f0d6426c4d4d955a128456e4d458056009c6a24d4b909a1fa26a4c8231a8f1efc3fd4d358a4201fa697cd2f1a69351631e86629a5f25b44e08ad88287145433740038006050c237810312a2254c4a68ab9154a2b646978ab112da2b744b98aad08fe34e45544d3f917a01fa697cabd020607cc1ce8ac519fa2b72258c22305bd0e760e5805f00022a3423b847902fa04745098a8b1415000e0a1846f157a000c0a081cb0206017c014802700022a3469f8acd09622ac41ce8aa9023a34e45058aa513aa284c0be841107050e7623781ed039605d40818a97151e0e746978aa114ae206441c883b15aa2ad42a7880d11f623e447b80a515ba07ac3bd89b5158912c60018141020612c26a1c5550d3934fe23780030282040c2588ab11a7a2a8469f8aa907e20ee269fc141000634f45508103039612c41ce8d2e9a7b20a452b4d2f8052009c69e8ab107ee34bc698c46f07ee07b426c84d506b2116c56a89c315b134be558846f03da05d454b8a8f00be2a540008a8d158a07d450c89d113ea28440be847f08f62b7404887790bd607ac26c834d014912c62378029004e009425984b106fa0a645528aa11a5e2aa41f683b89a5f11e42388add12f22ab2517c02b004e343a504c77b0d2d09ce014802706c20e0a0a1cabd0006050c0a081cb0206017c54a8001151a28bc554811d1412282c4e889d51432284c0be817f04e62b34697894d15b225b456e89b7136a07d2697cd2f1a622a8269cc3eb077134c652b8819107220ec56a8ab50a9e350c4064d2f8052009c13f84b71a5b2a94689c363070533f63628d1284e72af4014802504e633f4550427384e6340e54b8023129e25444a9894d15922ae45528ad907da093c1c8846108c601fc29088bb0fdd09ce02f8a9504e62ac40fa83f1136a2b74206c497077109ce0f681f3158a09cc411882715aa34c455a427383e62b1413989450c7e2ae43ff86c5081933f6414829e945f28bc550805f152a00041d1894312920da40be8a1113a2286452b8819107220a441d8ad5159a2ad41da854f03ea203447b8cf9936a2b7252bc029004a0a7a51ac7830d3928be01580270746250c4a3894906c20da45528aad09722b341da8ab107ee112467c8a8f00460e441c9824f048203c456480211a5a155441888d79a122ad225cc3b515620fdc2248a57103a34b21dac1f3158a09ce01580270cc62ae43628d2f0d2d09c61ac84da800b2a5c54780050f0a1e1c0524005952e2a3c34e85571016029424d89a8800705040e5810304e60014087800304e10a5e6588aa484e3040c0e58273000a043c5548aa104e2096c0f6805f152a000454684b7077e0eec55283f106c62ac4556817d03e60a5c2508a13158a17ac56e89d513ee024418e88d684e305041398005021e2aa4550825b020609c2001caa91542096c02f800300022a34237831b04da28ac4ea8a1302fa10442048cfd154a0fb41da4271946a12dc552400584e62a8412d81410396040c02f800300022a3455e800509722aa408e8a0b141e12dc4ea89dd154a284c517817d04e20d8c69c44b9800a2af41398141073e12e267cc663157112e640c8aa104b604f469c8acd1a7e2ac425c8cf9159220c46814d43919623dc34e8add0ea2267a67cc8190052009c409854f156a20dc67c8ad49a8322c449e4d3f959a206412d8813101e153c55a883715aa23dc69a4d399032096c09e8029004e208c40e882715aa2b2455a8d39156212e467cc35919f134f61c18aa49a77117403f4d3983da07cc5628d318d9634c2697c7791a6900161398aa104b605040e5810300be000454680051552047450589d5142605f425b8aa5194f0d8c51ac029004e15064a98382896f0fb41dd400584e6050c0a081cb02060e7c1d08004881b14b434c400595422af409e800503e62b14206825b152a2a342a08acd04d628b45648d2f156a34e425b8cfb194d12de012802b0ada14b4135806100be000c0008a13146a05f40bf84b705a21efc6748ab90d8a1a6269cca8f12a2253455c8ad90d8a1ce434b86990eee156c69bc5190cdd12de25b84169a6b26dc56e4d3391621fa2697cabd03e62b1436581ed1a5e2b54698c631136e1ecc3bc8adc9a5f07cc56286cb13662b74689c7790d2d341e28f87390cdd103612d802b004a10345668a2d159221344258ab515aa26cc56e87790ada14b434e4cf987062a941c3c3f7049e0aea002cab1157a2a8412d805f0052009c0008005155a05f450989d513ee0e1c2a084b9159a28b45648383154a111e1fb844913750e1e12d8a95151a0e1c206809104d62b32002cab1157a2a8412d8029004e00142238541159a12e420b8383084e2a941fb8a2d14af26ec5644a2d8f6e34b24ddc24f0721)) (q (ReplayFast.packedGroup 6 0x125c26c4d95816a02cc4e08b43131a26ac213843516de135c2488b3e9b270d8c6c8c0dd0701363e28287d2998704a46614a5d95122972234c4ef0bae14a2233c46900f2119a6c6c22107620e526c5c383070a0f0421384da9acb18bc6b24d8987e2361e13f82c09a77117c69d4d858bc217743f34d8391f60a0c4074d8187e20eda6bfc2050e7e1eba30cc5570c3135f62f3807f0e7e231a6bdc1850dfd35e62f185229aef15546bb880d0d3a23ec47c8131014935de00f8555101a204c47d82889aeb178c2944d7391f624ea6b4c8f716bd35761ee8d57809205326a6c36106c62f2c4bc8be29a8b351460e88351749351640f882117311cd60ec81e509ad1cce39a87329a7b23f4313893a9a630ff410381709a4f1b5c3d94d1b88b60e4a681c54d101933fe364869899f71ddc3d54ce18a3e1b5464c4ca79086203a530c54f0d31295e1278394948f0d6426949dd95721a944ee4a41848228b613a82be93ff09dc1dd49dd92a2351246bc27f0775197e3bb854b0d35186647c880c897309443f444b58a3e19e2259c25b074509ce28f8674828b23bc499405f828a2b32001c1030006043c554805f07d20f841f38aa1154a2ac41e08d68828b2984564405f8006043c5548145020634bc558805f15ba125c69c8aa50052009c012837d029a109c0f683b9077e0fc412d8aa105320ce426b405f956226d44d58ac515b2017c1398aa4876b2a2c523427395b225cc6538aac80bf009c012805f1a7100163df88231965000e0818145157a000c0028aa904e62ac41f08953005600a40138ca707062ab44a48a130916198c1f883bf15722a8412d84b914ad09ce1f089530052009c0128383029a25241da400587c2254c1394003800a2aa40018ab102062a9455e8d39092e2b7454b8a8f092a124c05283eb077612cc1f48aa1136626ac4da8ad515b22b14314835908b61ddc1c8869d0556336c49d44b3800a2aa40018ab102062a9469c849715ba05140138025135626d456c8ac500bf05340f68ce0800700145548abd028a000c0818029004e00941f3805f128625446818ab9154212e4151829f029a12cc25a825b136e10646a683be897320a441d8d2680bf0f9c55e81450206009c01289b715ba05340f681f3097100165528a97004634bc5588005129e25444a68ac915722b6422d805f117a22ec03f874301f219cc33b87e519d9017e54b8023132a1d043a1807f04a21fbc3368396800b040c0a28aa50216000c02f8add19fe0f5455e8027004a05340f68005097312e4562456987ee353a25cccfd15721de40158027004a15a46ae40618c62342a002c025004e0f5455e8d2f1562053409e8d571572001469e80611a622a82002cabd03da2a5c5478023159a12e456a8d23156a186402a8aa107ee0d6442284d9058212640024619907633ec52b82630c3112e632f89ff11ad01860f683d51a7a12e45168aa115aa09c4213844908322ab202fc145154a042c6978ab107aa2af409e8a97151e018402f8a95004e0094011814d03da26cc4d589b515aa2b6456281f508b6287c4ee8a4104e22a840298d3d159a35cc52b8263068e346a6b9c81910762ad436586310a9e1652138c3f704e115a63658141156a1c0434e87b10a5a184c2b44d279a4e2b3232fc02b004a20dc32f49ff80560094296854f13fe2ad26abc02b004e355a516c3d5104628b45648d3d15420fdc12784b91ae22ab420c8427072135c6224839089730f5469e8aa1128e25241b484b9155934f61338d3c93ff20dc2b649e38122278c4ff4d5d99fa357455c4d6f886a10626b6c9490cc535ae276855a9aaf1c5c0a0465f8c3a15c20a2c6b1157a051432f8ab0942322cc03f465f8206284456e86c1158a1b0c55a86bd15721a7c54b8a8f0046342434b860b0ef602944d989ab15aa2b6431883510e721ed433782050a3615dc03f88b9127905160818d568007000c0818145021e2aa4358865e94c300ac0148a609ac3147c3f3465f9ac22ac432f83c107d20f845508aa51ad32a5c54780231a7212dc2498497092a2b7405289b3135626d456a8ad9158a0d6422d8ce10c520e4410282ab049601fc6b3c8b712793596459893c9ab722dc6ad4d63892e34e26b0c027004a0f9c0a64d5f8f6e1fe2546c5370fbb1edc3ff47d78fae24fc3ee4a1389160ee2332c27f101d05160018103157a19940a28a97151e197c1e083e907c20f9c5508aa5156212dc13d8d39092e125456e80a5135626d44d98ad9158a2b5422d87770c520d641c8869d05562766306893a873b153c406429784fe12da0a2c00100be072c54686650736047450589d5142605f450689d913f22af40818a97151e2a54014869f028a1af436086c314222ae45628ab515ba34242a786970c162b343bd80a5061a02444728d5f08de1044204839d07722ac41f582969abf1a7c34b87511422267c56e4d55866202923b2c76511c2267a332cabd155219946aa8ab09abb28bc5608d598ede1a5a6aac0031ab2040c0a286bd0d821b0c55c8ac5156a355434f8a97004626ac4d9896315b22b5413987390c622a943da866f08b6081428d89951ab722e403f4d5987aa197a332c1030cca355e55e89b71aab284456e4d5391b6200a68ac51b0cdd33e61b483a294231af43608ab919fa2b12332caa9079a000c32fc027004a05320a0c65f1282) (ReplayFast.packedGroup 6 0xfac5a189d5029a07cc0f88b570da22d1c4f5800d139e27444f4806b110e27de28187d293d713e4297856c93ab1ff45998235166e0cf46dc816301a2274c0878b3b07d62d0c0248b470da227345ab49d387821a7c05a80b30292051c0248295168e1b445ab81f316860fac59d83a908de135a19ec7fd166608d459b82290722058c6dc894f0ffa2ccc5b18427196e0cf45b5888513190cf64a7869f106608a411a8b370cf6366459783e9045a1ee45718a97014e024c573845b08aa2d0c59f8cdf1ba22d5c3688b4700920e5406880f1029a052409a81c5021e2cec4f5852f0a6600344e983bb13aa096c4fb82a1067a02424f5c04910661a7c2b6856f0b9227aa6e5c10f1ba532de3fe8b33046a2cdc6dc867b0e0232dc6e38dd116ad371e05b80b3012e024c3d8896d1b6325c43c74d9981ee0e5266fc6491a1932de3e480b7016a02cc038806f16d6231c4df89c1135626f45ab8b4316de2d9c3d884d9134e24e24f5c3e9046a2cdc11682330d3e2b8c54b80a708b637445a18b570da22d1c02484f9029a00340f88cb682c736e43fe8b331066253c11a8b37045a08cc1148b630d3e01b454d8b4b0c7a373c6d88b5702c6371c1ca83910a0a03445a386610dae2cbc07e83e9017227ac5b5845b1b9a2d0a0b1cb630ffa2ccc119822d046a2cdc6dc894f10662d2c6e78db10f7218f4114869f15c62a5c053806d15360f044f58b6b02c62cbc6e58d99072e337c07e84ff017200344e789d113d201ac3878de09b97373c6e5866109fe36ca6cccb6304521ff45998233045a08d459b88331b721ee44a78b4b0c7a373c6d883c113d62dac22a8b3f12960dc422d8b430cf6058c36e8b57016e02d404b80951b9a37243e98b6710f6366449c896d1086245a6e6c701045a08cc5718a97016e02cc05384ff001a273c4e889e900d61c3c5a989b70f621dcc5b749eb929e1a7c5ab8b4b1b9e18f43dc8ae3152e029c44287d31b4213fc5a386d7165e36cc330871d00d627a44f589d113aa273c50d800d02121a140a381c9138207d26d8c94f169618f433d82290d3e1e4436d8dcd0cc203441ca83f91b6137363dc863d0d3e2b8c54b80a70e2e1c645b5806b13d227444e781631b8e0e4427f8455001a2cfc686c3711295058e0b183ef072e343459d4db98ffa2ccc11a8b37169e37346dc86cd07f236c45ab4db9969e253c5b187b91b722d2c6ef8b6b110a36845a386cb1bb1377e3fe8b33046a08cc1168b4f1b9a36e45a58b2f1066253c59b8b630f721a7c0368a9b1bbe03441c580fd0172378c5ab86cb168e3684282887b1b961c044ca4de3929e373c5718a97014e378c27f800d139e27444f4806b0e32198431f8de09bc7372c3818de192e22d4a6efc7fd166608a411a8233045a2d3c6e68db916962cdc6f08ddf16ad37865978b331066253c5b187b90f921a7c05b80b50166025404986cb168e3684282887b10fa372c5b387010f620e5c6cc89390d1e1de422d845510aa12ac2018807077d377e3fe8b33045208d459b8dd1072d36e65a786c516ae26d44df8db89bbb1c046edc4f50ced375e13387fe9b9b1ff45998235166e08a45b187b91b9a2dac4428dd70d8a37664df8b569baf253c5a583911b42109c5a3898d0d961c5c5ab4dd58c82190c65c4dd388e20e926e6c7fd166608d459b82291b9a1b145ab83911ba3116c6d84dcd846a2cdc1148b4b0722116c5a18dbb1b99373e3dc88870a0e1f4a6e6c94f0d3e02dc05989cd16ae1b2c5a385050282198c380863f0f621dbc5a94dcb8f721f4c0a0865d110e19046d94dc792b618f43318dbb81a20e526ccc0b7016a21ec43e8d989b672b8c54b80a701aa036c65c4d0d88aa328c59f47fd8ffa2d7c1148b630f7202d4058894f1b76371c15e827f167637241618b671a1a2dbc4db89b516862d5c1fb8dcb166e1f4c1b0883112962d1c36586d11b65372e05b80b510f624f26e4c94f0f7221f441687d29b8f1ee440c88450fa621f45b34dbb8ffa2d7c11484f50fa236ea6e2c46f077d370e54589d29b8325e459f4cc1998202426dfc52d0d0d36f608786869b77253c5b187b9016e02d40588dbb16ce211449d82bd0586343412d827f10160f045b78b3b0b2226dc4da8b4716862d5c6d083f707fa2d2c59b8b2f0d8a0d845a7810f074d1ff63fe8b671b7726f44d98db996d636de4b68b6e8ffb253c3fe4db590e621b42e385a28ffb1fc45b180b7016a025c04a881d0ffa21ec442893916d625b448b4db3969618f45a74dad81b20e023fec22916c61ee43e480b501621f4c3fe83c10572096c3fd8b63016e02d4038806f1b651ff65b187b904521f2405b80b5016201c403787fd0572096c6d987fa8ffb2d8c3dc822909ea1ff45a38505169613e43e480b7016a01c40378dad1b67232c46d893916de25b44634dad8d3e1fe43fd85370aca14d45a786c50d922d5c5978dad16760fc46d8c9cd168536be081869c9b5b36bc0a58dad03e62cdc1fb8b429b5f2b8c54b80a7020e042c6554dad86c22b8c54b80a7074a052c0a481c701a632aa3fec0b7016a02c4427893b057a1644465825b0a5a1ff26d5c25b0ff536a61ed8363085232c2686c0b7016a34326d3c9e900d536963a887b09b4718f46cd4da19062363a65ec9d11979367e29b86829b3b365c59d4d9b81ba19826ccc93d16cd36566ca8b369b2f))) (q (q (ReplayFast.packedGroup 6 0x8a475c4ecb8446095a764c05102d13b1e296880c9d8b096c1d34ec384d21f0c3fd4ec18c561eb275fc5e10b1d3af627a87d89d7725cc61a4eb984b60ae2759ceb30ff13ade3bb86948b6b16d42794eb58c8a30a2759c9450d0d3ac6318893a942314743f348c1916a284245fc8bf00fa230252aca8914a93abe13f83b69d5b0a141df4eab80f601e44614ea992823a8a753c5370d113a9608786889d47043c35786869d43127c66d4e9f884a25f419782de9d3b1d0c3a0807e9d371cf439f807e9d3301ec03e84649d2f07a42554e95903a1ffa749c395072206ec07e4e91892a04941dc4e8f92ee25fc5fd4e8d98aa25e45f64e8b8f7e252a672cce500661fb2744c5e10c653a1e3db8d8e9d0b0da4741c47107453a0612187e89aab010c6aa4e7f869e23fc49d4de3805e00cc33a46b38d6618fc6f14e7d8602119273dc36306c22f2a73cc95f12ba30b273bc1e50d3939d63db87b918d927d654489f49ce713bc2dc4e71805e00cc33b4a7d951229f2737c091023227ec5408a0e9cdb0d8c1bf4e6b86c2332a734c4271319399e15388129be71edc4108e0893a7274c6f94e658d8e32ba731c9ab16dd37ce72d8df316dd39863df88db1bf9397e1cb8b369cbb0d841e483a49cb725dc0384e5981ba050272bc5050acd394e00e855502661a726e6c3fd09a1274e4b880718e9e02dc059806d00e2274c6e687b30e8d373672987391b99395613c880e9ca71d3c4e9806d00e21d2c728c0b701661eca727c049053d393643d88789c9701242b64e4989ea15b2723c6450ea61aac3414e458aaa1a5271fc7610d0538f635c865c9c5b21246b04db78a5a1a524e9cb5300da01c43808dcd13a62d3c36286cb16961d345a38e2d0c7e36dc5ad8e3f1c79390e12788410fd9390627a865c9c7f02dc05a8095012e25b44b7898f122a245c41e893c9c7b02dc05a896d131e2dbc49c8e069b6f1a7c6f14d0586c60e024e9cb5300da01c4682876116de274c4b6874c9b3b212449e4d698f721f521d0c3a1100127e64fc809093a72d4c682876116de37343a780b7016a1b443698739168e2cbc5b58d9d137a27045b38b4313a620646b449d393a626a446588f71c4236da4e9c46f092e124459d89d3167d38e629b86869c67232c47b8e2116be37d64138cb29a0b37345a986451c662dbc716867b01262b9c38089b3136e26ac5b38b4316d61ce45a58e390dae2cbc6ff8df5166e341409c4e3b88de267a71ccb4b0d3e1c045a3865d0d0613d4282853716b62d7c4588e37907a1f9a71ac7c7129535a649d88271ad136766e6806d00e22dac3a689c10da62d0c6ce8b2e9c6737345a986450d3e1d3c03680710d0625b45b5874d137a270436886d316ce2d0c5a38b2f0a6e37945af8b3b1c6323dc717c497135138b64a6895116d61ce45a54dcd80da01c46e6874a9c571d4c6f24e29936a2d5a713c6450d0938964a787d49c4719143a986849c3b040c1d24e1b8c8a379270cc87b0fd1370621a898c9b2b099c1d3478196c623c449c474f9c362dac70c8781169e1d3c3a88701016a02cc037806d138225344df89bd16862d5c5b3872516a638746ca8b3b092e135c4bc83eb08d93656322894d1b2a252c1b48dc09b2b3654710c8f711e22d7c3df8b629b2b253405b80b5127624e443d8e1f168e1ab46f28b2f07f2365270fc84310922d7c3db8b5a9c3b02dc05a80b309b2136c4d38427127221ec4c64e1b8f021d3c04b80930e5e1ce43c447818f0238665b78df30e9e025c049872f0e721e2a70bc8cd1c2b1efc3fc4e138a5a3772708c0d11c15383e07883968f0301b403887790f0225b43a54e0d825233fa705c4f50ce937de4ae823519e11d3e038806d1bee1d3c3bc87810e8d1d3e038806d0e9e1be43a34e09846a1f62702c87b0fa5380e06e83829bfb099c3fd4d41846a0dfa3a7cb6f1bee1dbc5a98b4b0c7e1e5c3a780b7016a25446fe8b37136e2d0c7018b3b06c2252c7028b5f1c162d8c3dc8b5b136638246a08b669c1725bc3a74e09907a381e4d98b669c0b1efc4b78b629c071c047018dff165d380e05980b11c0304a41f981709bff254435e8d9a9bfb2dbc3a7899312e637f44db8b429bfb02d405980950126341425684d69bf704a40b84d05816a02cc682474f9bee01c4036874f0ede1d326fcc63d1b3d37de04b809300e201b437c874d12da1e3a6fac6a512a218f405a80b31bca36e459d80dd166e0fac6b184db16de116c6f9c9ab16d5367605a80b307820f546ce4df1889212b26f7c23506f937b63ff84f51bd714b42c74de98d4a379e31e86849b471a9c4af8da29bcb043c3424de38a0a19726f0c7730f61377e31e865c9bbb232c3fc4dd38f7221f43ea4dd1906233ca6e6cb5712da26d45b74db98c7a19826dbccb316bd368631e894a9b330a1440b4cdf850a204a65bc63f196b1c0c3304ae38c7e198254bc94f196927a64a78da093ab236c3fc49d3821e27461b483a48ffb14dc3ff433d91b61fea0b1c3eb09b5029e5b187b90ffa2ccc11a8b37129e20cc0b1833d014e109c1c589d11686116c5b588850fa637744c649d193822dac4db8db6814f1ff45998163046a2cdc11480a7165e03dc1cb40a78ffa2ccc11a8b3704520e5c4a7869f1b721ff45998833067a0f040b18235166e08b41198b630f722b8c54b80a701a2274c08781091676) (ReplayFast.packedGroup 6 0xbd2506c7b70f7a14fa2f9ca0d13f114fe01e85f30a7e003452d4f6592da2f1a7b1c96d17553d863db894a9ebf2eec3a98bb89ebb3d741f283db17213d765cb83df17653d6e7ad83d307be2eba7adcb9107922e4a1ebc42907ad3d663c2878700313d5e300860b0b293d563428b89021e2f727a9c0f908b20e4a7a8cf5117260fa45ba4f5187aa0f4c5b84f4f97ba22145ec4f4d87d201241514f4b98d620cc5d64f4983ba082a7a3c8c100fe14843f74f45865e0ccc1134f438506205a7a0c84310193cfe305860709e53cf603b80730e9639c279dc04500821a6279cc1e7027118e630086389e6f181c2df4f358c16158219ec7bf06793cce62d8707189d11de23b847f17993cbe7978f3198f222146354f2f98f23cac6354f2d9cea22143e94f2b8f721f4a747ce8f18ea22146334dd798d62eb46398be30f6e375a794c031005e0e52793c1e702693c9679286bf0d862e0a792cc190d822dea791c51b0b1d02c6288858e80af02c402b4f2186d2097c1d34e8f90fe223c6324e879702043c5ea4b27964e30ec3588b829a8319d40de866e965704bc1dc4b278d561b045bf4b2395ce1aac57b4b1f977a1aac5dc4b1b80f6063a58bc0450086205a340c94b0ffe1a041d34b0b84462c2a589c23519e92c3e1ca8393060a09521ebc36307ae3502585c2f904a50f2e1b4847107963322583c23319e12c0e4ad8f1e95ff256c7434afb8d4637e2010cad700412bde55f8afe95e72aec57d4aef95662bda575caab15e52b6e56d8aee95cf2b1c5754ae595be2b9a567cad315c92a3e55b8a8e95172a9c5454a89953e2a22543cacf150d2a065658a8094e72a8c5394a6d955e29b252ccac314b1029654d80a494a32a6c5284a4d9532293201fc02d007d00d654880349467008c5194a9380623a3a02bc02d00ad014e016805280ab00b402a404d81520132025c0a90095013e054804e809b00dc026404b806e012a027c037009d029654980a4803300640524017802e029200ac01501490086591802095ff2c2c0104afb960e008257bcaff00412bce57b802095df2c9c0104aeb96260082573cb2b00412b9658f8020951f2c0c0104a8b95e60082544caeb00412a1e58d802095032c5c0104a7395de0082536cafb00412966587802094a32b9c0104a4d95ca008204dc09b0041026604c8020808b011401040438086008201fc03f004100d601a802094672a3c010409d813a0082020c041004101ae526806a801b2934006409194e602424efca7313bd27be54089ee93c32a044f049db9502276a514ca8114b128965408a5093af2a1c4eb4a23950e2892506ca87141928165438a0494072a2c51149fd9516280a4fdca89146527ce5448a288c9f29b4327409193fa02424f7c9fb012101ae4f9806a93db27b403549e193de01aa006c9e10019277e4ef800c93b7276c00649d793ae003251bc823103220a45d4824f104e28dc6104f1f8f7233a2676c03319d93a9e3568ea69e3b254432e4ee992b61972743c81f1d0d35de00c8d7699af00e466b4cab807632aa729c0191ca5273e01489ce9d9725647744e958f6e3a52002c8cd0009354e3df8d529d4301147504e9187e63a426fbc8211bed373e4ad8dce99eb256467a4ce3808a338a08dc03902350d1e056834683eb02ac0fa40e3804e038a072c02701c90d160568344847b00a411e4239805208e211dc0290475047601c811c823300e408c426f807609ba136c03b04d914f601e853c8a8700f42a1453f807a14fa285c02b0a15142601585088a1b00ac286404d804a0132025c0250095187e057861e809f009402740e1804e0382747c2f91d953a2605b8e889ad701146b54d79806635e26bac0331ae918e605b86388ac301142b04559808a15622aec0450ab9157e022855e8ab701142ad45278066149a02bc03f00ad18ee05b863a8c6702dc3194637816e18da31ac0b70c6903ee01780fa81fb00bc07e40ff805e03fa1aec0b506b90d6e05a835a841302cc104420f8166083a029c03f00a5015601f8054841702cc1054cdb808a336a099c041026504d602081348273010409c4137808204da146c04305190a2602182888277010409d45238066148a080c02f02010d7e05a835e84b300c412c420d81660832147c043051d0a2e021828a8a5300cc294452580661492295c0330a55095e018825684ab00c412a42538062094a739c5d71ce53a367478e8c88d300cc23449cf8f6e1f043e1800d0476273c5448a209e371ac46f24f1980a205c278bc6210b1d3c5661b8f13935630d2788c2070f693c3e3d887ab040e1b72786c5371dc53c2e10284da9e13080426d4f078c1e180449d4f05926a180c49e44b38966203a781c0510b293c064df8c2a9d7725e475d8c369dff153c365858c85530aa42c84efd80a205ca2fdc25b0bf53bee0d684d49df317fc4064ebb93563aea77bc645184d3bd631787b09de7228c452807e93eb27d40484eb38a6e3aca778c77d1351385629b8e149ddf3b144074eed863e0c741d14eeb81960e4a774c0d908820e02773c1a907013b964a483a693e301ac53989f09dc71d84770c6450d053b7e4a287d29dbb06f43d64edb8e0e30a276cc9350bc224ea76bc361021e0f1c1d34ed582060e9a769c20509ad370e6e1800c949f2a1c5274ed186220c3c1d14ecf884e3b3606883809d73)) (q (ReplayFast.packedGroup 6 0x14dc75151338a7214ec654513188c2118c03f512f913e24ca896c63d0d4e41f2895c4ed0ac144a631887b4862b08d45d642cf862a086c1675127849e1fa285ac95d216944963ea9123928e0dfa890c1dd0411447e1f78b26a23b256c6c7511b849e22ac4548391072a06ec03f511996ae005c00a8ae6998b08bc66251178f7a0d944a5510d807a32fc8865115821632aa889c95f086a0e02888c3f91ae1443e0ef8132a21b17d40e98ca486370e9418d83a6a217191c2978686a213034c1b383809a6b19cc33a81bf1a6933ae7a98ceaa20f2134882c0510b25440e3f087e30bd1440628d9064a1ff005c00c80409a4b081c0b946799092349428f802d0cf21fac39d88c0a1fb1ddc6b550fb91de203a87cc22919e943de1ef8fd4a1eb18a467d50f38c1a35aa878c4f50cdd43be2908e36a1db02bc054857116893f4643d88a11fa143ae11a88331ad143a63b08c3ca1cf18bc3da50e5840e0fcc0b950e386ae135a870c63f0de1437e06480faa1bb1b0c7ec50db86ae24e2692c6311a49436662290991719435e39c872518a543564168ba2a1a703740a350d1843208ea867c0dd0291433626a832521970c041ae4d9b840e366a864c6a520b5431e01e80390d15366e1f98d9aa18b081c3d750c387b23642860c63d173542fe2bb84ed0a4942f63928672834b06940fa50bb884e39b285cc7af216f1ed43008634a16b08d46e950b3943607d2858c431070142be3bd87771fc142b60688662a1571b146bf90930d2e04bc07d50a9806e00ec58a8235053d429e06886d30ce5274e05980b713a61ec269fc8bb1a7d42962828dc895871d8456150a39ff608d45ac50a1840e0fcc26a509f8292286c0e281f4a13b06d43da4e518a02159a3a7c74f1ca1426e017803315761ce433c474f816602dc3a787b4a133081c3668e0093ab1efc4ea50978c7e0d8c06b909582f6031a561c9711585424e39c8672a12300f401c8686a11f25c45a8508d93ca0132683c6d11a0d422e151829f061e0d1a844c6f70dde05ec0bb870b1971421e0688672a10b1c2c32e50838d9a3ec2840c6cb1a0d3dee4b88f7aa0ff25c4601507d81ba198a83dc6d10e4a409a657c6cb195d41e63fc89450d050c4e189831d054141de3e182610ff541d627785d70a4941ce41f8d60a0e314dc2b3506f8f8a252a32bc65713da252c836c7c513ad41ae297905ca0d3147c832506781a219da832c6c70cdd418e364867286230c441504a4f949e1422830c97118a9347631e8d1ca0bf0f746c8505d8c8e1a0a82dc63d0d0540861ee8dad204141662ff8636a0af227c3f34d33907a34ca829c70920a5415629784eaa0a705dc37845c58de2171437b505183c6033a827c287102d413614083b69edb00f401b8f6d1601412e1338cf89dcf0d8c7735049907e0e72773c4331dcd411e11583829b5b0d8c2198daca08b120c2408ca4a08714cc2b7504191322c1a7c5c3691f1540fe0818696a07b17543194b37966e005400c801715153b6e38b8edaa07706e40b950398b4a298c0358ae1001936560818d94a06f073c0e3814aa06b1edc41087d88e3f1c7c4f08a6ea067005c53950318092304a817c0bb0c921a12816c35712790096013802500060522815c51f0fd540a6094816ea04f147c33750259cda3f9c811c22b197140867f38cbea03f3b34339501d8bee1a0a808c9f52022329280dc7b9178540665e188cf1789405e06d814ca02b14142b6501390860e72808cda709f6370a807c7bd0f76370a806c8db18b5402e11282dca013148c3f7500789ea3c72802c63d188d400e608847117c540060948a609fff1d746f34a618d9e29827fec2850aae3f827fdc0a9015a0a8a7fcc505106a19744a28cf29fef0c4c18e829a998f13944a545f38c86331a27dc64109f6197208dc3a51dda17cc08d4ff58cba3fce27a87ee9fe314143eb4fef98ce233c6324fed8f7231027f5c50502813fa612d833c9fcf10c41188e6c9fcb0d8c21980df07013f8e0ee84d69fc3006400a80429fbf01241504fdd913e3f5a7edc8ab0fdd3f6602485709faf20f43f44f818f72238c7c04fd5846a39b27e9c2350fad3f466b48c309f9f14145da4fcd8f8632a27e5c96f18b53f262a788431f8f23bc4064fc58e321c5465f4f9787be0d8c7cb46598706251432c87d89f8719043218cbc9f8320d46794d9b825205b235bc6b71b353efe32689d69f7b22740358a7a9f770b3410f4fb996ba2c646604fb79076306a7dac1f3029538463ec8e1107053ece3648fb182521a5a7d7c7c51f5b192c4a54fab84ca09846544fa98c2624e27d3c6c90cdd3e961148da89f4725bc6054fa18fda1f9c18382529f3f22c44994f9d9b0a18ca7cdc3f31f3304a41dc4f97886208c46584f958c9a192c0bc8ca89f27109c4ca4f918c8a3a2a7c7c289003e08846724f8d88fe33227c5c47f07493e2630685589f0f25bc63a4f858a3213ca7c1c6831d8f20f47634f818faa32944438cbe9eff0d8c7bec64512953dee4b78c4e9ef3109c6584f7792de316c7bac7b9129510ae1878a3d068d0bd6119842b06820b2417a4f7382f632e27b8c5d31b4d3dbe4b78c789edb18742b74a0d8de228343774f6b98ae30f43a98c4a96a72d4c00c8015002e29627b4c50b001a294a7b3c363129528363418685141a072c4a5817d06ca275c50a42f59112) (q (ReplayFast.packedGroup 6 0x18c442951db8092476a54dc0770022027c0988a9aa3e304c41df51ef8c8a252c8f6c363230147ae22080d906f947a64279166a3cf1c3478e49078da6241a8efc64523bd453e11a914f128e33ca8f2c1d909b1478e27c87bb0fb14786548802306ce0d9465e51df8ec21a128eec6291265476e298856ca393040c23783b8a2fb125c757515b8c7a1a1a1afc32706bd3ca61f98abf8252284a33cc1290d9a356209bc0130022003c8ed8adb137a2b5c4e08aef239229cc794917d239a2a2c03b89ab15be125c33c89bf158e253401980310fde1fb443d892d123e21244d48ab7157e25dc09b915b1319476e019803123b22b5c45887eea3b326cc8a851d784121eca8eac3310515474e199828aa3a3081c2684abf884e01dc0098011001e428426b8a8903da01240a6814b06f6040c14f825b077d2a6e14583be8cf32a6c01780130022003c018869f23a22afc59186ad0d4a2a3c33c8af2a3a31a7c03b8de315761af454f83f32051473e3478f26a39b01dc017803107d60e52794c3c107be3ca28e5c1ff0f59472603b83f11096459a8e3c3ed0729471606e8a88a3870874109837ea343468455951c186da190c4a551bf8bda187a8c2c63f230946f627b8cb8a377254428289e9128a198a8afd15f135136960f68da4a3730da48c051b788aa0e5a8afc77d22bd46d60078011002646828d9c9b722a146c631f870d0cc146be3648674a35b211440751ab8d92378a8d4ca230475469e4df8ada80ef01dc55980130022003c8d389c115b5469e4b68adf00ee26dc55951a58e021eba811c9c1216908c61189022a3471da42998682a34326dc4e090b515bd467e29b8d9f0ace1d4430987aaa33b1ee43ad519b92e22b6a8ccc97314d9465e3a98f1aa32b03748c9c95f07013fae35d8feaa31f03748a7c235229d460e47089f4a2fb00cc01888190fd9452605e817c9ee3121c08583a480ef460c03b80130022003c4b98ada9587037435e89531532008c6ff86630356173c555c44513c2292203bcaab00ee2abc8c18f71153e2b7c0098011001e2b6c8a489b5158e081c008800f0026462c54583c908fe0da454c8a91005e00b401183a50746040c0b4917d02d60ff455b869f0d9a29cc55f825f04c618f408b81151586267c34185f70a5e32a28c2c97114b1452656f909b136a2b1a84dc00f0026004457986d321353dc60098011001e2b6c56f847f06d20f547b88af3231e2b1c8c2909a9ee32b7c007801100262b6c1ea918b151611fc1b4803300621af406e83a323263dc456588b11fae1fac543884b2291464e0098011001e2b7c8c8c9b300413dc64a9838304b6254c54c8a91005a004c0088023001e00c41098237046a2a8c1ac82bd1032213c4228ab7150e14143db866302821f4c7f28fc31ee1463e4da8adea30701dc692c9ab15bd241e017802d1a4901de03b89a5120d2a9e1ca84bd072d168e27085a2920f2aac0098011001e01dc4b68751005e00c44bb8a5923062a9c1ca83f91512241c3bc8abf230f191478d4907801e0044009890715b5460e0098011001e25b456d890712f201d4039896d06e611b4007801100262b6c55580770ea21df43bc877f014a2afc09b8abb229a2a7c10384d706a2463209bc033005e19dc3cb8de280ef04dc55580130022003c03b90b592da2b6a03bc011001e004c85a8a8b079226fc56389831352126424d80a509222abc2378011001e004c85a8a8b00e601dc4bb9187153e081c8c180130022003c3d88629231b26f4010518786c2461c0ca8abaa30f378c8c2c6c519962afa8c0c97914d942d60178031072a0e5c25e89a89e7b0da41d3482f905e42d209bc0130022003c4b68adb026e241e4df8ac6832b0374889413792ee01cc0078979032a26844b689070936028403b81ff03d63cf409b918123071d343698de2a3031ec43d786d702b618d449484d89e7b003c009801112ee25d4569896d15b62684039803300ee00c44848abb0e9a1ec43d786cb156e18d447b8921150e1fbc3df88271596221488e49098d8a378a483caab120e004c0078011121a2a1c4848ad311fe028c03a803300ee00c44b689771342231452c87ef159646048c1863f0ac22bcc79e8de2920f01d401980770062029447e8907230a25b48c3518b805e00c48c4c45b072d3ca67948aa6a30f23143f75185814a241c56980130022003c565890b150e2aac306860f230646064bc8aaf06d246028c1c0130022003c4b6897714b2191431f8af715e61a5479ec6c51e7946064a78e8aa2ff3a2c543517d805e00b410386d702d545ee4a88db8a2f317242e58ddea2ef06ac0d38db8a2eb1b3c34b517381be19828b8c63f1bfd45be13d8493077910ee11b843b196145b63978676a2d720cc8b547cb92961f2c32e516b92a608d46b45169840e13628b3c02d006245728b2c95322c720cc8b0c2350fa9457e3bf80a4a2bb0d64161515b95761c3452c515991fe23f40525157901a455640988fb0511454e3dd87bd197945464b68adea29f257c1c1434386860a6a814c02f005a40a28a6c63d0d4e37928a5c17302de076410650598b2641642cb514984ce29ca8a3c7ff021a3eaa8a2c0df2287141c27f8cb8a2830c1c1c8513f8d8a19ca455c2371ad122a645588a900fd44f613387c1074e04544eb513b80f601e446351398a6e44de41587fea26b) (ReplayFast.packedGroup 6 0x17742f286631bbe01ec2e080d501b600cc3dd87d30fb20bc46d389e114ba29bc0a28adb0e421b8c4ca896d08b61e3c10487b0828b003c3dd863d00860114447870d110a008456785a7150e23bc4084031801e1b2c57b869f0dae2a243688af312a22a04419802d151618f4022803f149a28cc01886631bbe035406d814500661eec3e987d905e2369c4f08a5d14de11d4447870d110a00845518a870b4f348429c85a709d511d6007887b0e020274528879115b61c84371899512de44c42df862b0bd1051638d870b153500ce01a8a4d146601dc3ec87d7206a1ef454389d7028a27b2018c00f0d962bdc34f86d715120fa43688af312a22a04419863d008a00fc01a8a4d1466141c27f80331b7224243808031004218c45518907150e1edc690810908ea1c3c38e8a9ba336296223ac7b700ee01cc54c8a9a8067003c1f489511066011401f8475150e2a8c01944759466293401a850709fe035406d80770c7a1edc6908073153211d2551c6311086164254fc6870bea1a120a2c87b112622240108acf0c62210c0a2407399e22c1c039447581b6035427f85070c7a00d45268a330fa22a6c08684750d0a29643b5897715c92a6e7d58ca505360bb465f4a9984ca3fdc3fd4909821a1a140e48146920f1a146d2814680ef08cc039c22d197100b634f86d715121b2c57b86d115e600b4539800f01ba0f8431e8951008a00fc01a8a4d146601dc6ff866309ea173c0398591014a2a044248032826f25b457240a58c7a198c11a801309fe0e0c1be894706ce45dc3ea89d705e627b203bc00f0086011440c882910262a1a016c00f005a1b5c54486d115e603743658af70c7a2544022803f0d3e198c27a859100e718c4019c021006326cc4de90b515c900be1f8848b1d5d00b63688af30d962bdc426884f108e2a040108a870f6e008c8f689b315c9008e31e89511295004e11783650705004624b83f10779003e0078011002601dc039802f00622b7c8ec89b715ae2bbc01183f123d1008e008800f002601cc0188adf005e26d456391d915ae18c409b8acb005a2a1c40e87b7014a19ec4838a73004647cc2968f350ff21eac4cc87390e521a0c55d863f14b1008e008800f002601cc0188adf136e2bbc8c58a8b026e2b2c0168a87120e253c1ef8df7046a40d42e889b5158e00bc0528a9900461b4436b8abb1512037427f838306fa47848bb82f31b4d00b6052803115be00bc0398137159600cc01680130022003c8ec89b7136a2b5c5778ac70c62210c8c5859715161b4455d863d121223bc56987b90eb60d8c8cc49098022003c009807300622b7c4db8aef23162a2c4da8ac7005e476456b8631026e2b2c4a78eb112660d6443d88a114e643ac569403192da01ca017c02f00e600c484d8909158d2a461b18f74806301cc0078013002200bc57980a50cf6378c73887390dbd00be55b81371596004c008800f014a141431e895b00e6241c03b802f0cc646d4577918b07e64714545402f80e600bc8d98ab2805f004c008800f121204dc56580a50a0a18f44ad8073120e462c4b68a8b15be00bc83e8a88805f0044007801300e6462c5458ac723b22b5c017802d040e05a40818031152229ca018c077005a00c41ac82b907661362548c137159620c405285050c7a256c0398983120e2a44011823507be3f4c8f18cf323f2251c3de80d701be276c3e58a6f0ba6477c3904909921201ce0098011001e2b6c03989c1156501d606e91f880e7003c008801315b6349403b800f0022004c56d813715964734545807307820fc4539823519ea4602039ca9b158e01dc24b80a50cf601d4039800f077225e423684d52142076409a4a9b801e004400991a6814b004c008800f15ee029456391a7001e004c0088af7014a2b1c484c9b522a102960098011001e029401080130022003c4de91d915b5029609b8acb00ee00b40098011001e00c48da8aef2132242455183f106b2459c15c884504f6253c54387b7153602943bb8a9f0916125c5578adf13562b6c8c590ab15162aec1b1918512952a7e0088013001e46d4577807712122a8c1f88a9b005a00c41ac82b904f62a7c56d89ab15be45648af4a9f8022004c00791b515de01dc4848aa307e20d6426c81ed0772040c0168031057209ec54d80a50eee42645448907231642ac5458abb07c2434a54dc077092a04c41dc49098026003c008802d00ee46d45779099151204dc565829110660fa44848adf13562a7c56d86c50d96462c55d8ab7151603748a749098022004c00791b515de01dc3bc849712122a6c8ac89a8953f004c0078011005a01dc577909915120fa409b8acb1066253c01789ab15b6462c8498a8b157608d406e838306fa251c4a483630faa0bcc56149098022004c00791b515de01dc3bc8e30920f01dc0098011001e1a7c4848a9f120e2bdc81483f32341241e0098011001e242454f867b0d4a2c8c579909b15b627044838aee9213242435e8aba9213003c008801323561ac44848af6920f46ac03b86b1153e0fcc48351ab802600440078ac716461b048d58a9ea407299c900c0491fb246fc2b651ff83be04d28fec9210f6147ee4228664a3f320d48a751f78a6e379e32287530d0511d60868de683ab05e423a81d49bcf1d8c6f351f3826e00cc01691f2a3eb141472543d792ba0f5a8f9c58f0b26))))) (q (q (q (ReplayFast.packedGroup 6 0x26ac4e08b6f168629443d88b530ea21914036406f86ee2d2c392807080db02d4059806f00da37943428b3b0206125c6b1897908da135a1bbc0a716d60ddc7314a758c7a3c724e9c9570e36140432e49a7879e0ea2353c0d1020605aa1bbc0a716d60ddc4de8b6686ef2ccc4e986a70e9e1b5c5a3869f014e2dac4ab89a706ee2d7c41e8b5b0a0a377a1bbc9a716661a9c3a786d7168e274c34f80a716d629d41bb4b33814e2dac05b80b30e022d5c3d84377816a02dc49c887b0c7a2bfc5ad889f0fc22d8c4ab8e8b0cc226340688377084e397a53ac6a70e9e1b5c5a389d30a6e269c40c88cb1c421fe24d3c9d30d4e1d3c36b8b47016e02d4719893a8d4f19440538b6b016a36c433d874f0dba26f44d58b6716de1a9c5af8781908623dc75846a7965e029c5b589ab16de26f45b38db10ca21d3c33d86dd0d4e255c04a8093012e269c40c88491c3e213c5ad8b330f0233c43e98b07045a13fc2838db3236245ec5a9870114a1269e0538b6b13562dbc05b80b314ea029c5b589bd16ce26ac5b780b50ca21d3c6d8867b0dba27045a18eb1016e24f443d895701662d5c4d38e6909ad29d672d87b08edb278c53a876ca40b04343b58684a03b0fc47574e078bf240726e3c249072d36c60538b6b13a6398a59fc22919e1029e59f887b0e9e371c5ad8db1169e1b143658b4b168e141441887d712de029a6e3c96d16de2cfc4588e069b6302dc05992050f6225b404b80930cf636c264dc84119352cfe05b80b5012a025c4b68b6f13662d9c49c893d167e2d6c41e896f122d2cfe04b8095012648144ca896d16de26dc5a1845b166e113c59f83630e9e371c4b8896f0d8a2d8c5a587b912a60254049809719d22d4a902c72900e136461ca80c9156535b61f08d9101ba35b28f9c3bf05660ee28f4c94d01a246c28f0c8850fa92d5e04a8093012e1c5c3868b570ee62d4a8ecc6ad1b3d47363a88d9e8f0302dc05a887b110a1e028e2c0d10299274e5a7877913a546ee3868dfea36b1a948ad504792a60d9482351b389ea1f9a8d5c17302e2032409d51a787d201240a451a181ee19ca895c7d9128e0e0a258c5952256165a191c48b07d601e48cd81af036a1094268897d064612c41c8519b87d60e4a8c5c42f179546161ac8934a3030eec8ea83b8a2ff06f46bc9177803a03f28a7c395072206ec8a7516787224566228845300fd45461ca83910fd21fb40dd85e5229f0c2403f5147a0f21a0c34488e5128a191c3249146a2630cd425680a112291abe3578d9e9f7f179c0df807e9dff192c7df41ad8dfe25fc0eb81ad031d205631888431676153c3658eff229e454489891590a5211a42f2881522be40a43bd87ad03b21a6a8afc8f90eee184240ac8fb102a0c9449b51599a4639940f38777205223ec8095151a29e2cec421854f0d9618c477f91310bc635d439d8d231cca01fc0f3877720520d2c6b9514f9676210c2a786cb0c6244c42ca90490c32204c47d90290ef61a6c093812d00a609e401f5131803e203434a881311f63492891c36f1295446e4ca90ff8cee1f941cb50eb8c621b443d550d38d8a1a52857c845215709f4407509b92aa225c4fb504192aa410282ec549102540a659d8017002a00645754ffd83ce04ca7f0c35912793d1e392913e9e773bcc60789b718fd3bce4d58e9d93823042741cc0f17f23a0c5f04e9b8d7246ea749c0f7072539c601580290fad38c6407880d0a920a140224de380d629ec44d4de18f9a35f26d2c1e502652a265978017003200545444d7d927e448a6adcd3f07460e94133810f170d34fe61f904b17d534ee2c38d7899d7137c82e400f801e33aa69ac00f2261349600790ae99cf003c87f4cc5801e34fa454c00f11512c5e007911a95cf003c69a4adf801e3ff256bc00f1fc12b4e0078f468137003c04d4099801e0262020c00f00810276007809c8087003c0214acb801e3cea022c00f00892b1e0078b169587003c74e48c1801e230255dc00f1d352ade0078ef29567003c7494aaf801e35f254dc00f1ab529ce0078d3a8e67003c3994a59801e339a03fc00f00fd22be00788ae94a302dc0598de0911f179429244758362063a0cbc88f19e1051617c82dc826f116c2628474805b00b48c88136805b003c22d8099013625c40a2819714b20fe41f58a8914a201e445c896f132a29b44b9870109ae0b8c105830b0e7209445798a810c7e1af40168ee894a3003c0a283eb07ee065c22d80990136294453989951ab622c44b6897304aa12b41cb8a8b836a135a539c00f028a0fac1fc8a51032e116c04c809b1d36242426b8a6d92da25cc25649098372082a0cbc14507d62bac4b8845b06ae133c4b9800f14b202645288a6d032e0da4484896f1ab622c45678a81131e070407c8b0315e524260078a5112da26545728e9b136a2b9a0a2c00f14a225c452c845b0132010c020809b12120d641ab8a73132a25cc74e896f14da0514579839107260efc567863f04aa06f4575807f06d2178c3f3883d12a245fa539c8b104aa0e42484c45b12e605142694475836a0e4a0a2c96d077612b2019c3c906c232c2018c50709fe3312016c00f1502011401f84f50a0a2a3c318858f0b2200b44278a72805b003c540802d15161b2c57b86d115e618f44a880990dae2a2404e8a4d14661a7c3c88833006213d42c38d750a52) (ReplayFast.packedGroup 6 0x4c0613f8b42a5ff0bec17052fd894a4bee14383b6a5f307f4253812503d52d2e1b4841f074a0b245a552f7883e106c1b7837108724bd621b8cb8a5e7090c3f652f18e762ada7c4c80f1f12204a977c0530b1d0b6e16d8016a5db205c407883f0ab14bae142827710ad4ba6226844b00fd4b9e41f8d02a5cb166c66052e389160eda970cb9d07ca300296fc76123b14b764aa8959177d4b6e96d8ba31052318a96dc81d10662e927dfcc6910662eaa036c06d1f7d453e036914ea2cf01b48b3515180da454269ac06d1a6934960368d2499cf01b46734cc580da3312454c06d11512c5e0368b1695cf01b45734adf80da2b7a569c06d15a5005e0368016802b01b400a401980da00627acc06d1eb12b0e0368ac2918301b44604ea180da3a8255dc06d15752ade0368ab69aef01b46bb4aaf80da2aba54dc06d153529ce0368a728e6701b43994ced80da33b2671c06d19c529660368a5880a701b4029405580da015266dc06d19b501fe036807e915f01b445752d9903a254c11b8cf105e632c296bc84311f24b562a68810a5a723dc599880d0a9a3552968c7b7103a1f4a6fdc3f51bf54b3e03687310e5a01fa966c06d0dae0fec59780f70cea080c1ca86730bc6092c03f52cb8d5a38e2964c3630eb5003e07b800ea0c325b483051e18f724782963c30504ad4b161fa8f98a5870c1c1cb52c192b2034c1c052bf8c16183c6cc52bd80da2b0c46252bb80da093c89387ed0bca453a95cd137256f251c1d352b597ae099c62c52b38f5e1ecc2ef8634a2b301b48ac400f80da3a4c1ca800f25630c14957c1bf08d54ab6184830707314aae07992a987f20e4a953c6950d3a1b3c099503380da0064819523180da0eec4099231101d4a964de89bf18b94a8e4de89c118194a8634b929f819204ca94ec5350c2a15ba94dc33305114a6633986770da2149294bc06d0e6e1cec03f52958d52367a4fec9fd14154a4e4d5896f178d4a46036851f204e1f9c3f68d410bce0c1c03f513784ce44da278c60509e216da67bc84719ed4a3e09783bea51b090c7a2528b813e028c944c559250f007409a524783be491a8afc5570c52457a942c1b504114a0e41e880e9caf1ae44188e56a50320fc407527f8a961a5293ec8db178546564279194a4f70f545d7527986d233a293bc26704d208e28a4c2070f65073637a86ef039a452293ac84f127949ce1a58938a4e3126c24c8b36a4df1e6c26b526d86ae136a935c1e90f6149a63dc89e8a4cf3cac5e1526580da24d449983570c5e2aec5398994a4c704b404c503d8bfa40f2930c47f06d20eaa92fc1ff0f5d49760f381e90771496e03687a1040a2adc49c525984f6360292bc279057d4956143880ea4a7182c6aa52518fa6261c32e524f8a6e493640f8d5ea4972ec41b48baea49307942545247819a063a922c06d002a339a76dcedb18561c346245243824603fc0b952418a4e17a291fc641045e32ea91ec5fd0baa18da91dc1270d2d083e13d83b6841b083410781b500a205ba91cc49b0946303c2148bf8a46f01b400b8019002a2b6a91ac5612467164c2ca85dd0a5148c60f28cdaa45f0144161519580a20b028c7c33315ad3cb6098869695af01b456b4a0d92ba28326b6c95f1ad939ae1ee918e92230f848ca490f90b63cb240dc3c71cd5065e40d8196915722244554749921e028c48847458e8a01ec3a44a0d8c8a2832844c63f211138464ae8e10a45b257c6744d6d8d7a35b23e5c95b0f9544ae4ae912a80ef00a403b4031805200c2915c8291bf944ce01e9132a2270d8c889522992a219827fcc95b1ff13eae01d8faa96b7256c5ad419586c60652896c94f21ed445e4af912c9e5b25547964fb9959a3ee20cbc955032d43be45990ee91572574455505f92ba445a35bc95f0d6d2c1e4af905e8a7f208458344e789ce14fa7a6c83b1e9941064109040a15f23ec857517b8d4a45ea8d8c9572361004e4ae80128be7257c2f94fe592be3f92913c901102d45be1f8916ea44b1b14849500b8656402a049c605012505161118144a21f033488752238b2617fc2cb4a8780da005c00a8019150d48860368017002a00645774d039a06487a8ffc0cd23fd487e03680150032005c5634d5580da355256bc01715ad487661a8c7f0166311290dc2530fdd486611484f50fd5485e28f8676a42b0fac909c497076d484631f920f86d23a2a906c47f19f1482e0688392a413096c67c5207803609245594fff9096449a76fc04907c60a8a731c75d0d11397e09483ef0775396e00d80fa9c07257c7014e339566364400d91809c531914710c3631d15387e07b83fb072937661278dd387ee0e426d9c2ef05d60a6a6d8c6ab1c45329e111825496df04a46b14b6b84ee0eda5b3c01b01fd2d8e23889d0965f0fec36a80f71df901b65978b6f12da2dac0368dd896bf006c1108ab296b73b7c32e4b57803e14a25a7c361074d2d2e6d38107197901c63de8070968f007c2ac4b43892e360259dc82d129e374a599c8f7194d2cbe0368e2894a313d43e9474f87f23a4a350c7b70fa50ed600e80fa86ef04d48c040b7825e033a05ac7b70ff502ce3508ffe814f088412a4097876a329204ac2c30582088412b409389e2156a038c2130fa901be833838080db01bc1bb8b4b014e2dac05b80b3012a024c04b874f0d3e1b4c3628b2f169e)) (q (ReplayFast.packedGroup 6 0x7c29385230fc6175c3a4c749257f07a40f086fe8e93005c6aa832d044d162625384a5002d05664bf874912ee05642c385890aee147c28d897b0142028c25684ab0146028400d8673035e4afc984877128494c263398695261250fc4295309803609dc1f883bb26b208fc9848134a87f43aca12c971284d507ea1b80f9048a01fa95fcd99257e182437f41af835e063a0acc97f12ee1d24a0f87e312e205643b8942682b325ec05080a3095a5094255801b2882215c975943f07e20eec02a815102b219caa20c0a3014212aca1386290f6206b42638609127150fe42b92eb07e24d6611393590571509ea0c942718fd509605180a1003625ec1428227257e0b8403c818f0dfe18143048d98a83f02844bf8977003e006c27a852500f6175c0c786ff12f625c43b8941e8ffb311c63987fd1849507e40c941e9adf0d8c6b74749803e50943a485ad0bfa181c2918587109225c43d593f0a87b0e441cb83ef250950ee4a88662a87330cc31e8c42a85330c43df8c2ea56b4ad45d0474992fe509405080a312ee12b4a1487490ee225c49f85437a61650d61f58390a85f2fac31e8be88e9350bc050801f003625ec37f8749031e01ec29185770b0a1842a19c01f00361bfc0c7807b0a4650c62c385770d2950be3f180a3003e25ec41f82850a46089c03e82e0a85325fc4bb94250fc6007c40c8849107a148c050801b00f6063c03e80a312e225ec37f82e10ee2089c12d9429285b31fc63b942b867a31c2a14d419284f26fc630542592fe0284234801b003e14a403d818f09ea20644bb897b12e21bfca11c771283f5064a0b52dd9cea4b74a0f54218a6e2752a0fc7d9121e2f0c11a8ba6a83b25344a78c68a837130c49c5419935626d462f541798fe50564a68f2ea827319446d8c62a8230d6c49c5405a80a30f2a07cc7d18861d7462e540d9002307c29b8c40a817310c341940998de14dc6104e759cea31943df8c62a80f501c63e89af18b9501e4d689c318c150163ae8c56a8070e441cb83fb01f950066168c311b9230ca9ffcc3d1886372462053fd92aa255c61653fb98f6311461193f998e2001463b53f786c20e8a9fac36119914fce4048226a7e34a9463d89c918bd4fbe63d8c771b9231a29f6c58327d7177429153e999560e8a9f3c1df019a04ea9f2cc710e1a31329f1c07b00fa11b29f0c6b50d4a31843b78c46a7bf11ec23e8ca4a7bb093c1fb8398a7b7099446f87faa6bb081c36683f926ba136c138835106ae4f643d787b31a4e18bc02b807f037a05ca9ecc77b0eee4d7a9aec3f90d9a081c98584570c5e439c3d9806d0ef61ddc9af835109b24d7449c535f802e4d7a9ebc5dd0bc61ed29eac34d27a7124c26c53d186b22114160523f8a0a373c67985f3028248fc32e53cf89a6135c1f9820aa79b256c3e953cb9bbe197431f8c38a793143c2c893c78baa13ca9e2c07f26164c429e1c24124ad4f062f1930a9a4f18c469353bf90964aea9dec6d127454eee099931900364ee6406881710820a229dbc841048633929dac6c923414ece1258398a7631a5434b8557024e4912525c9e7009512260488a4b09114ebe07b91aea75b21044074f7382ee3dca990c54f26414eae1988288a74b1e1c9d253a99cca348c3c3878524894e9e0a7929ea74b1e1456b53a3907e4a429d0c9a926fa0efc9a39338a6f70a1c1df937b0d263d0a9cfc3b3102d4e76094939b87e60ef29ccc6c724fd4e5e02a82b8a72b19d46a080faa72709ec1de53918cee0554337538787ea4e1a9c7d36126f612944d19341102d4e361a682b8a71706545c34f59803215447ac52d592164b529c4c27f19ed4e1e2539385824a0ef29c1c8f723594e0606e8be52226303a9bfc55500894df60989318a6f74d841df928f26324dc402053798d7a1ae45bd5361894e47c29aed35d26c14dde8c78812a6eb21044095373902e23e447d8016a6a3155c24a849326a14dc62aa8816a6df1ed43bb8634a6db0fc446b536b84fe0fc442293669f530ce443d8fa90add4da65398994a6cf48c480e5365937a31f29b1cc7d1392318235bc7030d6d4d860f4860f066a4d7e00a801915c94d7630781e9066a005a80bc1f1202d4d6e097869ca6b30d4c170535789ea37229aac4951aaa0fac249924507754d4e2ab9351802e4d029a7c905120649129a6c8f911f649129a5cc11139631f29a4c93b12660c0c1ad4a23944627b29a3c7870262202c34e534591ee26a29a1c3ed1d5d4d062aa8557002a011299fc1b704112bde00c8015002e2bda99ec69d0aae487a99dc9c118e13bc61438ad712163bc299cc28715be1a7299bc8fd231d4cd699789a8a66711641055331837a03f2997c8ff11fa339a8dfc56d237e15c2107c3ed041d4cb699681bd252e03f2996d32901fa4cae03f85210cdd4ca603d81b50c6a1eb2993cab301fa01e412a4e4f87d2393a992c80f050e340a991c2ff06b94c864238810a63f17fc2ac531d8da64a5c339531b84920e5298cc90b121a491298bc251229e1fba7accf590d3932d635a8cb4a62b0ff4103816ca3070c941ae517991c6460a728d1791ca14c4e4228fe0a62303cc1c9530f8dae397c0948f991d22197c6aa530d8e1a1bd2985c45908ae01fa984c0f500fd4c1e1f6914ea60b4c145bc83cf16e94c161f383d517994c0e5c483e7181544863da91210f55) (ReplayFast.packedGroup 6 0x1a542c385e30a56199c34a54a1a6160e4aa4fc72f29071c94a13437782b20ddc39289770e5e509aa3cc0a30959508e62f86ab18890dde4b88376a7df26cc4db8c0c88d329d4616437782b235d4a2984f5103225dc1bb81e908d2508c00c4469864e0cd449c944a86ef05642f18469289a514c6ba852b0b0e4fbc34a89772896007c00e8843109e51e448b80a1095612b4a1387b3229213141bb54798c2200640ed87b3284d516e1b48022a8af30d46228f1d8c7a1a9478e53ef92ee515ca25415992f6056295fd159072d21464a9894f177d063e5ec83d5170905664bf897112ee512c0c793ef0a42147c28c897728b64afc3f1815909ea2064425883d10a212b40518335064e026c2ad94831c1e5114a13876f192624e433987a101a203ac20084db084e51e46128c470d5a51ca707d30b1c1d520e95f84ad014639cc27a8f470dfe1a7c066869d284e1b4ca3989ab18ee2f846228c7117565244611485192ee516c95f849328c225dc0c7883d10964fbc28f84f51032520ca1388510d3e1b4ca39949d9356526e63b8c4518e25084611549991b632caa39cc25175a31cc6239473171d525e60f8ba718da3104a398b88a92b31dc5f08c711cc22eaaa47d48f186a257c5e3548f92b2255c5db548d9d162fca9f7c97727de4afc2568327066a516c0c784f5291e512c3a88819109220f4a13876f1272184ca4694939356524aa46d47d2919524e61a8c4518e22bec61154918f7e44e2a47d2bf095a028ca44944b221f39cc37f84f5103221246b5910f284e3c3c30985dd0a4600740d687af0d3e52344d58c4518e241c4611548d984a31cc8388c46a21f1a7434a910f0d9a509aa30d461284d4fbe4bb93ef2895518e48a921ea7df063ca2d897727de05642498849109620f414592bf0926509c3b8801927d6518aa45c76f284d4fbea2d849312ee4afc0c793ef28962124a138f0f0bba18a400c8522a91320f4a2554878d5a1a94609547da8fa30da80cd01917914fbe0c7945b02b2124c4bb93ef2906512aa42c5d709de148aa25d3652895520e0c792bf28b6056424989771092212ca4194270c521ec42638205098a24e48c08609248e1bfaa41d2451ad61a729f7c83f257e4d049ad869d0d2a4fbc92283b3025206b440b86e12903180c3d84d3f97a634fc5ce547fa6160e5aa3ecc250d46311aa3dc951129a30d2a3ac0ed019d51ce29b8e4a804b009454e546da85e2fac78d8b76a57f028473992bea8cb028c254418f92fe063a89cc2672271514646d899ea7df39cc277809c831f25c44bb818f09ea4fba428c8511e8e39cc2fe87aaa4fb1b14a334f47a8da1bfa0d7d27d1781063e0d7885112ee3d1c25680a3066a0cc40c79469064e324c3b7945912721614a3287a108de13d440c8855217a0344a3984db084e5144a22947528f326ac5fc8be1178e0da4a3bc3c9070151d6a228f2ea8e70fdc1fe94451e5e26aca38cbe1178e311440d8b8ca8df2f8c1e48bc8a8cb519440b546d819619ca7a3d46928b225dc42884931e8e51863b894609e8f06bca2c9469092625dc428881921d641d437f80cb1e8e51b442a835907e251bc3d88939035a232c06683bb04b651c44d58c69016a31c2a38cc6b188e309463985371abd51be2ee862900321492a36d46d0f6206b4263801511f224e2a36c9250c52487aa35c3eb161d51a64bb9426a8cf1a5c34a9245025e154402254658aee2d2a9acc7b917e9324e3ce89389373210c4dc485181424d620c7c977035e028c04f8335066239cc37f80cb0ce6063c42849b99696205a428c58710a226e440b86c5169713b42ac418f835e027c06586730b0e05d41938331066a028c4bb846f09ea2064a2c8493192624e436985dd0f52149400e84dd09da063c40b8199036239d442a84db04e20f04a228f2f13562fe46348ad9164a2da463b8be1178e2e343e99449045e221c5a5545d910a45aa9b1cc7711b631c2649c9390b0a17743194c87802a00820d7c97f035d2c6e6438c928dfb4d8c4d989b518b906be4b8945328ba078458d85870dfa1eac0d75463a48a245ca0d83baa8bb517423486ff12ee07a427a8819284651869af89ab246d06be4bb94248197032c0d754078c7a3a2a4dcd40718fe31ec4dc8c5ea8bf25c44bb8f2ea8bb25c44bb84f528ae4fbe9b293eea8b725c4a2cc9771e75515e19a832728a624e2a2acc1f0d7230c258dc5270a56007458d54538b0a17742955451864e0cd498585dd1271513e03d807d08d551362bb84ed0a4d05664bf81588e930914185415982b24d6400b832d1aaa1d243f18226a6cb26ac9b2544b98fe26cc63d54478d1a1562a22c94d12a62f1a9acc1e903c24d6437f474992f61d24198832d288e161c113851b0b0a51144bb8327066a25c479d893910a64fc411f87b5040a01faa23d445003e14942ee9446a89325743ec5447864e0cd449c8850a88b0cd4a2285771e8551160ac8e73066a027c00f801b0a4a01ec2ee818f0dfe3d0c2ac876f28895106747944118d151164b893f128870c9c19a8938a3c325548f0544198ee21f463d530998d631e46e48c7c9e5f3cbc63f474982b24c243f1874926b325ec739530982b24c242bb84f508d24afc3a4897b12ee005c19a8971002e3d0c73a9359045220643ec943f98d24ff64d58c6aa7c34f8461b5359a7fa31a44ad8c34a613))) (q (q (ReplayFast.packedGroup 6 0x25c44bb82b3103225ec0c69505109220f44259433298a13d4a4e94912832524485389ab2a8253baa8bc10f1f15524663c8c73175a30945f19491188d5316a1982b32a0a212c41e884912f625dc40c94c5290a148c03d94270ede1bfc923869d0a5a545ca9cc9ab2929545e63c8c73175a30945f187bf226d53161599505109250cc4bb883d109625ec40c81d7283220644bb897b05665414424883d109650cc0eb85230bba54e2a4bc7511e1d50ce4bb82b32a0a20f44258849031a25ec0ac9497286652767399426a917303c1f28baaa867522c291807b290a50cc37f92470d3a0efc2ad80a30515525e4bb82b32a0a25eca4b94270a4220f442588490fc613d440c94c5214f527485354738da6081c3a887ae82a70edc0a983bea14f2fec63f8bad184a311c5e4843506c60f7c3569517214e51caa4ccc71188a308ca4c8c76a9eb53d436186b11829550636991a0a92f25dca1382b32a0a212429185dd290a25dc41e818d12f61f8c0ac94972a0254e679d8f0f0ea2524aa80d47b17f631e46398d7b1c422f22a4bd49701961bfc3b88f3b07d653cc1a88939231e3d14a8983bca92f52ac36e95009e8f182c2ad4e738ede1b147a38e730c0a1a527ecc39509920e5a066c0cd008106364bd897705661f8c0ac80a1013e39cc0ef9505109220f4425855b146a54e42908fd9051a51640c6942683af31cc5d68be304ce55020c6c77503fe075c0c687af12624c2c369840109b1400e8018bfa9fb30284739883d109621240ef815909ea20641df825b1e763a44a13877503fe075c3d786130d3e51cca4b833d183a2e947ec8b86aa8331e463987bf0ff954e60508e730a4617740eb94268e2f2fe45f7871717d1077e0f381dea00b3f645c741df83be1bfa6bdd005186d075e3ba95390dfd063637f8d7b031a075c03f809909ae0bdc113553f8f42135aa9ec94d18fd54ee0e0807eaa73075c3d8553781ea19caa9ac0f526393e361b483d31f1954ce5e483db182154c61f68390aa5f0c04236552d987e37945c3552b98422e2c5ef94091d4554a6a588c270d622df2168c41d08320c5c168443d887a2f92a93c8f11351344e6898aa49df706c477d552597d62f4c60084711a7d548e5e78d9f17b554864df9236aa3f30bc6138c2b252a304a545c1bb1515547661a8c45178e2e3431e951b81ba50ea159c97105653d0e5118238958f487c7a18ac6aa330454899551792a60e02a36d46d179554564a78380aa27032402055118e2e3162a87c3c907c22dd2a3bcbdf28ee2f12a86c23f044d542e0c68098aa13092c1c85507935a2f7a159c2b32a0b25dca255503848a089c17d8396aa030e541cb944f09961ed2159c97b056553fe4a78c6aa9fb2f9423c8bcaa9f707fc89454f9886a1072a70c69901922b2aa34cc4518e2367c611524b9cf6492a140c3b9076e01041409244856725c4159546188fe2f42159c97709ea2064159875128d253843b7946129ef161c2c28843109e505ca0e8f3b0f6a07b41038e7513562fe46348ad9164a2da46388c77175631145c688db07d21ac48a387d9016a267c29c853b052a120c7d5902f029953ce92283b8a8c325dc15994690ede13d440c85250bba51844228e75282e3cec1ac94f2a9eb2dfc3568b7aa8c31dd442a8f3b28c253a647d94e299cf53a400a8ce715ae0efaa74c8fb050e26e26accbf908fe2f82159c97705665384a1342b3a8b225dc0ac84f51032509ca7690750a4a149c15986ff00f6177492394e91ab21b4ca0b94f1108a0d6473a94f39272232c4d58c2318e232cc62254f1935653be5fc8be1188a2e341b4847f1ea2332aa76c5870b0a1eaaa75cbd917ba3d3c7954e098f723822a74c6ff0f5a075c7a34d598d8a3562159d0750a4a1bfc03d85dd248e0efc1dc82b310aa3ab44048807050e010c308818d0029539e2018392a9cb08d45e354e386a224e2a70c7251ae9537e00d8254a94b2fe45d58be1181e0f4c23894a4919f537c46a88cf18d9537e63788db18e953763b8861082b325fc0ac5401865a0c9c18553ffa8023c749ff54db97b20f245df4a75986e311ca588a74a9b323f43084fed9fda30f2a6bd4d518be273460754d5937e270460254d383ca4912a68cbdd10fe2f7aa67ccc917b905664bd81589a77199c69d54bf87a63322583cbad17922c1c5c742e38e5601fa0acc2e30df205626d2cc350c7a3112171c2e329750dde1cb839107de03f2171d4bf02b200744b8897706ee146428984ed0fc6178c38084f51096509c17194c70d2a1a743668da4a98f531ca6789ab28f9523e1fc839085c7509c395807f0e025314171869f0f4a1e8ca4794cf186a29d462254cf9356311c53a8c36a91f510ca4786790d3a07941d784ab06ae136c21394cda9922fe461a8bab178e2e34a65c363160d53264d58bfb171e2f2461b80dd07c23412171c01f1e760d5c249849505c60064185862909821ecaa63cc35184631143518a74a98b50dc79d54af837a52baa3cc0a128f152fe4bb8159293e52faa61cbeb021e2ddaa60d30b27b952fe1bb81591af252f642494bb92ee52e64b8944aa96f254c4a88bb6a96b4c2c1c854b3898a1ecaa58c6bd0d4a2dfaa57c1bf072d52b69518c0f139631eaa55c3ef07290dde4bd8376a9530794a53c1e1019e0262217c435085e2ecaa52cbf917c231c48258baaa947) (ReplayFast.packedGroup 6 0x1c9c2f455b5807a00ec3ff55b3966a0f7c85155b18da2528a0acc81909ea38140ac4ca785f2329aad7c507112e1f4aad5c3eb076d56062f28158aaff081c6935501889e2652a64c6310d961eaaa48c36112954d76529850895cb1c94875467992e2512c4bd867912e21b8c74695811032212c42494271e765324a4883eb2b564c5c171935d2b3e3d4c460807f15a617a412485af15c94d766128c7326ba311c6bd8f0f0ee24b2c9aa81031a7153264b88f3b284e19e44258bad109254f463f86e31d1a25fc4bd958110322f24abf843506c60f7ca64806f2a0153263b792dd2992526e362866ea39b4734787535d986e1ae41f58bad26ba1dbc5c792070f620fa4024918103da1dce081814a8cf325c44bd8819284e512c79d884b10921dcc424884b2b0220644d5953907d656ac98b82e30cf23d4cacf88c100fe2b4c2f482492b5d19e617183eb2b022064a4d876f0cf21ec47199207040a1f848c0807f0bd204bcad7c5af15b51dce3b99426ab5b151c0225379a6f22df43618c12ab570fac31789310c524c2c9aa84d2ab534d541dc531780fa4c5aab9c69f2ae61ebc3d582052b4f18bc03f55a597ce1ae45f45307a60e513ca9855a387ca0f9c5b855a197e6236c5fa559f81e219daacec3e518152c5e1278b170fdd566e09080409d671f043fc43a18d5a14dc1d08eb2ab3314d44ea5597976a0f245e75595976e0f245e85593a2922e3aabbc0f92aed17264f18a6b0b9117be2f7856eab130744ac455918d861ab435c8b8d188a30d43b7872525b9563e21a8363082d56364fc913d8f8644f2ac5c3df07d22dca188c265062156260e4814a8b9315b42b785c90c3d52466398c790f7e30945d68b2916da12bc48c949117c64d741e98267171e012414f82a127b644dc6a38cf905d217dc23e9456ab0f1dac4cf55858e4a5502ac1cb9507a62f2aac0c7df02b11dcea9c89ab18ee2f1c63888db1846275470a852d188a1dbc33c869d0d2a040c34f86c50ee555fea2287012afe509c392958117f631fc5e49501086a19e4a645581a88a26ac56c8b2516d231c45fc8c771756308c5e38c3506c6236c3df86b9129617cc320863d13aa4f6c83b8dc3188a14d48228ca50cf2267c0e88772aaff1c04a22924b284e1c94a9c8b6d15ba2ca46398bfb18fe31e45d68bc917c651bc61b87bf086a3a2c8e0898d1fca19044459024866f23fc1a88336aafb308c29b8c44aaf723f449c557991fa26a2abbd2cf0ced55d62a384f2aae74b3c1719416aae331dc70b8c7aaadf14d4655556d85c6162e3d8858b0f5d55a61fc93c4aacf18f49655561802e006400a8af70d5a2a3a171c72705c553c63669148a737122c9cd54cd891a077aa51c7250cdd52263518d9ea9072eac1f48b8ca8b319bc33b80f70dbd515e4fa8a3b068d50c6115836504c2087aa0bd5690d6a55823b9c9ab186a2eac611877317194ffe1b08e02a5bb1b348624e79a1b601fa3b9c0dd234d075e31494b2831b25dc4b881590ee6075c2f1870112f625fc0c684ed2912528ca4184f50a56210c9ff4e538d2a1b34729415992e20562234d563185905664bb944b12ee075c2f18e7902b214a43b9852b286225fc4bd801f003a161ca29870109ea20644279459284e1cac8a4952901fa11a4a3594f1282d11a6a2b92dd08d230f20acc97102b111de23b900282b325dc0ac944aa98f3a44a79415992ee39e44bf818d0a261dcc0eb870102b213d442594c728f613b42f186951e76509c36690e3084e4c2ca6650e38e561e94871807eaa93099c6a354f78f4e135aa6ecb9b04ce2f42a4fc62929b939e64bb8e78a9331efc3ff5267808a010434d4e79a93e075a673ce79176e256c5df4a3597ce2e6460e8bcf07962ff23b9c6f903ad13be307891488eb499c7958fd3174d077e1a884d683af52ecaa484ef03ae25c44bb897b12fe1bfc00e81ad09da056427a8819284e3ceca7687b10ee61774498842708ea4c2c26c81df288a0f0451a8ce729322114797910f93562fe45e38c6929ca0d8c6584ce789de25dc27681df146a25c4a13801d035a1ec431487af29da3cec4bd8519107a1b74748910e93730fb41c9477389ae24c43d841d792e225fc3a8954909ea20643b9897712f6509c3b781d729ee1d443b9897712f6509c3b781d71e761dd43b8801906a2056427a88192ada53a467388fb0bba1e84a0b89b92ace136412d930b078226ac9258d5907462f82ab6d41d293320647978e75135652620ebcf3b10321f8c28985190a2e20f442594932a0250dc0eb556b87a62f42ab4cc130d7e30aaab3c77109ae0d4400c53ef97c637945c7534ba7de4d2aab2d565136e26d4602556598c227346085563976e08d45cd55618d723062aafcc1f186231b462094551bf13246648955d879e0f4c5cb555b8d5a3002aacc6010c1e24e23b9d44b0ee64fc2aabcba511b62e9aaaac10f169d554e47f94e2aaa30d84488554f8c16183c40b554d86c23a2aa72d4e5175541b683689f8aa97548c5e9554992fe0632aa3c4490e9d5516603888518153a9e0878ea6aa8730743568c3ea8bf25ec6358c7f12aa517aa88c8d5100153166058bdd18da0f2c5d3549d985e5444638418d92e20632159cb9b07962f420c6c18d056625dca13944b0e4a21246bc443d8a5a2752217c42f087a2ec2a19c3691b95429e0929244831b)) (q (ReplayFast.packedGroup 6 0x40c2c5916f179251bc21a86f907022e3c06886d32629162e62395410cde2e3c02a8c93021e21ec5f183ed0b1501ce0528c7f05c619e4a7f8855175a25fc5fd8f3b284e31ac63987b710321dbc3b887750c624d7c53a807302b256c2039cc4718e62ca456e8b6d0dc630dc9f08d7b0f6e252c82095af25a20dc42d384ff131a10e40394a7586a221ec79888f512710b8e4b882e294bb265426d820115350b8e17194268ffb115ca8445b38daa4682171c2e3014a25fc5fd8c7f221e19e463594ff0e4a2b9442a8c250b662f2437c8cbb171d1be61b184350e4a31cc3db8b2915ba2db440c83e11296056484d92d9221236b467a83811b4e08bc0688cbd0ce2191c3628c468b670d645728c7f18d62064ac283f700aa25ec79886f90b1731cc3db87d51d721ff2171d427014a19e4371910f18fe25fc5fd82e30b1653fc61b8f2f18d5162e61b8c6b18e61edca7f8b2915ba2db440c8855175a162c31882070f56451c5c786cb188e35ec4a595af20820dbc2d38a7522f613fc06d8d0d1b4d169e3db894b06de0dc4ad7871d1b4e29748718cbd121e169a171c0a5186e25fc5fd8c7f0cf231aca7f82e3179210d41b185b3175a3cbe4278c250a0a20644bd8f2e85c70b8ca134d0d9f86343465e42e3814a30dc33c8c6b10320b8c4278c250a0a517a171d10f05c60d5c393930b0e02029461b897f17f619e46358c730f6e53fc40c88550c624a4c10381ff0f4a014c0ac858f0a5a375c3fc83eb0502232c623893922f6034495652938f66058c3658be31af6328a92dcc6b18e637dc5d6524d8a5a1f728a3c69f0d7a564a887c9711e75438e27f865512960dc41b78cbca18b25ec63c50b18a7213aa7f1c1e91fc541c61a888f524b539ce0648245230102964b880a499771b4c86246f98e4a1b1434b87af03b232ea052c9ab1e76509c33c80a5283a31a437c8c2318e21edc392881912f64d8c0ac8cb32936311265dc7250d8a39cc33746f998e21edc3928b69164a2b6440c884f15ca18c43688bab0ea21dbc3da8c45040e2e34358914702b214b40d640a592e202922d9c23507be32c20d6c79f040e4bba052c1ad0ea219e464089ab1032509c79d8c7118d230d43b787710eea1edc62292370d4a18f41a885b318ee524c341884f0c6214b429c8bab20e21be421380a52a7232ec5e383df221d32ee1f5930b09b21e7c10380532b02163a052c63d0d4a2da45928ad925d211242e08bc707be252c82f88ab19760292838c4932a711be626b879f040e014c0ac858e8b673cec0d694270ee226ac3ba923706a230d43b78c450c7a19e46348c710f6e1be464085b311ea496c91f8bf920e221544a5836325264c2c138507186a248fc4d5884f22522eac36b8b8d29de0fa424984d7084e4c2c88741ad92e206b26f5c8b91bab11744ca41ad8df219e44d594271e7631c46348c350f6e25fc5fc90e312f631dc9b18deb109e308cab981ad1baa01ec9f1862f1e1e1ec496e81ff00aa41c42ed924d0dfe14b4923869ca0e30fdc317884f18460d6440c818d0bd224e42d6918f05723bae1148cf29bab14145b48b2515b2206403f930b040a2f1c3d88dd50c2641c45c692dd188906b61ac8c7717f230d433c8c6918e22da45928ad919022064ae48b8d2162081403f81ad178e37564558dd4835b0d641fb84d32ada176c37f8eeb035955b6317818d0bd224e4a2185ad122d42c61ac95c9171a2fe45b48b2515b2136c13883c107e22f1c9258dd501ba42c2871c9ab12fe2fe433c8c6918e230d45b48b2515b23ceca1386f910320b9403e897b18ee37ac4278c232b221414871930b178e37545c692dd188a3c3c3099070a1c731dc1ab82e517f230d46388b69164a2b64ae48055171a55b46eac7b706c603741f0875b1b9e3f940098dd49bd726ac4bf8bf90cf231a463887b7186a2da456c8f3b284e1be4640881910aa2eac2c58deb040e1a7c3658b8d188a18f44a5836f06e256e44ea920522651be637c90e2a233006488c523fa5d2123426b50e392e219e487188550e0232044d58819284e3cec56c8b2516d231c46348c23186a1c9c17183592b221edc28282e512f631dcaf3930b247e2f1aaf3d5c900aa2e3472c956d978e3fa4af150e392e2438a32cc6591295438e427897f0e0219e464089ab1032509c79d8c7118d230d439382e306ae1edc8718c772a7237ac36586d70f4a31145c6863d1bfe2f1c9858162a1c71c9c318884f0e0226acab688f311ea48dc0ff8d270f662e3436594ef188a125431e90e31bfe4c2c94955e5803603f2af1c3f704960ae26f5c63118e2213c40c914900a605646f589d4ab97279cae555e197d60d8c5dc55df97de0d8c5de489d8ba22272aeec0af01522d3429b856eabb717dc2f88e56abb3426c4a289d2abaf0de433155d386aa574aaeac35907ee4c2c26945b38c5e16caae9c3f708ae134aae6c1410cba037c6ea54a38d3e528cae6445188a25422ae8c7ab2b9f1ec410186dcab9b1a7c64c8f24ab97012c2b855c987fa571e10384daab8b07fc1384cbb86ce32eaae1c8e50a761fe23a4c2d90e9157063608b2ca067005481955bf8c5a17a2adec22d054556ee47a8351091a496c26b45b3914606342d9428187d6152c2a3935516560a02adcc26511ce02d2ab6c6312ada229486d556d80fe0814ab655b790f61f522d9c8a30b66) (q (ReplayFast.packedGroup 6 0x307ab69cbbf06c22f62b68cc37184a2f245d68b8f00ea31aab67c813101a0ccc48a56cda6ee2b1aa02cc2d187a31aca02905aad97204c8c7880cad931824302880cad8f203c3068812ad8b17fc3d956c3a5d21352b16d62d1839591e3df886c9a8b3514b238c1aad8330f460d8c6317b244e45d15647ac8e318ab5fc30112795af61838256ad77007c7d056b9869248fab5bc1b509b55ad6b5987e70bb601fab59c7ed060e1f9ab58cc4518e2308c5c6913517c15abe1288396ad270d442499692ac5758ac6174cc195a22c745b08cc0ad5b2b2458a8b5919815aae02280410d39065e0cb8c6a878f0f1c70156a9869e5a9e13d82c0903f31c463487b7103d5a9649e893306520d6a735c3611cd55a8e61a8b8d178e31a4b50cbab00ea308ab4fc88517855a760989244903f207c679569b869e0b02b4cc25b04520af2b4bc5950b26177431b46538ca60e02080c1bd02015a5612687e893ff04a44ff452b8bca14aab49c4d909a606dc105569191662842462c07b00f22312b47c07904a229628b3d15922ce0e4c12880f300fd5a363f7818d0fd13ace29c8eb2ad17136c19384d4aa0f541c5f05519822e5462171c2e3186d5a2612796592d0f0b0c15f8325051d5a165c28de517b15a0e50080e0ad03093c6c8567f86a2227c47a8934acfb301c8618b84acf724ec744ce8912692a3e00a8019002e2a3ab3cc42906c6430c1eb8b70a4a317cc92856778bc218dab3acb4f0fea1a1ab39c353049a48bab38c6d703fa1eba781c6d70c623c0a6b3c62d1acd4e364ad938c8743209c1d04e598d723962728c20f1ca14dee252937aa34f1b0c8d3563d9076393a955c45925554c3631f930cab9b2464b1e432388a60c8a9f4c3a5022e04549f4538d91264e327c0c8e11f014b764af95cca4a3257496e465992ba1962340c8290d0125564aa9250ac9b250cb2654f392be36e2728c3fb29e51a8e3518e50835b1e840d65457815a515a729c5551ca54dee486937aa65306f499452b984ce4ae28edc82b23b5430e4af90c2ab732084adc55af92aa56ba9dbc01f276d4f6e3df93daa61f0fbc98752c186ce4b02969c84325a5578e1a995e2ac7b1fc4b1e54318f8650c2b37c8b921b553e61b194f8a5f31dfc97c566d8c7e1ada9eac3f127a9366e3668d9aacd71de484152bd8bce4af2354c6a923ed4b464a792d0a08f0f7c8234adf850e2b7a23bc40708ed0f3625783cca4b3124c92c4b1b86e62c6aa23c3eb1a354f6630594468b871de49ec45a38b86168a8bfc66d22fd01b6184806ca45f0ff49175669914e1fa2b33c8df04d6351ab32c0bd05a1598e4af8f66aa5b54b45ed5661984e2ffc5be83dd17a1597e49e8f050c655976b2c824f05860afc1a6828eacb7093ca98565984924542b2bc5e30fcd0f361e183cd16e5595617f893c9b97092467243dd86d20f346e5407587ba01d21e1c3c3078e2de2b29cc2d19ba30c24d6cc5f135a3182b28c93d0652245ab27c82123c159364a48cd399a60e4ab25c0dd1fd559262f385df1279591e4158ba29dd31414774564586620a3ab21cc37188e368c5c75641866a12b2b1fc251255a1fbab1ec8cf119a31e2643c017190d58eea898b0eac731414612563785fe0c041cb5577802a55da6ddc2291b753bae7758390ac6b088402150c1a1822e72825c3d1209558ce532861eac6300740995461a8c22fa2b17cc4711b63102b16cc1f11b63092a09d41318d558ae61888db186d58a65fc8bab181e0f2c5f0562785fe0c1426b56258d4a30cab11c3691ec1588662289bf1875587e5f0961d937e2f5ab0dcbf9137e2fbab0ccc59137e31c2b0bc9e9179d585678796138c5e4c2ab08cbf7137a2fe2b07cc75137a31dab06cc6f137a31c2b05c10f2c130f441d35607822a0e92b02c2510fdd580e5ff8bb31c062de2b00cc4119962e22affc24f238d57f660583cf17b951960509464abf7500425455f9849654c2afbce8b181157d6306860909e60272489c0a1013e244a170c2fd05c157ce068917aabe3080c3d655ef9bfa2f82af6c24d1fb557ae1fb8b16a9e753cc09291f2abd3076c0f28170abcf492c74554a187ee5282aeec499093648daad8c35309a1564e47f9591893226a2a6ecbe929ba33e45e84d3f9a7e2e741e98bd280e725dc039468187a6099c1b48680ab0b30d43528c44ab032d74aee8b44aaef005c00c8a808a7f222429f55738cee2c3c1ca8245259d55b63ff839f129550be5f98beb17ce50bc6cf55398142028c47e84a91351542610287b0a9df0ff426c512d886a44b2a49c0792aed0cde24c8336a8bf048c020407392e201ca9f0c427089e0e041b18bfaa78319bc27a9308a71b22446d3801307063f0c3e88662a5bb1edc67880310fa54a4e36086bd1855451e5be86b51705443e5d883e116ed438e1958225051d3cbe1e48bde9d730c1418082b895cb317c3608b8c94eb542403f49ad935a3172538d3af0b664f043a747219366319a37cc0d5018d09d613a938c8cf301ac538872080e701cca2545a787b62dca2c5c1b5036e0e4a171cc33135a30d20accc43135a3112039c97100e6509a052c0c101c501ce0528073109e309463f82e30ea219e463594ff18e61dbc6238afb186e25fc5fd8f3b0e4a1dc43ba935f069e213c6128c730ede311c29b86ad0ea21edc40c907902b2367c34488cb1292) (ReplayFast.packedGroup 6 0xd34b534a2d803e0904b2c8a2d002e5efc2a59232af8f544c287930b00fe0d4cbe355b194820ff402888472faa56c4922854d2f86165407486030cca0e7409d55b1908e0ff402893c31482047c0f281fb01323bf42a480f30b2a164c2ee905da61656c403f4a4187fa014452088472786417405097d12fa64c2a82ec05107fa290442397d502aa055c922854d20ba4c2cbeb97cf07315f5e98584daa0bb2904423805120ba5edabeac27d069a0b02be9c11f27920262be8c1551482211c1fe80512786055c1cc97c5248a047c0f2809909a21524be7c2a510255ede2a693198c42164282ec1551482417442383fd00a24f0c0ab86d70a1e0104bdb81211a360e4c423844925aa0b0413e84ad09b14176520884702aa1b5c1fe905d073248bc22d92d586b24fc282eca41108e0ff402893c302ae4b541a682a520b94b5642382c104fa4b5424d84d8a5ab4c64681505da5aa491408f905d013129061fe8155072629041fe81570dae116cbe693f106b234f48ca856909363552be6c84f27e129061fe81550dae29041cc845b284d4876aff884d2cb929061fe81030d3e1b5c0aa86d50d9e2904114824f1a36065a520c15707fa01441ac884f232a48bc11097c72616090412782290d9e1b540aa86d70d3e040c90e80412f9a143c5208196af9b0554a07c3fd1a352906028884f0c5a29042c8521d849e08a436786d502aa1b5c34f810307fa01440908d1b032e213c3168a412f99065e0ac82e3135a18f4342921d0166503c0cb8c72af9b09042c885e51a364fc41ac893705825f2e199828eaf933b6c3818c52af8f5f1416084d107660a3abe2c0a3013e0d341608d5509a15f0e1fe80511dfa16542c982010bba5f0698593b300fd29061fe80512f82048c2a58547024e01045209244af830ff402897c1058248bc11097bb1d22048413d92450a8a5efabddc28f0146027cbdd57c18a5a040c1ac83fd1a3605648da82e30e9e1334597415982b2311abdfc04102765ef61208277057d5eee2b097b9803a04eabdbc11f03f63b229e4c54927915ed6757827f24615ece2e1927caf630f841b380d30a815ebe41f87e6af5b180c30787b2af5702fc0d38cb8af5318fc62a57a78d2e049cb6b57a5860e01fabd1c0310cc5465e3229196a9df11bc10394eeaf431ee4bcfc3610eb55e76296825b10055e6e1fb92ba838f071c0e283a4af331444a70579790825c2abcacc010d4a2ffab1ccc372c7231aa4e2cbff138a30cabc9c3030612135a643c019190d5d5e9228ad72ead5e464209126af1f209c5fe578d89ea3c72bc5c88b111a27b2567c019002a005c5675789972e0fa45bc5787937a3032bc2cc310d4a3102bc1cf75180d5e060fd94eeaeff332c6005661acc22fa2bbec8b5126d5dee41e880ca52730bc74a8c2ca28f4a4c8a3577984f24e0a8bac12722e95b5e00a96d6aeef040cab35775844a0a22bb9c2670541352663b8d4918f55dc69178221051d5dbe5e983c917715db65ef83c917895d964f68da713ae5d9408a831aaed703a4aff42f985f20b7aa2dc7bf28b5008e1b08022aed3326c13f9767270e338abb3c27f27595c560929714a2b700f401c915b16115d964fa8cbd022a2a7aba3cc3318862fdc63a8bdf18ce0da4ba3576386d23dd2bb0c03d007246d4584575f906e20e45cc57318a0a50ea86ad0d52e62319a86ac83921a95c26b848c6710623082656cc2b195a315abaec01d2eb95c264169708aebb151c953575b950623aabacca59049a01fa1cfc687073e1ffa647c3cf191d5d5e59b84b720655d5647b921e9cdf00e473755198c7a252c3e1905b2a3237a29c9c3c127263d72ba9c4d309b24ba498583092ea306dc236574f97ca3d9c5d9574d98b2209c60c574bae1e3074ba4c83118c55d1e3dc8022adff211cb7f574596963e82b89d713183a20dc6375743985636e461d574186ae24d26d5c81d1b560af2b9fcc57137e31a2b9ec14b1659057e26b815f09a55cee48484d6ae7309fc96a51058daa4412b9bc28716655cd64608e2cae670fd402896a8a1472cd48518b30ae6320cc5d4572f9aaa5b7485f8816ae5b31a481a8baaadf75bec60452c380da4b0ab95cc691abe31c276bcc45171a2f1c76b8be0a5e72134979527baa1e49ec5b95729849a0aeab59c83f2d653c661fe8f18ae4f09243f75725928225346228b8d1e362f82b91c7bf1b555c860878148ae3f3d9c5e3571d98ee1ee4634571b8a9213cab8ccbc5105a2efab8bc0530b212a366118c45151a31a2b8ac3ef07714cee99d8c08ae27208c4138c20ae230d5412582c2848f091c3f4570f903a209c60d5521aa424462b86c35505860c1c49b570b87f64aeab84c83718355c1e63d882d18d15c163ef818ca15724348554dcd83f63732b81c83110662e62b80c27d27595bfe13e8810adfb0da4b04c10f04ce5822b7dcb87187e2fcc1ee8bdaadf330246008bfd172e44e45e656f7920a42aab7ac5592d954c9e9938b0eade7141479556f190f61f9ca2056ef8bbe18dab76c90b0aa62032b75cd83002d5ba6607847917c15b9e305860f10195b961948325101d0cbe195832f101d5b8e6238bc917c6206c5c7416582ca014ab70c505046a2e62b6fd1e12da93fbe7f78c6a9017202c49b56ddad96355466d880eadb70cd448a56d98086011440956d78032005cb5556d59fe2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9d422d813b01d20584b1a97c50f1239422bcc45b0dae160c2bc923d072613cc074802c85c7116c520813b0daa1b5c1fe8359109e25c454d8a5d1fc2177c3a3427582761b5c1fe827501a25f3478b835905c6465278bc13b1d931b5c9f84e518a1e00642a2931885c70e4c13a80d105c60a9408f83fd1d922904be0813b0dae130469c859306663b649f842e3823e0ff47648399099a48ba13ac13b0d9e1b5436b869f023e0ff402882750a5a15fc2bc82e3243a4fc41ac919504b639446b18e7f0b2539467288c3f1d2a30f2728d47b252618f47288661280a2074a4e4e518cc250143ee949c85c704ec13a857f0dae0ff402880e902c20b8c7288241071e01142a280190f124b541604789854a1e241474e518dae4b5491749ad909a5c2a13ac13b1ca2058452089ad04ea028c36b97cd25aa164c917838f02c5394652089ad04ea028c09d86d7023e0ff476497cd25aa164c69c8b2f89820e4a520c11f07fa03cc1008ec89387213495d49ad823e01441fe81fb02d2027c09d86d72f9a4b549178593071e1e2624a8dcc8b270ff40289771058109d609d86d707fa014413a80e9002a5f041a697cd0582463c9f8862d126e17942c842e3823e01441fe8169069a5f141c7922e84eb04ec36b97cd00a20ff413a813b0dae4fc4021c3fd00a25c4403f83fd00a20d6431691950b22143c021413b823e0ff4028816f1a62270c78c80e903f604ec171878904ea26b4520859314821e2408f8f1903f601441fe816f01ee211cbcb97d5003248ca2c9d7cd0962164cb4b85dd2e2201fa520c11f00a204ec69897cd023e3c6402883fd02de03a469889c302760b8c3c481fb04ea26b40228549003245bc2589687049601fc31693f0935b1a6c2a392668f1b092c1a9922e8f1304ec08f805107fa05bc0748d312f9a4fc41fe805106b2189c160922f0b2a08842a2804285c704ec08f80511a620b8cbe68f5685c7047c78c81fb00a20ff40b780e91a62056413a95ad00a2047c78c81fb1a620b8a13ac24104ea005a171c69902b31e244bb878c827701441fe811f02de03a407b89c3032e00b422d8f1903f604ec2a28019069a05648ca8331148d056608f805107fa05bc07480f71386065c0168f1903f6151400c8d3102b2126437e4159823e3c6402883fd02de03a407b89c3032e00b40fd854500320d3422d815e827701441fe811f02de03a407b89c3032e00b422d8d31027601fc12594028277143c2c9858f109e48f4279411f9482047c53881230252049c4e18159032e01042a392a7148256c409d8073023e29c44e181590246065c020854712da116c093812900a20b8c922878b069a5722171c0a30c020a3c2c795e30a1e01fa0acc11f024e048c538813b109e213452083fd00a2056459788bf135a4fc4a2582e30ef2514c8a44b2f823e049c0918a41138604a41fe8051165e39441a683310572578c120807f0082143c2d895749ca325f42564b2f893249142a58a2d8f0a1a524d6ca411386047c0948a712b6204ec039884d00a2007c2a389ad0b1e143c985807f0496578ca00828e93870ff407982011df926b6a2984f30baa17f42dd4159823e049c0918a4107fa01440ac82e30a8e163c9e38a4107fa26b477e82012f8126b61fe80f3029e4172171c041048209d4922854b0b1e1884a5a4159823e049c09481232b620ff40288159029e080417192452f82143c020824104e90b8e05182e3003e143c1478377abc601fa171c04104820e520acc11f14e204ec426944d09ea56c40948127024601cc4278a4107fa014477e80d101e641742879513048209d4922815905c60ddc4d686b5287618fc62989c318a10dde3bb8a2c82b31e14953411fab6204ec039884f14820ff4028811f024a0484b5397bb01a203cc0a78377165e5f0c78b84f51ca20b8c0ac86a52cb95f0e312862b248a124c82e4f1780a20ff4520813b023e0484b5397bb01e6053c1bb8b2f109e040c2c7852d2f8639468a484970efa39421bbc45b032e0ddca89824b056a01fc268850f26aa151478b4b2faf760344b5395b1027601cc427884d02062cbabdfc5450b1d5eee08f813b109e29041fe8efd288e081c9f856a794825a9a08fca41023e5a9e07b86750b66178ca50411f8276213c52083fd00a2047c8d58207029e346c9f8411f82762134640884f2b62290408183fd00a2047c0fd81e71dfa034407996a70af65eec8a497beaf870b8c8da8158af7f5efc641870100e648d433057bf9906309c61580732f7d5eee0f281e70f5a4fc422d84d1056a500ab53c1e520ba5a9ca89850f278e163a597cc8319022cbab53c1e520ba079c426884f003e28b4b534b2f965e5eec61397bf9c4630a2bddd2352f921982b53c19727e15976a1d92358c7e18f461c4b2f98ba26f462f4a2d8c56163c6ba87ac832f090422d9402827756c452083fd00a204ec0508127024a07ecb2e8b2f032e007c91a4197827629041fe81fb1dfa0144ad881252d0e07941c784d4827756c4520810307fa014409d8efd2f8648741038201145a49142a58f570a8a18342ff97bf0b2e006c0908d1b2d0e0a3c114824b058201fc1ac84c70a3626a46418196945b2904be195b107fa01441a6922f0582090413d97bb0246151c34996aa827756c452083fd00a203dc07480f3029e28b4a8997c70b2615142a392450276) (ReplayFast.packedGroup 6 0x2bdc5268019006a00448c88af6806b004457b8d29190e0d6400c8017002a00d4abb884b27fe2bcc3628aca806b004457b876f16a6265c6948c87006a2a3c51982911646006400b801523de1b34362879f15122bcc282863f20fa2cdcbab82711be215a28f7c01115ee006400b8015159534a64d98d28a323005c00a96aa9a53004457b8019002e0054526c5c32d5528ce00c8017002a25344a98adb005a2cda01ac01700320054022803f248a1b2c34d85c323220086318884f0b2900465918019002e0054526803f146600d49228ad72fa64d7c4bb801116a640a43228d29004247bc59b895323da0f244a59227150e1f043e1967511b208a454797dd1512043c78d97b10d0e0c6c3b19132afbb1b5c6985675afa64d7c00c8017002a34a48f78b3723da25dc5a9864512a6252cb3a87b71501489e00b8019002a011456b922710262b3c42087b915015f6655d8994aceb5f4c9af8d2923de2cdc9228ad7002240a400b8015003200848f6895312ee2d4c322894b07922c8c3228019002e0054526803f146600d456b87c111b22a3c42682bf07fa2a24087967491b3345c41186451b3e14dc965876311b147be00b8015003200b491b8017002a00648c64d29afa64d7c4bb8b530c8a491456b80112052006400b8015007e0d64694884f108a2a3c543853723de2cdc1fb82b92fb23a8c54457d987ee081cae4838f02d147be6948845150e006400b801510962a043db894f2fa64d7c4bb91ef16a534a61ac97d326be25dc5a98645248a2b5c0089029002e006400a8045007e0b0415e83f707fa2a2408797d9151e4b2c6948a86afb318c42c8893d0fca5af2be9c9970032005c00a97d313562b6c4b797d9122e4644bedc359109e3ac2be9d7d32fb3005c00c8015008a2b5c4d98c87108a204abe9ca8f16462a1cbe98f0d16a55f4e5478a870a6e209c4ea897b159d4ffe00c8017002a00fc56b82c1057a0f041fb83f107fa08a459b902927fe2a22be8c2351c215f3e24b83bcaac303d4101816a9e4718ac7914b23802e005400c8b2320df00844d989bd20dd37ce9eb866e96471a7c00b8019002a2c8c57986a52fa52c8e34f801700320054022924516461a64be74b23afa21a7c00c8017002a37cc5658b229be71a7c00b8019002a011401f8df32fae2b2cab057d78c62163a6f9c69f002e006400a8df315121ac4be9cacb15ed37ce5438df30d3e005c00c8015007e491439c866d246e05ac10389c1244137ce27a869f0032005c00a91a1166e254cbe995611092213c5408df320655f4e00b8019002a01149228cfeafa3005c00c8015008a4914be88a8f2ac21ae43618af319fe2a22be8c69f002e006400a8045007e49142ca863122322c8c35a8d0915e55f3e00b8019002a011401f9561164618c44218594af931a7c337506fa16a4d7a7e6c63f152133be323906e99af079c677813491b3045466b88010ffe23647e657c7978e26f45e257c3837e1d32bddc5dd0bc61ec2bdbc6d31a6d3b0639b8ec0aee32a6c07c92249d073a0c5fc836917c1400e6078c0b172e301c3dc9002adb3211447b880d0aae5a9e2aa86972d2f049c09196eb00813a2693396e511f63a22b43c69303ce5b2ab2ed6e72d96079c34c529ba536204a9a6ca612026049c9a654a9929225041f08380a51f0eb42378da908520d8c114841707020b14068822729514a3664d855504fe2104b639767251e5b64756928d2d3958d63d587b32bc706e410455b181a203dc3308c36ab5b167c46e886aa22b0d844a58e5d074619343259114a9fb20cc8f0445187ee1142a4ecb5112ee2db2a3ac85f2619514e03c874aa89b0b2c20b5327a5ae491296acb0f01924c9a8abc4ed22ad35ee6bd89771d69462e5e6918b17c148d62ac931f01464b52801c88526313ad675a9235184d11de801847729f9503e7a78be0a80b33e4a6183a89e633cc463f54039896314c4428c4e9d0f3a1c61c53cda362198c9e3cc230a0a31a29e1c62f2d494c66282883527994b5647c93489d6b48d475a51558a2615247219154a54f303c3868bfea52711dc67c5267adca35ca8aad1552ef548f62298424a0a30604a3a412d825a414434b52338ef21eaa90ec27b1685417634c869503ce4a7c0998673003a1d042924f1797c631cc1338b4e9db7094403f4ec9803e39461108f889b7722c47164a418a6214d46544a1189be14f2405cedb18a6317c3818c348f1b0d8491647899b76198a332c5750a461564335913e8b735b242dc457983ce0562287cf7518f10b8e16082bf06a6095a13ac6651936125466d41978a92144c2c8413b80fe3314508411f80a20ff4bea835927a248bc56b81fb023e0c1426d411f80a2010c1ac83fd27a248bc13c811f03f601fcbc084db03ca06ec0b4411f80f601f431682570a3a2304405859080870ff4028811f1482065c42397d5278609d403f813b06b24f4491782e315ae07ec0b480e900861524b1a42e38c5a5edc47c85e5126d04ee09d8ec9148209d403f819707fa014442393c302760b8c2bc940f01d200b42a4850f0b2109d60cb88470f19065e09d8275032e0ff468d816108b60ff41c88583856a136a0cbc27505c6116c520813b0daa1b5c1fe80510b060d4c1a6807f281e03a40b08197005a394437e849b09a9160e13a83fd1a362904917824b00fe09041fe80510582)) (q (ReplayFast.packedGroup 6 0xa22673cbcd18222e5c4b78c0b12e62f9441d8e6118122de42018b5319ce08a46a7825b2525353e41d80490d864a0c40b8c070a5a253c3dc87d51f523d32673c971072a0e4423081bb1a6a264c4c8862f224224e41ad80a3013e0c9499f88170f621a343c74aef990e2de45fe86c316a62f344b6897912ea303ca5694d717ca302c5778b970806012441d906f1a9e30245ff88f719ce08a41ca80d10292040c0878cfd1801339ea7e829f180e096c9414aef97fa2bbc40c8831104e301c6049127049e390c52c92bb11ee4e0c45994af055a203449d84ed263e148c07c913e95df2f344bc8be506d225b4607894d12ea302c4bb8c0317fa2d4c6738d4f17fe2bbc4a2864518021b143bc8cfd0d2a040c29683a7074a096c2379383135237746044aef92f22f941b489751816252c74587b91812301c42288f72ef2390c28c968f14b212cc4068aef252e03bc237867327b226a26a7cbcd12f22f941b4896d181e25344ba8c0b12ee300c328863f20465e0a643cbcd190e25dc4b6897912ea41f46018c0f295a535c5f28c0b1c1625341b483fb1b8a353c366800f20ff33a45ff4c879e76321c83f507d92ee25b44ba8c03181e52b4a6b8c0b129a1b5c318907d1b8a26b402892cd109e301c2cb8bff254e221427a863f0cba259c3e9507d8c6225d4605897917ca25b46078b53179a2e5c8378c092007210c801506f86d225344bb8c030f7e3a2c34082670c7e30041d3902917fd400e47b92672691382e5fe8b97107625b4607894d12ea302c601906f180e400c4428bff1e5603dc3698e0aa0df2f344bc8be506d225b4607894d12ea302c5a9902301ee4c74b47883d18121efc3408267180240ce1d39029820633f2811cbcd12f22f941b48975181625b4607894d1f5e2d4c5a08afd15622ffc953863f0d7246c432e89d312963a2c27a87c7181223dc41e880f0fce096c43d88c1074e26340cc80bb25e9321e5a98bcd18224d2cab28f3b12e625bc6fd8be518162ffc1b489510c7e321c5cb902317fa20ec7308c0912961ee49498f8b180e096c08188b1250620f440996c70fce23ec5a5803f14131b345045023972e37ec5ff8951179a25cc5f2836912de302c8198e611812210c4a590230f7240a2819cb97103220cc8119029ad1e301a811c6310dae2aecb5287b504062a6a643cdfb17fe25445e6897317ca0da44b78c0b1b8a252a5a9cbcd260a3224aae8b531e7625c44b98c0317ca0da44b78c0b269655946fd8bff1606321a6fdc0f70da6424a6f8d2cf0b652d4e9828c89179a55744ba8c0b1b8a25e45f2836912da303ca6b8b531a9d37163df87b918125e5c6034b53a60a1b345a94d4f92ee300c4a68d1f9efa3002673c229049e47846034b53979a557464493050782303c4a68be506d2003c5ff8f3b12ee25d46018c0b0c7e2d4cafb4c87980e3036425970a96a71de4b6c9786801f46849d785e3001d2cde59b8c0b12de3cea59bcc11166e26ac6074b378f7e209c6088bcd16822ac44b98477136630344588e61172e3ffc5d989532b324452575c05517fa25cc5f28bcd06d24c145bc896d182225c4601896f18162d04558934b15d630245798c0710965a22579c8270f7e253c4a58faf0c9a0cf44ea8f712add2bae4b69565269601544b98be5179a0da49828971180625bc605884525765c446038abb0f72253c4a5863f0c8a4a4c5ff8c0104b64894362880f058203e4494912095b712942539739007d08360288fb1025237ec0ee820c95975d9c946827f1936336c0f283ba8cfb1e1c3c2867c958f00e401d8b4f15e92a3e1fc845b09a92a1e1fe8d4e950305ec1684a338c7e1d84a4440fba18655445e64045894e00fa00cc37319ce10a41bf80192cf2558a00cd67d1859005e2f2866e802b006400a8017005a463201fc017002a0064837802d805a4d7c33e9755150d00b633e8a87159640cc00b8019002a011401f8997136626ac4da89b7190e2b6c88c9221146600b459b8ac7159e2bac5408833046a1ee469587d509ea21ec5518a8f19e62bcc39c89950cee19bc22f86d301f52b1e4d98c870cfa2a1c00b8019002a01144778ac695d719f454380170032005402296cd107a518a555c5411962069c1798aaa95af01242e4467d806a488454489b726bd00d600b8019002a2d4c56d9199159640cc4148a33002a006400b8b5315b600b459b8a8926be491456b8f8d15d625bc56787bf13aa3d9c6e28a8926be236c4cf867d00692d4e54489ab26bd2c8e4a3836506ce275c7d589f911ce1fea57bcacb2066491400c801715ae00541f2907d24410e861e9826719f211ec23e83691a2e5634340431184ce0f4c41487fb128e0e9c1d181cf0f82200483b83a1021e04548998cbd211a0c42544c019002e005485a8b232442347c8148a8912ee2d4c9228b232442408c4c1952119fa2bdc3228df09a3f2b5c9228d1ea0fb0f041e997cf15d5408e00b8019002a2bcc4bb8b530c7e2c8c910924520462cdc6b19029151237c65198df0a047005c00c801515e625dc5a9863f146647b46f8ce8b12ea2b3a694c7b90f192b2e565935f00224884591c0170032005481140358ea200d2565c01115950bde17b82bc959726dc9104035adae2bda008c011223200d44da935e9513006400b801523712936381917a806b00444b695208023006400b80150022) (ReplayFast.packedGroup 6 0x4a4a04cc099013529d604e85e51c860fdc74985db2e36179c337839301e20e4412084f326fe0154bea8553007e29d494952f58c8a1a1a966ca1903e94a4e45f928d92ea512a53ad5c50dbd02761fb8f53261629d204dc09d013600fa924c3f70726528403685e50ced475e477807d114624dc2ea897d23ae21e2913c97d17f54886451862f126547be4b7944b11de2114407896f28963ceca1388ef108a461455b820506b224ec3148ed9232231fc12d827d007e47b45fd9221232223bc4229185156e1164a378bc9037601b41ac8ed9040a24ec314827d007e47b45fd825b2fb62f8c40691ef150e2e3c0ca8c37227e2d2c33b522197c60d64ae284d728de47be2378cf8a3db4ba424784d6a3af402c87d5199840e46628dcc1ab2719466636b8f18a32309fc42290faa31b23ec47c803ea22b1ec43d786310db9431e692869ca1874114ac38ca4a16b29cc26a509d8a9a3d0277dc4d509b23beca97508d8f0a1e1c2a796ff007d41f64a290c6a0472fac1b48bd29f530fbc7cc4eefa9ae25b4ab24e0ba46633f43bc873b0262475a6fac66f0ce6146c6a7c0f900fd321e368902696a71b1467e87790f5e07649d34af38c325a9c34a4aeb91ee404a1a5c7791351048e36287790d2a384c4d440fb979a0d2c5d9836112a6048c79d896f12e2302c6018aeb180e1ee468f81231e7625bc6058aeb180e1ee44b88c032aca4d2c07d834b1766254c5e6836116a6252c31f8bff0e72489406880f507022a6c7c94aeb82463cecab2934b12e62f9407d834b1766254c5e6836116a62bac60088b112e2300c4b78c0b12a62bcc6048e8b0c7e2ffc39c92251d9e2652579c8b112e2300c4a9934d107a3f5c5fe87e7045213d41bf8541084e03444ca92250e022ffc31f8e3c95d722c44b88c0312de302c6088bcd06c22d0457e8ab10c8a1d847d78e8b129630243e38fd704520dfc2138431132a1c0437786f10b363dca091c0fb06962ecc4a98bcd06c225dc4b689751806303ca5694d71816048c600864515d61dfc3be89a115e657da010c6d700a20082579c03f176642bc5cb8af328ba301a579c03f215e20f4bbd96eb24ce3e843188b4a95d725dc6018bcd16a60d2c5d980fb12da52b4a6b897917ca25d46058123180219144a9953915d626a42378af31812321c3dc8c0724124a0a643c9791ece2f92579cbcd06962ecc1b0895301f625b4a5694d712ea302c4bb8c0302462bbe7c88c0095d7232c47b88ff181200fc3df81fd1a4e37d45fe41238d9a1de434b81030246049c99789a908de397207dc34b17662d4c5bc80fb12da25e44ba8c0f295a535c5f28c0b15d62ff40ca8bff15de1de467e86c52a721a5459b88f715e6211441e8809172e301c11a8d4e966f156c6b5801d27292bce4bc88f7101e26a4198924895df2de45758bfd01f625e45f2896d295a25dc601897506962ecc4a98bcd06c22d4c6008fa9021e19149658c07181220f447b8eee95d703ec4bc8be512da535ca568c0f12ea2de41a58bb312a62d4c5e6819517fe1b4423b8fa9180e28ae424929088ef18c470540fb96f20d2c5d98bcd2696559479d897308ee206c60080fb0d3e1af43618bff17fa1ce49128631213a448207dcbcd06962ecc5bc8c111e7655944b98477103630044b78c0b17ca2d4c7c5810301f61b2c34b86990ea2153ca288c0881f73cec4b88c0312de302c6088b79179a0d2c5d9836116a62d045588bfd01f6302459b8af3180d03ee5fe8b79179a2d4c79d956512e62f94608834b17660d8423b89711806206c6008f8b020e040c9498f7112de302c4da895316822bf455887f11f5e36b4575821313ae370c4ef8a1d1456289c0fa8aef17fe03ec06e863f2f4610c46ae823a95df0d8436292250d2e03443a88d5d133e3bb41374aeb9766580c2a080d124490d2e5a98bcd190e2de45758aef172e100c8118c112696559479d897317ca11dc1b4977f0c621b2c1a5906f0ef61ecc0ec8696a0df00fc3bb9634869725bc605809f20a21ed455d898f069624e449e88fb1032398460450518b160822811cc8715de100c575896d295a535c31890230d96382e3bc8e0b24661ecc04f95e2a04718c44b68c0f129a25d4605897917ca2e5c5a98bcd1f52301c42496912d1e41bcb528c09229e2ccc9338dc495df2bac6438b79179a2bbc4bb896d12f225d46018c0f295a535c5f2894d109e18c473f8e0b18021ac43228fa9180e093c3f684f50a3e2ffc953865c9f5325dc6018c010c8a5d8c6054e0b8c6225e436587792a72339e34b87b303b200fa577caeb190e2de45a98bcd2696559479d897112e618c44b78ddd18062f9423b8c0b180e0da44a787b915de5dfc83f8739244a03e48904aef8d965dfa575cc87179a2ff4577934b2aca3cec4b8897312de300c5f28c0b06d2339c5758ddd180e253c3dc894b0c7e19145ff8c010e725dc4912838b132937764588ffe99cf25bc605897308ee30445bc86c316a62f345cb8403009220ec7308c0919ce23ec705839108c234d44c892ff06b618bc49e8807044e3772705c97317ca2f344b78c0b1076398460488f911f600fc02483690d862d4c1148f4d06723e2c6658ddd02063004124877b180e1a5c3dc86c519e62ffa6eec8f911f600fc4b98be506d23e2c665810318021dec34e852d26fe20142b790510c262a6c49e4dc58442))) (q (q (ReplayFast.packedGroup 6 0x59f44b78c311cc237645cd567d936e2ffab2ec0f32cb957deafb947b17fe25b4b3cc9b7186d59d655d96a5132a18bc69a565d87de0e4aafbd59f185e3204a3d94b72bee25b44b784b9224e1f9c3f48c3718622e6c12488291cc20cf45e8825b07d6511c1dd80d10206544c28b85132ad2304c8d38b7cabef51ec64088b12bee30caacfd59f186651ecafbc96d136630daaf1c0ed013112e645e84b8ab8b25b461b559f990251eca5b883d11623774b4795991576265422d8d351b0a5a929f5c57327d55666615947b12da56364da8c36a51f1df4947538589aa136c193835c85670acc5ff528f8efe00fa8dcc93f10d527662ac931f13b13a8630581e7007d0b8e422827f23720fd41f88b8f05c60efc0818813101e14b48c68131188e1ac46238f3b0d0e191483042e385c63a748dc83f1182231ac5e4895d04fe2114409880f2d8e5b747508bfb07824a3a8dcc27f108a48c47574e9d908a0fb4bda42e384fe211417183ed24624d0a171c84504fe204c2aa8549101e4634276801f232231ac5e482e31d3a30428b6c3f527090b8e13f884506b20fc4171849522ba01549638dcc9d3b311c63c87b912ba12bc1ed8e9d18fe25cc5fd83631ece10a46bd864507023154068916c9c63007c7c440e58296053405d80e49adb5b1c4098f8916965aea47ac8f311ea00fa48ac01b19be38c4306891491271af406e83e111265634a1d8d6d129246e2ac6c0dd07c2004c3e897b106fa06ac8a155878da21b2c6bd557783b607641df44fd9b8613f465f556f832a30da229c36906c22fe42298bc6aabb07a401f550d81ea06fc33944ab8142028c25554a3adde12c2995c7bf18b54bce3c3803e81df03bc04c43c786c20f1a949d4ab07262c3c122846aa37b162c105495792ae18fc35d91b10cba274c06d80d52379472e4bd84f110f13eb63e08fac806b126c24c80349ffb130499f42f78a3e4bca11fc23f05ee54327edc5491c1f14442c644ef97161ac462142fd8ef6472a16cc555031b1a543bb812d8d325a1c34a40b7920a1a7c05b90ef107a5a3c03f93a327ba3c9205bc9050d3e4a4c41f88411e4a53d49ee822500fa09440c6897b12fa3f6c28c82d901e2383c09683950806064c05b42d981320b647fe4225a52e4caa0c6c2fd120a4a4c41f94f51e4a210403e82510fde063428c8225244a51fc95f8395072e260420182fb19fa0ec4113938e844b01f44828f250d3e03c433680991ffa089416984ef0aae18d401f932d8ef61a5c0ec87ac89df1a5440b877909dd0bf634f8905252620fca7a87df0fc2557433794a301e24af42f382fd1ffa02649bf84f30d2a181c2dd4ffd844e0a1440486991ffa1a52949c9050d3e4e8c79294f527ba5484454955d01e24a4c3bc869526fe155c124932d0fda01f433686350f55557633992c3257954863f487e704a2148403f53dd81f21cec33952938d3e24149d18f252526026412496590fda14849ee880d101e155c1428279050600fc31a84030ef651fc0ff866d0f594f767a284ef122a183434a5293803e146494953d997161af46194ebf8bc2230a482d14726f254a49ec869f0d321a540f387770ef23afc01f813328c6413c42189052db64bec1f5934a9d7f4de4aae884700a61a7c9ec95290d2a1a640f3801d2a423afc9ee944b26961bf422d89951aea1e642c7555d8d3e4f64a94952facba1a52a90c84328c53afea94869f27b21a649bc869503ce3afc9eec83f28c53afe75f95290d3e4f6434c869503ce4de49ee884728c54f76097801b08064b5275fc01b2a521a7c9ec86990d2a079c9bc93dd00a6518c41f94892a42179475f5521819251faa44c30704a9518eb7396caa7bb006c1fb88af27ba22fc9ffc84125754f76a94869f27b21a6434a81e7269e203440b884704fa349479253d9aa52153c9bc53a798321d5c6124e719ce22b22788cf1127e14e360f391aaa6bf0fdc1c94dd3891e00fa464c07b00f2116407993dd119122be457935f12de374a9afc45b07ee0d6454d827103722972949d37f101a57d4b674dd387ee22bc22d896d1ba609fc14b9343288e54c40a78583246144c603f874706a657226e9cdd307ee22bc22d8391056a572437e4dd3a262116c6e9513188b60fdc4b99130915f116c04d83f710f64d7c68d839101da03244578a9b26da25b44b99293226344c49c684d3069a0a949cac80f2d8e24529c6c1db28f25b72898c4db09aa0a94898880ea6bf116c1fb839308b6026c07e81b512de4d7c13888411d554d7e22d83f712de0e4c95d80fd1d56162c1385293849e32041148819108e4a4c997c72118d54a4e3eb87d52c721ee44d98c749cef2e3c1ea8be294eb2f7c1ea8b8a8dc31a7434b854f0dc122b60f48e7681370fdc43d809d0bca176c2f085e71c86567c04d88b712da22b422d83911d26090404c971b09e619bc02a855326fe29d494997d5007e5164935c1ff24d61352949c69f0a5a0fdc22d8391045220644b9897125264bfe63594ff18aa2f8c5fd8c79188e1914bb15293a52630f47f68e24a5273b8c924c9b318a121de59d8c50813702742f285e72b3e390c1fb809b04f20904113915d10ee22fa8aec84506b20aea04dc09b013a179472185db07ee0264b8d924901ee0e3c02a9293108a457253ad3552685026e04e85e51c860fdc1c9839101e2090404c8a75108a) (ReplayFast.packedGroup 6 0x93c9d0828a88d74a9c60140eda012028c050920707723d646b19339094246041278391240e0264aff80ed12da513c2358523262d40267d481291cbe125c25384a509423d646aa93a530264ce4804828b2ed60262804c24926365964975896d072203cc460944f2011604e2a586cf0d3560467458c74aa371af4a8d536f8e7644fc0da936e896b03d439d84b499430144650580f8ec6045c6f4580d98a6317c3a98c44a173081485c56e9add231fac04cc030c7e2ffaa91d52d2a461a146cf810f16f55ece1248226a7cb4f9461752b989b64ae426a4b2b96562dac04c418983120262a05d6592bc60e4a935c6970d3a1b2c2ad4fe9840e1b5c3d64903807e240c68140fd8d96197a064c0fd01922f1266bc6b5245103f61b198088193335cbd98bdf1292511c22d839101a225c44b7896d18a231d463e86fd301a26541838fe91186032407e85e50bc21d3c337926b0d3e1b143688c43026a1d841dd940b0136029a7f4c45b117633141278205216a136c249932281fb30cc1c8830718ea251c6338eab1186178406480fd2d4e3084b848eea8193006c064948911ae12dc6378c851fd1603622d83910e021ce455d8c3305fe092c128824509b6081c3d2879b25aa1a5c8bd8c42af670da4c044cd7a896335c5ef83692f65335ea258c7b13564fc466b8bc506c65ece4bc961099af60341db83b9301e57d4224845909b22fdc10381ff2f66335c4d483333021335e08187510f3e1e6c3bc8cd7188637a461958119de24a3c01f828b1352183400d8d8d01fa434c09a57b3b01a0da45ef83b706c62f14afa84d903fe3bc41038d63041e2dac4ba8c752f6608a41278c67190a4782bd9c3951b220324bd98134abeb603c9858457076e358c266832523064a3c9a18b6b054a26a4bdd89751226463cafa80c90729603e1db84d3064a0e441529322b01b125c2488bdf06d22fda6a5c079198a09346a5580b929e3dd2c04c97317ed601e1c1866319d608c295cc327264544f61e98311257244dc08b8945128e44f47038eed13f1601642088af224d600e04d9790b0034fc4bffc96d0df95ff63d787b50efa18d2bfdc0f729555fe637886ef0336138465c57f78206477abfac49109a904b62aa812ca6ff2cac9bf57f3a6a21254409946307664ce29bfd37f0d263ab2bf8c1e92db95fbe07b914aa01b31648068c6087b3463440843c387862dd45d783d91799242626d84d303b62422bf6c555101911960dd8305071e1192bf5c0a103fe1dec95957e98ab617fc0509634a7032ffc5bc938117655f9e2c485571b314dbe9b787ae879b0344aff43c3879a0f0c5d957e583ca1a6a67bc27919ed4b962cf92e48d5f2dcc3578bb8a9bf537c07e4f2787720edc793801b05155f8e3d29334afc31cf453957df82ae0ef27ddc2611f755f76626863f185d5f66625863f18595f565be863f17015f4e03e80790e8e37aabe7d0bf0c215ea634a869920ba079c94f8674af472f4c3228bd4af2f311c3228c54a8c3518461b57879cea252abc1c47f19955dfe050809f122d5b665ca83631721033e0678098a037406c5df56cd8936135a095cbfb06c62f22020c12b00815aeebd48c36a1d343a462556938ec23792b48c333064a24d2998c49b007d473e04c803f25ce144cafa50c1813e5a4a7b1c8492d2139ce2f38307156e23044634cd3adb2334cad18b9702423d441e08f63175a26ac4d98bab1752116c68d83911ce60d5c55d95f7153622c4497858b2a1203b405387b5239e0eea739c45b0722346c0b184d3026e07fc9aa8a9b0c5257dcb3c893915764cc48c68e729ec7334cad18b971ea204841e08f63209b125c1db904d251e26a49a288fd231e0a2c0ff822109b250dc71989290e6e1ec2826c4971ac60d44ac993d3209a134c3bc87a10f3e06dc3cd955319ae2304a448d9099a7334c5cb89b713825aea669c1212d9a2e846698bad135626cc5d596ab1751334e09096cd174225a44b589650782334c7b1cba9137a3d8a669c2072eae4a3cbbf849b007e18a447e87b119a624e403684da99a7081cbab928f093600fc31491490d9a1b4c8608b9b0f621c0425f8cd2aeff081cbab928f1a4e2e6426c952713524d145d388cb12522e943df914919661b345ce575786a2126426c412182425b62baac1031c455c2e5d38885174549b61809183076d04865c883e116e23d741038f5b078204845d689ab13662eac5d493d31d2200fc314926d15761ed4366970b173949b622e926cae73265425f9558a7a70d449e9570b87823d745c883e116e2081c4d58bab13662ea499a8973172a0d8c4b88b9f0ec219144b78ba712a618a4b5387b11732183c30591d9174a5dec7ba8ba2a66b264c9368aba8243081c24b84d912da2eac4de8ba906a23a441dc803f02421df499a56ef865200fab6ccba12d9b26fc4da96bb97565ade4b68bacad57081c1fc845b09b64aac1ab8a9b157657dab53c2070dae1ed2b3ec7c3129608743ff56798e722652640c95119014a6e94d880cabef116c4ca559f82ee10627afcbb91ebe1d744bb8bc8a07703cc81d4dcb803e372aaccc45b153624b4b5b8392a96f0bfc1ad547b86b624da640d59928f625b4a3d94b7186e320422d967c990352dcafb947b1902567cb53967917fd5a9e1f583910fc20944bec559fa96e51ecacf8c2f186e57dc40c8c8117a2)) (q (ReplayFast.packedGroup 6 0x210c43d893330ff260c74788f726a961f66ba87aab0f73cc4c3cc9b12a8961de4df8e3eae932704aa24d2dae1e5d2228ac09d24b20fc469c8b6b026203fc01f85510a2a34b2c3ac9351e0a245aa4fce752fb2260ca01813d1c763204632888b111a2d645648b151d1e21ecab989c11356301c798949f30ea37fca0798772d3d61d635e894b238246c432e836906d6036c7b489e10b4261d2a4fce3b2fb204f4747898310f637fcb4f9877293e503ac3bc4971ac60facc3683b71b22413431782a5055624f2c3aca1703995a5e1ab9296a3bb46348ee9696b0e725e49aa5871825e542c4c0581389364d12b4bd18d002a0d4449a549f9c762534632888d16b22b2458a898328065f6438689571c6b0dac71a50ad87ea42b2a45c6990d2a049ca3154838bbe18caa16c5550aae5a5aa15d18d126d42b609488d69c7f527c62b4af7911a2214b5640b3a90602ccb8583d3281e522c71f83c11d225104a1584971ac60edc8568457014e50b49e98af711fa5676baa9573ae7e26fca4fc88518b550b66b1814f295542b626a84d3029e0d5c856542b81664d564d58f30a46f146c33a52138dae44a277ccc41110a30f271fc0b32e160f7cb4f4e3b986222146164293983e221460d40b3975602cc1ef8bc681672eac05983d3281d02cea2083c12906522c14980b32b52049491b93d3040e509a546c493092a00fa1ded3551f5102ce14980b32882520ca458fbf10f62a341de8e5f3026096c307986928590ef6a208e3f07792a3605982932906522c7df812915190ef662294410c4e3cc41e08c7710f661a44998c7126c601cca018761067a096c71d83bc951b3114a2086271e620f0443d8e3f30d224cc546936300e6096ca0183b70ec238ea71fc60f2afe509a546d44118ee21ecc34942a852751041e09483291621ec4bb84971ac6500c74883b71f52040c6228293014623f4baa8c5f2846388a149d18f246e26a4bab95530f4215e2059d48b29060f041498e91016631fc97e8ef9007d02cea41948b28820f0402b8293151a3114748918d2e3a21ec71f92fb1a720edc01f8103050a566c2a980b3186a03dc58740b3a42602cc62f521398461ab4a4583c1288261b42d5949f23be500a71fcc23188a1ab4748918d1f7e0f04634941d26aa50643148939097e3a4c61a8da5278e38fc67950ad814e0e6271fc3c1045242b41cc429380ae520ca458293151b3ea484c8497284d0a4e63883c12906522c6348c231f7e50745d58c450d5a14dc1498c352ff63a4c07b822908ae029c81a84f52ae6500c3228e3f242631fa149cc7118462a34149881ea917522cb85959d07ca301aaced70b110a5672b4fd69f177d520ea41970b07d261be5c48885170961b698584d509a608141ab807eaeab4a3c4d44ef9a88223dc77c934518d231dc4bc8bf912ee500c43d98690efa1e1462f8c45191a1914c35940f30620d8c5e397551ac561ae1b4980a9df351044bc8bf918d231dc47b8977280621ec237849709361264aee940f06d261ac47b8ef9126561ae4228bab07a6602c3228c450f0a0e94081933cb0d3210c3138932b0cf23dc41e8fd725065a446e258658f3219bc2b98b4ab0c71b142ab8694ad9b07fcb665861a292554c947585f86aa49d2c2ec8b51c59616e2f18524b0b348c41db5825908e01caae5c0690ba6172cc128fd32b95615e28288310d72251469589e9046a08dc1178fc313ca369c2e985cd028215c406e804ab0ab1b3464e48e591ca3402c29c3f32b8d614643d8994b09f081c5435145a2f619742f99144b09b079409a584b8442094ac24c7b91dd5611e4a387f5074d5a264269688b08b08bcc14905eb087081c1f984d8b083213c73f583f9cbe420c13d8d24a6670d6424b8d63307615a40ec9332b07b125c24d86c50f6652cc8a492a1165d60ee24b83f109a500461ac8631109e5f6c49e88a1116222e454d8aaf2a1208143078fe309ae0cd40085837b06e1fa2c1ccd65116229cc7eb9837932a093455d583590623caac19c7b9152d60c6322980ab05f1c046ff582d8a0a2d6a80ec84104ea4072c15c36701ae0e0ac14c94512921962c13ca3104dd60964ae900f0faa1f4c11784fcb04722a4a9058218d8e4a42836c86f10e2234c468906cb03f05eca26581d8a265c6ac0dc1ff0f61606604d9126a89b0da44eb8dc313f24f7ca2658178a9e1b2c0c65815a5160efabfcd0930e7203d469b8cc5044a091c075412d814204b493157ab80825dae0c080ceae870fc4bda56b98da619cc69b80ea9d6f18d42ff8eb6ac0f1cdc94b879b2d7156b601397f8aa331a94a8c48d98d5a2362357c6af178136ae3db8daaaa472574a484019895e00629c9c67b2a454d6e01397aaa2ab007c8aa4fd199023f428abc01f22ad4ce66409742a39f0d84b034e6190523982559c7bf2b591ace4ad86b283174e4c64440f18e7243aa04cc0f10131061e0c380988303060404c412f8316026207fc12f0131039e073809881d703ac04c40e981d2026205cc0b90131007600e80fe832300740c8401b80360642099c01b026504d600d813481db402407687790f0e1e149d291bd1aaa0c944b684d929ad03b607684a1077204c48c789a88a472eacb1e8c2286870f8c1a144a1894e3552076d009240e028405180ed0a964d6c8e78ab3049e0a2a076c0a32012481c0768d910766) (q (ReplayFast.packedGroup 6 0x1ddc01f526d892e0fcc103984324da1352ad6c45b25720e429e5d44b295a4fc43bc84972741217e4bb8c51128a30cc6408b65164225d463a896d12f21f1c63d8bf70e1a46c437786f12796166c42f817b2b3a56b2573c39504a22b9c1c9510b929a253c4a98c0f180e61fc5d9400781c6001cb3244e58a5e1394885813f0ad962263af876313f1621e29b8bfcb0ff61fc9bbcac308c24ddac3fd87f310b331487fc0f908c643fac3fd87f30f662063f7838f132961fe33b987b8a4234d44ca5377958609449bb8396b0f314643f75377958609443a18cc50cda1fba90dc07d1176486a530ca610d9e153c824883f024e1a5430793769ecb3d944e08bb2b0ef2eccc3b89c1178d61de4b68bc930e726dc5d9586f849a0af2bf7c3b51cb65382becc9ff307d5b163bc86952d8a4acabdec07f252e1eac2ee866ea9a70cd4a694ce78ef223fc47e892519cd5d260ff803eae17361431a552baa56310ab4fcbc127174e2c6174f8f9f1e35b2acfd2552ea9567621b898caae70da4581435d83fe135426c845706b9255e3868956aa8b201c1db549f970203746145403811a2bfa742c2671d094e963228763021a1a129aac9b1273245d401f533787f65fba979c0512f7a18c436b8f030b2e13b493ac0e92b3605ba707c5471c1d479e3bb93989e5b1dec7964ef98c1a245a046c08d2e910c763ff831d0ff13a3e5a986729c7f0fbc7494e3b80f618bc2f1912095ef03ac0b749b18f0a4bca4c2c35902a90a4e94b90ea82ab18c493a408d811a39d47478983135655cc798897728060554b4f898506ae0d44947829330de24a471d922d06c62bda494d29719750a4e4d88293130626ac79895731d1e26141a8928f06ae0ce40468e3f25b602ccb8581552d3e25dc4c380491e9a0a8411a825b18c6527c1339297281e125cbaa8929076e133c3d849b1930626ac79895731d1e26141a8928f06ae0554b4f89772806261c318957f30de26c43d5929722e238ea4d8d5870da226c24c2c983011a38fc0aa969f13563cc4ab989871d1e21ec81c91e7251e00540ff89850f6624f442a95871a4e1b44c3789b19bfe38ea4c2c9832ae621ec747808d13563cc471f91e72072005424d9755251e0554b4f89772806261473a88ad0c6226c41b1922d1c763df477c86c50d2a48ec59b51e7aaa623fc3188855126938fe4c189ab1e6225dca0195731d1e21ec71f84992aa6564c31887510ef21e841498ef927aa2a1c3568645281e3794c374e3f90f63a3c4c1957313563cc41ac903902aa5a7c4bb9403130a023473a928f002a07fc24d978109b20fc4a0783611c7e18c49168e3b1296191477c907d8d8a2cdc34a4e3f82aa5a7c4c18e8f06b255cc43d89ab1e6240e400a81ff093613641f8940f06c24a3c4bb9403130a023473a87b3245a252c71d86450d8a3be20aac98313563cc4ab98e8f10f60554b8583591c7e126424d8015207318a4abd4e3f86b215a4aea81ff0c5e554cabd80149a270fdc1ac849724b2365cbaa83b703fe4cda0aac98313563cc4ab98e8f10f60a44689940f092e0fac6b1986d209a0edc03e862f3086029cc3081551fb1344e4c189ab1e6255cc4c28e3f1a2602346318291130602cc4bb94031cea40e47be8ef8a073099c4a5897720665f6271fc983011a0a4405989ab1e6225dca019573130a39d44428c6d04ce38fc4a5863f0c8a38ec8198ef89c7f260c4d58f311a270da457bc979136126be4188570811b0234ba448ad83fe24a431791ec811b02344c18e8f137e38fc9aa84e98efe604a046c87b1d1e02348ee9876811b023474789831a2626ac79888f72b39074631f850523cd02364c1987308de3a3c422970b130602cc68988ad281e26c41b48af7011a33e4131935518ca226423789af130625dc24d9403002a17ac66084392b3d0236632889915a226c42378983281e26bc0e184ad12ee500c0bc808d06d2106420f8cf9074a262c21c821b0222074437986f109d240e257bc983281e26c41b4846f135e26ac79889770936500c00a85eb15ee05e41d28419083e07444c588630de52bde4428b5915922c544468369129a3ebc67c826304be2bdc7b984390831344e4c18d1309324d52689c98326aa3a3c1a888fb10860a4c4c18845016620644a688ad281e21ec4bb934512f2554ca01875130ee0d2c3d0862f1df2135c3568645084e4c2cb4f924b129641f46f08d7d0432344c1c090a320d61a0c3428c6517e202ec4e3c533022e51324d8cbf5110a2fc2456c983115a4d524d7c89711163192456c8ad092e5d22456d881115a3be44c186ad135e1d444bb94030c8a61fc341852d209e4a3cab949afb0fe26a2456d87f130622b44d58f31069655ca456c8ad0aae260c9a89545135e005425389b11e6126be456935113061294c3d48ad90f63a3cc3f89af273e22b471f869d1306205c82793a5310922b6456869d0d321ddc6498327007d26bec3f8983138e38fc1a58f31135e61e24e3c9af138e55124d7d87f1b3262047478983135e040c09480ff30de5fb48fd881710325c2c059825b07620ecc02486c30542052c19c81ed09b162164da8f30935f21ec747987f0d3a1a64c428e3f1306413cc43803f0f0e26bac43c87b1d1e1a7434c98851c7e260c3c289af935e3cc2c42c77b0eee1e74a74803eb10723e484e58818526260cab98e8f0c62) (ReplayFast.packedGroup 6 0xe0406887eb10f6227c459898d1e665d4c380880b1f5e0ff41f88b832c3e4b04a1889a912763c1c90b8632a8632b1458888cb11ee23f447f8c5922322accb2381c3059a51323f5c3591096461478287eb11fe4464615978119a9496e1ac884b07820f8426c8b8304022962922c43512b2260c1b98407045239b41ef83c907c20484b0f8b8306b2093424b983b2ea22a1a8eac84b23091fae42583590fd63c1449e85210a3e18ca6d9c3f3092e564c4d488fd298d2d86425835907e20b0a430cfaf10c22d826d4c6e71dfe0854a7c496992ee25a4511c9bf189125a64df8977086a2564511898d1b5208dc7368969115625d47994da9886a2564511898d0e221c4c5628b1112ee1f2c1b189ed12ea3ccc3dc894b0dca3bfc663c2cd10e1288e3e48a2296c33dcc20e4a2392ea02323e6c2f114461f3253bc5212cbd2406b7397f091370f0476647cb886a25641b187cb01a20e041ed8b41135626fc4de8b6d16aa29e45b247cb80ba0164041808500b6020444d96ad0f962d2421a895906c6240443d898d135626fc3808b6d293a2d5489f8b4d0c8a252c3dc897516c124064ac843514ee2d444df8b5500ba0164041808500b6020444d96ad225a2cc43e58b4906c624044a58645169a44fc380898d011a26ac4ba8b6c92031edc3dc8b5d16c226ac4e089bd16da2d045b28901150321148c24a778dc636a244dcda9137e2d5444d89bd16c9226e44d89c11681226e44d8645169a1f2c5a486c5086a25641b18a771502034489f8675252e147c1ab89ab16da33f43bc90392b261a5492298131ad52a06362838129520f7c1e48b2d1662599459c4a778d8a22d44609297040a26ac3d7877916d9226e3e58b49010a020c040805d00b2016c21a895906c6252c44d898d135627044df89bd0e022db45a08b5516ca29e467a83810452034464f913f14ee227c4608cc1040a1efc5ae883d11ee20343f684ed0ab24c7cb7387b094ef2d145a686ad0fd23f5c40c9580913721ec4ac836312961f2457080850106020402e8a9500b2016c21a89c1135626fc4de8b4116da2d545b28a7919ea08a410c8fd71f723eb4745889b14ee27ec5408cbc94f30f7c1e483e116622ce45968359092e610a3e5c43512b20d8c6d9898d135626f4a4e863f12961f2c5ac8cc716b218fc4a58b6515c20214041808100ba2a5402c805b109220f45a28fb90d723eb474587c30be6226c4eb8a788f971f2c4b58de0998f25646d98435131a21ec3f487e7045213d4736896b198d43465ac901d16b91f363e690d09b671c346d4c9ab2939331e4ac865d135618fca4e4c9f8a3e1b4433a492d92ee2c323a2c4e3198d170e2e885cf131909764a983e90d8636b47f3804916da2b74594902113da369c51e8a670b8631cc12e82290e8909764a983e91fce0124bd88f4d053e36a465e825d068d1d1663e883d1fae22c43f68c7f09ea26fc8df45c386c6254c7458eff08870b34a1843a186a2081cae384d900da510a1bdc07d00f21d3204bc0972a7a31fc6398bad18aa2db456e8b29252e30dcb5d837b2f86178c779944b040e11245fd836912961edc6358f630fde309402b838f0d7205cc1d086cd188d0dee94b96bb186e54f4380837b188e0e4c38081bd01d201fc2f185d9088655d461244438d7256c21bdd20b22f504fe72f91d51f31025e5d6806d0bce01fc0de809707be63245e440978886179c03f81b9037a0664036887b2a7a31fc6398bad10521c04a138ef328961cec61b96bb012e0ce44978351027e1d145f1826706f61a7c35287b30b86311a1bdcef30cc2263414d822906f62f241fc83988e8b3bcc1f984d509162fec4c684352cba2f2209fcbad10522e3c02986bd1bfe2f2432e866109ea04fc8cd8be2827f099c1508049027e30941d38591128e327a221c5e700fe06e40cc892d2896025c94b9426812f01b463f870118e62eb4414953d10f6635477984d708de27045b68b29186e1d14b5d925b171e1af46ff8bc902c62f8c330898d1992099c6d9894706d20ea43fd87ff0886042c09f83130bee025a92dc87b2a7a31ccae383f907e62f245f1925b06c2227cc6bce8b18f163565d683c107ca136c608492d925a512ac69c511076a19d2c68c829107630948398c72b19f1af45c758cd90522eb2c65c3df175963261e08392b18f2f8c1e98bac9e2f040c78b58c5907a01cac61c84500e563067328d2303ce04cac55c6c7275e419433a8d4100a6026403f85473155446e4ca911b01f23312c5fc7bd224562f6513823ab1770b2c1904b5b96b6224496e44e193c227b450b89d709c20732853d2fb214e0ee2c5cc1a3034e0532c5bc305037601fac5acc4f0e1a30c2c59c62b316314742cb58af97162f7c6f28c42b15b498cbb558ab8bbe163a1f1c0f715cd07ce0f983e30295628e31798a2b1532f8c62398a9128a44e2c54cc47226a2f8ac53c9d7311162960ff91ecb1471cdc89058a180fa179cb524ec58146027c3c74dbd86c23b12654c52d1b79043608681091951627e56d9342ac17311cb058be2a11b4234732589d8c7e3a2ac4dc52d1dc51e263c487d883ab04340ea58998206358aae6d5cd18e523366388c7b119a31dac4bca8d25f600fac4ac4ff0fb1624e3e48f4b103a62468f78c72b11f45ec623588d9c1a3ecc3058a8d1f31622e4238d86accb04a47968fb322de))))) (q (q (q (ReplayFast.packedGroup 6 0xfc47b886310b61fac4bb895906c61284146806115de03ec29ac6c51e5901863f588ff251e23f401f866703fe018429a46678d9a48ea29ac7eb11fe4a3c47e88f7119625dc21a895913060dcc83e97d507c252a467a949f01ba08a41a7808d2ca61b944c644a1803223f447f803f11ee218c42d87eb086a25644c1836306e63a2cbc3933b03fe0d3c1148e6d07820f7c26c835902410d3e47f928f11fa199c01f428d9382006447b886312ee2d1c14687eb11fa23fc01f81ff251e070c4bb89970f9610d41b1834f2f460f2487c84a0869f265c6bd87eb11fe4a3c46589770a6a226c4c2829330ba0d3a29ac85b12b20d8c7d7864d0c8a14d244dcb1b187112866bd88cb10b625641e4838101a2030425095871136191458dcc17138f209c70a489b96122af44a29587182a209c3fc8ec32cce290229acabd0fd623f447f803f03fe265c6bd894503864a3c46587cb086a25646d98b7f07c252a467a80d104521284ac38c15104e1fe43fd853504b63eac5a18b9c89431ecc33989250e021fa4046898c8033218c3f58977132e10d44ac8363003212844e389a92eaa0d2c4e08b1b1d1635ec44d8b4792d219146004b1b886a25644c1836306e64cecaa9925906a21e643ce8ba530860f7c1c090872d3d271e3f5897712b20d8c24b84a5094e269401f862912d2271cb3596350d8a2704577cc0930123a2a4e3c98313822bbc99d49699382300a250c01910c61fac11384691266203cacf8629094111a68fd885b0fd625dc21a895906e6206441e8843011a0d3c4c68e710e021c3438887130f5226a4baa877d25f6413c1438b4b07820efc67a928b272211a23d4c7cb08de125c25284a72b1e35bc01f82cb059205e42f58cbf194a0ece4e08afc844f1de41a584a5094e5f9c99e83b3271d0066431885b0fd625dc21a8959080e089c3bc834b0f52006441e8845011a0d3c4c687010e1a25a44e3893928861ec426384a8938f1fac1a589690ef210d44ac836306e618a4317921f2e5e564c58d8cf50702034433b846892d31fac1b984e903ca2c6c67e846919e900663f58779069611bc6b78175086a25644c1836306e6101c49989350c325fb4b72803f09d2079458d8cfd0d2e0e049f686cd01a21f9c9c080cf2ef200623d4c7eb044e0d2c3bc89c10f5203ec4999593093618a4b6b47a98fd6089c1a5877906e6270407d959309365b5c81c862906b2131c3d98d0b10aa3d6c3d886c512d2334467a422790c6216c4bb87cb086a25641b182271d16252c3e287c70f525e1c4e38c3e8f53218c4ac8363044e252c3e287b910b61fac4bb87cb086a0dcc3d48b47107a02346258b151592536c5d1898d0e221c4c1c090250e021c3406880d3185a19cc3698b84968f24cc49a880f101a18a431896e5168e0a223d4c845270624d48c282a51fae119e4e08c06844f1fac4bb8997086a25641b18d7b044e119c4998935101e203431486312dca15645a5803f003e13a41448b1b06aa0e0494b906688cf20f4422834f0c8a2e748968c3c869f2e7c8968c4a844f265c6bd87eb12ee10d44ac8363044e226c146cc3f0c8a3132113c9971af6218c42d87eb086a25644c1836306e6101c2338b1b19ea0e0411480d1192626a4237958f1ade0b140ba822721d619cc33b828d069e24e4185862f0f5254ea1a7c34f06aa12a40ed97bb2a750a364a28fe6844f1c0494b898d2bf60c2ca00808d03ca0d543f78519051a089c0674c93932e35ec9478c930ce61e649399296992725143688c93069e3f9e4e096f891373ccc94795530f321e743d0867311365d5a799c9a9006a40e43148357098e4a5c3d849c797b62b3458c83c919ea0e0411487e91092550c60e89c70ea226a42378d6f189a1d8c3af981e938f1a0c81789c70d09218e4318975159f270460548638fd625dc3e5843512b20d8c4318975011a313c58e8ad118ca2b3c896898d19ea2e9c3888713046e27b46d49787108a34ee27491dc90c71fac21a895910c608a47368975159f2b3c1f0820717112b3e1b983df07920f840908bdd1712125c54348638fd6218c24d8499007e4a3c81c862911fa0d5c26389330f621ecc94b88490fde25a669d948509da1842431c7eb1306218cac99527135223f456786678fde1fa40ff97bb12ee249c49296cd0f621ecc33397c290c73f5c3f58779251e23fcaa983510c621e643ce893510321fbc3f5897709ea25d46278c4118da307c32286ad233d1fae4df87eb12ea316a3f5cf33086a25641b189bf0fd62e841ef838101a233d41158fe7254a260ca6b896918ae49145628b1112ee288c3e58faf24b6263444588611ee6252c20c94f90c7e1914326846f10c630acb1082310de603643a88fd71706564c4d486c9235e4d5447e8d6b0d29496e5628b110f9625641b187110e2627b47eb8da922333a2c62c4f33937e1fac5d083df19ea08ac4ac8fe712d2315c5628b1112ee288c4c192a50f9610d41b1887b113e23044c68f3303321c447d789ed1ee636a420c94f91d16252c237961910d24d143a886f68fd726fc4b48c57158a2c444bb8a231306535c95287cb086a25641b1884b06b21fac237849b092e1264ac78d6f2c3e44640bc817b079217ac7828cf510f6227c10a898d1e663ebca2647eb9306535c952835912d226fc62b884b248a25dc51187cb086a25641b1837324b6) (ReplayFast.packedGroup 6 0x8a465c8c2506b20a445948029027a037402a8c3705860af41f8825b17c62d3c1d18cf5021611ec623817f0d8a36a44c681ff0ef6469265cc0d106b225644c2884f2fb621ec917898d171e1c0406e8c37193e1b44635867129f613d48c692d118e50c5e21a895906c60e0406887cd08d612844d58c7d070a1f2c20c94f908de0b1410a831705ce613c5c792c101ba30dc65c81ff139e36f44c297db193e1b4443d918d18d62634639870125a213d43384dbd840a07fc237984f06b200a41148c2500aa0b0c15e83f109962f8c23e8cf5188e1b146d48c6b044a23041854da984b62ca44188b4f020636a4639827904fa4d0434c4da994821f724e7c291165200a440c98c31096213c4228c5518d6273c6124cb992b20e04c278b8f01ba30dc96080d106b20a44594802909b2135c1f88be31b5231547298c251b7a2064425884518d6273e63989cf1f5a426c65c4dbd9ca60d6411489591b7a33d46234e53930a01b46cd4dbd8d8a36f44c2806d225136f61ac8055227e1c0439d806d131a46144658dbd14b231aa6dec7c91b5662440464da986b2630c3928d9b19ea311c3b786c50f5d366e368912899eb2e3c087822900aa36f415e4b1b8d8a555462347cd88d612844d58c7d086a25644c183631de6509c1ac87cd070236b40cd8b8f29de10623e6c46b094226ac63e8ef306b2260ca13837307820f84a378b8f10c211bc5468d6f168e05dcc618c5482ff225c0bf46e7905650820bfc02913c227b43e68a1713ae252c325817e870b11ac21a895906c639b41c280d116361b9a32bc0270e36195a668c16902da1b5c02b4b47840e2bbcae34b1b9306509c77983c112b20dcc1ef83e113560484a378b8f06b2366c43082072b8e2a3457798c310962114bcb8c6b1ec231ca577c6291e0a24ec783806d23f9226e1b983df02420f245eb8bcd309e543a430c35930851b9e2359364894311ac4c18919289511ae4c18019295a005600c8015137a25d463a40158fd600644c18373080e26f423583c107be0f241f08ba917be2e2c24b820730863bec26a93d506a64be4236928f002a5d540df948088d725dc00c8959086a26f46288ad50fd61f2c4c1836319ea0e04235898d0e221c4c25089ed1f2e08dc1738ba918ce105c20e846f0dce1ba4745886f2c1a232c3d4d7012ea9128600c897718a21c34619870115aa2c84068836312b23ebc3f589831b52252c3e387b913ae319c0698c9f1716081c3698f112ffa1774338446b8032256421a89bd15aa2c844bb8c5119ea0d8c1c080d104523ebc42d87eb0f96260c43d888b288201844a586450c9a18fc6218c330ef21b1464f86952d8a14b41038b8b0fd236b440c978b04623bfc5d4821310821ffcb06419faeae4a3a030c7c7111a218200cc7eb12ee10d44ac801910f626343808061033e11ac14689c1168d0a3614686c5124248ca235c19f00c210d44ac801910f6263438087eb12ee260c1b18373080e11ac3bc928f11fe12641a884a11276226c1e087a89137134c9f197528f5320644a2887b0702034433b84f50fbe1f4c61e8f7d189511ae0cf843512b2006443d898d0e021fac1b184072b262bbc234d59308d1067e030843512b2006443d898d0e021fac4bb8997130635ec3bc89c108d6564c0cf846991fa47f40ff8014833f25dc4c1843512b2006443d898d08d24f944e0846b0fd6265c0308d7b0ef21c041a5897508de067c01a8d6f0c521b9c3d88bd51852081caa897d488d31fac4cb80611af61de44bb8983086a256400c887b131a2704235959312ea23dc44d9345243e067c3d44061886a256400c887b131a1c043f5897713060d8c03089c1129611a43bc834b051a25d40cf846b1636564c24d93e5243e1ea68af8e530bb616f2234c95906c600644a589c10fd610d443d898d00c21c044bb898306e611a42358b1b27ca226c4ba98b50f721ea4941883d2ef62304649877d251e5bac8578351050e3e84758915713b1324e4d495090c525b7258dc7bf0f6e62d444f87a9985a1c34625446992b20d8c00c894b1382101c3f5843510f62634030870108d21ea458d959315df26a424d849715dd2c6e4ac898306e64a3c24c84a106a224ec58d84d72f264f8c03f8a8b0cee1f7c4ba9786963741c410288c11ce9128694784990bc224bc3ce87a109411ea660487bf0f6e2b3c44f8c0689435e4c03f8a8b0ce511a64ac8363003227043f5843510f6263403087011306226c3d4877d251e2c6c2348c9324ce1e742504c93a51e0d444ba90af06e620f4421913b19263d6c1c080d10cee19cc2f2879f2f2601fa649cef1209e610cc0a44698fd625d44ac83630032270421a887b131a018407d8acf08d2567a58dd0af2fe2126441e8b97225a301a3d4c7eb080e0d8c4ac8019086a21ec4c680611382226c38089a912ea067c07d959315dd067e2378d6f033e25dc24b896915622b3c38887a895df00fc31487ab0da61ec487584a92a1e54242638381118224ec068867720ea1794be7489b813e13a4baa84a701f5218e3ce986489430a3449598652d950a363bc834b0d8a33f487592330d2a19bc0f2862912565b746b540618e0223c447b88fd11fe2484947803f0f6207e446097868033006447e88ff007e23dc43187eb12ee25641b189c100c2534c24d8c0915de3a2c67e8b4680c3270400c88fd11fe)) (q (ReplayFast.packedGroup 6 0xf941f48b3916822cb4a2389712d56034407b895916a22d5465b8b48a0cf016c02e80810106021402c82992d5a20cc4e782291972478466042999c320a645b2502584523fea6a8ce1916ca26dc4da89ab16822d545b4829d8e7222c49b4429985322d1441d89cf04523fec41e89cf07be0f4c1f283e9166a2ce45a08b2d04a23a44ab4918d1b0a22cc499429985320a444e7829d107e204c7a0918d11f6088447b8b6d1b8a324c4db902516822da40ff84951aa23bceb138252992726d45aa429d84522d9441f8839015a02a4409825b05390a664e782290a9a0a645b28839192538664de89b31df62da2649c0ad01523fec14e83c107a60f9412d8b3916822a341db4299907e0a646dd906716d10a662a78b4d0a5a2d2414c8b6912e225b45a88b6d0ec2432214cc54f169a18f435289cf1ec615242968229015a02a46498b3504a2092403f95e31de60a64343825b02063862779c3c107ca0e4c22c8b409c331524941976b2319324e4e78229015a02a41ef829904b63bca4e7c05b010a01740418059010232e466089cf166a324c5b4945d16b2324c5b489bd16ca20f47eb87ed1c3220ec5a29067937e2d54812c631135627045b68b4111ee13a47ecd2671a05386627a89cf166a0f7c6498b69137a2d9405680a90542096c70c8b451de72ccc6b74e19815202bc86e8571165a1ae435f8b4900c22d52649c9cf166a324c5b2896d13662db2649c3df00b6021402e808300b2020469996ad046a20cc7fd49cf80b6021402e808300b2020465c8cc11de63f640688e1916d2324cb56808d10661ee478889ab137a26fc5a08b6d16ca2d548028b2d07f252d407b89cf169244745a25005815202ac1f4814c992738645b48fd91e2226ac4de89bf16822db45b28b5511ee20f452c84e9101a1fb4a5780f9192613b49f59267251d38667ec80d11de602a40558fe71e222d0422d839107f238627f3c3c107ca0e4422d8b409fb33c445a08fd923122da27eccf111682016c042805d010601640408cb9198226ac4de89bf16da52745b28b5509d246344bc8b3d072a51fc5538fd907d60d2c76c8b39169a20f41b4864530165ab278bcb411e2327047888b68939f081c36b862b2d4e1ecc1d0928e92b336a45aa89cf12b22d349878b449de73c5c77949598d721b0c4ac4f17939e2d3434f8f1716d226ac4de89c1137e2db45b28b4116aa13a43bc959326a61a5278bc9cf169a1a7c7888b4108b636a41c88b5507f20fac59689050d861ce45a290650a9e6304bcc4ef39de62da41cb845b16823c464db8efb92da2db2779c69f137a27044df8b6516822d541ca839728fe0fe422b84cb21ce4a5c4824e19829a2cb26f1d30b0e6e146c3384da98d6a1afc36086ab16922d146d48b2c9b7b043c0a544f1913e415c477897b10f2175c2788fc69b5329c45a64d718a0a15c26b7c9ab16d9272e4e58b411a2b116c67ac9bd16d132e64ba896f16372db4583c9ab16d128e64b78b68939f1ac43528959969203dc59647cd902e4d3c1dd471f815202bc2b7471b92ea25bca25465798fe4d8cb9545cda0ee09843ee85f70a79171e0ff87a709cb23d449c443587f2571a1c2cc610d6a30da18bcbfb000e2f22168c3f71ae109761a9807e82ff01fc94b8d1480c3230445a9534800f10d44ac898306c611ac2508385045226ac63e817f175a632ca13912d070231ac0688317000e06646d68fe511822e3c61b82070da6327c02b8fd70e35001e18b843512b20d8c23589ab02fe632c1c080d1175a44b4635838504563e5c4c19427094231f4594802904521f2c32b85c713e227b451c8a051dfe252c030898d0e021c3461b8c9f184a44fc41d8c470d5a0974168800709ca3dca12ec0d1227e311c594802906c63ebc118825d205e51cc5c7406180c2378a2e3c6e312b2632c1c080d106e6170c388898d10f617342e3871f186e5aec58386ef0cba1d4435c957f18491c7ec658bad193e634461280571fae43745c782070da61c6e0b590e51e2d195e21a895906c611ac4d5817f31960e040688bad225a31ac4c1942718aa195c2e1871f131a1c6c2e58c37193e42f4612869f0da620ec802471f9116431232bc46b135605fc5d6912d18d6128463e8c55318a10d44ac83850452195c70c898c8caf0e14014846b135605fc5d68f970f9631544c194270f2210d44ac836331960e041158b290e3e035c32b90c4862f11ac779417f88d60c5c0bf8ef2862f11ac4c1942682ff11ac25089ab18fa0d643e683850f9625641b1837302fe0f041f0946f171e2184546846f168e563c6b798c3042a0b9c62a817b139d05fe23584a1135631f41c28229086a25641b1838101a205fc6358317171e037461b8b1b0ce6212c5b0c73b14b12c6e23589ab02fe31ac21a895906c60e0418b8b8f01ba30dc2508c7d070a08a465c805516c22f8c4258359057a096c58d431788d612844d58c7d02fe31ac4258435070a08a44ac8363070232e461280d106b21f3414880290f96081c1fe984f168e0aec2378d552b1e079410a82e702da08ec34f86d30d9a289c61b8d7b13a627c20bfc46b135610d41c28229094231f44ac836307020c5c05e83590f9a1f2c11b822f139e05fc5c783fd309e2d1c15d846f151a096c1d18be282ff0d8c4ac87cb08d60e144d584a118fa1f34117843507020c5c05e8237139e) (ReplayFast.packedGroup 6 0x254c4b8896f16a225cc6608b3d0f7e0d8c29e8ce9169114f620680ad166228e405480ab21021b149128b452cca034459686c3029910362068b550a7a197c37389ce8ee702b459892c507720edc5b58b2d026209ec69286bd24fa2d22373c69f015a2cc41f88861165a1af436186b116922d145a6884f0c62383c595465f8a7a016c02e80810106021402c96ad081a2d5408e8b350916125c5468b3d16da197c7dc87b713662d943148953000e3d9c5b486e70eee1dc45a6864516a11b9e34f91490f56419c596465f892e2db40568b3126d61fd229ec05b00ba0204041808500b25ab429e8b6d081a2d5408e8b35147202b459880a90156197c2458b3d000e2da43738b5d26da040c0a58b2d02522d348ef908e8dcf047459a848b167a001c5b480ad16620fc43f8881d13662d941ac86e7116e2a6c5398f0a8dcf2a3431480ad16620d6424a8985127255645a2958119b626bc34a86c51691197e5838a390fea02b459883f1015202ac4308a47165a29cc0a5862f116e040c8f98fe08a7b047459a897912da2cf40038b68881b142451c80a901561034081814b165a04a45a68e23136a5272206c0ad16620fc44da840d16d914260568b310d561afc35a8b4d168a2d24ae08129258a34247d9860b151904760568b31010a020c040805d00b2016c1f6865f023a1b9c5aa85091682010c5a2853d2d5a26bc5a48e9308b63fca29ec0ad166204743738b550a122d0412783c51fe5142608e86e72009047632f80ad166228e405480ab165a2c6c596865f06e60e6c51c80a9010202ac02c8509168a1dcc4d7867b029a052c07280bb13fa0472284c94f165a197c0568b3107da0e6c51c80a9010a020c040805d0156016402d85630f2a27cc7dc881d0a122d340a6814b017614f24f9c0ad1662272e1f6827f2686211c918450986e628e405680a9010601740558059103a1edc0a680e501a22804503839513e628941148d2b0a12002c29c826d0fb91e564a789cb16aa2cb432f8a39015a2cc405480850106020402e80ab00b2016c0a6814b01aa040c14b8fb9103a14f45a687950ea61d74a4e4795815602bc3ca89b50e06527229ec0810106016c042805900ba02b45988103052e3ee41b9839b15c22a5433d811d096e282c507825b1406403c51487dd0a7a002c26f82390fb126be05480af0a0a26ba58dcb59238a57fa4e5cb2d0cbe02b459883ed147202a4055814d01a20e4c4e58b6516363c5a6d4c3ed13851dce596865f147202b459880a9015636a43b982969b532d1432f80850106020402e805900b63ee441395808cbf02b4598869f1b522cb436086bd0d861ac45aa8b49168a2d3479691e7007e083c2528a8d0cbe2db26d4c0ad166236a45a686ab0d4a2d5414c8b489b531a7c0568b3107da5f645aa8da90d7e08345a25005939a2d5277dcb69192726d477d4a3994722d546498ffb92da3fce4df8b6899272db46498a39878202b45988a3916720f241ea83cf166a2cb45a08207139e0d64c2784352616116c5b48d6f1a2b18bcbab849b251e00fc3d885e72af52a5e4de8a9694730f0451c8b2d07c20f9c59a8b4116363452788c8bb2bed34565b280ad16621fd45b684971a2a57d4c1d4b1b815a2cc46898f1116353f9e4258d649e230d641e2845b0496058c70fcabb040a2a6cafb4de3892e4874baa4a79815a2cc4416882321a128e61e086e7166a0f6c5a08207015a2cc470c8b6506b2613cae38a79151a2db431489ab16d229cc45b93352e721ec2373cf111682081c37389cf9c322d92373cf11168202b459882711a26116c58d429981ee387c125931c827f378c71f40ad939e324c09f8b4d015a0fa459683e516820f044e780810106016c042805900ba0a647dc8207147233043738b450dae26cc4d58b6516d2357699a912899eb1d44abf4a39939e26ac51c413f815a0fa459683d316720f7c59a83c1139e0a641488e5f027e08847f38b06815b273c67a80ad160d33d64e787f593662d92056c9cf015a197e4db8b40815b273c02d808500ba020c02c8081015a2cd44b78cc105323ee47308b39105240941e2c45b286902b6040808300b6021402c805d05323ee44148291015a02a41b982a11ff6428c1e282291672273c6498953139e0204041805b010a016402e82991f7225c44b98b51167a33d43fa8b4d0cbe2cb480280d101ba48945a4465f9162273c4cb80810106016c042805900ba0a647dc88290d9a04a432f8ff321d91fd63228ee30fea3d9a67ac8b119ea2d3435286ad169238b45a24cf599ea2cb434f88b1139e265c14c81290cbe1fbc7d890fd30a9197e45886311092197c7cf96692ca133d636186b10d7a2d145a690811691273e5b689cf152f25b45b449cf99ea2cd44e78b6516da006454b4cf5937e2d544e08b41139e2d945b680810106016c042805900ba0a647dc8829052202b40548cb916720f4cbb94cb987d641346d9928f040e4f4a54bc9791679273e77d8cf48d77037435d8d5c878b0204041805b010a016402e82991f7202b405483c52ee52566288866e8533016c042805d010601640408cb91982273c11482992d5a1ee44ac8b6510fa2a5a4acc05b00ba0204041808500b20a64b56883312b256ca833c6c10d7a2d5439c8b4892b3419c5b48299139e08a402d805d0102020c04280592d5a20cc4a78ffb07a6))) (q (q (ReplayFast.packedGroup 6 0x269c5b1847915f225e459448d592ea2c72412c03b007a235441288008d172ba47d48af48a132b1c57843878a1226bc5868645007200f44118827103a2c845808b15070e22d4848868b1c8e1a943a88b1105262c121c3c509103a2c544148aed104e2c044d78b0d070e282c582902b0a3e0934322803d2122391c34f8b111a820892505c67b14152896815824d1585282e352915a93e7354c58e49cf8d624242284c67b2ec22c1428486ad16021a7c1c3803b007a1f749488b148a1314244d7c039007a25dc59489af16221aac73149af807200f44e78b01135e46d458249cf807600e401e88270ffe251496549af807600f483d88579d2a2c5238fc3db15e1103601d803d104654421c3c819007600f442b871f0d622ba43528b050d5a2c0434f8849109a147c1c3840c90af1f7458a471f8fe201cc284cb0d0c8a4242206c7f100e62c343228039081a21349658b00881b2c843f88073161a191440c88570a3e424434f86ab0d622c4457484b50fde00f44548e1716390e1e40c8229070e3264578438795da00ec01b83df053d09d64219266823b2f443528bd2815f062406740ada90e305435c8c2681573d7c5de40a9909e4612042d67b010717fc49d408185820b0c13c92c680bb1fb42768ce480b726c49d84059821e0e9c1d4894903a6379200cc9cf1e2e02ac59e80af293a2db408e8b3906d2016c02e80810106021402c80a92d5a253c00c825b147202b4598897512da33045b487b9137e2d543ca8b45135e3df45a49033169902be0558b3d0032096c08e8b3914724832055c9790a122db2054c9cf1e2e02a45a4840d015a2cc44258019023a0d646b2829d04ea2db405591852d2223dc1478221069d02ae0568b31081a09d45b68795168a02a45a488b500c202bc94b8b2d051a02aa13ac40d01522d240568b3110960d646b28d50815f02a45a4840d0d86018459640a9881a02b4598884b1e2e0d646b280af13562da445880a8815f02b45988f1706b21034425801916da02bc5ae827d11ee13a4501893a815f02b45988f17081a2db43ca8b450d7225b45b4949d0c7e212c1ac8d6512a2047404280830102017402c805b236203444ba94c112f2579c6604019881a00645a480af16da1c7c5a289af16b238645b28a0b147225e459e8f17015a2cc41ac896d070e2da459a8195165a081c1fe984f2b925d5c5779330815f1c7c5a28019169226bc5ac8e1916ca282c0568b31136a26dc4d58b5516822da41ac88b11aca02a653998368033282c0568b31144a38645b2827516aa00645b689b71aa22d041ac8d648033289470c8b650e3e2d140568b310032209c5ae88f727590066512871f168a02a405780190d5a27cc2b740199c322d9413a8b55023a2d3436280191d1e1ce45b44a25939e016c02e80810106021402c96ad129e047459c827516aa28945b489ab16da52744bc8b3d06d22a547be8b4d0d8a006254ac0ad16621edc9c18b5c803309d45aa89ab16da25e459e89c1168204740568b311d1e1cdc04e80191669289613a8b550e3e2d1402d805d0102020c04280592d5a20c44a78a0b023a2ce40568b3112e21ce44b98b5112de2cf466083690f723df45a686c5244a19bc5a98b6d136e2d041ac8a29144a0b64447852514f318bc9894a298c523c1c3d54a0b881a1c7c5a2805b00ba0204041808500b202b459889cf10965ab44d78b4914163ee43db894f00e62d4408e8b3914522da44e089ab16822db41ac8979167a0da47be8b4d0ef225d43628ce71e660d2c89d828d125639cca599149272d28a638f8b4500b601740408083010a01640568b31139e212cb5689af1692282c7dc87b7103204744b68b6d136e2d0439c896f144a330431488db19662d343628cfa935f1ae44d74a25815a2cc41ac80810106016c042805900ba3ee4b5687b7168a1ce44b78cc111b632cc5a686c50cde35ac82e82072b9227f45394a0b815a2cc442289ce940718a401f49fd8e6e439a4f9c0ad166214b429b937516b91fd636997f88f974ddc33b85211a6a0e5a3b9c1fd0f691c7e38f8b6d0ee62d543e58a9716c91f2e38f8b6d015a2cc478b8795909e18c473f928f2fb626141ac88fd007e07fcb66806d0f611dce38f8ffb16d9197e1ac865e8e3f02b459889b5136e26ac4d98b5516822da45b28011930a0044373c8b714e5197e1fe9194815702ac5a645099356142229ec70d1bbd02ae08e8b39147202a40558dbc8a1325cc5b4411d9e2e0474206cb5504eb26fc77d411d8a12103408e8b35147202a40558275165a14f40a680d101ba327c5a4453d8a1214f45a6840d015a2cc41f88b4500aa1b9c5ae827f19364f442968b6514f21c7a13ac5090a7a2d3420680ad1662197c5a286e716ba326c420852d04ea1c7c4308a7916c91b9e41385370e3d197e10383f10dae21348cc80511dfa59cc09298b300fe06ec0de97c5007e18947ab8fe88a1314f45a6840d015a2cc434f85090d621a943568b55165a2d245a284b5109a59cc112453d8a7a2d5428480ad16620fc408e8b35147202a4055865f16d21f2c59e8a13157e1dca32fc53d19262d5229ec0ad16620fc429e8b690cbe1b9c0568b31147202a405583b9258a1dce081973c8dcf02b459883f10a7a2da43b9865f892e35ba29ec0810106016c042805900ba10340568b3107e22b2c7dc811d166a) (ReplayFast.packedGroup 6 0xce40f98b29160a021c58c803924c22d3c1d48af915e211bc23c8afd089211ac35a890516220fe48e8446b84522be457e8449006e00e41cb911101a2052457441f3960a320401d8037007225dc586863f0ad62bb42358af1125a07cc57a83d30d162c0435c883b053e08a432e8661074e13d428280d106d22c5457c87ef236e0e5c43d8e6916491a2e3ae8b09010e2c6451d875d1612021c58c854f03e62c142358af1125a15ac4bb8b0d0c7e1ad43458b15107e4a6c12490070fd91a2e58286b50ad62bb40f98af507a611ac578892d12ee2c3431f8c81007600dc01c8833053e08a433083a701a20da457c91b7141507ce01d8c810ad62bb401b875d161211ac578868b160a021c58c8a7d160228e458886b515c22c54419829f045224b44bb8b0d0c7e19840688087163228e45888037007240044df8ae9164a07cc8c48afc95c3153c824883f1216204c9a396ca94fb1d74584856b15da11ac5788a7d0d171a2c1f2849715f929f6582875d161224b42b58aed12ee2c3431f8c81010e2c6401d80370d7220ec14f82290cba13d42828b150fda25b441e93ca88d725b44bc8b2508d62be22b5ca7d16222c144bb8b0d0e0615ac578875d161218fc0438b191bfe2ba48568af507922b1a1e6c83707992a5e0438b19103221144238b21079a2c0253ec75d16122c140438b19006e00f43bc8caf16021ae453e88191082405458a4a7d960a1d74584856b15e2021c58c8779195e2c0454a8ae907c229f254ac6cd2156016a53ec6b9006e00e48674a2b87c2433a2b5c75d1612021c58c856b145628ee5888a398ef232ba515c96d141726fc59249f3908e153c367948a8ad72c144968977161a18fc6408b010d7215ac32e492d92ee2c34386896d16491d765058b048ad7021c58c84f50a0a390c58a440d892e55144d443b3906240521c3ccb924d9062e01c803d0d12388c3ae892d1651021e1c38b0903162ca42b5808715d20ecc20688d515ea00ec01c8a2a91ab0fcc24b8f98881b0e1c584840d15da0f4c1ef8af516de2bc2206c387161225d458e87bf081a2bd41e48af100862afcb8795b4881b04a42068db2900700dc01c86c11f69021e04383b383162ca44b683b31649021e0c58b290ad6235401d8039010e200c237849707522bd2401c387161225d458e87bf007600f4401834a810f062c594856b095e235401d8039010e2bb44f98af5145725e479e8af89007232c40140898f0a55e2043c56b1232062c0448087007600dc01e8829053e0a843ff880105d20d1c3df88eb14fa28ea4f9c18b1652125c58886c10ad6235401b803907e20d6426c81ed0295235609e83d507c20f9c1f48af515e22bf4576857d9a264cca2b5c18b16522c84411803d1c2e2352206d16f13610f362b186bf1ed9062e54b818b15ea0f3457483d5081a2c442b58aed105228e22b5c3d5152a2c5401d803d1472209c58089f3070e2c24365884b113e4a447ff8b0515e21af457043cd83162bd401d803d079a2c4420683c9079e0f4c5788afd15da010c55f8b152e1e1f72206c03b007a3a5458a856b15da103434f86b50d7e2c145158b008ad700f401d8e95162a062c57a803907522d3c23c8b0715e10f360c58af50fe200ec01c83cd0ad6209c414881d16022bb458a80510afa0ea42378479309e2bf22becaf507820f24b448af08ad700ec01b803d1aa61f744008b1d162a232c44f893912660ce44258aed07a60a821e6c38716121b340c58af5007600dc01e86130c622c0441383cd0ade15ac6a987dd0d7213d458e8b15160a227c9d792970fde2bc4af6822907920a7c57643cd904e00dc01e856f0ad61ae427a866f1609062e0c5838716120f34412820d8eee420a0c5c18b166a2bb20c5c18b1602209c2be803b006e00f41068b110ade3db46a987dd1002184c5908b1d162a232c44f884b126508361c38b09079a1b347968b31007d062e2be838716120f3409486cf041a062c2068aed23322ce64db8afc93ff0fd44ff420d879a0e1c58486cf193a152c59a8aed07ea4b14546820c966b15f41e68387161210341e083e51f322a3457e457d8afa20964da8b108afb0f342be869f070e2c2409480fd166a00fc0fe877b1942349c4128aec966b0f341c38b090afa04a407e8b31936626dc5908afd151a0d44c21471f8c622124897457d8d3e0e1c58487f116021afc35c8b11160a3ecc70687771ad619bc39c8b2c83170f041c38b09025203f40c581fd0ef605c43d9857d0d35062e1c38b09025200fc38f8fa903164e7419298428e3f2a346aa8afd1cbe1c7a42bc77b2ce10f361c38b09007600f457483cd15da0fa420686c10d861af45888b01160a215c8408b2d93562c92206c829007600dc01e82a1081a354c3ee880106722c8458e8b151196227c49a893910922c04309856e879b2ba401d803d079a2bc474a8ae1162a1a7c36186bd16022c1458dc84d25212b861f0803b006e00e401e8e95162a10346a9814916422c7406e884b113e2c147168b0120ae209c72443cd95c20f32583cabf15f90f3601d803d081a2c841e683e715fa2afc42b43cd807600dc01c803d1d2a05241e68b1495c300ec01e86c3160236a442b468b87d20f4c3454abf87ee26ec425824f08b22962412c82516412a5e2068b20952b00ec01e8e94934f11e44d34a39807600e495b95b4935f)) (q (ReplayFast.packedGroup 6 0x81c1d943cd840e26ac4de8be317be0ece0cf957e8753136c181938483e707a43c7418b8086334a0a9c20707f21ebc42b96a70eee18ac01f930b2d1504fe3bc87ae810f18c48a483a100b71ddc3bd803e807b081c02183f91aba56b201dc7012bed00e61039212806f016c57e83cd006e04fc01c8af507a60f54576804315d100e609f8037079a021c58c803915d20fa44e58aec807304fc0f9803b079a016c57e8039007a29c4bfd8e3f16120c146f892f5161904fe01b83c1079a016c57e808716322bc41ef83c915da2bd4423827f26cd00ee01b83c1079a016c57e808716321a7c01d8b090d561ac45888ae9040e04fc57883df07922bb457a88471dfa09fc9188152827f00ec58486b115d21aac588869f006e0f3402d8afd03e603dc0218aed07a604fc57a403b806e0f3402d8afd03e600ec588847915e229c457483e907aa2bb41d48af4807707cc01b83cd00b62bf40438b190d822ba4538818b20023d6a01bc3b3164a00dc4df8b10806f0f340f9808716321b449d187cd15da00ec01b8b1510660a8419c83cd07662c940438b19135626f4594878116411f361e681f30da2016c57e8087163200dc01c803d108e1f34578804307ee2ba49ee892d16121ac4344814b02921d440f680d11d825f02496c1f3079a1b440438b1911f7153c0c6482d8c625f6c8c681ff1ca6200e7f187b28f9b0ecc592805b15fa021c3e68b18879b0ecc59289bd079911e61ef847915d91f360038af9005e2b1a23cc1f30d8a016c57e83c907c22bd4b328ae8879b2c8458083b3164a00e401e83cd162226ac594897708f22c3458486450d5a1a1a284c77730c511e60f9805b15fa021c58c84e90ef2618c235d593007d0f3650583b380b62bf40f9808716320ecc235847920e60f3459090ef107a29cc25bd65f132a0d5c56143cd88d62c440438b19076607cc23c9073079a2c0223cc46b16220ecc45889c9164111ae1d9805b15fa07cc0438b19007225c439c896d161a2ca49de8479132a22c445d8cc521721a7c2354479876607cc02d8afd12da2ca44b88b0d0e7200e4539845d08be148411297c908d71b148ef8b08876707cc58a846b162225c44b78739161a2c744b98af908f22bc41b187cd07662c8443e84b68767016c57e81f308d62c4439c87cd0a12265453983b315da021c53c8b188f9b0ecc576805b15fa11ac5888b15105a20c459080111601142643d846b162207cc39c897315f211e4578836312e22c344b78b1d162a12de3dc894f03e6252c795864509ea526c584447987662bb40f9846b16221ce402d8afd010e2c6404d95f68767016c57e897315f22c5401d8037007220cc23c8ae907d20ecc578845b12da2ca414f8229286a498457a43b387d20eca23cc47915e20f7c1d9447983e611ac58887390da6016c57e82070f6a25bcafb80f72d560fe49568ebe88d725b44da8b288317021c58c86ab03150ece58a88332151016e02d8af5079e00ec01c89ae83172c2435f89f31601016e4db8b29010e2c640f9846b15d2016c1e083e507b62bb4578827f2ff612dc9c3829925fa0904588803f2b362a5cb76405b88d62ba402d8b09136e2ca40c58977161a19140438b1903e600e401e86d30d0e1ab458093a307662bb413f83f5108e2b6c1db446b936e2ca44bb8b0d00b62c2432289ce80b726dc594846b1622016c57483e71005016e0438b1903e61b247d9937b00b511ae4db8b29010e2c640f98cfd26fa089a0c5cb110d56062a1d9c1f3007600dc58a883321520a7c57882292ff50ea60439389163107ce0438b19006e00e458281f307522bb42848ae90d7a11ac57e83e710062c44bb0814908f2034457888fb15ea09fcaff83ed052e4d0c58a813107662c042a78caf26421f343bb918d2db523ee0f98b2908d62bf401d8039134d11ae47d846b162923ee582850915d21af41d48aed03e62ca40438b19007600dc01c976107662c049c48af507aa4984563814915f22bc4068844926bd11ae1d48aed160a021c58c846b2ec20fc4565475d86b22114c1c450987522bb40f98b29160a021c58c803b00725d8428490ad15fa269c57a4509960a021c58c83a915da5d844f98b0107662c541fe8acb08d50ece35c8037007a0eca235c03903e62ca401d8af524c22be41d48aed08d6111c284446b87522bb40f98b29007600e493083c915f2111c57843a988d60ea44198b1510762c04582808716322984bb0446b8eba2bf41d4881910762c044198b1510722c842358291160a021c58c8ae900a6200c58886312ec2204e2a786cb0b291d761d4881910762c044198b1510722c842358291160a1d744098ae8904b0d5c55d4813810e2c647b186bd006e00e4bb0814908f2153c82480d115e2204c47d930b28fe0e4c1f58dc48ebb021c58c83a9103220ec5808833162a20e459083bd15e211ac563868b9d2215ae8c6932488d70fa41ef83e515d22bc457e83bd9ec65a3cab443a9960a5d840f98b29010e2c641d483d307d20f7c1f28af515d22bc457e8129077a397c0518557050a431c41243a983e62ca4582803b006e0a7c11483a915ea11ac57890a908f22ba459c8087163207cc5948f2915f2001c4d98b251a662c8223cc03700721af4867446b87522bd401b803b053e08a40f98b2908d62bf41e28b2c88d707cc4db8b28875300dc01d829f0542) (q (ReplayFast.packedGroup 6 0x59479d8abb12de25cc4b8891f0b0e077405080a309560d6c5148a710f561ed479a955902bb0924120801f116e2644294815c94e31b5c09a8a709453028c1ad8abb10aa59d45148f072b9e2a6a2c3cf3b12de39d4640863110aa3514b3a887b15e1077654b8eef02ca3cec4b8801f048a2aec4b785bf123e09241208a99132a59d469a88550bd2161ca7693d703ba1e3a54cceef048a059479d8abb12de092448f8e75152e25c44b9885319020884120822910f62a6c54c82030b1607e42018135007e0efc193833512762064578c7d515db31ac574c9b7180d2a6679d896f0f623b1474b878f03ce29c61df8a70923f2a5c77781651e7625c41228abb12de214c110801f15320e341c48995153622dc2de8ae9123e18c442196eb03f21ec40f181c095d3553c31492d72ba12a6654b81651e7625cc54c897112de0924538491f8442092400f85271c62156440b891f124a26542f48d349533088400f83bb076e079425596dd26e6210c2ac4165952e214c777824504420924120801f12da25e454c88f71666205c2ac931f01461df41ad9539127225d489d8aaf02ca1ec436e816107de4a4a54cc96d12ee25e442989971af609241208229042225d473a92db26760ea400c80371902303c6298bab15b231a461a8c4517f231dc1f2980b06e20bd4b968dcf153213fc8a189d71ee61c3cc4486f0875327041d44ae18dae5c5a565caaf0f61059605188fd0c520d6c3d58aaf127105762c7805302ca05741c94a97958e52b2429c853152e2b1e4b6934a952f214c4b789711dde091494b82210492007c4b689731bf6282c45b8995071229c4547c3bb309a0eda538c0fb136e4bfa505d2971a9e4a621e6c3cd0cdd26be94b89ae90a73bbc122929710a626be3688df490a752b479d8eef048a4a5c11082490482007c42988f7102e156498f80a101461df41ad87b112ea550449c913b0411214e79d8241045209244298a0b267627046118c450d5a26ba505c9c1175526be00c803712ee25d41248e7512f209046a2941d045208441f28d2f1382314c6348bf90c8a3df41b891e31532629ca344853981e25d41d44637803200dc35685372279175694b913e879b38ec29243b38c8a5a4a1d4cc09180e2e5cb278c0a8317213c2c64153a756205a04bd1772a2500f61fc809702a2021c01e9505012e054c0a84087840e1b3c043912882a700f410386cf14e2010c1fc815306f6021ca2593851a1618ac9854151812e0f340c5804307520544985844907663d8c9f843b3a7e24d341d9433786d20cda1d9d6192e7e28e413392db0d9e0ecc92686988767586c1b496191b2a28e21a4c26718e10cde31f8f6082a30fe41c8815100fa025c367804307f20cdc12a851d0766151c27985d50b1e282c1c94337812e0ea411182210692509c4d8833727e111ae0fd812702d90d2604b83a90d9e26bc34a91750a9600fcac993f082a3025c23589af07f205444d884990c6e080403f834909a518de4d8849907f213522c0cb5704a905463678a7107f21a548ba975d0d2e152ca2f803f2cb2564c29486370b2e05441c9446b812e1b3c02183f90b0208040fd807f135e2a3c34a88530a9611aa547c20100fe0fe44d883490932134a4d7c3a9284d214e4d7854f0aee4c5c4294581812e1b3c1fc8a8f0a9616040b88173024e03cc01f807f0692136a547c3a9012e1b3c1fc942727e21a54bab89b094f34c4403f4a0b82a21a624d7c6cf0d36053c1c943a992e2116c04b86cf14e20fe44b697ff2fa60e4cab488b70c5a26542f183a9151e510c536885f83d248ea1d4c6cf03f605740a7858f0d2e152c3c54097812e25b41d443b381d20e4a1d4c09712ee0f344d78eb51902010c1fc8a79040e1b5c1d98a972c220da44a583a926164f5c31591492d4e1d4403689752c1e1ee43df960d1416217c4de97af18d10ea64bb938525720ea426a837b28024a3c3d74a9788925fd253cc9af190225dc02183f910164fc4b108a79152e586456380d1072a2c3c1108b32958f320c4d389bf26712a5e51c973f0f6e1a0453ec9792c3529e69f88a3b90920ef251cc92d1755282eac289bd13975894621492d937e2e8204bc92d012e5092496c097079a24b44d78eb51396509cbe9897312de55a45fd8c791ec6273ec358c6a93973ad4a1397d3136a25cc4b7956917de316c7b1986b18ad26be36a80f70e9e48dc985492d8dfa025e01e944b007a26bc31596a70bb2179c39b87010dae081c9eb87b300fa24b41e6804307f2273c4c08f63012e282c43c8ca713960e5242bd88f186d025e1fc88570e0200f436b8207008624cc2c688ef1d423cd40b6801f01a2025c4d589a6941723d449381e909b1273e1fc803d135e18acb5387370e0211241c989cb81a2272c8bd8f149397311c4d58c44935f1b5c985874f125a081ca25912906f655a2496c92d2afe52e24d3cc4522f630d2496c3f90ee21dd401f94bb10af1b5c1038631074244a21e6c3f910ae2f841e6961e90af116c1fc897117aa346c3a780d117a2215c5eb803d8dae00f242bc63f0e06335a3c0c9b508f325b45f1418b87f2062c1e9885717c2346c068847917ae1e043a78bd10d6a32044968cb717a924b60c583d310ae25c45f0485783160f4c23c961c8f9b482c8d8478183160f4c22d961f08f3062c1e986d7007a2f841fc83cc8767) (ReplayFast.packedGroup 6 0x25b4a7f4ce7929e30f457488511902339c07c8a9b0e41346e16582cd0219339e4a7885115d226444b78c81128219dc67383970bca0c1c4618d1b135e162268dcc1b111e476400f84ed18c652244228e669a1b223c67dc307003e0952673c94f12da31ac4288d1b19cd2ba64a7896d18d62144afb8ae899cf253c5744ae792da1e766358589936a315a057c0af12e216240578953129e32045dd8c4b26ee61ec31ccc8126ee620433b4589815e254c4a78c8112e22eec62593773109056e4d99060815f253c4a68599190251146348c5312ee02bc0ad944b1e762304a4993dd0fca33b20adc977283254f2057cc81129a253c6349445015e2b9c96740af815e25dc640894d129e31a4a2286ff2d1a09240ad87e7318a512a0add7050b1102be4a6894f18d25114640879d19ce5a34057815b01f218e20adc977190225344a78c69288a19dc290807f1ea63cea057c24919020e341c486730cee147c290851900fe062405781c10d1e056c3cf86de99cf25344a78c69288a2b9e128968c8f3b25dca9e8c810e4a506231ccc812d1a54841289705318a52f403f866f0bd21e7431c4805988a1b1462f47cb8d2a155c95946fb95ba2b3446d8ad0885f2e1c3588c3e88472e143588c3c88432f0c1e48bdc87ff05b40b582b107fd0cb6446888b14e10bee37b86f3164a1c244f642e1836a03d420093848363126c21792388327155c2aa8193013203e43e58249065a1fb43f7809f101222a4bd9842105c1064e2ab8555100a339cb6e8841032603fca2f869115ce19d420185210fc651fa0c9c555100a339c0678423036219dc0d986fb032506c640285570aaa14840d882fa99cf498ca5348058aae09241968aa703ca07a434b86c51ddd1f2e04c866b065a07940f48696865b00fc6aa832d2f650bee03f82510aaa0e541cb92bf0f9651fc17d83092f225484b468809100a540c8e58981271e269420186c919b7517c34b41b1819e06c40c083970fc65b7266bc24922213306ab68686997f275c4fc4a1793b6285a150c29f054232f61748b40996f2bd45384cab8a0a33cc3e982f116ad2d6e4fa8a70806f034c4eb4019803200dc5ad44e1806e00642704ca5806e0064c2b4ca1806e0064c444c9f806e0064ae5410d806e00640864c9b803200dc8a24c99806e0064a264c93803200dc8364c8f803200dc9724b6f806e0064c034893806e00644494b6d806e006492844fd803200dc27e4b69803200dc8614231803200dc1184a41806e00645204957806e00644ab4311806e006418848d9803200dc46c4b65806e00649ad4b23803200dc5914b5d806e00648a14aab80322aaa56bc03700322b5a5acc0192a312d5e00c8f4296ab00dc00c97648edb00dc00c876c96a700649f44b51803239ba5a6c0371ed12d2600c8fbc968b00dc6864679803219e25a0c03728ad172600c80370b91122600c803709112cf600c803725b92ce600c803725ed2cd600c803727bd2cc601b80191ee52cb601b9152965300dc00c9178964b00dc77f4077806e006403b4031806e00640184b21806e00648444b1d803244ca58cc01922192c5601b8fc2962300647e24b0d80324082584c019006e3e02583c037201d2c1601b801920892c0601b80192021046e01b80190235277e01b89de801b00dc00649db806e276a57ec0371b852be601b80191f29275e01b89d695eb00dc65e4af1806e006465249f9806e00644fc49f5803200dc4fa49e3806e00644f149ef806e00644f74091806e006404849e1803227824f8c01913e101ae00c806a93db00644f64a99803232fa538c0191b4d283601b8a0c945300647d5482b803232aa2c4c519031254822c3c82b1965149eb818fb7174506de8f08c69186a5c749e387d882cb21e42ec91ca82bb09141248241003e3bbc0b2815d1e7652b44ba81b7155e0ea429388f70b0e5a9467386cb10a9161e3bc87a30c62156c34a452784423bbc0b2815d1e7652b4120824512ea09240db8aaf0752162494b8779069603ec2c386130f4618c434a852d14e10ea605188fd0c5250420dbc1651dde057479d8779295a09141108249048208a42938a290c2618c4317862900fe16241d487af040606dc0da94e687533cec4bc8a9926760ea4b144589a6c2162401f8aed91fe0d2a54cc6c51e7652b447b8817069614b4bf380fb14e327046348c351cae308a514d2332d4a1b2c42a88f70696161e49c944306b5149e0ae94ad1e763bbc0b289790ef20914110824904820a34463913b0c5e513c91987b10d9a0824af2936129cd05765638eef048a2aec4b7816504420924114801f12e2057448f8a2914e2161c4b989951a6a119431785e9244a149a538c5bf0c0a23e440b45879032247c4b6896f10f65dc42c38aed10f63f443dc96d49453057477782451576059411082412cea203cb6396eb153624843bd81f90f61247e421981682bb0594777824504920904114891f0c62057248fc96f1cea25b442a8d452cea21ecbb8858799022bc20eeca65237d05767778245157625bc1248e7512da25cc0b2824104521b2c4d7932d0f561ed46408777007e07740ae833528860c9c49d887b1032161c429c7d518d5161e73a89b70faa301a0aec221076e0efc1c4869302ba26520eec0fb136e323c5f18bfb175a3a1463941659dde09141108249048208a400f8853152e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e4a60867d28fe55a43f28b8d30ce44d4638467d80f201ec64086752ad21b7a1a4cc8117c2308c33e807b12c619dc33a91af036606e41a48f850aa21a4434695dd2b2607ac7ac4349a9822eac5f08943019e040c34792630d220e9cac993bb0691258e03d8c810a3251fc7a987e50fc6597c1a884c3315a022401f467d990219f4489c52126165abc03f467d9182320433b874b21de177c6388abf2aa62eac33e89131f0a1a7493194d9007d244e49f89128423253431c8be107ba535ca1393f112ca05d46118c5f0d7e253c6348ad9288a02bc2cc8c81127e034407b80f9171a23047ff9867175631c40249139188a05244ba81030216041c63b85a10b3e084404c8f85122714b489b42119902084412489d70fde33b44fc8697061a19f21eec639129a05d4611894f18d25114640896312ca0f745d5891317c22c5c29085191a82354406880f701f219ac04c8b8d00fe01246fa8c451be23cec9858dc29beb253431c8b8d2e422f826f8ce8f1901370ea22894d129e31a4124953d28960d5c46087491fae31dc7308c709aa33504a228c810a3214845f08c231286250489f8c451aa251fc98587e30e9e2e3489a810f18e20e9c12d8f889aa33504640913f0a3251144a094ad2a82100cb58931b107a48d494d4d41a88a32042908be1175619b494b92c304a24afca3f8bf9181e52b47eb83cb18e12c5e1ee896512c61e440ba894d129e18e463494450b3232046a88b17100a31146a093af1b86512ca5697eb253e33f258bc639129a51146408be1175605d46118df101a203dc58b8b8c9be351144a6894f18d2320494b82510e6e19d4b1f86d328fe100a6a8c94d0c720f745d5896512c618e43c88df5129a2f840ba8c23288a3204aa08677171a034458bc0492e41244e4b187910c7225340ba8c23129e31a4a228c811282244ca2594ad07d6358c90a8497020657d426984d908ae4c2c0ff92970a423bc46fa8e3918e1244e31c9445129a0f745d5896302ea253c6348599190237c448983eb1ea601fc2908d50922732042cc894d0c72253c634817512c60f745d58df11226511449f8f3b1c16232c47f88f711fa4a3c638855b21a62c5a705cc81252e382c6e186769c17320494b9541171a2eac27a852100fe03e42ea8e0b18e220f491a977a9c17308cabe8e4a9be351146118c8100fa01e412888b52ff650dc7eb8b8d1e7631c402487ef09ea5a3c6f88e0b127258dc336866b2241382e61186130ae1011625280449be3320449f88cb124a2c5c5a1c6c51c152c5e61185871889244ea228c810a32244c6e18677252e4b0cb02491399021464a22944b295a49b41f58d63242a125c7a993172306089426c86c503fe4a1a1eec175129a253c31c8c69288a320412783dd07da5fec8e392bb1082212ca2594ad251a358c5a18de3092e4bac48980990a2a4a1a1eec639288a25344a78c690f2205d46118c811c324a5c14c8b8d162e37c4290807f013a03e4607913f07ba311258bc94d129e31a4a228c8118f652b404e83f70a422c5c72193f91be9386603c807d288a093c640809d053252b402a884b11820d547eb8247057a5f2c49a4e0f93ae32821eec24f2bfe4afc5f083dd17f137d64a68c81100a19ba6f8c24f10961fb26f2c06d0ced354645987371aa1370e64080f911821fbc128929700fe354631785e89a8b4a5c33b4d41929a320440286749a3314b47254c8792fa2fe2573c0f928fd1abe12d921482eb05d44a6894f0c7231a4640851f288a02bc37189610d5e19dc33a806d0d8e1b4436a94d7301a466cb9246afa88a320407c88c1295a4fc464086d101f22304454893f277a4a446438c71119a1f844268737286e57bc5d5457f81f2581403f4175929a18e4640894f18d25114357851f015e1664573807b00fa346412498ab188a05d404c8d611f0a14b42bf8225139b391c62f4175929a511403e8c81129e31a4357851f0dc6346412498ab188a250433b86750e021cdc34f8c5f301a1bc47238e2302ea273268cc94d1902253c68c8c6895cf25344a7863918d2320428f80af0b321fbc4a68c81129e31a4a2286af0a3e0944124807f315603e46a08c450cee1a7c36881b318be391c71189cd8a5a040c7c280ce8d5f093c426902a8c73254c6408ae7139a1abc28f86391a0e2ef231ccd450c711abe5738c811aa227344a98c81177a1ce4357899512a62b9c4b68bc9116236f64d98bc48d5f254c6de8bb5132232044a989cd177a1ce457380af12da2f246f2987319021ce44a08a7308be14846e187e70cee1b1472d86af1082486a6f2cc810ea21d845dc913f0d8a1a5c0dd90de9b87320403e807b044936f64a989cd177a3204369873915ce1fd4337896d0fbe14845e48c81136e2654539910a9b53040c7c54d539ad61f9a232c67708ca1fba6a8cd5119024ddc6a94da78c32463492a803e9a8b32049bb8d449abb212481549cd95ce32044e6910b1aba254c6cac96d1adf26d45e44d5d99024ddc22d8d539a8a26526a8cd350a4222ec31c4d45998a43fc6404d0d92da2e3a673c96d17912ba607a81c095cf253c6408ae90e722b9a574c85119022ba46738d451aa222dc54d80f90ce651fca5086770d8e34326a8c94f12da4cba6a7c97317e135164a78c0712da26dc6354d258f5e07649504ce7815e1b8c4a78ce721d23492673cce71a4b) (ReplayFast.packedGroup 6 0x3726b0c88192e9a20a469e8359147137067d68b52991b1d44593894a94fb19144df894d130629f4b0f84971c5e25e49a28b271196586cb0c8c8d002a2ef2646c13d2666485451c825b10521fea53ecc8d06d229f2646c3d512962c9c2378cca964f4d14a93932b2c311cbe6128c73171e2eb45f182672c7916d62a885b483e71cbc0f94b1f884613bc6e48c410d622e220f9c15112da1ce434f896f132a19bc2f28b1f03e63aac0da912883e705444b68739132a1a7c33785e5163e25c454d807f26960c0c0f984ef1366311c3588b8e83e75a9c65d815f0c0207ca58fc7390d3e53d407a8a9b2696081c85b8cba8e5f054439c872f132a331407a8d0729e91cbe0a8896d0e721a7c337851f0a4229cc35586ad188e26dc60046ab97fa26dc612415182a25ffc0a893f082df251c1b28367289200349ae415181d6054458f8af70d562c9c6468c830d3e05bc3978743284637044608ab718ae517462d4dc18e86179c43d870112a601e407a8ebd1b822fba75ec27312fa231a3a1c74315351cbe0a88af70d563d840b780eb02a22c7c57b86ab191a320c34f8ebd1ed2316c397942328ba38b462b472f8e5e3124322867512a6147c7ba8c569ed325bc0758151163e2bdc3558c83191a508c1ef8e2d18ae2c4c7b44ebd82a22c7c0758af70d562c9c6418c8d01a203d475e416f82a22c7c07583df15ee1aac5938c83191a05bc06880f52e6a315c11a85411ec3577c76ac97312f2509a75ecdf12e6a315a6f8c3df18bb08d42a0416f95ee1aac6418c8d0d3e19c428f8c5702de1ee457b86ab18b625bc2d9c975284d05be0758151163e2bdc3558c83191a1a7c338851f18ae08d441984f5289103ae57b86ab0d3e320c5d0816f01d619ba11fc8cb1abd06fea9b807e81d72c9c64180eb191a146c03f80f515ee1aac34f8ba102de19ca075c69f191a320c57b86ab174205bc8138b2700a2054458f81bf284619cc33784f50a2203ac11f897d000e2fba11fcc571742023462e85b3047d317613c8c05a5a231622d9d7cd174106fe0b78eef1bd65ffa0b7caf70d56320c593816f07fa0fd45eb81bf0e5e31243228c8d144a315c0a88b1f06c2254c7bb41bf95ee1aac60289c1284505be5938c8d00a22bdc3558c830d3e06fc0b78ac300fe508c28d85df0b2e213c4de8c5c82df16cc34f8c8d19062c9c0df8151163e2bdc35583531d7a05bc76a884d304a315c6248df10c8a3db47b08bd69edb11741a9983b0df93d8662c87b72f3d3b5602894a3014618842c9416f86a601f4028884731160afc82c8bd704b619b41b083c91daa05ba75ec5b3164e3234028869f109e3af47af811e9d7b2bdc35585b3191a2c9c427967318ae01447b982290cbe096c6418151163e254c62c87b7103a3af462c8c57249a44122d9cb27191a014434f8c83037e452c33685b300fa03440a88b1f15ee1aac60289531eda3dcc82c884d108e609462b8c59189237c43db86451ec2252a7b9c84f06aa0b0a7b6c151163e0f6c57b86ab04522704a1185411ec325ccaef45b399062b0ca6b41bf81ea06e477e415195ee1aac5938c83191a1a7c0a88ba100a20fec0218f610b6505466418b27191a0a440df8b27190603dc34f867515ee1aac5938c8d02a2301464180f709ea147c28d8c57129e20cc4e094231a6a0e5c11487d90f723f2a7b4c97d17dd3d8681d93369ebf1534313859495ef30ec57b96209d2725b46234af792da26d462341bf8d3e468488f83e301ee3a4ca558b0f0cea06fc122851b00fd188602883f50c4201fc9118511057e09dcacd8af6857f0afc17f82c08c43146c31085969eb3300c4b489b71e87314c4b68c549e2f213c9794f0b927218a431798a5007d3bfe57a832c9df7028c04f81589db706f423183929d8f27e424e826c873f25241cf4d119a8e503249fc95320322f0c057893f1a2241ca25bcdbb096d3b16051890d25d9394672887e889e320f42784ec1abd6148404e43d187a2332275fd00b10f2201c8e94ea980f6148490d8e959cb619da747c1491d0b052c4fa81a1259939fe8098e651a46210c47c96869cdf5dc4b3c44b7916243bc41e8a73053a12da733c8493041398e16582c9191d395e9ee91209ca72e043a98b829c934a140ed81d9077138ee30592a09c63028404f855b003e0a3a70cc06b14a5382e0f492529beb03fc8c04a25909a1d0c6628a249be301f4a294dc38b3203926a8c3fb2765350604c8672962f028c04f96f494af1d0445b851b2b7d281654d899515860d5c484496588b622bc4ca87410139258e07b83fb14ad0eae08183aa92c314dc75449438d2e4ca486f4941860661ba489c3b1019d19f603c977d05fe2962057c961015d18e647b92828b3328144f643dd9846317c35f86e3188a6034a348e4711ee3b1a1a4c84b04230fb495d41759db650da057c3dd129a253c31c8c69288a32049f8942729ae02bc1f592151ea623040ba80f721824ccca90883d0516092433e941e82eb32041f58f5311824854aff919b2636244c985867721de177caa9828a815f0f7431c94d727e225944a681751846317c35f894f18d2511405786e30b3232041088349049251fc03d867d80fa2b4a1a4d4d7284e4fc46119445190225041a48c45301a19f448986770e9643bc6cf8c709227244c640467d988a2f84a6b942727e2308ca22894100f6)) (q (ReplayFast.packedGroup 6 0x2f6c47b8979179642240bb871308721bd437885a10b3e1d444d4846f08322ce41b8836f059632fa376c9772f462f4c4bb8bd50b362aa44bc8bcb12da2f84388888b0dde1bd4437886b0ebe05ec16682cb0f8a32fa286c9772f462f4c5e78bd5138e2f6c47b897917964224164888d086e21b443789470f7210745ec86ed1f0503964bb8bd521221b4c5ba869f0d8a2f4c9d2896d214642444ba8bdd179e1b145e989c717b625e45e588f71552278450f891912ee5e8c369805516ea1e4434f8be113822f340fa89d901ca49ec7a8835906ee026c49c40e5929a2aa44f08a0700d62f744bb8bd50ca200545d780e50a1a012485b8b9330063d3a4eccbcf1032209c41d8bdb172623dc2748359215e203482c89d88a1b29ac52986510f721f145ec850d300646fc0248b92a16f252c1b88f80a15726f45f048d39c0e234c57850a98f723df2851cbdf137a4222848c96d2c3d423e4a6908992da2f82843c7b71ef942063db87dd063a3b1a83dc4f90fa541ce47b928327560a2477d9344a0db290489b4b5b85962d6a833c8b11a6620f412896749bf737ec777505da5fa4166b76803e8a17568cbc44009973e25dc5d6400180120004285504d92fa2fb2824d1a913d940ee8ff842486ef18a431795d5261609c40ed82051aaa0dda819c35917020f84a4f8c290c62305c314862f14e6401c9b487010f4e135c5468bd506c2305c6148feb1c06312c114884b0fd1401e43d88a11162313c9348c4a99bf1b2c66f413f8d9a081c09f4fdf87d23f7a689c20707de112424584d499bf153c4218cdf05b203fc34c4cb986a2248cbaa47cd9a2632e2146c9770922126424d84970f9a2fcc01f8bdb040a131c31483692af6230454d8ab71cea507481d900712ee31341469032a0771f341028499093600fc31484c72af62a6c63884c5098212445f98e73072241223e6c49117e6125c5ed83690932126c01f862911fa25dc626928f0f621ecc8088c71118e25343e692970e761b1486d88c1156e40ea463c499093600fc25f806d2af51f364bb8499093600fc314928f0f6223f4808837b18e212445f987cd000e179c5e0874d295e06f44ba8393118e130c3f0893a8f9b30bc24c849b007e18a494787b30d3e1ec447e849117e625dc6268939283612fcbf18c71000e1f345e05049800e2f02822c35723d940ee73a90339efa30fa79bc3610635295e31886d10e721ed4078896f1bd619cc10283b500fe3cdc52b502b8c621b44aa9928f05261ecc1ab81ff207200fa813c6451ece2fca812c8490a3e1b4431890190b2e09340295021998a03d433a50198da24a5c8134f098c425ccc01f4a5d81e62962399c59b0e161bba37dc3fd1e1106be1f5862f0c522a34c364073919e232c4cb8a5d0e02263c3999021204a081c0df8073201e2aec99a962b202a555c172835707820fe41f9962d09ae40640d78bdb08de0d8437d5021932e29cc39e902094bb29744ca902b14e5297652e88cf132e2a6c22f9025037e403cb55962b2aae06bc1ef901894bb233c6f5899714ba555c8158a7300fe265443d88b1282639d48b292ab178140ae4678997136a4034103807321cd297646788cb132e0d641fe8a5d14e622dc49c862f204140964cb9021936a403280cc8cf1196265c1038073202a58b480c90e726d221ec45894131cea27a280cc207119e236c39e8abb266a29cc1ab83f907e6135c0d78bdd08de4fd280ac63122524046b378aba8df7265c37d9011185e313435c82192459404646d94ce843332044a294290cba19843a2850114fa1f1c3e18c6c80e7233c465807315761e8cb3740738d9a1b5c46781bf1902081c4cb86fb119640442e088b70c5e265493295f712721ec4213844f00e606bc1ac87512b423ad4aab836307be3d9c73683811f2e0864a14955f0f8a29f2808c9970dae58b446781bf190229cc9b4887b1162504c73a8d2d2d5606bc80791612aad403e1ac95c8837f081c39c86d313fa37ac0df5007afba252a399c0732e821cca802d2d52b5140065e180dd17113fee4eb8a5e9fe702ec1d24fd180fa4f0a7e5c1bd0f693f160fe812502e13f0e01f86290eee53c27dec01d28bd386628288351e5503860bb80e113b6281a285ce190a153ee69bd89b09f6f46cc32e4fb5803e156a7d5cbb501ba2dea0bec0bd033605f24ddc9bb1c8614749854f998e063ba27cac3b5111d3e16435886d0b3e168416582cd12960dc42078afd133e1d9c5784f81929621ac436836f0b42166c1648cb68d6730d462f880b0d653dde0358a6a9ee7182c1dd81e91aa93db63b3899e86570cacbba4f6b84420a2a7b4c5532469357e2968d5e9ca7432c26a4dc9803e154c9dc4dc19166595a593c07f261606f41c94a7d81ae037c65b40af815e46e251cc9df304d12ce4c18751254a5884a6b9427129a26fc4bb8c490c8a29f47298db32c3e2c9c4bc88f7268a604cb0d846f12ea0da49698c5b010a28e41e9986b18ae20f4259408586b22114042880c964f1d446d9961f12ee3124ac981512c322c9c1e483d3177a334c55f83591ed63af43db803f11fa26a4248961b191b0da47be4b278ea2564c6e496191b66587c4bb8c490ebe1d8c3228ac51b82549c5938c8d18b633041b6836b1ec3599c58e4dc188de12446e083692c353af624d97809b9358644148dc9147200d401f83592f01) (ReplayFast.packedGroup 6 0x14dc3238cc09c9f21dc62881dd135631543e68bd512d226a4baa834b0ea230e474a8b811c9e3a9c1338c170f2a2e7a74ac3f9040e5d5a727cc3917aa2e047438ee51e35387e237849119f22fb26f2c6290c5e00fc985959309320d44a9f4d61892a61b2667c35907ee134a175c2eb1e992cee40c887718a224ec76c8eb12616305c21a883b00aa0ddc5cf41c7838e07d24ddc3f7137521de4de81dd98a641844d98c5310ee0f145ea896f189e333c62587b908b63144b559061170246241c883f7173e39846268b3b03ba241473781f283bb08b4628906112e62fb47308c4d10660f543c88ac130d6545c9068c39052a39bc48f8c29182e2c546e7850503b92cee4198b8107aa25cc5f68de520c121de6298ccf189625bc627845b045221dc4ca90d715760bfc125824516763144b558e1f17aa0fac0d792d52cde24f41dd8807230121de6678229189625bc6278877060e333c4c796ab1ac2387c54d9489014e2f5410283eb035e4f4c547805b2a11387e114896f189e333c62587b908b65aac4b9906117022fb41ea8d61173e20cc7308c4d1bcb545c61c8e6f123e30a46798c169ac3116c138824b1c3d333e4b78c4f20c2333c1288abb2bee22c49244ccf88b60f141c88bd507ee2e7c7308c4d1a664922601c07f15763c4259cce651a4644fc3bd929e94a7016c93f44d187d62a3426891bd03b256a24ecc09d0e6e06bc87387ab13b213045b5814382863502503c38f0ce5276604e835909a62a3400b9558938b081c36989fd26161d3a4b4ca2305c20f044de89ab12d2314462a87cd17aa0f541e98b81173e081cc27835904e224fe68a930a918b015c84c48a78e0217a2170c2e11775219e36a884f1e11202e36996648bfb016c84142e194460f6c60183df173e0f245ea83e105c22e022bac00717d90b8610389bd13564f5462882e118a9128e1ac95c687ff101c74643c3a61e00f21cec00718a50bde4ed8a1e85c34a3c6d942a98f86275a0d8c1d31bd102ae4d1970125ce128c24d81db03ca078441f880d0a924eb413c899702720e746bd890112ee02ac64b89ad27d615d406780b712da0344b3087b3101648a2055d70125ce126c0ed81e5107e20342a493ad04f2265c09c839d1af624044bb82a900a225b4055851d27d615d41ff95e901a2039c156874d00fe1eb4bbe880b190648a44e28c3481574eb441f880d2e024b9c0f281db093604e41ce82a912da322402881e10a9214b417080d10fda08a415381710dae06c45dc8bb7015643220d8c4a303620df2170c279019d0aa64b6849b0786128c2379381138251c209cc83f1ac204e445393bd284e25d409c41f785be109209cc139107e358428f96b303ee4af490b82f7055201ec46280ef12e20b84b8d42a9907e147cb5981f7277a04ec9f841f7907e358409c88c103ee4a4428f88b121de0bdc36a98212d660b7c85783b10bfa0aa42a480ef03025eac90b80cf0e623ce40f2934513010aa609c883f0a3e1fb46b0977b26ea248415445fd92fe0b84b8d80ef030e033c0f284248763463497342e1ad9216ea0fbc1bb00da485a09cc83f277a147c3f68d6105c222c409c82211666509a09cc1f705c220fcc1093bd25221b5428f8fa11ac2230407c867700da0e4c20190730366524c44f88b12d660b7c8aa80cf130204e4247923c83ef20fc6b082e11182147c43383b103ee23dcb9b8fa12ef6427401f80f90a925eaa1d8c83f1ac20b8444f88c11162147cb59886703ee3e8407c94930cee26040d982df247a0eb424f832fa31a4a0a16fc32f05bd07de41f8d6105c2230494886d50a3e1fb412482851b06101494192d7007e2a340fb89231516379426b42e1907e4a4436a80530a3e5acc3f68d610bfa0ec445d88a7198a2b0c33b80f901de62dc0da896d05c2219c48a84052dca21d624984d685c320fc6b083b1198a147cb598ac30cee03e47ad88a711761fb411482e130ee25cc925893f199d0b8607c98b705c10ec641f92910daa014c2fe851f2d661fb46b089d90492281cc11887501f219dc03681b903660e4c067880f07624eac8c184d7080517f69de851f107e35840cb971b0bfa59da503c83f0a3e1fb412496b31ac24af446286772d6a5c6c04c49d9907e4a4436a851f2d661fb46b0984b1f42276495e88c51d29276641f8d6110ea203a49fc96d127d219e41f98590a3e5acc41f87ed1ac209fc142984b25221b54029871101f202649e4807e8e2337941c942438486210492b46ed80f61b149b746e991de24da286c66f0ce6146c077807e86330d648eb809c847b0d642698271230a076c8c640e581ca1b44848421d91ee3b62072c97717aa25d45ee89970d3e2aa45e790910f221b4c3628b7517a65e8c851891901ca4e94847896d17c208744a58177063e0c6411e940f12f221c45e585a10b362ce4374840b131905de7038091150623b4413853702ee1ffa11ec8cb061a237c947975517b625e4877883d2ef6492cb47929700fe03e433b851916964c7ca849464843b2f845e989772f46381c4658bcf1552251c3dc87c70f8a1efc4338bd917b620f49418979101a096c5e5852d0d0e04240868af5063e288420b958f231610dc5d789d9303208f47278b9282ef252c10e8ad71d8d039684890a312ee1b14bd18bd30da62dd45e7897517ba2f5434f8aa9274a143437680e5138e))) (q (q (ReplayFast.packedGroup 6 0x547ac41dd8c62212449d4015802a07745dd9061073a3a3212ec3f3214d0056924801504ba0ffc1938c5287ff248449188b7153629cc39f820509ae1ec419a81e90c1e00fa193c01504ba248c4d58c5511fe23f4947803f08d201b4b66425d84ba314c0ee8bbb000e2fb412e83ff18a509760ee8bbb04ba305c4c28b9f0c620c9c4ca96a7084e113c5c08a5717da532c614432784ba305c4c28b9f0c621c0439c8abb185211741ab893d103221244218c4b189a1edc0ee8bbb046a0f7c00a88cb305237fc6fe8b8130a62f5212ec1dd1776097462588310942314c3738c4d0f6e0c9c5cf8235097a1ce46798c28897b07745dd825d18960c9c5cf82350942314c3d08953132a109c2278e6d17d90c9e12e84a118a61e8462586e7189a1edc4188015119607745dd8953064e2654213844f17da12f41b1984f070232cc068949f244a30e225ec25d0942314c6258327132a113c9b48359002a0cd44308575075e12f468a81e909590c9e0ee8bbb0e021ce41938c292c962e022bac01504ba128462987a1189607745dd81ff098223d44ca8575189d218612e84a118a61e84625801503ba2eec54688f30c1e313c2ba899509820eba3d0c1dd17760f241ef83e117aa2e7c5c08861040e0c9c5469739075d1b9e00a81dd1776463437383c907be0f845ea8b9f1702125443046e7802a23bc627825d0942314c62581dd1776254c2ba899526d2109c227862f17da4c4c7ea8b9e8aeb20c456087010e722aec61482e50d721414c228dcf16790ebe77a936884bb00540ee8bbb04ba206441d8827173e31341ac875d231a24f462988ad0ae9097612e8c4f0942314c4b6897318aa2fb437383af1899180e1ac8fe6875f1efc00a88cb03ba2eec70a8d4713aa239461c852d0a620ebc1e483e117aa61545c043af84b607745dd8363002a2b043d08b810d8621dc5ea88f102060ebc6c08b9f009205240689225293d0ebe19a8a8d075e016c30186952fc62654498c4c10f6123c634e83bf066a016a43bcf8b1ee2041c41547a18d9a615434c8da917a91b9e0ee8bbb12e62fb41b18563002a254c41e875d1a6612dc8c687e7173e08a41ef8e6d0a82109ca4f89951d22455c6bc43ff93560ffa12ec1dd177625bc12e464f8c6221244994015802a314c250c1dd1776001c4d58e8c84bb314c003904c802b09746288015097e193c6258f7b116249948ea8849107a305c2508a73132618bc49c84c9099a0d443da906100b630e46268b9f0ea239845ea8f270da63ad48ec44a19162128459d464f802a097462884bf0c9e1b9c25087a1125e135a373c64f04ba314400a81dd1776254c808899510f6228454d8c4f040a1ee426b835922c62e7a327c25d18a207745dd8953084e113c5398bed0c5e22dc49c835921ee2e7a25fc4bf14e61cf431788b70f62133449c44bf85c2128454d892f1da51286317926526d224c4a7b42e1a0222654a848a9a84bb12fc4b684a082b729cc85a84d3040a097200ac1dd1776005417083c907be0f846298bd5173e2e0424b8a8d18aa056c92443278e721cfc55d873d08ba44c20adc3590c5224e4373900e802b005462a88f1002a31540ad846f064e193c62889391276404445088b1116e2a6c6278c4b14e654243a88aa7173e2114a288c4c8c9f0054250c9b318a90c9e00a8c5508de0c9c5468bd5091a2fb42508a730c5e4922250c1dd17760d844a98ac110ee26cc62886310942305c328896f053a06fcb3c8c4f18962e0443d8a9b0f7220c40cc8f671e5622ac72e8ccb0a0613e403581070c9d21de39e85e11329128661481dd17760d843188c17200e49944ca8701094231346648b9f201e40ca250c6b9107a21146258b9f046a3fe2246c48d1ba50c9e3149248802b12445f6896d03ba2eec00a8c5282b707745dd832702b621dc248849b17da00fc3148c5112da1284629487782b63154924832703ba2eec3148931125e00fc932848f0aea314a25fc9bd18a5056e25f8c5110ee056c6294877897e26f462844bf897e0c9c0ee8bbb06b22e7c43b928f18aa25a42458bed154e312c1ce8b3ba02222c44ca4aa783ba2eec4a98235106626ac6299011132a21ec4508d69189d25a643b8327251e07a402d878f18aa51e44b988f19356314a43bc4c7098607745dd87b30f625f8c62988771356315243bc4910ae907760ee887718a226ac62a87cd11e231344ba88f7189e2d4c24c896906b2130c25f8b9f072208a46e2928329fa312a4b4c8f1189a07744d58c5510ee31442748b5325a6305c4d2846f0f9a2f544bc8bed06d2379447b8975189e25a459d8939127621ec41e8c4b0f7247844f483a5045230a4553983d01ee3a1a5a9c87718a207744d58c550f9a2f544788c4d12f22fb41b484e91bca25d462788f712d22b049a2975506961d441a88d7304ea3a548578c391d0e20f460b8b8129ea2e7c625986b1e42191c3248afd074a3a942998b3491e321dc62881dd135631543e68bd516a6232c47f88f111fa313c01a803f0f7e07fc2b4922b173d2d4e43b8c5103ba26ac62a87cd17aa25a47278e1f10ee31440ee89ab18aa393c24d8de50f9a2f541338b9f06b22cec49c887b10ee31440ee89ab18aa1f345ea8267173e2afc62587b70f2a305c2488bed06d200d42f5846f12d2253456083a502062d4c61c8cfd1b1e30a25a9cb530d5a) (ReplayFast.packedGroup 6 0x314c600463d8c7a257a031c06312b5173641085cc836f216c0db4b4387d657d223bc6cb08ed08f6422823c873f251c1cf4951acd62d0a0f7c63f12a107560f781d4877b20fc1de478f92163722371c6e30f1d1d2e371874a93031b8c4c0478b8dc61e2a3a6c6e30e991d1e371874680371b8c00d41918dc606422dec6e30b7916ee37185ba8b6f1b8c2db45bf8dc616fa00ad50b002906260c480148e5b1cb400a47318e6200520c2c185002916be2d780148f071e0c00a47758eea00523b8c77100291dbe3b780148e571cac00a47298e520052393c72700291c9639280148b5b16b400a497f92fe00525b7c01f0aaa4a6a4afc95f16dd138601384e092b7173c64f478992b61e222e6c00b0b9906de3e481b6847b0fdc11e4e51803e39421a7c96d069d0d7604f835c92a325449e64e89a46a157268dc0a31d1127665a9974e92bb257489246b38dc61aca36ac3f713b1188636a86208007000c68d41d58ec60752345c8430d15218e30088629e2f01ecc514f118f92500a75bc07b217118ee75b863a801f1b240074f098d922bca781c30922813bfe42191548ccb13b43324ef59916552a217c42f2a593b96ad2942e9d8f26c499e4eb59f724e826ebcf4b1bad3abe35c8ee882ff1b440bf4ea790965d62399c63f0e653a5641d8fde9c33256c70c44a187d212826e4c0a31b9129f60138a7c95c320ec86e489b87b6226a2c6cae10b190436001810c96bb177cc50484787de3c5a27ec02b09f908c60148230823f211c08f4b5780562d725a6c02916ad2b6e0158b4c81572b6c055425d951a0972746c8431ebd3a1e423989e9ce7211cba14e6387d656a2729c8f930d1393e4af982a93ff27fcc1f44b58daa12d256dc84715b5391e1fb97c0832f20fc0cb4e238da23c8a70fc6d32ac1205666f88149ba71d0488046678ef6199a696c5631a5936be54d8e729b5325d48f74d8f89da4faa6b9c1db1ff935a628991069aaf040c7134d439eba32246a18d41152d350e1e08c891eba2ecc1f08d4316f10afe02886d71f8a0afa6a1c12511ad35068c691fa857f09fc02882be9a2b27547d146ff8dfe00524b8c9710029294643d8a5086bf001c5f242bf908e235c15f96a9264d00b64b69565109e5ccc0288fc50c623c0c016860d0c1624cc7cf970d0f56228455742bf84fe622c15f835f1d5d314e841805b04f6314a660cbb71c5a2ed2433c84f2e66219a659c9c7176931565e383db181d314e09483f507750deea2f837a98a313d49684c4f857a0ff402a4c4d81323504c2d86748fd726fc5f787eb1779283e4ed8a0e9897317c7238c44989350746388be12c4631a261cc4ff086e2d925eac6ad0a6e3302544cbf1170a2f648258ba281d703ac62f4a8593ae28fa4bbc9970c621ec43d987010da2561c4bb8bf5178630c45c48a89032925dea228977002a2a145528bc117622ecc5b98bb9176e1efc3ca8b9110523a2c8bd837106de036c7c08eb31dfd2a165428b771bfe2fa2542ca8906c62a12544c3e107be2de43ca8120950b5114745969e938725dc00a8751136205447138c4491d718ac2c8437b81ce033a158d75527e10ab647589e3150903ae62280eb1c450a9e61a95f3188907e6a6b8977002a265c5dd839b12322e343c88b9f12ea31c463b8bd5109e18c40fc89c3308223f454441f9973e31c404f84a72eaa232c42781f9013e219c5c687950c62213c4bc877f12ee1ecc3d886cb0da21c041bd82a7188a30d49578da3178e54c44dc81bd0482025a153c4a712ee0ee41df81eb055a06ccb24874c83f307640fc957707720a9c15682b114b236ac6344c2997c225d463b8c23104e30a4253834b23e2232cb914c299846209c5c686c317c22b2c4ba8c770f7e25e45fc879112ee00545dd8919182e129402288fd0c52270c837884b0d8a31a461a81b70a0a18fc11486631ece2f1c06891c6982f0d2c0448bed91fe00fa565c77907e20d6424b8d972b260224ba4486780a2213c1fa89770c621b5c9478fc50f661eac2cb81b90bc6219c3a649c397c22eec4ba8c770f7e25e45fc8977002a270c1a584a5094e0114314906f12661b14365887b186a308c31f8f6713d22f1c634824f260d270e5c68be1177625d463b87bf12f22fe44bb8015132e31143228bd50c62610449d8933251e5d541aa84a72e3e0fb44e1905115952f5662286450d621efc611957d104e271c18e93a502ed2eeea22834928392e7e47b91fa97031af432e866101b62d725a9d10b19012cee9bb911a9623109c5604ac39ca61362560c909132925ee4bd8014954f11f44154a5796620bea379c97700290bee17d87050de5292e4368e6310d5288e1b4810b074d0be611182f88b07160c95c416182c246f24b4ce511ada2c5c1444959978a31d46218c670c8a5e822f3c0ef3159005e2f380168baf175c33b48f38b42166c65b4469958611a221dc3db087523c61dd8b5f2301224e05f8ff290c30a145878d4301d109ce36382728f9f25143e7943a8f43152c01f461db08e1a1a2bac36713ad15c66d78e5c8033141435f87b7103a18746e892d1046a08dc11780190ae2224c5888a4a802b00542ba46e795fa2cd22bacc49136a288c7a141cfa18226c20d8c1cf036105160a28fd68a1b18c43659634897b1b4c1f783e289431b0c6ab446992b214321cec63120050c9e4ac8d40802b)) (q (ReplayFast.packedGroup 6 0x37267068f471f65357641e91570fcd345694d96cb0262398a3c1cb6f1aee1e0c6d34cb38a2e486a627c359189e4572123ccb31be9088e7eb883d048e088cb75807f0306109217cc13921de20f468182f9107a1f9c7eb81391a2a2d2c764929a9a2b028c47c8dc5101d0be69748fd7107a122c58b8e5105f210940978187231a5bd403f977b0bfe19f2681c5190fcd220e42096949103220c4408a70998318b4c584cb39ec6145c8bb85af1a6e516487784f30d22460264fc3c504a2093c124944707d6116c9bb8edb164e2b048bb85e32a261f9c47883bb107a460a625c44f15024c4c4ca88f9290521861f78fa906be397c0948e9710c10b3622d83c5288e25c411e8995037a1d1c03e8255014e397caf2421f859a087a599c7b9059a08bc10fc269043d295e54693ce93d72c944f6487390e61bbc166864b14ad148e1a185a10ddd0ea629c905a8687252c870836f1661073e46a8e2f07d61f340e742ff85fe325475a42ff92f225b44ba82ff0686028c485852307520ac24e6cc9f188521fe0a894f5097a02b21d4c90b07525dea291c90b01461bcca20808d283a31a4b8e98832eaa31dc56c8c4b17f10d0e47f897512da0bfc9a189790de60d0ca20808d283a31a4b8e8fbf11ee31dc5fc8c4517562224443852318461ab47be837106de21fc01f828725f6413c1df83ef251121fe379864515b2027cb8a8b8d009227ac57a8a712eaa317c3a990528a47311447b93430de6210c5998f412e6e340c142852d0a9201046b1839d13990d0e43d88ff10fe243401f8343107e5ebc289851d0fd20924659434391fe0bfc9a1887b198221fc486803f11fe0bfc4ba896d068656aca564343ae2a24349a1887b04b6201c3f4822926460d0c1f591e51ac50d0e68083430a453406baf8ba91076308243fc8ff10f60bfc9a18cc112ea25b4680904f05610d0e1a18ba9184258f45c5434390fe302c5d3834317113406680803f24aa0a1c97d883f077e0fbc9454d0190f64d0c6608d0116965bc440483bf03ce26a2680c83f2f5e4a042a4851d0fd20a14659c2511965330647b86392ef620f492a82850fce5a3c01f84ed169601042b98d6328f532ce03f95e32f550ea6305934485ff01144d284a71346129424b897912da25d443d88ff05fe5e4497383a92959327e620887f18890ea6bbd883d1ed10bfe43d86f3288202346348e5323f631dc56c8bf9188a22244438c230d5a327c62f83a90c5224e4b1b830105fe0344a1e81ef0f621ecc3348c34993f1ab43a987b9129e19144a598bf06e2414c83588f314ad3256022890b1f72155c56d4c4b98be31146118889110e312c7be86450ea614bc1b8836f15ea414c5384adba73e1a72291c523171910564a4894710e2105437a47eb92f21faa4bbc77921a51c0e3818eae91ff12447b247a98f7e237468044b58f5212d4b9a47a9a04a406445a8d5c817b1f1c3e28db91bbe1ccc87080bd15b51dfe5de86b50d7e3302248c491193d1a1624b95931c5e00fc465813123e25e7434e44919b92124424b8d15098e1a1404f877f09d21ea409891f124d6007c14547a98922125c342809f2eaa232c74884e9178207fc3bf896d178e12bc4bc897517862ee44bb8cb28d0b124424b8d1512f22ec44ba8bc31e422a943798c17007e2ee4186959311fe0d44322875130862dcc35893a50d0a1a0c084852d209e2f04745836f1639131e1f8835924b25d2426c4491898e37244318491192a2e443ca8bb51062209c5df8bc111ee1ea264ac4c71b92218c248883b10522ed45e0863104ea4a3c9a24863a4f6613c7ad44c78932126c938886324f612442638bc5192a5c6441b890b25ce2ed2263c81909324a3c938849b12ea23f4314893b1266131c1ac83570f622e44557883b10522ed41d88bc090c712649479271040e218c5da8dc90c521ec4463900f1eb62e4441d84909b071b34b6248638c4a1b5c8a444919b922ebc248886312f2492a431c6f312ea2f0c5c88f211c3a11bc7a18bb90c8a252c745901b178220f447b84e9268a518cbaa8d8324ce3e844318d8e9e8725d45e1877906964d14465954917813876379897507460e94664825b02062f0431c901b129618fc3228bb719fa2ee26e4cdc9178912465d786f312ea0d645e18491177225e49258f4308de49c44d186291276212c5df8b03176e387467e4f438ef21bcc4ba8bc30f2a2ed47908aa5182e0d2c9a281c311962f043df894b0c9a3b0c3fc9667148112463ca8bb5175e1bcc3228491309e2dcc78d810f0ea24b2c9a28bc089231bcc4ba83591e421244938924b11fa18a47be893b1096406a79cc26729313c8e7ad8499069a350a790c96d288937264b689192f8d350e1e0916924f5345624b80a311fa5d5464fc96d177a26fc5e34c5391fa38ba197cd55065d256e0948c9d1ee63ec2410c84330b11886142985889631b2c02d927f007d0d7e72f83311f5100b65d98eef19123d741f08b7910423bbc6448f5d1a8630245d983e116f22a5c4ad83c10cf60d7c5fe884f00a2008436b8631096218342a28f35005a5c3460788671822314c64f8621252e57c264fc67b2f2a416c5ff4c538ec2001c4bf8be486bf2ecc629896d12f20d7c6074c539dde32245d983e11a86302454b8f5d16f2256c4138f3b1a2a30424afc6f312e23cea4adc52d30aa0084c438c009043) (q (ReplayFast.packedGroup 6 0xc24ae443ab8aae5b1cb73825b07561a72225c9b32ed90d3603c9534843b014442686250dae3bf47ab8edc800b32247ad83c124f6001423c8bdf06b2212c1a68be31d7a108445888b32ea6126401f821d168e2f5a210c359230a3c145f6434da0a2265c7ad847917be32241ac8baf24f60f044da8bd71136081c04095c6827f112c2268224803b1b3416c4005800a5db47f49089000a5db44c190aa800b001493d8f5b19120f041ac95c7003a42445f1401d991249ec1e080051eb60d64ae38019936a2f5a002cbaf24f63d6c644800508f22f7c4228bdb00322f5c44d8207003a51bc828808194e6117c2278a9b2fc218bca3c94432aba0eba00ed27b1912081c791928f006a18a446387b080331e0410e4005a9b602041a6976d21562f6c00e959715522ebc6448a73000a5f843a08bd700325652002cbdb003a565c93d8aa9175e0014bb7813f17ae00645e8896f1f4e4d5c210400597b60074acb896f000a108209fd27b191204fc7f4434da9b602045ed87b7003a565c418927b19123d6c1e08359069a412c539845d0c2617742ef862f1db202545eb88cb008e1afc3fc85372ede3e9c6b8434d9eb632241ac8baf24f62f8410e8bd71136081c577848d196908764df8be0810349ec7ad8c890782020410381fb040213042668bd71e5e46345408ed915365d4a040cf5b191202045eb8f2f06b2587c4da8a73043a2f8a040cf5b191202041a68d43013e028cb6e40818102011c00e959729b620c493d8f5b19120f04826886306b22bbc01f84e903d251bc64590530f6232ec3098d719ae25652829d33520a326ac5f04c8b8d3e217c6454479937a26cc23c8be081033d6c64483c101020d64826d76d215625b47f4c9b328dd3ef60b8938d0f5d1f2e36687ca8277117c09d458396ce3ef200ed27b003a2f5c2c189b528dd164e32f884f06b20ccc2c988f9023d32d60038bca8d27213c1ac80a30c4e50ac2c94583a4f63d6c0288c890782160c1ac884f0cbe3af469e82c3231e3b646aa8221230a5d4c45896bc8b0749ec00e8f2f17ad11b631f8cb4803b3d6c0288c890782081c36b904d0b0605cc00e862b02b6350c26a835303764ba42364583a4f6413400e8f5b19121b5c1e086930b0651ba349d27b19123c8c94791488b071b5c10384d906a6541c2bdcabb0f69007636b83c11eb60144644820702e634c40f291ab0af61a4c2c7801d0eee016c6aa834d27ae160a349cf5b19120f043158625007e0d346aa858385820ae4c5b8582803b1b5c0288fe90b2a163c0de866d109a00746ba457b9eb6014436b83c11912081c69881e52356152c349803f1aaa0d34160857b0f65413693d8f5b1912218cabf80211c16197a825c3591fc21bee45b8a9b14e61bea797c7910dfa23fc4e48f2ea0670dcc1ef8120a04b0d8c80cc97917f1401e7be8c44a007573463e4fff81324f74bd982d304493ff63288c810e1e19727c4c63f12e132ce00f95f719664da2571c65119021c0457187289d934becb4e83b886b70284051862911fa1ec449c89330412212c03c835a8f5b420c25a86c5227e3cb469b8695250a156c31487ac8c131efc2c345a9808a35cc2d444ab9ffe18c4424968f2d490abe8418f2d267e1eba155c7771d910a9631480a3132a25b44b98d3508c212ac1528fd106b62154aac860912710a9631480a307da0edc1dc82a530ea55641558f88854b0fb431482af054a3e0c7c4d1c70f621eac0ab8e48860318c449c89330602213c1ad432584f634d41f6862f28860eda0b3c09f132a25b43189443064a24e41998166864b18c4a21809f132a25b4192816782ce25c437186cb077e1ed4094933e9d93265436292250cde06ec7648d6b02fe18c42bb96be9d9348940dd86c50d32615470690de926f46348fd9255007e18a4a5b8936962f20f425a90ef1a063f5c18298b700fe17547648f89162e5eac13f835b007e463431489369fe700fc8c6904e9d330e5472487b124ba1b8a1c4c46107123a6442280a7151e095274cd7b52ce9369e3628e7f0cde3cb401f918d1f6a369c143904f26e20f3485f835f1d31059e3d887ab267e059cbef4fe7814618a447c893912660c04422835a9fbf20f4b2a8fd69fab448c5a24fb980fa01e43a64835906a392a7dac83d1b4d3ec62ad8d6b30f219d412883b495db0114576468f927a3c143d3868e9f471c9c395807e8c1353b430485e89f3f07fc8c64d9d8f623c3c2668d9c8d1f2a3426b419192da016c24983511f3e4da44ca862f03223dcc34783b70996439a7cfc79b1326135a412c63110923d8c49e882526d13e0e314860f12653dee2d6803e832318bc1dc83bf0992132c7b981910f613dce1a883331271359641e91dc832318bc6b289392ab220f448b40cd832203327b4c6290ee21ec27b2c40109a93c863e28f209ebf20f41ec412f825e07aa7acc6311b393d3e425835903fe35948f64f4788de613a7a1d30b0c5e53c20c2c1850dfd3c863e38a7c9d5f13d471b4e9786ae0d4494b807f251e08143d74e51a01e212c1ac91d500aa61d419982bc9c3b191489a4d3b907a34ea706cf171a69295e7b1968f27891e1e0448c5313621e1c4d0955306a2073c319807b27c6295a629d59318a600fc9b0813105163ed434e4a779c5a212c1ac8a770fcd0dee9d785190d924ebc8d085e30e9652bc0d9824906f5) (ReplayFast.packedGroup 6 0x5749a5956512e618c423187390da203c47d390630f6a03d40a79059153639f468485771279080e4b682032aca1ce49a588b112e259e44b9815d055e2d4c5d98c0b17ca03ec1b18b1718121efc7be82ab18010abe0ae9565269625cc4589679084e25c44db8bc92a6631e40958953055e31cc3df8f7d188e3b3491242ab85561eb2157d34b12e626dc5fd815d052f2f247d28d3284070a5c73a815d10a255949a589730e72223c5d98be506c6080cb3c897101f63df460086c505560aba101c88f1816304414b8c0911b605745d99565269625cc5f28363180e1aac73a88510e722a6c4b880fb1efa300491286c5040606d43378b7900aa0f343da84f5003e184c495892f15c25af46d58b96911f0a5c73a815d10a255944b989b7179254cc6358bfb025610a44b88f7d188e48940689514862b2a6c39c90930cde06d444787b509da2484406429782ba2144ab2934b12e61ce44dc96791fce25c414b8bb3180e302c5f280fb0f720d8c6d38d1e852f55949a589b912e259e47f3873902ba21444b986ab136e2f246358c79025620c43dc8f7d188e1b146d3866f052e13d44619449215e0c524dcc15d10a255949a589730e7226e45d98c0718162f943dc836312e203ec7be8c010d8a3cb410185090cde0f342768ff293734d2c54d815d2aca25cc4db8bc918d62fec1eb8bad05c625c44dc922501ea0a5a048c9f901225d6c6b8457586ca15d24fbcf0d187516762ce84ea91231ee4a484807912227da307c52d21010c0662b883118310836696907a841325bc10442038d8a1ce4337922512e6327410680f509da156c54d8da72cf103c64b886d30e7203c431887b5040607f454d86e32cf2028c30783008fbf2ed45dc8bc10b4f191496f44638e721b442314533973a5b647be402d805a0f9c2d344bb8fbe40821edc3db005911ce5c88bc1178639845d74469822a3262231c63122421ed40da867288ab01e423442978e72057491286c51e2e0a5c4588995037662dc89097ef1a660e263148b36852f1b1439c866f079a13b4bd442099d563e520aec96d26963bbc5638b3b08c234d431785c11c1a414ca7a899108c6109c4b8897312321aac22a87390f2225bc0ae820916a62ac46038c1116f22f946008c0b10621d8478687b918123df41c48fe706e20dbc74c906b07160fb44eb8677172e29a427a920084134d2c48c839b0f2234bc4db8c6b29fe2e3c5fd8c79188e1ee43228f7d317e0754104847302ee4272104c64518f22e3c10487b10ea23b84713906b1b3e14cc081800318e6106c14b8b3105ea2eb2104c1ed041212ecabb8339127224f4403977e958f2b1c77786d10e7237ec3188e56967725b422a896f269625cc4b88e0d137203ea22aceef0e72115459d49b9936e26e2706cdfb1dde1b147068e6ea13b0dc42078cd90b42167c65f508f8a661d7c770508998ce2fdc63a907397be257c6215061984a20c4635504d903a31aa602c5bf279216ea4dccc7918d62f8c6238bfb12bf1914c3548b98ea61d5c62347418bba18ea2dec5db0b7919ae59289f888cb301462b44559a6a115445d852108c9050e0a1807e88c359e459d88b9153622dc07c8a0b072e26e467d432596f60f9c5fe42b598220f945d6415da09a0f044b790611a6a11843a08eef0cd6414c1ca922502ba19dc29085e50bba25b412a934b064a0e24152891712660ad449c466b958e41841c780f71dde34d43a0895f209a0f044b6866aa0c30f041c980f920b34164777466b8c5e22dc78b8e490d8a19ac3d88e990c0e17a282cc739132a25b454d934aa0a71ce4bfd8e3f0da605740a18d3484ef09dc54750518b5e0262826cdfb26093cc6a0e8c2518d631e479898349ff7081c36989fc9f971ee44a98fca9fd304ac7be4fcb9ece2fea7adc285151d3d5e4b68c789e5f0d842a047598eb22bc2791d0010cc53c6631f951a9c77028471d4f0b8fa61fe46314a6f8fde45fc1cb45118a225c6a4f0c9e114dd3bf62ec85bc92831124212801b12fd09e607c97911082390c290851900fe026413c89409dbb20fc2a7929a88db11b462f4a8780fe55a41c986dd1f95177e3938fa326160d5c45285c709b50aee15c82bb109e01520fdc58b118107860fd8359127a597c54385df03d2078437f4ec3913208dc3ea4a09908a0d64c279185168e4634a698a0881030204c274a49898251e425689952906510a463d7ad1e15226e0fd88c68d9f1b3c028924311351c6664497e12d4e18ac53947158e321c5422289e1149137ce3698df29ae33b0c6b487c113ad35a676187fb0ff209ac5204d439d8629044004cdb8d9a230a65ac6cd00b6007466d4c8b93562f22121c2070dae090a349c11f01421a4a644d5c9132a0d4c55d48c380b65e9a45fc8ff0df7218c5e445938b2602a2225c7390da619bc2909368800b00141e488ff17921bec225421d843a160a37dcf5b000a0f2447f8bc924f632241e083590df6571c43146fb800a0f2447f8bc90df6218e4da8bbc8df700141e488ff179249ec6448863040e02045f6434d840e1b4c4fe834d00fd17861ac86fa812b01444278095060e0b0a2bdc2070af622fa2d1cffb0b4515ee22e88c30bc215ea121c0511dfa3c6412195130a9235a22c1c6cf00a2226c4638173007e160c0dd97c497db26ac5e348c7824e226e3678f188f032434b80445d86a6))))) (q (q (q (ReplayFast.packedGroup 6 0x42a46214a1592e200b44b7897308b61d3c8448a0f142a285e4d98c78942b11e44d98369188e60c46354a0f97f62f2c5f594c323bd13ee6178e8b1861073631f86610cba17cc0e684fb09c1073631f85f30cc2275c4798a15039900ae01585f3142d1f3ec088c6e85533eb4154894a8877251c101843b20be1eec53e87cf07051d667458c3e8deb1d543ac420f8efa4a3c022820e805b25b401645f987da4ffa291cc5b17ae31649078bee89cf1bd4434841e824b1efc092419b8f72252cc5f82030cba198437886ef06e23b842918505033605e42738889216e237c58e456d98ea5d8c5ef439f91de4a0a08cca0f02310ab62fc82ac856b2f4435a8bd6805718fc01542979d5e19720e5cc310d6a316a0bec6430c8229c403b8a55162a33cc2e641678a722c744eb82cb11be297c6da412592960e7c8e08e351ec100a63dc8889005100ae330817d21c100a611987d4804f00ac013802922562a92078c11113e900b6ab2896f03964d2c078802d186e059c45882970d4a1ae435e89d9188e30940928b8e852f03c40168c3712e218fc4b98c7919020ad4095829709733a2c6394297805a4d2c0b3897317f6304414b82b581e200b461b934b02ce22c44b8863f12e62fec63c8c1115ba072c6408b531bba12e463982b5175a206442487bf1d1630941b882a5188e34bc5c780490ca6405c1a08edf1d2a08a417887ef216e13d43fb856c9a5f1b344fd46538c7e012480b885515c219748ed85cb0ca5215628084f70ca73f5453842a58f521efc31f853702ba2beca4c87631451059e0168c7901e230dc60881cb190231ac3dc81670d3e1a9435e8c47171e25cc5fd89fb2a6604ac5e484290ca6252a0b3c0f1005a30dc9a58c8118f231ac6978c7312e6369c4b8863f17f620743dc8c1115ba072c4a598bf06e221543188d35054a2eb429f93db0652311c36589fb1e5a58d45c7906f0eee2e043808166865314fc40e8dcf0c7e1ee41948d2b0cc619740d487b900ee23cc858432989fe2d5c4eb8b310e1e328487042a5a69618c40e5884f02aa617c499832915760a9448b4d358f7221ec4c88bb30faa0bd41149531175921560788c37269625c431f8c6b18e620740e58c81184a58e44f487890cba21ec1f68701132a215469a4da797f620743dc8add2a6604ac5e4894b308a35c66e788ab1fca2c545384d2f805a31e463587b901e230dc6088add03964d2c48c879119020b8c7a58bad13b2373c4b98bfb05ea0f5c5e489710c7e602cc5f8371176634bc61296390f1219741f7870f171e2a649014d2f8c62210c49e8fd12cea34d4b1b899501a22b8a5d9c87b15361f4c0cc8b5693b31a9435c8c4719be309249bc2350c7e1ee4c05836506ce22ac69589b916ad049631888490c9e04a449e977f01fa5bba016c9b7269604944b9897101e22ffc31f81cb005a302460587bf13b225c40788bff0c7e25cc5f28ab11902377425c8b97103221245fe877391b63a2c1b7837127b6275452084831ed912e66ee88b1097100b64b988b101e23204699883d16a608a449b8971005a1dcc4db8bff18162f945d983631a5e300433396029a5f2ecc71b84f504521d8431f96630cc639b439984311e412d3678e8701217626523b9c69f1e5a1dca092c1cb01e2049473a897112e626dc5ff8be50c7e27641b98c09181603c45ff863f180e2ac473a8c811a5a300440e88db0c7e2ac466c894b317e1d446e7837113aa420c2968b790d2a3e14365888917fa2e0467985310e1e01dc5a64d2d91b61d8466cc94b317e267c2408483213927ee7d483ef12b50b3e46d881d0c7e252cc2288ab137234b41b3833d11e627ec1678cd89a5b26e410188ab14e126e631f870f22e5235e3808abb15c6197417284ff14f9218643d8a9b0faa1f4c0cc803090bb02b46178c271e1a304a42ac8551fa110463b88916824b03c44b989710822072c9a5812519be25c44b989190f2203c46408e9d0a4e21842858905004a26dc5ff8c0b180e2ff45cb8b790c7e080c2828e190cc6480444485c581b63dda092c97112e603c40928411936e2ffc6058c070c7e1ee44ec4125a696072c4b8897301e23a744db8ab117fe302c6038be518025e545cb8761024a120c24088330f7218fcc05836f06e2104437b90e10b8a427442e85a10e1e01dc7124125980e4d2c0e58e9d172e03c45ff8be510661d843dc863f30160dc46e7899f0d06232c2968f4117fa14140ae8cf31ffa01da016c3c1005a3d7446b81251a81072e4b780f1190225cc0e589711a5a26e225cc4b92ce9072e4b9934b01e232044b88d2d182230dc5f18c7917f618fcbb18c6b1a662d4c0e54d2d936e03ea68fd89d18e50de66408815179e2f645e88bdd175e14143dc88310c7e1ae43318d2b06f248b2684cd7b17c631e45fd920f18e532763858a7c96a73774833477391621a7ca9480ad0c62193c7ef918d15761dca59dcc310f7230b258bcabb1f792b1e6358d7b11232f8c63c8891179129a63b79082937330dc5f18c7918e648445fd48fb8d9620fc47d49218ede1a52461c5d10ba6377a447c54f2dfe016c65747ad8256602a355cc8118ea50e45e28a9117ed15de3dd8a7c88c71d4468e43cd9296575c67942af94fa19e4a7942ab8eea00fa101c63f0a0e42120e5cfa51791030e06181cb1925057627b85a120a903c64b7820312da) (ReplayFast.packedGroup 6 0x46e45d802f12e225cc4b7820911f621944d98373000a39ec6408ad518662f7c63a8bf7184218fc08d88191a0220ec9db847f0fe23d9c90683ab0f8a1f1c12d8a392d9d046e619863f184231d456a87f1245a1f143e3811b241a2ea412d884126ea4edc51cd3950aaa02e41868a3890cb00bc45d88fb041226cc4b8897312de32046198bdf18ea2fdc5e28c210c7e0da459c8ba907a6252c680811b88fe1d947c58103241a098c12d83690cf61e445aa899f1196219440b86f70a5a05e40bd8ad702352d563c887510ece1a7434b852d0d9a2b5c5c54b39b00a00b245dc02d005e25c44b9896f041232044d7887d1176407450b8dbd13662b546218c7517ee2ea4563c3630ec2598c67789b91f2e1ccc3e38b2115322cc42cf8869160a107a50bc02d08b60f141f582512572081460148bb841200bc4b7897110fa26bc4b98c8113662b545ef8c4318ea2fdc45d83c987921d8423f83611c6a33bc4dc8733133e603c3768b5511c210c464c48bb805a25c46218bc50ec2116c45d95f7157662bc128948e917700b445e88bb2ad262ba43ec9b3186500be4b7802e81932dcc5c891f5176900be1048c81158e00bc61b8c7d18d631e43dc80c917923e2459c4721b1960f846ba8b8e819321f401683c5045260ca017c72113662b1c0178209190230cc63a87b90192321469a8f89142d369e1f09033171635d610393d50bf934d60169447078a03441148d34819331d43dc8c3315aa32043c8898301922f1450b863f0ede420c6578b8b2e12308406e8dcf11563fac69794a8819300b44b883eb0c7e03244a54d358faa2b8c43d95f69a5f06ac33c4ac7958e31ac63c8be3041230dc4b88973182355cc5fd4ac793662b1a457c8af19112d4e016845b129659341c88701045256dcafb4ac798ce2f7c63a87b9041230cc64089710c7e25cc6518bf684ab2064c0b9708805f25bc0178c850412320473a8255188e35ec6358c7318f22b1c5e48b399ece25cc5fd4ac7841230dc63e887d190200b44b88ac7167e0f12563cadd17c6250ec0781248d5715ec38c4255805e08246408971135e25cc4d98e7515aa319c6218c6f18ea34b45fb402f841209544a186ab1af625bc0174a5f8fa21f52017cc7d18d62f241048c81005a31e43dc8f67105e2fec0178bac8d5725bc12a820913661aac6334a17990200b46198bc518ea285c380919d01920fcc6ff8b8a8d5725cc3554a17805a1ee48ce80c906c60fc45fb90d51752113c11a95b71329250e4b789428fa321ec3e889cf9ef226524d7c63f1ded250e4a18255041232044d98ac6928709541048c6717be50e45e28361233a3e1a376c11523bd1206640894706c21f4c7e78bb684ab0824016845b04aa1204a2383c507d639cc95c8205040e57948bb805329124b54afb8e630f4a1e9c6ba854d0b1d120612a802d007a25bc104897312e242245078a171366120212ac02d12de116c104970904aa0f141f582290dda26cc61b8c7918d6309443e8ff08ddb5c246198c6718ea612461044bb8c42522212ac96f041225cc12a8c7917f612065f18d7b139d09564d99746841300b439c82551a0e082436286ed044a33146ea4209805a0954683820912e225bc240901d2e2612ec4d98f6f188e31cc8018e15184912060168255089661fc683897112de1ce44b98791095e12044d98add1ede2fec0958c47179230945c78bad3196254c7be87c50f8e36b47cb93a505ee0344069867713ae13d44f6861b15c10bde02484a1029207d408482f6890331f463a8bf718862f145c58c210ec219144a983631efa1f143e391df234604344718481133d0956104802d12de1ce44b98255244a1b14796866f09ea0a1c42c874123ce2a3401f8f9b24b2297c4a147418d8a19bc37687410f561ed43bb82071ad65fba42cc6c5244a1ce401695f7078a03e400b97a4850f1b1479692250e7200b44b78509151a00fc14395ab273a21646e98d2326d23aac86f4943a1aa319c63a8bf7178a2e2c3dc836307c25f445d44859805a142454686c51e5a00fc143939d2b56489437690df077d095612a885112e225cc42c8f6f0256311c8548c6a90b326cc12a885112e225bc4b98c6718ea2fdc6218c11178909561048971005a1ce4afb83c510f608a418389af04aa12ec4d98f6f306631aa25dcc7d188630847868c6e84ab00b41f583c512ca2164310825484131ce401684bb0d8a19bc1048d070a421bb431dccc526d1082639c84bb0d8a19bc27a896f1672297c428873912e6492c362866f09ea48940688c67041231bc9688585a8ee15ce43d8f9284131ce4362866f005a082410387b527ae18ec2b985852a5d08265e28c670e7225cc92580050d8a19bc91280d112861dec94f8d23041226542139514928714243628e6512852ce639c84bb0d8a19bc27a802d12de57dc43d8017013a1fd452fc9b3261128563628739005a57dc00b866f167214942aa97a88feb43546338c75129e3caa25dc97112de25cc50a987f000a492c22584bb141e285c3fa86451366311a3fac00508f226cc56e8c4717922e3c4a9810f1efa1f143e3831b27de32844eb80d3212912ee63e8bdf17ee310cbc18b8a889700b422586d309761fd250ac97112e625bc50a8a5f142e492c5a988511366311c6358bc9182319145484b5397e22fd4c188bea94bf21449258c6718ea)) (q (ReplayFast.packedGroup 6 0x2dd45e780dd1d3502be61f8645085d00be58387d2803b1bf4016801d0d3e00bc05c896f12e602bc4b88c79190230dc31f86bd0d4a1ae45c78c47184a0f0c530812b097102e64b7802f003a1a7c05c8c370d7a2e3c35c8c2503e62eb43528c47005a0f0c5e48c6b18fa20bc63c41f3805a1c644b7857a817300bc39c896f003a1a7c9e0402f803a1a7c016802f015e02e4143826f02b70fcc4ad8f9a81fb3d9c5bb40b9803a1a7c01780af12de03f40f9815b11f602e20adc9b3022330cc35c8c2081fb007434f802f015e00b408880fd040e0ff40ad82b70f6a1ebc12a8601109a160a15bc02d2fc2263c6444255805a0ff41038111015e1ed43d78eb70c02331431a970b27ae1fbc15b92431a61056e01683fd040e1a7c0568d4b00a22c5a07ec02f003a1a7c13780af805a1ce4683866f1d6e148431d402f803a00bc07e8c81015e214207ec96f005e00b412a815b050e0d1410383f3213204a402b80fd151a610c866939c868b007412a826e850f00740f9c9b31395056e00e869f03e60c1c0ad908326f1056e183802d07e20a1c3d5873d02b649fc5464307805a496402d4287805a0fc4312862b0ae50956017801d0d3e00b439c897104aa0a1c10383f3311a32ec3da8601151a1b8c04f8ac2850f4354057802d0e721a7c1a29225050e19bc3a08e75119e13d428d84ef26d10486ac5812084ab007401780af0e721a7c0168255060e16149128f2d0e82479c92c803e8b0b007434f82550e720d122b9ca8d02b50d1634f90f1163d0c1e01682871ce653d212ac739005a081c2bd8df326d102be39c802d08b621641e283eb1c7e57dc7a9830702fe53d2017c02d005e32044a7885112de1ce47f78c652bee21ec057402f92de095401780b884ab007412a89b30d3e00b461993d90d7215ec38c8c2084df26cc9ec4255805e02e400e869f04de1ce433784f5244a00bc4678e75190a00b41a287411ba629cc9b4825509df21ec75597ef0a5a3c2a1a2c739005a57dc00b809c84df25bc137402f803a00b40178c81129e214422d83450e9e108a017c96f005e007413784ef0ae626cc34f8c6717be31d46198bc50f721ae41b08c210a9e33a44904573805a24141fc82072b5913be017826f003a1a7c39c866f09ea0d144d990d518ce31d45d48e0917890d1639c93b5142909be4b889b3003a00b45ef84ef18861ab4610803d12b100be4b7801d136600ba12ac02d0af632220f9c69f005a02b43559528805f00bc4e58c3327b21ae44f98c20805f319c63a87b9005e1a7c39c866f212613d406881f304aa2f7c5e283610b0a1f4a104c7b91a0a15cc3e941f38d3e00b427781f3040e4f5c539402f805a116c4b288af120900761048c81005e25bc4b98971003a09bc61b8c7917f631cc31f87bf0bea0d147b38bc88beb1efc6518be284df00bc4b7801d12e225cc104826f068a26cc6408c3318ea31bc5fb8bc50c7e38821d5c76123be47244cf43458222285a137c02f12de00744b889730412320443e863f0172044492589b30f9d046e5ee8e8b17b5044ea468bf4822300b422d8dd8817326cc5ef8c7518de39845d4401d805a00bc4b88973041232043c884af02362b7461b8bfb0c7e044c3468bc9003a407447d8721175a015c612909907562e3a047c1c5161a42ca00ec02d005e25cc08d868d02562f240898971041230dc31f8bfb12de31e463e8add190212bc5f188fb000a309441b922d0f8a1f1c4dc801d175a3e5c05c808f02f211f42738e5d0e16044465b40b9984a31f456e859f0c2e2c843a885f50ade01245c782070f95023e06188bd02f60b2c23d841e803b309461b8add0fe20a4442093b7003a277c57a8afd1462290c440808f166a030c1d1808b04dd023e047859f11a2185c437891d05920d1200ec5fb017200745c7468d822600b401789710412046c61b863f12e62fec4b78c7915ba32043c884af16722eb450b8be311f60da41e98c251c6a3ebc45d8abb180601ec0cc82051d6e55a45c785fb13b6287c34680d1038e1282346c02d2bee2ce450b845b2312371c3f0929b0aae1a34b8587b08bf70da431f817b020e1be2089c02d005e25c4104811b186e18fc4b98bfb12de31e463e8add1902311c2fd901d175a285c5e4812b319633bc4a589b91f2e1f1c0898869184a24546478c92922b20fc18682cb122a28e47d085130171044e3b187331c4e3c84089863c90d318fc4a587c71f2e26e46778add16aa21a41658c9396421d7c45e4b558c7e252c3e38f97137233bc56e802d0f2212bc51c80d702f64f8417b841f171e11bc8504a3995ea23cc4408c92917b27e457889d715321c2c2f945fb8236311c4b98bfb12de31e463e8209186e2b744b88c8117c617ec00288651791090e1fe824290cb0da431f8cef1c6a26e4c07886515ea2bf444088d301861d7c2cf886f05922c82061caf511022bf44eb8369193227e459a84311e6e0b2c20f88f30185219608a90968bf700b4017897302362fec5f18369188e25c41048c370c7e320459c8bad1176219441f803d171e043cb0585fb0d0d22ee01689710c7e22f412895f70e023fd2432c02d1576300c03d8eb72ad21b7208dc02d005e25c44b982091176046c80e88fb142e26cc02b909919021e442578ad518662fdc5e28c211b4e2ea45c5863f075703746ff80490e161c3c586909f0d75) (ReplayFast.packedGroup 6 0x4ec054416191623c147ce413b803a25b405c806f029e212c458802d1fc20d6478291d5096e46344418f9d02761ad20a7c02d109625bc45891d50eba107a05cc96d005a116c1fb8ccf04e225cc09b81db15360e4c4ca839104962aec8de8161008627ec524406f803a25b4016835910a201bc05c82b712de25cc4b88e75029e0a1c7b78c6115ba2f246358b8f18e604ac5fd83e1103a252c7d688ab1b5a19341808be307e20c54560890909b621ec54d81b51bb61f4a18ac02d084e29cc65885c1045e27aa180c81d1156160c5998887196d053e01683590bc21b241fe8307029e256c01686c9029e217c4b8897312da51e43c58a490d2a136c6b589931f4d053e01684d309b229cc4c98fa720c617740a7893921e633fa143c02d003a0adc4b9896f017201bc1ac8301050e00b41f889b52e962144016835918ae2ef462c8c5b1706577c1f0833d04b60aec1148cf1196221ec5884301803a0adc4b8897312de02e4037896d060202a443d874320ca13d44da8464860326d4002924b201a2e0c5eb8f7106010a1e143884f151a3c1c9cc42b7817200744b6802d056e1784183831518c231ac6128c37282e25c419ac63f1f310c1e2178592856f02e40378851003a25b401684af1306451c15b896f1cea02a443d8a9b03320c5463c8c6115ba2f246358c37171e31cc1f080dd103a2db418392d111560e0432a8f670e290c5618a8970815300b41ac884f1ace29cc0549875132a5dfc19a973a862b25bc05c831500de39d405c863f12e626d45de95df0eb50c1e1b38860856f01bc428801d12da00b41838bc918d6309461b9639171e31ccba5951b1cb20f8406e87b70c861c0415b430792e202e41838315936a30aa183c8630c7e451c30089b518323354b9840b980de00b400e8011062a02e439c86c5244a37ac3378345060e35fcbde4345af5238ec6b54315805a081c2f083fd0d9a4cd4873936881730074016801100de21444b6896f017239d45e48c6b186e58e45c7974b062a546c1f080dd0e52190c15bc86127c2265205cc97101720c1c01683f100de0074008896f2e9639d402a885106b20d145db8ebb185a30c461782b717d20d8c4ea833d0a5a096c34a82b92fc608a469587d119e10d16016835907e2078400893790a9e49641a2803f097e18a480882e11ae61ec21a2c02d12e60044ba583ff09020d14887836306e20dbc5df8aa5176a2f0457f8887111218fc4ea853115ea29c43878ee8890318fc01683f100225d2c73a885100be12046318c65177e0cf47b3825b25c62fc2240c63f005a00441ac86ab0902080c31f802d308a3d9c46b82cf2a022fca2a7c63f1cea21444a54481976a2f04679833d0452096c15d4345868a2f0a05cc06f003a00b4008896f2e9639d49bc885112e2017c313863f0a9e252c43d96d3090202e2313c005132e3aec618946117a230bc5be8be924963ebc1d1876510ed153e428802d0c7e252cb69924b2a021c04571865d0a0a3eaa20fc02d06b20ffcc3a8fe1066a18bc53994f726d10c565e48c372c723c645c741e183fe125426c406f805a00741ac896d108a0c540f08e7f215e1864042803f1196070c0378f0903d25e02037c845005a5d0c0028973249625c4315885106b20c0456e8bc918d631e45c78bfb0f7236b4525887b2626597cb2485dd132a109c0374301800a492c42885890972153c4318019136a2b145f78301170611fc4a588ab1b5a1d944cf8a4b0dd6221c5ad841e8a9f1ee425c41e1862a0074422802d06b207844f9854f1ace29cc35a918d12765bfc313803e8d6b1cd47f186e083c30c544b681e12b1a30aa0f0c315005a00741ac88450d1a18ac4b688510d6a17848258c4b150240f4925918d03c21bf45e48c6b18f234a45f146fd8b1218fc35bcf7509711ad6a0b802d06b22114346862b12e21ad462b8b852cda2efa35ac63f0d6a1adc5de870317691ade3c68bd72cda2dd218ac01d108a00b400886b70e721b1418a93130c5e4da235bc01d0dfa00b41ac884500221a34002862b12da214435b8c3715722edc75d8c2d18622df4a308c1317a20d845f487b9106222ac6d68f711f164834081825b189e08a46958b090faa267c43d87d10ea24c4c3d186968d6f007401680110dfa0d64422868d000a25b435b8c6b17b22e145df897317e211fc00e802d00220f1e42283c719f11ade00e86fd005a0d6442280110d1a18ac14886b712e11bf601685e107fa282235bd3790d6d18d624684d6878f0f1c12d86348df318fc6ff870f0e160f1caa882ef20911ade31f86b50d6e0de45da979f179d0de631f8851106214141bc8e351b9e28bc32e878d0e1e32aa35bcbdd0f1a2f0a35ac8510f721aae60f85051e451a361f890ad00aa361a31dc84519f2096c3ed86358452313a315c02d11de2284540462597a22e045ba401d92da0072300cc57185a1adc5c245f58da2165a2c2c6b5126d160e3db836112963ebc59992d915661934b338afd15f22cd437a82fb083210cc479457b87f2080407981728ae7388463c451b8a320622063c64901a6442420480c689df2a3476444b9936a316a1afc35f1ed6397a22aca8d214d10be0948cc3113645bc3d0434587c22e2215bcb7d07c22eda143c02d07e21b1c5958b6b08aa634a137c22f1c2109567358b8883e72f5c5c19187187502e65e88bd9175e))) (q (q (ReplayFast.packedGroup 6 0x3a2c62c8e3709ea02e631f8e351f5e198c32e8f97193902a600e80a9005a0fac4b6812b1902511c06883c508b625c405c8151029e22c412889950e022c9c7b185e31c6e056c4da8c471b7230da0adcc3b18b231847868c18829f007401680a912e20fac09580b912e625b4a2380d112de116c008814f02b6149c0b089b518d631e461b9849184906d601683eb078a116c00895ab09a60d5c053416198ae316c61598491831056e01683eb0022210c34598830c4240120a7c9af1902053c4da8c47149a30da0a7ce7518ae2b1461d8bef18b631646968c6081730074054802d07d604ac1e2845b002202e44588995193e0d7c7488fb4825700b422d874f1ea6281205cc02d003a02a44b783eb12da0f14a23845b002204ac73a835f0172014c478813125aa46f4af2824502c601ec76d8581132a21ecacc892f136a31ac5d68c37263230941408590825700b41f583c500220b34acc84ba817300b40548971185618fc62b896f18b61ee400883eb12e62fbc5628c8112da0f14a23845b06be403447892d52bca066476d9851216d02a600e806f015202e46ca801d00de02a405c896f005a25cc4b88953029e25b425b89b5188e31e40958f9118e5053e008903312a6007403780a9017222c44b9814f1a6638dc114896d09ea26d46238bfb169a30da0a7c0b912de25cc4b8896d026d02e64b7802d116225cc4b88011174230ec5f78bbd2bbe316c1ef864512a63a2c62c84b71a6638dc615822909ea2d32054c96d017235bc05c801d12da00b403788b112e625bc4b8801112a640cc05484b71b7626d456e8c79175a2fec0958c73184a63447458f9727b61ea4221813b1b5a2e3c364815a8277192c3268afd15f223cc37a82fa815325b44b7897312e202a409b40b981722ef209bc953136a31e40958d1f186d02e64b7802d003a01bc4b995df17de25b4630801117422b144a9897118b602e425b900d18b236ec60c81018f7e20a4745864d0c9641dc3fc93db0f522bf45208b051ed902e64b995df12a625c4615863f223202a601680111f6a34cc24a81311d5a094c7798e9100f23d24370406f92e625b437d897112de0074037896d10a22464008802d095e40cc0548c6b15ba318463c8bad1e962fec09587b90b0a08d461b8e110faa00a436386c9110e30945c78b0d1e9a10acb1e40a9802240cc4b789b518ae2e8462d95df106608d43dc80a90cb230aa054cc5712de316c0088ba11066577c5f7903300de00744288919005a12bc3dc8235158a38443ea80291cda1b1c3648887086630645c1808193e20124521908a80df25cc4b8896f12da01bc4da8c6b188e31e4095983080df315c62d8c3b2bbe60c2008c01d002201bc4b6814e80df01bc016801d002222c44258fe11d0225bc1ac8f0523aa25c40b082571ace06d453985bb12da26540548a250e8e04048c6981d03661cd4067406f805a007400888b110963f841ac8f0507e22a342698d8514e5004600e806f010202e409d8011026e3a4a008c02d00225aac02a8344826f04ec040897112de25b442881368277007401680b9002202041f8828712da25bc6398e7529fe31ac612881d12e204ec13b841f186d04ee0378c470c8a00741438c7318f20adc0958e8a8173020400e806f0172095c09d8e9284af25b412b413b92da04ea0dac02d0bc2164a09dc0b910a202044b8896f026f19144488c6a81730204037896d188e020400e802d06b20fc44b68c6b050e31cc40e897129fe25bc73a813b08b6058c05c8ccf026e30dc5468a9b083e3c144278c248277007415b8fe8810325cc09d801d036a00b40088997010201541a2800510a201bc4b7924b060e2af461e8bd318822fac7f68bb9182a2dfc23f8831129622ac6d6920d1f163dc412d80c512e23ebc4d78765062a59e441583ff235a30fa1a2c02d08b609c4667813706ee07fc54d944314d90c1e4b887610c8a25bc00e802d036a0044037899702760204a7a88512496252c7aa87b92d090206040802c836b25cc03781b5003a265c09d825710a225c42c4924b12de191435b4257805a116c1fb8271199e04dc4b981db153629240168359109e359c2c98a73158104ee016801d00de0fc412b82b712de0a1c73a813b00225d2c4b8885d068a318c5f98c1d060e107e20f802c868b095c4b7801d050e01bc016813b002225c442e89af2e9639d415b8c8107e20d1461e8beb182a3d9c5dc841f88b63baa1a2c25712de0074143806f005a04ec008897110ba26bc73a82b7190228cc60f8be718362ad4696430790ba1f7c1b1854e82770074143813b136a3162143d36b005904ee0378151003a25c409d8287136a27da09dc7f112de007415b802d07e2265c1ac806f0276116c0b1858b15364964c3a413b8fe204ea15bc02d07e2113c2458a46850f213c4da8c1884af00b41f8801d06b201bc4b7897312e24dac73a82b700221ce40df8deb04ee21443ef8257050d09de016845b08c1095e13b974b1cea265c3ef82570576096c688962f1efe568215bc02d003a25bc9b58e7512e20fc44b9806f0172214409d8bc1050f409c61f413b827606d64da8c3a827739d43228851097204ec5df8f6717e104ee32289b5158a34b45f74081840e020480740b9805a0d6422d874f013a22dc560406f805a00741ac896d017201bc458884b12de3f840a78161060e) (ReplayFast.packedGroup 6 0x238c4708ee11c4e14b40868f410a5e2ed2013c01d12de009a0aec3631cda1504219889301c628045968f6681e318a45464027804e25c2054c81925b6149c8c686311fb102063dc98451ae23d9a037ca5f0fb1009e0088027010201bcb5b4081804e25b4635406f804e339c428806f1eae0d8478f95c480df004467390332b8a3d5c4198ce7126e1af468689730101009e008802700de2e8c5d38b911a522e6a037c02707360014428806f177e3194b698c2d0152353a05cc48d007e07fc26a40a9959200647308c630152057460d86b9245a1f1c3e2847f017226e47cb85010eca48347c589ed14e2098c07889d682bb1b5c12a40a9959200b400c8791095e00045c2406f92e60064428802700de0e6c002924b015230c45e18bf50c7e057434f945504aa5e1a0aec2350c7e20ccc228f6704063e5c2bb838281530e6c9258019005a01bc1038005002202a478f8be91cc2057461742599296029611a87b90052512473683830a0610cc2cc80a484ab00b410380390c62210c80a8abb07fe40b20aec235301626bc366934d07063e2c02b86a680df05744b9806e82bb30c412a8bc280df0e6c925801100a6246400c87910f723c7c5be8e611efa01bc6178c270c62210c40940a9976e55cc5d8402790a20064008802d004e081c0548ba3174e2e4c5c88b9b0f720fcc99a803900ae149c84c922d0a660d9c4309500815300640168027040e214400880a915922efc6328bd9185a0fcc31f93350072015c60d90990d7230f45638d4e815325cc4198019005a009c1038851002202a46188bc317ba2fd4819823507e60d8c99a803900ae307c84c8505245a3fb45a6887b08e902a64198019005a009c1038851002202041e0800520664f4c99a8bb7176202a401c863f176a14147fe8b030a0a00b400c8039040e0dbc1b88e91007e18a43d886070f7200b40148dcf0fb22ecc03b936909ba4902040c019005a081c040869f015205745e883f327a64cd401c87af00b602b20aecf1f0d721a94925836317ce5784082c3f3010d02a60168207175e2edc1f986b9266a00e45da40818f7220cc0168207010208d449b94490faa2f445f483f306c64cd43e840818f7220cc016820700222ebc5db8bb107e618fc6e79335301600e41b88057176a42642828fc1177219740ae870f00ed009e008802717462e9c5c88b9b0f7218fc3ad89732db1009e008812112e6009c6328c3117862fd45c4823506c6380a013c97310a2009c5be8b73170a3f345bb4027803225cc008812110a21e4401684af004e2b245df8c2d17e200061b180dd0d7a18fc6ff870f0e163ebc3318f970a822c341188a1b212e000408281f50d75009e008812100a6246442880190f2220cc03780270d3e54a435e8815176e558c61787b9289213d421e97d6804f00642b187b91066214401680110052009c0408bb7176218fc6e7980b317e0dc45d98b810e021c3c6f589ed14e22d5c479825913ae1374275852d026e2ebc0548bb8826f1ee43b093a516523362054c631005a1b2ca64869900b603fc7a294e2810320cc01487b9046a24dca2487d517d2221c1b18dad1f5e293c4f6406f9066004409093790052009c0378bb7176a18fc6e78505009246fc2e2866280df20cc01487b9005a12bc11a893700de51246098dad0a060202037c83300521ee401684af130624dc11a944918261f54b1e8f4d0a0613e41878347155615d451f401992de01bc00c987f015225c2095c47f00521d9412b40a9803200b4037845b06e602a400884af003a25b44b9812b0e9e0f0409b8c6b29fe31845f18bad1e963dbc5fd8b8f30d600a41438276852f28f48454287803200b44b68645188e01bc22d874f171e25cc5fd80111e962eb40548be318c22b74635812b0782246425787510eaa095c02493a71cfe1b1c6db8dd684ef1b04014986b0c8a311c325864d0f722b7448c8651029e31cc73f8c250092058412b859f04bf1854570856f0a0617dc43942578c9619341b4825307460e94131825f021619aa129c47d08f62cd45a095bd15f9058638487050f26370a0a7c36904ce02d466493db1446237459a8b4115fa08b414d4137936a315c5628ba117ae316c5f78b8306d211fcc358765241a3dc4131825f0cd500664b6802d003a01bc22d801911622654054813712e625bc4b88c810022053c6308be3186e31e45fd863f06d23a2c6398d33107a357471b82491af24a6c76e852d1172416c623414f803202a403789b5005a007422d88b1132a1c0409b896f12e232040088c2b029e18fc14b4019815225cc4b78971003231ac5f18c37182231e200cc0190f3a26d46158c5b2ae62fba09bd147007a505a037c0a9002200b400e806f12de04dc4b684b70396254c0b041cb88e62f220b0c01101520074037896f005a22c44b9813712da12dc0a78dbb249625c40028d6f136a2b745f18bad1ede63445fd8c73184a056e745864d0c96110c57e87a9166a33220a7cba117ae316c0ad8c60826f007403788b112e625c44b780a90022053c8a38c83282e0ad43bf81cb12da29841c281371742056e7308c58829f053c6ca896d02b6053c640801d00de25bc45889730152492c4b88011026e38dc27a8be3175a30dc63c80b917f5056e4da814f99020074037896f116225cc054924b12e200445d08bd7177a30ac62d8bef0c7e)) (q (ReplayFast.packedGroup 6 0x2e6c6c98b708213009c458802d003225cc4b697e115764cd41ab81ff0f4e134ca2184ac815300b400c802712e601bc925800511622094640897112de25b43e48791002212bc4ca9369084e00ec05381cb015230c48008380815332040da863f1d162e1c5668000814f0064016802711624da43178995107a53a449e805b099a0eba037c011004e006401688b1104a015c640897112e625bc037820707e6426474893d3266a26bc056803f075e5ce47c18751077220f408180a72abe3b9471383630eb101be0138019005a22c44128c8112e225cc008812126f201bc5d88be9172a2ddc5f3863f01ba37fc380870f0e162654331842709ee0df4884823080df009c4588011024232044b8806f17222e6c5b8863f01ba3414213982f132901be0138019005a22c4412937912de01bc38097e115760b941ab868f103220f40548c3120022b8a054d37900220484640802512e225bc4b680a9129218fc61b8c13185e58ac08040a9a6f200440908c81004a25c44b780a919ce2ed43b98bc081530d8c6408f671d16086460e40a792e21f7c673406f804e006401688b1104a4de40088c8112e225bc4b6899526d2109c317803b03220ebc26581ff1ae613347da83b7097e24f412d83331ed6232c40c87ef09ea01bc3fd8d4728523e24791406f978230bca658b86807718bc36e8d9d21ce07fc26695590dc5009e00c802712e200b44b78011003a25cc4b696ab00de320401d8c65185a31ac5f88b8501522f640df80a681532e8c1f4863f15920da423f8e350bf63ebc4eb8765241a3dc413189f8814f00b4afb83ff1bd65aac00883c507d60424a4480a7151d01be016845b00221ce4b3c8deb153622dc07c8a0b19f60e5a01dc94f005a0064013896f003a25ccb558971002202a40378f5100762e9c5cd8b95172604ae3dc927880df00b40df810907fe57da01dc0110032009c00e80a9050e253c016896f12e65aac4b8806f17ea2fa45568b770f7218fc35e8b5300520fac5e58e3523822e045d9803a80df004400c8027003a02a4143894f005a25bcb55896d123225c4257806f0e022aec0df82e50412066c31f8ab9186230dc5be8bd1036a04ac48f9030841324141048c310d7a2e22104c1b50d7a2e3c5ba8e61170d06d661b8bd11cc230ba0cdc94f317e00940cd8c3117122f742fd8b80833700944a7980b30d60dc4312406f80220064013801d01520a1c4a7802d2d5625b448c897112de12bcafb887b07fe2a6c1028109033601bc4a2863f0faa2ae46188c3716fa2f4409582952419066e34f912926f101be00c8027003a02a401683ff02122a6c0cc887b00220a1c4a7896f2d5625c4c5f806f2f0e602c4a5891f18622e245ee87bb183e080c2fd80771fe10426016845b036a06bc249805b05c102a64a780270032007401696ab12e625c44b7845b002226bc054810907823d441f48391037e2e246868b77153a2dfcafb87b91a5a5224acc8621170d02a600c802712e226bc016801d129e25bc4b9896d00222eb45d38aa117362e545ce87b919462e4c0da83eb1a5a12545468ba50152620c20f8b9882130064013802d003a5aaca94896d12e625c44b781090e0206fc5079529004a26bc4a7819b301631e462087611ea9066e4d7836920462f445f18bdd0ec2066a0dfc73f005a5aac00881b5288e0fac0d78a8d2bca45dcb1d901111f24602084c019004e00b400e96ab2a5220cc4b889af129e25bc4b995f71536081488a875102122fd45f4946d0f720fac5a94109803a0064013802d2d5657dc54d8205222a1d440cc887b2a5220cc4b889af129e25bcc5f806f2f0e602c6208f55036a0facacc890080df00b44a3836906e21f543e9822904662d5c1e28bd0804f00b400c80270e7225bc008801d12da06fc0378ba318ca31ac5c2820902121b1413b866f17b213d47308c631cfe306cbd486c31a31082601687390022149c05486d129f504260088027005a006400e81bf024221440378bbf0e7225cc5f8836312de25c461e864508465e1c4b68c6b0ec22e146328ba315923ebc7b38f971b5a1f1c7708e270a5a042447989d70dde27b42e085cb0b9e4da457083ff1e82306a037c011004e00b400c801d037e04844b7873912e6214412a806f227e1b1413b80d10cde492c27a8c5d174e2e54104828790324b6cc0b852680df0954008802712e225bc4b9885100de2e745d396d9215101be008802d003200740df81210e7220cc11a8287128a25240374287802200b400c801d037e04844b68973050e1eb47b74277805a1ce43628277153626441028d7f0f6a016c4978874850f08d441980190e7225cc4b7828717ea1ee469587d509ea21ec33b899501a2109c6f74287846a25c40168019037e24644b78739095e0d8c1438a9b040a366ca7a980b1712307c7a6963d1f2e0c3c62093a523462d02143c2350e72273a12ac011004e00b400c801d037e04844b8896d123225bc4b98851095e2f245528b9120362f0c5d88b73106609545d7924b03963df45dc8e7f176a0124095980a84ab00b400c801d037e2dcc4b98bb112de2f0c4b68bc912e20a1c5dc864504a90a1e0088b911066007439c86c50cde13d470282778e7200b4362866f227e37ac0df899526d2117c6e989fd2f7a5fbc2658d730eee4dfc6b54255954a1ac43b08d2d30162f0466c836f1196) (q (ReplayFast.packedGroup 6 0x31a461193c7308a0132031c8ef108a5bdc72a8cb4809b00445d594e523f23f4c6798ff923c635f42e982f314f9008e01193fd009a008c00e8121023e26ac6d49893188e58e45d68f1d046a261c4c4895c809b0044011801d023e009ca0e8063009a4ff2031c9ab1b51013600886311086158c4778f3b135624cc01c957f12f62b746238bad10f62adc380875122f6458c0cc80d70f76001c506402380220074090811f004e04f4a0e8c7f188a31a46d2825517c20d840118c23278e20c478e905f1296198c3dd80df01ae018c53e82371afa0bcc3eb40238022047c00e812118fe09545f08c6911de009c09e941d0ac6210c318804d2fb6008c607843b12f50136008836118d22b64a0e8fbf175653944a58e4f165a279402682a3067224ea12ac01118d22b6442d8919283a46447df8bab29ca095461191f919e63fc406f8de111860bcc5a4425591de25ecc4d8f40823f0044013811f0d72095413bd34d184626ac6124255802206d635295851356311a08fc01d0242009c08f81b527fa009c00e8121023e06d436681bf0522211485689f3291650b410489ab18f230943dc8378836b00443668c772e3a06d442290ad29162f84a16878d04131dbc34b41b5802231a456c941d1f7e2eac040893712fe2fe2090c1b507b5047e09093fd00220484046801d004e507408f81cb108a082479d89ab06b20ff4c278c792c722f8c5a3846f091a1ee431d8bfa841326ac17141cb80220234a0e85272dbe5b8423a411f8022009c0df80210a9a047c79d41bf935600b2090c011003a009c6228c772e3a3694008812118aa06d60028073206504860088c690f2250740cd8023278e308c41883cc804700440118be107ea04820cdc01118d22b64a0e8fbf1756539449b91633016221c4448365193634ac33c865b035637ba090ce73057d009e008802712f223fc0908191986a001c5f441218de618fc4bc897511fe03240908b9f000a492c0c88b85171234a45ba41918c7e06545f8919d17e9048631f80c9011a03fc5c28b8922d62dc207fc70d22e10326008971d25922fe2013c011004e3c52054cebb17d100ee4be8bf0804f009c01d8fc926f2007405480c901ba0642054c0111f922e3406e81ef12f500ee008943f003a00ec0548026819326ac5c740a9802202a463c8be30f720d843ad863f0ede32bcb1c8f30815326ac008879115b22f8463b971d171a0d8406e875b0c7e1dbc6578c231062373c4558feb1a5e554203ac76f195d00ee008802719be4de40648f1519be00ec8c8897d002201d45f8800718d101d60548007172a2ddc03a8be681530044b508b8c8077004466f80a9007626ac008941d15b231dc5c68c2307c20374418808117f207bc4bf40c98022009c66f93790cf61fc43c88919178e2efc5db8b73176a20c428295d9024246444778b9101922b84900852d0bda299440b904f1b322954863854309ba03fa090c011177e2f1c046901b13d1046e2268634804f009ca94811b024230dc5be8c2717a2043c8ef897a82430044a1f801d004e046c0908b8f1b522eb47358be282430074013811b11de26ac0904191a36225ea090c0112a5231145f08b8d1b4a043c09096e91cb904860088b8d01ba0d840088df12e622eacbed8c228237007408d89ab18d631e46bd97a117c5046e0088be12e3a3694bcf4027804e029a089c71d16ad02a6171802c814f004479d407386b20fc40f08d40804f0044013919100e64644090805311de210c31898831e8243ec9109255127624cc546854904b60a144818339156e14a40c0804103fe165c0f583b90f2e13240e080d112fa00740548113185a029c5cd4113a22626ac5fd40a9802231a45d580a7906608d414d40278022009c02a806f00e75a8c4d596d080df0d644228d88804f0044a0e8e73003a00b40138c2d173630c459d8c35110a458a016c01118fe31ac5d6945d18f1009e0088e73283a009c63b8c65174e40040469163128e37c2013c0111ce65074013802d007726ac634402d80221ee48b189ab1755009e0088631108654a4a0e887b011a394ca74893d18d23efc5d5803f06ae24dc3ba81ff1f46445200ecbc900332fb4008c01d005a004422d8019004e22c441295f715760d5c128843514dd00460168019004e00ec008829d0039004600c80270076112c39c80111d5100ee00e8027003200b44588825190225c44b9896f002201bc925803b17d218fc0898d5d0152066c053403b807600b400c802712e601bc92588b1104a25c44b7896d002206440cd81cb00e62e9c5cd8ba50f7e48b2039c011004e00b400c88b1104a066c4b7896d00e651540da86b9184a2f3c7308c1c80e70044013802d003222c4412819b12e625b410397e115760d5c26b947908de32044b8896f00e61b3466d94430f321a5c0818e5d17a218fc08d419b9aba35e471b4191803200b401d8207004e25cc037924b11622094640897112de25b40088cb326d2439c34f86cd135e02a40e5811b00e604265d3920f174901ce0168971190226bc4b7811b12da04245688c79188231b40398310821326bc6408e8b036a30fc6398acd079102a641e8968807700b400c802712e601bc92588b1104a32044b8896f12da00442008109132a4da401d80a701522fa431f81128153009c458806f002210040848995084e001464080a91722) (ReplayFast.packedGroup 6 0x68e008829b052a31143228724833b00445f0836106b221143c89185127a232c8c688ad17f23564008894b133e3e2c3a881030cfe31144028696808f004463f8bc71e76512ca138023283a53947df80470fa90366421863104aa096494b8309060624ec8c681ff1005011e0088bab10f6221c44482591846015c019c01115b212bc48c87910ca2068c023803317c2067439280d904ee1b0c5c6434598d2019e0038066858b00443c886f3283a5c7463b87d5115608a41178031129219143258b25188a20143bc8cfd062a1a54611880713da406400885550de62cc42198dad083a2e341628a9527e6517a018c01100610c563bc8e64860f09d427492d32ea90bee4ba897917e90bce622864500610b8647b8a80825b00443c888f7188a20141a5850919fa04b4b6e42cf80b61a52166c761230d0afe0038bf6856f556c5fe42a78d8a0a9a15ac01117c23b5c7a383a28553004456c84af06c215d45f08a3f1e522e340248f4d05da422a019c033034e3cba06cc0110e4a09dc06c8b8d1bde0124c5c42a7908a0b644778fc72dee39549a0805b24c61a5a14dc8450da218c47ed8cf70536223a14ec007244d06aeadd805a8347004456c81ab0539067600880d906fa0e0c0ce81a312921bc4250876121b1036600880d101b22e3436990e484b3210c12a8631205a4a5a023c01118f619445a489f113da1ee452187d9211613d402382a71846478c024857504b22aaa153c8430c6217d20d5c1a903560df214ec9e10e450a6e691926323190a566cd8f9f2fb50a1e102811a84ef0fcc10386d327a63da47e2803e84ab210c368803929f6014c8c68e8d1d6208d61a8803e802b00540f541cb8c62210c49941a58c7e0aa2011c1a5004630cc00889bd1869069601181a518ce00444de8c68836b0f04002917d206506960088023034a25d44bc86f30c7e23fca0e96111522583a0d2c0110046512a0cdc97b0119025673980950d250416037805504fe350424a916c810b23dc042404d9d7a1082011c0110046013461589bf186901360088023009a5cfa064c011284d01360088023117e507408286f312ea25e431f819b009a03220cdc01106c6586a082c0110046509a07ec20727a617f206fc3592fb60fc40f082bb04f6294c8c740a9930a02561ac83fd012901ae22080df2325008e0118bb7002230d400380a880970044789402780d629c45358af50c3e13e429885668047004402580270de650744ba802301fa18fcbc340fd91fe0d8c033c97917e1012e011802700960044379897511fe019c31f974b0e1a37fc07e89c1011a39d40828aff17fa081ca0e978703960d841ac83fd1b2e2f3a082d11d183903f65bd8f11170d019e008974b1cea1bcc31f941d18464f1c35c83cc80970044011802700964b6c40e87952675012e008802712ea012c04686f30e1a18c40118e750c7e23fca0e8dff00ce1a7c082877912f253243d98fb9155e03f4b35957f03fa54e40c8cc17288600fa082c0110d3e25d431886f32a522704bca96a730c23ee4557406791fe1bcc38689c100ce26e45b6406792ea23fc3798c6d18121e5449b8ba4809700440138975004639d4379863f11fe5074018cf672031009e008943f00220074011941d004e5d2c01881210f6e26ac61296390d720f34ad789e919e6190444c8987045e29f40a0403180225d2c3c88919283a2b6461193c718e21edc35c8dd1046a08bc11b83cd1292329458a806713ca299459e91bf0356244402540278022008c00e80270062066c4d58c730f6e3cecabf81050ede06445f1419b802231c43db8f3b2afe04143b78be1032318fca914031803a009c0d28023006206440cd41a587b640ccabf80210cbe382cc27419b802250744d58add18e6311c6bd87b70d4a001cc22894b17f60d8479d8be30072122c380984f193641045d640318022009c00e80310782315481984a3007201b44c240318022008c63887b7103a31146d2958518fe009c00e941d308a252c1b095c317c200c40cd81c30ed623d479d8de9040e00e41f997db0206334438082a683370d840cd82910c1e00820cdc0110f6e2b645d594e5312a2c8a018c0110f22195c63b852d0042066a013c563003a008c3c880270061064640e8121935631ca040cecb13d9009e00886cb0c62009c63f8b8f07c21af406e91b10ede08243d9810303da051a013c9ab00221b2c5c683e10d7a3cec040811f0e02009c6ff411f8d9618c4a6487b520e2016a040c01118e21edc40e8ad9283a195c63b852d01020b3c4904031802254a408f8c7f18e62e3c6bd881d0f6e0f8406e8dff0eb61c741b3898912aa00c41be411f93560044a948ad9171a36946388c4507c2037440e87b70eb645ec1b283672a3a570c90284ff164615d457e8a1d13ce26dc02781a50299018e1ac83f103c20aec47a827b140624e2013c63f12f5008e008802311fe25e40c88027004623fc4bc89750de618fc06488ff12f2018c0038bf080c7004447f86f30c7e00ec4bc8975283a072c5cf924b009b001c9ac894a807723dc4ba88430dae18c413a893b12664a3c1818aaf0f55008e0088f150022009c01186b904ee00440da8023803a048408f802700464d340318527009a001c01d801d0242009c011934d023e018c293804d135658e46128bad046a3f4c6798ff9131635f2026c011283a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f8c84083f10a6e078461288f52fb505be4d5800a82bb002c016812082371b1455b873b040a11340d587ae812709bc5924013805a008c00986c501261c94071c76f018232ec87583890f55024e0088023002600b400589ab18e631e45e4808d1cea00cca0e86c5103a2b7448c8791000e33c44558bfb045208bc04a8b8f01523094bed80df11962f8c66e83610b36024a054c81d19e208bc55988ab21361b0c049836706ea009c389898c81273a2c76589ea80e318c4bed8e130315004e008802d001626ac6398c791792023473a80330046507462380130022008c3928c4718e6207463c8bc9011a39d43c8941d000e4b446788bfb09ea08a41178071184a271c29b86ad041a1ea446f87dd04b6024c04ad00f1ff64ba2049cc4706b22e3c15d810d07e21a24b7181d30ed901c600880230da218c4bed89850152062c338860d22760ed42b04013903a0a443228ab312963f2c1b0836517c6122cc278b8f0d624e94840852d0a6e309436880e2801700440198c7f28963cec0098011004600b404a897b18e21edc40e800b11ce0c7405a852d04d605745f0400b8022008c04a8067184600b4638881d0f6e239442d89b3178e5074049881d052202d412d80710015024e0088023012a019c611802d18e220743db88e50d8a216c4d98bc705225074465899b02de1f7412d800b01262f841b08f711cba2e34081900f1d9e4c52049c0110046019c1ac941d07e2202c0ae82bb012608a45498e4d19e1002e4fc811b093a002c7d6836104d905be008852d0fee05749fb8be082bb1b1434a805b20e24f5208dc0110f6e207456c89e313f229ec2ba894b25b22c941178cf1113a1f6204ac011188a025408d8ee312f5046e00886b10d5a2e340548c228027004463b802d18fe4d8c79d944b18e220745e380330046507432b852d012a030400986c5061a0b3a009c81d0025038e3188985031621ec62840c18d8a2482009c0110cf602d412d807100262acc3d4887b130a308a038c0110ece267c23784871b022f82009c01111561edc56c89e313f22bc452d80c1184614c42ba894b164a004c03891c3110e069c54c40c18ac626145088e04812b0044296802d18e21edc40e8023283a55f43688631130a29440c54067823e4bc44c240338066019c04a89ab0539029647a8933126a18a411a4095991600ca040c75121d5019e01981bf191500ce008802d283a2f1ca728c7f0066004463889b3190e004442d8bab00222b646fb90351f2e39b42e88433169100ce0088c7f136626dc79d94e5005a2f1c01180110066019c5fc8c77175631c456c92db0ca237dc4438aab002231dc6388df7110e507481a8ad90cae137c154816e80cf004463b8c7f26c62eac63892db188a004456c86511bee221c55587b70b0e3acc0b74033802231dc6388bab15b250741b187b71ece37dc81a853f1cda15042718887086603044f68fbb13ad00b6008802d18d22efc4d5806718d500b6008802d0b660044016802312ea512c79d88ef006646444228359150236a449d8ab7114a26ac1538629040a046c6ac834d28e100ce0168975006626ac5e4800712ea26ac9134033802200b44ba8023178e53940088fbf1756512c79d8c7f008e308c02b8081190e0044a0e8011080e1b14257891915b219448f18f97006625143de8095171a081c7008be11ab2057204ac0492f622a1484540818022308c257885b0ca2507462291e3010202544a38d7d0a8225ec00881a70d5a25148d187bd15b21d848ef902f165a280452280e3088a3d3419d810c812b1ab48b1944900660bb44bd82a30aca3b8a040c01118463114257891915b21fc4a0e83631f2e150406880810e4a00cc4a28095171a1b4c1038ffb19764394338816b0eea5ee429240958d5a468cb1e8f4d240a0c3c5a04033a2c651242e8803281031ab43b086451efa40bc8d18b07160a29fc4cf8ff711d100b60088023005a1bcc47f808127e2535c47b89792c360294042936b012a4234b0f962102a2001c062c0110c8a317c7158b8c814b0044040802d12f2586c47f80a5137e2c4c5d040a5802200b447f808127e2535c4bc961b06c612bc47b89190de6008c328941d15b25c7463b8bab29ca3efc06290131846458cc058887111202945868049052d031600898312c41020601688ff010227044de80c5025a25e415f412d973e03ec06cc84511ee13a41ac893b215e280a062c081005a23fc4bc800705f651745ca4081802200b447f802315b25c7404080c518f65104b8382c4818b00443798023283a25e4bbc8845173e04b49258f7c8103004463b971d005a23fc011941d175602044178c7a810300445d5897917f20d8c04083d7181d020600888f70de63df462285092bba0d2a023c6d101b100b60088023284e512c79d804713562f240168359010220c461286d110590206008802d05c62f8c1b08c79283a06740088c2505c62f8c1b0884518f21ee456e941d129622aca0a91e121361d14114822f189e096c1d18b4f08de0314c2789d701022e3a0cec7b905360a546238f7d0e49011e0088f3b2896509c0118c7f2e3a31dc023936b17c20674418896718460a6c14a8095188a1c941d98b8c833b0044a258f3b26d631fc5e39427004650740ce887b00222f1c5f08361108a252c3ea82290346313c12d827d056a2d3c362805b207d) (ReplayFast.packedGroup 6 0x634a16820885b31dbc3928cbb0d8a44fc16c82090f5e544c1028e5a828b20f4278889f2cfe05120ddc48b040e0fcc9cd93d302d2135414581bb16cd0c5ea8488c0802725fc00982af862e0672009c0130192120c29280ad0f220a6c4d5826b045e069c0df818b02de0f7c0318433104e3d9c3518fe50f821f0c57d899d055e10c433c8a7d08550abe7f2836304d639b415782e7082d149624180130192029c005829b135608bc0d383df00c6138c275ce2104b1138e4248631113e02947ac81ff0eea0d5c7d187b08907029c00c800b0192137c4bd8013053626ac13581a7037e062c031833b04b21efc41383631ece190432187fb11ca096c15e805701c60bcc51490990906074c4cf81c90d750af626f876f10960d6415e82070d9a0ff43d797291f450af602a81d3057a08a470144df8ede532426f872b1181137e3b794c91eb20d5c7d144cd834e062c0b7833b138e0962265c829104e2e62009c013014d12ee03096b910963a02009c00b0192004c25a84cb033a069c0c58433104e275425d44cb92fe131e4d583168403001c5fd416b9ed22a3426c40a5913e029207ac13900ae038c0c590ef107a1864941977b1f3a14b433e807f30961fb427a8e4b03a61b2410080f5285a05aa25fc4f116163f7225dc97b04b112e6362877912a2434c7d985ff166d12de24b84c711fa378a24eca0320dd121e94b82071ff64ba403f8e1f27ce2ba2240c48b040e3fec1f996c281631b443188d9b29f600e4875820500a61b8c3058ab701621b4487586311b3653ec01c8f35040a23d40298e231cf10046008878688ff00447dc4475802261c2236c01108d90dee008837a88e70044433446580222602230c0110e95117e008874c88b700444e6445380222b92227c0111891112e00889c28563004415840eb802203aa0fcc01103f111160088c28888300445dd443d80221aca21dc01110090f7600883dc88670044abe442f8022195a215c011134d06de00881b681670044059442980224ac2211c0111199003e008800e88430044229441f8022232220ec0112f8d0ffe00892a683df00440f743f580224f1a1efc0111b490f5e008918a879b0044ab843c9802235221e2c01128450ede0089752876b0044b8e43af80223b5a1d3c01126750e8e008881e87130044b14438580225c1a1c1c0112de10df6008958486f30044b0f43758022586a1b2c0112c310d7e008961086ab0044b06434d802257721a3c0112c1d0d160089306867700449b1430f80225072180c01128950bee008946885e70044a4a42ed80224fea171c0110e2d0b3e0089440858b0044a5242bf8022356215ac01128e10aa6008951c853b0044a27429b8022511214bc01127c50a56008941884ef00447df426f80223a0a136c011227509ae0088ad884b3004463b425580222f8211bc011181d08be0088bc683a700445c641bf802230d20d5c01118f5069e0088c708347004462f419d802231fa0c5c011184505be0088c4482bb004463440e380222eaa031c01117f100ce008973e80170044019800b068a2efa019c011001650fa009c7250d8a038a005c011005a002cb0c801100164fc4008801311fe002c4bc961b06c605743db86f3004650744a586452c4200cc0cc84331b5a018ca8a40338022535c37987b711fe0d8c4a586452c4219344ba8c77103a22ac7d68c5f15b212bc180961f092e022434289b1243a2eaca7280331bed0576008800b002623fc4bc80072c35018e5c680d1235e418c2f1874a80270044a13800b80c6002c47f801302ab25e4054c007137a2fda009c0110016018c011802d11fe004c40e941d00ce02a43bc89750d8a1a544668d5e815300443db90070de5019e008902480c7002c03180a900cd046e022862912a102a647f8979000e024e4e08be480cf0044031800b12ea008c01688ff00262074a0e8c77181e019c04987790d8a25e434a8bf906c610a400886c5283a0e04068913f0cea175439b84f509da0d54795852510f60552049c0110f6e0bcc379406780221edc40e88ff0de61e445d580671292191440297d080cf1edc01888fe80c7002c4ba8023005a23fc00986f3132e018c04680670f2a024c36289791596353400887b7103a50740038e111f5a252c02f92d125b22f9c117864d09ea426c57a866f14e21c04220898c81270044033879512ea023448c80130f6e20743798791283a001c02f8cf125a2024c4a58645188230545f580a9012a2dfa049c011045e08dc4ba808d0de650741b38375131a170c3898a7115ea08344bc8be680cf25d40468013000e37dc4bc8b9480c700440058023005a23fc00987b7103a507403180110f2a308c4ba8c7715b21bcc01889490c8a193432587a9188a33f44bc8acb02062fe45f08e5d154e0e9a031c011001600b447f94e500222eac4ba8c77095e004c3db881d283a37dc4558033910e004463b8ad90de600c44a48cb1155610cc22189ea80270044638800712f22fca005c0112896004479d801312f600440b78bc902ba004c019800b0046507456e87b7103a001c5fd8095171e062c62386c500ce046c612909b0d86018c761809280c72e3c76591eb06c208a40318be281271edc48c879113da024c82f894b06ce15d401384f90a621672049c9490125062e3db881d06b20a4432286b11296417c69093a506c2)) (q (ReplayFast.packedGroup 6 0x1cec94b80f111820d5c63c816d0f7e06c43cd87a721b6232c0eb87f880570064009802b038a26ac24142c183fe12047fd9045090d0936301897d06b24ba4126873b040a48fc160424d8c06230403f824d1ca10b061ac884b0c0600fc75386291e0e5422100c6d3090202541038ffb00ae4ba424394cd116a0d5c463803e838b00ac257808f002603243c8800b0f920a6c0e281c31e9e123c11081b31356074c135818b01c606fc06e863f1bfe546c38784f7208e080435d41b38ef607fc366812729e21ebc0f5862f0366117a110c77b03fe1b144fe87af2d2e47b20e2c02b095e023c00980c90f22002c3e4829b135609ac0d3818b104e08840df863f0d7226e416a805503a60374a8d84f70582038c35d8049208e28ac0e2820183ea08042ba8a1c8583212c1ac80a504b23a2c19e836104b609541f882c085ab3ca400a823b92fa0bca110c1a70316209c33d87910876059409f815f12fa4a5c12c835702da06c43cd89d503af14b486941b189b6135c245840082db081cae394cd09ae00fc02d81d682bf1b1409f90f51a6e19cc01f848d0ab60d440af82872fdd0596362884b012a0d6429290f51a6e19cc143855b2fdd00ae064808f080e004c005829b0c62212425a89ab04d6069c0df808702de0df43b08165113e02944c2864f0386038c465882920f241dc759852d0056163438084f500720aa20b2c00b010e05bc3b084b506fa06fc31f81a704d60a6c19d825902ca038c4148e8b1dc614ec29c8b230362267a0b2c603130a00541ac92e91182081426d84d707e211bc15a40878202212407781650442014c043816d25d21324b24422181de1b2c25a88490c621654c59854b08be00fc1a8828682db55fc10394cd00b5059607786cb096a180c1ac97db08be0814bd68286811f029c157808f003104060ff86310201023e04780c9095e070c009879100161f2414d822106c60594003826b034e06fc31f816d0316169c35c922d02de1f0c4dc82010cce074a100c0dd2a36380c1c0850105de2a644f88a1b144e07d435d823a82db059400381ff0c6204041be816f037e069c13582010e020b64a798da3113e03440e989850c9e1b5cabf80e31196079c188816d07e60952100c1ff0c6204040b78849037e00e417381d3113e46cc88b416583fe1e4425a8007034e062c2d3816f08761dec4fe8f2d0f5e095439d8ea71f1a038a080c77b0d961eca078c73b11824a5c36288f521b618a43cc803f05aa059434a408f8026002c14d808f0e020804263819d045e069c031818b06c6029c2d3816f01e206fc31f86b9245a1f043e187bf04b21974330889f11ea14048ea8a7d1f2e038a078c29b00160324009808f0402131c0ce822f014e4a5c39d88c100c60d8c0c581a704d61494425805701c614bc2138f8d04aa03c419d810104b103c61ab88f50b8e436c07884d68a5f212c07186c500c60d8c0ce852f03a60e04068867509ea2b84232861311ea436a297d0990a533e3412a4525a52e0d5c39d88c11a0624f478287990ab6434a218cbf3104e2f9a16cc06306c60b62100c0c9001612d4009829b040231cc5e48bfb186e18fc0538849014a15ca100c0c90016004c14d89ab045e018c05384b5037e18fc1b181a7109202940c6ce8b04b1023e009818d011e08043ef8bc8840308042188483834e05bc2d3818a8863001c5f98beb0b4e2f9a047c0a7003a0804257818d002603243c8800b053626ac13581a700c6062c1b18431037e18fc35c922d0f7e09644dc80a51096015c0718f8d04aa42640e980dd2a3601242508501011e28aa218c1a70316209c1b1826b0d8a44fc3378d3721ea03446b585210b6e00fc21883510676096424180550202038c2a0833d10965a62241c6c51a6e069c6e484bb04aa39840714431913e23d443c82db29c10636053818d0192002c25a88490536029401c801d05cf0b9c0ce842b97f655bc5c742e784420d8c00382d9834e05bc0df940704b108864d58062840308040ce418d8016032405380ef8d9618c489487ab040a016c46083511eb1004e4bf801281af09f4b4d40158c064ba48074013855e006400980c9002a029a03ac6cd031900563c8800b053612bc0a28015135609ac0b7806304b201d40df83df06fa08840c580d703a60b64071810501dd0b6606e83631bfe33bc7739047240a0bda06bc9ab001600540b7814500c601d40df822103160df41ef836304b209ac3c8829b057a038c6778f671fca3e5c3e391a305ce1c0433c850105b2198c12a80d71f16483457e811704c62bc2173d17b1bbe140479042d987e6081c7b48454857b018c005814504b205bc13587c905360a44082900f04aa0afc21391cf06c633bc71a8e6d082e277c17398bc844320f4318988324ce00fc0ff87750f621cac7d188c1205903be12a82bf103501d6005807503a604e40c5872502de20f4a8b825500e635b4071825b050a58f474a8fa104520ce428c8a59040a03bc0c4891302d501d63928139107a081c65d80612f6e5ae47b487751fae156411083d8802b002c4d58063002a0afc005801504aa20f416c81bf08560d8c03a818b0ede1e4448c8f8b241a040c12d82090d3a4a0c15e86cd0a5a232c8c680e303a6267c0e1883b0092098c2f785c8802b20f430c876f00e63ed4546878303fe04c47568014885701d434f9379031b) (ReplayFast.packedGroup 6 0x23fc6a686f30536038c41d80dd034e23dc07a40dd9076056a039c00b0026399c3bc81650d8a564c34a8015166e23f404490f5051a1cec4608f32802b199c7e1401181ba0044009849712f223fc379800b002a23dc41e8639268a5d0cbbd959f2dce0a140ac85791f423a440f183b909ea13b4039891301a207148898f00802b004c379801101ba26bc4ba897911fe0a6c00a81a709d6018a00ac6f3135e25d44bc8015028a06641b1819f032a13ea0cfcb871d162e220cccbe923762dda0a2cdb307e6081c0cf40dd8022004c4bc88ff0de623540a280dd037e074cb3681a2828b125c75a84b70ef2305c0808c5281bb001c039c2e317d245c45bb40118536002c00988ff002203744ba86f300e604ee0d3816f04b21914073c7bf006103760058013092e23dc41e8639268a04e4bb3977b2dce0a14ba240738536002c00988ff002225d44bc839b0de6265c48c802b0f2212dc25a807329ea001c5f98be717ea2ddc5f58431172a271c9d287bf0c8a4f6c0bb4073892e1b4c7fd8e97308500ae3f580128023125c75a8019002223040cc887b011225d44bc86f3002a09ac0d181a700c609643df803115661a144d8830d243a038c2218f970275006629a8c16802b25e400383748023399c24b8eb512f229dc0084013814e004c00c80dd028a06745e48c370e1a590c0a2819d1792004c00c80dd135e01cc5f18361186e311c352806b0e1a2b740738407001600ac064829b002a12fc63c922d0f8e07ac44681cc828b01cc06e8019028a06cc4d5899d02de06fc0e9914d04a9051607380730026006406e802b0192002c00a84bf028907ae3868e35039a10fc4c64145935e002c3e4829b135609ac117816f06fa06fc12a80e304b20d843b08145031648b43e287c713721cccc0786ed234618f47908afd15e23bb413184851da20b1c19041458ec20d842b180390e0202f46d040e780e6037400c814501ce029a0a2c201249604164d5812e81cf002c01581450026006406e80e7055e26bc14d89ab04d608bc031816f06fa07aa073c0c90056004c00c80dd055e26bc005824313560af41174073814e037400c800b00560324111810501ce06ec24a81ff014201cc41e8d6d050a3bcc7eb8a5900ba0a1c491880c8447002c064802b0032037407381bb03fe01cc08284bf092a028441e8f6323da4ba41ab807f030607dc142822312464a02082c00b005604140094201833a10ac5e441eb837e096456380e2838b54a415441bb907a463499292552ef61b7401f85530c164c7c3d587b3126606e446040e780e6081c1f993d301ce028412e40e7907a463401f880f2ef618a414285531266566c46080e719a106c60038bea81bb029c015800b21de006400980c901ba07fc0d881c503763d3c24792e91ec906ee00580c9002600ac00c80dd038a06c49258019037507160ff80a1027243bc41e80731ada12fc232828523da0be47d08923169620320d8c095020b051423240dd8192002c01590ef003220f400980a501ba04140e292e905f2230439d8205299a06c401f892f2dce54220d9c1b3135608bc1b08254838b002c01580c9002620f405284648377131c097c19d057e06ca082c00b005604e400c80c900260374a7a918d21de20f408283591d4e24ec39d82050c5200fc371828704fa1ebc92583d9189e199429682290cee0344545846f025d06ce4d5816f03a6332c12a412f8536362cb718ee3177103768c6883d101a037430586e281bb1b4c103914912520374314832f2c4d006600c80a681ff371467240dd907a2d843d7401980160324009802b02ca05b40dd8019033a03fc5e440198032002c0b6877b03fe027c0b2883d0c3203742468f4f036635dc25f85bf025e100405c844d25d218bcbdd81c51182229a0e2c9ab037e45c40e9412f82623ab409740dd801605b40808165095e20f43c887c9053605144d5826b00c606fc12c80dd118206ec0e981c5057e09541e3800101c507163bd81ff00e612540988d771d5a06040f540dd801605b4080829b107a05944d5818b037e1ae431f806306c606ec0e980dd0cc6486470141bb813e20f430c8cda82db059441e8619007e5b2cb759267215e363c7d04165907a18648778165231a00fc7da96dd101e0d44857969100c210041db41658d8a20f40ff877b0f5e1a5c94b8b6103ca589a04ac4b5012a080402b82c0805700ac053413f89060672078c131093e0ee2047c4bb0e6e1cec753402b811e004c0648791001624640158c7315ba2f240788c470c8a04fc0e18f4f175a20a40b28c2500ae14dc356863717c6345c965810302be2e3c24081ba82cb19140ce8631109212d461b870d0d4a3c746ff84f5171e1634231957e827f311c3228add033a31cc09f8c25104e1ab468b92cb1b3e040c3b18165186e1c348bd964301a2081c00a8cd1175a0fcc31b8be282cb31cc6238c250a6e1e4448c8201049a2e3c5d6815f95ae01241328313100104fe0ce84b5186e1c34b21819d096a30dc38688490c62311cabf80150dc6182cbc6858c81e300ac5e4819d011e004c06480f1091e08840d980ff986e03fc5c740f18056002c0648013011e021c6128bc9033a0a6c0788c370e1a18fc35c8dff171e3ca410380151f8626e44e985f30cba2f8c5d694cd09ee0d84213823106fd03c66398c25104e1b140b2815f027e))) (q (q (ReplayFast.packedGroup 6 0xd8c3798f7d0f8e1f14322826b0f024074947825502b2074c15a93a5021e36b454f80c7018502a6039849112f20014054406782721bcc0b7864512f2018c4ba825904d6081c369816d24da1c0412a80670ea21bc4377859b1661019e3d992b30bfe028c4859755102e11bc90440138062002c039897504b2124403380050ef232bc0aa81bf0de648b43e3826b005a1f241488013203a074c37c8254831b081c6c1416d99765ae4bdb928f05063b120acc92908ba220a0aac7790d8a142434a97eb007e338cac84073800a0c02030d60700b501360ec8132806301340188005060208bc14d871b00c100c60058005060201340d581a7104625d41a387bf0ef21bcc1178005053600c431f83cd03ae06fa009c005040e1b34b62801d002501b67d688d880d725d43e7404d800a10740aa83008047277455e401d8da22c6a009c3fd040e213410e86ce80170014c00400792ea0962002c007001623fc1ed8013001623fc0038005096e40ca009ceef0016001c002849712f223fc1e083e120660d64c1d8297076e00445c189bf03a500461ac88d51b663af4aac815880170074064800707c240cc1ed800b171e001c1f0903307b6002c4d581d280170d640038005309e403c1038a8d15de18a442580230da65eb43da806d1271001e003801300160134008807311ee20f431c977b04b602ac035816d031a0eba0b6c013000e0134008807300d625e4005863904b6056c137406b802623dc005883d01565dec0b6806b031b23dc5cf959f080a3a24253905c82db004c005815b00d502ae47b839d0c6202ac13a975482b723dcbbd883d2ed2567c1ce813b9d125bb402240738022004c47f8975053601cc0304095904e2f52047cc0918022f345fe8637172d01ce0088013000e23fc4ba86f3053625e44e083a7159e30047148be48023004c0268007001625e4039801111ee18e41a5825b192a09ba008c01311fe01cc4ba82590de60a6c0d387bf002201cc0d38013009a25e44ba82590ef2001c00584b50d8a12e434a818b04aa54e429688271e722cdc04780e280e7004c0268979000e23fc005807311ee20f431c8619069635540f2866719fa04ea039c013009a25e43bc800711fe01cc04a95390276004c3bc800b096a41f204ac01312f223fc04a813b93822ffc5f2819516f10256009800b096a12e2039c013009a001cb35806b938203ea030c13b0de501360038eee806f1c1c615402b90921b1c139851f20d206f42cb862d08c100460df863f0061001e0398011002623fc005829b0056001c0b7804d034e18e406c825b30ce22d4c258037075d0136379864500ce25d40c64007805601cc00880130016001c47b883d0c72036469d84e9118222d4102984b006e1004bab928f007e4b9c3148f8f0e76542201bc8f72ef613a441e806100ba4b4c0ad4007805601cc008801311fe25d4379829b006e26bc026800700d630bc8dd8b8680d726bc035954d17a246ec5ba406b986246ec5c440078de626bc4ba8095159a0a346368c3f185e2f6c352870d06c201ac0ad8c1d245a001c10c888d03d5056e10386310dae00e4c30806d1972135a04ac6f3135e025407384cb1d160d9c1b08aa917a605165e88bcf054a2e4a073c2070c621b5c01c957f30c201b43be928f006a077a04ac97518622b446208bdd01ba0d84abf8751251e0c345ac404d806e00ac0398011002623fc4ba86f30016212c4bc924b009a039c0ad938b028901361ac984f07fa2d1c01a828c806f00ac3c880730022004c47f89750de6002c48c829b096a013406e809529ea05b45668c3f17b630745c38ba506c2043c0248f7d0f8e1f1418d80af029200dc650416da9ea1efc265816d0c8a3484745939306c21d8c5ba8bcf1726066629b815e82db53d42658025182a2f4c5bf8b9d0f520d84b3382671d160f440248faf2c7a193481b822b197d0256015800b00e6004400988ff05360254925816d0da60184c308ffb1d2e40e4103803509ae109ca86807f2c4e0d3c4d48799203d03766368ad118822f7460f8637174d0136015800b096a01cc008801311fe25d4379804d01ba25e40ad816d800e2fca0adc29b24963a2c32281b081bb31b46208bdd183e38745c4404d86b2212c030804c805701cc008801311fe25d4379800b0536054406e89af005605bc0df825504b2068c1b087531d16069c47b8d1d2ef5037603980130de6002c015816f0c8a03740d3813907b9037600988ff002209541b086f300e605bc322897504b20a6c7454083937e2bdc1bc84b31c362e0a039c073002623fc4ba86f30536020c0b6815b01b905b6009800b09d205b20a2cbf30f7e0512077c6f30c6203bc7b18d0b040a117a0b2c7792b26005434f93790d2a04043d0415b8026020c3bc9593002a01cc008899711fe35344bc89750de6039c0ad938b17e5056e3df8007028b48b45f440e797ea30c48009112810701cc008801311fe25d4379800b0536020c01580dd837e09640d3863f01cd020e41e863915d602145b78d1b01fd01ce039800b0026399c00888ff12ea1bcc14d802b04d6095412c818b01ba02144258359034e1efc018864d01061e144d0967a8107209cac980f508de00d44d180830ae103d604489a9007e232c0e18d6881bb01cc01581a30016004c733818b0d7e25d412c801104aa25e4031826b132e) (ReplayFast.packedGroup 6 0x2bf45318b0501161d84101899f11ce236c4fc85a502f21bda045c001034e05bc3db95c304d62bf4582800d14c6275c1be83df0162177c045949705f502c619d825916d20b2c6da408b8f6e570c135803903a648144fc88e72b720c744cf80e302ce1d444c282592a122ada040c5391d66266482d4065800200c40ae81a7103a1edc013816f033a018c18780c9060227140e986b12b86019424186451dc6477c36898bf0a72043436a95b901c5019600083eb1ea61c944bd84cd0da205fc038867300fa507a018c001004e0c3c0648301135626f46398add188e2fec63587b7103a00c45f1804f171e271401e8d7b012a3092027c3690d62043c4a586490c8e332c79e831b08fa09a44158b1d0ff23a9446e82ac806300044d58c6b18e620743db8bfb004e311c4df830101920c3c1f581af006235ec61b86a512aa252cc5f95af09fe58e4027870122f6019404088992b3902064a5837115ba2e041a18cf5171d01960008701061e3e8c2ef82e5011a2d944c6404f903a1a943db98bf15ba13fc5a28a1913ca252c1b88afd1a421414ad784af00722e3c040808b012201948208899086e07d4027898d0cb60532048ca710e3a2e02040c50509fe1a940868af11bd2241cac480db009e41045ab403180020c0406481af07d60e6c4d58c6b18e620743db8bfb004e311c56e89bd137e0c3c4e28b8f0d62024432280311a2e4e944a598bf011a31e4a0a837119e208a4a1a9437072a109c39b80d1131a241c3898f8111be05dc0868c25010233aa048c001061e26ac6358c73103a009c6238301019227145c786b10f6e26fc392897b011a31e4a0a8cf109ea19dc33780d10da2309429b820d0f521f7418e8213021a051c34481c90ed901c600086d1064d019e36886d4806300041f58f53188e06bc4e28ab7171e1ac49d28d17006207842724031800227145c789190f22311c1ac8357175a4a5c05881991849009e1878031004e0324053830100ce069c031815d037e09543db836919d200b412a836902ba069c3db81bf033a09ac187894b241a3e3413480e3162a2884038818b074627a4178927680e300041fb876f299226147818fa280cf009c018830f135631cc61b8bfb18d62f8c3db836919d200b44d58bfb004e2f8c1b48c6b18e620743db8add006230dc18080a701920c3c4a5807119f233241348bad162a28840338c2513d233cc44c927680cf31ac3db830f17f62f8c1b4894b0202019cb2097da80e331ac63987b7061e30dc8e083691296207456e891908de11f423d8067184a58e46b4890f2bb60242033c00118d61edcad7876f15ba19ec187806729921c047d1898d05ca574c21c817d1759019e000876f011a1b2c3188101023e1ecc06384cf0bbd009e0008031061e032403881a700c606740ae81bf103a029c18089b307d603f40d781d30d7a009c9688cf109ea0fd411486cb0202037c14092ee804f00041f580fd03a605740d387b7033a09ac3c8830f00ce18fc10198bf12960dc4090818b03de0e8c47280db05e2009a090c0010c7e21ec1f580fd035e1edc3658101130a0a04029858f09ea1e22033c001005a0fac07e81d302ba069c3db819d04d61e44187806703160fd41d182f112f60cec2178259016a14c44438213168a28845329201047101c605393fd0242000401880c9032a0fac1878301135603f461b8add17f62e3c0388bad208205b4033819b2c724b42038c7b706b2050c96884f52c721b2c0384195990a4b6cba59259020212c20b6c6bd0c7e1c348d898bf02b303545c04143800206bc1f581e1018f21ec272808c80cf00043658f2d05022482018c0c900ce00c40d38063033a038c29480a701860c02018c00100ce4b6c064867b014e0c044e089ab137a00c44e28bfb171e030c06340d389ea5052063cbe306d231cc63587b7175a2b741878fad129641043268dd71bfa332418f85f708fa094c57889f900922bf420985cc8187000436293dd1e5a030c54684930eee43d4a3397bd0e6e0914a1b40c3800206bc1f586c527ba56acc36807d002e5ef47b9805a80cf000406486c527ba030403380a706020fdc4e28359015251e415d83311aaa016c0808e312fc90306000824b04824a5c0a140a980020d644e283f70d8a575466785690c5e1cdc00b8a0703fe43d449c918f057501ce8268c7280cf032405380010d8a3cb492c809d00b600fc39b86230f5500c636287250cde1dbc18090f5018243ac6b5402d86e60002009c6a517d100163bc86c50d2a14b44ba83cc800300140008a9680170b5c2124001806201cc24881b500e6002c0188979092225d43798791095e001414d802d0f920d1c1af80a904d606ac03381bf002605bc1be80c301c600040e9886524da11e2061c0670152004c1be816f00e61bcc0df8005035609ac248803112f20d7c4ba8347005a0a6c80e886504a9004e0548067037e09ac039800b006225e4002835f12ea0d1c01687c909221bcc3c884af05361de40098caf01c600040c681d280cf001405481ab04d601cc248800b006225e41af836312ea0d1c01686f30f2212bc14d81390316055441b816f1efa1ab43e287c70186038c7cb806703a601249d28dad05ee034c4eb8afd147227b4165861b20862bc2061c29b000a02a40d58031005a04e40c5800b00e605540b786ad12ea0d1c248897906be)) (q (ReplayFast.packedGroup 6 0x3df459a864d173a08b457e41cd800211bc4e280530f9a12bc4ba86f30c621b448158cb9002e4c2cb668c1703920da44a58645173a30f41338ded25a10726379899716ea2f745c98bd327b62acc35893a5091106f600087cd138a2f2c5ca8b771bfa099c46587ff0a5a06f42378035280a1b1451641bd8de60d2c4d48beb0ea2461a0d8c05f12ea1bcc0198bef18b62e846788ab3045a08a40a392b517ae148c67c864d0c961b9a0a3c00107d6125c90a97fb04b643046a388cb1c5e073c7934121937e0034090974b103a1e5462b412180020034058835907ee26fc4ba8e75011a25343798121028e06c44e281b3252e05dc1b48cf9074a252c12d81030c8a0aec67e8b3f187906ce00083f70ff906c6000800d12ea1bcc019852317ae4b44678864519f213d41148af704b64ebc15d4147800200344a68975011a39d4090805f016226fc379846f199e109c4c68701028e02a40bb836908fa252c7d68f7d0c9a1b9461e8c4110e233c45598215193105de07290f129d5055e5e78c15009e2dea0a3c52318b62f5c326864b0dca2acc23e8cc719310486000835907ee0dd45f889c50f2a33c402a8be704520ae412d87ff0a5a14dc4bb8bea8233213c69e40b18002358c24b87cd0afa15a4008809d02ae005a006c00d014d02961a082f1054502061088000801b0c0400080a5033a018c0d3800d157e038c29480a50102003405880c9033a051c0e4848281630004052800d0102069c05880c7096a27140e2816f0316074c70e825481630004052800d157e038c0ce8063034e14a4052819d0102068c3ab800d016205bc1e281c30c8a0bea040c301000202940ce8063034e003455f80e30a52000400680a500c6020406481a7035e07240da8121031605d4056816f07be05da040c001034e2afc071819d010214a2052c0a5060102ee000870d233603448d8917b0d7a311c0a68b8e814b00040d889ab17f62b74639894d001a2afc5d681b3186e1c3431f80bb17c60da406480a5188e0c447458637119631e438f8c24814b2eb45f1826706d230dc31f80a5184a015c35c8e8b18f2197479e889f09ea1fbc081822902e258f45c740a597c60da461b863f014a635a05dc001036226ac0d98c370c7e1c34639800d157e2eb4414891915ba25341cd80c90f22051c0e48c47184a51f478e917b0a6e13dcb3e8d171dc2559c3b180bb02be04620d9c0011356003455f8bad03622fec56e8c73129a06cc5f18369037a311c0e684b50c6e30920e6cc470c8a2b7463081510622252c3f98de6837b00046398abf175a2f8c1338369123212bc01380c7171e014c63086c1005652fc23d847d039a3cf20d9c9ab18e600340d881c50162318462381c31172191494a8c2483630c0400089ab17f62b74639894d001a2afc5d681b117c60da40d98c37019206f46238d7b0c6e3a2c61284e318f106f65d6826706d220a448c8add095e137c61280570d72332479e847b08fa040c0b88b8f037a58f20b8c001040e0fe43668170839b30946398bad17c6099c4148add171e1cbc0dece95020e01241748b411a8617dc2f8856e836706f406441b1800226ac0068c730102032409081b3035e06d46238d7b184a51f40ba81778e4e4732040c1b1010205da03dc00100f601e41028459150d072600081af07d62afc424817d00a6072403d8459281661b42898a8d0a8a16420e4c001157e05f40298849035e23040ba864f1eb214741a8859120ae3be20e2c00107d606bc7a988c102ea148439b97270cee17a404c85ab0fde2a341c784d509a607fc11a41c380020fac7a99734836706d40d941bd80021c944bd81c3118200c4b9382490a422b4c676930b06ae0c2c16981bd0c5200fc3ba925e837b436c20887aa8063070c0de88c1038a000429085190fc600c20e2c0010e4a1fbc33b857f013218bc2d7910283870004392820508b203e40e086771b8e146a0dec001118254820dac00107d601ec102872b30da3da454641b380022afc0be805312f621240d788c102ea3d6432787270a3a0d4447585e90c0a245a0d8c001035e0fac7a98725118205d429097270bd2414433b419b80020facb2c857b118205d43f3851724e9037e424817d0db6014c660800102fa014c42483eb261605d4a0585130b2e488c06f87e682fb00041f5884914ad05de00083eb1ea623040ba85210e5a38b4a2c41678996307441d8ba4829b00049878d751189029642481010149051e0008abf07d606bc07e920711e238cc6fa813108ca227c05288f50fc624e42da82348243000455f876f07d629a40d788f11c66481c6fa82511f4654240ba92470b5e1bfa08fc00107d601e422c858b2cb64e1206fc92f09a1031e00086c527ba089403e817508ae0944460835730f20c2c871947f1ffe15fc02d866d21ea5d243d740b180022afc1f58f5302ea230403e85212e4e37d468184650b6216d475f8a8d2b55022e76080008103000455f802707d63d4c46081750a421cb433b9727048d01960008bf31052208c5ca8abf17ed00c604c947e804f00041fc86c907c500360538001004e0c3c01881a700c606740ae816f0f6e003412a89b303560324a8b81d3138a00f41ef809503150036000803102ba069c40e87b7004e05bc0ce806304d60c3c1f58065037e0f7c1be894b317e0dc4ae180c9060206bc040800d13ae) (q (ReplayFast.packedGroup 6 0x5eec49387e6815300040478abf095e2534006897512321bcc4cb80a901ce1e443e6816d034a53d406e87bf040200940ab87a9039e066402796671a7e2e7423e826700920a820cccb9303322f4a0f1d3a502bd073e5b88b750d022dfa0d2c00102da003407387cd0152023c55f894d12ea1bcc063877902ca564c01281cf03c607ac1b481a50f7e3a2c31f864d182653740fec46f01e906961b4894d174e307c61882670e1a18fc33085fb13a60694b1e8e9501b60ba44f641eb97a22f745e7870d0c7e197433087bf033f13dc06d8fd5033e21520f1cb7d0c7e06420e7c94d17962fd45bb8be7172a2fa43df82670e1a18fc32e86612382274cb1e8e951c6a036c17484e082db000400680e70f9a02a40478abf129a25d437984b501de26bca948023028a06440b687bf1d16408c1b4836f06e234849d28bd117261c348bd93db01b607364fa8b01033f0cb4ace419196ea0da40cf416d97ba2e9cb7e8c40828b008c4d781e317d5039e054808f129a00344ba86f301ca051407389bf1876191429141458002003404780a901ca2afc257897512323c944df837506f2316c5d092b518322e0c1b4966700923324b1e8e950f5240dc65e40e78002023c55f8053129a00344ba86f3005605b2072c001157e25d41f58497242a0224860825b1e4e0a2c71796591196212468840a98002023c55f894d001a25d405487cd138a039c00a80dd0f7e008c0a240a980020fe40478abf129a00344ba86f3015200f40c883e3004e039406e87bf04020da44a5864515ed06464a6800d12ea1bcc0b6c9bf185618fc29140a980020fe455f86f3242a23546d9817d10fe1d4477d828b1ed64c6cbfd80d1135e46c4a8f408f8152023c233881d074d023e05483a7001a25d4054808d011e06444a6800d0de6017c04989c1180e2de45ff83ff2b3a05b20dec50d0d963cb20c8c08f001a25d40548eef1cea02344a686f3037a073c0e68191135e08620c8c7792a7206420e6c94d03d6024c1b489c120fd06463bc89750de618c4a648d2708fe2abc0fe8190837b02344a686f32cd626bc4a5809306de27046038bff07fe5e5496895af236230e44c64123a7b60ca2047c08f001a25d40548eef1cea048c0de8477039906f6054808f0246253402f800d12ea39d448c89970422024a091c94d00be023c0de800d12ea02a477787911cea023448c86f302460734a7a8acf13822de45cb8c0117fa2acc0ccd3a50331048e000894d12ea1bcc31886d112a24f740bf912105ca1c044c68acf13822f945bc8b97180210e49ed86450d624e9464784151295023e00680a91dde084c0de894d00be048c10e89c1011d087600082130da61de49d786952a7235aa091c00d12ea02a47778213037a39d44a686f30246549432282199296024c10ac36913822f32091c0010c6203dc9da93550baa048c96194428427000407b97fb1c7e0c1498e41bd801a25d40468e7501523bbc080894d12321bcc4cb805f037a01540e681f5040208464e0812182422f32100cbcb17d62f9c322809483eb25d4046894d03ea08a4678846683eb000410783ed2a620e54213829d01f239244c6807f0e025c4475c87b10b5209ec4929754839b1de43628cfd0d2a048cbf481e50aa258c4576849c837b0004080894d1232265c31886d130824a3c87582932c6a1ecc380824b30be07644c6834519fa27041eb8be5024330040278b7882030a6400040a9801a040496d974b0f2a0d9408092db001a5d2c3ca80a90241040600080a9001a25d473a894d0de604045f98c2f06ca18fc3e68ca317b50406000894d001a25d404680a9037a07343e68e750de6073c02f8145020226bca94894b2046078c1b48b7517a22e4c820816c83c72f2c5fa894317d10406000800d12ea39d40e6805f028a1bcc3e681cf19e204040f181eb06d25e1c31f864d18622e6ca6e8c132cce08b423e906c83d7585c5e841e397ea2e545f48e1917cd040600087790f9a18c436581011a164a8460b84c5165d0516000800d0f9a25d437980e7002a26bc06e894b2046078c1b483710289078e5e5809517cd005600083f9040e5d5c00a41cd801a00040e4879506b20fdc3e689751cea1bcc0e78cf104520aec12d87fb11962d7c0e696452b260d2c3a889af1dca328c77a41cf97e22f6493c8c2c839b00045af828e839300041ac83f7040e613c49f84a2837b02a400689751cea023437981bd129a017c01989bf06ea4b446788c2b174213fc28382330e1a18fc7ea81d714e106f6054800d024300044ba808d129a1bcc01989bf25a230ac656863f008615f429140a9800200344ba812118da318c5f98e750de602a41b287cd17b60da40d89831187d06c636281b0815300345f9894d0de602c45ed8369129626fc3228c59187e0a3405441b180024f743e689c50ef233f4bde845706ae5b346f28c17254204cca598b0e826300041fc800e8113000424b92151ac6073c0988089231d0486000812125b626fc00689751cea02344a686f3036227143e681bd03922a2496884f5039a34fc32298bf12960da41b88b7517ba2e4c0bb86b127b62acc8208701274a2bc427e81d7887226320e6c0010f9a27143bc86c502461a5433a8e3b0069072600087cd138a4b6c02f84af12ea39d448c86f3132e11bc0e681232d82072406e815719e20da45599787041a) (ReplayFast.packedGroup 6 0x38c0328023001a018c1c4815d061e20a44ba825904d61bcc109966b037e0df40b780a906de0dc4091402180ca004c01181a7001a25d412c87bf00c61bcc01081d30056212c04a825506d201440c580a9017a05bc4b08f7c817b1de4a9c81b880a31bcc06e84b502de32047be402b83a608dc4ba825904d61bcc187815d103a014406e844503160da42388e8b1f5e19343d4802a80a3057440e830f03a625d412c87bf04d624644cb816f03f2013c12a40218002004c0d3800d12ea09643df86f307f60084127884b12c6025452e839914b232040df8255084233a2010c0650046004c0d3800d12ea09643df80630de60c3c0ae80bd04aa0da4010908702de087467481be804300041fd8631109e1b5c01080513082165c2769711251e0a4cc3e40bd8002057440e83fb12ea09643df86f3042659ac42381bf135e02b4047c3f50f11019677780238002004c0d3800d12ea09643df80630de6008c3e6825506d2023c0718065017a062c89c80a9018e05ba05ec97504b21bcc25a80a880cb000407188290f9a09541b4806503a625d412c87bf04d624643798997061e013c0b781b10151023e00081a70f9a09541b4806503a625d412c87bf04d61bcc55f8795061e5c3c0c58f7d02de1de4ac98e8b1f5e19343d481fd00550196000897504b21bcc4e280a8804700042578013034e00344ba825900c624640d180230316019455f80e3011e074c05e825504ce288c02486bf104e0a7c74a929d27b632f205ec1a7104e0392047c18b0d7e25d412c86f3011e09541b480a9004e47dc0b7408f80021bcc6b188d5020605bc21992f480cb068c413897504b21efc031826b0de60c3c0ae843d0f521aa40b78089026209540e983691d163ebc326802b08de2cd457e821f00ca08b4071406580020fdc7a9856904163d2404f80f480570da467c83a5021620aa011c001034625d412c81a70de6008c0e98065157e014c047825506d202a4015919702dd02a6640989d037d023e0008abf0112070c06f4065834e008c0e984af12ea096413589190de60c3c0ae881d00ca038c014808f04aa61ac326864b029d023e00083eb242a43041458f6b028e2d7a032c001061e114c4ba82590de60d642be811904aa0d340628369199e15a40b78e8b08b2082c0ec863f1e921a5c36381be8047000401e8d6311aa36cc0818efb0895004e009802300ca03ba011c01300ca008c04788290239023e4e08b96804700343798065004602a406e808f096a26bca9485630f9225344ba809502362b345f98c6d170e2f6c6178c3f0e1a02f208dc94d0de62b3c4e087bf17ca2f346468c008047004c032802301df0e9c4e0978e80470004006808f00ca004c0548023103225d44d684b501de0e9c4148b9b172a2e9c5c9945b1739008e073809502cd004e032808f129a00344ba89190de6265c009811b004653d40128145012a5bec0908bf50f7e08020a2c0130236008c006897500ca3bbc3c889190de60e9c4e094f518162e5c6008bfd16f24f6c29b8d17274a2b5a040c5371a2e078a011c00d12ea0194009811b1dde023c4a689190de6265c42484b52a52008c0c880812df60514090c9c118161efc0904191801a1bcc049811d129a54a401189af03221c3433089c118162e5c6008b791d164f6c68b93a501b603541b781cc823700040098065011e0034054877901ba046c362869500324f74a9c88c11f62089208dc00d00ca004c05480dd12ea1bcc04983a726f225340128acf13821efc5ff83ff17fa2de431f8661033e197200cc11b003106f6893800083730004362869527ba23046a940dd8ef206f423b409586920002009c065011e00344ba80130372073c0f580dd074e04f44a6800d0de61efc10081fb2a4a28d432285371a2e367c7be809525960c743b1837116a107ee4e082b683d7303400041cf837202a40098065011e00344ba87790d9a08740e78093074e253400686f3298a0acc3df863f042a252a0e7c001049e212c02e86948373000400680a90026019404789750de612f4b3583ef02da024c1d3894d004626bc0c889c1159e2e5c6008bfd1d1606661b882a4832327045ff416da77e00020abc00107de1bcc1bd900880270004032808f001a25d442489ad015212d407380ef002604764e08c088027003437989af129a004c0a294c5042a3a2a009c9af129a5e1408e8e8b20460da400940ef8dae18c437987792466349c5ae81b908bd039e00086d70c6221241f784ab1ec65a3c0fd914f14f210a43da40a99dde0196000808f129a00344ba86f3157e02a440c806502ce02bc07387cd096a18c407789af2a5206440ab828d185e1c3400086f3096a03bc4d7865d09ea3d8cb4787e7261601fc65c8ed2817b043c1b48e35129617ec7d780bd13ae0c6c6504157935e20644a6882917262e6c5ce870d0cba043c0b640e78152039c414836481cf00040478abf125902be51d8000815300040478abf095e253400689750de602a45668bf318da2e940738b8702ae1e443e68bdb06d2066460e86c30092069461780c7187e356c057810f274a11ec3af8e8e834b1c3431f8e3512ae2234ace419980021f345ed80e7170e2afc3798849096a18c461780ef135e1c34a588c3f021e3c740b6c4f51b7e16320abc0a906c9039e00083f906ca081c146975709b261b494797551972))))) (q (q (q (ReplayFast.packedGroup 6 0x30c0644051908a0d6415386190dd2475c319402b80564a8c000802b129a001406e86f300a204e441f89bb01be00f44ba80b7254a0d7c4de834715aa30cc5c58bdf302e1c3462180e5131a10e404540e58e1a18fc720838281bf00041f58497242a4bf48a89323254a0784778405181ba1bcc015894d000a014406f835f12ea26f41a38c67186604ac5ef40df800a00ac06e80510de64a941af8975137a0d1c18a907318cd014606f80513001037e0008e8701be014c90a828507d64bf46b186f3275225d4b1d8511250e02840f3840d1809037e026980081bb00ac180404186e2602a015c001000a210c0158631008203744ba88f7073a02ac13a888f039624ec743803b251e5d5418182930952076c557911481bb010405340bdad1e0002054cfa30eea0612041c00104fe0fb44104041805618c4002804111ee0c1a020c00100560014022894d008200f4482891f13562fec6238d7b171e30dc5f1808318d626ec029806b0e1a043c32e84f51b7e2a8a045c437021e0da4665831b274a1024647930c80d70004421968f1ec601fc395806a81070da44a6850f008a30dc4a688ef12f6072c386917b10f63c7406d80d5317e56745ab406b8002210cb478f6300fe081448f804500be3da48c6803f06a2077202fc1ff0eea4452023c0012fb63e7c13840458002011c04d8984808300ac4a680051ce6004c66f868b008e54a401a89ab15ba2fec63c8bad1af62e3c61b8c6b1e9653f43dc980b046608b41b8895502262e0201ac0011ce6011c34583eb19be06ec7b18d6080573bbc000800501922bac0a8802b007a020c379402b800a03244218eef003b000447b83eb1ac638bc97e81e71d42518a009c00110860fac3108fc7310615ac2a480411cc5003600086191a290016002801d00560034009805e8057007401a800502de00340098063008a2a5c0e986b10de619140d3808b190200ac12a810f06d201aa045c1d30d621bcc32281a70da200ac12a810f06d201ac1878b1b2c12038a035c61d1295001600e801300c601140068a97000206ac0d388230de625d42118259000a02a41b482550d5e0f2202fc97505d900d600e8013001a01140d38063152e06ac13586f3009a01940c6818b009e09540b78c810069007600992a300be0074009800d011601ac9bc8025137a02f2052c0a5000102f6000894d0de631bc5fb8c331716308431f80bd188654acc4c9566817b000461986f312ea31d40d28bdf014b0fac076921480d726f40068013008a007402f808b00d600041f58497242a358c08f8b4301da36440ba8d9703c2093c7b5851d250e028c1998561035a26a2045c9bd001a004c0228065003a01ae4a686f317ee30cc5ef863f06d201aa02fc01300be4a8a036c6f3137a319c6198c2102220742034c63f1dd10196000820707f2125c5a18d9680bf004c00e8045001a01444de8013003a253400686f318ce31bc5fb8c33066e2f7a028c001129a1bcc1f5849712ea2d0c16784d3084e26f4619870d13190136000803d00860e1a00ec013003a4a8a01ac36900d90076000894d008a004c006803506aa26f451b801d009e30845c586c300a20fac24b92151ac625d45a1825b02060d1c6cb8d4703da232c0a58de300922ea200ec013137a00d4022800d003a008c0268001023e05d403e817e80a3000402786f317ee2f7c02683690116093c1fb87cf072a191462187790d8a5fac950404d98de2fdc5ef8b8b17520da413396091e7a40a46214035801a01144a6801300a226f401a804c809f000436980f707f2081c0b9829900ad013600086f318ce31bc5fb8bdf06d2421c62186c519fa5b14bf58131009a58c4626403580020114368803d0026321402f800d132e319c6378bf717be2e2c3db804f18861de48f38695006a14b411f89a880a3000464283eb092e48546b189751ea62d0c26c825b02060b3c73a984309a607b422b8355137a319c5c5817f18421b0c96887ff0aca052a022c013300100ae00081a7242a25d412d84230791008e6708000804300041fc80f7072a09447a995692a4214843884019a42a358c00080f71b1a51aa009c00d0de624644ba8013034e018c12c8023046e01943c8802101c600ac0e98051017a062c03483890316069c4ba8259003205bc30488cb11be2374379816f0c8a069c21981d303161b0c414897504b21efc3ff82fb2596096c1308751020604341df84dd008a157431486111dfa16f41ad406980921b0c41487bf04d632040df863f0ca61ea403482c906820294b238e9510e21fdc2d0856f1faa58ca05ec1d301c620a411b897504b21efc13589190de6265c31880dd109212d40b78c812a5235ec054804f06de0dc412a81d527b62c743ff87f90d0e096c4658103077e12949a44051802600ac0e981a70042038c41480650f22008c11b800d12ea09643df806304d62464379830f02ba01440c586c305ea1ea43298389037e00640b7843303aa057a028c15d061e074c0d380e3105208dc4ba82590f7e09ac48c86f3132e18c406e816f0c8a1ac4027978704aa0dbc1b881d527b6048c58e81bf0fba1a1c77086d104b6040c3a883bf094e58d2015c0130042038c00680650046069c4ba825900c600ac02882c50002062c414826b0de612f4b3581bf02de06640544051846e018c07383cb04a900ae00981a70042) (ReplayFast.packedGroup 6 0x1c6c0aa82ff184231d45d48b8b01ea116ca68888d0092461c087864506d205240a5868713a20c6c0d08b1882a700041fc86d307c5053e02086f30601051e00086770ce61f8c67641458082600207ac895111631d204fcbad10763092020c001000a00240158017107a25340208dcb00a226ac0648add17f6309463c8c370d72027c386863f0cba274c09984f702562634213843701762a6442a8be3128e1f1c598930d09ce167c59a409f800220f46e580510116015c05e8fa3025a03d46238d7b013e230422c8205022644543a893ee813f20f43f39485013d04ce43d89871f6d0146000808b107a18e400e805081eb022c41e876f16de03d404f86ff03122302096c0ef022104860f38e62819f1864bf98ec8815300041f5808b00ae20f40cd84550c321b6204fc83d0fce02f46b2877503fe02a4bdd807e8117000441e979a808300040028009107a02f4015980321de4c2c03f80f92336371c4d580410c720146144809f1a3637949334041800200c4877930b107a02f403f80f91b8e466cc0180c917f630945d68be3138a4a5c2ea820506d22e3c33b8c470382582c28c86451d46060412d852d1ebd00c600090ef261620f405e807f01f2371cc0180310e6219dc1c986730a320fe40c486df019e18643488d14802f20f405e84f120160e7a004c0172546002402880170de600ac0458527011a253456789c117ca2ac45fe8c07172e1ee4a7e8233045a3cac84d84f9025627b403b8b250081047e47b822681db27046038bff2ae62f32045c0050012005c77789c10259005e0048051011a00ac002801701165c24076811f137a30846338c330a0a1fd208fc6f3260226f41a38c67186655cc5ef408b8002005c00486f300a20234015894d000a0214293808b0f9a03b408f8e71024626bc099870d03de26340688427072e0e4c11483f92dbe048460d8b85034a2f62099cc31185a61ac5e84123800213a43e688f70ef20d2c00a95931d8e00fc099855702a5047e0b280ac81db00243798051011a00acad28be717d22fc4386982c811702344df80331856316c9348c18810b03640424017800200243798051005625340028017011603b40aa835f137a319c62186450ada04761f58497242a0d7477840ed802e6002045c01700121bcc028894d000a022c980835f137a319c62186450ad9022e0158017001200140aa9800802f00040048051011a00ac4a6800511ee046c0a280ed023a27143e684e91bca022c00b898d084e047c94b873b06ae436c6d792c3072219a409189a52965048e937934482432f741b48146823f00042748de50f9a271408d8527129a02340bb8369028e048409189a50f6207b426283930722034411491e1023d005e00084e91bca1f344e2811b0a4e02344a68e710de61c044c4817706d2051c7d780170242048c237849919f2106420b803f02f605e410d85eb193104863da81ed0241005e00084e91bca005c4d28930802f000498584e91bca23dc9a2975529d2005c2f2879f0cee0e2cbab41478de62e246209601230e11bc3a89344811700ac293894d00121bcc028808d17ce2fac5fa8bf101162f2c5bb8b950c8a1ee479594c30092602c84d84f9029605241b681a100ed047600089bf0de62bdc1ba84b3023a62647134145937e00ac00280090236149c3798051011a253404481b1212200cc1ba8ac51742316c60c87b929fa08b4c3582330c9a192c57a909b14e204ae38981d6824723dc9a297550f3e077a090c5270ce619bc06884f51e56047e60d8ba309422e1208ec03318b62f5c4af8c3a8237000404d82e0801300241804119a5aa00041f583bb1a721a7424a8ade8013029c028802b001226ac6358c252c7220c4a0a411380020fe421a820706a20d5c7b484d5007e07943ba81691e1e03ccad3411180020fac0d78f0f0eea1dc4c4b40f596de16e431785db0f6207fc8ee40ef80021dbc1f581af0f6207fc8c680ef1d9261b42d6915e81df4d4456d400980a2119400440dd8002211404d83f70d92282407b8af308d65b9c3c540098002014401580dd01da03bc29389ab019230946238009282a271439284f5171e19dc02480d1094205240f68103021e3da47318be281df0004002884506b2026c064893d2c2608f2076c00102a22714a7a40dd800203244e280c30ede1c94362913f1a4a0822045cbf523c22fc2028c05112ea029a028c71b12f600ac4a6897500a203b400080dd11464c2c55b8051000a25d4477897b0056022c07c874f233603244d5873b17f630945d68c4717c62e3c32291871d460da4b0587510a5a096ca84892b10210376028897512f600ac4a680dd01db02b4072c9ab01bf30dcb1c853d188d03760008051000a25d4257897b0056022c06e80c9137e26ac4e28bfb184a2eb46238be3171e53d432283691e36043c9d280490ebe469c18d8e8481bb0014045805112ea032400083eb1ea623bc4e281af1eb653a486d946b05ba01fc04c85b110f1022e000884506310146028897512f600ac4a689ab186e3094b1c863f0e1a38f201bc70d006d0146000897500a22adc45280f90baa0322028c005005625d404580c90002014406e87372615037600088ef0d8a014494b835721b61d243cc8e4518990146000805111de1b14284913f0cde41d443c832b21f6205c9b890bf0132177417e82da8117)) (q (ReplayFast.packedGroup 6 0x253400183c10186050c0f0819524b212c44d58c7318d658e43504025a336130469c401d80024c2cafc807e802f2ddc1ea8bca80272e841e98bd680132f5c1ea8b82800b2e841f48b8280070014004806300261bcc00b816f00062a5cc0084af0f2225d4012818b0d5a0074015825506d2057c071802f03a60124087831b211e4e94747402f800225d4012818b0d5a00740af80e3005609541b481ab04b21bcc322826b07f2081c0a98c81037e3df43e387c5211e603c017811515fa053a017c3a51bd211bc3a88ac3121a26a2015d30102390096000897504b21bcc322826b009a074c00e8139137632040df811d04aa0da46778e35025900763798645061e0ed44a5836900820952001c0130de6002400b816f0c8a001403188f7003a062c01282371dde000c31c883d2ef6096c13788f7173e567c74484a7075a4172001c02d00021ab44ba825912321bcc322899704d61fc4187815d076a20c47be837106d20dbc12a82ff173e1f544f487d3211e038c1148233037e140c27c97fb166201dc4ef81d3085a07c4541804901aa052c001841a804b009431c8051050a04ea012c97504b20574c3580f504a9007600e82371dde02ac1ce803b0106074ca198254803b000442188f7003a095401e81d30d62009427481cb1d624b4c65c4025818a1bca00bc00500261bcc004806304d625d412c8017152e60040d584af0f221de4657818b02aa063441b8c81037e05940e9863f214a0574052825506d217ec71a8faf15ea2bf450c815f01c60124012810302161a74296856f1236185c0a240258292052c06d81c6802f0004009800512ea002403188f715d6005c11b8eef023e0d2c0128639107a03ecbbd83312fda064c07f4025823e09541b486f3061e0ed44a5863f16c640a40df4017805a0024002801315d6062c48c897504b21bcc031826b095e021404480e30246095409d883b03460da4187815d076a1afcc05863f037e04c401481d30092058412b859f0eaa097a009c0010012018c13580050602029c0ce80c9005605bc009818b0d5a009400b8259005e095415f836900d604143b089c5190206fc7be87c70f8a1d944cf86ed301e3bb465f406b86d2062c0458057107a02f40b786ad04d600c47d18c8107be545c0e98cef1c6a044c7c591a3084e045c234402f800a004c180800900c6029c0ce80c90056009400b8465005d0096000802d02de062c356826b061e0574012825506d2545c7c581d3022a27140df83df07ea252c6ef8663165a06a4b414025800205bc0c586ad061e057441883eb26d6038c02b8025075619143b0908f23be62fc835810300be074c02483130219017e00089c5040e06fc0b480d103dd0096000936b01c60fac0b7818b0d5a017c4e2872503a63d6c0248b0f01a21284012814880bf0c3c0b781bf02220fd43808dde80270004004802b02de03240ce80a706020014022837d00260ef401a81d300d60ecc12a4013800200240158301014e0324002819d00c6004c12a803d06d204ba009c15d008a0f7c1be81bf190205bc1358e730d16004c071827703a60964c05837106de00a46e78b8100be04dc3878a7080bf1c0434580451086017c2b5402b801206744da80c9014e0c0403180050056095415f80cf107a005c0458b6f08ca000448f818b0116038c41d883d017a01bc018876f00ea3e8c6e58ce503a6003411480490a5a15bc151861306720c5c49e40cf923e062c037836912320674135830f02ba20c49068f8b04b6040c06780dd01c6015c131817103a63dc4083804901de06fc1fa863f0406252c9008b0714cd03be36286970d321d44296899f0ade17c42e440dd8002062c0ae8831061e21141fb915d21f64f44114825900aa03740db40cf8002057448f818b0cf61dbc104869d08761b3429681bf03a601541fa883501c60fdc9e8406f80021ae436181bf138a074a015c001123e062c0a683eb00aa01bc071883b005620f4067402b923e053402a806f01c6030c9bc81d3037e32040c5815d07ea20d429680ef03de080c06d802a81df000407789210e4e3e8c3d2930b06ae058a0a7c8d3028b2bc459a833f04c662ea09dc001107a022c02898671b96092446088b315cd04b61b48ccb230e17ec23d8e0e81f7000447b883d2fda5decbc8824f2ef21e04460805d0bce4d02020d301008103d600083eb092e358c9a287cd25fa040c22540d5881e21b418f8e0711d9010600086f31ac604740818db1034500be41e80bd006226d40d18fa3025900ae1fa818b02ba0c3c48c826b03a6015406a806f01c648045328a67165a00bc54c82f11f81009608181ed1ed2398a004c001000a00ac0048025014e4a8c77789c1107a23dcbbd80fb0bf2047c09d959e804b0024015894d000a0104012814506020d7c4de871b068e1bcc56a8c330e1a03d4734800118662b540b286f3129a376408e8bdf029e46c45c580d1255103d601686f30c7e253417f80f529a222341b48e351f5e252c598947482cb4de40c680ac82bf0004420979a829f308463a81a518650096000802b008200240029803129a05140a980b7029e1e44257802506020d7c4de8155023a04ac6108ba91716310c5ef8049230e043c9d283690ebe0c6c0a589ef143e071a08ec11d00010096000802d001205140a98005016e00ac0209803004a053c180835f137a) (ReplayFast.packedGroup 6 0x1bcc00183d506d2421c5bf40658002000c008805f003a0f047a9809d00fa26fc00486c50ef25ef2007c003078200740078101061e0044379836506f20dd4019808315ed003e00780008023000400e80030782358c00880652d02000400e8011260215f4642921504b6487424b83550e360ac41a388cb1a8d0196000809d00fa000c1e08f53003a00446b1810326020a4437980650162074c0d3816f0d621914343843302fe03aa058c00100ca007498080110afa027403e800307823d4c6b181030de625ac4de9801188605fc32294090d0d0196000801d092e1452008c001003a000c1e0849716d6358cacd801100ca6002008c001243a3a4401f8043096e02c455f80111b6614ac79f401d803a0c02016c02d17fd02965cc83d3179d0246ab58b9a81172f7c1e98ba880f300040ba80792ad102165c583e91751005e00b8002806b26f453a402f883e22a200ec0a7003a00d40428002803b00bc01a801d00060f04064808b1cee26ac02f408b80020d644228043138a613c251930b0c5e3b64b24918d03d23c3a044c3d5179d00be01a8003005e0216c6389ab00f7038c1e98254805f000400e8003078221140458359005e032448f805506ee035c161893b127a016c477918d04da36bcc0d405f84aa0f540e9402f806a000c1e0802f019100d60538001003a000c1e080c9035e01dc048805f107a02f401a807b00fe23046e089331e1e23e4090918c80bf0244640801d00060f04064807726d6017c0ce8051186e1a2c04289d901bd017e00e800326d60224048801d019226ac00081bf0d160fd400183c100ee05bc04289af08aa23e4051936b00ae02b464081af00be198c6ef80d10e023c3c7508d9928d50286bfb805e8123000400e800301924dac4e28051011326ac0384077800203f4061807709de028447c85570eee3ed46cc811880ef21149c483590d1901c607183e903a5007600e80a680d708dc1e7825480cf0f040b64063974a0f946044039a5c21a94bca802d87ca2e6a015cb8507ce301a012c23707ca038a00ec00100060f0400e81a70056074c1f483d501c6095455f815d103a00b40c586c30192000455f81a7033a062c01281bf06b207840d7815d0072096419e825b057608a41d1403991ea24e443d8afe804b030c0b78f0d0002027439b86d501860d640f0816b0f3e00e48b7803f0b5a1bfc0658024807304d48ff92872a26175c37f402d800200740d380030056074c1f480e3157e05743db881d07aa09541ac8441033a018c13583c1019207844c297db10f6232c47a8259005a06fc35e803902de0f7c69687b700d61da4666806680d71edc341853b0a72019e4a587d310d60dc41b785a280734964258402d80ce0002015c001003a018c00183c1005609541e980e3157e03244e2802f07be113a015c01d034e000c1e080630056062c0ce80c9029a02142d3816e8057000409e81a704d600f40be830f02ba1edc06489c5078655fc01c8085037e05bc1be83df0ea21c041d4802d129645ec870837106de038200ec003003a01dc001801d005601aa00fc001035e1b4400f92970e6e115cc36943723362a34122866d2f7e026200fc00121d601c400f8f351c464c2ca0f919a8057000406481af011200740158003078227141038091014a01ec4608175135631cc6238c25186e03142f187ef01760e3cbbb8cd0818b1ec43a88afa814b02b44a680e481230004044802b019227144d78207003a253400183c11a4e02bc01c87510e0226ac6398add17f6311c6358c370f6e1a941d48091014a17040558437068502ae4a6898c814b0004103845f01e6355c668409180721c041038d270ea2253444c88970685022600e8003011201da01dc001138a0d441ab803b1f4658540894089803a032400183c100d6021600081af040e4f4c01d87b10e4e3e8c9858357086900ee3b882aa803b000401d801d157e00ac4a689ab18e62fec5f18c4718d6020e1b4908680eb2e1c1ea8bda807701d4001801d007501d6000801d005603244a68003078200f44e2984f0946116498587270c5e3c3c3ba84ad28862adc4d58d08803b000455f8359005603244a680030782050c0f0801d00ea26ac6398add17f6311c6358b8f0f6e191440e86b1010630dc57f8c252fb6261446588f518f209b48f480851c8d020e0008c73157e31ac0d783c10daa3d4c3688c25249e00046398b8f157e31ac3228359119624e455b8c7911ba237c29b86b10f6e252c106836f021a1a1a03ac001157e03241ac8143008627144d58c7318d6309457f8c36803b000455f80c906b2050c4a689ab18e631ac3db881d010630dc00e911d1849007600080c9005626ac1ac800307820784bed88f518f2232c4a68abf028631cc6238c6b010630dc6bd8075171e1ac440e87b717f62b7400e80858b8225344aa894b10da13fc1b8836f05922bd404840838002000c1e0807506b2078439286d5013a05ac3cf8003078220749688cf109ea08a433b82bb019609ec7bd86fe803b06d400e407580020d6410384a302d61c9c985402b800600ac03a80779356631a03ac02b0192000c0a6806b935601465d683e9171d00ae0648003078200ac017803a80832f441ea8b7c805f00043668207309e128c01781e9095a4c2c31783a121cd00ee4d58e76805f00047a184a28057000455f83590192))) (q (q (ReplayFast.packedGroup 6 0x84a0a8dd709ea14b400d80810da25f5a00dc00700061b14110866f253e018434d400b814e1a7c0028009000e02340298003135603245c786b10d86311c61280d300ca05fc11080192fae19d42a3854b00ce123400d800a8097012c61b4091800e633c61b4081800e2eb45c78c4701023092047c00703e630ec3b08c60811b023c053800312f2002473a800300da08a4046830f1356214a047c97900050236004808c800f000c4bc800680032504000408b84f20002044cccf0001021611e80008107064c000407ba336000203ccdc7000101d6a05800080db0b44000406ba86a0002034d86d0001019e04c800080cb4f7400040639b96000202fc9050001017604d800080af5e44000404f816e0002026c4510001010e91e800080834b54000403d9dfe000201dceeb000100e695f8000806f481c00040359c660002019d159000100be1918000805b3d4c000402b888e0002013ce43000100961f58000804703e40004021872e000200ec393000100662248000802f0e34000401584920002009c24f000100461fb8000801f00048ac8e9f2501001e053800312f20c04000800f033a000caa381bf000e0fe48b384490726335c074851701a2320445980af1c6e0014236820709aa53342478fc30905003e1808001000e0fe4001916708920e4c66b80e90a2e0344aa388b30192081c31794cd09aa02e424785ab1f8617a44d5870110ad001e001800712f20c02004c97d0005001e00080032a8e0fe4224800712f200440ce815d0012015c0078013040e10d4a6684d5091e3f0c0b780a10075004e0c5843d000900460008003000e25e4aa38c8107f211240048057001e03241038435299a13542478fc301ca00ea007c0010006551c2249417015a081c0b894cd024e3f0a004c001000625e401e8d130191001e000800307f211242518ed4800b25fc001c003000a001c28593050012025454b4009800a003c0048a96801f001c0028003046e0f9c0e94009803a0014003800912ea0234001802b26061ee418786f301262704558800f17fd002600e8003000a001c01593050a16002402a8325106227047778b9f03ea3022004c0010006001c002801d260a142c777820f0c620a4cafc830930bd001e0028a970002005400e8003000a002400883c1000e3244009803925c21bcc012802d13823bbc5fe815b00c646c4068931b2eee460200ac0090006001c0028c91004a039ca6a4013a0120002008c001000600140048c91000e12f47774009800a2a5c00380670005001e0018005000e0094187801d0de625d40598009005a024c4e08acf1562301c3dc800f8e1a18fc095898d129610dc1b8836f081623cc98640098006001c0028c9104263bba003c00300120014035801d0de625d4afe800701da024a003c0010012000c002806b011a001c18780f70da64c743398d510e0239a2004c009000a2a5a004c001000e27fc14c8009015a007437989af00060f044ba8b9f1cea5d2c007815d011e06fa007c005011a0e9c4e08c0717fe2bfc5fe4009800e00740028473152d001e777800580020074003800300123d4403880050f9a26f404240058006001c0048071137e0012004c001000e007437980030012003c03d8d63070e055c0818010801f001c0018017001e26f4045400f8002003c1038003000e004c00b8091007a029435c801d0de618fc00483c1002a04ec66983d317a62f6c8d880d119a2040c71c400f8006001c00780178002001c00e838730020004003801d070e00240ab8151002605f40548db30ea226fc57b8365185637e460c4013800225340048007003a1bcc00183c101ee008c0a980272636005cac1801321220f4c5ce864513922ea44ba813b0211005e0008027004603dc6b1921500f20084acd8521028e176427988090516028c2af40098002001c00e86f30006002403d8d63070e040c0948011834636c40b740098002000c0038009003a00441c38091009a0294293830f12ea02cc66983d317b25bcc5ee4011800e000c0079801000200746b1812902a2485400480070de6000c4ba8db301663bec008828528d603444df91b118550046000801d0de6485401b800700060f047b58391084e02aa004c001000e0074004803d009e001c00e80090006003e4df80128013006400040078002000c008800700be002455f80348013000c008800700be00d400e80090006001c008818f00be003c020897501b21e54046807515fe02245bd40098006001c008805f137e0022003c001001e004400e8043002e00cc02e802f035660040c6815f0002010c0d384331c2e001a017c03302be0004007801d0de6005c0218011006601940c689af02ca32041af89bd18662f7c38683690002093c3e7802f1fe90176000824f00862064b898c970fd20174672841f0bca1e3c985807f2d960d4c24d8dcc80cb005cc0040338002005c021800f19020074b84803302ba06fc1fa8975059e0ed43e940338002010c00b800f00da007200bc0010086003c00e86f303922afca0b801702ba06fc0c583350345005ea0b801d0de600dc4df8033185601a460c400f80020044001800f12c62afc00b400f80220074001800f0236005c00e800f02360404c004017806a017a007c30f002200740018975001e01d402f8017031e207403289bf001206cc94b8177003a) (ReplayFast.packedGroup 5 0x12d40638255031605bc70e897e801700040038003129a26ac053830101922b745c780190056014c5d68011186e02440058c73003620f44be8be318f20014386863f236219740998e3501a213d44c680210452007461282eb12ad007648f8aa31952311a005c9ab000e000400180a7005601444a68301019200440488c37175a00645c780050e1a18fc8d880bb0cba03445f184f50042099c114963d184a2124043905718f230dc56e8c471af6002a008c00300562eb40038b8f096a0074018897d0021007625a8c25038a31cc06398a88037000c00c8007004a00bc03d8037012e284a008c9bf0006057c00c883d21de02f403f802f0046008400682f9011e1f946a2400d803220f405e90ef00fe008c03c802f02be00345b782df0106061c021400b80b20492000c00312f2029c180800b00120964008819d000e00040df815d061e000c00d80050c7e0074071980b1b9e00a400f8255009600945098f5b0081007e0058001037e18fc3c88919000e074c35e815d04d60c3c1b5836d059a2e040b7870f123e2d5c54c9203031500760058001037e0ed4001801902ba011c042818b10f6447200dc00b00b60672008c00300320004003830101920044012848b005e01a4044801d00fa537c01a40118016069c180800904b2067419d80c9000205741878007016a0bcc12d801106b20aec11481b719e221ec4c24001800625e4180800312f2029c002801f0016001c0e9800312f2006c0ce80e300e2000412a80c9008a062c037803b0092000c00c86c50442142401f94cd03da052c250810301a21a5cb03913e8003000c000805c803f000c00f802d92f2029a00fc00312f2001400581a70012067402f802d05e6001c0d3819d005a014c0618025003e04fa016c79100060044026806d005a05fc060818b0b4e10ea02fc00b00b726d40d1403b859a05ba005c00312f2002c18780071356029c18080c918d62b745c7800918f2001402d805f186e1c3431f803b175a53f4119822d02b246c201dcc3718d631e43dc800300320044023803b1849016e63c80030032001c5c78045003630945d680510d860124a7e822900d600845f180d10292128408781ed188e533402d82210d8a4a8202ec00700060064012806b0916284c653903a80030064017802500d6122c50980f1194e109400080cc8097009403b401b8006006402e80848017000c4bc83010036002c0028009011a0c3c003804b0e1a18fc4d58bad18d62b745c78c792f0e53f410b8233170202fc8d8401b801626ac048400b814e002c00289190012001c0468053000600644df89ab01922eb46358c7300a231e4a7e822900d6)) (q (ReplayFast.packedGroup 4 0x3d8c03f80030066008c0088007080600f403a40058002206400e800b017a3d8c03f800300660084003804f0022014c00280c90c6208140cb94cd00ea26ac61b870d0012003403c40098012000440c801d001602f47b1807f000600cc0118011030e0a240fb92d70919008e00e80210006006c01640218006002c00e8001002204e400fc9791356027a00ec00312f2004400089ab1e95004600189790021005e00180130016015c01385e50072001c09c805501150046180800312f2004400b80028023000c4bc80a7000200444d590608023000c0058019008e0322005c00312f2002c00080030022069c41480e3002f00ac0534011814e002c0008003005626acc668c72801b000440c80d1002e050427a87ec8017000c4bc800b135601cc000400b8002057440e81a68003000c4bc8301001600340088001003a029c41e80bd000e09540e9819d00060064015897d01c6001416689b502de068c30c8b6f123e1234672818b00c608a40fb8f4d08ea061c19c918d118224d200ec00b033a00744db8236803b002c008819d0002000c015823a80230004006801b014d0036053800100220c04001802b003204e4003883d21de25f405e807f001a008c17c80210fca19d433b873b0dbd0046053800b034e067400381d30002000c14a8301038a) (q (ReplayFast.packedGroup 3 0x1c00088190016001400481ab070a20e402780e3037a004c01380170bca00e427a8c81037e0344687897e8013000c4bc80a7000a002c0008819000600644bc819d001200ac05e80e31076062c09c8f63003601fc4da81a3040a53340069883076212341438183084a248c1959280801b00240008819001602f400280030056038c41d818b1ec601fc00c800700a604e44bc819d003626d40d18631032e01d410294cd1fae3d6400a8dc50986061c0074009800a000c0058979033a0064000827702ba20c40c5804700b500160018979060200140088001003e000a002c003001225e400240098002206400e800b017a) (ReplayFast.packedGroup 0 0x6))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438095 : (runProg 6 (evenMask 217) (s2438095,get4 s2438095 0) p2438095).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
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
  intro h59 h60 h64 h125 h188
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u125 Z3105 125)
  have u128 := (R u64 Z3264 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438095 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z2619 u59 59) u179 179),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z777,Z3412,Z777,Z777⟩,⟨(R Z1425 u124 124),Z4092,(R Z1425 u124 124),(R Z1425 u124 124)⟩,(R u71 Z1993 71)⟩,⟨⟨(R u7 Z285 7),Z2756,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z935,Z3823,Z935,Z935⟩,Z1549,Z2185⟩,⟨⟨Z473,Z2843,Z473,Z473⟩,⟨(R u70 Z1097 70),Z3955,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1704,Z2329⟩,⟨⟨Z607,(R u125 Z3155 125),Z607,Z607⟩,⟨(R Z1292 u154 154),Z4023,(R Z1292 u154 154),(R Z1292 u154 154)⟩,Z1835,Z2420⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2651,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z821 65),Z3488,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R u125 Z1469 125),Z4109,(R u125 Z1469 125),(R u125 Z1469 125)⟩,Z2038⟩,⟨⟨(R u71 Z312 71),Z2781,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z976 u148 148),Z3905,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1573,Z2224⟩,⟨⟨Z503,Z2888,Z503,Z503⟩,⟨(R Z1132 u151 151),Z3971,(R Z1132 u151 151),(R Z1132 u151 151)⟩,Z1736,Z2353⟩,⟨⟨(R u6 Z644 6),(R u125 Z3251 125),(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1339,Z4040,Z1339,Z1339⟩,Z1869,Z2470⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2677,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z873,Z3548,Z873,Z873⟩,⟨Z1500,Z4127,Z1500,Z1500⟩,(R u57 Z2072 57)⟩,⟨⟨(R u1 Z377 1),Z2801,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1002,Z3921,Z1002,Z1002⟩,Z1616,(R u60 Z2242 60)⟩,⟨⟨Z533,(R u57 Z2917 57),Z533,Z533⟩,⟨Z1174,Z3989,Z1174,Z1174⟩,Z1770,Z2372⟩,⟨⟨Z682,(R u64 (R u60 Z3277 60) 64),Z682,Z682⟩,⟨Z1375,Z4057,Z1375,Z1375⟩,Z1905,(R u57 Z2502 57)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2707,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z902,Z3666,Z902,Z902⟩,⟨Z1525,Z4146,Z1525,Z1525⟩,(R Z2140 u170 170)⟩,⟨⟨Z442,Z2820,Z442,Z442⟩,⟨(R Z1054 u69 69),Z3939,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1647 1),(R Z2275 u124 124)⟩,⟨⟨Z566,(R u64 (R u60 Z3063 60) 64),Z566,Z566⟩,⟨(R u57 Z1220 57),Z4005,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1798,Z2394⟩,⟨⟨(R u71 Z726 71),Z3327,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u60 Z1391 60),Z4075,(R u60 Z1391 60),(R u60 Z1391 60)⟩,(R u70 Z1947 70),Z2580⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2630,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z786,Z3422,Z786,Z786⟩,⟨Z1431,Z4096,Z1431,Z1431⟩,(R u71 Z2000 71)⟩,⟨⟨(R u7 Z294 7),Z2760,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z945,Z3866,Z945,Z945⟩,Z1559,(R (R Z2195 u59 59) u171 171)⟩,⟨⟨Z478,Z2847,Z478,Z478⟩,⟨(R u70 Z1103 70),Z3959,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1715,Z2333⟩,⟨⟨Z613,(R u64 Z3174 64),Z613,Z613⟩,⟨Z1306,Z4027,Z1306,Z1306⟩,Z1841,Z2430⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u60 Z2656 60),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z845,Z3498,Z845,Z845⟩,⟨Z1482,Z4114,Z1482,Z1482⟩,Z2045⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2785,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z980,Z3909,Z980,Z980⟩,Z1581,Z2228⟩,⟨⟨Z510,Z2895,Z510,Z510⟩,⟨(R u71 Z1146 71),Z3977,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1744,Z2358⟩,⟨⟨(R u6 Z651 6),(R (R Z3262 u123 123) u128 128),(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R Z1347 u59 59) u155 155),Z4044,(R (R Z1347 u59 59) u155 155),(R (R Z1347 u59 59) u155 155)⟩,(R Z1877 u5 5),Z2479⟩⟩,⟨⟨⟨Z161,Z2685,Z161,Z161⟩,⟨Z880,Z3602,Z880,Z880⟩,⟨Z1508,Z4132,Z1508,Z1508⟩,(R u57 Z2080 57)⟩,⟨⟨(R u65 Z396 65),Z2805,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1013,Z3925,Z1013,Z1013⟩,Z1624,Z2253⟩,⟨⟨(R Z551 u140 140),(R u57 Z2928 57),(R Z551 u140 140),(R Z551 u140 140)⟩,⟨Z1191,Z3993,Z1191,Z1191⟩,Z1775,Z2378⟩,⟨⟨(R u7 Z695 7),(R u64 (R u60 Z3281 60) 64),(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u60 Z1379 60),Z4062,(R u60 Z1379 60),(R u60 Z1379 60)⟩,(R u6 Z1918 6),Z2541⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2719,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z913,Z3691,Z913,Z913⟩,⟨Z1530,Z4151,Z1530,Z1530⟩,Z2156⟩,⟨⟨Z450,Z2829,Z450,Z450⟩,⟨(R u6 Z1069 6),Z3943,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1658 1),Z2285⟩,⟨⟨Z574,(R u64 (R u60 Z3070 60) 64),Z574,Z574⟩,⟨(R u57 Z1229 57),Z4011,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1821 u164 164),Z2399⟩,⟨⟨(R u71 Z732 71),Z3372,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R u60 Z1395 60),Z4079,(R u60 Z1395 60),(R u60 Z1395 60)⟩,Z1952,(R (R Z2589 u113 113) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2643 u113 113),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z792,Z3441,Z792,Z792⟩,⟨Z1440,Z4101,Z1440,Z1440⟩,Z2005⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2765,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z951,Z3897,Z951,Z951⟩,Z1564,Z2205⟩,⟨⟨Z486,Z2854,Z486,Z486⟩,⟨(R u7 Z1118 7),Z3963,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1721,Z2337⟩,⟨⟨(R Z628 u69 69),(R u125 Z3193 125),(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4032,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1848,Z2435⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u60 Z2661 60),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z856,Z3505,Z856,Z856⟩,⟨Z1486,Z4118,Z1486,Z1486⟩,Z2054⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2790,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z985,Z3913,Z985,Z985⟩,Z1590,(R u60 Z2233 60)⟩,⟨⟨Z519,Z2904,Z519,Z519⟩,⟨(R u71 Z1153 71),Z3981,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1749,Z2362⟩,⟨⟨(R u70 Z667 70),(R u64 Z3268 64),(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1356,Z4049,Z1356,Z1356⟩,Z1884,(R Z2485 u128 128)⟩⟩,⟨⟨⟨Z187,(R Z2694 u124 124),Z187,Z187⟩,⟨Z889,Z3637,Z889,Z889⟩,⟨Z1512,Z4136,Z1512,Z1512⟩,Z2117⟩,⟨⟨Z421,Z2809,Z421,Z421⟩,⟨(R Z1027 u5 5),Z3929,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1634,Z2260⟩,⟨⟨Z555,(R u60 (R u57 Z2949 57) 60),Z555,Z555⟩,⟨Z1198,Z3997,Z1198,Z1198⟩,Z1783,Z2382⟩,⟨⟨(R u7 Z704 7),Z3318,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1383,Z4066,Z1383,Z1383⟩,(R u6 Z1924 6),Z2560⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z2725 u61 61) u181 181),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z922,Z3749,Z922,Z922⟩,⟨Z1535,Z4156,Z1535,Z1535⟩,(R Z2165 u105 105)⟩,⟨⟨Z457,Z2834,Z457,Z457⟩,⟨(R u6 Z1076 6),Z3947,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1679 65),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z578,(R u125 (R u121 Z3137 121) 125),Z578,Z578⟩,⟨(R u57 Z1235 57),Z4015,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1825 u164 164),Z2410⟩,⟨⟨Z751,Z3378,Z751,Z751⟩,⟨Z1406,Z4083,Z1406,Z1406⟩,(R u7 Z1968 7),Z2594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2647,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z802 1),Z3469,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨(R (R Z1451 u61 61) u157 157),Z4105,(R (R Z1451 u61 61) u157 157),(R (R Z1451 u61 61) u157 157)⟩,Z2019⟩,⟨⟨(R u71 Z308 71),Z2771,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z972 u148 148),Z3901,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1569,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨Z495,Z2859,Z495,Z495⟩,⟨(R u7 Z1126 7),Z3967,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1727,Z2342⟩,⟨⟨Z633,(R u64 Z3219 64),Z633,Z633⟩,⟨(R Z1321 u122 122),Z4036,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1852,Z2463⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u60 Z2665 60),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z866,Z3524,Z866,Z866⟩,⟨Z1491,Z4123,Z1491,Z1491⟩,Z2062⟩,⟨⟨Z368,Z2794,Z368,Z368⟩,⟨Z998,Z3917,Z998,Z998⟩,(R u64 Z1607 64),(R u60 Z2237 60)⟩,⟨⟨Z525,(R Z2909 u128 128),Z525,Z525⟩,⟨Z1163,Z3985,Z1163,Z1163⟩,Z1760,Z2367⟩,⟨⟨(R u70 Z674 70),(R u64 Z3272 64),(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4053,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R Z1901 u69 69),(R u57 Z2493 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z2699 u124 124),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z897,Z3647,Z897,Z897⟩,⟨Z1519,Z4141,Z1519,Z1519⟩,Z2126⟩,⟨⟨Z433,Z2813,Z433,Z433⟩,⟨Z1037,Z3935,Z1037,Z1037⟩,(R Z1638 u128 128),(R Z2270 u124 124)⟩,⟨⟨Z562,(R u57 Z2953 57),Z562,Z562⟩,⟨Z1207,Z4001,Z1207,Z1207⟩,Z1794,Z2386⟩,⟨⟨(R u71 Z717 71),Z3322,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1387,Z4070,Z1387,Z1387⟩,(R u70 Z1940 70),(R Z2565 u178 178)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z2749 u113 113),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z928,Z3813,Z928,Z928⟩,⟨Z1541,Z4161,Z1541,Z1541⟩,(R Z2169 u122 122)⟩,⟨⟨Z466,Z2838,Z466,Z466⟩,⟨(R u70 Z1089 70),Z3951,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1696,(R u125 Z2305 125)⟩,⟨⟨Z596,(R u125 (R u121 Z3144 121) 125),Z596,Z596⟩,⟨Z1277,Z4019,Z1277,Z1277⟩,Z1830,Z2414⟩,⟨⟨Z769,Z3385,Z769,Z769⟩,⟨Z1413,Z4088,Z1413,Z1413⟩,(R u7 Z1978 7),(R (R Z2615 u59 59) u179 179)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z2620 u59 59) u179 179),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z778,Z3413,Z778,Z778⟩,⟨(R Z1426 u124 124),Z4093,(R Z1426 u124 124),(R Z1426 u124 124)⟩,(R u71 Z1994 71)⟩,⟨⟨(R u7 Z286 7),Z2757,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z937,Z3824,Z937,Z937⟩,Z1550,(R (R Z2191 u59 59) u171 171)⟩,⟨⟨Z474,Z2844,Z474,Z474⟩,⟨(R u70 Z1099 70),Z3956,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1705,Z2330⟩,⟨⟨Z609,Z3158,Z609,Z609⟩,⟨(R Z1293 u154 154),Z4024,(R Z1293 u154 154),(R Z1293 u154 154)⟩,Z1836,Z2421⟩⟩,⟨⟨⟨Z35,(R u60 Z2652 60),Z35,Z35⟩,⟨(R u65 Z824 65),Z3489,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R u125 Z1470 125),Z4111,(R u125 Z1470 125),(R u125 Z1470 125)⟩,Z2039⟩,⟨⟨(R u71 Z313 71),Z2782,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z977 u148 148),Z3906,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1576,Z2225⟩,⟨⟨Z504,Z2889,Z504,Z504⟩,⟨(R u71 Z1139 71),Z3972,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1741,Z2355⟩,⟨⟨(R u6 Z647 6),(R u125 Z3252 125),(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R Z1344 u59 59) u155 155),Z4041,(R (R Z1344 u59 59) u155 155),(R (R Z1344 u59 59) u155 155)⟩,(R Z1874 u5 5),Z2472⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2679,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z875,Z3550,Z875,Z875⟩,⟨Z1502,Z4128,Z1502,Z1502⟩,(R u57 Z2074 57)⟩,⟨⟨(R u1 Z379 1),Z2802,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1003,Z3922,Z1003,Z1003⟩,Z1618,(R u60 Z2243 60)⟩,⟨⟨Z534,(R u57 Z2918 57),Z534,Z534⟩,⟨Z1181,Z3990,Z1181,Z1181⟩,Z1772,Z2374⟩,⟨⟨Z686,(R u64 Z3278 64),Z686,Z686⟩,⟨Z1376,Z4058,Z1376,Z1376⟩,(R u6 Z1912 6),(R u57 Z2503 57)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2710,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z903,Z3670,Z903,Z903⟩,⟨Z1526,Z4147,Z1526,Z1526⟩,(R Z2141 u170 170)⟩,⟨⟨Z443,Z2821,Z443,Z443⟩,⟨(R Z1056 u69 69),Z3940,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1649 1),Z2276⟩,⟨⟨Z569,(R u64 (R u60 Z3064 60) 64),Z569,Z569⟩,⟨(R u57 Z1223 57),Z4006,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1799,Z2395⟩,⟨⟨(R u71 Z727 71),Z3328,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1392,Z4076,Z1392,Z1392⟩,(R u70 Z1949 70),Z2583⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2639,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z787,Z3424,Z787,Z787⟩,⟨Z1434,Z4097,Z1434,Z1434⟩,(R u71 Z2002 71)⟩,⟨⟨(R u7 Z295 7),Z2761,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z947,Z3868,Z947,Z947⟩,Z1561,(R (R Z2196 u59 59) u171 171)⟩,⟨⟨Z480,Z2849,Z480,Z480⟩,⟨Z1105,Z3960,Z1105,Z1105⟩,Z1716,Z2334⟩,⟨⟨Z618,Z3178,Z618,Z618⟩,⟨Z1307,Z4028,Z1307,Z1307⟩,Z1842,Z2432⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2657,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z847,Z3500,Z847,Z847⟩,⟨Z1483,Z4115,Z1483,Z1483⟩,Z2048⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2786,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z981,Z3910,Z981,Z981⟩,Z1584,(R u60 Z2229 60)⟩,⟨⟨Z512,Z2897,Z512,Z512⟩,⟨(R u71 Z1148 71),Z3978,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1745,Z2359⟩,⟨⟨(R u6 Z653 6),(R u64 (R u60 Z3265 60) 64),(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R (R Z1348 u59 59) u155 155),Z4046,(R (R Z1348 u59 59) u155 155),(R (R Z1348 u59 59) u155 155)⟩,Z1879,(R Z2482 u128 128)⟩⟩,⟨⟨⟨Z162,Z2686,Z162,Z162⟩,⟨Z882,Z3611,Z882,Z882⟩,⟨Z1509,Z4133,Z1509,Z1509⟩,(R u57 Z2081 57)⟩,⟨⟨(R u65 Z399 65),Z2806,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1019,Z3926,Z1019,Z1019⟩,Z1625,Z2254⟩,⟨⟨(R Z552 u140 140),(R (R (R (R u57 Z2929 57) u59 59) u61 61) u185 185),(R Z552 u140 140),(R Z552 u140 140)⟩,⟨Z1193,Z3994,Z1193,Z1193⟩,Z1777,Z2379⟩,⟨⟨(R u7 Z697 7),(R u64 (R u60 Z3282 60) 64),(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1380,Z4063,Z1380,Z1380⟩,(R u6 Z1920 6),Z2547⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z2721 u61 61) u181 181),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z916,Z3696,Z916,Z916⟩,⟨Z1531,Z4152,Z1531,Z1531⟩,Z2158⟩,⟨⟨Z451,Z2830,Z451,Z451⟩,⟨(R u6 Z1071 6),Z3944,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1661 u161 161),Z2289⟩,⟨⟨Z575,(R u64 (R u60 Z3071 60) 64),Z575,Z575⟩,⟨(R u57 Z1231 57),Z4012,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1822 u164 164),Z2401⟩,⟨⟨Z735,Z3373,Z735,Z735⟩,⟨Z1402,Z4080,Z1402,Z1402⟩,Z1958,(R Z2590 u113 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z2644 u113 113) u123 123),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z795 1),Z3443,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1442,Z4102,Z1442,Z1442⟩,Z2011⟩,⟨⟨(R u71 Z301 71),Z2766,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z953,Z3898,Z953,Z953⟩,Z1565,Z2214⟩,⟨⟨Z487,Z2855,Z487,Z487⟩,⟨(R u7 Z1120 7),Z3964,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1722,Z2339⟩,⟨⟨(R Z630 u69 69),(R u125 Z3194 125),(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4033,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1849,(R u64 Z2451 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u60 Z2662 60),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z858,Z3517,Z858,Z858⟩,⟨Z1487,Z4119,Z1487,Z1487⟩,Z2059⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2791,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z986,Z3914,Z986,Z986⟩,Z1595,Z2234⟩,⟨⟨Z521,(R Z2906 u128 128),Z521,Z521⟩,⟨(R u71 Z1155 71),Z3982,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1751,Z2363⟩,⟨⟨(R u70 Z668 70),(R u64 (R u60 Z3269 60) 64),(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1365,Z4050,Z1365,Z1365⟩,Z1886,(R Z2486 u128 128)⟩⟩,⟨⟨⟨Z188,(R Z2695 u124 124),Z188,Z188⟩,⟨Z892,Z3641,Z892,Z892⟩,⟨Z1513,Z4138,Z1513,Z1513⟩,Z2121⟩,⟨⟨Z424,Z2810,Z424,Z424⟩,⟨Z1031,Z3930,Z1031,Z1031⟩,(R Z1635 u128 128),Z2262⟩,⟨⟨Z556,(R u60 (R u57 Z2950 57) 60),Z556,Z556⟩,⟨Z1200,Z3998,Z1200,Z1200⟩,Z1784,Z2383⟩,⟨⟨(R u7 Z706 7),Z3319,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u60 Z1384 60),Z4067,(R u60 Z1384 60),(R u60 Z1384 60)⟩,(R u6 Z1925 6),(R Z2562 u178 178)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R Z2726 u61 61) u181 181),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z924,Z3756,Z924,Z924⟩,⟨Z1536,Z4157,Z1536,Z1536⟩,(R (R Z2166 u105 105) u122 122)⟩,⟨⟨Z459,Z2835,Z459,Z459⟩,⟨(R u6 Z1077 6),Z3948,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R (R Z1687 u105 105) u113 113),(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z579,(R u125 (R u121 Z3138 121) 125),Z579,Z579⟩,⟨Z1269,Z4016,Z1269,Z1269⟩,Z1826,Z2411⟩,⟨⟨Z758,Z3380,Z758,Z758⟩,⟨Z1407,Z4084,Z1407,Z1407⟩,(R u7 Z1971 7),Z2606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2648,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z804 1),Z3470,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R (R Z1452 u61 61) u157 157),Z4106,(R (R Z1452 u61 61) u157 157),(R (R Z1452 u61 61) u157 157)⟩,Z2023⟩,⟨⟨(R u71 Z309 71),Z2776,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z973 u148 148),Z3902,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1570,(R Z2221 u123 123)⟩,⟨⟨Z496,(R u64 Z2867 64),Z496,Z496⟩,⟨(R u7 Z1127 7),Z3968,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1730,Z2346⟩,⟨⟨(R u6 Z638 6),(R u64 Z3220 64),(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1322,Z4037,Z1322,Z1322⟩,Z1860,Z2465⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u60 Z2667 60),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z868,Z3545,Z868,Z868⟩,⟨Z1492,Z4124,Z1492,Z1492⟩,Z2063⟩,⟨⟨(R u1 Z370 1),Z2796,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z999,Z3918,Z999,Z999⟩,(R Z1608 u160 160),Z2238⟩,⟨⟨Z526,(R Z2910 u128 128),Z526,Z526⟩,⟨Z1164,Z3986,Z1164,Z1164⟩,Z1763,Z2368⟩,⟨⟨(R u70 Z676 70),(R u64 Z3273 64),(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4054,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R Z1902 u69 69),(R u57 Z2496 57)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2700,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z898,Z3651,Z898,Z898⟩,⟨Z1520,Z4142,Z1520,Z1520⟩,Z2135⟩,⟨⟨Z434,Z2817,Z434,Z434⟩,⟨Z1043,Z3936,Z1043,Z1043⟩,(R Z1639 u128 128),(R Z2272 u124 124)⟩,⟨⟨Z563,(R u57 Z2954 57),Z563,Z563⟩,⟨Z1210,Z4002,Z1210,Z1210⟩,Z1795,Z2387⟩,⟨⟨(R u71 Z720 71),Z3323,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u60 Z1388 60),Z4071,(R u60 Z1388 60),(R u60 Z1388 60)⟩,(R u70 Z1941 70),(R Z2566 u178 178)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2753,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z929,Z3817,Z929,Z929⟩,⟨Z1545,Z4163,Z1545,Z1545⟩,Z2170⟩,⟨⟨Z468,Z2839,Z468,Z468⟩,⟨(R u70 Z1091 70),Z3952,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1698,(R u125 Z2312 125)⟩,⟨⟨Z599,(R u125 (R u121 Z3148 121) 125),Z599,Z599⟩,⟨Z1286,Z4020,Z1286,Z1286⟩,Z1831,Z2415⟩,⟨⟨Z771,Z3386,Z771,Z771⟩,⟨Z1415,Z4089,Z1415,Z1415⟩,(R Z1979 u167 167),(R (R Z2616 u59 59) u179 179)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2626,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z781,Z3415,Z781,Z781⟩,⟨(R Z1427 u124 124),Z4094,(R Z1427 u124 124),(R Z1427 u124 124)⟩,(R u71 Z1997 71)⟩,⟨⟨(R u7 Z287 7),Z2758,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z939,Z3825,Z939,Z939⟩,Z1552,(R (R Z2193 u59 59) u171 171)⟩,⟨⟨Z475,Z2845,Z475,Z475⟩,⟨(R u70 Z1100 70),Z3957,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1707,Z2331⟩,⟨⟨Z610,(R u64 Z3169 64),Z610,Z610⟩,⟨(R Z1294 u154 154),Z4025,(R Z1294 u154 154),(R Z1294 u154 154)⟩,Z1837,Z2425⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2654,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u65 Z830 65),Z3491,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R Z1475 u89 89),Z4112,(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2042⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2783,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z978,Z3907,Z978,Z978⟩,Z1578,(R u60 Z2226 60)⟩,⟨⟨Z506,Z2891,Z506,Z506⟩,⟨(R u71 Z1142 71),Z3975,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1742,Z2356⟩,⟨⟨(R u6 Z648 6),(R u125 Z3253 125),(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R (R Z1345 u59 59) u155 155),Z4042,(R (R Z1345 u59 59) u155 155),(R (R Z1345 u59 59) u155 155)⟩,(R Z1875 u5 5),Z2474⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2680,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z876,Z3598,Z876,Z876⟩,⟨Z1505,Z4130,Z1505,Z1505⟩,(R u57 Z2076 57)⟩,⟨⟨(R u1 Z383 1),Z2803,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1004,Z3923,Z1004,Z1004⟩,Z1619,Z2250⟩,⟨⟨Z537,(R u57 Z2926 57),Z537,Z537⟩,⟨Z1184,Z3991,Z1184,Z1184⟩,Z1773,Z2376⟩,⟨⟨(R u7 Z691 7),(R u64 Z3279 64),(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1377,Z4059,Z1377,Z1377⟩,(R u6 Z1914 6),(R u57 Z2505 57)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2712,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z905,Z3689,Z905,Z905⟩,⟨Z1528,Z4148,Z1528,Z1528⟩,(R Z2143 u170 170)⟩,⟨⟨Z446,Z2823,Z446,Z446⟩,⟨Z1057,Z3941,Z1057,Z1057⟩,(R u1 Z1650 1),Z2281⟩,⟨⟨Z570,(R u64 (R u60 Z3065 60) 64),Z570,Z570⟩,⟨(R u57 Z1225 57),Z4007,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1803,Z2396⟩,⟨⟨(R u71 Z729 71),Z3351,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R u60 Z1393 60),Z4077,(R u60 Z1393 60),(R u60 Z1393 60)⟩,(R u70 Z1950 70),Z2586⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z2641 u113 113) u123 123),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z789,Z3425,Z789,Z789⟩,⟨Z1436,Z4098,Z1436,Z1436⟩,(R u71 Z2003 71)⟩,⟨⟨(R u7 Z296 7),Z2762,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z949,Z3895,Z949,Z949⟩,Z1562,Z2201⟩,⟨⟨Z481,Z2850,Z481,Z481⟩,⟨Z1110,Z3961,Z1110,Z1110⟩,Z1718,Z2335⟩,⟨⟨Z619,(R (R Z3183 u61 61) u190 190),Z619,Z619⟩,⟨Z1309,Z4030,Z1309,Z1309⟩,Z1846,Z2433⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u60 Z2658 60),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z849,Z3501,Z849,Z849⟩,⟨Z1484,Z4116,Z1484,Z1484⟩,Z2049⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2787,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z982,Z3911,Z982,Z982⟩,Z1586,(R u60 Z2231 60)⟩,⟨⟨Z513,Z2898,Z513,Z513⟩,⟨(R u71 Z1150 71),Z3979,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1746,Z2360⟩,⟨⟨(R u70 Z661 70),(R u64 Z3266 64),(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1353,Z4047,Z1353,Z1353⟩,Z1880,Z2483⟩⟩,⟨⟨⟨Z163,Z2689,Z163,Z163⟩,⟨Z884,Z3613,Z884,Z884⟩,⟨Z1510,Z4134,Z1510,Z1510⟩,(R u57 Z2083 57)⟩,⟨⟨(R u65 Z405 65),Z2807,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1022,Z3927,Z1022,Z1022⟩,Z1627,Z2256⟩,⟨⟨(R Z553 u140 140),(R u60 (R u57 Z2947 57) 60),(R Z553 u140 140),(R Z553 u140 140)⟩,⟨Z1194,Z3995,Z1194,Z1194⟩,Z1778,Z2380⟩,⟨⟨(R u7 Z701 7),(R u64 (R u60 Z3283 60) 64),(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1381,Z4064,Z1381,Z1381⟩,(R u6 Z1921 6),Z2548⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z2722 u61 61) u181 181),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z919,Z3706,Z919,Z919⟩,⟨Z1532,Z4153,Z1532,Z1532⟩,Z2161⟩,⟨⟨Z453,Z2831,Z453,Z453⟩,⟨(R u6 Z1073 6),Z3945,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1670 65),Z2291⟩,⟨⟨Z576,(R u125 (R u121 Z3132 121) 125),Z576,Z576⟩,⟨(R u57 Z1232 57),Z4013,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z1823 u164 164),Z2406⟩,⟨⟨Z739,Z3375,Z739,Z739⟩,⟨Z1403,Z4081,Z1403,Z1403⟩,(R u7 Z1965 7),(R (R Z2591 u113 113) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2645 u123 123),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z798 1),Z3445,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1445,Z4103,Z1445,Z1445⟩,Z2016⟩,⟨⟨(R u71 Z302 71),Z2767,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z954,Z3899,Z954,Z954⟩,Z1566,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨Z490,Z2856,Z490,Z490⟩,⟨(R u7 Z1122 7),Z3965,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1724,Z2340⟩,⟨⟨(R Z631 u69 69),(R (R Z3210 u122 122) u128 128),(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4034,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1850,(R Z2457 u176 176)⟩⟩,⟨⟨⟨Z88,Z2663,Z88,Z88⟩,⟨Z860,Z3519,Z860,Z860⟩,⟨Z1488,Z4121,Z1488,Z1488⟩,Z2060⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2792,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z990,Z3915,Z990,Z990⟩,Z1601,(R u60 Z2235 60)⟩,⟨⟨Z522,(R Z2907 u128 128),Z522,Z522⟩,⟨(R u71 Z1156 71),Z3983,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1752,Z2365⟩,⟨⟨(R u70 Z670 70),(R u64 (R u60 Z3270 60) 64),(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1369 u89 89),Z4051,(R Z1369 u89 89),(R Z1369 u89 89)⟩,Z1890,(R Z2487 u128 128)⟩⟩,⟨⟨⟨Z189,(R Z2697 u124 124),Z189,Z189⟩,⟨Z894,Z3642,Z894,Z894⟩,⟨Z1514,Z4139,Z1514,Z1514⟩,Z2122⟩,⟨⟨Z425,Z2811,Z425,Z425⟩,⟨Z1034,Z3931,Z1034,Z1034⟩,(R Z1636 u128 128),Z2264⟩,⟨⟨Z557,(R u57 Z2951 57),Z557,Z557⟩,⟨Z1202,Z3999,Z1202,Z1202⟩,Z1786,Z2384⟩,⟨⟨(R Z709 u143 143),Z3320,(R Z709 u143 143),(R Z709 u143 143)⟩,⟨(R u60 Z1385 60),Z4068,(R u60 Z1385 60),(R u60 Z1385 60)⟩,(R u70 Z1935 70),(R Z2563 u178 178)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u125 Z2728 125),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z925,Z3757,Z925,Z925⟩,⟨Z1537,Z4158,Z1537,Z1537⟩,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨Z460,Z2836,Z460,Z460⟩,⟨(R Z1079 u150 150),Z3949,(R Z1079 u150 150),(R Z1079 u150 150)⟩,Z1693,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z580,(R u125 (R u121 Z3142 121) 125),Z580,Z580⟩,⟨Z1274,Z4017,Z1274,Z1274⟩,Z1827,Z2412⟩,⟨⟨Z763,Z3382,Z763,Z763⟩,⟨Z1409,Z4085,Z1409,Z1409⟩,(R u7 Z1976 7),Z2610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u60 Z2649 60),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z806 1),Z3471,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨(R (R Z1453 u61 61) u157 157),Z4107,(R (R Z1453 u61 61) u157 157),(R (R Z1453 u61 61) u157 157)⟩,Z2028⟩,⟨⟨(R u71 Z310 71),Z2777,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z974 u148 148),Z3903,(R Z974 u148 148),(R Z974 u148 148)⟩,Z1571,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨Z500,(R Z2882 u184 184),Z500,Z500⟩,⟨(R u7 Z1129 7),Z3969,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1731,Z2348⟩,⟨⟨(R u6 Z641 6),(R u64 Z3221 64),(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1334,Z4038,Z1334,Z1334⟩,Z1863,Z2466⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2674,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z870,Z3546,Z870,Z870⟩,⟨Z1494,Z4125,Z1494,Z1494⟩,(R u57 Z2067 57)⟩,⟨⟨(R u1 Z373 1),Z2797,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1000,Z3919,Z1000,Z1000⟩,Z1614,(R u60 Z2239 60)⟩,⟨⟨Z527,(R Z2911 u128 128),Z527,Z527⟩,⟨Z1168,Z3987,Z1168,Z1168⟩,Z1768,Z2369⟩,⟨⟨(R u70 Z677 70),(R u64 (R u60 Z3275 60) 64),(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1373 u123 123),Z4055,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R Z1903 u69 69),(R u57 Z2497 57)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2703,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z899,Z3661,Z899,Z899⟩,⟨Z1522,Z4143,Z1522,Z1522⟩,(R Z2138 u170 170)⟩,⟨⟨Z437,Z2818,Z437,Z437⟩,⟨(R Z1051 u69 69),Z3937,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1640,(R Z2273 u124 124)⟩,⟨⟨Z564,(R u57 Z2955 57),Z564,Z564⟩,⟨Z1212,Z4003,Z1212,Z1212⟩,Z1796,Z2388⟩,⟨⟨(R u71 Z721 71),Z3324,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1389,Z4072,Z1389,Z1389⟩,(R u70 Z1944 70),(R Z2567 u178 178)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2754,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z931,Z3818,Z931,Z931⟩,⟨Z1546,Z4164,Z1546,Z1546⟩,Z2181⟩,⟨⟨Z469,Z2840,Z469,Z469⟩,⟨(R u70 Z1093 70),Z3953,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1699,(R u125 Z2318 125)⟩,⟨⟨(R Z601 u5 5),(R u125 (R u121 Z3149 121) 125),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1290 u154 154),Z4021,(R Z1290 u154 154),(R Z1290 u154 154)⟩,Z1832,Z2416⟩,⟨⟨Z772,Z3388,Z772,Z772⟩,⟨Z1418,Z4090,Z1418,Z1418⟩,(R u71 Z1988 71),(R Z2617 u179 179)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2627,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z784,Z3417,Z784,Z784⟩,⟨Z1428,Z4095,Z1428,Z1428⟩,(R u71 Z1999 71)⟩,⟨⟨(R u7 Z293 7),Z2759,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z942,Z3854,Z942,Z942⟩,Z1553,(R (R Z2194 u59 59) u171 171)⟩,⟨⟨Z477,Z2846,Z477,Z477⟩,⟨(R u70 Z1102 70),Z3958,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1710,Z2332⟩,⟨⟨Z612,(R u64 Z3172 64),Z612,Z612⟩,⟨(R Z1295 u154 154),Z4026,(R Z1295 u154 154),(R Z1295 u154 154)⟩,Z1839,Z2427⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u60 Z2655 60),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R (R Z840 u89 89) u113 113),Z3495,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1481,Z4113,Z1481,Z1481⟩,Z2043⟩,⟨⟨Z315,Z2784,Z315,Z315⟩,⟨Z979,Z3908,Z979,Z979⟩,Z1579,Z2227⟩,⟨⟨Z507,Z2892,Z507,Z507⟩,⟨(R u71 Z1144 71),Z3976,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1743,Z2357⟩,⟨⟨(R u6 Z650 6),Z3257,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R Z1346 u59 59) u155 155),Z4043,(R (R Z1346 u59 59) u155 155),(R (R Z1346 u59 59) u155 155)⟩,(R Z1876 u5 5),Z2476⟩⟩,⟨⟨⟨Z141,Z2683,Z141,Z141⟩,⟨Z878,Z3599,Z878,Z878⟩,⟨Z1507,Z4131,Z1507,Z1507⟩,(R u57 Z2078 57)⟩,⟨⟨(R Z391 u137 137),Z2804,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨Z1008,Z3924,Z1008,Z1008⟩,Z1621,Z2251⟩,⟨⟨(R Z550 u140 140),(R u57 Z2927 57),(R Z550 u140 140),(R Z550 u140 140)⟩,⟨Z1187,Z3992,Z1187,Z1187⟩,Z1774,Z2377⟩,⟨⟨(R u7 Z694 7),(R u64 Z3280 64),(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1378,Z4061,Z1378,Z1378⟩,(R u6 Z1915 6),(R u57 Z2506 57)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2713,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z907,Z3690,Z907,Z907⟩,⟨Z1529,Z4149,Z1529,Z1529⟩,Z2154⟩,⟨⟨Z448,Z2824,Z448,Z448⟩,⟨(R u6 Z1063 6),Z3942,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1653 1),Z2283⟩,⟨⟨Z572,(R u64 (R u60 Z3069 60) 64),Z572,Z572⟩,⟨(R u57 Z1226 57),Z4008,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1820 u164 164),Z2398⟩,⟨⟨(R u71 Z730 71),Z3352,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u60 Z1394 60),Z4078,(R u60 Z1394 60),(R u60 Z1394 60)⟩,(R u70 Z1951 70),(R (R Z2588 u113 113) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z2642 u113 113) u123 123),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z790,Z3427,Z790,Z790⟩,⟨Z1439,Z4100,Z1439,Z1439⟩,(R u71 Z2004 71)⟩,⟨⟨(R u7 Z297 7),Z2764,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z950,Z3896,Z950,Z950⟩,Z1563,Z2203⟩,⟨⟨Z484,Z2853,Z484,Z484⟩,⟨(R u7 Z1116 7),Z3962,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1720,Z2336⟩,⟨⟨(R Z627 u69 69),(R u125 Z3192 125),(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1312,Z4031,Z1312,Z1312⟩,Z1847,Z2434⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2660,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z854,Z3503,Z854,Z854⟩,⟨Z1485,Z4117,Z1485,Z1485⟩,Z2051⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2788,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z984,Z3912,Z984,Z984⟩,Z1587,Z2232⟩,⟨⟨Z516,Z2901,Z516,Z516⟩,⟨(R u71 Z1152 71),Z3980,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1748,Z2361⟩,⟨⟨(R u70 Z664 70),(R u64 Z3267 64),(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1354,Z4048,Z1354,Z1354⟩,Z1883,(R Z2484 u128 128)⟩⟩,⟨⟨⟨Z164,Z2692,Z164,Z164⟩,⟨Z886,Z3635,Z886,Z886⟩,⟨Z1511,Z4135,Z1511,Z1511⟩,Z2086⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z2808,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R Z1025 u5 5),Z3928,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1630,Z2258⟩,⟨⟨Z554,(R u60 (R u57 Z2948 57) 60),Z554,Z554⟩,⟨Z1196,Z3996,Z1196,Z1196⟩,Z1780,Z2381⟩,⟨⟨(R u7 Z703 7),Z3317,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u60 Z1382 60),Z4065,(R u60 Z1382 60),(R u60 Z1382 60)⟩,(R u6 Z1923 6),Z2551⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z2724 u61 61) u181 181),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z921,Z3746,Z921,Z921⟩,⟨Z1534,Z4154,Z1534,Z1534⟩,(R (R Z2164 u105 105) u122 122)⟩,⟨⟨Z454,Z2833,Z454,Z454⟩,⟨(R u6 Z1074 6),Z3946,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1673 65),(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z577,(R u125 (R u121 Z3136 121) 125),Z577,Z577⟩,⟨(R u57 Z1234 57),Z4014,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1824 u164 164),Z2409⟩,⟨⟨Z745,Z3376,Z745,Z745⟩,⟨Z1404,Z4082,Z1404,Z1404⟩,(R u7 Z1967 7),(R (R Z2592 u113 113) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z2646 u113 113) u123 123),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z800 1),Z3446,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨(R (R Z1450 u61 61) u157 157),Z4104,(R (R Z1450 u61 61) u157 157),(R (R Z1450 u61 61) u157 157)⟩,Z2017⟩,⟨⟨(R u71 Z303 71),Z2770,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z958,Z3900,Z958,Z958⟩,Z1567,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨Z493,Z2858,Z493,Z493⟩,⟨(R u7 Z1124 7),Z3966,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1725,Z2341⟩,⟨⟨(R Z632 u69 69),Z3211,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4035,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z1851,Z2462⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u60 Z2664 60),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z863,Z3522,Z863,Z863⟩,⟨Z1490,Z4122,Z1490,Z1490⟩,Z2061⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2793,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z993,Z3916,Z993,Z993⟩,(R u64 Z1603 64),Z2236⟩,⟨⟨Z524,Z2908,Z524,Z524⟩,⟨Z1158,Z3984,Z1158,Z1158⟩,Z1754,Z2366⟩,⟨⟨(R u70 Z673 70),(R u64 (R u60 Z3271 60) 64),(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4052,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R Z1900 u69 69),(R u57 Z2490 57)⟩⟩,⟨⟨⟨Z190,(R Z2698 u124 124),Z190,Z190⟩,⟨Z896,Z3645,Z896,Z896⟩,⟨Z1518,Z4140,Z1518,Z1518⟩,Z2124⟩,⟨⟨Z431,Z2812,Z431,Z431⟩,⟨Z1035,Z3932,Z1035,Z1035⟩,(R Z1637 u128 128),Z2267⟩,⟨⟨Z560,(R u57 Z2952 57),Z560,Z560⟩,⟨Z1204,Z4000,Z1204,Z1204⟩,Z1789,Z2385⟩,⟨⟨(R u71 Z714 71),Z3321,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1386,Z4069,Z1386,Z1386⟩,(R u70 Z1938 70),(R Z2564 u178 178)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u125 Z2735 125),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z926,Z3810,Z926,Z926⟩,⟨Z1538,Z4160,Z1538,Z1538⟩,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨Z463,Z2837,Z463,Z463⟩,⟨(R u70 Z1086 70),Z3950,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1695,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z590,(R u125 (R u121 Z3143 121) 125),Z590,Z590⟩,⟨Z1275,Z4018,Z1275,Z1275⟩,Z1828,Z2413⟩,⟨⟨Z768,Z3384,Z768,Z768⟩,⟨Z1412,Z4086,Z1412,Z1412⟩,(R u7 Z1977 7),Z2613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2650,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z814 u145 145),Z3472,(R Z814 u145 145),(R Z814 u145 145)⟩,⟨(R (R Z1454 u61 61) u157 157),Z4108,(R (R Z1454 u61 61) u157 157),(R (R Z1454 u61 61) u157 157)⟩,Z2035⟩,⟨⟨(R u71 Z311 71),Z2780,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z975 u148 148),Z3904,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1572,Z2223⟩,⟨⟨Z501,Z2886,Z501,Z501⟩,⟨(R u7 Z1130 7),Z3970,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1733,Z2351⟩,⟨⟨(R u6 Z642 6),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1336,Z4039,Z1336,Z1336⟩,Z1866,Z2468⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2676,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z872,Z3547,Z872,Z872⟩,⟨Z1499,Z4126,Z1499,Z1499⟩,(R u57 Z2070 57)⟩,⟨⟨(R u1 Z376 1),Z2800,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1001,Z3920,Z1001,Z1001⟩,Z1615,(R u60 Z2240 60)⟩,⟨⟨Z529,(R u57 Z2916 57),Z529,Z529⟩,⟨Z1170,Z3988,Z1170,Z1170⟩,Z1769,Z2371⟩,⟨⟨(R u70 Z679 70),(R u64 (R u60 Z3276 60) 64),(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4056,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R Z1904 u69 69),(R u57 Z2499 57)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2706,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z900,Z3665,Z900,Z900⟩,⟨Z1523,Z4145,Z1523,Z1523⟩,(R Z2139 u170 170)⟩,⟨⟨Z440,Z2819,Z440,Z440⟩,⟨(R Z1053 u69 69),Z3938,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1644 1),(R Z2274 u124 124)⟩,⟨⟨Z565,(R u57 Z2956 57),Z565,Z565⟩,⟨Z1213,Z4004,Z1213,Z1213⟩,Z1797,Z2393⟩,⟨⟨(R u71 Z723 71),Z3325,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u60 Z1390 60),Z4073,(R u60 Z1390 60),(R u60 Z1390 60)⟩,(R u70 Z1946 70),Z2579⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2755,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z933,Z3820,Z933,Z933⟩,⟨Z1547,Z4167,Z1547,Z1547⟩,Z2183⟩,⟨⟨Z472,Z2841,Z472,Z472⟩,⟨(R u70 Z1095 70),Z3954,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1701,(R Z2324 u105 105)⟩,⟨⟨(R Z602 u5 5),(R u125 (R u121 Z3150 121) 125),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1291 u154 154),Z4022,(R Z1291 u154 154),(R Z1291 u154 154)⟩,Z1833,Z2418⟩,⟨⟨Z775,Z3390,Z775,Z775⟩,⟨(R Z1423 u124 124),Z4091,(R Z1423 u124 124),(R Z1423 u124 124)⟩,(R u71 Z1991 71),(R (R Z2618 u59 59) u179 179)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438095 ok2438095)
