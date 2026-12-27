import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2458780 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1876149) (lf 286739) (lf 286739)) (node (lf 56628540153895) (lf 15301910628) (lf 56628540153895) (lf 56628540153895)) (lf 140200551866551) (lf 9150562459341049888920)) (node (node (lf 1695879) (lf 70926620958785) (lf 1695879) (lf 1695879)) (node (lf 1053944579064422562) (lf 15033171985) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 8412634141899923931268) (lf 69825498701903)) (node (node (lf 84628054252196339615170568) (lf 3309861) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 846777897163456660) (lf 119858981978166) (lf 846777897163456660) (lf 846777897163456660)) (lf 120410416439491) (lf 7449944167)) (node (node (lf 6375858207) (lf 3440987) (lf 6375858207) (lf 6375858207)) (node (lf 105015911211163) (lf 139652607492186) (lf 105015911211163) (lf 105015911211163)) (lf 1531272257522401300) (lf 13429720636300764741676))) (node (node (node (lf 565253) (lf 8658034745) (lf 565253) (lf 565253)) (node (lf 8486322024707362447494) (lf 12214255623) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 96718788228421268288241696) (lf 122060556427418)) (node (node (lf 1812111379) (lf 141303956119745) (lf 1812111379) (lf 1812111379)) (node (lf 15906250925) (lf 100065759117336) (lf 15906250925) (lf 15906250925)) (lf 7896134315035445444742) (lf 140202699612367)) (node (node (lf 7969822190145161576584) (lf 3391797) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 66524279136309) (lf 128655343566906) (lf 66524279136309) (lf 66524279136309)) (lf 100344827939109294114947140) (lf 66527500755017)) (node (node (lf 53330676293661) (lf 3359083) (lf 53330676293661) (lf 53330676293661)) (node (lf 68723839311917) (lf 136355146301546) (lf 68723839311917) (lf 68723839311917)) (lf 119311441649815) (lf 69826438324303))) (node (node (node (lf 79791760533807327459983364) (lf 1711438235534458940) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 101716705222823) (lf 15301640199) (lf 101716705222823) (lf 101716705222823)) (lf 9445602264933595545760) (lf 68725718556701)) (node (node (lf 86321931657363) (lf 3211529) (lf 86321931657363) (lf 86321931657363)) (node (lf 11745452199) (lf 102265856147496) (lf 11745452199) (lf 11745452199)) (lf 128106595147973) (lf 123710025212113)) (node (node (lf 102815008776339) (lf 3350935) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115288719541) (lf 117661166649416) (lf 106115288719541) (lf 106115288719541)) (lf 7449731147) (lf 128108608430249)) (node (node (lf 8265006124671624741008) (lf 3187075) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 139101174472877) (lf 66526426882073) (lf 140203773485231))) (node (node (node (lf 1679493) (lf 140203773386943) (lf 1679493) (lf 1679493)) (node (lf 58827831861283) (lf 12080021521) (lf 58827831861283) (lf 58827831861283)) (lf 55530505150531) (lf 139103322218653)) (node (node (lf 100615582834835) (lf 3211543) (lf 100615582834835) (lf 100615582834835)) (node (lf 106114751766697) (lf 109963242962996) (lf 106114751766697) (lf 106114751766697)) (lf 8560262142083443753096) (lf 9445746396616225063072)) (node (node (lf 10805813403) (lf 3490125) (lf 10805813403) (lf 10805813403)) (node (lf 136902151184537) (lf 138552693194836) (lf 136902151184537) (lf 136902151184537)) (lf 12396576851988690042896) (lf 1630362445917274154)) (node (node (lf 55528357437477) (lf 1187973) (lf 55528357437477) (lf 55528357437477)) (lf 69823350956063) (lf 136904298930391) (lf 17248886961)))) (node (node (node (node (lf 1597573) (lf 991335) (lf 1597573) (lf 1597573)) (node (lf 96218610196643) (lf 15704563818) (lf 96218610196643) (lf 96218610196643)) (lf 140200551833759) (lf 52232909840411)) (node (node (lf 927837191354318982) (lf 141304359002305) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315234859) (lf 15435874321) (lf 7315234859) (lf 7315234859)) (lf 1630279) (lf 123710025195735)) (node (node (lf 119307280507029) (lf 3309863) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015777091735) (lf 128655075131446) (lf 105015777091735) (lf 105015777091735)) (lf 981897982156300482) (lf 131407277777063)) (node (node (lf 14966595743) (lf 3318163) (lf 14966595743) (lf 14966595743)) (node (lf 103366643761306) (lf 136354475212896) (lf 103366643761306) (lf 103366643761306)) (lf 14832836821) (lf 15906726093))) (node (node (node (lf 1613957) (lf 17249018073) (lf 1613957) (lf 1613957)) (node (lf 26940786647049) (lf 12885426183) (lf 26940786647049) (lf 26940786647049)) (lf 106115691421857) (lf 1810525)) (node (node (lf 10403111059) (lf 3187075) (lf 10403111059) (lf 10403111059)) (node (lf 8707709976289488486564) (lf 116558433779736) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1646665) (lf 8265145767599913156766)) (node (node (lf 32437539397651) (lf 3522869) (lf 32437539397651) (lf 32437539397651)) (node (lf 66524279136281) (lf 109964048269376) (lf 66524279136281) (lf 66524279136281)) (lf 15906480331) (lf 66527500738601)) (node (node (lf 87046201075363972919820304) (lf 3342701) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115557187765) (lf 139654620758136) (lf 106115557187765) (lf 106115557187765)) (lf 118761685827734) (lf 17114718443))) (node (node (node (lf 7379382255801213173892) (lf 17249050813) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104447402121) (lf 15704342535) (lf 128104447402121) (lf 128104447402121)) (lf 1597507) (lf 123709890977997)) (node (node (lf 117110136283283) (lf 3244301) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452263) (lf 117659019165736) (lf 16040452263) (lf 16040452263)) (lf 128107668906183) (lf 141302345490641)) (node (node (lf 837756402579759250) (lf 3506497) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106115288719529) (lf 126457259802696) (lf 106115288719529) (lf 106115288719529)) (lf 14966989007) (lf 128108474212521)) (node (node (lf 1306066984232058915) (lf 3416479) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 9298023808194401697964) (lf 66526426865737) (lf 17248936173))) (node (node (node (lf 918828892453732484) (lf 1153061708313116862) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129204361732267) (lf 12482723857) (lf 129204361732267) (lf 129204361732267)) (lf 55531042054213) (lf 8265136760400524181660)) (node (node (lf 118209782161559) (lf 3424537) (lf 118209782161559) (lf 118209782161559)) (node (lf 7084346957107568115856) (lf 123157382692916) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 58829979623499) (lf 59930162274341)) (node (node (lf 10805813397) (lf 3375445) (lf 10805813397) (lf 10805813397)) (node (lf 9150449853405433594008) (lf 125358687682646) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 14027448521) (lf 130857723322538)) (node (node (lf 88255274378863047984037892) (lf 12080685108) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 96114251522628260181950494) (lf 136903762043033) (lf 1071986469257216176)))) (node (node (node (node (lf 1335443) (lf 1040471) (lf 1335443) (lf 1335443)) (node (lf 127005338443943) (lf 17046683653) (lf 127005338443943) (lf 127005338443943)) (lf 9371810785588751483038) (lf 1558296054712582170)) (node (node (lf 401425) (lf 17249067233) (lf 401425) (lf 401425)) (node (lf 7315234853) (lf 16643981329) (lf 7315234853) (lf 7315234853)) (lf 127007083520195) (lf 123710025162959)) (node (node (lf 119309428007061) (lf 3457321) (lf 119309428007061) (lf 119309428007061)) (node (lf 104465954168982) (lf 105565599039546) (lf 104465954168982) (lf 104465954168982)) (lf 1679437) (lf 130857454854310)) (node (node (lf 12819095703) (lf 3490145) (lf 12819095703) (lf 12819095703)) (node (lf 68723839311931) (lf 128658162139236) (lf 68723839311931) (lf 68723839311931)) (lf 121510330671253) (lf 15906676909))) (node (node (node (lf 581639) (lf 16711884985) (lf 581639) (lf 581639)) (node (lf 89464347826477860678582308) (lf 14227767303) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 106115557171377) (lf 68725718605909)) (node (node (lf 46730922074131) (lf 3260675) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228259887) (lf 125354526933016) (lf 4228259887) (lf 4228259887)) (lf 57729259970569) (lf 1843297)) (node (node (lf 10404224882845128286226) (lf 3359035) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 31339638497305) (lf 123158187999296) (lf 31339638497305) (lf 31339638497305)) (lf 14832738501) (lf 136904835916005)) (node (node (lf 123708011454623) (lf 3252619) (lf 123708011454623) (lf 123708011454623)) (lf 103916399665325) (lf 53332287348821) (lf 16040911055))) (node (node (node (lf 630801) (lf 2089087) (lf 630801) (lf 630801)) (node (lf 8560081976655523119240) (lf 16912449543) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13356277955) (lf 139103053766869)) (node (node (lf 6641530511650192507012) (lf 3162383) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737416622125) (lf 126455112319016) (lf 35737416622125) (lf 35737416622125)) (lf 128107668906181) (lf 123709890896033)) (node (node (lf 1946378261) (lf 3457347) (lf 1946378261) (lf 1946378261)) (node (lf 136901614297257) (lf 139651399532616) (lf 136901614297257) (lf 136901614297257)) (lf 16040714443) (lf 136904835670185)) (node (node (lf 93469629776035) (lf 3539325) (lf 93469629776035) (lf 93469629776035)) (lf 9298023808193998979228) (lf 53332287234073) (lf 16040927409))) (node (node (node (lf 385055) (lf 70927023841377) (lf 385055) (lf 385055)) (node (lf 102816082649251) (lf 13422362641) (lf 102816082649251) (lf 102816082649251)) (lf 117111478853827) (lf 9298167940976408625308)) (node (node (lf 118209782210711) (lf 3244315) (lf 118209782210711) (lf 118209782210711)) (node (lf 1387141674337476644) (lf 136351522422836) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 12175256455500821782594) (lf 1603340847750348836)) (node (node (lf 14832345237) (lf 3490133) (lf 14832345237) (lf 14832345237)) (node (lf 34638710399019) (lf 138552827412566) (lf 34638710399019) (lf 34638710399019)) (lf 15101206729) (lf 1941613)) (node (node (lf 125905692598437) (lf 12885991488) (lf 125905692598437) (lf 125905692598437)) (lf 140200686117051) (lf 119311307448473) (lf 2072825)))) (node (node (node (node (lf 1089541) (lf 712759) (lf 1089541) (lf 1089541)) (node (lf 127005875298467) (lf 11274616839) (lf 127005875298467) (lf 127005875298467)) (lf 70922862567457) (lf 121510733373595)) (node (node (lf 1450129) (lf 17249050817) (lf 1450129) (lf 1450129)) (node (lf 12684992683) (lf 17046683665) (lf 12684992683) (lf 12684992683)) (lf 118211393151171) (lf 140202833862815)) (node (node (lf 6789122479188201341064) (lf 3178801) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1515577) (lf 119859250413626) (lf 1515577) (lf 1515577)) (lf 7315529805) (lf 1908841)) (node (node (lf 1318945) (lf 3424613) (lf 1318945) (lf 1318945)) (node (lf 68723570860077) (lf 128658296356966) (lf 68723570860077) (lf 68723570860077)) (lf 1761367) (lf 1957999))) (node (node (node (lf 1630343) (lf 70926889492573) (lf 1630343) (lf 1630343)) (node (lf 89464347826477860678565896) (lf 14630469639) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 141300197728433) (lf 53332555767837)) (node (node (lf 46732801155093) (lf 3514795) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702699) (lf 138548666662936) (lf 11879702699) (lf 11879702699)) (lf 99135754527527676485877768) (lf 106390194929471084095537184)) (node (node (lf 120407194837147) (lf 3522875) (lf 120407194837147) (lf 120407194837147)) (node (lf 66524816023593) (lf 136352327729216) (lf 66524816023593) (lf 66524816023593)) (lf 1695823) (lf 15638257865)) (node (node (lf 123708011454617) (lf 3449251) (lf 123708011454617) (lf 123708011454617)) (lf 139100906021021) (lf 53332287348809) (lf 140203773485287))) (node (node (node (lf 1417361) (lf 14093889002892771967038) (lf 1417361) (lf 1417361)) (node (lf 1400875) (lf 10200743953) (lf 1400875) (lf 1400875)) (lf 1613893) (lf 123709890928845)) (node (node (lf 7822230220957885309060) (lf 3293455) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879702701) (lf 139649252048936) (lf 11879702701) (lf 11879702701)) (lf 7969930299079227113608) (lf 8302034753247350751392)) (node (node (lf 6241394717) (lf 3424585) (lf 6241394717) (lf 6241394717)) (node (lf 101716973658265) (lf 125358553464916) (lf 101716973658265) (lf 101716973658265)) (lf 8781650092566125297862) (lf 61030211084331)) (node (node (lf 29140078338083) (lf 1089543) (lf 29140078338083) (lf 29140078338083)) (lf 35738356244511) (lf 119311441764553) (lf 15906709681))) (node (node (node (lf 1433745) (lf 70927023611969) (lf 1433745) (lf 1433745)) (node (lf 837765199746654370) (lf 14362001425) (lf 837765199746654370) (lf 837765199746654370)) (lf 117111747322053) (lf 69825498701915)) (node (node (lf 7896026205551422750854) (lf 3277089) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11363464596172608667668) (lf 105565330604086) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 129206509478091) (lf 128108474179749)) (node (node (lf 2214846491) (lf 3424599) (lf 2214846491) (lf 2214846491)) (node (lf 1414164371814563866) (lf 126458467762266) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 48933972254741) (lf 68726792478797)) (node (node (lf 8412526040113556504708) (lf 14362386518) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200686117039) (lf 136903761928345) (lf 2072805))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1745077) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628003266595) (lf 15435874309) (lf 56628003266595) (lf 56628003266595)) (lf 140200551866543) (lf 9150593986187843141784)) (node (node (lf 1433759) (lf 141304359002361) (lf 1433759) (lf 1433759)) (node (lf 1417261) (lf 15033573472) (lf 1417261) (lf 1417261)) (lf 8412670170696942895236) (lf 69825498701855)) (node (node (lf 84628054252200188107210760) (lf 3162407) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1499191) (lf 123157516910646) (lf 1499191) (lf 1499191)) (lf 129206509461699) (lf 7449927751)) (node (node (lf 10805829787) (lf 3490139) (lf 10805829787) (lf 10805829787)) (node (lf 104466222637226) (lf 125359358771296) (lf 104466222637226) (lf 104466222637226)) (lf 1531274456545656852) (lf 13429788191944442740780))) (node (node (node (lf 1122437) (lf 8120901689) (lf 1122437) (lf 1122437)) (node (lf 8486322024707295297670) (lf 12214919222) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 96718788228421268288176160) (lf 999920078253801626)) (node (node (lf 1812127763) (lf 17248821441) (lf 1812127763) (lf 1812127763)) (node (lf 12684992677) (lf 102264782405656) (lf 12684992677) (lf 12684992677)) (lf 8486430125394151096454) (lf 140202699612319)) (node (node (lf 7969822190145161560200) (lf 3424565) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 35737953558569) (lf 136351925076026) (lf 35737953558569) (lf 35737953558569)) (lf 14027432139) (lf 66527500754985)) (node (node (lf 53330676293657) (lf 3441003) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723839311901) (lf 138554169589866) (lf 68723839311901) (lf 68723839311901)) (lf 122609976533143) (lf 69826438324271))) (node (node (node (lf 79791760605864921497911300) (lf 1711438235534327868) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318121824393) (lf 15301927012) (lf 97318121824393) (lf 97318121824393)) (lf 9445602264933595480224) (lf 105180088500219139439820828)) (node (node (lf 99516071190675) (lf 3227913) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819226795) (lf 105564391079976) (lf 12819226795) (lf 12819226795)) (lf 110514274869385) (lf 141302345490653)) (node (node (lf 120407194820755) (lf 3408193) (lf 120407194820755) (lf 120407194820755)) (node (lf 101717107974313) (lf 119860189937736) (lf 101717107974313) (lf 101717107974313)) (lf 7449731143) (lf 16712016101)) (node (node (lf 1335331) (lf 3219847) (lf 1335331) (lf 1335331)) (lf 139101174472861) (lf 53332287332425) (lf 140203773452495))) (node (node (node (lf 1417373) (lf 140754603065566) (lf 1417373) (lf 1417373)) (node (lf 10994520702001000833058) (lf 12080783412) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55531042021443) (lf 139103053717709)) (node (node (lf 118207768879251) (lf 3227927) (lf 118207768879251) (lf 118207768879251)) (node (lf 11879686313) (lf 116560312827956) (lf 11879686313) (lf 11879686313)) (lf 1663051) (lf 1876069)) (node (node (lf 10537361557) (lf 3178833) (lf 10537361557) (lf 10537361557)) (node (lf 136901614182553) (lf 139652204838996) (lf 136901614182553) (lf 136901614182553)) (lf 12396644407632502292496) (lf 1630363545428901930)) (node (node (lf 55528894308389) (lf 10201636888) (lf 55528894308389) (lf 55528894308389)) (lf 69823216705591) (lf 123709622509721) (lf 15638077617)))) (node (node (node (node (lf 1204359) (lf 991319) (lf 1204359) (lf 1204359)) (node (lf 100616656707747) (lf 16643981317) (lf 100616656707747) (lf 100616656707747)) (lf 7084410014100092207262) (lf 1558297154291458122)) (node (node (lf 1187857) (lf 17249067257) (lf 1187857) (lf 1187857)) (node (lf 3288703013) (lf 15436226662) (lf 3288703013) (lf 3288703013)) (lf 56629748359235) (lf 123710025195727)) (node (node (lf 119307817394327) (lf 3375401) (lf 119307817394327) (lf 119307817394327)) (node (lf 101717107859607) (lf 136351656640566) (lf 101717107859607) (lf 101717107859607)) (lf 1053955576194228418) (lf 128108608413863)) (node (node (lf 10671579287) (lf 3375457) (lf 10671579287) (lf 10671579287)) (node (lf 104466155389082) (lf 138553498501216) (lf 104466155389082) (lf 104466155389082)) (lf 14564368581) (lf 15906726061))) (node (node (node (lf 73735) (lf 17249018041) (lf 73735) (lf 73735)) (node (lf 57727649128485) (lf 12886007872) (lf 57727649128485) (lf 57727649128485)) (lf 141300197744829) (lf 53332555817045)) (node (node (lf 84672462880915) (lf 3195139) (lf 84672462880915) (lf 84672462880915)) (node (lf 1433647) (lf 117657945423896) (lf 1433647) (lf 1433647)) (lf 57729796874311) (lf 9371954918371161129118)) (node (node (lf 50031738724379) (lf 3424567) (lf 50031738724379) (lf 50031738724379)) (node (lf 35737953542185) (lf 116561118134336) (lf 35737953542185) (lf 35737953542185)) (lf 14027432133) (lf 57731139051561)) (node (node (lf 123705863954589) (lf 3162479) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115557187757) (lf 139654889193596) (lf 106115557187757) (lf 106115557187757)) (lf 999917878962077846) (lf 16040943823))) (node (node (node (lf 7379454313395251101828) (lf 16980484317) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716705222821) (lf 15704580202) (lf 101716705222821) (lf 101716705222821)) (lf 5033730115) (lf 139103322218715)) (node (node (lf 99516339658901) (lf 3260685) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040583343) (lf 119858042454056) (lf 16040583343) (lf 16040583343)) (lf 119311039013061) (lf 123710025113761)) (node (node (lf 981871590655615122) (lf 3522881) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 106115288719513) (lf 128656283091016) (lf 106115288719513) (lf 106115288719513)) (lf 16040730831) (lf 16712016073)) (node (node (lf 11208532131) (lf 3441021) (lf 11208532131) (lf 11208532131)) (lf 9298023808194401697948) (lf 48933972287513) (lf 16040960209))) (node (node (node (lf 253969) (lf 140203706269886) (lf 253969) (lf 253969)) (node (lf 102815948431523) (lf 12483436602) (lf 102815948431523) (lf 102815948431523)) (lf 55531042086981) (lf 9298167940976811344028)) (node (node (lf 100615985488019) (lf 3490073) (lf 100615985488019) (lf 100615985488019)) (node (lf 1482805) (lf 125356405981236) (lf 1482805) (lf 1482805)) (lf 50033081278531) (lf 1603340847951945796)) (node (node (lf 12684894365) (lf 3391829) (lf 12684894365) (lf 12684894365)) (node (lf 9150418326558640242840) (lf 126458199326806) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 15101206735) (lf 1071986469458493610)) (node (node (lf 99517145063587) (lf 12214255621) (lf 99517145063587) (lf 99517145063587)) (lf 106115691405495) (lf 123709622493385) (lf 1153052362329948336)))) (node (node (node (node (lf 1597587) (lf 1040439) (lf 1597587) (lf 1597587)) (node (lf 127005875314855) (lf 17046741118) (lf 127005875314855) (lf 127005875314855)) (lf 9371810785588483047582) (lf 1558297154224209946)) (node (node (lf 663569) (lf 17249067201) (lf 663569) (lf 663569)) (node (lf 7315365933) (lf 16644186232) (lf 7315365933) (lf 7315365933)) (lf 118211393167559) (lf 140202833862871)) (node (node (lf 101715631349897) (lf 3522857) (lf 101715631349897) (lf 101715631349897)) (node (lf 101167352037526) (lf 109963645616186) (lf 101167352037526) (lf 101167352037526)) (lf 5436448843) (lf 127558852591782)) (node (node (lf 14966579351) (lf 3514795) (lf 14966579351) (lf 14966579351)) (node (lf 33539064504365) (lf 136354743648356) (lf 33539064504365) (lf 33539064504365)) (lf 14832803989) (lf 16980484301))) (node (node (node (lf 1122439) (lf 136904835801273) (lf 1122439) (lf 1122439)) (node (lf 89464347790445215167578120) (lf 14228185172) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 106115557171361) (lf 51133398294557)) (node (node (lf 46732801122323) (lf 3416479) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228243499) (lf 126454038577176) (lf 4228243499) (lf 4228243499)) (lf 57729796874249) (lf 53332555735073)) (node (node (lf 10404368998033204142098) (lf 3391803) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 66524279119913) (lf 125357211287616) (lf 66524279119913) (lf 66524279119913)) (lf 15906480325) (lf 128108608659657)) (node (node (lf 106113677893785) (lf 3375481) (lf 106113677893785) (lf 106113677893785)) (lf 103916399665309) (lf 48934106603593) (lf 16040911023))) (node (node (node (lf 630813) (lf 8658083951) (lf 630813) (lf 630813)) (node (lf 8560118005452542083208) (lf 16912539772) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13624713411) (lf 121510733455517)) (node (node (lf 7822122132367603810436) (lf 3211535) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737416605737) (lf 128654135607336) (lf 35737416605737) (lf 35737416605737)) (lf 128106595131529) (lf 123709622460577)) (node (node (lf 4093878299) (lf 3490115) (lf 4093878299) (lf 4093878299)) (node (lf 136901614297241) (lf 117661971955796) (lf 136901614297241) (lf 136901614297241)) (lf 14966972615) (lf 9150634525732254580904)) (node (node (lf 1351717) (lf 3359103) (lf 1351717) (lf 1351717)) (lf 1564735) (lf 66526963769369) (lf 17248936145))) (node (node (node (lf 647199) (lf 70927023841345) (lf 647199) (lf 647199)) (node (lf 129204361715875) (lf 13422960712) (lf 129204361715875) (lf 129204361715875)) (lf 125907571876035) (lf 1826911)) (node (node (lf 6715326495144419672198) (lf 3277083) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1387141674337476628) (lf 138550545711156) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 12175328513094859710530) (lf 13134568226422339960868)) (node (node (lf 14832607389) (lf 3539285) (lf 14832607389) (lf 14832607389)) (node (lf 1414164371881812010) (lf 139652339056726) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 8265082710607389065360) (lf 68726792478821)) (node (node (lf 6641602578041397330052) (lf 13422862408) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691372719) (lf 136904298930377) (lf 2040037)))) (node (node (node (node (lf 73733) (lf 2039929) (lf 73733) (lf 73733)) (node (lf 127005875364007) (lf 11275395112) (lf 127005875364007) (lf 127005875364007)) (lf 70922862469153) (lf 122610245001371)) (node (node (lf 1712273) (lf 141304224555201) (lf 1712273) (lf 1712273)) (node (lf 15906218155) (lf 17046839422) (lf 15906218155) (lf 15906218155)) (lf 127007486173379) (lf 122610245099727)) (node (node (lf 7969714099905612644488) (lf 3211569) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 35737953558581) (lf 123157785346106) (lf 35737953558581) (lf 35737953558581)) (lf 6241755205) (lf 66527500755045)) (node (node (lf 35736342749209) (lf 3457381) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738221977645) (lf 136354877866086) (lf 35738221977645) (lf 35738221977645)) (lf 12617996333166656798742) (lf 69826438324327))) (node (node (node (lf 1122313) (lf 70926889492541) (lf 1122313) (lf 1122313)) (node (lf 97318121824421) (lf 14630838362) (lf 97318121824421) (lf 97318121824421)) (lf 106115288670369) (lf 68725987057741)) (node (node (lf 46732801187861) (lf 3547567) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702695) (lf 139648178307096) (lf 11879702695) (lf 11879702695)) (lf 99135754527527676485861384) (lf 106390194929471084095471648)) (node (node (lf 102814874558611) (lf 3244351) (lf 102814874558611) (lf 102814874558611)) (node (lf 66524816023577) (lf 138551351017536) (lf 66524816023577) (lf 66524816023577)) (lf 5436465227) (lf 15638257833)) (node (node (lf 7084274890716363292816) (lf 3473785) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557138605) (lf 66526963769431) (lf 131407411994831))) (node (node (node (lf 1679505) (lf 141304358887647) (lf 1679505) (lf 1679505)) (node (lf 32438747504683) (lf 10201735192) (lf 32438747504683) (lf 32438747504683)) (lf 46734143692867) (lf 139103322218709)) (node (node (lf 1237015) (lf 3195157) (lf 1237015) (lf 1237015)) (node (lf 106114751783081) (lf 100067638165556) (lf 106114751783081) (lf 106114751783081)) (lf 8560226109437932765320) (lf 9445746397716005191840)) (node (node (lf 4093878293) (lf 3457353) (lf 4093878293) (lf 4093878293)) (node (lf 136901614280873) (lf 126458065109076) (lf 136901614280873) (lf 136901614280873)) (lf 1712209) (lf 59930564976683)) (node (node (lf 55528357404707) (lf 1106053) (lf 55528357404707) (lf 55528357404707)) (lf 69823350956091) (lf 136903762043093) (lf 17248919761))) (node (node (node (lf 1695889) (lf 70926889590881) (lf 1695889) (lf 1695889)) (node (lf 1053937981860438178) (lf 14362484822) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125908377215173) (lf 53332690034719)) (node (node (lf 1253401) (lf 3359011) (lf 1253401) (lf 1253401)) (node (lf 103916265447589) (lf 109963377180726) (lf 103916265447589) (lf 103916265447589)) (lf 120410282221763) (lf 15906676933)) (node (node (lf 2214846487) (lf 3490135) (lf 2214846487) (lf 2214846487)) (node (lf 105016045559979) (lf 128657491050586) (lf 105016045559979) (lf 105016045559979)) (lf 51132995510293) (lf 68726792478765)) (node (node (lf 8412526040113757855876) (lf 14630821978) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 140200686117023) (lf 9150593986187843240136) (lf 2072789))))) (node (node (node (node (node (lf 1204357) (lf 1135043460841767092) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952419553286) (lf 15436128358) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 140200551866527) (lf 9150593986187708924056)) (node (node (lf 1695903) (lf 17249067261) (lf 1695903) (lf 1695903)) (node (lf 3288703019) (lf 15301640209) (lf 3288703019) (lf 3288703019)) (lf 8412670172895966150788) (lf 69825364451415)) (node (node (lf 84628054252200188107194376) (lf 3211559) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 11437260579666835849238) (lf 125356540198966) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 129207314800843) (lf 7449927719)) (node (node (lf 10805829783) (lf 3277149) (lf 10805829783) (lf 10805829783)) (node (lf 104466222637210) (lf 126458870415456) (lf 104466222637210) (lf 104466222637210)) (lf 12544200349672429617172) (lf 15906726117))) (node (node (node (lf 1220741) (lf 13872528070709319761976) (lf 1220741) (lf 1220741)) (node (lf 1384489) (lf 12482723847) (lf 1384489) (lf 1384489)) (lf 96718788228420168508112928) (lf 120960977551514)) (node (node (lf 10134659219) (lf 9482770506747171569856) (lf 10134659219) (lf 10134659219)) (node (lf 15906218149) (lf 105563317338136) (lf 15906218149) (lf 15906218149)) (lf 8486466154191170060422) (lf 140202699579599)) (node (node (lf 1269787) (lf 3473717) (lf 1269787) (lf 1269787)) (node (lf 35737953558553) (lf 138550948364346) (lf 35737953558553) (lf 35737953558553)) (lf 13758980293) (lf 57731273269289)) (node (node (lf 87045020344130017658339344) (lf 3457387) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 68723570810925) (lf 139653681234026) (lf 68723570810925) (lf 68723570810925)) (lf 122060287959238) (lf 13503516619794991923246))) (node (node (node (lf 110512261243017) (lf 1711436585126035516) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104984289447) (lf 15435874311) (lf 128104984289447) (lf 128104984289447)) (lf 9445602264933327044768) (lf 105181121531399715726917660)) (node (node (lf 117108257235091) (lf 3178765) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040452267) (lf 109962437656616) (lf 16040452267) (lf 16040452267)) (lf 119311039013063) (lf 123710025212065)) (node (node (lf 120409073901723) (lf 3440961) (lf 120409073901723) (lf 120409073901723)) (node (lf 101717107974297) (lf 123158724870216) (lf 101717107974297) (lf 101717107974297)) (lf 14027448523) (lf 15638241481)) (node (node (lf 2617548835) (lf 3375485) (lf 2617548835) (lf 2617548835)) (lf 139100905971885) (lf 66526963769429) (lf 140203773452463))) (node (node (node (lf 1679517) (lf 140754603065534) (lf 1679517) (lf 1679517)) (node (lf 10994736874783114616866) (lf 12214255633) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 46734412161093) (lf 139103053717661)) (node (node (lf 100615985504407) (lf 3375385) (lf 100615985504407) (lf 100615985504407)) (node (lf 12953460909) (lf 117659824472116) (lf 12953460909) (lf 12953460909)) (lf 50033081294923) (lf 59930430971973)) (node (node (lf 12684861595) (lf 3211601) (lf 12684861595) (lf 12684861595)) (node (lf 7084382990303170461848) (lf 119861129461846) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 114912858317001) (lf 131407546245323)) (node (node (lf 55528894341157) (lf 11275378728) (lf 55528894341157) (lf 55528894341157)) (lf 69823216705583) (lf 136903762043081) (lf 1153052362330144976)))) (node (node (node (node (lf 1335431) (lf 991287) (lf 1335431) (lf 1335431)) (node (lf 127004935774371) (lf 16644087928) (lf 127004935774371) (lf 127004935774371)) (lf 9371810785588751548590) (lf 1558297154291458074)) (node (node (lf 139273) (lf 141304358969569) (lf 139273) (lf 139273)) (node (lf 7315267629) (lf 15704342545) (lf 7315267629) (lf 7315267629)) (lf 113812943986883) (lf 140202833862875)) (node (node (lf 119309428007063) (lf 3408169) (lf 119309428007063) (lf 119309428007063)) (node (lf 105015642742935) (lf 138550679928886) (lf 105015642742935) (lf 105015642742935)) (lf 1053962173398221003) (lf 131407143297191)) (node (node (lf 12819095707) (lf 3408225) (lf 12819095707) (lf 12819095707)) (node (lf 1548349) (lf 139653010145376) (lf 1548349) (lf 1548349)) (lf 14564368533) (lf 16980484325))) (node (node (node (lf 188423) (lf 16712016089) (lf 188423) (lf 188423)) (node (lf 57727649128457) (lf 13422362631) (lf 57727649128457) (lf 57727649128457)) (lf 106115691389105) (lf 68725987057755)) (node (node (lf 1220629) (lf 3219847) (lf 1220629) (lf 1220629)) (node (lf 3288719403) (lf 119856968712216) (lf 3288719403) (lf 3288719403)) (lf 57730333745223) (lf 9371954918370892693662)) (node (node (lf 50031738740763) (lf 3211577) (lf 50031738740763) (lf 50031738740763)) (node (lf 35737953542169) (lf 117660629778496) (lf 35737953542169) (lf 35737953542169)) (lf 14832771277) (lf 66527500509225)) (node (node (lf 106113677910169) (lf 3285391) (lf 106113677910169) (lf 106113677910169)) (lf 106115557187741) (lf 122060220711062) (lf 16040943791))) (node (node (node (lf 237585) (lf 16980353213) (lf 237585) (lf 237585)) (node (lf 6789194545579406164104) (lf 16643981319) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5033746499) (lf 123709890977949)) (node (node (lf 117108525703317) (lf 3293453) (lf 117108525703317) (lf 117108525703317)) (node (lf 8781505959783715651750) (lf 123156577386536) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128107132035269) (lf 123709890961617)) (node (node (lf 981886983952629915) (lf 3547567) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 136902151184567) (lf 136352864600136) (lf 136902151184567) (lf 136902151184567)) (lf 13893198023) (lf 16712016041)) (node (node (lf 11476967587) (lf 3473789) (lf 11476967587) (lf 11476967587)) (lf 9298023808194401632412) (lf 66526426865689) (lf 17248936169))) (node (node (node (lf 385041) (lf 2105473) (lf 385041) (lf 385041)) (node (lf 129204227498147) (lf 12885426193) (lf 129204227498147) (lf 129204227498147)) (lf 97926681079912863791333380) (lf 9298167940976811278492)) (node (node (lf 118208171532435) (lf 3522841) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339638464533) (lf 126455917625396) (lf 31339638464533) (lf 31339638464533)) (lf 58829979639883) (lf 1603340847951945764)) (node (node (lf 14832378013) (lf 3424597) (lf 14832378013) (lf 14832378013)) (node (lf 9150449853405299277976) (lf 128657222615126) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 14027432137) (lf 129758144315562)) (node (node (lf 125905424130211) (lf 12214902838) (lf 125905424130211) (lf 125905424130211)) (lf 106115691405487) (lf 136904298930389) (lf 1153052362061512880)))) (node (node (node (node (lf 1597603) (lf 843863) (lf 1597603) (lf 1597603)) (node (lf 100617059360931) (lf 10200743943) (lf 100617059360931) (lf 100617059360931)) (lf 9371806279240076607646) (lf 122610379350219)) (node (node (lf 1187977) (lf 141304358772929) (lf 1187977) (lf 1187977)) (node (lf 11879686315) (lf 16912449553) (lf 11879686315) (lf 11879686315)) (lf 127007486189767) (lf 123710025162911)) (node (node (lf 119307817394313) (lf 3195179) (lf 119307817394313) (lf 119307817394313)) (node (lf 855785096552431766) (lf 116560715481146) (lf 855785096552431766) (lf 855785096552431766)) (lf 5436448837) (lf 1071984270166769830)) (node (node (lf 14966841503) (lf 3375461) (lf 14966841503) (lf 14966841503)) (node (lf 33539064504349) (lf 138553766936676) (lf 33539064504349) (lf 33539064504349)) (lf 14295802005) (lf 16980484269))) (node (node (node (lf 1237127) (lf 1153058409375531192) (lf 1237127) (lf 1237127)) (node (lf 89464347826474012186542088) (lf 14362001415) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 141300197728441) (lf 53332555767885)) (node (node (lf 29139004497941) (lf 3449251) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449468971) (lf 128653061865496) (lf 7449468971) (lf 7449468971)) (lf 99135754527527676485877828) (lf 70925010214945)) (node (node (lf 87421711769747) (lf 3440955) (lf 87421711769747) (lf 87421711769747)) (node (lf 66524279119897) (lf 126456722931776) (lf 66524279119897) (lf 66524279119897)) (lf 15906611405) (lf 128108608659625)) (node (node (lf 123705863938201) (lf 3408249) (lf 123705863938201) (lf 123705863938201)) (lf 139100906021045) (lf 66526426882133) (lf 17114718415))) (node (node (node (lf 9887797121271134814212) (lf 8523735103) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118009301034123400) (lf 17046683655) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13624729795) (lf 139103053766861)) (node (node (lf 7822230218758660702340) (lf 3244303) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11215841098488869093392) (lf 136350717116456) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 119311039013001) (lf 141302345441441)) (node (node (lf 6241361947) (lf 3227973) (lf 6241361947) (lf 6241361947)) (node (lf 106115288703129) (lf 119860995244116) (lf 106115288703129) (lf 106115288703129)) (lf 16040714439) (lf 1925227)) (node (node (lf 29139809902627) (lf 3383707) (lf 29139809902627) (lf 29139809902627)) (lf 35738356244535) (lf 66526426767385) (lf 17248936113))) (node (node (node (lf 9961593105864873607174) (lf 70927023808609) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129205167055019) (lf 14227767313) (lf 129205167055019) (lf 129205167055019)) (lf 117111747289283) (lf 53332690034775)) (node (node (lf 7895918115861830975622) (lf 3178785) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1387139475112755220) (lf 139650057355316) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 113813212455107) (lf 130307766132901)) (node (node (lf 8117414157133615939732) (lf 3359063) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1414164371881811994) (lf 123159932829786) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 1744981) (lf 59930565189709)) (node (node (lf 8412490009117514285188) (lf 14228168788) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691372703) (lf 123709622395033) (lf 2040021)))) (node (node (node (node (lf 172037) (lf 8658034793) (lf 172037) (lf 172037)) (node (lf 6715398561535624495238) (lf 12080021511) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 96716463925156082222497824) (lf 122060556427466)) (node (node (lf 1204243) (lf 17249018081) (lf 1204243) (lf 1204243)) (node (lf 11879686309) (lf 92369177608216) (lf 11879686309) (lf 11879686309)) (lf 127008023044291) (lf 140202699612375)) (node (node (lf 7969822190145161576596) (lf 3309873) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 31339772813353) (lf 125356808634426) (lf 31339772813353) (lf 31339772813353)) (lf 7315497029) (lf 57731273498697)) (node (node (lf 53330676293663) (lf 3506533) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738221977629) (lf 138553901154406) (lf 35738221977629) (lf 35738221977629)) (lf 122610110881991) (lf 61030076833871))) (node (node (node (lf 40134926082057) (lf 68726792364093) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716168335525) (lf 15033171975) (lf 101716168335525) (lf 101716168335525)) (lf 7121298999747529801888) (lf 68725987057693)) (node (node (lf 83418980732527781374738436) (lf 3383707) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819243183) (lf 98967321215016) (lf 12819243183) (lf 12819243183)) (lf 114912455614661) (lf 106390194929471083827036192)) (node (node (lf 120407060603027) (lf 3277119) (lf 120407060603027) (lf 120407060603027)) (node (lf 66524279021593) (lf 139650862661696) (lf 66524279021593) (lf 66524279021593)) (lf 5436465223) (lf 136904835915977)) (node (node (lf 8264866511433774596240) (lf 3506553) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115557138589) (lf 53332287348761) (lf 131407411994799))) (node (node (node (lf 1286277) (lf 141304358887615) (lf 1286277) (lf 1286277)) (node (lf 58827831877675) (lf 11274616849) (lf 58827831877675) (lf 58827831877675)) (lf 55530236715075) (lf 123709890928797)) (node (node (lf 47830433718291) (lf 3277077) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879702697) (lf 102266661453876) (lf 11879702697) (lf 11879702697)) (lf 8560262138234951729288) (lf 9445746397716005126304)) (node (node (lf 6241361941) (lf 3490121) (lf 6241361941) (lf 6241361941)) (node (lf 106115288604825) (lf 128657088397396) (lf 106115288604825) (lf 106115288604825)) (lf 53331750412361) (lf 1630363545496281162)) (node (node (lf 55528894275619) (lf 1187845) (lf 55528894275619) (lf 55528894275619)) (lf 69823350956087) (lf 119311441764505) (lf 15906513073))) (node (node (node (lf 1302663) (lf 70926889590849) (lf 1302663) (lf 1302663)) (node (lf 1053944579064430763) (lf 14630469649) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 125908377247941) (lf 69825498701911)) (node (node (lf 18143619768341) (lf 3424547) (lf 18143619768341) (lf 18143619768341)) (node (lf 12685090997) (lf 116560447045686) (lf 12685090997) (lf 12685090997)) (lf 129206375243971) (lf 1062977070777794724)) (node (node (lf 2080595991) (lf 3359067) (lf 2080595991) (lf 2080595991)) (node (lf 105016045559963) (lf 136354072559706) (lf 105016045559963) (lf 105016045559963)) (lf 1531274456747122756) (lf 68726792429645)) (node (node (lf 1368103) (lf 15033475168) (lf 1368103) (lf 1368103)) (lf 105015911309487) (lf 8265118743802991411352) (lf 2072757))))) (node (node (node (node (node (lf 1335429) (lf 1040505) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 15704342533) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 140200551833775) (lf 1794139)) (node (node (lf 1695919) (lf 141304359002337) (lf 1695919) (lf 1695919)) (node (lf 3020251173) (lf 15302008932) (lf 3020251173) (lf 3020251173)) (lf 8412670172896167501956) (lf 69825364451407)) (node (node (lf 88520954929301) (lf 3227943) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015777091751) (lf 126456051843126) (lf 105015777091751) (lf 105015777091751)) (lf 129207314768067) (lf 131407277777095)) (node (node (lf 12819112095) (lf 3342685) (lf 12819112095) (lf 12819112095)) (node (lf 855787295844155546) (lf 128657893703776) (lf 855787295844155546) (lf 855787295844155546)) (lf 121510599237829) (lf 16980484331))) (node (node (node (lf 1351813) (lf 17249018089) (lf 1351813) (lf 1351813)) (node (lf 26940786663461) (lf 12483354682) (lf 26940786663461) (lf 26940786663461)) (lf 106115691421873) (lf 122060489179290)) (node (node (lf 10403094675) (lf 3162371) (lf 10403094675) (lf 10403094675)) (node (lf 15906349229) (lf 109961363914776) (lf 15906349229) (lf 15906349229)) (lf 8486466157489704943750) (lf 140202699579551)) (node (node (lf 32437673631771) (lf 3506485) (lf 32437673631771) (lf 32437673631771)) (node (lf 66524816023607) (lf 139650460008506) (lf 66524816023607) (lf 66524816023607)) (lf 14832738507) (lf 66527500738633)) (node (node (lf 87046200935750735069642768) (lf 3309933) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 68723570810909) (lf 138555109113976) (lf 68723570810909) (lf 68723570810909)) (lf 122060287959190) (lf 16040943847))) (node (node (node (lf 6198790635083801870468) (lf 14020102025498287898684) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128105521160359) (lf 15436144742) (lf 128105521160359) (lf 128105521160359)) (lf 9445602263833815416992) (lf 123709890978005)) (node (node (lf 117108525670547) (lf 3195149) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226791) (lf 116559507521576) (lf 12819226791) (lf 12819226791)) (lf 114912455614601) (lf 123710025179345)) (node (node (lf 120409073868947) (lf 3473729) (lf 120409073868947) (lf 120409073868947)) (node (lf 136901614297269) (lf 125357748158536) (lf 136901614297269) (lf 136901614297269)) (lf 14027448519) (lf 15638241449)) (node (node (lf 2885984291) (lf 3391869) (lf 2885984291) (lf 2885984291)) (lf 139100905971869) (lf 53332287332377) (lf 9372022478413690945710))) (node (node (node (lf 1679533) (lf 140754602934462) (lf 1679533) (lf 1679533)) (node (lf 102816082665643) (lf 12215001142) (lf 102816082665643) (lf 102816082665643)) (lf 55530505183301) (lf 9298167940976811344076)) (node (node (lf 118208171548823) (lf 3408153) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953460905) (lf 119858847760436) (lf 12953460905) (lf 12953460905)) (lf 50032947060803) (lf 57731139018789)) (node (node (lf 14832345243) (lf 3342673) (lf 14832345243) (lf 14832345243)) (node (lf 9150449853405433594024) (lf 123159664394326) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 123709085573321) (lf 130857723322570)) (node (node (lf 88253503491431971867082756) (lf 12080021509) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 69823216705567) (lf 119311441666201) (lf 1153052362330144944)))) (node (node (node (node (lf 1597575) (lf 1040487) (lf 1597575) (lf 1597575)) (node (lf 100617059377319) (lf 16912523388) (lf 100617059377319) (lf 100617059377319)) (lf 9371810785588751548574) (lf 12765570287955624935450)) (node (node (lf 270353) (lf 141304358969537) (lf 270353) (lf 270353)) (node (lf 4094009381) (lf 15704662122) (lf 4094009381) (lf 4094009381)) (lf 118210990497987) (lf 123710025195679)) (node (node (lf 119307817394325) (lf 3424553) (lf 119307817394325) (lf 119307817394325)) (node (lf 104465954168998) (lf 139650191573046) (lf 104465954168998) (lf 104465954168998)) (lf 1053962173263995074) (lf 130857454854342)) (node (node (lf 14966579355) (lf 3440993) (lf 14966579355) (lf 14966579355)) (node (lf 35738222026805) (lf 126459138850916) (lf 35738222026805) (lf 35738222026805)) (lf 14832804037) (lf 15906676941))) (node (node (node (lf 319495) (lf 16712016057) (lf 319495) (lf 319495)) (node (lf 89462576903014139050622984) (lf 13422878792) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 106115691323553) (lf 53332555816989)) (node (node (lf 29138736029715) (lf 3227907) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288719399) (lf 123155503644696) (lf 3288719399) (lf 3288719399)) (lf 44535120437257) (lf 9371950412022486253726)) (node (node (lf 50031738707987) (lf 3277113) (lf 50031738707987) (lf 50031738707987)) (node (lf 66524816023605) (lf 119859653066816) (lf 66524816023605) (lf 66524816023605)) (lf 15906513101) (lf 15638257893)) (node (node (lf 123705863954585) (lf 3482023) (lf 123705863954585) (lf 123705863954585)) (lf 139101174472891) (lf 1777753) (lf 17114718439))) (node (node (node (lf 368657) (lf 1153060608667254972) (lf 368657) (lf 368657)) (node (lf 8560118009301034123428) (lf 16644104312) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1450199766641705027) (lf 121510733455565)) (node (node (lf 117110136316053) (lf 3326221) (lf 117110136316053) (lf 117110136316053)) (node (lf 1450033) (lf 125355600674856) (lf 1450033) (lf 1450033)) (lf 114912455598217) (lf 141302345474265)) (node (node (lf 1286173) (lf 3424579) (lf 1286173) (lf 1286173)) (node (lf 101717107875993) (lf 138551887888456) (lf 101717107875993) (lf 101717107875993)) (lf 14966972619) (lf 15638012073)) (node (node (lf 11476983971) (lf 3506557) (lf 11476983971) (lf 11476983971)) (lf 9298010295745849426076) (lf 66526963769417) (lf 16040927441))) (node (node (node (lf 647185) (lf 70927023841401) (lf 647185) (lf 647185)) (node (lf 129205167038635) (lf 12886089792) (lf 129205167038635) (lf 129205167038635)) (lf 112713432342723) (lf 9298154428528259072156)) (node (node (lf 118209782145171) (lf 3162395) (lf 118209782145171) (lf 118209782145171)) (node (lf 33538661720085) (lf 128654940913716) (lf 33538661720085) (lf 33538661720085)) (lf 58829979607107) (lf 1603338648727093284)) (node (node (lf 12684861589) (lf 3473749) (lf 12684861589) (lf 12684861589)) (node (lf 1531963) (lf 136353804124246) (lf 1531963) (lf 1531963)) (lf 15101206733) (lf 130857655943338)) (node (node (lf 125906229436579) (lf 12483338298) (lf 125906229436579) (lf 125906229436579)) (lf 106115691405471) (lf 123709622493337) (lf 1153051262549885104)))) (node (node (node (node (lf 873787397950718084) (lf 843831) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005338427555) (lf 10201653272) (lf 127005338427555) (lf 127005338427555)) (lf 1581121) (lf 122610379350171)) (node (node (lf 1319057) (lf 17249050849) (lf 1319057) (lf 1319057)) (node (lf 11611234469) (lf 16912621692) (lf 11611234469) (lf 11611234469)) (lf 127008023060679) (lf 140202833862863)) (node (node (lf 119309428072601) (lf 3309867) (lf 119309428072601) (lf 119309428072601)) (node (lf 104465886920854) (lf 117660227125306) (lf 104465886920854) (lf 104465886920854)) (lf 6241787981) (lf 130857387475110)) (node (node (lf 8191210140627843104918) (lf 3391845) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723570860085) (lf 139653278580836) (lf 68723570860085) (lf 68723570860085)) (lf 990910679573102740) (lf 9298226494919463764140))) (node (node (node (lf 1368199) (lf 2072701) (lf 1368199) (lf 1368199)) (node (lf 89464347826477860678582280) (lf 14362402902) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 106115557105825) (lf 68725987057749)) (node (node (lf 46731190542357) (lf 3482023) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228243495) (lf 136349643374616) (lf 4228243495) (lf 4228243495)) (lf 99135754527523827993837576) (lf 106390194929471084095537232)) (node (node (lf 102815008792731) (lf 3506491) (lf 102815008792731) (lf 102815008792731)) (node (lf 35737953443865) (lf 128655746220096) (lf 35737953443865) (lf 35737953443865)) (lf 8707854109071898132676) (lf 16712016103)) (node (node (lf 123708011454621) (lf 3424633) (lf 123708011454621) (lf 123708011454621)) (lf 139100906021037) (lf 48934106603545) (lf 17114718383))) (node (node (node (lf 1286289) (lf 8523604031) (lf 1286289) (lf 1286289)) (node (lf 8560118009301034107016) (lf 17046757502) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 111063963566275) (lf 139103053766813)) (node (node (lf 7822230220957683957892) (lf 3260687) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11215908654132681342992) (lf 138549740404776) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 8560262142083443769540) (lf 9445746397716005191888)) (node (node (lf 4093911069) (lf 3408201) (lf 4093911069) (lf 4093911069)) (node (lf 136902151184565) (lf 123159530176596) (lf 136902151184565) (lf 136902151184565)) (lf 16040845519) (lf 61030211084363)) (node (node (lf 55528088969251) (lf 3408255) (lf 55528088969251) (lf 55528088969251)) (lf 35738356244527) (lf 123709622509781) (lf 17248919785))) (node (node (node (lf 1302673) (lf 70927023808577) (lf 1302673) (lf 1302673)) (node (lf 129205167022243) (lf 14228267092) (lf 129205167022243) (lf 129205167022243)) (lf 125908377182403) (lf 53332690034767)) (node (node (lf 7896026205551489900678) (lf 3211553) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1387141674136010772) (lf 102266795671606) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 120410416455883) (lf 15638241477)) (node (node (lf 1302559) (lf 3408215) (lf 1302559) (lf 1302559)) (node (lf 1414163272302936090) (lf 125358956118106) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 51133264076869) (lf 59930565189677)) (node (node (lf 8412526037914533249156) (lf 14362001413) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 140200686117047) (lf 136904298930329) (lf 2039989)))) (node (node (node (node (lf 303109) (lf 8658034777) (lf 303109) (lf 303109)) (node (lf 8486285992611741450374) (lf 12080701492) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 96718788228421268288241712) (lf 999920078253801626)) (node (node (lf 1543675923) (lf 17249018049) (lf 1543675923) (lf 1543675923)) (node (lf 12685025453) (lf 98966247473176) (lf 12685025453) (lf 12685025453)) (lf 127008023109831) (lf 122610245099679)) (node (node (lf 7969822186296669536392) (lf 3375413) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 31339772813337) (lf 126456320278586) (lf 31339772813337) (lf 31339772813337)) (lf 7315628109) (lf 57731273498665)) (node (node (lf 35736342732825) (lf 3539301) (lf 35736342732825) (lf 35736342732825)) (node (lf 68723839311925) (lf 139653412798566) (lf 68723839311925) (lf 68723839311925)) (lf 122610110881943) (lf 61030076833839))) (node (node (node (lf 79790579942186610048679940) (lf 1711438235534458972) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 92919941079177) (lf 15033491552) (lf 92919941079177) (lf 92919941079177)) (lf 9445602264933595545776) (lf 68725718556749)) (node (node (lf 83418980840616371454885892) (lf 3178761) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16040468655) (lf 100066832859176) (lf 16040468655) (lf 16040468655)) (lf 119310502125765) (lf 106390194929469984315408416)) (node (node (lf 120409073885339) (lf 3309887) (lf 120409073885339) (lf 120409073885339)) (node (lf 94300641436780481776779288) (lf 116561655005256) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 6376005711) (lf 136904835915945)) (node (node (lf 8265006124671624773776) (lf 3539321) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 139101174472885) (lf 66526426882121) (lf 140203773485263))) (node (node (node (lf 1417349) (lf 141304358756543) (lf 1417349) (lf 1417349)) (node (lf 58827831894059) (lf 11275477032) (lf 58827831894059) (lf 58827831894059)) (lf 46734412128323) (lf 139103322218701)) (node (node (lf 84023517546408279781031942) (lf 3162391) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953460911) (lf 105565196386356) (lf 12953460911) (lf 12953460911)) (lf 8560262142083443769480) (lf 9445746397715736690848)) (node (node (lf 6241624093) (lf 3162443) (lf 6241624093) (lf 6241624093)) (node (lf 136902151184553) (lf 136353669906516) (lf 136902151184553) (lf 136902151184553)) (lf 53331750395977) (lf 1630363545496281130)) (node (node (lf 29140078370853) (lf 1089553) (lf 29140078370853) (lf 29140078370853)) (lf 69823350956079) (lf 123709622509769) (lf 17248886993))) (node (node (node (lf 1433735) (lf 70926889394241) (lf 1433735) (lf 1433735)) (node (lf 1053944578930204834) (lf 14630920282) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 7822338331541218279556) (lf 53332690001951)) (node (node (lf 84628054252200188107210772) (lf 3227941) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12416622757) (lf 117659958689846) (lf 12416622757) (lf 12416622757)) (lf 129207314784459) (lf 1892455)) (node (node (lf 6375596059) (lf 3391835) (lf 6375596059) (lf 6375596059)) (node (lf 103916399583387) (lf 138553095848026) (lf 103916399583387) (lf 103916399583387)) (lf 1531274456747122708) (lf 68726792429613)) (node (node (lf 56627600613411) (lf 15301640197) (lf 56627600613411) (lf 56627600613411)) (lf 105015911309471) (lf 9150593986187843240088) (lf 1876181))))))
set_option maxRecDepth 524288 in
private def p2458780 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dc02d805900ae34e452d85ff066a02e469e838d072e29ac1f88383070a09ec00880150296142c34e861c9a7b210c69dc9cb116a248c1794d398bce34825e0cbc1136d34d654187f3152621ec4008a630b5e026404b8d35136a22cc4e388431a2a0e341cb8a6f14d6201c54d88931a6f0fc42214d359002298c3f98a931a5e1c64396872114be2a2c68b87f315261ebc699c711042634c64068a669a5f209419783210666201c4048a6f14ce297c54d8a8b1a5b0fdc68dc21319e120b604d809900b601643cb8d1b152620b441487ee9a5702e42bf4d1b952e2a3c543877300b601643cb8cdf150618dc04d809910f620fc4e389cb116622d44da89991a5229cc69587190e362a2c68d87e89a572a1c2d7809b012a20943758809101611645458a7b092e179c26d8a5b0e820cf452f4d298e4e11a43754cdf99be20a4693ca931a4b201c4488a9a9a27202c5494cdf8132344c549882d0fe6337a691cc450dd5229e45488a69a27342c04d80970dba202c53d86931a2d342e54b805b00ae18a42c48a770ce21b3c6858a931a2629cc2ef8d21901629ea68ccd1914cd347668e89bc9a3f026466f4d1d917215fa689c09b0132344c38c872115161fb468dc7af1a2f201c54d4d13951e16bc6898d0d150e16bc3f988011526298c68b89cb116a25b4405857f14f602e42f18a5a9a330fdc2224d178132025c68a8a6f107e2114437838d072e2a6c22183f114d5344e04d80990ee2344c3f74d15873e21f44214d138b5e2a3c4168a931a1a2a1c3978d1190122a2a687c0b905e534363b98d089a1702643f8882d0fe620a466f4d0988d21bac683cc430af9341612e82610c1a182c095812f09de13a45ee4d0383c633fc680cc390dd933fe05c81e306620bd267ec9c112bd0f2e229852509090f261e58063079133ee1c68446994315bc6504cf9869233de109825498930f0c6244cf58f6633ce10b871099e30d241874cb5893e32d2677c53500d219843cb4ced8a6211fa675c49d19d21c3c2d687b30f6203c40444ce9802a127438787130f660872673c531090933963d987ec99c7025c04d8a7b1506178436f4ce18f5e2a2a66fc05900b6026c3cb87ee99bb2d443958b9699b70cc401e810499b333645a4872b15a1336638e871f1589335e2d384c50b592f9632b8be499ab15442a287ec99a70fe43db886899a31ed42b487ec999f0fdc4334ccd8bea1b7a665c4950e1d33262b886e0998f17742d44cc58d221b5a661c7390e21330639d87ee997f0b9c21f4cbd8ae2137a65dc7ef057e1f9265cc20b0625256e4d7895a996f1a4424985aa996b1ec43874cb38e761c42658c4890e2d32be4128c3b1369266e3d48c02916f266c45b892505e925e64dc897892eb27544ba4cad872e0dd2655c96b13922632654c4510945329e0a3838a8f1f1e3c0344ca5937e08d4489c8bb1225243e4dc890e994732744214ca18f1e1fba5ecc79317b1327e1fb8c5c993b2efc4914c9b977e25b264cc3eb0621325e1098710992b10041c24c938dde31fc4864c918d4a323e3e18862991b125c3874c8b872e30ca623c213188d32261638088990f22d44c74c85928624864e4892099071a242d34c8192ae31fe4e4899698fb26f4475c99311d531ee24b85aa98f322d44db48ef938223ba63bc3af070931d62b587ea98e71a5c5fe4c718722210a637c925046a244645b891098db1a6c282862698d70d7c6314c6986920c52633c7af10c9319624e85ac98c70b9c2224c61936a317e4e489c698bb0d041884c5b869231661fb831498af175c34985a698ab1a7c2d64c5385ce111a628c5d70b4d313e2838626989b191c3104929917624a2618c35f1861312e3d7886298930f040344c4786860c4a45cc8b912e131162c08c43933626bc4b74c4185ea25c461fc993124d30f64ab8c3b939225aa61ccbeb1249274e4ea89d2986f0b9c1274c358d3a16b2619c62d108530c61738254985f15ac36e49079362241a498c8bd126130b63d787149857007c00e82f49847125c6114c2988f61382613c9bd096e257645c895c984b125c3894c238bb216a2610c739183f1ebc3f64bf997f2248260ec3470625306e39c87149833125c39e8712982f0e5c1784c1588d21bba602c5551809304e3e285550111304613b876e981f083439f8712981b1e9c3b74c0b8ee61d72604c9c5180f27544d04c0585960222601c88b10c530061cf887310812ffe442886697fb22145fdc7b510c52fe64e489b497ef2abc05c8ae8978f2f1c0014bf5880a2fce353886a97e322144324bef828e18825f6c3ef07092fae45b899a97d316bc2d28bae97cf22cc4b5857e97b7000c0f28bda97cb19540344be38ed21dbc153852900d12f863d4876891a7234c463c055115b22b446348a7914e000a5efc5070ed92f760018bdb80aa229c4e088c497af2f5c4684bd98f2a01a25ebc9c112c52f562828bd38d4218725e8c3a907092f3e1cf8840979b125c2d24bcb88d22d12246c48d1793140422b4bc780ea22ac4e188d2978b234c03a4bc3824a02b40554bc1907e2efe45a89ca977b114c3b34bbb81d216a25dcc2130e252ede1978af8976b2ed45b385cf16812ed62dd85bf16892ece5d88af9065e2b6a5d8c321064e2b7a5d7cbaf17622d4c2dd8b56976317142da8b66975f2d7c5b785b117112eb60a4800500d1) (q (ReplayFast.packedGroup 6 0x219a6fcc8a31bef15c43f64df587160e0c0b28be28f1f1e443c74df384260c3a6f8cdf1102620645b94df195fe20445874def95ee206458b4ded9016203457f4deb973e20445b5440f84320c5a206c40f010610326f4c9cb131e18f442181570d71379e25085470aaa1fa2332c3ff1809198e332866300d1379632f866100d110ae21a842b061d378e0ca84109bc316c42be4ddf87ea03941884ddd96420e4459b4ddb8a5e15ca6ecc87f1b5925ae4e4896b0af930f601e857d187a12da644c0371911375e3db8dd5880621926e9c6a517f9374616e87b70fd9372e0f185c31b95373e2e18d629b9b078c6e5c4691885372620488669b8f102435388669b83078c6e08d209b8b293c0444dc3832216b2468c9c111a1370661c82f09b47114c2854da1902a2da24d5c9c11355310e2be8c430ddd356e20083169107220c4314d538ee620fa640c7211ad6015c02d8c810fe2354a671c7a70e1d32066408737013602643d38ce29a73326c2be496d937225b2671c89d0fd932063908c810e42338c4458d5a933326e44cc4ce38e42026c04c87ed0f5e356a640c7311a711c863908a930fe2338a25ac4b519021baa474c9b911d1365e22a86269b0b102c4354ce38e422a4c3348d850d6222746714d858e422a4c02b805b1aa71fd43384ce18e3e359a4acc9b912b11c8653d87211a2d257e2ec8bcc8e4319a46d18a9712be2a0c43d872092bf19a44488da08e43257c3904c29802602a44a547218cd22a5c541805700b619c43908d85136a27244e3862910c6224c5378c711b2e29aa390c09b01321c643908a8b0f5e1fa4670870f0f0a125c6a98a868e431c6c3908a8714e617646144ce18ffe33826c2c80d1012299c54587af10d60fdc5378d85104a16bc2e78bcd14e536fe0748a669b7b1ee44314dbb81520e126dcc885189536de6888a929a4f22746934db5813602643b887730fd21e9c5474db3841a1c426d8cc7118c331844124c298e321c846144daf8baa2092614cc2914e536b61cf88429853026c04a8c289b57221c36f4c3f912e1b7a4b8c971187e0bca6d4c4590af9369e1c782f291ab235403a4da58f5e0fdc4344c87813602646434da3910a36864af8862936f068c44086b9136e20926cfc889199d26464c989909b2f365c2008a6710ba19a46018d989b3b004c0a3894a9b371ea44354c0998121d7a6ccc80d1525365e334886b1116257c5494d95911e026404b83f71b270d342224d91871a210a6c7c3971085360654787a90fd519a66c08a7b1a261fd43344d8d9086078c4e8892905e136066c08a9b0cd2201c3fa8a929b17244c11c4d898d72210c6c3cc5f1319361604b809506320c9c19d8a6714b603a42ee81209b0703a46634d8180ae016c349869d0cda1fec3344d7f8132025c406888114ce29bc1fb84429adb205c5334d2183c61bb2334c05b00ae34846b686930d3a19a26b6cd6d1536201c6b44d7d8e6e1fb26bdc09b012a125c39e85e509bd35e62e38d7783461ae26bac0b905e924ae4dc892a9ae7078c1788c39182935c6074834b024135be07481209adb348402d80570ce21a24337410d822204340554d6b902a2a2a643c7190fda1fbc3d7878d15161c6c54349b7990e26da6b3c1e30ddd348602d80571ace19c46908d698fe22a4a6b3ca7b1a2629ec02d805710222a6c34687f10cdd359604d80990f521e1c3f54d6388d215f26b0c68d0db9357e1a883129abb348454948b5916a25b42bf4d5b90222a6a6acc2190e2d355e10c87129aab204453d4d538e4e29ca6a8c8071525252e2858626917722ec4a54d4f993621126a6c845177f2efc4cc4d4b90da218a113c227083d352623386ea9a8f21f46a04d45868a34c26a1c6390afd35063b988409a7f11a42c04d399022205454d8a8b0e6e338269ac19f016a03fa68cc003120a22ae4e188aa9a170684469c8d300e9338604d809900b601643d788b30f2e1fa266fc28f05161092190c099012e0cbc1908d1914dd307e05a82f2934302e42c0499790122a4a2a0c38f084113c62d784f10fe22a4c2a08a6f1096344245ec32f071e0bc2425c7f11526212c38c8d171167026c04c8885183d212e3fc8a870ff629dc3fe8a630fe22a4c04d8099100e202c4068a9b14f6299c66f884b136a22cc4cb86ed0ee222f444287ee90971ff453187f115260cbc04d8097104a21b444089a11506212c34986dc99bf026404a81d303c6297c109873b04a12686197809b0132209443b880915362a2c3d787ea8a8313c43f88a930a8221244d08d16918b231402a49a192be20b4432495f901233822a0c54109e122f638c87390e7629cc52f88a983c630522a0c5410fe22a4c4038a9b105b0fdc69845418132025c44c844289e32a3c4ee8099012a022c03c8059152e337c541882d14ee1fd43ff880315262a1c531887b0ee6342c4d989b5117a22cc4d08997138e20fc420862d0c7618f41c683a5073e0e5c02a8a6f14d62314454895f1a6a0e0c12c827b0ec21d7c0e781cd0a8213c422586eb0e321ca41288a5e9a6b0fc468b4d0b9006298c3ff8a870fea2a4c2d78d2f0e4e29cc2ec8d20905b337c5418a970c6e20b43f988011526298c43d8d3514e634e45378d0b1a2d34e61cf832f1a7a02e469c8a5a9a172a5c66f8575150618dc4168d3514e61fcc549887b1002298c685807b00f2) (ReplayFast.packedGroup 6 0x3aa623b84569d4f1cbc3874ea58a8e15ca751c3e707ca234a001c0bd00062372750c12f17b93a7e39b870e94ff29fc007800b001a250274ec7af17393a6e4a68c071a0a1d7a74ccb6310222d4a74bcb9710222da247cc1a5116223e274ac46b0af93a4e5ab8b550cea2d4a748c96d13013a3e7478339065e2af2747cac306662b7a746c38f143d3a2e134876a9d132e243168b7c9d0f1a94353800e9d0b15242a984de9d0709dc6fa44cb899613443f44e81935a20344dc4b0996121dcc5824e7f831e052a73ec33d007a08e273dcb970e522b6273cc2c50592074273bc2170e2d39d613b8e2d0ed139ce71687669ce3021c2a7876f143609e2737c7390e1d39b62a9854f08ad39ae01c80350b5103de0c980f69cd3068c35d4e678aa6129a732c813101e2c1a731c3db07c62be2730cba50ee62e5a72fc18f029139763b986ea9cb7204c57b4e59973e395e40b8b0e9cab020403e86ac9c1f1f343eb87669b83064c07a4c7798ee37042e785d5155d37065a285d3154d31de5c48ab70ba22d3252bc47909b1294e23884d8946f290c51b404b812a012a527ca4f157e0c9454e4a4f866e0c8c5504a4394862d9c2e08aae944719a43278a22949703bc1884a47852a1da2521c5bb0ba62aaa51fc9af0b76005a51dc9410c5a26ba51bcb8916de16f455b4a3380ca0522517c039006e1c5a507c1cd141d28ae54f835315b5289e0f18c16944718543298a1b00d1287e19581e305e1286e3b3829b0edd285e0d183370849283e14b81f293f7078437649db8e3e370200bc9f9002d270e4fa89c2938327c44e049b993da26e24d8ca0f136126be4fe89ae935b28344d649939426264a4c4ca091311260e4f9898292ff27a44bf497d93c625f24bdca0512f52586500896092a727944a9495193de25424a0c9fb128127561f58c76811327840444033804600ca4e4c0271c1d012e011804a808f008c023404980460122020c08d008100fe046803e8087023402140418056010201fc02b007d010e01580428113276c044400f801e0222006c00d0111002e0058088802f28dc00b49c39466005a4e0ca2b002d26e651180169363294c00b49af947e005a4d6ca4f002d264e52b80169313292c00b4983945e005a4bfca1f002d25f650b801692f7291c00b49619486005a4a9ca1b002d25465138016928328ec00b407f80fe005a03ec07d002d00e601c8016806f00dc00b40338066005a040c081002d00d601a801680ab250402a4075931201d2465c9ad119522c64d688b0800726b400148af936222ba47fc9b111fd238e4d888e2918726c446149159386245246dc9c311b5240e4e0890291bf270446f48d9937223620e4c9b90391253e4e4897e9267272449948cf93aa233a4a6c9d512f924e64a6893891db253447645219326148246bc99311ad23f64c9898291f7264c4bd444f935e113a290c9610a41113e4a8844e91b3253c22748d792a6113a0e4c8fd0391233e47d81c880eb236403a48cb91ae01d202ac8cf00a9232646480549163232c02a40039162000a457c8af000535ce3958d729a131c746844ceb801e33aa674c00f19d1379e01c8de69aff21b46bf4d35865a34d23a8c3630ea1199601c86649bbf0d2c6ef4e538e3e3482643c885190d334e4498cd286430c641904c138072304a16bc09105ad0b5604882d4834b023c0d241a9811e06a20d3c08f034d02f600e80bc817f007405f41e7803e079a0f4c01f03d1037e01680de840b00bc1024207805e081a236c02108d9010600d8040807f006c01f45638126158a2b0c0930ac1010e00d80429c1f0a5c7074ddb8136376a654c039195135964428d6499db00a46764ce78052339a253c039094d128601c84a0894b00e425244a38072128a241c0290905012e019804a8ae7026c2b940d1804a034206ac02501a9034e01280d281af009406b42e981320ba20ddc0970375070604b81c0808f00cc0234049806601220dec0970379301601c8c0481e700d407940f5806a03d207bc03501ed088601b8220843b00dc10e40f9806a03e223fc02908fd036601280d883f7009c0fd41bf812e06fa111c0370445087e01b821e890b00a4242448180521202243c029090d07e601381f883eb009c0fa41f7804e07da0f9c02703e5380604b8e009c2300947084da38a4a368a1e5c029079539462f085a49c9f068c19684209c9b05cc3388e4b80ce0f42724c5050c39391e24f87169c8b1b7436b81b90c01390e2ab85490fd939063f3854b0fdd38fe28287bb0ecd26964d789a49c7b125c2ef84d69c7701140914e3983e2095a71bc2f1124726e44914e3582c21102719c267059938c60c783849c5f15bc36e4e2d8f121e2c0344e2b893e1562468c8d100e938a614d827a9c4f1a5c4344e258d26219a711c63d074e210a710c0b5074e0bca466c0551312233270fc62d16a9387640c8b528da71b4c3f7452f8fce14bc3f64e1b831211124bbcc5f12ed38660db8442915722ac0014e178c521872456c055115a246a4aac9b112a9385613a83829c2702b417947518ea217e441a4e11814e058c06b4e0f839a07e2706c0450231382e0e783829c1318b441f49c79392271c4204e078ea2179441a4bd78ac22f5c03a4e0584ee0e0a701c69d10d538060c18161037937f63a885e51bf937fe3a888349bfb227c41a4dfb9126))) (q (ReplayFast.packedGroup 6 0x1400380090fe226c41cf89ed063602e41798927117241743f98a00a0bb002400380051de2415c4c14ef18b963bc2812c9ed204a3faa82dc1e31a020bd2359c0b90d6541664fe90578e9640f282ac54d0b5940de2fb9036a0a70d842fc9051913e1d2c41a504f83c63b42826cd3b1081412e3a68fdea0931ecc1608710a08f087438b50458f422342821c0a1026141061c182c104f540fe1ae8f86a07b00a401185710bbe138265fc899197d40ee0028009000e40e63fd89c2a06f0d847c350358012001c00285e10bee17cc4fc897d13e611a47d74f87804a008c7c350338bee3e1a815cfdf13c940964f6902b204a0fe41fd80890d4a3efa812d0252063224c432502f84ea0222816c2df08853f9e4448fe6a0574094814c89310c540964f68009000e00147ea90252041409e0218100a04b0fec44788670d4e3efa811c0b91f2d408640689aca03f002400380050c52187451d501d87a619cc4354ee787b23b9a80dc88710c540662f385a6a02f1a3443350158f8a0222809c20f07e60c52808c5050111403e13a8768a01b1e9c785500b900e284a804c80912f5401e1fb8c66a00b1ec43884fdf8046009c7ef50038ae21382800c86510ce1edc3da8fff8d3202227fec80b13593fee40589f89ff3201c4d64ff79fca005a7fac19902313fce40689ec9fe321947eac7b71fa93fbe38882bb05d13fb638787130f6608727f5c81314253fa602e80250046048c08f80e7037d1ace0f186b305e933860048007000a1cdc3a6897b19c2254a7f3c8650d4e1a941fc80889fcb00940118f1a9fc71a243108f9119053f861cf8d729fbf0b9c12b4f199e320bd27e7c7431f9e2802691c4691a453f76091811f030a06fa7edc1a31a563f6665586b89faf1d2c4c14fd58f6a02227e9c3f11fa3223c4334fcf8012001c002874d0e96254c6b989f29f9b11ac2318bdc9f9720444fc4fc98a9e18920d6c025004606b407281189f8f20644f64fc5831a102a7e1c1191f8306240df4fbf903227e27dec1e50dd93eee03280630f2d3ee63a584e0878f0f141e380689f6f18ac7664fb5987616024d0c5b713413ece09f86249f631e143f24faf8b6e02e47d6c9710b013eae22884a69f5316dc6954fa7870a0a641c54fa583c63dba7d1c3a3033e10927d0c18903753e7e20083829f3b2a0c006800b135d3e6e310862702e6149c0344bdb83ba2f6a7ccc3a50efe21027cbc3970c623bfa7cac6a50f8621aa7c9c8951c493e460c580f29f1f084c1a882529f1b02bc1794e37873e0cb471b47498e923e2e02284dc9f13003400780349f0f06e40914f8588fe1bf27c1c7a70e2133162b58cc49f0315bc3704f7f83720d2c0914f7d88a211fa7bdc2e50fd53de63fa87f316b13b3e0dc8ece927324e44e84ecf86963b3a687c32d1a1d3dde260845109013dd622a854d09413dce34a86911dbd3dc6015802f1482078c11a4721812e026c39086dc9deb3bd40f18a849edf266437646699ede025c04d86690dc135c60dc85e31ae13dbe04b809b0dbd3db611c8235055e0b5a7b5c05512cd3c4e1ca8f129ed30ccc1958b389ecf177c5e64de9931e37a475d88c49b0f361c41f4f658bce3b027b1c4530a4a12027b0cd870d753d7e78f8d8e9187230c4644f5d8342057435c4f5b993a363a7acc3311a1d3d5e6c78d870d6d3d561968eec9ea71cf46464f518bca2f324c5c94d13153d3e2a6850a9e8b3d1430e4f498c5e3d227a6c3db1e970e3c7274f49825618327a3c03d096d3d160c786248a2f1af428b86b89e87086c38b4f419d822aca79fc4e30ecd3cf610a830e9e77058c05380d09e7324cc4a14f378e66323260fc395183d3cd612c87689e6716bc2e28baf1d822ada1ccc39910820a241b94f3187b63ca2063c0c702e93cbe3f287671e5b148c2b94f2b88b615f2794c39103461082793ca630016003c006897e9c3f18dc70f4f2586963ada4c2c71f0ddd190e32188b113093c8e00689529e4300344d64f1f939e264435c4ebb8c763aea78ec2e50fdd3c6e074811e9e33249c47581009e2f0bc41c98f1583aa2f72789c0bb05ed3c462f48ec09e1f02cc2bf4f0991a23c245e24f0d816e0412785c73919193c26462845f1155028e05180de8d67249c47588b9124a256c05c85c7007a11a46b18cdb0d6612ea783c8d1178a235445788c51db2117a782c1cf04f13c0e1b085e9106a377c07485a70b520c44189869b0e160fcc006821e808302ec05988c51192229c46181ff008208d2776c38f1dd93c0659e83d5161d3bfe4b8857e9dfb03a477c4efb9dee08642d6869b1dbd3be62f384970b513bde10c849f1dbd3bd6046809104713bce092862088bf117c2be4ef188d21612777c5e509c13bb605c8e4f1dd732141794ee984da1da2773c38f033a1082772c3951dc702ec1794ee18312110a76fc00f001600da76ec03d09753b6e2a78da29db318e431a88c69daf11a44b6857c9dab02e46208ecc9da718d475d4ed18e563052767c0e902393b362e38d2a9d9702e454e4ec981d2308a763ca89148a234a762c5531bbe1aaa761c5dd1d8303a42d34da7815a369a75fc55b0fd53af60e988bc9d77157c35b4eb98456107a75bc0e906210e4e1c98eb583be0bc2759c935130234141b94eb19d622d5c2d98b449d6316c42dc8b3e9d5f18ac2bf4ead8aba234a755c5550941) (q (ReplayFast.packedGroup 6 0x277c4ec801905ea3ad405c80409f9f42544548a009a2b0024003800520ce34544fe889d035a27c451d89f51a2a27f4003800500121fdc4bf839f212a280481a8007000a00243fb897f073e3f3a7ffd0351f9f3f3c41a4fdd844e1004432830f10ce0b247ff4d15800e001400487f712fe089c84a8a01147627d401280230d62345450990bb13c642247ee85f9216627e44f9811908d203943f889b10c6e37844b689cb1b1e25444458fd517e542ee003800500121fdc4bf8a3b13ea27c40d690aba0c2419a68ac007000a002468a90678fe226c27eec05d004a008c7ee4d15800e001400487f712fe28ec4fa89f1035a204400b908920c225f251dc7f514752fce20088649477001c0028009100625fc4f881ad135a28ec85590670c52196c4d88d15139631e44128809100e1c645028bf3142542ae0048005000e41967fd89ac947700240028007135a42ac4be89f113fa28ec00380050012200c4bf81ad212a2804113831106260f4c3fd89b1073e393c4a28c79104a20243948a050426279251dc9fd0012001400390ab12fa200c4bf89f1035a425450082270046009c51d83d3061a1fec4d8839f1c9e251463c88250e321ca48324a3b844e00140048007100642ac405801701e225f485b8a3b203f1fec4d84a3b936a317c0038005001225fc4f8805f00ba20dc1e8901f1476345285bc1ad212a2804113882510121ca45028df313c9407e1cf89fd212a28040048007000a26d44df8c5f117635047278989216e25441c182750112141434d901f1b5942de02e800506de0f6c6388149142618a434e8620a15742ac2ee8ffaa167089c02e810b037e061c18850ab844e3f947fd5089a112089a0d6c3190012001c00290ab141a1fdc4bf81ad12fa0cc419689e5209627020d6c1ad142642ac5068319044e002400380051022005c844c5e91fc906b6003800500120c648558a0d0fee25fc0d689f106560cb44f289e3216625ec7e8822700ba0094011840921120c3408c90b7023d422601180270e9a094a7e8c227062203a485a41ad863242ac50681ad044e0fdc003800500121fdc4bf897d06623f444f25015800e405484441ad844e06b41fb888f1fe142e623486370af942de2fb81be9fa3002400280070632089c6f9897b1fa242d640a89f89fa3089c18c830f041e0c44003800500121fdc4bf80e901e225f4044832d0d4a3f444e050b3844e008c0138f8f8e7e3e3a855c319044e008c0138809140a42ac85982270012001c0028339214e2702859c2271012281418c8009000e00146f9831112a60cf44f1880b01d2005a817d0a3205d42c61138809100e281450990af87ee37ca856c38d0c6e210a7fac227004a008c1e9830d1fea108a855c9e50e76084c12950a9844e429e1fb900aa14b18742ab8766a1471efc350886aa1431c5c84fc30d0b5942560048007000a1fcc4d690952011427643587cd10cd426e05c8fbea1330d2c0748c98a12f03a42f18c82a12b002400380050fe626b4397880b2127005c8058bf3844e1ebc388821b196a02242048bf2a123224c803508f880e1024044508d858e087a845c1a3017203fa844c2c9043d421e420908598be250a81fc21f062d408644983f710c927b62d78009000e00144fc8a3f0b8240fc4f142278012001c00289ed044e4082841c53d0ac514fe35f853f0ac1420602e80610cda185c35186a120ea0222113c2270fee27a283dc88b10cd3ffe34b8ffea0bf002400380050b9a16d44f1801720f61a4c82f507fa0d62792812c63110853efe318857e844f27b41138fbe9d6b0e6c75a4fe987360bc47f1c28b083d3f1e3d7886a91c321fc31b8d8e844f3f8c4f189ed0012001c00288e1044e3f8c4f180e70046009408d805d204a3f1c7f44ff380ba009401185dd1fd7046c7f4cfc10b4d089e4f68feb1fc6278c8128fc7044e001400480070d3a25044fe89ed13e20c6c83f89f50c563fcc50685e90fe21fcc7f489b114020d8c43f839f1b1a254a83fc05d0052009403085dd0ff619b42cb506f84ea0e2a495c88111071fc45064227844e220c4f648c3918600fa441c80d102e283450290151105089e8128fc700ba06fc7f189e313da0bac02f8009000e00144d883d120de089c470c5e920410c1646388e0844f40947e38fe313c627b401280230012001c0028fe90236036c810902513e20e7c7e389fd10fe3f8c4f189ed0012001c00287f506c627d44a986371bb20c6c4e589d1124624ac45d82f1044e0c1282fcfd510c53f1e82f8a13000a00240038fc7002e1a4c7f189e320f627b44068817141a28144468863202b1f0c80a506fa04a27c44f6805f0012001c00283d307aa25441c1906f10d541f634985e30b4d41ee2f18025004606bc073811aa0f30b043b450778596104a83ac27508060e2a839c39f10e6107a78ac1df1e293b8e1ce8ee2a0e32244431454186360f542a0506f858a02243df827aa0db260c835c02900461d3c8015069805200942cb4fe393da002400380051fc64082833c029004a175c2cb506584a627920e2c1c517b93f8e4f6902513e20c6c0048007000a3f8c4fe87f113624184831c7f5138541861cf80b90c6e171c77f505f902627b27f1c9ed1fc63efa4b8c0b90b6e25c46954fe381f6002400380050bc21fd44fa905f0c521fc44d886311fc6250282fd02513e2) (ReplayFast.packedGroup 6 0x118c463898301ba23043a080170086125c08284dd0346177c4fe40dd93be276400c88c5118e229c46080dd204d40261cd81e505f101860048007000a089c013806106a2117a7fac69f0b4d3f7e25185ac9f9738dc4e5406180c242d2670c5711f712eb60048007000a18dc4f0c803138501867fa8ce100c2089c37f84010d3a2782030cce1044e0024003800512a6009c0308fde93c3359c7ea886a80c33f2c4f889ef2012089c84a8a010e3e009c0d689e100be0174004800700c200147468927124222e44da8825141a0d4c3fa897d13ea02e46b989830bca203c2bf8a130c521a7431085a703162eb2670c009000e001401381ad128233848155009871e40244f4502b93de089c0048007000a2024506834706a61fd44bf897d13ea40568119066a0130024003800507221ff44d84ff9871e276a670c22719c210047fac80f14253f7e7ef89e899c3001402e86ff1ace052c00480071282425450089530e3e009c0d682271fea25fc6708927124222e44da8825141a0d4c3fa897d13ea02e47df90669feb00140048007004e089c7efc34708bd33860048007000a254c01381ad212a280411381e319c20d4c3fa897d13ea02e417c8fcf871a0e127e5c027044e00240038005069a117a6b3c227000e020c078903e99c30024003800508bf20244d6404181e20c5a01fc3a7016a0be2013c03f044e010450983f706220c3c0138893048b219443381932029009e01f80270e9e3f7a044cd67043d0106013803f0012001c0028ff920a217947e540278012001c002845f135a3fec4f9808913ea06b402087190012001c002845f135a20944da803f044e33847f2900b00120014003897d044e01741fb8311061e03c47e789fd037a009c4d8888910ca11141229014804f317c61d9095140200940048007000a009c31b90ad1de20c0405c897e9f9f089c7c9c3f71f2533860448009000e001422f89ad007e089c670831101d218144038f931425359e164907899c300240038005135a42a401f4089835a010438c8009000e001422f89ad104a26d462f803f044e338485380890012001400389ad044e0c442cf8dfb2015345622087e10879022600380050012200c4bf822720d218a43fd89b11b1e25441f58c99061e03c4002800700121fec4d890690c524254500805d108620fc1c687710ee60e141c189890296185c30c82c10b4a1d9c2aa80888917122c1134ce18012001c002845f20c928ee2f78f8688bf01044f9803f0012001c0028a0920c627f484a8a01000e001400487f712fe11a422f899d117215f431b9066941342545008007000a00243fb897f13e640dc4be87f513ea11a405c8c450012001400387f712fe1fd44fa845fa12a28042348ce0808327cc01f9095140200240038005008228343fb897f2096254c39587f513ea11a450489fd206e25f405c845f0b01282684a8a01007e1fd44fa8469000a001c00487f113621fdc4bf904b12a6078c39586371885117e4b78beb08bd010601f902b035a425450089f30e4e20944da8c5f004a00240038005004e28244f487fd0602200c4d8838d13ea42b46a089fd00822622504c9f3035a42545008727104a26ec48889b518fe00fc0f1845f0dda425450081e313e61c9c1138009000e00143b88a3b14121dcc4d88899101228148548311061e07f410d8231059e39042228185011128ee0028009000e425450089f308d2270c393900913e6089c00487a719c61c440fe8231046a0b3c01e8de713c6122e2ee8fe488bf42546b38a0085df1174377403f88be27bc4f88007000a00247e7897f071e34544d69095140228ec4fa81ad044e0bbc4c1803f1fea42dc188830f136a248474682f313ca02e4107848b13c53fd60038005001234544d6900b1fa3423c1134fcf80be0174012802706021ff41e6403f807e002400380051a2a26b401480230ad2136c2498ffa88bf00fc0148025004600240038005004e117c180897f2166005c1778983207a27f47e88fcf0ad2124c26d4fd18012001c0028d15135a28ec4fa89f1035a089c85b8311137a23ac81a4fcf844e0ffc1fe808885df00fc0048007000a34544d68a3b13ea27c40d690951402089c01180270e4e11a441289b5137e31fc45d8fcf13ca094c109825712f60b3c60a8fb501720bbc4f18ff51fa142ce0048007000a34547fe445f844e117c8598a1308022214188886510ce064c7ea50b3800e00140048d151ff1422e2b587e4a06b089c0048007000a036c074908b12f93f760d180fe88bf002400380051a2a26b422f900a917f1dcc504445f800a001c00489b11a2a26b451d89f5044e100422f90b713fa26d431b8c5f1b21122e072808888bf22447ee403f8012001c00281ad1a2a26b438c8825136a317c4f88027004a00fc4f48301071a425450087fd1362351c4c48a3b13ea06b438c8825136a317c421863713fa01060048007000a20244058807140a005c5098693112236f201fc1ad0012001c0028d15135a1c6441289bb12b624444da8921187631fc84a8a01147627d44f889d9003201044f2874f0e7627cc4bd84690dd6305414881dd1f6a02cc05c80bb0916146428f845f0976229c45f803e8917277c4ec8019118e231446088a7007e122c25b40418e3242545008009000e00140f18fcf13061ce44bd898508d6118c84a8a0103c6)))) (q (q (ReplayFast.packedGroup 6 0x2400380050fee200c4d689f50b9a16d44f18f1b002d009e00c85af0012001c002802706320184506845f13c61fd44fa81ad0aee260c4fe8f8713e20cac83f445f88be27e40308a0d0012001c00285b720c5117e0308a0d063216bc0048007000a1fd484489f512fa06b42bb8331065a260c4fe89e5138222846ff4061863216bc1138025004600240038005065e0ccc19a89c113ca278c78d89ec804f00642d78227005200940118009000e00140138061135a17242e685c50b6a260c4f189fd002e03a408d845f140a125c2d586cb09b1117e0048007000a117c030c027003216bc1138009000e00142bb89fd00c227941a881ad20d915de1138009000e00142e385b113c6005c1a9908880c3009c00c85af0012001c0028061113a20d4245cfd7035b16bc1138009000e00142e585b31fee278a030d0951402078c0138019044e0024003800506a625f42e585b70172260c00b88c112f622dc4c2857705ea249c45c905c804f00240038005138601740028007001200644e187fb136216bc8348629212a2804013883f139626640d6806113c906b60f187290dd901861cd85af044e0024003800520d601844f9402780320014004800713860e6c2d790951402089c01381e313ca41ac4f987f5135a01862df85d5002e278c1a7848a804f001400380090032270c3fd89b1004e26242d79069035a0184509453d8736089c0048007000a1fd44d685c113c60d2c51d439b844e0024003800513fa1fd44d68a3f0ba6278c24580e906963fca0d6c629106e06b44f782299eb6305a0d6c7a9044e1004432886b11224202030c80700bb1fd45064027a12a28040048007000a1dcc80f4019844e00240038005004e00644f18353135a0174805405f8f7a403a02ec0050012001c84a8a01044e009c00c89e3068a25fc1a7895303c60d2c4f88353135a06b43948825136a248445e895118be0184502805f00ba10043d78c6710d622144d883d1073e3e7c64a8e7f031e08a445f88408453089c200902e80871ee44324019873600240038005004e089c02189e9068e26b40308a05136208a44c18019175a27f439c903d1ff5006600c804313d2001400380091362009c11381ad068e26b484a8a010686254c3948bc1104908a600c804313d2200c4fa8005000e00240138227035a0d1c4d6909514020d0c4a98729104a26d463f8d288033010c4f48019100627d40028007001226c40138227035a0d1c4d6909514020d0c4a98729104a26d461d8773107a26246b1853d130500660028007001226c462281ad004e089c02189e9068e26b484a8a010686254c3948825137e22ec4dd895b136a317c1a089f113be00646a389891f6a08a47d18a1710821df4374853d118e27cc801c9651fdf00f476e9083096d14f60308a05044e009c02189e906860d0402f87710f4e1ce47f790028453002400380051362009c113804313d20d044f881ad068e26b484a8a010686254c3948825136a317c6a3898900c2281416787a710821dc41149003130508a60048007000a26c40138227008627a40d68347135a4254500834312a61ca44128fb5045226ec4ad86e91dba12dc29e89e1212a28043be8c45035a00240038005004e089c02189e9068e26b41a189530e5220944da8c5f13be00644218bad0c823dac2b14fb580c228140048007000a26c40138227008627a41a089f1035a0d1c4d6909514020d0c4a98729104a26d462f8d47131226ec4888c7f10821dc43d38fb5059e1bbc80189f308d22782801c1ad0012001c0028027044e010c4f48347135a4254500834312a61ca441289bd13220d044f88061140a1ce43f4855b0ae227f40d18bad0d7d3ed684a8a010e52002400380051cfa08c44c181fd198531160d68009000e00140138227008627a41a389ad212a28041a189530e5220944da8c5f068227c41cd89b113b31dfc1d088408737010c3fe89e88087001400480070086270c07d89d9073531060c580f48f971f2c36e49d9804e018450282eb082e002400380050fea26b41b6880b0e76424a4a0c73b192d0e6e0028009000e42545008227004e06b44e0834d069226b44a9872903c620944da892105e2002400380050086270c0048007000a270480f81ad0012001c0028027044e0d344d6909514020d244a98729104a26d44a7892118fe078c0308a05144e25441f586ed000a002400390951402289c4a8838d0ee220f43b98989070a0e0c3d3812504ea1d9c2718611128205148084043a12a280401381ad044e00240038005008627041a68349135a254c39480dd904a26d44908cfe808702e484a8a0105d603ec0308a05004e06b401480230012001c002841700860e6c8048921128626d406e895306da0b4c50b8c2d13fa260c2f9873d2005010e05c9095140206b402181e3188202e44ec8580985b11a4622904e93b3010c20b802705d603ec112836d1062425450081ad008601845028417004e0bac07d822506da0024002800708d2260c39e8029004613842b890ab13f9230639e80290046125c2f284dc8087018450281ad13ca03744da89bd11d6010a06ec009000e0014113802706a226b40308a05042606b484a8a01104a202c38c8727002e201c4c18497185a284a021c9e50172425450089df0052008c00480070032001449082f51dc607747da846b08d2) (q (ReplayFast.packedGroup 6 0x349452d84f1152e026c04b807900ee01ec69390111536202c40c8a9314ce32046ca86dd0a7a29bc3398ff114fe34ac4b4896d129a272c306902518e204941c68c9514d534ae2db8d2b0fee298a808c8111a49403e0e7838a9f3702e417c4d2594f63494549889d1f35402e64d8fbe9a4b34943908d169ad30e4442043a18742107a278c89709e13596283861c97731cd45dc44f19ad2345c3348d6509e140264428862851b0a3420f5001862e091c1884fff828e0e227fec7730dd93fee2348a729fef044406c4f6b9ed615827f9c9650ac13fc603c807700f618dc3188a830d1a29fa7f3c631107d3f963b98fc89faf42142104fd59a7220fa7e8c1470c493f2631b85c31a11360604d80990ee21dcc6c04fb58f522a3a7d1cbeb139a20fa69bc099012e34da7cdc5e10cd11c8653d86930e4135b66ca8d6c9f1311141f883ce9f0f026404a8213069e09527b9c097012a01e403b807b0242046c1ac80ad1e4e0e7c8264f5b8246048405280f897bb07745ee4f1b89be3eac2704efb87d63bec0b18bd09df7200403183eb06820c041878383070a073c0b081f5047610f277bc2e70fcd340639581e31a023a3276fc80f164d3a0e189908d062139fe00980d29ceb09dc3b64e6b92da160272ac3b1076601a271ec69f1c5b050c3104df58a6a05cc0344de58ae21ce453384970bbe38f46fa8e2d1bca395424283cb0a6639ac7398bd90d2a1b640c285aa9ce71ec434885589cd71ecc38a82bb0fd13956611895f03261a445ec87b31e1538b66fa8a670e72125c2ef85711c7a37942988ce70cba308c4af806903261b0c3488bd905b233926faca670e72125c2ef85711bca137c79b8cb50e261ecc5ec86950b56039c0768047041a00ca6f2c0150e1e169438987b313f536964cc86ee9acf097c3b14d618ae217ac36b4d498e7633be108871099c31df46a441579d761adc35c855d02ae234a624c6a7188b0fec4334be591122f8e3e28bdb87f221925ecca67001a002c00789b89783226417387ee975b28fc59d8877175528fe437887d167928ee39d821c945f15c445186e09447008400f86f294271ce43d38ce30e22124410c8038941b01544d4878094133f243104a0594b60034007800b12f928064338dc1062d27f640c881716d500160028f9a878f00141e349fb800a3dca4fcc0051f1127d60028ef693e7001476f49f1800a3bea4f7c0051ce927b60028e8280ff001403f49e9800a39524f2c0051ce5278e0028a2280fb001403e4035800a00d2040c005010100de002803693c300147354039800a00e24efc005145d198e00286628f1f00143c74985800a3792495c0051be923060028e2c917f001467748b7800a2f62441c005189116fe0028be480d300140344577800a2f8a29ec09b012e358226cc5290a15122e2f8811a848b1494284422782ca05220f0c2810551075e0b681bc835b0e7c423402788d6118c5ed40258ae21ce426d40198dda27ec00c402383c200660eb8bdc80130d241f58df2800f077417a4005804e002400380051ffa1fc400c8009000e00144d8824513e221f443f8a0d13fa008c2f685f313ea00944f94023800e00140048019136209144f8887d141a008c4f99063004b00240038005044e00644d8824513e221f450681ad06a2254c1a3897f06a625f40129095140200a605c8c2c804700640028007001226c412289f110fe27f443e8a0d0052008c67041ad803200140038009136209144f8887f13fa21f450687f712fe122c196832b13c627942fb81ac8917001c0028009003226c412289f110fa28343fb897f10da21fc4fe839f0fea27d484a8fff140109160028007001226c40128019212a28041138245142621bc4388a0d13fa1fd41a6904b206e27d43fb895312fa25fc05c8c2d1306117e2f99050848b09144fe822707ee00644369000848b089c1fb8005000e00244d8801910da21ec506834d20960c3c1228310804f006443682270012001c0028017004e27f422f89b110f621fc4388a0d1382284c1a683f709163fc222fc0050012001c00b802713fa006422f892b13e1117e0028009000e005c01389fd0032089c3f889ad10ea284c6cf86a71faa3f9a013c2270012001c00280271382117c4f28349209642c44d6448b844e0fd4078831088bf00240028007044a117c4d6900b000e002400280271382006443682270d260fdc2458d671faa21a2245c0070012001401389c1003221b411386931b49117e0048005000e089c01389c1004a006443685e120ae0d345048834804f006484a8a010012001c0028027136221f450687f50bc2415c4fa87f713e625fc1cf81ad12a60e6e1958d72835b0064436822700c30d4402ec74d1069009e00c8027142621dc4414027803221b47128c731fa1009600c886d044e002400380050b5e00944f18027135a017400b8fe5069627c443e888110ee26c44fe8a1320be40ea02ec009000e001401389ad003216d44e1903b136221f429e89c0804f00944f185af003221b41138009000e00141a987f5106a122c4fa40258012001c002802513ea16dc2e585cd0b8e005c4c190591419009602e8005000e00243fd89b10736006411385c110fa21bc00b89c11f26284a00cc2270012001c0028019004e27a40128347068a26b44be85cd13c1009601389e9003216bc11380250046) (ReplayFast.packedGroup 6 0x26d42c28c5f0f9a1f5c3b486e300b2210c638838d14d609dc0fa8d450601161661d805b14b613c454180ad019e29dc31b857e86b3317c61d8c7f00b6296c54985bb1276015c54b8097011621b43a7835914e60c84421838d100629dc60a846903a6161405683008b77015c54b80971aa22a6c4498a6f152601e403b807b1e4e0cbc1cf85bb138e078c52f873b1a21271e0458a9300ae21b441289b512420bc22ddc05715261f342788a830b76173c53d8a731e163442416c2770ed10efe04b8d511536015c4498a6f011621b4549880d1012202c5338a8b14f636d439d83be812f354454d8057112629bc045886d1526016c52d8097101a20244058a67151629ec7c38db5077f297c19c8c21104a271c53140979aa22a6c04d80990ee21dcc7da87e881172a4c02d8a5b0e321c6c3948a8b14be3e1c69840579526354454d80570e32321c04a40579526016c52d8d511536026404b808b152e015c1df8355105a11121dfc93b09e22a0c43d82d514de0efc52f8339138e209249dc4f11506171449d432189e20c8454143bf80b6296c1ac83bf064e34ce533805b14b620244058a8b14f6347e1098cb181d20c4a1dfc05b14b60efc2788a8310f632c441243bf89e22a0c2e783bf14e532c62788a8310f60b544e3c9b518be13c4541883f064318dc49d405789e22a0c54b887b05aa354454d807900ee01ec793832100ae29bc1cf8cb1138e26d2658c4f1150621ec6108a5f00b6296c412880b0b5e203453d8dbf1ee530861cf8fa51167272c42040579aa22a6c02d8a5b00ae0d2c69840578132025c02c80571f12111a045c08b1525212e105830e8a7b004406b43bf86b213c454180970b5e171471d80cf14ed022e6a88a9b09e22a0c4048a8b11661ce453985cf109629bc8038d3080b7022c6a88a9b09e22a0c02d8a8b077e2a5c4048a9310fe35b4537408b8a7a0efc54b82d509e22a0c02d8a8b01162fac4048a93139a20fc31b8d9485ab35446c08a9a8563108421282b105a927762108425118e0ac448d82d4932f1ea4449890387e2219235aca6b071a1ad2045c08b00b62a2c3fa89968d6b240c537453d80b62a2c6a88a9b1116265a045c08b077f016c54587f1132d022e53b8d5115362a5c045888b1b02025438c874b1ff61baa04acd5115361b8c04d80990fda1ea468f408b9b6e016e0458a730e720efc29e808b14e6354454d80fb0dc61ebc278809b012a016c3878c8d092217fc24284e08a7b022c5398d51153613c4541809b013201e403b807b077e2a4c2e9853d1af6407c1098a5f0e52200c79386b517d626ec412886d18411ad60f18d511536026c04c86ed0ee21ebc39c87e88a7b022c5398d5514cd0efe6a882b71535022e6a88a9b0f5e0adc549808b14be1cec699408b8a7a0efc4368d5115360adc549889314de0cec6d789bb122226d461d8885152e022c01e823503c6298c35a893b900629da483c8b111ba02fa35ac4f11506174485c43bf9aa22a6c15b8a930f5e14f42788a830ba2022c04d80990fda1cec52f833d007a0efc04c809b1aa22a6c3d787ed0e76297c3f58771056e2a4c29e86ed1a521ad453b43bf9aa22a6c2788a83133e2fac48989bb046a20940f1888110f635fc5318a6f077e2a5a35ac1e31006298a29ecd5115361c9c54982b7911614f2045c08b14ce07f415b87110e6e366215bcd510f5e2a6a102c7f1152d022e6a88a9b0f5e022c54981fd0e6e1c42045cd511536081453783f7202229cc045803d203e1c9c2788a830ba207f418b80db056e239c4ab89b50206209435a84b90f5e32c215bc08b00f601e403b820514de07f46a88a9b07ee0c3c1a08f27203e4044539872712420adc5358907086a319a483cd511536240e4498d36856f13c45418a270d662a5c3fd8a76840b4044539808b007a08946a88a9b203e1c9c40d84f1150617440fe80fb082e068c4408daf137a26fc47588bb0206036c18b831307a610041b6842114d60e443fe8a968117297c0fe8d511536022c537818187ee33c2045c07b00f201dc52f902b1e4e354454d901f202229cc393830309e22a0c2e881fd0dfe068c4408daf136a26f44df8c7f124223ac4c888bb205e0c5c06d80ff020634d405c8a77206a0adc1028903120e246449d808b03020fa41c788bd084a337c16a408b8e4e13c4541808b13ba1af428b84af11920794377503589e22a0c0d18421073e1fec54b502f89e22a0c1e984011e9629aa815c1fd013202541a190278e76095280fc319067a0cec52f90af14dd40466a88a9b03fa330a6bdcd5119862a6a6aac819101a29ec6bd8a9299871ebc6614d519aaa35426aec3af1132213a6aacd9509e22a0c4078a8b0fe22a5c4388d5d0c6e20fc4e5896d202229cc6bd8d54a02313c46e78a829fe318dc41f4fab9f723eac26f4ec98a3e146435f4db589e22a0c2e285d30b9e29dc52d8ec914e536563fa8a769afb08640fd81d09ad70cb48304d5d8e6e36d2640c455094513c62788c80915b22b416a44f1913a13c2334c011029113c62788a770cd217b42eb8d5c9a570e8c692c64110851c8631f84650af913c63908a9b1aa213c42fb889d0cd11c8644887209a271dc43b347218e4213c433485f71a2513c62788c819526202c69244f189e2349464090111535349e4768100990321b46b5853d813602643d78d7c89e3))) (q (ReplayFast.packedGroup 6 0x78c0598ad1004e0d8c703857d0b862d226bdc0570bc21a4c2d388630b4a35b60c88c049a0735543fa87f7102e2b6c57e8d6d17b20fe4165840315f22bdc6818b030d2622344314d038fee2b6c3fa8afd1a061fcc5828d6b11c22a844e589231d1a2afc1b1888b00b935b61fd81910d4e2be42d38d038bc217a46818b029aab015c2048407138e0034007800b13c227e4418831294f7015c1a389f316d6205c57f8409080e29ec006800f0016005a53dc7b5068e27cc3fa8b530fee2b945b5881715fe0fdc5968401162e300c1cf8a79146a27dc1e986730d2e1a84430854f16ce2d9431b88e1138a24c44a6837304b234143b78b6c868f0d1c83d855714cd2806352886710d620a42aa85a4868f0d1c53d888b14013546164893a9a9303c42d34d039ad62a82500c8170fea1fcc3f887f710ca219c6a48b6915fe2d4c5b88ae514020b246a8893b03260c441a883531592340c555493b80ae24ea6a8c7730f522db2500c0571a92205c57f886710ca0c3c18b8353032628043db800a9a93219c43288170f6e34da681c71f1a0534de02b86a71d0e00340058bd9006e00d418b4a7b868e2dac533888b10ce1a9c3db8a5e868f299c40c8815160e1fd45ad87f715da29ec1a38d3710ce1edc52f869903262e141888353069a35165598d6b166934de3fa8b5b0fee2bb4446888f10562e1459a830f062235ac1648ab301ca297a359c3310d6534ce2ba8d32936f174c4db466b8eee3ef2333c66700ca19aa359c72b0d65008e00f8022804f007c0134d338b8e3cca698c87f1e6134be43f8f289a2f280c76349b7867626da688c32b1ff1342e1958eb4999721e47a64c898b863b4a643c5571ce132063968e7c98df1ecc6a44c4190e636b2609c7b90e2d05f61a49012814705f40514a9b85823c1254bc54d19012a2e0548f9094f71ed44f98a67911621924f9c7f70fea1fcc1a3881510320f4c4f98b0716b62e3c576840907ee101c2008b35163e297c5338c0311161a5c5c2863710fe23847aa89cb156625b44918de11d1a11a456887511691299e20484070f6a297e02b800d0016003c4bd49f38f5e1fdc40c8a5f15b61fd457e87f3160a0d1c4f98a67032a300a533ca6f138e0fe43888af90e7e1cf41cf8abf07362bea52fc409080e297c4f98a6e94bf015c20384090f862a2c00589c7105e27e418949f398061cdc2a9870e9383015c006800b001e27021a3c8151032202c533834714be1fcc3fa87f10fee2e545b08b9d15e627cc1fb8a7b167527ce188830f043608643d7805710ca21ac41381930e1e154c4f94a7b8812101c2008b25071e29ec56b832b1ae62d3c39e8a8b151f332c5374a8b80ae1f0c60989c70e2529ee02b82130e7e2a3a52fc80b1032299c40a8b9b14be2d3453d8a8b19852a3e64b8c130e252a2e4058409102a2e6c4e387c3150f12547374a7b90162a1c5d34a738152310252fc05710162e9c3fe8af10ff62d7c3fc8b93102a2e6c1a3881914ce297c0f1872b182a267c4948cff156e29cc6ef8be507ee2224187886504321f0c4f94a738ff22e4c3fe8af116723a345474a5f80ae202c5d387fb16be1fe45c984690ffa2bc440a8b9b068e20645338ad514c637cc189807b08120fdc2038b2316720e3c52f8ab701c227e43e1894094bf0cb47d743479016206453388150b320d1c5cd8ba70ff21fec3fe8b9316be2bc45458b4d14e60e3453d8ad514c6297c1a48b39071e2c8c549c401070a0c5c0c58dbb01e929ee3fe8af114f60d2c59c838f151f2c8c2008a829517202c40a8b9b150e0c1c6614a87901620545cd8a83910a319a53dc2250ffa0db453bc889200d29ce18c880b0b3211a46b98faf14be2ada537c0570016003c00689de868f015c405881914ce20543f987f50fe20d1c4158351106220bc1a98b9516c22e745798ad71572011c2db8cff0172249c61688b9169e160422c84dd14de10241838c130e2129be02b886710ca304c3868a6b83260c5a533cb0d0fe22c2a531cad504262e6a52fc353069e2b244058ad494b7031405549c780ae322249dc00d13e5211e4088b708d6b23b44b945bb8c6e3b522c2cda90df90d661a083f7061d026e31b8de080b318dc4b5405780ae2a1c02c87f31525026618d82f080b3016402b8a870136026468b880915161cbc1ac44f1833a342a1dfc03d066e08e21acc7af0fd101ee200830e80f303a41a2831280b3015c54387710f1a016203bc03d18de35d202cca9700ae2a1c2788a8300f201dc03d805914ee18dc3f9880115263c9c43d880715360d644e582051b1e1ad4423435989e22a0c02b8a870fe62a4c2e2887b00f601e403b88011e4e18dc4b68c791a5e202c406871914f620245338ecd1516296c7c38efd14be1cb4539432190e220fa16ac39720990ade05c831f05e5081643f81ac812f0e5c42040958e5e1c42045c0ad11d6041202cc0570ffe2a1a02bcd511536015c4458d511536015c15b8a8b011602543a58a73152e01642788a83012e3f2453b40978fea015a045c7f100ad016602b805905aa081202cc0571aa2222c54d40579aa22a6c02b888500b1016e0e681f480b3015c5498d511536224c537805906320ce41938d3314bd016654985bb1276015c54b808b10da20944da83590642015c4368d511536224c53783bf0ee62a3c04b805b14b62a4c49d808b104a) (q (ReplayFast.packedGroup 6 0x2bc4406880910162b6c5768ae50c23127c850417f8c22182c0bf90429e5f1d3c3f74c6b8f5e20245764c3d901a2b6a362c6c5088528ae02b87e70fca0b942b789851106213a07ec7f70fe22bcc07e8aef1456266c57a8f530f4e1cdc3888f2f10da21c46358ae915ca17842d38835061630f2809c0ed00f93f560c880aa9e5f1fdc7a9873701fa2bbc3d3901315ca32d478590350bc220a479787f70fe22bcc07e8aef1ea61e9c8098ae5205e40d42f08ae90fea2b8c31b87f315d63c2c57084690ee23f5281ad0350fee404c57280fd15de28ac4cd8af50b4e03c461e50359ea61fdc39b901315ca32d407e8aef0f4e28ac4cd8af5207a3c9a817c7f701fa2bbc7a987a71e162b8439b8ce3093a32d43888a2b0fea2b8c2d785cb0b4e2a7c07180e713c2085c79350138fee03f45778a2b1336404a635c7f701fa2bbc515899b15ea1fc45798c6b10e22ba27a9c7f701fa2bbc515899b1ea540ae3f28f2d8a8a3cb280fc34d1f57064c0ca8310945728ac3fb80fd15de1ea43d38f53a05e2bd26cbc29505d130f64098ada957b015c36581b711821faa533c20f19e125ae4b5898c94571fdc7d58a2b14ce2bd2515cfab203e1fdc3fa8ae30fe62bac407881110262bb45728adb1ea62b842348737207a1c3c64b8d970912168c55e8ae906221cac2e18c3d14553eae3fb8fab15ea203c4f38aec9f570d1c4f3c7371fb903f607e888b13ce0d1c3d787371fba21924f3c0fd18061e6e3d78346896b179454b40fd8fee2bd481580fd096a17943fb8af5179a40ba25ac7f715ea40bc3f987f715d61fd45718ae108d21e6c07e8af50fe22bcc3b9873713ce2ba444e8fab10e631ac56f8ae5196a178479385a70b4a20d40d880e709120d7c36f8a9f157a156c2e5872b09693eae3fb8af51f5640ae4088ae49f571fdc44e87370fe62bac3fa8ae308d21e6c07e87f115e632d42f08f270b4e061407386db153e18a42e58d391aa5279e3fb87f315d61fd45718ae108d22bd43f88af30ee618dc19085c31a711e6e3fb8af5206a1fdc81e8af481fb1fdc57a9037207a1fdc4f3879b15da40dc39b870f203e1fc457987f315d61dcc3fa8ae31b2e2ba443883211396273c4b6899101fa3c2c6e78ae093cf40dc3fb87f115e640fc6cb8ae910e2279c793880f0aa63eaa6cbc7f71b2e40ac57286911e4d40fe81b903d8fee203c4098aed15b61cdc81dc21b0e2140de3fb87f115e61e642ab903b15d221c44f39036a077155c3fb902b206f3c9c81ac7b3205f203c576501f8fee1fc457987f515c618dc80f49e78ce61fdc3f88af30fe62bac3b98a6113ce1fd45718a1d032a063c8158ae90c6e354c4e689c5134a1d7c408825915ca0e2c34f8add1d362b9a815c7f71b2e1a54572501f95d218c46cb8ae70d122b927eec1950e221c3c2a989c69f573a7c5764df785460e0a6cbc7f71b2e204457a888d2069365e3fb8d972026155c34c87c51e4d365e3fb902e98d716643fb87f115e61fcc3fa8d97203e2b846358df70aae3c9c3d98fab0f6e2bd27d5c0570be621cc56f874b0ae241441b0835f008e3eaa635c0570be61a640c48c6b15ea21cc56f8a2f0e9615c482883611fb937de43687f70fe22bcc8158af50d2e219479382bd0e9637da815c0570be621cc56f874b20a237e41b0835f05be011c7428f26a03f365c43687f50fee2b8c3f88af30fe62bac80f902b206b1fdc4088af513e62192815c4690b6640ac817c81515d940ae2ab87b31e4e1a3c57386310afa1e9c4b78aef17d63972635c86d0d3231aa80fcd9710da1fdc3f88af30fe62bac395871d157a2bb4637901f0aae1ebc7938c6b95ea06540c4887318d62b7a80fc7f70fe62bac38e8aed0e562af438c8c9710322b6a6cbc7f71b2e404e4088af4a023141c250500798fe30ec37588390af93fee02b874b0ae217cc82886d706c20d7c7eec0471f72137c2288ce69bc316cc68448fb8e9623ea6cbc86d13e6219a47dc5f309ad03f602b87f70fe62bac3fa8ae30fe22bcc31b8ae5117237842348ae10b6215fc47d848901fa19cc33e867515ea2b9c4458c0310ce1ebc3da8c05094e06346cb40fd8d72166c7ee80fd0bf22a7a7fcc5270a153f7605686b90b36066407e881901b62a7c515811c9fb716c433a86b69f7b2c740f18ac09f6b06442054fa58c4e18740b381489f23135c22a84a69f13018c3384f87815205227b9c05710ce35b44314f4d864a0f546974f3380ae002c4fc4d4596b62bb46a28b849e63387c5ab863116e93ca61e586270c3a059c29886709e0b039c2d34ed38b8e3f6a763c20f061d3ad605c832d1fb939f60df81c102d2011408f4e7180ae09d44954e3b82de0f426dfc3510716073c10f4dbb832635426dbc4071b3136d63528da98f7e218a6ccc7c110c936563528d7f892616926bdc057001a003c00589b09a07137426f852b090929ee4468d7b1c490d1e3f8834707a627cc53d8b71173a205c58683f70802355459d8b251a062e2c4468d7a9a071a943fb87f115e61fd45b08d030b4a3b042aa8ab910c621b47aa4d038d4a20a45fd4a7b94f6340c352888b17f5340e53d83471a0635fc59a83fb07f2297a6bfc88b1afd360615e82549aff1fdc1a38a7b1a062bb46aa8b0706360e7c3f98b8f151229143fa8b5b1af62e1431b887f1ad636b455989cb12da248c04c82f31dc6) (ReplayFast.packedGroup 6 0x1164736410f849208fc0d986f5068a202c40d8c9f06260c44871821b0432102401b89c709361f0c3878719079a2c5c5968ac90672043c4018b530daa1a5c3508b67175e2d94440862b104a26d43fe90d316e11b5640d8e6f0daa218a2fdc80b16a6206c5b38baf110218ac68e8824821f202c06781b304920d14189821b047e086401b83110812271c24d83cd16a602b464f8b2d0dea206c08786970d4239b46438b67175e20045b2845916da22045b487fd0c5639ac5b889cb1aa5043e06781b304920d14189821b047e086401b83110812271c24d83cd01961f0c7b5810f1cde206c2fd90ed0a8a140427a8bfd112219bc36e4f6b836609241a290e306260c44204823f043200dc4e3849b193e033c7b580cb0f8604840df8fc321db15ac2ac4fc38a8a140427a8bfd112219bc36b4f6b8f86126c87643cd9d0e16b2124c80910162dac0d983451d6e10242038a5f0d4a3b0c5ad83f7166a03a403c823f0dea3b042d685af0bce178c24c8a9716922e1401b88810416072c568804b06721cb441289b51876092405680cb0afe0524314862b0c3e2de2124c301023205ac0df423f83661bd41a288091016004407080c3193e0c4c1888409138e43bc5b58e830d4a02ac2d685470aaa3f0c124823f04860c040b287fd079a3dac3f450ef83661bd487746d58096047c08c86d50bf543be1a280e106260c4420489c70f86084c64f80c3002202ac8788fc321de125402550f188121a84400814d00c605940fa8300a1df030c07080ab193e0d1418983110812271c3e182131f8643b6737804a9f87047c08c8161037e1b5443141b38dea0d14404880710162dcc5cf8b271d6e01e4074821b04260864657803701863bf4055804b031a04644f8841103660532657c80710122e7c1098ad90436202c5b980e914aa2a64224849d198e3bf42d485ad16c62d442d785e30ce606543968b8d138e27c42ab8e6d17021c3c22c862b0afa25a44b7894d17d618347a4812f0e5e2e5c24386ef0a22008a37ac3451012201c40586f516e62e7c75b807901d2086c109821907d60ffc4e389f113ea43b456c8b3d1702331c5b18fc313263bf42d485ad16a216bc2f18e6d0e5a2e3422c88810c5632bc2be4fc380f20d1475b83ff043627d41f5821301d2030c77e85a90b5a02ac02585e302763f0a37ac345080201ec1888eb701ca03845b5821b1be6086449d803509361f0c87588650e1e1a842a786f507620ecc0a5838b1c1e09ea37ac3451f3e32540a58063019609ec18087670dea07d2876c31916e62b6475b833907d62cf2875c40110d541163d19044a1d30d2c64c4bc18e762f02873c3fb10c943966eb88650f6a3cca871c21306250eee1de83bb00d14386310861d027e13fc03450df883e321417850dd8bb6169286dc8871c490ca6404880d160d0c9e1948aa5064e2a82194c33b06522be27d0c6e11f421b5a645c87f1915436661c8a26a1af0c64388830f07ee218c86b888b16dd435e59683390e762b2286ac4072085434e62f8c70a1a3317c6194eab8e223aac38950cf84e60032866c7c510c9432e5b5880f16e543263ef86daa18f0eb41d5806887731ccc54743b787720edc03450c589d2234a604cd410ee63022861c3eb061d0a36149828c9fc70a3c7f150c18702419a391c5710bbe16a426f80e3008d1c6e38d8acf0e462e3a38dc71b0e522b426facb890c562df202bc0571be9001602b8004878f015c1e349fb80ae27ea4fcc05713f13c0e02b8f0293eb015c4fa49f180ae27c24f7c05713dd27b602b89ec93cb015c4f2400d80ae0032005c0570015003e02b800e9d0f015c743466380ae198a3c7c0570f1d199602b8664930b015c4c2492b80ae24aa460c057118133ae02b8cea917f015c45f48b780ae22da441c057110516fe02b85be808f015c023404980ae0122602c057180901a602b80688aef015c2bb50bfa17a2e543f88b92a17b1fe43f98ba6a17703f457888011725056e17882f50dde056c28e88c8a1731ce43d890b7892a1c5285ac0571276002c007800d00721c52859c7af19861c3c24a89c69adf0d3c6b750b180ae194c3278068a15f20244068206824f232409388d4a15b0a8c0fc50ab80ae09346128048a1530d3c75b50a7865a3e3284ac8911c493c8602b800f1e41371602b86a10d463712847c057211e1a9c352800aa1271dcc684508f80ae1a9c352800d1d0e26b2846c8651aa20c5a72ac0571ca93dae15382a506013d7635b8f5d1ed5422631b8d52a10716942d685e701e51f2e3e487ca9fe321c47f84f2380ae003c7914d6d80ae0c4c3898d6d0e2142062a8907f8c4e30d430e907b82ce3e1a718c1951c6141e602b86590cba01a2836c64f0c4941ae3b68767058a09e2834c057001a002c0078950a0cf0b0c13c5065975a2e9a831cb1110ee2c8a830c35f113e017282fc54d08aa142282ec0150a0609ea82cc73f0e2130963a08c24a0af03bc18b504b83da39e2821c7c510d53e1e0c58f86a07f1b6c3ed86d8a07b127c739c56b1ce540d60ca9034a06f16243105035831a1882817c13f071130f607e8af1187a201c57a4c6b818a038c08e4c3d81fa2bc46358c3d0d4a202c5724c3d81fa2bc461e8409080e3c9a7a9c1b90dbd31ae07e8af118d603f45788f53081230f27a9d02f1ea63c9a817c0fd15e2101c61e4f5381fa))))) (q (q (q (ReplayFast.packedGroup 6 0x2dc2124c1090812202c4048b6b04922cb462e81930acf1ebc7e142499016042420480cf1556206c43e8567049219cc0c786990d4628dc5b38b65034618b435c898d18be31c44218fcf162d159e40588090f5e2daa124c109081221aa087c3431be5042606788091016043c64f824907a6100420389b11c2e2aac4fb8b6b14f228d45968b1721ea0cec29c87c30d2e352c80d8b710336042424a8b410ace36ba084c7c302121c643874109904a1734084419b872226d44df8c5f126622ec6388d6907320dcc20f842102b2147c156819b11a5385e4d88249080e10040878c9f019e1a4c70b90390b5a435e24e849f001600e281cc219001a1f0c7234e1798ae1a4c4048ab3166a2c7c52f8b5b0676173468ecd1d0b59374e0b581ba9a3b0f4c60285470a9a2024349901b173a21f462b8b5b0d2620241c88d1d128626d420f8825059e1c6444887ec9a3b0e4462f893318e240941ba862916f2049430f49b18492101c20083d3021e327c0678809101626c45598b6b166a2e1458f8a5f067622043528dd3173a34bc868894316f2317c61a8c710a9a385a4d8c249080e10041e9810f193e033c405881b21de26c45558b2d146e2d9c6238ac91a3a1ebc431867320722dc43fd8b5321ea1a845b2862b21ad43d6007800b001a005a81cc33b162e34bc868894516ca31e435088250e3242d268ec33b10162c5c1e9885d10be36e45b883911a5e43444a2894316ca31e462f8933104a31c41ba87190c52049450490b493630924203810f1362217442f8a6f093e16b24d8cc4b021e092468e83130632202c64f840721de10041e980cf0ce62184352869d1d0e42d47ce800b20d227040068a0514fe1c6486889b7136218ac81c50ef90da0ed43d788630d4a3a1c7ce8e279102270268ec9c70d4a36c21dacb2d11022d9a124c10f193e2024405831704920ed487b821b12761f0c68e43b590da0ed45b58b3521b621f45ce43b5843624ec3e18e268493043c18b8249076a086c49d87c30d2e43b64488868876b2024405909516d50926087831106860c6418b8c9f019e202440582490ce643b45598b6b166a2b445c286a50d3a24ec6a88b790582068c2e98809101a202c4328885173a08b41da8382a1db19cc10d893b0f861a943508aab15922d94432888516ce2cb45b8862d21af238c4db4249821e092418b4db1843627d42d648e38e321cb465a8a8f168108b631685d303462a245228b1f0722434461983d907ae272c4e789d111d231e44c888bb104a1ae42128677045a2354081810511c6027c06f424990d61ed46a8410f819e202408780ef04922acc86b8b850ba643b487b90ef1b622cd40d190f90ce61a745bc83b5070a049487d862d21e943ee35c898b0c190ed61c683b51e3e2e7287cd0d521d536c6077834117a20ea41878e010706382c21e82c1052a00d44fc827b1d0e36c287bcb8510f643d63fe8b9ca1e713d42ac852b08ad43c644990d510d143be87690d70492043c07780cf101243bc59a8341061e224c86a88690d4a3ccc15d843f088a0ef40de50ef9012092487680cf1566435c5c2810f01de068c40485d321aa380c5bc8b1f10d621943398885173a0e4478fcc330c5a3c7a876c8090492435c5c280cf1566043c07783d30802101c1fb8b1f13f22cd4352833b11022ff45ce83911a5e43444a18b7918be24cc779cc7106ea18a477950d1872234bc8688942a1af043c07786931122218c86ac7b70f6a27e26d8c7bf10d509260878e6b1b621c5c24f85a30491434e79888429b63043c077830d04363e544fc4dab98be382263ec33d007a209463e8100994b23b44e846f5867a00f46528824821f20244058b6b1cd6043c38c8567168208fe388821b151d043e087880b10122dac735823f080e0c3479985530e2d08fe067880b155608fc596810f10122dac7358bf116e21bd45b3889110c91bd633989b70c6e042211fc80b101242445b5410f901620245b58e6b047e043c59686d587ee3f0a11fc5671682435411f84951e65159e393880116d1043e06780f50026043c36a854d0ace128236ac80b101208fc5b545fb8e821c5211fce6b0e2e0c34435410f901620245b58e6b047e2d0408785670ab209222b3c80b10122dac24a8249a1aa3cca087c80b047e2d044048b6b1cd6352c0678aab067643ac58b80f50152206c86a8f330ace28dc0878824847f202c4048b6b1cd6352c0678aab067643ac58b80f5015236bc087c9b518be043a0d9c5470941043e40187fd0c4e2d4c5b88b650c6231c2083c2e91bcd033e40583450dea06cc11f8249021e03940748e6b1ed627e436a808104321c4418787170e320fdc24a85470aa615345968b4121ae033c4008b691a96041c084c80316a5041e2e48825136a31fc62f8c1503a60c043fe8fa5071a2dc48128b64819f202c58b80ad0196033c084810702922d4c2e485fb0dbe36ac36c886d16e218a46d845fb90162d4c5b385fb11022d944128623136a18a45f346d5821e039411f8345036609247b589f909361b527e1c89310d13dae10d8407061d1b5612481b3021e0394735871704261b52735c7c30f8a3cca36ac1b30492043c07280e90e1e1c5c186821b047e27e484886d49a3b21b443246d58e32202c5648b2d100621ac4058b530672206c34b86a116ce2ebc5b288810c5620944da8c3b0afa) (q (ReplayFast.packedGroup 6 0x2024403880b019e042455d8b73173e028c33981530046122424f859d0b46127424b89e1188e2d4456c872d007a0cf404583d3032a43bc86b8b3d07fa027c5c6868901be1ff45d640df900e2e04593833d007a1cb42ea809d14aa2a64508880d101636bc4da89bb137a26fc499894f1222256c47588bb096e12e42b18515046e02ac05680c918fa04145b1819f08b6037a11bc515024a05341bc8613029e112c29d88c519fa229c13084f2813f175444081a3136e36bc31489bb137a256c47584b7020a1164056857b0b2e2d8a045c5a3188e2b6419e849716a200f439685d5093a16744f0831718ba086c4fd8b3d13ea2e3444081a3031e36bc055808b1379008e403810910162dcc0a980a30ce620245cf80cf15760bac182810f15b2008c4c980ef20ae16a462e81fd043627ec2d78b3d171a22040d1809f18462d8c11b800b031e1a7c0558b81015a18ac7ec857e846f19cc34d855717023cdc3158e7b136d008e084880710122e7c4058b73060a043c56c80a314aa2a640678abb089208dc06d8193077e2d442ea872d05fe3ccc3488557171a1c5c0fe8801172e200c3fe8b63175621ec01142ff85fe2e7a1dfc0a3100e042411b819310122e7c145800f05ff086c70b428b900e20245cf880b16e6155c7854237900e20240848b9f10162dcc0a98305021e2b640518673019e2aec17583170b5231740fe821b0b5e2cf44fd8b8d1102068c11b870f0aae003c34f8b81013e308c5b1862b136e1ae473d898d08e6253c22b84e30c15027e55d8b8d034622042d7833d16a21cb401e8daf0dea26f44df88eb117604140818cdf013d08de55d8b8d034622042d781fd067a19cc38c8709136e20944dd89bd122223ac1df8b51007a1bd411b810502060a2c04fc09f05fd0efe61184d116c639b43158a6f0d3e2e02182c807019e04244058b730146065418289c7061a20245cf8153055e16a4387880710162dcc3488809173e206c39c833b90061812182c8070212028c0a982af10121c5c5cf42ff96a22aec6d789bd132223ac2d78a991422206c5c68605034626dc2ba81050a2e057448342af832a155c16582398016003c4c941ef817e1c5a0a9c807101204245cf82190146202c5b98153093e168c18b8313032a0bfa0a9c2190e2e02fc2078193136102fe2ab819505960032051c807101204245cf880b16e6033c27a90f7093e125c5a883bf11be2b643968109100e20245cf880b16e643dc24b8b51019e2aec27a849f077e237c56c803d0432070c8778b3d067617542448fcf07a62a64508880d104a26d44dd89bf126624444ad88bb017e12dc25c856301b614541898f0d02ee0ffc59381ef03a209641bc83730146054c18241ef8baa20944dd8911007a070c4038a551532202c5b981d303de1bd411c8b97055e42bc234890916c601d4628855d17193c364038809173e202c5b9849f05ff003416182ff03a1237e10c8343188e07ac0c88f33057a42aa05fc33b0baa20944df88bb137a23ac4dd895b1222295454c8a1105d600f463e84b70972040c28a819f0ac6231445888dd017e02c44018b62817f229c22d80be8ac73f8c1698238877f201c0678109157613d44058b7310122e7c87b849f21de2cf419d849716a2175424e84891f9e264c0778c4715b21cb401e88251376256c25b880316c611a44008b96838b067c78640df807a037c20f8237077e0a3c0e240df85a6231402a88df12ce037c0398562a1ef201c084880b16e616b4403880902122e7c87b84f4a1f703bc2d64fcf900e04244058b7310122e7c27a87fd1f9d43de0c88c26a1df0fd44e3834107e6401e79983129f9f2eb41fa83f31d3a127c7e1c00d21ad3a7661385ac9ce708644c94c27861a385a27ac807101204245cf880b16e6033c55d810f15b20cf461385ad01b603c407788010b4a2e5c73d88030ffa16bc5b18bab1c2e07f4185821b04323ccc4c98e9d10da2eb443d8b8d0bbe39cc5a884f5007a11a41dd90070882239c0cc81029d3b11242d78109100e2e5c0678abb067a295454c8809173e202c5b98825136a317c0118b510bbe2e348448a131749008e19e8825136a31fc63e86f519c202dc05880229c2f26c438b4c27821e2b6419e8489092e2d442ea872d007a385c62e880310022d8c5cb87fd184d385e0878ad9092e2d4401e872d0baa127c244833d01e23ccc10d8801061e2e5c40187fd06822d8c613cbad08d2309c6d74d478f7a1eec79949b18f621ecc79942498fda1f9415082e8845b24444ad823709720b3c2ad87ec821320240848409049203c43538c9f062e08b459a886b0e371a9c078870d0b5908b608482490d4e10244048bff045a21b443e8e9d10d108b6084840904921a9c0788311068620241168fc715a108b60848409049203c43539095045a16bc2d3422d8212102412486a710121c6c1168fc717091c6e084840904921a9c078831106860c5c04190eb0f5e087c17e8e0a845b042420482490d4e20241168fc7163d08b6084840904921a9c0678809045a3f1c559422d90120424204824901e20c4418c83430d4e2ffc38d822d13611c6e70187af0f522e745cc839110022e3c38d8c611a8d26c620486a71f8e2de2116c109081209243538bff01e20c4418c880913622024406880b1f8e08b24d8cfc71739092608484091012202c5b582491506) (ReplayFast.packedGroup 6 0x127c1fa83f31f85057e4038809173e202c5b9849716a21cb40118af5066612742448a55153228440fe821b043227d4385870d1326377c04e8abb0baa36bc01e86f5136a26ec11681d503be078c62f895b1132228c5cb84b709722eac5c685151c4623143ff88a708b62d8a0a6c023100e2bd41998a9910122e7c508880b16e602e42e68825136a26f461d892111d615fc2c08f5919fe35d428d815f051e2e5c46488c712aa23dc0a68b5118fa336c0bd81a90c6e1fe45d5414d972e12a424b873308da355c224899281ab295454c857f0b020bd4179863702be009c08440d1893a1c5a045c0d10116208440f886d100e20245cf880b16e6008c0f78bab175a21ec5c6814d01aa035c77e834b037235c40b7844705ce012a0a6ce11015a004400980ef029a0364032806302de05c418282ff092e1ce439143058692438a17fc47f16a22d8c57a8ad903e630b45cb872f196a1bf43c2850b0c4a2e047cb8b27046f0fac1c2414d81de05320f7c80701a22d8c04580ad1042207c0118af510122e7c4058b7303de18a40b8857f01ae03644b980ef12520bd43fc8b9703c62b641a790e283df201c0688b63011602b4410881d10da008c57a8809173e202c5b981ef15b2112c427838d02de0bcc06c89251dfa2fac5a8904f01bd07be40380d1011621b44048b9f10162dcc01182130e7607bc17f8993060a415c1a7834901b22cf40b4816f1102213c5c68711055e1f2a068c3bf100e03445c6887b046d112e3b8878d20b62e5a20cc313061e03c41f98c27093e3cca0a9c21306921cec20c40d1900e20245cf880b16e60344074814d9dfa0d2c6b890e300950346405880716e6175c045886d10122e7c011814d04260d240a983051a360c4c008819107e60344006816902e21a4436d4305862603bc4c9414d900e2aec011880b16e620245cf886d01160c145a88ad9007a175c0568821103e207457a844b0e5e2e5c0f182f51e32053449280db121a255c5f585a919021bb42448707059e1dc475f84b888972b642eb80ad15ea32d422587110ff61e9c5d587ff172e398482d444b8436086449d89fb1a91106e441884e860b125c611895f01e21a44799821b0e721c4a045c80710122e7c4058b7301162b641098305077e1fec5d5887b171a175c39d82e719f23b3c6128048883335b468d43bf8ff62eb2182c80710122e7c0458ad90426202c5b981ef05fe264c07780ab20ae063439d8c6f196a002a17fc80716c620245cf880b16e60bfc5cb873503da355c64b849f1cf21fe40068bad07ea346a17fc80710122e7c4058b73042630945a88821103e21b40118af508d20bfc06d80e9157602e42c0897311da24a407f82f303320e3420c8b3d0692314a17fc80710122e7c410881f00462bd4871840f069e0d2455d8b3d017216044b9873b1252355c64b82f30cca0e3c59341ef900e20245cf821310162dcc0a9c49d01471cec389408b9042207c40e8023100e2bd44048b9f10162dcc112808b01b603a407880ef1576011c0a981fd061a0c2c10d8219127627d44c980a3172e1ffc5b180b903de115c2a88ea683df1164239858116a225cc01e8d268147078c0f78c7f12421bb467f82f101462d8a11bc7fb175507be43688e7121a08d4118803d059e2d440f78b63017203fc0cc841b088a2cf20f7c95f0bb215245294153900e202c5b9808b01d22aec0778809173e03c406d8821103e207452a802315ea28444d887170e223c2c244849f093a1cbc5a88f3313262e5c01e82ab0386078c0148b631e3202bc0a6890d12ae08d425b90af08ba34620a6cc7f12421bb417880a38ff620ec5d5408b844a201c4048b9f10162dcc011881b0116028c0a68b3d06da22041898b8d043608644fd8c65132505364038809173e202c5b9814d0432103c1fa83f3001a127c0f785ac829b201c112808b01462aec410802315ea20245cf880b16e6264c24e85ad0b52053418b821b13f62e3443d8bab02a6308c39c8b63196a003c34f8b810c563b540f180de82a7201c5c6887b1756206c3fd8604819f116423b80ce829b202c4038b7310122e7c24e8abb104220740118af510360fd41f982af001e1c3c38b8e6d0d22153c0fe845909a218145a88ea9007a033e5cb81e3192608d2051c80710122e7c4058b731dfa012c05190e906962c9c1888313195e39ca051c86d167a2eb44408b8d0bc6169c2d4811b0d221a5424e81b50d96264c45b840f001a02fc04fc2bd0fd5022e112880710122e7c4058b73002202ac0458efd0096027c59e8881171a178c84b85a70b52046c0c790d7036a086c0a683fd20ad027e1a580a30625022e0088225100e20245cf880b16e6008c045809f20ae06341f990d721f60abc38b409f900e008c4058b7310122e7c112801101162aec410881f15ea028c183809f0b5a169c6d884970e1a1c2c0a08143026a2d445938b81019e31445b180b9204630b4084cbab01bf1fe45cb40cf90da206c5c6860510f62eac45b87e705ca10c4331884e813f086c008886d1036063c4fd800b13ea2e3470085490aae16a443d8bab013e22dc3f287fb0e72181204fc16702ca213c04f84428147086c4368311193206344e389f11b6227d42ab814d13f6059c0b28161171a111c43d8bab109e027e3ec870e8117206c59e836d11020c441898b8d031a086c4fd8db08047))) (q (ReplayFast.packedGroup 6 0x18ac5bc444b801e12641e644198416316c18b8313166a0f4c200834f11022c7c7aa8ab2860b202c404827316d6022c182841912f6082c62d80a3062e0c4c59a8401080e0d3c58f800d15660e3c35284930b9a02e417985ab186a249c2ef8b7911723abc5c24419901620241398b6b01160efc20c86a70b4e177c5c28409101620241398b6b01161a9c8548a4b15660d2459a8d6b17fe2e7220cc00b0926037a1dfc407041e415a182c80b10122dac045848f0b5216b41e68c350bce177c339817d16f22acc5c28b350c56220476942ff8f8642da157c21318490a2e2d18316850b084c0ad42738426056c04541ef81ca0c520d3c5070ecd056e3d78cb2829b127401c410981e239aa06fd0fb0d4a002a06ac0a3062e415c73580d10069033e2e685c9154d028e20480408117008c4038af510122e7c4058b73029a2cf419780a301aa03a407880ef1576022c0fe821b042608644fa893b15b2264c2d285570d361a443878e6d0ce62e045c68719136e0a2c3158b5116c600f4067408b900e20245cf880b16e6022c5a884970211022e06a880710122e7c4058b7301d22aec07880a300462bd40a68b3d0116206c2ea80df0212127c799830f18de0db2084c80710162dcc4048b9f01aa03c470b40df81de03c419783091ada1c6441289b51242037c2d282730e2d037e24f849d0212264a06ac0a30046201c57a814d167a0cbc0458a5510122e7c508880b16e616a42d3849f093a125c5a880d506260c5c1e9819504e6037c492891f12422fac4988943136a056c4128daf0b92173c55d8b63171a425c5c081ef018a264c0e1800d0e220ff41618b2703a20e3c0e98375084204ac0bc812f0e5e069c5cb88f505de229a0f7c10d0ff606645d581a9873e10820adc7190e21037e405880716e6028c2d38809173e16a424e80d5062e06541e98313092e2d4424f802315ea053459e832f0116206c08490d713260ff415e80df164e24d4499838f117a31e44a182f303a610840568199021a2aec024836d1b5e1c64128410d869e012c08d4109801a0ff41618b271d7a074206fc3d300160ff4593838f05e62f0c1ba40d5900e20245cf880b16e6028c2d4849716a212742d3802315ea053459e832f0116206c10d8213043227d44fd8ad9132606540c78b8d0e5a027418880ab0b9e20941b680ad136a031461d892101aa2d8a051c023100e2bd40a68b3d065e022c4048b9f10162dcc40d85af0146127424b85a116a2037c56c872d104a26d462f892102b6086c10c89f5132606a4188836d0bba178c0868b63171a05040848b26835303740c68b271b4e02aa0adc5af15ea2cf4197849716a22b643968825136a248462f85a110360c4c18b836d01ba17742f18b2716c62e34084ce8d11c2042206fc80710122e7c4058b730146125c5a8849d0b4216bc0118af5029a2cf4197808b15322844112821321c60c5c1a783d315760374593838f01be107c7a58421171a067c2eb8b6301720bcc48f8927126222e41b98581050a0ab423288ac81bf0e3c1978807128a250c4918933117a0bcc1ba837303a602b40928259015607444c940dd893e19941fe83ff14dd028e011880715ea053459e808b10122e7c4058b7301ba036c074859f1576037c56c82130145037e2d7832f1016201c5b980df16a21cb401e882518fa26f405c88eb16c6040c2eb81a31719037e2d7880710122e7c4058b7312be177c5b18b8d1ad63ad45d588e7124233fc06f40dd8b5e008c4038af5029a2cf4197808b10122e7c4058b730b5a056c5cb81a916a2179c6118abb16c607bc56c8e7b01b90a3e5fc882483df1d040f741a9900e056c5cb880b16e616b42d78809173e06a456c873b03dd09ce05f82ae83df084c6ab8715055e0c5a0d4c023100e2bd40a68b3d065e022c3938825136a31fc4058b73103608940f181ef182a07f45b18cc706da0c4a0adc80b100e2dcc2d686730b5e008c57a814d167a0cbc0458809173e1b8c5dc8ad902b63bf466385e316a22d8c5c6872d104a26d44d989bd1876317c490894f1322342c7718c890e5e32d4671870f174a1e640d4822d9aa21c4a0d4ca11153223344d388c511de19cc52a81770d3e2e043158dad1e1e18343c18e9b0261056e4038809173e202c5b985ad0046053440d872f196a1c4c38782131aa20db47d5414d829a201c4048b9f0352084c56c81fd0116056c4058b730e321ce43978b51172e07bc2d785d50b5203a455d41ef8046201c57a81e30666202c5b988250dea26d455d8c7f01d2331c60a8b62829b008c4038af510122e7c0d4821315b20ccc10c821b03fa022c0ad841710162dcc40d8cb519c624ec6ef80f107ea2aec02385a90b5a0c442d789fb031e1a7c5c68b8103de02ac4c9822d172e39ec0f1814d0dea2d8c6118b50845b1ffc302847308ae136c2b6850c83df16bc57a858d1fee2d8c0b7862b070a3b5459381e3204604220d4c08b02b6201c4048b9f10162dcc0af81a903de08e43d9871683df201c4048b9f02b61ec438b41a98e2e1ec43d9800c82bf03c41fa831682b7201c52a8a9900462bd44048b9f1422202c5b9849f093a125c5a8817b1a362b64199872d02be106418b90570696036c07889f913262aec4d882df038633d42ea8daf059a1cbc63e89b504e62e5c0578c7f12422e940f182ef0cd61bb4457815a82f7) (q (ReplayFast.packedGroup 6 0x2dac0cd802315da00ec5688333073e36b44e589d1124631e445d82f1104a08ac50b827315650f36404808b03022e741e6840717fd0f36404818101160b6c5ce433590f622045ce8d9f16690c1659a83f71bf50b6e5ff8bfd0812297a139cad10e5a3d945a4419b8b5e174c7a0418180462024576803b15a20ccc4058b6b011619cc34986a70d4a1a745c28a5f16f20aac203819b173a21ec3168273128626344da82db156603a47928b35073e36b44e589c51246253468582f305e2183430580a102a207540928305163e06041c54305951229145018ee7060a13ac2728f16860b2a245228a0311aa345c27388ae85b7174c35c86b7104a068c2ad8719166a1edc44982df0fd909ce62f894f1086363c306838d163e09360928c948337022c404880b16d61a943538a5f080e03fa0c0c2c1062d03fe3db8bf08077022c01188091016089401d827315da2dac5018a8916b603fc33986930d4e1a9434e8b8514be2de4203820f215206045598b35060a22041cf862d05b6210a07fc80b101200ec1398b5b16d6022c07f819b169217641df85a701e2297c0f6c7b710d5066e13984a903da066c25182731012202c5b590fb01fe0934045419b81fe2024139880b16d600ec5ad808b0336175c2d2855521d9066e07f808b033621b4433419b901209cc5c2808b03362c7c123c7b521d5066e1398809011603fc0118aed10162dac01d8b5b1d862acc11285390baa0cd44048a891406202c5b587b517fa380c4348b9d16f2224c1cb862d18662cd411489cb139e274416d81a321a2248c4c888bb0cf60f5c60f86bf19be157c68b40ff804620241398aed10162dac01d8b5b1d862acc19a822501160f4c200840707ee102458f8a5f166a0e3c1df8b490baa03fc2eb8b851102068c7a58945128625244918c7918be24cc4c882f1183e20941b981c7048d03fe139880910162dac01d8b5b1d862acc0458409080e297c1df8b490baa012429c83f7166a100458f83d300462bb419a81ed1512291450182250b4a169c60280db01de0c24186897b03860f345c280ff173a21f40cd88250e321c9c25b8252879b17541c783351102068c7a5894512862524474892318f2317c49989911a6a0bc44128373048f0a1c12343bf8bb235fa123c88110122a24501872703d22ff44808b9d119a3b245e741ed901200ec1398b5b10162dac0118aed0116091c0f683d30802101c1fb8b1f1d0e0f3459a838f1d861694184830d065e2acc2d785d70bb22e1402488811e9625144918c7905e220940e9871904a50c163fd8b9c83db2024139808b10162dac0f68b35060a3a1c1078180860b2024045827310162dac1238013049907b60f68809007609cc3fd8b5a85b7068c44085d3066a272c4e789d11246264445d82f305e2145c66f80b513b907b613988090116202c5b5803b16b607b455982470026008c5768b9d05b60e7c12686730d261a745c28b790ba6068c78f424d8b5a21ac07890d4848f1124404803b04e62d6c5448a451406202c5b5802315da022c24c848f1692091c0f68ab3066a1ffc3fd8b8f173a1c9c16d8daf055a26d458f8c7f18be24846708f991c422314182886b077e2cd41cf8f8d049a0bc21dfc34919e232640788d50860b126412385a308323a1a16dc86d10f638945c242ad872e1c9c19a8daf136a31fc62f892119c23e6460f8c171f1a2f72126c1dd114d091e2038409001d07b60748ec3069e3a1c0bec20f062903fe34b901a8077022c011803b10120a14576403b8116202c01d8319065e0cd407f821302fa0604596417d842634b46588aa481ff00ec19a832f011620244058b6b166a2acc1fb90a88077022c404880b04e62dac0be80db01d203c40778ab30b9a00ec07f8b9d03da2e146b58b3507ee43c20f6c809011609cc4058b6b02fa03a455985cd01b603c401d80ff173a02e40778f93166a21f41cf82f3209a249c4908771117223ac4da857f0b023efc08088250c5211643728b790e3212c45c7861d16921bf42ef81ed0b4a115401a403b81721a4c352869d170a297c5bc820f0c5615fc76a897303a623b475a8101166a00ec1a482db049903fe404880b16d603a455980b90b9a03c406d808b1b3e2cd41238b1f071e0bcc49388b911d615fc75a80ff0c522e140cc90db2036221c20386dd0a963cca123c08b08022ffa0bec80b101209cc5b5808b060a05f400983bf01be128c12386a517fa2e7206fd0fb0d4e037a123c80904e6022c4058b6b060a2d242e4817d048e2e1431b887b002615d440d84a30a721a942aa85a721d6181458f90a9072e363c1e983f7139627144e88b3512da248c49888bb0e423b947f483731dce107c1568d16848f004c34990fb0b4e128c54b85e30aaa2acc80d90eb173a2c7c8118b790c3a1b3c431417d901209cc1828b490b92202c5b585750116206c0be84090d4e11b44bd85ad08a2169c0518311215208f41a482471566181459a80b921b62e7443e839f209a0bcc3b889210dfa26d45c78727104911b610580a282fb20241398305169217244058b6b011605f4349846d12f6082c62d8317166a10042038b1f1a3a003225bc1ed171d11b6405880904e62dac045844b08cb101c20cc20f062d05f6405880916d615d4045881b170a10644bd844b080e083c0be8315166a0d3c4408ab30c0a169c339869d1da6) (ReplayFast.packedGroup 6 0x1dc43b48b0880b320340118329100e2c3c6dc8b0d096e1064084803b160a37b40ab87af144229944f5873b041a12e45fa8af70722139407685ad0b4e122424b82730b5e2bec56d882500b226d44de8aa118be0ab4420845d0ee22c2479f88d689cb053438744b98832008c19482110e7637b465a893a896f008c406803b160a0ca46f68807161e1ebc38c8727191a2bea0c0c6a7030111b64af8c230d4e1a947994419901a008c2368adb021200ec58283291bda201c58781570f5e3c2c0ad871115f62afc38c81e3096e2c0c2e78825136a31fc4908c1505e22bf41cf8418896f2c140ab8693112236e46de8b0d16123082236c807101a008c58783290f5e37b425b846d097112de01183291bda201c4068b0f0f5e042401d8157096e12e6581869320e112de01183290e2e008c4068b051bda0ca424b8afb0e4e173c4128803136a2bf461d8d6288db11b4580869d1b722c34258c637051d11b6315862d15fa10663fd8b0c84e7008c6f68109101a00ec5828329100e2c3c0ab849715f61c9c13986730d261a742d18b031602173c41289b5129e10644db860d1542049406180aa883318ac147c80315f909ce011880d00762c143938109065237b44038b0f02ae36e45868059154217546d789b518fe30ec4018afd08d234a42be8b091b7a18dc4488b0280b31c9c0118ded101a038c2d385af0bba178c4128afd160626d423480588213201c4068023161e0ca43d78339157e1cec084871083031a9449d41098046203419c8abf06520834108873b065e2b6c20b8327104600ec5828ded100e2c3c0ab87af1e161c3c57d90d7029a1a9c5fa80e7018636e457b85a701562c341c885dd0bc6050c57e8f3121a611a469c403b901a008c1948ded100e2c3c0ab803b065e04220abc87d11022c34581808b8d2636e201dc023065237b43978cb5100e203458787af0e223cdc57d8a2114ca27ac01d808b0ce61a4c353869d160629bc4e38b010b9e0aac07f8825161a26d44de862d18be264435c883f1086067414981568117008c1948ded0e5e32d4403880d161e1ebc388808b138e21aa045c023101a022c084c80115b5022e0118ded100e203458783290f5e3cdc5fa8af71b722c3401d87ff15f62bf42e4882510c626d44488c5f11c22c0a01dc0231bda0ca4403880d161e1ebc3978cb51e6e2bec3968abf18de2f64353880115b600ec8388b02807720340118807161e0ca43d78ded0e5e32d46378bd917ea2bdc3538db9161a0e44387849d0e2208344dc803b1246272c4218c8b0c5238b4580403b901a008c4038b0f06521ebc6f6872f196a31bc5ec8bf515ee1a9c6dc8b0d07221c3c24e8711041a26e417980ad10d603b40c680aa8047202c011808b007606040848ae513ee29e45648333051e1ebc20c867320422cb41398865110a22445b88b67073e11b45b4872f0e221c3c10d855321ea1a8c5b2862d1b5a272c4e289cf124631e44a689911a160bcc30584b1104a1adc39685130a763d72258c81b0ffe2eba236c80b00460424572808b03021ebc8108b2d00762b24147841904e621944428b71073e2244199881b0e52078c50f8c21124a2484491877317d626d44e58b6d0dde209442184590b5e2ed45218baf0c52284c062859684e71ebc1998401080e102458b90f50aa61a5c471870f1cde1cbc5da827316d110664058109011606043d7886b080e102487a886311222d9c4498b2d21d62c5c6dc8b71051e00ec564802315ca0ccc471841916d2078c610877304521dc45b6862d1c7e2d9220cc80b00760424564818101161ebc4358407081243d4471802315ca43ac58b8db916e20e5c4318893165a0f4c448828f06661cbc1dc870f176a126c41289b5137e317c45d8bcf083e1dc41678de6879b03841b643b588121a6443542db831e0e2c718829904f50a3e3d7886d10ca218c20383f708120ed434b90f482130604045880d02121a94147885f10b634dc06ac21b062e03542d18e76851f042435286a70f5e21942038a6e84e70a3c746410984e604246254273802243ec13984070812435a139d0fb10d61c3482b410984e621ac084840f029a16b2139c4070812217481c90d714de0204225819b861a1c5a0c0c08b101206041398b9d033621b443e8ccf1669066e4048273173a066c0c0880b16d600ec045802310360b6c84a886b10ce2e143db87b5112618dc52f8b5b01e23b0c19ac36d06210b6e0c0819b0c522024045880b16d609cc5ce83cd16f21884092802315da0b6c5cc8335107a187401d8ad106660f4c200840707ee102458f8b3514be0dd42a68935126616944918c79128616bc1788eb910490f363168631170a2d6c448909518ae218c20480ef21a90cd630e862109c6049419a886b10ce1e64449875d166a26944e68bce866b0f4c2008b1f072e025c182c93906e90b6e31487a910d6218c20384091122297c5c2862d17aa2de2139c1811012022c16d8bfe83370604404880b16d6022c0cd8b8504e60cd45ce887d060909ce404819b170a06044058b6b011609cc5ce8335a1b60b6e20382da860b3e4c59a42739012066c5c2818100462024576803b15a2202c5b5808b11223e4c59a839f1b5a272c4918a1f171e08ac5598f590ffe2d6a115c0e90bc616ac7128863081230120cdc809011606041e683051012022c0c083351016)))) (q (q (ReplayFast.packedGroup 6 0x285c41e90350502104416582bd16d6021c5da8bb78d1227e25dac4cd0fd61fd445249bd937a2eaa5b5c0871b461872583c4510941262639d8906850320f405f83d308b21c6425b8125031a0a04350886110be1a34266809f001e002c8348d7b131225843b986eb132a24c44018cad18791336266852b0ae50a0641e84b7017e18746d185250aa2114c043848101020a0409e80691006218c3f0874f112607dc1e482a894a7282400749e993c227a24fbc5c316cd20f64fb8a5316d62c1c1e5880d0e961cdc241883d001d2dae58383cb101a2dac5048bb180162eb60118f2096d70f2c30e4b0787962034311840117a62f647998c3515ff206487a4a5393ee188c16582c708060ff438b89b89487290c585831b1671290e5d88bb694671a246f849f793ee0f2c4068a4314a626dc519861d15131d2c5044a5387961892521c3cb17a628fe3128a33801e002c5198484942f1cdc3914a13970a284640a8b6694131a6c4fc4a0391321faa4fcc02313f22ea24fec739120d27de1e5862513ee187249fc0a7127d27e64088b6e93ef020c4db82bd0596255c3f5885f0e721d2c48349eb93b627764078b5b15a22e3c5a48aed170a1acc55949db972e2d8c5a88bab173e39847e48b8c936f120c24380131465255e266852b090d208e29587ea8c4713042288482817f02fc81a800d1046255c4a4862292af1be44ab46238c461fd44db49bf96660e7c57549bb972e2bd45878ad9173e2cf4730831d073e276a4dcce651cb126de41180bf206a003420189070e72208c05f8623206a003420187fb1b4618741fe8015090214ac4db86890cc5208e05f9035001a0b0c4e388230df207422cec59d0941208e4a489b90e9626ec4118906937b203c5ce49bb859626e42608e769373020c00a8011090201940a484b6936f0af416587eb114a0fcc4dac7d91367008c4bdc8131615208e4a480bf057a0b2c04180150022368c25b861d0292217c0328481099a1faa311c0bf002a188c41186f912ae00340a281950c3e368c27f88c292af0b1c4aac27103a1208e31180bf002a0f2c241861d0e721d2c0ca800d0806241a311c6230e8a208a4a4c2cb05861da2411c0bf0c4613342608015090a0f2c406806510460034165874b001a39dc48348f591461faa443c6890e45208e00881490c3e003415e82cb10be1faa311c01508fe01942928623101b06540c6861e8c4700440a48624817f2034311888711ea1344260847b104614143b380bf0c39208e0428087082a0044504814900c609f440188230e8235f2411c8230b4a1c8a49fc163029123d637b88f48b732ed45a68b6f0b722e22484c743120d237e40e8ba911be2eaa483c0231736203c5d448f5810a203400a8011090201940a48a08910f188c350861d09ee153444384d10b4a1fd4476c73910dd221e00a86f70901188e00a88870c4613dc46148e3823e04840b480d690df008c45e8b6e8c4702144068623110e005400887450e5e11fc032814910dd237e43d8b8c8c47221c4068085002a0044311814900ca230e3a2847e917b008c456c81517351c1e3838b58910f20340428011002a12140328149110d188e3508622910f120c1e5873917a621be4118622901b1bdc00a880d0e961cdc240852517a620f630e88238d361c8a410c80f171d207e3778e5d15de078c56947238e46432a406c83d110e1a6c3ec880d0e761cb2406c823110e20f434d868b0a92155c40f87fb010e0054406806709021ce4410481d90de20745d3486f90de21d45c54887904620f400a861d09ee120439c801509020efc410485b8652419241ec0150d422f4c27b854d090213442d288249077224436b48258802198a411c01510461d2c3a1848290471bdc00a83cb09061ce430e869b0d42208639687d8903f0fac6f8481d90e22e22406c2e9114a1faa3ecc02317511e365ce881716191cb64078dea8e532e345b185b116e51c9e5b98b8d01362d8a391c8151bd519f65b7867d17111c1e31b8b828deb27f457f8815160d19965e7883f165618dc598466380462c2c309c81916dd17ee295847e8b9f14d43b345c980d213fc4f245a18ed21e244608e55205d15ee0c8818b0715158e0c580a901f1157e0328067079d145e0f1832b046913d64518f528473003411c44eb91463e02273c52b0a621b82272c3f3088912e61739026896f28246d1862489631eac3d68f3288331fac3f282b9052a1d1c1744329947e2ce44398ba8855b15c4666428f8f7221aa0abc1a10346230a084c93f07d103b639a871080b304ac750403b892e17ea011c80d0046201c587832900762be444987af10c620340118ded100e2c3c19487af00762be444986a70d4a2f6c5ec403b900e20340118b0f06521ebc6f681570076042420c84b700b21a4c35386a50d3a060458189c716020b0407f8b0d1e1603b457d828f1c1109ce163821c80b3016440680230652201c58784190f5e09cc10e82c710d50a3e2e78c6084e720340118ded100e2c3c19487af04e6016455f8db9161a12dc20c810900762c140ab8217039e0034076849f18422b6c14789cb107e218c44884b116050a3e0118ded18f220942d785a484e7008c4068059157e0ca44038b0f1b722c3425b841900762c146f681570f5e020c5fa821d15ee073c7858afb01da30846b48adb13962664694828e81db) (q (ReplayFast.packedGroup 6 0x368a1bbc37716de2d7c2db8ab686ef16d45a985c1155109961bb8375056609927a0c00b027a3cfe75480689e6f0e7c5884e3582ca38d278fc215062d3c66397886e9af721ec6bd4f1796b620545a949f18dee27c2764cec915f93c365378edf9cee277a052c0a500693b261ea8b2a9d7f18dc5c24ebd8ece0b143b64eb990262c12757c48b023e0d740df4ea98f8209a613487689d43050c03e4e9d8b1e339a747c86b0c3a3a1e2a88da287bb2c441ee8af69a6f06c451749f19a6e26244f84e7ba19e1da24f8cd3713e227f473d4e798272050c73c8068879b0c5c18783cd006939ce30e8e730c4939ee7b187530f4e1d9a73ccee900f934de00b89f11cf236bc00b89f11a6e39e639c80431ec6383a739c18f127d34b63d982df11e92a2610d831693e32a24696801713fa3d8c240848300ca41b47c3818f131226d43a98317043627c44fc4e6d97122adc2e38b5e9cb3204c5864e4996462e4c5d08b4d15aa2e9c59c8af10ee63402716cb1d07b62cca544ce230e7213042688a889c473d8c24085310c39385e59283db167537ae0f18af29bcf0b7c3f54ddd801605226a9c64719cd34b600b8d2d1aa636be26884c11b4f34644374d7d804626b26a9c0171a5a34de7b184810a62187469ac69d10dd34b639c87af1ec6120424188651c0621ac032806720da1f8435186a102920044005827f059a1be610d866285031be44218d531bb9005e1408743002e163c14080170a6234a63a5848685031bdc1404a4f88061a840074281802e163c00b8531090e1ce41408a4f08a611444ab89070806101400786a10f6a156220ac1950829349e34e8d19180a218a68ec87d17162e9c4408b3a949f005c2c78a4e90fb21f459c887f171121f643d887d1661346634e85a4949f005c5278ce699f306447994ccd802a02fc6438195001d309e5918d8f15e102fe0098507017d309656c8af51eb22aea5dac64d00d12426397890885031bdc1404a898b4a21ba527c74519d916d62e685b5155528fe0c8818d015601f24c9cb7110162e9a41ec39707222b7a406ce8f149e2ce237ccb1d18e22cca140c0170502191c858880d0df206544c98a3f0d5a021c2a48557107a104251fc6f90d36065400b85311eee0a042c389930b523ccc15e82cb0c8e133440690b10ca220f45da4993901a27e437c81950d36271c00b8281101a161c29889071eee385c2d4409f8596027a461c8c3171621e459d48c390e621c459848618b0e16944fc483d913e3dea406c0170502191c29886f9032a217c43086a1099a203404f800f0e961202406c86110be027c403c0231b891be600b86f90026114c05f46f98502005c2c38531090213043a585a511d902fe05f8626882b02140c68da30c4d0df61728a028503005c298848719ce255c31183cb05020df40ca84151512003a20ac74b058e0b2c613437d802e14c41e5862312ae339c24384d10e9616944fc8281802602fc313819510be2184350809f001d02fe0b3818d0291005e05f8281082a005c37c8949100e11dc81a837d19620204612437da1c21884137837d0ed21f441544807802e1d1440381950502005c4a48c810ece155c6124807802e230c30e4017932620f481a8415100e28fc6588281017e3334268847119f2203400b4cf999622782666cf630c4a0e043b64993a06a10544038a3f19620a0405f840110c21a743508bd9177a206400b4807882a0a0405f8d6517de187401a80391ec613442d58017100e20364088992900f02fc140841517de359401c803509a216ac01b840118261bd220ac415101a11dc05f9035050225244038c87184b1d0c5d84807929218845e1814900c6419c3b487a91326201c3a189ac901b0a0420a8949017e30940ca8c87001e2032612c281082a02fc6b2880d8e8a20325e1ce49001520366408ccd08fd105651f80bf0502203481a8cf90fea162c20a8bc3190e002a20ac415184a27e25e1ca3f017e0a04406903519f234642688471189602045e189929a333d8c312814900c641aa67cca3f017e0a0481a8bd5138e003c0058f33007230d46098cf1a1ea32ce40a8a5e947f2524140480d879620346598a3f190e187251fc3cb147d3336033906a99670b2c3b34b6b97de2dac30e4cb18016153c7e84caf8d3a198a649c5ad0b4a17a45454c8b9dbe2c7a644c72f120d31e663c8b6299031494229847e9187149422988c285031bdc1404c7d86ea2c8a63ccb510b662dca630c38f06e9316e08d83090245314e4078b34975b021c2054281817e40d414084b7028e2dac30e8bad07da0fac1f88df10d36314611c881317b12eb641e8281017e12dc0a38b6b0c3a1fec81a8bad18a2104c83b8087057a37c45dac6891769314630e840317a61a7457f8bd8975b0ff42008bac97e308e45e1c81121e92eb63fa89f90d362eb25b5cda308a60202140c83d0ff60a02519cfbd15b90a06140903517862fc420a8a3316d52f0e5e18281206a2fc420a808705960af426687eb113e26d2613c717120d2fc65e18281107a40d405f83f317e2309c6288a1713f131461f9869b0bb62ec2613cc270e46312e34d800f00162782613c73713f21a6c86b8f330b512fc63fa903513f20fcc5f88906984b169c2d28f3301de2fe624c803897e3435c74e4bdd89822c1a5e1c83d206a0a042088b6b057a0b2c0438bb50d12) (ReplayFast.packedGroup 6 0x15bc034503581c200d2816c5ad0992169a7efc1670c4d3e261cb83729eef0ccc19e8a9e9ec742c43104809880a100c00588089e43142c7e84edf9dbe34d484e497792ee376278ccb3f0c6e2d12404c403080a297c4048f209dbf10044fe4e638d422fea72fc7b510d1388e1ff83fd001908060a3820117dd36be310861d027e13ec0344da7828e2fbc7d383850c4e42c45da81730a4e19c2002cfa7000a0e12246c48d010136960058f20976b19245da4d7d92923452694cdf703e5346654b85ac9a2b1eb47384bb7801e3ccc7ef4a538a0a1eac3b3497b87da40b2476cfa7216107fe0ea81ff119d2186280800e8903019c7c442018c4e149c72a838507120b0c13d4077863a080403b44778ef6234a135c2a307a107de313814704d6099c01c849909a1005e23b87370902005c84e81f689a3003c0a2862683ef07dc29884d11eee120443084d103ee14c423b8739090d1346397847791da11dc4bd81f70a62121c2688f771b4e241a50bcb39073e2bc2476c1f70a6211dc4764a099cc63c024fec0231736205c58549b78da2110a4bdc481002e1d0c84e890692af2e945778c41166d11de2408017213a11dc24081f70a621d0c7bb90dd0e4511de48381f70b0e14c423b8f771b4d11de0fb847708f6005c48385871a3123b63a18d289187431c1c34481890207dc29887430e961fd4243488783c63692240c1f70a621204443869d1412221c34e8c88910f07dc29884811e3223b424344818b1e07de24081f708a6187243ac87515e5220634d869f001d21de345868f001d21d65a78b6115ae2e545c586b3157120be39e804a904f2c0c31b8afc904740d45c344cd87060ae421f41f78902114c26681f70e961d0c0098875090e019472f8624899b07dc3f884cc8b6b230c5d58b8d10fe2cf2266c1f70e861d2c43a848700ce12042298f450b6a189409f8017099a285c34d800f104e1fdc41183d10705133626681f70e6e1d2c3a1848108a6221c43a8f450b6a255c00b889f10ee1a6c00782df105e1fac6a8830f137121de39689da90eb1fd40fb45b58d42120c00744cd802e07dc7de85b4887b2d1c5ac85cb156107de240845303ee1872154c2e7069210f2113d0c90db107de2408453002607dc15486251e8a089c42787fb0dee26dc44289fc85531334350848108a63d14007869d08a23c6447687b705521cec43742a985521d4a266c459002e12040fb84531e8a221c3128013044e397c0b08c8910ea018c22889070e762edc4528d7d010e1ecc2668dae90eb345418c8719120e1cec3ec802316462e9c5d08b9315aa25ec3b983410dd64364578484990922ea459c887917112126424887710ea2cc2424cb8d11022cf20fbc48108a607dc7a2801710921a8407f800e90931204711806708a607dc37b87fb12ae221c7a28451002a005c4838edf14a61ecc38b82bb10921faa7a9cae303c62b1a76fc84f0f9a410438b4e2383ee1fec37b8a0993fa121a23acaef16ba2cdc5c38eb5156907de240845303ee1a747a286a1001e11443db886f05531be438b41f78902114c4438f450c4a282448381f708ea0ea415444758e5e11d486382a9976e22920fbc9070e761ce439787e10f9a04fc2288015002e07dc1c182a900ce09ec6f3c2c10e2d0aa6401848683ef11d400a81f700d20aa41338a529963083c1664a098902114c4438625027e3d142288017120e1cec5048cb11caa0ec41d4852b1c4635f600782e917b932c61c18cb110470ae44114cb1802a32c413d4a09920e1cec24084530c4a3d14644813f002e35f4504800f0f663b7c033852b1bce0f4276fc9070902114c7a28625027e322439d80171afa282400787b306fe01a414f82cd043626d26bec01503ee35f4034847588ea2012711c7b31b5f1fac15d87169afb32c416c8823055132c60078bdd052a0e0a5eec5490aae1faa411c267058a208c03448879e8a3d4c75e800e8b6b1cdc44344839116375a240c4810e861d2c3fa8482890316d42408d35120d2f4e312837f0ed927c6351814720ea32c22dac5b50902005c6cd89068b6b12042da89068c47068415845b58c461bdc4f880170b6a05145ee874f1ec62f4c00687b704e2082416e82cc97bb1bdc2408daf0ea52dae3db88931bcd25565d08ba71cba2e4a311c9f116d63b6c7e88d7c89031cbc4f887391c463d8c7a286230e763f445ee8d7d0902019c0fd8a0912a92f7639c8f631fa22f4c3d7869d17ba3b7c40350658aa6155c38b495592aa085c0064deb9bd62b5a722c8a31c89416e13b838a8c47200c311503996661dcc59b46238c46134437b84828c471bdc241874b0c4540d631b8b5c8c471bdc24187390c46241a72ece5d177e350210ac00d042a2552311c6f70c46369a813c81315f925564aa800c90771a3441d4eb18f5217224f8c9f10fea3ac280dc0e91371405e10d830e9fef39cc25b8da3010a24fa7f1c3971eb13f660f182289f9f2efc3754eb193e23ac43a584829f8716c46214eb18e8627c24fbceb1168227dc5a94ebf96b63afc5ce4fbd911a405a68ccd1910dd20f6421883d16362b746ec8b109a333464701855509453cde41e8f3715b93e5e0728f329f2724ec79983149f0302a401a4f019e022c9a7b2cb25163618dc58a4f5d963e0f6c59a467d8cfa2ea27a9c5052149170601a803718d116d631086250d42))) (q (ReplayFast.packedGroup 6 0x64468c862681a70d1c06941638016003c7d28fe900ca149c0a4862081a7034c5c2880f1719034e06987f70e46058c5ce8b5b166a2bb46b58ab31e2226e20b1c7230fee034c4de89b9101e3c445b18b3d21a62bd2069c0d3069a26e2069c9dd0e46079c44f88350bca188430e912d152e16b40788f8700ca018c71a83f31e6614142a885450f2e1f92053c0a702c6034a4eec62913ba21b444f8723137a26e478887f7107a272c4b68d45101e2d8c5c68abb1d9a2bd289fc71f1ff927763fb80fd13ba1c8c4de89b91e2235144078b63167a44d65c690d39ad62aea4eec0fd0fee079c39189b91e220d3441a81730bca0b9c4ee8b63171a44d45cb4f5d8b6a2c7c5ce8b9f170a2cd47ae8ab321a642146974173a27a05cc338513d8a6a44f20b9c17302da111a89ec52d0fdd44ee70881188e871c9456741e783ce1fc43a1513980263fa4313513781de3a0a89acb5115b21acc55d513396662c745758b9716b22e0c55883db1ea944c657a8b511b9a2b62897c31d06622a82896c6210c3a2a5c649512b964a2d845d58e1797162ae459d8af31c2e3d524b8cb6316e625c455d512780fa020403f894aa23f11a45a851078016441a5d1c88f199d1d0e0f3874b1746266c893911f03ce1d0c5d1899b173e1d343a5912b0e46447488d85e913b9447e5d181e713361d2c88f9127a24e1c8a88fc1e71746266c3a5911f03ce1d0c5d1899b101e2e5c3a58b5116c611a45d58b270e9a2b6438c8b8d0c6e44ac57a839703c61acc6b98fc315760c745b98f11161d44ae3fb81e6a24f176c88d5121839600da88dd11b0b4d2e8e5d187f503cd2e8e8908ba303ce1d0c3a58719224e2e3c5c28b9f17322d6c5a48b9d10e21dcc23491299f9e4222893c1e70e8644845d1874b101e276a892c8731665207e234881ea247178439151219746079c3a5911f8e4644762f08c832237169454b907a9747079c44588630f6e398c5d188670dea1024678510d853a0a8c221508197fa36920f3c01910da079c483507b8c3a41ec31340278176009a816c3f907f63692182c3911ad20f541824fe98aa2142a5d6c08517593f7e44a8c448aab15548404c29815230a431385270c413d0673d8f4100fd3b7e2828a1a93e3061c0c881208b9f13fc2e744678a6a187200cc9071dbe241c69a890708ce241c0f38023120e27f47ef802300321f5c5298ba10a7227c4483889316722e9c5918b5f11222e243a28b4d0b861d1c56a8a91149a282c84e83d31fd220045784fe98c6e31c44e888bb138a24c44e5892312da3e24787832b1dc63b9c7f4825f04c23c227efcfdf213a10246d24fdf880e42724f8c7ff0031261e2028da700f9060e0c181611bb9255629386268033241c69a8018834f37143db8403034e23b44f840198032241c81689fc8f9b14140938fdf17a911ae28289868033241c00c8467910a079a143c8852205006648380191126079e5d1886e824f23045294019920e0064448910d10dd00660118b23174e2ce41c88b9317362a445268a0b120e1c645c4886f13fa1a745d1909d0fae1f341e98409080e36940938b5f223618dc6998ba1221225543b9909313962714231846b169a26644b689310e9e15fc1ba8ad50142054400c41278046241c4fe886f0d3a427420484071b4a14e41e98ba317122c8c5d38b3907222e4c5488a4d14161c641df8ec30ea62d3455b8225223a2e844aa8d4108ce272c4e289d1133224c445d8ffd06ea0dcc7a5828704be098409381e6a23b10242038da50fae294a88dc5050ecd049e47f8126a2330e4462f89331ad20dcc3b88f34a22f3a3488ac80315e1444e1fc80fea1cb1004872908ca20f00340078960a05b100484e4ba38d3a40b488348ed8c2e23b2411c823174544467468ac6a05b44048168e63213a1edc67c4da19b422e3a887c085010e1ed4205886892973774007894aa20f1a748808e63213a1edc8838bb6a21b1a347129101220e349c73187b70bbe2eda885c40710c9441e34e8191031a441c313510985023d9438388230ee635a459590891661441e8168d18a20b06dc36e49ed880627b403f51038f52218a880c69d10c543fe0718034a183217c8608626804f02cc01345d3871a213a2e6c5d30b9a2d5a87ec147010142be59a832f15d9261e50d90ae8c8b01544c38644a1971e2486550f785721faa770c1951dc140be817813f17a70b0c1c2441b8f0e294c20d884f0c4a3d145e98ebd0786377220dc78709fe106a7cec00f1f393a2e46087ad1d15429686383ed088532fe1e983db07c62ce465f8b0a9f67024c04786be997f220c1a48cbe834f27b40d389ad0f16230428390b11f652efe86390a48cd719ac5df8f988c7718ec3be883ea1e3020428550ef907e025c7b250dd94a600343d68e7aa1b70d740dc8446a1b3141c50d50d3963e31c459a50cb89fe39d27eacda71faa002a4b2c13f0c4d15864b28560a19305147d38f62834f27b40d389aca16f0ffc1fe8da48ac32f142b0819d0d7542be85890e0a1571e2427f856d08f2193c29b4f2380163c8a55ec7ad05be0fb455e8442a14b0e141c1813f04de01a21d0c5bf21c10b4e16983a09a4b0e9c692405b852e016a84bc46b0efa1baa83bc18302c206ea836c5710bbe1b5a6b0c6471ac141ae0f18ffc8bab03bc2478038819f033c55485d5167d419e8778310a083) (q (ReplayFast.packedGroup 6 0x1fcc3fb80fd10ea1d2c4b285e5096a3a0c0238b9d042a312c1fe91a11972123c26e8459234e2e7c59e8ad917562e945cb839f17f132e668189e10b463c7a10ac7f30fee1fc42f285d51afe46147118215139237dc0fd4b9d9a2a312c5ce4bf98e3e39725e9cbd3071121d64dc87f10b6a1fcc3fb84b512ca3a0c43a8bf91a8a2cac65c8b349a8b1fdc3f987f110ea03f41cf8823139626646a291b1232a2b345c38b830ee6394a8cad1ad232946c63fb80fd1ef22aa47a98e36a32b18dc6b5919497f31fdc3f8896517f21a6c34f8d1518962204006800b1062464268ac3fd1a2946be3f787e5057e0ba2817c81315f5276e4078b5a896b259425a89da95df1dcc57744b5896a26e25ced02f1afe169c8c28f32896b17941a891a3096a3b1c6bf8a5381e23cca4edc7f70fe22e745d58b8d16c61fcc5cb8b9f16a23f243b889db12ca2fe46be8a530d3e08e25cecb9d1371208e421884110461dcc3834fe59926189a65ccb3116522ccc7f28b3697f340bc8d7422383f2088a5cec96519721fc407e880f16b62e1459a8b9d156512d68d183511abe16b425a83110416189c1ff89c7028e2fe28d1c3511d8e468c62551af824e46145db51a7901e2d6c5c28b3515662bb45cecd6b1739468e1a88ec7234546565538ab521262ac265cc351197246528cfc5a50b4e467c24991a6a35b46b459f85c7154d46b62e185d1155146762d285a7152e46728d5cb1b16ae2cc45578ae9071e343a8d4cb2b15520c9457e51a795163fe63138ff90c4146961a88e06a3471a6c34f859f1276357a625c69b0d3e00346254ec787fa3b1a8d0c1471d0603bc1fe80ab070a05bc06c519f8b4a169c22a919d9516189a8cdc2a303f546662d28a970c39465e15383d0997303a465c51958bd23c4475b83fd18953a0e78880e906a63adc34d8e231d05464e4e38312a32300d401b8312a197111421f816b0379168613b91910b421eac00681450712432c72a4e599cb22eaa8c8c7ad04ea16826adc93b1e66356c5ec50c1a1821dba8c7cfa704f5434e8698baaa31b1a8c8c5c40510cd261e202898693db27b40a39074930f051482d80830d46261c8c4c50709a127b63e0827513da141c3b74dbf9c623e9c71d80aa99e30c446df831692cb2594391472996c61ca45c686371dfe2a6452a896d12461c9c01382f092cb45fc241888b1cc625943518cf092cb222c43384010de9049e2828965024d461e0228fb8a05f35f43c588c121c2393481751858106051431086270a4e39342408671071205c47ea91830a16005413d51838a0e09dc03e4f5b8bee3d6a8b3c8932306398c6e2902d22cd460e44988671cc640b28c0d16b20d145fe47f886e82fb0d3c0be4dff86be37fa8bec74d229133262f98cc8a2f7011c78d46d386be1b4c8305179967a343c55d4cbb913a1d2c2b88cbaa2ef2ccc6878ab09c37227c1af82e71c861ab40ca8e1aa2eb1fb48b6cddb0fcd23fe47f916d0e461a843518a5f22d61bd26ccc3f91b3145ce7d48abaa2e32064587516f87f245a204cc00b001e02628b6c8ff0e461bd440a86a10d4643d48b5c40722d3222c8b3c7b710c94596005800f001a260a04cc00d1385000e18d809905e6077400151638f0a25228b0c38f1a1e3a3454e515f853e1faa8aecaaf10fe2a928adcb2b10fe2d5a47fc0d310dd232646288c9114e23fc05982f305ee0cac0f4514187b231826a1c0bb1a8544de05d857e9d5f01147574efb802244da625c69f1895006e047801a81ab101c06a42db832a0b6a4ecc87313b10ece1d98efaa1a31ee488080431922218c35389c70e2e29bc161876f129214a482f46d391461b4a7eac1471fa93abe2f88eae899b21fc868415787da133200dc01b02ad03563e280d485b7020c16d47cd8d421f327fbc5911fed00a62e58028821b043408e4eb58b8e3ad27edc62b1fb541fe34e907e9457228c51550b38e7242ca699c6b11a653a2e0318e8a8837226420d49ed8f8227b27efc6991fbd0df63ca837c817f02fc6b24a4f832a293a767c5e31d9d08ae349822a98d7177463548fb8ae223ea4fac21b13e928261b78a08953f105c54f505d8d124502521c2eb148516762a9859c8e5b021c82e445390a21cb2122c4530489015e1538056a2b3023c04884248cff19fc8abc19d0d7145563c28a5284cb028413244b58b4e12d42d645d58bca169c2ea85a492e325c457a51538fde39042b940d38fe2034a776cafd15b62c0c7768aa081a71fcc069515196ae21c45b1514f911626e270bd135229e2c9470b8b60a29f453c89a49dd90c6219c73187b713b944d689a8b62a29f203c6a25135967a2bd489a8baaa29b354412a514b8bee4522111c25704a60b74111514986c620d254fd12d064a2a7a8a3c9cb107945165d6886aa28705b40cb4d53913a15c46a988349ff722847fd51418bc2169c728888d1ee5447645085f706c220d2856c397063e3eba069c0d3113a450c856834d1ff6447437a50ada286034c44e81e7215a17842d3911d0ae2354e6a986df0dae05b40c281baa15b1bd48a080d29aa722742b882ad0dae044c7dc84df08a2354a369c2e704aa095c0e590ad03f2111c15286d2a287034c0f3889d106a178437a81e7113a20d42f091418e4622747de899b1806398c203840902c544b618d831f154934664e888bb1e9927762f28bb7031a) (ReplayFast.packedGroup 6 0x1ef46774e4d89420e6a725c21306a2388e6b68df29c2f07dc22a839a9bef1ef43b74daf842a36bc445918c9b7f051420285d49b5f085406987371116120c7318d9d8f5e42d26afc015001a12843e28e769aa71f1403f84910e1d2efe201904293d71f0c24d870e90ef2bfc7268f2089a316fc726421590ee134410a869f203e37c22eac0831769134606982150e6e340c268852f99ea0032268c87701a61cdc44f82151a060e6c26886ad0fe6125c4f5849d045a1fdc5df8d530ba91346681852f001a1342297c7b305be33942978c4f8d964292243c531090d2f2614a827a90ef085406987371a0621dc67a800d0d3e06540c9840f1be121de06982150e6e340c3f887f7189e1e9c671842f0b9204fc43b868f179200dc2838f451c9a38c243bc22d10ee42d2627c0d3042a0b6c39b87f71a061fc41168c4f006e002c6a9d049194d313e39b8d03045a004c0078c4f0f66412415f889d0fe61f9c7dd8cd89a07154c2ab870e989f1ab40a6839a9793064c0ca8dbe977f1ab486b839a976b463c1c548778f7a09d43b78ca70a0e00e2268c68f10ee002c01b42bf857e0aec3884215842a034c2688737113a1ec42b581f70fda1f941508bb50c3929268b88b7293d3127c7284955a23a22842f984df1bfe011a410cb6322e62dca268c21501a61cdc41084d1002a33d400688ff828a3fe2268c21501a61cdc4108413006e2efc47f89e909a211544aa49e98e6e020c133822d0705255647f80d30e6e08544108413085a0e6c0a28955070923fe0698737042a208420988ff006e2efc216889d053e015c3f387b3001e0514002895587fe37c2410c7a713d210be137878b0ed110b60a68e508827051c4aa8bee842b034c39b82151492004400a8cf5104202143d88cb5200a2a3c387820d0432073c0d9804b082603e43fb889f0fda10bc2168427106a0e2489d85fc95ff01947254a4981a61cdc41087b103ee1c3c313849b21f920863f8821501a61cdc11683ef104126ee28287bb1821255e2a8854d1ab125564aa8d9c90431fdc8c2422d8736271c6028710842b034c39b822d196a0852116c7f11b4e034c39b822d0f624014387849b010208646f8422d81a61cdc10ac82112ae227c3f88da701a61cdc116803711fe120410a839b001e124416f87b322e9208606987371042255e67a800d028a0012410c7f11b4e034c39b822d006e23fc410845509a2189c3d9813f0e2219c415d85350a5a1fa201bc03700721c4a47fc61d0c4205141cd8455007108b66d3822d0f4e23044ef813f189d20863f8848101a61cdc389870f0f66354413d81450fee39341c3481f89362f223c6c00f001a212a258cb6316a22bd456c8abb00522e5a116cda712ca017c007800d007208b4786439b8e26354438741f78aa2153438740d3811207dc34680d31f7a223482e8e63080a100c57f8d5a83ef02240fb88ff0d12034a0fbc7f301121c8c34485e11ca20e6c4508ffb0d12169c2589199152e19245da90c703ee0e0c1f583ed233a2edc0dc85470dbd0e6e04487230d1217842d387f307361d2c6a944b1828a0644002439b8e4602243448e510bc2169c3f987f701fa1fc48cc8a970c5219345da862703ee05141cd919d1afa12c43c6881f073e340a40fc9bb103e409a1cdc0890e461a247288a970c4e05142f09199176a07dc32686290b4e1fcc3fb80fd0fe23c440dd889d09621b7c2b58bb714920ff41c1838d137a0e6c5958b632362272c620439b903e2d4459e8b9707362b6240fc74312ae272c4cc8821103e203c5a44a499abe29226bfc5b3188529267998a489afb22743a6914a9abf0d447634d458a9a135a258c4b111821daa693c8a10be637fc88e917a99b3465c1c1474399b21d0c5a34d15902a2e3a369c89d0e9a1b4c8a580488e871d0c5c74d03966a205c57c495792ae21144218773224932e65b08b95169e2bcc56b80291571312e1748295053e0e0a5fcc2a503f12efe5da8dae974b0a6c8cb8388951b1e146be4a5f86c206e47ad4a4986a2357c4e3831093d32ed487049dd863634f24b2c965028a369c82d807c92cb020c042918881132594044869d01a63f4c3f887f713d2222c4ee8d2710cd281e1f8886693d302148c2408992ca0224069869f0d36083c4f489b893d7227c1af906105ce1d342f49175009245324f4c89f069a2e744a989af9276401a4c1c4dd170925fe40b8a5e92fb02e417b495385be0fcc86548d3940e292454688d2918727fc5208a8511a5022604489b8909700e401a85ac8bab27a42f489c312a6260c4b089af12fa1acc4bf45c18bca414225ac31f1ae908560428083028a01f4268827b0a4e230a044c7f7041e0fac4b2834d193203c41878eb701121a6c25a8f928113085410783eb0fe21fcc1a689651d6e326407885c1061e02244f545c18bca17546bf8f3d001902265df806709fe438429a8e75011112d615d82c10716380444f8444842b2594107834d193203c41f58a4b061e468c763884b1276170428086270c3a04fc3f886710a5a14d444f82e70e9a1fba107c9b90fe21fdc4b2821501a61a7c34d820f173a44d440784b4973b03a41a991931d6d083e3f885b50fee259410a80d30d3e1a6c1a88b9d041e0c4c0748e16973b10447c9487585ba083c12a44dd902e2c0a25acb3515a22acc75f83371eb908564dc87f10b6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fa43b880f7804603865788b2317262ce45cd8d1115a9029640186a10d4611ac00580a500261f7c30b86290fea1fec34e8673017e16242c980ab01c228dc07b84c90032399c26b855b00462e245788b231eae2e9a264c21b1985038623580a50c2e164c05587f50d3a038433140a58d421a8c235800b0f6e2f6c350846b0d46002c5b580bf176e1edc00980110d3a1fd46f38407066a29cc05286250b2e142c26480670ada0064733827f09b62ecc0234335880e0cd26f3c69d0fea198a5b5c0130ff602fc0a38fd108060e14285856d0a522dac57f4c1b8f5e306a301c02316462e9c82e86029af7101c78f4d4b823a122c022836688d71fd4235880699e73abc1b3811c97b7224c5ed446b817e32c4235433588ca0cd2111c2dd00c63eec3f484d50446082412a4cb199861ce410b8d52989b298477a8a5c97670b7465849df808a3c6a00bc01720921da2260c6a30d421ee4786881f13be1304679458d810a14147d2451b94862ecc57844c98b1a132405580f71e86086c62644c99e1a277c2648cf289f7153422a8ff8891b123427d806921e204e400744fb80ca13ec03e81488a2b146c28a86b6989b13243884bb7818a17c42cb42838e82093a05fc0bf05061ea45db8d4b1af52ede05f87a9050641c2503ce8d15a920ee4c38da49013359430e862109fe04e44608e788c8f2024435417d8ed60a543f440bf817e1fd4141883b10da1fec0be910110ce0b2c3238bb71a39191e32385d7233120ee6bd883b0506334c5038c4d0f6a058c1fd8dfa989b22544314a07912a281a41dc2831af6191c30e8c4d112220ec2b7856b0a16218c3db8861031a219a41dc891189a191c41d86dd0bde41da6bdc7f50046459c0be87f500461fec5d38b89050602fc59c8d7b22362c8c1c885890fea02fc88d85dd156e18743108a97024a16b40c580a921aa380c1e988031b8b2bc463e8f391c9d35ee0be87f5017e0a0c6bd90b118d627f26bdc0bf0c3a18845f79199152e05142ee85ad21f22a2a5dbce6307f62eda170c2e11c7131ae2008c6a9a6b380c3e4886699df051c20991390c4e15143f48295053e3ffa635c30321d63e9c3db87b5028a356a5dfc893140d293e0068e8093c71edc201886a901b1edc5ed47cd9b8a14de6bd8f9c88d71fd469a42838d3a05f63fa80bf10dd0586203817c817f1ffc0b0828321a2224c3e688910d3a0a1c147846b017e21b43dc87f50a6e18a432990b10c9e23042b987691dd2252414a884b14de1fa44018409030e1cec1b38c6b101a008c5c98ba715aa2c8c7ec8af08a6f1f3414780bf0f7218743108a4f09fe06343eb8f4114dd11ae3dc869d177e11ac5fa8a6e8507058434e82830f5e1cbc7018cb51c2e08b2141c1610d3a1ebc70185370106385c39d82828a6f058429b87af13c6193c880889319de357e34e8087093e3e4c87d8f2099df380c4e3869d0e2e127481385890b4d278e3fd853702c21ebc701869d0fea293c39d8cee8a6f05843d7869d177e43245fa8a6f093e16b42d285dd151640da140c1431ff1058614081610c8e1a346268bd51aca0a3c0c684a1138e304a0b0c2810f7214dc0b0828f10c602fc3e684a118261c3c4e382c70e761f5c0c684090ed23d8c136821c82c30a043dc85370fea1a84351881f13c63754637865102c23932328c7b90ca2141c2508c13138e0b0402187d70ed119466fb8e0f0586010a140c7ff0501180e59c830516150a063d78d5f0ca21fd4140853710c6224c67782810c06385c29b8de71bd9385e0428fbc9bcf21ac6f38407042642d42a687149bdb0a0443586030a6e189c0c68c971bcf23b42054d5f8c060a047e38a4f8c3a07dc310818d0459180e3978d5e850702140c684091ff2189c00a8455208d0a063ff87fb0f5e1fd434686a30d4219cc29b8d5f216a23b4301862921620a0c1408023169a2e4c3958ad48c071a8c35087af1abe42d46ea87f50d1a23b429b816109421be438a41618096004c70b870f0e2239cc31284510436165c0a4856310060d9c301816102310a062dc82ab149e37540118a0b149a2a445a68b6f17122e4c5d38b390502272c4e789991322338435c86b70cfe06847564dd591262f8a6afc7f50ff61cec29b8cef900627b601189ec949f21b45f18d1c93db459c72448ed8f8a33ba29bc5370f7227b440f846b051e1014537481f8d421a8c53745378a6e1fd486547e1903e003a29bc7f50d421a8c29b87df1b8a356c1818dec8fbf100c47645378d461a846af87f50a6e201c3fd8dd700fe224c0a38fd117a6142c4018afe8a6f37543d78a4f1d7e319c3f087d70fbe14dc30d84551bce0e2a29bc01708ae189429b870b027e38cc0344dd58fea3754865c66321932efc18190eb08021f0c8648d5a9bab1a84351868d0f5e375485a8893110a217c4019049057e0e2c1c1813f232e2bfc852c5730fd141765d08b930ee62e9a82dc0231711409e83d850b1ff201947c34e4d8d421a8c726500784221c527e9c1a108412b8669d8ae09bab375485a4fbd90d606347fc862708aa1c3a7c9c7c322893d763d78c029a770e7c69d4f5b880e2a2279ec40721993c867d2886112ae43c2763c40710d53afe35086a3001d3a0e1cf89dc9a7734ec0d64e778d421efc2354e758016003c0194d81975a102c4e38d809cbb1a846474cb39966367639b8d9c9ca3) (q (ReplayFast.packedGroup 6 0x3ba486c862901ee005c3fa80bf0b121fec07c814900fa008c43583d3030e10247da84d50be203146a54149814a1fd405f8589002e03dc0ba87a92162194c460817d1dd243646d2800b109605220bec5690a0a05f207cc7a90ff61fd473b898701f105d60528bd50fea03dc00b87a9101236945e18d65001a3ccc01c8c350293202c87a40f9a16a191a07bc0a5002e1ea476387f5017e16244fe80c78106021c116828e802f1fd40528017018e201a079c2e50fcd031e4498d98802f200c05280c7002e42c430a8e8a818f1fd440340178ff603cc1e480bf0fea162405290ab0f52005c6db8149018e033443283d3058630f43b78a430c3605d40cc802316462e9c59c9119128606a2063c0a50f5202fc85587f50b12005c0a48db70ff603cc1e480f908e211ec35181c106d2031c260807f21ba1dc407b8dd105ba082426782548293230403482d90fcd005e3fd80f3079202fc07c84710d461a8405290ab0f5216540a480170382031c0ba807f0c36433c3b74017814a02fc07c858b0ff603cc23d87f50d421a742c487a900462bc45918b93174e2ce40d3801710dd069e3b887db1ad2272c4918e8d15aa39444ef40f98fea029407c90b10c2a3a2c40341639b6e198a07cc7f5100e02fc05290ab01f205264608f3e81f31a8c05280f9038202fc3fd80f307921a743fa80c701ea32c419a89fc818f04f406340f9817e17c42cb80cd11823aa475840f38fea029401181a681531a8c35087fb0fea1f32052c7f50ff6029468e886d0152333c07987af13f903ce05287fb0fea40a468e40e18a6e459a054c7fb0fea029468e86a10d46459c05487b70a6d02a635186a10ff61fd468e886d22ce21941fc8536814b200c05287f5017e16243fd80e108f611e40548cd311262efc079861d0c4e194c85882e519a2377420a886681e7224c7438da30ad233443f282e50f2d02a605f80e108f211c423d80a50ff61fd407c8ff701e61ebc74387b70f6a1874313907b0306194c6ee80a9091a1054893814909a6082c18b4149808a122a079c0f90fea1fec05281490c5203cc26b886a81e703840a485870ca603e47fb80bf08f211c423d80a50fea16243fd886b082a06fc079840718b6252c26184cf008a1564054861905fe3c841868a5a81e72eb481380f28293038407c87fb017e1fd4052861d0c42368c09283bf02923a3c1e98993004613645c44149817e0294070861d1b4615a404380850a9a03e43fd847b0fea16242f884df008a2a3c05440f9817e038423880a50fea03e474387b70f6a18743138413216205146358a4e81f302fc07084790fea02942c490eb02c6194c858859106ce03e4079814881f343ac3fd80bf03c2100c79983bf0ac603e45d28cee83c343ac6d38e0301f1058e05290eb017e03843fa85890c3a368c0fb89fc81c30294070822303c2224c81487b502c6194c3278c451295058e3da86211bf606340b1448d8502252a0f0c48d03c2193c329822301c2029405f87f509a613ec43587af0f6a252c43785d91a9113ee11181e10c5212343fa87fb09af0f4c01184d597122bc45918ba716722adc61390851e95134e3fa80a5029112363ff80bf0be2078432786530446038405287f50b121fec2468ec309a6252c204886b10ce1ebc3e989df0151134e2b484e109ae011424a80a8891b02fc2f881e10c9e194c11180e1014a1fd42c487fb091a1ebc3da80a91296134c02284e10fa6219c7b981870b26122a246c0bf0446038405287f50b121fec6c28e170152134c246818d096f13ec313448d814a21aa0f0c2230ff60f2407080a50fea02fc2c4861d0c4212dc79d85970bb229cc26a86030f6a058c0a1818d10ce0c5c18887c90faa0db4105823d03c21232301c0a50c4202fc3fa85890446187425b81250ff621ac1e9802317122e9c26ccb39142e371455b44d5814a18843fa82230ffe04943fd8602896f17c42cb84b7019a24fc7c3818d0b4e219c43587d30f5e3e42111c0a50ffe2efc3fa80a509aa42c463582230293052433144d581c202943fa87fb0c3a18845f7814510c213547f4855100ce2bfc00684d904f63e7a26ac0bf0fea162405280e109aa17642c7d0eb0cc5088e05287f5017e16242f8858f0446051420283670c4e219c27d87d309ad163e2098147096e189a111c0a5017e1fd42c480e10be213548588c6b0ca618a43fd822286cf101443542238be206fc26c856909c2011411183bf06ce02b407c811c8447008c11144d9801e293a26ac61d0c422fbc0a28861096e003428580391cea15b452b44b78ad23512070c7f50ff6029404387b719a612dc76380e100263fe409287ff0c05052605f85d9233d03ce0df85f119e503863ff87f5017e16243db80e10106029425b8fa50ca6052427d870f1d8e334c3fd80a909a603cc61a866289a717c47c544b7814a278a111caf1174e417459c8a431a7503860528cd30f6e020c04387f5017e16243fd861d0c421ffc43582bd080e100c859893f0b2e17c41b480a9044636040a484d5002613643f440a98046417407040a5900602942c780a888d70844022825081531a84351846b00161edc5ed86a10d4611ac00580bf014a12dc09e87fb16d602a40928edb1ce61fd423d87b71f82162c26983350c05162639c801889a711e403482d908f6122c08e8eaf09a6130c26783671e86) (ReplayFast.packedGroup 6 0x8c5c4801716be03dc5d3863700322c8c0df80c7014a050c2aa8e0307a6078461a907f0a0208040f391671672133c638839101be03a4184830d13a226b455b84d51176068c6978423066e0b3c56a81eb049d08060a181bf0032078483f84f7014a021414b8d5e83c306fc052801902861554701802317422e2400b8b5f01ee2e9c31b80c70926153424f911b169a189c5cd91670b5e424c7e283cf1725050e0118ba101ee006400b8b5f171206fc06380a51b4a0f34701879903c22c2c69980f1186a169c2098b9b03ce459c69a8b3904022e4c235848108f2123c25f8ff90dfa050c20a4201802e03dc0118b8916be2e9c31b8019164631c44e78991139a26941c88177152229340df80a5212630246058b4d04be138c23d861d0c4e2adc2408139034601a435f85110a762f5a0f0c1bf018e008c6d28b89002e2d7c07b8ba70c6e006459181e1186a039c55b91671672346463841e18046006459180a51712005c5af80f7174e18dc8b38b3918e20e441ea89c512620dd409284b681ef029414380a517fa008c0df80c7014a36941e68bfe8033029400c90eb0f6a02940638019004609fc17f829a81471c6c05140198046031c26980f70032455441d401981ee1b8c0118b89002e2d7c2698ba70c6e06fc06380a522ce2ce414d87b51c060f4c40090bb142e290c6d689d11176107c16780191d4e27f200cc4990a9a151c00c86270fd204fc3c740f789a6008c0df80c701ee20ec3df850518da428c608813f028e0e0426889ac81ef008c5c98b89002e2d7c2698ba70c6e06fc06380a520ba459c14d808509ae16942d780f7173634245a681e12106004410040f7814a031c0df8023002e2d7c2698b9322ce0a6c26b80851e521f841008011210632d438c80f689af2e4c24c849317362d3438e80f68537008c06380a505363692269c023018e029413f4499893e127447f8da4879f02942aa8e0307ee0f3c26981e7010a031c00b84930a9a12642a38fa50c3a189c83d848119da04f43c787e90dfa0ba4125823b0625134e042849f1abe13dc83f44d191822f7a100c0c7014a005c0408bef090209ec10084d11ffd133e2aa8bad1c0513262048d9a89831ea4701448d8b9a2aa42e28aae891708340ad447b81ce406223cc0171952128c30288010dfa005485481f288d703c461a83cd1c7a3a3c7a286fd08aa105689080a2882706fc05280c7066a3f1c1e6c191031a12dc61a433580161e3214dc1451b7e00547fc41bf814a005c0df829b22fe1ee443183cd037e0a6c052801722fe031c19a8662879f14143df858d0c4e04f44f243cd8a0a303476f8e0f15361c421b4c1cf04390d9e5ab8b2b15c63d2c5544335851e1ee42048a6e85ff0c0c20090a312ca356a14dc0a5018e06fc437828f0f7210144318a6f0a0a26ec76f90c0837f008c8b381be852f1ebc81441bf90de029400b8baf037e008c5c48b39174e2d7c31b8fc7052e0a6c5918c71139625b42be86631002102485981ec852f02940df8fc707a6005c5d7802316de2e2459c8b5f174e18dc0638297131a19fc5d08a91149a282c5788dad139627144b689311a863c3c14d8b230cc610247c48da504be098412e85391e0d0a6e05287af0b1d0a5e5d38ba1002e2d7c31b8c5f1b5a422485d4283852e09ea13fc885231a42020dfc1bf10dd03b610980ec8413083480241ed969a11a45c941c196ae2f2c5c140c7814a005c06380d30f8a300a079c2091635031e0119167014a07b420380231672005c0e08b5f17122e9c31b80a503da100c5918c71138a24c41c882cb10c60f4c1ba812501e6031c4fe40f388060b1c1658083010e3fe407989fc83c3004c0f040c7818e1f5c4a4422387223bca104cb8b16062e1c5988b830ee60c120f0c48f2105070605287b7201106fe0528db881e7004c38b84551f49029600b86a10d4602940798d9d01a506a6398839a834f1ea47d840f3900e029605280f302ea45a20bec73f1ca105d600b80d30f821a8c350869d058e0b0c1168c130ede1cf480840f38d3a21bc34e80a50f821a8c35086630992086c3288710814b005c05280f301a6223c5f140f38d3a03cc4374149887e111486383bb054e05ac1e740f39baa029600b87b7014a034c4f39168814b1a74052886e817f18dc41e40a58d3a1edc052872f0df21c42052c0170d3a19cc05287fd017e162467a8d5301e62ebc0118b6f174e44244e5866312f2086c7ad8c1b01b612242cd40f38f6e100c0a38ca7070a0ae472a856d0fd2015c2948fd0817f02943fe801701e6052405f8023169a2b5439580f797122d345d3905d08d244a45d040a58d421a7407b858919ea354c0098175014a198c10d84070799029667a87b705ba0844054817d08d609441418369098e101c5d980a50fd105f63db89c903f20b34152885f0fcd05d600980170806051c07f887717a503de00b80f301ee32bc20380ff13d905260118b9281f3008c59140f7880603fc40240f38e7623b205fc02316bd02a63a09006814b0a6c13f4017817e005c34688911ac1005e05287a9002e21b407980a910c503ce052801710da1fec3fa8d991a39005e05287a9017e1fd42c481750ca642c44608017112603ca00bc175216202943d4865311823ba486c8017017e42ac07b814900fa39e406480ab032221aa07bc175216202943d486531182))) (q (ReplayFast.packedGroup 6 0x1f023e6c6dd0db615c430047c993f616b23e0c7b100191e765558ac916822d4c0148b688f2f1a943538497015200323c6c3451d6d1cc63d78f0a8e53224434988688e3725344e246f9808a3b040748d6f031239f2356c0ed006e084c5dc8c0503220c4a354c6a70d4a00321aec35d18c51a8e00686971b510d5e1ab86a1914220d234ecd0f056e2be2346c4090019194e175838f05e2194c8b08f528cff2cbc5658e8d16ed194e8bb8b588ca32eb4432855710cd191e2348aa68c3732ac2bf45158a2a15f230bc3eb062d06a64368c668073067c15840338c563b52006cbb10017002c5ec800d1b3a25fa007c74d18610036628800b801e00340058033069a4642019c00b001a003c019803921ea32cc005800d001e00cc5f880398bb62782019c00d001e002c4e18647135e0d44799893b183a3c9c30d8a05017200e4019865121ea06a406986170c32179435585a48c2f0034007800b13863c8c799893b183a3c9c30b9165185a1fcc88341a99e463c9c502800d001e002c4e180b90c2e00e449d81a91832258461691648ca30034007800b1386191c40882388c3317cc30c46479e6624ec60e8f271382186c502832d0c2e003c006800b002e222c8728a7f202a254230dc00f001a002c30d461797621fd430b461b86a6464230bcbb10b5e0034007800b007200cc4e1861721ea16c42d98f9d22ca18663a58cbc8c2f003c2d7800b001a278230ac5df18f5180e5b18637175516368ba858d0491038e07380e30a5e00d22f8c4d7057e1ecc8b645d98b46064c1cd45cd8bca125c39e85a51a060e6c0c985a88b8b02dc2bf41bb9df23c2c07389b0806f2ee424e82130e6a40140769057006e103c8258a5282db1b5c36f816d03751656276879d0eb9164e45085f31bfd164600b8b01165e2dec3d490208b1f3dbc459458d8ae6019c17444d5834613522c5ced7131d16262288fec8b0f204c580456596ae0704233857c8ac7204c58144d9894206cc04384d88aab1cac2348fce87bb3c0450483dc8a832c444398b248a6f2c2458645119cc22eaa280cb7716fe1dcc5bd44fb969e11a45ca44d98f62092226bc2bf19c913564b586b883533a9c3d881a889a71a542f085a689a33efc267c6b5020913264088b6689330e3c24c44c19f4e38ec1c244999dd61502240caa115f2332c57b427f8fb225b45b184a901be13042408b8d0afa18dc13f44818952037c5cb82eb0932120459e8b9f0da61cdc88e84b089832d8c2e58abb0b862e3425480df172e12642408b3d173e12ee39b911c893312641cf827e893312a45b18b97082e266424c8d7d15b2078c66e8c148933248c8bc448196c625b44cc871d182a078c56c8d7d157611ee05c85cb0b0111e66fa8b5e88d73cc45bf8b8b0c562d82233d1ad168a172c557441b9d820c4c18886950d22271a20ac73f1c95104e0fb850a879f064c1c043cd992e2ee41fa8c0487031aa400b86ac866b12542b284da864b0bac07e4309902a2e7a17fc2e905720af41c1401b92de30ec4ad898d0976006c35f429b83c6310a147c5a701ce0cd2143c201106a227410080d301fa085459387f11c962c3c3f98b97106a41845d5839716c621b45c686371b1e272c49182b71576274445d8b3d063627742a08c6f0e5202b40cc8cb5023a039c11c420186c60d7c1ad820106a20d7c1438215167a0d6c57a8b0f16c60d8c55d8b27071e343c40c8b73124e22e406980b90d123d9c5a885cb0b021fcc06f428786b62bd45b1835106c62aec05c835f167a0c645c08287171a1fc45d5839f0c62343c4b8892711721fcc2c189b908b2037c24b88fa850f2d8c57a8b3d157635ac13fc7f1175508063f8913481c32c8c16a8af081bf2d8c88f8b96803307b45af4017802e006434680df01c1050e1928ab681c3050c07080190d1a440a0f3c78b148e1f9a0a1c0e11cc6008c0a180190d1a369407081e7079a38920f3c0230286369407081e70cc507ae55182b715b905d6200886682c70e3c77288c88287006434680e101ee21bc71282cb10c503de3e2886281c3224400cc017003221b407080f701a6010c3dc886302ea207a07bc0e1003221b407b87c12202050a07bc0e1003221b407b81eb220503de0708019050e1a8435180f70f0e106c3d486150ecd050e00c886d02c6038600c886d01c21a74431886705960f34731833481c30064436801701c2034c72e81431b3a1a8c7ae414390da43343e289e7180503860a1801910da347433181e7037e398c07041eb80321a8435187cc8287006443680170286079c0f580d31cba3cf46ce41eb803221b40a181e703d6367c1fb86a122263ccc84641eb803221b40f38e63037e03da0f3c6a31b9106fe3db910a82871fc433140f79b4a389c7ce40a587e2319a00cc0a50032005c06fcf5d01a5031e22a84a0803306fc05280f701be031c011801903ce36940a18c35032213020f3c0170f7e14146368bd50b1a04f433884670ecd050e0118143018e369405284c901bd050e06380231b4a050c06f8b89002e2d7c07b8ba70c6e006459181bf014a2c2c8b387a910122ce46cd8ccd18e2128c4e8847b11763d3455b41e1817234f20a1c0df00462e2400b8b5f01ee2e9c31b8019164606fc052828f0f72127c24b83d3205a2d3459c85c318e20e444e589c512da24c41b982590ed21e146b18b9281bf) (q (ReplayFast.packedGroup 6 0x303e05c85c897770cb41144467a35a119c5ab4ad38d52462c00547bf911e36643df8db50d4e002a3dfc88f1b32218c43387bf07f6002a351cdb708121a8a54fcb6116aa2c545548b2b099a2d5a301c6031719292e31b8ecc827b04f403e48e38bbe32da3d2c0e906a6012c77d87f711c5106e074836108350c8e074841a80e70c8c525407180e201cc3d24a578bf21cf441a4a4b873e36324a5cca305e122061a985e91d822eec440814d94960532440c5e91776127c760819517391f560bd83f50e2624ec1868db0829b05342d1840e896f065411644818c5a11d61cf8dd9193a287a216c1d31f1d0f763e0871483f32fe40fc806722a50a0654f8aa115b60cb457c427d8fea092a12ac56909bd092e069873f049609f464b825484fb084482c425581a61cfc12a800d002e32d46f84255802e095401d424b8076034c00b87c1049609566f882538bd2039c7fa424b86c6039487141838076060c2f49060842b295c646418380761fc4069873f223a0d8c00b8215113e0b9c0b98e1b0c3a18846378cd5030600340c6835c8077034c39f87f1002e1fdc01d835f113e0b9c63780f30412164c70d81730c4218747008cd5088a06340064209a0c21b4c2fe40f381a631bc20a82e7113e0d7c830873f0bc2179465a8173009200348ba800f0d3e1c3464986208077034c61a825301e63d4401d869f0f8103ce06987f7186a105439f820905ba0a04104804901e6092c16e8017042a0b8c13e825303a1082602482530fee034c61a84150e7e09541ee8015041214bc34f8017042a20c481385a687bb034c1ee85e10d12320c21689e918510f7618c8017042a0f743f88ad32269094e06987f7186a105439f820d04220a02079c0d30fee30d420a873f05ba03cc129820d0503034c00b82150fe20a0465a814d00fa003462a894b0e1e220406d907b0b5e17843cc84e30b6a44cc89591091396273447489a5181611d2079c2e3002e085406987f7186a105439f87f103f208ec1048c0f20b214bc3ea869f106a03f42f084b70b6a44d48959109024a274407988bb1026120261ac0d3002e30c620a8df0984b2044555428180220a0400690d71a063092140c69f050130960fb8fe48503004c042828083af111c21f818703ad2afe4098abf1609307624e870e81ef219c64780f7183310140064221858e0882608c69310c53016798900b1b592fc68698b3c97df2b340148b8297cf2c545518b13158200a458e4be38e3618325efd1ad1d9a15f43238ab097b707143198be711cd2f663528bfa97af2cac5988ecd15492f5609b838a80ef2ab45bc8b5516862b9c580807715952f2e3da87bc953f2a7c8968ade97872c6458a8aa31f6e2b7205fcb3b16562cc42da80be977f13b4862404380861ee46de81950702194464385531ab111ee54e846908f52d26748860a95a32e3c5688b48974b0c441878dc10022087a501c65f11050c5616f8a028217042c18a4aed974a2cf2568caed15a200a45594bb9902a2de255fcadb157e2bf4550802915f52eb65d68b00976f2c045d8c81716f12eb65bb8b4315962b9c556880716a92b965718b2b16ae2b1c58a8aa91d1a3214665479d90221e745724ba590222cb25c5c1e3006529fe6398a7f037e1a325b5c3531be12d4e5528adf00522caa584cb2f07b62c62055c0ab00f92b4e4098af916062bdc43c8eec94ff03fc4e08bfe83d72bdc0f58b1494df21940ca886281d72a945618029165100d6075803494b70b2415d87e694af179439e84971ea2293e2ab894a9207223c4814a4790ce0fec0064a098372228c22349538106254a34bc1bf0d2d10e63f484390fc928165698773159d27ee4e1886489cb0b7c2724697999e3f7c34b49ed982a2c4a323c6471551226e44d884e8d2f1a5c00649e39b6a36dc4f0cdc70019277e0ca838093bb0a7417449c985d21fa24d4c7b500191e0e4d487828bf712f42fd49c18d2e27024e1c5570701270634c800c926f23f449b49bb8aa626c60c9800c935f1eb41a887d88f5b084c39d8e2283df0d3c0f747ab8f561eb400648ab830e061418b44619156118446349ad96ea21c45c0476d8ed215443b649938f76391a294c7690ede14a4284498f90c621946eb81950019261e1cf8f9a92ff0d2464c497987fa41ba208c085010e1042201c40508060032260ce11098117268058fe6874345543c28a8d085e1d9c3b4800d0b92460c5f783a102e23f524b5c8a322091ef61fd83f9001910a62148dd2842f003410b90cf0f7a0b324b0c49d12a31694348894b8b5217642d246d9830a1b62246c48d1cd923fe2d788ff06ee033c2d285a903261ce449d47338e6624ea49fc2a503e924ee681839a91ff0ddc24b80cf819e2adc5af85cb16991d96294905f0ec923b65cb8b830cf22dda464cfbf0c62353a459c3ef001921de2d685a7092e1812040c1951b8501fe39d8c3680fb01f4040807f00191d963b2870e90c3037c393484b8f4e01943c487e90a46279241dc7890ade1f9240fd0c707de110a405c2130e763e0a403c1e3063a35d461c904e8fc30d842f488348fbf17a407485a91d8a169a3edc575106e2e3430183970e4e25cc4b689291396363c422886d11be1c8c5b9839705d606cc55d8c25215a105458741b38e6e1dc482987f31cc21e9c67187670fca11540d947d396be18c45be47c18f66) (ReplayFast.packedGroup 6 0x2e3c41b880f166f0d1c2884b2591461f048458b16964320dc2698aa287f70fec2b34b1f8f8230740774b1d91461a4434a8b178f82003416f87e6962b127424f8c5a95df0d3c68f493b8b521694073893a8a5b14b42b940e3893a127c07147438e862e0a517c77b0ee6230a454c8110a211d0e3b98b86864b0c94551433d8bea28ba19ccb6d0ee62da2192c32515de281419c833d0ee22bac18e83330a6e417444f87430e6e377c3e087e520761c3c2a3800c8e872bbc19e8339140a2bac199905d113e0c7429b87f51626414c57b804b16221d0c06985010c622c545b485b311512c563b981e308d235fc5b64b1396ba1dcc5ac4af796961dcc5a348a995ee25bc5f588a91b412bde2be84691b412bbe19c833d172a2b5c5778af31bd60c74199853720ba414c44f804b169e1fd43958b6109f630544ce88b915ee2c466b88f0311020d1c3ef4af796c20c645b885b30afa1604056903308d6204400b8baa95df1fdc5514ab987e60fd4006433986722b5c55c8b3a867328145778b3306720cac85d4aef940a1dcc59b8ab986720cac57b433d95722ad419e8a0495d72bbc5754ab995ae2ae419ec331067a2bde07e905c956b2ad43b98ab095bb228c1dd8441087e06dc172806890d32704434429791261ebc3f28549052d2b0639b8aa380464172527c7390ad21f92052c89301490ece1d9834107d632645e88a339466062c0084a339f02062c0a545198bae127c2d244f18d6e1ae428c84f0944b35b418740f9804e03e23dec8930f52219443187670a9e1ef2500c7a7100f3e0c0f38a9a8d431cec1738ef70fd2228c79645418372228c1ae442d873e409218dcc8d092e293c5e642118ae2228c26b87c1151d082605c8c0483d70d3435041818a9e277a013c7f3004e1fdc56e402783d62f0c39b8181154608246218b1d16221fc459287f5162a28045348a25073e0c6c0398dad1d06252c56089cb004e35f44b68b1b01362c7c10a8b1684132f0c57b888118a106060f58b1103021fc45928bc30e6e280463187f7113a2b7441a820915ee15041a88b2714663f2c62042098fea2c540f58b110fee2b7405c87f1164a28046218e8283d706045e187370fea2c5450087f7113e418456e88350fe62b045198361069a2c745518af7096a201c4938b13117217347d48b16830306042f281ea830306042f481eb962e206410441818fe22c943fa8b1514022f0c551804903021fdc2f08add162e3ea44b989290fe62f9c3698b111e6e261c21681ea830301245518b130fe22c945e187f5163617f46318b110fee2b745908871164e06043f98be68303003c10881811eb92c866318b1118da272c3fa8b1517861cdc3fb8add0172227c58d87f1164a43bc3b88c6b12de2fac3f98b1d21122c843d38ef7209e2b02635c7f5162a28046354c6d8fea2c543fb8add017228044b68c6b9de21fcc58e4c6396361fc459287f5162a1fdc6b58adc94f7064407a4a0194f628025d1c1cb03e529ee2ba8a7b0d621fc47b24b199b16267a35ac5810d6a040253dcbc30e6e2c6c5e18ba3162e178453d87f112c22c9c592863116321a2464189e91cb62f0c62dc0ef01e214ba5d1cba30c622c6400b8811164d31461048b168f4b17a43d24c03913a46925e1c34719152e8e3f88b24963f2c4c0118b230dc62e8c58f8b189747005c13e8b271016396a58fc9cb00462c8c4b6862d1b9e28063fa8b1493e706e41a5844493db16cc683483184260c5a2ccc349087d15064188af7037e2704433854110c508264188af7041222348b589c110ce300c2a0c4090f6a41a2104c20915ee1fd458a87f1164a18c458c80d3082a18a4418889d0e6e15041a985f71069150639b889d01fa1fd43f9804717ce18642f985711992125436b84d7031241a2104cb270b321fd458a87f1164a03f43f987f710622bdc2a08aa31f5225b44e58c4116220d3422f820917cd15063f88b25164e1fd458a87f3163a03f43fb883115ee0d4c2fb89f3162215046d689cb133222746be883514661c643a589ec93e7447438c8b1d20a635f45898a3308d235fa418caf718a2008c59188370fea3d9458a87f3163a03f458d89f3162e20c459386ab101e2a8c58f8a4b082a25cc560892919fd27ce3f98b1d01fa204440a8b27163e005c4f9841516322b042408b11111e2e8c1a68865203e39ac1884831802e03f43fa87f710620fdc6aa8b110d4a37644e5896d1e222f0a418ca0118b60c44418882b0b4e1a9c8464c5b81e24602355c7f506a622042f480e91d6e034c2d48ec10aa606543554c558e6a0f3468d4c51964a1fc407c49b1837e40841a483f7199e1ed44d88310934311a44d046f9869e179c37c42f581660bd2621c3031622310c59387f1164a21fc58d8a7b1bdd310e20b85410fe2418a230c6ed0dd60774230493992723e2261ec5e31d81133e267857e987331e489847a591021e925edc0b717b5194e20b865289330c6c24c4589802a162261bc7f1197d261e1968986850f005c14345d58f722a3a107c1410ba9051e00b820e81931ee43b3407d819201f209dc13b00f904d609a807c8283050403e40ef81de01f2060c0c100f90316062807c8187030c03e40d7828e01f204ec09d00f9004e00980d68297004c0a540118022052a07ac01101e930d65548aad204a2ae22d5c4930bce16aa614c62b22ad)))) (q (q (ReplayFast.packedGroup 6 0x34c5c086310fee0c8c39287f3172d1c965a88ad90e4a30e45b143238fee207c29b87f3096226e41a98322903f14dc2fb87f70fe612c230cc0e709a516260d8881e8a6f1d2c1088b9f0be6044c0f58e5684231cf42f981130ae2414c3f98955008e084424884e11d3a34da29ac38307fe0ff400644858be6138426f84511629044e3a5889d0ae214d408980670a6646ba089c5350fea14dc2f9874b113a20d42b8858919921b5c08981af036a3a1430c800d08a232ec3c784848b1314d42f9874b113a20d429b83530f361fcc74e8589137114d63fa85370be61d2c44e88350ae21fc447d8fb902261b8436f85530fe614d458b84d7049200343d3868f0cde018c7dd91ae962f1d2c44e85f3106a14dc1a9879b137114d60338535235d14de2b8889d0e9617cc023861909c2114429b8b158fe61fd42424b138bf20c6c35589b895cb172c5724af7911e2bb64328fdd10c52b9605c8d22904f0e5c15b47079572405c00640898bc2176c79887f70bca17a40448daf004e3c644138ae516ae2abc5668ae90fe60cc41cb8d730e0d209e41b88270c0502267988089106e180c20a88279026209a0b1c73f02fa1e9c65a816310120032572c5e10bb63cc404485e50bd210543fb88370c063c643f98637158e2b8c41b846b1b5e009c1cb887101121c1c7a9872b15ca1cdc2c7889f0ee22c4c575ca0115a71e9c3b442658d220032000c0bd000209924f3c2eb10a22bb44098af9082a2b0c44085cd0fea279a560c7f51b5d2ad68248d970fd11cce77c85e701ce1ccc2d24aa380462bc2446c9c10e291e6e3cd888c85970b2c67c488d911a0d1a502c863221627024f3cb5316512236502888d13ce218a502c88d10c925de2038409135124e681d886891db03dc3188de0915324e46c747438f6a1c5660c8866877f1a441df470b8d2a352234ccfd7108516f6445848317b22b4a29bc0650ade14c47d040f7906e008c82e803b01ee2cda273c5930da503de40780f6857f228c17381d58ae23cba07bc03b169d002e8b78bd91892002a01dc83703aa14dc01d87af16d900ee41b81d50a6e2db441b802320ba1cdc3b8888b0fca0afc3a1803b111603dc2a4898e857f20dc011905d0e6e1dc444587e7057e0ce21fdc8911bae0ce64e08862857b1a641fd41d5906e075419c82bd1151131e2a9854d0c390af63b88bc309cd075626385bd0e2a03c418b82130e160c44041849f057a075425484e7069a134c415858c8e2b16f4263883713ea0c5c5608b148b7b16f4263817b106e127c38a800d08120ffc15e81d5095223b410989770e86163401d88a492ef03c459048ed857a1c4238ac2bd04361c442dec837158100ee3fb802700762baa288c6910d2a003214bcd59183a03bc14b44c7857a20dc0118e9f20b90c9639d82130e290af641b8aa30f820af419c80f111021fdc55a8aeb09a61d0c01d802707fe0c4418b834d0e1a40e42d48d6b0bb62c4a15ec83705790a5e38a821b0f9107560ea87b1150e2bda0eacaf7052e0ce439c883703aa124419241d595ee075441b84c7154622741a98a56898f131c39c874309ce1fdc1a98aeb062200ec11683ff004d139e41b8aa283ab2bdc41b8ab503aa2a8c14b83390e861fdc57587f50076009c41b8b130c6e292c4b689cb1022376428880a5207107560ea80470ee220dc2b885bd0046417465d85f3113a1fd40068fb90312139c24245bd83aa011c41b8aa30ae217cc44e87f512ed131e14b883703aa1ce43b884c70912125424888ed2072281455a804714e6008c82e87f715d616f465d85f30ae222743fa89bb12ef3ee467386d68b7b036c19c88370e860f3c2de8ff90a0219d431689770b352816072852f206923b62638495052e0ce441b87390ee22ae45028b25032623b2502c339106e0f3c476c5671151131e14b8339106e1ce4192c70f057b1ebc45442978e72125c6ab829701e22c7a14bc837092e16a42f28aa283ab20dc3b880a906a22a8a054c21321721ce46f990e3032200343e082bd10ea02a426387e882c71a7c34d800c828f1f9c72087c680771fd458981470e6e1d2c57b883700760c9450283971ae62d2a0a3c147207220dc01d832502c62ad40ea80170a022f9c5b88af683ab00ec0a3903902c62ad441b8325072e144443887f5162618dc0f04163913e20dc3f083391152227c3f083390ee22f4414b8b170f5e439a0a3c83700760c9450283970d6221fc0a385010c5a30cc4a589cb138a007c14881e303aa248c4a68b9114822a143bc8b4b0fea2c4c0b184ef0c1619cc7ae88ec828f20dc00b85111022204c19c85370fea051a5a7cb8f0ee62e620a3c4170d622c4c0a38d6b11022ad201dc837179a14444088339007640e45a7827d0a0100ee41b8bcd0a22204419c88710e9a1dc4173889f20c21f843f787f50b5e156c589803b0c6e140433c8f56979b222c3a68771179a40e43cd8ef6979b20dc00b8501169e0ce440c8537082a0d1a5a7cb4f179a0cb455a4bcd98862bdc5a78ab516e317448118bcc969f20dc2f48b4f22fa2dc429b4c438e9a18b41cb85e517ce40e443f8d3d0fea2c4c05c8ab50ea22d3c18d914e97cf414c3fa8ab51626171c8114bd19a2a1dcc40a8b98979b1fd45894bc38e6e222c79e87af1eba319c3f284090a9236725b8c88b16db204c2884b4f9afa45f444586aa9697) (q (ReplayFast.packedGroup 6 0x1de42b285390b3a0f4c7c48cad04be04ac09684768b3b1ed48184565a05a219c63388650f6e423c437423998be0e5c079801704fa106c31688450ee221ec41b8d1d10da08e2263c7ff1725106e5be887b16e90ade0118b7c84731ea443289330f5203cc8168bd9047109f600b80f318be0e5c42180231d1108e613e886281e71fd405fc0f3017e317c1cb8239056e0a6c5c08b63204a21b4100c74d040220d215bc0f30fe624cc62f8397106e1e6c23588451b1e1dc407b886d0f5221941e98f351f1108e607987f3017e317c61d8397106e08e43cd846b108a363c3b880f710da0adc8ad899b0f521efc87383810a9e1d9a15bcc3b017e1fcc079823918be0e5c41b879b08d6211407b8d8f10da248415b87bf0bd2278c34e915c856f0e5c05f87f3187603cc11c88370f3611ac62f8d8f108a1dc407b886d1266266c3d4827d90ca0f4c0ca8f89070209642a7876a847316bc5c08b63083618c45c68ecd0afa2aec2fc80de81e71fcc05f8921072e005c14d8b210e7e1fd41438b63002e0a6c13e817d0e7e03cc4d787a719c62c3c26382b704722aec7a288090bf2141c2ce44b79a0612da20dc5ed0bc217dc5b186311041060e40a8b84817f1fd462f8565100e02fc59b81738c6e21c46c740bf817e227c20d80d3100e317c39b86e30aca02fc41b882310e21bcc566906106be060c17387a719c605cc3f387ed098e13146ed46f38dc6248461d8c7f072e289c0f18f5906322abc41a90530b5e2d140e08d630e5620e43794823872e20dc1b7809710461dc457548078aca02fc20d80d310a2317c1cb883706de454404b87711ef21b8c41187a7113e1cdc40387688acb15947bc8565017e106c069892105d61b8c39b911d09ce19fe5548b4f06622b1a2b2c0bf1142106c06989210aca19fc39b911d106a178461289210aca22841cb8737106a17cc2d787f318760bac05c8f590da61e0669f8ac48cff02fc20d80d31242159439b88a10fe60e5c88e8835156217cc413897d1eb2012458281d31f1e2b3a2b2c39706320d7c1b082f3169e02e43f98ab0817f106c069867f10a2248462f8c3b072e20dc175836f017e2cac2b28737113a1e0441a831905e6289c05c8ac31afa2a923c0c5f30bc217dc5948b2d13422a922b2c7f31665106e33f885118be20dc175836f0836159459780bf16561ac4593867f13cd159620d867f10a2317c61d8397106e23842358781108a363c43891510e6e2c9c371803b102620446718b0316ce125c3ef856491c3106c490839711c212ec5a5831906be2d3c3f989a6969f0e5c1798c1705d6289c7658f529697106c25d88a105d61fcc22f87370da620d42f0879c934f269c5ac48e1924212ec5aa8397155a209c7ac8b01082a2b2a3c0c83708d61e0220dc41b11c12c9e1cb87f317062ccc4d3cc5f204a21b44908c3b05d6269c582834d08be2d1c3698acf00963d6455885f716223dfc5b480ad0b663efa4d3c2b715620d848298d7d00962b3c819831d1c25238640787f3171d106e33f885118be0e5c17586e3101e2d6c5bc8b35204a21c45c28723137217841a6841b20c2117c5684781935a363a33fc93318be21cc60083db0ee23e2412c87810dc603dc33f8ad30fea276a33fc4171242317c1cb857511c2343c812867f15a6034a33fc92118be0e5c41b867f16ea35f461a478198be310449983db195a0554600851f10e60e6424c8921164e30ac46689a70f021d543f980f6964f3de420b892118be0e5c4708b2716961fcc8bb4b4b9afa2cde3f98b82964f0cac3f98ace8933126453a80230fea2a42546ca990f362a02525c73b1ded126624c882f80462a4224ccc5f0932363c61d882f1502292c43f8a5914da414c5388dcf164d20be037806d00d60144026804f0f362a64417880f1a2d20be62f84990f362a646208a6d12420e5c39b911d14b23d6454644998aea248431b8631150229f40118a9101a6126405680b914b220bc593c7f3150920be2fb89211afa29745138e8d06320c745368a65206620bc0f544998aea034c037806d00d60144047804d009e0e5c17982f7164e29643f988c303c6297439f841522964474532886d093229b2593c57501a60cc4546c82714ba10545324971802e28e20ffc26103fd1f6e03380630cdd07d6180880103e903ce00b8b37161e0a6c54686290fe21d345d587f516c61fdc6d7828715ea2c9c07985f70bf217a443080df0fb625b42da914681e7005c57a87f1175636bc593839705361d341438b63157602e418f84b112e203cc2f085b4966f005c14d89af16431fd40694b1f869e29ca58bc1f10f1e1bf2546c0170fe61f624b2d155151a00341f78e3112c92c5633d8c288e4b03a418b821b0e4a003256cd0171f2e0c42392c5e30e1516ee3be8fa3212d0d5e2f9835685371fcc14d432383c60cac392429b95b22e5c3fb8af506462e3414d8b3d0fe22eac3fa860308e90a6e14d905315b22e5c3fb8af503c60c8c5c68abb06621fc43fa8bab0b762d8a47dc7f10b69207e5a887f304fd0a6e14d87f516c51c961cf894a85371fcc14d45378fee2bd214dcad919ba15d419187f10c06037c5cb8b8d16a2170c3fb829b15e912c601383971a790c8e3fa8ad9113a207c19180fd0fe62e5c39b8835063214dc3fb8b630fe22eac5a884b1223a3f8459e432396c61fc45d58537173e) (ReplayFast.packedGroup 6 0x1bc036806b00a2013402781f91186080411981c7045d08ce1c68091011e24344888499128e29a4495857707a60eb4536832b08390806027805100d601b4037804d02aa07e446187a714c207a454a820103fa08bc486849914d20e246068769118204fc3b2422f83c60244046822f04660cac19983310e5629b45488a5920a629c2100c1551f0507ee1128a0f040207ec1528ad28403089450781f98f0a2b4a0f4c7f1105d071e0fe8f8283671e9c3c387690ece1f9c3f281e70572151429182e9001a220c034884f02ce2fb4500415580461cdc54841498dd21602099c53f0d7104360d886d10f5623d206fc355141102f613783888153037c3fa80a90be602f206fc7f3053604343fa80df16c602a43f88bab1afa1fdc05e89af15762bd436985e1161e0c7c59e8b73073e3eba086c7f501520c245b985e1017b02a414d889d040102a60548b8d05361fc483087f516c602f429b87f501520a6c3a687f10c06418459e8bab171a37644e5810d0fe609fc5898b50821b273c4c889cb12da02a414d874d0fea0a1c5c08b6320c223ec3f88bab171a2dcc3938fdb08b2156c8c387f310c102a63fa80a8817b2fc407e40a981521794391829b082a2922054c7f3017a17a45b9829b01520d7c3f8889f05ce2eac3018861102a25b45cf89cb0366003c422811519f502f602480a90fe60a6c007c35f113e0b9c3a6800f0fee095c0e581f8815314dc47d8b3d103e272c3f88bab0c0636b2000c0f304721f64011810d01e6317c11c80a90652025c0008837136a241c3e080bd171205cc5af814915aa03b4405905c817b04340798239120e1f044da89f9017a0a5c4fa8710821b000462f80f3047202a41948097072e210c28f893316720f6c1488499003e32b40aa88b111e624840bb810d156e0cb47c68d0f02662d7c30388111d122dbc2eb870b136904360008c5f01e608e40868b8902e62d7c409814916162b544fc8aef120d043604280f3047204344fc89b50e4a241a086cc5f072e03cc11c80a90652210c4998b3907b632b40aa8001012e06bc0418f89038e20dc1b78de3081a064408686e303c611dc82e410d8002317c04b8291072e210c28f8499003e2334480823901e624840f4832b05e627e448380ad0bc6185408640a981e6008c054800104720c340f18b9313f226d4483872f0faa3c92186c00101e6074c11c830c8153008c62f80f3015200040e98239171205cc5af8149061b2b5403fc9b5120e0d24109807e8293078c26340a9800203cc490839700462adc05481e31eb215945c940a981e6008c0a480a9106e0bac1b78ad5061a228c1a4859c861b03cc4d940a98152052601180bd81e6000411c80bd13122b5205ec1e319122e4a054c0230ad6228c00081d301e6248462f8397106e0bac1b78ab701522d7c05c8f59104e0bcc56a8b0b06320b9c12b824f0fde012410987710292211418687d311c645fa054c0f3156e15ac04288a30002074c11c892101522c2c18f835d017a2e4c5138ad505ce1fb43e089fc86bb1a4430940a983a602a456a81e3172602f434889f8817b15ac451835d1c821bf4172847d20f225ac03440a985ce0d2412b824f0092084c1df886e800308e40798921072e20dc175836f05e20bdc18c800110da0ca446f8023017a02a455b831f01720cc45858b5f15aa0b9c3a3859d1c82390c2b5835d8f221e3c83c896a815308e4079839712420bc417b80ad0002008c41b88df065202a456a831d0bda2c2a054c837047203cc00088df065206e405e839712420bc40118ba910da0c64173874706ba02a455c89b2817b08e40798023175226cc0798239072e248417882f7015a00040118b93106e237c19480bd15aa0cc455b85ed9d9e27e208ec119023a17d402540a9837202a450440bd847203cc1cb892105e2000441b88df065221b418c82eb06de0b9c05e89890b3a02142b587ed0f82241a2cec2e7157211140a481b1057e00340248874817b03cc11c800106520b9c1128303072e248417882f70046105c41b88df10da0c644998c7f01f616740dc8a09067e0f4c55c892d195a02a446d815101421c643a780bd182a2d32054c56b1c821fb472180570f950006011823901e62ea44d980f3072e248417b8001015217b455b80b90acb1ffc5af40a9847203cc5d48a4d0932317c1cb8843012e147c49082f7003a0004371815d0aca2834462877105e20c6449983db06563e24656880f15aa09840508b9b14c61d1c45380a90d5a112475545ed847203cc1cb892100020bc418c8b3913f2241c3978cb515723ada2b2c0230ac9167617388a313e5159649083971266317c1cc83d305e20c6411c80f317520f8c5858565156e3adc4fc456598be025c079877b174224cc1cc823917520f8c5858921072e0bc4198847795aa202c483441b81de02aa000cc5f012e03dc3aa8921072e0bdc421815d0a3e0074178823901e612644998c7f004627e44da89071726202c8068f9915aa2d3445888cd06621cac46e8917182a00020a4c43f0abe052219ccb590c622dda11cc23901e60ce43d787b50f6e003443789fd081242521fcca4d14162f1a19cc23911220ce213ec27d10c90ce66088a0501e6198a15ec2bd164909f61fc8338847303cc82d8c5f072e03cc00b827d083618b4422887b1416293441b8d1d10da126449982391742))) (q (ReplayFast.packedGroup 6 0x78c48687f518fe3054518417d8e7e452202ec7f1113a28f402e85db0bd228545288a31113e1fdc5148d6b143901765288169148a222c52a805d143210544098a2080bb1fcc5208169148a1cdc02e872b063628b202ec88b14aa227c51487f314821fdc50e889d005e00ac28b805d121905a637f80f3101e0d1c52a416390ca218c4a486a8826f0d2c1fb8eb682331a9472f41058d2230f2079c0231499039e342867501521e6c51e40d98e72135a049c023174d023e13b826f028204dc27e8068811b023c44c8787011a1e9c3b38093109e149c06c8e3f0b7e192c2b98f7a81b31e1c3d387671132024c42785270fe202343508ad50ed22d3404887fd15e21fec5af905f0e2e00a40e782c1156e08746ef8da50a06151481a8f7b21d22a6a049c08d0f4e1e1c3b386a100961fc456a8769169a024444c87fd15e21fec5af83af11060f041e18a9b09fa13e429187eb0e2e0b7c21884370052128413c800d156e14f40738118812320dc85f408f8fe2023a046c7a70119023e48387870f79023644c87390f0e3bdc0d9406f8fe22df2035c06f00d60d7c39f87a720a2227c67182e7098a1fb2037c06b0fee1fcc39f87a7113e338c17386d322ea151c3f6406d8da6003a035c73f19c6014420a8df100d6127424f817d001a10543fa87f100a21cfc3d38f83041a404c269806d1b5e1a7c0b18ea1081a173c8a1867080db1fc480984d30b6a1e9c10a87f705021fd407e80a908d6396403685a7105201bc09a89e5118240aa037d175059e02ac06c806502d215cc0cb87e507a61dc433289cb13a225b445d907317ad01b63fa87f701fa1fc47ee818f015602b426084b080d71054028817d0e7e0d8c3d38711041a37c460e90d70bd2094c07385a7031e062405581210182090c4f2884b20bd01763fa80fd18be03cc620802715823cc2028c73f0f72222c576404f911620d2026c63f1d29006e00d8a7900d601b4027806f009a014418688151a2d006e0118a91020a023452e80231522006c1ad8a6106c6296418c829114da07ec1cf8091128a248c68782008037008c54887f500462a4418680d314fa0174540801b052229b40fd87f101fa2a541cf808f11162a6202ec01b00462274548401b852229b40118a9100d601b4027806f009a0144186808d14ba381c3f987f514e2230c53a80d314fa006c54085e100b9006e234806b00da013c037804d00a20c3468b871d03f60234049862b0b86006c6e7429180462a440468a5d052217848304291811a29740118a910e9a418444f87e10bca1fcc024800e83f7008c548810510da008c548808d14ba07ec5368333150221c454c800b14f226c4148433380462a440468a5d03f629b4830830d0f36448a186c30d00462a440468a5d082a204c532430d9532008c548808d14ba1cfc184c88b04650a9624b8732853744f48a942998ad6003214bc65909d50a1e44883fb1bae1ed4446413b827601a213fc30f163e0c5a13ec2130971095e35489c2811f023c04986790c5a3d84421422f813e00320f9c74719410236417808d020907a605c85cb19b502461cf9158811b01ac036804f00de013402880911a2e0894046808f03d229b43f980fd0fee1fd44618a7501a6078c38f8a7d0c6207cc538905314b20cc405c8c4d099e24342d7892120a212d41a68a6483e701ac036804f00de013402880911a2e1c7c0f18225095211a40148c151b9a012c52c899d0b860d8445c8a810b0602b481941e981fa07ec035806d009e01bc02680510122345c11282eb06560e7c8ac8945121e1fcc461871f1899071e3d7827c82ab44340f94091905e0244082c7f115290246048815514c2013c037805100da013403588d3011a023c0e381e914da095c143822f150209fc39b889f0fc21fd42e68a5914ea119c05c8637020a329441f427f94f229841178a810122013c037805100da013403588d3038e07a4536825704fd0a4640c8a64845f013c037805100da0134035809111a6071c14381e914da0894117428783d229b412b831d0662299452c888114f209fc25d8a8084ff08042d886371b0e3eca12bc22510da1cdc12b8319063a0cc441a8a6514b217dc8488a8110e22a6212bc73710da08bc5408871153208ce3d78aec845f1cdc046808f223a08443fa8a5914e229d405c85cb020a239c61d84991f7e29a46d78a7c83d30e7c19581e903f721fc4398a8c83d3421c8ac41c780de01b40358051009a1fcc517415580460552048c82f0fee02420aac7f7152102460fd81e902aa08943d381c70466024454287850dfa1ffc04a8ce320921d9c5de81cf0a4a17ec82f87e9156a25941728278812308cc0e38a610f4e07a454a8155044a3e0c82481fd039e0874117825714da0e7c048425783d22a540aa8f8303fa08bc486849914d20fac11b802315222b041a6889f193208e671a8a32812324444a38091011e0cac8ac841d10da21cc1e98865153108ce0e381fb14c20554112806f00da01ac028804d009e08e411988c284731e9c3c286fd0ffe338c5de85fb08722ad2119c299071a0554048808f1f0607f454d822f06f624444a382331532265c6338a6d10da0cac212423382aa07a454a838d1f0607f4117890d18be1e9c0118a91158229f4119886d10e221cc5408a6d1076431a119d02504031fd453a41c78f4e29840f48a9502aa) (q (ReplayFast.packedGroup 6 0x12c5a18acb0fe62ddc3d582770fea2ab40148b5480ef1e242b78115114200b456587f316ee2b9c0f188f50abe1fbc3d5874b0362364c222836110660a5c03b43efa18e1e241f783ed084e1eac2c442ff85fe111a2e0c8130151162647a856b0ade162400642ff80a22dd408a889d005a2b2c3f98b770fee2b9c1f885b116fe02a411c8b2f10e630843b882ff07fe0ff43d5800d0ad610bc10642ff913a38141c1838504de09d417f855f043e0c5c0c587ab18ea00322afc7370f4e1f9a11cc34d19320fac11c8236888f161c05443f18bb216c43f9850116f62dfc0288b75015200b45658b77022a41ac5f589cd07e2300459743f18fe62ddc2d88b7f005a2b2c0288b75022a41ac4cf8929015217441b1c02d15961fcc5bb81e30fea1cdc5aa911d155a0cc46ba4115805a2b2c3f98b770e561c7c5a1821116f1014608a8050863f21c431d4115815204542c341ad913e00b43f985cd0e6e1f845d641158aea1ac40168acb0fe62ddc2db85b116fe11ac3558aad0b8e03f435985ed16860d342e0402d903601bc08a8b790fea00b4235879b015210542c341158fea00b4235879b0c0500b601680518fea2d52016c5d90fe62ddc18f8aad005a1d445a184690bf22dd42e185b116fe0d8c17585cf01520144597874d22fa003c17381150afa1114223896d07e20e342af89cb108a1dc48a94051863e2ab401680510bd245f2028c5b116fe17e45ba887f0b9e02a43f98b77063e2ab40168751168611a42e18b650afa25b44e581ad0a0201445dc45cf863e2ab4016917d0bd2173a016c31f155a222c30a8b790c862d0c0168c308c8716c45bf889f165e222c05487f715ce31044e5896d0bf22dd43f98dcf16ed18564458603901e02a22fcc31f1afa2ab22dbcb6509cf2044054431f8bb20c7c2e585b70b8e2d0c5b28b750f3602a44098c0316010c7e17580fb0fe61fc45bf85ed063e0e341cb80270bf2272c273835f0c06223c1f884411c020e12301c35f16fe1fcc4d6883f09f61dc43a682e7113e3bdc21f83ef0f5517e63f88b7f0bda0d7c05c87f316ee25b47d48ef116ca37f45a1431f8fe22dfc2f680b905d61fcc5bb8603063e2c042fc89cb12da3ea47788b651686227c8d245f9882e1fcc2fc8b768c0702e477f45f9908621143b9859109ce26b22f6c0b9165e22d44e58c4101521e6c6ec8b748bb7283c69445d98fee2b9a2e8c80f16f1173e4088b648907009c241874310c516fe20088650aae45ac8728193031e33c20c0c86503021d9a2d8c81b00dd167604380830701166e441889a8aef3c2c4af8c230e721ec42ec456189ca003212ec25f04ba12d22acc53710ba217c2ac453b810e1ed44e445138f761dba1eec49f07b911f60d18e690d72144c29d85d1061a11f229fc30b015514de203868c8a5332d43e0903b0019145e2a487e889fb39545e944fb81ee20fa278cba71a822e4a0b0c0e902c2423a267c77b0ef20a42263cb8916de19f433a801716f90e761ce8fd2898b0d7414843f986aa0a4200dc01b07f112ee00d8a0c8973006c47c402b8056006c27844b5803600ac5df4461803600ac23044b1803600ac78a44a18056006c7e640038056000a24cc01b0c8911f6015801b0ac10166015801b00b111de015801b208910e6015801b1d35109600d8de8883b006c76c440d803600ac75143c38036190a1e0c02b00363c221dfc01b00563aca1bdc02b115d0d7601588a686b700ac00d8bc486af00ac00d88d486ab006c01588d0867b00ac00d88ca80eb00ac00d80748667006c458431d8036233202ac01b00a90c3600d88c68523006c46242818056006c68242799afa414c0894277835e22742fb8121106a1f3c0c986de84a73ff4129403b98fe317c129803b107d094e5ca8b6109f61bba11fc7b70e5108363f5809f05d1081656a8b93174e2e8482e8b9b1a9a44fa100c31314f60c3a0fdc7a91b6e1a8c43441b38fe22c320bec7fd1a3905a63b7854f0a5103ce1f6838680bb224c5ec805c81cf06e419e409b9dc21b7a02eccd3001900c66ef802f8f8208fa015c02b01e500b63a084970bce24ea015c02d0062017451a802b12ea00bc51e87f5146216c4073402f80ba07ec51a402b82d229140be8a2d0e7a017451a802b005a23940178a290136164c1ab85f30fea447450c8a1d03d628c450a912f017216dc080409b805e28a44b48169148a05f45168a3d0136005c3fb888f147228743fa8a311f6e28541b08a56813701740d98a34805f017451a802f10322882017c41702d229140be8a2d005e1054089402f947a03f43fa8a31121627144b4805d146a05a4522802f00561fcc52084150fe2286452885170c6e026c372820482fb1fd402e8a3502fa28f40fdc79b036505f651887f3148211a402e8a350b6600b401887f114a2026c4b4897501cf166c40880e702f906ce4088a5482fb25c452a405d8fee06cc514805d143205a452285cd145a1fcc520872b005e00ac50e817d0a2d01760d9805d142a05a452285cd145a1fcc520802b005a1fdc20a8a1d0fea0a0451885cb08d202e435a41b382d229142e6805d00921fcc0d987f700d906ce50c8169148a173451687f314821cac02e8a150fee287419881b282fb243463f87f5209e28c202ec169148a01742e68a2d0fe6290444085e90fee288450e817d14320c7439581b39ee2) (ReplayFast.packedGroup 6 0x3c04b877101ee227439b8aea820303f405c85751b5e009c1cb80bf022625b44918f590f0102fe07e87f3022615d4558843d159e02e405f896d12463efc0058daf1fc6009a05fc7f3159e03f4558833102262d1c01e8575087a003c3cd80a91396040445080bf157d04062ba800f0f3603f44e58d25126a1fcc4ff80a9166610b46208c01001618fc07b8daf0eaa009c7168399097502fe07e80b90fe615d41a682390672034c6d78027017e0b54473877101ee040471f80db15720c4211cc0fd0aea363c4218027071a36bc11c40eb801618c4089800f0f3602a46c78c41204a009c1c6823901d50846234872b0dd5044e3f9800f0be61e6c2ba889d0e9620d4108811306a20d1c6f8424b81a601ac12542118e9615c413c85931ff6084402386910d2a111c77742118e9615c41088ffb12aa154c6934447890a00342998cba868f003c2e6879b137217cc3a5889d106a46941a681128647008400e8582864321fc638431b929a18320e0cdd717b21aa438a41319116319a06ac0d50d51028e051800c801f04c4213800e8307219c7d589fa82e72f644f04131868e003a027c88b0b7e05d2007c57502e6009c6d7800b01fa013c00780a910e218dc4078131030635ac7db8b3512da227c4e58d91047104c6054881101fa1fcc027800f0c6e10540e086ab1d2e2b2423a89e7113e04c410ac72b1b9507060278415015220442ba8173004e36bc00580fd0fe6003c0e08e9715562b241988b8a83831cdc2ba8173004e03f43f9804f001e02a443886370a52085407883ff17be0c444b6882b069a272c22387a709f505ce07e87f3009e003c05486370aea05cc4e5896d1d9a20440c1873703822f7c10a8aaa8383013c007863701fa02a40b989cb12da3b342ba8183082a20443f986ab1d2e2b2423a89e7113e414c09889f71ac5060e054880f08a61aac55941318152204435583530e46295c5a0407781420544098404f8fe626e400780a900ee013c31b8183139625b44098afb1b9e2c120c1c89f0e6e21c419084fb0ee201ac3d38f830fca296c796821d039e1daa03bc00f009e02a431b8eb9205e373c4b689cb015218dc40987f700ed013e02789b880ef2b6c6ec8af8809f17346f8400f801e01dc2f2874b06362e1426e87f7001e01dc2ba874b0bca0c6c069804f17ee2abc79880fd030621b444f8b31073e0cb469e4183801e01dc0c185750e96179418d80d31e621fcc5c180fd106e469441a8acd069a2cc42da8322830717944458d9522d62782027c74b0bca0c6c5c2881716060d4c02786aa80ef2d9c0c1800f0e9613241848b8c801f15d40e0800f113e01dc054846701a61cdc3f084c888cf01dc05481c1001e119c3ef856288cf01dc26480a880ef119c0e087bf0f5201dc50944678fe6119c5b384e71706119c5b3857513ee2e1c5a2801700163cc44768d0d170a1c641844467801e07042f4889f20c21f840258b110e6e260a007c0fd03821fcc00743f19206223c1a68175218632642ab8dba801f01245578b45001e2fba0e0c575106e2cc43fb8ae907e22abc2338bf70a0216d42c68daf2356249c45c87f3038216022c6c575180a002a280c32d073e15d400b8f311dfd0fc62ba85010b1a222c50883f11709163644584270bd245f43d289828a0302a426488130d562c0a241c7f108bd11ee23d8ac488bf117c28084831756173442342118b2608422c3c1410709120e2c38ad70906117c20a89bc8b0f1fcc3fa822508be120c5d58847137a22043fb8cb88adb11dc148455f80aa259a280c45f1379120e22f8e5886d30b041b4445f884e0d1a223ccb50e2217c48ba82410b19109e44583f18e6e08ca1f7c91506b50d8e0b28a3285ff02cc05d84c4856f2fec12ac53710cd09264338bcb10c506b63a7856d09c1045624a825480df3a141e7838103120482028c7390f5e0364124402d856e002e03780510f362dd40168acb0fe62ddc3f88b7f0fee2b9c0058b2f10fe04542808c20822b00b456587f715ce002c59787f316ee1fc45bf805111161e6c5ba87a91336219408a80271bae263c20085491602092439b8bb0822b0cac43f81e304521fd470f400b80a2105c0058b65022a20642c841158fee2b9c0168acb022a2ab419887f316ee078c3f88b7f00a2222c037906b133e24a460b8027090602942df8bb680170144445800a822b0144445800b0fe62ddc8298b4300a21fd45aa84690f361fc4235802d15961fdc57381e300de2dd47e18b6480ef1cdc57b406f8fe600b40288acb16ee222c38c871f04662de2028c05116ea045403b802700a22dd4054802d15961fcc5bb881b00de22745bf81ad05fe2cbc58483910fee2b9c0f18c210656437c3b880f7059e109a17fc5d90fea2d540288b75005a2b2c3f98b770c062de41b18211124a2d0c5f5904e835b1fd43fb881b00de2dfc0548873165e01445ba85b70bc2180c5bc873703d606b203bc05116ea02a40168acb0fe62ddc2d88b7f07e21fdc57382ff00ee2cbc2c38873113a0454610877107de0ffc1fe87ab001a15ac8af820c87df16c45bf80a900ee2cbc43983f1005a2b2c3f98b7700a22dd43fb8ae7113a0454610877105fe161c1f784278abe17421f7c29f18960f4413bc16512f101de17f90c700a22dd445087f715ce0fc405483ef00ee10c413b883b0e6e174213bc02d08be))))) (q (q (q (ReplayFast.packedGroup 6 0xa0e22f8007002600ec0138ec9153d03ee3f880fa8087434402140fb8026117c00387f516ad004e3cd80a90026105404c40138f3602a424180070fea004c44e873701f62aa42fb883506a6026207dc483000e1fd43fb879b002603ec74c8737113a178441a83650e1614a201dc03b06a20da437a41cd839a0a0a131c3ef04c50da601d81b30b7a17021a8c03b0366109c2e0427383ba11d2098c27500be1d946fb40fd86d209cc1c34099902606ca01dc7f50075013e0e7835f1c1500fe704884115d20e7c598403b9b5e1fc422f8007009e2cac1f887f301fa0d445638f790fee3d4c098834d19320fac80b90c303fa086474c845f000e00b444085cd01e203bc5548b3f01320cc401e872b007e08d42358b5722a2243462f803b1c12351c2818d12809f04c43fb83510fe2117c0038f791ea636bc07e804f0e6e02a443984c51552132429480f11c6e134c4e5846b1b59131622f800711023a62098c7f10989013e2008131009d132622f80071d310d463f883510f5a131622f8007009e13063018b5a882b10540094487800e120a1f0c19d07c21082242c027164511ee0548ba888eb13bc27484c482230c347f940dd81d23b042d6849d01ba3adc18b840f022214fc0a089f488cf43fc66344538f1a14dc07486a50b55111e5f286a884fb0d2413e443d91122f946478a4680bb224c02e880d0d5101764498c4500b910b64a986a887db0d0418743cf9f3e43ac13a86a8874b0594008424b87ee222462c8193049505b62b885df02d90e662b8889100a101f6062807d06d90d8e3f386c90fd10d8629a835f86c60e2a1a3c34b15b10ce64518e2f0b3507ce17381f28653228c19488830cbe15bc3c986dd086e1faa194c8a302760ca445b87dd1c310ca62b788a31456166c3f189b68277228c035884f12d622da047c27504de023c00684f90e5a04ea192c3ed11650c8e3be830c833735640cd87c8838f22540e342f986c60e0a17ac89104550b0e5ff8bfd0a6d05f620087b513860f3c0c7817c8527005c01642798f820252132c7a70fd104260c986d880eb01d408441b38fea2bf400381b28143183430580a109de13a4258424b93f6333a11cc173205a21b45ec817307ee198a0b9cd1d0ff603fe424886d02e6070441280fe82fb0b6c807831682e7212468e886d02e6198c0be87870f52058a0becd1d10fa21240b9817d0cc62ce45918af1071e03fc4fe8ba116462ce458583d5002e2df45af84791712282c6dc86730d4e42fc1df90b312da373c5a640ff82e6212468e8b0b17fe03fc354861282e7212443681bf02e621f485f8849002e2d7c23c8d1d10da2e244378db918ce088429b8ad50a9201445a682150ffa2bc2110cdb90f5e319c19285530a6d07ae24b8c1a83a321044228329002e1f4a0b8cf6b13d60032090c83f108634ac149851d0975044e2ef84970e72355c4b080ef0b51004e009848282030afc2a0860081cb0d042b7856b15722b72035c37d130900e617390da80271fd43cd80a9000e276a007c39f1396248c853832d1332394c4e888bb0e3a1bac71b8ce108ba07940ee835d123200e41484007801e1e6c054800710e6004c6298013001e1e6c054800710e61fcc3fb8adf13ce2cca009c7f3001e044c00987f70da5004e03580130fee003c2fb87f3022615d43cd879d015101ae009800f0f361c8c007879b0152044c3f987f70e6e44740f58575157d004e00781130fee17843f9879b0152001c43688370aea004c0358737223a07ac55f406b86be1cfc41a40138fee1b4c3fb886d0aea1e6c05481010bee034c0258361206644740dc812101ca064c035801304c904064078ad0818f07dc063400b801a1a440b640078fee003c3cd80070bee227400581010e6e2dac41a4101801e002c3cd872281d71da46cb87ea81cb048c11386df0fb605c482040bf835e0394090406b913a17dc88e81b906c2048403580bf13e2064c22287e309e902fe1b081b9113a158452f406b8bee06e41b0812120662274042856b14be13d4370854f0aa6121c0b884570a7a40d2005c00f000e1e6c005901b00d5004e0dc80e905be2824222919b02de088416181d1002643fa035c00b001e001c30c85f70f36169c3488b9d1371002e00780070c322274089800b009617dc07e8575106e1cdc65a87c1223a20d44a8822d001a1c4418c80e309ae296c2d386cb0ee2046c05684c105aa009a01fc69113d1002e0078d7d000f03f43f981130aea003c003824b001618c401f8ab1087a02e42bf896d1396210c36989be807f001c01f80bf00d615d43f9824b0016003c2e485cb0c6203f408986d316520cb4570406b8aea1fcc125800b0c6203f4089800f00d6272c4b689231de2160c37486d3130e2ca2035c7f301ee01ac2ba824b001603f4089800f085a1e6c05486d318a502fe01f85750fe6001c125800b0c6203f4089800f0c8e160c4b689cb085a1b4c552403f800e03f4007879b015202e4409880f15421054559400781fa1fcc0898575001e1e6c05480bf0202002c3188007139622740758abe800f26644b68923064611ec0f1823901720cc42c1800705f20bd401f83a5094108e60f18ed1154d040605f80fd022608e44e5899902022a9c8278a9c820308e44e5892301fa15d46d78027072e044c0808f590b962b1211cc5751b5e009c06980fd0fe6) (q (ReplayFast.packedGroup 6 0x131c5d7803f201221ac4318ba70a6e3a241c88c330ad227144a6860b09c6156424a886e807f001c03a803f0ffe0dbc3d4902116722e240b9806f008621ba037c00715aa2e4c00b802d110a2e9c1c88c331396248c88b403f869e1d3c022806e8027001c578888510da1ea48108ba7142e005c03a8e89108627144a689cb1246013c4c6894316722e24505802d156e00fc009832d0346307c33983d71296337c23e860a80eb22440fd404f800e005c62f8001090a0a1c04c8e89108500fe0039021002e00b443590eb10c60f4c591889100250056003886e801f01d4007886d17e605d46eb817c801f001c03a8015002e00b4143800f0766200c235803f0f6e43ac339859d01d2008c5d3905d17122ce455b8b5f1b5626346bc403f8802005c069804f00f60d1417e8c951526062c35482470019003e0038075018a0054402806d001e00fc3da800d01e221ba01fc00700ea0054402806d001e031407d400f800e03dc06282870802005c01680871bae1edc1b0889321d60964138803f0b3a273407780e90b4626940118a0b17422e4c5cd8af116722adc3b0800f09c62d342388456818b0a1c20080170f5e43ac0c980d50b3a0e04069804f20c901d603a81a90046031201fc0f7007d06a620081a8818b001c200831700ea005482e8ba70436103c5da8125000e005c01682870f5e2e2474490eb1c1219cc5f14075800e10041888317002a005c03a8e0b04160e3417e828700da008c5c98e8915aa2bc40f1820480eb0314200831700ea087a062c007002a10041888317002e021c0418dd71af6119416482c121d60e0c1c5843505fa05941b68aff100a052c06281b3002e360c2ee869309463fac33684c30b2d06ce143859c82fb064c4e0825681f743ac354886e81a72ed407d82f880eb100400a8311068625fc18b820b01a60904800828700ea0b6c354817d0a2e0e02069cfbb1c52336203ac00712fe0a1c2008311069e0d0c18b8213063200541b7830321d61e643da800d02ee01b40118a17000e347400b802d10a22e9c5d08b9320ba2e6c59c8b891d122adc4208c090346273434c89a50566165403a40a9814a312c3f44015800e00547cf840101a60c5c16081cd1c1638a464a8125062201b43ff8801050e08f41099001069e25fc37e848d1a3a11640d981fd0046285a00ac40101a60c5c00a81cf05820dfc5da401588020e2c0b2838d01a60c5c03680170f1e08d412982b7047a1aa400a840f039602a484e86fd010a16b42d384bf09450ade00381c110da017403680d3046a05943c78287024a0e342008311062e005c04380831af60b2415d821b029643ac33982b705061d1425185a905f60d1419d42fb800e005c016836d1b063cc45f1884285071fa437e852b050615cc25e85a8856f0bec2ed42838a56132c2b94253850e100418b8253047a0b242ce90ea84a7001c14384010716049418b8017002a103c0e580a9010a063c2538175213a21b437e84590ffe2fa40fe423d843e1ebc753872f21d6154c16d90b4846b001c0b2878f050e04941c6840106220c5c232821320020d3c4bf823d0dfa347422c81b3146e1ffc0fec017005a3cc442189cb138a25b44a6857d1d2618320d9c6a90b4e43ac2d684bf0f6a32a2069c401002e034c1af838281a7001c0698401002e03ec04382c505820ae48758bf300f606cc1c2842b07f6167407788010b4603a457f836d0a1a1d1c22b84730df642920d9c0170802034c07d82c521d60ae40438f811466019428682870b3a168c22b84730df61bdc85240fb976a09ec0318a3281a7100400b80fb04e2034a07dc57b0151034e14380d321d603ec07889a881f7001c06990eb0f5e21ba069c00703261aa44dd89c31ab221ba054c383074a0e2a047c769011e1d9a04cc00707f6265c68e408984ea0ff45d9406d800e024a01dc72902321edc0064027800e282c5918ba1025e04ac23a4013800e2e2459c8ab715e22e9c19684cc800f1fdc3fa80fb00261fc444f873708be001c013823301121f8474c40278fe61fd43f8845f000e004c07d8737223a2aa4069806d158e00f457183310076009c000890d09522d647a9867f0e5608d449281fd17d63e0c1298b5c80db034c254801301f61cdc88e80490fe601b2044c7f50fe2117c00380fb0026227c57180a901321fcc5ac8737106a454401d8027072e034c2548049155201b42fe80891ea62b1c198894a8133004c1a680988307111c21e40fb890e1fd478b801300ba121c3fa84c081a71fd40698487167d034e00980d30f36223c07d81b3069a01861fb818310ce018418782c90d5103ee06987f50026017424180071c39034e3fa87f108be001c74c80a901a6173473240d38bca004c1a6905080c3218c88586a88027018439b8309002623ec05480610fe2117c00387f70076009c40981b30fea2b8c5958e9900020f6c440894306cd01863fa87f108be001c3fb80130076009c40d8ae301a611ac8ad8b5b165631c44e58923101e11ec445835105062aa419680fb0fe6018432940fb8fe2117c0038b2b01f6004c3fb8ae322b6034c235803b004e31c44e5892310362d6c407847b06a22aa40d1828311163cdc2d78d890ce60ada1a8c7f108be001c1a885e91e2d0d4644587f108be001c01d80270fe645f48888b588507117c1418007235109763af825d0eb9) (ReplayFast.packedGroup 6 0x22459180b10026024c01f804e811302043d490eb01121aa2058c007008602040548b2302c6278c00981611d85010e003801700de03145d38e89008a2e4c5c480810152034c016804316460c844e5896d01622d346e781748163001c5d38e89082e34744018093800e12a45c48b230642273c4c889cb12da27145cd8a0b082e2d7c4fe86f9091a2adc58a804d0afa3efc0d18d7908c602dc05881330d7e19dc4b1811106aa0d7412d81db0406233a021c0070f52010c33990eb015227f2021c0070f52010c0e0801700de03145d38e890152034c20b8d1d018e005c01686a9024209d483a838d0ed6049442184e30e36183a040c7a901020324738800700de416c00380c90f52011403780c501a602a4435867302c6024c07c878d10ca008c5d38b230642273c4c8817c81f3001c5518007082e3474036883d1396248c0118b93140e2c8a049c007002e00b403780c5030218b404940c98102010c4a4408181521ea4354886b0102032429b81628193001c054804301a6105c02287a9092615342a387530ed61fa414a853a8103001c3d486a901520204063d0eb13f902063d486a910d6034c20b80810f5221ac062806f01a6005c01685ad07a603a4011800715aa2adc19b81688103020420540a980861ea400b80f9105a017c0548bf50d52435c09890eb1476304a054c00700861ea407c882d011e017c06484e3018a01bc06984171a3a005c05480c71eea1cec609821d192a0e340118ba71d12026438d88428153001c02180f900be1ea441680c901a6105c062806f002e2a1c66187391cde17542488403048a417c2c3886b10962bfc29180a9137606241218241100606b42ff80c31c19031e063870e81f3010c06484e30f521da4062806f01a6005c07c8a9b0582073c033905f19c61cec10e80fb0046001c20b8d1d002e2e9c5918e8901321c6c63840fb8d52427c43540f9800e031403780d3082e347402280171986056c0118b89174e2e4c5918e89169a2b5463889cb12da248c6e78e8d222a2d7a021c0d3082e01bc00b878b01f603e402187d70eca3e0c54d8c0c81f3001c437800701f2008c5cd89fd000e03ec591804517261e2c3c4877101a6105c03787a9034e00fc578804f1a221be456a41a9892614dc18b41a781d2278c00b878d00f2217c54d876f20be16b207cc007018a024c0038017005a011403780c501a61dc407d818101f2058c4f188c1029e105c68e81430c5a272c4e789d112da264445d802314162e4c5918b9b156e004c1c881a30846200c2468b5f0d721afc7e48b15009a19dc099811112c60b441aa4181800e416a07cc0fb01f2001c1e980c50ee2058c4f18093000e1ea44358673018a01bc06984171a3a005c016862d1b562634011817d800e031403780d3082e347455b80131af205d64018b5e82d3001c5c48ba71646133455b4163800e27f20a1cd691c122c6a07dc02301f504c60988cb5001903ee00380c5174e005c01680450ee201bc06984171a3a2e2470489c5129a272c4918e8917261e2407d866310de050c405838d1caa2b5450f8af081f7001c46087a9002e2fd40e080fb0fae27f465a81312169050e0038017005a131c331824d0c190486354885f1c2903ee87583cf04ee1aa2069c0070f52008c59c902100ba198a062c787110a01bc3d4900902c6060203ac03d1ed901be003806e80e7001c1938b0b02862ce2022c007008a01be44887a9182201d433140458046001c3d4806f00ba05cc59c80450f0a01cc0b1407b873e1a6480e8d8880e7001c4428ba7156e1b8c00b802d0ffe12345af8209217501be0038045156e2e243d487850ece138c37180170ffe11e45af87f9217602647488ecc808b001c50587a90f0a1d9c271806f0dc6005c3aa80730e8a1ffc23c8b5f008a2ebc03d80c5034e2e9c04c886d1126260447e8b3912da273c090857c80f7001c3d4878500de1d9c039804516de1ffc5af8b8909c6005c016855b0ff202643de894f02e626347ed40458e8a005c02e85e7008a148c2a2905f048a1d2437e8801141d01162f387e905720a54174804509be1384249824480e7001c5c487a90f0a1d9c5a6807b00e6170c2b2407b800e2dbc03d88ac818b01bc3c287a9110a023420c4099800e005c01684c7174e3a24305407b9d4e1cbc0634073800e1ea43c28b8900de005c027805d02c605cc4428ba71d1201cc35482c1012a27f2039c7a90f0a1d9c435807322c61214202882d001a140c2a690ff0b5901ce00387a910d601741b79009174e2ce41c88b0b07a62d3442189cb138a25b4498837304b201bc5c98dcf16be177440185a715e23ed440b8073173631bc56a406f8f0a2f82027c00700ba2ce40b987a9002e2d345c480e913c622145d38e89009e21ac8758ec30a6e2c8c5af83911086272c4b6857d00321e1482a8766809f001c4f18885174e0c0c02e8b390f52214450586730d52217c0b082ab0f1a2b545788a1710863624195804f139606840ce8943131a248c75d86b70aba0d5419e8291127a0e4c1f482d2807f001c3d49021167201d45c485af007e16e45a689e301d2170c2d48b5f1d861aa406a885f02c22e6c54b878d15aa3af457887710f0a34445c9403f8b5e1ea400b803f01d216a4249848f0a6e21ac18b86a9058205a201fc0070b5e005c01687a920422ce403a8b8902e6))) (q (ReplayFast.packedGroup 6 0x1bfc090848d008a3b344b4897313a6301c498892910b21d8c2498cff10da138c093818905ce0742118c12101f618ac24680451f6e25a44b9896d13a624a41df8859092633fc1c6886d024e213c39d82af05ce0a6a103c777024203ec1f283e7037a18ac2468045040e3edc25a8b48840f18ac24389811e9106f61ed80f907a615d409081bd024e3c9402286b301521ce429483f101e2096a0ebc31906623adc022402188f600841ed80f906e20f4c130825f0416080c03f8f2507b603e418186ff0aea1ddc09080fb008a091c05c897d124a249c2478911117210742c081bd120a246c3728127040e0b5c1988230804309843ac820b0eee1dd40908771040600841c6838f01f2226403f884f0c52123c246804519fe35d4093831905ce075a010c20306060dbc07d82ff024a07ec49a89991246124c20b807f1e260bc44be82f706660114059892f1dfa008419f80a90e561bba17fc20308f60c54249807f05e225f417b8319008a02b417f80e908920c4c10c80aa892715d409080ff01f23d54746804515de049a18ac121123e274c42c886d02e6123c314862b109e220c016840b0a9e148c1f887c1062a0032247c92711723b34022848d95de3bf40938215015101fe0e981e300fe049a243c0bb12da248c2c186e91e25120e44c8a4a88fb0cc402241bd86920b9c44c83d3186e111403290a9062203c40de41d186920de41b98125071a00b40e881d688f318e42e24473835a0812238c80f00850fe6408809283431b8c0f58244833b06840ce83f88413013c104817d1282049a235c3db08d6275c42c87590eae0dcc49b860a88d724cc4a7828106e508e640980c6835b1b8c12281ad03d71fec03741ad8dc6091444281210aea06b404485c3037e2f64054823910ca29bc4e381eb02c508e60df87af02c506b6371824504721ebc0d68093037e058a11cc885047219cc4314239910a04843b8886510c629bc11c8471002a11ac1614471852618ac44281bf17b21aa40b189c7013e07ac2ad80a90b161ada0d6c7af035911ae09082930c5622146dc8a830f5e16740ca800d06c2152405487e507021cec093442d826e1b541a0889306a610b2161c4630ffa0b0a06ac5370f860354308446589363a9a051c0d51f2a21ac82180a28587118c009880101ee01b20dfc885058606fc35444638046013a230c7b50da909e64e3827888bf1ce45124447843228921eec73b04260f72163c079058e1e3221ec5111879023e416808e8443221411044358d221462215c6070d5d10a6303866e8023181c008414b8c0e052a213c6070ccd108e303850e8833181c284402d8c4a00b220ac61d0059102e310802c880b3a8401640d781ae00b209ec13d0059100e327802c8803195c0164139827200b209fc13f005905160a2802c87f7195401643f18d3e00b21f7c68f00590fa6345802c87c31a2401643cf8c9a00b21e6c64b00590ece324802c874b141401643a18d3600b21cfc4f700590e4e283802c814313fc016407b90fe01ea00ec01d01410e063958dcc86ff288c230437789b212921b6c0870be100c639c803086d71dcc894436990f20f82124c89304910bfe00e82fe803f007c2584021804212821b3c3f314cd0d1e55c8346822b1ce408a43658682419a1b0c7b1149d0d7e3d88a8686a7224c34b43518c56373a1a6c73507990cf60898de486771ebc04a432f910a29fa193d0af00850c8622885fa8613061c21442fd8046049a17dc7c112810be630f802c85b7189c01642d195e602c41978b3a858316b42a38cd709450746074834f0625001e00381d08473001c11c40ff800e03fa0b9c00702e50406003810080fb001c03e42b7800e146a155c007098d09de00384f082c3001c0b0407f800e01fa12dc00710ed006e003801a84af001c3e64253800e2fa2126c00711fd033e00380ce848f001c24640e1800e038200cc007003107b600381ec848b001c82e4243800e42da120c007205908f60038a16846b001c4244223800e391210ec0071365082e00389b48413001c5214205800e241a101c00713f107f600388de83f7001c63e41db800e0dda0e5c007184d06ce0038662835b001c45e41a7800e20720c4c00714c50606003885a82fb001c7b44175800e31da0adc007146d04c6003836c824f001c56a4121800e2e2207dc007141503e60038b3881a7001c5d040c9800e0daa063c0071615031600388a4816f001c40240b1800e2e9a054c0071699024e0038b6e8113001c5d74081800e1812037c00716bd013e0038af0808b001c55b4043800e2e6a01fc0071725005e0038907151226d2002c00700262e245af8017000a170c5a6900d120d0016003801717122e9c5af8013082e229446f803f000e004c23d8679005a19cc31b8907136a215c3d3900d169a010c4b4896d1262272c1118dd9107e12145788771024e168404790b70009010e0038013120e1e9c6b18b9303f21cbc1d08a00807f001c5af8637082e004c48387a7201a2d3401f88431396273c4b689911ac61adc5c9855b0f0a10640fc403f800e004c4da890710162b548068b4d0f4e18dc20b839f0722121485d84690e56358c4b78c3b17d6263437586b70ee2156c02f80ea802f001c4fc8013800e02a44378023000e020405480c500de034c20b8d1d008a005c0168ba717263a24021816313c6) (q (ReplayFast.packedGroup 6 0xb243f5421fa18e15bc1f588a321860c5c21984eb0b3e1b7207ad0c70ade024c07a8d2d102a010a07ac801009e01140938331218e15bc6ae800f11460b1436e8199036210cc21b821f01ea3262162d0c707d6228c0e7843119322e940c9827b8e5e2c920e7c56f19421fac5ee872f0f8d052e863856f07560fac45182c104f6052c0e78201062e10cc07a81930db90b0616f82c50fd5052e1d5827b0a22073c36e84332185004601082830ee23574122880107d6228c02282370706004417282df04f6382c07f83170876062c539800d0a2230ba008c04f07d6228c22181b7036200441f588a3087e0d2418c8443036206dc0cc821f05ee23d42b7806904ce0e1c166814b06161b2c3f3872f00862054160809285ef021c6a882c5062e0e1c0a58f80843f049c6ae80b107d6228c2c4800d0f62152c2ab8e410086087c36b8745062e16bc05480db102a00f404981030bae239c0378c3b21350b5e2b583e90db905060a08196857b1cbc371806f0b06116437e90bb03a60bda15dc5af1e0a033a159c4551e9d0a96105805d03650a0e0108283048a082c44881630f5e1cbc57642838042058c105808b811606ca131c68706a9092639782bc8477058476141a9824203e40b98d7880ef18246b380768343182c4c586b8804300840d0847b04c6034c149803f02421dc440087ff217e42ec03787790c5a0a0c0d481d3049203e40b9823d1ad6252c022801502c60c640be80e906220c4c09385370812101c11d81610f6a112c16087e885070a4c090862d0e8e1d1409380a9003e092602e8014803f04842e180f902e608f40be8dd91dfe252c4e580bb016625b4795801e83530a4c3ff806f024218b437e845903521edc00a805d0d5203e46ec8d6b139601140b1896d005615f20d4c7ff0352224c12490310fca152412041a98dfa1164149806f024218b407c8dd91ad6272c022801502c625b4074857d0b5e170c01585a901521aa42a981a905760a0a131c1a108f60a4c010803f02421dc440087ff217e42ec03782630c5a1cbc3d7823310da224c07c823d041237644a589cb03a625b42c240a381aa028a0d0c021034242ea131c06f0242091c2e18089054a02a20d0c021007e21440d0848504c61cbc14d8cb5041614a412180f10106103c10741d785b6102c293841282af0034297904902ad06b66748ceb07e214a20d0c021007e21441598021007e06b4037812101a603ec18a81d70c6e147c0d041d7804200fc131872f05ae06b40eb802104c6034c4288203007e082c18a812700de048407d8529037a03c41f885a70b5a096c2f384891bbe02a407c817d07b60e3c77f80bb01660ccc02a8dd9129622a44e7801f0eb6116c46b43338ef242fa18ac77b2179075e1318021007e1cbc07d80d3024219e418a80f910a20b5c0d6820b0406049c010826300de42fc3ea8f2503ae06f418dd02300890c561c7846a85af008401f826310a20c3c16b420f841e2ed424e818b031e16b2187c7350406082c1a682130a5203c463442d784c600840d6885105ae00fc400804f00de21443d8820b05ff05cc07c885102420bfc2428243006e080a17fc3db1eaa20440228aef01250b5e4a0820a85671fe40fe429b90a2080a131c8510409094e159826283f72054049414d8416080c1a58d831d8605ec0a641ad80421ffc01f41a18c7201520abc0d70715015602a878282930c6c4b440ff87d60e0c8618157087e382c5e4402b8b5e3b040444021835a08143718245004206842ba80d3035a04840a482030056091c2e180a91dfa082a015c203024218ac23d8679090a15d43bb80fb03f625a461d89d3129a2634305860d04161d5c276812513aa03fc07c885907be00aa0fdc62b06a215fc054820b1dfa011405c8206829306b410186e3048a1ff437181a1037a09140108485035a1dc402781fb01f2082c00b804501ba05e409488e7187624840a440dd98de0ff410d8131061d005e10580dd01d205e41fe80168463123410541fb809e06f444c83af1aba18a411880a903f60e0409342319e160d843e08325042b05141c2414981720cb40a48d7483f722641d784831782213c3d8852c837b15d409082470b8606ec05441298aea0484022825b01b63ad2010c6e30342034c0d6847b048a1ddc3ba8121004219cc15586790d061a043fe804f040a06f4094899912da248c16b820a8253013c06980fb126a268c0948373042a0e542b64129809e0dbc2ba812101a603ec12f826106b61074186814f01760e540fd81250252102c16d801b07f61124034850b1fd2151424f837d04a6082477f41bd87c606f4063421586f21d8c09284e305b5008606986e3048a06b40d084730042081e3fe804e83a3043c623873b0426104407882cb0a5e0344077417987e20e8400641118c56186c6bc4021841611ec01081d104061e643bb877502421dc4103811109262264241812703c605e44ca8ed11e1602a20bcc93106e633fc1c68045109e18a424641118f461e843cc80fb123e249c498899106e60de4429838d071e0e5407c830d1132120c1ad884f024e05e431486bb042a04420e8c021041611ec3b88203040e08c423d81d10c520a6c4ca8969123e0b5e24982d700fe2bbc77e81271da202a216bc6e30aea011412380b90b0233fc0f682af024d0a6e4e9893110b20dcc43685d283a3) (ReplayFast.packedGroup 6 0x49c0c481d50e76093c128834f009101de0be8d7301520cf410140558ee201ac0108897006e213c03b8283065e11ec1c6883701f2021c2b8856f015201a41db83c7029e05940b5816f090a013c1ed809f00aa049c0be811a80ab013c02a8df30596250202ac0a90aea03ec18c8054813f013c197847b01f20f6c2b78069029e15c40548575106e03ec04f811706260c640a58055869e011406780b91a1e3bfc48f89270a3e24c445c83730b020a24234805482970c6402780a9024e046e6b990be822f013c37f818904260c1c08e810b8ff20114014803e813f0c5c188821b042604c4006804b02361b1c0cb40878ee201ac01088970506021c3f587ef0f821c2445586dd032a29aa043c771004200dc44b806b109e01dc141808705ba003404f8195032620c204fc6dd030a061c41840878ee2008401b889700d6213c03b8283065e034c09391af05d21cbc39c87d10106027c10d803f01521dd43bb808702160a2c7a1410b906e1ac407d80930b6610ac3fe804f070230b40ae8498810f1b7436b8dd3022e042a03bc0870ad61ec43f587e5053e1cec174406b806e0a0c010877100d615ac03b81ab112e196c1e689850cbe19840a587b1031e0d843f5803f01520b8c14f829d024e080c03780870a2238ac24f842301a204142d680451cfe0c2c0148301009d06ae010806b0ad600dc1418771048a052c0c7c087010a1ec439783b91d4e03b43f4849b05d20a7437e87ff19d9052e1028077804201ac2b58087006e0a0c3b8829311220cbc3da824510d21f943a3820d0ffe018a035c02100d61b04361877100ee1a4c28886950296261416c81cf0fd5052e141814b048901de035828300420054101832f13821ebc122821b012901ae035802100ee11ec141853721da1ebc00a406380ce018c214407787f201ae035828300421dc403b8245065e08140aac06f130a225c01f8629022602a400c8c3d02aa0114067800d0f8215f416c896f0fd61f9c4ad855b0e321cec76e812682ab03c408980a900de18a461e870b0b5a0aec02286cd091215f44b7895b0202049c1718cc082031cac7a340f5893a115a03bc7f90506008403b800d027603d4102407780420a0c03b82051122095203bc28301e205dc041806b00421dc401b810102be02c431480f901a603ec0aa814f0356059c267819711de0f4c12180d5090a11ec0c0839118e211dc4e589cd138a25b449189a513a624c415e885906ea01dc13141558e5e04040af80b10dc618a407c84290a621bf440090bb03a607341358c3d014614d4022818117761212080c06700c610a40aa80f10e1616b436786cd0bbe0404397849d0fde33b414e86fc82ab0a4c0a5c13b040901ae035802082771cbc29440f58a6e08fa035c65b0ffe091201bc03700de1fec1228147006f052c01088a305061dc42ba803700d6213c05880f50dba1b6c072856f0ad616bc0278ab90886110417282df06320d2c034800d008a004412b848501e2408c09c819681eb00dc3b88021114601ac427824502960a0c0d881b90022121413d80f507ee081207ac6e3217606e402281b71146213c05885750002239c09d86d70b5e03d4093833120460406149820481eb03d4080413b837201140db8199114615c42b780a900d207a41728599024d01ae01b814b00420a0c0aa832f00d606c436881cf027501ae0108155130a0b94141832f006e228c2218ab900d608120aac0370aea052c01088a305061dc4122821f00d61cbc1248b25157206c415484410682080c0d8872f1146044c0788ceb081e33b40aa86fc82bf0ecc1e78068806f15d40108283031e07cc01b821481eb30f41a48747057e03d402482e100d100de0108a03048a052c1418771022601ac55c80370e5e33ac67686fd0a5220041518ba302bd07ce141818f0aea052c01088a30ee207cc0fd821f022614a41fa81b101e200dc36e8c5d081e33ac2b781551f09087e0108283042b0d4c10241fb83e61b8c0c7838d0296008445182830e5e1d1c3a28127009602a46b8804521763d6449388eb03d2066436e87cf0daa08120f9c283029600843b88245065e0ce40d881b906120ca40e7c7c10409063e0a5818f05061184101406b804215ac45187710f6201ac3f2872f0489063e1418ab90296080c2b38014829700841418771029609141978203114614441f982df031e1b14427418f865e220c2b78d2d0409052e3fc802111460a0c0a5872f0086063c04183f3039e00ec0fd41cf9212052a0c7c0210a2207ea0a5c2830ee2008445181cf0162052c0c7800d05be1f9c3db8204839f15ac2ab87e4831f010c34a81fa82972c9425b8b1d01060fbc0c7819318ba103c02787ff1f56052c5da8ddf00de0c6418d848482971ffc6ef81da828f1ffc03740118042228c141877107d635741228011028e085411b8383027e052c03482e504ce162400685570aa210520a5c3eb028e0e0c10a88a30ade0b0400683e9073e10520a3cd5d001e0fac45190c70ade052c1c58145028e29cc1f0821f082a0b141cf800c828f15bc4518311062e10c421982c5039e1b7207ac8a303e500463b88d5d0506091401080111aba003c45180f518aa1d1c1738367028d03d6863856f1aba200402780b111460114093833101ea087c16285110dba1b5c0cc85af0bbe175c054806f007a02e426842c585be)))) (q (q (ReplayFast.packedGroup 6 0x12141c7820501ea080c80680a8822305f4093880b040903d64058d73024d02563c380d7012a0fec0c7409592f20edc1c2838907fe09bc0068069074a100404a40178ff2005a06ec6350a29005e020802302421fec03780170c5611ec33c803f01f208d423882030ffa013c769823100890086090806f0c5603e40d18111035213540d080ad131a116400c84e3129e03d439c84970c1a355c092841a802f08143fd802300de010400b81bd0111005e011803f00821fec010806f08f603e410e82030ffa013c08f88e71286037477e8aef002e02a40938d0109090376027812101f201140948ccb02f20374242411f807e01bc63f8c3b124201dc02280b919fe160409382af003101de0dd8aef015208440934041804611ec02082050ff203e4107848507b60852020c20503e6008c23d80d3023e1fec037820b060620dc0208485036a044c06787fd15de013c0938077217d06d62d7806f112e024c0ed85b3015215c439c86e1035e06d43e088b70fc9010601b806f112e20dc3fe90bf009e010404985b3015215c439c835f09ae080400641f3840a008c11984850ff601bc1058837040e080c85f8113015203e41c7830300ee11a40938aef03e5081e011820680ef03e41c780768467081401187fd009e20dc85f80370ff601bc105820300831bfc08980a9020a01140148ae5024e062438c8041200a090a10fc633226d010639d8213008214a210ac03f0ffa013c3c387fb00de03e444b87a7041e1da4242825914020e3c1b987190e721cec49a81ed110e049a107c7a70f0e225c02f842f130a213c1db856f1076083639d80ea8403225c2d781db035e30fc370884d1c6107ee0a283ef081507ce02280b9065a3eb20cdc3fd04861eec24f819b132507c61f7800c83d3008c0b941d5837e0052096c12d2281073e68080a8839b0dfc1ad419d910a36e43d7819d0e763244354879703570b748ba419d910a319c6dc865113bd05560ce86bf0d7a18bc1868154832b12cc25786ea831f028401680d781ae05143d5418b8366175c349818a831b255c289418b8b4e3dcc2d24185837217bc14b416f843208020aac67b06b5053e4af846d0f8a1e5a08fc755006e18a432d806f101e010c0a78485043a1fe401f81550e761ce4093804b015200640b582110126267445c85830afa02b42d780cf1ae203a407c811f1a020d1402741558eaa1fe410e814f090a203c02183cd0cb601bc4c287950c52225c01b80fb030a1b042b8856b02de02a400c812702aa0b8c04987e70d0a16cc3cc843912d215f20c2c7f9043a203c02189850f2a196c44b87ef0fca1ec414d82d90a2205520b7c9850f2a196c31486c10ae215ac0b581550125053e40788510eaa082c3fe804f130a1e5444b87f90cbe0edc021865b0c5205bc0c2812703120b8c39d814f0fde090c360815504fe0e120c2c0a9007e01bc0b583810126033c082c10504861c920b7c7390ae20d843f782950a6905ae01b80a9007e01bc00c89ed0421035e09f816513de035a0b2c3930ecd05262f1814882bb017c4168767074a0e4c0508325001a431c2c341078f76041a0a7c73b1c81052e3b3842f014201a20a4c511051d045e69c8ff082130a9415b4107874a1d9a04fc3a507d2105204ac13f005901ae319812b029215f202ad01714a60c4201bc283004200dc04a809f00aa2244035409f8d26081204ac037002901ae43389771409019e01b828300420914197820480ab081401bc03700aa091404a811703e2049c3978801009e05f414e80670ee20084141809f0106073404281d3020e02c4035814b056604243ff8535082a01bc2428631045221b411981808213020c39780b101f22704084836282971dc40108283006e0154122872f012a027c75387af01f202c40838083039a042208bc0950ee20084141803700aa0914397809f0106073408380b101f2045c3d7810983021ebc23d8799010a1cbc37187ff217614d4037848507b600044eb8859040619cc08980f1187a16b415d80450e1a12741969023062e06340eb409f8f82250481d800d0ad627743f4409580aa0914397803705061dc437e87ff012a04ec0a58067013d025602a82450ee21ffc0588037100208f4027872f0dfa0a0c07c8021029e0ed404a8ea7041211ec0c08219064204243f48485059e0f6c0008943083d053e3b88055048a1cbc37e80851b461ffc400804f020e02c4141806b006e03e401087990f5e06040a7870d02ba12141ff838503160c5a0aec47b00de0f6c00089d710b2080c339811301e230f415d84150626011418c9022829f01543d782450e5e020c14180210e26355c10180f10f910426041828307fe0572083c055048a1cbc0358037050600843b887ff020e200437e83c915fe003c23d814b01060ffc0a781091aae057610783f882131144190870d08fe0c5c25f8108829f1cbc4a08ea718960c843f4414b8e5e1f04753903b151e3df2083c055048a0a0c15181070f82045e4a0809510022e8a083c283006e0154122811701260a8c04181cd020e0bac161811b902211ea083c085020d045e151872f196a04ec04181cd1002041e1e483d104862f5204fc72f0f822504753903b151e2c1c24d8106810f00343e08f4280ab07ac03587710042225c427838d05060cbc37f80370606015415183c5053e1fe4027803f00ee) (q (ReplayFast.packedGroup 6 0xdec02984e911e205fa013c99109de235c3ae8543095a12ac2908154800702744918037024202c407d8575090a0f547a68305073a05a4013800308ce122446c409981a600dc14980b10086058c2ca8701001e08ec3af8c0b090a011412f84ef025a429c00d407f81a6048405882930c5a03ec15581b3013218340078485182e04ac09781e504e5002601181210162018c149862d009e00fc046800901f208f46ec894b138a07940ee894d002601fc15581b301321834007802680ff02c409082930c5a37644e58999006e1bac4e888bb129607740f28481024e03ec03f814f0152338422e80af8f5e122c39d8c1d013a0d7448c8623052101fe069803701620484149862d1bb227344d289cb1246266424081270086058c2ca823b001e01140b48485214e38841eb83d90399002601181210162018c149862d009e00fc009803701a613ec33589cb138a26644a68d210dda049c0ee805d055600540d980990c1a0024013406380c6031401180b1047a03e40e0847b0242013c01f80fb011a01fc1058203040a02bc01b80d3179e41344e589cd13a2266449189a51176287c1788369024e1b9c0f281dd15de01146988e4f1f1a02d424281bb08ea15dc0cb40af8dfe1c647c18179031208e203fc20300c6031401180b1047a03e40e0847b0242013c01f820500fe250c10580e1044a202c577803701a601145e7904d0cd6068c05789cb016a0ac44cc837f1235038607c803f0162049c0758c2080ff00fc0588c5f0002075424280d301f202c4806807f0ee23084093880b047101fe3d3805f0ece06ac796820c80c7080c011803f011a018c03f8179024d01fe011819d0086054c105407582a608e2031c1c1004611ec090804f007e02c407d808d033a010c031803701a619ac070820b00fe3ff42c7899f17d60e9c48989cd063e0c7448e85770152105c01181532132049c03a804481c30704011804f007e02c4242839701cd018e011808d007e067402181c10242013c05880e1031e018c70489cb133201fc3764063824202c431687a7201a00fc3b88063105a017c047812703c603f41c6894a81fb08dc07e87171326034486b83250b0d0386011803f033a010c80681c1009e02c4242839701c2039e03f858e81c3008c058804f090a000448680a9011a00fc0ce8043082e0704090877f00c6049c0f1814d008a0384073406385ce1cec0da4017802e018a0f5c017084d079e00b82d0800b005c0024169802e05a204cc0170131003e00b800e83ab005c13b406d802e01b20e0c01703f9069e00b81a68303005c0c041a1802e3eea062c017018902c600b80b0833b203c23d418f831e035c19283a10339038600b80b1009e12141cb80fb034206fc42080e10b1e272c05781e513320dfa0dfc77f064506861cb863d016a34f20c7c18f01ae431c1c2418f88061e240c7419d874a0b6a0b9c5d7118219740db83ad034240fa01cc8a30072061486340e7807a05ca04dc5eb0e7215c4073819d20f20a9c15087ed0f8206c404d41ab8fca3cb43b341978e76084c0cb87c107ba06ac0064197828a03c41f883ff1156065a075c77101ee1e9c3b48767037e1ce479690f701d506fe3b481e70fce0ae417441bb98161bc43b087a103ba094a0dac77101ee09943d3884b1d4a1c3a0d4c8a3037225ec0a441a191462af4288419d91461ce407385711e3a41e208ac5710e722ad2073c7390bd6039c69b80470f8204546fc82df001906362028196830709f4024821305f60fd40f7413f993a2112085c10b008904a61438484821708ac00a40f58c7e16ea05dc3a70c8202ec69e40d9845e00ea06bc13f1182035a05bc8910f5e004c39c85f50ae203643f687e513820a8445f86d681230f842d3408d802e02da019c3e11ecd00a645182e70692047c17d40178ffa02440198017004600a40a687f900de023401f409181220812046c017054a00a41a5802302160484027803304061234074862b1e4a377c0944033802e29dc1524029906e008c02290bf004607ac011804f01ea049c0f183310216048400b808d054a00cc01482930152081409282028217008c0278017054a03d4093832f040a080c3fd811300de012c0548d7102150436086844282f31c7c39580430aee02a20b9c91b1ed904a61898ab9074236c2092c35f0e72125c1cd81ad1aae0fc420281d681eb005c09281b3040600540e380f4824b005c17382a5024a081439d82af0221049602e8016823f06c41fa844482230d24577804919ed03d600b83491b3e060c109824a812b2ae402a405b80b6022e55c8ad880b7016c3b6818d127d02261c982da80a3149420c40178ff2005c3fd808b004601bc0908051048e02242e180a9037e06ec0b14051802e0144048c1d502c5014600b87fd08c60144084817d04420bf2028c0170526022c01181210ff601bc3158173007e22140098a830f5e36e45378673012a263435b855b0122028c1108093024e01440b54091802e008c442808b0ff636e4037803f01f21ff423181b301221aa4242819d01b20e3c0938d7301510256149812118760d4485980a88117005c19781630116005a048c8850381010658c86ec802f1fec0208235002e1ff401180f900de0244027847b024219e43158ed3008a08141188202802f1fe400b87fb004603e4037803f04161ff40278111012a) (ReplayFast.packedGroup 6 0xbf40278331008a0534046400380020424102846300062244008802301f20cb408540118006081400083530211000e0008109040a004c00784630526000c01181e7064e05f407c823d03d203ec09080d3006e1214093832d186618b402289cb139a27144b689a5126216540968011015220540498161047600ac0378f0f1192087c2be82ed04ba116c382879f003609840e440118df20052001c2050002042418c889300c1000600180110526004c231802301a600dc00086ff0f5e1cbc19d8ea7003e06cc00780ed0312121400e889112720fdc2048307073205c41bb401d81620e5c09082ab0c5a21144e589c51246253417882f31e92007200fc00300021cbc00887af00460a4c3988cb5003e014c011801f008a000c00080110e621ebc39780b108c60a4c0908175007218b407c81a300f5007e001800100221ebc753872f01c641f4000800300221ebc753872f01c6008c39880a9183a32d400980370162118c14981210c5a00e407c823d03d23764826894b139602b40e9896d007601bc2e1857d0e42116400f86fd024e1e3c2458c6f015604d40064039996a1cc444980388003008c008846300260a4c001801502c6003c000805911221a4c005805d0081016601180030022118c00080450162004c0b1800f090a0e5c01b8293024218b442289cb12da3b340a3400182c6005417a802302c6005409b80f90162004c00784850002250c1cb8043006e034c07d829303d204840a1904d0c5a3b9c4e589cd138a252c4b68923134a16543ff806f1dc602cc12e87030f3e0d6c02c81270df20584054802b0afa1c8422d830d03b2006a02cc357016607fc685837b078212d42bc844e80a70a1c3948053045a064462b4041808201f2028c57102da01640c39094808316bc067870b02d900e61b682410d52159a008c0030022008c101820b040a02c4027847b027603c4020818101f208f401c87ff00de018c31881e1008900e639780fb01621b8c0288091007212142d785d7008a00041ed806f0172250c05d82d51f5a00dc28e828d0eaa12ea020c01104060814001820b02761a54397811300460c3c02087ff00ea06c41fa8ceb00be014a03ec0b1090a013c022902300dd01d601488a303720d2c2728075010a0d1a03ac72f0f8200343888ea70ad6086424d87e5206a1e3c060811c80a7013c029848480c7020c3978cb50291017e078840f0281016634a85df0dbd014e03780b1008a033c81140518e5e0f8465a8051035a014c0a281fb03ae0f3c3d387850295014e397827902ad014639787ff196a0f840198c6f001a05140fd82db079e057c6408b168073178c01c40418e5e32d41f0802902762ae40d681b101e2103c0c6403992a2038c048401180060704011820304160814058804f08f6048409d8085007218b433c801101f208f46d68d3d129627144a6860d02a21ffc037800505fe034c00e81268023008c090847b007219e41058203040a000c09d8177009e02c40e08417061e049c01d81eb00de02ec0de8041001242640088c0f00890106058862d009e03ec24281cb000208a48118f5f139626340ef84b912da037201dc7ff000500e61058203040a000c09d80f1010a008c090847b009e02c40e083f10b5a169c24b85af0152009c07c87ff00de18dc17f8dad024e272c00f896d0e41009e1058205040604ec07883f10b5a125c2d38ddf0ffe0202004c72f0f4e07e43c2815d0ece283c0fb86fd177a0142001c08d0006008c027803f0012004c1438067090a002c0e380f90082002c44882850315002e448801502c6175c115870b00760fdc203800a8013008c01f804f01f602c400186b1011a15d4101820b08f608142eb843502261c2c05487c1001a086c068800901f208f40c08027090a00041ed894320e6108416781990072049c0f18e8d1a021cac169894b124a247c033877d0c5205645f589311f061c5c11383c30dde0bbc63085a308b201641898597038601f201cc08d0bae1c2c3e08435001a086c06881130e762bbc6d9804901de09442d38bf906c500261058003040a080c089802308f600fc04688a3030600e40044041824e0e640e740399146049c04d872b0151009e2eb8435020a1c2c1218055001a31bc098400b8532002a004c0030046013c01f80b1011a175c21a8063090a0c9401c81270136078c0548053001200dc069906b133e24a4178838d03520114064803d087e0b3c02040098bae10d419281730012017c288802680a70c9438587c1001a0b7c7a1821b059a127430b827101dd00e60468435064a175c0a9803900a6009c2d3907915163e9a029c73b05ce14440298ce480c7023400184350bae008c027803f0162018c09381e3144e24945f58ffd01a608e43858ab9010e003424e89f505be0c5c10b80ee80c7008c03a40538ade313a013ccc50db61b5c0db81b10ade0034863806904ce0e0a004c8a320f20b941d5810c8007008c027803f0162048403182930c5a000c0f48013006e017400a81b3014a054c2428127072e04fc5134003804604840588063052618b4027803f01f602340048719002600dc06984fb139627344e289cf13a2248c4d28931129a22ec03f805d01f208f4240894b1a7a049c0f281dd0dce02640a780a90f5e122c60e809d0146031c001836f00a613bc013875d056a1d82029c293015e))) (q (q (ReplayFast.packedGroup 6 0x2340cd80508007008c005801b0006021c00588510011000e03680230006007c03780010c62002c41f89cb002a02a4006801ba12211ea00ac0231332000c01f801f00de002c1088153024d00364288203010e002c1af80948007008c043800b003a11ec0018009834e01941014003803a080c011806d00fa007c0058067005e0064054880b024e007423d87a7007e1df43bf87730ee2021c20b806f000218c437f8091012a006c0908539090a0d4433c85c312d225bc61d896d00d610944e9894d12b626340df840d19fa26ac42c860b0d7223dc03884f3034a113408040018526080c149820b004601b403e801f001a002c019801901520f84004824d008a1ac41498001030203e423d803f00de000c01b800f024e0cdc01e872b042203d44ce8beb11d625744e681c51fde27642af400f8046002c0458089006a03c41ee82428007008c03686b1052611ec005880b0006049c242872b07220f6c04c806d00fa1cac19b800b0f4e01d405083a50ee21df43b48063081618a44218097139606fc4ac900280130a4c1018023001a0a4c23d8009047100360368023052600040c080f9007e007c037800b0242001431b803709f6272c4e7899911d22644101800d037a01140d18d790d7e19cc12d80db001e02a41088195024e040c18c87ad00e5003e03680230242002c00f8293000203e40c0800500de18dc27d89cf1322080c0de800d008a068c35f855b1af219cc39c8497001e011c67584db0796339c20a400f8016014c105400d80da008c00080f9003e0014149818100de048431b84fb1396266401b803f001601dc10540018526082c011801f0016021c00788a300f2009c032800100fe024c0a9816f001a049c023811f005200940b5862900a9003e011806d052611ec01f801f00de002c09081c10c6e003c05480190b860054024827d024e1cac1b580d300b21dc408b401580da008c00f800f003202a414981c10242021c01f806f0016054c093872b06d6034c02f88c100b6020c0428080801f0a4c101800b009e012a005c015007601b4011802b040a003c44886930086004c01b8293007e002c037863102c608ac018808e80170814005800e8083008c1558121008a056c6bb400f8076058c011806d040a004c01b8043007e048400f806f1f9202a40078485009a010400a404d804601b403e8205002600dc021803f024200ac0f4801f00de3f2414980d30c5a20fc4e689a50b2a273c4c889cb12da03e40228069034611e40268b15026609744b1879f06a900ae00a82050056058a04bc06d0746025a04cc06d1f9e35a204bc19f0d31023e011806f0152033c6844079800601e4451808701fd01f601180fa8007000c03e80d7017a000a00dc079011e20b400d4091810e019200ec01d058500060728000811b1e34000408b988e0002044c10f0001021e1a08000810b0ef4000408381960002040c301000101f61d8800080f30ea40004057868a0002001c15f00060002016c77100ae03da001c0d7005a000c05084fc80d3091c067803903b501861af853715b101460008eb7058e10446f180e918ca018201ac1d100010096000802f00a202141fa836515ba00d423784910049019600080950f62127c3488d5900f2019407790f315b9013e39d82af05ce0442014c7ab11821faa006c00100fe009c45182df05ca01f40af806904ae013c21b800d073e0be401480a703e901fe00080e5114606e4272807d0dba0ecc0af83bb05ca037a03ec3e903e101d616d841502ce279202ac05500e901ee3d780d50e5101e60008341062631742d683f513e901d6000834101ca088c1f783e90e0d015600083e111460d0407286dd03621f04032805515ba0e7c81e406582f64282031c16500c601a4134826d080a0032031c165027239ec09e406180021e3403c8219138e030c51f405f80020d0402c8107011501660008341020e2ae41b283ed202e01545398219001a00d40c9808880af1e9c08a876880a70004109834308bd014639c87c1164a37e40d082df05ca01a400685330669013e45181b107de095a017c0010e720d042238ce306be00bc248803506c9012e80681248083114c000403b9002000201cc69311220142018c16d0bbe1c2a00bc8910d26443c349889100260a4c2b8906d055a005c45f81af01b100ae000889307ee0d6464f842d01e204646a84029810a0fa433482f8804f0004451834100ca06dc1e78add05ae2ae200fc803000100761758000803703f413a80f28023382441f863116ad00261f08c3c800707ec04f800c80030004084800300120044011804f01f2082419687af0f66011421e8202802300240018001021200a417e80111eee11f402740118002042400180090052228c18c807503720234272809b0bde06140258123017e03343e0800d00d215ac1728f7b0dc2015c5044009800600040848009004603e4104804f06560cb43d78127008a2bbc101400980020424001909100460004001810902a60bf40278331008a0c64008872f001212141a390e9088e1ec423290348013008c00080030212054c17e804f066201140088009006e034c23d81c1024203ec0588097004e27143168679129a0a04454885508710026001872f000204240a987a703f200247c18785141e2a6c3ff86fd143600c4640401180460004001810902a6) (ReplayFast.packedGroup 3 0x3e0368023003e00fc000800300120034054801100de18c4005807b0302003c41f8555024d0046011806d00de04840f4801119360d42006c009000600040058053001a00540c0839903d1005603680230126002c02980f9003e01bc318883f139e264400a83990235005600580410406015c030400d8046000c00580530e72000400f8efd0226125c022824d03d2355c010867304b633ac077400980da008c00180f9003e002c033801d10160014093802d01520064006800904050036011806d00fa00fc395801f00ce0014358877d00de0004318800b008a093419b803d0afa2f6c4b781bf12b6400a004c02300ae)) (q (ReplayFast.packedGroup 2 0x2c126800d0f5e224405b80a90b663044049400d8006082a002c0030366008c000801f001203e40028037007e000c063881308f6004405487310015002600181b300060174105400380da008c00f806f000218c401f800301f2002400680a90032004400780930b6615f44b689cb000e20fc1c881290301) (ReplayFast.packedGroup 1 0x1d806d0046007c03780010c62000c00480f9000a002c0068013050e00dc2428391000e272c4b6857d036607b400b80388017008c002801f00de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458780 : (runProg 6 (evenMask 217) (s2458780,get4 s2458780 0) p2458780).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1310 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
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
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2599 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h58 h59 h120 h122
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458780 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u122 (R u121 Z2981 121) 122),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z907,Z3926,Z907,Z907⟩,Z1573,Z2273⟩,⟨⟨(R u71 Z310 71),Z3283,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1056 u69 69),Z3999,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1742,Z2390⟩,⟨⟨Z551,Z3495,Z551,Z551⟩,⟨(R Z1316 u89 89),Z4068,(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z1889,(R u59 Z2599 59)⟩,⟨⟨(R u7 Z706 7),Z3737,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1468,Z4139,Z1468,Z1468⟩,(R (R Z2141 u41 41) u58 58),(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u59 Z3059 59),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z949,Z3949,Z949,Z949⟩,Z1610,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u1 Z373 1),Z3309,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1099 70),Z4017,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1794,Z2422⟩,⟨⟨Z578,Z3564,Z578,Z578⟩,⟨Z1379,Z4085,Z1379,Z1379⟩,Z1926,Z2655⟩,⟨⟨Z755,Z3801,Z755,Z755⟩,⟨Z1496,Z4159,Z1496,Z1496⟩,Z2205,Z2820⟩⟩,⟨⟨⟨Z163,(R (R Z3180 u58 58) u61 61),Z163,Z163⟩,⟨Z982,Z3965,Z982,Z982⟩,Z1636,Z2348⟩,⟨⟨Z448,Z3352,Z448,Z448⟩,⟨(R u71 Z1148 71),Z4034,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1828,Z2463⟩,⟨⟨Z618,Z3613,Z618,Z618⟩,⟨Z1402,Z4103,Z1402,Z1402⟩,(R u7 Z1974 7),Z2683⟩,⟨⟨Z790,Z3866,Z790,Z790⟩,Z1522,Z2233,Z2847⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3257,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1022,Z3983,Z1022,Z1022⟩,Z1699,Z2371⟩,⟨⟨Z503,Z3424,Z503,Z503⟩,⟨Z1200,Z4051,Z1200,Z1200⟩,Z1851,Z2487⟩,⟨⟨(R u70 Z661 70),Z3677,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1420,Z4121,Z1420,Z1420⟩,(R Z2034 u56 56),(R (R Z2725 u49 49) u61 61)⟩,⟨⟨Z858,Z3902,Z858,Z858⟩,Z1544,Z2255,(R u120 Z2903 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u59 (R u57 Z3001 57) 59),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z925,Z3930,Z925,Z925⟩,Z1579,Z2291⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3294,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1067 6),Z4003,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1746,Z2409⟩,⟨⟨Z557,Z3505,Z557,Z557⟩,⟨Z1354,Z4072,Z1354,Z1354⟩,(R Z1900 u69 69),Z2627⟩,⟨⟨(R u71 Z721 71),Z3756,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R (R Z1479 u89 89) u125 125),Z4144,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R u122 Z2155 122),(R u120 Z2782 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u122 Z3090 122),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z963,Z3953,Z963,Z963⟩,Z1616,Z2329⟩,⟨⟨(R u65 Z405 65),Z3318,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1105,Z4021,Z1105,Z1105⟩,Z1799,Z2430⟩,⟨⟨Z586,Z3570,Z586,Z586⟩,⟨Z1385,Z4090,Z1385,Z1385⟩,(R u70 Z1941 70),Z2662⟩,⟨⟨Z763,Z3817,Z763,Z763⟩,⟨Z1508,Z4166,Z1508,Z1508⟩,(R (R Z2220 u105 105) u123 123),(R u120 Z2834 120)⟩⟩,⟨⟨⟨Z189,(R u122 Z3197 122),Z189,Z189⟩,⟨Z987,Z3969,Z987,Z987⟩,Z1640,Z2357⟩,⟨⟨Z457,Z3375,Z457,Z457⟩,⟨(R u71 Z1155 71),Z4038,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1833,Z2469⟩,⟨⟨(R Z627 u69 69),Z3618,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1406,Z4107,Z1406,Z1406⟩,(R u71 Z1993 71),Z2689⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3875,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1529,Z2237,(R u120 Z2887 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3262 u123 123),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1034,Z3987,Z1034,Z1034⟩,Z1707,Z2377⟩,⟨⟨Z510,Z3434,Z510,Z510⟩,⟨Z1210,Z4055,Z1210,Z1210⟩,Z1860,Z2560⟩,⟨⟨(R u70 Z670 70),Z3707,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1424,Z4125,Z1424,Z1424⟩,(R u120 Z2043 120),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z868,Z3908,Z868,Z868⟩,Z1560,Z2259,(R u120 Z2908 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u59 (R u57 Z3011 57) 59),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z931,Z3937,Z931,Z931⟩,Z1584,(R (R Z2301 u41 41) u61 61)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u120 Z3298 120),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1076 6),Z4009,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1775,Z2413⟩,⟨⟨Z569,Z3512,Z569,Z569⟩,⟨(R (R Z1371 u89 89) u123 123),Z4077,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z1905,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u71 Z729 71),Z3762,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1485,Z4148,Z1485,Z1485⟩,Z2161,(R u120 Z2792 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u122 Z3094 122),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z973,Z3957,Z973,Z973⟩,Z1624,Z2335⟩,⟨⟨Z425,Z3323,Z425,Z425⟩,⟨(R u7 Z1118 7),Z4025,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1815,Z2435⟩,⟨⟨(R Z601 u5 5),Z3589,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1389,Z4094,Z1389,Z1389⟩,(R u70 Z1949 70),Z2675⟩,⟨⟨Z775,Z3854,Z775,Z775⟩,Z1512,Z2224,(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3211,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1000,Z3975,Z1000,Z1000⟩,(R u65 Z1670 65),Z2361⟩,⟨⟨Z468,Z3382,Z468,Z468⟩,⟨Z1165,Z4042,Z1165,Z1165⟩,Z1839,Z2476⟩,⟨⟨(R u6 Z638 6),Z3627,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1410,Z4112,Z1410,Z1410⟩,(R u71 Z2000 71),Z2693⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3879,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1533,Z2241,(R u120 Z2892 120)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3267,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1041,Z3991,Z1041,Z1041⟩,Z1721,Z2381⟩,⟨⟨Z519,Z3445,Z519,Z519⟩,⟨(R (R Z1291 u25 25) u58 58),Z4060,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R Z1874 u5 5),(R (R Z2566 u49 49) u58 58)⟩,⟨⟨(R u70 Z677 70),Z3713,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1430,Z4130,Z1430,Z1430⟩,(R u120 Z2054 120),Z2753⟩,⟨⟨Z884,Z3914,Z884,Z884⟩,Z1564,Z2264,(R u122 (R u121 Z2973 121) 122)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u59 (R u57 Z3015 57) 59),Z35,Z35⟩,⟨Z939,Z3945,Z939,Z939⟩,Z1603,Z2311⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u120 Z3305 120),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1091 70),Z4013,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1783,Z2418⟩,⟨⟨Z574,Z3545,Z574,Z574⟩,⟨Z1375,Z4081,Z1375,Z1375⟩,(R u6 Z1921 6),Z2647⟩,⟨⟨Z739,Z3778,Z739,Z739⟩,⟨Z1490,Z4153,Z1490,Z1490⟩,Z2170,Z2806⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3172,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z977,Z3961,Z977,Z977⟩,Z1628,Z2342⟩,⟨⟨Z437,Z3337,Z437,Z437⟩,⟨(R u71 Z1139 71),Z4030,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1824,Z2458⟩,⟨⟨Z610,Z3596,Z610,Z610⟩,⟨Z1393,Z4099,Z1393,Z1393⟩,Z1958,(R u120 Z2679 120)⟩,⟨⟨Z784,Z3861,Z784,Z784⟩,Z1517,Z2228,Z2843⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z3235 u61 61),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1004,Z3979,Z1004,Z1004⟩,Z1693,Z2366⟩,⟨⟨Z473,Z3388,Z473,Z473⟩,⟨(R u120 Z1193 120),Z4047,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1847,Z2483⟩,⟨⟨(R u6 Z648 6),Z3654,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1415,Z4116,Z1415,Z1415⟩,Z2005,Z2704⟩,⟨⟨Z850,Z3897,Z850,Z850⟩,Z1537,Z2251,(R u120 Z2898 120)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3274,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1051 u69 69),Z3995,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1730,Z2385⟩,⟨⟨Z526,Z3472,Z526,Z526⟩,⟨(R Z1295 u58 58),Z4064,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1881,Z2583⟩,⟨⟨(R u7 Z688 7),Z3719,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R (R Z1454 u25 25) u61 61),Z4134,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,Z2132,Z2761⟩,⟨⟨Z896,Z3920,Z896,Z896⟩,Z1569,Z2269,(R u122 (R u121 Z2977 121) 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u122 (R u121 Z2982 121) 122),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z911,Z3927,Z911,Z911⟩,Z1575,Z2274⟩,⟨⟨(R u71 Z311 71),Z3291,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1057,Z4000,Z1057,Z1057⟩,Z1743,Z2392⟩,⟨⟨Z552,Z3498,Z552,Z552⟩,⟨Z1322,Z4069,Z1322,Z1322⟩,Z1890,(R u59 Z2611 59)⟩,⟨⟨(R u71 Z714 71),Z3739,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4140,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R (R Z2142 u41 41) u58 58),(R Z2779 u56 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u59 Z3062 59),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z950,Z3950,Z950,Z950⟩,Z1611,(R Z2326 u125 125)⟩,⟨⟨(R u1 Z379 1),(R u120 Z3310 120),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1100 70),Z4018,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1795,Z2424⟩,⟨⟨Z579,Z3566,Z579,Z579⟩,⟨Z1380,Z4087,Z1380,Z1380⟩,(R u70 Z1935 70),Z2656⟩,⟨⟨Z758,Z3805,Z758,Z758⟩,⟨Z1497,Z4160,Z1497,Z1497⟩,Z2214,Z2821⟩⟩,⟨⟨⟨Z164,(R (R Z3181 u58 58) u61 61),Z164,Z164⟩,⟨Z983,Z3966,Z983,Z983⟩,Z1637,Z2351⟩,⟨⟨Z450,Z3353,Z450,Z450⟩,⟨(R u71 Z1150 71),Z4035,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1829,Z2464⟩,⟨⟨Z619,Z3615,Z619,Z619⟩,⟨Z1403,Z4104,Z1403,Z1403⟩,(R u7 Z1977 7),(R u120 Z2684 120)⟩,⟨⟨Z792,Z3868,Z792,Z792⟩,Z1523,Z2234,Z2849⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3258 u123 123) u125 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1025 u5 5),Z3984,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1701,Z2372⟩,⟨⟨Z504,Z3425,Z504,Z504⟩,⟨(R u120 Z1202 120),Z4052,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1852,Z2541⟩,⟨⟨(R u70 Z664 70),Z3689,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1421,Z4122,Z1421,Z1421⟩,(R Z2035 u56 56),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨Z860,Z3904,Z860,Z860⟩,Z1547,Z2256,(R u120 Z2904 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u59 (R u57 Z3002 57) 59),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z926,Z3933,Z926,Z926⟩,Z1581,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨Z315,(R u120 Z3295 120),Z315,Z315⟩,⟨(R u6 Z1069 6),Z4004,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1749,Z2410⟩,⟨⟨Z560,Z3508,Z560,Z560⟩,⟨Z1356,Z4074,Z1356,Z1356⟩,(R Z1901 u69 69),Z2630⟩,⟨⟨(R u71 Z723 71),Z3758,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R (R Z1480 u89 89) u125 125),Z4145,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R u122 Z2157 122),(R u120 Z2783 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u122 Z3091 122),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z964,Z3954,Z964,Z964⟩,Z1617,Z2330⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3319,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1110,Z4022,Z1110,Z1110⟩,Z1805,Z2432⟩,⟨⟨Z590,Z3575,Z590,Z590⟩,⟨Z1386,Z4091,Z1386,Z1386⟩,(R u70 Z1944 70),Z2663⟩,⟨⟨Z769,Z3818,Z769,Z769⟩,⟨Z1509,Z4167,Z1509,Z1509⟩,(R Z2221 u123 123),(R u120 Z2835 120)⟩⟩,⟨⟨⟨Z190,(R u122 Z3201 122),Z190,Z190⟩,⟨Z988,Z3970,Z988,Z988⟩,(R u1 Z1647 1),Z2358⟩,⟨⟨Z459,Z3376,Z459,Z459⟩,⟨(R u71 Z1156 71),Z4039,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1836,Z2470⟩,⟨⟨(R Z628 u69 69),Z3619,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1407,Z4108,Z1407,Z1407⟩,(R u71 Z1994 71),(R u120 Z2690 120)⟩,⟨⟨(R u65 Z821 65),Z3876,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1530,Z2238,(R u120 Z2888 120)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z3263 u123 123) u125 125),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1035,Z3988,Z1035,Z1035⟩,Z1710,Z2378⟩,⟨⟨Z512,Z3437,Z512,Z512⟩,⟨Z1269,Z4056,Z1269,Z1269⟩,Z1863,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨(R u70 Z673 70),Z3708,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1425,Z4126,Z1425,Z1425⟩,(R u120 Z2045 120),(R Z2750 u125 125)⟩,⟨⟨Z873,Z3909,Z873,Z873⟩,Z1561,Z2260,(R u120 Z2909 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u59 (R u57 Z3012 57) 59),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z933,Z3938,Z933,Z933⟩,Z1585,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u120 Z3299 120),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1077 6),Z4010,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1777,Z2414⟩,⟨⟨Z570,Z3515,Z570,Z570⟩,⟨(R (R Z1372 u89 89) u123 123),Z4078,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u6 Z1909 6),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u71 Z730 71),Z3763,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1486,Z4150,Z1486,Z1486⟩,(R u122 Z2162 122),(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3098,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z974,Z3958,Z974,Z974⟩,Z1625,Z2336⟩,⟨⟨Z431,Z3331,Z431,Z431⟩,⟨(R u7 Z1124 7),Z4026,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1818,Z2450⟩,⟨⟨(R Z602 u5 5),Z3591,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1390,Z4095,Z1390,Z1390⟩,(R u70 Z1950 70),Z2676⟩,⟨⟨Z777,Z3858,Z777,Z777⟩,Z1513,Z2225,(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u59 Z3216 59),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1001,Z3976,Z1001,Z1001⟩,(R u65 Z1673 65),Z2362⟩,⟨⟨Z469,Z3384,Z469,Z469⟩,⟨Z1174,Z4043,Z1174,Z1174⟩,Z1841,Z2479⟩,⟨⟨(R u6 Z641 6),Z3629,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1411,Z4113,Z1411,Z1411⟩,(R u71 Z2002 71),Z2697⟩,⟨⟨Z845,Z3880,Z845,Z845⟩,Z1534,Z2242,(R u120 Z2893 120)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3268,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1043,Z3992,Z1043,Z1043⟩,Z1722,Z2382⟩,⟨⟨Z521,Z3446,Z521,Z521⟩,⟨(R (R Z1292 u25 25) u58 58),Z4061,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R Z1875 u5 5),(R Z2567 u58 58)⟩,⟨⟨(R u70 Z679 70),Z3715,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R (R Z1450 u25 25) u61 61),Z4131,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2059,Z2758⟩,⟨⟨Z892,Z3916,Z892,Z892⟩,Z1565,Z2266,(R u122 (R u121 Z2974 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3052,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z942,Z3946,Z942,Z942⟩,Z1607,Z2317⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3306,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1093 70),Z4014,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1784,Z2419⟩,⟨⟨Z575,Z3546,Z575,Z575⟩,⟨Z1376,Z4082,Z1376,Z1376⟩,(R u6 Z1923 6),Z2649⟩,⟨⟨Z745,Z3780,Z745,Z745⟩,⟨Z1492,Z4155,Z1492,Z1492⟩,(R Z2192 u41 41),Z2817⟩⟩,⟨⟨⟨Z141,Z3173,Z141,Z141⟩,⟨Z978,Z3962,Z978,Z978⟩,Z1630,Z2343⟩,⟨⟨Z440,Z3339,Z440,Z440⟩,⟨(R u71 Z1142 71),Z4031,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1825,Z2459⟩,⟨⟨Z612,Z3609,Z612,Z612⟩,⟨Z1394,Z4100,Z1394,Z1394⟩,(R u7 Z1962 7),(R u120 Z2680 120)⟩,⟨⟨Z786,Z3862,Z786,Z786⟩,Z1518,Z2229,Z2844⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3245,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1006,Z3980,Z1006,Z1006⟩,Z1695,Z2367⟩,⟨⟨Z474,Z3413,Z474,Z474⟩,⟨Z1194,Z4048,Z1194,Z1194⟩,Z1848,Z2484⟩,⟨⟨(R u6 Z650 6),Z3656,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1416,Z4117,Z1416,Z1416⟩,Z2011,Z2710⟩,⟨⟨Z852,Z3898,Z852,Z852⟩,Z1538,Z2252,(R u120 Z2899 120)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3276,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1053 u69 69),Z3996,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1733,Z2386⟩,⟨⟨Z527,Z3477,Z527,Z527⟩,⟨Z1306,Z4065,Z1306,Z1306⟩,Z1883,(R u122 Z2584 122)⟩,⟨⟨(R u7 Z691 7),Z3722,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1456,Z4135,Z1456,Z1456⟩,Z2135,Z2762⟩,⟨⟨Z897,Z3922,Z897,Z897⟩,Z1570,Z2270,(R u122 (R u121 Z2978 121) 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u122 Z2998 122),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z923,Z3928,Z923,Z923⟩,Z1576,Z2275⟩,⟨⟨(R u71 Z312 71),(R u120 Z3292 120),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1060 6),Z4001,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1744,Z2394⟩,⟨⟨Z553,Z3500,Z553,Z553⟩,⟨(R Z1343 u25 25),Z4070,(R Z1343 u25 25),(R Z1343 u25 25)⟩,Z1892,(R u59 Z2612 59)⟩,⟨⟨(R u71 Z717 71),Z3746,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4141,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R Z2143 u58 58),(R u120 Z2780 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3078 u58 58),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z951,Z3951,Z951,Z951⟩,Z1613,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u65 Z396 65),Z3313,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1102 70),Z4019,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1796,Z2425⟩,⟨⟨Z580,Z3568,Z580,Z580⟩,⟨Z1381,Z4088,Z1381,Z1381⟩,(R u70 Z1938 70),Z2657⟩,⟨⟨Z760,Z3806,Z760,Z760⟩,⟨Z1499,Z4161,Z1499,Z1499⟩,(R (R Z2217 u105 105) u123 123),(R Z2829 u56 56)⟩⟩,⟨⟨⟨Z187,(R (R Z3183 u58 58) u61 61),Z187,Z187⟩,⟨Z984,Z3967,Z984,Z984⟩,Z1638,Z2353⟩,⟨⟨Z451,Z3372,Z451,Z451⟩,⟨(R u71 Z1152 71),Z4036,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1830,Z2465⟩,⟨⟨Z622,Z3616,Z622,Z622⟩,⟨Z1404,Z4105,Z1404,Z1404⟩,(R u71 Z1988 71),(R u120 Z2685 120)⟩,⟨⟨(R u1 Z795 1),Z3873,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1525,Z2235,Z2850⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3259 u123 123) u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1027 u5 5),Z3985,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1704,Z2374⟩,⟨⟨Z506,Z3432,Z506,Z506⟩,⟨(R u120 Z1204 120),Z4053,(R u120 Z1204 120),(R u120 Z1204 120)⟩,Z1854,Z2553⟩,⟨⟨(R u70 Z667 70),Z3690,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1422,Z4123,Z1422,Z1422⟩,Z2038,Z2729⟩,⟨⟨Z863,Z3906,Z863,Z863⟩,Z1549,Z2257,(R u120 Z2906 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u59 (R u57 Z3003 57) 59),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z928,Z3934,Z928,Z928⟩,Z1582,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3296,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1073 6),Z4005,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1773,Z2411⟩,⟨⟨Z563,Z3509,Z563,Z563⟩,⟨Z1365,Z4075,Z1365,Z1365⟩,(R Z1902 u69 69),Z2639⟩,⟨⟨(R u71 Z726 71),Z3759,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1481,Z4146,Z1481,Z1481⟩,(R u122 Z2159 122),(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u122 Z3092 122),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z970,Z3955,Z970,Z970⟩,Z1618,Z2332⟩,⟨⟨Z421,Z3320,Z421,Z421⟩,⟨(R u7 Z1113 7),Z4023,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1807,Z2433⟩,⟨⟨Z596,Z3582,Z596,Z596⟩,⟨Z1387,Z4092,Z1387,Z1387⟩,(R u70 Z1946 70),Z2667⟩,⟨⟨Z771,Z3823,Z771,Z771⟩,Z1510,(R (R Z2222 u105 105) u123 123),(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u122 Z3203 122),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z998,Z3973,Z998,Z998⟩,(R u1 Z1653 1),Z2359⟩,⟨⟨Z460,Z3378,Z460,Z460⟩,⟨Z1158,Z4040,Z1158,Z1158⟩,Z1837,Z2472⟩,⟨⟨(R Z630 u69 69),Z3620,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1408,Z4110,Z1408,Z1408⟩,(R u71 Z1997 71),(R u120 Z2691 120)⟩,⟨⟨(R u65 Z824 65),Z3877,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1531,Z2239,(R u120 Z2890 120)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3264,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1037,Z3989,Z1037,Z1037⟩,Z1716,Z2379⟩,⟨⟨Z513,Z3439,Z513,Z513⟩,⟨Z1283,Z4057,Z1283,Z1283⟩,Z1866,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨(R u70 Z674 70),Z3710,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1427,Z4127,Z1427,Z1427⟩,(R u120 Z2049 120),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z875,Z3910,Z875,Z875⟩,Z1562,Z2261,(R u120 Z2910 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u59 (R u57 Z3013 57) 59),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z935,Z3943,Z935,Z935⟩,Z1586,Z2304⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3300,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1086 70),Z4011,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1778,Z2415⟩,⟨⟨Z571,Z3519,Z571,Z571⟩,⟨(R Z1373 u123 123),Z4079,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u6 Z1918 6),(R Z2645 u123 123)⟩,⟨⟨(R u71 Z732 71),Z3775,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1487,Z4151,Z1487,Z1487⟩,(R u122 Z2163 122),(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3103 u123 123),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z975,Z3959,Z975,Z975⟩,Z1626,Z2340⟩,⟨⟨Z433,Z3333,Z433,Z433⟩,⟨(R u7 Z1126 7),Z4027,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1820,Z2455⟩,⟨⟨Z607,Z3593,Z607,Z607⟩,⟨Z1391,Z4096,Z1391,Z1391⟩,(R u70 Z1951 70),Z2677⟩,⟨⟨Z778,Z3859,Z778,Z778⟩,Z1514,Z2226,(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u59 Z3229 59),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1002,Z3977,Z1002,Z1002⟩,(R u65 Z1679 65),Z2363⟩,⟨⟨Z471,Z3385,Z471,Z471⟩,⟨(R Z1186 u56 56),Z4045,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1843,Z2480⟩,⟨⟨(R u6 Z642 6),Z3635,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1413,Z4114,Z1413,Z1413⟩,(R u71 Z2003 71),Z2700⟩,⟨⟨Z847,Z3881,Z847,Z847⟩,Z1535,Z2243,(R u120 Z2894 120)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3270,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1045,Z3993,Z1045,Z1045⟩,Z1724,Z2383⟩,⟨⟨Z522,Z3469,Z522,Z522⟩,⟨(R (R Z1293 u25 25) u58 58),Z4062,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,Z1879,Z2580⟩,⟨⟨Z682,Z3716,Z682,Z682⟩,⟨(R (R Z1451 u25 25) u61 61),Z4132,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2117,Z2759⟩,⟨⟨Z894,Z3918,Z894,Z894⟩,Z1566,Z2267,(R u122 (R u121 Z2975 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u59 Z3057 59),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z945,Z3947,Z945,Z945⟩,Z1608,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z368,(R u120 Z3307 120),Z368,Z368⟩,⟨(R u70 Z1095 70),Z4015,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1786,Z2420⟩,⟨⟨Z576,Z3550,Z576,Z576⟩,⟨Z1377,Z4083,Z1377,Z1377⟩,(R u6 Z1924 6),Z2650⟩,⟨⟨Z749,Z3782,Z749,Z749⟩,⟨Z1493,Z4156,Z1493,Z1493⟩,Z2201,Z2818⟩⟩,⟨⟨⟨Z161,Z3178,Z161,Z161⟩,⟨Z979,Z3963,Z979,Z979⟩,Z1634,Z2345⟩,⟨⟨Z443,Z3341,Z443,Z443⟩,⟨(R u71 Z1144 71),Z4032,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1826,Z2460⟩,⟨⟨Z613,Z3610,Z613,Z613⟩,⟨Z1395,Z4101,Z1395,Z1395⟩,(R u7 Z1965 7),Z2681⟩,⟨⟨Z787,Z3863,Z787,Z787⟩,Z1519,Z2230,Z2845⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3246,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1013,Z3981,Z1013,Z1013⟩,Z1696,Z2368⟩,⟨⟨Z478,Z3417,Z478,Z478⟩,⟨(R u120 Z1196 120),Z4049,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1849,Z2485⟩,⟨⟨(R u6 Z651 6),Z3658,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1418,Z4118,Z1418,Z1418⟩,Z2016,(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z854,Z3900,Z854,Z854⟩,Z1541,Z2253,(R u120 Z2901 120)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3277,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1054 u69 69),Z3997,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1736,Z2388⟩,⟨⟨Z528,Z3481,Z528,Z528⟩,⟨(R u122 Z1308 122),Z4066,(R u122 Z1308 122),(R u122 Z1308 122)⟩,Z1884,(R Z2590 u113 113)⟩,⟨⟨(R u7 Z697 7),Z3733,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1457,Z4137,Z1457,Z1457⟩,(R (R Z2138 u41 41) u58 58),Z2770⟩,⟨⟨Z898,Z3924,Z898,Z898⟩,Z1571,Z2271,(R u122 (R u121 Z2979 121) 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R u59 (R u57 Z3000 57) 59),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z924,Z3929,Z924,Z924⟩,Z1578,Z2276⟩,⟨⟨(R u71 Z313 71),Z3293,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1063 6),Z4002,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1745,Z2396⟩,⟨⟨Z554,Z3501,Z554,Z554⟩,⟨Z1353,Z4071,Z1353,Z1353⟩,Z1895,Z2626⟩,⟨⟨(R u71 Z720 71),Z3749,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R Z1478 u125 125),Z4142,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2154,(R u120 Z2781 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u122 Z3089 122),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z952,Z3952,Z952,Z952⟩,Z1615,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u65 Z399 65),Z3317,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1103 70),Z4020,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1798,Z2427⟩,⟨⟨Z583,Z3569,Z583,Z583⟩,⟨Z1382,Z4089,Z1382,Z1382⟩,(R u70 Z1940 70),Z2661⟩,⟨⟨Z761,Z3816,Z761,Z761⟩,⟨Z1500,Z4165,Z1500,Z1500⟩,(R (R Z2219 u105 105) u123 123),(R u120 Z2833 120)⟩⟩,⟨⟨⟨Z188,(R Z3184 u58 58),Z188,Z188⟩,⟨Z986,Z3968,Z986,Z986⟩,Z1639,Z2356⟩,⟨⟨Z454,Z3373,Z454,Z454⟩,⟨(R u71 Z1153 71),Z4037,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1832,Z2466⟩,⟨⟨Z625,Z3617,Z625,Z625⟩,⟨Z1405,Z4106,Z1405,Z1405⟩,(R u71 Z1991 71),(R u120 Z2686 120)⟩,⟨⟨(R u1 Z798 1),Z3874,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1526,Z2236,Z2858⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3260 u123 123) u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1032,Z3986,Z1032,Z1032⟩,Z1705,Z2376⟩,⟨⟨Z507,Z3433,Z507,Z507⟩,⟨(R u120 Z1207 120),Z4054,(R u120 Z1207 120),(R u120 Z1207 120)⟩,Z1857,Z2557⟩,⟨⟨(R u70 Z668 70),Z3696,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1423,Z4124,Z1423,Z1423⟩,Z2042,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z866,Z3907,Z866,Z866⟩,Z1550,Z2258,(R u120 Z2907 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u59 (R u57 Z3010 57) 59),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z929,Z3936,Z929,Z929⟩,Z1583,(R Z2300 u61 61)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3297,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1074 6),Z4006,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1774,Z2412⟩,⟨⟨Z566,Z3510,Z566,Z566⟩,⟨(R (R Z1370 u89 89) u123 123),Z4076,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R Z1903 u69 69),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u71 Z727 71),Z3760,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1482,Z4147,Z1482,Z1482⟩,(R u122 Z2160 122),(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u122 Z3093 122),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z972,Z3956,Z972,Z972⟩,Z1621,Z2333⟩,⟨⟨Z424,Z3321,Z424,Z424⟩,⟨(R u7 Z1116 7),Z4024,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1812,Z2434⟩,⟨⟨Z599,Z3585,Z599,Z599⟩,⟨Z1388,Z4093,Z1388,Z1388⟩,(R u70 Z1947 70),(R u120 Z2674 120)⟩,⟨⟨Z772,Z3830,Z772,Z772⟩,Z1511,Z2223,(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3208 u125 125),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z999,Z3974,Z999,Z999⟩,(R (R Z1661 u41 41) u49 49),Z2360⟩,⟨⟨Z463,Z3380,Z463,Z463⟩,⟨Z1163,Z4041,Z1163,Z1163⟩,Z1838,Z2473⟩,⟨⟨Z633,Z3625,Z633,Z633⟩,⟨Z1409,Z4111,Z1409,Z1409⟩,(R u71 Z1999 71),(R u120 Z2692 120)⟩,⟨⟨(R u65 Z830 65),Z3878,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1532,Z2240,(R u120 Z2891 120)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3265,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1039,Z3990,Z1039,Z1039⟩,Z1720,Z2380⟩,⟨⟨Z516,Z3441,Z516,Z516⟩,⟨Z1286,Z4058,Z1286,Z1286⟩,Z1869,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨(R u70 Z676 70),Z3712,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1428,Z4129,Z1428,Z1428⟩,(R u120 Z2051 120),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z880,Z3912,Z880,Z880⟩,Z1563,Z2262,(R u120 Z2911 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u59 (R u57 Z3014 57) 59),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z937,Z3944,Z937,Z937⟩,Z1587,Z2306⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u120 Z3304 120),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1089 70),Z4012,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1780,Z2416⟩,⟨⟨Z572,Z3524,Z572,Z572⟩,⟨(R (R Z1374 u89 89) u123 123),Z4080,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u6 Z1920 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z735,Z3776,Z735,Z735⟩,⟨Z1488,Z4152,Z1488,Z1488⟩,(R Z2165 u105 105),Z2804⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3158,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z976,Z3960,Z976,Z976⟩,Z1627,Z2341⟩,⟨⟨Z434,Z3335,Z434,Z434⟩,⟨(R u7 Z1127 7),Z4029,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1823,Z2456⟩,⟨⟨Z609,Z3595,Z609,Z609⟩,⟨Z1392,Z4097,Z1392,Z1392⟩,Z1952,(R u120 Z2678 120)⟩,⟨⟨Z781,Z3860,Z781,Z781⟩,Z1516,Z2227,(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u59 Z3230 59),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1003,Z3978,Z1003,Z1003⟩,(R (R Z1687 u105 105) u113 113),Z2365⟩,⟨⟨Z472,Z3386,Z472,Z472⟩,⟨(R Z1187 u56 56),Z4046,(R Z1187 u56 56),(R Z1187 u56 56)⟩,Z1846,Z2482⟩,⟨⟨(R u6 Z647 6),Z3653,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1414,Z4115,Z1414,Z1414⟩,(R u71 Z2004 71),Z2703⟩,⟨⟨Z849,Z3882,Z849,Z849⟩,Z1536,Z2250,(R u120 Z2896 120)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3271,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1048,Z3994,Z1048,Z1048⟩,Z1727,Z2384⟩,⟨⟨Z525,Z3470,Z525,Z525⟩,⟨(R (R Z1294 u25 25) u58 58),Z4063,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,Z1880,(R u122 Z2581 122)⟩,⟨⟨Z686,Z3718,Z686,Z686⟩,⟨(R (R Z1453 u25 25) u61 61),Z4133,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2128,Z2760⟩,⟨⟨Z895,Z3919,Z895,Z895⟩,Z1567,Z2268,(R u122 (R u121 Z2976 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u59 Z3058 59),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z947,Z3948,Z947,Z947⟩,Z1609,(R Z2324 u105 105)⟩,⟨⟨(R u1 Z370 1),(R u120 Z3308 120),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1097 70),Z4016,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1789,Z2421⟩,⟨⟨Z577,Z3563,Z577,Z577⟩,⟨Z1378,Z4084,Z1378,Z1378⟩,(R u6 Z1925 6),Z2651⟩,⟨⟨Z751,Z3783,Z751,Z751⟩,⟨Z1494,Z4157,Z1494,Z1494⟩,Z2203,Z2819⟩⟩,⟨⟨⟨Z162,(R (R Z3179 u58 58) u61 61),Z162,Z162⟩,⟨Z980,Z3964,Z980,Z980⟩,Z1635,Z2346⟩,⟨⟨Z446,Z3351,Z446,Z446⟩,⟨(R u71 Z1146 71),Z4033,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1827,Z2461⟩,⟨⟨Z616,Z3611,Z616,Z616⟩,⟨Z1400,Z4102,Z1400,Z1400⟩,(R u7 Z1967 7),Z2682⟩,⟨⟨Z789,Z3864,Z789,Z789⟩,Z1520,Z2231,Z2846⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3247,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1019,Z3982,Z1019,Z1019⟩,Z1698,Z2369⟩,⟨⟨Z500,Z3422,Z500,Z500⟩,⟨(R u120 Z1198 120),Z4050,(R u120 Z1198 120),(R u120 Z1198 120)⟩,Z1850,Z2486⟩,⟨⟨(R u6 Z653 6),Z3661,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1419,Z4120,Z1419,Z1419⟩,Z2022,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z856,Z3901,Z856,Z856⟩,Z1543,Z2254,(R u120 Z2902 120)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3280,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1055 u69 69),Z3998,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1741,Z2389⟩,⟨⟨Z550,Z3491,Z550,Z550⟩,⟨(R u122 Z1310 122),Z4067,(R u122 Z1310 122),(R u122 Z1310 122)⟩,Z1886,Z2594⟩,⟨⟨(R u7 Z701 7),Z3735,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1462,Z4138,Z1462,Z1462⟩,(R (R Z2140 u41 41) u58 58),Z2771⟩,⟨⟨Z902,Z3925,Z902,Z902⟩,Z1572,Z2272,(R u122 (R u121 Z2980 121) 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458780 ok2458780)
