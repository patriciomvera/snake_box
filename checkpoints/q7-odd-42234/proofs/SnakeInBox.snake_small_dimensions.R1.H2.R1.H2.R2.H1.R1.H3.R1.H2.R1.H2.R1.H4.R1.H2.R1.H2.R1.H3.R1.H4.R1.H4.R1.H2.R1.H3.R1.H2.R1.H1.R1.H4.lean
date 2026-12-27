import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3277083) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8560081976655523119240) (lf 126455112319016) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 47833655337027) (lf 66527500738601)) (node (node (lf 1187977) (lf 3539287) (lf 1187977) (lf 1187977)) (node (lf 8855301943827497287824) (lf 125357748158536) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 14832738501) (lf 139104127590605)) (node (node (lf 6789122479188201341064) (lf 12885426181) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614280857) (lf 16711868629) (lf 1024085)) (node (node (lf 2885984291) (lf 17046757502) (lf 2885984291) (lf 2885984291)) (lf 105015911309487) (lf 140202699579599) (lf 70926621089857))) (node (node (node (lf 1122437) (lf 3211569) (lf 1122437) (lf 1122437)) (node (lf 3288703019) (lf 128654940913716) (lf 3288703019) (lf 3288703019)) (lf 7896134315035445444742) (lf 136905372803301)) (node (node (lf 46731190542357) (lf 3457383) (lf 46731190542357) (lf 46731190542357)) (node (lf 1396149973103861798) (lf 139652204838996) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 16040730831) (lf 61030076833839)) (node (node (lf 6241361941) (lf 15704342533) (lf 6241361941) (lf 6241361941)) (lf 35738222026805) (lf 1117015867253227720) (lf 2089195)) (node (node (lf 125905692598437) (lf 14228267092) (lf 125905692598437) (lf 125905692598437)) (lf 106115691421881) (lf 17248821469) (lf 141304224555201))) (node (node (node (lf 237585) (lf 3375425) (lf 237585) (lf 237585)) (node (lf 7449485359) (lf 136351656640566) (lf 7449485359) (lf 7449485359)) (lf 15638012101) (lf 61030076604459)) (node (node (lf 47830433718291) (lf 3252619) (lf 47830433718291) (lf 47830433718291)) (node (lf 31339772813353) (lf 16913219708) (lf 31339772813353) (lf 31339772813353)) (lf 101553901350691461298487312) (lf 9372026984762097385646)) (node (node (lf 4228112407) (lf 11275395112) (lf 4228112407) (lf 4228112407)) (lf 103916399665309) (lf 123709890978005) (lf 141304224653501)) (node (node (lf 127004935774371) (lf 16644186232) (lf 127004935774371) (lf 127004935774371)) (lf 9445602264933595480224) (lf 1062977070777794724) (lf 3326211))) (node (node (node (lf 9961593105864873607174) (lf 3457353) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 62126769446959) (lf 109964048269376) (lf 62126769446959) (lf 62126769446959)) (lf 1053962173398221003) (lf 62129722662989)) (node (node (lf 1253401) (lf 3506559) (lf 1253401) (lf 1253401)) (node (lf 66524816023577) (lf 131956831289446) (lf 66524816023577) (lf 66524816023577)) (lf 121510330671253) (lf 141303419363505)) (node (node (lf 53330676293663) (lf 1785991) (lf 53330676293663) (lf 53330676293663)) (lf 35738356211743) (lf 1826911) (lf 70927023841393)) (node (node (lf 57727112241161) (lf 126454038577176) (lf 57727112241161) (lf 57727112241161)) (lf 97926090784102505085681668) (lf 130857387475110) (lf 3244303)))) (node (node (node (node (lf 1204359) (lf 3277089) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 138549740404776) (lf 1400875) (lf 1400875)) (lf 56630687899719) (lf 62129453998121)) (node (node (lf 1204243) (lf 3375457) (lf 1204243) (lf 1204243)) (node (lf 11363464596172608667668) (lf 136352864600136) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1695823) (lf 9298240007368015970476)) (node (node (lf 87421711769747) (lf 14227767301) (lf 87421711769747) (lf 87421711769747)) (lf 136901614182553) (lf 15101255833) (lf 696373)) (node (node (lf 11476967587) (lf 11275477032) (lf 11476967587) (lf 11476967587)) (lf 9371810785588751548590) (lf 1843297) (lf 141304359002353))) (node (node (node (lf 73735) (lf 3408183) (lf 73735) (lf 73735)) (node (lf 7315365933) (lf 139650057355316) (lf 7315365933) (lf 7315365933)) (lf 57729796874311) (lf 136904835899561)) (node (node (lf 99516071190675) (lf 3441003) (lf 99516071190675) (lf 99516071190675)) (node (lf 1396149973036613654) (lf 126458199326806) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 14966972615) (lf 69826438291503)) (node (node (lf 14832345243) (lf 16643981317) (lf 14832345243) (lf 14832345243)) (lf 33539064504365) (lf 1117015867118911640) (lf 1925307)) (node (node (lf 8412490009117514285188) (lf 1786001) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691389105) (lf 15101206689) (lf 141303419248833))) (node (node (node (lf 1286289) (lf 3506497) (lf 1286289) (lf 1286289)) (node (lf 11879702699) (lf 109963645616186) (lf 11879702699) (lf 11879702699)) (lf 1663051) (lf 131407546245291)) (node (node (lf 47832446984211) (lf 3473785) (lf 47832446984211) (lf 47832446984211)) (node (lf 35737953558553) (lf 128657893703776) (lf 35737953558553) (lf 35737953558553)) (lf 132506252353737) (lf 62129722499121)) (node (node (lf 10805829783) (lf 12214919222) (lf 10805829783) (lf 10805829783)) (lf 139101174472877) (lf 121510733455565) (lf 70927023595583)) (node (node (lf 127005338427555) (lf 17046839422) (lf 127005338427555) (lf 127005338427555)) (lf 4765294659) (lf 1612349146718330918) (lf 3482023))) (node (node (node (lf 1302663) (lf 3195211) (lf 1302663) (lf 1302663)) (node (lf 62126769446953) (lf 123158187999296) (lf 62126769446953) (lf 62126769446953)) (lf 6241755211) (lf 110016824868412175078228012)) (node (node (lf 10330320810210796666888) (lf 1089553) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 101717107974297) (lf 131957099724906) (lf 101717107974297) (lf 101717107974297)) (lf 188022797295686) (lf 132506789224625)) (node (node (lf 53330676293657) (lf 15301927012) (lf 53330676293657) (lf 53330676293657)) (lf 69823216705591) (lf 69825498701855) (lf 70927023808609)) (node (node (lf 89464347826477860678582280) (lf 138548666662936) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 125907571876035) (lf 57731273498697) (lf 3424531)))) (node (node (node (node (lf 1597587) (lf 3227943) (lf 1597587) (lf 1597587)) (node (lf 58827831877675) (lf 105565196386356) (lf 58827831877675) (lf 58827831877675)) (lf 98531217821735768159698950) (lf 128108608659657)) (node (node (lf 10134659219) (lf 3490145) (lf 10134659219) (lf 10134659219)) (node (lf 103915996881045) (lf 14631469140) (lf 103915996881045) (lf 103915996881045)) (lf 6375989323) (lf 62129856929871)) (node (node (lf 120407060603027) (lf 1785861) (lf 120407060603027) (lf 120407060603027)) (lf 9150449853405433495704) (lf 16711950549) (lf 17249018089)) (node (node (lf 55528088969251) (lf 12215001142) (lf 55528088969251) (lf 55528088969251)) (lf 1581121) (lf 12987084341976450695248) (lf 141304358969537))) (node (node (node (lf 1122439) (lf 3522871) (lf 1122439) (lf 1122439)) (node (lf 11879686309) (lf 116560447045686) (lf 11879686309) (lf 11879686309)) (lf 12101532530700077023240) (lf 136904835670185)) (node (node (lf 99516339658901) (lf 3375473) (lf 99516339658901) (lf 99516339658901)) (node (lf 105015642742935) (lf 138552827412566) (lf 105015642742935) (lf 105015642742935)) (lf 1712209) (lf 132507192058063)) (node (node (lf 12684861589) (lf 17046683653) (lf 12684861589) (lf 12684861589)) (lf 68723839311917) (lf 999920078253801626) (lf 8658067565)) (node (node (lf 56627600613411) (lf 15302008932) (lf 56627600613411) (lf 56627600613411)) (lf 141300197744817) (lf 130307766132933) (lf 9482770506746634698944))) (node (node (node (lf 1417349) (lf 3195205) (lf 1417349) (lf 1417349)) (node (lf 11745452199) (lf 123157785346106) (lf 11745452199) (lf 11745452199)) (lf 113813212455107) (lf 62129722712165)) (node (node (lf 118209782161559) (lf 3219847) (lf 118209782161559) (lf 118209782161559)) (node (lf 66524279136281) (lf 139653010145376) (lf 66524279136281) (lf 66524279136281)) (lf 8855446076609906933904) (lf 111225344864161882050265136)) (node (node (lf 12819095707) (lf 12886007872) (lf 12819095707) (lf 12819095707)) (lf 9298023808194401697964) (lf 139103322218709) (lf 1720445434923302974)) (node (node (lf 8486285992611741450374) (lf 102264782405656) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 13624713411) (lf 131407277777095) (lf 3178765))) (node (node (node (lf 1695903) (lf 3375445) (lf 1695903) (lf 1695903)) (node (lf 106114751783081) (lf 131954281152576) (lf 106114751783081) (lf 106114751783081)) (lf 7315529805) (lf 139104127639781)) (node (node (lf 10330428900450345582600) (lf 11274616837) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 136902151184567) (lf 136355548954736) (lf 136902151184567) (lf 136902151184567)) (lf 1540282755446259734) (lf 9445818464107209818288)) (node (node (lf 106113677910173) (lf 15704580202) (lf 106113677910173) (lf 106113677910173)) (lf 69823216672799) (lf 123710025195735) (lf 70927023611969)) (node (node (lf 92919941079177) (lf 102265856147496) (lf 92919941079177) (lf 92919941079177)) (lf 125907840344261) (lf 62129454243881) (lf 3375385)))) (node (node (node (node (lf 73733) (lf 3457321) (lf 73733) (lf 73733)) (node (lf 837765199746654370) (lf 14631206964) (lf 837765199746654370) (lf 837765199746654370)) (lf 118211393151171) (lf 132506789404841)) (node (node (lf 1220629) (lf 3424613) (lf 1220629) (lf 1220629)) (node (lf 103366241058964) (lf 128657088397396) (lf 103366241058964) (lf 103366241058964)) (lf 7449862223) (lf 62129856897071)) (node (node (lf 981871590655615122) (lf 15301640197) (lf 981871590655615122) (lf 981871590655615122)) (lf 1414164371881811994) (lf 16711852185) (lf 2089213)) (node (node (lf 125905424130211) (lf 12886089792) (lf 125905424130211) (lf 125905424130211)) (lf 96718788228421268288241696) (lf 15101321425) (lf 141304224751841))) (node (node (node (lf 40134926082057) (lf 3277117) (lf 40134926082057) (lf 40134926082057)) (node (lf 15906218149) (lf 125356540198966) (lf 15906218149) (lf 15906218149)) (lf 14027399367) (lf 9150666052579047833768)) (node (node (lf 7822122132367603810436) (lf 3482023) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 855785096552431766) (lf 15436824678) (lf 855785096552431766) (lf 855785096552431766)) (lf 53331750395977) (lf 131407411994799)) (node (node (lf 1302559) (lf 1187975) (lf 1302559) (lf 1302559)) (lf 106115557187765) (lf 53332555767837) (lf 14020102025498287898684)) (node (node (lf 56628540203047) (lf 15704662122) (lf 56628540203047) (lf 56628540203047)) (lf 141300197728433) (lf 129757943210180) (lf 3195139))) (node (node (node (lf 918828892453732484) (lf 3342663) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 16040452263) (lf 131953878499386) (lf 16040452263) (lf 16040452263)) (lf 120410416439491) (lf 68726792478821)) (node (node (lf 118209782210711) (lf 3383707) (lf 118209782210711) (lf 118209782210711)) (node (lf 31339638497305) (lf 136354743648356) (lf 31339638497305) (lf 31339638497305)) (lf 1531274456545656852) (lf 141303419363565)) (node (node (lf 8191210140627843104918) (lf 14228185172) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9298023808193998979228) (lf 139103053717709) (lf 17249067247)) (node (node (lf 31339370061863) (lf 117657945423896) (lf 31339370061863) (lf 31339370061863)) (lf 46734143692867) (lf 130857454854342) (lf 3293453))) (node (node (node (lf 139273) (lf 3359063) (lf 139273) (lf 139273)) (node (lf 132504104607913) (lf 116561655005256) (lf 132504104607913) (lf 132504104607913)) (lf 13758980293) (lf 132507057823949)) (node (node (lf 12416393367) (lf 12214255621) (lf 12416393367) (lf 12416393367)) (node (lf 106115288703129) (lf 139654620758136) (lf 106115288703129) (lf 106115288703129)) (lf 122609976533143) (lf 991333)) (node (node (lf 8264866511433774596240) (lf 16644104312) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115691405471) (lf 123710025162959) (lf 70926889525345)) (node (node (lf 101716705222821) (lf 117659019165736) (lf 101716705222821) (lf 101716705222821)) (lf 8412634141899923931268) (lf 66528037642341) (lf 3490073))))) (node (node (node (node (node (lf 1204357) (lf 3440927) (lf 1204357) (lf 1204357)) (node (lf 8560118005452542083208) (lf 128654135607336) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 56629748359235) (lf 57731139051561)) (node (node (lf 1319057) (lf 3277149) (lf 1319057) (lf 1319057)) (node (lf 1482805) (lf 126457259802696) (lf 1482805) (lf 1482805)) (lf 15906480325) (lf 139104127590573)) (node (node (lf 1269787) (lf 12885991488) (lf 1269787) (lf 1269787)) (lf 106115288604825) (lf 14430150809) (lf 1024053)) (node (node (lf 2886000675) (lf 10200743953) (lf 2886000675) (lf 2886000675)) (lf 105015911309471) (lf 140202699579551) (lf 70926620958785))) (node (node (node (lf 1220741) (lf 3309873) (lf 1220741) (lf 1220741)) (node (lf 3288703013) (lf 131953475846196) (lf 3288703013) (lf 3288703013)) (lf 8486430125394151096454) (lf 132506789388489)) (node (node (lf 46732801155093) (lf 3506535) (lf 46732801155093) (lf 46732801155093)) (node (lf 1396149973103861782) (lf 14631485526) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 13893198023) (lf 69826438324303)) (node (node (lf 10805813403) (lf 15704563818) (lf 10805813403) (lf 10805813403)) (lf 35738222026797) (lf 1008923978503880856) (lf 2089179)) (node (node (lf 125906229469349) (lf 14362001425) (lf 125906229469349) (lf 125906229469349)) (lf 106115691421873) (lf 15101304993) (lf 141303956250849))) (node (node (node (lf 368657) (lf 3408193) (lf 368657) (lf 368657)) (node (lf 4228243495) (lf 138550679928886) (lf 4228243495) (lf 4228243495)) (lf 13490495625) (lf 1630363545496281162)) (node (node (lf 30238650343447) (lf 3375481) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339772813337) (lf 17047437438) (lf 31339772813337) (lf 31339772813337)) (lf 132505178595533) (lf 9372022478413690945710)) (node (node (lf 6375858207) (lf 12080021511) (lf 6375858207) (lf 6375858207)) (lf 106115557138605) (lf 123709890977997) (lf 1153060608667254972)) (node (node (lf 100617059377319) (lf 16912449553) (lf 100617059377319) (lf 100617059377319)) (lf 9445602264933327044768) (lf 1892455) (lf 3350935))) (node (node (node (lf 1302673) (lf 3490121) (lf 1302673) (lf 1302673)) (node (lf 35737416605737) (lf 116561118134336) (lf 35737416605737) (lf 35737416605737)) (lf 1679437) (lf 62129722662957)) (node (node (lf 18143619768329) (lf 3539327) (lf 18143619768329) (lf 18143619768329)) (node (lf 66524279021593) (lf 136354877866086) (lf 66524279021593) (lf 66524279021593)) (lf 120960574849172) (lf 132507057856689)) (node (node (lf 35736342732825) (lf 15033171975) (lf 35736342732825) (lf 35736342732825)) (lf 69823350956087) (lf 69825498701911) (lf 70927023841377)) (node (node (lf 89464347826477860678582308) (lf 128653061865496) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 97926681115943859833552900) (lf 1908841) (lf 3260687)))) (node (node (node (node (lf 1335431) (lf 3391779) (lf 1335431) (lf 1335431)) (node (lf 32438747504683) (lf 139649252048936) (lf 32438747504683) (lf 32438747504683)) (lf 56630687883331) (lf 66527500509225)) (node (node (lf 1543675923) (lf 3408225) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447589) (lf 138551887888456) (lf 103916265447589) (lf 103916265447589)) (lf 5436465227) (lf 1957999)) (node (node (lf 102815008792731) (lf 14228168788) (lf 102815008792731) (lf 102815008792731)) (lf 7084382990303170461848) (lf 16711868617) (lf 13724936103171109584948)) (node (node (lf 11476983971) (lf 12080021521) (lf 11476983971) (lf 11476983971)) (lf 9371810785588751548574) (lf 53332690051105) (lf 141304359002305))) (node (node (node (lf 188423) (lf 3424567) (lf 188423) (lf 188423)) (node (lf 11879686315) (lf 102266795671606) (lf 11879686315) (lf 11879686315)) (lf 12101532530700077023300) (lf 128108474212521)) (node (node (lf 99516339626131) (lf 3457387) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015777091751) (lf 128657222615126) (lf 105015777091751) (lf 105015777091751)) (lf 16040714439) (lf 132507192090855)) (node (node (lf 10805813397) (lf 16644087928) (lf 10805813397) (lf 10805813397)) (lf 68723570860085) (lf 14967087323) (lf 1794235)) (node (node (lf 8412526040113556504708) (lf 15033171985) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115691389089) (lf 9445746397716005126304) (lf 9482770506747171700960))) (node (node (node (lf 1417361) (lf 3522881) (lf 1417361) (lf 1417361)) (node (lf 11879702695) (lf 116560715481146) (lf 11879702695) (lf 11879702695)) (lf 1486230763086635074) (lf 15906726091)) (node (node (lf 47832447049751) (lf 3506553) (lf 47832447049751) (lf 47832447049751)) (node (lf 66524816023607) (lf 131956428636256) (lf 66524816023607) (lf 66524816023607)) (lf 8265082710607389065360) (lf 62129454063665)) (node (node (lf 12819112095) (lf 12482723847) (lf 12819112095) (lf 12819112095)) (lf 139101174472861) (lf 139103053766869) (lf 69826438225983)) (node (node (lf 127005875298467) (lf 92369177608216) (lf 127005875298467) (lf 127005875298467)) (lf 5033730115) (lf 1612345848116068390) (lf 3514795))) (node (node (node (lf 1433735) (lf 3342667) (lf 1433735) (lf 1433735)) (node (lf 91880723694654925561987088) (lf 125357211287616) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 7315497035) (lf 132507057873125)) (node (node (lf 10330428900450345598996) (lf 1187973) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 136901614297269) (lf 136355146301546) (lf 136901614297269) (lf 136901614297269)) (lf 188022797295638) (lf 9445818464107210014928)) (node (node (lf 87045020344130017658339344) (lf 15435874311) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 69823216705583) (lf 69825364418639) (lf 70927023808577)) (node (node (lf 89464347826477860678565896) (lf 139648178307096) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 117111747289283) (lf 57731273498665) (lf 3178773)))) (node (node (node (node (lf 1597603) (lf 3375401) (lf 1597603) (lf 1597603)) (node (lf 58827831894059) (lf 109963242962996) (lf 58827831894059) (lf 58827831894059)) (lf 127007083520195) (lf 128108608659625)) (node (node (lf 10403094675) (lf 3514795) (lf 10403094675) (lf 10403094675)) (node (lf 103366442524836) (lf 123159530176596) (lf 103366442524836) (lf 103366442524836)) (lf 7449731147) (lf 62129856929839)) (node (node (lf 102815008776339) (lf 1785989) (lf 102815008776339) (lf 102815008776339)) (lf 9150449853405299277976) (lf 15101239449) (lf 17249018041)) (node (node (lf 55528357437477) (lf 12482723857) (lf 55528357437477) (lf 55528357437477)) (lf 35738356162593) (lf 12987084341976450695200) (lf 141304358904033))) (node (node (node (lf 1237127) (lf 3391803) (lf 1237127) (lf 1237127)) (node (lf 12685025453) (lf 117659958689846) (lf 12685025453) (lf 12685025453)) (lf 12101532530700077006856) (lf 9150666052579048063176)) (node (node (lf 117110136316053) (lf 3408241) (lf 117110136316053) (lf 117110136316053)) (node (lf 104465954168998) (lf 139652339056726) (lf 104465954168998) (lf 104465954168998)) (lf 53331750412361) (lf 132507192058031)) (node (node (lf 14832345237) (lf 17046741118) (lf 14832345237) (lf 14832345237)) (lf 68723839311901) (lf 1810525) (lf 8389500989)) (node (node (lf 56628003282983) (lf 15435874321) (lf 56628003282983) (lf 56628003282983)) (lf 106115557171377) (lf 130307766132901) (lf 9482770504547611443392))) (node (node (node (lf 1417373) (lf 3342661) (lf 1417373) (lf 1417373)) (node (lf 12819226795) (lf 125356808634426) (lf 12819226795) (lf 12819226795)) (lf 120410416455883) (lf 68727060930667)) (node (node (lf 100615985488019) (lf 3391869) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737953542185) (lf 126459138850916) (lf 35737953542185) (lf 35737953542185)) (lf 8855446076609772716176) (lf 111225898279995991998988336)) (node (node (lf 12819095703) (lf 13422362631) (lf 12819095703) (lf 12819095703)) (lf 9298023808194401697948) (lf 123709890928797) (lf 14093889002892771967038)) (node (node (lf 8486322024707362447494) (lf 105563317338136) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 13624729795) (lf 131407277777063) (lf 3195149))) (node (node (node (lf 1695919) (lf 3391829) (lf 1695919) (lf 1695919)) (node (lf 132504104607919) (lf 136352327729216) (lf 132504104607919) (lf 132504104607919)) (lf 6241755205) (lf 130307900350669)) (node (node (lf 10268893333) (lf 11275378728) (lf 10268893333) (lf 10268893333)) (node (lf 136901614297257) (lf 138554572243056) (lf 136901614297257) (lf 136901614297257)) (lf 14967038151) (lf 9445818464106941382832)) (node (node (lf 123708011454623) (lf 16107044871) (lf 123708011454623) (lf 123708011454623)) (lf 96111964126363120197550110) (lf 123710025195727) (lf 70926889590897)) (node (node (lf 128104447402149) (lf 105564391079976) (lf 128104447402149) (lf 128104447402149)) (lf 125908377215173) (lf 66527500755017) (lf 3408153)))) (node (node (node (node (lf 172037) (lf 3506473) (lf 172037) (lf 172037)) (node (lf 1053937981860438178) (lf 123157382692916) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 127007486173379) (lf 136904835915977)) (node (node (lf 15944596496403) (lf 3359079) (lf 15944596496403) (lf 15944596496403)) (node (lf 846777897163456660) (lf 131955623329876) (lf 846777897163456660) (lf 846777897163456660)) (lf 14027448523) (lf 69826572574799)) (node (node (lf 1286173) (lf 15301910628) (lf 1286173) (lf 1286173)) (lf 1414164371814563866) (lf 16711950537) (lf 2072811)) (node (node (lf 99517413499043) (lf 13422362641) (lf 99517413499043) (lf 99517413499043)) (lf 96718788228421268288176160) (lf 17248821471) (lf 141304224751809))) (node (node (node (lf 6198790635083801870468) (lf 3309885) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15906349229) (lf 126456051843126) (lf 15906349229) (lf 15906349229)) (lf 128107132035271) (lf 9150666052578913616040)) (node (node (lf 1237015) (lf 3506545) (lf 1237015) (lf 1237015)) (node (lf 104465886920854) (lf 15705260138) (lf 104465886920854) (lf 104465886920854)) (lf 62127843418185) (lf 9372026984762366017742)) (node (node (lf 2214846487) (lf 10200743943) (lf 2214846487) (lf 2214846487)) (lf 106115557187757) (lf 68725987057741) (lf 17249050861)) (node (node (lf 88859811084653856798556166) (lf 16107044881) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 7121298999747529801888) (lf 129757943210148) (lf 3219847))) (node (node (node (lf 253969) (lf 3375433) (lf 253969) (lf 253969)) (node (lf 16040583343) (lf 136351925076026) (lf 16040583343) (lf 16040583343)) (lf 129206509461699) (lf 68726792478797)) (node (node (lf 7895918115861830975622) (lf 3408255) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 66524279119913) (lf 138553766936676) (lf 66524279119913) (lf 66524279119913)) (lf 14832804037) (lf 132507192107217)) (node (node (lf 1318945) (lf 14362001415) (lf 1318945) (lf 1318945)) (lf 1564735) (lf 139103053717661) (lf 1153061708313116862)) (node (node (lf 26940786663433) (lf 14630977560) (lf 26940786663433) (lf 26940786663433)) (lf 55530236715075) (lf 130857454854310) (lf 3326221))) (node (node (node (lf 270353) (lf 3424599) (lf 270353) (lf 270353)) (node (lf 7084346957107568115856) (lf 117661166649416) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 15906480331) (lf 132507057823917)) (node (node (lf 10805780629) (lf 12214902838) (lf 10805780629) (lf 10805780629)) (node (lf 136902151184565) (lf 139654889193596) (lf 136902151184565) (lf 136902151184565)) (lf 122060220711062) (lf 991317)) (node (node (lf 8265006124671624773776) (lf 16912449543) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115691372719) (lf 123710025162911) (lf 70926889525313)) (node (node (lf 128104984289445) (lf 14631108648) (lf 128104984289445) (lf 128104984289445)) (lf 8412670170696942895236) (lf 62129454227529) (lf 3522841))))) (node (node (node (node (node (lf 1335429) (lf 3178785) (lf 1335429) (lf 1335429)) (node (lf 8560118009301034123400) (lf 131952670539816) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 47834058006599) (lf 66528037642313)) (node (node (lf 1450129) (lf 3277151) (lf 1450129) (lf 1450129)) (node (lf 33538661720085) (lf 128656283091016) (lf 33538661720085) (lf 33538661720085)) (lf 15906611405) (lf 9298240007368016167116)) (node (node (lf 32437673631771) (lf 13422362629) (lf 32437673631771) (lf 32437673631771)) (lf 136902151184553) (lf 15101255881) (lf 827477)) (node (node (lf 1306066984232058915) (lf 10201735192) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 140200551866551) (lf 8265145767599913156766) (lf 70926084087873))) (node (node (node (lf 1351813) (lf 3391797) (lf 1351813) (lf 1351813)) (node (lf 7315267629) (lf 136351522422836) (lf 7315267629) (lf 7315267629)) (lf 8486466157489772093574) (lf 132506789388457)) (node (node (lf 83418980840616371454885892) (lf 3539303) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1396146674501730326) (lf 123159664394326) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 14966972619) (lf 69826438324271)) (node (node (lf 10537361557) (lf 16107044869) (lf 10537361557) (lf 10537361557)) (lf 35738222026781) (lf 1117010369560772760) (lf 2089147)) (node (node (lf 125906229502117) (lf 14362484822) (lf 125906229502117) (lf 125906229502117)) (lf 106115691421857) (lf 123709890896033) (lf 141303956250817))) (node (node (node (lf 630801) (lf 3440961) (lf 630801) (lf 630801)) (node (lf 7449468967) (lf 139650191573046) (lf 7449468967) (lf 7449468967)) (lf 15638077641) (lf 1630363545496281130)) (node (node (lf 47830836387863) (lf 3424633) (lf 47830836387863) (lf 47830836387863)) (node (lf 66524279136309) (lf 125359358771296) (lf 66524279136309) (lf 66524279136309)) (lf 132506252353743) (lf 1974385)) (node (node (lf 86441664369572614550798358) (lf 12080701492) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115557138589) (lf 139103322218715) (lf 2089087)) (node (node (lf 127005338443943) (lf 16912621692) (lf 127005338443943) (lf 127005338443943)) (lf 9445602263833815416992) (lf 61029808136231) (lf 3416479))) (node (node (node (lf 1433745) (lf 3539273) (lf 1433745) (lf 1433745)) (node (lf 62125695672361) (lf 117660629778496) (lf 62125695672361) (lf 62125695672361)) (lf 5436448843) (lf 68727060930637)) (node (node (lf 31338296188951) (lf 1105925) (lf 31338296188951) (lf 31338296188951)) (node (lf 106115288719541) (lf 138553901154406) (lf 106115288719541) (lf 106115288719541)) (lf 1761367) (lf 132507057660081)) (node (node (lf 53328528777241) (lf 15033491552) (lf 53328528777241) (lf 53328528777241)) (lf 69823350956079) (lf 53332690001951) (lf 70927023841345)) (node (node (lf 89464347790445215167578120) (lf 131951596797976) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 112713432342723) (lf 62129454243941) (lf 3293455)))) (node (node (node (node (lf 1597575) (lf 3178789) (lf 1597575) (lf 1597575)) (node (lf 58827026571307) (lf 100067638165556) (lf 58827026571307) (lf 58827026571307)) (lf 56630687948871) (lf 132506789404901)) (node (node (lf 1812127763) (lf 3440993) (lf 1812127763) (lf 1812127763)) (node (lf 103916265447573) (lf 139651399532616) (lf 103916265447573) (lf 103916265447573)) (lf 6376005711) (lf 62129856929895)) (node (node (lf 120407194837147) (lf 14362001413) (lf 120407194837147) (lf 120407194837147)) (lf 9150449853405433594024) (lf 16711868569) (lf 2039929)) (node (node (lf 93469629776035) (lf 12080783412) (lf 93469629776035) (lf 93469629776035)) (lf 9371810785588751483038) (lf 53332689952801) (lf 141304358969585))) (node (node (node (lf 319495) (lf 3473719) (lf 319495) (lf 319495)) (node (lf 11611234469) (lf 105565330604086) (lf 11611234469) (lf 11611234469)) (lf 12101424440460528091144) (lf 136905372803273)) (node (node (lf 117108525670547) (lf 3309933) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015777091735) (lf 131955757547606) (lf 105015777091735) (lf 105015777091735)) (lf 16040845519) (lf 132507192090831)) (node (node (lf 12684894365) (lf 16912449541) (lf 12684894365) (lf 12684894365)) (lf 68723570860061) (lf 14967070875) (lf 1144052859522465978)) (node (node (lf 1368103) (lf 15033573472) (lf 1368103) (lf 1368103)) (lf 141300197744825) (lf 1876069) (lf 9482770506747171700928))) (node (node (node (lf 1679505) (lf 3547567) (lf 1679505) (lf 1679505)) (node (lf 12819243183) (lf 117660227125306) (lf 12819243183) (lf 12819243183)) (lf 12175328513094859710530) (lf 1071986469458493610)) (node (node (lf 100615582834835) (lf 3539321) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339772715033) (lf 136354475212896) (lf 31339772715033) (lf 31339772715033)) (lf 8855378520966094717072) (lf 111225898279995991999184976)) (node (node (lf 14966595743) (lf 12483354682) (lf 14966595743) (lf 14966595743)) (lf 139100905971885) (lf 121510733455517) (lf 1720445434923434078)) (node (node (lf 127005875364007) (lf 98966247473176) (lf 127005875364007) (lf 127005875364007)) (lf 5033746499) (lf 13208364209916567142438) (lf 3547567))) (node (node (node (lf 1695879) (lf 3178833) (lf 1695879) (lf 1695879)) (node (lf 91882494582086001678942224) (lf 126456722931776) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 5436448837) (lf 132507057873101)) (node (node (lf 10330428896601853558792) (lf 10200743941) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115288719529) (lf 138554169589866) (lf 106115288719529) (lf 106115288719529)) (lf 188022327394326) (lf 9445818464107210014896)) (node (node (lf 87046200935750735069642768) (lf 15436144742) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 69823216705567) (lf 69825364418591) (lf 70927023743073)) (node (node (lf 97318121824421) (lf 98967321215016) (lf 97318121824421) (lf 97318121824421)) (lf 125907840311491) (lf 66528037642343) (lf 3227925)))) (node (node (node (node (lf 873787397950718084) (lf 3408169) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 58827831861283) (lf 116560312827956) (lf 58827831861283) (lf 58827831861283)) (lf 127007486189767) (lf 136905372803303)) (node (node (lf 10403111059) (lf 3539297) (lf 10403111059) (lf 10403111059)) (node (lf 103366442524820) (lf 125358553464916) (lf 103366442524820) (lf 103366442524820)) (lf 6375989319) (lf 69826572574823)) (node (node (lf 120407194820755) (lf 15033171973) (lf 120407194820755) (lf 120407194820755)) (lf 1531963) (lf 16711852233) (lf 16712016057)) (node (node (lf 88255274414894044026257412) (lf 12483436602) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 35737953509409) (lf 12987084341976450596896) (lf 141304358904001))) (node (node (node (lf 1368199) (lf 3440955) (lf 1368199) (lf 1368199)) (node (lf 15906250925) (lf 14631223350) (lf 15906250925) (lf 15906250925)) (lf 13490512069) (lf 8855486620552901755048)) (node (node (lf 117110136348821) (lf 3441009) (lf 117110136348821) (lf 117110136348821)) (node (lf 104465954168982) (lf 15034171488) (lf 104465954168982) (lf 104465954168982)) (lf 62127843434569) (lf 140203773485287)) (node (node (lf 14832607389) (lf 1187847) (lf 14832607389) (lf 14832607389)) (lf 95509714816837451367415836) (lf 53332555767885) (lf 8389369917)) (node (node (lf 56628540153895) (lf 15436226662) (lf 56628540153895) (lf 56628540153895)) (lf 106115557171361) (lf 128108474179749) (lf 3162371))) (node (node (node (lf 1679517) (lf 3162439) (lf 1679517) (lf 1679517)) (node (lf 16040452267) (lf 126456320278586) (lf 16040452267) (lf 16040452267)) (lf 129206509478091) (lf 62129722712141)) (node (node (lf 118208171532435) (lf 3416479) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737953542169) (lf 128658162139236) (lf 35737953542169) (lf 35737953542169)) (lf 1744981) (lf 111225898279995991730552880)) (node (node (lf 14966579351) (lf 13422878792) (lf 14966579351) (lf 14966579351)) (lf 9298023808194401632412) (lf 139103322218701) (lf 14093889002892771967038)) (node (node (lf 8486322024707295297670) (lf 109961363914776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 111063963566275) (lf 128108608413863) (lf 3244301))) (node (node (node (lf 927837191354318982) (lf 3424597) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 106114751766697) (lf 138551351017536) (lf 106114751766697) (lf 106114751766697)) (lf 7315497029) (lf 130307900350637)) (node (node (lf 10805780631) (lf 12080021509) (lf 10805780631) (lf 10805780631)) (node (lf 136901614297241) (lf 139654083887216) (lf 136901614297241) (lf 136901614297241)) (lf 14967038103) (lf 9445818463007429755056)) (node (node (lf 123708011454621) (lf 16107233392) (lf 123708011454621) (lf 123708011454621)) (lf 96114251527134608856825886) (lf 140202833862875) (lf 70926889590881)) (node (node (lf 101716705222823) (lf 109962437656616) (lf 101716705222823) (lf 101716705222823)) (lf 125908377247941) (lf 66527500754985) (lf 3424537)))) (node (node (node (node (lf 303109) (lf 3522857) (lf 303109) (lf 303109)) (node (lf 1053944579064430763) (lf 125356405981236) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 127008023044291) (lf 136904835915945)) (node (node (lf 29138736029715) (lf 3408231) (lf 29138736029715) (lf 29138736029715)) (node (lf 1499191) (lf 136353669906516) (lf 1499191) (lf 1499191)) (lf 14027448519) (lf 69826572574767)) (node (node (lf 4093911069) (lf 15435874309) (lf 4093911069) (lf 4093911069)) (lf 855787295844155546) (lf 16711950489) (lf 2072795)) (node (node (lf 125906229436579) (lf 13422960712) (lf 125906229436579) (lf 125906229436579)) (lf 96718788228421268019740704) (lf 15101321377) (lf 141304224686305))) (node (node (node (lf 7379382255801213173892) (lf 3277119) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8707709976289488486564) (lf 128655075131446) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14027399365) (lf 1925227)) (node (node (lf 17044108140563) (lf 3539313) (lf 17044108140563) (lf 17044108140563)) (node (lf 1515577) (lf 16107913328) (lf 1515577) (lf 1515577)) (lf 62128917192781) (lf 9372026984762366017710)) (node (node (lf 4228128799) (lf 10201653272) (lf 4228128799) (lf 4228128799)) (lf 106115557187741) (lf 68725987057693) (lf 17249050813)) (node (node (lf 88859811120685952352403462) (lf 16107315312) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 9445602264933595545776) (lf 127558718357668) (lf 3227907))) (node (node (node (lf 385041) (lf 3408201) (lf 385041) (lf 385041)) (node (lf 1450033) (lf 138550948364346) (lf 1450033) (lf 1450033)) (lf 981897982156300482) (lf 68726792478765)) (node (node (lf 7896026205551489900678) (lf 3441023) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 35737953443865) (lf 139653278580836) (lf 35737953443865) (lf 35737953443865)) (lf 14832803989) (lf 132507192107185)) (node (node (lf 35736342749209) (lf 14362402902) (lf 35736342749209) (lf 35736342749209)) (lf 35738356244535) (lf 8265136760400524181660) (lf 2105473)) (node (node (lf 57727649128487) (lf 123155503644696) (lf 57727649128487) (lf 57727649128487)) (lf 46734412161093) (lf 127558852591782) (lf 3162383))) (node (node (node (lf 401425) (lf 3473751) (lf 401425) (lf 401425)) (node (lf 8855234388183685070992) (lf 14631370824) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14027432133) (lf 139104396091597)) (node (node (lf 10268876937) (lf 12482723845) (lf 10268876937) (lf 10268876937)) (lf 101716973658265) (lf 15101255893) (lf 991285)) (node (node (lf 8265006124671490523280) (lf 16912539772) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 106115691372703) (lf 122610245099727) (lf 70926889394241)) (node (node (lf 6789194545579406164104) (lf 123156577386536) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8412670172896167501956) (lf 62129454227497) (lf 3162395))))) (node (node (node (node (node (lf 1597573) (lf 3211553) (lf 1597573) (lf 1597573)) (node (lf 8560118009301034107016) (lf 136350717116456) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 56630151028807) (lf 66528037642281)) (node (node (lf 1712273) (lf 3318163) (lf 1712273) (lf 1712273)) (node (lf 3557072917) (lf 131954818023496) (lf 3557072917) (lf 3557072917)) (lf 8707854109071898132676) (lf 9298240007368016167084)) (node (node (lf 1270031589472165906) (lf 13422862408) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 136902151184537) (lf 16711950551) (lf 827445)) (node (node (lf 11208532131) (lf 11274616849) (lf 11208532131) (lf 11208532131)) (lf 140200551833759) (lf 9371954918370892693662) (lf 141304359002361))) (node (node (node (lf 1613957) (lf 3359031) (lf 1613957) (lf 1613957)) (node (lf 4094009381) (lf 138550545711156) (lf 4094009381) (lf 4094009381)) (lf 1646665) (lf 136904835899593)) (node (node (lf 83418980840616371656237060) (lf 3391851) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11437260579666835849238) (lf 125358687682646) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 16040714443) (lf 69826438291535)) (node (node (lf 12684861595) (lf 16107217008) (lf 12684861595) (lf 12684861595)) (lf 68723839311931) (lf 1117015867253129368) (lf 1925339)) (node (node (lf 6641602578041397330052) (lf 1785873) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 141300197744829) (lf 17248821457) (lf 141303956119745))) (node (node (node (lf 9887797121271134814212) (lf 3473729) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 7449600047) (lf 105565599039546) (lf 7449600047) (lf 7449600047)) (lf 8560226109437932765320) (lf 16040960235)) (node (node (lf 47832447000599) (lf 3449251) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737953558569) (lf 126458870415456) (lf 35737953558569) (lf 35737953558569)) (lf 132506252353741) (lf 62129856716849)) (node (node (lf 10805829787) (lf 12214255623) (lf 10805829787) (lf 10805829787)) (lf 139101174472885) (lf 123709890977949) (lf 70927023726687)) (node (node (lf 127005875314855) (lf 17046683665) (lf 127005875314855) (lf 127005875314855)) (lf 1597507) (lf 1612349146718330950) (lf 3449251))) (node (node (node (lf 1695889) (lf 3162443) (lf 1695889) (lf 1695889)) (node (lf 62126769446957) (lf 14631305280) (lf 62126769446957) (lf 62126769446957)) (lf 5167996997) (lf 68727060930605)) (node (node (lf 84626873552489231146975240) (lf 1187845) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 101717107974313) (lf 139653412798566) (lf 101717107974313) (lf 101717107974313)) (lf 52232641372183) (lf 141303419314385)) (node (node (lf 53330676293661) (lf 15301640199) (lf 53330676293661) (lf 53330676293661)) (lf 69823350956063) (lf 69825498701903) (lf 70927023808625)) (node (node (lf 89464347826474012186542088) (lf 136349643374616) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 117111478853827) (lf 66527500755045) (lf 3326223)))) (node (node (node (node (lf 1335443) (lf 3162407) (lf 1335443) (lf 1335443)) (node (lf 32438613270563) (lf 102266661453876) (lf 32438613270563) (lf 32438613270563)) (lf 98531217785703672605851654) (lf 136904835916005)) (node (node (lf 1234000593027235859) (lf 3473761) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 101716973625493) (lf 117661971955796) (lf 101716973625493) (lf 101716973625493)) (lf 5302214727) (lf 69826572574827)) (node (node (lf 102814874558611) (lf 14362386518) (lf 102814874558611) (lf 102814874558611)) (lf 9150418326558640242840) (lf 15101239497) (lf 1693423836756508728)) (node (node (lf 1351717) (lf 12214255633) (lf 1351717) (lf 1351717)) (lf 9371806279240076607646) (lf 70925010214945) (lf 141304358969569))) (node (node (node (lf 581639) (lf 3506487) (lf 581639) (lf 581639)) (node (lf 12684992683) (lf 109963377180726) (lf 12684992683) (lf 12684992683)) (lf 12101532526851584983048) (lf 136905372803241)) (node (node (lf 117110136283283) (lf 3285391) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107859607) (lf 136353804124246) (lf 101717107859607) (lf 101717107859607)) (lf 8781650092566125297862) (lf 140203907735783)) (node (node (lf 14832378013) (lf 16912523388) (lf 14832378013) (lf 14832378013)) (lf 68723839311925) (lf 14698504347) (lf 2072701)) (node (node (lf 30239321546787) (lf 15301640209) (lf 30239321546787) (lf 30239321546787)) (lf 106115691323553) (lf 13134568226422339960868) (lf 9482770506747171569856))) (node (node (node (lf 1286277) (lf 3178821) (lf 1286277) (lf 1286277)) (node (lf 16040468655) (lf 14631256122) (lf 16040468655) (lf 16040468655)) (lf 1486246156383649867) (lf 1941613)) (node (node (lf 100615985504407) (lf 3187075) (lf 100615985504407) (lf 100615985504407)) (node (lf 66524279136297) (lf 138553498501216) (lf 66524279136297) (lf 66524279136297)) (lf 8855446076609906966672) (lf 111225898279995991999184944)) (node (node (lf 10671579287) (lf 12885426183) (lf 10671579287) (lf 10671579287)) (lf 139100905971869) (lf 123709890928845) (lf 1720445434923434046)) (node (node (lf 6715398561535624495238) (lf 100065759117336) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 13356277955) (lf 1612349146650951718) (lf 3383707))) (node (node (node (lf 1433759) (lf 3342673) (lf 1433759) (lf 1433759)) (node (lf 91882494649641645491191824) (lf 128655746220096) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 6241787981) (lf 132507057873069)) (node (node (lf 10330428900450345598984) (lf 10201636888) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 106115288719513) (lf 139653681234026) (lf 106115288719513) (lf 106115288719513)) (lf 1540282755446259734) (lf 8892402629997261095088)) (node (node (lf 88521357631641) (lf 15704342535) (lf 88521357631641) (lf 88521357631641)) (lf 69823216672815) (lf 12913153249393488019486) (lf 70927023743041)) (node (node (lf 101716168335525) (lf 100066832859176) (lf 101716168335525) (lf 101716168335525)) (lf 125908377182403) (lf 62129454243913) (lf 3277077)))) (node (node (node (node (lf 1089541) (lf 3424553) (lf 1089541) (lf 1089541)) (node (lf 102815948431523) (lf 117659824472116) (lf 102815948431523) (lf 102815948431523)) (lf 127008023060679) (lf 132506789404873)) (node (node (lf 84672462880915) (lf 3375461) (lf 84672462880915) (lf 84672462880915)) (node (lf 101167217803412) (lf 126458065109076) (lf 101167217803412) (lf 101167217803412)) (lf 7449731143) (lf 62129856897103)) (node (node (lf 837756402579759250) (lf 15033475168) (lf 837756402579759250) (lf 837756402579759250)) (lf 1414164371881812010) (lf 14295834777) (lf 140754200363192)) (node (node (lf 99517145063587) (lf 12885426193) (lf 99517145063587) (lf 99517145063587)) (lf 96718788228421268288241712) (lf 12987084341976316379168) (lf 141304224751857))) (node (node (node (lf 1630343) (lf 3522875) (lf 1630343) (lf 1630343)) (node (lf 12684992677) (lf 123157516910646) (lf 12684992677) (lf 12684992677)) (lf 128106595147973) (lf 9150634525732254580904)) (node (node (lf 6641530511650192507012) (lf 3457393) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101167352037526) (lf 15302606948) (lf 101167352037526) (lf 101167352037526)) (lf 62128917192783) (lf 131407411994831)) (node (node (lf 8117414157133615939732) (lf 1105937) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 95509714830349899516968988) (lf 68725987057749) (lf 68726792364093)) (node (node (lf 56628540137507) (lf 15704342545) (lf 56628540137507) (lf 56628540137507)) (lf 106115557105825) (lf 130307497435301) (lf 3187075))) (node (node (node (lf 1679533) (lf 3227975) (lf 1679533) (lf 1679533)) (node (lf 12819226791) (lf 128655343566906) (lf 12819226791) (lf 12819226791)) (lf 120410282221763) (lf 62129722712109)) (node (node (lf 118209782145171) (lf 3359103) (lf 118209782145171) (lf 118209782145171)) (node (lf 66524816023605) (lf 131956697071716) (lf 66524816023605) (lf 66524816023605)) (lf 5704818709) (lf 111225898279994892218925104)) (node (node (lf 14966841503) (lf 14227767303) (lf 14966841503) (lf 14966841503)) (lf 9298010295745849426076) (lf 139103322218653) (lf 1720444884026638398)) (node (node (lf 1384489) (lf 116558433779736) (lf 1384489) (lf 1384489)) (lf 1613893) (lf 131407143297191) (lf 3260685))) (node (node (node (lf 1187857) (lf 3473749) (lf 1187857) (lf 1187857)) (node (lf 132504104607917) (lf 139650862661696) (lf 132504104607917) (lf 132504104607917)) (lf 14027432139) (lf 139104396091621)) (node (node (lf 10268893321) (lf 12080685108) (lf 10268893321) (lf 10268893321)) (node (lf 106115288703145) (lf 138555109113976) (lf 106115288703145) (lf 106115288703145)) (lf 14430036119) (lf 1024121)) (node (node (lf 123708011454617) (lf 16643981319) (lf 123708011454617) (lf 123708011454617)) (lf 106115691405495) (lf 123710025195679) (lf 70926889590849)) (node (node (lf 128105521160359) (lf 116559507521576) (lf 128105521160359) (lf 128105521160359)) (lf 7822338331541218279556) (lf 57731273269289) (lf 3473689)))) (node (node (node (node (lf 565253) (lf 3178801) (lf 565253) (lf 565253)) (node (lf 1053944579064422562) (lf 126455917625396) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 127008023109831) (lf 128108608430249)) (node (node (lf 46730922074131) (lf 3424615) (lf 46730922074131) (lf 46730922074131)) (node (lf 31339772698647) (lf 138552693194836) (lf 31339772698647) (lf 31339772698647)) (lf 14966989007) (lf 69826438324327)) (node (node (lf 6241394717) (lf 15436128358) (lf 6241394717) (lf 6241394717)) (lf 1548349) (lf 16711753881) (lf 2072763)) (node (node (lf 99517413531813) (lf 14227767313) (lf 99517413531813) (lf 99517413531813)) (lf 96718788228420168508112928) (lf 15101305041) (lf 141304224686273))) (node (node (node (lf 7379454313395251101828) (lf 3350935) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3288719399) (lf 131953610063926) (lf 3288719399) (lf 3288719399)) (lf 128107132035269) (lf 59930564976683)) (node (node (lf 30238247673875) (lf 3342709) (lf 30238247673875) (lf 30238247673875)) (node (lf 35737953558581) (lf 16644784248) (lf 35737953558581) (lf 35737953558581)) (lf 62128917192777) (lf 9372026984762365821102)) (node (node (lf 6375612447) (lf 11274616839) (lf 6375612447) (lf 6375612447)) (lf 103916399665325) (lf 12839492372788570325020) (lf 16980484285)) (node (node (lf 100616656707747) (lf 16643981329) (lf 100616656707747) (lf 100616656707747)) (lf 9445602264933595545760) (lf 129757741613220) (lf 3285391))) (node (node (node (lf 647185) (lf 3424585) (lf 647185) (lf 647185)) (node (lf 62125695688745) (lf 139650460008506) (lf 62125695688745) (lf 62125695688745)) (lf 1053955576194228418) (lf 68727060930661)) (node (node (lf 7896026205551422750854) (lf 3473791) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 66524816023593) (lf 128658296356966) (lf 66524816023593) (lf 66524816023593)) (lf 14295802005) (lf 132507192074417)) (node (node (lf 53328528793625) (lf 1785863) (lf 53328528793625) (lf 53328528793625)) (lf 69823350956091) (lf 9298167940976408625308) (lf 70927023841401)) (node (node (lf 57728185999399) (lf 125354526933016) (lf 57728185999399) (lf 57728185999399)) (lf 55531042054213) (lf 1071984270166769830) (lf 3211535))) (node (node (node (lf 663569) (lf 3490135) (lf 663569) (lf 663569)) (node (lf 8855301943827497320592) (lf 123158724870216) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 15906513101) (lf 139104396091565)) (node (node (lf 12416393365) (lf 12483338298) (lf 12416393365) (lf 12416393365)) (lf 136901614280873) (lf 14430150857) (lf 1024101)) (node (node (lf 2617548835) (lf 17046683655) (lf 2617548835) (lf 2617548835)) (lf 140200686117047) (lf 122610245099679) (lf 70926621089889)) (node (node (lf 8560118009301034123428) (lf 125355600674856) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1630279) (lf 66527500738633) (lf 3244315))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7c00d87870f1a2cd649689250a6e12fc5e884d891171d743f989250f2e2ff23f9c01f003212fc2f7869517c210ca2c7c90d0176007c00d80191116141c280850b122a2424482858f06b62d4c4808169166a03c43f9893096a72dac43987c516aa23e45cc8b5296d7007c00d8c04966b0d6c1b188f917322f2a2c7c50b120a14044848507122a163c4988c091202007c00d8b351806136443987c516aa2e1447c4b5596aa21c642e8815003e007400c85e3177a079c21988f1097e2eca2c7c507122a1404484850b120a3024480801f003600644388b351806163c26c88730f8a217421985e316a921c628389150a0224242858905003e006c00c8b351806136443888730f9e1f1446b885d0ea215842c68b6b08592cd600f801b0032301a3f9c7f30f8a21cc26c85371669302e38289189813007c00d801902d2301e07887f30f8a21cc602c4d9180714dc5dbcbb7125930061e7842297ff1a9c3a6488b8eba243405d801f0036006460089010f4e1e6c3d28915125a2494280850b1212241429b84bf09b221cc3e2885d111610b45ff859098031d7448680bb003e006c00c85070a02142c48a8909120a05a407887f30fea1fdc3e287c70f9221cc446886109b214dc4968797124a12fc2ca842d17ff15845b54bfd8e0224b25fdcbab0fe12fe633c805897ef23340f3881d8f9a207240bc8c7102d225e3a88b65112d2cee3148b3a97eb0fcc2dc4bf38cf21bd25e4c67d17912fc61bf8b7a96db1e6c5b64b5b96b623f25f3c2bd003e006416a82dd11ea23c459b81c70e2e24742f18631120a2f9c2048b4b9696228a5f7c7171722178c318862f123a24144928bed88122fae34a85c697d308e40d44be78bc606b40e38631123a24145f2c4090b952f8e15e80e110b61b2447a82d911e22f8c38b46c9912e216c409801f003a006459b8b99035a0dec38b85e317c623c40f28b3f123a186c3078615120a246449284330d9216ba59fc8e5003e006400b85c303a2003c0c38293052e0d1405c8515167d2f8e2f1801f00322e443188b3f12392f865b7874e97bf1a542f285c897bb10242744bdb86ee0ad25cfc1c70bb52e6e00f801d00322cdc17581ad0e2e178c5cf81e7173624125d3cba717312f662b18750972f0d6c5cc8b9697af12ac3794bd5882e17625e7cb6511110a2600e801b003203c41448bcf0fe52f4e12b807497a321d42cb87c711192e7e00e80190bc618c45cf4bcf91aa20925dec01f0032178c5de8bcd886612fc4924bcb8e1223d25e4c67f00b12f1e5868812978b232c3fcc8930ff1173e34f85ce978723743e3882b05412f0641388d9108123163e388c4977f23144638844977b1854317891d036a23c25ddc2a111f12ee63a884990e9d2ede38e8910976b0d8c1504baf85e20dfc498856311ce23941bd837d00ea005c1d387030dfe1c0427488f5123224241ff8bae976718bc4924bb185e21e6c38b88e7002e0d1c59b8293078a061c0f9823104fa18840d44baf852a0a4c05780b5034a067400a805907de2eb622883d497571f3c46b875097530d1c17283be974f239400b8b3705d6095c38b851112121c1448c860f0c520744007818705260a5c1a780b8974b1e644968ba38e0214444844ba1852216fa5cfc1e711e12e7640c83970f92211a5cdc42f11e210240e3891c97330bac15a4b978e0623d25cac7c910312e4e3418058972318745c7c3050e2d2e360c4821a91a723544694b8b8c1e17625c4c2f317012e1e17888e5002e2cdc5bd825703a2003c0c38293052e0d1428080b8963f2c7c46b4b858a0e24540b4890117070bc41bf82b49703071c15b4b7f8f222df617d871696f70b9415a4b798afe13ea5bbc27907892dd634585da96e70d2402c4b7185ce0ada5b7cb6510b52db6381892c96d70ffc27d4b698ece1a54387874f16cf230c5b2c8d911ad2d8e0d1829296c3171c59888c296bf068c5aec3f30b792d6e38f892c902323044084b598f362d5e178871696ab1c5c17d8b538a0223d45a8c70912112d3e59b88f5003a006c144832112020bc415b4b4d9692206a5a5c42f16931f2c43147fd8f6e1ff40834b478eae2d1643d88c711b92d0e17d87a50e2d2d0620b85dc90af230442b4b3f920a10242174b3d87fe177259dc70712312ce61a383c4966f0bac15b4b358e3224b2599c4170c361772598c8d911352cbe1fa84df05320d14596c34300b12cae43388cf109d2ca62de85bb090619ec02c4b278b7a16ec24183f6964712ac5914b258cb2190a591c25b00e92c8644d8b1f91b2204a58ec2a10b922c6e4168b19917222823dcc7b900012c5e06382a2962b06d41504b138b7e16e431481a68fbf1f7c3e9c0470f771eec3e94b118d1a17223dac7b500012c3e00080470f6a233c3e84b0d91b2209a585c89b0b8d2c261b4874e960711641ea47b980c21ee446887de96031f7c0304afd838e177216bc2d714e228b45848b01059e0b4415e89f313a61be437d8a6b1616298a16bc2d7147e2b84165870f0bc62bf42f986fb0b722a1c1f98b0285af2c2415e82cb05be0b8416b8a0d13de273c37c86fb147228c4585c1a301660a5a584c70f0bc62bf42f686050df616e454b83f315052c1e5168b0585be27ba581ca970bda2a6a580c2c50596284257fcafd15b22b8c2f28af095fb2bf456985ed15ad2bf62f385f915c1) (ReplayFast.packedGroup 6 0x1722441c2e507891efe34585c887b70f6c200842e8a7f011c3eb87bf110614fa602c0c718070d741514bfd8e3a26a25f9c53307ae138a5f7c6150f2e1c5a413c82711b21fc2050c099052d027e49a88e700ee027c0508b0e97d305a41cf47df8fbe01825f3c22704460e7a5f1c409097e1b344588b0b91b22c2a2c7c69f0b1d0d860b0836107392f8617f820697a3152c4d447d1835a17223dbc7d1008d1ed63db87b490cf193c32986f513791d4e3b7835f0ea50d4e467886686a30d4c0298350979b131c5f94bcb85da2dce0e3820486970d2c5b94bbd88fe11f42dc4bbb8d6607242ed4bb385da0aca59ac41f16692ec60868530975f12041fb4ba7883a2e942ec84fb0d661ac406c8074974b004c20e85d90bba1acc0e74ba3974629fc2838a7a9747142c28d8aa496db2db45d189f50bfa2a025d1c6090bf627fa5cdc6b30de52e5e546860315b92db65b68ad6971326f43b689c8970f16f448d4b8585b200e40784b77956614045504b6d950e180c5024b6b96d62a0c3018a0096d717a42f589f496b71c7455f4b558ef21db457b871915f12d461a38294969710542ec4b3f8c2e176a430c8b910c12cd635885d8924b193c2dc4905835a0a82478c36917b1163e1b1874e872b0c0438b429f9252163c1ca829e8f9f2d2c2e3429f857a039447680bb003e006438b85e30a32147c28e850d1212241448a890d0e121c1447a89190c42183c492891d097e1024219885b0f9e226c2e581ad053e2cfa43cc1ad056d1fce3e7887909d10e562c789290e221d7407288ed0176007c00c85190a3e14742868909120a245448687090e021c1447a892d12321e5c3c3879b124a24c448084bf166a1fcc2b18bd9123a235c3e7885b111222c4219842d0b2a18241ff839511e217640d1868b16a216ea5a9c7cf1136172a2c7c9290b1e23d407288ed0e1214644844b518c9e1b4a59dc56310e30d8c3a8458f967621c42c74b4f8ac62f64590cb4509d121de463887a90e72c840f348719676039447680bb003e00643ae85190a3e14743888909120a2454380892d0f2e1e1c3cd89251262240425f8563166a1d443f988d711ba24743e787c710b620ac219842d0c120ffc47885dd035a071c5dd458f81ca23b418087170176146428f851d1212241448a858f16d51f1646c88788b1f21cc43b87c50f9221c42c788f8967f2cdc47c4b3b81ca23b4286890c966b0d6c1b18b9911f1222e13481ea86e701841b9883d8fc622bc41e4885896216aa42ec1a30c4a16ea072c0e512521bdc5db46cb869e0d3436548198812171a3f3c1a30c4a19ac2dd47c385ee2dda365c67d00b11b2619c82928d8f01843e187e68adf1f8c3df88850add163e40c886117350a263aa839d0d8e1652072c58f018e23e405d8289057a039436486cb11ea0b644788b3b0e2d1b2e05d858f018e23e414482bd01ca1b245f3890117c61f3c46b889b01c2005c5cc8b370e2e0dec1bf893117de1b2c48a885d125a0d1c5d882930b46061c3a185b317d1217605d858f018e23e414482bd01ca1b245f3890117c61f3c07088d70d962e8c48a46cb97320dfc498837d06f60d6c473858917b21d8c496834717620a5409581788d931b2c3644825897e1652365c75d17322cdc1ad86cb12021e9c3cd87910f4a24544968931124a158c5ec88d70f9e22242ca8593097e14dc482851512111b2e12b81ad0e220af4070839105ba23c40e3891d0d9624543cc882512591b2e1c8835b0e221d74412892d0f2e1e1c49289310d2a158c5ec87f311ae237448287cf0f8e14544208889113e24242ca85c90e0a1b2c48c839b063e2d8a412c8e711ca005c38086ff1212246428a81a3007a0a5c149820709be02d411985c100b219e413f46c991ea0b545b6890089cf226c46c885a851302ec2c780c711f2222c144890109ce23d436489150a222d42364c2f10e2e178c5ed88fd003e006438487071212246428a86210c1e2414492891d097e1024219885b10ba1f3c3e2889b104a172c0d68b4e89cf163c06388f90176222c144890105e21c5c2f1801900362cd4078815b01c200745bd8b370d920d6c1bf837b035a1f3c4988bb111362fbc49688f103ce206c3e58863167e247430a861b124a24143b084e6966b007c00c87f70f9220644308b9b11ea1c5c38487070bc6242448c85150a2218844828bcd12290a26070828902d22454288890917962e9c5fe42898036006407887f70f9220644308b9b11ea0a2459a832116b5139e00f80191026206c3e787cb11ae218c3a884e7085d222e4458ba512292cd6197828891171d7447c8713111605a4480879b0f2224b4498870311ea2dec1ad8bd911ba1f1c43d8bae91171d7400d801901e21fc43e788d7111624043cd8791125a24c45cb8bd89117006400d80f10fea1f1c42287f10f9e235c15a875d06b60e645ec89310f0e0e14496832711f9163e48680bb0b1e0394445850112122f2c15e87170bc62cd4480850b120a14044848507122a038400f801b0032300c26c88730f8a217421984bf124a18bc30a88f1170e0b3447c4b358a02242415e82dd11e21c5c3148c0a9117141c280850b122a24244828b3512020b2416a888b11f223d41ad8b98966b1d7400f801b0f361e9459a488b8a0e245428089090a1624145a9893105920b7447c88f11712222c48e4b538eba)) (q (ReplayFast.packedGroup 6 0x1e6c59c4baf810e32ba5aac0371801134e0138bae89a31dfc5aa4425810e1342210c0370841108e01b842487f700dc211403f804e0fea018c031007d133e04384d28997021c26544cd810e133a140c087099902de01180b68173008c05c427d810a09f213dc08504f505f60428280807700c401d4083810605f201ec031007905e60418178964700dc59140db8066036a06ec03301b9074e01a81d2839f00d40e740df8066037a1fbc02707ed09fe042827e82f7020c0bd41d5806a07520e8c03503a10fe601383f887fb009c1fe41ab804a06aa0d4c0250351069e01281a69967020c66d48d988f22362658ccb3196134360b482d507310d6602b83588a4b16ac0bb85249a17235c3a74d098dda128437a4d0786b61d3a682cc2913ad340e1618b1691732f3c2ca48ab917222aa59ec1ad167934061828cd699ff230c5b28c20914f23544534cfd82460efa67dc3f10b8119be26385aa8cdb19b433780588fbb1f740304cf98dee2a7a67bc43108660f241f14245848e09141504cf58ad21d422b7c56f00c11f6602388870fb133ce2d486f499e31d8425f8c5d182933be12e820690bf031c16182a5186e13ba410c8c710be10c23ddc175078109ae13580470f762082428c8d110a133b63288a9899d71c0c50a4ce9982a339e46b86ce99cb2d146144ce3801e025418e8729043520f60d682a4836f06dc2e443758d2e1a64030883d06e9338623d868899bf1a7c3a64cdd8fe203ba66dc147024605e266cc62f0e2d335e314871690f7231c43d84ea98b71b3444dcc5b11352fe60d186c88d0f0fc42dc467b8cf62fe2342c68500ae1a1a42ac8cf10a9335637f8a9e99a7071c1594cd18bfa309a667c36906313336584874f19970d7c5164c7183960aea1c5c0c718e233121c4c38b00de0e22664c56d0ea1331e62e8b08998b031c2764cc3986a1d3a44fc5cd113e231c46e874e998309a41af8396997f03b4075816913fa00e453f4cbd8842127425586ee8ab3156c2ac80588aaf15542ab80589977055c1c64cb9897e1a342f786530d9932de14b8293026202e265ac37d019e0ad2659c7230e56297a658cac30e4a293a593cb27004e16f2657c47f099532b61638cab86ba0a82654c62f183d329e0da8b1c994b06d43e485c6994719dc55b4bd3806a2f4a64dc96100e9315631085c098a71c243838a94984b054c27d47dd919e1f7246cc3d108bd224655f86cb8a2a29f2071c91b0d962872024cbfd1352271464c8541135a038c4de80490eba1df44cc86ff0e0626c44c6862116f9012607189bd135232642a089ad138a31a402489b50a66146428a8985133a315420489c50e4627242b188d90f4a26640b48593111a2244463889310f62384277870317b221c405d8c251319236604380850dea314c2b1866b13721a7c5908c14914309a436b40e3809226d464c8515133a17bc6348409135215044d684bf0a3226144e287790a66038c2f784091936171a071c89b1142236445c888910b621f421884ed01c6165a64dc68d193501260248ca18e4e26a243ac8c710e901265fe89c50092183c629404997fa31a44d48049009a14cc650875d0b4226b42af8519130a328c3c687a5139226642b181690b26224444988e10ea20d7c4ca4ca197fa32846514899918e2262651c04d00962ff434489c50092328c2af84db0b72314a651cca31351328638b89c51352021c04286f30d5e272465089ad1947150464e4ca198d2021404386f30d162714024804d0b12158c3b1855f0e9a146438188dd130a263446382eb10f630a44c84c9f90ee13a2634cbfd18d1324646e87f5918e1fd261acc9111bd218e61a886298d331a44e089a50092013428085070abd26563958994993b1c044d04c9b8e4e26e264ccc331341325e463885e992b20ac1514c93815e0a52418c84d1061324658c85c6991f152c62c4c8d834607f2645c0391311322627485c7190f2c6443e4c85916e211a641c8c50e1d320630785da916f22e445b4c7f8cee021c042879718fb188437a4c7b8346184c2de4c7986be1d3a63bc695081231d6590874c98e7031c1648c2906c631c661b82a29673021404182fb16711f863f0806098df18342dc4c6d8c161c3a635c893112131a64d486f7138a152c633c6fb134117461f785b90ba20f52632c7031389318e0b48c2918be164a630c791010a020c1bf82f10785317e3e2888898bb1b3446bc8d718b723644584c598dee271262bc6f7138131563108c538dfe26c2628c68d0b8d1f2e3e58890989f02bc14c4c4d85c2140c4c2430d861a02cc18847c991421f2441682a0989718543794c498d161d323e3c89f0f8e23743a64c4782d2164a622c1b50b91310e25f859098831dbc1b18bc310e130fe46e882b918e20aa61ec8dd1877231c44f4c39809223ac06880d701711f2e60487cb117530de43f8c35912620ba619c701138930c62f1860f0c4226d44de81b5185f09a40f44c2d8e122632615c2eb132130a606384ea984f09a43674c2586b62e644c84c2385e62dca610c68f0e992cee3b88b3a98232ff46084c1f85fe1c5a60ec1cb0bc1306e0e585dc904b05a4412484b91c60e643e6c7cd109530662048c178d3e171a60ac5630e99304e0b4803905ba03c2608c6ff1389303e25f87790dad30361758292981712fc3664c098f0a12fc36b4c078d3e) (q (ReplayFast.packedGroup 6 0x15162a289a9122537e603f80790866266a6fbc5510aaa15144d4890b0696298a489c9130aad37d61eb8dd09be709dc1e04df184ee1bc263ac69b080a31d26f7c5f913fd37b62a289129bcb0b4c6f24deb987620622bcc57b0af236025c9c07f00fa1b521b5c36b0d3a1d3a340c681172537a63388025004e16fa6f3c71d154537961af8de31a8e1d426f1c3211ab5378616e8db69b8b12fc6218d630b2a14f46e2426f84ca1b5a111c1e903ce088c1374ddf85ba05a41ce4ddd836217226edc3d108f20fe26d9c35f1b6537663088bf49baf10242154dd5881213ba6c6c18f1b19374e38e8ac288031004274412182ce04842c94dd18132138a6e7c5bb0b7e189c1fb4c358d4e101c61a8bfe9b9b099433386ce9a3701fc68d4dcb8f8a216a6e4c35f1a830c846a04dc786be1d426e2c15f0fbd370e25f8d7e9b8319ac2dc4dbf8c1a19dc2dd4d0d86be20261908d0c823f12fc621811f0b29195625d86550d991f5e01c842e82d705ac3eb880888df165423785929b7b1fa44214d6b807210c46b584329a5b00bc0148d2d12a52f563088bd49ae335c45804dbb8d3a34ca6dcc36d06d62c026dbc35f1b6b0c9c6d9c169073136c64c68009001a002c43f4daf8a6e2a426d6c00b117d358e29d8d629b5718845ab4da98d3e2b8a403c807160205ac25985948037140428c89d88033006c00c80e501d9369e4eb850d151d36961f985c0811b02342754da394461a5450f4da194421a3c5114d9f8ac613aa6cecac70d3e2b226cdcacb0d1e2b226cccbc30e9d365e0c582189b2b29dc1ae8a449b2736440e584fb0afa36026c8c1cb083e36026c7c07900fa07aa6c6c3d70b7d362e4c2850d1349362634a8a6c9b0f2b5c3478ad49b0b29bc3478a709b07031c4e54d81801a002401a4d7f807210ca6bec60d0b7535ee33084bd0d9935e635585d89aef1a3c58447e58fca238a6bac60f0c4235ce5638695159535c629c85350fa535be30785bc9adb14d46b14d6b8792103a6b4c4bf0d1e1b326b3c9b312d61f7a6b2c1b303621ee26b1c4b90b2135862de85b90472069a6afc68f157935765de84ca9ab709a41cb4d5981a20ad20bfc1eb03d205fc0de4d5784d224da6aac1b5180d354e53082f1145d354657484bf1509353e1eb818f0b7935360e78d4b8026061c5934d4997b234346a3c7cd11c535162048c889a870da458a4d4184d20b4c1cb4d3f8c1e189c5414d3d86d20a8a69dc40914f934e625584209a6f19dc2dc4d3587de0f52699c25f0da934c61b6836b0fbd34be30a87169a5b12fc2184d2b80fe01ec2ca4c9b9352326a497c269125d34a641882a09a4f0bd438b4d2582d61f0440443e1805e123c1f08d2380022162162c2c5059e0b6c50642c593da0b144f74d2195862ad468fc563154534761ae8327072d346e25e84b70fbd346605a83450529345e06384ee9a2b28f432c8a38829b05340bc4d138cf601641fa85be9a23095412c818c9a1f07242f04ce98c2e176266dc4a9094a0f52665c9e513c232bc4ea4cbd893e10924bacb6912e92fae1af836914592da63a8897119952606577865915b925f64b88a3f184228f24bcc68d0c8525d65238871145525464a88ae90cb22b5a4b8c3690ea125b625f8039086125a6037858692cb0094011829692c3055406d495d986e0a924acc5fd0c0e2b62018c081006125564aa89ef0592272a4aac2dd058e273a4a8c6530cbe2b524a6c9db018e28d24a4c0d7056925060078940928b00dc01a85e0928302bc49ec297052a08dc0d4493986ba0b1c1cb493782d20b741cf492f86ba0b1c0da82a117820e5a48fc5ed16d123fe3b18c1491d317945f54015924e0052472c90f12712356485893691a3240c47248cf91f62352463c92f11a1230648b88ce917f24ac46348af92662302449c923117d221e48388ae90ff23dc449486991de221a426c91f10fd20fe48d8868906f23cc426483391fe20fa407c913106d202e475883280eb23a44074017802e202a018c021006100ee010803a807b008401e400d801a01d2005c00b00e900260048074802b25d400a493992ba005249bc959002923964a8801491ab252400a48d192fa0052467c9650029231e4bc80149183260400a48bf92e20052457c9550029224e4a28014910f24f400a487f92da0052434c969002921364a08014907f253400a483792c20052419c9390029203e49b801480d701ac00a406980d2005201bc037002900d601a80149017239400a406d80da0052019c0330029011e41f8046800320fc0004061910e01823ebc8af0fad1f0645787c08f7b23043de47ed91821fb2401c8d110d11fee467880e811f231c047418591aa06123f4c8d510651f9642688368fc721343fd47db912621fa385c8bf0e1506164058184828b200c0a2408f8fd2023a030c7e500c11f5e3f18060808f1f6c02347d58faa011a3e0c7d7008d00063e080008f7b1ef40004cb98ec633a2597c027165d0dd634a837498630b1c6184ba7801a2e9a5d2c00d174932d601b8cbc995f1de465c40e38cee038a2c7c76b0b1d10461778cb484df01f4137426d80fa09b20b5c07b02d505b603d816c814b006c0524195803a06520ddc02d037506f601681bc881f00bc20843e1805e103a00fc01f07c10f8e00f83e2814f006c05344c180fe1302600c2fb0d912fe617b8bf89673) (ReplayFast.packedGroup 6 0x8e126827e8043001c0028003004622fc0108025118e1d7c71f8932804b001c0028003004622fc0108027004a013c49386770b7d013e3b38e60804700840718007000a000c027801511de008c17888f28047001c0028003009e03d44778de9004621fc010875d0e2e335c2f18627106e221448348f39cc6240a442c923000e00140018015109a1d7444289170eda3982442c68d000e0014001851d1c92141c43480a3121e0b6401c840918a2322445185610ff22d246f680f10862056c44248ef800e0014001804f002a03d40718021118e23ec3bd87610ef218a44688933122e0bc428e837f0a0e0acc15a838583a201bc06d404f804e009431085bc8043009c01288f312562e1c01089270cee3152010c00700060014479892b01ea21345c38de91246009c01286c50d1a013c2e0864f11de1c5c3cd890300420e1441b48ef804a009c02785c10c9e2e1c6f48923000e000c00288f3125603d4426868d01c60bcc178883712060e162f88269070a1b3a027c8f3125603d45c38de91246001c0018005109a1a340718027004a178c3148837009e0bc44818269070a23bc367404f800a23cc49580f5009e18a44858627120e001c00185e3170e37a4491884d01c60adc05d8023192a1434487840918a235be64384ec992b054c0038005000621fc70a80da870b0014001800711e624ac011887f05a603d4027835b170e37a4491884d0d1a038c45888bd16ca1f346f18833070a1d3c499490b84ae074207ac027004a35ba027c027004a16f45c38de91246001c0018005109a013c479892b0c52189c07a883685eb139c62840f59206241c2f180e301ea1c5415940f5800a000c003802310fe0b4c13480e3035a03d417a8869007207a44098b31180e398207ac0e3056a02ec07a890f0812384207ac0050006001c011887f05a61434280850710d2242c48b8039014605a40f48b850ff2206a027cb8701c623cc495804f000a000c178879b05660ad466b87170c1e0744037824b078603d406d850702f12e1e0028003000e23cc49580231c3e21fa011c0e300460094175829691f7009c01285bc91e7009c01285bf0e1a008c479873f053238e2479c007000a000c71a48ef8c9e16fa475c1d10575203e173829681c723ac0118007000a000c012854b11ee325445f88ef124e2e1c48d829911f623cc40780e31c6923ee0038003000a38844268b871236399447d8c95117e397c7278e190e1e230c5868b149c432e1c48d88ef124e009c012860d0b79386600380050006325445f8e4112061ddc3b58e61118d2e1e00380050006325471b48ef9cbe001c0028003192a22fc72089030f022e1c38788ef122e23ec2a588f71cca230c58682a30046009414b8299063e23343e6839704d223cc17e8869018e239427e890b000e00140018c951c6523be00380050006325445f8e4112061e047328e5f0a9623dc0118025170e0a5c14c870f063e23343e68397073209a40b488f305fa23ba64ac0070006001464a89331c9a001c00180051c3223942808e209c3338642b18e23122d386672089030eca23ec1b18007000600142a588f70046009414b830110d20a6418f8e5f10e2237447188770f9a0e640b489170a0e30a44874c958a9623dc0118025052e1c5401385bd1236325448b85110e0a242a64ac8fb1cbe008c012854b11ee0a5c70c890f000e000c002830110d2031c7338c95108a0a6418f8e41120605a41cc877d0e32231a733ce41120623ec003800500060d7439288329c33001c00180050a021c6470c890a9ccb000c003800511f63904481835d10660d8c39289329cc71dbc730c7191265397e2a588f7057a259272ec2691cb712fc36a4e598c32176a72bc56b080a13a272ac68f0e9d38be71787508a97000c00280070a96387a70ac5011c29152e003800500061c242a54e5381da209c1524e51839e1782351c6a30fb9393e01380250bc616f21b8c37101860a8a407c027004a18942e0454b91aa203c01380230a96138a41cc7c1107138e60038005000638e445f4e41800600140038e411c9b231c725c71d101d392600380050006144446a43a1852e0e8414c4e478796112a4aec1ad12b9391641882a48197032c2754b878bc6009c01285f9170d390e2048cc49c83008c01286f712561c0c47b82fb052d38fe391880e9c7b0db467a411d873a04741cb4e3b8df2246a63ac56b18e938e637e887e9c6f1be445f4e358dee231a719c6fb117d38c61b782450e9d38be5dc856e9c5b2d244244e2b8bb201462ee86b3039d00860288021004a38a61018207049609fa713c7110b55389613489389c471444710c7011215387e38188c69c3b10246284e1b97ba317c6214e198e02231a70bc65f00293856384890a8ceb19d433980589c2702cc14a4e1189da321c2e54e0f881217dc01c85cb09cf139c2184393836a031c20485f70072331443e8881172a1f8c41881e901de0e4c1534dcb9b9610c2706c34d069e0162705c0c713d538263818afa925f0c9c4974e07834616ea199c2690c0e1b520b1c33302c60e7a00fc467003d38160d186750ce60a4c14b813100b123064d6800b00122302701c2eb0565050e01787d30285380644d86ce828712540a18b009bff071c17982029b571e946d54b2d9a322cb26fec5b30b6a121a6fdc00b001a00ca489c3f518dd)))) (q (q (ReplayFast.packedGroup 6 0x1084008801307de036c59b8d60844f050c2f1898902c626d460889b10a2a267430489bd1896272414e847300ca019c113868b1716176c0e780130a021082239ce7f135a158c75342279312050c0b189b50a2a267430489bd1896272473f89ad0ec61d3446e88770a3214044c28c291349058e2fa85f7138214544ce414398ae262460889b10e5e39fc4d680650096013428c89850a0226940b189b50c1e089c1ff85dd0bb21a2c23983ef028626440e781870b76191c3448c4b1392158c35acce511fd050e60889b10c1e176434585dd035a39fc4d68515133a14644c2803909aa306c4058089028627243b18ead0ac623fc4de88dd11c2238c6d587f5102e31ac3e6899902d20b7438180f10b26079c5f387ee8287312c63089bd13320b740a14473982226c44c48163136a183c11383ff0bb21a2c2ee8501134a14544ce872f1cfe26b4032804b009a16e42de8187039e20844de868919e21ad44e442279312058c4da8c111362183c28089a51cfe26b428a899d0a32261401c8227137a312c4e4856308e610bc1eb85bd031e20844c882cd1a2e21f443b8b9511ba079c47f8b75835a2dd2410cc111362183c2dc8519130a019403180671b56266441086d90e2e0bac730482185ba39fc4d68169182226c430785bd031e14544ce80390092176c0d681e709c6206c04c87f901e111ce73f89ad0ac639ea113c98902c626d460889b10c1e14044d28e7f135a14544ce8519130a00e4032806300ce1de425f843110b6325c5b288b511421b344cc868b1716176c210801100260fbc06d81cf1ac22e64630835b17b227220b1c501134a39fc4d68515133a14644c280390812089c4de84bf1042058a113cc11136214544ce8501134a102428c8985010e0214310822713321e946d587170de6264415e868b036a031c2e682439c8a2292113cc111362188428a899d081214644c28039009239fc4d68087010a05a416e822713921e3438b86f30d16171c45187f90e063aa4615898c844f39fc4d682dd02d2102401c85631be9058e73f89ad097e1de445a86cd1cfe26b465786951d3626e20a1ce7f135a12fc3bc803900ee239c0b48269114222d445d88bd102e325c63587cd03d207ac6bf84310b2e16541cf839d02c6090c113847302853ab673f89ad0a2a26746788ea69d5721146dbcdb7132b265464d4ea981de031c753c501134920e60c481a8866b20e419a4ea58166138a751c1bf05653a864e4806500c6019c74fc72319353a7638c89c884d714f413547ef9cfe26b403b88e70a7614f43e087ef0149312e3c68c4a9d371c844e44b3f8d5e2cfa74cc2a5178e079a74bcc3d0ea937d63f987f110b603c46fa842e9d2b26e43938c9a9d270894114839e9d23061c0d44e8f8cc61eda685c831176921ee43d88dc99a31a3c6858cd09d1b0f4c1fd428986c61dc444088770f9a223446e82889d1722242ca4e898ac62c5c61b8d169d0f37ac46e4e859ce2268428c89849d072ff462c4e81801e045a73fce7113422ff44e2851118ad099e303898884c309841334c4b810e02143578c4a9cfb183c38b4e7b8fe6216a73cc0c50ada13aa73bc2ed19a539d60ce82989ce71824445c03905ba222a492c3d7124939c65fe8c3286630cc41cb448d891a12643664afd8c262bf2737cc2d134139b61b18b169cd70a5c04889329cd308941cb41f7857607dc15a4e679632237c47f4e658bde302a731c5ef1a8939863818db09cbf1bf46d8436f86de1a743aa4e4f8f8a395a647c1ad0bb926a664789a89c930d6c3a84e418e3a326a5c6c37705ca014c71f812502560c741dd872904922e341494e3f85ca0a5271dc2790dd938e63178e3785e61c5a71ac7670e9938ce5158a5f1aaa295a711c2b712160ad2710c13309a6387e00880b89b7b0d7449c8dbd062d385614b82930262385219fc33f0682016270cc297052616ec2de81310906385611d80589c1b1bfc51c4e05890a04d402c41238a621cac0a38123022d37fe27185b7053137ee30c8ded838a176a6f4c7911721378e4c8800b001200344674d939b2229d43b58afa9b231d7c3bb8a769b03176c2ec8413039600da434c9850016003400488688a6b12f429a80ea9a27059c29c8592996f054c06d4c95991a0a8415181b5018e2782646cb1515512cb622084d284cf099c3ef400380062cb25ffc0031c1915e600185789793000c6fd468180061a0233ac0030ce92e1e0018e049653000c6c84b1380063602587c0031b2525960018d1280d7000c0354069800601a2019c003006501b6001806c806b000c01a4037800600da4a2c0031289156600185588cf7000c33d45578006155a336c0030cd924ce0018cb69257000c5e4434b80060d2a493c0031651248e0018b1280b3000c02c491b846609fa48bc127022d23de00188f687570d1c1d5812b0529243e09583c0920f0bdc64648f78d161a544a2884c8a970a5414c82ff0351064e25f8cc68323158c63940f58df220fa075c5630b21038e0c98191161d008606380ea800f053c06d40058c322e7a001c007000a000c07a80e30a9623dc17580209207036415d48fb8ad62ffa479c24b078523be0a483c290f302ec43c4885898a1baa43fc0bb06b60ad2010c8bf004238ea07ac02112360014001800712ca1c1c43f404f8f361c5a013c61d1bfd009609e813f0ea1) (ReplayFast.packedGroup 6 0x16e42f1862b0c463a943878989137a2614466826902d21f341cf831f0e861c643d9413d8092267427f89a51cfe26b43c183610cca26f434c89b880ef30444d88049133a39fc4d685150c4e058c17589a10e2e2624285851f0eba26944c2816900ee223444a88770f9a1c044e28c7f0f0e26f44e482691b3e21fc6ef409f801e067449940779cfe26b4032806300ce01dc2c9853710cd01de73f89ad0ac63a82024cc11136239fc4d6806500c6019c04f89990b9a0d845fe89c50efa3a0c4e08621100e16ec3c6818f1392012403b8991010e26340b182eb131204f40b482dd00723aac290c7f5102e03bc43c81e6827b3a0c74289c0810f2ff4632407797fa2714032806300ce39845fe89c5193a027c4cc8e831382058c4c482c700ee23743fa8e7f135a14644c2816900723aa203bcbfd138a3a0c4e085cd06c2201c3c689c9010a021c60889b10c421bbc3458e7f135a027c4cc877d00ca018c0338c791329012674189c117fa2714381898d02c626242fb89b5193a3a0c4e08c11136217341b086210b7606740b18bfd138a201c3c689c9013e266403b842700ca019c1f78501084201240e785dc813f01dc2138c11136239fc4d6806500ce01343df813d013e0fdc473864f06c219944de89b90d7e12fc28089a5084214845c585ef1369239e3df8c111362021c04285cd0c421e9437a45cd80ca018c03389bd194226e42e688679c822712360cb6f1afd17363298142813f17343df806500c6019c04f87a50f3626f44e28c2b0285027e009813d182226c43df807700ca012c033880710ce027c360860f0e2e16ec17d8b91034d027e1e8801300ca012c04f864c90cf39fc4d687bf100e26f425f8c11136201dc1e7813d07ae019403386bf171626d443385ef085610cc20489a50a1a3404645898490cf26e473f89ad137a325c45a8bfd195e2712403cc111362021c0428c7c827b1efc3c88087010a04f438c8721138a26e44338142827b1efc60889b10c421c644de89c50286194c09e47bf9d06270203bcc11136201dc2dc85cd86c2012c026866517fa1a220f5c03905ba07aa290c9bd1cfe26b44e48b890d1e317434b44758b720d8423a421998ce270204fc729043101de29089c1013e01dc4d244758cca1c643444077982226c430789b50bc618844de8629131201dc750413d8e4226e203bc4091cfe26b425f893500ee239c3b685630d2a2c2c44488b110b6047c2ca86d50d9a10c4215825f04d2099423a803903b61f4c2e68807163204f446f87548a4339fc04f842700ca018c033870d0a42149c4d48ea51cbd1a6674e86978ac63082332cc111362193c3388c4c87b3158c113c4ef01a32d145ec409f982226c404f89bd0c42189430689c113120d8411382bd05b60b8c167898d130a264406883dd0b7e061c7114227813e26f41b08c11136218844e0860d136a18944c485e300ca089c4c685bf033a07441ec84e518d219942718c668ccb02cc63343dd81a20ba415b43d9982226c41b085bf031e27044c2803907ba06d41ec899087bb0d84043808503ce204c5ca8b3111921c3c3ae87bf0de10f664c28039138239fc4d684e518d2109c1ec89990f0605a462588cb0ff203c404c84e30a510f6601c8e7f135a0b9415b82b301760d6c1bf89c90ed21c3c46488c311962e544308b650ff2079c3a7875101de17142c68430844f027c4de8c111362188411340b7801e02da1b0cc111362193c33b8c4c813f178c60889b117ce2704314860f0a02268404f8845111a22d46168501134226d44c48c11136239fc4d6806506c226441ee82eb0a1a31840ce81d11c460acc61c835b052a0c7c1ec89990f0a356a1b0ce7f135a14044d08c11136212fc49a807711ce06d42868985059a00e41b08999167227140a187790cca199c29b864f1886165c2df813f02ca063c3e981e710362d24218840716021a646994361859a39fc4d6893500ee239c3c2826902d2228436a83610b2e3a4c34b86991ae1027e5f389c10a0230444d886291cde027c1eec9a1131213946c582dd13320f6659c8c32813f178c5f389c1182226c4314860f09ca14047378c97102e1fd473f89ad134226d44c484bf186226446c582eb0a1a00e46bf83dd07b231840c7819d03d6079c7118265036202ec04f80ec98c324cc735800f1c4530c660889b10c1e26d431489890bc606d42868985007230c40f38999031e2ce42df89c50c9e050a5f3c5e300ca018c0338be7118a397c73f89ad0efe312c4cc870f057a30444d886fb1342140c4c282e31312068c2df82930c9e0d1c626c1431389312e3878c4d18cd2f9e5f3806500c6019c5fe89c51857194c74a4be7916a39fc4d6877f097e178c0a186cd138a1c6c4dc868f1d39050e0a18c9c97c318845a148218c1235a2405c3271c49050e37b89c10286019c03280631cc2058e60889b10c52021404081628fdf02cc239c2fd052d089e37e89c082c7068c5f0414398ae26240a18163136a178c60889b10a2a267430489bd1896272411389911b562664024ce7f135a1d8c28a898900ca018c03385190a0226144d282dd02d2158c23981cb009210842ec868b0e9a238c3e68db68093262460889b10a2a26744c28039134a012473f89ad00c600441f780db1ac2138c5cc809906b603c46488bd888e7140428c8c111362145403180670bba)) (q (ReplayFast.packedGroup 6 0x3ac63118bf49d5f229c44e46a183661a842e44e7f801639fa6c8c37b078511de6c88a730eca2be21f2c3e5088e11dc1ea4d9780b2364c6cb4999832e2662756c0d509f53aae1eb8c7a924b22dc43086cd124a10aa754c6130bb53a9e12b81ce9d4b03341894ea194123a764f48af312da2b3a741ce830c8539663578e589d37107401b4e978c26177274ac0d906fa0aea736c41f06fa0dec7364b8185da2e02746c34b0e853a163b98af49d070f5c22483d49cff002400688ae9ce3035c27d427584ea0872737c37d00ca0b941bd8935056d39b60058e049cd31ae435b89349cc31ac435989349cbf1bcc375823504f5387633d86ee9c331abc3ca875a9c2b0b9c6694e05883a107c004803691cb0034004800b11c937ee1738b80933b194c4ce4df5839a2ca427d4bbf8c0e2efc69c427f840a080c118827e91cf0b9c4734de1926602e402981a8978b0b8c01c870f178a03b25fbc2e300722fdc3874ddf846209f26dbc49d084136d613d8cb49b67067414b4daf834a32742df4bbf977e1c3a6d6cae7141628a463d8adc8d4b092c13e46a38d4a1a8a403c69f100d365e05882949b270d141a180589b170b9c64e4d719ae2274c16589ce9ae30b841688a2c9ad308bc10e4d67839a0aca6b2c71d1a4134e63c28d389ab706642de47c78d3e1f1c6034d3984d2377a686c5db1a72177267fc2e51a3133960398d110bc2176c3088420867b072c0df863886770cf419d8058976b184403b430d85260c3414c4229845239a20d7c2c7035e2ed2661c6f91439328637f8703143901260248e04993b012470a4c9980923862001c04900052ffe0248bfe8af301242bc468180921a0233ac0490ce92e1e0248b86965301245944b0f80922c3a4b2c04912c9002e024800a80130124004400d809200322acc0490ab119ee024867a8cdb01243364ba780922e9a495c04912550d2e024834a965f012459749278092249a01dc049007500f6024803c9647012459140598092016230bc6170d6210542ef4c91809215342a4805899170b843874c878e32374a63fc237035531f6024800d1b5931a625484ad1839319e02485590d11319602481a31c0e16f42418e1498bb2bd41b18a7098b328dc0da8ac698af09a40f48817108a1732626c3630545312e34a85ef19850cfe024833e987308dc619c13506a930c611d82390535219e02482b70bba219c2ed4c2d985a1dcc3ba8aca985b2b343bc8af098571dcc3bb8a7098230d8c1b48a7518022972259c407096610c25fec259039d2f9e271850f07f12f7e024854f0aa601625e9c705153d2f460078b3705d6024449e4bc98d2a3a5c5ef4bb38ede2e261b1875496df364c57b4b4b8e0228525a0c8a30fb6158c5ee4b39836a17dc2e54b138812099c585cc8709dd272625183d308b9271630e85da8377076411f81ba8c3f187c5a049c181ae0aea4dec1991a2126e600880da931b053c4c649b58c1a176a4d8c6110bb526b634f8a209323055c4c849a984ee0f124d2c1570b55155e02486ed0dd609dc263855706961d0a4d0c0d500d10aa61b482a8933b22dc36741c383862eca4ccc1c1040526560e685da932315cc6d8498d812a045a4c4c2c906ba1a624c2c5e90bca2a1a49ac04900122f2248ecdaf1569244e0d6825d03fd239e0e182b291a30124005800d0012231a433c15316451af612c80638092018a35dc2c91cd91a5e3b6869681c71aec03986bc803b00740714393858e0e4a405c02d1ac9201e2f98d448f7f1dc46f047b38ee236ca34cc77d1b6905ae03d816a8ccb24746b345cd8ef6202a23ac67912250cce3c0833287c31dc46864361879a0f82133c5ef1c39058e34f874e82871acc6fd401f8796007a09ec2511b2d021e2518e8c810b01240058009001a2132040c0490016002400688d080ef2d2c0334007812a001a033c04900120034005894480cb01245e9406380162c4a026cafb1b3e2ac2024c06700ca018c02480871b61012e1f984e2809301344e08049133a01dc4c4804b05c6261428b8c6680ef012c15e8049133a30444d880850102068c3158206809b30444d88049133a189c02689991672050a026c1631312012c03b82c71321012e024899d009604f44cc8b390b99012e02589c10bc639fc4d68c11136201244ce8623137a1dfc38788c316ca013438c8c5884330b941bf82b2809b270460889b10092267430889b51cfe26b431189bd0efe272434a82190f66269434b88ff13721c6c4e2404b938201244ce8c111362012c4e487bf1cfe26b440389a50ac61da460889b10b72099c1b086650e1e26f467f89b88097270460889b10096013434c84748287050c4e2480798ce1ece02484ff13390a261b482a0827b30444d88049133a39fc4d6813d11ba23143d98289100e2702144c077027a237446287b30092267428589a50286147c4e282891309201e3c1870f0f7e099e60889b10b7216f41b081a304ce26f23d9c049133a30444d88e7f135a178c31389c10f061c3a34cc049133a30443df89b0827b1a643d989c51ce204f44d047bf87e6319a3d9c69918ad050e0a1864f0092267460889b10b721c041f989a0851330444d889911cfe26b463f89bd1d3a031c0b485630512367a34cc06500c6019c7208049133a173628a8c98827b30444d88049133a0fcc73f89ad13821e0c1c88bd1027a) (q (ReplayFast.packedGroup 6 0x18546ed890b1eda14c27a7c7231e262f9c1c6825b04ae18dc7a78f710ae2144403984370bc211043194437886e3dba7b8c0730b0e3dc427f8f758a0218ca7b9c70314453dc627985e09e9f2f9c391838d0c6e093412d80731ed23cee2cc859b0de1330e7a78dc697cf01c479d46378e463c4c01f835b00e601bc12d8257049a236429884410c6e2f9c661851109fa18cc7b785e09987236429884410bc63b7466185010a321c4438a8cb3078a049c08b8011084217847738efb1e7239de78888dc99871104319863b198639dc57b4be788820e247b68be69edf0f3c2104f6d8a02146438a8f6b856e37ee04a80da97cf18cc31d85e1079e00dc04a8dfb1da918de789806f01ee1104126825704b601cc5f38f6b0a223cdc3d4847d0b520fe400883cf022e178409386370f863b527b5cf670de20ea438883a7052a3b525f3cf13049a095c12d80730e4600fc1c48f690a222f9c76a4f5595da1a7c5724be780de144c27e851108822f9c00883cf01b617845b8863697cf01bc07b806b17ce044402b8f531ea93da67b386f10e221eba767cecf14e21df45654f67887e11f426540f58ae603d2728c61d1ca103d6006800901ea31f27b2c1b516213d8e3b48aca9ec32bd4568877f15f13d7e3cf86f09d0b3a1457c876115e103de04980f69ebb2bcc53a8785159d3b7676e8afb15e61db45674f5b80de01cc27a85869eb310fc23e83fc9eaf093412d8d93074e11f43784f55822e26340498b7103520a627a9c05500ae0d5201fc72b007d3bfe57d8af30ede29d2661c6f71dfd00fe01f8f3b0016094c0328cc30b6a06327a5ca8b15da2b945588af313d22c4c5214e858ebe3a12589c0c716253cf63818a249e77055c0a88f3b0a61330e393844119853cc638e8ebc99873d2c01f88d90e4601bc79e8013001e0fe402a81170a623cc46618f518a0214442c34f4f9a8e1efa7a6c71d1e19330e38e8cc30c6d3d2e12d8f4b086e343a7a5c03f11b2096c0378013001e0fe402a81170a62343c7a4c4f308413d0e4a88f4315b5225e44b85af14a62b5c51c8ad5158a2a0434781929e8f1bfc57d4f458ec23b627a1caed0ca22bca796cf2d15c93d064ff8ad315aa28e40b18f3f987a355279ec03f1e2616d47988f3b8e4e236279cc7510e9e3bb434a8eee9e6f1ea43784f319e623cd60ab81510a613cc6005806504a6063201fc441007d3cbe38e8ef69e4b1c7476a40f7824a045a01fc0710e5601cc391838f071a00fc79285b507ea3c7438e80f69c37188470d40f78e4e01c4039838f18d20e347988f2f01ee144470dcee7067b1c0c13aca1f142e286c5148a2314262d0470d40f78c720cf413a82ed056e03dc01e4f33894e1bc2798c07100e60e3c634838d0a0600f4797850104eb18e419e82ed031a09d40fe4f2f8c423b5676a8ec38e063b0a78acf0115f23c5457d4f2d96ca058a634c07300e2003c39381cb031a31a410e8053022e14c425184a718393c96038872b00e61c8c1c7838d007e004c007835b07f2015402b847908fa045c29887270e3a15842be8573095a31a410e8f251e5a3b9c31a8ca1037e065c0c64f2d87521e9437883a309be3cae14a8ef697cb2acc5738be515193ca650d876314513c9e57d8aed0f8e2b92792c5e31e0a3c043a88ebb11ba30ec37c8c189137226c6574e1b943e285c5108267142500fe009803f0b6a386c2298f239b9e3c7a78cc6f715e53c5e62c89fc9c3700fc2da872b00e601c40098723071e3c5c78f86211b9e015c78c85610afa15cc393821d031a06b438e86270c42178c7738edd1dc6386c3808f2195321f1c54b4e1b9c362aca78fc71d1d8d3c766c98f1b85ca0a4a78cc0710026003c393853101c6045c02a83f7086e10fc2574f178b6a01cc00987270c22072c1fb818d00ae087278ac77515a100fe0098441007d3c4e38e8ecc9b3b3674788cc3b1e1f1bfc60c4f0d9df62bea6cec8dd0ea21d5c3b18d9c98332b545538ad318322a0275ecebb075b1bdc75e43a9875a0ea43784f019e163c0457b4f0b8ebe1da45674b6f85f2384a23bc47716dd3bde6508ef69b5336a45754f0995aa1a7c5694f078df62a82782caf91e071bdc57d4f018ec62b3277fc6ff15b13bf613d87af0de13b9e5458ee715e53bee37f8adc9df31bfc56b4ef795b61c1c5134ef595f63bce5588563159d3bc637f8ed19da22a9a777cac70ac62aa2776caf5155a158c5654eeb88122aaa774cd471a713b9e57d8ab115da2b3c5728b4104cd3b965568c8995ea2b845748edf0d3e322270dcad1151a2a8457385371c353b8e57a8ae10f8e2ba2770c9dd1996278a76fcae108122a1a76ecedb15ea1d8c5654edb8ec21de45684ed995ea1d945384ec79d8e3b5e37b870115393b5657b86fd144d3b4e55785631599330e0cb8cc29da3158c5624ecd9d9a2f4e5e98ada9d9f1dec3bc8a689d9b1bfc3808a949d971c045474ec9945e28fc51e8a3b195e28da763caf71d8b1bec54f4ec38dee2892760cc2d15e62bdc3bf8ace9d7f3af457b4cc39d761bf46614ebd8df22b6a75dcad90dfe2bda75cc43d08fa0fda75bc6f718f93ad637f883e9cef1c8c57d872715da2bcc3478a8b0ece39dc46e88c50c0a1d9c38786f90dfa0af456d8a270c26319273bc72b14ba1c8c57d874f161231e41ad8a431cee29d21abc05500ae0d5a759c7031451) (ReplayFast.packedGroup 6 0x29d2681cab1144e290c68189e88eef1ddc539877d15991dde3ba877714d1094e57c8aeb140e2b8c578825314813e165148a23143e284c7b68a16965b136c5964f8391fe293277fceff1ed62b2c3b78a689ed71db43b88a709dff2b4457a878514ed3ace5e78c429857151c02c403f9d6616d401f8481185600441f787230e3a3c7c30786291ed63ada76cced91dfd3dae7af855f1ed60e24175851d18c13dd67c0870115162ac45728af31eda2bea7b5c3a11b2602e417c82929ebf04cc09a8298985700fc26d8c2a9eb7293406389d09e472bb45458ab115ca099c5794c2b9d6616d401f84811e452efe1708bbe8f031e046158af10ef629ca7abc29b1d6d1e0653a8af70f022bca7a2c2e9052d3cb60a98151012e01a2195c32b064e2842783cca11dcd3ace01f84db1e2538066c98294989f313c567877114e9313e3b2876314d1224e13b8f5e807f1c9c01f484d867e0a6241bcad90e0e289201fc72b007d0e3e46788c7115e224c00a8837109a1d84129cf6501eb30f40b140e384d21dec34686531c0100fe38e82531eea03d42da803f0e46038c1f783f307ea3acc783838f00d6313c762c60f1d893c1e30780031d8b14442808e1a9d6703d407183f507de1c8c1298f750b6a00fc759838f00d63b54627cd93189d3ace07a80e307ea094c2da8b559daa000e172800305251f3e5758a8915c6281c55789e70d3e102401c87ce87532a145018adf15563cb44f140e38e46094c07a85b5007e178c07183a90c42183c314862716aa3adc2b08f75071e0d6c17d82931b260fb403583a1015238cc2b88b129c673b7431b875111ba237c61d88b717ce3b243808a99152e35544fb4be795da290c5728d55141118de31b8afa96ab3dd41c7807311b214c407b83a11d6d241e7598afa87530ea476a46338ebe3c1c57643a9807e03d4129872301c62d547ba838f00e6095c12d8be70752110412682570b6a18e417b8907052600f46c983ed00d602a41d043a98ac21c8c7ba80e3071e01cc12d825301ea16d41ad85e30c4618947ab829305f20ea42588f670ae23b143198e3315da2bec783cab115ca201c545463395122b8c5038a41155e18cc4f34e338ebe3c1a5f3c6110bc20f3c7a44b559eea0e3c03988d90b6a14c407b83a11da9264652a8e3313e1038e129837b0e463dd407a85b5007e3b1c30786290c4e074471680e316aa2f9c70d857313221c0c4684be785e22cdc63080f3052d2d561bd857d11a239bc5f340e38c1e18a40e8862101c60bc431385b50a6203dc14b8b551c3614747b54b558a622d542838e23131a13dc02a84cf095d3cee35f80669d0b3a1457d8af70ece2bca6d0cda1145138b623c83d107ed2d5649a8b5509f532365198c8d13f114a65658ac7159228dc7b289fc855b364c14c42538e3a38b47ba8723071a01cc01f824d04a6095c12d838901ea16d429483ef07e60fd4035823d1e9214b404b82ad09ea03342f08587007a3cec0fe85110c7108f605780ad06a208f402c4e0f852e3b52294ce2d1eea1c8c1c68257071203d42da835b0a52188430786271eb63e147078f831db33b647a2877b14ed3e1e3818a169f0b2cdc175829701e63a827c1c7011f032a8453c8a9b151e2a5c7b6c40918953d6e12b83890ae23d6c59b8eb68a533b543918e2d1eea0e3412b85291ed933e637d8cf89edb3dd41c6825b04ae01cc21b85e108ee0d6c2f184411d8b23b47b68ec49ee302ac04b4f6d8dee23b2796c4090fad14a61c4857107ba14a2750ce6b056d14a622085289c5b3dd4391838d00e6236401f824d04a6095c12d838901ea16d41ad85e30a621c747b883ef07e60fd47b6806b08ee025408882b700b20af411e835116e20ba471684370bc223b438786f711862bb47968afa91db2be45758a89155e2b8c0b18409187a305a00cc01911d938b623b83d70bc613f427d8f6907fe38b438788c910c21bdc7508a8a9c5b29cc5448acd140e2bc44f380391a7238b42174f7f95de194c57a4b139e961c045894f7d948e29345158a4914aa27c41c989d096272a645478a3114f22a5c4eb8b1315353dee5328a6114da099c5384f7580e2236479a4f718e460e2407a838d00e6095c46c85311ee2025415b87151d8d0c8619083189ee30e3403988d90a623d3e07b85b5022e049c14c8eb797ce383e54f8d9d8e12289a5f3c70316952e063808a4a8c6f1c0455040f58e5603d2319c1b51c1d127e34f875681eb1c747898be7007e1c8c7a7849f01ea0e3c31b8f7117ce03d41c780730b0e140475e40f597ce0dec3198b810a2203d25c0c6330ac22f9c1ad83d70bc63adc22084df1d7a0bc45c0861d1dce367477d4b819dba3d0c786875111ba237c44c88b71702063c14b8ef6970316bc31dca8115aa27fc562882115ad18ce5f38f750a2213f422085130c76376c2988dfb170218ca7bacbe71ef63dd475e82f10882137c31a8ee71bb614c47b681f3052e32827bac4411ee93dee1bd8be71d7a186c6ed85311eda018c2ea85d3095e11f42674f3d9e7a2bda4d6c9ad143d3de66818c3f0ead127e789849f1ee3144475e449f9e9e1c8c5f3849f071e01cc12d824d1ece1bc43d28ebc893f3d3c3918f1317ce00fc7b884df1d6e161c256849f07523af43d286f107463caa7bbc7031e513ade1bd857d0a02002475b88d09ee32f9c75e862d0c5e))))) (q (q (q (ReplayFast.packedGroup 6 0x1f3429787cf100e29545728a0114da1efc4f0480787ea16d478e85e30d3e305c603874d07fe06b42b084fb1ce2137c0198fb7031a087412a807304923da23e7cac714a23e64534452f94ae2bb45648a6f14061efc4f1452d9ab231821fdc7231e62019c30686230e4e16d42f18ec707ea0fec7f28f150a5a23b457c452d9e0a133e37b8acf15ca2ac45458aed0ac6201a257c5130f9d0fee2f185b50c4618341fa8ed51e3a11dc78288ed0a261bdc53a8ae515622a2c57689e919161a7c5b041d38ea2074c7cb423d80c624d415c41d38d3e1eb2033c7270e463cc40338fdb03a63b1c76a823d075316d4597423d9d0a16d42f183a90c263c147c984fd047a0fec52d8aeb15122bdc5788a41159a12fc21bc653198d0fee2818d710e1d08f67c9823c87533b54281831104a7137c14b423d9192230c45b8b651f4233343a78fb51d91074e7638fef03a5087e4be8fe714ad074e7ed8e850bc6074c3098f051fd607ce37b8af315ca2ac45458fa51ed9074e0e98e8514b62bac5038af715f22bc45398a410d1e31e46a385cc83a73a1478186f714ba2bcc53a8a0915da1a3c63c817d85be051e64188dc819b296c7d3825280cf051c39387231e6200fc0668fdb00ce05f431c40678b6a00fc0e980d7006631a479d8d1109ee019a0e9cfa9161e0aea066c03f019a05f60f98ed4819b3cc42da8ec707ea2d54798803f0b6a1c8c39381471fba3b1c1fa863903a6133c0be821f18d201b40668526843f23642c38f3b0a6207346728095812a00ca0becc711f5205f479d821f00da0aec11e85d50ba6025c297852d095d074e3918f31007e16d439381471fba18e40e983a90ae631a40368fcb012a14c47dc84a30bc20abc70743a99d8e18e474285e311b210dc79d81cd0bc2137c289868b1bf6036c298800f0ac23a941598299057a0c7c782874d11ba238c46287cd0e1e296c5038af1198229ca0e9cf31007e16d43918727028e3f7476383f50c723a141eb85e318e23ea40be8f3b043e15cc03682b5057608f415e85d50ba6025c289852f095e12c478281d30e1e2bac5448a0715ee2bc453989e70ca635fc45082d7969222ea0e9c8c9118622dc4308b651f16074c347874f0d9a194c7cd41d3950e28146bf89e4828f1c9c3918f310b6a00fc2f1807100de23647f482d70c46183431283fb16f23b1c1fa83a903a63bf40a38f151e0a30747f541478aee1ea40b98ef3028e1ba46c98513061e0f0a77ec06f1e620b5c312860d0e461c9c03888d91fd2188c1fd8b790b6a3b1c1d486c31fe614c42bb8f671dfa1ebc37882331fe13fce03781d3022a01a40c68d691fe30c3476a4d959b2a297a1d4c3f50b6a2d54306807111b23fa401f82bb056a0af40d6862307ae178c23b83a91e0a3fc4476ca5b120623b27f8c70f1192230c58c8b651fe23eb21d4c60d0c4a188c23b85e30a263c143e7870f1192218458c83a91fe3301c7c14fb194ba294429b8a4a9de71ea47f1490386be29ca3d6ca5506be29b216bc72700e223647f487231e6216d401f85e31d8e0fd41f982811206184c1fd81f716f23bcc3d68fe31d0a3b9c16b8f051f26305216bc8dd11be231445b82d71d92296c7d888ec9fd305547f449039e623b1c4818fef8b6a3bca60ec6f7183a2b3c5588fa51186158c5d54ef3965e3b52481cf31007e1c8c3938ec707e618e403888d907ea0a0403786bf0b6a178c3d6817d1fc6240c779857f0a622ec408a814f00b201a427d85d509be3edc76a4fb586c6291a779cfb51fda3c1437b8ef29fdb3b4c57c4fb59d0a3c144ba88dd11c623143e68c1d14b6281c57b8af114e617345204c1d8dee1c3c50482cf1485240e0388c1d084217544814c1d80de30747da821f022a034c11e80969fd7296c7d388ec9fd3053c2984fe38aee3f8c298422b9f821d320a3c531176204540a3805900d20f04115818c9fcf308452c4fe59e3a3b527c1c6f715c9305660a8c7914ba3e0c5284fe3828e16aa6c4cd8914e13f8617382929fbf144c1884fdd9e623f6e1f98ec69dd72b7c5428d511dd610aa7eccac7103229fa7ebcaa918522782112c6d5044a1b327eac32f148d375e5178a37146612fc6eb4b6188122d8267ec12719f93f4e58c8b389fa329345198a6506ba32327e7ca2f17ba28ea6ebca2f1bae28ea7e6cac916222b1a487c131121d3f2669589aa9a1f2a9429b8a8e928b3f24518406780ce343c4a24fcb812200ca7e4c35d14c53f1e29b8ac69f8b0bdc14b4fc394a62c2451c4fc19f821a5451f897114b13f0652a897114753efe08a80689f7b067c1494fbb8e06286a0f9c1f705ce0acc0f981bf006a02444074fb9894e23627dbc19b031a08bc14c4fb5983a25127d9ca4706c628aa752c2bb05663a940194c1594ee299460a8a689f630d745394faf81ee0a627d6caab15923e5c5ec4fab86d228c27d4c1cd05753e9e1b48a409f4b29741b48a429f4729745458ae515ee290c55889e906d220641688b1b162d3e8652e8ae515da290c34f8b089f3f294c1af8a6a9f3b14c44c681f69f3729741af8a749f331a7c63c4f9794ae0d7c537403f8e5600fa7cacf930e9e30f47ca4f939f261a543478ade9f2b1d3c46f88b70daa2b84543881915593e4e570869f15d13e4617d82949f1f188431683f89f1b0fbc7634f8b94062a146bf89e29f131ddc5678af70f06) (ReplayFast.packedGroup 6 0x1bfc7b68ad287cf3bf45674281949227d45418a2f183a2982033c7671ec500fe01f806700220f447c687270e3a14b4298872b0e4611041f382811d9a3b741e783d100220f5c2f185b507d2183c31483ed1d6e18dc7d08fa3021a3fa45968b7917320c7c7738dd717010a0639585310246389c21f847d05023d640388f4e87cf11041e8872300261cac2988011079e0fbc1f3850107d6144467e861d1e0e0bfc719810d00b2067c1294e33822e03dc48b80530a9533f631a8cfd00e201bc7f486bf1f8e394267ec53101ee245c38a8f2a888318842208ecc99831e8c7f144418c2a18bc31083d10e46004c39585310022048c2f1850107d614446608f0d19fa01bc7f481d10576110267ec6210a62045c07b891700a6152c77b4cc18f4a1c5467e83bf078608cc02c452d8e461cac7db856100ce1c9c7c6803f198201cc0378e771d8a161c76685e30b6a0fa4307862907da3adc7528e3305d614b2719c6371dba087c46e8c3b13222fac7194ec59cee3b3473b80110b6a3b1475b4f5185f60a4a73bccc100de01cc7a84cc18ac23f0c7e28e771fa633047664fd38afa15fc0064cc1802618a430781d107d23b746608e031c3539de7e18edd0ac20f3c00980110bc60fbc1f385011e1a3f4c30e8ee71cee3d727e9cfc50c6a394428c89611f8f2e6477b4fc5895a1afa7e1c5730aee00327bdcf7b14dd332e37f8a8099830f3c0098e510c6e3d7446e88e118d63b342f18c3b0a520f5c1f48ccb15c234fc54b8cc118853ede38e806700263e3431786211d9a1c5426f893d1ded3ebe6278afb15a21df453b4fa98dfe29aa7d3c74d0d3e3e3a7d1cd931f420a64149810d05f202e27d0c9171f5d3e3638e8f8c8c6718cc5758ae315122abc34f8d4483a7074c3a64f999f322be4539877115993e667cc876b0ed229a27cccad10f0629da62ec7511f1e308462e4f9794820d8c5394f8d80ce3e3475e4b07960e0b2c16789f29f1f29bc4388a3c9f17288c3848a9a9edb2a9c5408add18322d045624f6995be2bbc5428aab15923e4c7b3cb4110312d4e5a9885a9ebb3e4c3a64f4198421a3c6734217842e063279dcae10ec22b9a798caf30d1e2bea62ecc5d147d14963d485249e2329b41b18a3a9e073b2c5584eeb9f9e28ca033c72b00cd3b7e535865914dd3b1638a851d126503fe14c80ff0525225e3808a968c7718dc7c98f810e9e1c0446e8c3b1e45053651887011485019e38e82490e46019c01f8ec51dbe053477b861b1bb60fe402a848100ae185476e861d07ae178c26f87110e2a0a5c4a08eeb031e3a4470187271e863c347818561112e087c31d8fa49e0714c40918117078601bc13e463b91be22dc37f863a9c4b208456a4dcf9fd2036a0a6cedf00ce3b141248723007e05346e78ef692d301cc4b44dcf8c5a3e3c02b862f0bc6389417d84df0a32140414b8e911c061c9c7868f0315ca2a2c5048a431f4a2ac44f48acf0812373a781cf030ec63bf2781cf1111ba1bfc7848fc29c4b3d4c26f8715052911066278e25182a3eb44ba869f1ddd053676f80671d8a092401f8441029a3bda659c6ff154d05366ed83f900aa120431a82ff1dd6137c38885191f8a07ec1e1814d196614c277ec6ff15893bae7a984df0529134e2698afa9dbf019c2888ec49c4b23742678c3b13221bfc7124ec584923b32712ca3906d23d02124c71d0491375e7c98ccd11ba238c3e68ccb15c228045368e251475332e64b8c3b0a523bac60b8c0719963b7c5564ccb9876325c6eb8dfb036a10244fc4bc3859a0da45e18b0896273b745898ee68493332c12480670e461c9c7624ef3899e2bea762c6271d893a9617d8d930525373e1668e889997019c2da824909be1c5414b4b1389a63e4c60a88dd11be238c4158c3b116e1f347e8852913223b242978beb162e332a269ca5f15ce2bd45058a77125e2912124c0670b6a1c8c01f8dcf0e4e3adc23e805700aa189c71684d30c52183c31085b50bc63bcc17d82971d4a1c4412480b9012614c42b08b130a0e3b7431b8e33043e3bf42674b139626148a124c0a901f60f0c13e8249049606340354b138a3a3f8c07b85310ac22c4a77ec8dd11be30ec45b899106d23b22752c2fb1d4a3182779cf530e2a0a4a752c2fb052e03cc5cc4e7195a61c1c50f4e0f8dfe294a6fdca851eca27d26deca5d1a231c0c5074d0f9d9e3d72672cd0f156133067e38ae4965b0a6414983010171019e5968066995b2b345448af9155e3fb45ec8b4517b9322e3938aec99071a5463c4c69983a3f4c4164c1d836a32b2195c32b1faa283a033c71d00cd2d866a38c7882db05fc01c816c96ab08246de4b0f9b8e36243a644af94520fee5078dc71421019e3918f3107ae178c39380670c46183431283fb1d8e12bc27e8f151e0a201c1eb84af09fa3c54782897d8dee133e5f38c3d1f4112be78284af1e02133c7f544af9e0a12bc78286f70a262b94576869f1f45201e52d8aeb140e2b8c520869f0f9f355461e8b0887f73b543918f310e4e0fec2da80670c1a189476384fd1e2a0fd42f18f1d1e0a1f3c52d8aeb140e2bdc5718acd14e61a7c63c88dd11c630ec3e68c070f7e06b41ee89e68f9f178c39187271e62019c31283fb0b6a3b1c27e83f51e3a3c1478a85030f9e1c3c37b8a7505be28223e7c3f50b6a3c74312860d1192230c4668b1916ca)) (q (ReplayFast.packedGroup 6 0x3fc62f180cd0c5a18843918fef1fba30f637f8c3c8007146400185490a62373c08b8151173130f656e8ad5158a1d8c2808ed1183230f466f44c18a1a3182232c46509813fbe06685111fb93eae7d58a4a9fd72acc34f8aaa9fcf26b45144f099e122b727f2ca990d3e2a827f1cad30dfe2b92762ca5d1516282453a8ec514853f7606686211d993f6e5318a7914623b144fb40cd8e4603327eac2c114493f4e06382cd05493f1e0d285be9f8b29644f88c27148d3a967528a629f3b2b845388a3f183a28127cbcadf14de28f460e8a029f072b240b489e2901f068c4074f2b846e049c02c4f258956129c1ea806c9da70b941594b8785ee2e1a70bc0090016385c41f4e0185ee3802763c5cb11461f6c5ee4ec5881231a26d7cee3054228c209dc13b02d526ce4d98d978976266a6c5c00b001a20fa694c4e3127a0a5c0cd8c90933b29d45678a43156226744f44c8394aa29345ee8a48933b05a4010497d807209b2476c1750b5523060298ec49097237441586ba8467212c0b141fd846e08cc0fe48bf9b260eea41ccaf314ea320c52e4807825604b414a47c38dfe2ac2319c831054d163e33f83490e85150e00688c087bf267c1ef8df88a4b29ec2b18a7e897701fc03c89a3081210c2181c30302ee0f12206c7a902e61f0a066c71d01990ff616e87b287031a9c20685c686630e0c1c08c2a84c701ec03e839c841306cc35485c883ef00bc01685ca836f098c1984193845a20e20bec79d0e85033675e871d1e0a1c7439587270492178c0668f151d0a11dc31286231daa05f47cb8daf05ca1f442a181931a323f0c33d805912ca121c0ce8f2a8327150c3ae858f0c661584292417d8c4a09242f1875f1a520b946d787d10a863b1c68c8fc30cf601644b28487033a115c46340cd8e3a1cac39382490bc605f45718af715d6296c34f819315e2194c0db862b140e03343818a2503e629cc17287d11d8e143c28b8c9113ce13fc2718ed301323d747a087c711ba07640ed81ad0fea03b405d82b683e731e4134899d11bd06de38e817d15ee1c9c575819315e2194c39582490bc618e479e8d97034616fc0db82e71fc2203c78c8d8b0fa20d14024847b0a62263407b837d03ed06de5448ae315d61a7c52d897712523fac5208b09198e237446d84b5097630ec45383fd0b9206dc322864307fe100c0d682090892112c27d818d07aa21ac01980890001064e395817d0e3a1c9c12485e30c4a188c50381931daa07cc17287d11e3e34646488fc309c601644b280b3033a388c45f898d08ae34d429884f91b9d163e2a182e50a1215c404f85ab1c4605d406b8059117e115c09141f395c61c9c575869f0e56296c38e8af714e623b463c88dd11c630ec3e685c9035a0f744f387bf159a13f47634193900e2bda0bec71d0e561c9c12485e302fa163c7c9897d0c563c9417b81a30fa216fc14b82930d120124327813108f6064c78f81f311ba237c61d88b70dee2bcc5458f230d9a13f425f8ace83e71cac3938f8d1eba0d6c2b08f9c83273e4c76381f309fa1bdc52e8af31516290c0c98ace92fb163c38e87270bc618e467c86f70a1e145c27f8f571dea230c5b28f5c8b1f05f438e872b0e4e09242f186251daa33e437b897d1eaa0b942c787d11922138c0598f569b5f1ea417284c70dd213146c98e6f07792efe73782b48fa3015c6d7458f8e4e1cac38e897d05ca23244618b1916ca1d3c1ad8f830fa20aca0bec71d0e561c9c12485e31e4a05f47c98bbf034616fc78c858f11ba231437b8a7514860b2c3874f199b163d4c7f04bbf8e3a1cac31c8f1919f21bdc28785171f3629d45048acf177e27a20bec5e30c4a1c7439587270dee2b945768f9b14ea28240be81629f8702bc2714fb795d22b246a886cc9f4729645848a3e8b1f33342c74fa19156237a5c3c1a3170e16fa7acc5b30ce6327224ac0b1053512362468495116a30ec60b4ec5816a3d62437c6c710de3b1204ec09d10153b16217843108da1302694ca0915ca3b145218fa5114a0b3c0da8d289f2f296c5038aeb15c629046aa81b506d2229441882a1059a279c2898ec6900f1bdc40342498b6209223e4c3690f913e367c9874e9b2f15847428af115f22bac61088dd11be30ec45b8d969eeb229c3214f739f2e2be27b6ca8b08122ac27b1c4c30de13a1e743874c9eb332442714d9795c62a245788af715d6099c6578aaf0ae22b3263ec2f91b2d30ae0048c7c8a87150c6154f578e1e1bdc50482e313d13d3e27180b30a4d3cae22b88be9d8b1d7c5f34e519be20162596c70315d90ff65718c1715d500fe01f848104923e3426d83fc8abf0bec49e42498e3a3b14766871d0e463e3401f84811d8a3944395824907d200442da855f1e9e3cac75b8d9316593d3e7af8eb69e573b647ba86371f361c04531835f1495157e283855f0e2a04cc09a8f5697d72fac6ca458f94ae297c52a8a470b1e28aa6f9cdf300b13c864fc8aa9188a28ca783ca93097e29e22d2c5a507813b8e4fb81b514613b1626d803e87fb183c30d83fc9d4b1c245084e778e12286a728c6210c5a0ff2713cae714162bbc53b8a4514be3d9458d8c1c9c4b27dc54b8a31036a3c826ebca0515c228fc0da8ee299fb3be45794c5393fe2a047128ac496f33dcc5794b0b954e1c1c50b452d90321024585444198a628543828a1c887f) (q (ReplayFast.packedGroup 6 0x68c103820304e2075221bca7915362a6451884bf0bde10da7d5c7231d6e0e4c76680030e2e1d74286850b0e4e407452e8ae5159e29d457d89e915163d540b48c7911ba20ac8108c6509823eac504502195ca405480fca43183a282280ec0031d9a0e4c2858eb70e461c5c393875d0a1a00f480dc7010735406651b8c1d13f93eae0c785f705ba00e4290439b94962a5c5498a6313ae2a8454c8fe5064e0d7c63c81690466238c16e87cd13ee0e6c791c1a319dd0e4e00183931d6e3c8c3d38b7c9dc72a5c5478aa113ae28c47d58a7913ee3b8c20486329e47000c7668eb707260bec7f787d11e463b7480d8ae5159e2ac45798afb1dea048c3a68c7711ba2a2c43b804d0176401c5218b5720322e62803cc29200d406e0018ecd07263adc79187011a0b0bec3e88edd1fde2a5c5498a8f15422a6c2b186950e9a237443b8f7d14f234140a68b5709d602ec5bd90199c46405e1d3900183463f82682c51f1a0a2a3a7f7c19d19313e065a288f09efb1a542f790009e47000c1c98b431d6d1f463c8871688b32aa455689f90be211621c9cecd00063fbc3e88a5d15ca29d475b872315f60e4c0918ed918f2237461d851b0e4e3c8a1c9ca7515622b943d1851b1c2214745458a4313d240541c98a088fa33fbc76680031d6e3df47c082eb1c221474795851b0b4214c471687270fa233842dc4f819d9a3fbc75b87231efa3b6431b851b1f013df600187a30a36384428e90151efa3f6e70890150e022a5c7ed8a8ea02b068c17f8c98a0273fec16489cc9fdf3fbc5728acf156229d43918faf15f63bd47cd8ff3151640548098a42a02b3fbc567872315ca2ac457d8a751f5e297477a8dc711ba21dc02680bb1f363fcc5458eb71d9a000c175851f17322cdc04f8c651215404e63990078a3e27a27f7c8970e46401c393901314a2293452f85631fde2d146415013a00e1c8c38090119f5e2a4c5478a63154229e4807c35f1fe5403640e88bca017067459350098222025a803c0031d9a1c8c75b87010a3e3ebc5498a4b128a3e8c802c2eb18c925164a28a3114c6275c1648a93151e298c51889d70d322f065e08c049c230bac38b4c0585923012679c1b51c2131fe13c8205040e061c63f81ab078a08e46794ffb857e0b0c4e94ff999aa2a526d7cdaf14953cae0498295052e3d4c7954fef9f5e3fba049c093024a02e26d7ca9f154225144fb89d714c636bc5e087be9f472a7c55089f7151e275c7fc8a629c3717dc4ff4d3f8e0e29aa668ca110f0a286a646c705107d000e38e80029627035c711492f95422a4c3b88a62919f194466840038e4624bc0668003119e14445638d3f1fba2b945738ae10bc61c9c56f8f930ca633c42808aa8925f000c7f148cf800620ce44b8ae480071c8c00144599e422c6c646424985820b644e74003819a000c28084588007033412486270006116428887271c3511660018eb6871f0b5c218424980063bda091caf30d2a2bea08bcad70d2a2b72001c723019a116449782490a222304314862700063f742f1872716263f0c38a87110fa201641c785310246045c1aa8071052610946fe438f88f616fc0ce84571066233c1c78369115d048e0918531022e01bc0a8827d07852c4e2f18003019a24bc3148fdd08b2092428887270c4e32443e882bd05f60c042808b129863069461885be9e7f3e4c3468aee8007116406682eb125e092431488c10fa2324402c85011f861464001835505260674711803308ae373a001c2eb0fa2324428c8fc30a02230402c8f3f033a16fc23d80029e7f0bac7118da701b524be06684591fba1c8c28a892e9b4f01bc1be8c3d83a2380a497c7270a22178c61e85011dcd116639184588c771c0431d483993fa28dc4978a688c773fec5254459819a3b343148fdd0bc61c9c31d8da715f6116426785071db911666d38afb1fba2bcc34a80cd1d9a18a45048627151618ec12485e305d6143426089e9013e069401c8e2301ae231c2838edd159e12fc27383ff08b229d47cd8ee91071369e31d8727019a3b3431486271fba178c6d38b818c6e141c76e8f931e7e3e8c5c086531f261c045188f07198d3e8e3808a989e7f2ba45028a3f1e7e3e8a6d3c0cd0c76141c31b80cd1d9a189c80385e31fba033476686270c521c9c175863b1f263ff476e850d013e388c06b80330982069427282490e02292c54c89f71b4e3c1c0f9803914c6139c1ff845985d60f54388845908ae39bc02c8d93100e0efa273c4e70b8d18ee39380cd1d9a18a43138fdd0c762ac45458f231dce102445187db09da02ec8028a43198a14744f4500585d6388c28e809e8c771c9c0668ecd0c4e3f742f1863b0c6e3ff43b08f808c7718dc8038ffd0ec21c0431d8a99151e0d6c80184091c0602ec0d68e109ed3027c7114c898c6e32247b49005200f1c0453c50058ca63e4c3808a9319e22a3a801cb37173206b41ad80f5162132265568eed19113e063808fab1f01400661d8819151d130617584c09fff3f2c49e4ffd8e022a6a6c5c0091b153fee54d89f7146224bc53140a1831e0282722c8a5059a031c7224fdd8e4e3f727fcc56319853fde61f82a68c67331406382cd0c6622027fac18700693fce2048b4e9fe305a40784fef9f5a1a7c60a4fdd819a18847f18fdd1fde1c8c066862d0bc63fc457d8a8b1eaa140477a8d451561) (ReplayFast.packedGroup 6 0x93c13d4fa78cb228827cec0d912693c467d38f110ea13e0e05180f09cef06b46cc4b69939a1c0c4f44839948618ee3818a0c89a71b8410244cf9f0639dc3958eff09a63e0c73b804d0e560e4c2b08eff16d223744158f9d0a161cac7c18fb51dfe0e4c2b08e7716d2238c3e684cf0c751eb67e286cd097e20e4567463b958e29b43d68a011a722782267c72b1cee3e0c77f90210e3a1c9c31d84ce9f3b3e7452c44d38e3a134a7dac50d00993e0e026850b1f053e2e1518d3d1f692da67e08b691f661d527c1ce770e3a3e0c01e8ecd1ed23ada7c1c7b120663b327b4c62905fe0342752cf8314dd39de026850b1d4a1c7439583930ac2013428684f50e4e3b3473b82eb1ed13a9638e87b1208e3b32032c065166d39de8108eff1cee2b9c5508a7715a22bd450589eb151a28a46e2803902d2028c72e88bd0fc60b4c0784e779d4a3e2c73b8a929f173bfc7c5904b152e2a644eb8f0702d240fa825cf9320423bfc7ae88df11c622dc3e6903d0fca1c2472e89eca07b292472e89f096e32dc4032c065173140868108ae1140218245414dd79bae2f9c29b903ca0930d8c6cc504785e6335a7c1cac91f0635442ca40f581ea305a822c2bf058e27b2821c2bf0545410651c8a3d0ca228fa81fc595179e337a81ecc431bf62a0a81dc033006a0ada096c3c3077a04b40bc411795ba045c47f502f8f1a32a280bcfaf0e99401e1c180d317313fe633c86869fb7015402986889f47014c0d289269efb18a480a4f3f8b7e00fc2dd4e5b8bde396a026c70d0e560132765c4bf1d952e262b18b889d97098436a440b8816171a4b6c40912d9321654285f714050e7e3678c85073d14e629c81650b253b160b0859498b71a3425f82670bde316a3e1c7c3154d23ce7068a42847b0bec3d38e6f05661674479823c925f2d144b845758aea3b12419ce0f14b915d68088f130e3a20cc76583930aea15844978ed9161e237443b8c3b0a363cfc7be8bdd205d3df63808a8a9e7f2a3c54d903b14f13b5e3148e06925f1e8c3108e110a363f6c80a892e9d970e4c2ba86369a0b18ac63240d183463fbc644404d809a034438e8af69913081c101824b03a92f260b482c9180a209c01040d19dae01360688f3f20221c7481a871d0e46407476e83930ac23b2c6448acf15f62bcc091874d11ba21dc61d804d01762e6459b835b035a2f242e48adb0be23e8c80b8a0899131c0438e8ff919123412765c71d0e46407476e83930ac23b2c5588acf15f6048c5218fa50e9a3fcc46e8a8b10ee401a765cecb0e46407438e8ecd0e021c7476e8a9315422a6c5188d0511e2189c46e8f7d14f140d681a8a4aa03b1c7480e502f8e022ac280ecbe11d99404638e8eb69f473844644c5e30c4e1c9c6448ee681a3034479fca970e3a1c0457240d181a23b16525871d2069335638e8afa873727cc79f8a2c81a303441cd4c55985230dc60240d187261c8c38e896919763ebc75b8c55173202ec3808ab1159e2bec7cd80d1009931562b08c550a3e2fac7d7870115622b3c57d8ff3151531563808ab115f629d45218c7313d124be7628ab0873740bc50a87230e3a0e6a221c1ad1c050e6e5318aa1072615844978dc711ba2a7c1cd87b115363fe47be8a790c4e384480e89448737335454a87270c422a7c4978a93207a0bac808851f1f460e6c0d184431e32315281eca9f128a147c808503b8d2a40e62f788188ef70c143bd50378de62ebe5d786eca06b1c0452e5031801200348184887801200340058886a0670c2466b503180162352817c709205d225e44b8ab2a05f1c0c38e8a9e9e7311fc26641f38d1e07ca627c7451e7130566278c149627003c5894bf78c162fda29ac76d0a6937263b78dc89ecb17a440c4f3f8be23d926e2c6c51e7d2e361a08b8c98ff1de46e2477b8f5231fa0f9c77b03e531763a28c5c982b1d1460a502585ca4092661c7631985315e1638c56978b182c5e248218eda208270bc00d1c2d08262f582088aaf1ea42ab4f3f8b863cfa449c67f1125319e2428c66965307345944beb862a2faa809c3912025163e3cf858e83870dec0e1502d85ca2d427a4c4a91e91391e2338e469c431384710404984760122815c07b00fa0e7a814c6710b7506e60dc85c8a04f158c66f43938e3a0e4a3f2ca7f14c2284c1f089d486430d7c63c87e5064140767be851f14f13ff63a08cfb17fd3f5e7eb8a3a9f572a3c53189d7180a28c2779c0f31c45334637a8d090995225e5328771154913066688a2287270e4c28384c1112e0bec75b4e8396363552716cc3f1a79225e1c9850b09823adc17f82eb0e4e1c8c7d7889715ca36be5458ef30bee282244bceb709820bac39182ff06020af444b8b81995e1c046d744c187263b34001850b0e2e143401e875d1d6e3fbc3918fab0f4a1c9c31b8b8115ca2bcc5458aed0bde3a0c812900309822c4c27b8033034a38b4670c5b919c20f52741d01d1de52e0644b8727170232be3808a9297031c8c1c98ecd00061c5c7d587a51d6e3fbc286850b007a18dc7c98b81204a388c8108b1309ee00cc7fe8701195d38b671683ed1b26016414a8125026614c2657c9d714f22a644fb8f070ca632bc45a88b3192e229c7418d7ea04b068c7f090238772081a5c0c7170f4a1434285803d203a2e04810d0210bee17bc5025021950e17c44fa501d9fde)))) (q (q (ReplayFast.packedGroup 6 0x35f4180867713ba3ebc0638ff70e9d410e65486d91c0d214e2ed86ef1f42073a24bc84f10a61f740238497044933366668fb30e9d3e2e8218f8b141a273c51683e11455410e50d8a69146e0d8c82150bf94ce0d8c51a4fbd9f7a016285ec707142120266a388089d1f198474750bb847a2b0a721c8771c8542e645790b7834a016285ac013030e3432705c6771d61101e26a85191c162dda201c403080e1ee2859cc2711ae3332858c43507ee13f421050af8946117a343c15504e1111e20983e9088d161e02c86810d0d16168568ac084e31614391858680cf019c57884d1159907160e2827104093afe75f90ad8dfe2ada48ec91d158142ae20983e4a153334c0e38866915f145445750099f421bba457d009148a0bac4578ac2a0132b0c28c89eb09aa2ddc0638e6114ee0b242888ad102d22a3445782ff1416327601c90a8915f1c74460803f0a222b4426a8b771cc229dc28c89eb016a0a5c38b85b70f6222bc64e4e6185f6346264ecbf515ce014c80448af89ca2a3431080b517c229dc0b48c9d0b72381c2dd83ef1416067445782dd0072398452280c7215303bc3f88b0d180a32c2730c6211c0e2f8402982eb052a049c04b80d3209e39840398db5171532765f08a770cee2bec64e85b711822b0a64ec0b500aa213452f8c9d05d62f045225009951a10242dc8e070b760f5c1fa83ef1416067402c88af0bee02d428c89eb02d20b7401c842f10ca1f8c0778ac30176402221ed0a70b7201cc127843d0dd5429e2dc8d090dea10f621e8d5ca14b1cac56150a3847a293a841c723149d3d863818a18803f007c841406780ce3d82850c6f91471427e17e8d04a13b0b244f3509b834a16ea84cc6131c0d425e32d865d0fa942563808944a127003482750918c3a307a1c9cd3f0725423e30685d8a11b29b45418e5d1401406680c8ac683ab061c0ea508b83463ff47f0422d845a086a699c6931a653aa60e38ea89bdf00bc01584ed12b5256632b82650d9d008601089d68b6325646f78a068acb15945788ad70bfe2a1a2b2c5650b622a22835ca51146e0d7453445658bf241aa0d0c92703420162065c56501952c161658b04a0e70c8c3e94d3f8c1e362a35cc61d0d7125165258945153d344e69f8a109813344c25f8d6d1cb6101c8394405897e10146049073a0e61652844cf071535421e5638a7f17ba2a92842c1cd167d2fa652889d117d2291a6adc62b1ab5420e5768af312f22b92828d05114d542063088436a0ff06742df402182d20b24010507d89d62ac283dc6f7156227a46148a429657057c68d401f803e2cac723507988260f527f8ca37139e3fc45164f65954a3d945624a978d1a194c54b8266a0ef17cc40c507580620402839c16104c141c617e8c64a0df2b3c52e8a751012289a836c4a311b216e47ed8b4aa0d7181454045b18bf62b6201fc5b1007d32ae51b8cab14d141a6581800ca0cf2bac56c865915ed419604c8fa8a0a70f4c2ec4fa9a0a63ea2831c4210bb141863c68d2ea0b32bcc82c8a7084ff071c13f505f98be345a82eca130e0e2a0282dc409071541664f28a3f15962ab452c8bc19782262282bcc5f0b2941566f689d0a0a71bfc828cac513be28e45298bc9154d391653689d314ca29844f98ded145925b62f8896c9bdb102459c81b51c891ae635c8deca09f10846c5504d964e35840d3805707ed412e0e382f310ce334a7d5c14d1f561c0453a8ab1180a27a2818ca4914b218244f8501f89460f4c6c54de19bc224f280ec64f0b723d0a0bdc80702f50e4e1c99030a0231e945ab4fc589d228ca7e0c4a9095a17627d0c24f0496176a12ac25104aa176a6cdcd9b15353d2e543868f1509361e6c38adc86b301541ac4f138c863e843a74ee3806a00dc2ee4b0388362c0a764c70115d93abe2ee85d904b21afa6cdc68f15312e266cd8ad09643158c5908b889b17177435e85d88947129c25185d88957176c25585dc847b1c8c11e43938e0a362a11ec04d047a15c43958392847b013428d823c899f133c4f44e258be2309a70dc457090d375e5328a2d1852274a2bac1b50d2a366211ec04d047a1cac2ba901d20212dae5b58dd715011dee317877b0a3a00f26ebce1b15a536be0098d60847b013439583930aea15cc2bb9011047a3c4c02690110726158438e851d007a3da43938f4b0e023b8a6cec29500b204ae09583c497cf2ab43b78a64969710dc2dc847b00b12a5e7578642899f1bfc4ef44378b7a08e42dc404d8e460134285871d1d9a133c21b871d17c23ada21bcf130e561c9c02683930ac21c7476e86371b5e2f9c286803d1ed22d2c7c98a9715262a7c21b8a4a969736743848b4a9b5f1c74026872b072615fc2be8eb709ea0192096c27306f604b25f3cedd204218dc7ae88dd11be238461d88b718d614a45f38ec91bae389266cc92112de26dc3ef49199232259c4d787de970312143444b71860a1e9466c44cf8e560e4c2b084cf009a404438e8b711f823b34393850d17022b1c5368ae71402278452a8cc315c92e067d78daf057a2e0457d8fc5203730fc4ba4daf807618847d7850b203636ba80cca51203229a27e2ca5d203e29d27e0cb71099e404438e804d0c5e143417f850b007a03447664b71899e404438e804d0e560e4c2bf857d16e23b3417586211fde13d47114b7189ea2dc27dac6f50dd6) (q (ReplayFast.packedGroup 6 0x28d44ed8a67217e0b242e8428d804218545a18bef0f2e14541fc834d051a1cfc5ff8fb508fa138a1fcc7970e8619fc495867d016a138c2a5801307f117464488ac31546276c53389fb129a00e43b88bab02d2337226ccc971afd10d63918ab482df0454010816e841b1c1455b417b87fe3a22099c0210a2204cc0b7c71d00a103562108db700e60352099c511022b0084766410b9b2a2fac7d940df9a2a290a067c98115f502e655b8ac10cb22aea041c94d1545014655b8705152100c605c81330e85008630a803100260674010851b0a222c9a010c0cf211e1abc30a80311fde0bac009819d1afa037c33b866b020204e43458679215e249c08d864f06020af47af85bd1efa2d0c7d785d1010600bc01084df115e0a64426872d063e33345d888dd11b6238447185610fea234c4538c6b0f9a00647e4852f02f61ce429d86430c8a0f34247844b10d6011c10686c680433ebc028810b0132024c08a80210ac214c468f4021a02e23743fa88771bae1c045188021151d04567d78a4318223bd45fd899c82170a64426831f128a333447187cd0e0205ea06fc5010a162c9a041c6151686033c84786af006206746be86771f5e19ac2ee818b0d16040433c8013215e16f41eb8fef06020bac15e89270ba2037c041805081bf06747af84df115e0a644268ccd0e5a0c7c46e88e3176221dc3e6856109d2276453287b31499033e0678615006206742de8f7d1776004c5a18435164e14046db842101ab1ac472f40cf806218543898fee8107020c395884d02162474690809902b20d6c3a888dd11c221d43fa887718d613647e28dd7004213ca041c945206a3eac41588dd0e023bd44ba405195f6429484a40318c2a020c00880d50f4618cc02882eb2096033c5c589b51b0210741e7841b039a148c01885b9212605bc33d40cf81aa1e8c04186d9019d01460418051083a020c02883cf01bd014630a908f2086014206fc0d50f46185404186bd0c66148c0088b4318f616e433d86d9016226d40e7806f01be045235ec3e9082631ec028463381aa020c30a8fa308ea0fbc02c85b9016a1c4c2cfc4e300920a5206ac0830c2a2d0c7088c1f0e2e0e545d2805107fe0f3c209841b0b7a16e414786770cf619e406a851109c623046ae853307fa397c34586af1f5e42e4690874d11ba238443b8c6b09e6253427744f393b22a946238a6481ab020c30a8c1f1c2201441e785b90cf619dc20d83d308262e941ca852301aa176c35986db212612042a38cc089032b04089c701152103560418615183e38440288413072a2e942918717079e16f42dc867b0cee0a2c14783ff057a16b45a182830b8606b40e785d704ae0ff42cc859f0b521d6c09b810301aa1cac5618aa3146a27ec53389db06c618ca06ac0d51b5a291455989eb1b2a18ca06ac0d50872044c5168765148510e6558876514c9044e089876513a6291c4f98beb0c65044e4f48a091f3618ca06acf03029a035441a88dd199a25d43a581130542333c41787db09da031c4e9832713d1044e4e88a4d0c6627c206ac82b10ee03544e88cc5149903565f582a0810718547be808301aa384402884390a2a146c21a8d37022510e66db842107fa073c25541138c2a3b8c7be80d51c22014438b82bd072a020c7d18b430a463fe402c8435082a10e42de828b07fa00240e78e5f167e1a2c08980bb02a6338c31b814d182a23744158d3d20690ff67d08b9a80a30144847417b93d2282453a83fd14b90456180851f02f641d2087c75111ba236c43b88d309d21ce455840d5810618547718f7d01aa01c4037810f0226034c0e785db0bba1b6421084350b71043e06a806f00e21e343cb80830c2a3b8c7be8fa30cf601642dc83f108f210846bc85dd039e401c08a872c81ab020c30a8ee31efa3e8c5a18101021e035433d80590b720fc47b78cb508bb01cc13d410f8bb612ac35980088203423c3588d3e81ab185477180ab00aa1e343cb80831efa175c06a82eb0602073c06e807304aa025c087811108ba1cb4335864c81ab175c05580550f1a1e5c7be86151f462d0c14a833f024e30cc04b80d50a3e01dc06e82571acd03562108f4900e6128c298827b0e5a19ac65a40838c2a3b8c59a808301aa362c00486bd082e3e84080867b0156141c81b871309ee0a54093809687130c9c39c415986820c72080c6ef0dda1e8c6ae40d58c2a2cd47be8fa3168601bc06a827b0202141c0898bd51aba3872041c6151dc62d0c2ed85dd0d161abc3598e0501aa2cdc28381130cf616e404183d70711044e0848f70810718542dc8417166a14347be8fa3168635747da879701aa140438984f307ee0154041815902263caa1c4c0d506b60e2428081510e3e1cac04b85071f5e247404c831519621d3c46e887509b22a42080c0d50bae073c0808eac819f1aac30a85b91f721acc3588e071f460f3c1f483ed001a17740188059039e0bac40380cf09022e9c06c810182ae2e62067c0cf0201174684786b10c2a177435e90431af23e8c5528ff7146e0bac70881cb17de1b642dc8fb90ba20fa41f68481006201640b7c0cf02de040605881008ba32b3c175903b01a62e6465784df1e5912062e883e90a45045606981151732025c79a80ab090201627fbd08f0d5e2b4430a904313fa2d0c53485dd035a1acc345829d06c60b1c0e7819d1fde) (ReplayFast.packedGroup 6 0x340318015002e02142f78e9f1cfe1a547b340179d3e39fc1c988e50ac6002c006800911a200dc69f8063002a23dc3a6800b001200340318015107e17ec25f8075002e237c47088b718d608946bd86cd023e164470b853e91a3002c004800d006e21a669f8c8c872714045d580090016003428080370725020674f8e7e80c724d428088e5175e21a474f8e7f126a234404080631bc606442888542975f146449ac00b001a002446a8c8d00160034004803702022eaa468c00d0016002472588d1126a188475a4935926a2d0c6d84935801600340048bae80c70024005800d126a018c59b8db1175f1c0c4634bab847a326a463ce41118d2e9e17f803491d310245a088e897371c9c56049c1959e270459fc72315812c961ff8d1683ab075410349c18b1206de5588faf036d14de550853715f513ce81b84f31cbd0ff61fe8fa10d662eba27cc4f902aa362a137c65704dd26f617d8e0316f6072c11c444386b6110a4cec61d2095260637f8ac0928b2e2c48bcbfd0bb921d657e841d038e184c2558ea913823b8c63889bd1f39214e4d38723138d212e2b18a450cff1c8c51a45c584d217bc25f803902d2165c446888f102e325c45b8c2f0862171472d45d18d2a17bc2a5ce67103114863958a3489e7132c02b827a89a729dc251c72314cd11f606783d38e4602e2164c9750e523e3a117c32520e500d60108bef1d9a2fbc099802107ce00d428c86150a022fbc830813300422d0c1178ef51966158c53b8a4513d64294269422f806a140428c86150e2e1d745f79061003204cc0108b43045e06dc1648efa836f06dc4f442c98c2a2d0c099801920c21c5c3ae85190a0200d411780210592237443b83c98dfe13ac4ef80c714710b264ba8bd90e5642fa117cab314ca28cc2798bcf10e100d62e88133006a2ad430a8b43006a299c386861516860084099801920c21c5c3ae85190a2a140401a81931a4208bc164859302d2276a164c88d11121fd45b2875106b6380c5cc81cb017624f404c86da845f282c5cb89eb151a0b740b480390b2622343fa8521014203c20c9c47d156901965348a3713ba301452840358a32185438b875d17de41840998021168600d40c9868b0d621acc164801300ca00320dbca75036e290a032c9410a02145449e809909ba1cac117810b20a20f9c032874f11ba1fd437f884a8593145428089411dc634340e590b5052e1cac83282c88327250428085150326176c2ec8ff51e9210841498071052e1cac48b84dd0a61064e28080130bb2176c1e7841b032609c44a08d2909ba1cac719853083272504280806f039e08bc26e8d28806b140428a8615006a414c2519062806b008428c861517de41840998b430d5600d2032ca77148a152c55940358d1614546ed84491a52026439583d2803304cc0108615168614cc00c82eb20c22fbc1e485190a2a140433f894100ca01c40c9872b0e4e08bc22480350d160f4c46c8dd087a73c342808852806b176c2ec81cb07a600d2429cc1511ba236c47187f5114e1f34297884b164a2b1453589df13fe1efc529484b93d228245678a7518262a2a117cdcf1e6a2e620c9c01905d600841e4867f1282019430a85010a2a14645f7906102662d0c6908aa31586212c4338383039600d449e80b50e5a35e4355866d07a619340c9813d045e0a4a425ce110eba0bac7018b99039602ec49e80990db61fc45b287c50e9a13bc3eac68b0e970ffc2ec46db93b6299c4fd82dd197d019600c82eb00420f2433f89410c2a140428c80db00ca0adc35881cb006a106c2ec467f8032174630a904a879300641758bef022908e649e80911bc10066010801905fe2fbc11c85011d9908e600c82ff17de008411c85191d9908e600c82ff17de00844798615168600840998019205e0bfc5f783e70472174433f83c90e56299a33fc72b13b517463958aa28793064485241b795f63bd40db42398c2a2d0c0108133003240bc17f8bef07ce08e467289451f6214dc4f48a751dea315211cc61519520bfc5f7902f00422d0c28a803d04720f2457d8ab313d6134e5e08a5e8793133c1e48407832229321e4c7c3051b2cec61f8c0484731d744e98a7714ca291c2b180c711e2237441588770552345c0d683ff09a6177a0dbc84b10e10066299802102de0a3400c8723158206be39190ac803318545a181330a6605bc1468faf00421464280851504720b241f385150a32135400c8a77148a282c5bb89eb151a101c4aa81691939006628085190032274c51689f314ca299c16680c70ac61cac4ba8e2d148d0066280851912aa006451989ef139e28d42b18cc30e5628aa00cc53b0a7a1454280851909aa0a0c00c8cb2814f00e40b487f51056325c07781af086235fc6b580bf0792348a00cc3631676158c46e88e111c61fd4415887718d61f3400c8d2b0d76272c49d89d5035e06dc20087d50fda1ef405380c9011a023a164cfaf13d228245678a7514862bec77a8ab1151630440b482c90072031c5d58cdc847305bc28085150c2a2d0c0998533051a3ebc010867f002638ac0d483ff079e106c02b823909c6132c04c88530d160f9c2e88a7514862bec5908ab08ba3146428083e70e1a174423ecd2108f9174628c85010ba119fe6868e91030e08c411c8cb51c5518ce0098d0c8ba31cac7d4454b93d62f2452f447d9586))) (q (ReplayFast.packedGroup 6 0x18847d18869214e10f413d483b819a2afa32bc6570422191219bc7b70fb234c43ee883b04260cdc18b49098f420b9400bc2930b66069400b42e981620ba2434c79d0a8a3ed43a184c717fd0ba6174829490b302ac03446838d06426a3b0c015191a33e200aca9d1856005454d8c8d022a3ada35fc3ff1d2d005600a8b9d154111066b087170616147c4a2904d08363dba135c1ad0955005664680148443182472e40158442237c45b88dd10560054531876f153a309454c868f0d8a30ac75b8a9f1d9a194c307826b151e110428e89d70d7628c41758c650a3627dc53c8609184d1106547874514c61ec41ca8e1113ae1aec518426b953a30ac766860f184a2a6454f86531d6e088446f88b70e8a005436285070a162a4c3d88a791042307c4fb4221802a298c3b78c2515321a3c63c8760802b2a746158c2515322e745508015151e09ac30782210d2e2a4c3d38b7d0d7d088654e8c2b04d6183c00a8a8f173a2a841c88c251532110428f83070a3a013c5498a9f0ac62a441108c708883110435fcc8d1d6d11064eb88db114e237443b8a9d185609ac3078015151e309454c8b9d15421a3c2e1890905f62df402787a7153e2a4c29186530ac6109c322864309d230a4275814d017603045ed8361042a292a135cc8d1d99065e34b88d71041005654e8c2515321b145ce8aa10d1e30ac1358ecd0882005438f85070a1a065c2858a4b152627dc53c8f0716da1db44108cc7116228c45b28d07137909ae2728a9d184a2a645ce8aa10d1e0e4461585c3133e255c307850715261db46468eb7153e0bec28686530a16275c01e8a791e0e2a443958a4b044215a42b3826b116a22c464b8b6516120dac0a686c710d221644fb86091ad509ae3b6868f10421b4c79189f684433c1c53c865315261db434786c51212267c61088db11be238445388b718d6191441086d30d7e358c109822104d530ae6158a9c813b0b6407780ed02be027264ec6211c212fbe3cd8d00973b1c8c548476197de292a266c7610c120b74134832706be2e7444542278ac602ec11344a1888e104c26684a11715326e1df827d878a093413e4c8d8e3a2a42638c72b1495311e72e88d718f130f63138586985708f454841eb902e07aa612c72715212f5e2108db717ad304e254815500113046381871b15f5022e07780f101160292255c4ab0bba34347b78dae8ba7004c0078ff50ba616ea1c6c07100e60e3235fc6bf1525014611e805097fb332c5454bfb8e122a425f7c72b1521160e2c1800897d71e1425f80628c97284c5ee8a16815b02b403444618b72193c1758fef03462f5471181a51c221d7406d80690a0213dc11e83d50e761124325847b19c211843c6807303a20acc1ad823d0c6e2ae45f587011fca3c4c54c4beb9eaa3c4c5764bd585d6388c037815318792c4e30481d7102e183c38a850d0a02277401c8b1314d20b744458c2f031e318478b4b138a1a277430781d7187620ac40b86c508b628dc78b82cd1f9a079c0c78c0114a20a841b4872115a1116e28687150a02027c307823d0e222c4c6308da71c4601a40d285b509ee0f545e48bd506fe116a5eace030d4a0f0a5e4c80702f1116e1bb8e6f06f6116c2288ddf0e5a2ffc6ce48ed8f5223b25d8c3f31ab52eae2dd85b9034a0fd402c49c593d61a3c4f149a59f82362a35fd0890b2119260e0818c8bf33a6c2ec8f251d5d120e2ed84ab0d7d11fe55b85f9157907fe0ab8c24832f1874497406b85ee01b4241847b08fe121463d8fc300d60d1c1498e13032e01a483c83d5007a106c74d81ff038a00243248f4f125f1e6c5be46498f4205cc4d283be83ff187438e81fe881b1a3c57841ff975e2afa035c06d090612147e18c7b05ee01ac0e08197031a07fc3428649138a3af20ffc61904f207fa035c06b00da120c63d847b00d241e45d580b3052200f475e82f70c3a408c5be406b80da120c63d82f7052a0a4c057819700d2103430c861d0d0a1c9c75f406980d201aa206c2f70526065c14a80af1c2601b42418c7b08f641e41ea803d07fe106c74d81c500121034342872117622df4288904b0eba1ca43938d2115862a8c5e489dd146e29444978d169793253451a8a4f06d2089a529c6ff079228e47c08a52976301b42418c7b1d792ebe37c8ab6881b0bdc01a840d0a4d01b617b8d191b263ef2035c06d00d600225d5c2f7052a3804024848309c50cee19d83790781075631785191c7200f40ea82048d671acc35880088af315e427d4b3d882a33a2591c79116ad2c6e56285fd13f92bf63918abc926b1c8c55f48f785d23562472cf890e323e6246acb6718d9234637b8874918f19dc42e4887830e073a43aca7510df1c74533400b9aaa2c6c00548699d5221d40e38afd1646054c15b483f85e618a485442478e9a091c3a8461b85f20d1c1df45438c521f4229fc23d14690e4e3048b9510c230bc59e842e844b1c1c55b408585d60a52040c9e115c22b1c4128a8280eb07ac6c68d7e80c705a42cb401599da2a52006c03910dd002e1678d4280130054615800d0016002437b8e4c802f15143a140158102002c0068009002e018c00a8761118d00de0da8d98802f005c2a1800b001a002401b851111aa21a400b85430a222eaa00bc0090016003400b888700ea186c7714075802e221c28a8baa802f0e4c472800b0012) (q (ReplayFast.packedGroup 6 0x7ae38b85070f6102c63b080170e022b0400b87610e022a2c3718f7d1412182404882fb0fa21cac00b87610e022a2c28380b115ca1b8c56784bf0c6e1b1476e850d13d203ec0eb80fd19321c9c0d28aed0d1e07ac3a7835b1732252415980d90bf201a43528bc907da22fa0f5c6c511ba237c64b88b71afe1b341eb901c81fb075c28686c5128a3e941ff8e9d10b61c9c5b28e5515d902c62e180ab847a1202048c7610e02005c3078a9a802f005c055850d012102ae22d80170dc61b14286803d125e02c417580ab03463f841a68460815703f411e80b11c221e1c3ae82eb002e24bc22d80fb0a1a141c38f871b1c4602ec39e8295013202ac37186c507362e2425040fd816238443c3875d002e24bc22d850d0a0e1c7c38d86e320961c7439d85b907ae03f40f5835b173213dc2ec868b053612865348ad118e229420f5c6e30d8a0e6c5688b890e9d03f646f829b14d2277453f89fd05ba00e41c940b1802e24bc22d80fb0a1a00f438f86e30d8a03f438b875d0f0e02c434184610e3a07aa230c1a31c5107ae38d85070dc61b141cd894514d227745688a5114fe27f451b8b89083a09a43048b09164e23740c781ea8163005c286845b125e03f438b8787007a1c7c38d8507047a3da4058445b8a16005a07ec0170a161c6c38e82ff0a0e1c7c37186c501fa063c38c8eff073629a44ee8ad114a229fc4fe8a37171218244458b1f16110e6e371829b949e2b0c5338a7d157627ec34780ff8c12311a058c6e30d8a408405840fd802e024428580fb0e361c7417f85070e3e2c9c2de83cf128a1b8c36290210e3202c60588e2681f7004c80540918e2a005c283809081631b8c36287451dfe042c07d40918162024207dc6e30d8a3e4c7c688dd11be20ac61d88b7203242344fd8c451469024631486270c1e178c00b871f0dc61c6438d80fb068e1e6c5a88293031e16cc3a180310a66024407e89eb15ce2a345058a4500720b346e28c45036a21ca07ec6e30d8a03f43b689dd146e29444fe8c590a520b343e440fd8dc61b147c980fd13ba28dc52889fd18b22f0a07ec23d0dc61b1429f80ff043e03f446e8a83187637ea07fc56109f6293c55c8abb07fe0da407a40fd8d8a3acc10f40fb8e361c64307823d0c52189c2f1871f0dc61b1477f810b15863e347c988dd11be20ac61d88b720320a044c8908d1f2e396c1cd826913f502c600b860f047a18a431385e30e3e1b8c36287190e36116c77f8ac31f2602c45348a5114fe27f46388b1311b902c637186c51f26293c5338a7d188e27ea018c291006102ae46e87f50db5005e00b80b10156189c29140ab81f60bac058809f002e1b8c3628e110a46422c64c803b034a30f402a834f052a03f405585b700d2128423040fd8b7230f41f48858816303ec17580fd1fde03fc05880a90d0201a434185b904fb0fb402c40ff85d6384439e829481fb03ec28f8c870e8a005c37186c501fa3bfc175871f0ec2178c3078629047a348407f8db31c4602ec38d81d31f26237446f88e1192e21dc61d88b718d626cc8438def09d63dec846890d14f630242e340ff8e3e005c64380fb01fa147c3078629047a1d1469085e30dc61b1477f871b03a63e4c46e88df01e621dc61d88b7166e421c0d685c9211903f617583470f362d5c8168d010526183c313819d1de6148a07dc6e30d8a26f418080fd068e1e6c4978629052a03fc07d81a504fa186a07ec86f190e1d1438f810b002e1b8c3628eff168e08f46278d2111ba20ac43b80fd0c4e18a47758c8313f6307455c40fd802e321c3a286e30d8a3bfc38f810b189e237c45b88dd187621dc415823d1a4226f4180851f0e36421c7c98ba3034640cc06880fd05361d0476b4ba38dc61b148108281211a35147904b47937a0c046438745002e1c7c371860f0a3e0e547f7871b092a25141ff8d650e8a1b1477f897511ba237c43b88b709d22a9453d8aab13f21a3c11049bd9bce005c64387450e3e1b8c362871d0e3634844de8b8913ba28dc5288369168e30a24dec7451a421b8c362876d043e237443b894d1b3d12560d190990d021d0424a49098f0a318a26bc4091add005e38c80171ba5116626b80ec802f3df43cc871b0e3e1b8c362890913f22934555868f002e183c28d851d1c222df438b8a7b13b229945f382bd0c1200e463890b311be193c1c983d70b71005e37187990e362424555868f0e3e29347be89f90d8a2aa42f889bd14663c841b48b1908b2237c72a82bd17ce1c5c1a38016937b24247be89f90dc62aa42f887990e362aac347871f149a162428e8e1105d631845d189d9137a063c5328c71163e222a4dec6270f320bec1a382930b6626f43a149098e361b8c3628c030c1e3e4c313871d0e3e293c53e8abb1572102413388a316321f6c46f84ed18e2299c1a3851d1212020a638c76f18f1300e3cc871b0e321c7438f86e30a3a38445be871702160af45338a4f1576020c51a876f1caa30fc6014c2b8c52307a612c7f501e11b8e3b086e30e02275e579871d15791b8e4eb870482570d1c49586e302560a52382c7610e0a3b345cec71d156d275e4eb87610e023adc37d8af700422a6e11e8ac093af275c3b0870914f31c7450c443d887a27de118827a93af1d8437d871d118e2afa4dec3470aaa15140d282ad0b7e0a4c17c8e20918f231c33b8be10f2e) (ReplayFast.packedGroup 6 0x1c8c0cf83e7041e14043e186ff15ae2b7456985d10a2a2a0200fc71d0e463b740cf8f43041e2bec5768adb15e62b942f2801f031e3bdc17f85011dce3bd431887c712263d0200fc71d033e1c8c10784d50a022bcc56d8ae50bca2bb457d83e71e863b9c3e184270d2e237446d88991876229c2d78381003d067e107871d0e46187428c85010a2a144401e8f2f174e307c17f89991e861a1476e87b1038a177c0f68207033e0ce478687bd15da2b6c5798acf1516290c52e868f097e17ec66347bd8dfe2b145538ed114a5067e649819f00d20a5464880b509be016458184251c3507b639183b9090607b414945df96e60ec470a42d58d66177a013c61d05e6009a0fcc1f9139e283416a8a2c8de728dc4258a32804f009c5b98231035507d62ed81f50de51e5e72a8fac8e772a3462d8ae68e2b165462f8c288e0b1a5482445298b8628444f68a291b460d8c01b44899ec22b021fccf3b15c90e163818da080eb12fc1348221116a205c64b807483f3404c7fd8a1083271404107412b8e362ba43b68ac8806307e40c98615006239c438e87bd0a02144438c8d2103261c6c0fc80310c5a417430a85e301e61c1c5538f091a8903ce50b8fe71a8900c6382838505e21e5c38e81930c5e07e481683f9068e04ac3a18c0d0a5215747488b3717a203cc01843858f821c7c38e8a4f0b1e1c74548873b0e3a07e406987050a321c740c986150c5e178c0fc82eb1282144438c871b091234840d68385030e303414b831f01321f243a08ab3112e1c523e4ca0113c229b45638ae700720b743d98169184a21123a0c4091d8d1c163de85190e0a064c30a871d15711c1638e8a350e821ef41fc81930c2a1c6438d871f0c5a18bc2f18705050227d45468e8315091c163a087bd0e321c7c1fc810b03261854316862f0bc61f04722870512aa10241c589cb18d227421fcc1930c5a07e417d834707f22d423e0c5010f7b163c64647418e3a064c30a8ab90b1e1c74548871d146a064c38e862f13f6064c316871d14fa14043a089cd0ec337b450b47418e0e163c0c9862d0c2a18bc0fc89ff15022b4c54a8a3913be14046f68aa68b470ad41598961001e0742294c5a30a511cee38e81930c5a29f22c7c4d5041d157602b80530aba163a018d02d025600c4499471595521f1c555470594ca28cc4fc8aa9149a30744168b19188a1c6438d8fea87f313741fc46838e3a034a0c9c7970e321c7438f8717057a083c28085110a32064c5c78e391952321c69086e30e0a1a0c4ba470591ba238c41587cd129a3e2a371c10b149a2a944ec8897142e2994519880910e1064e38e87190f2e083c28085110a321c5c38686e305d60bec0c946e38e3a07e406946838d062ad236dc369162d1ade533835f149d1a0e3b88a66812f025c03446378a2a083a069c225143100ce0698032876727b438389fe83f31a0c31b86210cee16ec2dc87970e2e07e421e83b30e86136c10746838c6e188433b85bb046216e43cb85110a8a1d0c463871703f20ecc0d38fb500263ae231bc6770c421e5c85386278a22083a21ed0a7087a16ea30dc1770f520f12096c06f025917e63118ff88b430ad45d481491791166e39189fa8b231bbc1dc86ea8a73280c32c89fe8a5315141a489a8894309cc6c84385870a388a244ce03196e2cda0bec55102f9120648b85d888c31f2c5f5445b95d611663938abe86eb164c5958590866f296c18cc72b157d0a6e3d08742841f1d8437d805185362afc14d8f1e802f005c028410783d62b72046c319062e023408387ff10021ef410787c08537005c38241eb8e462ada0a6c72b143104ee50b8a190ac61c8c51440fd818e0b346148c371a7903ee0488a28802f1d84384801714f23ada048c7231431005e048851f0122142c00b87610e02024431386e30d8a03f409d814d01f638420a6c7610e02270209dc51b012103f600b87610e0227a404882fb013e146c00b80910c4e0bec3e887610e022ac437186c5159e3b7477a80170122189c17d87d10c6e0e443b0870101fa28244bd89c3125a1b8c384813b029a07ac46e88db11c221dc3f488a718d613a42758e790a7214d41ff80bb1c462e645ed8b8b1cde297434584890d6e2bb432b833683d7024431380170dc61d843808bd90e9a0d6c34586951c062e6457281cd1b02034c03b413b8ec21c044bd89c30dc6031c61482cd110221dc41888dd1a7a0dc458b82a50e9a0dd40d6868b13622b9207ec0910c4e405207dcb3f0f6102467be80908163424401e85230f4e0e6a048c0fd0ec21c0400b80b11562024407d8a8b0dc61b140f5829b0e5604ec4f4845905d61c9c29185a10b3641b43d38f2b0a6104ee00b87610e022a2c37181eb0eba02c4558829b0e4618dc63a8a0912f61b14070851d159e1ec477a8391191612fc304869711ba237c4708877116e31ac2758d330b2a047c09d44598ec21c0450480390dc618240a68945018e0b341ff84ed10fa220443087e308b210ba0f5c7610e02005c50480fd151602c4558809101f61b8c7088717072a2df40a68945057a27a453a83ff018e331401c887d11020e4c3f1845881fb005c05540b1802e02ac0588761002e1c0454580910a1a00f407d86e30d8a0e6c504860905361c8c39586371db207ac175850701f90e6e17f81a32132081c11a846085371d8438080171581)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3dac5ec8bcf17d519d61699069149d14ee17582b3166e054c4dc440785d6072c203449785d6137414a8297046e3244527440785662cdc1c9c15301b50986130858f0a22292a130c26114b200c452e82d300323442130ca512106297c1c982610a762e8a1d8ca5f14a214642808406872714f45d14261974609842c78515149509862c78a4b14a2293c13089f1149214045268393066b194c0cb426184c2291c2c78a4b05a60c1430e8b910a32145401e8a4f066a2f2c0e383b105650cd6169861d060a14640278a5d0a0229345288a2b1eb60cd434783938e4e295a19ac56310f623fa130c58f1496098428a8a4884c3163c525851904c1069e0c381a6850b1c6c3d842618cea163c525856714a212fc21383910eda1b1416989d1007a05a4130861d0a0229342b181910b2a28ac44482f316ca09fc34b86b914ad098625f84270eda1b1447e8993129627c4818894d114200e434e8285112a21941c9843104c2125c67b428585ba00e413481690fc620743e680f11ce624dc74982850e6e0cd233ac58f1496294425f876d117631ac33a89d102d216542b18b8e8ceb163c28c8a4a8acf29442b384bf0eda146428089d1149a05a47278e8a872715a476242618bf612fc1308b210dae1a743ee8e8e86570b7401c8b950726353c73942d3a1462ea452a8be305a614446d58a510a2a2f9a169c511148e2f8c5d48a510cea145416982eb06561884708878d17a10cae28a891285a7420c523878f13e22fdc52c8269141e0b4c52a8515149217dc528867514be1a541e1894d14ba22f419585190f9a2fa25fbc0311b79244e52c8a55122629425f3ca591227420c280891297c729543c789f11456140428a8a4d1492146482a478f8f1e2e3e2808a4c8f1f2f8c3c7830913a20c145238a2b117e144452848bf832222fa3c7cbe314562f9c2808a4d0f1e1e343d287a314be291c5fb8a508f1f14045268be70eba14545248a5517c628ac52c8c0314a21e3c3d38b8f14be274434a8ccd1c862372601c5152106139452c891314a92fde5c7819113a12f9e66b8ba897c72ea41798515208e1d748418bd18a2229442808a4d14be158c52a8a49081221e452b8727149d21e666f88dd10ee30ec27788790b9d2f163c68e388ceb1df43c28674978725a465d85a29753383c5d14407880e274233ac67514b9244e2c4891317470f0c52e4b8f949e2d4628c823c87871c7452742ef82ee0bbc1e14499893209043ee4b4786ce332257fc69d06ca1d3a012c569004a164a45fd08314bd19d60188a588c9319d45d54199833219220efc1df0e7f24d457c456580d2138a22cc06b1c0d077e0ef820e84772d6c57b41df95e2077c5448609140e17bc57185650bc611645a381a318f6381c26f83f505321cfc11d868883bf077c22d45b180660426084809683bf1d1427f8aaf03be143c7f641df95e218f42f181df148216c41f98bf50a2e10dc2de8c6709c62d1c0d1819d016a0a3c01d806900b222fc8558ae28b63178c5788aff0b6242a41738b4796b63cf20efcaf1184223744158337157e1c7479e8ebd0bc60fcc28b85bd13ce068c06386db140e077c1544b41959e12fc5794b2b9ce62fac4fe4b218f0a3b2a079c0f3143d1b8e3a286e2922f245c57d4b1783f23e2a3b8c771164125363c2903c8e0b13944a646bd8ede1c12009c0130d7917163c285c495d317bc5f148bf8bda22fa467c19115851f263b788ce84432ba476041198f920332005c5f5001502be3c2822080d302bc0344109821201a206bc0d700d102a6054806881130224034401180220462007c00f0231036e00780da962728245fb8a8a8b8b0b742e24b0393d228245e28a8a95fb27944e989cb1a822742574c75d1a02343a54dcac3157a2ae455a8a7d0d2a3992529cafb122e2b924decabd15862ae453e85d1154526ce3818ac09363212c4f249a98e4e2b0a2bac9fb0aea2ae24d2cacf14ea05a44f449999816309c530428185021c9c338848893231c0c50949619486282455889e91bda2a2a4a6cfd71f9e13ac5ee80c713a925264aa89d313e60b3451642818e420a02484ca8714fe29ec4ea8a61121228ba3d6c19d03190a063948675041e398410787270cea19c4335828105d63d6428887b10e2d0a0676c88af0c9e042c28887b11856145428c902115721404627905911ba237c34a882b116e1eb414044cd957a27ec56189db149e299c2668a7c92831a5455c493395f629745218ab1141203f44f44897878a225c1df45378a6e2b4248bc695159e2ac45458b412071244e52f8a4914a2174452648c786d6097c67348bf8be217bc5038d0515110446088806890b33fbc42c8294846b12141df83bd025e08d402c48998b122bf47764897849a377a1f5c3eb07a9222e035909890ff02cc7a2487395fa2bd2438c8db0ea1212e28c820e8883183c69390330c1e147c28c83950882352c25548098d1639da400ce6d06fa17744d282b11be91ffe7dd8ace8f971cac00147c9803e18d23e0c723151a08f428c803d1e9a1c8c11e851913d613545738a451ed2282c6f68b768f7b1c8c7a641d58c5e0c143d282790a2a075403990368e7721fc5ec468595922b7c542854b155518c67aa86ff1e1117967a181ed1f262ff42a58cf115c116be2e885fb15a507b6577873b15e907162888edc803f083c288801f0e3a) (ReplayFast.packedGroup 6 0x83a34ec72b0dbd199e34786670a222b2234dcbc7185d199e3a2868f0ec22bb41c28745138a1dec6c2868f1f260f0c34586370cce280c55d801f18f62e2c0d183cf08b22c9a333c745138a1a3c3b08aed136e24844b7869b0d3a3d2c30480390f46218464b88b504ca223c63f85630f1d099630482650cce303a3d1c68f1aa23d2c1e18f930d161d2c218477b8b121a3c3b0874507860e443d8877b1b42384451e81910f1f064c555477b8d1e2cb43b0c71d0dbf1d8455e43c387861c7455d86df07861c746af47618d1e2aea36fc6df0e320f0a2d0c5a10b060df45e446df9ba60f0e36f860f0e621c8c6c383c30dfe3cc21e1c6df0c1e1cc439183c31b0d1cc636f860f0b091b7e7c986df0e6e1c8c39847379b8a2b9a398cab90e131a3455d46df9f2621ca33ac7bd15851966007872c8247048c57246318c1e16e22c1c347112e0a4a2bfc57f0f01134e2b184d28aff189c76744e1818e0ffc154cc8f05510d362ac834d09c1159e340834f816a0d3c6ff455b91a229ca270c559034a138414c453987de16fa270c559034a156c34084e10b7d14a64f78a2f015e28b224bca110e8a288c3b78a11143e2834822852888fb1c9401140e381c6099a21fca0d142627343b089ec87871bfc57641ef8c1e1abc72c8b8b03de3dbc2de4249849227341668a0c839312ac1e1807300de07248278d3f079e35821e1cd4d0955028e4ed80a315210e1e30e8b9e86e7383428c8511202214545b885e30c2a14041b9843e86ef2b4c7848a8115ba0e1c56243738c2a1e94178812d06fe2e0c15985a303a21d6c06d86df11dd0ce61788e030b4607440c38c0100062b0a05cc0b907861cbc37b90670672145424b43398e5e1bdc833811506ed033e1b38cf481731cbc75e872f0172033c2b381150317140411e40df8e56008a067c2391dbe0454397833901be02e439180cf0c4e19d40c8818a86731cbc05c872f110a19d41b982391dbe1df4381833905d619642048723019e21e437f8ad486e7158c23e418b8f1e062a11cc7d50e121cbc2bf9067047214541e142398e5e15fc83382fb06e61cc408a858310fa21dc58c88dd04721f4406786310e9908e64a8872f0afe419c38485190cb214042b3840905f6193c2f1862f0b9614e40d681b501be08e470145838e5e15fc83387090b0614640c545838cb21cbc2bf90670e1214042b3840906e603842c18d1701bd160e397857f20ce0bec384837312a21e9432c864f1c7208e415a8501017637542b343d38a361dea1b9c72f0afe419c08a83730e5e15fc83383d3110a19d21e9c72f0afe419c1e980cf0ac620ca2c0c5810b05196608a86588aff1cbc1d6411592a21cbc37b90670e1204543d186750f4a3b7c1e980cf0afe037c39b818b032220ce28085668e6f1cbc37b90670a321c2639786f720ce20cc4a841158e5e1bdc83381150e6e008a08ac1150cea1cbc37b870920cd045639789510dee419c30a857f01be24dc19c811516860e542808edf03162f043e149d1856217822bfc72f12a21bdc83388fd0fa915f62bf857d001125363768d090d8524de1418ca08cb32b4c32c8ade87a71cbc1e949139dee23f61758034917f1b6c450cc3f11e12216384872f0a220dca441c5e31c2120ce0b780b88f1f1c343c747d58e060ce23c7c72f20ce14641b9416f847a05bc77b46b98f521acc44286b88e13144424b895102661c2239bc72b01711c2638483388d731acc00482730dd919d633a8ac48747364c1d18f628ceb196456445679556196455344c3801e2fc439644979532196454a43c3950a196454043bf8f4a34ba1d8c37b06fa00221d0ce6f11ed0e1e2a58aa686ef13541b9c23d01710ce67d38a1c84730dec1be800906ee0dfc3d28d2f033608e460683a11e3a31841d184c309ba137c7998486847306a47488b3701b6140411e872c83371e9401a8057068609dc78e888303362f2471185110471062e4f1865913bd02563d48d93077e0ef40ba827700b1003e19c8b8d05ca0ddc5ed82b3001e0c74128818b045a1b22007c095029e003a04ac095029e0042169c8670565098630980cc81d7193c3a140238046083a053cbeb0656223a011c3c31b7a146428880a705f6291c0118a2b13a2294445f8b8e814f144405382d30a2a008c2808a4d1cfa00d48418a4914b2294425f826114be1db407585631066222438d8b65043d029e1698515149200d452c851114a212fc4e88023145609843ae80a713e218742808a4d2106297c1d880eb0ac6291c44688890f3621dc5b28a5d1a2e1f5447f40a78a22274484180231456075c3ae82d30a2a292401a8a5914a212fc1308a5f014e1e6c419860f0a023fbc2408a4d07fe03ac2b1905e814f297c51582cd0c12294425f82d30b8623f44a58a470216064469c8567014e2112011c37309be0b4c17585150a3200f44e88373006a098414a8297046e14442808407070e18748488e1516e6177c01143879492296452884bf031e08dc1eb89f1206206a46bf83f510ca21846c9881d111e2cac52343738a320b4c1758515149200d452c829d04c2264c4a589d10a2214045288a4d092e101c271809900d214ec0e389f1070e2e6405d89b9027232c401c876d0ac6310c44688890fea2d9472780ed17b2091c16e8372870f0b4c0e682eb006a2964130835b0cea0e1c1be8a5f148e)) (q (ReplayFast.packedGroup 6 0x370435587270c9a11e44e48d78910b1c744d343df933614441ef47d58166083a2f0c5e11cd20ada3e8c727134d1f0637b89c28ec31bec4cf461b85f2186a0f6c7990e2d066e10780a78a221f443b080a703da2e9c0cd90908ec322143b044618c5231920f6c1ed0faa28a20f6c461158607b457d80a70c5e1f048028efa8f83083c28a87c1158527c63d8909089cf17dc27349eb8cd63cfa4f2c64f0b7527162988abe85df1ea417749a9806600224d0c6251c75254655f8775156924de5568779154924c655e8779156924862048878920f299c6d58a3491df0b0c716897091a31de4457c6271355139e204869f09cd225e391895e90c71c8c0668863014d07b639381ec910b2dc405348638c520332419c60d01991f7e30c80cc8d1316e421b86888d5b374c78246758c220332336c3f3069a160e27180b50d022e843a1452398e22c7c7394131846e04c402c4455868e160c1498bc900de377a01bc9f3145a29b46c48036874717c446e88df187622dc35089590fbd0a1650289e5147e03f4556410993420422053c637014d066e14281ec814f189c5058a8d0326212c4f587d51452029c17d8523172e20cc57386750336216c5988be5035a2cdc701853b06fa0ce606d8ffe83371f545148a0b151a189c0c9884b014e148c5cb89eb10662b9c33a8ad105f642ec730829d1566102401c896d086210bc57a84b107ae00c43d2901115f604b419c837307620df433686ad0746066c042805909ba1154243483385f600d40f6871b1e19148e4f58a8d1066008430781ed10c6148a419cae70bee19d46d58760814f1f54514884b13d6189c5468a0b14ee118441980a7158608f4457872703da21ce31088658cf62eaa053c0210c1e2bd40f680a710c722bc324483388c23c323eacc110faa07b22e2c4a9103514de7d780311dfd1186018871b03d9029e134860915a22bec29b85c508c22b9c32f8add0c1e029a3fbc16905ba03ba3eac0311c111ef63458c808ec326a40f6467595662914063840919e518c62a7820e8acb1e9c68041ed8ec22a84288876115422b446e98edd0f7a27ac33a85150fa21f545468af51416182425f80390e6e2bbc57d8653181622d464b843107fe10cc1eb8aa10aca183c0f68b768acb2bbc57a8afb0ca615940f685011565159683685bd0c6210dc69a819d170215923eacaef15ea2bec3298edd15a218a428082ff15661c5c0f684590f611f466e989068f7b1d8428c8aa08f73031406087b887571e6c17d834702970ef41e2814b075605e2127c38716e6093c13f47a3895222ea3c7c4a910911d86561870107851d2e0398f6e8e6f189c0834709964629ba083c637020d1a4638c8ac08cb32b0c1e1c72319a90e1638c8ac2820f212c03581070e46299c08387230e322b0401e806b07861964083872314fa1c0c50c8ab513b60e144fd839b2159199e28c89dd13fa0b7401c8609116a205c61781ad0bb50e161c284bf0cb20f0c345803905ba087a254c2dd007218240b484bf0ff22d2463580f11afe2fac137c09917e5087e30485d90cce176a083c06b043e0f0c53b8a8d1712041c1378a0b095214644f5803905ba1c243488e108e130e1410f8a8d141618240c984bf0cb20f0c3458da10e0e2b745c584ab0ccf0ffc0d686668953087c546826f1416041c0358a77148a12a428c89ea8d23374c3d844a9858e0e1430482691712064c10f8ab302d200e40638ac301de1c743fb8afb116e3dfc607426f820e087c03586590786146401e8ac30e3a007c137839b1451041e10f8dd300d6064c32c821f1e1a1ec4220852280d7083c32c821f0786041c6f48305009e09bc514806b1c0e007c561426f843e3822083c3c30cb214640c98385043e1a2c0838b8b0bb60ffc0d6826f057a0bc43488723156a1c8c28c84a913b51a4e2de81871ac112a639182fb05e20af438688910f221a2c5c585190e4627ec25f87230d16176c0d683ff0c1200e4218885b10ca2c3440e81e7031e16f47b784a90e321d6c1ad8f611a051a465468b8913d6282c5598a45097e182401c80c7054a218c218426f878619643458519020e176c0d68b8b07fe064c1c2821f009e39f43e88edd15f62bbc4bf8931138e2a345c489eb14162acc3498691097e182401c843110b6218464b8b0d0f8a223c45a826f18fe1cdc0e5870309da04ec05d8b991cde0e9c20d80690529041e10f83c3020e1a743848a29125e3d1a39bcab31fa62912384c72316fe286234ecadd16fe2872083c21f0e0e041a333c431169a30ba32cc385043e1cdc3918ab9070a087c39b87230e110e16439821f8cce087c3b08af2843f083c39787450cce212c7c983c30d161e3c6c285110a022ab4776838505f6087c43b8659147e101c730869d171632645d581a507fe16dc5c084ef09c602ec034841b177d1a763338ef88cb3199c4d88745155a3bb47c983c30d161d2c68b421f8cce1d1428885011dda1cbc76e88dd0cb21a7410f46598e8a199c3978f930f1e36142888edd0a023bb446e875106b60e1417d884b16f6001c6b386590dfe361a32cce611f260f0c17d87450d162e2c8368c991756304c0d28b810a6219621c2c74507091e3e3a287031b420e44397866713620f0c2808511155a2e243d881911c2228fa333c6670f1e14646cd478f8d1e1d84764477b968e2d1473c46678cce) (q (ReplayFast.packedGroup 6 0x369410741ed929e04cc4bb81ed128e0b2c016802b005e090c2e541ed80fe25ec4a7813312ee01ec4ad802d00520f4c184893f0bea0f7c3c481ed12e50f7e03f897b07be1c7c4a543df826625fc4bb8309127e17d403f897b129e1d74017835f01ea1c6c4b7430985b6250c184896700fe25ec0d1873d1fc10f4e4a7897705c224ec281820e861304cc37c897680ff04cc03f42db82661bf44bb41ed985e204c0f4cb3103ed07563948022826701ec0c9895a80f701ec4af40e78dee25ea03dc07b0e3a25ea03dc07b00ff1bdc4bb407b8b8608f4288807a80fb1c0c4a1407b8e4625fc016802f00f621f458c85cf0e4e25ba03dc72312fe258c2b1802b005e13c203cc71d12bd017e3b6874c80bb13a4551405b8222025a022c13b1435010e55e8031157d010658486f30e9900464d38a4d137e01e411e8511149a26fc03c89a7047a22144e1885301ce268c03e805b00ba010c02f8041008a1994008898700f601fc4d582db1f9240fc1848889136e2d9447f868b0d2a26ec0ea899706be280a073ca4d137e01e4073407d908e1b4c52689bf03d201e652689bf0022261c30e80790eba307c03e81ed138604cc4688997137615941e941ed80f21d744298a4d137e00444c38031172226ec3b7899680fb01e442987450022261c52689bf0c3a26ac29b8763060a013c4e1407990a61d140088987149a26fc0f689a30976262c5d389bb00f226ac51582db061222241ad8b651c2a30844c789b706d2280a03cca4d137e00444c384bb13162e9c4dd861d03da01e44e1807d00be017402d8045008201fc021851d0a361444058899b1232197c2fd83df05ae1b5a25dc079139107b603c89c3149a26fc28087c080f3214c0088987149a26fc30e807903da013c4d589970e3e264c1af8a29061301ec03f82db11722f6203cc8530022261c52689bf00fa01e403d82bd05fe0c2418282f31316260c4cb898f06c60e7442287f510561aec4d185011f06267a20ac677069605f2208c34d09c60fd45ff8298871f18ac5af42db8ac6214a131c2e71a0909463128bcc8023004445740a9868e3c6a008c847015200444d381258a2a08f2008c125134600444dd805b00ba010c02f8041008a02a4332899b03d226ac2e8885283d3269c0f2c5110479049605480e680231934008899703ca263c0f48be1024907a603d807f0c5a146c28f850b16fe26ac4c189a3138e158c3b18714824b016c02e804300be010402280a90cca24642f581e5131e06d44cd80e70249079600889970f4a1cbc0548b571fba269a073c50101cd04964d184bb08122d4a008c0a900220b744c1851901cf08f44d340118e06262c09980a903ae039c8158263063e0c9c1ad8993135e30340428e031732061c0e88bd51f96094418e872b024a0042073c7030266016c02e804300be010402280a90cca21144248c6b01ce17dc4cd851b13561cbc03d807f145614542cb8723123903a61758c9881cf325c40b87f51316016c02e804300be010402280a90cca01f403c807b1b1e07a40c781ad036a263c1758b37052e02ec04c80e71306147c1ee8d968153010c022805b00ba017c02080a912321bfc42340a981d2063c3e8807d00f201fc20a899b015226fc30782db13761cdc30484111b1e079415e81ad1cfa17743ae83ff071e2e4a208c60f00fa01fc40d8817169222d4368864f148e16e216dc0a9137e00844c58031139102a6054876713761bec4cf847505b61d9c4dd875d0ed61da43af89971356270c2a886771d1902a605482db938e1bdc38c89c2815310544cd860b01d2063c021805f008a0174020805b0fa2336403e8079015226ec3478b93116a22c440b8b651b1e079472a82bd059e06b41ad82b3131d02a620a899b0c1603a40c780a91b1e2e54464870e8153183407482bd05b60b3c16f82e31316263c4cb8983034a06742088c7d0d662ef433c85d90b2216e414a83cf0151105620a80e90ec21dca457ca4d137d1dce0c787730c6e26fa3b9c9bb0c22181c3b3807d00f217742ec81ad0d1607948068b92882b083c20a8515137d10566ec864f0ec226ec20a80e9031e01f403f8607115e205c45a86d70ecf1dcc3b38a49138522be03e80791b1e079415e82cf05be06b44c7899707620aca3b0c761137e00c44e185150f831c044cf47618ec2382c3e040e981d2211e44289c281d303a432646d393561d8c42941338efa22ba074c7d1149a26fc09980e9052e0a6415e82fb06020c7c4cb8983205622f442389c3116e283c36989ba81d329344df813301d126be4c783630e4a271a45eca4d137e04cc3e880310e3e1f544dd8993132e1b4c16e88bd0f9a098c525835d181a263a099c133137623444e187d5132e1e1445747d5868e3d42099c0310c2a04cc5a189c313561df44cb40e9949a26fc3e880e90da626ec0188a0f13851b4e021805f008a0174020805b19b21b1439b86d281d31f544c18099149a26fc021805f008a0174020805b00f201ec45a87f501e203a415e82cd05ba02ec149898f132e2dec1a383a7138639f450546d380fa01fc3698b930c9e19442f185bb135d293644287c094970c7c1a3902b132d292638c89c6948f0f5c6fc4a2b9356271c7e485631453064c4d14a0f80be017402d80450082010c0108a0b8dfe2462501c7291325272638189c28c9b1c0c4c544798cd6) (ReplayFast.packedGroup 6 0x1c8c2248165041d00ae224823500b60b6c37b86f915b61c9c576870d0e463c1476a820f1e1600ac0b2cf310c8219ec33c80b5118216dc426829914ba0c7c09383170a621fa42b0887080571c343918f051e161bdc56782db0df22b6c393864f041e3b543a788dd11be238c43b88c5116e1f34015867b0cf202d4460872b07e616dc52e8a8b052e0a6415682bd063e29d463687b3141211cc4f4402b8e1a1c8c7828f0b0dee2b3c10786f915b63b54579802b15160fcc28b84ff0cea138c5588ef520f613a413181650d120ffc01d83e500d10b6e37b86f915b61c9c576864f0e1a1c8c782820f0a8212142a68acf1e1619ec5798f311caa237c45b802b15160fcc33a868880b70f1c02d82350e1a1c8c782820f0dee1be456d8ed50a621c9c79f8aed0346067416d85b909c6178c41980b31d0a3cc43a78b671ead0b6e01f82da80b708d437b86f915b61c3476a820f0ac20f1c2068f3f0346282402d846d016a0f8a236c70d0e463c1410786f70df22b6c76a84e307e60fd454580591a3211dc53a875105be235202dc19d041e0a3c14584e307e60fd41f780590222016c09b84f501f21674293440d878e1c3437b86f915b63b5402983e2878f1c3437b86f915b63b541078c91034a3cfa11ac70d0e463c1437b86f915b63b541078235078e1cac7cd8fa505ca34641f185491922069478e43e3841e3cfc5d581a5007e20cc33a8059090e166465e43c78e560d6c1078f9b1f4a0b9468c8f3f16f606944c68c910a6108d61e3872b0e1a1c8c78286f70df22b6c3938aed1daa0f8c33d8f3115e638d446e887706b6083c7cd8fa5046a2dec05d84f520f90f8e1f1820e878f1c343918f050dee1be456d8ed5041e0f1c1f1c055016a230439585b7055a3e6a1e3c5610e1a1c8c782820f0dee1be456d8ed50cf608d61ad87230e563e6c7d282e516f62634298854100921eac11a437f8e3e293a1bacab109fa2b3a196c46707c508fe34a848d0e9a237446d8c3b114e171c2478978828b1cdc0a241bd816a10420ddc6790b8105960ce86750b7905162068aea820b2c6446f8af10d2a0414566808f00bd04162d68a251632237c4518b4915e21a5455787450b862afc066871d15ee3a143a788fb1612193452088510e020b9454e8fef0a2615042878c6513ce40845448a07081200e43eb843107ae11b427183e3078e01a205ec79506fe1d6a04dc65d0cb610e2047c9351fd90006268868f0d8a077c0d6872b011e22dc36788ab00021912047ca5b11be3cf43a989710eaa29cc520835b1da5000611f872b14b612fc54484bd096e2bdc34786c509a2077c49481830422023c46e88db11c220ac61d88d3114e31ac3808643153a00041e68c170a2e279c04d853d0bd610e43fd81bd03760dc204dc9e712521ce41968374811f25c43aa8cdf06da06f4408859080031cac52d84bf151212f425b8af70d1e24a445387010c862a74225851710d6200c4f3804709e2000432680bd01360594082808f02891ed637e8a18858b0b145038fd5148105860b381610ffa10e23c4ca6b03222b123b9cab5119e299a0fbc1f714f51d9e50b8a131bda27323b0cad700622b6a3afcaa313f61dbc34a81b51a76227a36bcded15010e8e504876313f90a9e06382cd054d00460088d24805300a400883a28da700a400887b88da300a40088e2e893300440148498845f0044117409d80220272363c0111d1d0dd60148374811b00a4008808c880700a40088402801b00a4008800c880b004401484048d47004484b456f802200a42b7466d80520044351401d8052004400e46658052004463f464d805200446dc462b802200a4698416b805205aa2f5c0291a35000601480008b9f00a43da4597805200445804591805200443f04583802200a43ee44f18052004436340618052004403044d380221f62023c011008d12ee00887d2887300443db442d8022202a1efcae515622a2c7aa89e9018e14b21e9c19113990e4e37f89fe861329a42698a6485b70fbc0888baa83ef29840c889d483db1c7451a41e98bee2062099c70313d9039e2fb81b5194a3664204843880ff284c3818a8a80fb0adc1c982b280f728dc51687850efa28fc0188a4280f31bdc560402f9caa3bb43a8402d8df62a42014c02912ee01e4073402b8c0a302a014c20f005214544a94029841e00a428c893a8053225c4bf820f0326256c014856300fd00a60c9895b00fa109c015802f09de21f4430802d1286189c4b18d2d0bf600a44b3402d805e064c4ad820f005a217c4a3807b00ff14444b1407b805e064c4ad889712fe00ac277887711ba21f4430807d084e01ec4b5876d1a5a17ec3048967127e3124754407d92e600c44bd807f006225ec03d896b004201f203fc6ff12cd00a603d896b005200bc01089730c1212fc49f8eab085901ee099807b005200bc4bb820f0dee1bf437c897b1286259c1a6866d12a617cc0fb88a3169210bc1eb858280f704cc4bb807f00f61e84073407b92c607a4099897700f6256c37d84ff12ad07a616d81ed1a5a07a442d42db826625dc03f89730f3e039a121c2f716c618940d18345124d07b603f82db128604cc4bb85e30bda17cc2fa85e712e6254c49f896703460bdc5b18d930cf233ea03fc2db128604cc4bb807f12f61be44b381ed0bc617b42f985f512e6254c49f86770346)))) (q (q (ReplayFast.packedGroup 6 0xfd40dd442194e62afc39a872313d63c147b9823315d5035606a8f7d02020354210820f0a321c0c50889cd087a144450d877d02d214542808a13142e04ec07d8a0d178a029c21f859508522864274887711ba23fc34587271d5226b207dc19101f510fe446888910ee2d945ee88ff143e1a2c754443d841e035408084210a22083c38180fb143614644e68a110e8a14043d88a17208e06445064421841e146438185e3060a2dc42b285150a02150c0cd82491426288c4e685ef143e108450681079436285c09d8c2910ee237447f8a190e4e041a210c3052151092628c8515007a340412290251ed1035608087030bc6112410785150a22140428c80d5021e0b0c810822104a60cec12489f886772dfc0cd82fb1fde2df4107856311fe237443b84e909d60ffc05d8d35128a01a45bd83a71c7d094e10782fb020e3464324424994f61824556410f968640444f68a1b142e27345068249087e04ec0638c29143e220425588311079035610785110a2a040438180d50afe05343be8a1b13fa008412940d5841e0404015810f014e03542cd8723041e145419d43c39122083a19dcabd0c1229f206ac723041e140428a87030bc61e3419d89ed142617dc50f84ab0d5e1a4c84783ef01a90cee01089fb157217dc448414d94c228441e189f2821f083c28c85010a22145408087030056043c19d814d14c228441e1c5f7004229b20a6c20f0e06145428885010a320cec1e18a1b139a04ec661814d00450f0e2f18021070e094c2b183410e0a21dc46e89750e523c421a0c021041e0bac7f78bd51c4626e403483410529094e1298a7e870f29ec2fb8aa886830bac0108e230176083c2b184eb10ee23746e38023068221ca19dc9f313fa27b44fa89cb13f200842b18191140227bc20482eb13f621e43938c84821f1d1410785190a02144428a87030bc60b0c11087b11c22043c4f989cb13de06444fc410f8bc6083c28a850120421c0c11085110e8a1ec47088217021e0a3e530860914e1085e10785b90b760fbc0ce8d0d09021d2c443410f8bc6083c28887450f621c5c38185150442384481082c30a02193c10b85bd0676067414781070902138c394872707fe14cc011810b1a420c9c0874217841e14642f187030a2a088428887450f6238444a4850107ea0fbc26f85b7109a085c30490588677083c28887450f621c5c70885190a0214542de8437051e138c2998c6719221ca4690802320b203fc4844217841e27544fa8a87145e298413483630676213405a80690c9201640a28e77042d0cee530820f0046347442285011056301453d42c394fe27f43048aca84a717dc563422193da284c3048a22820300ac57b810115ca083c28a85110a0214645458f6d0bee17bc5048af316e227045b88ab1159e0bcc5e28afb1f5e3bd47f98f9b0e5221e457641ef88223da2080c02b15ee083c0808ef715b6145454586030bf628245d38cfc820300ac57b85e304a6289c080820f0a3227a428a85110a0207bc110904b14862cfc0facab1018e0b0c57d8ef51852220443b883111ba0a943a681ad0f7907be01e8b7103de06dc61183870dc238e20f7d0610f1a1abc0f7908f093a07d20e0c1c10c6504061298a270bc6083c50485150a22140428c8a8b095618243498af307ea0fbc26f83c3171604043578ef50842072c0c385d3036e24cc49386d90dba05c419d44218202251479680331b5616c415a867b0e2610f21e1ca09041e1454545851913d200e42808ab10a222b3c1ff842100e60f0c0e78dab14ea03543ae87130f1a2bec77a84e9110221dc3f188dd0e761fda1e1c1ad15622b3c0e58a4310be158c1e18ac088770abc04b4253841e008457982451412182428a8a8a848b068c17f825318f506e612281b8884b123c245843088231894206c2e718c90f8e85b8f1c83fb083c1f184e2837f06fc0fe43e58092138a1e3c6790a9e0f1a1f1c20f016a19ec2df81a517be01641e3c4c7090d0dd605a8fc700b10d3e1368235846a083a1a6c20f04c30d3413042db966a1acc4ca800884c31d0c340834f041d06f61fa8486805700ac38e826100561bf437c8449041e286455b834d04da0fd40de8bff0eba1d0a136c20f069a138c05a8bab0b7e06940ce829100b201a43a184871a6a1b9c21d85a7093a10920dec02b0dfa286410786f9156e0fd40de8059034a137c20841bd8df22adc015820f0dfa28641a683f517fe1c6c55d8261190e1d0c1f98a7d07de1c7c527870d023602d40de8295034606742da82bd13f631b430588c9118622dc5b2826d0f3e1e7443786b7156a371c63c81631a3e1a2c55c8503021217642ed8b29062109b655d8911157a1b7c61089591caa1954248862a84c300ac37e86f9041e1c7450c8ab7046b0d342b341658b6e138a02dc71d194500ae37c86f70e1a11241078ed515b62b04391805b00563a1423b867b118216dc597402b8dee083c3868ed50056144c37c8adb089208d402d82db0a1e2a2c01e872715da193c3918f0502ca1d3c46e88db11be238c43b88c5114e22dc3e6864504da2bcc3028f570e1e1b3c0d18261057a33ba136c6f7041e1c3476a851313d21be456d850f151616243938aed0e463c14362867b0cf202d4460872b0b6e0dd452e82971cae39e4109821105320ab415e8583063e29d4636881f04da0e5a0b2c72715da) (ReplayFast.packedGroup 6 0x30e7ec8aa4817f00e40da82cd00823a640f380c3017e20544098b31161a2ce462281b90c820614201436f86be2d846a043618d063bda190c4eb09d203041b040fd83361f0c01180fd0dfe3bd449940fd93be27fc51c8ed101f90c363138d0e86171c0c08042e985d2083a180c07300de413a17ec13314110ba628a84aa851f066c76e874c850b288c3838760849f1e244ef41f993b229944128a7a83d725245658a7f1956277453489fd00721a6a0a1c6db13b504061428a10811b083c6c983f50b7a013e14884e2808300ac0a18101011a178c224820f008208d41a783f507de2ffc5d5834d0e262162020c20f0a2a0a3c011824f041e02342f18511020201045f781eb0a6e066c02785190a0200c438d871d0e6e34843a688dd11c2238c415887718d61f343f2871303f20ba4854808085d317bc5ee8aac851f1c7c0464285941a0f4c50b424f841e0234288810100822fbc0f585370336146428080310e3a1c6c8238d2118ba2374471882b0f9a1c7c0fcc19b01062c5a0f5c7190119013e5f7820f0a02178c288803114d229c4532830914c217bc536804f0e32066a0afc0c712ba30a2027c20f0a32274c7b5883f03f228b40638c29110221dc41888dd054a2dd43a64041841e02342f18511006204040af83910e3a2d6428c871b009e14542808737057a408416184ab035a1c7c011871903363484142876d0082237441582891aa618244f7415f841e02342f1851100620404425851520420b0c110871b0e6e1c740af81031cfa14043ae8787033634843a688e30f9a1c7c0efc02306be0f8457e410380621c6c39b820f0a221454185850109561a4c0e582af07de137c38f8719012e008c0cd853702060c820afc28f13e50406046802b020220dc5ce820f00621c1c51185fb0a2a284a0a1cb5b011904060468101011a00ac5ad4101841e14042f1892f041e144401881010a2a14644c28b6d007a0bfc60f87870336050c0af85fb159629c45568ae10322093c51f415f94fe298453d8a830322093c517414393aa17ec4d84101954e178c4978a6b041e1444562872f0ec21e1438f80230062145428c8a8116da277c25f8c1f02d21e1c56e85631172371a046c5e3041e040437f808d1d7a3bdc0a18a3903be145460f85010a322a0428887c313be057c5b8902f0f122b720afc6ff158a1d7475e870315ae12fc0f5869d0ac631d4614871510ee057c44688dd1ac61a5c1b7844f1006165a0efcef71d7a077c0a182178dfe0c044ef82fb1472083c28881eb0a022a9a0f5c78903d6066a0efc20f0a2a2dac01a8b6c82873af477b820f0a0214543e1814316d623f45b641438dfe083c2f185151502146401e85111c221d7417580d515ae17bc56985df049d035637f8ac5174e2dc48178ad315ba3fcc7cf872b156d023608085e301aa3b0c046840d02020354761808d0bc600ac224820f140e050c54486090bee2bc457184751f46016405a818d09fa2f7c27183ef1a1a072c0e685b1209e1acc2628fc1211e23b413d8cb50b6e0a5c14c81270875063610784751f46016405a81df07de06346be819d0b620b6c82786b300e6423c6db8cb50dd609ec1dc8e3e831b083c1f784751f46016405a85b70cd621fc426852705b601bc2d8821d039606320efc20f08ea3e8c02c80b50b7a16e4271819d00920ba429382db0b6206ee20e8d34828700ac06a81011d86178c107850f028602d45fa867b185a077a0a1c02b01aa083c0808ec30bc60fcc2718143034a06ea0a1c20f07e6138c6d280490531023608080d51d86083c0a181e10a2e02320f0c0b305fa068c14b408d8056035454481011d86083c0a185e3140e17dc571808d0a06085a0eecfb519a21174265408d841e050c2f1802b01aa2a24503860915e2040476185f715c63e8c046847500b216dc07cc8c1157d02365448a070bee2b8c107860915e211d42f18ec31f46016408d80b3148224a42de884d052e0fbc52d82bd05f229cc186835d064e049c0f08acd0eee140c07c8aaf011e025c04682a1035a07745aa87ac811b0c9c1ae8829105e1fa43ed8c6b019610046b1808c83c3144c10741438056035452081011d86178c10789e70286281c0f08a890c1217dc5788ae308ea3e8c02c80b508420a5c156831088433b0c10784751f46016405a819d08420fbc2db843d09fa085a21ec527166a120426581091c0a1acc8044421841e11d47d18059016a138c2a981290a4e2e9424084f7012d0786166802b041e0fcc27f850f155e023c0638c2911021f8c41882a5036a078457180ed2102026427181bb99222afa0a1c10101aa3b0c2f1820f03462d7408080d51d86068c01589e71482178c224820f007a06ec63d845907ea29cc0a18aaf084210a47d18927109a0a64619812714b631542b089c488430354080802b0841050e761820f0bc611640a184218afe077a0a1c20f18f60fbc1fa9099034610a40a18fa3124e19ac59a884d043a00240cc8108837700ac06a8a8902023b0c0d18a410bc6083c57180d10bde0af417b8af114e606ec214884d14b60d7482d8aaf084213f43bb4421805629045448ae31d86034415e82f714e6083c0d18af1037610a44268a5b06ba416c557842109fa2b32210c02b14e6083c57881bb1d8610a44268a5b148205a421089891086234c4f283888853083c05a89268377)) (q (ReplayFast.packedGroup 6 0x1cac001873702323b9c342856112d214ac1478f7d007e168c27188dd11be055c65d8e6f187622dc7728cdb0186194c0348c0b01b6400c54140818c4e1d1403f81930082020456080df137a35d206fc7450326189c03f80411582348414788dd187626f406140818f860f9c67e8fe317fa2b0434a854a80ff083c288820f0a32064c3a2871d1a421c7c01180310e361cdc0178047008200ac107806b0a6e2c3c46e88e110ee30ec63580c31ef63b9404083c317ba07e2035c03105d602a43cd83ab03f61682023c06b0e3a189c53e807f008e01ac018871b0e6e1c7c38e884b005e1d140c980411a4209d438380df156e3b940798aa51a8a2b1a079c79b05e200c438d87370082083c02f876d097e237c47088b718d6302c36a85950c9e09740ad83c506960d241fa89230b7e061c03e40df8e0e008c39b87450a6e2c3c46e88e318761f340618f7b183218a40ef407f808e01ac38f802300621c6c39b871d109600bc3a281930082083c2888b591a4209d429b8b0f11ba238c61d87cd01863dec1f089da808f00bc4ce806b0e3a27ec017806b0e361c7438f8627004600c439b872f0e8a034c2d6860f16b2110c29b804680d7212c01781930082083c5b4807f1dee03cc307904b05fa12ac0d6869307ae037c3458b8b07fe04ec3818a170fae216c3e284e90ac601aa09dc7450082083c55887d710b61f1409d84e881bf0f5c77b860f20960bf45b48041041e037c51385110e8a3bd40af8dab16821b04147415f85b200e43a289a50a6e1d3446e87f5102e2e1414381e681bf0f5c77b860f20960bf45b480410e06285c31387ff11fe23744718c970f9a35fc25f8b791b56284424487bf01bd04ee2888ef480d714443ff402f9096064c107806b005e1444552402f80d6064c09d815f041e144409d806b005e2b3a0afc71d13b61c7c01180310e361cdc38e802b02be050c021415f8e3e008c1b480310e361cdc38e820f02be14443a28a1b1a423de20afc0310e3a083c53385110f360eac17d87d5125e07ec22a41438d7630fc638413b80d6041e3138a3680d71d140358107139e28bc0f68a4311e620e43b18143147e2f84010813b1475050e7be89ef0ac6083c2e88335147628f430787290c92008c7308cc31459041e03585630b121d140c980410286041c0af802f13d206dc61482fb10ee2374478874d00461ca41ef80350e6d050e2b180310e361c7438f873700460da43ab88dd10ee30a44ed406b8b121d140c989d9146629ec0358107161600c438d871d0e3e16b45568aab1a4212fc3b68c210dc623745f781d513f101ae0c9806b01cf379c558406b832629ec51989d90b12083c397806b0f8629947be895506c627e40738aa900422ab43c78d3881cf29941b1874501ce3fac3938aa2805f064c035810702be1bfc01781f70ac6094c7be8143129200843828e45049e0ee4685888084a71e2426741439efa252412989cb13a626c419a8b3b13c6237439487271056050c01142538ac606446148a7113e621dc19a88dd059100be3a28ac513ba29fc5528a691efa031c55a895506c63134639872720b620ac7778ac911ba0084017406b8dfe064c083815f05f60a7c1e48f7d00d6277453f8aa513fa0b346f68ac70c1e3fbc24083ff156a0e2c395845c80d73df437f819300d6276453d8aad13f212fc0ea88dd15461c9c39587371612008a0eac039059a010410784d51056325c61d83711afe10c421283cb08ce0cb4427885506a6160c20786a1089901ae7be84490ac601ac46e88770e0a183c129833a80d723fc47881d500d50f2637f87c307ce3b441e4887711ba23fc55b872700d50a7e17d828316e22f8401a83d30725057e3a2815f0dfe1d8c3138edd0a6e2f84562415f841e14443ae87451dba14dc6548b431412185414f41078e8a064c1078ef701e6183c4258b69020e1d7473e8511057a1ffc76e85370ec62dc45588ef502be12aa083c84b16d23bdc07987450326041c513862703e9041e4258b691dee03cc30781930e06189c3ff810701f62dc408740f38e8a083c2888193008203cc393848888d7215c2c8445d86d2008a227ccfd168212fc77e404794ce0104015820f09aa31c413488df11c622dc3e68c270daa372438580471aa22b22023c46b18e2236c45387e906be195c31f8317064a244402344438e3a00ac021443f8ac63fcc221874082773fcc290810a81e71ffc0cd80f30e062b945458ab11eaa3bd46a240f3942604ec079443d81ae388a21dc06917aa26e207dc7031422273407d8a16849f093c10785110c6e00f40f789cb13e627e44fe81910b36066a127c29d041e3bdc3e183930a2240bc0cd81b70dfe093a1c9c39314110f4e107851503260f4c5f08fe313be1b5c3e143d38ece287a14fc20f13d22b9428a8a8b1bda06062808ab0828306d40208737188a229441882cd054a031c10781410ca61404555414180821cdc62288a510620b3458a81b5054a050461d88b51b9a083c36686cf0916097c2c1880d0302144431b8fb6830306d40208c45114a20c416682a5018e00ac14f87030b5a2274453820f0c8a060405f8637032b140453d4181830206521dcc29d036a31644f0819115510ce60118f9f06be42f2040c03111c231ac28085151dde02020dcc4d3115a19a20a9ce030a76054c19c41859a423d7446f88b71535) (q (ReplayFast.packedGroup 6 0x2be427e8503159a019c4f3823b007212fc3298821157e22d4458872b192e2d9452d84251ad638f41b5846a81bf0d2c14d40cd805600bc2e1883a817f13fc107400f841e037c27f800e80eb00ac017805596b63af2007c443005600bc54480df00ea29cc578863d125211241078ed51d7a03e45718243140e043c02a80570cf20fd44b28bab0a060f1c0c7819d019a279c05f8a4105ca130c007843d01b21cb469a841902f21e542508008821f00bc75e8ed5005601d4539820f027600ac017807514e63b541078d9316de279c5788ebd01f2090c5038ae3151224a452080bf031e0ab405a867b165e16fa07cc02f1d7a3b540158af7041e11d4306806d1b263e8c5b78059016a0ab471f842081bf00ac017807514e62bc41078aaf01f2043c2218ed5026a2b8c23a860d00da364c7d18b6f00b233fc06f4135805e3b540158aaf041e090c09a8d9316de037c09dc2e51a320f8a09ac02b005e3b542e1820f00aa19e441d8baa82330d1c1a6410f805e00ac08740f9805e00ac07c810f9d7a1c7402140f9805600bc578820f1c16188c1f98bf51daa03e433d40f3805e00ac18c40df805600bc5038a4113ce3af476a8af7041e2a246f68ae308ea18342108429055901d6015802f066e00ac017807506be1cfa03ac02b005e1cfc1c8802b005e2bc44948449041e1d1403a858901861c7427e854115ee3b5475e8477155e0c9c28981fd1066143c7d183f513ce0f5c54480590ef6046c06f8c7911ba236c43b88d30fd2395c18b82130c7e08442cb838908d212ea06fc02b005e2bc4020868b09261a7c320866d15c60c5c436908f106a0ffc64b84650855030e015802f157d01d6015802f15e22afc015802f00ea281c1c888e5159a1c7406f8af7064e030a06fc02f00561c743ef8af71daa3af48388c6513ce0af434c4075805e0e44472802b159a1d141078abf0e3a2bdc76a8ebd0f5e0c9c4198fa31922030c3df807513ce097428b80b3214e138c28183ef0b6e32b45eb8f45052e2b8c2ec85dd14820af440440c3908621043f48b65062e19043a74075805e1c7475e8ed5106600ac57b832703ae0e444728acd0e8a112410787bf1272279c52085170a0606346568ae2805f083c28a802f03361c8c38c807509110236310810e80eb00bc0cd87190e4601d47be858480eb00bc0cd8723032601d455140818f1a327203ac08d005e066c38c872300ea1e3470886210b0901d61078519005e066c39280230e421c6431387230326010439b80751582276c040830d06120c9c55a889902d227ec55d826905ba194c1cf4081805e066c39187210e6e030c046804117e2020405d80df157101d6017819b0e46083c28c89fb13b600bc0cd87230e3201d456040818326083c28c808d080e0bac017819b08922dfc5f882190102183c2ea8d9307d63ffa03ac041005e066c39087370e46189c38c820f0186351404682eb157201d41f38ac91596183c73e865316461d743ac8a690cce309a03ac08d005e066c3918abd005e066c39087370e321c8c020820f097e1de403a90ad0d9a183c45d8b230952299a03ac7790e6e193c7a1865300ea183c38440c380560f0a046c02f03361c8c53e80c3005e066c0468b7f0e421c643138193008203cc37988f317c2183c39b8d45147503ce061808d005e066c38c87230b0a00bc0cd8b7f041e146439087190c4e1c8c0208be10c1e1cdc5608ab91032037c61d80c7116a3b8206fc4d71031030e017819b011a2dfc10785190e421c64313819313b228cc55887c313f22f843078937155a0504554408d805e066c39181931546030c017819b0e46023451a40c3805e128c0cd408d805e066c31387250e321c8c5608ab50046083c28c8bc113b501fe51789d514f629fc5e08a60808f26e4034403f87ae1362017c03f00fe00bc0238193041e1464307899d05d611241078407127a01a429d85d509be0f5203fc02f007e267402388fd05d61d140c9820f0a323844203851100fe1ec468c8081074e0ad405d80070186157c5d580490119030e0208449041e137426f8069011a030c1ea87c317fa133c1c983ff09d6113c01c8dca8103101c4ce88fd05d611241078f911e36137c03483d50a76106c0e68bbf1cde00246ef8149077501fe01780471c221d741078511032600fc28c840711fa0bac3a284490e361c74497873d0e6e348414a874d09be01a446e88e107aa21dc63583ff157a13a40fc8aa4807f00bc02382eb0e8a064c0208449041e00fc28c8e110a221d7403f80310e361c7438f892f0e7a34840118b0f052a3b9446e88e109be30ec635834f18323a94328818480ff00bc023803f1c221d7410785110a320bac3a28193008201fc7f780811efa2f5471187b113723f2c68c83e3052a2eac242808c810300bc02382eb007e01040c9820f0a2238443ae807f1fde14643a28449202210444398055016a388c14a833f0176001c09a80230186036c0408a7b14fe0d0453040db95ca2b1c4f08a01198629b2061c5610a623482040c20f0a22146404089d9154a29945588cc313f10206708875d09d61d0443b81ad11ba3924701407f8f860f9c7f1843f17f900fe017804705d6064c020820f00fe189c01f86210c5e1f0c1f38fe30ac62ff43a081ad166e14640a9403f8c4e01fc017804705d61d140c98041041e3b7404085190e4e) (ReplayFast.packedGroup 6 0x146408940af841e144402f8ac10e8a0e4404087b1015e00847b040af841e017c4ed84890722020402f87450f62188455a8169015e27ec16e80c3146a1dcc06640c3957227ec3a2870d05d614047f78e2311222a8c69080bb0072102407787f30fe102be057820e8163068c31482ff0406081c125839b1236303464440af8c6e29f4314805f15821d141c880810eba14644ed80af05e61034280851114322a8c55a8d21065e35241ad86b70e522aec6698921157102be31b8519007a017c5608703143209147b4405f872202043ae8799156a017c38f86b703262a8c5ec88dd187602bc31482ff034602c47fe8b62816318a40d1902915760bfc55180310e1a010c0408a7d04ce2ae424a8245016102be040875d07221c7c35b8799156a064c5518bd911c61f34011870d008627ec69c89db0a3e29f405780fe80bf064c02f40af806202ba02fc03100be02be38d873680bf017c55c874501021e646908aa314322ad43868043015e20fc1c88a35217e0afc5d9877111ba0ffc41589051d2d02be3a280810f32348455a870d00861d744fd874d11be22dc05780a280bf017c50c40a38c6e29f202fc70d00861a54551874501021e646908ab50146237402f40a3814622445fd40a3987640e2040c0f313b6030c040819b0146299c0c98aa30322040e3138ab481e7028c0798135157103ce28f8a7d206627ec0518a670102066c06183630bee03cc560870314320e5428686210ebe2af2079c5c314ce27ec163870d00861dbc082871f0045030e040819b0146299c38680c31582010c3b7863714fa043c55180f30a3a11046908c77157103ce51a904701862b040518a6701e62ae43078e7d1c22040c50c40f38102066c0878aa3146a411c4fd870d01862b04021863714fa18240518a670ede102407986b701ea04ee38d8aba821f28d4823808101862b04018863714fa1c3402189fb0336028c533850d0e36276c39b810f05d61c7c73e850118c2008c0c78522821f28640618ac1006228d482380810e361cdc0cd80a314ce1c34021876f13f603cc1b7802281e7030c071c71f1581030e0c98a35208e27ec0618abd010218dc53e86090146299c5518f6105d639f455c89bd01c62ad455d851d0a2231840c787290999030e39786211c221222040c10f0146299c0618031158204ec3138ab501e6276c5e08081146904ee3a28cb081e714642c78a908187028c06180f3026b143422040c38e322b043a28cb10146299c3138ab513b6030c51a8bc1021f064c55140c38c4e2ad40518a6702d21d14658871915820c9c55e87211576194c3c28737208e27ec13482dd01860e7c4418a1881e71c8455d8ab90e6e2af43138ab50146299c819851f13f629f405788b5187614341338aa281871c644d9408181023d82051c0c3157218dc53e80a30c4e2ad41c88721157603cc4838719157a2b043bc87010ca62a4462d80cc81e72aec31b8a7d1a0227ec0618ab90bee028c3138ab501e606d450c8b7f17c21c643988abd1582226c2e440c38146183c5bf80c281e70a0c061c4890e32028e0618abd0c422d0c50c80f301862af43108717060e276c1c8890701462ae468089fb14fa083c6f680cc8187028c55c8d0113f618dc53e820f0a32276c2888501156a2a8c69084091cf625b2051c19b1a021c343078e7d16fa2d5c15e83071432028c55a848900861c6c3b680c2820b0da42ba40f38a2a2fea051ca19146a276c30789fb0a3614442838a7d0146020c2558039035a394a066c5011545030e4fd8a350582321c55f871f004628d4018873716122374415820f1a7a14642808082816f12fc82b8bdc80eb01cc037827080ab1bf455f402f8dfa29e2015c60d08f10006015802f0002116a007cb8707ea01b2000c20f0002144c017802b16b6003a020c0b709c5003e015802f126a00ac01780f314b601d45448af70e063af402a8aaf001e1b1457c8e8500822b8c1338409020a240c6254041841e000431e802b005e279c079872d0a82003c3628e8500ea2a2402a8aaf15f231d43478a5b15ee194c75e8ed5008211240618a731116281c46380f9148203346c98463021e237472a8c2106b615845bd80070a61043e64b88771cf2165c4018e4708960f343eb40f9859a1b6c61f8d76819b00bc75e8ed50892083c78d82e51c7e06740348d3508362efc7f489b88187003c347802b005e03cc52d8ebd1daa2bdc02a8aaf008207cc0a18a07148202fe309840c80eb0004033c50f041d0006015802f0c7a003c3628001028a1cfa000c02b005e24d4007802b005e019c57b8653159a134402a808f155e24a4020820f15f21a5c67888dd11b6237c54488771876229c45b86450d9a030c39585170002296c4f38b11042a0c8202ac02f00562d6c015802f017e2a2400780cd159a12fc03a80550d8a18f40208449041e3b540878a7301f216f42dc84370a0606740d18b8113ce281c271803900d206ec69a8ae307fe0bd2087c00f005600bc57b80cd159a02fc54480410e7e194c268868f18162afc458872b16ca31c452d40f980ea083c1fa83d7001e00ac0178af70ca63b5405f8a89019a2b3425f80411b2601b45b78a0713ce35fc64b88b510421cfa066c4fd041d019e015802f16b50156015802f00aa00ac0178935005600bc0668ae30c26281c05f8a8909ca003c3628041041e))))) (q (q (q (ReplayFast.packedGroup 6 0xb7401c87f31112204c3f8885b08de04d407883db01820314090842d003a079a01fc027003200fc4898a42807f009c30a829d007e2d0c0ad403f8a22146407f8501036d009e07f81c50a02144407f8ab102ca14644f48019159e010c504861d02f22e4428a803d0382009c52180c7007e290c30e80ff15f6008c7d288f107b223741ff882b0551009e182861d0bbe009a0bcc51901fe1ec471b81b6808703fc77a8afb0e1a010c0a2872700bd05be4508d3c8087006407f8afb0a2a2a2c021874d15e62b6c2fe8acf11be22dc60587271e85059600c81650a2a2ff20b2c01902ca14441f34165884e2b9407f85890a02057a0adcef70033189c00c403f8e56010a00cc03f03262ac431b8a8b01fe2bec5678ef51f5e212c0db801915ca3db40ad872915da3d5443c902705e6237450485f71bd5056e31b819300322b947b680ff007e212c0db89e915622b3c7d7815b1dea29d457d80231f36371c1ec88e301761f34837840d05d63fbc711401980be00fc42589a501fe064c4f4863715162b3c7d78ef514ea2bec39580231f36371c47088e318d61f342c9859520de00645a0403f81fe010c0c98ab10c6e2a2c07f8afb041e1444567815b0a3227a40b28ae502de2d040bc904b14121c9c579860915da1a5c0cb88dd007e40720bcc20f0a2203fc0b78edd02b614644f481931dea2ac457d8a43018e05e41248a2711de1cac52e4179948605bc0b28ae5041e14440ad851913d22b3c0c98ab101fe2bec50482cd02f20bec3958fef1f4a05ec4a2417981fe3b740c981f5144d05be0b28ae5041e14440ad851913d2064c558863701fe3bd457d8dab16e22d0c1df8a43144e12ac15e80c7035a217c15283ff10562e2c46e868b0e563e943ab4165841e144428c81930c6e03fc0af8dab16e225820afc91715e5056e0c9863701fe18843078a5315e505060c381d0826b00e43fb411387a216e2006c20f001a057c0898be11de206bc0cd411382be044c006872f0ac203fc690819b1de21454081c72b05f603cc7f782490a3239845d5810300d2137426f843716963384298800701ee01c40378bbf0846073c241410385f63e4414b804902c903ce30787ca801b017c079872f0e461ec409a810302be0034079872f0e461ec411e851903ae04d412786f2801b1cac01181350de61c8c184819b06be03cc39787b1001a056c163815f01f608f47778519036a30746cc882b108a1c9c34f852e826b04d43938140826b04d40ad83090e46066c395802306be00342b0816f000608f477785190d3e058c46e8c3b0e061bfc0228ed105d614547f785251c462f542fb81e9137203d46ee86a1121a2a940448569080505be39180f30e5e1ec447e815e826b03cc39787230f6218bc391819b0e061bfc02290051da1040e0af80fb82f200d2079c10300be05bc37980fb02b604d40798309001a1c8c0cd83630e06011438b81791dde058c46e8c3b047a355428a85f70a4905e6010821682df03cc708815f8e06011207dc1351c72017c09a8ca90e5e057c0b7903301f5057e09a8ca90a3203ee379872f01f61ffa09ac0ff0269056e4fe810f13f104d6081863d0e6e0c240a18023026a00340cd815786be054e0008f128207050408187450e4e34820a1c72b00bd0506564810f155504d609a8acb0ca6044c56441359132194c0878aab02271c9c3908d20821f158c081c0ff033503ce07980ff0336158c690872f0ac2040c001860f0f8503ce07980ff02071cac69040f38ac203fc69080030c1e3bf2006c72f001a0c247d7877d0869003607981030eba00345be8f76801b03cc081819b0ec62a942b6856b0e8e1d2476d872f1dba34842f186150c5a18bc3108ac7047a29fc1d18f650a32102445188a513ba2d24418800d03660a9c082c72706e5040e07980ff8e46017a079c72f011e3c543ba843481df266460589f481a712fc60582d70865030e4a08abc8147080c11882048107017c37c8abe80bf030c021c10300be2adc386808300862602041c05f156e26040418a910336028c4fd805f156e1c3438d8abb0ca2140444881971545028e05180831521028e051851913b5028e02f8ab701de028c28a8a7d01e62ae40698ca90a022af455180ff0336041408787370e362602087cabd0b122ba4498869081a7017c069410580be2adc32f869081e7028c02f909101a5028e07080f314320bfc28a803d014604145d3861d1c2a177c5b9824d04fd041602f8ab71572140455189810e1a010c3c380ff0335028e51a80ef0a022a8c0518ac10e3e1e1c3cd802303360a3453340ff81de017c55b88e90d9503ce02f822481df144455a40c38d22028e02f90ac8107083402fc05f041d02066dd88d706d5017e04087110102017c533879b0f4a1e443d3851514fa2ad455e8ac103361d7428c87130a022a8c4de80a304923fbc4fd8335157619243948345016a008c0428a35010625141b483ff07b1028e040805f14ce1e6c244405f8146030c50c8f7d01021c440618a19041e14644ed89fb0072020402f819b0f1a2af40778ab90bde189c55a8787158203cc51a81b518ae11f2079c0e9031e171473940ef80be066c3138ab501862864107851913b6109c01e80810f1a2af425f83910c1e0e6c4fd803905ba1d6410f40c38102017c0cd8787136502be0d6868b1369017e02f8ac1015e) (ReplayFast.packedGroup 6 0x1adc55c81631575016e02f8abf0dee019c53e805f157e016c302813514ce0b2c3b58a910b122b04289870f11861c7c078405b80be2afc09a8a6705961dac0338a7d1522162455e804115821c7c0258a190a2603c4461870f0df2178c0c88ab700b616ea0cbc299052a068c7ef419180be2afc2ff8159031b2adc0d189fa830b07844fd418183462eba0bdc04b143104d602f8abf026a1ed20bccabd00be2afc30386050bda27ec53e861f157105c63d4866f01bd059613c825081831ea4060834b0aaa131c33e85ab076e1bc2060c7a90182059449586e50f75059626387a90aae037c37485a481831ea4060874311da24aa0acc05f157e182c2fa860114fa2ae401d8ab6829309e417b83bc813b1b1402f8abf08fe017c55f86070c0a27ec53e82f7013904d602f8abf0dee017c55f8ac1175e1e8408c412f848627ea078cb0d16ca017c55f8e3101e104a617283b107762f240a48bbe81d7017c55f82e101bb144c4ed405595222dbc4ed404b80be0152024cac10083017c37b8abe807718445fa8013007619c41f98c7b02c900ee0098bb107e631ec308851521022fd401d8c670096010430883f3002600ec2de8413030207c474b4041815a161c76a403b80260fcc63d861102f100be3598bb48027184428a83f30b7a2fd401786770026067476a4013807600bc30884ff0a1e145428b83f31ac22fd433d80b509c6012414a8311026a04a4460866b0cee42040208013012e1cb406e837902b100ee3088bf5005e19ec1f980eb025e00ec35790851ac2423c59e8009016a104c2d8412f8c222fd4017866b0cf619dc1f9908101d600ec6b080b51182138c39681290082056415583830d6626d2020c255043500ee3088bf5005e19ec28b851507e616f40ce81cb17760c4c4da861700120ec40b886d90dba243c1f283c0805f184428a8bf500761a041f990810ab2138c05a871d005e2afa01dc6110a2e00ec0c085150a1e0fcc84085bd17ea01040ce817b0e42192432387ab016a138c024812f02520a5404b85db055e3a9c35283c10621060628783f30c222fd4223907909363ce20bdc61107e616f40ce908117ea319c7ed84e3169641e403440418c22145c1f990810b7a2fd40d38d6102f6319c7ed804082f718445fa86470bb505e65fa867702cb145476a41079fde01a42cf40eb8c220b4c1f990810c2216f45fa81c70396069c28b803b0b3e02d403490ab00b1034e308841701b2035c1f4901f07a9034617b8c64816f11640f08d7080f728d403d871d148501ee70681070cfe29140698a4301a201ec3b1816480f7212c03d80b701a2145451789cf01d628cc51d840913de17dc01c8179147e18842888b43146e1bcc516894902d21fcc44487f110b6164c7f8826f0fad05e605b80d101a619fc28a8a2f01d628cc5228a43147617440b2c511146d041e069883881d7140406840d381a2145433f8627146e28bc0188a3f148a1db406880b71476140451986f318ed034629f80b7816e28fc068815b0ef2041a068c0d114621c040ad40d18a2a02dc517816501a218ec5068a3f00f627bc51786091096273c01c8a430c4e1e6c38d8a370e6e1c1c51c860f0a0212ac34983d709b60fd4069834b01d5059606880b7147e01ec4f78511146e14045198165148624bc38d860f147a410438c81971489059605b8a3f01a2140451985110de628dc25f884b139e0bec03d89ef0c1200e447c8e0d0c1e3fbc5bf8481148a0ffc218885b10c2325c5b28e4f111e22d412382650cc9034631380b702b628dc03d884b129228b451f89ef139e1c045188e0d0c1e14545178039097e087c34587a30a5102de0188a4301f600c441c407b82b638343808a3100f6091431d407b820e14fc51d807b16e2059428a8a3f146628bc0ad85d102f2017a03dc53f0a2a212c4e78165146616243798a2d02d201ec51d8a2f01a200c405b8a3e81a305945198a3b145e212c01e8a4300be1c8c52285d1147e18bc41c82ff01a223ca0bcc72314890596280853e82b707b4521407b8c4e01ea09ac6af136a3a9c0e780751c31048649a8f9881ff19dc6df860d034a21a2078c9db149e0b4436d836906e21b42062c4b90b1a08bc1cc4025919631ac4618b650049025617284c7098a0ec404a40c191261512051c279060500763078507003a1e9c5ab409d96c631ec1f88d92808729a47d78dc6807f183c19540278546209c076401d8aca183c28881c8803300645e985151516140400e8a43007e2b9428c89e91562009c6f68a08804f0074013851901fe2dc428881b6803b00742888ace803b162401f8ae501fe009c28c89e900322b6c57d892d003a1d747d78e39202214541788a090a02178c5458f6d15623bd401c87f30fe2216c1ed84b3008621f458c82090b9606b40d8807d0da602745138b370a763ffa021c4e9156100760c0801915b600fc57280ff004e14644f48afb125a13942b1851515163db42f48c35003a29d45b882f1141200e43f987f110b60f6c64f88dd17b20d6c15a80bb09de21f458c85cb035a02747018a26803b00fc572801915b6145454585e901fe2bec2b18c3509ca3db428c803d004e27a4496801d141218bc05181ad0085028e17984e500fa028c10181ab166e380c1ad8226808700fc572801915b6145454585e901fe2bec2b18b9b1e4d00760b485e90ac6)) (q (ReplayFast.packedGroup 6 0xd43ff41359cfa183c02a819b0c4e064c0a1802314d20d7c29b810913fa03ac36287b10c6e1c6c53f87970656237a07fc9fd158a050c011835f01fd04be3078d0d0a7612aa08cc70100c504260c980eb01c2189c0848119006200643808a930a2a04bc01e81ef1f7504be3138119025b00c41f3411980aa0464179862700b60f9c3d88cd6823304243138aa501d603840a1906b00ca20ac46e8055033614dc627410980aa189c55280eb01c2050c011819b00b60064006804311ba20ac3818065143623f44f840ff8f92034c56440eb81d6083a078c0bd1b921a546a38c7081d7189c28c89dc81c7140400b40c38c4e030a06ec143004601ec64a8d3d1b063f4206aca2101a71c9c01240cf8072088a062c1890459030e02a8536817b015401640ad816a21ca04ec38713f1022e37f80188107007c01240798a9a0092031c05b0031017e32782390c1e2eaa02ec0ad0211016e38e802480ab1c8c012404b8e560092024c0190f8603545fe40418046296a016c19b15f1009601280bd149d009602f8abf005a299c0258a19004a0b7c17089fb13b601043f7820e8083017c55f804b03022862012c20f00920104560802d14ce017c55f805b156a1e0c0258a1901d60d7c3a2891100aa1c3c46188cb119a00945b28c6b0f9a31e46e38bb91a4213fc2818a7d13b605a4031839d018a09042cb404980822b040168a6700be2afc02d8ab50f06012c50c80eb06be1d1410786fb00aa1c3c46188cb119a2d943fc87cd019e31e46e38d210b16140c1cc839d13b60c8c192824109321fac40f80490115015602f8abf0df22adc11a820f0bc6056470389fa8093017c55f805b156a00b453387830e3613fc55d8a7d1caa25f2017c6610cc6059c0b086c70636060c2e7402d80be2afc3da805f157e01e409d802d005e02740248abc805b017c55f8baf00b6017c016895101862b02016c0eb00be2afc03c802d00b62ad468f80d3146a2a8c02f8abf068e01544618b650f8a1a5c041874d157a2ae4345860d0bb20ffc02e405580be2afc37d80f100a9034e02f8abf00b600b45518ab500822b0405e8a4f01860e1468f88f111ba21dc4628c290df61c3c4ed8a91059e0612061c05b156a017c55f8769190d02f602080e2805b00b4024c0d3009100b655e802d013a00ba016c05b156a017c55f8abd0efe00b402480c3017a230c5b28d7706fd030e0248ac30f16030a069c79f0187017c55f86f902322ada05ec05f157e1bec3878a9105a203fa054c19d0f5a0a4c3648d68805f2ae402f80d3157d00b602d8ab500be2afc51a80c3035a00b41ff802f01ba2ae409785cb1662230c05e80a881bb0b9420f841d039607347028033177d02a602f8135157d00be01683ff018628d402d8ab500be2afc55e877f005e071c55c85ed027e3142017c05f157e00b40618a3500f2016c02f8abf01520d1c0c38baf034a1a9406e8e6d121500b60618a3500b6017c55f802d038e073402480a9068e00bc6ef8baf01ba0ec41be82b1100237d42d985b5094a09b206ec2e511ee2dec1dd80d9179100be02f8abf00b62ad451a80dd15861da406181c713f6072c01781ad0f3e02a409689db0742140c358855d211e06a2096c0a9031e0d1c172805b00be2afc07080f105c623245ca81e304ba052a016c05b156a017c55f8ab9005a02f63b489510d222b0a016ca35018606b40178163157a0b9402d802d13b603c44648b19180e1724561868b0f2a02f40968580805b017c55f85030059058e02d8ab500be2afc3bf8b11027f2c6446481358df603c454880ff8a06276a017c05f157e00bc55c80d3825e17b455e402f8bc6030c51a805f157e306c0e3809d039a27ec55e860b0c0229f455b802f01a607fc5bd40c3946a030c07f8ed31d2a2af42f183b1025e107c16a412f80be2afc55c85e70bea04bc55b40ff946a0b9410c8ac300be2afc02d8ab50ed23b4c1d8835b056e0f744ed80f111862d943a7868b01fe2aec0b18ab9083e274207fc71b0091030e17282191586017c55f805b156a1da476983b106b63a541ee89db0d8a05e407888c316ca39543a78abb0186107c2f040f180be2afc020870f0dfa2b0437c82e31432063405440838ed2409a02dc05f157e1bec548808300b603ae56180dd80be2afc37b8690810704d40758a6680b704d4533805f157e1dac03380f10106016c464408394fa017c55f86050e1d016e5ca805b01fe170c09a8a6701e2020c134806714fa017c55f86050d8a1dac2c488c3119a2d943e68aff027e1adc06e87290dbd037609a805f157e1624533806714fa1dac02d80f10c0a020c13480ff0b862e544618b65119a1f3457f813f06ce22dc5488333096a1644408817f0072037209fc11d0ea22ee41ce813f0b061644402881102d903fe078813514ce017c55f876b00ce2ae434a817b1192230c5b2874d163203fc3a7417b94fa017c55f86050ed61c3a07fc0f115721a54041805f157e019c53e813514ce0d9c1b28589116e0ccc25a81e90add020e0338a7d00be2afc07886051522020c55b805b146a04d4533876b13f6012c50c840d0c262ae438788c916322fb427e8aa281e32af40418ab700b628d407889fb082205ea078cabd01062adc09a8a6700be2afc3b5806714fa075c305804b14321c3c4618b6500f204d4533805f157e1dac38f80ff0e36) (q (ReplayFast.packedGroup 6 0xfd46ef859f08f6041c1488d35083604a2009c51917fa015400c8003002236ac5438779002640842728a8305e216240cd86950e0623fc50988dd187634641f1805707ea0094648872709c6040c54285c900ea400c0d680a90875004e00c800300220bc45fe84611321004628c851500f600444fa89d5018e0b34012814300461c8c38e80a700321d8c0b740118286008c087858900062dc428a89d5018e0094391871d014e3b741b4887b0ea1000e00b80350042064c532801113a6004c03d80c70006189c1848a110286008c38688ef0179004601080110a32298a008c01300f600a40c9802114ca050c011862700aa14dc0cd88f111c231ac00b8a710006284446d851f14c212fc1848595023e1fa446e8877021603844808535019631d4008816b0652082c18b402f8e3a0062010c0ff002601ec00180212026146408c8a148043004c03d80030326285c3138045002e288c2608143004200a40178a1d006e066c25781011882237428f81ad10ee192c27486bf143d00de0018090805f1c3405e801300f6000c0c98a170c4e011400b8a23098223d40a1802306ba00a408083fb188205bc28f88dd11b6237c47080c9142621dc3f488b718d612fc2fd8401023e165428c8a15169e35b401784048043064c02a80371096008201bc143004601540cd80130326042c313853700f6005c0018029007e284453289f311e20b0446e80371056183c14481ad05d100fe02a819b041e064c001801300f6005c313904501fe288c0228497188200ec307826a8027083c2808013041d00d602d830c8027015401a899d00b6004a01ac519006a00fc0218055002e29c45368029021e066c34a85151cc62982021c035002e000c31381430046010c260805503360d7c28a8f84808700a401f810f006a015400b80290c4e050c011819b0a6e2c3c6a381de807f00d400b80030286008c3868aa9142e29944fc80f1155900d600b80030052189c0a18055033614dc28a80350c1e1464255869307ae00fc50b89d914f629944fc8aad0f1e077a01fc19b0c4e14dc001803f01fe284201fc029021e005c00186270286008c6e388dd11c6325c3e681df0fca27b411089cd1b86288a01ac0550a3200860018ef70e5e2c2c0a180230336189c29b8017000600a408783b306720a146898de50ea23ba44e6401780aa000c01880190c4e050c01180170e06284417e820f033600a42808519001a330c5b4401780620064380800319d6005c4ce8519033600c40108018802f00c400b8055002500862808003061600a2009c6270a6e066c00181430032008c01485150a021c0c5088a1f1426403c50b40038042034c0018013007e020a009c035002600c428080aa806b000c024803d0026189c06180350062010a01ac0d3000600d4012403f80060bfc024803d0c523fbc058403585fe118400f400380aa016c00c8627002601240018193001a034c14180290286008c0cd8537006a074c01f80db11c61f34297804d16d6053404e8879081227543df89f4809b004c069804900b6006400181930336189c29b8035028600340e988dd1876238c3e6852f00ca008c06d869f004a01342e486ff035a0ddc59b8e030a7602b40748007071a02143438c391ea6117c29840658bc618847874003841e1404313805b00aa1ec40098143003200d417580251c222f0c0014049804a004c09240358c4e003429b8034808707bc02440358336050c0858949006900fe0cd81430026189c15e82ff05d6064c085800d006b406c06e402180262d44012401380b6004c01486270286008c00c87010042064c5478a65001a146401a877d064e276455681f9112a1f3437f8d57154e09144fc40218a16006438080130a2a2a3a009c20f006a004c01284e50e4e189c3918537033600a40a1801f0e3a3d0c39b8c150a2a237c5b688b701de33f2009c0250e46066c0a1851909ca00a43138023048a0084393860f00261cdc38e8c1500321ec446e88e31c2220ac3e6807b1292416403f86db0a5e0cd44e5403581f600d2014c05500520474175807b0c4e010c5658143004629a408489fd01d6038401f8aa500ca20ac42285cd00322374835819b0a6e1c6c3cb403f807e04763138a1b01ff1c0c031403f8e1a02f40a1802300520bac03d8627021227f45348043159603ac16e811d025a06b409a8c7111be2ccc53f803f01fd04d6565868b190203fa096c627021203ac02181430046038428582c303d504765638f170d79010e0c9804281f700c400c82eb01f5010e31380310032003408e88dd00aa189c0a180230086066a08ec627154a00c40a1802901d60384415806505d61ffa014c627005204740968aca823b064c31380550a6e066c0a1802314d20d7c08e8751001a359400c411d821200a43138b1b14d227f40a1802300aa066c1348ac503262a941af853701d60b7407088dd11c6205c41587cd0e0e01941cb8a1b063e0214606818f03c606b459b853b00fa3f2a014c0550336189c0c98aa50286008c534835f0a6e03ac08489fd05ba24542d68135158e04ec5658d73189e09a42f888dd11be238c61d88b70f9a389436a8397073a04741148471064e05740dc8381005104ee3138135158e01540cd8193154a14dc5348143004600c400c8701001a2a4c6e3851511ba29fc43b8bdc826b189c09a8acb0062) (ReplayFast.packedGroup 6 0x151c01240fb8a82009207cc453004903ce2f786530ef21a3425f86cd1166229c000897881e301cc1fe40b7881a02da077cb13005d03ae581802e81d30f3c85840e58c4a0682071c0e50da503761728bbe81b714c4012408b80aa022a06ac57d0049033637786eb04e600c2065c703003d000e0018da88193000c09040c38006065a058c0030589023e001808e815b000c35640ab8006419a053c003066102760018f728123000c3c0408d80063d3a045c0031f3102160018ebc8107000c742408180063aea03fc0031e2901ee0018ec280eb000c76a406b80063c02032c00308ed018e001831080bf000c503405780062b32026c003125101260018a72808b000c575404380060c3a01fc003148100de0018af0806b000c3d5403180061eba017c00315ed00a60018a888047000c293402180062aba00fc0031449007600189e68037000c31c401980062b8a00bc00315b1004e0018d7114824274539401180063b5420883ac801b156c001c025003a083c0a1800d0a32064c00980210a22004421380230e461c740538edd0032000c56589dd154a1c9c39b8ac90e9a237c45b801b13fa03e403d80170dfe007a00dc727001a083c00e8245033d000e39380210326006c556872313620074107800d0a32004421380030e3a144476e80a700260bec39b874d11ba21dc01480370c1e005c7f78481164a01ea014c0210e3a33f200dc0030e3a0064391820f0022109c053801d001a14640c980210a22006c01487271cc21cdc02f899d002e2a9c5b68cf08053006c00884bf003a083c0a1800d0a32064c01080030e3a14443918edd014e004c17d802300f60da44b888df116e1c9c39b801f006e183c7f7848107fe249430489f90052272a00fc71d0032008410785110e463b740088427014e003400f811518a5006e38e808a801b00940068193155200845708003003a083c2888ac700221c8c38e80a70032006c01b8a01066a1c9c56f401b801a0084391871d07f200641078011084e029c0c98aa915c2144456385af0e4e1792009c20f0a02083c288802e801b008400884270b86006c0eb803f0c6a004c107850100420044213801b03ae170c01f86350092083c28880430e8a3b740068019006200e42fb8034808700340108011084e006c0eb85c3007e18d41078863019900360108011084e006c0eb85c3007e18d4006886300490036001801d041e144427280210022109c00d81d70b8600fc31a80490032003420480310072212c2fb82fb02861d1476e87f310b610bc1eb804d008623746278f5d04560d6c14082b50b7e067421d404380220084213801b03ae170c01f86350092006402285d10bee010a026c0110062006c01c84090bee000c00e820f0a221394010842703ae170c01f86350092006400680450ba21fcc42d842f07ae0bec61884e319222af2024c20f003a000c3cd834704c101162e1820f0a2200846b98acb0e8a1394008801b0bee3b6c0068e86807f004400d85f70b860084001801d041e14445bf8b7d125e14040cd875d0032003401f80451ae63a1a022c011007e000c00e820f0a2224bc00c8501001a2dfc2e18b7d0eba066c01085d1008a23740698f5c808b004401f801b0bee0084021cdeb157a1c9c39b403f800600741078511125e0064280800d16fe2df43ae819b0036004401880390bee008401ac14300462ab44868aa50d2a12fc3a6808111ba237c4708c97116e31ac2598dcd0cc900c602d8021002201540cd89b1041e144442589dd003217440c989d88037083c018801b006201540cd80211362083c2888011004a1c7428c80190ba22772018c055041e170c01880e1033600d4280820f003a000c4fc87c3006f18a412440358042000c00e820f0a220044213814300461c6c49783ab006e14042f1825d00f62ab45528369097e1db47ca403181c2000c00e820f0a220bec0088143004613942048055033600c41ad836900f6380c15a81ad017613b443b88dd006e00640068021041e144476e819b002231dc56580350bd21d0201bc003003a083c288806b125d00d60cd85c30042000c00e820f0a22004400c8edd0ba2045c7ae800f140900c600884e50042083c2888031159600d463b802f804a003401740358e8a0084107851100b63b72018c7450042083c2888011021e2f747f988771dba04ac46e849e804300840128723003a000c3d28ca917c2083c28c814300621444280829d01f900a606383d8804300940188019000600745f08105041d007610780631942140400180290f3600840088427003a1ffc00180290f3600647c380210006183c0088427003a1464014875d0f3600643c8819b006a01ec3d2899d02661c0c5bc833501a900d600680210286008c4b888dd105621dc3818a17139a138468b4029804a000c010860f16ae340400884270a0212ac0d6807b1cfa0af400e814300461c8c38e80a700320da4144800d10561c0c46e8f290ea1008600884270006009438e823d003200845b8851903160d842888703011900860128727004a079401280210e3a3eec00c4021804a1c7400c87230022109c2c480e306790046107851500220652009c56101e60092008c0110a2a189c53f40118a2a016c0088013133a004c28c80190022162427287031426332c00bc00305e234641df860f025e0f8c0748bab039a)))) (q (q (ReplayFast.packedGroup 6 0x193c00b80270072045402d802f002a012c02080bd0042006402480030eca31e446e8c3b0e06007c800805f03d200940144015823e008402d804500320c541a88033002a143c208802900be10242fb8055009200b4032835f01e900ce02d8701005d009642e84c90c463e8c7da400580b602ac30680051f4601ea002c64f002e009c01c805b01561834026804f00e200cc03780c5000a31bc46c80470086306c08180db020e09f4012404380e223642eb806d0706010c18e406d8206036c083898d02a20aea002c60d009e01bc002827b0dda169c377404f8d6600144ca8009098a27dc377404d80b602ac3278d7c8087053c15d403380b602ac3278d7d00b602ac01380470072005c327860d18de00cc59a804301b215ec27d806d01d100ce6378237009e01c446c803307da0164093810301b500ce11b8c6f009e01c4026860d006617e409880590b6203a460d403380e242d41fb803300db3d4c1ac80a705160ad2027c60d0d660014847899500ee3dbc20d8db4809b1834287847501c235f411b813100b213f485a8d0d060216c40e3827b00121acc26286ee808f083c07d80168087183416d40398b1e005400b80fb0b1e005401c8017004e193c025806d00860dec1d883a5075e13140be8f370156129c0de80888087016c00b858f002a13f4027801700da05cc3d48027008e002413983bd00860b9400f4047809e193c00b80ab00da05cc026858f002a1ea4289802700e6010c00f82e51e36052471f8141033a011c15c404f802e02ac036802f02ea163c00a8703003e364c1a1804e80db00e400b87a90096009c32785ab02e21314055806d0f5216ac26283b1098e0f041398088813718c407e805880db163c00b801500da0d1c6c98345068602ac2a7804e80db005400b801f00da1544021406d803e012c3278017004e00e402a806d01be010a036c3b10f52131c1ab85ab018201b40b986b280db0ec43d4839101820d2c6fb86c3098e05c403683b50565010e381802e8073045402d8055002e00bc04d85e30c46183400c86250162017c07f802d008600a400b802706f609cc177801d007201142b087a90c9e0084273852d096202ec03682b905ca032a058c017014b040c08080088137009c32780170f52026c0178103001209cc37a80950195026e26284ad0dd502263d48743005e02241d884c511da0f8c06540898f52022406d809b0012117c0b983c10b561ba4089409b8f52131425388ed1ca102263d4808902e6041c6f940898f52002426288ed00b2263474082771be20ef435882ed11d501b613982590de1013630686b88087044400b87a901720114026864f0d16000c30686b90dda1bac09c8277098e19b402c811b0135009e107803f002e0114026864f09aa01b4014811500860124051805b005e02c414180cd08ea18346be909901c22eac0ce805f021e01a408d808909fa030c28986a300420cfc00e87ed018e010401c80a506ba009a066c0b10c9e045402180a300da00640248029007e217402f810f0bee06d402a8019007e00b404e8003163902c602d807a8087010c051c1110191010e3278115008631bc0368029007e005c27e851300420074051817d003237b402f824300e9028e289801d09fa00843d480cd08ea00646f6816500bd01ee065802e8087045403680170c9e0fd420a802f00f600fc289801d09fa008401480431afa00646f6805f00aa028a021c4db09be0fd42da80b104ee01640ba8137017a16d402181070d7102c63d48d090dda1bd446c85990b520f0412d800902a2036a051c7a90146189413c89a1007a253412c820080871d141fa87a90b6a010c13c89a101ca253412d87ba808716d40c7874500320fd41f787a9007e011402f85f7036a3554452881d01621bb44a6825b07820ef40ba81771756010a058c25d04ee078c02c82bd10b202c2066c415005e01ee6c980ca80db143c00bc017017901762408d8b01b2037200bc20f022e005c02b80450c9e01ec02d802f00d60444025804100ba00640018eb1019a00a42f1862500da017c03a80210f9e00fc28182e51a32035e1f183f5021241fc27181190879033600c802f1d6200a4066805f00ea17dc5d58d19057a035c172803e81af0da465340cd8486032a036c0190a9617dc381805f0486007a02ec02f08ea017403680ca80bb35f402e819d00e9017630680e108ea0104035874500ae0174010807517563e8c0348d931a3231f471f82bd003a22fc01f405d8c1a03842dc805d05b6009406b405d8076183459a8d5d01c2120403a80cd00ba2eaa06bc0d709be025a066c6b3019a3812070c3ef0b7101ee03d80c980b600ba03dc111022e005c32780c9003a01ec75880290e8a1cbc018805703c2047402f8019000617dc2a58503004103260228111022e005c327807b01c21ccc06440e181c2012400982dd0822017a064c7450e5e00c408e80190092015c0b480c9024208ca08ec03b21320472090c04906be047e0258040823b35f423a860d034a0772027c3f5009e259208cc5f907da387c082808d08ea0f5427b8e22822f16b408ac05b015503be07789e8822301143298036821f2c1401f82c700bd04361ee825711ed02de30980b6804b3efc012410b82220092084c5490049041e0868024820b115c01241038aee0092080c573004903fe2b8802481fb) (q (ReplayFast.packedGroup 6 0x3403b820f00660024006801100260af404281a3101e098c80080d90a7202d401e8069037e029a006c20f003e002400686f700a5001e01980391a320f8c1fa84e300d2041469a841b076203746b380071826036a006c033003e003400482bd0166145c28980c50a060a5c6d981a50dee025407480b1006601bc1fa8c7c803f083c019801f001202dc042401f841e007c01180090a26014200fc20f006602148008d93068a008c006801f010e0fd407e84fd0c9e02b47c986f701de0304012c0251139008e00480110046014637b80928047004402e8023006602148008d93101e070c028807101ee083c028810901f2035406d405d8066098c0424011806601f4042400d80f60034008807b01360022008c01100ba021204dc6f7012b028c167815a8127056c16880bc80f70044004807b057a01dc0198619038e219c70a407b841e00cc0088009057a3464042847507c5014e05182e3017900460298011001b083c019800900262c1c0f0800c8023014c004801100ef1bdc43a82df0145014e00486f700a602f417182d1014600440ad405380661bdc004805302b60b3c05182430109014e00482bd00f6083c008807700a6021203dc033012a1ea40bb84a1014a16ac318809b1b2609dc30d405b806602cc14b81a501d600cc03d8295068a0232028c0331f3a0372004c0550012016c02880830dee019405c808480b70144033807e80a3015437b865900a2275c06580ab00b6031c04f405b8dee01444eb80cb0156181432c805b0186024a04fc6050cb2024e06980a10181016e04286f700a2275c06580ab0c0a1964004805b01ce1c3c46488c3116e2d94727809f06b63954049409f80662e8c32c80f505ca02fc05189d7176e2dec7698d670396034c06080e50d2e256432a8c21015e027c2b0811b07c6263431880db020a03e44d4405b806602fc055860501a6030402d835b0143051c72a405b80660b945bd8ed311ee02ec0d680e10142016a028c6f7010a032c32c80d1041e00cc00486f70036056c06380d701561834005847500b202d403c84e307de025c0288bbb1186087463681990145035e015820e81a3002404280cb041e0336019801b0c1a002c23a8059016a01e427183ef012e072c73a8bbb1ad21eb205cc02b0171032e37b8085001200ec05cc6fb0171027e21c862b0cda1d3a04bc10b012e42bc06d8fc109f20554827407b80660ea4271406f8066015401a82e5009a0f8c08484e3016601ec034405d80661834068402b806611d46c9860d0016016405a8e75111603ec03c84e3052a0fbc17c810b0046025c59a84f700b9006e306800b005604f4037400b9f4600ca004c05500121bdc05886590186002c48f89d6801700cc37b80b100120214107800b003617cc2fa80ab0146143c27f909f01bd006e37b800b0cb2002403280d30196051c666400b80661bdc32c800910ea2e8c0588065010a104405185f501a6032c0a38c788013083c37b80b10016275c2f680830cb20214004850f09fa1c3c464891f1632031c04380ee80131bdc00589d70cb202c40428009018e247a004c0b113ae17b407180830cb21c3c4618b650e9a033400484ff001f006c007400b8dee2e8c042820f006602c412180a30cb2010c0ad800b0127034c060408780660b9468c810107c5005601982e50a12027c07f85050346203c0e180151e3a39ac04985790c62021c06d40438086035c029410187ea19cc28780fd80662eac2df81a3003501b601983f50212138c5fa907f088a01b403440898066022433d80fb20fe067459740fb8112023433d80fb00660fd41f785b501f903ee01980fb0b7e138c1ba8069098e04146fe4089806603ec0ba8345016a04dc2718e75011102364328032808700cc04a82e51a3203ec33d83e307ea41fc243804309c5014e01982e51a3219ec1f183f502123ac4046404d80660b940298345100e400464d400f80660b9468c8fef07c610f4711810509ee34d2004c03305ee068c14b8f1d001e013400440d78066090c28182e51a3219ec06b40fd80d20ab203bc03300ee21fa07ac56d06da1d42077c0b10156039c065907681db1a2c27940eb80f2042402c405b80b603ba008c05b002103a602d815e81cb016c79840e380b6048a070c05b01d5037e02d81b68123016c04840d980b63c62066c05b1de9032e02d8f54810b016c042408380b6020a040c05b010101fe02d807e818f016c7d240c580b60eb2061c05b1f3501ae02d806a80cb016c03240c180b62bb201ac05b006900c602d8030817b016c4f440b980b62a7a058c05b15c902be02d8ace8157016c54540a780b60d52051c05b141102261f7810a80fb0784107407b8076008c0dd8451002f0ec400b4077821a05041ee407586d2054a037c6ab136901b6082848680a32d945868ccd015e0a82027c045000a054a026c35b1f19011e001815280130ad447380d900123a8c03484df09ee2eb2021c10500d1003600682cb214100e60e5807c8067016c03a402f8be217b402f402783b61fd461d80ed0816038a012c0011ee9007e02d838f00e9001600280a2802f359c7ce82b4802b068c1738ea0800b005c00284fd00a1001600280170072045402d8049002a1d743c9802d0006007c02f811f0042006463c88dd187607a40338028803f193c01786250e06381c00f4015800a) (ReplayFast.packedGroup 4 0x214001860d001600145ef84fd005611d402c80110076144c01e801b09c60fbc04b80390382018a002c055001200ac01e809d006200b40458003010a11d4306800b00b2004401d807909c60fbc00d8045000a012c04b8053024e03c4857821d01b606647e080ed02a5006e00180850e52006a01ec003010a00ec02580cc8057000c042803b0055000e02a800280670024016835f009d000e025820f001200b4020803d00920d7c03280470042021400c800318f2237461d804f001219ac0198eb100be07a40144003801200b40698002807b083c004802d01a6000c042803d00be010400c8043007e0da40da805b1b320224035405b80120af4166805b0039011e025800900c20194024802d00820d7c0698045000a011a030c20f0012021401e805f005a006402184fd0a0600fc02b807f003a06d4000806100821ca402280050006190c4548c3b0b9217dc27f802880c30024042803d00be0b3400c81b5072200b4362836905423664416882b00061a9c3548b9511ba19ac71e8eb100c200a441185f7019d01c600480c880230044046400980960022019c7e7006501a6054803280bb0f8c01940539cea00ca028c263006500f6121803280733fbc01940239a3200ca00fcbf90065004e1728032802302d4019400d816600ca004c0550012))) (q (ReplayFast.packedGroup 3 0x1a540698111008a004402f8001007e00946aa40018012034c00580290032003c0008020801f000c004808100160044007820e8023000c004800500e20064005802901a601140798057005a044404186950102007c02080010042004403a803e800300240388005008a000454b401189fa0052005c067041e00140388009001600fc02b8019005a1a5428b801d09fe008404786b48017000c00480350102013402e820f00e20024001800501020fc402b8019005a1a54041851700a201b427f8109003a017c017864f0ce6008404784e3197201147ae809904be08fc3e388dd0362076401340058006002401b4003841e) (q (ReplayFast.packedGroup 2 0x34c004800b000a00b40a280830002055c02440018006034c00080130046017408483f509c6003400384fd002e01bc03981cb00d1002e069800900890016069807100060024088400180aa002408f8003000a002401680190d2a0004024809101a600ca000c0550012000c03880050032002c01485ef005a) (ReplayFast.packedGroup 1 0xaa012c00180d3001200140058001007e00b40a2808300ea0102000c04b00120104042820f0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474030 : (runProg 6 (evenMask 217) (s2474030,get4 s2474030 0) p2474030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h45 h58 h108 h123 h125
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3446,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1000,Z4042,Z1000,Z1000⟩,Z1748,Z2662⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3724,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1214,Z4106,Z1214,Z1214⟩,(R u70 Z1949 70),Z2796⟩,⟨⟨Z574,Z3913,Z574,Z574⟩,Z1417,(R u108 Z2252 108),(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨(R u1 Z798 1),Z3978,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1571,Z2425,Z3282⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3546,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u6 Z1060 6),Z4058,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1794,Z2684⟩,⟨⟨Z434,Z3789,Z434,Z434⟩,⟨(R (R Z1344 u25 25) u59 59),Z4122,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u71 Z1994 71),Z2819⟩,⟨⟨(R u6 Z651 6),Z3929,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1482,(R u108 Z2270 108),(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨Z884,Z3994,Z884,Z884⟩,Z1614,(R u108 Z2473 108),Z3306⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3614,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u7 Z1120 7),Z4074,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u108 Z1839 108),Z2716⟩,⟨⟨Z478,Z3854,Z478,Z478⟩,⟨Z1377,(R Z4138 u45 45),Z1377,Z1377⟩,Z2035,Z2857⟩,⟨⟨(R u7 Z703 7),Z3946,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1513,Z2356,Z3199⟩,⟨⟨Z928,Z4010,Z928,Z928⟩,Z1637,(R Z2593 u122 122),Z3327⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3656,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1172,Z4090,Z1172,Z1172⟩,(R Z1902 u69 69),Z2765⟩,⟨⟨Z527,Z3885,Z527,Z527⟩,⟨Z1394,Z4154,Z1394,Z1394⟩,Z2161,Z2894⟩,⟨⟨Z749,(R Z3962 u45 45),Z749,Z749⟩,Z1540,Z2382,Z3266⟩,⟨⟨Z961,Z4026,Z961,Z961⟩,Z1715,(R (R Z2646 u113 113) u123 123),Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3472,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1004,Z4046,Z1004,Z1004⟩,Z1754,Z2666⟩,⟨⟨Z368,Z3758,Z368,Z368⟩,⟨(R Z1290 u25 25),Z4110,(R Z1290 u25 25),(R Z1290 u25 25)⟩,Z1958,Z2803⟩,⟨⟨Z607,Z3917,Z607,Z607⟩,Z1421,(R u108 Z2256 108),(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨(R u65 Z824 65),Z3982,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1582,Z2435,Z3292⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3574,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u6 Z1077 6),Z4062,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1805,Z2688⟩,⟨⟨Z450,Z3805,Z450,Z450⟩,⟨(R (R Z1348 u25 25) u59 59),Z4126,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R u71 Z2002 71),Z2824⟩,⟨⟨(R u70 Z668 70),Z3933,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1486,(R u108 Z2275 108),(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z894,(R Z3998 u45 45),Z894,Z894⟩,Z1618,(R u108 Z2479 108),Z3310⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3618,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u71 Z1139 71),Z4078,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1852,Z2730⟩,⟨⟨Z490,Z3862,Z490,Z490⟩,⟨Z1381,Z4142,Z1381,Z1381⟩,Z2054,Z2875⟩,⟨⟨(R u71 Z717 71),Z3950,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1522,Z2360,Z3221⟩,⟨⟨Z937,Z4014,Z937,Z937⟩,(R u1 Z1644 1),(R (R Z2616 u49 49) u59 59),Z3335⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3663,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1181,Z4094,Z1181,Z1181⟩,(R u6 Z1914 6),Z2778⟩,⟨⟨(R Z549 u44 44),Z3901,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1404,Z4158,Z1404,Z1404⟩,(R (R (R Z2191 u41 41) u44 44) u59 59),Z2904⟩,⟨⟨Z758,Z3966,Z758,Z758⟩,Z1547,Z2392,Z3270⟩,⟨⟨Z976,Z4030,Z976,Z976⟩,Z1722,Z2650,Z3405⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3501,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1013,Z4050,Z1013,Z1013⟩,Z1772,Z2676⟩,⟨⟨(R u65 Z396 65),Z3762,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1312,(R Z4114 u45 45),Z1312,Z1312⟩,(R u7 Z1973 7),Z2809⟩,⟨⟨Z613,(R Z3921 u45 45),Z613,Z613⟩,Z1426,(R u108 Z2261 108),(R u108 Z3095 108)⟩,⟨⟨Z849,Z3986,Z849,Z849⟩,Z1587,(R Z2456 u44 44),Z3297⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3579,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u70 Z1095 70),Z4066,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1824 u44 44),Z2693⟩,⟨⟨Z459,Z3826,Z459,Z459⟩,⟨Z1365,Z4130,Z1365,Z1365⟩,Z2011,Z2838⟩,⟨⟨(R u70 Z676 70),Z3937,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1496,(R Z2324 u105 105),(R u58 Z3169 58)⟩,⟨⟨Z902,Z4002,Z902,Z902⟩,Z1622,Z2579,Z3314⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3633,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u71 Z1148 71),Z4082,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1879,Z2754⟩,⟨⟨Z510,Z3868,Z510,Z510⟩,⟨Z1385,Z4146,Z1385,Z1385⟩,Z2062,Z2882⟩,⟨⟨(R u71 Z726 71),Z3954,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1529,Z2367,(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z947,Z4018,Z947,Z947⟩,(R u65 Z1673 65),Z2626,Z3372⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3707,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1194,Z4098,Z1194,Z1194⟩,(R u6 Z1921 6),Z2784⟩,⟨⟨(R Z553 u44 44),Z3905,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1408,Z4162,Z1408,Z1408⟩,(R (R Z2196 u41 41) u59 59),Z2909⟩,⟨⟨Z768,Z3970,Z768,Z768⟩,Z1553,Z2409,Z3274⟩,⟨⟨Z980,Z4034,Z980,Z980⟩,Z1731,Z2654,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3512,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z1051 u69 69),(R Z4054 u45 45),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1783,Z2680⟩,⟨⟨Z421,Z3778,Z421,Z421⟩,⟨(R (R Z1320 u89 89) u122 122),Z4118,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u7 Z1978 7),Z2813⟩,⟨⟨(R Z628 u69 69),Z3925,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1451 u25 25) u61 61),(R u108 Z2265 108),(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨Z875,Z3990,Z875,Z875⟩,Z1610,(R u108 Z2466 108),Z3302⟩⟩,⟨⟨⟨Z161,Z3602,Z161,Z161⟩,⟨(R u70 Z1102 70),Z4070,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u108 Z1830 108),Z2698⟩,⟨⟨Z469,Z3830,Z469,Z469⟩,⟨(R Z1373 u123 123),(R Z4134 u45 45),(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2022,Z2845⟩,⟨⟨Z686,Z3942,Z686,Z686⟩,Z1508,Z2342,(R Z3182 u61 61)⟩,⟨⟨Z916,Z4006,Z916,Z916⟩,Z1628,(R (R Z2588 u113 113) u122 122),Z3319⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3651,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u71 Z1155 71),Z4086,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1889,Z2758⟩,⟨⟨Z519,Z3881,Z519,Z519⟩,⟨Z1389,Z4150,Z1389,Z1389⟩,(R (R Z2139 u41 41) u44 44),Z2887⟩,⟨⟨Z735,Z3958,Z735,Z735⟩,Z1533,Z2372,(R u125 Z3239 125)⟩,⟨⟨Z956,Z4022,Z956,Z956⟩,Z1695,(R (R Z2641 u113 113) u123 123),Z3378⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3716,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1207,Z4102,Z1207,Z1207⟩,(R u70 Z1938 70),Z2791⟩,⟨⟨(R u108 Z563 108),Z3909,(R u108 Z563 108),(R u108 Z563 108)⟩,⟨Z1413,Z4166,Z1413,Z1413⟩,Z2214,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z787,Z3974,Z787,Z787⟩,Z1563,Z2413,Z3278⟩,⟨⟨Z988,Z4038,Z988,Z988⟩,Z1742,Z2658,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3463,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1001,Z4043,Z1001,Z1001⟩,Z1749,Z2663⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3746,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1269,Z4107,Z1269,Z1269⟩,(R u70 Z1950 70),Z2797⟩,⟨⟨Z580,Z3914,Z580,Z580⟩,Z1418,(R u108 Z2253 108),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨(R u1 Z804 1),Z3979,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1572,Z2427,Z3283⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3550,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u6 Z1069 6),Z4059,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1795,Z2685⟩,⟨⟨Z437,Z3791,Z437,Z437⟩,⟨(R (R Z1345 u25 25) u59 59),(R Z4123 u45 45),(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u71 Z1997 71),Z2820⟩,⟨⟨(R u70 Z661 70),Z3930,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1483,(R u108 Z2271 108),(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨Z886,Z3995,Z886,Z886⟩,Z1615,(R u108 Z2474 108),Z3307⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3615,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u7 Z1127 7),Z4075,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u108 Z1840 108),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z480,Z3858,Z480,Z480⟩,⟨Z1378,(R Z4139 u45 45),Z1378,Z1378⟩,Z2040,Z2858⟩,⟨⟨(R u7 Z706 7),Z3947,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1518,Z2357,(R Z3210 u122 122)⟩,⟨⟨Z929,Z4011,Z929,Z929⟩,Z1638,Z2594,Z3328⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3658,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1174,Z4091,Z1174,Z1174⟩,Z1905,Z2766⟩,⟨⟨Z532,Z3886,Z532,Z532⟩,⟨Z1395,Z4155,Z1395,Z1395⟩,(R (R Z2168 u105 105) u122 122),Z2898⟩,⟨⟨Z751,Z3963,Z751,Z751⟩,Z1541,Z2388,Z3267⟩,⟨⟨Z973,Z4027,Z973,Z973⟩,Z1718,Z2647,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3479,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1006,Z4047,Z1006,Z1006⟩,Z1760,Z2667⟩,⟨⟨(R u1 Z370 1),Z3759,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1306,Z4111,Z1306,Z1306⟩,(R u7 Z1962 7),Z2806⟩,⟨⟨Z609,Z3918,Z609,Z609⟩,Z1422,(R u108 Z2257 108),(R u58 Z2972 58)⟩,⟨⟨(R u65 Z830 65),Z3983,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1583,Z2439,Z3294⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3575,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u70 Z1086 70),Z4063,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1820 u44 44),Z2689⟩,⟨⟨Z453,Z3806,Z453,Z453⟩,⟨Z1353,Z4127,Z1353,Z1353⟩,(R u71 Z2003 71),Z2833⟩,⟨⟨(R u70 Z670 70),Z3934,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1488,(R u125 Z2305 125),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z896,Z3999,Z896,Z896⟩,Z1619,Z2485,Z3311⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3619,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u71 Z1142 71),Z4079,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R (R Z1874 u5 5) u45 45),(R u125 Z2734 125)⟩,⟨⟨Z493,Z3863,Z493,Z493⟩,⟨Z1382,Z4143,Z1382,Z1382⟩,Z2059,Z2878⟩,⟨⟨(R u71 Z720 71),Z3951,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1523,Z2361,Z3231⟩,⟨⟨Z939,Z4015,Z939,Z939⟩,(R u1 Z1647 1),(R (R Z2618 u49 49) u59 59),Z3337⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3670,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1184,Z4095,Z1184,Z1184⟩,(R u6 Z1915 6),Z2780⟩,⟨⟨(R Z550 u44 44),Z3902,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1405,Z4159,Z1405,Z1405⟩,(R (R (R Z2193 u41 41) u44 44) u59 59),Z2906⟩,⟨⟨Z760,Z3967,Z760,Z760⟩,Z1549,Z2399,Z3271⟩,⟨⟨Z977,Z4031,Z977,Z977⟩,Z1724,Z2651,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3508,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1019,Z4051,Z1019,Z1019⟩,Z1775,Z2677⟩,⟨⟨(R u65 Z399 65),Z3763,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4115,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u7 Z1974 7),Z2810⟩,⟨⟨Z618,(R Z3922 u45 45),Z618,Z618⟩,Z1427,(R u108 Z2262 108),(R u108 Z3097 108)⟩,⟨⟨Z858,Z3987,Z858,Z858⟩,Z1595,(R Z2458 u44 44),Z3298⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3591,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u70 Z1097 70),Z4067,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1825 u44 44),Z2694⟩,⟨⟨Z463,Z3827,Z463,Z463⟩,⟨(R (R Z1370 u89 89) u123 123),Z4131,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z2016,Z2839⟩,⟨⟨(R u70 Z677 70),Z3938,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1497,Z2329,(R u58 Z3176 58)⟩,⟨⟨Z905,Z4003,Z905,Z905⟩,Z1624,Z2580,Z3315⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3641,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u71 Z1150 71),Z4083,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1880,Z2755⟩,⟨⟨Z512,Z3874,Z512,Z512⟩,⟨Z1386,Z4147,Z1386,Z1386⟩,Z2063,Z2883⟩,⟨⟨(R u71 Z729 71),Z3955,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1530,Z2368,(R Z3235 u61 61)⟩,⟨⟨Z949,Z4019,Z949,Z949⟩,(R u65 Z1679 65),Z2627,Z3373⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3708,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1198,Z4099,Z1198,Z1198⟩,(R u6 Z1923 6),Z2785⟩,⟨⟨(R u108 Z557 108),Z3906,(R u108 Z557 108),(R u108 Z557 108)⟩,⟨Z1410,Z4163,Z1410,Z1410⟩,(R u108 Z2201 108),Z2910⟩,⟨⟨Z775,Z3971,Z775,Z775⟩,Z1555,Z2410,Z3275⟩,⟨⟨Z981,Z4035,Z981,Z981⟩,Z1733,Z2655,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3514,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z1053 u69 69),Z4055,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1784,Z2681⟩,⟨⟨Z422,Z3784,Z422,Z422⟩,⟨(R Z1321 u122 122),Z4119,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z1988 71),Z2814⟩,⟨⟨Z633,Z3926,Z633,Z633⟩,(R (R Z1454 u25 25) u61 61),(R u108 Z2266 108),(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z876,Z3991,Z876,Z876⟩,Z1611,(R u108 Z2467 108),Z3303⟩⟩,⟨⟨⟨Z188,Z3603,Z188,Z188⟩,⟨(R u70 Z1103 70),Z4071,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1831,Z2699⟩,⟨⟨Z474,Z3831,Z474,Z474⟩,⟨(R (R Z1374 u89 89) u123 123),(R Z4135 u45 45),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z2023,Z2853⟩,⟨⟨(R u7 Z691 7),Z3943,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1509,Z2343,(R u125 Z3186 125)⟩,⟨⟨Z921,Z4007,Z921,Z921⟩,Z1634,(R (R Z2589 u113 113) u122 122),Z3320⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3652,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u71 Z1156 71),Z4087,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1890,Z2761⟩,⟨⟨Z522,Z3882,Z522,Z522⟩,⟨Z1390,Z4151,Z1390,Z1390⟩,(R u108 Z2154 108),Z2888⟩,⟨⟨Z739,Z3959,Z739,Z739⟩,Z1534,Z2374,(R Z3262 u123 123)⟩,⟨⟨Z957,(R Z4023 u45 45),Z957,Z957⟩,Z1696,(R (R Z2642 u113 113) u123 123),Z3380⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3719,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1210,Z4103,Z1210,Z1210⟩,(R u70 Z1941 70),Z2792⟩,⟨⟨(R u108 Z566 108),Z3910,(R u108 Z566 108),(R u108 Z566 108)⟩,⟨Z1414,Z4167,Z1414,Z1414⟩,(R (R Z2222 u105 105) u123 123),(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z789,Z3975,Z789,Z789⟩,Z1565,Z2415,Z3279⟩,⟨⟨Z990,(R Z4039 u45 45),Z990,Z990⟩,Z1743,Z2659,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3469,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1002,Z4044,Z1002,Z1002⟩,Z1751,Z2664⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3754,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1286,Z4108,Z1286,Z1286⟩,(R u70 Z1951 70),Z2800⟩,⟨⟨Z583,Z3915,Z583,Z583⟩,Z1419,(R u108 Z2254 108),(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3980,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1573,Z2430,Z3284⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3564,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u6 Z1073 6),Z4060,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1797,Z2686⟩,⟨⟨Z446,Z3792,Z446,Z446⟩,⟨(R (R Z1346 u25 25) u59 59),Z4124,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u71 Z1999 71),Z2821⟩,⟨⟨(R u70 Z664 70),Z3931,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1484,(R u108 Z2273 108),(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨Z889,Z3996,Z889,Z889⟩,Z1616,Z2476,Z3308⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3616,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u7 Z1129 7),Z4076,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u108 Z1842 108),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z481,Z3860,Z481,Z481⟩,⟨Z1379,Z4140,Z1379,Z1379⟩,Z2045,Z2859⟩,⟨⟨Z709,Z3948,Z709,Z709⟩,Z1519,Z2358,Z3211⟩,⟨⟨Z931,Z4012,Z931,Z931⟩,Z1639,Z2613,Z3331⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3660,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1176,Z4092,Z1176,Z1176⟩,(R u6 Z1909 6),Z2767⟩,⟨⟨Z533,Z3896,Z533,Z533⟩,⟨Z1402,Z4156,Z1402,Z1402⟩,Z2170,Z2901⟩,⟨⟨Z752,Z3964,Z752,Z752⟩,Z1543,Z2389,Z3268⟩,⟨⟨Z974,Z4028,Z974,Z974⟩,Z1720,Z2648,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3488,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1008,Z4048,Z1008,Z1008⟩,Z1763,Z2674⟩,⟨⟨(R u1 Z379 1),Z3760,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1307,Z4112,Z1307,Z1307⟩,(R u7 Z1967 7),Z2807⟩,⟨⟨Z610,Z3919,Z610,Z610⟩,Z1423,(R u108 Z2259 108),Z3052⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3984,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1584,Z2444,Z3295⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3577,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u70 Z1089 70),Z4064,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1821 u44 44),Z2690⟩,⟨⟨Z454,Z3816,Z454,Z454⟩,⟨Z1354,Z4128,Z1354,Z1354⟩,(R u71 Z2004 71),Z2835⟩,⟨⟨(R u70 Z673 70),Z3935,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1491,(R u125 Z2318 125),(R u125 Z3155 125)⟩,⟨⟨Z898,Z4000,Z898,Z898⟩,Z1620,Z2541,Z3312⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3620,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u71 Z1144 71),Z4080,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1875 u5 5),(R Z2749 u113 113)⟩,⟨⟨Z503,Z3864,Z503,Z503⟩,⟨Z1383,Z4144,Z1383,Z1383⟩,Z2060,Z2880⟩,⟨⟨(R u71 Z721 71),Z3952,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1525,Z2362,(R (R Z3232 u59 59) u61 61)⟩,⟨⟨Z942,Z4016,Z942,Z942⟩,(R u1 Z1653 1),(R Z2619 u59 59),Z3339⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3689,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1186,Z4096,Z1186,Z1186⟩,(R u6 Z1918 6),Z2782⟩,⟨⟨(R Z551 u44 44),Z3903,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1406,Z4160,Z1406,Z1406⟩,(R (R (R Z2194 u41 41) u44 44) u59 59),Z2907⟩,⟨⟨Z761,Z3968,Z761,Z761⟩,Z1550,Z2401,Z3272⟩,⟨⟨Z978,Z4032,Z978,Z978⟩,Z1725,Z2652,Z3415⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3509,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1022,Z4052,Z1022,Z1022⟩,Z1778,Z2678⟩,⟨⟨(R u65 Z405 65),Z3764,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4116,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u7 Z1976 7),Z2811⟩,⟨⟨Z619,Z3923,Z619,Z619⟩,Z1428,(R u108 Z2263 108),(R u108 Z3098 108)⟩,⟨⟨Z870,Z3988,Z870,Z870⟩,Z1604,(R Z2460 u44 44),Z3299⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3593,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u70 Z1099 70),(R Z4068 u45 45),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u108 Z1827 108),Z2696⟩,⟨⟨Z466,Z3828,Z466,Z466⟩,⟨(R (R Z1371 u89 89) u123 123),(R Z4132 u45 45),(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z2017,Z2843⟩,⟨⟨(R u70 Z679 70),Z3940,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1506,Z2340,(R u58 Z3177 58)⟩,⟨⟨Z907,Z4004,Z907,Z907⟩,Z1625,Z2583,Z3317⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3642,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u71 Z1152 71),Z4084,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1881,Z2756⟩,⟨⟨Z513,Z3875,Z513,Z513⟩,⟨Z1387,Z4148,Z1387,Z1387⟩,Z2117,Z2884⟩,⟨⟨(R u71 Z730 71),Z3956,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1531,Z2369,(R Z3236 u59 59)⟩,⟨⟨Z950,Z4020,Z950,Z950⟩,(R (R Z1687 u105 105) u113 113),Z2630,Z3375⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3710,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1200,Z4100,Z1200,Z1200⟩,(R u6 Z1924 6),Z2786⟩,⟨⟨(R u108 Z560 108),Z3907,(R u108 Z560 108),(R u108 Z560 108)⟩,⟨Z1411,Z4164,Z1411,Z1411⟩,(R u108 Z2203 108),Z2911⟩,⟨⟨Z781,Z3972,Z781,Z781⟩,Z1558,Z2411,Z3276⟩,⟨⟨Z982,Z4036,Z982,Z982⟩,Z1736,Z2656,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3515,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z1054 u69 69),Z4056,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1786,Z2682⟩,⟨⟨Z424,Z3786,Z424,Z424⟩,⟨Z1322,Z4120,Z1322,Z1322⟩,(R u71 Z1991 71),Z2815⟩,⟨⟨(R u6 Z647 6),Z3927,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1475 u89 89),(R u108 Z2268 108),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z880,Z3992,Z880,Z880⟩,Z1612,(R u108 Z2468 108),Z3304⟩⟩,⟨⟨⟨Z189,Z3610,Z189,Z189⟩,⟨Z1105,Z4072,Z1105,Z1105⟩,(R u108 Z1836 108),Z2700⟩,⟨⟨Z475,Z3832,Z475,Z475⟩,⟨Z1375,(R Z4136 u45 45),Z1375,Z1375⟩,Z2025,Z2854⟩,⟨⟨(R u7 Z694 7),Z3944,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1510,Z2345,(R u125 Z3188 125)⟩,⟨⟨Z924,Z4008,Z924,Z924⟩,Z1635,(R (R Z2591 u113 113) u122 122),Z3321⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3653,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1163,Z4088,Z1163,Z1163⟩,(R Z1900 u69 69),Z2762⟩,⟨⟨Z525,Z3883,Z525,Z525⟩,⟨Z1392,Z4152,Z1392,Z1392⟩,(R u108 Z2156 108),Z2889⟩,⟨⟨Z745,Z3960,Z745,Z745⟩,Z1535,Z2377,Z3264⟩,⟨⟨Z958,Z4024,Z958,Z958⟩,Z1704,(R (R Z2644 u113 113) u123 123),Z3382⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3721,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1212,(R Z4104 u45 45),Z1212,Z1212⟩,(R u70 Z1944 70),Z2793⟩,⟨⟨(R u108 Z568 108),Z3911,(R u108 Z568 108),(R u108 Z568 108)⟩,Z1415,(R u108 Z2250 108),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z791,Z3976,Z791,Z791⟩,Z1566,Z2419,Z3280⟩,⟨⟨Z998,Z4040,Z998,Z998⟩,Z1745,Z2660,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3470,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1003,Z4045,Z1003,Z1003⟩,Z1752,Z2665⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3756,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u58 Z1289 58),Z4109,(R u58 Z1289 58),(R u58 Z1289 58)⟩,Z1952,Z2801⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3916,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,Z1420,(R u108 Z2255 108),(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨(R u65 Z821 65),Z3981,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1579,Z2433,Z3291⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3572,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u6 Z1074 6),Z4061,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1799,Z2687⟩,⟨⟨Z447,Z3803,Z447,Z447⟩,⟨(R Z1347 u59 59),Z4125,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u71 Z2000 71),Z2823⟩,⟨⟨(R u70 Z667 70),Z3932,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1485,(R u108 Z2274 108),(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨Z892,(R Z3997 u45 45),Z892,Z892⟩,Z1617,(R u108 Z2478 108),Z3309⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3617,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u7 Z1130 7),Z4077,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1848,(R u125 Z2728 125)⟩,⟨⟨Z484,Z3861,Z484,Z484⟩,⟨Z1380,Z4141,Z1380,Z1380⟩,Z2051,Z2869⟩,⟨⟨(R u71 Z714 71),Z3949,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1520,Z2359,Z3219⟩,⟨⟨Z933,Z4013,Z933,Z933⟩,Z1640,(R (R Z2615 u49 49) u59 59),Z3333⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3661,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1178,(R Z4093 u45 45),Z1178,Z1178⟩,(R u6 Z1912 6),Z2768⟩,⟨⟨Z548,Z3900,Z548,Z548⟩,⟨Z1403,Z4157,Z1403,Z1403⟩,Z2188,Z2902⟩,⟨⟨Z755,Z3965,Z755,Z755⟩,Z1544,Z2390,Z3269⟩,⟨⟨Z975,Z4029,Z975,Z975⟩,Z1721,Z2649,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3498,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1009,Z4049,Z1009,Z1009⟩,Z1769,Z2675⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3761,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z1309,Z4113,Z1309,Z1309⟩,(R u7 Z1971 7),Z2808⟩,⟨⟨Z612,Z3920,Z612,Z612⟩,Z1425,(R u108 Z2260 108),(R (R Z3077 u44 44) u59 59)⟩,⟨⟨Z845,Z3985,Z845,Z845⟩,Z1586,Z2455,Z3296⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3578,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u70 Z1091 70),Z4065,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1823 u44 44),Z2691⟩,⟨⟨Z457,Z3823,Z457,Z457⟩,⟨Z1356,Z4129,Z1356,Z1356⟩,Z2005,Z2837⟩,⟨⟨(R u70 Z674 70),Z3936,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1494,(R u125 Z2322 125),Z3158⟩,⟨⟨Z900,Z4001,Z900,Z900⟩,Z1621,(R Z2564 u49 49),Z3313⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3632,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u71 Z1146 71),(R Z4081 u45 45),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R (R Z1876 u5 5) u45 45),Z2753⟩,⟨⟨Z506,Z3866,Z506,Z506⟩,⟨Z1384,Z4145,Z1384,Z1384⟩,Z2061,Z2881⟩,⟨⟨(R u71 Z723 71),Z3953,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1526,Z2366,(R (R Z3233 u59 59) u61 61)⟩,⟨⟨Z945,Z4017,Z945,Z945⟩,(R u65 Z1670 65),(R (R Z2620 u49 49) u59 59),Z3341⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3696,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1187,Z4097,Z1187,Z1187⟩,(R u6 Z1920 6),Z2783⟩,⟨⟨(R Z552 u44 44),Z3904,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1407,Z4161,Z1407,Z1407⟩,(R (R Z2195 u44 44) u59 59),Z2908⟩,⟨⟨Z766,Z3969,Z766,Z766⟩,Z1552,(R Z2404 u45 45),Z3273⟩,⟨⟨Z979,Z4033,Z979,Z979⟩,Z1727,Z2653,Z3417⟩⟩⟩,⟨⟨⟨⟨Z35,Z3510,Z35,Z35⟩,⟨Z1035,Z4053,Z1035,Z1035⟩,Z1780,Z2679⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3775,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4117,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u7 Z1977 7),Z2812⟩,⟨⟨(R Z627 u69 69),Z3924,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1450 u25 25) u61 61),(R u108 Z2264 108),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z873,Z3989,Z873,Z873⟩,Z1609,(R Z2461 u44 44),Z3301⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3596,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u70 Z1100 70),Z4069,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1828,Z2697⟩,⟨⟨Z468,Z3829,Z468,Z468⟩,⟨(R (R Z1372 u89 89) u123 123),(R Z4133 u45 45),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z2019,Z2844⟩,⟨⟨Z682,Z3941,Z682,Z682⟩,Z1507,Z2341,Z3178⟩,⟨⟨Z913,Z4005,Z913,Z913⟩,Z1627,Z2586,Z3318⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3645,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u71 Z1153 71),Z4085,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1883,Z2757⟩,⟨⟨Z516,Z3880,Z516,Z516⟩,⟨Z1388,Z4149,Z1388,Z1388⟩,(R u58 Z2137 58),Z2885⟩,⟨⟨(R u71 Z732 71),Z3957,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1532,Z2371,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z951,Z4021,Z951,Z951⟩,Z1693,Z2639,Z3376⟩⟩,⟨⟨⟨Z315,Z3712,Z315,Z315⟩,⟨Z1204,Z4101,Z1204,Z1204⟩,(R u70 Z1935 70),Z2790⟩,⟨⟨(R u108 Z562 108),Z3908,(R u108 Z562 108),(R u108 Z562 108)⟩,⟨Z1412,Z4165,Z1412,Z1412⟩,(R u108 Z2205 108),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z784,Z3973,Z784,Z784⟩,Z1561,Z2412,Z3277⟩,⟨⟨Z986,Z4037,Z986,Z986⟩,Z1741,Z2657,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3545,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z1056 u69 69),Z4057,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1789,Z2683⟩,⟨⟨Z425,Z3787,Z425,Z425⟩,⟨Z1330,Z4121,Z1330,Z1330⟩,(R u71 Z1993 71),Z2817⟩,⟨⟨(R u6 Z648 6),Z3928,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1481,(R u108 Z2269 108),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z882,Z3993,Z882,Z882⟩,Z1613,(R u108 Z2472 108),Z3305⟩⟩,⟨⟨⟨Z190,Z3613,Z190,Z190⟩,⟨(R u7 Z1116 7),Z4073,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1837,Z2710⟩,⟨⟨Z477,Z3849,Z477,Z477⟩,⟨Z1376,(R Z4137 u45 45),Z1376,Z1376⟩,Z2028,Z2856⟩,⟨⟨(R u7 Z695 7),Z3945,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1512,(R Z2354 u45 45),(R u125 Z3193 125)⟩,⟨⟨Z926,Z4009,Z926,Z926⟩,Z1636,(R (R Z2592 u113 113) u122 122),Z3324⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3654,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1170,Z4089,Z1170,Z1170⟩,(R Z1901 u69 69),Z2764⟩,⟨⟨Z526,Z3884,Z526,Z526⟩,⟨Z1393,Z4153,Z1393,Z1393⟩,(R u108 Z2158 108),Z2892⟩,⟨⟨Z746,(R Z3961 u45 45),Z746,Z746⟩,Z1538,Z2381,Z3265⟩,⟨⟨Z960,Z4025,Z960,Z960⟩,Z1707,(R Z2645 u123 123),Z3384⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3722,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1213,Z4105,Z1213,Z1213⟩,(R u70 Z1947 70),Z2794⟩,⟨⟨(R u108 Z569 108),Z3912,(R u108 Z569 108),(R u108 Z569 108)⟩,Z1416,(R u108 Z2251 108),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨(R u1 Z795 1),Z3977,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1567,Z2421,Z3281⟩,⟨⟨Z999,Z4041,Z999,Z999⟩,Z1746,Z2661,Z3445⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
