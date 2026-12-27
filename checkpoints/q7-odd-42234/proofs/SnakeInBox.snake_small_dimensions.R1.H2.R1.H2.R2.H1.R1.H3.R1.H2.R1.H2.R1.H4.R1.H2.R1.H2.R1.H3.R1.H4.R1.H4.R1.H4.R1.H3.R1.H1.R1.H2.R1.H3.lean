import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s2176965 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3457353) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 102816082665643) (lf 117661166649416) (lf 102816082665643) (lf 102816082665643)) (lf 128107132035269) (lf 57731139051561)) (node (node (lf 663569) (lf 11275378728) (lf 663569) (lf 663569)) (node (lf 101167217803412) (lf 139654889193596) (lf 101167217803412) (lf 101167217803412)) (lf 62128917192781) (lf 140203773485287)) (node (node (lf 50029859676187) (lf 16644104312) (lf 50029859676187) (lf 50029859676187)) (lf 103916399583387) (lf 123709622493337) (lf 140754468700348)) (node (node (lf 123708011454617) (lf 119858042454056) (lf 123708011454617) (lf 123708011454617)) (lf 96718788228421268288241696) (lf 69825364451359) (lf 3449251))) (node (node (node (lf 1122437) (lf 3359067) (lf 1122437) (lf 1122437)) (node (lf 401453) (lf 131955623329876) (lf 401453) (lf 401453)) (lf 120410282221763) (lf 1080992019110232232)) (node (node (lf 99516339658901) (lf 15033171973) (lf 99516339658901) (lf 99516339658901)) (lf 1515577) (lf 12544200349672429617172) (lf 141303419314353)) (node (node (lf 981886983818403986) (lf 12886089792) (lf 981886983818403986) (lf 981886983818403986)) (lf 139101174472891) (lf 1558297154224209946) (lf 1153061708313116862)) (node (node (lf 99517413499043) (lf 123157382692916) (lf 99517413499043) (lf 99517413499043)) (lf 9445602263833815416992) (lf 9371954918370892693662) (lf 3244303))) (node (node (node (lf 110512261243017) (lf 3342701) (lf 110512261243017) (lf 110512261243017)) (node (lf 12819243183) (lf 128657491050586) (lf 12819243183) (lf 12819243183)) (lf 663629) (lf 7584178221)) (node (node (lf 87421443301523) (lf 1105937) (lf 87421443301523) (lf 87421443301523)) (lf 66524816023593) (lf 122610110881991) (lf 827477)) (node (node (lf 2214846491) (lf 16107044881) (lf 2214846491) (lf 2214846491)) (lf 1564735) (lf 68725987057749) (lf 70926889525313)) (node (node (lf 96218610196643) (lf 126456051843126) (lf 96218610196643) (lf 96218610196643)) (lf 918844288368394372) (lf 9445746397715736690848) (lf 3375401))) (node (node (node (lf 385041) (lf 3187075) (lf 385041) (lf 385041)) (node (lf 106114751783081) (lf 16912449636) (lf 106114751783081) (lf 106114751783081)) (lf 7449862223) (lf 69826438324327)) (node (node (lf 88520954929301) (lf 14228185172) (lf 88520954929301) (lf 88520954929301)) (lf 136901614280873) (lf 53332287332425) (lf 17249018089)) (node (node (lf 14966841503) (lf 119856968712216) (lf 14966841503) (lf 14966841503)) (lf 105015911309487) (lf 139103053717709) (lf 141304224686273)) (node (node (lf 92919941079177) (lf 136351925076026) (lf 92919941079177) (lf 92919941079177)) (lf 127007083520195) (lf 1908841) (lf 3391803)))) (node (node (node (node (lf 1204359) (lf 3342667) (lf 1204359) (lf 1204359)) (node (lf 129205167038635) (lf 126457259802696) (lf 129205167038635) (lf 129205167038635)) (lf 8560262142083443769540) (lf 136905372803303)) (node (node (lf 1712273) (lf 12214902838) (lf 1712273) (lf 1712273)) (lf 34638441930775) (lf 132505178595533) (lf 9372026984762366017742)) (node (node (lf 10404224882845128286226) (lf 17046757502) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103366643761306) (lf 136904298930377) (lf 70927023595583)) (node (node (lf 8265006124671624741008) (lf 128654135607336) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 106115691421873) (lf 123710025195727) (lf 3383707))) (node (node (node (lf 73735) (lf 3318163) (lf 73735) (lf 73735)) (node (lf 11879686309) (lf 119861129461846) (lf 11879686309) (lf 11879686309)) (lf 129206509461699) (lf 7449960523)) (node (node (lf 6641530511650192507012) (lf 15435874309) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 66524279136309) (lf 120960776315076) (lf 1153054011731804336)) (node (node (lf 6241361947) (lf 14228267092) (lf 6241361947) (lf 6241361947)) (lf 139100906021037) (lf 122060556427466) (lf 70927023841377)) (node (node (lf 810742502202318980) (lf 131953475846196) (lf 810742502202318980) (lf 810742502202318980)) (lf 13356277955) (lf 106390194929471084095537184) (lf 3162391))) (node (node (node (lf 237585) (lf 3375473) (lf 237585) (lf 237585)) (node (lf 16040452267) (lf 139652607492186) (lf 16040452267) (lf 16040452267)) (lf 14027432133) (lf 8389533797)) (node (node (lf 118208171548823) (lf 11274616839) (lf 118208171548823) (lf 118208171548823)) (lf 106115288719541) (lf 999917878962077846) (lf 2040039)) (node (node (lf 2080595991) (lf 16912449553) (lf 2080595991) (lf 2080595991)) (lf 69823350956087) (lf 139103322218715) (lf 70926620958785)) (node (node (lf 127005338443943) (lf 138550679928886) (lf 127005338443943) (lf 127005338443943)) (lf 1630279) (lf 6778560549) (lf 3522857))) (node (node (node (lf 1695889) (lf 3383707) (lf 1695889) (lf 1695889)) (node (lf 132504104607913) (lf 136354877866086) (lf 132504104607913) (lf 132504104607913)) (lf 16040730831) (lf 69826438291503)) (node (node (lf 119307817394327) (lf 14630838362) (lf 119307817394327) (lf 119307817394327)) (lf 136902151184537) (lf 53332287234073) (lf 16712016057)) (node (node (lf 53328528793625) (lf 128653061865496) (lf 53328528793625) (lf 53328528793625)) (lf 140200551866527) (lf 9298167940976811344028) (lf 141303956119745)) (node (node (lf 6789194545579406164104) (lf 116561118134336) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8486466157489772093574) (lf 57731273498665) (lf 3350935)))) (node (node (node (node (lf 1597587) (lf 3375445) (lf 1597587) (lf 1597587)) (node (lf 129205167022243) (lf 138551887888456) (lf 129205167022243) (lf 129205167022243)) (lf 8560262142083443769480) (lf 136904835915945)) (node (node (lf 10403094675) (lf 12885991488) (lf 10403094675) (lf 10403094675)) (lf 1396146674501730326) (lf 132505178579145) (lf 1974385)) (node (node (lf 120409073885339) (lf 11275477032) (lf 120409073885339) (lf 120409073885339)) (lf 35738222026797) (lf 9150593986187843141784) (lf 14093889002892771967038)) (node (node (lf 11208532131) (lf 139649252048936) (lf 11208532131) (lf 11208532131)) (lf 106115557105825) (lf 140202699612375) (lf 3178765))) (node (node (node (lf 1122439) (lf 3490145) (lf 1122439) (lf 1122439)) (node (lf 3288719403) (lf 128657222615126) (lf 3288719403) (lf 3288719403)) (lf 1053955576194228418) (lf 15973834954)) (node (node (lf 30238247673875) (lf 16107217008) (lf 30238247673875) (lf 30238247673875)) (lf 31339772715033) (lf 120960574849172) (lf 1153054011328954544)) (node (node (lf 14832345243) (lf 14630920282) (lf 14832345243) (lf 14832345243)) (lf 139101174472885) (lf 120960977551514) (lf 70927023808577)) (node (node (lf 30239724216359) (lf 102266795671606) (lf 30239724216359) (lf 30239724216359)) (lf 1613893) (lf 123710025212065) (lf 3490073))) (node (node (node (lf 1286289) (lf 3252619) (lf 1286289) (lf 1286289)) (node (lf 8781505959783715651750) (lf 131956428636256) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1695823) (lf 62129856929895)) (node (node (lf 7896026205551422750854) (lf 12214255623) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106115288719529) (lf 66526426882133) (lf 2089175)) (node (node (lf 10805829783) (lf 92369177608216) (lf 10805829783) (lf 10805829783)) (lf 69823216705583) (lf 121510733455517) (lf 141304359002337)) (node (node (lf 8486322024707362447494) (lf 116560715481146) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 56630151028807) (lf 1612345848116068390) (lf 3375413))) (node (node (node (lf 1433759) (lf 3506559) (lf 1433759) (lf 1433759)) (node (lf 8855301943827497287824) (lf 136355146301546) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 14966972615) (lf 140203907735787)) (node (node (lf 119309428007061) (lf 1106020) (lf 119309428007061) (lf 119309428007061)) (lf 1531963) (lf 119311441764553) (lf 136904835801273)) (node (node (lf 53330676293661) (lf 139648178307096) (lf 53330676293661) (lf 53330676293661)) (lf 9371810785588483047582) (lf 1826911) (lf 9482770504547611443392)) (node (node (lf 8560118009301034123400) (lf 12885721152) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 57729796874311) (lf 66527500755017) (lf 3506497)))) (node (node (node (node (lf 73733) (lf 3424599) (lf 73733) (lf 73733)) (node (lf 1053944578930204834) (lf 123159530176596) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 58829979639883) (lf 132506789159081)) (node (node (lf 99516071190675) (lf 14228168788) (lf 99516071190675) (lf 99516071190675)) (lf 105015642742935) (lf 8855378520966094717072) (lf 141303419363561)) (node (node (lf 120409073868947) (lf 12215001142) (lf 120409073868947) (lf 120409073868947)) (lf 68723839311925) (lf 52232909840411) (lf 141304358887615)) (node (node (lf 1351717) (lf 109963242962996) (lf 1351717) (lf 1351717)) (lf 9445602264933595545776) (lf 9371954918371161194702) (lf 3293453))) (node (node (node (lf 1122313) (lf 3457383) (lf 1122313) (lf 1122313)) (node (lf 7449468967) (lf 139652339056726) (lf 7449468967) (lf 7449468967)) (lf 1679437) (lf 130857655943338)) (node (node (lf 47832447000599) (lf 16912523388) (lf 47832447000599) (lf 47832447000599)) (lf 35737953542169) (lf 1540282755513507862) (lf 991285)) (node (node (lf 12684861589) (lf 1187940) (lf 12684861589) (lf 12684861589)) (lf 139100905971869) (lf 53332555817037) (lf 70926889590897)) (node (node (lf 56628003266595) (lf 117659958689846) (lf 56628003266595) (lf 56628003266595)) (lf 117111478853827) (lf 9445746397716005191888) (lf 3244315))) (node (node (node (lf 1679517) (lf 3449251) (lf 1679517) (lf 1679517)) (node (lf 62126769446953) (lf 15435874404) (lf 62126769446953) (lf 62126769446953)) (lf 7449747535) (lf 62129856897103)) (node (node (lf 84628054144109948558278664) (lf 12886007872) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 106115288703145) (lf 53332287348761) (lf 1761463)) (node (node (lf 12819095707) (lf 105563317338136) (lf 12819095707) (lf 12819095707)) (lf 106115691405471) (lf 139103322218709) (lf 141304224751857)) (node (node (lf 89464347826474012186542088) (lf 12483067962) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 56630687948871) (lf 15638257831) (lf 3473719))) (node (node (node (lf 1187857) (lf 1089553) (lf 1187857) (lf 1187857)) (node (lf 101716973625493) (lf 138554572243056) (lf 101716973625493) (lf 101716973625493)) (lf 1712209) (lf 132507192058063)) (node (node (lf 7969822186296669536392) (lf 15704580202) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11584834534455803985946) (lf 136903762043081) (lf 141304224522429)) (node (node (lf 123705863954585) (lf 105564391079976) (lf 123705863954585) (lf 123705863954585)) (lf 35738356162593) (lf 69825498701911) (lf 3219847)) (node (node (lf 58827831877675) (lf 136352327729216) (lf 58827831877675) (lf 58827831877675)) (lf 99135754527527676485861384) (lf 62129454227529) (lf 3227975))))) (node (node (node (node (node (lf 1204357) (lf 3490121) (lf 1204357) (lf 1204357)) (node (lf 129204361732267) (lf 119860189937736) (lf 129204361732267) (lf 129204361732267)) (lf 128107668906181) (lf 66528037642313)) (node (node (lf 1187977) (lf 12080021509) (lf 1187977) (lf 1187977)) (lf 103366241058964) (lf 62128917192777) (lf 131407411994831)) (node (node (lf 50031738724379) (lf 16912449543) (lf 50031738724379) (lf 50031738724379)) (lf 105015911211163) (lf 136903762026697) (lf 16980345020)) (node (node (lf 7084274890716363292816) (lf 123156577386536) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 96718788228421268288176160) (lf 69825364418639) (lf 3482023))) (node (node (node (lf 1220741) (lf 3391835) (lf 1220741) (lf 1220741)) (node (lf 11879686315) (lf 136353669906516) (lf 11879686315) (lf 11879686315)) (lf 129206375243971) (lf 1117020816129196200)) (node (node (lf 117108525703317) (lf 15033475168) (lf 117108525703317) (lf 117108525703317)) (lf 35737953558581) (lf 121510599237829) (lf 132506789224625)) (node (node (lf 2214830107) (lf 13422362641) (lf 2214830107) (lf 2214830107)) (lf 103916399665325) (lf 122610379350219) (lf 2105473)) (node (node (lf 99517413531813) (lf 12080414772) (lf 99517413531813) (lf 99517413531813)) (lf 1597507) (lf 9371950412022486253726) (lf 3260687))) (node (node (node (lf 6198790635083801870468) (lf 3285391) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 16040468655) (lf 131956025983066) (lf 16040468655) (lf 16040468655)) (lf 14027432139) (lf 8389484645)) (node (node (lf 100615582834835) (lf 1187975) (lf 100615582834835) (lf 100615582834835)) (lf 66524816023577) (lf 14967054551) (lf 827445)) (node (node (lf 2214846487) (lf 16107315312) (lf 2214846487) (lf 2214846487)) (lf 35738356244535) (lf 53332555767837) (lf 70926889394241)) (node (node (lf 100616656707747) (lf 128655075131446) (lf 100616656707747) (lf 100616656707747)) (lf 954873085387358340) (lf 9445746396616225063072) (lf 3408169))) (node (node (node (lf 647185) (lf 3219847) (lf 647185) (lf 647185)) (node (lf 106114751766697) (lf 17046683748) (lf 106114751766697) (lf 106114751766697)) (lf 14027448523) (lf 69826438324303)) (node (node (lf 84122774184073) (lf 14362001415) (lf 84122774184073) (lf 84122774184073)) (lf 136901614280857) (lf 66526963769429) (lf 17249018073)) (node (node (lf 8191210140627843104918) (lf 123155503644696) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911309471) (lf 139103053717661) (lf 141304224555201)) (node (node (lf 128104447402149) (lf 138550948364346) (lf 128104447402149) (lf 128104447402149)) (lf 118211393167559) (lf 62129454243941) (lf 3440955)))) (node (node (node (node (lf 1335431) (lf 3178833) (lf 1335431) (lf 1335431)) (node (lf 102816082649251) (lf 128656283091016) (lf 102816082649251) (lf 102816082649251)) (lf 7969930299079227113608) (lf 132506789404873)) (node (node (lf 1204243) (lf 12482723845) (lf 1204243) (lf 1204243)) (lf 34638307581975) (lf 123709085573321) (lf 9372026984762366017710)) (node (node (lf 10404368998033204142098) (lf 10200743953) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 104466155389082) (lf 123709622395033) (lf 1720445434923434078)) (node (node (lf 8265006124671490523280) (lf 131952670539816) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 106115691421857) (lf 140202833862875) (lf 3178761))) (node (node (node (lf 188423) (lf 3375457) (lf 188423) (lf 188423)) (node (lf 12685025453) (lf 123159664394326) (lf 12685025453) (lf 12685025453)) (lf 129207314800843) (lf 7181262891)) (node (node (lf 7822122132367603810436) (lf 15436128358) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 35737953558569) (lf 990910679573102740) (lf 1085498367650955440)) (node (node (lf 10805813403) (lf 14362001425) (lf 10805813403) (lf 10805813403)) (lf 139100906021021) (lf 999920078253801626) (lf 70927023841345)) (node (node (lf 1368103) (lf 136351522422836) (lf 1368103) (lf 1368103)) (lf 13624713411) (lf 106390194929471084095471648) (lf 3277079))) (node (node (node (lf 368657) (lf 3441009) (lf 368657) (lf 368657)) (node (lf 12819226791) (lf 15033204832) (lf 12819226791) (lf 12819226791)) (lf 14832771277) (lf 7584129069)) (node (node (lf 6715326495144419672198) (lf 11275395112) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101717107974313) (lf 1777753) (lf 2040023)) (node (node (lf 4228112411) (lf 16912621692) (lf 4228112411) (lf 4228112411)) (lf 69823350956079) (lf 123709890977949) (lf 70926084087873)) (node (node (lf 127005338427555) (lf 139650191573046) (lf 127005338427555) (lf 127005338427555)) (lf 43435608825923) (lf 1892455) (lf 3260715))) (node (node (node (lf 1302663) (lf 3408255) (lf 1302663) (lf 1302663)) (node (lf 7084346957107568115856) (lf 138553901154406) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 13893198023) (lf 110620845065368920025317422)) (node (node (lf 119309428007063) (lf 15033171975) (lf 119309428007063) (lf 119309428007063)) (lf 136901614182553) (lf 66526963769369) (lf 16711884985)) (node (node (lf 53330676293663) (lf 131951596797976) (lf 53330676293663) (lf 53330676293663)) (lf 9371810785588751548590) (lf 9298167940976811278492) (lf 141303419248833)) (node (node (lf 8560118009301034123428) (lf 117660629778496) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 8486466157489704943750) (lf 66528037642343) (lf 3375425)))) (node (node (node (node (lf 1597603) (lf 3391829) (lf 1597603) (lf 1597603)) (node (lf 837765199746654370) (lf 139651399532616) (lf 837765199746654370) (lf 837765199746654370)) (lf 8560262142083443753096) (lf 128108608430249)) (node (node (lf 10403111059) (lf 13422362629) (lf 10403111059) (lf 10403111059)) (lf 11437260579666835849238) (lf 132506252353741) (lf 8657969263)) (node (node (lf 102815008776339) (lf 12080021521) (lf 102815008776339) (lf 102815008776339)) (lf 35738222026781) (lf 1794139) (lf 1720444884026638398)) (node (node (lf 11476967587) (lf 100067638165556) (lf 11476967587) (lf 11476967587)) (lf 141300197728433) (lf 122610245099679) (lf 3195149))) (node (node (node (lf 1237127) (lf 3514795) (lf 1237127) (lf 1237127)) (node (lf 3288719399) (lf 131955757547606) (lf 3288719399) (lf 3288719399)) (lf 1053962173398221003) (lf 15973834922)) (node (node (lf 47830433718291) (lf 16643981317) (lf 47830433718291) (lf 47830433718291)) (lf 66524279136297) (lf 990910679573102740) (lf 1024121)) (node (node (lf 10805813397) (lf 15033171985) (lf 10805813397) (lf 10805813397)) (lf 139101174472877) (lf 122060489179290) (lf 70927023743073)) (node (node (lf 56628003282983) (lf 105565330604086) (lf 56628003282983) (lf 56628003282983)) (lf 55530236715075) (lf 123710025179345) (lf 3522841))) (node (node (node (lf 1679505) (lf 3375481) (lf 1679505) (lf 1679505)) (node (lf 1450033) (lf 136354475212896) (lf 1450033) (lf 1450033)) (lf 5436465227) (lf 69826572574827)) (node (node (lf 1253401) (lf 12214919222) (lf 1253401) (lf 1253401)) (lf 136902151184567) (lf 48934106603545) (lf 2089143)) (node (node (lf 12819112095) (lf 98966247473176) (lf 12819112095) (lf 12819112095)) (lf 69823216672799) (lf 139103053766861) (lf 141304359002305)) (node (node (lf 8486322024707295297670) (lf 117660227125306) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 56630687899719) (lf 13208364209916567142438) (lf 3424565))) (node (node (node (lf 1695903) (lf 3539327) (lf 1695903) (lf 1695903)) (node (lf 1482805) (lf 138554169589866) (lf 1482805) (lf 1482805)) (lf 16040714439) (lf 132507192090831)) (node (node (lf 101715631349897) (lf 15435874311) (lf 101715631349897) (lf 101715631349897)) (lf 33539064422427) (lf 136903762043093) (lf 1153058409375531192)) (node (node (lf 53330676293657) (lf 98967321215016) (lf 53330676293657) (lf 53330676293657)) (lf 9371806279240076607646) (lf 53332690034775) (lf 3162371)) (node (node (lf 8560118009301034107016) (lf 126456722931776) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 99135754527527676485877828) (lf 66527500754985) (lf 3522881)))) (node (node (node (node (lf 172037) (lf 3473751) (lf 172037) (lf 172037)) (node (lf 1417261) (lf 14227898452) (lf 1417261) (lf 1417261)) (lf 58829979607107) (lf 136904835670185)) (node (node (lf 117108257235091) (lf 14362001413) (lf 117108257235091) (lf 117108257235091)) (lf 12819292311) (lf 8855446076609906966672) (lf 132507192074449)) (node (node (lf 837756402579759250) (lf 12482723857) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115557187765) (lf 1558297154291458122) (lf 141304358756543)) (node (node (lf 55528894308389) (lf 116560312827956) (lf 55528894308389) (lf 55528894308389)) (lf 9445602264933595545760) (lf 8265145767599913156766) (lf 3326221))) (node (node (node (lf 40134926082057) (lf 3506535) (lf 40134926082057) (lf 40134926082057)) (node (lf 7449600047) (lf 123159932829786) (lf 7449600047) (lf 7449600047)) (lf 5436448843) (lf 7584178277)) (node (node (lf 47832446984211) (lf 17046683653) (lf 47832446984211) (lf 47832446984211)) (lf 66524816023605) (lf 1540279456911376406) (lf 1024101)) (node (node (lf 14832345237) (lf 15435874321) (lf 14832345237) (lf 14832345237)) (lf 7084401006900703232156) (lf 68725987057755) (lf 70926889590881)) (node (node (lf 56628540137507) (lf 119858981978166) (lf 56628540137507) (lf 56628540137507)) (lf 117111747289283) (lf 8302034753247350751392) (lf 3277083))) (node (node (node (lf 1679533) (lf 3473785) (lf 1679533) (lf 1679533)) (node (lf 91882494582086001678942224) (lf 15704342628) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 5302214727) (lf 62129856897071)) (node (node (lf 84628054252200188107210772) (lf 13422362631) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 106115288703129) (lf 66526426882121) (lf 1144050660230742198)) (node (node (lf 14966579355) (lf 109961363914776) (lf 14966579355) (lf 14966579355)) (lf 140200686117051) (lf 123709890928797) (lf 141304224751841)) (node (node (lf 89464347826477860678582280) (lf 126456320278586) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 98531217785703672605851654) (lf 16040911015) (lf 3506487))) (node (node (node (lf 139273) (lf 10200743941) (lf 139273) (lf 139273)) (node (lf 103915996881045) (lf 139654083887216) (lf 103915996881045) (lf 103915996881045)) (lf 53331750412361) (lf 132507192058031)) (node (node (lf 7969822190145161576584) (lf 16107044871) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1414164371814563866) (lf 119311441666201) (lf 17181941980)) (node (node (lf 123708011454623) (lf 109962437656616) (lf 123708011454623) (lf 123708011454623)) (lf 35738222010401) (lf 53332690001951) (lf 3227907)) (node (node (lf 58827831894059) (lf 138551351017536) (lf 58827831894059) (lf 58827831894059)) (lf 128106595147973) (lf 62129454227497) (lf 3375433))))) (node (node (node (node (node (lf 1335429) (lf 3539273) (lf 1335429) (lf 1335429)) (node (lf 102815948431523) (lf 123158724870216) (lf 102815948431523) (lf 102815948431523)) (lf 128106595131529) (lf 66528037642281)) (node (node (lf 1319057) (lf 12080685108) (lf 1319057) (lf 1319057)) (lf 846777897163456660) (lf 101553901283135817486237712) (lf 140203773485263)) (node (node (lf 50031738740763) (lf 16912539772) (lf 50031738740763) (lf 50031738740763)) (lf 104466222637226) (lf 119311307448473) (lf 140754468700348)) (node (node (lf 8264866511433774596240) (lf 11275108392) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 96718788228421268019740704) (lf 69825364418591) (lf 3514795))) (node (node (node (lf 1351813) (lf 3440987) (lf 1351813) (lf 1351813)) (node (lf 11611234469) (lf 138552693194836) (lf 11611234469) (lf 11611234469)) (lf 129207314784459) (lf 1117024664621220008)) (node (node (lf 117110136316053) (lf 819205) (lf 117110136316053) (lf 117110136316053)) (lf 31339772813353) (lf 121510599237781) (lf 141303419117745)) (node (node (lf 1946378261) (lf 13422960712) (lf 1946378261) (lf 1946378261)) (lf 103916399665309) (lf 122610379350171) (lf 70927023841401)) (node (node (lf 774711505958748292) (lf 126455917625396) (lf 774711505958748292) (lf 774711505958748292)) (lf 5033746499) (lf 1843297) (lf 3293455))) (node (node (node (lf 7379382255801213173892) (lf 3309935) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11745452199) (lf 136354072559706) (lf 11745452199) (lf 11745452199)) (lf 13758980293) (lf 7181475917)) (node (node (lf 118207768879251) (lf 10200743943) (lf 118207768879251) (lf 118207768879251)) (lf 66524279021593) (lf 14564384919) (lf 696373)) (node (node (lf 4228128799) (lf 16643981329) (lf 4228128799) (lf 4228128799)) (lf 35738356244527) (lf 123709890978005) (lf 70926621089889)) (node (node (lf 127004935774371) (lf 131953610063926) (lf 127004935774371) (lf 127004935774371)) (lf 954875284410613892) (lf 860261) (lf 3424553))) (node (node (node (lf 9961593105864873607174) (lf 3416479) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 132503030833321) (lf 128658296356966) (lf 132503030833321) (lf 132503030833321)) (lf 14027448519) (lf 69826438324271)) (node (node (lf 101715094462613) (lf 14362402902) (lf 101715094462613) (lf 101715094462613)) (lf 106115288604825) (lf 53332287332377) (lf 17249018041)) (node (node (lf 1318945) (lf 10201366552) (lf 1318945) (lf 1318945)) (lf 140200551866551) (lf 9298167940976811344076) (lf 141303956250849)) (node (node (lf 128104984289445) (lf 139650460008506) (lf 128104984289445) (lf 128104984289445)) (lf 127007486189767) (lf 66527500755045) (lf 3506491)))) (node (node (node (node (lf 1597575) (lf 3211601) (lf 1597575) (lf 1597575)) (node (lf 129204361715875) (lf 131954818023496) (lf 129204361715875) (lf 129204361715875)) (lf 8560226109437932765320) (lf 132506789404841)) (node (node (lf 1812127763) (lf 12483338298) (lf 1812127763) (lf 1812127763)) (lf 1396149973103861798) (lf 132505178595529) (lf 9372026984762097385646)) (node (node (lf 120407194837147) (lf 10201735192) (lf 120407194837147) (lf 120407194837147)) (lf 1548349) (lf 136904298930329) (lf 1720445434923434046)) (node (node (lf 1335331) (lf 136350717116456) (lf 1335331) (lf 1335331)) (lf 141300197744829) (lf 123710025195679) (lf 3211529))) (node (node (node (lf 319495) (lf 3408225) (lf 319495) (lf 319495)) (node (lf 12684992677) (lf 14362116182) (lf 12684992677) (lf 12684992677)) (lf 129207314768067) (lf 1630363545428901930)) (node (node (lf 7822230220957683957892) (lf 15704563818) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 35737953558553) (lf 120960776315028) (lf 1153054011731607728)) (node (node (lf 10537361557) (lf 14362484822) (lf 10537361557) (lf 10537361557)) (lf 106115557138605) (lf 122060556427418) (lf 70927023808625)) (node (node (lf 30239321546787) (lf 138550545711156) (lf 30239321546787) (lf 30239321546787)) (lf 13624729795) (lf 106390194929471083827036192) (lf 3375385))) (node (node (node (lf 630801) (lf 3457393) (lf 630801) (lf 630801)) (node (lf 16040452263) (lf 126458870415456) (lf 16040452263) (lf 16040452263)) (lf 14832738501) (lf 13429788193593710182444)) (node (node (lf 7896026202252887867526) (lf 12080021511) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 101717107974297) (lf 53332287348821) (lf 2039991)) (node (node (lf 4228112407) (lf 17046683665) (lf 4228112407) (lf 4228112407)) (lf 69823350956063) (lf 121510733455565) (lf 141304359002361)) (node (node (lf 8486285992611741450374) (lf 105565599039546) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 47833655337027) (lf 1612349146718330950) (lf 3178801))) (node (node (node (lf 1433735) (lf 3441023) (lf 1433735) (lf 1433735)) (node (lf 8855234388183685070992) (lf 139653412798566) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14966972619) (lf 110621361574202983892762670)) (node (node (lf 101715631349909) (lf 15033491552) (lf 101715631349909) (lf 101715631349909)) (lf 9150449853405433594024) (lf 66526426767385) (lf 141303956185273)) (node (node (lf 35736342732825) (lf 136349643374616) (lf 35736342732825) (lf 35736342732825)) (lf 9371810785588751548574) (lf 9298154428528259072156) (lf 9482770506747171700960)) (node (node (lf 8560081976655523119240) (lf 119859653066816) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1646665) (lf 62129454243913) (lf 3408193)))) (node (node (node (node (lf 873787397950718084) (lf 3359063) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1053937981860438178) (lf 117661971955796) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1663051) (lf 136905372803273)) (node (node (lf 84672462880915) (lf 13422862408) (lf 84672462880915) (lf 84672462880915)) (lf 1396149973036613654) (lf 132506252353737) (lf 7584210993)) (node (node (lf 120407194820755) (lf 12080783412) (lf 120407194820755) (lf 120407194820755)) (lf 68723839311931) (lf 52233044189259) (lf 17249067247)) (node (node (lf 11476983971) (lf 102266661453876) (lf 11476983971) (lf 11476983971)) (lf 141300197728417) (lf 140202699612367) (lf 3244301))) (node (node (node (lf 1368199) (lf 3359079) (lf 1368199) (lf 1368199)) (node (lf 4228259887) (lf 136353804124246) (lf 4228259887) (lf 4228259887)) (lf 1053962173263995074) (lf 130857655943338)) (node (node (lf 30238650343447) (lf 16644087928) (lf 30238650343447) (lf 30238650343447)) (lf 66524279136281) (lf 1761367) (lf 991333)) (node (node (lf 12684894365) (lf 15033573472) (lf 12684894365) (lf 12684894365)) (lf 139101174472861) (lf 1810525) (lf 70927023743041)) (node (node (lf 56628540153895) (lf 109963377180726) (lf 56628540153895) (lf 56628540153895)) (lf 55531042054213) (lf 141302345490649) (lf 3162395))) (node (node (node (lf 1286277) (lf 3408249) (lf 1286277) (lf 1286277)) (node (lf 62126769446959) (lf 138553498501216) (lf 62126769446959) (lf 62126769446959)) (lf 5436465223) (lf 62129856929839)) (node (node (lf 31338296188951) (lf 12483354682) (lf 31338296188951) (lf 31338296188951)) (lf 136901614297257) (lf 53332287348809) (lf 1892567)) (node (node (lf 14966595743) (lf 100065759117336) (lf 14966595743) (lf 14966595743)) (lf 106115691405495) (lf 139103053766813) (lf 141304358904033)) (node (node (lf 1384489) (lf 119859250413626) (lf 1384489) (lf 1384489)) (lf 47834057990211) (lf 1612349146650951718) (lf 3359031))) (node (node (node (lf 1695919) (lf 1105925) (lf 1695919) (lf 1695919)) (node (lf 11363464596172608667668) (lf 139653681234026) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 16040845519) (lf 132507192090799)) (node (node (lf 6789122479188201341064) (lf 15436144742) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1414164371881812010) (lf 119311441764505) (lf 2072701)) (node (node (lf 87045020344130017658339344) (lf 100066832859176) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1581121) (lf 69825498701915) (lf 3187075)) (node (node (lf 1400875) (lf 128655746220096) (lf 1400875) (lf 1400875)) (lf 99135164195684672269221896) (lf 57731273269289) (lf 3547567)))) (node (node (node (node (lf 303109) (lf 3490135) (lf 303109) (lf 303109)) (node (lf 3288703019) (lf 126458065109076) (lf 3288703019) (lf 3288703019)) (lf 12175328513094859710530) (lf 1117024664621465800)) (node (node (lf 99516339626131) (lf 14362386518) (lf 99516339626131) (lf 99516339626131)) (lf 12282290327) (lf 8855446076609772716176) (lf 132507192074417)) (node (node (lf 981871590655615122) (lf 12483436602) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115557187757) (lf 1558297154291458074) (lf 17114587327)) (node (node (lf 95119098552483) (lf 117659824472116) (lf 95119098552483) (lf 95119098552483)) (lf 9445602264933595480224) (lf 9371954918371161194654) (lf 3162383))) (node (node (node (lf 79790579942186610048679940) (lf 3539303) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11879702699) (lf 14630551642) (lf 11879702699) (lf 11879702699)) (lf 630859) (lf 8389533803)) (node (node (lf 47832447049751) (lf 17046741118) (lf 47832447049751) (lf 47832447049751)) (lf 66524279119913) (lf 12617996333166656798742) (lf 1024085)) (node (node (lf 14832607389) (lf 15436226662) (lf 14832607389) (lf 14832607389)) (lf 9298023808194401632412) (lf 53332555816989) (lf 70926889590849)) (node (node (lf 56628540203047) (lf 123157516910646) (lf 56628540203047) (lf 56628540203047)) (lf 117111747322053) (lf 9445746397716005191840) (lf 3277089))) (node (node (node (lf 918828892453732484) (lf 3506553) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 106114751783085) (lf 16107044964) (lf 106114751783085) (lf 106114751783085)) (lf 7449731147) (lf 69826572574799)) (node (node (lf 84628054252196339615170568) (lf 13422878792) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 136902151184565) (lf 48934106505241) (lf 2039929)) (node (node (lf 12819095703) (lf 116558433779736) (lf 12819095703) (lf 12819095703)) (lf 140200686117039) (lf 139103322218701) (lf 141304224751809)) (node (node (lf 89464347826477860678565896) (lf 128655343566906) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 113812943986883) (lf 15503777959) (lf 3522871))) (node (node (node (lf 270353) (lf 10201636888) (lf 270353) (lf 270353)) (node (lf 103366442524836) (lf 138555109113976) (lf 103366442524836) (lf 103366442524836)) (lf 62128917192783) (lf 140203907735759)) (node (node (lf 7969822190145161560200) (lf 16107233392) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105016045559979) (lf 123709622493385) (lf 17181941948)) (node (node (lf 106113677893785) (lf 116559507521576) (lf 106113677893785) (lf 106113677893785)) (lf 35738221944865) (lf 69825498701903) (lf 3350935)) (node (node (lf 58827831861283) (lf 139650862661696) (lf 58827831861283) (lf 58827831861283)) (lf 110514274869385) (lf 66527500738633) (lf 3408201))))) (node (node (node (node (node (lf 1597573) (lf 3195211) (lf 1597573) (lf 1597573)) (node (lf 129204227498147) (lf 13422592072) (lf 129204227498147) (lf 129204227498147)) (lf 128107668971721) (lf 66527500509225)) (node (node (lf 1450129) (lf 12214255621) (lf 1450129) (lf 1450129)) (lf 1499191) (lf 114912858317001) (lf 140203773485231)) (node (node (lf 50031738707987) (lf 17046683655) (lf 50031738707987) (lf 50031738707987)) (lf 104466222637210) (lf 136903762026649) (lf 2089087)) (node (node (lf 8265006124671624773776) (lf 126455112319016) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 96718788228420168508112928) (lf 123710025195735) (lf 3547567))) (node (node (node (lf 1613957) (lf 3539291) (lf 1613957) (lf 1613957)) (node (lf 12684992683) (lf 139652204838996) (lf 12684992683) (lf 12684992683)) (lf 120410416439491) (lf 1925227)) (node (node (lf 117110136348821) (lf 1089636) (lf 117110136348821) (lf 117110136348821)) (lf 31339772813337) (lf 121510330671253) (lf 1153054011731804368)) (node (node (lf 4093878299) (lf 14227767313) (lf 4093878299) (lf 4093878299)) (lf 139100906021045) (lf 121510733373595) (lf 70927023841393)) (node (node (lf 810740302977712260) (lf 128654940913716) (lf 810740302977712260) (lf 810740302977712260)) (lf 1450199766641705027) (lf 106390194929471084095537232) (lf 3326223))) (node (node (node (lf 7379454313395251101828) (lf 3342703) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12819226795) (lf 138553095848026) (lf 12819226795) (lf 12819226795)) (lf 14832738507) (lf 7181475885)) (node (node (lf 100615985504407) (lf 10201653272) (lf 100615985504407) (lf 100615985504407)) (lf 94300641405253634983526424) (lf 14430036119) (lf 2089209)) (node (node (lf 6375612447) (lf 16644186232) (lf 6375612447) (lf 6375612447)) (lf 69823350956091) (lf 123709890977997) (lf 70926621089857)) (node (node (lf 100617059377319) (lf 136351656640566) (lf 100617059377319) (lf 100617059377319)) (lf 954875284611965060) (lf 827429) (lf 3457321))) (node (node (node (lf 1302673) (lf 3359103) (lf 1302673) (lf 1302673)) (node (lf 132504104607917) (lf 131956831289446) (lf 132504104607917) (lf 132504104607917)) (lf 14966989007) (lf 69826438291535)) (node (node (lf 119307280507029) (lf 14630469639) (lf 119307280507029) (lf 119307280507029)) (lf 136902151184553) (lf 66526963769417) (lf 16712016089)) (node (node (lf 35736342749209) (lf 126454038577176) (lf 35736342749209) (lf 35736342749209)) (lf 140200551866543) (lf 8265136760400524181660) (lf 141303956250817)) (node (node (lf 101716705222793) (lf 109964048269376) (lf 101716705222793) (lf 101716705222793)) (lf 7896134315035445444742) (lf 57731273498697) (lf 3522875)))) (node (node (node (node (lf 1335443) (lf 3342673) (lf 1335443) (lf 1335443)) (node (lf 129205167055019) (lf 136352864600136) (lf 129205167055019) (lf 129205167055019)) (lf 8560262138234951729288) (lf 136904835915977)) (node (node (lf 10134659219) (lf 12885426181) (lf 10134659219) (lf 10134659219)) (lf 1396149973103861782) (lf 123709085556937) (lf 9372022478413690945710)) (node (node (lf 120407060603027) (lf 11274616849) (lf 120407060603027) (lf 120407060603027)) (lf 35738222026805) (lf 136903761928345) (lf 1720445434923302974)) (node (node (lf 2886000675) (lf 138549740404776) (lf 2886000675) (lf 2886000675)) (lf 141300197744825) (lf 122610245099727) (lf 3227913))) (node (node (node (lf 581639) (lf 3440993) (lf 581639) (lf 581639)) (node (lf 846773498580123812) (lf 126458199326806) (lf 846773498580123812) (lf 846773498580123812)) (lf 981897982156300482) (lf 131407411765419)) (node (node (lf 1237015) (lf 16107044869) (lf 1237015) (lf 1237015)) (lf 66524816023607) (lf 118761551593620) (lf 9445818464106941382832)) (node (node (lf 12684861595) (lf 14630469649) (lf 12684861595) (lf 12684861595)) (lf 106115557138589) (lf 999920078253801626) (lf 70927023808609)) (node (node (lf 56627600613411) (lf 139650057355316) (lf 56627600613411) (lf 56627600613411)) (lf 111063963566275) (lf 106390194929469984315408416) (lf 3424537))) (node (node (node (lf 9887797121271134814212) (lf 3482023) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 16040583343) (lf 128657893703776) (lf 16040583343) (lf 16040583343)) (lf 990906280989769924) (lf 1957999)) (node (node (lf 7896026205551489900678) (lf 12080701492) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 136901614297269) (lf 48934106603593) (lf 2089191)) (node (node (lf 10805829787) (lf 17046839422) (lf 10805829787) (lf 10805829787)) (lf 69823216705591) (lf 139103053766869) (lf 141304359002353)) (node (node (lf 8486322021408760414342) (lf 109963645616186) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 47834058006599) (lf 1612349146718330918) (lf 3309873))) (node (node (node (lf 1695879) (lf 3473791) (lf 1695879) (lf 1695879)) (node (lf 8855301943827497320592) (lf 131957099724906) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 16040714443) (lf 132507192090855)) (node (node (lf 101715094446217) (lf 819207) (lf 101715094446217) (lf 101715094446217)) (lf 9150449853405433495704) (lf 123709622509781) (lf 141303956054201)) (node (node (lf 53328528777241) (lf 138548666662936) (lf 53328528777241) (lf 53328528777241)) (lf 9371810785588751483038) (lf 9298167940976408625308) (lf 9482770506747171569856)) (node (node (lf 8560118005452542083208) (lf 123158187999296) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 48933703852103) (lf 62129454243881) (lf 3440961)))) (node (node (node (node (lf 1089541) (lf 3408215) (lf 1089541) (lf 1089541)) (node (lf 1053944579064430763) (lf 119860995244116) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 58829979623499) (lf 136905372803241)) (node (node (lf 1220629) (lf 14227767301) (lf 1220629) (lf 1220629)) (lf 12819308727) (lf 8265082710607389065360) (lf 111225898279995991730552880)) (node (node (lf 120409073901723) (lf 12214255633) (lf 120409073901723) (lf 120409073901723)) (lf 35738221977629) (lf 51133398212635) (lf 17249067231)) (node (node (lf 93469629776035) (lf 105565196386356) (lf 93469629776035) (lf 93469629776035)) (lf 7121298999747529801888) (lf 140202699612319) (lf 3260685))) (node (node (node (lf 1630343) (lf 3424615) (lf 1630343) (lf 1630343)) (node (lf 7449485359) (lf 138552827412566) (lf 7449485359) (lf 7449485359)) (lf 1053962173398212802) (lf 15772237994)) (node (node (lf 47830836387863) (lf 16912449541) (lf 47830836387863) (lf 47830836387863)) (lf 35737953542185) (lf 1540282755513507910) (lf 991317)) (node (node (lf 14832378013) (lf 819217) (lf 14832378013) (lf 14832378013)) (lf 139100905971885) (lf 53332555817045) (lf 70927023611969)) (node (node (lf 30239724199971) (lf 116560447045686) (lf 30239724199971) (lf 30239724199971)) (lf 112713432342723) (lf 141302345474265) (lf 3195163))) (node (node (node (lf 1417373) (lf 3424633) (lf 1417373) (lf 1417373)) (node (lf 62126769446957) (lf 139653010145376) (lf 62126769446957) (lf 62126769446957)) (lf 6376005711) (lf 69826572574823)) (node (node (lf 48932092846103) (lf 12885426183) (lf 48932092846103) (lf 48932092846103)) (lf 136901614297241) (lf 66526963769431) (lf 1892535)) (node (node (lf 10671579287) (lf 102264782405656) (lf 10671579287) (lf 10671579287)) (lf 106115691405487) (lf 123709890928845) (lf 141304358904001)) (node (node (lf 89464347826477860678582308) (lf 123157785346106) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 56630687883331) (lf 16040927463) (lf 3424567))) (node (node (node (lf 927837191354318982) (lf 1187845) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 103916265447573) (lf 136355548954736) (lf 103916265447573) (lf 103916265447573)) (lf 8781650092566125297862) (lf 140203907735783)) (node (node (lf 7969714099905612644488) (lf 15704342535) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1414164371881811994) (lf 136904298930391) (lf 1056893)) (node (node (lf 106113677910169) (lf 102265856147496) (lf 106113677910169) (lf 106113677910169)) (lf 35738356228129) (lf 53332690001999) (lf 3195139)) (node (node (lf 32438613270563) (lf 131954281152576) (lf 32438613270563) (lf 32438613270563)) (lf 99135754527527676485877768) (lf 66528037642341) (lf 3424579)))) (node (node (node (node (lf 565253) (lf 3539287) (lf 565253) (lf 565253)) (node (lf 4094042157) (lf 128657088397396) (lf 4094042157) (lf 4094042157)) (lf 120410416455883) (lf 1117024664621465768)) (node (node (lf 117110136283283) (lf 14630821978) (lf 117110136283283) (lf 117110136283283)) (lf 855785096552431766) (lf 1744981) (lf 141303419314385)) (node (node (lf 981886983952629915) (lf 12885426193) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115557187741) (lf 12765570287955624935450) (lf 140203773386943)) (node (node (lf 99517145063587) (lf 119858847760436) (lf 99517145063587) (lf 99517145063587)) (lf 9445602264933327044768) (lf 9371954918371161129118) (lf 3211535))) (node (node (node (lf 79791760533807327459983364) (lf 3391851) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879702695) (lf 126458467762266) (lf 11879702695) (lf 11879702695)) (lf 6241787981) (lf 7584178253)) (node (node (lf 84022336846697872777953286) (lf 1187847) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 35737953443865) (lf 1540282755446259734) (lf 1024053)) (node (node (lf 1302559) (lf 15704662122) (lf 1302559) (lf 1302559)) (lf 9298023808193998979228) (lf 53332555767885) (lf 70926889525345)) (node (node (lf 88858040197222780681601030) (lf 12214632502) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 7822338331541218279556) (lf 9445746397716005126304) (lf 3309863))) (node (node (node (lf 253969) (lf 3539321) (lf 253969) (lf 253969)) (node (lf 132503030849709) (lf 16643981412) (lf 132503030849709) (lf 132503030849709)) (lf 7449731143) (lf 69826572574767)) (node (node (lf 84628054252200188107210760) (lf 14227767303) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 101716973658265) (lf 66526426882073) (lf 13872528070709319761976)) (node (node (lf 14966579351) (lf 117657945423896) (lf 14966579351) (lf 14966579351)) (lf 140200686117023) (lf 139103322218653) (lf 141304224686305)) (node (node (lf 97318121824421) (lf 131953878499386) (lf 97318121824421) (lf 97318121824421)) (lf 118210990497987) (lf 1071984270166769830) (lf 3178809))) (node (node (node (lf 401425) (lf 11274616837) (lf 401425) (lf 401425)) (node (lf 103366442524820) (lf 139654620758136) (lf 103366442524820) (lf 103366442524820)) (lf 53331750395977) (lf 140203907735727)) (node (node (lf 1269787) (lf 16643981319) (lf 1269787) (lf 1269787)) (lf 105016045559963) (lf 136904298930389) (lf 140754468700348)) (node (node (lf 123708011454621) (lf 117659019165736) (lf 123708011454621) (lf 123708011454621)) (lf 96718788228421268288241712) (lf 69825364451415) (lf 3416479)) (node (node (lf 10994736874783114616866) (lf 116561655005256) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 119311039013061) (lf 66527500738601) (lf 3424585))))))
set_option maxRecDepth 524288 in
private def p2176965 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19244a14b91975a2e42424c86710d221225dac68d0c612eb63688bad17671acc4a54bb18d66251a5d7c6bb12712eb65bd806900ce153c2ac859e975719442e64ba98e8a120c27385a6974f027c14142ed85da02941774ba582e624325d1c6c312291e0e41c87830fb20a325d0c6c312712e7e183891c973b18243584b9b8112021c35546af8112021c3ac86090d5d1e0641b878110da1c2a5ccc1730b512e5e2f0861b172b24445c9c1b50b9d2e1624185a696f72dec5c28b918d96251a5c7c73506922c943e14b8d90da1f5e42c87d6971721b45c4c859106d2e1635b892896f724a40348067170a24a43638b7a970f207441987da962f2c5c42b4b858b42168c2a48b838d7a252a5c0c19b04e92dfe360893896fb02e425c4b7b8d6e251a5bcc089010e19c43564b778d9a24625bac6530e152dce39b881096e3153c2944b6f861a1c0a5b6c05300a212942b34b6b8eb22d5a57cc34715f12da63a786fc96cf1d3c37d47f390e60e043c3c7870fe52d961e98b638cc217325b0c5790e152d7e33085ce96bb0b1436f4b5b81722d661a1828e96af1ad44a34b558d8224a23eac0df0f5b1f5443487ac96a71d3437d4b518a9e1bea5a7c1710f271e4c0324b4d81720a425a5c30f070119de04480870e9e19da3c8c791009d1dd604480870d611dce3ba8772908b0e84490466b80ca19ac3d28829108907e60fc81fd0a3a146c08181070836105c5564b49875611141e24b478ec22bbe37e8afd066b0cd45774aed95da157437d4aed8df61bf42af8aee877f11341df4acd889a0f1227bc085011224b449a84f70b8122de51685e3145d22864a18733129d0cce37d86fd06661e7a44dca3909e6289a449c893141218044c348938bce17a44bd479f8aaa1e7a441c33104fd204e253841290031ac412186a68a8307040f744a1909e200200fc34f16610076459880310f6007415088b7003e204c566401f8d8e22ec36488a90d96226c00f801b0996141c287850d112e224c45086c5168e0f4c2bc8883111e12dc2a0881715da128259ec789102a12da45bc01d11661b344438b3d11061afc15188b70eba223a59ec6e30542200c409887a803b22cc00e8acd91061b0c45248118af21f0e1a4870e803b200c43d8b3d0f86204400e8acc968f1b3436486c7110e22a445d834907a61cdc5a2c57916622d0657084b69677216440c481185c6132c40947c38dc6204440187c310f52b361718813959a20465a088968f870b8c566401d900621ec17188110a0e143c28688971126228400e87c290231bcc36486c70a0e143c28688a91176225c44988a107a61f0c2bc8811096d1dfe4348814803b204c3bf801d16752b3643b8017014a2b3413f8b43845a0a025a0c6c111492c4619b86fc88b30f4c2e6445788ae1162457c31b04f91e9e16c8269072d1df6032877d0f4d21fe24185ac906b20d443487fa8ffb15cc28e45418a6a150458788b68f87007c00d84a10a6a150437d88b6803b1ff43e1801f003a00642f088af03b20fe443f848316212cfe333870a8f931e1c3e44b3d8d96226a2eac6570ba91f1642c87c496771b344434b398cae173259bc3d30ba12cd632b85e30b9d2cce1e984b6966315e43874b2f8e162cb6573882a9657092c03b4b178f0220ba22cc4590e1522be00f80190bc22c5c1fc8483115d2ca610186388f6320cc3d84b278cc21752592c86d0f021f5c1464b238aae2c861de84a8963f1f5458ec8690fd52c6e3c088568f6b21843da4b1990ae21643f74b178c12185c45481b510fd2c560b0837088c31c3c230870c96270d2414647b790c61eda588c617115d2c3e19886fe961b12dc22f870a96171e24433870e96130c9c1834b07957a173a3e3c7830f8d2c162ac8b038ea21bea580c75d06421bf257fc3bb09512bf62b086fa8fa32b9c3e84afb8e5e2be62ba870e95ef0c9c37e4ae586622b7e16c827c9007200c05c888715ca2b7a57ac75d0df92bce2a2852c95e30b9c13481f095df0ccc02e480391362b944014aed90ca204a575c72d0cae1b7c3868ae990a62b9e434886695cb1ad445248038d9622ca380c5590e011e163c2880295c7156437d4ae19032216443647f990a21fe256fc6cd11652b76330870c95b7156456cc75f0df52b5e29a851a8cef19dc3574ad586620e82569c75315a30cc437e47cb8f76210c3e54acf90d220d2566c4ad095e09fc09e8acb889a0172564c32d00b92b1e22386fa958b084431c4ac38cde18e2560c1d7106a21a43e04abf817a02ec0dd4abd909e20e255dc30702c214b255cc1190a592ade05c828e956b06d41464811902a1e24408479f8aa601723c9c79f0ef3013c3bc8792956719442e74ab18c76293a3b9c77300012abe2168636955b0004027877310c21e42555c28d1553214c553c8690fa92a961948702954710ac550c5950a512a7e18d8306953b0d3c38641bb837606f43bbc00100ca1ddc431879e95371e7c0324a99875618c254bc09f095d2a560cf8280952702942574a918d6a27c2547c2af0d6a26fa546c2bb13652a2e4d98a89858225d2543ca871456139c5004a8789ae136c50242a985520abc4cb4a85950a297c53485e314ed2a165428a590bd62972542c5e50bee299a271ca2d09ae292a268ca8509a2285426b8a1889a3138c2688a2a950b288c51a84cd14a52a0e35a86b71435) (q (ReplayFast.packedGroup 6 0x2fe6215863697ef10ac3184bf58d5211a43584bf38c9e1aa2341c42b0d0618c25f8c42b08ed2fbe1538ab697db010407e47d390b21f4a41fc865107d04ae095839a97d708041284be982b60c1a5f3c20906091e763ce8064847308ec11c828c8f33013c414879897cb15fc25b4be381720a9c1488b8709792f861d6863097bf083c1824bdd8c362f6e28786f297b3010407a4bd788f20f242084bd5832a0c125e9c0410a1e03ea5e8c0b912b92f3e5708b7c979b08941824bcb8cc21c2a5e4c31b07352f1e0a7812b03092f1631d8a1e978709a43544bbf90da195c2f188368f1701943ce878a906f216441b85ce976f0d3c17b4b1d953a1c3433bc34713650db605c867717590dae1b6807106d52056156817316fa0e0458e8814975f16143874bad8172137425d4ba586ee1c325d1c86d0e192e862b1856100b9157e2ae855f00b92e7e02c805b06752e760b0836e97370aac5cbc34305191e0e0da87830b992cae01a8b2a972b008c01384ae970b08ac19d4b7f84821ab25bbc6c50d86286a5b6c90100ed2c5e36386d114691e76430879c88630eac21848c39786251a433c051162e153c5bf892887e31d741f8891480d318540344857842218da427cb3b096d1ebe42c87ae86ef0ddc43747ff90b21ffa40cc66117251f763fa87dc9023193c319405192722d5449c805116ad1dd655e881a80d3022404188c300d2104420983b907d5014642b8b170ab224d449885751022014429a8819128620c4364893d109e248439b870b10da216441b877516ee178430b8b94909f204458b83f117422452418c089010e2eda40cc939103224841f88ba290331ccc49885750dfa0c34366891906921f0c436886710b221a441b882b0fd6206437986cb0d9224b449e8b790cae2e5c492481985420e041bf817304b22434175891090232044365892c9027178c59c8b8b0e1d20465b68b170ab224d4498874d129e15d43ae89210eb2250c37c872300a2022404280830a6a20c4408886d10d6219c42c886510d2206441187eb0a3a03fc4278b79124a2e141e484bf096e02bc26c890d01f603dc3768812970b1c8c04480850106102c20884a70c36244412c83850dda03f45d24b7989aa2e12408c81116ed20c62ba883096db2c5c2ac893512621d344a785750eba24843ac89430df21c8c02885350d9624b45b68b79124a135424185a7106320b441888651066208c438851d166203fc4274b7985420224042808308161044253861b01fa244415f890c96db24e41e486c9127a178c32b878116712c5e5d7894a95ab24e43b28bac917f193c31848a189da1b7a427c341068e2e7a426c86f0d2e1eae427884c8b6f17b426a84f787a6120c1f9414d8dc21bf203cc6c90d19019e5d48b91096d01465bd80670b4a16dc02884f700f2251a029c3470e1901460a6894700a6014403384ff0ada143448689290b6e132c49886c5122a0fc449087ab10af1b1c4a747ab8afe1bc45bb47a18cae0f4c3c4cb410e151bc605c82ad16fa0d2433bcb87051d0fc6043808505ba2b520a6c07900cd048e3d0806480f31acc35b894b0ab224a2033c4cb12620214041805100a624d42b3856b16da019c37880f509ea141428382a1125a24944a3857300f2253c33b81230dbe1ae43a4891505b62482091c85310d2205425b83d30d9e24f203cc507128e13d449685730a0a249406984cb0a6a048c39780791286180c4228ba880f31cbc29a84cb0ae60fc4598814d0e1608ec32788bf00f22e6c2f086df10aa214c43288691046205428d851d096e116c04680650f461e2442187610f5624843e180be87e321b4433885910d2206442b882b096e1b7c1f885a68f131cbc2658089010e1dd42f087890dbd1bc649a84cb0112021c29a890d1786251c28184f3124a24b42b986c711421d645ce875909960224043893d07a612dc40e883310e21ab43ac894f0112021c042864f0e161c4c39b83410d622484378839e914315cc4a188a10906169c417885910322df45bb483987a6115e25b881b06ef213c41c85cc81d71d8435640678996019c4618535015e03ac4a7857502462434262892d019e1b3425c8947102a20744348833105621c458b41238aea132c45f80790a6a034c27a85050a0e24b449289470e5e12e440b8815103a21944348833104620ac42988710a3a2ea42d485a716621c2c4a181230282115c327823b173601942f087a30dbe210c1bb87bd02e92c5e04380850e5e2cc42d486b9068205cc48a892106620b241cb491d965a16a2075c535177e247426280ea90ef05cc3a485a9108b2c5c36f46778bc217c4301893d0cee250a075c6d3125a15cc05784cb117e021c042807900ce230c43b8919019e141428380eb097224944a38817102a2074432886910661f84411882b0fb62ea44a1874f16f224fc0fc8bc505ea0a3c18682af10892f16043808506820d0c1cf8920977f019c4618bc50d8e1b4c368894701a2024c5848bbe978b02bc265806711860d041ad836512422464262892d019e15cc28384b9128e207415788330fb60a3a5e1c6b512712f064198830977f1ae448a4bbd82e62df45ddc5a917231dfc4154b7b96f6252c5d886c717752dee5c88b7b00d2019c2a785590b352eee5c88b7b00d2019c2d085450b452ee632b870a8f13214c3c488670e162ede32786ac975b) (ReplayFast.packedGroup 6 0x6bc2e74ca58756328e22283c0994332042584c77868e31da64fc78f0f29327664783f2879b0f3425b4c9b89e212a264cc54f0e05325e27a84ac992b153c2564c938c92292a59fc4450a610f46324898486ef199c1e88377167d32463248964983f020460f4c8f8efe1fea646c6c90d9a2702645c649140d32263248a5898671ecc415430f861e30ca643c3470e1d1196232849a8f2f1e5c29447bd8a7a1ef2642c63b14e10ae61a3830f05711ef6081851c8f2f056c298417582ea1e5c3de443f8b5a10fc2d44c83882a18c2640c12d012202a2616c02f005230b446d4c7f807a0fda23dc47b079e0fda63ec34718f131ee221849698f30c5463bc1730701245648a8009001a002c419484f90da0f4c4274c75826e03f2639c00b103931c6005886098df099c1cf4c6d8cc229a2635c47b0b59006e00d801910060372634c6cd11a1319e04684b8961b160c5864c658b062d0459f4c639352195c4d24c618af212e262fca4d18bb19845274c5b836a3166592870c98af06541094c5593fa0d0c4e547e396361f8a3e5c65713e507fe08587cb03fd314e52e865314b531464fa865313ed313e1038632989b00340048034989700ec1fc4c4988da10c2623c2f70f4b1e944394c45949a195c5284c43927623cc3c946078c0e281a620c1b3035e1dda23fc53908fe169a61fc25906fd30f65d086fa98772f042d34c39987228642678a049873133426a89fe986f2b843854c358f0e21ca619c259056e0dfa618c2e90de530be1a7828e955b041c5564c2d89060fda615c08100fa16b2614ca4b145a15cc51e493192620034004800b0fed22c612c88b0984f18ec53c47b78f6e0422612c1750ef61ef2583c1b5160d1ede3db8a9a8577309416082bb12e530964bc82bd132d308e6118c25147615fc5154c258aea15e45144c2394ae28e42b98a489843119c2388410983f120423e879287ff0ffc20186aa983b208432188509837029c197827e983302e425e4c17982e25d41628954982f0ad41598950982b129c1d585309827270c32189be982305540c24c0f849209340cb4c0d842218ca605c46d0c6130262ff8876980f05cc2d54c0588e20faa484c67712112ffe1a3834f136519de38789050ced2ce648289c516ea270a576c15b02352bae53a864314c524264e687c3136123b64768a6f0c862972482c34f0e1d240623a868d11fb01c42d0459d804a008c14045998b3a01cc2cc48f980de01ac2d048e191c223e427384ed12c523e650284eb12b52386529896d09d2283a46cc8e111b123d62fd860514bd011e041804691e323c44ba82ad12a123c615f82ab12a923b631e864914b523a652584eb12c923864708a2b09be258a472c4af027612a2470c4d709d6257a46ec7f70a76218a467c00f119d23665298a3509b225b246ac9a1133a135c4d548d380b2046a467c09f11970a0413f822d0349231e21684250a460f0425448c186860aac1bf48b9885a0eba458c343055606d41468b1f06fd22b626c8b7c91571d8c57645eb8bd62baa44fc72916c122562f18b38802b22c400a4881913a232a43cc899118d21d644888c090d3222443a4865917221a2431c8a310c9218645a886290b322f44304851915a2162421c89510a120ce4428842905321f44194823915620a2410c8a7104520764408820900f223440e47f7913e201a3f4c8790fed00c60108030802f005c3f44077847a2ffa023c021008d010e0108042808b0084022403f80f600fa01ec07b007900fe014803e807b00a401e400d801a01da005c00b00ed00260048076802b23f400a48cb91ca0052463c8e10029230646c801490eb234c00a4869920a0052432c8ed0029218e480801490c3242400a485991f20052428c8dd0029210e46780149067231c00a482991ea0052411c8f1002920864658014903b235400a480791d200523fbc8c1002901b6036801480d701ac00a4037806e005201ac035002900c601880148fd321d400a406f80de0052019c0330029013e3f4804e80cb20a4032479790861e5a3bdc8430ef5000642880008f1f21443c747f590c6201a3d4c8610f510e9e42c83a68fcf219441147e190ca1f823d9c86910411e963fa87e68f471fd43d9479b906620721d3c7f7074d01963d280648f2f1e8c032404f8f36013a3cac795009d1dee3cb804e80031dec0004abf80562afa0ddc02d0375300e3b0833280d3140c0344bdd85d62f725e9c2eb17a5096e03f825a82eb01f40ba40bf805602fa0dfc02d037d0f6e01783da807f006401f403d803200f2242c0810909300616e88ae97ff021c5ff43bf804e0efa566c02715990fae01b83ea87cf00dc1f343e9806e0fa21e1c0270785011e0188046893b022424e44978112125a24dc0890935126604484988153008c05440ab804602aa056c023015909b6043826c84d7021c1354271810e09c20c1c085030506260428188808700c4021418b810a062a022c031008906160428184819700cc06540cf8066033a066c0330199074601a81d081a300cc068426f810e09ba0d4c0250351061e0428186839f00d40e741d3806a074a0e6c03503990f1601383c48783009c1e043c7804e0f1a0d2c0250349069e01281a6978f02145e34431888a10c25a4c02716912ffe111826e97fb143c4ae42b982e60ae41c04bfb808203ea5d1c6531745))) (q (q (ReplayFast.packedGroup 6 0xc126aec72d0e15328e54c8ca29ab726c44f2881913b90efe09d83bf002202aa6acc27d064b0c8c192805c908f1df44234d57860e0c2c09e822700b9355656785cc9aa70b8417180429aa31b144c94d4f89ba20e23dbc6fb0abe052e19486fc8253148428d814b02521eda6a6c49509fa16e26a5c9c30c7a271211bc919001600240068868828f1c342308147046e2a6a6a4cd4713f61cc45404d478e4a1cf44fe4cf7813e029c08e490d99ee14b2414c90d0016003400488289a8b0a8c1464d43890214fc44e4d4182e2150c2d44d3f956a28ba565c2570f25000e0018aca987b000c61e4ac980062b22670c00319c1331e0018cc695df000c5774c4d80063132036c00300d923e600188f880d7000c0354033800600ca037c00300dd00d60018034806f000c01b4ba180062e822afc0030abd2d1e0018b468667000c199433580060cd2601c00318051e7e001879e80bb000c02e4d3d8afe1c2a69dc505015134d628280f69a5311142174d13845609ba686cd1310c1340e097811a99df2b443ae8cef10c133d6112821299df1ad44104b958d82208245ec131023922ae3b08ad0914f09fc14182e10349228e00188aa913b15e42d3459d891e113a168c2d1053d036e05c80da8047185c37940218afe2dd2003c3d3000b15cc25b40038006001c00288a71a06000c00380050b3a229c01082cf004522660d581ee912315fc25c459d914e001400180070b3a340a446c57f0e1d22262b984b8910b14a443ec4750c61051e0a281470e1d009e0bd85ba804b0b2c1404021914e001c00280030042008e35a88608043009c0108885004600943758280854f0c9c1414027972a33bc44c4021854e2244444888d114634a445e87370692009c43e889d10e61e1c010489d911234d444e82a7112234a445e888d16e6228a43ecd35113a22344518d29117a0a9c4488d3b1111009e0038005000634340138cf510f934ee3eb886d16e534be12c805589061a5a010c889111a009c43e82a711220a8c02a802300420a3c05780f702ca061c0a9814f1a5d34e63a686fc9a5f0a9c44888890546001c002800307022d2c1868d2e9a6f13d42574d35804e21f4003800500061b1469a8878993f327c01e4d3589ea2e52697c307100d34ae12783709a33083c1b3830a9a031d6c6564cff842a0c2258ccb190701160e2c183cf096d22364468d0096970a8c1a18b4a916b194c386488d804e21f400380050006127c4468d1882a305440684027800e001400180271a1915de2bb8c6a804f000c00280071a32001c00280031a6a0a9c44888b5114622240038005000613643628879004e1fdc2b986f10d8e22f245ac003000a001c6978d18854f001c0028003054e34ac45a8cff1602219267fc0050006001c01282a71a5622d46008cfe81bb03743d682909a6706d41e98be29a631d9c30a86f29a570a9c01180250d72221418d82829a4b198c3ce40b586a602d41474027804e008c691c54f096134862ba870f16f714741a080ff060d0a9e00380050006348443282a71a4922360018007000a21e42808b7a854f000c00280071a42219469588bd1112348c4198d31114634cc153888d1a6b2204362887909e62e52699c003000a001c69088651a4620cc43e8d3319eb141c680488d911a0d3c2bc8cf49a67008c010800305d21b2c07e80f902ee0342698c0050006001c69188331a5f1b140038005000621e427f8b7a9a43001c002800319fe001c00280031a421acc4304d2d8fba0a42692cd2510c133d626c8cf49a4b001400180071a4934ae6948885000e001400186c710c2001c00280031a461acc4324d29800e001400186c71a19349e1e98bac9a43008c0128d209a4b344c691c023004a0cc41414d2185ba0a0268fc7630df934762b98b789a372dbc1bf465d8b06197268cc6bf10c9345e2b98cea9a2b1d8c37f4d138d7220ca688c6b710c1343e10786329a1b1ae44304d0b84b2075a65eccbd01b9230612c88c097570f4c5d54d0989a61bc2683c0fd01f205440c34d058c760052681c6c310651196207846508253406362889899ff1afc4194cfd8c92005267dc1650b5133e63ae86fa99ef11b42984cf581720a3c3ed879b16f933ce5a887f699e305540c34cef8d82229a676c7370af22422675c74b16f133a61718ce7814a09fa672c4bb106b1dd42e843f787a617d401d85d106f320d41fb40df836a02e41e985f500762eb440d881f0f8e1e8c3ee81db01be0de41494ce38c2a104a670c33706720172565c6fd0df60cdc19c8aca99bf1b145134c3d865230f266ec4950821336e1d483ea99b312542e14cd78d86298a66ac6bf15010cfe183830b044e0cfa669c307044e0c2a18ac315116133460a785ba999f32e42a28c810a5a231c2984ccd82aa060a665c935001600244314ac998362b22664c3bd1935331e005800d0065331627684dd1469330e2bf8a2c9983124c2e1478984ce1ab2380c75f0e01197632e83cf0f1132fe2fb898487a30f444c54cbd8f46207a65dc3fb07520f0265cc545095932de31d8a30996b2e2422c4cb383360762658c08100fe1a5a656c5490df502160428cac96f7008c01388990ab212ca042c08501122dec2e14caf8ab212b2656c0850112170215ec2bd056e27e263ec2bf18f92136426870c995714d45b74ca9857e329e0b98384835f) (ReplayFast.packedGroup 6 0x1c0a6e9c69f0b79374618481590239373e29d8d20863f0c7c18e805c9b9b1c0c6e5c32b1b930ca402e4dc7882e1e4a6e2c649146d370e13e82ed0505370631d8a329067190c51847b78ebe1eda3ffc50509520ef425686890ffe0ee441989a30146048408d8aed0df601cc03885290862081c31986b513561d643a680789b7f21ac3f08bb69b7b047402e8159065208141824dbb8d761afc4d14d538ce619d400447ff81361ffa2f9cd53130a17cc52c4d538bca17fc4c3405180a2354a6abc0511aad35660288d588f6f01443db400380a2000a61ec051187933860288ce095df0144577400b80a2002a004c05100110036028800c974301445d0455f80a2157a5a3c051168d0cce028833291470144451433580a20cd2601c05118051e7e028879e80870144021404580a2011202ec05100b922f6184830502b222f26dcc0510aa2153402e4db78586137c36f4ac9814a2b226d0c0511b4131c6028800d18e12db602885950b2e2db26daca7b069227da6d9c9bd036a29326d8c349051d2e9632b85ed174912662de85c108961262192c05106492b260288ce705022b24116813d067931ce028800d18e536be6d787390e7629426d7ca530e7e29da5f4c16117d136b602885570ab601726d5c6c1144936a63888da79716173a300c6570c022cd26d2c73506921c42109c6370c6209241094da380a2154c6d0cce10df935266a48a7c9b3f273439889e09b3b01443ae83329b3720ec3cd84d50af22cca6ccc1b50bea1742011c2e70ece008a3bac775097935e60ab8d789b2f05840ac852c9b2b04441844d93841218ca6c1cd831351364630c8c609b07360c4d14d8f965a2cc26c6c63b1345079e02881e70085362e1758bec98f7118c63d4295869e0a526c4c3c908ad351633a8d449b0f10ec2424d85838a07ba6c1c64913591ece33080868cd72b9c3d9870f0e16146c11d845d0cd5360626685730b4d35fe32489f09afb0a8c15b89749af7277c32489d89af3024c08d4d77855a0d0c6254d738bce178c5064d458c9226a2663c0510012331a67ac4630886126a676cb490a6614a4098844d0add32d60b28bd28313061c0c48133008203e264ec2470c650ed626685e307a60ed42418c9d166531f6028800b001a00244324c7987d631de207841108920f12635c04103e5318602081f0929701444a54c099656298206fc4dd01bd24d61ba8cec90ef0b046044695855a35ca275c4eb10ed1a2e39989348d130144096805c8ad31a2403a868a8acb159402c85688d271a4c34a481589b2205206fc2ab01bd30262758c08988300b462043f789ba0fda62bc73718f9313639b8c7698971d0c63c417580fa05d2621c8a9188521de16188768aef13542bb42b98e6e0ae223dc4d508f5302e23a8c0a975717b45d54c2789de32ba5c1c6c719ad2dae1228c5696af064c67a4b5580a2002c004800d10452d3e324898a90eb01440058009001a21d2595cc2714e5253e0288b2a9297002c626494786421bfa4a1c349036a351249fc16b169d24f6596889c927315d429d85a6926b15e45ba492d89aa2cca490c579097a2b8459849198d8a2452488c0a510cf0b7c140484786923512028c051127120de3b38c309063135c444478b8326069201ec78b00791ffe28284ac8f8b0294141478d85be14140528bec80a31aec35a894b00a2251a11ac381070e08d412d405180a2253c4338b528cdb1d4c58743f1908e19b2028cb5700a2248435d86c307e2252a300cb8b0e211726300803b057e05cc12c84830b5a20bc3e287ff03ba1724625457d8afa31aa01fc78d007d1abe2ba870a80a3014435a86cd128d02262668c6080d306440d24051923201a448880511706021e15585e9036a173c41e87dd1625014604386b5128e0224028893c8113195c4a18759106101460438051126a1cdc48c806912220aac04486b5128e21cc3c3864f10ce0d24357869512850226044893d1232014449a8b730daa24b2044c0870cae250c5b58830810f246403489110692014449a873706ea1c1c0448087129619243218943127e20dc35586ad0dc21dba41bc64f0cde1c3449e886d0bd206d441b40698112021c65a894300d2193c35a89470c2e1aaa492c7370aea1f0a034cb5712320d2402889350e6e01a438640838eb21bea034ccb5128621b430b86cb0d9224f404185e7124a01a45aa40838d9224f4365892d17120224043808308b217342e78925079206ac6bb4cb592320d2402889350e6e02240438083196a1ad44a386cb0d9224b449e85790bc61c444368b8908b2225459a8925079206ac30d8d7788221bac0f84cb58cae2e0e49e86c916ad2b560b98b0b105616b2042c57909b22adc5c38c1880a302145c1894700a22b544a54bb3996a21b25d8c6bf12292e0e0288bb2925315fc5994085970624a4028894b010a13fc5d84acb84aa2b2a59ecc830a351fee1e98b3d0ff5161605b858509712c363bf8ae716192e0e0288b829187194c029405180a21d6c4614d75885a14a2028c0510df535ce1a48ab680a315240284d71864e1c0a6b7c3310e0535b63a886fe8d2b1a5468d4d6b813614426b4c80d090909d618682749acf1b0c48a491d82e624726b2c1190a61358e07e80fb011e03426b0c3410e1d2f8605284ac8f7f104466d8412837f2f841f5406580ca1efc0df4d5f864e)) (q (ReplayFast.packedGroup 6 0x3a6e12c89f09d3330d462b4e978d6a1ae44d14e9594fe1ae44d74e93993a01c42978013001e387c08d8e7300b23a3e71983c09c73082c0cb452f8a5e032c00983c516920f0c02d8e8f1c713a463938e4e96572bac74388ed16553a3e0b0800b0416253c42b8dab1ae2065c0d486191b1b2ddc6c64e8d9ae236aa745c6b71d1329dc6428a5e9c7338e46d54e87930a296452d89bf15ba2e2c40c4e85943e26dc4f48a1b144228744be8653010d3a0e387870d1cae195c72c4e798d8a274264ec24f193938de73c8e368a5f004c1e28b4900b214ba71eca811c7a298a740ca811c7b192453d4dab9c7a36ac530452f8a5e39f60b081590a5514be007811b0a61032e065852f1cfa100c039800f121a39cc2564e7f96ca029c0d0805c9ce704b408d4a87950e283c51a84d514a538d673986bf1c6939f603980cb0026003c1e0805902362432738c9a10e5226ba735ca8114e6377c5354e33880612b26d9ca6f14ba190c53c4d49832e1b4c0e84d47930e276c4f9830f134902b607c80fb026602b2653c6c51355317e6d9898296cb379c164827c8a5f032c039800f00260f1402c811b06d9118e2ca852e86db2d242984355950639ea065ce6b121a0bfc3818e3300260d042f080cb0c2a185c30483c100b611142248857154214a42b8858f0b120d540d48ce90d9a2bac2318a11146e263c4e4896f14d60f4c158836c88c7118c46acb890d760bb21aac5290b1e11d42b88857121a0bfc3818355180231b2231c86d0e1e1c4c3948c5e86ab182430b861500ea0d042f0826b0d5a1c8c376827d15d61c3c4368b891b76284451b8a7316ca29aa176ca5b145a29645b28a068197243417f8703019611b442b82db9cf60aee3598e7084e30b6c67340cb9c6639ac48682ff0e060bb4088830300261784294841f08d610ac237846307820174201860b0c32032c2dc876b04e2068473d8dbb1ce1032e02e870301961c0c1a084ad06aa1dbc356825304520aec6a38d4885772bac73d8ca70576235436184e2857739ec15d885315ce36ec5398add14d5329e0528d5911b20a8465386de9cf729c452f864314f9329e429885f15ce1e1c6538add1cb21c3a653c9f5149e329c4b440cb80e6003c26484ad0db2032c0528c6d9b76397a3aacc6d14e10d9652d866114b10bb6486811100e6004c2ca8aa1083e118c1e08403080a186436882ed0eaa16e2176c36500ba0d6c0c384ad05da358c64081a11ab139ae71980131cd618541e142bb85761b7a73cc6b30d7a288a73bc6b7144d39d653f86b3150139ae7198013078a2d241e1805b0892182c30c8e6a9cd3173c7344e7394fa1ae44d64aeb95d62a02735c5310a520bfc2c785890b2a11d47354e718d6a2982737ca7f1cdb1ad45314e6b80ea1c0c735835586aa1b6a735c26b0ede1ab2734ca690d6e2872733c1b51bbd39964768e549bb70b846ed4e559422395453c4e63945a29645d58a069cc30b8413e4e5f94c2397636189ac9cb72a0451b857914a939167228a2c9cb329342bc8a2e9caf29ec519857914a139565408a3714e629545358d9b1755394e33084569ca3299c1e98a0c8e7f1cfc53d872914a11cfe393873f14ad393e53d872b13ed38ce48682ff1c6610ac7214e4d946a15e45294e33921a0bfc3818e329c97138c52f45d98bb2065a724c5891c8f38c4190c7030df60c843b84e458af2292a721c7031c61390613e828305be02aa71fca1b143e18ec5104cb7945a32dc5194e3d8d761af450d4e3b9c7638f44ae84d9143138f626684d312c538ee5158a1509ca257a71cc52f05fe1c0a71bca7d0d6e289271ac6b3135538ce42b8e309b5f36bc53c8a7d0e8a2952718c8ed181136364d48d8d134d38be52f8e2d94ee38ae3248a7c9c53044409c83089c4f1acc63e4cfd99fa2082712c05d084a18c26cac3251b29388e0ab809301a1388635f89ae9bff002c6ff4cc18ed6330270fc90d086214c2651cca30c61351e6a389f90e5629fa221c3b7081a110c1d74d85833e361270ec2070c6d386e2268de69c3315cc26b84b69c2f13d45f04e1589ea34dc05284ad089a2e846708e1383460a1264fc17102e6327a708c63b138934de0528d369c1f271432489c8955b040c5564c3f8e8e0b0461f4e0d98262722705c74f1bc5375e6eb8a309c131b0c41040e78962039c2544e07996e28b26e2ca331b8a28b2682c8211a0a214218cc319070138060b98a569bfb37f47004e058c922a02701cbc10b591ce639c8a7a9bf737ec53d45b38b6a16cc3564e0182c211d41278dff8012003442c4dfd88ea0584127800a9bf729d46fcc63b14c537de4fe874714f537d667087049be7190c52c4881801a002400588809be327ac3a48a2a9bdf1924535426f83e207bc114826e9bdb190c5054dc19b8228b2136c22904d937ae2808dad09592cbe59785aa9a4b1994692427180ea01746f48271045d37a6350822e9bcf0cbc196805c85af14b42948111084a017216ac2d705aa010a5f3c32917cd35b62ac8d6c856b0ad44ac82af12a90ad616182b51365379651a896d148a29dc4fc89e1138e294c1a185730e962052666c5c3199a16e26f1c6fd0df637862b08ce0842f089c10b4ca98e9632a26d3cda70e15377e330878116bd37763ae8aee995309646544ddb833e09f26ecc6c31459375e3218a2c841b08340054dd59742) (ReplayFast.packedGroup 6 0x29ec3a589fc9d6b289c759c6c5135d3a8e53b873314a53a86398872d13ed3a2e2a5805c8e831d047504e3387a62e926cbc13b027a0a0a653cca71445302e5d88c7c86671d4c19948d3944228643a589e8871b0b3414040eb819603ac1c681610a463a8c4698a9916ff11d400648d381d6032c1c685231d4605844698db917f2153c2a28b7f089a0f0475d8c0b0b420dbc47c84750c6a2d5c7458c6c9817153c0b0859519f9234e5668c0b00190e3607580cb1d660e34253854f1b720ee475a8ebd1cfa365c039807102ba05644698c4f1c653afe6bd89e29d7b1b3438e4bf9840e2fe40054ebb8c2a1c7275cc15d02b238ca75ac0cb167e0e32749c00b19f938ce04a806a99fb31f40048cfc871b2d241c68acc96ff1b4407580cb16fe05842918ea30db20dca5bfc0eb0196113465d8b7f08061b64264815d1b2f32741b94b7f889a0f1c6528551094638ca127c24f16fd03ae6cb80cb01d6153c253844d1d2631b475a82dd1d6f379c13f4eb58d9a0daa759c44d194a0e341e04eaf9d5e295439b89fa9d5f1cac39489ee9d27032c0758e7d8a9e1c72649cc9314a90e36008838c8f131d9c3c44e33899235e42994d9781d6032c59fc54f0ed71b1c38ec2bb14be1aec53e438d871a14ca1fbc07302b210c429940eb81962d246998acd00220e346d585490a66058438e80eb0d96168403a86cd06e503ae38e81610f3e0fdc006836f08ea38fc13380ea87ef05842a48075049e09042d08e3f01d61b641b5438d8262056408d42d3864a0a0a065c38d167e0fdc6cb838d0ed63abc74982d3019638cc1dc88210d762192719cca50a620c0c31b476b9b2e0e3416980cb1aea2ae4296806d104201bc17f87030d7631f21fbc38d05a6032c5a48e7d1aca14a43b586310e3e11d400683c300de0fdc469c6150c1e1a323b5c24f153201b21c6c2d311a6365c757876b0e061bec758838d0e360dba3b5ceaf05a6234c6cb8eb10ed6002448684751ce638cc651476b9d5e032c16988d31b2e3acc1b98eb5077201bc366876a9d6b3294298811b00ae084a759ceaf01960b4c6cb8aa3001a002463e86bb10413ac6294852d194a39cc7194eaf993a0b4a756ce971d57297c752c6c31355234e5a48e7d1d4622145a488d30a613a8e1278630967f1c0c17f832906562cfc02e4e9997162b72749c00908da3592748cab90ec31d842944e8b9bce2e9a727ca73139229ac40c898e9ab7276c6ad89769a7f1afc63e4d1180121daa392c725150229f43968a78983b276c32b89de982b26e469f897e95431af443c487b85ee27823a0ce4f1d221d044fe476f94fe29c45078a3514d22b741e98b8b16c5006e00d887a8b6727ac4f389f3175627da1fbcd1110f10d6e4fa8add13e50b4e06582d31b2e16cc70f811905fe044438187610a520fdc1ab835b0ede0b6c60e88d58b4223e423a846707720eec02e86c90dc21e24732476f8b1e30521fbc2d30b66032c70f81190ec214a42b882ff0e0604441818d9706823a6455083711a5601d4120806d07720eec02e822f0ede0b6c36486e107ee18840d18c6c87ef178430b86ad034e11e46748aeb1d16235451b89c9142229ac4c7896f036a0fda46ac8d50e5621b47494e9f8cc21c4a745c70f10da1f5c46a89fb146e272434a896e8edf161c36a8a8d0d961dbc356861c95430d9c5508c14983b162460ac00d18391dae15d8c708ec310c41d5806e8b670b4c6cb85b30e06387c37d8e73071a32542018ca50a521c6c2da836f06d601d475145b39c623a7c3b082d31b2e3a943b58e9906e6093c1208e8b0d5a16cc2008449078212b47398c149d5329cc4e489ad146e29ac4b7866117de2e343894ea59d3e1d846cb8e9906e601d41278241151a1ab43b382da9d3f1d841b58e998d9a0b6a749c71313ea19844f94e8f8d7627644f88a63130a292c4b28e99190d37ce6f98a649d1701d4218852899f329cc3308a6a8ec3032c70f81590ec2165438f871b0b162a3475282410d5a38c2604c2df04fd2a362008449092d1d861698e1f02b239cc294844507563a3a270c00900290e262708a2a86db33f44324355836a2aca169c2d3169214c417f87031b550aa615489c7054627e2154c2a915190b4e5a48e7d1a66032c74582d306aa0dbc1b688d30a5211d41c48cf91c7d1c163978a508a5729ec52b874514fd118e4ee89d90c76277a1c4c76101d60e243824355969239f455088d31d3e14aa169cb491cfa118c1b9836f06da3a4c739835505a6185430d8c09119636ea231cb491542234c2318ea5801a002460ecc1d18f9234e006800911a60f12745cdab1d160ccc1c687029d172d242948dab1d3e0dac3668e8a9a07340c3814e8b80e22d246d585291d3e0dac120824f00ea34cc7528e3f9d1638fa753c6c10d6e297a752c6ad0ebe3a8e36c85a09d3f1c6c37d4db38e4e36ca392c72514fe1c9c53b4e73812239ca39fc73f150229e43998a549d270f0c1e3801111a534ce2008449078d14be35a8e868197032c6cb800b193a34cc065852f1b2e002c70f82ff0e0604441208247049e3a4c74f8c6c9d432a0453c873513f53a7e36480130dc23a746ed8621077a01740d0822e9d3b1854356844907813a4e6998e1f05fe1c0c16d4d338196365c749800a8e73299c4c58a0d138a25ac6998a328e4b1c9439c44c18d7e26aa1f3c4c107cd)))) (q (q (q (ReplayFast.packedGroup 6 0x275c2bc89d28f971f2c4fb4ed9859609f276ac42b0c623a6e48085289cf310ac2c48528804f16340134e698a5a14c42ca84309c7f28bc5be89668443088434b4aa9821a017217cc3431551043e004810f05f20172095c12f025533fe55e8d9899a30f4c6cc4c1593a626e44f5834318292bb64da8b331381232e50e8a15143224b44ff47ff985624ca35cce7913291a0e4fb83431389086634189b6841b3a6c4c240258e3a29bc012820d00e61e5c2188425194a1c0c19a840308021bec10c87710b1a334429642198e3a29bc1068797169232942018c9500e610c4212870319c2165c2968c810ffe1ae43618a5e841b1c745378219041a232c38186fb1d6216d465c8edf084a2bb259cced51cd9232e10c871d14de0f145a4805900b614c4772811a841b086438e8a6f004a083430e88cb0e060ef4576cce11d59023e0478032919729bc5a48aed0a511a0e1a189e8841b086438e8a6f0d06083475883f78daa1b3c2d042198e3a29bc0128cff043238fc76c85b50df50b4617788ca84331c745378cff0ae2009406585e11672187430f84031db20f145a4805900b614c408d8d79001e08646df83f70df61c8c3b886db1bf60b44075870b035621b45c48e6887ef15a407f85710b1e1b641fb86fb0e061c8c3b8830d072609446fd81ab01d63844385886d10d62e243f085cf176e276a5e2cbc5143536fe38b86fa96731c745378cff0ae2009436787031c3e1bec18680ff0e461b5c6fd8e1108c636fc59c4e11937e38444e14e0f9c1e26fa124c631049218da775c9d9153a26fa774cee70cae271448289de9dcf276c48289c09dbb080c76e806c9a8b26b46a289a295db2b341e28b4900b2016c2988aed1dcb003c1094ee18d0e2ca276ec1c1032d354e0ce819699fb34d407c82e5030d33c6294842b095a3ac46788b9f80e21a3217cc687040618ca14dcc4f00b908363418acd078a2d2402d86370f2e083410941cd834609f20d3c29b1c3e3b5c256409388de10c2012c0cb039a1c745378b671dba33f430c8059088a0f0c65385311dbe1e5c3818b470ae203fc57680930df60c345cf8d53004a1c8c31a81f51cde069c5ff86770f4a0be276ec1cd1dba100c38e8a6f0df6300c38186991dc20ef464a8ce102720cec11386329dc727341a489b09dc32d243184b2b841a18ca08ac10d022a2cac02e4b6193fa27ac5b089ee9dbf14a476b85309dbb3294311866f0c6133c62968eb10d120244595cc4f00d5233e51b8a6b16662842202ca31149e2fc459841cd8e3a29bc56c81cc849f0d3c4db41cd8e3a29bc67f88cf08063b641e2805b169214c402c8aed001e08643058b2b0c32101406581cd039e1b6c0ad858f07ee1bec34c824e839b29bc76c8b490a620f1402c8aed0122003c0ad8d790ae239bc36c85a100ea073414f82a10df6300c381872319e20c3454180f713c2294c4fc896d190e3b6e61a8c4c9db3387c64a8ed782b639ca76ac6b51975233e38e8a6f19fe15c459580cb0bc232941e083c30a6201643818b4701fe2bb46bc86fb061a2e7c0488723192a132c01288cf0c1a130c36d48cf919e0a84737890910da21ac58d87e10dbe27840f1cbb7138d009636b8623059600940f1829e9da32e2c38944db92be136c4ad4833945a20cc51b415193c60d3c4e440fd81fa233c0a880f895532aa455b4ecd880610042dc4de993c629ac53989c90cc22a7267fc52905362d2265dc9d9068e27c2653cca5078211342944bf98cc2014a5f8c9dd068e27d2595c71d16ce29be2a78acc87ef002408d43038a8a2b3214dc5291d6201cc218424f8d4209420d3c9e10d6a27620b0c34313e103ae07586570ca62992075ca670cc229ba065c0eb17e20584065829b0a9e38c4075824f17e2032c14d86cd1b72129c2a2816107ee004c30b86c716560dc418e8303034e235616e827e8607032c14d8db901d6093c5f886cd02c20fdc1d583a90d8e151459583710d96153c2a88013002223541814b2b8dc23b4214dc0eb17e2058412780cb089a0f1c30a861b0c1e178400986c7053638c40a6c32902990a6e1a0879f00ba04442a5813d05361cfc5954bf1994e032c226824f16fe03ac65d83c50782153c6dc84010c1e3b2c1b3836917e22fe2653c0cb089a093c5bf867d07892dfe30a83c0860714cc18182ff045e1a8c6f4429b86c233fa127c0eb1d9a0584065824f053619f62a78e3082c30eac31b8c9d15320c0c299816116fd0a6e71f824f819639f476683ab01d6032c38e879f049e0a5e1048636849f1c7407580cb0f3e15542a4844d078e18643058405080634cc76683a907560fdc60183290cfa1784127837100220d8c0c38297053603ec055827f0a5f2a0c653424f86820d8412787230a5e297c53f8a71131a29a44e387b313f114be2978e6c9bd337a4117824f0d3a11dc006467d86ce0da400685950cfa11da67ec61907812fe65fc8cfc9da70dc41fbc16107ed3b4603a8a8d049d1cf639e8a5514fa1d244fd4ecf946e26b44e48bef12dd3b360658e7d1d992fc62ca868517e11cf639e89f90e86294a39ec73b0e7a27ba766cacd01953b2e64e82090c6618dc764c42b0d193b1e037868c8297052c3cf4e33935e26a44d289991c662672762c5230c6211d43464ec3913e274a760c22705053aee75d8ec114a21cd44f74ec18e661cdc4fb4ebb94ae) (ReplayFast.packedGroup 6 0x115a47cc70307763722297c0650e3a35c447c83bb0a5d2a2e3608a2291f301941d5853102221c746e48702910b1c3c2ec8b751b651dbe4e3834913f11c964f887c3137d1a8654582af056625e234cc46708ea1ab22ecc9f50f86270a2ebc797110a0924006458f8e52293c62f8b5f149901960328f211b690f0e5168a0714c60bb46cd8a4a8603299453a8a0b1462293c07581e59b3611620e5c139067d06a6392858b1b5d01960e5802500ca23e40d441cb91f21c0c71a41a9839611140d441cb8a620c0431b41a99b9638d2032c0650e461bec6da40658bb206a40f281cb031a009447c80cb0bc2175c2b88c490a621e5c6da8d0503aa18641e18703168e30f418086990d42351400584510b1e39bc74b88ff128a29c44fc8a690ede0d2c1a6834900ca377a6a2c1c104a134166da80250bae31242988111035223e43118703065201741de852e8baf00940e588f90196175c1028305065231b22ecce310e06009406588f90352072c2ec8c490a620444682861c9a1b03ac3854d059c620ca402e83bd1b19176672485d78a5214b4222811100b9082e4e1834913e9079601281cb11f2032c0f285290e2e1bec71a41e59cd20444222805d040a0c141948e348397009447c8e911892359468641a9835200940658db50bae1c0c5f386310656111402e41a9804a23e40e5860b0c1a32941e08e1f1aca016c0d48d0d05b61c0c18085d8839700940658d451c3e045c08c86cf1a0a3c943098ca71c8e07142c4800b0396082c0f285d704a13c9670f81110c4a0ef402e8e49840a0c141948e309a8b009447c83c507862d2402d86131aca1e5c29481a90d9e341472481cb9a8a072c0054f1d840a065a78dca631e1b1b0c4d74ea994da26445098a39139627f406f89709d4f299c3938a6c9bd32a0c6f44e9d8d6a3a1a6f4cea7144536d647c8c6c9b6736d44e24d5b93e60d244e04c1182e6259a185c211061523e601280cb1ab623e422684a71b722f361928bcd05a523e66f486e71ab612b404f8ea9004a37a46b880cb1b66329c36386cb11f237a40128d5b1ae23aa45f080cb095a36cc6538ca50d8e215c71880a718220f0402d87970b4201d423a8e9c9d0f26fc4f883491d0d3a7630b86e10dd23a745e4826a9b67027c0538db29d53356c6f484ff1972027c05380cb1df600946b88db3194a0f04653879700b611242c48ea906da185c3b281a518023332754cd7110ae002c1058305063633343b28e309b670ef430a8db29d1b0c6c1384c1398260d2471cc9f10c8627d26f4c0251ae21c726d9c32500ba0c14102836c9ab72b3474680248f6728744be89e9143e1ecc4db4d459c72002a537c9c713f20d243b740278c6209243464025804a009c5378f2099e332ec7434027804a1b240128dab19e2009a47ec07511f933c630a8ca519e22dfa202c6bb149505fe757817f16c2101448486611cb1009e0128dab004e32941e08cf1889a1b9c62bcedf0959009e63680251b56009c2538b25862a36e2200ca6b14c229e44c789fb13920fee32b8086862b1ba478d822d04fd009e2018dab095a009c78b417f9bd221b44398b890f0e356c62b86431e49009e6d583bd004a100c25680a700ba027c0138f0d19e21b2c47c8901189d02a618a8a80804f00946d5830309fe32e4013860f0151009e0128dab09fe32e418180270c2a02a2013c0251b5613fc65c8303004e02a66528ede804f00946d584ff19720c0c78680cb0802186c1de8f1d164a0fec3b486cd004e3b342e185710b1205fc0c08e9300ba02a412e800f039e38f47548db31d52080c1288d451e4f3c9c3618a609e4f1c9c789c6c314b92c960128dab09fe32e41818f171e1a009430d8f1d1c7a1d046d583bd09fe0c0c67885710d9a2424592886d0fae3c4c6bd4f1d9b560ef401284ff1972032c053805d1e3a0b746f38769073208a413e4f1d804a36ac27f8cb9014e0c0c5f084010dc23332754cb251e3a35ea6d9cdb302a23aa2792c9bf069e3a1a791c6e116a10c3e4e28975061e26ca790c6e10df53c7e4f28a6d14f626444fe88b113952c964f18a6b14f2263c4d689c902a206d432b8a9d054a2c9278ec6bf135226944b98953132606d432b82b1069e2c9454e4f1b8dd20a0278cce2115011ce65068a33135225ac26e873881bb137406e4f179dbe387c2188f1580e639ca789c6bf134a3c464b989971736264a787c34f010b0ac40424bb5849222145da431593ca29b453d899113fa0c544e54f0d8d8e0092785c6c313513c2652c8f078d862692644cc8914cd3c1635d8a5c9e07278c35f8994830b0e641ce82e90309324e4ec86c113a130e66498a50871330e4500838914293c06141827d05c602aa6c7ca53150e28d46c7889c909f294c5078a7f150e28d4777884f166133fe5cd8cff0fb12e6e0da8b9a89ef29ac51b8a7914aa13dc5084e4f990e1f2c3854de99c9e2e2c6f44eff817230ba5fcca4d13ae2fe44f74c5793ba29cc52789f51312315c4b44efd8d460e7a26dc4db198a137c5004efb8a022f8277cc70f17e219847794adf9bce2b7a1fdc40107f6100c2c385bb099205fc6bc852c9def09141174c5598aa279277ac9e10ede0d1c4fc4ef393b60d1c4f94ef186922732777ce4d14fd3bb6774870a9d871acc5354b6196c2014c4f18ec313ad2216215888490fb10ac43e4ee5868e)) (q (ReplayFast.packedGroup 6 0xc7e18f8dec95b30c8c0e6480d8946002c33a8b2a8fa3109442b462382760172248c491084a18da248cd9500b909d619182650412068c117419b892226345348623029a1c7456c8a710cc2066c4f082750e1621cc3c38de90a9e2d1c38184a913f21264186850514a625b415f8c4c84eb37a42a7849919363bba0cdc49114d22b6453886610e3a05344c68a5f0c4637a42a78b471ae2126464d89ab1c9a066c15e870b0fa209d22d5c80d0b552b6638e814d0922297c3118e491bd2153c6fb8ea48ccf199c1ec85cc8b572a6c242816b0b5512463118ad91bd2124438e854f1cfb37dc74b4e699b720b5a732c3251bd912462128491077a15342274c73801231ca724c4250922154c2274e478922113a6fbcce10e0537b61838305022237b20d9c1b30cd2173a6f6c20900b93636212844e893313f424c478b844a1e2a56cce970c460aec6f486b518062b642a78365130a27c452582c1029a1c0c6b88a93061a27644b28edb00a535360018a9284eb153c2588703012e09d269dc5451a99343e16082c312a133c633089f499a7276c33089dc98ff027c2584975938a25d461f89b295b3152456c4c71898229f2549c5051525030e061803297bf132c2688a9311b11e3e3c78c7e8b7f029c2df4bb38a8a3bea5bfc70f0e1636cc32b8d5a96c3130c2544ab181d61c323b7c76f14fd2a666dc852c951b06d414947b394220f4c51b414b82961bea3c4cbb30e151dd621683af0c6211cc013469d90ae08440cb842b0c66093434645bf9b7212c22b7c52d0a520444210805c841718f4105452f82322ae466983070a6636e4297813d088e15ba2dec4b11a7612a2203c5bf080e16f2307c00918e1155633a8d0e8a9732745ef452f8a8e3a2a251c42b0ce618c224cc54509510f1e25484b1014a14421e2cbb3113d0c0e1168db8829b000c364852e80cb003408b8532804b153c6f4400389321b1c18184991b3a000c0128065089a0f1c1e2861b0eea2d2429985490aaa00442f0854b029a046c03980270d9a128c36087b3144d128e6788a62829b019424c8303029a1e7a24cc0251bd10c0e0128daa850b1b9c370849882ff2ffc62a408392fa06d44db402581061b1c01240cb83460a02012c08300060194365854502fe153c2a880cb004a00441d583b90a66046c03980271cc9032e032817f0a9e032c1818e3082ff020c0018065089a1b2c5bf80110c2a185c0238ca50a8a153c6dc84a70aa2128c06585e10a660a143078d79023601cc038814f151a1a3c07b878915d61b340bf460f979a31b2142c0830c2a3294001853300ca11343658617008e2dfc2a2854f1b72129c2a884a30a6a032c2f08a99155e092414b864f0ce61a741138225001a35e40a78df701ee2fac63686cd050a0a843078e8f0d763914754460f97d6295451b8a810af22ac22d8cdc91495149e0e08d52860736e414b852719a5000e032844d0a5e0c0c001860f078d15a636289968007000c363852e839f1b144d0400380ca113429783030eea000c065854b078e0f1430d81ce8a971cfc6ce8eba839f004c39185230a92152c2c485b11b1a1d0402e80270ad2073a3bac615078d0c0e001852f00ca153c2a287750d960c0a3bac6090d9e1cfa181c52f0d8e01942a2854f0605000e29786cb000518467828a78800714bc36380028b932884292c6c114b9094622c83d30ee9000e297806504a2153c12e86e1000509765bb899b0d82268a128cded0a5e0194226825d11fa09441e3860f1d8a38c2128cded1c6209740328db904a20ee429785250c22011c25384a31bda15c429a80cb15322abc43e864f0412089c11185a102be055407b8df716c229ec52b8a3914c6284c4fe899112e213542e44b6196c221c45e08e8f14aa284451b8b7914f137de1ce86ed072d149612e8065060736e412883b91bda178448083031caa0c0432183c314b10946032852501960942181c0650a462a6431a8209004909766f680650a460c0c6c682491c6109466698024839f0974366839d039e089c1284ded80ca14bc2268615078e153c6dc84a7062a31b2558cb6110da21c43eb8b89178230546088ab1080a2952608c9cf12f628244da8b9b13cd2ac626a84590b5230444f9472d94962ac452847058e5a1c126e9c74513ed14be6f480839cfa019603283ab0a5e3c8404185289b93190c5274db58a0e2f82681c4ff1a0536362c4858d001916ce2d989f49a6737b450346a386360b740d3408380ca0eac2eb80831c61069e182823d0731020e29780831b5614bc37380650756175c0d3852f01061a8a5f5ceaf1502295c3a189fc8d4736ac03283ab0a6204441dd805d0a5e1e5c36385d70d46032c3658aeb0e0e168463683250dc20c1411186988d4714bc3b286fb00ca14bc35183ab1b5613fc62b46a380ca16342c4800d0a5e0eac298811101961a8c6d583bb00ba08045f581831df631b25f5c31f06091a8e1d58531022216342c4800d0eca1a8c69986e70b85176638586610bb11a8e3b286090c2e004c27f83bb0d9a170c02e81cf0d461a6c5f54d039ba616ea297c06507560044297871d0a621e5c6814d6593e227d431d89f6969b26dc5a6895c82c305844ec4d459df21c2a682cd0514fe29dc39a89f89a0b3a846fb4c3d987a29fc4fc873714a530f661e87310e5e27ba61eca570e9227f25afc3d3099e) (ReplayFast.packedGroup 6 0x25741568a19142a27a44db895d1896395658f8b5a98631da42868c3096b70ab45ad40a98e8202a2726cb4908120eb423583ea9c6f06d46724def8bda281a6cdc091025a02aa1e1c6c1137d02162fa8984804b00940428f23004a1b1c1e14cad93fe285450c8d9b1bdd0f0e1e1825c968b289c50c873713d10f0e04280250bc232b41e1861b168a34b471643c3878638b650e8dd38d822962696cd2d0d3e3674391875b0712374c5038a631c8a1e845164dd397fe195c6e489d3139e07944eb4dc98cae2c744368b890d8237ba696c0cb0b910ed62bc83b497ff1b0451343c3804a02140658b450d3e3674391875b0b921b341e189e513b225dc4d883fb13990f0e5ff85e1078634b44be86c1130934b65cf86c1144e0fec4db4bff9496295c4c189bd07f627ba5cfca631c8a26fc0da82ab171d0f0e4fe89eb136625e43e58bff0af20cf60da8da881971d6434f4085819602141944301998e002405640cb819631b2122ca790cae2a020cdc073173d032e0cd8025048a186c6d580850bc2032c0a68c850d960f0c18086431ca9032e0a680250c361b2c17080850b7e34b4065836d033e376c37384a90a9a36e46f38edd1c3a3b2419e40cb98fe027c0658db89a5b22e421383e8848b009436382449a073bac53142459b5602141228e3094eb03ac3288a74848b05340428b45004a18842818c85152612a425780430a9a36e404f86e91a0609f411382450eea18dc205842b07d5340e0d0877506d932b63668024990b151427f84a889c3002c270437986f21732067c0cf01292d865c4845914292d1636580248a8f10942a385289657002473e4085810a296435d8a6a964b20f415880b91a59021601286c7010a0d7653186bb1501021601286170c2a2c945088dab06ba1b2c52a8a3707a631b44c786cd0e8e27240a8808512dd03f605282e30a0e03f2592c0250c2a36ac365835d0c2e1aec50389d9130a292c51683d318da1b343a389bf1e1e2592505cb8d05251d1e0528507164a2f8239dc7650c2a185c02382e90302143407d85c11ac6057477e4035832200d2330c3d3168912ae1e984078af230621b2c54509fe0534254435d8a8a2bcc27f8d031d4212b2127c24f13a10cce505866114250b6e1b28a628463287c3308a2683371b1c012c02503361c8c16d835d195a2da41188a7714a61d2c19989f884632da43a3833304610d760cd872306ba36bc71b84070c390d7616d819b0e460094338872109460d7471b800309550d7639187210e7a19fc5b0835d0016002400688630e76183a16dc19b0e46393416d47478e8e1d2452842319ba627ba0ffcdc914a9066e716819b004a07fc1188eaa833708c452f819b14ee2cac642410f821e183a595ce2d165637a2716c23114be066c71642f994ce27dc4e28b9b131508c638e802504620be2747c54f19950be60cd861d0e3a00942f08de90d6a3a5c2a782ed13b2259456986d10da623a415a89f1145a26fc17c86de9b1b275c4e689b113a636344ab442780e60044213811b0a6508c62a48b0283ff1c5434f414186fe0e04118814103fd2fde0d18ed89657153c2968eb11aea3c8429444ab8a8a3a3a087cb2b021e01b2203c54515e63b34203814f09551a163428bf69d6f0f5c55f433d8c66089c19e415382a6057407d435f85b23ada1aec35d06be31f2792c263072d3c8621281149d633ac466544ab8a8a2bcc27e8e7309553be62e8883b0f362cca745ce8b14d13bde3a78b508cff19fc1ae87209deb0f4c67f4ea986d214bc0354ea1829e39ca748c083051a26da747c52d096205647394e8b9736271a73ec00b001a20826f6c9f1149628b44df8d8d12c936566ca8a30833737b40cd4e4d96a237a2724c9db13a62ccc4e74def943a285422c89fe9bdb00943a7871c9b4726144f88b9b137d36564fa8a4f12d2270c6c6c17301b53576606806c999714b473984b096d32da43cf8b668baf10b42eb4b698ce218cc1138b688b7f015c2df4c03814230225b0c35f0b2e1c82062c0c50065009638e80251bd2153c6658a5f1d2e2d445b08c0299971c746f480250d6a1b0c4d58b610a9e1bec601cd6f0ee12d866f480250c3a000c24c4ae990da1f5c34a4a8b9902387a122ccf5093611a43184195848a06540e94a6f8a0a12a2430cef703a51a7e6d186fa8b0f34dc1768e1b04e115be5748d5c8653299c17fcdef14b100960128e6e85db14145f04247834a064c24841e3848e0c1a0e0c201060900960128723033737a45a8871c81e3003466540e785b2068c0f440258bc2066c30c871d0d3e00945348a0f14e219846f4854f01ce15c45e5886d1712116451a800316c1039e38e8de9168e153c34f802514e229a40cd86190bc214b429480ff194a1c0c18680e713c23bd4176886b0fc21b640f140e78a9e14b425880910e0612a42948d71022e0ca46e582ff190215bc20f84f501ce03c4430860f14de070414f42ed93c219840298c02804b1a7c38e819b0c32178401285710d6a29645038a5b179621b45c48b1b05da2a0c2c3854f168e292c4f884e70dbe3a5c1618e1712c9009634f871d004a1ad41b28a8b13b22a0c5a3852d13e232ec07f805310d61c0c3f0830d05ed2a2e6b88e968d3f1c746ca8a5f15163a940a68df70df61a7c6c64a8b8a9e2a2a601cc0313f1365638e814d004a1bec34f8d8d1cf9))) (q (q (ReplayFast.packedGroup 6 0x1c40c4416f82de16a23d6c02f005600b4672463998fa01961b48064861718e408c8d1880cb045c18580710b2e3aa421680648c731a1c1078a75085a18e2325c70b0c9e3032300c50d1ac514961558b1287b318543b28509092a1bcc02887be876b34046d541b983e607bc11f81d2803b00746f440db82e60ab45ad87ad01b5055632581b8803b0074044cd9d1b5500767168b77003a265436689d313a2275c26689cd1236222c1da8571136214944ef874b0d8e279432b83490e2221b459d8b8901122df472484b712ae0f641eb8155157e25dc2f785ce8a4b27440658dee803b1b345bb8601144a1b1c75d83b50ae236ac00e899d147227ac51989b916fe21b43eb8b9b12fe22dc40a81551a59007600e8601144a1b1c5cf401d96ee0ed43008a250d8e351c6d58ebb0a4a007469685ed1132284a00ec155003a3cca6a3c17f1d7615c44d789a1132e318c4d489930cc21334378899912a605546a34e7d8d82292a72cc6c113e1312e4b289bf16c32df45c38b5a944b0ed43638f2b0d9a2fac2b88a2516c2055435e8a8113f627244c78677171a2e6a5b0c17f17d61af451b8a55150219845084a259c761af451b8a8113f62724378896e8c030ed45bb899b0d8e28940658a1b0d9a27a45138347144215c45a28601190e21b45b089ff102a05540414a25876a1b3451289e9144e15c45a28c8710da1f5c62589b7173625f40aa8ec89c9b0b9c30d86f29c7f185c7664cd98a12336270ac0430f7d20063b28615092a20026fecb8717dd37be35e89e29ba70ba42878d309b7b00240068dbc82ab143c020861b184216840af815517a53726004800d0016210a6dec00b10f133f60208cfc9b4b1c1c7414cad801e32b26c0c75b15c5006603e80189ae7179c22c43558bde0d526aec2df1c291d5e34887569a871d7c694cb110abe1bea442c707110933f62828cfc828f01fc0a3466189aa1982656cdbd024131961ec8c648e771cec61841a786ae069a64fc00d1d25006600c8c9e8d470d5c35141b38bd206ca5e6c05b179931ae2538f1692731ca449c4c2b8a6e360249ac2f112692dbe2678b3294eb1a1c6ae40e784c6039a3abc5cb14e9001e26a800682ff0bc40bf467f8eae19fa26dc54f09510aa613982a885930b2444144718dba136a1f3c47107cd0efe25383be8e3f1c7c6fe493b875634a20dcc7790f222a6c0dc877291530b9463547958af605ac2d441b98cb606e42e746b9837a173a1eac57917950ed66d58d010d9638b47968dab0d8e1e541ea825d0d9a367475d86b9076a22642f68d2c9133281c6b98dc8876b27444eb89d3139e0ed44ec46b987121ae453343d587aa3cb43638dab004a097434f889905c62dbc3cf86f904fe09f404c822503422abc319806d1d8d22666d587950d8e367479686dd1c761724366881513b6275c4e989cd12ae26c432b8579179e369240ace3b1d7605fc00e8e831cb227044368b3b1c7d007632b8e3b163a21b43eb8def003a1b04516401d8cae2c744388bc110da2cec3eb801d12b2374c4d9401d8fae39f459d8b890fae195c2bc8089185612dc00e83d91d6e2d6c1e147958d8e35f21eac6cb0d9a0f5235cca5113be28cc4fb8eb114190f5636388991b563cc43ad875d0e463cb46fd80eb0d72276c45488f31276287452689f3145e299c7798e5914ca270458e84cd10da21ac4388b3b0fc22f0404484b71a86350405e80bb0a5a03fc17b82fb062207ec0fe879518860f5400046b9804a36ac79686c71e621d6c40a86b90b9222646568b6f8a1e14a467a8e4c8d732dbc35c4e078d8a26725b7cf310e4636ac3ae86c71e5a3ad40bf889901d62c7443587e10a5a03fc5b782f69ba72d6c05c808913dd205636586cd1b563cc43ad86c71e5a35f440a8e3b13ae274c4ef8957136227742bc8bcf0d15205679686c71b563cc43ae8d7d01d61d6c391817f163a21b443987d70f0e374c1868def1c0e1b0440a4e579c7e270240ac9f1149626fc4b28e451029381e4f58a2b1372257c1568c4c9bdf28544f4895d16b626da6e9cdab0e0622666d58f310eb61d743918f2d0d8e00943cf86f904ba381c36686cb08c60b8c6be85c901d62c744368b891132374c1718d7d0b9203ac58e886d1712226413e81a3173f1b045cf4cad9a5a178c6f74899943a286c6568e85166a068c02088989c0f3cc46d58f2d0d8e1b2c29a875b0eba1c8c36e8dfb0d9a118c0758e3b1cae3a447038b1d10e22f044368b8916761f5c78889ef1cfb39f44de4f118af2022444e8c2b0b5212dc00e847d1d6e05cc5be89b29d6f259c4aa89650bc63adc2e74e919c76286450a89e912ba287c2bc891d0d15395e52889f712d6395c48e80529afb3ccc5134d478d7205fc58e886d10e61f5c3c38d471afa1b147884d7d93d2266c6be8e909e6336ac79886fa9e671b045314cad943a289c1188a1b1ae632b2798cdab0aa636866d0825c973f27c44c28b9f14b93cbe7428a2697eb1ac45fa84969e5b36ac795c0cb04b934262bc8d088f6b1ed40854bd197a22852794ca190e52289a791cf230bea17b44c54f23941a17bc4bd4f0f937a2e6c4c14b618cae17b45b04d8b8a1e362a77ec50d1d993bae2f78b929dbb143417186f29d9b0bac3794ec997d60e2450c8a1513d2289c4ff8eb1868e1982750c24916ae18da73ecb5b12c5312e10c89b713d2) (ReplayFast.packedGroup 6 0x1b1c2a78e6b1936348c5ef80970d9e1b4c15a8a85022914ce29989f089ef1b1c74b8e8889830b945fd442b94de162a0e0c367038100f6718803d0537153c6b8403d8cfa36fc7188025157200f46e641cb83960c1a0b4c169183d045636f885d0f6237b46ca8d8d022a3702098c3ad18090456708863b14a225ac06d89f6821f0f841d74067937e058462c40658c3e010c206403d80b20ef42de4025804a00f43428671022a019c363854515e6151c5518d7509ee043a012c6c7022a00f4033868516d229f433880650d9e0094098842b098104c63638115007a019c3428b6914fa19c403286cf004a0a6c6dc854d0d0e04c426046879b7a183a14dc6c7022a00f40338685154635d4368829b0c1d1a1636381150d0a395471746858d8e045453b8a5f0d0a1b1c08a8a5f00ce00f46ba86d1194e0f1c75246858a9e38aa032c11500ce00f43638e6906161a142bb80650c1d18e65088b37146d045602a81148be3273c4ec8d7313a510ae03984f71b72153462784970d56088c1158229155e2e9c0354131989e01d4215813100de18d404f8b571d8113de6ba84f68537329c14d41158da20454033803d0d8e17c415d41158d6618e436381151c6918e6033803d1cd20c2c34285770c7117c62a78d75194e0f1a2c5cca10a5915ee5158d73149513de2948f210a590456033803d0a9e2d442968d750a5213dc2128715022915de2a78aa489ef153c7478d75194d0fce3a98aee80cf1b1c7248066853720340368d6b0961019e36385910b162a1c367859507d215c401e8067141e2db45298a69146a29dc185868707a617b424187fb07e60ec414d8c71078e36e42918b288537153c69184db11723b7c28884250136028c14d806c80cf1b1c2c8858b150e15c43678e8309ee14d403344f78d9e1b1c2c8858b150e3a0c2bd8ec30aee17c42b883c707621acc4678c8f09ed1dae1858e268af71b1c7418e348aef1acc508403d807a1c8c5a8876a86f3068c0f6403d807a015672a876a807b399c3638e7b1cce3a1c36786c70a9e2d443a7852d1cd627e43688a0f14d229dc2f68a710ca2294c241854f128a23fc5438a3507a62eac320863f06f220ec5c487851782212c1f980551a5e0ec412a8019078e348c2d68577190215ec069803c9d0b09940d181f29ccf399c2a782ba9ccf1b447438529194a1b1c7338ef71d093a462f285f1140d399e36886c71d0e14a46528e668cff19fc7184e879b7e3bdc3638e7b1b7e3bdc15d40678d6629ac51b8a1107a6019a742c3c71c693a0e38b8b509b7f19f46df8e309cd71d4c5a84e679d120f1c74b4e618c06281a2fcc5f914bd39667188e558ea22d42724cef70e3938b64de8b9713dd019e53c8a55146e019c5084e15813e0c8a6b5cd6b095137be2fe85ff12f536f612f84970d5535fe0b8838086470b4c1918225061135de0b989649a8f34b46b14d3999b61e7a696c187026604dc2564d1b813612ba68cc9f71afe27ea676ce551aed33462ca8597193d32462138828964b0b8456c4319851e2c7c18c4533949625944df89d901b628b2213c3d31b3206d459241318a6614a40988426848f1f5c1234c619346316651689bf17de2592629c0f300852d365a68a14981b314c5314be9840a0c225edc6c90769251e3ae8946973f186c1758c6086670ccc5044b778eca185c77e4b638ed214247268c311c292c1e428896e84d729ac5408a79139209ac4c782450fb217bc5834b2d93661cd44e24893836a195c62c4085912602145034a75945a281c52c89bf19a22612042c08514b1218e4f8872b1d0d21665c189ae876b0ed400e460185d206043004851992225aa06fca3714d628444b7898f01be2722421c75b02950cf65358a81131e272412281510679208e535898f139206d4735481d90b2210c40e885110ca208c43488630e5217d47334793914a23bc49b8792932b071c0f84977836a25e24a1c9d71e1e27ba0f1c1e3061109ae53589ad13f6263c4a189c884871ac4353824304d5247648e870e90fb25a432189648bb317646ad870e8f3f1044207844909350be617c89de810f27344bb89d9010e26c234fc28f185e3bc233bcee90cee3b8c388469d8d822592311ce5913d115564a5826e803b1b2c00e452f9d322d8a1b6c2a3055625ca123c2a3051d02262d68b2d17950076044801c83ff1b146de402783fe292a00ec25d048e009c36e801d04ba0db471883271a710db60138e3104ba3aec013836d0d9a3cbc360849194b2297453189850bde3a1a1b6c6dd003a0c9c3cf8e6085fb08442aa86330ce6002c08b83090fa20c92013c25d004e091e0658daa834b27f40b98970804f1b1c013409d85c2186c13740278dba0074013869d0dba007412e8027033e068412340278dba007412e86cd0d3e0694013827d05060b8c6cd8309060e08241078371132a01cc035868d013a3892013c325084a26541b681190a6621f401341a58dba007417e81a50f1608b4765830485fb1b7400e82e1034626541b6849105fa21f42d0802717d2109419242fd82320b5c297853305fa1094311827e932b10b45da877504923b14676469f864e1a7c4ca8a258dca09f24cac79f034a3b2c5f3479f83461e7c6b8491b85c62f6a02ac5ed00a91e3e29a8d1a824712843c78122916f120c565869687af0f5c2e6489983562056038826e8313)) (q (ReplayFast.packedGroup 6 0x22023b6cc310ed2320416e86f28ed7141c0208bdd05d6351c03980710f7e1a946c88191832207ca1f2ca3717d60f923a9cabf0ba11cee3f58ae70e1e39ba390c34117911c5e70d84ae8e2b192452342858d961b3461881810e7618040398284826f1efc0398c210b72170409b81828e0b1da42848e4c8db724bc012894c8d7b15e42b989cb004a26ea1c3c171024e0e1a357c39d09ce1b7a33fcc3b10e1168639986570d5d166e2bf87a08a831aec4df450b82be03ea27dc44d0ad5131e27f8cb8898b2bac012835e86170c4c18543e587ca25ba260c9ef137a258c5ad89d687cb27ec4e48a811cb60f92243c9650d7625ba225c9d3081b2ba45b9440b945a1aec51b43eb96e62e345ad43e595d21f0a1f1c6c113d10ede51686c114290eb629b8bbc873f0c2418281591a550e561a08305072731540bf8ee28717273439589e286bf28f4523864314810cbe4dd834913d90b964af8a2b173227aa14ec589091616e209ac135029e061a14cc6bb13e1091e3e18349048e21b2131c9df13b222544ed41c9839226f2130cb1d1dc61c320e4c99312aa26cc15c89b08373073402e417d81721364444416f8a0e346a0aecb3b1a4d055e5b089ca81d314f40b740e794a229345dc8a5681c3286c51e85371495034667480a50df23384064c3bd0965031e6068d0280670a7401940358d6a28b2019c03300820b9407c80a5006a36aa01ec59b004a168201ac0c90066010417280f901320294063803519de13040bb83dd001a098401e894f173e37a201ec04105ca00cc07c8099014a031c01a8cef098205dc1ee800d04c20cc401e875d1bd1032602082e5006603e404c80a5018e00d46778331019201740d180e704c62d94454861310c103261db840b08961c0a063c2e5014205f45f640c194ee29a45598a7080670a7401980a5095e0bb4226835e811f1af452340338066186c6f44035833e0cc4720403381820a74020803300e603240bb878d006a004c63c4035853a0b94019817717da028406480c1018e010403987bf02ae057404780e90372103c0d1827b075a01743d3844b060e3a847214033806a030414e82e50082029404c80a101c200cc04780e9081e0f741ef8cc701a209844ca40338026067c2a0800b00660f8c63b40e9811e0edc6f3805d04c60a62060c29d05ca010430981c90182331c1f280e901321b5c36a80d08183184c17280411b0a0a74060815d02ee01ac5f683e10142104420784491bce3c9402e41c9839209840f8429d8a1e14146f44299853a07c41cb829903a50a7603a807104c207c44a7839681d30b940208bed0822103c0be84491bce384c02e4033806603440cf81c303dd00d602082e5006a0e4c0f8403585ca0a040cf827f06360d7c441804103be03a46c580f517da0a74285832f0d9e07242ed85dd088600d4382837312960e7c243876d07fe1032197c04105ca03d414e8281033e131403881d281d30b9414081df033e09fc197832d06360d7c4418041030205dc1c5839517ba03a407c8cfd09f6131c1f58075038e093436d80250b361c821f5cb6b1296121c33f840d08e60faa33fcb4904261ac471844c785ca0a040ef827f072a220c196831b16d6176c1f5c6330d5238c2074c04101d20fac0e485dd1296121c20843eb853a074c03a824d0d521e7c26383eb00220342262c2e504fe0cb418d8b6b110601046c580f517da131414e850b0db6074c0128075049a166c319867e87270b9413f839307222f743c68de8806b0b940208033006a2f641c881f08e0b03040bb8bd88d0f11a423a85c08d0b0aac0da8ac1172519f61988af48ce31d6c694455d8aba3382307c32719322f6a2ffc5a5096a2924611853b17790516382852a828705140a1828e87f300e41fc45f9855a25b2270c00d09c117de4bc82c512b116f659586b50c1d009636380248b2f365c7804595928629322c8c5cd143906460c881d28b17089410a44bb805e00ac25d88e28a8f18ec4ee8343138505860b089be8a4f05cc4ad45238d6a29720d4c4f714ee06a452e44f791ea32fc4c6442b885629dc52e85fd141910ae21585f9141d12664eb89bd068627ba215c5f71cc10e761578a88873318fc45b430b86221de2098ce91141217f452c4025804a37a2076ce2d13ad01565268a19140a2dbc515403d873a03b41cc40258d8e392402a80250d8e00f41de8131022a1c720d4c5ff1315052e5a7898e82631b1c756411b95522a62033c0671345036e02e8577023500f659f803c80cb1734535403d80ca00f401286c7154635d4294852d084a04c417685bf18fe12a464d84b100ba132c04b814b0352332c03586cf0342081c3698d4915be14cc35a80da83531b1c08b85771a21052e038830b023504c6032842b004901960a580650a4636e401e8ee119a101960d4814b0b2200f401286cf09320bb42df8c7f09623b7c216842519ea04c402e85970b2a00f401286c700ca3a4c03682030a4d1266363814b1c6906a60a585970b2a00f4363830b16da1dac01e414b8b2200f401286c70a9e136c69184cb0a0a052c76f84251bee025c1f986d31d2e036e52989e113f2271c51a80db12d9052e38b814a807b0094363803d0e462d440d48daf0a8a13f429485b9091610c424c403d9cb21b1c7448025007a13dc1de8e31022b153c6fb403d9c62009427b8a93007a) (ReplayFast.packedGroup 6 0x1cc3ac842300f218c20f2c11d03c60dc4183400980de01b4035800881e30c9c0f240db8eba0c9c4f880db05c6339c1f140db8eba03c406d89ec83cb37446af40f18eba0a6c31140db8eba1d6c4f7874d13fa25642ba80f101b604a636589ea81e31d743a689fd0eb21c8c38586c90f95036e4368b3b02fa02b636689b2813b20b441587e715ce348201bc17309d216ba018c7511606157437e40178afe04a425b83a50839005611181ec801b00242de400b8e8a21fa004c00b0012003406d8015002e1b1c6ff872710ca1ccc0788735114621d200bc00b0012003400b80f10062245401b867110c900de37a80db193d00c600b80f100621d6c69f40318016002400681ff03ca21d40188c73056e1b1c6ff81e510ea0d24639800b0012003406d80150d92224c5aa403184e61b1c6ff86cb1102002c004800d01b6005404e8031198e1b3411b86c916aa00dc32b859f10522f741758dc9015a166c6798c9e8b3f1b1c6ff81e510ea0d243658881002e03c404e800d0016002405c8bef0d7e1f6c3eb88650f3621b44488a9d0fee210c4034555912215fc61b41e5802e03c406d88a3193d00de365888100160034004801701e213fc2848dc901b6005404e8b55076a166c49840178d8e002c004800d01b600546ff86c916aa195c36585a51bfe0024005800d01b607946e486c916aa22042bc809d006e00c400b870b0bc221b43cf8b3b0a1e1b344148b7d046d005e36588811bfe15e4385886d1712005a180c54f0aee0b5a00bc6cb11020f5c2bc800b0012003404e87e9002e1c2c632886d167612e42e78abf03ff1b3443441e58d9622040058009001a036c00a86c916aa17b40ff8dff0cae07920ffc00b0012003406d80150d922d5424186cb0b4a220404e8025126215cc0038b3b105e169c29a88dd16a6219206dc6cb00160034004803700621d1c6e480f901e218540ff88750d9a08dc440803d0602140c363840f1bfe0dc41de85550fee34b42cf80db0ec1167e006800b001200c466384a71a6a103441440db801214b4256812d1ce6036c7328c0a8aab0034005800906021d1c6e48031006e208407c80f103fe21d43638dff110215543668237124a21b459d817d0ba620a2180c6cd046e2204005800d001200dc01887471b9203e40ff887501e221e42cf850f060220a22cfc00b001a002443c803700621d1c6e480f901e218540ff88750d9a08dc04e84110d9211e41da86c7126237fc29b8737127a24922aac7471b921854005800d001200dc018894b0f4e167c44085551052143c5ee8b9f0d4a10422cfc7471b92002c0068009006e00c407c8cc70daa13e41da84c90d8e167a180cd0906011e9e005800d001200dc01887471b9203e4078861503fe21d43668237013a140c36386cb082237fc440847906921cdc2bc87a115aa20a23d0c6150d921daa3a3cb2b0d96220436682370e8e20a42aa8c73084e1b245aa45558d8e37fc2aa81ff10ea1b3411b809d001a002c00480b90f4221943ac8b51126215fc4488b611676201c43687b7124a03c23d0c6170d8e37fc2aa81ff10ea1b3411b840d01e21d9427f86f305c22ec23a3c55503fe1b34006800b001200c428386cb0e8e1d643b28c7d0f420bac6a347a18012002c00685550d961b3401880fd17611d1e004800b001a155428386cb0d9a00c471f85d381fa359a2aac00d001600245ca8878880f016c12141ff8d8e252c006800b001200c42708c730d9a08dc0ff89150d92101c30a8dc90f422d542f081b51bfe0274006800b00120f4c2e8883b0f3624a43fb83b50e8e3242203c94b001a002c004803109c207fc48a82dd0d922d546778dff18e61d9c36686f30d9622042aa8dc9080e099c2e983b51b7213fc60d80f1007a01742bc8529084a20722e9cdc907a617d43668237036a0274498883512511556006800b001207fc48a82dd0ece1bcc6778c7d0a062a82203c94b001a002c004803109c207fc48a86cb11020b743b386f30d922d546ff8c730d9a08dc04e85f507a6155441d879b12521fdc1da850709fe20a420380f08aab06d45f985d289c3185c57841ff83fe2d1c69f40f98a12203204ec5bd0d9a03e404e43018d8e37fa07cc7a710520c042708009001600342de86cb110200c46e986011b921354078409d8012002c00685bd0f4e20a404e82e31c12245204ec7a710520c04270809d0996003400580090062331c07d80f90aaa04cc4328adb030d1e9e18084e10012002c00684cb0b7a1b2c44080370062137426c8dc9101a03c22aac09d0996003400580090062331c07c80a517610c061808dc90b7a0034005800900621b3436486c70d9608dc5aa8dff11020f4c26a84dd01e220a430088750e6a0d245d243018d220c0404e85bd0996002c0068009006e00c4374879f1b02327a180c6910b7a027418088751bba327a180c00d001600242de88210d922d5434883750aaa31cc36686c7060208da2aac00d00160024018861b0aa90c061fd8dfe813b16f4265800b001a002401b8031198e252c43c87fb1102133426784d301e23724414880d002a1e9c07d830102ca0604366809d0d9221d411b83b50d8e31cc12c89311bfe0aac2bf873506921f0c61a83848f4f002c004800d0b7a21e43fd888109a61e9a430c57f171d203630a8cdc8ff71b2c2de47a790520b8c48c47a18d96))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28843a68a270e460ed450e8a170cae17b4376809d8d96285201fc6c9076a287450b8dab007e27fc36386cb144e285404e87230eb21d6c51083890b3502760ed86c7144e1b241da8a170d9628542bf86cd007e36ac02d86fb158e1bf42af809d0c6e0c3446589d1049e07d440b87e105e9076e01f86c90de2097201fcdab0d9228741da8a1b04ba01e433e867113a227a450c803f0d8e1b2c3668a27168a0edc61189b7043224241f5886d12ba1f5c28782e317361bcc4be87590082288440983c9088631da01fc671143201e44e8867d07da287421c85e10c36185451088d30d9a27a44be8259112e249c4db808304322e6c15588b10fb21f5c18883130f8e1fbc3bc81db195200fa378c04713fe25f41da8a17143a1b1c36586cd144e28544db808307a615fc2138d9912ba20ec41e82e30f361f7449484bf1196132c05780fb030214944f446ef800e2862376c459171634f22ffc74309b217fa374c6730cea003206dc07301b517ee22684ae8ad3028c09e84ac8acb09642fd81d686e3372c3ac8afc86df01cc03a836e8547216430d82e105461bcc2818d7c85471b2c3ad87591e66289c36486cd0a0629b400486f916423382123c75b0e9a28642ba8a26839f1c545214189941a322c508409d97b615940e786f90e9a1c8c37680790a6a308c0c48e3b1d6a091c36289e91432285c04e895c848f38ec4a989a1133e265c04ec173013a16a20c4cbdb0aca073c3a68c230eb21c8c37680790a6a06244cd89a91342267c4cb899d135e133412389251a7a264c36b8c62848f21b44388b3b178212e467585a9015e32d44cc41898d921b345ed8565039e1d343ac87230dda14d4362818882b30c24182815906e106261758c2313d2285c51089b7142a289c50e82a30f3e2184123861b0082143c0d580af01f6062413743c38cae34f20e7cbdb0aca01e437881cf0de22f6c2b280790dda1b2c36683c31aa22f6c2b280790ad2381c5ed856500f21b144a98d090d8e26ba1e1c6f117b6159403c86ed0e8e1b2c3668bdd0d921b1c2b483c31d661bbc492886d16761b1437489a48de32f6c2b280790dda1d1c36586cd133627a450c8a17136e1bc45ee86c90d8e232c5138b3b0f4f21b449246f1942a38ec4ae86f117050d9e1b4836700191e7e4ff8a17143228541c48d1717222cca3b0c6c7144d1d1e5ed86dd0e8e286450b85750ae62c5c51347478d8e1d1a01bc74b006d1d1e5ed856500f21d1c7594037890600da3a3cbdb0aca01e43778575039d1bbe362899e8ddb2f6c58085648dd326645b7899c8d4b15441da469d94da27f44e5899117362792108c211061119ee4de890513ad00560ce80151aa50f861f084098772102233cc3c1152e01aa238c471146a25b426e8a0e8ab7029c2ad84ac8ca70cc468f462394c6292c2ba8a3c8ba707140cb45bd86b20c120dcca7f146a1554522406d8ca629da035c06b00d901be16c8c1b1bce06e2036c06f00da00320f8ca7f12da29144e389e1146a15fc5e789048323185c28386cd008a06440f845af8cf619e4006459f8afe291a2cbc0ab12ca134c516455d93b627cc4e08b5b12cd14de2fd898e893702942808cae88ab2234570889087c715fc5a0888c87bb36e417643db85962b645d08d70875b27f401289ec862b1c2c11d870e859f135c2d4429b8afe2d7a11bc57f1ca50796361899282270b743b486f282133b7477d80a5062a36b2067c6c3147902ae51689f118962762004c0090b96375402d8ce9093602ac0e680430dfa1b843df40ab8b96375402d849b00a21ba43df40098b9602ac6ea809f019e00240d0827d0dca1bf2067cce907720f742548ba1019e073402186fd0dc2103a067c3b900a2103c37686fc815733a403c827f0506325425684af00a22e842b183b91622068437680091a7201cc08f80ce80f30c9c57b875b0eba1d343ac80ab001e004408485cb046e01e404f86cb04fe229c16780510dda1bbc02d84af1c2a0f040898d3901b701d41b84079846e0d0457b80db0212172c30787590e9a1d743ad872300f21b3436581e50535042636581090d9228ba14dca39145228ac6118e3b142a14dc1728b0b1055042657b875b0e9a183c61180ab0eb21d7403c832701b608dc1a0810914ae25c45318bff09b21c8c04f827f059e1bbc4e584ad0a6a2ef211bc0ab001e0c9c5848091179a229a084cc2301161c8c17882370d9a38ec0848a3b12c626f45e7888c821304244b08a171a1226ea11bc011001e1c8c04f8ba704fe229c17082cf0dde016c1128323095a0e7c07f81130a6a0dc403a842f0c6a1cb411b829b12d607fc4e2429b8d1621ac43987e70f0e0a6c28e8980853718ec6548964846f25a44e181ff89b22ef2084c88d10da21ac4388b3b0fce2f0425b84b902122f4450e86d7136d04266a0853718561e5428e851b0b52115408483a502e61ee44b587f91a2e0f6a055c0ab1ae107960f28c231c760a6c0ff89cb144e29241d6897083ff07fc11b429b92c626f45e780e6846f285c51089b717a2195c2aa41ff8786342434e41e592ce29b45178a1d1382342452640ab95ee01e41938099117a02ac5d08225144902ae2cb8193044a02ac09d86e504fd02ae05588a68133153c5ed4079864e1bf419382e304fe02846738bdb013203c413e8193044a1d743a686cd03ca01c410a800900ba) (ReplayFast.packedGroup 6 0x182601286c901c616ba2efc76717850c0e1708507014a2f846048303050116be67c86bb05b5165e2d785de8b23265c1a489ae8acf26f435e89b88abf38c4071c0e3000112461708a9481cb04e4116827b0675038e0718b5101ca31ac3718c9481cb2d4437184da81c7183c07189a70d86296a071c0e3003a29743078f0a81c7157c37185670abe1d6c391854f128e183c00e80250952325470f8111022e32040c386c901c61b3407286cb17a6329429485711a1a21b45c4863b1cc5039631d849081c73254307854f0952387c64080e301ca157c3ad8117128e04440c386cd0d96358a2b3c0251bf1157e5a88bda8a8716b45c88b7c8497092c0e8453f8b96265c4b989af18c613e61a48c5a89031f9c59e447d9d4e29aa221c57517950dc620c8dc6803b1b3400e40cf8d86268204ec3d31df10076293809d003a185c30a804708fa1b2c07e837108861d6424086c71e3615fc067409d8a4e13e42668443003a185430b89ff142e25f44db89e9013a0f4c6cc8cff107627443cd87b70ddd149e5a3800089f3133400e8609143a185452c847d0c2e011c36580fd1e0d11f623e875909cb378c000447d89ca00743048f0709ca079400e84e50c2e13e400e861509ca11f4365852712a6109c4ce45278d86139600e86150c12185c4c28a0714b226fc4b286cb084e28b2266c49f0001120651686c31bc626721b8c6cb003a1854240800106e200743048617099a26144ec8a2d137e27c477a8a58899b133400e86091e1207943ac801d0c2e1824000837109ca0f4c6cc84f98d8625ca067c0cf133d139641e87dd10761e6c4968ae30b291336361899c8903281c23ec6c31331110e00e86090eb20fae5a883b486e31d641b886fc82af27944b8815713f90ede6ec899c866b01cc038868e812b025403541c98392272a033c0670d8626744cb8b5b12a504f61a78e9e803b1d6437d801d0ac2000200ec7590df61bf409e805d19c20cd46e5822b003a0dee2ac800084bb330c51e401d8eb21aa432786cd0d8e0e4c36586c917ea00742b38c230a061bcc15088590e2621b443987d70f0e09743d0806703921b0c4a989970d2a267212ecf09048e2ad44b986c31309091e4c982378d8626fa00ec6c90eb22d4400e41f789fe0002096c327054e0c24048812d01e105a64c486431309042e2bf8c8681c315cc11b40cb8b5205a42d340838c9e014e3188a70800337a46d5825d0ce2020c360805313e20004503825d1b5601e44ec80cb14961d2c3648a59076a28f407086c714c6188c57c886d10e21f5c59d8bc10216259428786cd1b46186c3658041076e13345f28bd71855042e36084e5048d000604186c10216000412e8dab0196020c360874b0ce2292a000c0830d8200043638a628217014c4f840019b56020c36083eb147a34046d580830d820fac12e8079088632ec4f880cb0d960edc267865d13b224dc47788a5149639142418b31062221b4435887110e614fc2a18b3b0fc22f043c383cd0b5a05ac565800106f61e3a000c2f705ea319c08587b90f7600040fb877a87d7020c36080cb0d960edc26783ea8887020c36583b7099e1b046d580cb1b3a28f41f5c59b0d922962188c67f190d0ae605c82b116fa2e1c61740a1814231d2127c52713cd08de3a58bbc8197020c36080cb14b908c63638a7a8197020c36086b714be36ac12e80cb0eb208c411b86150d9630a4127891b12c9093e36086b714be1b3403c80d30cfa165a123c9f119761cdc48e423781061b045038231149636ac12e86b714be01e44ec86c70d961b243668a63076e29644df834f0cc219f439b89f0846336ac6a1825c83b72104326410786623452041ca83007f288c364803e80a736ac33e825c807f288c01f8a1f076a287408380531442076c1188a1912fa17bc36386cb0d9a289c61180830e66377a118c8a31b55076e51180531442041c4be8a1d007e287c4f48231136e0d5441e87dd03b61d82118c6cd1445086623a803c83b725f44db80830a49014e6d580530d9a041c0ed825d05ba34c437841db84ba27a4083897d136e0aac50e80830d9628541da8a17007e01e44e88219172e1f5c43686c7144e08c42bf871280a71b2c01f8a1f076a285c2658a15020e25f450e805313fe17d41e982370ec1014e08383b5142e2874284850f09f22864366895d00a625f2083c3b5142e287401f8dab04ba0b8403c86cd136e041c30b87590d8e1bcc51382310d96093c6a18a1518462864389886d1676232c0be8bfc82ab00dc0b985150b59041e5108bc5007f00fc6d54053810626dc15889b712ba28545a68b8702f900fe01f8da10e9a1d645138a2100a6195c3648a1c80a7014c3ac8a210d92286c2f18a1c80a71d6c50c875d13d21d64510874d144e1c8c01f8897124e237c0ed847d0902097403c8df713a214d4029886d10d62e243f38a1b0d920ed450e8591142e091c3de851d0572041c08283a502a90ae6123851a83b71d744f4875914421d34513875b0e4600fc188899b0d92076c3ad8a190eba27a43ac8a210e9a289c391803f076a287450b82470e1621b4437887110e62e243d58bc10f0e173c34b81ab04a609644be8b9f12ba0ae460389d10a6a3732188ca1900f233846fb89d10a6a014c43788710f562f0434b825912fa1b2c50a889d1c761b2460183b50acd076e364875913fe)) (q (ReplayFast.packedGroup 6 0x174256806b027606844e685b11dfe0a5413e850b035608ac0a681ea872b0f4c26e8c18840b00944fe80a70aa212b426384cb0a0e140c4f789590956279a09dc287004a27f41ca8325040a044409d8306872b1114304885719e10816143832500ba33a46ed820512b225e4285839501722a32304c3bd13ce35cc4f842fd9cca0bf4304463d8bb22424387864b06823994304c4250a9a14c42eb81188be327f43a387cb0e821c4c03c83928b630a841718eff12b10db64cb870713521cd41b6453f94c21c9c52e420b9a96082c0758ab110da18f45c48a651dd626220a5c14b13090db64cb89a513260db429f45af8e822dfc43687d705220a3c1a489771ab5131602e8dad0b7211242544493909234f216dca5905b6281c53185f11495079e3b284ff0de5001637a86b31cf6131437a86b31cf61b2c37a86b31cf623b436380050eca16c42d78e3915d6124c6eb40058dea1acc73d88ed000a34cc3638aeb01a616bc71c876b0d96079c6eb85b109271b342068e0c83cf185424a85090d621bcc0f3813688130b7c354435f87be1022002c6f5000a1c72131c2cd19cd0016002878e82d30164249844d199900161f685af1c721dd437a83d30d9a3834002835f004a2bac60986f710da2e246cc81690c9a16c4206860910fa35cc13146f78b5e38e437a802515d61cac3b583b516e61c3c2d88571190a15146528528800b1bd43668e0d0eea00140b48427098b21f435d8262800b00142d886f50d9a38343ba83d311da2ddc43e8bad167621b437b85af1c72304c395888c800b1bd43668e0d0eea0f4c2d78e3909aa1d0c2628005167621b43e186f78d8e2baa262c5790ae613122d7cdbb00021bd43598e7b11da0b742d78d330cf3140c69845af91da1bd43598e7b00021b2c6eb83ed0f3e21f426e86f50d6639ec33c86f70ed61dec59d886d0d8e2bac2d7870a8f3f1b3414286170ddd1dee37a86b31cf61b2c6eb867916661dd233cc6f50d6639ec3bd86790b611dee37a86b31cf61dec57585790f1f1b2c6eb477b8dea1acc3638e7a8cf31aec33c47759be61dae37a86b30d9239ea3b0c01d18d91c565c6801e8cf31b2400086f504c623b427f8023008605a43668e0d10fa29643b386cb1bae109c6998615092a03e45b1858188e61a9a131c6dd0dea39ec13182e31b75098e37a8e7b000223b437a85070d921b343638aeb0b021d945bb82630de6178443145818d96375c47686c90d8e0b6c37a8aeb0d9a296428385b10e52227c43687d71712160401187151826198469945818dea383452c88ed0b0205a453a81b51a622c4c4f845818e3a1dac33c85811c62374c36687608ed736ec636898f0cf216047188ebd1c1a0acc73d8dd30ec31bbc00046798ec2263c33c89fa8ec305a435d89f10cf30b041558e7b0d9a38322f8c3c5145916062c08e0d0cf221f42f881688cf31604706898f12de17c616286cd1cf516062c0898f056225ba2c0c169056221f2225c1a1050511062d385a9088224fa1bac581069a1c3a043c6c9010d0ade32b8735056d0a16283883684df14ec2b98bbb000d021e363808684c713fc0118dd3008e0a12043c9d9010e007435d89e2810f27944ed89df1af6195c4f1826313aa1b346498b510eb6275c6ce89cd13b626c404387610d96112c4ab42639af6278c6498ddd13ca35ec4f1826f13ae27341ba89db0cf221b459d89df0cae1b3436589b1010e274c131817d12ad09be6c08c9284c73afc36389db139a27941ba876113aa1dac4eb801d0cf221b45c489df0cae27641318b35079206ac365876b05d6276c2f880410a1e186c2078d3900ea09ba3b5c9cd13b62ddc4ef86c713ca0dd432b876b13c61b343ad82610d962f744368b890be11dae37a8b771d7d1d861da84f90ec23c0c19dc50709220bac64c854f09b6325462b80e50676053411581f3008232923b0c5071b3a008c75f44f986060ed215bc2b709f119e62ba86788eb32c14000438b869a2eba1bac3750716367c39a801d13bd0e663a583988e9b1d2c45b42f19ba61daa033c2f100cd1d1e3838b7e8b9312d42e4454389b2150a188c73706211c565bb87a08dfb00943ba46af804a2ed22ffc40d0bfd1a063a486ae87b31cdc57c400b89ce002a0a2c6c907b104863408630813f1b740a2406b813e01aa04dc09b00d5046608c806a81230244035408b811601aa008c01102410476008811c819b0044066400f801e0482378c2bf1a151ade5218a470e4e29222cdc4dd0b3519e63858e4f183918060b7896a81bf037c4fd40e189b203822e4ce5715da12e459980b912b5142e478895912f20ac44d9421182a23b3a09dc02503c6084476940f182762e842a7809f044a03c20b7c16f00011246051855109590a1636582e903021804285828482df1adc28380a5095e172436686ef02de029417185071222339c24881a300d60eec2b4805c82df141c007801102de2f8422686788ddf011c36580fc871b02941c642a5836a0a942f48cb284db0c6c45786a304da0e822e4cf050b911b066a683b48d7b21ac38745c994f2172435bcf131351172628786b701a2172235bcde30b911aa60528d068cff038c0128aea8c130094071860915d5197632e8a4c8c9b157c30b800109fe1d94379800105d60b84326465d98ba295a326c4c7190a151454545df8c2e177a307c1710b59) (ReplayFast.packedGroup 6 0x25345248c230486001c22b816b02e6206c32d86590245082e7408157800201440ae801d1502055c71081bf85d602946738be106060676257856909f5055e0ce820b0cfe055a0cec19d037e0674126801d00a2057454082eb095a12bc226856b0ad21afc13f89ae849b007454081bf014a38820dfc01d150238840abc05102ba008c36586cd02ad0676028815d028a12b41268c57084a06fc4d780a700ba1b2417086cd033a103a126c14502ba12b4028801d15021afc4d780a7164a0bf4734871f1c49057636480010a06141c022805102ba0b9c137826909c2177c126819084df05740008ddd1c790576000850702ba26bc36683008487295c5248c23000e2e44121415d800205743718de282bb295c000850712e227f40b9824b14da140c509849f1136132c0288a8104de29240a284111bf61b344e58ced02ba27944178b2505ae15c4121441195021b3402886170002140c283804505c23a1452b84cb093e226c509824b12e227f40b98a6d04de29240a284f3139619fc67689e505ae0bf447e8b14860329b44b889cb0996295c24f84f30a06226c509841110561fac23589fd049605cc35f8b4b1502279400e8dfb048615c41808c2288d7337c35f8ddd150110461e9877f17590ff647f88b30eed0cfe39383198d8e2532178c649128109963b18aee828b0094531814514f60ff40004145804a05120cec025003a0144281802317d627f452b82651502185c4e586cb14720bc44b884d901720ab4676817313ca2c944d7831906820cfc64084af077204640ce8f1d03e606ac01c87d50521103e30b8303008a3a12203c05105c221621fec54f1c090f76216810f0df909261ab8249084a0c7a1d4c797007a14a21bdce7514fe39dc3b88de31d290d8e2a281170b1a14b2054c013015104e6116813900b90d8633a863304063892080c1010a39073e12e857f039d0d762848112865f25ac4fb89c516b628ca192c3fd01ed0b561e4840e80a3298c78686c90d960d74028800084db029467384af077a0c920c0c2e3076a0f740528b4319cd01460c085030d9a09b45368051003a01e475d8009061a3c7a0abc9711472272c4fe8a57184617fc0ab8079150109b616e8a63030200042818d3114f619f4702418184da25c450986cb13221b2453685f50d9a0602136c6cd00021bbc78d426b895a12a405188f884972fac00e8eba8487295c53d8ebb10fd051600e835c80a326440288a1300021b2453685f5028a1b3437789710d960602105c01d1e3105164d7814514f606fe00e8cd4828b051453141819472137451c89cb01720f4c71b405180a21d9453d8a630eb63812028ca6300a2185453d814599ae26bc09bc6711c0903be28482dd18021a8c18d826d0f16235418485bd0302366c67b800d0a8a0a72028c50900a2044c78d40a98c6618dc237842e80a304dc28486cd0d9203bc245848f0de6015c3638051076a32142638545077202a420084070ab609dc13c806b00ba03ac6278c6b1e3a092c5ea40eb981e1a32054c6cd1bf602a442c8325028a152c00640518a121b2c36686c901de122c24786f300ae1b1c0758dfb0152216419280510a961a340df86311276103a075c0570d8e1d0428486cb0d9a1b2437982a101d618046d989c51316299c5218a33017222340da8a0a81d7015c36385090d961b24077848b0de6082c32780eb040a06fc318893b081e1afc0288d8284171b1c02b87410d9a1b240778479041627b44c08a3f065e09642f7884c8417015c36387410d961b240778479041627ec4c78a6b146e09642f7816e8417015c28486cb0d9a1b2437982a10d7e0db417180570d8e371470788510afe02e42d7416f89261a5a09bcd81000103ce182836306c20032077c5090de6015c36380f30b721704629841308220ea436480ef0d9611ac23981371dba05bc10585591599082e3668741041609aa079c5090de6090c021805101e6170c16a86c906f6015c363856c84172164318820a8adb09ac42c84078d7e0db2121c509184203be28486c90d961efa02bc6150eca125420385b10a1218543b286f3092a015c66c85b901e605e461088010019015e07786150eca125400e86c9076a15b402b824281df16c428486150eca1bcc24a8581095e03bc67145818eca185436586c90b62142437984950d8e0ee41de858101f203bc07984c71bd617042f8807500e2168a2f8c6a70d0e10bc358868f044618da2c0c58119b516c624a87650c2a142402186c90d9604da2c2c0b701661dda0abc97109b2055a118c6c9046107fe2b981fe8aa302bc07f809487170e2c570858481d71b2407544ab8c02290c5288a33135227146fe817c875b380c3f842998172091626e8454846303ac11886c70eae29b2118c0eb046108161228a6a83c705140f1852d0a6211b40064145822e2aea09dc5730af20eb2094cbbf078502b60568287028a21b409d8128828b0ed401289fd028a2d4400e80790e4619da0a2c02513fa0ed42f8863d0e463abc3658d3b0b12051209dc02513fa0ed459d813b190a27bc2bc8205152622b44ac413b876a04ec2a7829913f5081614383b513e6279c1ca895909f21bba09dcb3b13e600944fe83b51b6a256409d85710af227bc68082051a4e279a102cd190eca34ea09dcb3b040a2e243eb8287004a27f44ac80b9072a279c1de85030772))) (q (q (ReplayFast.packedGroup 6 0x69c4e4801d138a07945968733114626f20f2c6cd137e079436681a7139207dc33889bc83ef1b340d389c9003a1b2c4dc86c700a226ec2bf86c903c63bb44368b3b191a169400389b5046e264c00081238d9a069c4e4801d191a1b2c004c0090a060cdc6708ba116410026281800881330cac04c812283c71b340d389c900f2091a0dfc57700b9069e36685408323177c01182e704d219d4281819082f312c42568503194903ee07d86e882df2ddc6e9805681f7011c07d876082bf15141da40fb82f21d9428682e31dba03ec34d815f0b81057626584d117c22362099cdef0c0e261206cc0051045026e3918de280ff26f44d9874b0e86271400e89c880fb3b9c536402f950a29dc534898d14fe271c32b81b5069e36a2016c31b034d00ae1ab8305047a0e5a014c32704c5000e01480030d9223ca001c02900061b2c47140038006241c36388ff005600b2001c02d000623fc015c5e511dd000e017800311ce00ac2bf84bf10362af404d88fb003a240c35d88ee805b000c473802d005600bc03e88ff01b220d425f4003800600a603e88fe8007000c2e5807f005223ec06e89030c9223ba06ec75b07d500a61da8545003a240c0148efb0d7e2332014c3b50d9a23440f382a1098e025c25a802d005200ac46280f301ba236a079c765076a151426384ff092a336414e813316c6333203fc5cb076a00944838003005a00bc475857900fe206c40f8b3b157a1f744368b2711ee026c47d801d120603cc39488c5166213641a08c69004a241c016802b005e2f8c14a88cd05fa021a079c5070d9a234441b8b7311ad026e016802f0ba901fe012890711d615e4015802f097d000e2e5802d005600bc2f0807d11fe174441d879b00fe23ec30a88db0136237c07988e7004a000c4838c8511d613542bc84bc81e701f447f802f005a17842e8883b0f3600ac25f80d98afe1b1c028407f91de01fc466807d11fe036447586490ce2240a06cc02f005a17842e8883b0f361e1403f88cd00fa23fc2e5802b01b21eb425f84d90ae6231436088e681031ccc385407f80fa23fc2f085cb005a00ac01788ef0ba220ec41e87850f361f2404088fb00fe186c06c88eb0d8e241c32489030eb60fac473857f097d036646d84d51859026e25a84cf097501fe477802900fd020647780290c2e01fe46482a518d101f635a88ee80f70da418282090e062e84000406380e201cc079815880c32bbc000404d810e013443687d70d7e084202fc59f146d013654e85670e15012e404841c8093012c024804d00be0184031815d121e05bc4a281e30136252403f892f076a07dc03d89230c360934178407b80fe24bc0b7894503c60ed40fb8c850762131c04b81bf053624ac02f80610096018c024804d188601ec03e808107a613741fa88050f46036405c830283ef05bc4a281e300fe026c4a486db037e0a6c495820b00be0184025806300920134621815d121e24cc23584d90ffe20ac573889f0c9e195c4a085df067e247a03fc1bf053624ac105816f128a01f4040807f126611ac2a1830280ff05bc4a281f700fd09360b7894502ba0934487407f82de2514363894d00fe0574487826b124e0a8c4a0824d83ce0b84126407f82de25140ae890f0bc2185c03f426b82de251418181bf053624ac269816f128a1b1c4a6820b01721b1422a89130692044c48f41bf921600040b78945063205bc4a2850702ba243c04d826b05ae25043b281bf04990b5e04d8411129109ae135816f128a141c0ae890f05d61bcc71f85e100ff01fc4a0426b83c605bc4a2815d121e24bc27c824d9226093404dc1e302de25140ae890f00020b5c4978d9d01c6153c203890b09f23264283833b1b96325413587d10135101e14d892b02de251416b892f00022d443ad89331b3a247c36d833f881a0c0a16bc16f128a00744a082a380be01840258063009201340f18c43067e253403f85e3126d01fe14d892b0416017c030804b00c6012402681e3188601fc0408406853705bc3658944841705bc4a2820b00be01840258063009201340f18c4302de251416b8949003a2504151891f067e2534399893302ba243c38289230bda195c6ce892f05363604493433f82de1b1c4a242d782de251416b89330e520c6216bc16f128a057448782d7123e0cfc4a0861705ce079c00042f185e21e4a239c557198111ae2b985790db511360528911034637aa0b7c6b5126d057649b816f02b909be1f9800082df0c640b7893304de252400e89410e66017c030804b00c6012402681e3188609bc4a4801d1282195c2f78cb110962e245c9830282df082c363894d04de25243ad81e307d624bc02f80610096018c024804d188600744a086570bde01fc040816f0e6a228c48f44118c9224da203c65702dd09be025804d00be0184031804904dd0c0e366891686030ee425442d78e560c62151c735063109be35d8792849b1afc4a442438cde18ca0f1c1e3126d082e365892a83c71b240aec6b51289055e0618094828b13f4591413780ba36b459041238222078a028c00114c63c34531805114f604dc0914051824613fc02887650c2e101c37941238d92298c3658a6d0002055c6fd8a7b02ba01440ea85e304160a8c6ee8a130246051426d8ca50a5214c462b890102222b1447c8118824728e41e98a7b14ae120c26a89fd120e) (ReplayFast.packedGroup 6 0xed45a886c70e7e1b34281804c8047001436586c9076a01fc36380510d9a038c015815f0e7e092c0b48023022e28dc52a8e5b131e04f44b784d9009a29ac50885f501b104f601186cd1ba61bbc72f411781c6001436386c90d9600ac0af873f049605a401183b500fe014436687291456260c62f81f7107a1f7408b8709027a258c1428dd30bc20b6c3cf80ce827b02e41588292822f07dc55e886f0d9200ac0af80050d8e01443948a4f0cba2934071873f076a36e412582670a9a1a94391807f0e2604f41a080871aae045c18e818483ef001436380510e521b24015815f01c61cfc12581690046260c52686cd0b1e17a4525416981c6001436386c90056057c39f83b51b72092c133854d0e461b9c2818bf48057038c00287230d920ed4363802b17d61d042638c8509fe19346358e1f00ae045c65285290b1200346368bb302d21a24100825f029a1bcc13c8277045d012602483fc83cb01246124003800601242c241d18006012422041cb8092000c1b841c980920c2a065c003019506fe024800307e1005e0248003002d06ee02487528303000c024839882ff000c024874c82f3000c0248aca82eb000c02485aa82df000c0248aac828f000c0248d248277000c024866a8273000c0a3412b800605d2091c003183d04660018772822b000c0248a9a82230124001879c821b000c024877c81f701243cc404f8092013a07cc0490ef103ce024879081bb012462040ad800601240fc4085809206ea015c0050e461b241da802b095212b470f814d0de60b741748c808057038c00287230d961b241da86c709fe1b9c281873f00562434296853111fa31ec34786a680571b2c36483b5000a1c8c07184ff0dce140c363873f015a12c428386eb0d9a2f1c0428c8101ba045c18d802b001a0e84133805d083e122422740dd8d961b241da80050e46038c27f86e70a061b1c39f80ad09623b7c7398c7b066a1a9a06cca6b146e284467c896f01720942056cca507521e5c294846704321a9a042c12f0222043409583a104820dca002c6c9076a0014642815f015a387c27f84c701ba1b1c36683650eda19340798057194a0214294857101b103ce05686c9000a037471840ad800a019c364815f1cf20ed427f84c70d8e02b42ad85d70d5e01ac212805d034203ac62740ad800a1b2406e8c6c81471b240af8e79076a0d8c006820f00ce131c06e86c70bae1abc64e854b049218cc21281cb027203ac04840678d961b241da84ff00ce2ddc30b81e701e60b8466740678d920ed4642806702de03ec65140678d961b241da8c8502be39e466d804301f232943cb80278dd218c2002c6c90d96009c03383b50a06028c08a840b0d921b2c013800500ce02b436383b50302140c05181150d9a0f9408c8098815b03f4056411980fe1b2436586c700a20ed4013800500ce060428180a3022a1b341f2840d0809026635d896480cf001436586c9076a009c28180a300fe1b1c02886cd023231b400e8099010e0e4c19d8da510da1f5c0334119800a1b2c36483b5004e140c05186c700a21b343b0811901320e4c6d2836d010e1b34364886d0fae3c243618da281331b241da8099037d04666c186bf080100160028d9d18d9001636483b5004e140c051806f0009028e2a68b20800b1b1c0288d9d0d921b2c1da80270a060b746988dc5187215e40c08b07000a1b3408c808701460cf4530853714f1028e03f86c700a2028c43687d71dfe0ac41e841198d920ed428182dd1a620c6c60081c911aa1e2c6dc84a7061206841ee811881471b1c02885790d9a1b24776889f1802193c3c58632800b001405140fd93de04ec4f540a3804e157c07186cb0d920ed428186c70d9a01365308e5d03020f9416e8d30804f1b2c36483b50d9a048c0bf802703ca19cc1f4804d00b6125c05183a9052e18dc70e8ea1032a089c1118179008e31b407e8283077e22e403541798c2e1ac437281ea82372e2c6b940a3804e07943178ca5085a05fc339804d00b6125c33a81230d920ed405184af18da1b241da86cd00d606840cb81d105c2103a051c6e30dce1bac3588229045609f4636404d82fe009c0f286e90c9e048c36586c9076a01fc36380510d9a36e43cb8425194a18bc0bc805d023616fc0518e290ae2021c0268905133a26644d281a710d907960138631004e05fc0f28e250d920ed463d8ca511ca1b8c37386a683cb18c43198c7b04461ab437086aa804f048c0fb81e5004d07de365812310650796091807f0d8e014436586c90af200145358a61142233e453987b309aa179c1288ddf051614ba0f1c9e7081a256a0d3cb8916760e546b9896482ff048c71881230d921b1c61c86cb1b8a01440c484d5076a01fc0d3817f0a0e2c1c20680b91a32072475f834f124239441e982fe83931b240e484250d5d072636386cb0d920c7c1ab83591daa00320d3c6c700a215e436483b500fe1b3429a854d034e007c0438b7f1ac20c7a0d3c86d10e22cec5e08b7914ce0e54300417f8d961b241da86c70952328c6528e9a82471b241da801d01c6153c5a886e309b63294357407f8d8e014436686c9191a069c4e4801d138a195c0f1808703ca0ed46ce80e301ba153c5a8807f163a1b8c43984db18ae1e1c1d5817f0246231c653417f810e36740bf807f003a264c0e4833b061d079636380510d9a)) (q (ReplayFast.packedGroup 6 0x308c03f80510d92007c5268a0500561c2c4368b3b005b0e5402a879f12c500ae36380050d96008c611807f00a21b34364864f0cba00ac59d886d0cf61c3c18d8d930c960d0446a83070d120244211863080572814526839500aa258c0c886ee803f1d9c16e86c7000a00243658023184601fc02886cd0d92007c5358a090a761354015802d105a21ac2d48b3100fa0594390402d8c9e1b240048a6b007637ca015c02d0055007e36380050d96008c611807f00a2007c385886d167624b40be895b005b1e7c000401f8ece0b74363800500121b2c0118c2300fe0144364864f005a2844199853b0076205c416886b02fa007c598895b010e0d04746831b07360e2467d403b8a761b1c00286cb0046308c240402d8ece0b7436380050d96008c611807f00a224b4330881706820d3c3f38087153e00b4457831b01fe0c142908193044a320c10a401d8d8e001400486cb0046308c03f80510d9226b44d089a51ce214ec00e803b133224b440b8b3b0fce21b428d8443113e105445f89a680771a4429d83ed1ba6254c05c817d09b2205c59d855508aa31943f3882f0cd20d4c086851b1272203c6c3401d9b06002600086cd003a018436386cb000a008c61180510d92092c3a3886d0fae00ec03c80a300ce0024067c4c11455019e2ae8a2e801321b459d8067003a1f5c03c80870d9a1b2c051832f10e61e1c5c486c700460014611807f00a2002432b80cf0bda036422c895f0e060ab41868c4c81bf09ec13b81f281b321c45e0886d0a6a069c068c03712bd033e0f18a00814736d46f08ce88013007401186cb0d9a0022033c00500fe1b2c36489eb13da27cc003817d13ce256428180d11bc500ee03086c700a201fc01d834900ce164201dc023007626843618a4a8077018401d899700cf1b0c4f8403b8d923c24363805100fe018403386cd003a1b2c002802318461b24125874710da1f5c34a84ab167624b4051850300760db44cf895313460bac020861b025222646a3403b8a061b343658005004612ac03f86c700a21b243618847007631840d582eb0082186c40a8d468147281c3618e3280cf1b2c1db4065862e35fa030c75d00c1008e011800080bf04640794057822203ca01dca5913e2261415b89a28047008c3b2801d000a01fc36380510d961b34364805f0212019c0328a6b145e28fc4b380b90076015c4f98d5b14121cac122403b8d92008c02f806700ca261c03f87650212259c15886cb145e02e40028a3f09fe1b1c028811301b2185446a8a09012e137401d8cbd11210196011805f00ce007427f8065022618540518a070d762842051c02300be019c03282dd01b209f43c5819900fe028c0da84ff022617843b28109003a1b2c0678a2d146e257c01d82b103b21f0456786430b9e204451840d989fe156c0118765000a1b1c3658de7065a11cc262817b07221a642d140cf80fe121c1e981b50172137467240a38046017c033801d130a1aec4c740678c2e0b840f3406580461d9402f8109003a001403f86c700a21b2c02b806512f225fc4c0898f12f625441a4872b0531019601180570eca017c084807f0d9601945168965084e281a032c6c90046015c366876500be042400e86cb0d76037a02fc7610047360463680230d8e36043a086c900a21b34365800500ce2dfc43687d700fe34646e2805f1b6a019202fc0230d8e36043a086c900a21b34365800500ce2dfc43687d71a32371403f805f00cb1a54583405f8aae13fc366844d05c61bbc1368ac88047008c1738d810296008c6c082dd0d92360c150807f0d9637141748b070172017c194807f000a1b1c02881b505221f5c361886d147a0f0c52e405f8d8e3c9c028402b941228bc51f8967017213742aa402389fe1da43798023005607542f08d810d8e014436486210a7e1b1c6c080050d921b2c028806700fe11f40da805f00ca1aec10240659da2173a02fc07f1b021b1c0ea876900a20d3c04380ef0d86360a015c02309fe1da4379802b0d8e01446c080651b021b2c363807f036a014400280670bc2369a015c6c91b020ca2011cd81029613fc3b486f30bc21b1c0028d8100a21b2c3648e4d004600ac033805f1911019e0e78dc480bf1b1c0288d8100be019632b861080bf1b1c02884ff0ed239346c086f303121b2c6e285e10f1100ae535805f040a1ecc3c0806480471b1c02886c903121b2c6e280050d6e11f42bf86110e4e195c6a7896f089a31b2002c6c700a21b241da80050e46008c5a8802b09fe019c3a080a3019e0b9c06c86f2819f262c393898e814700ac36483b506ca008c0158067000a1c8c36586c9076a2d44363847d03aa038c7918741019e13fc263807f00a21b34379876d02260a8457985710e72028c393865702a21ecc3c140e38d920ed400287230056008c0338b510d8e1d0402880d906ba3c9c6c140d98d920ed41b2802a819f0d94618402b800a1c8c36483b500462d4436380510e7e092c0c8804d0056141c17482851ba6124402384a306c2053400684a902ee054c6378db8809b263c394898280571b241da80050e462d44363873f04960144015872912c6013450285031a62292c16e80ce809b01fc3658a2b0d92109c526402b8d8e001439186cb0d920ed45a8807f14d628dc72d896f036a00ac50885f5072a206c55e863880571b2400287230d96) (ReplayFast.packedGroup 6 0x20bc28e8ceb059e1e542d380ff140e05940b881230f1a098c4c284f7073a0c8c4df81b10dbe058455540378d6a00b452e804f0002003c2ac8a4b015a27c43a4808f09c601342898c29145a3a5c2b08ce10a6a1b7458d80370fce20b467582cf140e05943c6826309ee0e7436f40378d6a023c5168001001e1564271804d0a2630a459d84b9096e0e9422d87d71d2e013c05280d3149602b44f88ba10436158429a851d01fe319c19189d90f7a10f40a488a502de1e4c07987a9017e0abc0db8b96805b3a5c000804f014a1ad40078559149602b44f88749011e138c0268513185228b45d0821b0ac2338429a88a50d22382c531803714b601fc4ec8061062221b4435843b08a62cec3f384b70f7a0e94016404f8d6a00040078559149602b44f88749011e138c0268513185228b474b856119c214d44b2804f058607fc417882d105626fc3f38ae700da382c5318d2107b22762056c001001e156435a808f09c601342898c2914962e8410d8e970ac214d445286dd0a4e29743a280ad12ca2b4c0658a62815b00040078e970ac23384138408f8d6a0004007855914962e8410d85610a6a3a5c02685130dba023c52e80ad01b2038c53180e7014a161c6ae82c9140e10ac4c289bf0566028a073c6b5149629743a288a51d2e1b74000896511d2032e065806f130a13dc5ae40cb90a621745738bc1062a03a406540e395a63a5a06cc55915a6188a056c08f0002003c2ac80998dba02643688e6e81471d145d484e71089026674b86dd00021c1c048c7711bc5023e35a8001001e15645258e970ac233845d08535009a144c20a86911c16298c311872f0a4e27c401b8a5b00fe2764643886d10e21f5c5e0804f000202944ec86d918120a0c6d1822515862962027c04f149501fe35a8a4b0e5e01fc6b08be6806f1ad44f88a4b0e5e086c74b804d0002106420b803700fe1c9418a8d2106ea098c3f3879312ca23a441680e880ff1ad45258e97000221ac43887e71782147407f8323014a013e4b288e9173100de02684170d6a27c445286b313b200dc189804f03b5019e0b5817880c32764387890519760b244df40378d6a27644f88731190e21ac3f387e119762294026806105ea145c056400f9d2e35c402685130d6a1b7400086fb0e0637dc391830d066227c400785150a3201fc70b8cc912ca281c27682c300ce292c3118b6714ba10ac422803680cf1ad44ec8e970dba00045828d4314c610ac65d806680ff000412e8c29160a39ba007c6b51d2e1c0c1988d710dba003c0b08cbb0da639ba03ec505096501b636e8b1b0dbe1b5c542400f809a1ad474b8703066227c418686fb0e4635c44ec88a5082a003c5318c8700c221ac28b87e10fce0bd40fa80ad0c6e296a007c04d0a26003c35a8e970e060cc44f8830d0df61c8c6fb8d7113b21d445b38a4b0d6a297474b86dd082a000403683bb077a281c21584e700f22594052807d0dbe0a8416082af050226144df819f02ad01f6026885510ba1f845e082f70a2e2ea203cc17305862c64450406d9d2e1ad400084a90962113c26580a508f225940b982c3075a0e02007c6b51d2e0004381833113e20ce418686fb0e4637dc6b889d90dba03fc007801100d612b425884cb077a01847378b6708561b4c4df8161055e019e17b87e30dbd013635a841500020aec02680250a9e326429486fb0a620c342b8872301fe3a5c5318d71066201864ec89f119760bdc3d28c8680ab0d1c623404d8d6a28f2011c2310045012e4b284df145900ae2f083790265008e0368a70803f294c51a8eef0ae60094522401d8f7a072a004c17102d61ed4079400580120004636801d0a0e00240118005003d007636680230d8e0074365800907ca00ac36680230d8e0074365800901320f92015c02b0d8e01fc011801d00a21aec01dc9f1081a292a015c0090d96102a00fcce9014a06746da401d8d960074004840a803b002400e827318d9007600486c70d9600140118c2300fe0144364801d148e267c16e801f005628f433c8a3f1476280c3cf84d507a6179c4b08c19078a206c3278abd0bbe36644c0402b800a007450b8009011d007e0048005148e290c3248a3c803b0024011807f0d8e0144364801d003e00ac1028001007631140be86010096195c28389668077008c00486c70e7e00143658c2300a21b34364881716761f9c4368eed01ce0c6c6e7402b80460024363801f0e7e0b7400286cb184601fc02886c90e1621b459d802b14d62954496817d142225bc287803b000100ae363800500120144011801f0e7e1b2c611870b10da2cec03f802b09960004025817d1871012e00482dd10a200ee5f08e8d014a17ec564402b8d8e001400480510046007c39f86cb18461c2c4368b3b0056000467480a50a0e1c5c6da402d809e012a015c07f0d8e1b2c002802318462df4428401f85ba007c69885030001007e363800500121b2c0118c2300a21b2400f802b0e5229ac508892d10362af40168d7314c100b636386cb000a008c61186c900120144015872914d62844496881b157a01fc67c802d009a17d40da8638805b1b240c880008057002436386cb000a008c611807f00a21b2452a8a050056206c55e802d0cba00ec0c88e7d1e5100ee52683d31b320132016c0230d922934365857a805728140168a4c803f1b1c00286cb0046)))) (q (q (q (ReplayFast.packedGroup 6 0x29a420a80011bee35c408489e1068e213a024c00f131a1c740118a45002a29a400089c7036a01545d0805314ee382c6a18b4714fe294c02489f90a16013a029c0010e3a01545d0800f002a29a44c689c7082a01dc53f866d13f20204327865100a5020612c800f138e297c00a8a69015a171c3424077801e005453481b514be195c59a883d157a1f7443780770a4a27e203bc71d001e10540008107161e023c09e4055801e271c4c68a5f0e3a008c522801514d2000403b8a5300aa03044fc8b4714ee020455e886f04de168453f40c1801e0054534871d14be271c03b8a53036a008c52280010556013c53f8e0b14ee020441e87c90fba15947458199054e2782040c00f002a29a40da80ad082a030202ac00f002a29a438e8a5f131a271c03b8a5300b606d40568415000202944b682b100aa29fc7058a77010227e417780e7107a03065c988bf0181039e53489c7036a1f243ee86f11d1606646ac89e0810309bc38e4055801e005453481b5004629140568415000215d402a804f157a27e44378b4714ee195c0404077800215646a18107160a29dc4fc83fb14fd01565c9881901050126056800f00020bb45f08a0f099613d451a801f0139008e38e800f0002153c7558d710002003c7558b510e4610542a785290ae214c407f802514fe2784381830d066227e402a8c86802b003c00a80051d550076002826f1c69005636486d50002007400a84a50e3a003c51a802312da1b3c36b8a7f138e01dc6b78122802b1b5c38e800f146a008c4b6801d002a000407386130c1a14442ac804881cf1c74011801d002a039c08b85111a86189208bc00f146a008c4b689c70e3a007426580150002182c20184fd14ee12c46918a530a6a2e840a886f9148a03845e6827f071e27e2073c4e50e39008e00e80010a0e1c7400e80010a02141c27a8505099600540118d6f002a003c00e84cb0002141c27a85050a02007c01181170c1a1b3c53f87711bea1bfc186832701ce278208bca0f146a00044c686251c161b5c08b40238002029400785350ac22e846708113131a18947058b4714fe30f44fc802304c6271a011c3490045044e16f8e12803b01b4000811317c22e840528b1102320072089c005001e044c36a8a348227003c002896d00da005400084b50292236423885591a86041c3098a7713f2263415f82590dae271c0a989e106862d6c3eb87ef02260c34670833906fe123c3918ccc82270014089806c82a700040a6c5591ae1052636b806d02920c9c25a800f000a25b400089c7029a14d42a78ba10ab22914529801f02fa205c3f3851d01fe2fa400e414d80da35c40a4c4b5001e00144b6841500da00044f08149148a1b5c4e38151029a27e45b0801f0afe2c1453f414d961e19b40a64151801e271c4f084b512da00042ac801f16c227e45688ad3029b1c8c0f8414b80d612b20a4c0010a9e315a09ec7230e15049e381822f1741044e00780010ab2350c77d8d6d020e048c4b64049960a041c0914015800a005438e40238556003c5078a3514a6007c6c78b7308a621b43eb8b3b0091005600a801d801e001436b89c70daa28d43678a7f116610540008eab022614d42b0854f174215646708a450436294c047802313f21034492896d10da21ac0528ce70fae1f9c604828305422c4c28e898d0f1636c40d880ff029218dc1918a71003a2782011ca53148a271c51a8a7f00022d1c1388a7712da236439980b903e211540dc834117ce008a089c0050dae1b5436781128247003c4e38a7f082a27e43b786950fae21b468287c3111a15c42948a448227003c75589c7146a29fc20a80011bc637dc3818d710e46016c186833113c2084c4fc876f14e2044c4c680e712da01dc5ad8a770fae2e8a089c00f1d5600046fb8a5f146a29fc20a863b14ee350c084808f0245005600780050dae271c36a8a350d9e29fc0008015131a01b47558de30e46049c4b680b900ee0ac453b81130ab21d8c3818d7113f20c344f0869f163e2302093c0011bc6003c51a8a7f082a029424d808f02320bb4091c15d022e283a08cc00117421be422541178002378c39189c714fe1c0c6b88331121227e43b7886d05561f5c59d858300930f340244113801e25b451a84150002294c04788d90e662df415c8b3b13c221b4325868b14e10056002800f0e3a071400286d7138e1b5451a86cf14fe0004755819f122225b400a804515ca00140008a7f138e3aac4fc840d14a61564086c1451bed01de6a18b4714a610344fc40158002067c488896d032e07bc0f6801505b22e844fc80770df610343af8a52821315841de8e4681df0ef42ce40e7800202944fc83470ac21c1c51a849b02ba12c45298c3d003e0eec598886d10d6244459d87e1033e12e42a882f681c7003c000870114a610344e380d9859607346ea40cb800202f60528c08815b001400785c514bd023e52985710aea2dc4522406180c2049c1c0407f800212b45d086f903460a0a01dc03b137d01b6002871c80930a3414781ad036202ec05e804880c305cc60385a90876114c27480f902e9013e4928b8d1625003e35986b5001e2982026c2390d7100de2ac8702805b117422d8456801f013428986b50dba000474b88a5001e14d42b08ba10ab2338410d8a4b011e28b461484e3015a27c43a4804f014a00b452e8037104a) (ReplayFast.packedGroup 6 0x41429041038cc61994314851f020a040c02b423b820a04520dfc6450c8e03e417a82f70c5607ec0fe810502de04541d983cb074d065e43583d8815305fc09e874f099a02a401f417f8312060431d8154816f085c0cb4023879e190431f8171004603e405b40a389ce1d2430186df10ba2f04005816b014614d4241860f004a11fc42f878710a61dfc42d87ab0e0e38641e7817f037e08ec3494249873a061415581b083b705140ed4207836a081a123c44d006500462898010823b144c08e42458a2610d2120c513086508fe289842e847b144c21b411f8a26047a11bc5130b31030629880c0846314a4060422f8a5a0302115c54f018108a621080c0844f154c060421f8b26030210ac5490181084e21280c083b7076c6f640ab809602aa103c20705c908460ed853280f31d2403c420f92ea061209bc4fd026d038639b80e08147180c05140638b7a018a001c8030005016e02d832282eb13c41af414b829605d2025c04b02a901de03b81808417158466442079be205da102c8e902a900160028754815b001405640a9800a02a2100c0051d5906a600281a8803f001400f408f800a023a0ffc00505a100be002802e83f300141bd41f7800a34120f9c005085507c6002847083df001439d41e7800a3a2a0f1c0050edd077600283c683b7001472541d9800a0aa20e7c00510f500b6002802c8397001473741c5800a370a0dec005150d06ee00282bc8373001466241b7800a23820dac00511b106c6002898c834f0014529419d800a22ca0c9c00513f106460028770831300145384185800a271a0c0c00514ed05f60028a0e82f700142884177800a28d20bac00509a105a600289aa82bf00144b6415d800a29a20abc0050c3905560028a5e82a7001430f4151800a2a120a5c00511b200cc5434149882a147a0a2c005056a271c2fc89f8827b001473d4139800a2a444fc409d8bce0272096c16f0a41009601280c0825335dc4f8406782e2019a091c3d307c504660c9858a822f21ac3f380e2820f27ac0be895881df169c2d48483049d03a623a84690b75039e20a851a81c7003c28d40e182d60d341c04087810e2782028c05114fd017e20d841700bd037e07c8d68811b0d1c09c837d01f2087417a400986862154429885f0fc22a9c3c38b5905ea0bdc1c0837f043a023400440dd8c0a0772068cc7b0d5501862b1806081970c040a540b18efe0f341e98d55097a19640dd4085985e02d40588084818328f400286b51489010657f814a806700cc282804105d902de32a8114815b1c8c39e80010153378c75640a19a1e17da04fc715185d020e0688a0080ff1ad4503407793ee0abc4e24075940a15ec526402f805e2782037c33107e609945778ddd168e32641908ba104122f9c096838f01e2220a030c5611742153c6e58cad17d1014e2b08ba10a9e081c054404f806a135c026c6b51495010602082df01421022024c07500e200f2016c52b013e3a8a00ac0150b9213544ad400f800a003a00ac4d90b91003e00780151d55008e0b8816b030100560078023148a005453488b3082a000438e802d009229dc7058d431bc62d1c53f8a530e4627e42ba804d02123384065896d01c605cc51a84f10db201fc4e3876f014e1c0c49282ad00ba14d44358873009e086c03b87e70f0e06f4030851c809b003c0118a4500021c740248a771c1629fc6a18a530aea2d1c4fc8de30e4600b4026830d064e1be44f08053068e321c6ae886b10e225b447087e1178205cc17b85170b510136000802d017a02b40078023148a000438e804914ee382c53f8d4314a615d46f18723002a29a45078377168e27e4016896d11c201544e3804d0f4d015606c8000809b2e243eb800f13f205cc53f8575116602b44e3876f124a0ab4026887110e602d45e08787022a10fc0748381070a087c07c4049805a1c740078023148a000402a806f14a6378c13789f9010625b4024853517421be45fb89c70103038458b4049801e1c7402a826f00de020c348802300021c0c6fb8d71061a01245078cc90da63792024c00f00aa008c522806f14a6005453480490e3a09bc4fc808312da13a4040882f1676001c58b408380021c746f1800f00de00b452f801514d202b420a8d5d146a007c04882ed141e2a1c41c863b010502460528ba10df2044a040c48302a901be02a87590e3901560248691005a1c740078023148a005453480ad000229fc32b80550ab2194c03783ed0dda187451a8c271aba0114381827704f6037c0f7823f1a2501be007871d00aa000420a8a0f0ab203bc6fb40558d221c7400080910e3a0cc401687030002158403740498002026c38e402d801e263438e8023148a000402486d314fe1b6451a857f005a14d42b0855919c2294c131896d11b201544fc8c3d02e616a403bc82d10561f9c5738d21190e278202ac6d900021c742ac856119c2098c46c800f0da629fc0118a45146a15fc00a8a69015a10545a382c91cfe29dc253806b0cae36241d7402d801e29fc0118a45146a15fc52f871d002a29a445980ad000201545a38331020e2c3c1388a7702ba1c8c4b68657005a06e422b8129016e02cc1d280dc80ab003c51a8a7f0e3a008c522801514d202b4000805514ee341432b86ed141e378c6fb81450ee1015600789f90e3a350c61e80538e3a350c0078a7f002a)) (q (ReplayFast.packedGroup 6 0x2e8464b81770672338401480d3000a02bc143827303aa0bb40cf82c709621f7c1dd87a90116025405f813f023e009404740c9832601dc150815f057e06c40a580c919c20174053827e81930a8403b819302be0afc0d8814b1742035413f816d095a0c9c04380c9160a037a06ac0d502be01dc0c982bf01b206c206ac07702be0c9c04380d5077a1b4c06440d5864e021c072830d00b20a8403b819302be0afc0d880050dae052c5d080d501ae1b4c02880c9068e082c0bb8137034e007c598887110e62f043c385ad070611e4129844f0df6064430c811b0d56071c0e1846f00d6108c34740c9832601441a380c9028a05da064c05102fa01dc00286d702ba035c091808e800b064c03b8121000a06c415f815f071a02941318505045a33845d080c8800b04840aa819300ee0a840a58ba105da1b4c02886d70db205b40bb80a7026e01740da811102f20644084870307b6084c00241798dfe2b1c19380f882db09fc25883bd19c1048603b86d300ee048407040a9815204720a5c33717ed051636c8076824301440c982a1096a023c08881bd093607c2088c455068e021c193827f04fa03c4381408f896a0554115808f0242350c0c0811101f218ec0c4870304263382090c22b03ba32946b880f8811f08ac25a82a104fe12b42588327194a030411886fb02b616d40c882190c62023a03bc2a1028a02940b68d5d048e126c0bc814b02262e842588ca5013606fc0c9818502ee021c0cb834300ee01440ce84551c46030203bc1bf032e05140b68d5d048e05f40bb849b034e026c0528113174212c41d8814b0376382c25c807710362cec250882f0b6e04840ae4197828a05b40528113174212c40cb8ce1077602bc1508281033e025407f830d1aba126c0a581bb02f2091c0c281a702ee05f404380ad0512067402880251c1601dc0f982f7039e1f920cbc14502da02940cb4113866e044a090c17d004a347429a84b100ae329409041cf89061e145e08d1d0b5a14d40b284b101ea0ec41fc41bf951e04e20ddc01f01fa0abc2b3419d854205140bc816d093635740528139151e061400f87c310d61f84043817f032f044c6ea417f861a33845db856101fe12c41dd8281033e02520bcc32719cd05be12380a50cde378c3188091025905b612486a10325056624d81911bc5051e0b68178827b12b425885b5088a08c2087c3b9021d04be1158702825b32942584125888e091208dc1e903d618640224119842608c2088c2151ae1040e111825f02b1015e0008057027a2b6c0bf405780ae0552080c51b186616a207dc17d034e06740bb81bd079a11fc0b740e18db205da06fc6d902f502a6038811900c5015e266813d02fe00fc5a380568113056c08f4057827a00fc0c480a900a205fc0c980ad00ae08ac381830d01be021c1a380e102ba2b7443587e1000a12c42568093018203fc0e7400580a2064c0438347015a06240ae8add10d61f8418680f901e612a407d822f08da130c2b884cb00a20d1c0c4815d15ba21cc3c381a702ee0124002868f02fa14140af8173189a0e0c04482bf04a611e40d886190d5503ee043830d01fe0bda070c0510326021c1a3822b0e060c3405681a7011e03e407d822f01fe1b540bb80e1166103ee23683f700a2064c0438347015a069c10f8177166221cc3c380fb014a080207dc30d0326057c62686d7028903e61188ed7018103ce62484311e2a08ba047c051032608ac381830d015a12c425680930456030407f808f010e0d1c38780e190d61f840e74093989211146528093045e37dc1ff812f1709037e1158d710d8605a2002c18902ba001408d83d480cb14145904057815a04f401f80a9034e040c032805700a215d40c9834b0e2221ac3f380e301c2021a02bc065027a00fc0818087034e02a402880ad00ae037c070c5351ae2080206fc1890aea1c2c43587e70832146a02bc065007e040c04381a7015201442ba80ad032604f40c486470c8a18ec0ce80f302ba2f2c436886b10e221cc5c487e717821e1c07081d100ae2cbc07c80df090a202c080811080af05c40b5805681f3179c1f785cc81c3064c0ce85350a7a1c0c6b880fb01f20c340b487cf022a0d340b580e1070606ec12d40f3827a040c04381a70152014405681890c8e191409280f3034e01442ba80ad022e1c42092c5750326067429a853d0e0635c407c830d022a0d340b58711025a1fca032c13d007e040c04381a7015201442ba80ad032606243238645033a198c00286650c52019407981250a3e14d429e870f0e0635c407c8873061a04b408a878701c104960d38575015a1f9c35e40f38dae078a032c1890c5202a40288665000a198c09e803f0206021c0d38575015a064c32386450c76067407f806506820d34584814702d204b43e680f30a7a05c418b81250a36209441387d30f0e2e0411a4065834e01442ba80ad0e1e21ac43987e70f0e019456b8d7080cb064c0ce816900ca04b60b486d703b101962ba806501f204540708cab0a35040e0d380a900a2064c0818196820b0bd417d81c90475040e00780a900a2064c1a381a70aea02b40ce81890c8a191c081871110da20fc3f387e1027a05fc316851b03f607f429a853d025a148438180f9074604141798115040206fc2288ce102fa08f408441038fce15d433186650c52040c29e80f9022a) (ReplayFast.packedGroup 6 0x16c03180db023a08fc014400d80261c0c00680110db21c0c006807e80232e842ac817b095e329414b8ea1050500360098703001a1b643818013001a014c03583a30ab206dc6f18191045614d400f800500b21b541c9807710a621745738aa70f622f0400d801101a22bec0d285a880230e4c52b8963137a275c0768a4d08c20212006cba11bc615640c8805300d6003403983bf036e1a44313822b0a6a007c002807501aa004436b807707d221541d787e701cd00462ac822b046e2e842b18de3032200340c58059019a0dac0088162801b1ba431886330852080c0064075836e295c50289ef1456258c52585fd1b6e15fc1c588530efe24a409d401380261b4438180131c1601d40528ba10226098c2b08559093a07cc2b1822b0a6a007c00281bd0dbe216c429885d157a2a9c3bf8bc10e5a020c36785b305f2305468b8c108107016c5e68b1106ce0da438c871b023a049423b83c91c3232da03ac0130da601d4040c70300ff00545d0407580261b4400986d3008b007c00287031c1607cc2ac81b70dbe21745e08853154e0114115853500ea02fc06780ef0ae6020c07e40759c16158c5d0822b00c20704078806b0d9e07140ab81d303da088c1848d5f06d20472009c7030ac2158c5d0822b0ab214d400f8005002602941318113026601d469b83c10102013405381390d0201fa053c39310a62b9c57d81ca81030b4c054805a80eb04cc0de86df10aa214c3f38ae700ea0e4c053407580b62f3407f83410142295c06a851c80571c3c52b40138e0615645d0801317ee08ac01586d9002500ae00281b7003e04cc36f88530efe216c55e86d700ea1ad406140138e062e8400984a70029004e3818ba10026005614181a10171004e002801f0e0615641158013002a1b5404040158e06001400f8559045606dc00a8045174214d408180f10192049c03b819510a600ac573804d01a217644fe84eb12e103462ba8e6c802b07cc0fc86df10a62b9c44285750e59004e38185611742005425383c1002602e614181a303fd0056002801f0e0614d42ac822b002a06dc05c817b008a12bc04b80c901a100560db807710b6214c42e8abd0efe2f0403a80d5002a081a06ac5730aea28e203ac65d00e9034635a821081932e842ac8061020603c403581c50c1a07b42ee85db01a20eba05cc1f9017204e2061ca07145a001c52c40bb8aea351204fc463017621b458d809e8177321c628870a804302ec4fa89eb004227da05dc0bb146228cc46189d2817715fc4468c8717e200844ef40b983e61b7c4298ae7017602e205fc32f13bd02ee2bf8884817328c44dc8a33069222d205ac6df015b214c57380a79cda028657d888d1455027e36f86b512ca13b45034091836e01341c98afb0aea21b4435887103de1ebc3eb87e71782006c35a80e312ca281c4df812913b214e42be8b97016a0e041c281c904660452040c1b700ee214c57381cb07262bec32e826080ef04c436f401f800a064c00f80571bc601dc1938ce10df202043698ce11bc61be403e815f041605dc193808706720cdc1868051011e04dc0d3408f868e3b6c598407d814a01f2040c6d31bc601440408adb0db2023c1c680a50a0212cc6528ea0811f05dc0c0817d02be1b5c0ae859b042603e409e4081810e01441a381a70db205dc0be86d70cc2057203bc037003e1b4c00f826302be064c0d3817300a21c0c29a822b0aea1b640da800f020100f60cf8ed8803f007c24d801f0ab2043401e405d866e0ce409b403d82be015c6f1801f0ea2078c0288559007a06140be805d014e1c0c1938ce101ca01940bb81b901721154034c21301f1019627784a90082329431886d501d6066c0c180e880bb05f43a880510ab2309c0bb81b90172115465784b10b6a3294118401f807a060402b8de3030a064c0c8801f00ba2e8437c8091036206a412c87c50d9e0664112815d10221a1202ec0a5034e060464b81770e06338403e817d004a12c436783b102ba001c64785b6803f00f46f18191004a069c0c081850326057c00f85350101007e01e8de3032206140c98d71010e1b440af8177036a007c5b0403d80ae378c31381850326001456d8e0b034e01440f1803d014a017429a822b17421be404889250aea06c4436886b0fae1f9c032808703ce19bc319822503890196104805b073e03fc0a4863480bb02940d381851ae237dc3818c97010e01f41868177003e24d404f886d10d621c443980bb0fae2cec3f08bc10f0e0a345db82f507020dfc0c78171043a03ec0a0403d9c16078c028805715b6069c0c28193000a057c01e8535045624942ba811680b3014c6f186f9174209d40e280f103fd00f60c28d711bee1c0c043830d189a1fb43f587e115ce0bdc49280ff04260302014c6e90c6900160028029011e0192014c05d0ac201a402c807705420e34052802904c6385c050819f096211141dd80c3012a04d407a81e1053e1b4c75c836f023e00f411840a1800a04e416086b5130901f61de807c80d3126c0028069011f0b0c5484069800a019635a896480bb001403b82a119c2098c13f827d014e01740d180a0800b01dc3698005015a350c0fb400580ee0a8400280af01920e340528263045a33845d08c9702ee023c034829f0dae1b4c1a08efb00ca057402881a70cc205f2047c0c9014a01dc131838d045a))) (q (q (ReplayFast.packedGroup 6 0x20c458683cd00050056429877f15ce21543f381b70032005c019804b068e005422f8be513a500864298ae7006e00844fe403790a61dfc573818d036e006400b8021006727945098a3914ae0d142b98e1910620f341e7800280431b5c029401b8dae01da00cc85310be2b9c3c38017014238041c040138ac2008403484ac8023003419c8337026e350c0068327003e004c59c8010802f257c4ab810b12e100561a6834b068e04544e987f5112202cc00b40138db2003a008c00d19c207cc0078439061a007c00281f10dbe214c42e885f15ce1ec43c3801b0022004c00c8033002a27f444689ea802b0dfc00a838080671b7c4298ae708c2072a00cc95f111a25c200ac167028d004e53d888d1465004600986d71562072a007c00d19c20c9c00f800f004a004400a820b006500560068ce10022003c7058327061a007c002803703e6009421c86d1036e1b7c42e87b10036217c3c388530efe2a9c42d84a1019e02fc00a8c3f06fe0e0412b817300ce00644ad847b12bd00de35a81608067013435a8a2d0ae602aa014c68313bd005608389b2802300c4007c00d19c2007c008801500220034193801f000a003c01981ca801f00440078de30322003467080278ac2084c11880c102b6009a008c00d06720cdc09b800d001e004c56d8ce10ac210e419c8327003e00140f98011184e03940324011872607c436f885510a621743f08ae7154e1ec405f801b005227f44b88011139500a63868461111a193c32f89eb13a618cc0fa8104802733842b08327042603e4009400f801a338400f800f002a00a2019c091027100a6002801f001a0c9c670800f007610e418686d5026206dc03b885d0f62006c42f878710a62b9c42a87e1072601340148a1313fa01e44b840298e1a0d6c669837f070205c40464021805212b200ac20b0075003e006805d1a86003a008c9e516b628e2007c00d064e0e4c6708561061a007c00281f3001e004427784a9089237ec04f8ab10ae221cc2dd878702ca0e046b2401183e607c436f885315ce1ad4063400f8daa0034670856103e60c9c1c9830d003e00140f886df10a6217c5538787001e004c01480f902f2039400885b50452083c117806b051a39cc0d58071016d004e2b0813d1bc500466708561064e039401480f902f216d4114822f00d639cc2e98071042d003e0f881f30041003600f8005001a003c00980a504c6141414180bd03321e2c0088e0b1ada1c0c29a8ba10ac6068425786cf07721b440d48025009e1b7c42a88530fce2a9c3bf80150b2a305441880af012a03fc3fe40158352013c36f885b0f8e01ec18481871c4603dc35a803914ba261410680dc8023004c00680bd001e0294141878b0a0a098c6f1801f000a0114381855904562e842b185610322068425780110772090c2f98015018a0254044811f0992053c1924015809e1b7c4298ae7154e028434e401380261b4c002801f0e06156400780130dae2e845fb804310ba2f044298ae710aa1f9c11585350db2018c03a857f0096146c3278c8280271c0c5d080150e06156400f8005012e00cc70586cf0da205440da80128067003c3818de30456156429a801f032201641c986b51496298c0308afa801f003400f8005001e00947058d6d006e0294131850500661f140cc87030a6a2e8410d81a1095e0ee404586d10e5a06a402786df0d6a215442d885f114a27c452d8a2d137e29744c2820d0fce1f1c3c387fd0ae6075c1c3851b035a017a01bc00f0da6020400786d30da2003c6b681b5012e382c00f80050d9e0544009c6df10ba1ec435a81da801f003400f800f014a098c01b80bd0f8a1e2c00985350456011402d86d5039617cc74e405b9cda018405040458682357c1c94013801e0bb4006400f80261c0c5d0800f0db20052007c703174208ac29a800d002600dc00f804517ee01d40da800f0d6a292c72281290201012e69e870b0aea28aa01ec0c1189208ba01bc55909fa12b2009c0130db2003401b80130e0614d4115804b003e016c0e586d5007a018643587e70d6a038c2ba8a4a80b7129c115820b00c203c40e2806b0c320f7c0ba848d04820eba025c099003d010e2f986df0d6a081201ec0bb17f2293a009c00d003e001400981b500961c0c29a822b1742158425384a517ee010c02d8075007a01cc36f85e10d6a04e42098a4b1c8a276423c831080e706d4429885d15ce1dfc5e0805300c6182c16a8be4807b007c009800d0e0614d4115804b17422fdc03a81b50ac2129c252804300b60014030806b00e61b7c2f0803d0be501ce42a885310ba1f9c5738bc100e6018a03aca5713fa298c4b8899101aa21da039c0a10afe2dea031ca2b01aa081a02dc4650dae054a029cd4501423b9407e404b8026011600f803b8d6a072c4b2803b145900f61f0810f091a0902009c00d003e00142ac84fd019605340148013008a1c0401e81a900431b7c4298ae7004237ea022c701001a156427e801f029a00a46fd8cb70afe1ad4055402981f203cc25440138d6a012a006c7031742004c00686cf003e001470581f30ab21b440de86df10b62af4052811304c61ad453a4013801a1b4c040800d0da61b44022400d8e062e840098de30ac2158c1158559003e00140c8800d014a098c0898133002200a469b8ca51d421f12014c393037a02d2008cbe70412) (ReplayFast.packedGroup 5 0x1b7c32b856e802b0804006800506620152009c005066200341318a8280230014198812e801b00341008001001f00141988270801b148c007800d182e06a4004802d0d6a26fc10289d90dbe0d3c42985eb15ce29640088904801f148c0078e11001e003460b81a9001200b435a8a5b040a261436f885b10a62af4573835516ea2964008c6d51c89003e000800500de0802006ca8300170804002833105b235bc0e68ba08013228c002c0050001001e2b8822702310016100809b00121b4c00f8005001a33842b0800f00fa002470581f31c2e00c40de86df10ba2f04429877f154e216c3d588550fce00940698439064e001c44789cd13d6279c4fb89ef01fa26cc70c84830f7a002c0a183cf0256079411c8220800f007c002800d19c21584007807d0012382c0f98e17006206f436f885b157a214c193830d0022189c00a84990052001c4dc834313a5001e3bf80250ae6004c1a18887136a001c0514015803e00346708561001e385c01a8005001a0c3400f8ce10ac2003c03e80091c1607cc70b8031037a1b7c42f878707020dfc429877f004a10e4026817102d6386400a825504ae1ad43c983cf140d00563678e50802700942b9888b13be26c44e780b10145004600881610a8e00a2008ce17196e01f40f98e17037a1b7c42f87870702214c3bf885b0f5600940268e1902d61ad44528a0714ba008c52d4009827200346708561001e01f4052832700120e34008812d1d410046002801f001a33842b0800f00fa385c00881bd0012006c429877f15ce0b341938013015a0d0400a80d5002e28e464389d2802f035444480af053e1b5c0d580bb018629b404e8a12802b295c1a389d68027003c00482cd071a00440068ce10ac2385c03e80a506720c9c0ac80130962024c01e8231026a35e40248b9d01ea0a7c0f08046801300346708561001e01f400f8e17002206f41938005072600246f18191004e02b403b86df02de04ca004c00d064e0e4c6708561001e01f400f8e17002206f405280050012072c050886d10d62cec58d87e10dbe04cc35a82df149628b44df89d9111202bc0bf4009801a33842b0800f00fa007c70b8011037a029421c8327061a00140ac80130962024c01e83bb089208c40ad857107ce086400480770dbe178409986ab0b2e077c43340098726214c573802b121222ec4e5800913c9004624d800f801e1b4c008800d19c200541058327061a007c00281390d6a072c4b28a4b145a023c4ec4015801e1b6400881b7001e0034670856108720c9c186801f000a05ec020818d0026006c4298ae70efe0084313801513ce27f44ac89ef139a27ac07e80a106a2)) (q (ReplayFast.packedGroup 3 0x804000801700222d1c00681a700a2003c0af80030aea001c1158df6800708040008017000a00445a3800d00a200b4037808700060614482886d0fae002c017834f03620ac455b86d502ed004602b8001000a2d1c0064003802a0034001801702d200141f98012800700340288201001600b40aa81a903021b5c0ae865701c2001419881a7001606c425a85790e1621b459d8b89036606bc1eb8667000209c400881b502be000c448400b8016000200bcad30009005610088ab0009004e362803e801b00140068ad3000a0074006c1cb0a4600341008009005a004c35a820512ca00540d489850dae1b641628a591c8a) (ReplayFast.packedGroup 0 0x368009000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176965 : (runProg 6 (evenMask 217) (s2176965,get4 s2176965 0) p2176965).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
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
  intro h54 h58 h59 h114 h123
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176965 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3656,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1032,Z4103,Z1032,Z1032⟩,Z1837,Z2663⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3906,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4167,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z2025,Z2843⟩,⟨⟨Z584,Z3974,Z584,Z584⟩,Z1462,Z2262,(R (R Z3208 u118 118) u125 125)⟩,⟨⟨Z784,Z4039,Z784,Z784⟩,Z1610,Z2398,Z3333⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3733,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4119,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1883,(R Z2696 u114 114)⟩,⟨⟨Z459,Z3923,Z459,Z459⟩,Z1375,(R Z2139 u41 41),Z2903⟩,⟨⟨(R Z631 u69 69),Z3990,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1511,(R (R Z2302 u41 41) u61 61),(R Z3261 u125 125)⟩,⟨⟨Z876,Z4055,Z876,Z876⟩,Z1639,Z2433,Z3385⟩⟩,⟨⟨⟨Z187,Z3817,Z187,Z187⟩,⟨(R u71 Z1144 71),Z4135,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u54 (R u6 Z1921 6) 54),(R u54 Z2757 54)⟩,⟨⟨Z501,Z3941,Z501,Z501⟩,Z1393,Z2201,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨(R u7 Z688 7),Z4007,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1534,Z2341,Z3279⟩,⟨⟨Z925,Z4071,Z925,Z925⟩,(R Z1742 u114 114),Z2486,Z3508⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3866,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1194,(R Z4151 u114 114),Z1194,Z1194⟩,(R u7 Z1978 7),Z2817⟩,⟨⟨Z554,Z3958,Z554,Z554⟩,Z1416,Z2234,(R u123 Z3083 123)⟩,⟨⟨(R u71 Z732 71),Z4023,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1571,Z2372,Z3305⟩,⟨⟨Z980,Z4087,Z980,Z980⟩,Z1775,Z2647,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3670,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1039,Z4107,Z1039,Z1039⟩,Z1846,Z2678⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3910,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1328,Z2040,Z2853⟩,⟨⟨(R Z601 u5 5),Z3978,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1479 u89 89) u125 125),Z2266,Z3221⟩,⟨⟨Z790,Z4043,Z790,Z790⟩,Z1615,Z2410,Z3341⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3756,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u70 Z1095 70),Z4123,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1890,(R u54 Z2703 54)⟩,⟨⟨Z468,Z3927,Z468,Z468⟩,Z1379,(R (R Z2164 u105 105) u122 122),(R Z2907 u118 118)⟩,⟨⟨(R u6 Z642 6),Z3994,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1516,(R (R Z2323 u105 105) u125 125),Z3267⟩,⟨⟨(R Z897 u114 114),Z4059,(R Z897 u114 114),(R Z897 u114 114)⟩,(R u65 Z1670 65),Z2458,Z3422⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3826,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u71 Z1152 71),Z4139,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u70 Z1944 70),(R u54 Z2764 54)⟩,⟨⟨Z507,Z3945,Z507,Z507⟩,Z1402,(R Z2218 u105 105),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R u7 Z697 7),Z4011,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1541,Z2358,Z3283⟩,⟨⟨Z931,Z4075,Z931,Z931⟩,Z1746,(R u54 Z2560 54),Z3515⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3881,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1207,Z4155,Z1207,Z1207⟩,(R u71 Z1994 71),Z2824⟩,⟨⟨Z560,Z3962,Z560,Z560⟩,Z1420,Z2241,(R u123 Z3087 123)⟩,⟨⟨Z746,Z4027,Z746,Z746⟩,Z1576,Z2378,Z3309⟩,⟨⟨Z998,Z4091,Z998,Z998⟩,Z1797,Z2651,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3707,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1048,Z4111,Z1048,Z1048⟩,Z1850,Z2682⟩,⟨⟨(R u65 Z399 65),Z3914,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1346 u25 25) u59 59),Z2049,Z2859⟩,⟨⟨Z616,Z3982,Z616,Z616⟩,Z1483,Z2274,(R Z3236 u59 59)⟩,⟨⟨(R u65 Z821 65),Z4047,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1627,Z2420,Z3372⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3762,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1113 7),Z4127,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1901 u69 69),(R (R (R Z2747 u113 113) u118 118) u125 125)⟩,⟨⟨Z477,Z3932,Z477,Z477⟩,Z1383,(R (R Z2168 u105 105) u122 122),(R Z2911 u118 118)⟩,⟨⟨(R u70 Z668 70),Z3998,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1520,(R (R Z2327 u105 105) u125 125),Z3271⟩,⟨⟨Z903,Z4063,Z903,Z903⟩,Z1693,Z2465,Z3437⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3854,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1158,Z4143,Z1158,Z1158⟩,Z1958,Z2807⟩,⟨⟨Z526,Z3949,Z526,Z526⟩,Z1406,Z2226,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨(R u71 Z717 71),Z4015,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1549,Z2362,Z3293⟩,⟨⟨Z949,Z4079,Z949,Z949⟩,Z1752,(R (R Z2618 u49 49) u59 59),Z3563⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3885,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1214,Z4159,Z1214,Z1214⟩,(R u71 Z2002 71),Z2834⟩,⟨⟨Z569,(R Z3966 u114 114),Z569,Z569⟩,Z1428,Z2251,Z3098⟩,⟨⟨Z755,Z4031,Z755,Z755⟩,Z1585,Z2382,Z3315⟩,⟨⟨Z1002,(R Z4095 u114 114),Z1002,Z1002⟩,Z1805,Z2655,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3719,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z1055 u69 69),Z4115,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1866,Z2692⟩,⟨⟨Z450,Z3918,Z450,Z450⟩,Z1365,Z2060,Z2890⟩,⟨⟨Z625,Z3986,Z625,Z625⟩,Z1494,Z2291,Z3246⟩,⟨⟨Z845,Z4051,Z845,Z845⟩,Z1635,Z2429,Z3378⟩⟩,⟨⟨⟨Z141,Z3789,Z141,Z141⟩,⟨(R u7 Z1129 7),Z4131,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1905,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z484,Z3936,Z484,Z484⟩,Z1387,(R (R Z2193 u41 41) u59 59),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨(R u70 Z676 70),(R Z4002 u114 114),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1526,Z2331,Z3275⟩,⟨⟨Z911,Z4067,Z911,Z911⟩,Z1721,Z2482,Z3445⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3861,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1181,(R Z4147 u114 114),Z1181,Z1181⟩,(R u7 Z1968 7),Z2812⟩,⟨⟨Z549,Z3954,Z549,Z549⟩,Z1412,Z2230,(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨(R u71 Z726 71),Z4019,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1563,Z2367,Z3301⟩,⟨⟨Z975,(R Z4083 u114 114),Z975,Z975⟩,Z1763,(R u123 Z2629 123),Z3577⟩⟩,⟨⟨⟨Z315,Z3901,Z315,Z315⟩,⟨Z1309,Z4163,Z1309,Z1309⟩,Z2011,Z2838⟩,⟨⟨Z577,Z3970,Z577,Z577⟩,(R Z1452 u61 61),Z2257,Z3200⟩,⟨⟨Z772,Z4035,Z772,Z772⟩,Z1595,Z2388,Z3320⟩,⟨⟨Z1013,Z4099,Z1013,Z1013⟩,Z1825,Z2659,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3658,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1034,Z4104,Z1034,Z1034⟩,Z1839,Z2664⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3907,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R Z1320 u89 89) u122 122),Z2028,Z2844⟩,⟨⟨Z590,Z3975,Z590,Z590⟩,Z1468,Z2263,(R (R (R Z3209 u118 118) u122 122) u125 125)⟩,⟨⟨Z786,Z4040,Z786,Z786⟩,Z1611,Z2399,Z3335⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3735,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u70 Z1086 70),Z4120,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1884,(R Z2697 u114 114)⟩,⟨⟨Z460,Z3924,Z460,Z460⟩,Z1376,Z2154,Z2904⟩,⟨⟨(R u6 Z635 6),Z3991,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1512,Z2304,Z3264⟩,⟨⟨Z882,(R Z4056 u114 114),Z882,Z882⟩,Z1640,Z2434,Z3386⟩⟩,⟨⟨⟨Z188,Z3823,Z188,Z188⟩,⟨(R u71 Z1146 71),Z4136,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u70 Z1935 70),(R u54 Z2758 54)⟩,⟨⟨Z503,Z3942,Z503,Z503⟩,Z1394,(R u123 Z2202 123),(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨(R u7 Z691 7),Z4008,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1535,Z2342,Z3280⟩,⟨⟨Z926,Z4072,Z926,Z926⟩,(R Z1743 u114 114),Z2487,Z3509⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3868,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1200,(R Z4152 u114 114),Z1200,Z1200⟩,(R u71 Z1988 71),Z2820⟩,⟨⟨Z555,Z3959,Z555,Z555⟩,Z1417,Z2235,(R u123 Z3084 123)⟩,⟨⟨Z735,Z4024,Z735,Z735⟩,Z1572,Z2374,Z3306⟩,⟨⟨Z981,Z4088,Z981,Z981⟩,Z1777,Z2648,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3689,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1041,Z4108,Z1041,Z1041⟩,Z1847,Z2679⟩,⟨⟨Z368,Z3911,Z368,Z368⟩,Z1339,Z2042,Z2854⟩,⟨⟨(R Z602 u5 5),Z3979,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1480 u89 89) u125 125),Z2267,(R (R Z3232 u59 59) u61 61)⟩,⟨⟨Z791,Z4044,Z791,Z791⟩,Z1616,Z2411,Z3351⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3758,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u70 Z1097 70),Z4124,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1892,(R u54 Z2710 54)⟩,⟨⟨Z469,Z3928,Z469,Z469⟩,Z1380,(R Z2165 u105 105),(R Z2908 u118 118)⟩,⟨⟨(R u70 Z661 70),Z3995,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1517,(R Z2324 u105 105),Z3268⟩,⟨⟨Z898,Z4060,Z898,Z898⟩,(R u65 Z1673 65),Z2459,Z3427⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3828,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u71 Z1153 71),(R Z4140 u114 114),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1946 70),(R u54 Z2766 54)⟩,⟨⟨Z521,Z3946,Z521,Z521⟩,Z1403,Z2223,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨(R u7 Z700 7),Z4012,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1543,Z2359,Z3284⟩,⟨⟨Z937,Z4076,Z937,Z937⟩,Z1747,Z2594,Z3522⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3882,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1210,Z4156,Z1210,Z1210⟩,(R u71 Z1997 71),Z2829⟩,⟨⟨Z563,Z3963,Z563,Z563⟩,Z1421,Z2242,(R u123 Z3088 123)⟩,⟨⟨Z749,Z4028,Z749,Z749⟩,Z1582,Z2379,Z3310⟩,⟨⟨Z999,Z4092,Z999,Z999⟩,Z1798,Z2652,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3708,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1051 u69 69),Z4112,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1851,Z2683⟩,⟨⟨(R u65 Z405 65),Z3915,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1347 u59 59),Z2051,(R u54 Z2861 54)⟩,⟨⟨Z618,Z3983,Z618,Z618⟩,Z1484,Z2276,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u65 Z824 65),Z4048,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1628,Z2421,Z3373⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3763,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1116 7),Z4128,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1902 u69 69),(R (R (R Z2748 u113 113) u118 118) u125 125)⟩,⟨⟨Z478,Z3933,Z478,Z478⟩,Z1384,(R Z2169 u122 122),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R u70 Z670 70),Z3999,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1522,(R (R Z2328 u105 105) u125 125),Z3272⟩,⟨⟨Z905,Z4064,Z905,Z905⟩,Z1696,Z2466,Z3439⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3858,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1163,Z4144,Z1163,Z1163⟩,(R u7 Z1962 7),Z2808⟩,⟨⟨Z527,Z3950,Z527,Z527⟩,Z1408,Z2227,(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨(R u71 Z720 71),Z4016,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1553,Z2363,Z3294⟩,⟨⟨Z950,Z4080,Z950,Z950⟩,Z1754,(R Z2619 u59 59),Z3566⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3886,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1269,Z4160,Z1269,Z1269⟩,(R u71 Z2003 71),Z2835⟩,⟨⟨Z570,Z3967,Z570,Z570⟩,Z1436,Z2252,(R Z3104 u122 122)⟩,⟨⟨Z758,Z4032,Z758,Z758⟩,Z1586,Z2383,Z3317⟩,⟨⟨Z1003,Z4096,Z1003,Z1003⟩,Z1820,Z2656,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3721,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1057,(R Z4116 u114 114),Z1057,Z1057⟩,Z1869,Z2693⟩,⟨⟨Z451,Z3919,Z451,Z451⟩,(R u123 Z1367 123),Z2061,Z2891⟩,⟨⟨(R Z627 u69 69),Z3987,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1508,(R (R Z2297 u41 41) u61 61),Z3247⟩,⟨⟨Z860,Z4052,Z860,Z860⟩,Z1636,Z2430,Z3380⟩⟩,⟨⟨⟨Z161,Z3791,Z161,Z161⟩,⟨(R u7 Z1130 7),Z4132,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1909 6),(R u54 Z2754 54)⟩,⟨⟨Z490,Z3937,Z490,Z490⟩,Z1388,(R (R Z2194 u41 41) u59 59),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨(R u70 Z677 70),Z4003,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1528,Z2332,Z3276⟩,⟨⟨Z913,Z4068,Z913,Z913⟩,Z1724,Z2483,Z3446⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3862,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1186,(R Z4148 u114 114),Z1186,Z1186⟩,(R u7 Z1971 7),Z2813⟩,⟨⟨Z550,Z3955,Z550,Z550⟩,Z1413,Z2231,(R u123 Z3050 123)⟩,⟨⟨(R u71 Z727 71),Z4020,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1564,Z2368,Z3302⟩,⟨⟨Z976,Z4084,Z976,Z976⟩,Z1769,(R u123 Z2638 123),Z3578⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3903,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1312,Z4164,Z1312,Z1312⟩,Z2016,Z2839⟩,⟨⟨Z578,Z3971,Z578,Z578⟩,(R (R Z1454 u25 25) u61 61),Z2258,(R (R (R Z3205 u118 118) u122 122) u125 125)⟩,⟨⟨Z775,Z4036,Z775,Z775⟩,Z1599,Z2389,Z3321⟩,⟨⟨Z1019,Z4100,Z1019,Z1019⟩,Z1828,Z2660,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3660,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1035,Z4105,Z1035,Z1035⟩,Z1841,Z2665⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3908,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1321 u122 122),Z2034,Z2846⟩,⟨⟨Z596,Z3976,Z596,Z596⟩,(R (R Z1476 u89 89) u125 125),Z2264,(R (R Z3210 u118 118) u122 122)⟩,⟨⟨Z787,(R Z4041 u114 114),Z787,Z787⟩,Z1612,Z2401,Z3337⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3737,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u70 Z1089 70),Z4121,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1886,(R Z2699 u114 114)⟩,⟨⟨Z463,(R Z3925 u114 114),Z463,Z463⟩,Z1377,Z2156,Z2905⟩,⟨⟨(R u6 Z638 6),Z3992,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1513,Z2306,Z3265⟩,⟨⟨(R Z894 u114 114),Z4057,(R Z894 u114 114),(R Z894 u114 114)⟩,(R u1 Z1653 1),Z2435,Z3388⟩⟩,⟨⟨⟨Z189,Z3824,Z189,Z189⟩,⟨(R u71 Z1148 71),Z4137,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1938 70),(R u54 Z2759 54)⟩,⟨⟨Z504,Z3943,Z504,Z504⟩,Z1395,(R u123 Z2206 123),(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨(R u7 Z694 7),Z4009,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1536,Z2356,Z3281⟩,⟨⟨Z928,Z4073,Z928,Z928⟩,(R Z1744 u114 114),(R u58 (R u54 Z2552 54) 58),Z3510⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3875,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1202,Z4153,Z1202,Z1202⟩,(R u71 Z1991 71),Z2821⟩,⟨⟨Z556,Z3960,Z556,Z556⟩,Z1418,Z2236,(R u123 Z3085 123)⟩,⟨⟨Z739,(R Z4025 u114 114),Z739,Z739⟩,Z1573,Z2376,Z3307⟩,⟨⟨Z990,Z4089,Z990,Z990⟩,Z1778,Z2649,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3690,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1043,Z4109,Z1043,Z1043⟩,Z1848,Z2680⟩,⟨⟨(R u1 Z379 1),Z3912,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1344 u25 25) u59 59),Z2043,Z2857⟩,⟨⟨Z610,Z3980,Z610,Z610⟩,Z1481,Z2268,(R (R Z3233 u59 59) u61 61)⟩,⟨⟨Z792,Z4045,Z792,Z792⟩,Z1617,Z2412,Z3352⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3759,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u70 Z1100 70),(R Z4125 u114 114),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1895,(R (R Z2726 u49 49) u61 61)⟩,⟨⟨Z472,Z3930,Z472,Z472⟩,Z1381,(R (R Z2166 u105 105) u122 122),(R Z2909 u118 118)⟩,⟨⟨(R u70 Z664 70),Z3996,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1518,(R (R Z2325 u105 105) u125 125),Z3269⟩,⟨⟨Z900,Z4061,Z900,Z900⟩,(R u65 Z1679 65),Z2460,Z3432⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3829,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u71 Z1155 71),Z4141,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1949 70),(R u54 Z2779 54)⟩,⟨⟨Z524,Z3947,Z524,Z524⟩,Z1404,Z2224,(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨(R u7 Z703 7),Z4013,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1544,Z2360,Z3291⟩,⟨⟨Z947,Z4077,Z947,Z947⟩,Z1748,(R (R Z2615 u49 49) u59 59),Z3545⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3883,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1212,Z4157,Z1212,Z1212⟩,(R u71 Z1999 71),Z2832⟩,⟨⟨Z565,Z3964,Z565,Z565⟩,Z1423,Z2243,Z3096⟩,⟨⟨Z751,Z4029,Z751,Z751⟩,Z1583,Z2380,Z3311⟩,⟨⟨Z1000,Z4093,Z1000,Z1000⟩,Z1799,Z2653,Z3615⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3716,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1053 u69 69),Z4113,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1852,Z2690⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3916,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R (R Z1348 u25 25) u59 59),Z2054,(R u54 Z2863 54)⟩,⟨⟨Z619,Z3984,Z619,Z619⟩,Z1485,Z2278,(R u123 Z3242 123)⟩,⟨⟨(R u65 Z830 65),Z4049,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1629,Z2422,Z3375⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3784,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1118 7),Z4129,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1903 u69 69),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨Z480,Z3934,Z480,Z480⟩,Z1385,Z2170,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨(R u70 Z673 70),Z4000,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1523,Z2329,Z3273⟩,⟨⟨Z907,Z4065,Z907,Z907⟩,Z1707,Z2467,Z3441⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3859,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1172,Z4145,Z1172,Z1172⟩,(R u7 Z1965 7),Z2810⟩,⟨⟨Z533,Z3952,Z533,Z533⟩,Z1410,Z2228,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R u71 Z721 71),Z4017,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1561,Z2365,Z3298⟩,⟨⟨Z951,Z4081,Z951,Z951⟩,Z1757,(R (R Z2620 u49 49) u59 59),Z3572⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3896,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1290 u25 25),Z4161,(R Z1290 u25 25),(R Z1290 u25 25)⟩,(R u71 Z2004 71),Z2836⟩,⟨⟨Z574,Z3968,Z574,Z574⟩,(R (R Z1450 u25 25) u61 61),Z2253,Z3158⟩,⟨⟨Z760,Z4033,Z760,Z760⟩,Z1587,Z2385,Z3318⟩,⟨⟨Z1004,Z4097,Z1004,Z1004⟩,Z1821,Z2657,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3722,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u6 Z1060 6),Z4117,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1875 u5 5),(R Z2694 u114 114)⟩,⟨⟨Z453,Z3920,Z453,Z453⟩,(R u123 Z1368 123),Z2063,Z2892⟩,⟨⟨(R Z628 u69 69),Z3988,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1509,(R (R Z2299 u41 41) u61 61),(R u123 Z3256 123)⟩,⟨⟨Z872,Z4053,Z872,Z872⟩,Z1637,Z2431,Z3382⟩⟩,⟨⟨⟨Z162,Z3792,Z162,Z162⟩,⟨(R u71 Z1139 71),(R Z4133 u114 114),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u54 (R u6 Z1915 6) 54),(R u54 Z2755 54)⟩,⟨⟨Z493,Z3938,Z493,Z493⟩,Z1390,(R Z2195 u59 59),(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨(R u70 Z679 70),Z4004,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1531,Z2333,Z3277⟩,⟨⟨Z916,Z4069,Z916,Z916⟩,Z1730,Z2484,Z3472⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3863,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1191,(R Z4149 u114 114),Z1191,Z1191⟩,(R u7 Z1974 7),Z2814⟩,⟨⟨Z551,Z3956,Z551,Z551⟩,Z1414,Z2232,Z3052⟩,⟨⟨(R u71 Z729 71),Z4021,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1569,Z2369,Z3303⟩,⟨⟨Z977,Z4085,Z977,Z977⟩,Z1773,(R u123 Z2640 123),Z3579⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3904,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4165,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z2019,Z2840⟩,⟨⟨Z579,Z3972,Z579,Z579⟩,Z1456,Z2260,(R (R (R Z3206 u118 118) u122 122) u125 125)⟩,⟨⟨Z777,Z4037,Z777,Z777⟩,Z1601,Z2390,Z3328⟩,⟨⟨Z1022,Z4101,Z1022,Z1022⟩,Z1829,Z2661,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3663,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1037,(R Z4106 u114 114),Z1037,Z1037⟩,Z1842,Z2667⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3909,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1322,Z2038,Z2847⟩,⟨⟨Z599,Z3977,Z599,Z599⟩,(R (R Z1477 u89 89) u125 125),Z2265,Z3211⟩,⟨⟨Z789,Z4042,Z789,Z789⟩,Z1613,Z2409,Z3339⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3741,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u70 Z1091 70),Z4122,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1889,Z2700⟩,⟨⟨Z466,(R Z3926 u114 114),Z466,Z466⟩,Z1378,Z2161,(R Z2906 u118 118)⟩,⟨⟨(R u6 Z641 6),Z3993,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1514,Z2311,Z3266⟩,⟨⟨(R Z895 u114 114),Z4058,(R Z895 u114 114),(R Z895 u114 114)⟩,(R (R Z1661 u41 41) u49 49),Z2456,Z3390⟩⟩,⟨⟨⟨Z190,Z3825,Z190,Z190⟩,⟨(R u71 Z1150 71),Z4138,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1940 70),(R u54 Z2760 54)⟩,⟨⟨Z506,Z3944,Z506,Z506⟩,Z1399,(R u123 Z2216 123),(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R u7 Z695 7),Z4010,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1538,Z2357,Z3282⟩,⟨⟨Z929,Z4074,Z929,Z929⟩,(R Z1745 u114 114),(R u58 (R u54 Z2559 54) 58),Z3512⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3880,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1204,Z4154,Z1204,Z1204⟩,(R u71 Z1993 71),Z2823⟩,⟨⟨Z557,Z3961,Z557,Z557⟩,Z1419,Z2240,(R u123 Z3086 123)⟩,⟨⟨Z745,Z4026,Z745,Z745⟩,Z1575,Z2377,Z3308⟩,⟨⟨Z994,Z4090,Z994,Z994⟩,Z1794,Z2650,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3696,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1045,Z4110,Z1045,Z1045⟩,Z1849,Z2681⟩,⟨⟨(R u65 Z396 65),Z3913,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1345 u25 25) u59 59),Z2048,Z2858⟩,⟨⟨Z613,Z3981,Z613,Z613⟩,Z1482,Z2269,(R (R Z3234 u59 59) u61 61)⟩,⟨⟨(R u1 Z804 1),Z4046,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1620,Z2419,Z3353⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3760,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1105 u118 118),Z4126,(R Z1105 u118 118),(R Z1105 u118 118)⟩,(R Z1900 u69 69),Z2742⟩,⟨⟨Z474,Z3931,Z474,Z474⟩,Z1382,(R (R Z2167 u105 105) u122 122),Z2910⟩,⟨⟨(R u70 Z667 70),Z3997,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1519,(R Z2326 u125 125),Z3270⟩,⟨⟨Z902,Z4062,Z902,Z902⟩,(R (R Z1687 u105 105) u113 113),Z2461,Z3434⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3830,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u71 Z1156 71),Z4142,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1952 u118 118),Z2806⟩,⟨⟨Z525,Z3948,Z525,Z525⟩,Z1405,Z2225,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R u71 Z714 71),Z4014,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1547,Z2361,Z3292⟩,⟨⟨Z948,Z4078,Z948,Z948⟩,Z1751,(R (R Z2616 u49 49) u59 59),Z3550⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3884,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1213,Z4158,Z1213,Z1213⟩,(R u71 Z2000 71),Z2833⟩,⟨⟨Z567,(R Z3965 u114 114),Z567,Z567⟩,Z1426,Z2250,Z3097⟩,⟨⟨Z752,Z4030,Z752,Z752⟩,Z1584,Z2381,Z3313⟩,⟨⟨Z1001,Z4094,Z1001,Z1001⟩,Z1804,Z2654,Z3616⟩⟩⟩,⟨⟨⟨⟨Z35,Z3718,Z35,Z35⟩,⟨(R Z1054 u69 69),Z4114,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1860,Z2691⟩,⟨⟨Z421,Z3917,Z421,Z421⟩,(R u123 Z1355 123),Z2059,Z2884⟩,⟨⟨Z622,Z3985,Z622,Z622⟩,Z1493,Z2285,(R u123 Z3243 123)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4050,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1634,Z2424,Z3376⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3787,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1120 7),Z4130,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1904 u69 69),(R (R (R Z2751 u113 113) u118 118) u125 125)⟩,⟨⟨Z481,Z3935,Z481,Z481⟩,Z1386,(R (R Z2191 u41 41) u59 59),(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨(R u70 Z674 70),(R Z4001 u114 114),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1525,Z2330,Z3274⟩,⟨⟨Z909,Z4066,Z909,Z909⟩,Z1720,Z2473,Z3443⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3860,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1178,Z4146,Z1178,Z1178⟩,(R u7 Z1967 7),Z2811⟩,⟨⟨Z537,Z3953,Z537,Z537⟩,Z1411,Z2229,(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨(R u71 Z723 71),Z4018,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1562,Z2366,Z3299⟩,⟨⟨Z973,Z4082,Z973,Z973⟩,Z1760,(R u123 Z2625 123),Z3575⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3900,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1307,Z4162,Z1307,Z1307⟩,Z2005,Z2837⟩,⟨⟨Z575,Z3969,Z575,Z575⟩,(R (R Z1451 u25 25) u61 61),Z2255,(R u58 (R u54 Z3169 54) 58)⟩,⟨⟨Z771,Z4034,Z771,Z771⟩,Z1593,Z2387,Z3319⟩,⟨⟨Z1009,Z4098,Z1009,Z1009⟩,Z1824,Z2658,Z3625⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3724,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u6 Z1071 6),Z4118,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1880,(R Z2695 u114 114)⟩,⟨⟨Z457,Z3922,Z457,Z457⟩,(R Z1369 u89 89),Z2117,Z2902⟩,⟨⟨(R Z630 u69 69),Z3989,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1510,(R Z2300 u61 61),Z3257⟩,⟨⟨Z873,Z4054,Z873,Z873⟩,Z1638,Z2432,Z3384⟩⟩,⟨⟨⟨Z163,Z3803,Z163,Z163⟩,⟨(R u71 Z1142 71),Z4134,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1920 6),(R u54 Z2756 54)⟩,⟨⟨Z495,Z3940,Z495,Z495⟩,Z1392,(R (R Z2196 u41 41) u59 59),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z686,Z4006,Z686,Z686⟩,Z1533,Z2340,Z3278⟩,⟨⟨Z919,(R Z4070 u114 114),Z919,Z919⟩,Z1741,Z2485,Z3505⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3864,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1193,(R Z4150 u114 114),Z1193,Z1193⟩,(R u7 Z1977 7),Z2815⟩,⟨⟨Z552,Z3957,Z552,Z552⟩,Z1415,Z2233,(R Z3077 u59 59)⟩,⟨⟨(R u71 Z730 71),Z4022,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1570,Z2371,Z3304⟩,⟨⟨Z978,Z4086,Z978,Z978⟩,Z1774,(R Z2643 u113 113),Z3581⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3905,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4166,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z2022,Z2841⟩,⟨⟨Z580,Z3973,Z580,Z580⟩,Z1457,Z2261,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z781,Z4038,Z781,Z781⟩,Z1609,Z2394,Z3331⟩,⟨⟨(R Z1027 u5 5),Z4102,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1836,Z2662,Z3654⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176965 ok2176965)
