import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s2477974 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 131953878499386) (lf 548899) (lf 548899)) (lf 94905178115550791936065562) (lf 122610379350171) (lf 17249018089)) (node (node (lf 954848892909928580) (lf 16913465468) (lf 954848892909928580) (lf 954848892909928580)) (lf 111063963566275) (lf 140202699579551) (lf 3162371)) (node (lf 14966579351) (lf 12175328519692063703115) (lf 7584161865) (lf 3473749)) (node (lf 3288703013) (lf 132505178595529) (lf 132507192090831) (lf 1491077))) (node (node (node (lf 1351813) (lf 126457259802696) (lf 1351813) (lf 1351813)) (lf 106115557187741) (lf 53332555767837) (lf 70926889361469)) (node (lf 32437539397651) (lf 8412634141899923931268) (lf 123709890961569) (lf 3326221)) (node (lf 87650737709102135901454371) (lf 5436448837) (lf 59930565173323) (lf 3514795)) (node (lf 3288719399) (lf 12544200349672429731908) (lf 8855513644349823500462) (lf 15436144742))) (node (node (node (lf 918828892453732484) (lf 125358687682646) (lf 918828892453732484) (lf 918828892453732484)) (lf 106115691405471) (lf 9298167940976408625308) (lf 141304358756543)) (node (lf 981871590655615122) (lf 118210990497987) (lf 57731139264581) (lf 3309867)) (node (lf 127005875298467) (lf 5436465227) (lf 68726792478821) (lf 3309935)) (node (lf 16040452263) (lf 119311441649815) (lf 132507057856689) (lf 1573044))) (node (node (node (lf 1712273) (lf 131956697071716) (lf 1712273) (lf 1712273)) (lf 106115691323553) (lf 69825364418591) (lf 141304358969569)) (node (lf 14832345237) (lf 128106595147973) (lf 131407277777063) (lf 3375433)) (node (lf 102816082665643) (lf 16040714443) (lf 62129856929895) (lf 3375485)) (node (lf 103366241058964) (lf 6510288969) (lf 811091) (lf 14631223386)))) (node (node (node (node (lf 1597573) (lf 15033958496) (lf 1597573) (lf 1597573)) (lf 105015911211163) (lf 999920078253801626) (lf 8523849851)) (node (lf 5838725143) (lf 55530505183301) (lf 9371950412022486253726) (lf 3227907)) (node (lf 6509830173) (lf 129206375243971) (lf 136905372803303) (lf 3424599)) (node (lf 90673421238059478307651620) (lf 132506252353737) (lf 132507192058031) (lf 15301910628))) (node (node (node (lf 581639) (lf 138551887888456) (lf 581639) (lf 581639)) (lf 139100906021045) (lf 68725718556701) (lf 14020088513050138345532)) (node (lf 50031738707987) (lf 1630279) (lf 9445746397716005191840) (lf 3260687)) (node (lf 93469629776035) (lf 14027432139) (lf 109412288167125515646877738) (lf 3457381)) (node (lf 7449468971) (lf 14564368581) (lf 1974385) (lf 16912539772))) (node (node (node (lf 1302663) (lf 16644751446) (lf 1302663) (lf 1302663)) (lf 140200686117047) (lf 53332690034719) (lf 140754602934462)) (node (lf 2214830101) (lf 127008023060679) (lf 13134550210374361710628) (lf 3359035)) (node (lf 1035927981531652230) (lf 5302214727) (lf 62129722662957) (lf 3441009)) (node (lf 7583703087) (lf 118761685827734) (lf 9445818464107210014928) (lf 14631207002))) (node (node (node (lf 3422724115) (lf 128658296356966) (lf 3422724115) (lf 3422724115)) (lf 1153027620231151776) (lf 123710025195679) (lf 141304358772929)) (node (lf 4228128799) (lf 128107668971721) (lf 127558852591782) (lf 3490121)) (node (lf 129205167038635) (lf 8781650092566125297862) (lf 69826572574823) (lf 3473789)) (node (lf 12282282134) (lf 136904298930391) (lf 2072825) (lf 15704965226)))) (node (node (node (node (lf 1335443) (lf 16107700336) (lf 1335443) (lf 1335443)) (lf 103366643761306) (lf 53332555817045) (lf 8523833451)) (node (lf 118209782210711) (lf 97926681115943859833552900) (lf 106390194929471084095537232) (lf 3449251)) (node (lf 123708011454621) (lf 129207314800843) (lf 132506789388489) (lf 3391835)) (node (lf 15906218155) (lf 5839167571) (lf 131407411994831) (lf 2031749))) (node (node (node (lf 1630343) (lf 123159530176596) (lf 1630343) (lf 1630343)) (lf 7084401006900703232156) (lf 123709890977949) (lf 2089087)) (node (lf 102814874558611) (lf 56630687899719) (lf 6913040483) (lf 3227927)) (node (lf 1026915284114751620) (lf 14027432133) (lf 130857723322570) (lf 3424615)) (node (lf 11879702699) (lf 1761367) (lf 111225898279995991998988336) (lf 1490961))) (node (node (node (lf 1695903) (lf 125359358771296) (lf 1695903) (lf 1695903)) (lf 140200551866551) (lf 69825498701903) (lf 70927023841393)) (node (lf 6241624093) (lf 8486430125394151096454) (lf 128108474179749) (lf 3547567)) (node (lf 303113) (lf 7449731143) (lf 68726792429613) (lf 3391859)) (node (lf 132504104607919) (lf 53332287348821) (lf 9445818464106941382832) (lf 15704948842))) (node (node (node (lf 82814444134824463330082835) (lf 139653412798566) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4765294659) (lf 140202833862863) (lf 141303956250849)) (node (lf 6375858207) (lf 8560262138234951729288) (lf 62129454243941) (lf 3342667)) (node (lf 129205167022243) (lf 53331750395977) (lf 69826438324327) (lf 3383707)) (node (lf 34638710399027) (lf 1008925627905638600) (lf 2072789) (lf 17047142526)))) (node (node (node (node (lf 303109) (lf 116561655005256) (lf 303109) (lf 303109)) (lf 68723570860061) (lf 51133398294557) (lf 8255266875)) (node (lf 2214780949) (lf 125907840311491) (lf 106390194929469984315408416) (lf 3178765)) (node (lf 2617548835) (lf 1679437) (lf 1080992019110461640) (lf 3375457)) (node (lf 15906349229) (lf 6107619411) (lf 140203773452495) (lf 1474695))) (node (node (node (lf 9887797121271134814212) (lf 131955623329876) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 69823216705583) (lf 139103053766861) (lf 115457138711704186634747966)) (node (lf 120407194820755) (lf 98530627489893313900199942) (lf 7181492323) (lf 3522845)) (node (lf 6912532515) (lf 15906480325) (lf 130857655943338) (lf 3391851)) (node (lf 11745452199) (lf 103367511432038939215151126) (lf 141303419363561) (lf 2031633))) (node (node (node (lf 401425) (lf 138553498501216) (lf 401425) (lf 401425)) (lf 140200551833759) (lf 52232909938719) (lf 141304359002353)) (node (lf 12684861595) (lf 99135754527527676485877828) (lf 108203214782563847118798886) (lf 3227973)) (node (lf 58827831894059) (lf 14966989007) (lf 132507057823917) (lf 3252619)) (node (lf 1080969475564880016) (lf 6510288983) (lf 974899) (lf 17047126142))) (node (node (node (lf 1220629) (lf 139653681234026) (lf 1220629) (lf 1220629)) (lf 97322144410151951708749891) (lf 122610245099679) (lf 9482770506747171700960)) (node (lf 10671579287) (lf 58829979639883) (lf 7047274569) (lf 3342673)) (node (lf 1417261) (lf 101553310987325458780586000) (lf 69826438291503) (lf 3506559)) (node (lf 34638576115755) (lf 1794139) (lf 1135043460841767092) (lf 123157785346106))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16644522042) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 94905178124557991190806554) (lf 122610245001371) (lf 17249018073)) (node (node (lf 954862087519248516) (lf 17047683198) (lf 954862087519248516) (lf 954862087519248516)) (lf 1613893) (lf 8265145767599913156766) (lf 3187075)) (node (lf 14966841503) (lf 113813212455107) (lf 132506789404901) (lf 3490133)) (node (lf 4094042157) (lf 132506252353743) (lf 132507192090799) (lf 1572869))) (node (node (node (lf 1613957) (lf 128656283091016) (lf 1613957) (lf 1613957)) (lf 139101174472891) (lf 68725987057741) (lf 14020102025499227553884)) (node (lf 50029725442067) (lf 8412670170696942895236) (lf 123709890896033) (lf 3162383)) (node (lf 11208532131) (lf 6241787981) (lf 61030076801099) (lf 3375461)) (node (lf 4228259887) (lf 12544200349672429731860) (lf 9372026984762365821102) (lf 16107233392))) (node (node (node (lf 647199) (lf 126458199326806) (lf 647199) (lf 647199)) (lf 140200686117051) (lf 1826911) (lf 140203773386943)) (node (lf 1286173) (lf 127007083520195) (lf 59930162520133) (lf 3457325)) (node (lf 127005875364007) (lf 5436465223) (lf 59930565189709) (lf 3342703)) (node (lf 16040583343) (lf 122609976533143) (lf 132507057660081) (lf 13423247432))) (node (node (node (lf 1204243) (lf 16644866148) (lf 1204243) (lf 1204243)) (lf 106115557105825) (lf 123710025195735) (lf 141304358969537)) (node (lf 14832607389) (lf 128107668906183) (lf 131407143297191) (lf 3408201)) (node (lf 129204361732267) (lf 14966972615) (lf 69826572574827) (lf 3391869)) (node (lf 105015642742935) (lf 119311441764553) (lf 811059) (lf 15033876576)))) (node (node (node (node (lf 1204359) (lf 15302393956) (lf 1204359) (lf 1204359)) (lf 104466222637226) (lf 120960977551514) (lf 8389615723)) (node (lf 10256777031044682629126) (lf 55531042054213) (lf 1843297) (lf 3260675)) (node (lf 106113677910173) (lf 129207314784459) (lf 132506789404873) (lf 3473751)) (node (lf 11879686315) (lf 8265082710607389065360) (lf 140203907735759) (lf 15436128358))) (node (node (node (lf 1122439) (lf 139651399532616) (lf 1122439) (lf 1122439)) (lf 139100906021037) (lf 123709890978005) (lf 141304224653533)) (node (lf 10404224882845128286226) (lf 47833655337027) (lf 9445746397716005126304) (lf 3293455)) (node (lf 1351717) (lf 13758980293) (lf 131407546245323) (lf 3506533)) (node (lf 4228243495) (lf 14832804037) (lf 62129856946257) (lf 17046757502))) (node (node (node (lf 1433735) (lf 138552827412566) (lf 1433735) (lf 1433735)) (lf 140200686117039) (lf 53332690001999) (lf 1153061708313116862)) (node (lf 4093911069) (lf 127008023044291) (lf 13134568224772871192612) (lf 3391803)) (node (lf 3288653861) (lf 6375989323) (lf 68727060930637) (lf 3457393)) (node (lf 7583703085) (lf 999917878962077846) (lf 9445818464107210014896) (lf 15033860192))) (node (node (node (lf 1812127763) (lf 131956831289446) (lf 1812127763) (lf 1812127763)) (lf 9445602264933595480224) (lf 123710025162959) (lf 141304224751809)) (node (lf 6375612447) (lf 8560262142083443769540) (lf 1071984270166769830) (lf 3162443)) (node (lf 102816082649251) (lf 1712209) (lf 62129856897071) (lf 3506557)) (node (lf 104465886920854) (lf 136903762043081) (lf 2040037) (lf 16107618416)))) (node (node (node (node (lf 1597587) (lf 2031808) (lf 1597587) (lf 1597587)) (lf 104466155389082) (lf 68725987057755) (lf 8523833435)) (node (lf 819742003734659206) (lf 112713432342723) (lf 106390194929471084095537184) (lf 3482023)) (node (lf 864779649745649808) (lf 129207314768067) (lf 136904835899593) (lf 3440987)) (node (lf 15906250925) (lf 6107603027) (lf 131407411994799) (lf 16912523388))) (node (node (node (lf 598025) (lf 125358553464916) (lf 598025) (lf 598025)) (lf 9298023808194401697964) (lf 121510733455565) (lf 70927023726687)) (node (lf 120407060603027) (lf 56630151012419) (lf 7181475939) (lf 3424537)) (node (lf 1026919682161262724) (lf 14832771277) (lf 130857723322538) (lf 3457383)) (node (lf 11879702695) (lf 65427317907479) (lf 111225898279995991730552880) (lf 1491089))) (node (node (node (lf 1695919) (lf 126458870415456) (lf 1695919) (lf 1695919)) (lf 140200551866543) (lf 69825498701855) (lf 70927023841377)) (node (lf 85837127663781805736280084) (lf 8486466157489704943750) (lf 1892455) (lf 3359043)) (node (lf 1400875) (lf 7449862223) (lf 132507057873101) (lf 3424627)) (node (lf 132504104607917) (lf 48934106603593) (lf 1007735) (lf 16107602032))) (node (node (node (lf 10403094675) (lf 131957099724906) (lf 10403094675) (lf 10403094675)) (lf 5033730115) (lf 140202833862815) (lf 141303956250817)) (node (lf 10805829787) (lf 8560262142083443769480) (lf 57731273498697) (lf 3178833)) (node (lf 837765199746654370) (lf 62127843418185) (lf 69826438324303) (lf 3408255)) (node (lf 34638710399003) (lf 1117015867454570708) (lf 2072757) (lf 109963645616186)))) (node (node (node (node (lf 565253) (lf 117661166649416) (lf 565253) (lf 565253)) (lf 1423171021246398492) (lf 68725718605853) (lf 8255135803)) (node (lf 270357) (lf 125908377182403) (lf 141302345490653) (lf 3195149)) (node (lf 2885984291) (lf 5436448843) (lf 1117020816129425608) (lf 3408225)) (node (lf 8707709976289488486564) (lf 5839151123) (lf 140203773452463) (lf 1491079))) (node (node (node (lf 1417373) (lf 16644735060) (lf 1417373) (lf 1417373)) (lf 69823216705567) (lf 139103053766813) (lf 115457138711704186634616894)) (node (lf 120409073901723) (lf 98531217785703672605851654) (lf 6913024067) (lf 3424547)) (node (lf 6912598055) (lf 15906611405) (lf 1941613) (lf 3441003)) (node (lf 12819226795) (lf 103367511405016791359471638) (lf 132507192074417) (lf 2031761))) (node (node (node (lf 663569) (lf 139653010145376) (lf 663569) (lf 663569)) (lf 7084410014100092207262) (lf 69825364451407) (lf 141304359002337)) (node (lf 14832345243) (lf 99135754527523827993837576) (lf 108202919607636519910162470) (lf 3162439)) (node (lf 58827831861283) (lf 16040730831) (lf 9298226494919463764140) (lf 3449251)) (node (lf 3959840803) (lf 53332287332425) (lf 1007715) (lf 1573046))) (node (node (node (lf 5704425491) (lf 16644964464) (lf 5704425491) (lf 5704425491)) (lf 13356277955) (lf 140202699612367) (lf 9482770506747171700928)) (node (lf 12819095707) (lf 58829979607107) (lf 62129454227529) (lf 3375445)) (node (lf 3288703019) (lf 101553901283135817486237712) (lf 110620845065368920025317422) (lf 1474565)) (node (lf 34638576115739) (lf 104576584825608357357961290) (lf 8523800679) (lf 125356808634426))))) (node (node (node (node (node (lf 1204357) (lf 138550948364346) (lf 1204357) (lf 1204357)) (lf 105016045559963) (lf 122060556427466) (lf 16712016089)) (node (node (lf 1237015) (lf 139654889193596) (lf 1237015) (lf 1237015)) (lf 46734412128323) (lf 9371954918371161129118) (lf 3195139)) (node (lf 1318945) (lf 120410416455883) (lf 136904835916005) (lf 3359063)) (node (lf 4094009381) (lf 132505178579145) (lf 140203907735783) (lf 14362001413))) (node (node (node (lf 188423) (lf 131954818023496) (lf 188423) (lf 188423)) (lf 103916399665325) (lf 68725987057693) (lf 14020102025499227553852)) (node (lf 50031738724379) (lf 8412670172895966150788) (lf 9445746397716005191888) (lf 3211535)) (node (lf 11476967587) (lf 7315529805) (lf 109412288176133265261609034) (lf 3391845)) (node (lf 3154468903) (lf 12544200348022960848916) (lf 9372026984762097385646) (lf 2031623))) (node (node (node (lf 647215) (lf 128657222615126) (lf 647215) (lf 647215)) (lf 106115691372719) (lf 53332690034775) (lf 140754603065566)) (node (lf 1946378261) (lf 118211393167559) (lf 13134568226422340206660) (lf 3195187)) (node (lf 819750800901554310) (lf 6376005711) (lf 59930565189677) (lf 3375473)) (node (lf 8781505959783715651750) (lf 122060287959238) (lf 141303419314385) (lf 14228553812))) (node (node (node (lf 1543675923) (lf 138553766936676) (lf 1543675923) (lf 1543675923)) (lf 869299194305052832) (lf 123710025195727) (lf 141304358904033)) (node (lf 8117414157133615939732) (lf 128107132035269) (lf 130857454854342) (lf 3424585)) (node (lf 102815948431523) (lf 16040714439) (lf 62129856929871) (lf 3416479)) (node (lf 12752183462) (lf 136903762043093) (lf 679987) (lf 15302312036)))) (node (node (node (node (lf 1335431) (lf 15436611686) (lf 1335431) (lf 1335431)) (lf 104466222637210) (lf 122060489179290) (lf 8389615707)) (node (lf 100615985488019) (lf 55531042086981) (lf 53332690051153) (lf 3326211)) (node (lf 123705863954589) (lf 120410416439491) (lf 136904835915977) (lf 3490135)) (node (lf 11611234469) (lf 8855378520966094717072) (lf 140203907735727) (lf 16107217008))) (node (node (node (lf 1237127) (lf 117661971955796) (lf 1237127) (lf 1237127)) (lf 106115557138605) (lf 123709890977997) (lf 141304224522429)) (node (lf 102815008792731) (lf 56629748359235) (lf 9445746397715736690848) (lf 3326223)) (node (lf 6778298403) (lf 14832738507) (lf 130307900137643) (lf 3359079)) (node (lf 7449468967) (lf 121510330671253) (lf 111225898279995991999184976) (lf 1474577))) (node (node (node (lf 1695879) (lf 139652339056726) (lf 1695879) (lf 1695879)) (lf 140200686117023) (lf 69825498701911) (lf 140203706269886)) (node (lf 6241394717) (lf 127008023109831) (lf 13134568226422339960868) (lf 3277117)) (node (lf 319497) (lf 7449731147) (lf 68727060930605) (lf 3482023)) (node (lf 106114751783085) (lf 122060220711062) (lf 8892402629997261095088) (lf 15302295652))) (node (node (node (lf 3422740499) (lf 16644882534) (lf 3422740499) (lf 3422740499)) (lf 1153027620231053472) (lf 140202833862871) (lf 141304224686305)) (node (lf 4228112411) (lf 7969930299079227113608) (lf 130857387475110) (lf 3195211)) (node (lf 129204361715875) (lf 53331750412361) (lf 69826572574799) (lf 3539325)) (node (lf 104465886920854) (lf 123709622493385) (lf 2040021) (lf 2031798)))) (node (node (node (node (lf 1597603) (lf 16913006716) (lf 1597603) (lf 1597603)) (lf 1548349) (lf 53332555816989) (lf 8523833403)) (node (lf 963857191810515078) (lf 117111478853827) (lf 106390194929471084095471648) (lf 3514795)) (node (lf 1008894837821505680) (lf 981897982156300482) (lf 136905372803273) (lf 3490139)) (node (lf 12684992677) (lf 5704933443) (lf 140203773485263) (lf 17046741118))) (node (node (node (lf 79174032212100) (lf 126458065109076) (lf 79174032212100) (lf 79174032212100)) (lf 9298023808194401697948) (lf 139103053766869) (lf 69826438225983)) (node (lf 120409073885339) (lf 56630687883331) (lf 6778806339) (lf 3277083)) (node (lf 1026919682631049348) (lf 15906513101) (lf 1071986469458493610) (lf 3506535)) (node (lf 12819243183) (lf 103367511432038939215151174) (lf 111225898279994892218925104) (lf 14227767313))) (node (node (node (lf 927837191354318982) (lf 131956428636256) (lf 927837191354318982) (lf 927837191354318982)) (lf 140200551866527) (lf 52232909938767) (lf 70927023743073)) (node (lf 10805813403) (lf 1646665) (lf 61029942616135) (lf 3490115)) (node (lf 32438613270563) (lf 14027448523) (lf 132507057873069) (lf 3473779)) (node (lf 864788446912544912) (lf 5973401685) (lf 974947) (lf 2031796))) (node (node (node (lf 10403111059) (lf 16644915306) (lf 10403111059) (lf 10403111059)) (lf 5033746499) (lf 122610245099727) (lf 141303956119745)) (node (lf 10805829783) (lf 1663051) (lf 7047274597) (lf 3211601)) (node (lf 1053937981860438178) (lf 62128917192781) (lf 69826438324271) (lf 3441023)) (node (lf 33539064487979) (lf 1117012018962530504) (lf 1876149) (lf 116560715481146)))) (node (node (node (node (lf 1122437) (lf 123158724870216) (lf 1122437) (lf 1122437)) (lf 106115557187765) (lf 53332555767885) (lf 2072701)) (node (lf 10330573015638220111880) (lf 117111747322053) (lf 123710025212065) (lf 3244301)) (node (lf 3422855203) (lf 5167996997) (lf 1117024664621449416) (lf 3440993)) (node (lf 1433647) (lf 6107586627) (lf 9372026984762366017742) (lf 15301640199))) (node (node (node (lf 1679517) (lf 139652204838996) (lf 1679517) (lf 1679517)) (lf 106115691405495) (lf 139103322218653) (lf 115457101795695841518534718)) (node (lf 120409073868947) (lf 98531217821735768159698950) (lf 6913024035) (lf 3162411)) (node (lf 100617059360931) (lf 8707854109071898132676) (lf 62129722712165) (lf 3457387)) (node (lf 16040452267) (lf 103367511432038389123694614) (lf 132507191877809) (lf 1491124))) (node (node (node (lf 1319057) (lf 126459138850916) (lf 1319057) (lf 1319057)) (lf 106115691421857) (lf 69825364451359) (lf 141304359002305)) (node (lf 12684894365) (lf 99135754527527676485877768) (lf 108203214755541699262988326) (lf 3227975)) (node (lf 10994520702001000833058) (lf 13893198023) (lf 9298240007367613317292) (lf 3187075)) (node (lf 3959840787) (lf 6510288981) (lf 1007699) (lf 13423263816))) (node (node (node (lf 46731190509587) (lf 138554572243056) (lf 46731190509587) (lf 46731190509587)) (lf 13624713411) (lf 140202699612319) (lf 9482770506747171569856)) (node (lf 14966579355) (lf 12175256455500821782594) (lf 7584161893) (lf 3391829)) (node (lf 3020251173) (lf 101553901350691461298487312) (lf 132507192090855) (lf 1474693)) (node (lf 34638576050203) (lf 104576584825608357357961242) (lf 8523800663) (lf 126456320278586))))) (node (node (node (node (node (lf 1335429) (lf 139650460008506) (lf 1335429) (lf 1335429)) (lf 103916399583387) (lf 122060556427418) (lf 140754200363224)) (node (lf 5838659603) (lf 55531042021443) (lf 9371954918370892693662) (lf 3219847)) (node (lf 6509830175) (lf 129206509478091) (lf 128108608659657) (lf 3408215)) (node (lf 7315365933) (lf 132506252353741) (lf 132507192058063) (lf 15033171973))) (node (node (node (lf 319495) (lf 16644636744) (lf 319495) (lf 319495)) (lf 103916399665309) (lf 68725718556749) (lf 14020102025499227422780)) (node (lf 50031738740763) (lf 8412670172896167501956) (lf 8302034753247350751392) (lf 3244303)) (node (lf 11476983971) (lf 6241755205) (lf 109412288176133265261609002) (lf 3424613)) (node (lf 4228243499) (lf 12544200349672429617172) (lf 9372022478413690945710) (lf 2031751))) (node (node (node (lf 9961593105864873607174) (lf 131955757547606) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 106115691372703) (lf 69825498701915) (lf 140754603065534)) (node (lf 4093878299) (lf 127007486189767) (lf 13134568226422340206628) (lf 3277107)) (node (lf 1035923583015338118) (lf 7449747535) (lf 68727060930661) (lf 3408241)) (node (lf 1450033) (lf 122060287959190) (lf 141303419314353) (lf 14362771542))) (node (node (node (lf 1812111379) (lf 139653278580836) (lf 1812111379) (lf 1812111379)) (lf 1153027620231151792) (lf 140202833862875) (lf 141304358904001)) (node (lf 1302559) (lf 128107668906181) (lf 130857454854310) (lf 3457353)) (node (lf 129204227498147) (lf 16040845519) (lf 62129856929839) (lf 3441021)) (node (lf 12752183446) (lf 123709622509769) (lf 13651140118577370775602) (lf 15436529766)))) (node (node (node (node (lf 1597575) (lf 15705047146) (lf 1597575) (lf 1597575)) (lf 855787295844155546) (lf 1810525) (lf 8389615675)) (node (lf 118209782145171) (lf 97926681079912863791333380) (lf 53332689952801) (lf 3350935)) (node (lf 123708011454623) (lf 129206509461699) (lf 136905372803301) (lf 3359067)) (node (lf 12684992683) (lf 8855446076609906966672) (lf 140203773485287) (lf 2031621))) (node (node (node (lf 1368199) (lf 119860995244116) (lf 1368199) (lf 1368199)) (lf 106115557138589) (lf 139103322218715) (lf 1153060608667254972)) (node (lf 120407194837147) (lf 56630151028807) (lf 9445746396616225063072) (lf 3522835)) (node (lf 6778363941) (lf 15906480331) (lf 131407411765419) (lf 3408231)) (node (lf 7449600047) (lf 14295802005) (lf 111225898279995991999184944) (lf 1474705))) (node (node (node (lf 1433759) (lf 16644784218) (lf 1433759) (lf 1433759)) (lf 105015911309487) (lf 53332690001951) (lf 2105473)) (node (lf 4093878293) (lf 7896134315035445444742) (lf 15638241477) (lf 3350935)) (node (lf 401445) (lf 6375989319) (lf 68726792429645) (lf 3359091)) (node (lf 132503030849709) (lf 1777753) (lf 9445818464107209818288) (lf 15436513382))) (node (node (node (lf 3422773267) (lf 138553901154406) (lf 3422773267) (lf 3422773267)) (lf 1153027620096835744) (lf 123710025162911) (lf 141304224555201)) (node (lf 4228112407) (lf 8560226109437932765320) (lf 1908841) (lf 3244363)) (node (lf 129205167055019) (lf 62128917192783) (lf 69826572574767) (lf 3359103)) (node (lf 1531963) (lf 136904298930377) (lf 2039989) (lf 16912924796)))) (node (node (node (node (lf 873787397950718084) (lf 17047224446) (lf 873787397950718084) (lf 873787397950718084)) (lf 68723570860077) (lf 68725718605909) (lf 8255266907)) (node (lf 963870386419851398) (lf 125907571876035) (lf 106390194929471083827036192) (lf 3383707)) (node (lf 1008911880453079184) (lf 1053955576194228418) (lf 1117024664621465828) (lf 3318163)) (node (lf 15906218149) (lf 5704933395) (lf 140203773485231) (lf 1474567))) (node (node (node (lf 630813) (lf 128657088397396) (lf 630813) (lf 630813)) (lf 1564735) (lf 121510733455517) (lf 115457138711704186634747998)) (node (lf 102815008776339) (lf 56630687948871) (lf 6778806307) (lf 3490077)) (node (lf 1368103) (lf 14832738501) (lf 129758144315562) (lf 3359083)) (node (lf 16040468655) (lf 103366625961301253300994070) (lf 132507192107241) (lf 14362001425))) (node (node (node (lf 270353) (lf 16644833376) (lf 270353) (lf 270353)) (lf 140200551833775) (lf 69825364451415) (lf 70926889525345)) (node (lf 10537361557) (lf 44535120453701) (lf 108203214782563847118798918) (lf 3178821)) (node (lf 58827831877675) (lf 14027448519) (lf 132507057823949) (lf 3506547)) (node (lf 1080961229026328720) (lf 53332287348809) (lf 974931) (lf 16912908412))) (node (node (node (lf 84672462880915) (lf 138554169589866) (lf 84672462880915) (lf 84672462880915)) (lf 6644392003) (lf 140202699612375) (lf 141303419248833)) (node (lf 14966595743) (lf 58829979623499) (lf 62129454243913) (lf 3244369)) (node (lf 1053944579064422562) (lf 62128917192777) (lf 69826438291535) (lf 3473791)) (node (lf 33539064487963) (lf 1117015867454554312) (lf 1745077) (lf 119859250413626)))) (node (node (node (node (lf 1220741) (lf 125357748158536) (lf 1220741) (lf 1220741)) (lf 106115557187757) (lf 68725987057749) (lf 70926889492573)) (node (lf 1269787) (lf 7822338331541218279556) (lf 123710025113761) (lf 3260685)) (node (lf 3422904355) (lf 7315497035) (lf 1925227) (lf 3490145)) (node (lf 3288719403) (lf 6107586579) (lf 9372026984762366017710) (lf 15301927012))) (node (node (node (lf 1679533) (lf 123159664394326) (lf 1679533) (lf 1679533)) (lf 106115691405487) (lf 9298154428528259072156) (lf 141304358887647)) (node (lf 837756402579759250) (lf 113812943986883) (lf 1876069) (lf 3195179)) (node (lf 127005338427555) (lf 1695823) (lf 68727060930667) (lf 3285391)) (node (lf 12819226791) (lf 122610110881943) (lf 141303419347177) (lf 12483723322))) (node (node (node (lf 1450129) (lf 128658162139236) (lf 1450129) (lf 1450129)) (lf 141300197744829) (lf 69825364418639) (lf 141304358969585)) (node (lf 14832378013) (lf 99135754527527676485861384) (lf 131407277777095) (lf 3342663)) (node (lf 10994736874783114616866) (lf 14966972619) (lf 1957999) (lf 3219847)) (node (lf 1378133375235407890) (lf 5973385289) (lf 1007667) (lf 14362787926))) (node (node (node (lf 5704491029) (lf 139654083887216) (lf 5704491029) (lf 5704491029)) (lf 13624729795) (lf 140202699579599) (lf 9482761497348356702400)) (node (lf 12819095703) (lf 12175328513094859710530) (lf 7047258185) (lf 3424597)) (node (lf 4094009387) (lf 114912858317001) (lf 140203907735787) (lf 1490949)) (node (lf 94905178124558541550600218) (lf 122610379350219) (lf 7986798679) (lf 128655343566906))))))
set_option maxRecDepth 524288 in
private def p2477974 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22e2788992804b009404542b980520ae215ec02905790aee01482ba851f006c147429180360a421bcc05b06f10df602d837c86f7016c1bd438b8c1622ea030c0611309008e011891c85a7008c48c42d180620b4a167c031059d0a8e01882d083b3008c15141d780c20e2a0eac061071d0206030838c803f007c040405f80be075a08bc05f03a9044e02f81d880bb0174089403580ba045a015c02b006905ee0bd86d6822b017408a429f806222da049c02d012502560168094812f00b404b4149805e05220a2c02f028904d6011829e8107007c0414021804204d20a3c02f028d0a9601182a48543008c15042a780460a9a098c021026104ce010813292fb0cac4be4235804608d24e1c3f5094927061888530937f0b5c2d649bd8622164429849bb86220da239ec74d0e7926e6296840a8e731d9439c49b78aa6155402046a38d46011a4dac4710c9526ce23686489363114c31d49af88ae0e641da49ad8bc213124d5c53f0c4920be209882e866b172c19a85d092af19441bb8957125d26a63b187069337266c2d649a78c121892342c68500051b663ac86d8934b049c105476f8ede16ba4d1c60d0826188a4d0c5710c6d267e0b8820a92ab11dc326472d92aa1cb24cec677071217424cdc62513331d8c3a34997826e02140f545598426082c06c88a08aaf15642ab49958c1622fa36dc75d0db5264e25885fb0ad213624c8c7df0bfa1fc24c7c8710bfa210a4c6c14103d9262e3b3871d084a189c065849292d725ac31c425f84be0792118c03d007e08c24c4c3770ac213dc29f85ac930f0f4449e4985866a0e2a492c4b112491d463a885e691cb00bc47249838b1a094c323494187b60e4c4a049818f4e01524bfc4b1096621a2351c75d0d4525f613e831691e3135c47884c48e530e8439484c892f709440f649638bfe258a4bcc099092525de30585410c4524be304892e92eb182431146e38dc625ce01982da92e3151c145896f8c4623d41d046ff8eb61bfa393c75b0e4d1ace3ad86b292d725ac3bb496d84fe1032372c75b0dc90f8e1f1889292d71ccc26b49698c2218e24b3c58f0c89259625885470f75258e1da84d70e171ccc385494587ae25124b0c9430c6d257e11b81e492bb1ddc2d9874b8e9a1d2a353c6a7008d256e32e890e8e3f1c8438f49598c1614fc3114933802602f449949578b5a1dbe3b789558ee21d124a9c5a50a6125464838626929f241c31b494d8926189c4a5c7630e3524ee308893a8297052c2d74949918a1bea4a3c3db128b0ddc24849438eea1cc63ad8730914b17fc1c882b105160ed445283a092830a2c1d0493f8cae188a49ec391074124ee2b1863692730e441d14937828213b249ac14109d124ce18b840c926315c426b492f889a18da348c6910e4d24b62b884d8925715043124929872a0e5c44d45438966150c14684c48d0b1d7c342469b8d36011a480c90105b11a6634c80388f770a2c26246838f7617bc3d746818d061a02493c2b10769249614584c512471ca41d04741808e15ec35587170e81056e0ab815b07fa0fec05280a905f60bdc44d46eb8eba1baa11ac27d06560a92119c235007608ca490c589123f04fc2734909859a242221ec33b008210f42ad491d866e0a7a48dc2cb123613941e685890b0e024402a491b802a0b2c27284e90b12051248cc3370549244e489850109fa207a48bc5890ba1245642084f11085244e43084ff1049244627a84ff104110ee07a80ff04d510e621d8438921f0924324490d858e1392485c46b09491b9e3a686e69213161c27246978e4615a434b876f0c79241e4698760920b15fc45a490391920ed2384c75b0e111c163b8870491e3231439146ad91e21e3a1a3c345068d1a3e023868f0d59240639687710dc123fe1cc844507f923f62fd85770c6d23ee05e82128aaf155c02048f991a61c8a466c01b0032233247bc24903cd23d634886fe91e715a425884d691e317bc3bd48ef847a079a476c44d0bfa18ea475c47f11d3166432248e785921392472c1bf00a9238e12381e6868f0d1c31b48e188c60f1a392c7650e490d461da83510c6d237e2b68636845308a410648dd88ea0c4420648db8b0a191a3b1c7650ec52366121889491af0e2425648d588f20f32381c42b080d1a5634a87028e531ca43a687008dfb1d9437e48d38ee21dba468c4770799233e2098626919b12c426446c98d2e1b22463c2c9118d1ba634a86e891970adc1da835309ad2326384875b0ee91b763ac86dc918f0f8c1e448c58ee21cb2461c28b0991230625884c68daf067c0ae428f84e60c7417e828f0dd61d7436b48b786ca22da45fc4b30a7a149a45ec57d0a7122ee25985410a4922e63b087378ee21cda45bc1c300a922d632f86449167058410747338e9a1cca447c88f000522c6071820c915f02f420348ad850e1312349c6930e512296452870491571014454c33b0a61229e12a820c914b1a5c37d443988720102451c25304252286299853903320cbc02046a5837e04a234dc6a50d0f00e4343869a913f158426c46818d02000a44ec3130a6d226e00180390d021d7434c48998622225e23d8404912b0874106489385920f12448c5ff09ad0afe15f830d0501223e02386850ebe1a92446c6a5008d1a463488766911709f4298488990c621b4278887a910f20ec42483d110ad) (ReplayFast.packedGroup 6 0x1b1438c89f0806f1d9c3b086c507fa0fec05481fb069a261435c40258f96107c3ea83dd0f7a00943ba87730ef21c9c37f87630e3e189c31189f91422085410b8219125100963ea87bd0f821f2c1ee841f0f5a1e5c3bd8a150ece1da43b5876d0e4e1bfc38f89f1004a23b431c863b0f8e17ac221845307821f34461888d0d461074379803700fe04241d183a7093217841ca828b025a0dec27e8547098d009620f83dd13e21bfc39387c10f5a1e5c3bd8237047608e44468025099617ac24982170f9a041404d812f0aa209b41d181c7072a05540c440258f2e08ec3d682390d4e1ac444686b30dfe1c9c1ee841f0ef6110c22687c7141e27f410c807f02120e8c06985e10bca0e540fe8025013a05440a68120942b1f2c1ee87d513f2284431d4a058b9214c4471c32903ad10763e58453083e28143d687970ef610741e0c55f033a15e42b787cf0fa6142430384e512120f044718a1292531dec3d6841f09220c9434386f5092604143e0879704d209141238a13067e17ac3e6875312520dea509c7af0016003c00686ce940b1f2c22687c708a2114c29d87ad0f2e1dec502888d141a1a1a508c7cb089a1f1c2288453083e188c29d86270432085c3d687970ef62834343888d140a18e43ba87270dfe17ac3d687970ef61f343a989290fa61f0c1f58a00940b157c2bc85750ade1f3c3e887d30a122812265c41f07ba124c08487970f5a27c4265888c941f107c50588c3825e154446187c307d60f1430382c909de23043e749fd8f2e1eb4446841f09971dec3438a0d083b282c44686870d460f7420e828d00f627f44fd812d099527e63e08239047608dc20f87ad0f2e1dec0f786270c46085410b82190a7609a4133810507ba2834343888d08a2124c38c88d30c6e23f42af85730ada1f3c3e887d30a1214cc0e981d113f128362a78a0b8bd61f32502c5310b9224244738a049253230c145854f025a24a41d0482f883e20ba483c9070c75282600686ec86e3108c1b84a078ae221b2502c30b03ad01ae1cd806b0771280e074849294031454303435188be0d42481c45f120623f24f8c45113e10a1635182851119053e0a785ae93ff142c47349fd80fe01ec142c699050a1a124fdc4b7096a1a121cbc44d13d90e561ca83970d090096035802493f3139c4fbc12702e527d64f98141079a11d44f449f382820b344f448c3851613fc1d085e111851076351888d0d32107414683a6850b0e5414283a093e30d1c24849ef851613320b3c1670a6527b61c883b893d70e4435c49e9801e002c01749e780660b7a4f2c35f12f9278e1d0828b0f8527862be84e4883b108420e868693bf0e541cb868093bb0ddc1f08490873f0e7c34442bd84e20af24edc4470f91276609d8139111d0dc61b8849093af21cc1bb882293ab1bac34c481d86d60b6240cc81910620f4c40e481987a20f5c40c48c9919218da4e9c2b112c5208628285131041274628284e4939f17b43ea49cd847608e434d49cb8152226a4e4c05b00ae125a4c9c9930fa9271e362873702b6149a4e2c7d90bfa1f1a4c9c5e90fad262620e828d0741261625a84b7111d25961cc83b892af215c209884e925f11fc240800e925b05c42ac437586ea0dbc34d492b8fd215043f2492581fa030248ec1bd038204a248dc13f09d922960b889b70a651fde4db85308f57014c1af85390e4205ca3d4c50b09c91e9e307860b0ffd025e08080968f4712e42fd892c8f4317ec3f347958f2a1e7e43c854110cd1e6e2b085248f3303f405f479590f21e2c433479392fe1e362a084c48f1712cc262475b8eb621cc2a088608f130d9c2d28781809e121a3b8c5b90b7e14c23b2c60f0c12201a3afc10101291d7627e88628eb714fc2a3885e8eaf1d543ab86228eb3023c0f347578f96104c3e447558c1a183c3fb47538c1e188c2a387cc8ea3215c1ec88488e9f00f405f474d806200bc276473f8a621574390c531032214e238bc12f11811c561e988a4871f194c1c7438d89e20e32388c60b1255005e3c680168e1f1e0438a470d8f261c42376c7910e1d1b563ca870c8d9f1df437640558f161b52015c7890d9d007600e802a801f003c02a400d801a0152005c00b00a9005e3d180168e2b1e6c00b47118f52005a387c7a7002d1c363d580168ddb1e6400b46d58f42005a367c79f002d012e02580168093012400b40318062005a017c02f002d01360268016805b00b400b40398d9e00e2001c6cf0005011e38b80468d3f1cfc34f468d8e7e1a32345c73f0d151a263ac86888d631d6435846a98ebe1aa2369c75f0dd91afe3af86be8d7b1d7435e46b98eb61ae2090c75b02411b463b287508d971d9438846c78eca1b2a35bc7710d6d1aae3b886aa8d8b1dc438740d38da2034a038c6d100e109e639082788d431c8435046c38e421c5235dc7210e1906263a681888bcf1d5c2f346b98ea6179a35bc74f0bcd1abe3aa85e684f31b5413c46ab8da609e20efc6c703bd1aa636281de83131b0c0c441218d760482069c6b901a51a8635b80d280e31abc03840478d56011a34fc6a9008d00e635080388d3b1a7401c468d8d3e00e2001c68d00051a2e34580028d131a24001415b8c32056a48cc5fd12ad23c625888f091e713cc49248cb801e246a45dc5ff119522de27b89648daf195c4c4438f8bfa24ba1c6c5fb11e5)) (q (ReplayFast.packedGroup 6 0x11ec32640e981d203ac31d4a178c9a16e43244a15837e051a508c1c1028d283e33382490c8d0d0e1a1837c941b105c306862694170e4c20b83a2940715fc33f434f869e135a4fec1b90a65228e0b788a293f305d410849bf8ac625a24d8c673140126162b1899492bf06e42734927828a13b2466c4470c2618ec1fe8237013e0832366c27305f91a362278a0284371a34366821a8a5f02ec206852f042522de10e820a912306dc02f47b78c2a08ec4d847b18cb61912191c321064624f23d7c4670c911e1e0b7853289871d8c26186228f0b15f44ff44c38dfa1b4426183a08f071c8c262448d856212e4246474989ce13b428682ce8e8b0a34143889a8e5b1adc3b0470b86be102a36fc0fb04b519ae2ff8926891b158444843e5807a00ec2ad42d78bfe0eec38584dc85130ad415b888e84e308340c7821283571c943a3414f84a2082a02dc05b098903c6203840d01c60cb4020408b826e257a02cc6510a8e12c427885fb0ad2016426b872f0e621c943a4814f1181016632885690bf6182416b8639035608dc31b84f10962151c02c87490e8e1c9c398876311821314466808b0c46189409b832701a2061407881e50f6103c6014872c80b3182432885690bf60b5c31b834f051200a431c81ab01e213c4258854700b216b4351868f0de61b7c13884c50d261da43118323091a0de2138c34f04e20c8415c844d06f10b5e2b484f10ca21dd43bb87270e621d2c3d742898ad217ec27884b10ca218242a382890c6e1dd43bb87270e9626fc262428985620aa42b484f10ca2110c14480590f6e1d2439388b70f6a1ee41f283c48513110c158856909e219443048547051216b416b836b06ee23343c387850d261da4311878f081e1e0c1f4866a851300a42b485fb09e212c432886090a8e1d243a387450e4e1d8c46988c1098a233431186250c72061414480d103561cb6343898485af00a42b485fb09e212c432886090a8e16b42d7837305ae1314391869311a61da431c86230c4a06ac4c280d103061a1a0d5c56909e219442a381ab0346022c39685ae93a311fc2cc864c939f19a44d9499381f2024a4c2c34f01e2223244fc4b9113d2576006800f0059242e1c1890a8eaf0e4c1fe475383a6173a36cc11b02fa057a335c675094916d62148427139916ce3b086c507f5153634a85e68a030b8413d82a0892f18dc49d856910d1109647c893a80b71a4c357405980b601642d9438d8c2a08e416ec56f0c710af625c86d0852300e437c41cb8966054629e84c4819b0f9c4494025804a1f5406681218ce61f02066c7d50cd61f6430a87ad0f2e1dec3e580250fa60334221845308a211343e381210f8614041bb8291057a1a8c34781cb0dbe1d9c3b086e511a618e42b483e102a10af62b781c90ead0a461bb8501089a1f1c2288453088618543d687970ef608e435183e10066072c3b386e505ba0aa430183c483970f040a686990846152c311414d884a086431341218c2a0fac1e283c705520b2416282c10f9e15a409086390eea1cc41c68a0a824308dc3de8091011e284c0aa86ce819b19ac3e987d50fb218543d6877b0f9604842808377019a18ec3ba87730eee1de437287630e961c7c1e0814d0c2a1f4c31d87730ec60f043bc871f0f9604843d687970ef615bc2b6837707c227741b88497084a0af2066c7d90f9619ac3ea87d302420ddc28086150f5a1dec06686370eea1dcc3bb87790dca1d8c3a5871f078205362d6854b0a8e0ddc28083e10066279c4ee82dd04e2109420f82910db21a72066c7d9047208ec3e5866b0faa1f4c09083770a021eb43cb85690ada1a3c36f80cd07c200cc0e5814d0ecd072e30a83c104721e5c3d6823b0ada1a8c3bd83e10ea503362b683770a021eb43cb877b07ae25743b4876b0e961c7c0668371139a15340e585b492bb0f5c11c823b0f2e1eb42b686a30c2a1dec1e0875392521b9430a83c10ad21f3c2b6855f06ee14043d687970ef600cc4f382dd055227443e68753051210944e649298e3a262c1b886988783085c2a6862482431f0c1e08615024218ea473c7090dfe27b404c89388f5f022c2a3814b11811df614189868783185411b87bd078218dc090c7730ec61df420f81208efb17ac3a943c18f5e1df42af85690f9e143427384e50282050c16182c7078200ba461c6ff0e121c7c49c897913d919ae01287d70faa19ac3e0475792ba18e20a6c6e5029912f625e813909b11c6613e832b05411b8638f84948d670ac416c46b1876a132e26582d88a430e4c1d0405780b6015c24a437580b60dd2265c7050dc112661c883b4883b143447343c193d202340f3431f87d6224a16fc6c50e310af6083869a83e707cc20241fd882a07f213bc8750966218a066c377128a033424b41fd814a0ff20f9c0fd081506260a184ec82ab04f40f241518066053616e82bd05bd04862f687c481a708ec11c888c804b264c0f787650fb200944e787c4813b154438b40378c7608e411d86270c4612444f88217064a1a6a012c7ad0ef61f2c0f7841f004a1f2422383930faa00dc3ba87730ef21d8c365871f0eae189c1fe83fb030e0c7c10c81f700721ae437882770a420bfc1a0809b87ba124201bc7c907261f2c223841f0f5a1e5c3bd81ef0c7618dc11d82390bd61f3401b87570c4e061c506821903e61a1c1fe83dd111a) (q (ReplayFast.packedGroup 6 0x27a633187c093671a0c005895c92931f4c51d87ce927f05ac1054333927e103420280db0666110249fc35506520752497c235081a101406d833708811566341816f0ab1249612b89158b2e191a480c90109ad132e265866a906f135c4a4893c905f1a0c006800f00161c323fac66113661a0c1f4846d078e19141e2877f81fe0a7a31fc6610c8900a6341825904ae2a62013ca9d0baa174c2f685eb0bd22a84013863f108220b4425802908e20d8c1b38359107e191c20f864f0cbe18043018847122a226c3bf4029954217a4013863f109617b441685eb108217542e986490c9a193c330865f0c02180c2af836506b600a441f88471496107c48a877f90362a8c529463f88fe1924326860306ca0f12013c5e90bde1f5c34185ef0bd617b454f8aa1004e198432f86010c7e1934301864f0baa174c3de81e70f8e1f4c3e587cd0f8a0f0c278889b083e007452987c305060bc231fc0270c0617bc31f877f0f6a1f860f287bc8f6b0704017479d81220f1a3bfc7c709b70f1c02bc0910f79009e2f780270f8d00be34189e8805315042a388450afe211a013c6490bd217bc01487d70c8e16342f780270fa500a63418481125e0034005870f005e00b40f640278b52192423b89b30c8e157c2e985ed0bd617bc2cb81bd03821d6c01387cb105e24fa013c5eb0b521d6c22185d50bda1d9c3b087310d8a009c02b882f0052249441b87b50efe1fd202bc5ef0f9500a62f585d50ece1cc4013876b0e3e1d8436285a90eb6110c20f8657124a29643f080570efd009e01480270f3a13c426d47e18bde1f423bfc7610bae17540f2877f0f661f8252cc5ef0f7d249622185d70ba6084c105809f01b20ff449287e100ea07b252ac09f0425177627985dc946b13cc52a489b8cae226a3c9c51f0f2524c632a89308b3f13c451a44f78bf613da2cec59d00a6167a2eec4b10bb9292e27d8a5892df182c4b7489b89f629fa00cc01911350a26014828891cf0f5447349d9804e27621a8c5fd06a128ae1ea8a2a926317f4546461b8966292a1a9c5fd06a50536307814c8783183c1e041fd8c3607f238bc4f50e2d1eae1b387aa89ef12e4498409d89ea0272246c4f709191a7e259869e92d315c44b44a218bfa2882552c58f09d927de0dc89f685470d74151499380ea264a551c28305d52a862ff8a9f8bde1f3a02ac683001a002c0078054953b17bc3de85ef153709243e04a99801623944ae81e8952f22d4284836309c92436486874c952b17cc3ea4a2f80ea28ba3a6c6830016003c006874c91cb1a0c47249e9801a27a2549c24903c92a4620f8986951f1ba416c4a8d889a24ea545c25103c92a2600980be91871d9c461876a950f194c4ba4a5589622952542c12502610ace34482b309ad2a0e0b88532935b26b41d04a81802a0a9253fc28b14fb107c5294119896e04642634a7b91ce124a53cc4ff098929de20f897494eb142427249a98bfa11341c8841f076a26a44ba4a7389621362538c14114df0084094439787a20e5a151c27f054529b600880be94d718ec07783b886a7022423083b886a31c144698350868b0d141a985ac94d30c4c2024a67820e124a532c541098d0a46148837a94c71bd41bd4a538a8e294c262496f8a7e25ba530c39113a5297e20f89588d3f13ec34f4a5d817a102a52dc6d7083e1d1c3b1895894b30ddc14585ad0356131252bc9430c71295620f83db0bbb0a2c47984c50bba294e34987690c45294626287250e0d293e04b80768d17177431b41df8d16077a526c23d149a035c44a4a4d8bea00ec11e81e103ca082c0938130949714f42924a1583d228540f349698bf625a2524c013003d1a960b885368a570894113804085bb14ac0cb86a50ab1068e0d182dc8f77188c313854b04321a621f8c3f10d87007417746b58d861de234fc53d0f750e7e19d80e300810e761ce839e8ce7035405f40c58b0e11ac1b440ab8d96184c1fd87570c760d340768067018a06bc34f86a7111a1ad434489fb0156076c368437187120fb4252410b8ce60dc4134810b00810dc6339836d83a6099a065c3710922124c1b680cb0d35148e3b086c50ece0ff41fd81fb0a461ae2523c24d0c91291632e8a438b36271e12586468f67185c4e3470f8f660034005800f0e1d29061c48677095d28f62738a3d09c928fe1618030947b0b0c0a080308e171c2c2034a3b8ac21f42078c58f09c9001600280f092bb00144ae49f3800a27ca4f4c00513d127d600289f4914b0014452492d800a24b2025c00500951fde00287f680930014024402d800a00b2026c005009900be002802e80630014018474d800a1d322abc0050aad15660028558936f00144db443d800a10f221cc00508710106002804091430014450420f81c6036c1074a398c26115c31b4a3781b202fa0bbc177033528d62a388c0946711342484a318712142c177489b825e04b444d49cf87de26c23c3c249139d0d0e2c9878685b7163c32340338066279c1a182da945f03e404a4a2d88ae24ea515c4f505620a2c4b94a1d80662872514c09103d9289e22f88fc944b016400b49fd828e07044fe4a2384d209942e3867894430e6422b83b8943f0e0c2e44a1d855a0b6a3c8c37d05b10026042823703cd001e1288646800b002400380050f2217bc36743978bfa0e5a50dc40514330d9c29840eb8b2a) (ReplayFast.packedGroup 6 0x1f3402c87d30ce217b43e283190912132c2e48a4f1426040c3584a4f888601643e9867108ca1f2420b871514571f0c3f0c3ef0c0d1ac634185ef0bd61f342f687c50886188404187cf0bd21f5c02c87d30ce20c6424481930a7612c430485fd04020e4407b846901fa1f2420b871512ea1cb43e1876107de234c36284af0c760ff41cf81fb041a1efa265c5ef0bd21f5c2f587cd00b21f4c0e887c0891312c41c885d10b9e13bc28a853b0f860f4c1458a510cd50c661c8836b07121f0c1e9828b056213cc26540838bfa188422182010bda17bc3e283910bd61f3426980830ce2142427384e505520d8c18c8469142606cc2e8836b07121f0c1e9828b09fe1ac218cc5ef0bd21f5c2fe8631088617b43e2839107621eb42f587cd0f2e1f24244841701ce040c07e83190fa225dc3b387090e830f541da4319882e16a4304851f06321d844ba8a0d0a7608542e58533041a062c4fb431991a61b1431d863707f606bc1a68740810717bc2f487d70c1217f43108443040217b43e2839107621eb42f587cd0f2e1f4c2a387e10fa2020c3e4841712ea1d9c3b086ff11a61b1431d863707f60ff40d7856d05ea03b439f888d06321b4c17f89b1850e0f541d040838bde17a43eb8609088611942348a1301061d84469863b046e1ef43a4c14303c9020e2f7846508d2284c2f487d70bd61f343e985470c4a08544d885390a66100c18583130aba00ec0cb8a010d9e1d242f685ef0286020c5274a01827e04a24d8c5ef037206ec0d884e70c02261613387c08fc317bc2f487d70bd61f342a38609088617b43e284b312761dd43b987270d721d8c39c869f0c4a25d44c287c3042a105c0a981f50a1a1f243df84e708ca11a4472820a8c43110c10085ed0bde1f141c885e90fae17ac3e6855f06ce18843f087d90bfa182431b87750ee61d8c39c89b1082e1f242348a13037a070c2c485930fa61d6c3e889850c4a12cc10a86b913a7082c0fa87be936325d44bb85470fa215f43e947e186ce11cc2cd8a128c430d9c2af8443040217b42f787c5072217a43eb87ad0ef617ac3e687970f9e12c427a87e10fb211cc23386430c42284c3e487d3037a165c30684170a8e1f444ac87610d8a1ecc1fe890194aa1efa3f0c5ef0f9e17fc2f587cd0962157c10085e90fae016430487d30c6e19c43ba873109ae0ac4319c7c307de2802310c36708e6163450942018bde17a43eb863304021f0c310890106ce1ed450981c30fc124062f782010f8618cc2f487d70c421e3632785ef0bd21f5c30f87d908e21b8e32386c79426092c3e0461f87de187a310c3ef08e61f6430fc6510bb71f044d887d2840318cc221864f0bda17bc3e28391076217a43eb85eb0f9a0b541e9828b0dc61e3448087cf1222274c1548363059e0ed413f87070dfa1b1c30f83a10bb6178c259840f0c42105c3e887c90a7211a420581531426027c100816f0f7d274e32785ef0bd21f5c27284ed0a121f4c32887d908e211cc4728646922317bc2fe87d9153a191a480c28b07a60e44258866b0c3e1c1a3c6c28b07a6110c1c8855f0f1a1f3c25889d28f1b0d9c4808a1308e611a43ec87c90ca2105c3e9893d0afa1c043e8869309661e32480c5890b361f4c32887d88dc717bc2f584ff0f9918ce2f785e90fae17ac3e68a990fb219443e087d3139e1f0c27f85ef0bd61f342f687c50bd21f5c54c87d90c9e1f0432887d3139e1f0c31987cf0b7a142427282a905160f4c1c883b10dc61bf430f83a10966103c20b87d10f9210141888313059d18ce14583d30bfa0e4425882b109e6187c383872f0cd618cc26b461f8e4a1bf4262861f074116f62f585ef0f9a17b43e289cf0f860a2c1e985e90fae17f42af8aa3155624441b585bd14561f3c25882b109e62402515c5ef0b12284c087826c922317f42f785e90fae182455185eb0f9a17b43e289cf0f860a2c1e98911021e12ac134840f042a24f438086ff0dce1d9c51586290f9e15042be87d092231f0c555855f142616242c187cf0fa224441588aa89557157c2c385810f9e1f4415884f3155315044784aa38bde17a43eb85ed0f8a17ac3e681c31546284c553c2470f792a8e2af85870b021f3c3e88541139e1f0c14582b1154313cc4784a9b87220f4c4794a998c9e25b2199c4430bde17a43eb85ed0bd6122c22684450fb21f2449780f10c9e195c32486450f821f4c2c6858b049a284a078c5ed0bde1f141e885e90fae107c1c885eb0f9a0a7c3e983330a8e25b4300860305d61f0c1458a3512de1f3c07887d092db2a7432442d180d20684144429f8bde197c45a86490b1a162c50982590f79026634185ef0bda1f142f487d7083e1f1c34a83d107220e8c35d82a90132110c226844515321f643e487d30cbe22d432485850b160a7c16880fb12d92a662f785ed0f8a0f4415485e90fae17ac3e6854713521f6435d839108862a6454d83ba953f0cb418b4a9b810a17bc2f687c507a20aa42f487d70bd61f342a389a90fb21ef42f78a9b03cd2a662f78027153a19343de84e303c902662498099076d0cce2f785e90fae1f4c32b85ed0f8a107c24585eb0f9a151c1b583330f92268c4a583d1088a1242546c3910e5b1cb43114a7f881a101406d80be803b1a0c00e4a4b8076110251dc3c5078e28ec5254a5980ea02fa525c6830c921dfc3224a3b8bde)))) (q (q (ReplayFast.packedGroup 6 0xc662f585ef0f9a17a43eb83190f9e01643ec84cb063217bc2f487d70bd61f343e780590fb2009c278851f0b5225242a085ed0f8a15d44ac87cb083e25dc3b387690e4e1cc43a5814b8b3e052c53949598bde1fd404187c68aeb17bc2f4895f0fad0c662f785e90fae0c644ac87d90aea257e32786570c8e1f043e58103049611c45094959863217bc2f487d70bd61f342a085ed0f8a194448884e5055222d43e1841d0f8e020c3e583d1135122d62f585ef0f9a12cc2f487d70c1617b43e2828b113613ec45a49118bd617bc3e684b30bd21f5c30585ed0f8a13bc28687c30516226c45aca530d7b1f2c20b80830f92118c3e34575863217ac2f787cd096617a43eb860b0bda1f142ba86470d5213bc28687c30516226c52987cb082e119c3e446a98206139c272836311c915d62f585ef0f9a12cc2f487d70c1617b43e286610c021f2c272841f113625dc2b9c7c30ed6107438f8098863317bc18c85298fb2132e4f48644863317bc2f487d70bda1f142f587cd0ac6194418c838b05ea0e144bb87690ed61c7c349869f0f86143420e84e50f8e132c04c817f0f95132e30084e50e3e17bc2f487d70ca202641dec7c10cea1f2a1c2c5ef0bd21f5c2f687c5081e105c20287c8863317bc2f487d70ca217ac3e685ed0f8a1cec39e87270ed21a7c4ac87c3083e10743e587c702fe0b7633a87c0835317bc3e881a90f9e139430085090c8a1f4c2b187d883531f442698571129222d43ec41a782d617ac2f787cd0c9a1f640108129140204dc3e784f50f45060e34180bd016a02ec188830b0626284c02086cf02da0b7429981c3123a0654105417f8bde17a43eb80830c8a1f643048201122217b43e283910f5a1dec2f587cd096615040c187750ee61ae43b1873912ea1c442078427082e10a43e4840505ea14a41c581a9023e07d40bf86990d7a05720c1c6830bde17a43eb85eb0f9a150425980830c8a1f643048201122217b43e283910f5a1e5c0c189770e5a1da439e83850c6e18e41c5852708be115c23082f5034e1f2444684050d7e10c4216831902f305e40204385877a060e28f83850d06103c04185ef0bda1f142f487d7082e1f2420282f5080e17ac3e684b30a3e19143ec86090402122c48883910c720e2c11b873b0e7a1ae43b48711042a07c43df80bb016a02f4105818314260c34182804d02ca01021c2c5ef010619143ec87d1076217a43eb85ed0f8a158c2b887d30f9e142427283bd081e105c3e4840506ba09fc18b82cf070a0fbc25243bd8bde020c32287d90ae21f3c2b187d30a12139415485730aea080448885e90fae17ac3e6860b0bda1f141c887ad0f2e25dc3b3870901de132c44640ef88c218ec07783bc899717bc2f587cd0bda1f1404186450fb2158c3e985710f9e14242f487d709662444100860b0a820e4439689770ece1bfc26587270f7a257c354811d098e13fc515495f8bda17bc3e2806300d228f449c83d30f85132e1c8877b0f2e07740ed89b10d090c662938639023e07e40ae41838bde17a43eb85eb0f9a1f442a087cb010619143ec831908be1eb43cb819d08c21a8c379888d04021dec2f687c505ea132c3e9856307161cec39e87390e4e1da43a3869f12ea1c44213842906f21a1c0c185b0899717bc2f487d70bd61f343e88541010619143ec89110bda1f1426584ef0a2a14243e187cf05161c5e158855b8ae223c2265c2f50bde17a43eb85eb0f9a1f442a0819d010619143ec831908be1e5c3d68461111a08042f687c50ef6132c27387cf0ae20e2c39d873d0e4e1da44ba842708521c5c34344cb8bde17a43eb85eb0f9a1f442a080830c8a1f6418c84570f92014c2f687c5037206cc2e883350b960e242ad831707ca1f0c0cc801304fe082c27280bf0f9e101c2078a9a8633014c2f785e90fae020c32287d90c12244410085ed0f8a0e4426587c90632103c20282f50d621f444af89850c6e24ec2b887d30f9e142427284e704fe06cc19a8316930b17bc2f487d70bd61f342a084b30eea1dcc35c87630e721c44294821502a6274a4afc5ef0bd21f5c30485eb0f9a08dc472863b0ee61ce41c585630ae21f4c3e7850909cd1ac62f786b10f82228612287bc85bb1a0c189830b016a02f402082dd00951ac62f785ed0f8a0e441008911010619143ec84cb0f920c642078407080a0c2c35887c10d0609a41338111039a0102358c68301b222840b18040863317bc48883190d621f44371c6830bde1ef43e081e5037206cc133826d01ba2282358c5ef0bd21f5c30485eb0f9a25dc3b088d30c6e24ec2b887d30c431f3c28484e70a47050c3de44cb833a17bc2f487d70c121eb42f687c50f2e105c18c84cb0ec2234c362863b0c6e0fec1fe834d05ea027c076888d0c421f442b185710a461f4c3e787bf0a12257c10946218bda17bc3e285e90fae105c3bd85eb0f9a1e5c2ac85310f7e14ec0fd80a913f61cb2265c5ed0bde1f142f487d7082e17ac3e6897512ee283429d87d1042a14cc0d88984863317bc2f487d70c1217ac3e68237037618ec3b9876312ea25dc29d85330fa1020e2f7862101061f64330847108e61b8a041c621088617bc2f487d70bda1f142f587cd01061f3c02c87d30ce20c6424484cb0d62181428a87c30e2a103c20b84af0f9203dc2328a128d63110c31085ef01061f3c2f487d70bd6) (q (ReplayFast.packedGroup 6 0x17bc07787d307d60f1c1e282c5142603d419a87cb0ce2235a19ac14b02fe0fac1e385ef034e0f141628a1301f21f6444987cf0bf615c42f487d70bda1f142f587cd083e194c0ae843d13b505fe0a585ef0fb217a43eb85eb0f9a150425985ed0f8a1f0c145817f0f9e15c42fd84f3063e131415482b10e461a4c3e387370ed20f141c583e905ea1f2c1c28a8682ff17bc3e180ef0fa6142419a87cb0ce205fc10083758f8e0fa4303417f8bde03bc3e9867102961f641ba87c702fe16f43e0443d881a101c17a840f071622e44bb43758bde03bc3e986710a1217ac3e685ed0f8a0a2c0d3814b0a3e17a43eb890907d2284c1e383c501f203d416584ad09520e1c20783df062e25dc20687670f921bfc29043358bde17ac3e685ed0f8a1f0c14587d90bd21f5c2a084b3083e2a1c3b3872714f106de05c8076834f17bc3ec85e90fae17ac3e68541096617b43e281b70f96107c54387670e4e069c3e1828b14f1069e19a85ef0bd21f5c2f587cd0a821f642f687c5036e1f2c20f8a870ec2234c3b5865301de1f4c18c87cf0ae2069c1c783eb0f8d0c6638f89ff01321ea20d3c5ef01de1f4c3ec8335063217a43eb85eb0f9a15042f687c5036e1f2c20f8a870ec2234c3b4873d0ece1cc4329804f029615c44b4838b071e057411b82f50f8e111c1e283c70f920b04202840d01b601d42208a7f006200fc0d343358bde17a43eb85eb0f9a15043ec85ed0f8a06dc3e5841f150e1d8446987670e62194c0a580ef0fa6157c2c4838f0f9e1f1c51a87c307d60f1415484f509ed06de0a585ef0fb203bc3e985e90fae17ac3e685410bda1f140db855f0b121f3c2fd83350f860c7c15482b10f8e0d6e1f483c4866b17bc07787d3139e1f020dbc5ef01de1f4c338814b0fb217a43eb85eb0f9a150428f85ed0f8a0c640bf87c707d20f1415481b70f9e15c418f87c30712129428a86830ba217240e7843c863f0a2c55041b7855217bc07787d30bd21f5c2f587cd0a8212cc2f687c50a1227fc27387c303660a2c27f8917098a0dac39583df151d052e34185ef0fb203bc3e9851f0bd217ac0db814b0ae21f3c28484e709ca1aa418f804f063224840dc81b306b619c42e585d1066a0f9424f8041033209ac3e0435b86c617bc3ec85e90fae1f2c24384850ca60b2c01286cf11f61efa18fc5ef029615c43e781b701de1f4c28484e506c6056c2f487d70bd61f342a085ed0f8a03c450987cb0ca62a1c3b3876b0dfe1c7c04c89ff08f21f0c4a087c8829706dc0ad84430bde03bc3e985e90fae17ac3e6831f01e21f2c329814b02ba284c2fd836314ea1f3a078c5ef010603c43e3846b14250c7e0db815b088617bc07787d30bd21f5c2f587cd0a8217b43e2804f0632057432987cb01061e343e387c308c61f241c9831f0f9e0f7c479431f8bd617bc3e685ed0f8a0a2c07787d30bd21f5c2a084b30a12139c35484ff037205e43c143198bde17ec31042fd8286139a0dbc15b088617bc07787d30bd21f5c2f587cd0abe0d9c0db87cb0ca6052c0ae8a130bf616243e741b786ce157c0ad85ef01de1f4c2f487d70bd61f342a0860b010619c407887c71426118c0db81bd03861f243e081790ec218a410a826682f317b42f787c50726056c22185e90fae17ac3e685410966182c3d6877b0f2e1b143d989010ead0576305894f12ed056e2f785e90fae17b43e2841f0d79052e22185ef0bd21f5c2f587cd0a8212cc30587ad0ef617b43e28797020603f407887cb083e25dc3b487610e7a234c293838f0c6e054c3e385d7042611e43df87b30f9103c62f7808308de1f1a077c51f0bde17a43eb85a9063203bc1b380f10fb216742d186511222013c0e088b509d21f0c16487c70106121a078c31901de0d9c221855f0bde17a43eb87ad0ef617b43e285eb0f9a1e5c32189590f96107c32b814b12ee166c3b4876114261cf4362848108fa03f44ca87c70f92054c1c8815b04261efa077c0f101de19844b6411f838617bc2f487d70bda1f142078417070a1f241b0840701f6284a077c3190abe17ac2f787cd096617a43eb860b0bda1f143ec865101de1f0c145869f09f61c8c5298737070a0bd41c540ef8bde1f6428f83190b52167407883ef11261f1c17e82a906ca0b0c2d1819d037a070c077840f070a0c5c19482dd094903be34185fd0bda17bc3e283910bd21f5c32880f10632157c2f587cd0a8212cc30587ad0f2e25dc39687670ed21d84384873d11a60e2c4ca86390c6e03bc17a811f03f2115c22f87bf0f9222341058213080a1afc06c842d02f2057217ec5ef0a3e0c642d4859d01e20fbc28685e90fae1f6432885eb0f9a12cc30584e90382168c1b0835b070a0bac141817d89fa294a078c3190b5217ac2f787cd096617a43eb860b0a3e17b43e287cb083e226c32b89770f861d8446980f10fb21674498831f0f8d03c62f785e90fae1f2c32b85eb0f9a17b43e2841f12ee1dac38f87670dfe12cc305889b0f8605ec3e380990efa03c20bdc3eb147502a632b841f12ee1da439e899507161d84362874b0ece1c9c3b585410966182c5298543098e16b42d78287023605f41b7819f06ea223435f86d3072a1a140bd82fd015201f40fe8219091e1a820a5c5ef0bd21f5c2f587cd0632157c32b85ed0f8a107c4bb87690e961d9c39887270a821f3c01384f10295) (ReplayFast.packedGroup 6 0x1ef2034c5ef0bd21f5c2f587cd00b21f3c28685ed0f8a0a1c14185470c461d8446987690e96020c07787d10f5a1dec3cb84e909ca0bac0e0855f0b220dac50986390b5a16c411b84c1034614bc396888d0f7e076c0348684804f17bc07885e90fae17ac3e685470c461dac04c87cb0106009c31f40998e3e0ec404c8332804f17bc2f487d70bd61f342a386230ed21d2c3b387310e4e17b43e2839101de1f443d6877b0abe052c2c7859514261f3c01380e7096213c453984d70e5a16bc08c82d085bb17bc2f683d50f8903c62f785e90fae17ac3e68547010617b43e280f105ba0cd432687d90c1219441f889750ece1c2421e84890f8e0e4424787c30a1a13941548740891f0e441e9897089130cd407885ef0bd61f342f687c50bd21f5c16e80830c9a1f641f886510c1210743e1828b09f6121652985e107be25c221ec5fd0f8e10743e1828b02f10fc62f785e90fae03c404182dd0b5203bc3e885ed0f8a103c20f8417070a1f2c3e483110616101c1898183077a10741f787c70f8219d425486b1021e284a1dec40701020e5c27282cf07d2238425380f900ea19ca1cbc6050c02129219ac2dd01e216a404185ef01de1f442f487d70bda1f141cb8335081e107c20b83850f961f24188830b080e03ec47284e70c0a143404084a4866b17bc2f487d7066a1f643288609046e0b7407885eb0f9a151c2f687c512ea1d84469863b0bfa1f1c20e87c305160fc21cbc5ef066a1f641cb83bc87e31944304854712ea05e4483439785ba03c430084e50c0617bc2f487d70ca217ac3e68547010617b43e2841f12ea1dac38f8099128e224c3e1433581e217bc04184ca85bb03c414fc5ef0bd21f5c2f587cd01061f3c02c852881e317bc07887c0834f020c2f780ef0fa217a43eb85ed0f8a103c20b83850f92101c18980f90172263402440f18bde17ac3e685e90fae03bc3e8814b0abe03c43ec80590ca21f3c2c88a13034e17bc3de85ef0bd21f5c30485ed0f8a079c04280910f8e17f41ea88c913d9069e2f78aa681e317bc2f587cd0bd21f5c07787d10296020c2ca8663148e284a041c5ef01de1f442f487d70bd61f3404183670296284c07887bc82ff17bc3e0414b8b26165c2c187cf0fb201643e940f18202040c0f340838bde03bc3e880830a7614c414f835f01e2284c08081e70f7903c607885ef01de1f44041853b0a6605fc0a5816f0f7e00942f785e90fae17ac3e680830a8e1f4c29d829f01de1f4433886e281e317bc2f487d70bd61f3404185470fa614ec14f80ef0fa214cc0bf87d90c9e194c3e087cb01e206c40ad826c810717bc2f487d702fe1f6407787d10106193c32986510f821f2c3e980f103a2056c450826c82b71a0c24f8111136e173a041c5ef0bd21f5c0bf87d90c12052c0ad844301de1f44311876111a618ec11b80830f9603c416e86e2810717bc2f487d702fe1f6430484430296056c311876111a618ec11b80830f8e03bc3e885ed0f8a122c0d383930f9211d423c8a130ab200943df41a78bde05fc3ec85e90fae18240ad86230ec2234c3b5871f0ece1bfc04187c70bda1f141ee814b0bde05fc3ec84430bd21f5c30486370c7606bc0ad87ad0bda1f142f587cd0f2e12444f8849307420c84074828b0d461f0c379841d06f601643e740838bde17a43eb817f0fb2056c22185ed0f8a020c3e58653150e0f443b3876b0dfe1c2438f8939032725e41cb417f8bde03bc3e8817f0cbe191c0d387c3053e154c0c987c10d061454081865f12b217bc07787d10bda17ac121824b14260d8c1ac87ab002a181c15283f0853f040c2f780ef0fa214c4299835f035306ec50941a78bde05fc32f8647034e1f3c08189590f96056c22180ef0fa217b43e285eb0f9a0f6c38a87c708ee11fc3e48a1303760e4c299853b11e5069e28486a882ff17bc4ac87cb0bda1f140a585e90fae17ac3e687d30a8e15d40bf81930f8e0f44081815b0886069c23d87c91186268a0d3c5ef0d8d064e2f7847f034d05fe2f789e90c8d052e0ad85ef0bd21f5c2f687c50bd61f342e985d5029605fc3ec8959004e191c3e5864f0cbe18043e984e50a8e226c2b9862282ff052c0ad85ef0bd21f5c2f687c50bd61f342fd85fd0f9e1f1c3de841d0f860a2c0bc87d30a1213941e181e682f317542e9865109f6294a0a5c5d50ba6056c2f785e90fae17b43e285eb0f9a052c3ec85fb0bfa1f3c3e386a9083a13bc28487c30fa60a2c3288a52829717542e985ef0bd21f5c2f687c50bd61f344ac80270f961aa4284850d0fa6226c3e140ef8bde052c0bf815b01de1f4c32f85e90fae17ac3e685410c16064c1b3858d0c86284c07b81790c52085413487c082f317bc0bf814b06ce03bc3e9858d142611f43e486430abe17a43eb85eb0f9a1504259860b0ed21d8439e817902a6149a0c9c5ef03521f1c0a5817f01de1f4c32f864702061b1c34185ef029605fc2f687c502b6110c07787d30cbe147c2f485eb0f9a0d8c1ac8a970f9e1c5424487c30a2a17240c983e500820ce436141a98bde052c0bf80ef0fa6197c23f84811426163432381a780521ef20bfc5ef01de1f4c14f814b8bde17a43eb85eb0f9a150428f85ed0f8a1f640a581a70f8e17f40bf87cb083e194c22683d102ba26a42af82a9035105fe2f780ef0fa605fc28a86710fc1069e0bf81a70296))) (q (ReplayFast.packedGroup 6 0x1c6c519868d0d1e1be41bd854f064623d44ba40e78bde015c3e380ef0fa2020c01387d3120a1f6403685e90fae17ac3e685ed0f8a1dec3d687cf00d202041c7855f0c1223b411b83d1089a107c1c885fb09621e5c37e87630da202ae49e893912ea189c14380ab0a7608540f887c90a621efc0c1820c8103107c226871507a20e442fd86090eea1dcc3bc86ff0e121d8c38f893d12720ed44ba862714660a3406782b70aa20a42036c5ef004e1f4c3e586710c6617bc3e580570f8e01a42f687c5072203bc3e88083004e1f4c48287d90f9e17ec2f587cd096217a43eb86090f5a1e5c14584f307a60ac4481808101e2284c073806d063e2a6c2628579084e1cac34786e90df21e42036c5ef0f9e17a43eb80ef0fa2020c01387d3120a1f6430480570f8e17b43e283d3072217ec03482b1120617ac3e684f305161eb43bd87970a76046417a80f500da105c3e441198bde015c3e387cf056217b43e283d30bd61f34279828b01de1f4404180270fa624143ec85fb096214c41c2855f106d03d62f585ef0f9a17a43eb85510a9e1f3c07787d10106009c3e989050fb218242f687c500ae1f1c1c885fb00d2240c25887ad0ef61e5c17a806d081e10a4203869903061a8c3df82390af225aa036c391096224f439486fb118a1c1435b86ab09ba135c1dd811d035a01b444740f18bde015c3e387cf01de1f4404180270fa624143ec85ed0f8a17ac3e6858101321c5454d84570a7627043e44099810617bc07787d10bd21f5c2f687c5082e0e1418887c881031a0c2f787cf0bd21f5c07787d10106009c3e989050fb2182402b87c70bda1f141e983910bf601a415889030ce21eb43bd85eb0f9a1e5c0ce85830d62115c23087c90d1e223435186f101e214e4299853b136e020421880990f7d03c634185ef0f9203bc3e880270fa6160c3e785e90fae020c48287d90c12015c3e385ed0f8a0f4c1c885fb00d20ac448187ad0ef617ac3e6879702de058c3df80810a76153c2a885310d320c2c061804081030ac4279828b072212c454d84c500b6109c39581db03ba0c0413c868480d317bc07787d10106009c3e989050fb217a43eb82010ca61f2a02bc6830bde03bc3e88083004e1f4c48287d90f9e17ec2f487d70bda1f142f587cd00ae193c32987cb0f820fa44e783c7078a03c43e182a9054614ec4db831f0222157c25684a90a720e0c2e180e304da10ec0d4405780ae0fac2f780270bb5015e2f787cf004e1f4c04185e90fae17b43e285eb0f9a1f0c14584f300d214ec2a7855101021f2c1ed80f10c0a180c07a82a3079a015c2e4835511c5015e2f785eb0f9a03bc3e880270fa617a43eb814b0b02015c50940f58bde03bc3e88083004e1f4c48287d90bf617ac3e684b10bd21f5c298855f0296160450980f509ae0aa402b83cc81eb17bc2f587cd0bd21f5c07787d10296009c3e985811426157c2f687c5083e020c48287d90c121eb43bd87970e5e1cd439986fd0e3e1ddc1d083a713e218e41c9807f046e27343e4852f0f7d03c62f685ef0f8a1f0c04087cb07b617a43eb841f0f9e17ac3e684f3051603bc3e88083004e1f4c48287d90bf612c41e383c505520a8c298855f0296160426b8a130e5e03e437e840d07420e4c3e440818bde1f3c2f587cd0f8613cc2f687c5051603bc3e88083004e1f4c48287d90bf612c42f487d70ce20fa41e383c505520a8c298855f0296160426b8a130e6a03d437484ad07be2072034c5ef0f9e17ac3e687c309e617b43e2828b096203bc3e88083004e1f4c48287d90bd21f5c51a84c50f961a4c1f48769078a25d41518384804f020c2f785e90fae17b43e285eb0f9a151c01387c700d21f3c02c87d90fea1f2c0bd8657146a1f0a034c0810bde009c3e385e90fae020c07787d10b1e1f643288119112603c403487c2823317bc2f487d7010203bc3e8858f0fb2194401387c70bda1f141f483eb0f961f0c20f8068810317bc04180ef0fa217a43eb829f0102193c32889670fb102062f780270f8e16a404180ef0fa217a43eb85ed0f8a10743e18069081e105c1c280810f9202660c1840680d317ac2f787cd09f617b43e2828b0b5201a42f484850fad020604185ef01de1f442f487d70bda1f14207841f082e0e143e587c906220c2c18983bc804f17bc2f487d70bd61f342d4808301de1f442f687c50762009c207841f082e0e143e587c906220c2c1898407030602643ec80590f9e020428683ef03461f02078c5ef01060e142f687c50bd21f5c20b87c901de1f4418885eb0f9a052c08f8a13034e1ef2040c407059e02041cb84e9077a1ed407984ab0c06129a04cc5ef0bda1f142f487d7083e1f2c04186610c8a047c3244027813216a403485ef0bd21f5c2f687c50bd61f3424780270f8502662f785e90fae195c10087ca80d317bc07787d10bd21f5c2f5860f0c1218343df87d90f9201a412a82531426165444c83110a620cec39f40698bde17a43eb860d0f9218243ec860f0f7e020c07787d10bd61f34326852f01d6052c50940278d0617b42f787c5072203c42f487d70bd61f342a386230ece1d843b586ff0e12234c16e83a1074601e404c87cb07de009c3ec80590bfa115c22f84610f9e1f24286806905520b1c1dd80850232139c3de8a3d028606dc00541a38cea181a08cc5ef0abe138c31c823703da) (q (ReplayFast.packedGroup 6 0x216443780c50919188643582b11049048e00281228c0f17ec4c7460590fa2214425887710ca216429e84c511f224c2301c97f10be12e442e45f98bd621fc32988548bd7194432b885a8baf125c2eb884c8bbb182430588788247133c09145db843a1f522acc8870ab221ea2ebc85b152220f22acc8751076156442b45d38bfe263a091c1230ba317dc01345c39092113442b43558ac62462091c355002a0a9411a81d9007a0b8409145bd889a2142091c405081611941b382050246145a2bac41f10a1048e2ba812309d916c61c888488aeb00442ba862f0bf216b600f81e08aeb19e42abc5f3004d0d5600a847b0aae0d542f5801508f6155c1aa85ed08f608d420245738cae20221ecc57307aa0f644184573907e0f744164559883e25ba2abc405060a155a1aac4cf08f60d54474851686eb03d4440435588f6090c02880150cfe10141828355046a0a8438583ed016a0dd22abc5f10a5b133c152452b944a00aa294c04106160b3a21ec00d0879148e1988337095d1426385897d081513ce0ee86b689d7163c32644db814a272a1e8c14303da0f441e1891a8997095c12c800e898311c43d843d1898607b405583d1098200b2261c259145110761668247048a1072260c2cb09d9122611e820c890b06d42e7443d8016003c36a443b811e0f3221cc24711ca09144d981e8883b003420e44378b2616444d944338902024427183cc883b0b2c166800b00610fc60a1802f0b3226d21f7c14306020f32181c30306d20cc414043eb89ce050c48643e98286095c0f243d18b32166c4d943bd8cfe19121ddc2510c9906ce0d9805e874f171c2df819a873f08bc1168040872f101c20280b5061601021c7c57112c21e8a0fac7750ee61ce435c81f50a4d05b60b6800c870b1714254437580ba129a110c221043e010219ac2f70d350cce0b2820a865316042c1800a86470fe43aa88ce86331a0c1cf430f8d062572180c68313e50bae34189f485bb1a0c45242d18d0624b2167c6830fed0036341800c80171a0c005400f8d06003a14fc6830aad0a4634189b684f31a0c46542018d0610e2020c6830081061e0c3821a83e300143ea85f510c50706341820b041a05a405a8040836f1a0c017800b001e003401884ea835b1a0c21b8433008106a62598a64834f1a0c0078a0883471a0c23d847d1301065e2a085dc83071a0c295417b8332065c0f04173883e25da0a5c65314ed048634181e909d21dfc273411f933216b208cc361021b103446884050217036c04140f590ae195c43d40f183820512077c4330815039e29b8531037a05ca062c7330eee1cd435d85690bfa0f5c32a844d0d1619aa057c35d04fe0c52050c015061e05d2038c6870d0a01f405080708157023c0f640998b361932041c0f914b101b61668383018901a620b897480c3141c27340578b161912013c7d5000b17bc2f487d701de1f4404180270fa624143ec80570a120014327865300d20dd43e540058bde009c3e981210bde009c3e980570a1203bc3e8857d09ce278404189050fb217a43eb85ed0f8a17ac3e680610b92174429d81b3000a284c48482c701321f1c3e1897505160f4c3b386ff1279001634185ef004e1f4c07787d100ae15f428480610b9226dc2aa853b00da020c48287d90bd21f5c2f687c50bd61f3407387c9015e103420380050a5a103c218821112ea1f2c3df87670ed6113418c86ff0f8e1f0c055828b0742175c01240e788ae111c3e387cb07d2043425640618d0601b42f780270fa6015c28480ef0fa215f427389e1010624143ec85e90fae17b43e285eb0f9a0d5c073853b0aaa26dc0308385117a25d40dc89f70ece284c05686ff081a1f2422b83930f8e27fc05589e280c31a0c2f780ef0fa2009c3e98553136e015c28489e106ae020c13f831500c2101c05780b31426248436740618d0617bc01387d301de1f444db853b00ae14244f083570afa020c48287d90bd21f5c207843112ea1f2c03083190ed5039e34185ef004e1f4c02b850901de1f444f083570afa139c04185310a66172c13f83290372049c0c589f7062a284c02480410306101c00280e1041a03fc03b406d8bde009c3e980570a1203bc3e8857d00da1f1c48489ff01e20fa43018a050d0617bc2f487d7004e1f4c07787d1010624143ec80570afa142403687c7015603c430183e90f9617b43e2841f01ea039c2f587cd13fe1f0c14586090a7615544db855312ea1d9c37f83a10bae0e4c31d87c90f8208dc0578005021503d63b987790ec61c7c4ba84910a760dac2e440f181ce17bc03687c70106136a073c0570bde009c3e9850900da1f1c48480ef0fa215f42738523142502ae2f780270fa603bc3e880570afa27fc3e185ed07be1f12036c5ef0bda1f141ea85ef01de1f4404180270fa624143ec85fd0bda1f141c883b100ae14244f082a90afa17a43eb8609076a1c243ba863b046e01b420f838501321f2c13f86710d620b3c50989cf034e1f6a036c5ef01de1f4404180270fa624143ec85e90fae18242fe80570a12278415485ed0f8a0e441da87090eea18ec11b86370e0e1d8c37e857d0f5a1dec2f587cd0f2e02ac26140578bde17a43eb80ef0fa2020c01387d3120a1f6430487ad0ef617b43e285eb0f9a1e5c3e780570f8e01a4036841f089a0f4438a808111da0e3c513857901ce) (ReplayFast.packedGroup 6 0x6d4007823108ca11d428a850d0bf2174c2578135029106d62218683081e08dc27781b50a2a14342888603037e18e443e875b0d2e21ba31cc1350d0608dc0a487770ca209143f541bf8cfa17ec122880c836b22040da81c300a6040c221840f046e06fc24387a10936173c09a87970c46241c44141bf837e070c11b84ef08c613b433944cb802e00ae11a82d3002600ac20641498c06188c3b387610e4e234c3c184c5029218e20a8c01300561034081847b001e132c36341238e4a1d8c311875a8057036c07d80be802f133c32185f10efe190c34d86550d861f143d3815102461f2c14a802b009a1b5438687cd0a2a143400b805900a91f3602681a68f971c6420582090a6d1dfe34d86550d861f14128877e8f8b1b5c0a846c38d3619540a8812314d222bc1cb840502d21c64361853300961f2a361c12302a219544578a690096013434d82510e1d190e32a8151024608d43618a5d080a1f14298864306ce003c0ec87cb809a069c28a850d0b491f160e1888b00951956267812302a2174432a478d90c6220c440878d10d9195611a86c30f5a19543d584048cab08d432a47ad838614c20a8c4cf02a11c5e457871708091e9e005835f14b91dee41d88750ef6220212ec6a908ca09723cfc5a30e991e5e3d688808eff11ec38747778eee205a3bdc82710ae21b452d887a8e9f22142fd886e84b7014c12d471792fa09f402641ab910a06ac43f466d90c621d44408827109221b42a087168563219c442884d10561e7c43882b111e115ce2b98810899317dc3ea41d785ca0cc40eb41518ba2155c2648151000a19b2346c3db107d19b633685dd046a1b0c11b8405046219be00581a68cdb08d43618251112e1c3a264c151046a048c11b81c3037e08fc12981bb036a093c2058405017a081405a804b0aae1df439f828309de19b41498041033604ac26488130a1a1dea264c5dd0a2a142c264466d8c5e13b428c462f8b9e1804409415182a2155c11a86c3046e0a0c27786830cda1a343bf862f080a11d423282310a2a14342fc84af0ba617bc35e466d846a225c32ac40b0c5f003c005874f054912be43288770966181212ec00f00161bb2118c44308ea11943d088830cd618ec3b987631076218c43a888102e6215a0a8c77d0e7e08d4029804f081610143bf82e70caa1e5c0a8824504ba08c4243425d8cde18bc12e84ae8463264c1e441518caa17a402782350246102c32a82310c9e10143cb87c30efe0b9c22181b5037e070c029877d0e7e08dc14184ef0cda1e9c30187b1110618ec3ba872710c621d40a8887a8f871f0c30a86110ffd1f0e403861910f11e863d088828cdb1ac42e7866d090e0f24041803b01b204c43dfc1e1004d1ec643685fb11051e5e027824b0c8208c631785f30462036454482a48cab08d420584050caa1e5a3d6c8830ca221ea3d3c73f09d91ac603986b08f2f06fc0e180050f2d017606a805c8f4317f442447978e7e13b428b46838f4e201430c88768cab013c3bf81b503861df411b828309de173c32786410a16145434145f98bf2221443e865510b11d6e432887702a221f2312c75b0c491e462fd87ce8f1b016443d47838f2a22123bfc1d9054e004c3a7477d85ca0cc415347418662173a39fc2e104f6076234dc10301f6101a345c1110081144640b82450fe104d63ad874110c9048e2e88123002a1a6c34584d10e161cfc00680bb020610244be830b02e204d429985070a22169239fc1bf025305ac094470b84a60954006468b8d36048c00a8237050613bc152823503b200fc352840502060034472816b047e094c127868b0e7e1454385877b888619f43f88755102a1dde32888108eab177430187f10fca18ec3ba8727098a1d6c3a0c8770a7a21f239fc103001a08fc409470b8be629ba345c50d102517762ee868a8d37133c34d46e3804a200a36bc1c3037614ca34dc015054a08d401e869a8d171a2c442467d8f421fc231fc6770b9d1326301844309de145c2e7864f0cfa118c2e9863f09921c8c469863b102d18fe2e9863f10cd1b1e12587da8d371a6c361c10301f6102234dc0110d351af601288070ff61ff402c88008d63035c05f43d7904e21241eb88568247174426781228d4312e426c45b18d4221222acc375110215642d8883a877b09241de46ab85ce0b841e246a98cd6220a350c5ff10d915d62ba88328247048c028823500220054152803d0d3702fc205468d846a102a339c8830cd619ca303c7930fa1174e2e9860710991a2e304861110ed19ae3358880824717440914683910619ce43a886310da22044b488f90f2518fe301863f0ce3281c43a414990be15c442e4123824600540a485150a1e07620a4c4cf0246005414184ef054a08d40ec803f0662142c0a4463f8c721dd439384c910c5125e11e881282931a94029823708161014104844308ea119423d8367029204a401085f30c7d05260a4823d0aae125a31fc497047a26443f785dd110618fc335c65310ad18fe31d87750e4e17ae43a879310c5125e08b867d0b9d031641480c510f91236301875b0bba156c2f581ab0c0e125c3ba87270e62131442f884110ba123440f41ab90b620ac43c88710f2a06ac36b455b8eb621fc435887310c2211c31086070ab516f631f80590b7a210231fc853089a210a319c2b110890316442884b10ee))))) (q (q (q (ReplayFast.packedGroup 6 0x193c3d783748b7b19dc4e145ad824a1f5221ec43d107116961ba877a85a705c410941258bee049426782d2824b17bc09242098412218a246c7930d221c42104c875110208243b38710824b133c152803f006a005c2468131024a082c2b9c21d1025123601a848d14ba133c152803d102608742d64129825200322adc53102da1692246c4cf046906ae0298780818b06ac062855b0b7a123202ac04b009a012402a4035806a17b42b945eb8bf219422b9c573099e0a9401e823505a6005c3de81e70106102a2b9c5ef006914ae3b387270ea90b662fc8867110a21c443f883d10b612c43b28a7c85431b9439887e305b213dc1508621108d0a8637282a08a5305b41d489528a23141428681d98bda0762284c5731029125e40c881b0d1a20b221ec87d083e21520e5c1cb10dd0f8e33087ae87af0f5c4368875104e20ec4248571097229821eac53f0b5d0b9617282e105ce118c25383cb0222020c203407580ea00b21d7c5c311050ea61888a1a833707340cd432986222862187c39f0fa90b66434882313ae18cc16c4035899e00d2175c84907aa20ea150c7dd0fc61f7c1bb87dd0d661f9a01aca950069093e52288128397107c429416d8a6206f429b4145837213b202ac00b105e0154006852b087902e605c804881fb200c431888110da190c43d403581fa00d428b84c9137a0b4c1528235007e14dc0f9816d01cd03f63e680350a3a0b841738517002e13bc12781cb0bee14240a280fd0542144423287ed0f3e050c17584ed010601d40de803b14e200b2150c5f7118e0f8c0418075007600b4010891d1235051628e82e505c20b9c28b83c5080a14444be81630f8a129c028805309da19ec0888083017e079c008814483970a0c1528235007a101420581f301060f240e58465092e0bac3f641cb9076220444381cb083e079c3f1424f849e068c2cd815109d9093e3268163080903be14180ee846713142ba416386c225f20a8c1430fd903be11a8697080900d601a867d01de17c41528235007a101420581f30a620ca43cc40358f9a204c01a815103e608d438c82e70a1608cc2fb81628467043c52041638f62132a0a8c0ef02c6204c01a80ef0a620c2c11a8719075217dc172850b0f62200c0a881678d5200920b1c5830652160400686ec82a319dc52087530d1503960b68532812f10140a8840a80ef1c6428d857d0a6100d6077857f006a0cdc16981ad05420b9431c8812806b03bc2bf8017006a199c323403582c6005c077868505ce0b8436382e5049e15fc2988a17046a11f420185f7075e08cc01a80e5012e14a403b81670d9d058e00b80ef0bd61a1417382e5049e22642bf8a0f142e191c23e87710a6608d420185f7075e08cc39f852902ce058c4fe800b061e07b239fc03501c91a1600b80ef0a3617ae28582db0e321dc21cdc7e103cd03be54a80ee82a303f435840ef82a213bc39f80ef0fae142c30184630f42110c3e1828311061e3c3d287b91006218c43a888110da21242f585410ae21c8c47888d3118a1cdc15a82b70c7a12f429380d303f21a141cd805a8faf1cfc0778231002e0a8401e87d70fd91f962c481d10c7d1f5e232897d08d2146c2058083092e0bae0a181ec81df1cfc0a8801701de0b9c170850b0fda0bac3eb847508f21f92175c2d3054a08d4205803d0f32020c07e80110792121c029814703d503be38c82a103b200f4077808301fa1fb428d81ed028617dc17585108fcb0f2404787e1861e055401647db90ae0f7441d473f82a2204c39f87db0cee08c43e2478390ce21e444287830d2225da3edc73f125e0b8417383c50faf17dc28847c585ce0b9425247558fca1fa4495878a8e7f1c641508337080919f621a82d282a3054417280171026199c50b81a30b1a15a60e885ce892f002c05f424f88ce1994252823188560b4a104c727040b1e4c43a4151802e146c2c286470cce204a0a4c80b12ee203a00bc4cf002d00ae01585690ac621a2015c86b0ae221ca00bc017075600ac3eb8151046209ec13e8015092e005c19b840f050613bc153877d0a2a1434102859d041200ec2f484410cfa08dc11f824f0ce6052233ec00f08ca0da20a4c67d0bba04d40a44209846e080402080b50862038c20687c50bf2110c33e8754840b005412982430e7e044c20680db04120814020819b0bde04ca3ebc4cf002e1f3619b83ab054905260a487ee8f97143c28a82a08cab20ec43a882710f6212444083d30ca91f1612789f882a309f429b86d711160824206810302a11eb644381cb836a218c43a81cb10f51dfe3cb81bf90c621d425981be8eef131434987250ed21d1c2d7887d12ee21ca39fc25308f6003a386c1690a6d0f8e1f188c708ea26ca118c10304611b8e11e87ec8dab02f437646c788ee0f1224bc02b092e1fb2361c243102500ae267802a8d7b0ffc29883670b491a6e21880408d2f119c2ac46738eee205232ac39112dd05461b3800e8057054400b802b07fe1eb408183ab05a600543d5800e8057005c1d5802a8ca3009435e88048c87183c2588a528c73199c3a94151802e0eac0a8448583861212288c7a109971aa43714123826a048a118c05101f625f420641bf90c62204529887a82a3155c0a841b58e561a5441d893d1091054600b8337054e0b4c3be873f046a103c11b828309de1a0c0a884cb0206) (ReplayFast.packedGroup 6 0x177409e81230ee5065603b8021066e143c28a81d6828b17d43ea40f7845622ca03bca9501ce01dc0108337081e0a0c27780f70882038407181450d8e156423b85dd032a06fa0a2c0f7033607cc0ec8021066e039c22080e301be005c0a2419b80420cdc07380f700ee07cc221840f036a11ec23e819a832b13440ca41b5910e0a0c2778881039e0a9c43181b50a1608120e7c4ef052e140c1eb40f780ee0084207828309de119c2ee80f70d8e06fc1418021081e118c07380f70d8e07cc03b82970ca903de01083370862010424e849b03e604cc00b81cf04da204a073c3ab004101de0f9801500420ffc19b828311162274194816d0abe04cc0ec800f00ee03dc073803b152a110207bc47d0f42110c207816904021aa444188810c1218dc3ba86ff10ae20ec4c3884880ef07cc01083ff02da0ca4007847d01ee04cc44e8017075a06b421a818f0316063403b867904d607843e0407783e60a5414d807683e7008400b8035066e14b42008271035907b6331826b1122191a0ebc5ed054d072e16c85ef0f2217aa0d9c4ef03ae17e400a81b3039614340a381e483970a0c25785ef0395076623a8479001d075e00a8505028e17e40f281b2839704d42fc89c50fb200943e387d10fa61fcc1aa87f882671194234800e81df03bc00a81330a320a4c06a41b384f6005449387f10bba0a0c277813d0eea1dcc3bc87270ec61c7c3f781b3026a180c1198974836713bc3f18283052e125c150886b104220d40e58946836308740924021800a008209ec5d30cf9049610581b104cd03be268829901ab088409e804080ab08841b64021804209f402a8404818b0e142534055952a015436380c5004209f40098017081607cc3cc8a37040e035435481d91025025e0f687ec80ab008413e8055012e0494233847701de0a0c14d8558824b025c233847b03ae008413e81f30cc2003a04bc02104fa102c062805503e6005c04b82091026004c3cc80d5007628dc221827b050613bc28b851d024a0b9433c826b112206cc27641258f420492104c0170042031413e840b00261e6406a81f3146e204c51181d98cee119413581d1001d025e009827d081607cc51b84d1012e06560f087d4828b204c0e88264824b220c43a886310f614f40a240c5952a008413e8055081602d40f98015002e049432786c7040e1aa4409825d03a203143f28331093e088413540c583b2081c35484630f42005412e86c710260744327828309de06543be85cf0abe0314149866d05610316363825d0c9e204c0e880c5002e08841054195832a0766103801509a20a640ec8040840f1b1c23d846703350766409825d044204f2092c02104fa01540928477099e0764077c16b01dd0766010827d024a119c0f9847b0337003c0eb8660832b0a5428d4125804209f402a840b016a07cc09284cf032a066c141868b001e005c02081610faa060c105419b852614720cac4cf02d70a5428e414590ea218c43d84250f1504f60b0819a824b008413e805503e6102c09285c50b72171c09e87d5043a18ba09ec13d0a16140c2dc827b002a005c3ea820b02d600fc0a2817482d717dc153413d816a005c14184ef027a085410382090f62171c2dc85dd088613bc14b829b053219440c1800f053a071209ec0171106082c0a9813d0c06177414184ef110221d443688630f2615042b887230e6e149a09ec4ef09a20a5c14d82990ca201040078161074d0496010827d00aa102c05a81f3002e1f542b9820b024a06c40624125802a05d400781250316082a092c35906ce173a062c161037a1d04020405583e60ea40b6800e8043005c2d680c50c9e17a4010840506561f2c32485f90f8a133c38c4021806a16b4092801700aa279452e81f3027a11ec367800d02d60e3c010820a827b00d42d680c50c9e17a402a89e503e6297409280170d9e14440ec86730bf21674232800d02d6082c11084cf0a320b9c2918263038a04f43f7861f0fe103162d680c5080a133c29440c58b5a17a401a80c500aa27940f985ad024a005c29b833308f600341c78021899e14443008621032a00821c7c65f13050cce2d680c500aa08542888443050613bc0ec84cf0bba180c346802b066618dc3a785fb10d2123442e43338eea1dcc39387630c4a1d6a14ec1370fb21f3c1c787d083b307642d640c580aa16b401a8125002e17a406287170666190a062c9e514ba07cc062847b0d9e24fc00640c593ca102c05a81f308860a0c27785dd03b214dc4d2820b02ca05ac020800d06c60d9c23a846509da174c2678135018a180c14e86050d0a188c2ba843d0c0e1c8c39588d30d2a175a29bc9e514ba1b3a0ecc50f0a2a076202ac055006a14dc26785ad0a5317b411a40558b5a00d40928017133e17a402a88af0d9d015600b8035133e049402a86970d9d01563728017006a267c2d685290d66297428880548a531b9400b80350b5a141435985288dcb005c01a899f0b5a143c01a85150e32297409286ce8d8f1e5c23383748d67100c10645378816081c29b469788fa02f445187a68d1b219c43c848d11091a2e23a84650ab11a163b387610e4e234c3ca867d805618da330c8130b1a199c2b44651888611d423283d787ae220a321c405080e0cac05a80408c7302ec10946338a1601da094c129027e0032310c6490c8e11ec48e85a08be3)) (q (ReplayFast.packedGroup 6 0x8e2fb88810c1204cc00b886310da12c43dc87a50f1e146c16a85a90f6213bc41d88130396215c20f81c500ee200c0af816d0046026c4248887010223b447e8637035e06cc3b381b50ed5026e0af84b1038a107c30487b90f4a1e3c16a85a9022611e423a866f0b0603943768063037e1dd43b987790e621d8c38f814d00721a7437c809b0aee12f415941bf8c7608dc3ac87ec8047215c0af86090f721e3c16a85a90046212404088fd038d008e30482d50b5207340e081bf0aee23f40118774837f215c0af84b1038a107c3dc878f038e1dcc3bc87630e3e053401c86f9037d071e2588857038a107c30487b90f4a1e3c31b863b0af206cc3b3876b07ba06d6393871f0369070621c87ec837f215c04dc37b013505b6436813310c6220441d87b10a3612c440981cb10ae057c03b880309de07143dc87a50f1e0b5422183af089a114422981bf000200f4185840d010605b20dfc4510f721e943c782370c6a06cc3b380238fda1cc40118a728003182425880010af2295c09d4001911a1a9c36e800082bf02742a881c080031afc28f86870186053410c84410ece1d8420387310d92027c000815f03fd01de10e81cf037e2254105830b038e02ec0b78077001d073e03b823f048219ba0e6c58107020b144dd41cb871219dc0e5846908ca19bc2c1856883970e240d3839f0cee03de07b81ab03a616042c1866f021e09ba0e3c6a50da907162a7818503831a4453b41138626044a0dfc1830381017621583710cee01720dac493092203a435186f306f60a3419284c4836705344e641b18de60dea0d3c553002e069a0d6c2c5058210e43ac839a827704ec2bc8a7283570e2433b80f70aaa1d4a07bc041022203da0d3c553061610b419e419b84020e5a09cc18d150900060008139057213720c2c28d0a9e13120aec34b0d99034630886370ee61ce43b187750e4e05740d487930e220e2c193818501a20d244ea86cc832b0e241f384a4832310ac1b840f3847a082a062c7390ec625dc07e838a80bb1c0c1f6842b018a03cc02e40e78ee607d4073418f8872079a0bfc429084e1a620bbc4bb09ad05b61e682e3078d05ae230863c82c708dc4cb4161937208420a4c21f0322082a09ec1ad080d04ce2fa8026824711ec02b411385820a0207ec40f05ea1012071c0bd115e09c4106840d035a037c071832d088103de06f80ee81cf1d8c4d540d5807e00ec13880d5017a039c33740ef89560ba425440e7857e013206fc42d0d3501de18885810a610156186800e806b00fc5254023826e0792010c86d09ee21d200bc02b002e008419b83ab01bd005e015807700420cdc2078017050613bc02a84eb142e00d4217843500460a9c35587ac8047015403b80170056192401a865d004218b421a820109d619340b18599142e026426885070046044c00a80bf02ed00d600b802b00ee0154275864d02c616643248a1701320084207803501ce13bc141864f0d0606fa01ac017005601dc02a84eb0c9a058c2cc84df0c92193c50b80990042103c141850701ce00d4086829b0ca9039e19b8933081a02ec0d340bf801e02ec2064055952a00ac03b8021066e005c2678055006a004c13e840d01b602fc02080f301ce2274319818f031605ac3be82a7125e0b9c25682650cf5039e19b850104fa103406d8083002602fc46a87a101e6103c073842b0996204c1cf8a2281cf1f0c14184ef054e142c3bf405581ce133c0108337005601dc207828309de08d4153850b0f2e24bc440843100821c34099402b80aa17a40154055952a00ae07384cf00ee005c02a802b07c624ba015c02b01ce008419b84cf054e015409e82a5002a004c173877d046a01dc2078017050613bc497840d0862020c05f8051009e03cc2ad8147095a193c33a81eb0fde14ac0a4402b81ce008419b84cf00aa04f4152877d046a140403b840f002e0a0c277892f081a10c41ad80bb0082174c386859d06d2003c0b0802b0cea06c4077402b8b3a04d42ee86030ce61e0c091802b101a1cbc3a384d9026e07140e387770b5e218202ac0e7099e008419b82a500260a9c173877d046a01dc207828309de24bc206843100aa03dc05f80f3095a193c33280fc81ef005c010833701ce133c1528077125e140402a8235081a02ec07b8516826706fc305887481ef03dc332800f0b1a192a02ac021066e039c26782a500ee24bc2188235081a004c15382e70efa015405f80f3095a145c33b881280ab133c3c68021066e039c2678077125e10c40208017102619dc02a40f78b16192c2e2836881bf141428682a680ef008419b807702da04f407b801702660f8c2f484410a1200ec06f80e303d904ce010833700ee05b409e80f70c9e005c0bf842f086212743398041099e0a9409981cd04d905fe2f485f8827b143c28a82a681ef01dc0108401066e005c14184ef032a04f4231847708ea11e40b6817f05ce0b84289850d079226cc07b85e9039503de0cd80f70401066e458844082ff05b40108337099e0a9a09ec0770bd204f400b807707c60654010833702da110401d80df01c607b40bf413d80ee17a40ca80770042110c19b8017099e04f40d5816d054a0a9c22080150a1a00ec3c486bd02ea083c0d9416d8bda01da09ec4cf032a01dc01083ff08860cdc207828309de08c42158133054e05b428687830c06) (q (ReplayFast.packedGroup 6 0x26ca0eac2f305e20cc40ea4115881a2a7c20340dd84da099c06e8114840308f40f241f3805e26cc4bd870e83b309c40ba41778bfe0ad40bb41c58212124a06fc25501bd026e04d80bd1145037e05d82d3009e11f406f80bf862602fa04dc59702de026c189853883670a3c0824167806a06ca062c00510da031425881f0818b00140b3888310061f540ec83af0bea20ec443886d0b62218c06285f31101031642483910c2a07ac42b87a50f721e3c20f8059018a020431b87b70c7615e435186f303e61c1c38d83b5146613540e2837a83e71bf43b1898900ed07662f986a882cf07fc00288870faa16c442488030bea20ec1c8886d10c612c43f6824911ee048c0f28085111204dc16b85f310f612c41c888570f721e3c44081d90c1e107c2a381670c4607740ed87670ed21c2401583b9089e0a22091c6670402048c0d1816d03e5059e440885710f60dd42a381668403199c324812302d907fe0028812828f051c008875e83eb092c48a41f38b1a191a01bc653006d039e29f80e683db0f040f6415f8ca6057a0f5c5ff03d5075e12b81d6827717ec09d40af844e293203cc58f00f20b6c475864509022394276874d037614e436b832f015d00de4e480368197272406540778ca601da038c39500e1039e30c80e68103194c04041ed8c1e1eea0e2c653038907ae15b8902805713c40154125847e04920ecc5f10f2d075e2cd83d0839f13e450e413b89ea04ea086c4770219073632b8a5a818717ec061409b8b2e026a08cc4730231072e0a1830081cb199c072415d863a0572050c0530141071e18e86cc8333066418c40d782c21932039c89b0bc225c200fc07301ae007a0e0c4b1051606fe2a683a0836b0a2c39441b38676157208fc11f0c4506ae35d85e6834306841e3417382e61a443c541a786361bcc1be41a1878a0a8c0854001800a00020c8c81302b605ec2ca816c831b15fc322410b880a042c2064001828a000428b417b8cba19220b6c24b049a19ba0b3c41f151905962d889eb10910586028825a82b71974322413d8cd2243a08cc669148d044e1b28118820b12e43cd40fd86221c8207bc3bd0c9903be18588a881d30cec20240e58b1a092c32540df84aa038c02440018002204c06f8a1703461634070ca0f0fd9037e409800101ab09243f640d184ae191a04dc25305a2012a03cc4770c8900ae399874b0ad629cc0d085ae800304cc28b8001110500864ef84f30d01000654a8000802f06ec10640018266218c00087b10d52204c440801700f2118c221821510da13bc01088750bb6200c26485710a82212430484b10f721e943c7883b05d60e4401589630e761d9c3ba82b70a4e18a431e81570b6901e6000881302661ec432788630d52005c28d82151102182443687b90f1e13bc0c8883b004221d42a085710bb6200c06a884905d600ac39d8767071603f4314402b872212c439387090e621ae43c588bb06a61e8c0ee828713b1008604d830e802f000440986a90c9e008400086a9002e04cc32781910a35005e00088130d52193c00b802188ca11a433781d10fda091413340178266146c3ea800110261aa41c4864f0266038406a87ed004203bc088810f094a0b8c015801704cd00ae2dd81d103a619bc020830506d1005e00086a90712193c099881301c2218c00b80d50fda008425282e301de043c0888261048a19bc015804101a20c1403c402b880a0d8431f817b0d62101a010c849081e037c0e9826f0942043c00e82eb0faa074c1c4883b09de099c122866f00420bb4015823500f316dc1b4402183a60aa41b280210c7e1cbc0bd86fd00f224e206ac38907ce12b408783e70fda06b41e2401790da21d444084ef002e03bc4578111003e1b8c3ea85710a821824258820b02a6149c39d8727035204ac0f0401781be074c137810f0dc6082c0a48165031a005c06a40e18002204c354864f01c21194234866f03a2160c0ad826e81c3000435488130266193c28d809b01ed03461c38017067a18fc24283050b4d03162e187151091030e30889a080ef01dc0d9409b870e069a045c4230a9e25d203bc551042e269a02ec04d062d0096006858301c9008e07081e080032a5409988630f6213bc1fc8881011601dc40188810266008c2db85c10b7e14ec431886d0f721e3c28d82d50b521ec427782910aa6030c00088130136215c012805d020a03142fb883a818b18242588a77083e07140af87610ed61a1c469871f0dea125447e837a8137204c08887d500bb08bc13740018186200c22180010bee01740b340018886200c44084b10f721e943c782d509de20ec04d8857089a114422981c502be2734000409b888606ac4094077910204cc43187b109de0fe404580230b521554148855309921ec4099851b10da218c440809b0186182429d84b10f721e943c782d509de20ec062885714ee107c0e2815f0ece1d843b586870e62234c38f86f5027623f403b40c5816a037c3ea818302c1026e05a80c30a7612c43dc87a50f1e13bc221813d1076026c42b845108a629dc0e2815f0ece1a1c398813b1119026e06f839680472a5409988630f6213bc1fc88810046022e045886d10ea15c430487b90f1e034431b89430041022e0998863110213bc221886d10ea1fb42b880c50e5e1dcc3d1808b12d1008e01187d480ef22341bd80e90929) (ReplayFast.packedGroup 6 0x40402ac4830002121a01ac87b10da227c43a400f858e0dfc177400d812e20ea000c0050001002e2cb82448003000423387ed027a204a000c005001a002c000864f001e0dd40d1818c801f002c0d18190801b00d400580651025002e000864f001a11dc32286490386003c0058113000a1b0a006c005001a00d6000881302460dd2015c58d01a100360028813001a00d401585d1018900d6000864f046605b4324400d8ba2204c01580c508fa11ec006402b800a07fc064847b08fa0184337400d948a19ba000c005001a00ac01a8063000201542e885950622237444c8261016622ac22040558002018c015805d001a19bc3f6809104b223dc05f400190ae174441d8063110200d4401860f005621d4000810d05ea0154436808304d621ea041c25b14bd0156041802b006a00040868305001a044c4aa805101aa0152000c02b001a00d4041811312aa21d442b85d11076018c440841f00ba0b141ae82cd0b4a0684413840d10da048c1e781970dbe0004431408380560174006866f001e25543f6809111a2020c13585a0810700ac00685d1006a0b24165808307ee0f1a031c00d0fda256c40940358ba220ec42b805d001a1fb412883bb0c92157c055888100c621d430580350b16166443d867f10da297c29f84b90ed21cf429381530bb6053a01ac00d00ba1fb40558063006902ae0648812808b10cc261403580ba0034022866e800300340898955049203bc055800100a201742e8835d06ae29fc202840d006a02cc14f81170b9902ae02882cd00aa0c14086400f81fe03ec12e88d08017002c0074045817604fc00a8114805700342e8802b008a03142c7864501560c444de80fd01d603a408281450ab904160ad8812815700ac022800d0ba2031402e80ab0fd903be188859504c2103405982ce81d70c4445e80fd0ee227dc27340df878205fc0f640bf8c9a280c32440ab89d6163c12c874c808b00ac02e800d0ba2011406f85950622225c2068035016a03bc0204045808a19bc12a852f0155018e12880eb017e07ca022c5950c8a0c4444b819b0c5605a429a402b8ba2003454a881310ae20ec440841f00560314094887b0fda04ac3ea402b90262a542e883f9048604142d8886d0246220443a88491076215c43d855900c614fc52f80450ed21cf4015810a820b0034409824300ba19343248599020a1fb2095c683025203dc2cc855f049217440f283f3003a138427185f503aa04d43ae81b6820b07cc12480bb020a07640a0825e82531614132410b8c16073429f81b2820b02ec45340c98cba081a055c2550c99026e3ae887a812f209c145886280bb00140278053001a174404b8857109220ec04d88811026092c09180990c92193443d886d0b2e1ed40de88750c16297c29f87690e7a041417a87ed00ba02ac53f409b801a204c125817a812f067400685d107f20ec404b80c90b6221b4062809b04a6018c072881280c7220443a860b1076215c3dc87a5076221ec031855914be14fc225844f0ed21a3c39e86f1038e0412064c00d0132095c3f640978ba20ec412780c5001a204c129817a801b00140d18005001a026c23b85d1018a1744006881300ca11dc44385970136110c0858857109220ec43d8881083e1fb40c482a9012e1d9c3b586ff0e121c7c49c897904e1025e401860f0c46151c0f840658cba07d2006c00503fe092c23b84430ba20fe400685b110da0314030812300c721d4440860b1076212442b888710f6156429f8a5f039a1d9c3b487630e121cf404b8499020a13c415b828e80c319741258223041606f4323400d88ee21242e881ff148a166c0858477110e110c006868304f61e943dc887510f6215c2ac88810a7e107c31187670ed61c9c37f87090e3e24e44a2824d0922124c413836f0192019409480630256218c0a8806082570a1c27e8019035104a62cd891f0461019641387b90f4a1e3c26984ef0a0e218c0d48287025e006434c80650db60aec138400d8ba207fc522859b1486042c23b8887049611f423d844304f621d443d88570ab2220429f860b083e188c3b3876b0e4e1bfc38f8939049a124c4a280c9104e04a4006823111f602f40dc820d04be1fb2094c2830f721e94277850710c606a414387d50256006410f812900c628fa10fc91b112a02f410f427b8ba220ea10fc04b09da0a040dc821e84e30e441db40978e0e1cbc4f6889f010a04dc04b426b8246204a132c6670c89097612e840c84c301441888a7e84bb0d7413f811484b714fc3b4873d0209093619383210921089e28b801d05dd037e06f866e80bb097c0a7405588ee014c166805d087601520dbc375104e215c43d82271101042e3338a4281af21d443185411101020e0858317022a00f4041405d8b32035a02aca7f00aa06dc02e424584ae193211ac7270b3d08ce23d88e8845f164c29c413f81760954117400d801a1c2c2cd813e8463166c02582c309c908be02781d8845718244a886368317062c0ba422786ee047a110c36306ce139210fc403042508562a3880a83b3076410941b786c20d7449b40318386168a007c00f001a00c209fc4e7027e049c31c81b6841f13a43da84e484130d841ae84e481c712e429340bf817e02ec07182d3009102fe0278051017d081e121864881bb074412280dc806300c401683cc802f005c10842058122)))) (q (q (ReplayFast.packedGroup 6 0x89e002822682cb00140b240f7800a03da15cc0050b790ace0028796856300143d842a7800a1e32152c0050f410a8600286a8853f0014175429d800a16c214dc0050cd50a66002837481eb001407a4297800a1d4214ac00510ad0a3e00283f28517001443a4289800a19fa13fc005104d08be0028848843700141fb41d9800a20ea0ddc00510c505d6002851c827b001428b4127800a222208bc54f02d2024c38d831b09210386002857f01c2204a081c00510d900060008967020604f447281bb154a08bc13f8116812b001400081bd10920e6411682091102255c1fd401184a2079c1288001002202541054011824e0944000801103722a2a008c1d902ea00ec0084127800209440934209800a08240de860d1101012629980490a61084e1088742841300040f08609035d07860028880839300040de40cb81a6032a0d5c39903560ee2093ca8b024e02544d241698ec6268a06cc20914c5015e3338057022a16344e340578cce291c02b40a181ba045204ac0d9042501260b78169012a00bc18380a10091013611f804c8233153c10440ef8cd203bc08c81c90b3200ba06fc38d043e037a067c0cf0435061e13181e0806f182438e87670eea262c24886230c4e00dc1928186850b0e1c1c18439002509f611886ee81070a2c041427b88ae03b2138c341069a047a0ebc1d702290116022802e84d70b340c8c1910799099600c84c684c3234c36288cc84bf086411a41f585f60bdc0ab81f483630d1c10f81b081b30364008425d858e0e04179425b84b60ae20b0c56f02c1022e329808a837b06f442741fd93ee14d42708a1080c707f416f806284b71b741104259811e285212bc90901fa0bf4017404b800a012a0c1c183002d09560c6862284a700143f6404b809621d2127c6670492192a116c85710920ebc2228001109d07d611681de839b087c0ef419d83ea0732056c0ad03ea0672043c0ad03ea021a0a3c1f5015a051a040c1f5015a0202126c0ad03ea1d1206fc1f501bd0086056802080ef07d40568076843707d410d424b815a07d426d405983ea0162054c1f5015a02a2038c0ad03ea01c20c3c1f5030d091605681f50f65090e056839c819702b40654019815a07d400c424183ea24a211ac1f5015a2732119c0ad03ea0a1201bc0ad006d000e0568002846302b4344422d815a1a02111c0ad03ea2232110c0ad03ea1a9a10fc1f5015a1a8a108c0ad03ea1a3a023c0ad03ea011a01cc1f5007108260fa868683bf07d434c413183ea2762072c0ad03bd015e333805701c9048e540813081db07d40568417072618242a381230c461d8446986c5127603b41fe420788d611bc01740e581ca00ba0b8c46d019902b600287a4812b05c40b48095015a0c240204049809201020fac0050f7107ce048843683db043c25181290c7d078e0b4821083ab19a42c781c8839b1e943c7888e8393191c322824b027907160f085f5026106be0028882830b153c0d7818481db151c4ba876111a61d9c37f86370c7603542b680ed111a1b4c0e2831d050e0bfa0e2c17d074a019c4fd41c3818a08d43b340878112021c44741bd8bde1f220dbc4990e0e1bf449e41b3889a17f451984930b56239c3b3814a835f1a444ba41a38122063a0d0c4390e9200ba0cec45508b21a9a02fc10f04d209b4116805e833711bc3ce411588fe04520ccc5fd135d06460f184ec831b187403a40f98cee03f450f80fd005e07442e540d788c229aa03ac00501ad004e33b839f04d2099c08881d30081004600980f90021004e03a80f90025048647e8577069d032609081e480f301e416d8249019103fe1c9892280e70f6c0394053828207940f480ff00a505fe22f88de82f70f4c3958695127905b627d8549025e27ba0b5c0051005034e2298a66806f182401b40818bfa034a02cc059010103a60b583748183163c07440bd8bfa28b205bc5fd147102c62c78530809302c40244095816e0122047c08f0091015605e80488027004c060401180220302029c0110129002e029804f00aa002a0a2c669028905ae3278797028b24940a24161871a07243b740e98e4203a20adc41d048e13a408681e307dd0546002887a829f0b2c272405788fe015a068c60d01a105262ca8597005d051e17c833481930b6c2c789670206015406487ab06c624da046c1e7028e0792016c08d0059037602780dc805700ac0a24113867606640894145921e04640a24097812e13920a2c471005d04fe35a83fc827b11c4239802e82570d8c080802e825316042c1802e824716cc31141178a6614e41978314822b12040174113841a052406d8040821701a447a8a0a8127104c2d989a280631f6c08282eb02160f3c1e483c5020211ac2368113005e024c08681890a16164c018874882270f3c08582eb0792023c3f6410d8442083a074c58f01d22a92085c2eb0592041641d83df104d0136120802e8097158c43d404980920134025802e81fb16242c3802e81f712ac254838907e9034e069816b111903c616387a881df19a452140eb87261cb2074c9f70a71035631b81af0c7503461bb86570826047a064c1610c8e0d9c32440c58cae151c4d140bf8c2e0af2017c70f136600bc0f440b387120bb2055c3e705920f2a03fc07f0745025e07884e8810713fc3c5406586be0172031c41503890186104831680bb) (q (ReplayFast.packedGroup 6 0xb4c15f817b01b60b3a080c205031d03f60ba8100809f009c334804e80db01b407e404f84922a4c02783f0811b106c04640f183ce1d2451782e705c203c2087c1e903ce0f3412381ca81fb009c14282b905c20b7c0d0406d804e0b6433b82850956043c07e813f03c2004c12f806c827f10740c841018192056c0f381e1011e16440a740f58566061407a40f984ae10e40c781e50e9207845178141005e00b40808230801f142c07e80f9133a0b940e881d3008200bc19c800e821b19dc08782e101f5041e2c28a0e81e304ac086405d81ba025c1478255031a103c114801d04ba063c517805d05cd037628580c913c203c408382c3005a063a04bc50b01920b2404b40158f0a005204bc909012d023610c811880cb199c1248a93026e0374350855f049e0194046411180a20b7c53682c0807b009c33b803d02220b5c009813f0871033e50680cf141500ce09681cf03e200ca012c027004a06261f3819b035a0622012c1ed004904d620981348547152c1b9811e8453268c1068417106107ce0f98229005d08ee230823b057909c620b820d0ec21b14140410781fa0faa06cc10f0cee0e2423783e70959009616c822905d20a8c12683cd01220094047406188260d1413880928087010c08380d90929002603080088037018400d41f580c207d2075c06101d500ee2ab803a81870184061430780c223fa175c55705d5017e030805e812b155c04a41b180c206c2138c06104e105fe030817e860b01844a6425580c20952039c06100e503a62ab80e881ab018406a41c180c207020b3c55702cd05f6030817c81c70184071430180c2266a0dfc061037d047e030811e80430184010416580c2059207bc55701ed0ace2ab82b2854f155c15342a18aae0a8214dc55705350a662ab829885fb018424742fb80c21cb2179c0610c350bbe0308a528483018412042ed80c21d5a02dc06100b50b962ab83e483d701840f542e380c21aba16ec0610d710b6e03086b685ab018436842cb80c225c2157c06111d90a260308636850301841fe427d80c20fea137c0610c790856030863a8427155c144420380c2080a107c061117d083603086228413018429341d580c2149208cc0610c5102c62a88118802f02d41068017009a02c416982be830b07540ff40d7849a14e205bc0610e0a234c1cc8457016e0d4406b80d5042503362138184816b02d4148821481730b6406640618aae082200ac0f10a160b241078015126a0b8c05c80608357184c22b81aa84db043c123826c84d710e40f040bb816202ea130c39308220982118c24d057d02ee0bd82e7017600ba004c4571442002431e40ad8966151409784c680370a1c00d823104961064056875683e702ec17082e683130b641e240ab831202ac2c98206815706240f980aa83130b240c482070199096e170802e8427084c2bd421584d602ec09441fb85ca08520fac5e503f60ff20d2c6170a3e0294356852503ea149a0bdc2d305d10486052828b04fe06ec0ec800d02f6020a061c0a5051606bc1588103000a030c25c86a109ee048429280e308a6069413a825a83db0b540c5839f03a615540f6826e81d7105c0754279843a095c1a1804d005e02ec106426b816a09ac16e805484d7093429842578b22095a0e3c27d038d095e169853084a3062c114c2d3042b0b7c17441f184621bda0f0c749040a079a0ebc2a9055e0f141f3827e807f29243df403b807e00ec17541cd89fe25ca0d1c2cb0501062e16a82d70081050e1428026827f0e0c16f84aa808b155c0f040298052011204bc0970346083a030c2bf05ce0cb40304015802a09e41718256826b111c01b40a5814a07c2092c5d90bca177c223813f0c6d045611e820b0402049413389a5031502c617182d1005d029625f80758aae01d203fc42100fd028605281cc81330ad414381b680cb093c333802b014100060328000805300a42cc81d704d5019612481fe80030194000813301320a2c0a8853d0375026632c88da80cb00040138065049217d40c68814808b075c4e8864d01320112032c027000207940a180650b0a193405884e50256079a058c50300e901962fa813480930a2c29f81508003009c1f4853b0162163c0708001022a001c12880490452019208ac58f0162038403c85f300cb0a2407b88f7022a0192000c0e101de00042fa81e1042a2042000c58f0cb6130400082da8193050406441178ca6045a024ca8300910bae1fc843e837b102c0de42e9880a06f2173c407037902e605c81bc80ab01540de42e5861a06f205ac0b5037902ee05d81bc85c711e40de42e188d206f216fc46503790b6623181bc85af10c40de42d5885a06f2169c31103790b4623a81bc84bf0c140de424d862606f20d9c30b0379005600a82cb012d045e1ee81b280bf108c08b404f809e017a090c5fb0241035e2fe80d6812718340494077811601da10bc21704bd020630a808082e715040b9417f8bfa05fa043c6ad010d01ce32b80728037006c126425d8a160972078c58701e100ae333802a858f10444a042c58cae297a074c0e903fd0b0620481bc857f10340de42bd8c2a18ea039c41f00e5001600286708137001404d422d800a08b20cec005033909de002827681d3001407440fb800a03ea018c005006104160028104857700143ed4035800a00d2006c0050019) (ReplayFast.packedGroup 6 0x23dc07481030376049c0e18547018a12c43b0876b05de1b1438f8283027a04bc096800f053a08bc04a8399060e0c7413982fb049601bc072400f8002011400281c9082603a4048801d0292193422183c3077e2774178827e8013000409982a6800b0544000c13304a607fc0028023008a174400081d9002a105c007827f00421d9c08c8713001a00241c981bb000a18c414d8111045e0a9422b83d3036e0a0413e852109fe0aac06386fb0e021c1434986e700d6133400c831b13cd003e00480050a16041c06482a1003a003a004c045000217440ec8015082e00141068767004209fc0048023820e06ba010c6ff00420a2c39380010376174404181d88013011431885d103b2105c106876111a61d9c38480050062008c11782a503320024154855f0f51008e04b8004804301142e881d9002a105c00280dd001a00c42904001808a00142e881d9002a105c1c9853b00ea00042be80dd035e09fc00680210c9e0a6c0888143045e0a942e4875308ae0f4c49e81b70df60aa438286c5126e13b4510827d010a0bd447781fc804301142e8800500ea0374006827f000206bc0dd854103b2005420b84d30b52008411782a507a624f405b86fa8043011435685d1000a01d406e800d04fe00040d781bb0a9e15442a081d9002a105c1c9811104d60a5419f82c7088e0f6c37d87010dfe090436286e70dd609f417f8275039900560ff82530ba2001400a8677004200f40888143045e014c020801d04da03ec0078121081e01b200ac045039206bc0dd85d103b2001414a82a1083e005413f800d07b613fc0b9828b01f214ec0a587670e4e1bfc4d64015808a17440ec8295083e0724150800500ba1d9c3b582bb0e3e0054117822d054a29ea00ac0150009005e022841701fe1e4a002c1ff0266001400b802b04a5007e0088252802f094c08181bb09ea005c116822f053a0014070828b039223dc0328085052e1cd435d8964802f015c002c13303fe005c33b80050ba2094c094823d01e6122413382690272007c0c14005800a05ac2e88023008a06bc1178457020606ec27a81d90726105c25882b1053e02640198963056e010c01282e303561ccc25e8086808708e409d894304dd00ce02286ad020608bc0d78457056206ec20b8099072612c42bb8579004a059416d81ab037e1c4c3918089051a0bb404e80a0804b011422b841703ba076c043819d1442029c38386cb05d9008e00285d102d6005c1588253008a1ab408181bb09ea07641c98417091612c42d4802304fe00340828025036a148447981dd0e02153c3738032804b076413f81050381005e02286ad000a06ec0d782b1052a0a8400b81ef025217440ec82610df61d840a5808b0aa20aec0674017854200140d78103056216a42e886ad008a07641c9816b052a111c20981bb09620aec00b813504560b740fb8124802f1ab4022816b088e104c0dd85770af200942a8854f002e0f8402182bd0ee61de43b1871f01960c8a021c6ad008a08d410b81090609009602286ad0af215dc0dd84f5088e104c25889a302d21d9c3b087730e4e1b143db8215118207d40b78220802f011435681bb0aa2153c00b87730ef21d8c38f814d008602c200bc0450d5a153c2a887b7042a06c403b82350ed604243704005802e00141298021809a04a433b8114800b094c356804502d617440ec8017020606ec25881af056216a4012828b014a001427a8021045e0a7c1c880d908c2117c059872f0ee604ec3d18177010204c436981dd02ca016c39d815d0715008602286ad037613d40ec848b0962062416c827f001a041418f808303ae0ab4391872b118a1cdc37484bd0716279c01081a6804b050c01e8677030e0a44012810d008203ea00bc6ad008a06ec0d78103052a0a8403f85d103b2107c05a877300b21d8c117801704a902d609480c3016a005c0ad818d045d030e022810305160294002825512d21da411b873d0416054c071407f84a60114356816b05420a5408181bb096206bc15885d103b2107c0af80c3045e0f64116839100b200dc16e81eb0f6e035437f81dd03b601fc11940c3808a040c0dd84f5052a17440ec841f05420ec415d80d7051609543b387690ec21cc439e88d3032e030a06bc0db020210e42c181e502aa06e406b825881b7160406d4113945e079a026c123027e0642009c163004e07cc089818b002601320c8c0b503c6048a0c6c237055d05be096824305b502c6058822282c708fc0b78162804f09e4013418783da009a0c1c187004d058e45b802682b72254013414f91b2009a057c0af004d04fe11280268253087401341238316009c05a81bd03e606cc0c14017804e087400b410f84d611ac05c817501fa043c0648255011e103c0fd405184a2004e2c882d30e41003e01380dd001e0144123818f002600b414982c314610446013826b0b0e0b342358937021e04fc0478303002503ee09482910b9d02ce39288ad016503662588963056e0ad405987070e5e1dcc1dc8a7302c609ba059c7250e720b5426281d503ba076c0e34041804e00f433b81d103a600ec0c5804101f60434131802f04be0b04088801f038900ee16f825a8047009c00e85d107ce03640d680b3029e00ec19b839f05d6048c011414f804e0f9c06c81ad003a02cc33b81951216081c21c815500260a4c12c40db85a2))) (q (ReplayFast.packedGroup 5 0xacc11782a50722039c0bf823b137e037c3b3876905ba1cf40fc8208801b00040048045000a002c0ec81bb056609ac16882cd078a003413f821b0d3e1a4c3b4810e801b000c00480010d5a0014005804504d60b4416683c5079e06ec0d7804b056602e414a809b01520b1420f894b01a5002e001828a800f0294001c1330012000c0c280010012001402281bb0a8e03d400181c9001617440ec8417041a1d84362858f04a600240008295039200a4003822f04260c1c04f814e801700240018185000a011400181c903760a5406287610d8a094c00080090b1e00a407b80790016025432082f503ce04ac0604003800a01140008009001e000c13f81bb01ea17440ec8393082e00c4165400383fe003c0018295001a094c0048129015608f40898488800700240008005008a1ab40d781bb0a8e026c07a851f018a104c22381690ece1d1c39385d103b20e4c0768271012601842ea817d019a131c14382ff025a04bc3788003014600e2007c5d103fe00240008005008a076400681af0376151c07a801302c6009c14a8167083e052c05d87610ed608bc152822d11a61c7c08b8288801b002400086ad008a00140d781bb0a8e026c07a851f02d617440ec801704fe003400a8393082e01a400781790ece1d842f184b5096e03b40b087270dfe1b2422d845d02da27bc1d2821f008e0674033807d03be1b0415186d90c6a080a00ac0090002001402285d103b206ec00b827f00e60a540ba80f5002a08bc17e840f04a607fc0048051087203c200ac1ff0002005400440178002002400286ad008a17440ec81af037603d40ff8017003208bc152827a803306bc2e881ff002e05ac129800100120014356804503b206ec2a380f500d21d9c37f8727082e0e4c04d80ab052a0aec223810b0a42017c03180ed00f60a1c2ea8264802f17440d78017054a094c0228001001203d400c80510872063c3a48053145e00ec01782bf049a00b200cc005008a1ab40ec822f072206ec2a3829507b208b420f814b006e1dac37f87090e3e064c1d14017801202e41298009000203e4135816705a205ea00ac0fd04a5002600481fe801f011400281bb03b2003420b82ee801304cc12980050002011400481c9002a08bc1cc829d024e040c007828b0ac212e40248011152605ac09b80350e5e1d8c39c80bf011a07740ed81a4802b005c2e88014802f094c00488f7012206b43c38005008a000409381bb0206003c14585610972012400481c9052a0a64209811f02fa0dac1418226802b000409381bb001e0a2c00481c903b200340828016801f094c09980050002011435680090392051414a84130492) (q (ReplayFast.packedGroup 4 0x26c0028003001a002c0038045001e1ab42e881d90376105c12a87670e4e1db41c985670aca09dc2a182ef03520a1c00985d9002e08bc129801102d602b4096824b04e200661d9845900e2088a00bc253001200a400640138016001400380450006003400781bb0ba2076413b841705de09543b387270352150c3b086c50ace03ac009822f003e0056356800f023a05ac0ee812f0035004e00780450016000c0068007000a17440ec841704aa1d9c39381bb035209dc075811d05de0a1c34f827f0ed61c7c2b38565003e01140068009001e076420b816b03ba05c40ce829500621124533400f83920036129813303fe00040018007008a0014005800904ee06ec00681af00960acc10088ef0282003c2e881d9082e01a40be87690ec20a0c39e88d305e602f417a822f0346023a007c009001a08040a080af025217440798489027200fc02a400d826607fc001800b0d5a00240008007008a00140b5800d001e09dc0dd81af00960acc13585d1067e07641c9841700d21d9c3b487610e4e1cf4122869f04120bcc22e844702b2055c17b81470422086437c809b06f20c02007c00100060114005800504ee06bc02582b3045e0a9405e839901cd0036099800302d609dc2e881d9001e00340ff400f8002000c00280450d5a002c00381af0096) (ReplayFast.packedGroup 3 0x25303fe00240008003009e0032001c00300020a62001c1330002026c001800d003e000c002800b000e011400786ad002206ec2e881d9082e09543b4873d05e60be43b3872703521d2c1ea8181041e067c08d87610d8a09dc1778287023e0c843b68013045e0e640b58015048a00640754013800e0114002800f001200340008011002609fc48980d1052a03bc0ff40138002026c001800d003e000c022800f000e002c00680090d5a06ec2e881d9082e095400882770ec20e4c0b58245002605c414a4013801601143568005001e112405440118002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477974 : (runProg 6 (evenMask 217) (s2477974,get4 s2477974 0) p2477974).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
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
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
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
  intro h12 h20 h28 h122 h123 h125
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u76 := (R u12 Z527 12)
  have u84 := (R u20 Z951 20)
  have u92 := (R u28 Z1375 28)
  have u27 := (R u28 (R u20 (R u12 Z1383 12) 20) 28)
  have u26 := (R u28 (R u20 (R u12 Z1389 12) 20) 28)
  have u32 := (R u28 (R u20 (R u12 Z1392 12) 20) 28)
  have u60 := (R u28 (R u20 (R u12 Z1395 12) 20) 28)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2477974 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z4086,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1453,Z2306,(R u122 Z3089 122)⟩,⟨⟨(R Z469 u76 76),(R Z4165 u60 60),(R Z469 u76 76),(R Z469 u76 76)⟩,(R (R Z1687 u105 105) u113 113),Z2427,Z3317⟩,⟨(R u71 Z730 71),(R Z1876 u5 5),(R u20 Z2666 20),Z3712⟩,⟨(R u6 Z1069 6),Z2043,Z2835,(R Z3910 u27 27)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4107,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1510,Z2342,Z3174⟩,⟨Z586,Z1742,Z2474,Z3380⟩,⟨Z814,(R u6 Z1918 6),Z2706,Z3763⟩,⟨(R u7 Z1116 7),(R Z2138 u58 58),Z2855,Z3968⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4125,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1563,Z2381,Z3247⟩,⟨(R Z628 u69 69),Z1774,Z2544,Z3524⟩,⟨Z939,(R u7 Z1962 7),Z2758,Z3824⟩,⟨(R u71 Z1155 71),Z2205,Z2898,(R (R Z4050 u26 26) u32 32)⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4149,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1621,Z2401,Z3296⟩,⟨(R u70 Z677 70),Z1828,Z2627,Z3652⟩,⟨Z1032,(R u71 Z2000 71),Z2807,Z3873⟩,⟨(R (R Z1316 u89 89) u92 92),(R u12 Z2241 12),(R u57 Z2926 57),(R Z4068 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4094 u32 32),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1468,(R Z2326 u125 125),(R u57 Z3106 57)⟩,⟨(R u12 Z481 12),Z1705,Z2434,Z3321⟩,⟨(R u12 Z752 12),Z1884,Z2678,Z3719⟩,⟨Z1079,Z2054,Z2839,Z3926⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4111,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1514,Z2348,(R Z3183 u58 58)⟩,⟨Z599,Z1746,Z2484,Z3386⟩,⟨(R (R Z840 u89 89) u113 113),(R u70 Z1935 70),Z2725,Z3780⟩,⟨(R u7 Z1126 7),(R u122 Z2157 122),Z2859,Z3976⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z4129 u60 60),(R u71 Z308 71),(R u71 Z308 71)⟩,Z1567,Z2386,(R (R Z3260 u123 123) u125 125)⟩,⟨(R u6 Z644 6),Z1780,(R Z2565 u58 58),Z3589⟩,⟨(R Z949 u84 84),(R u7 Z1971 7),Z2766,Z3828⟩,⟨(R u20 Z1170 20),(R (R Z2220 u105 105) u123 123),Z2906,(R Z4054 u26 26)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4153,(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1636 u92 92),Z2412,Z3300⟩,⟨(R u7 Z694 7),Z1842,(R (R Z2644 u113 113) u123 123),Z3658⟩,⟨Z1039,Z2005,Z2811,Z3877⟩,⟨(R (R (R Z1372 u89 89) u92 92) u123 123),Z2255,(R u122 (R u121 Z2973 121) 122),(R Z4072 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4098 u32 32),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1479 u89 89) u125 125),Z2330,(R u57 Z3116 57)⟩,⟨Z519,Z1718,Z2456,Z3333⟩,⟨Z781,Z1892,Z2685,Z3735⟩,⟨(R u70 Z1093 70),(R u57 Z2067 57),Z2844,(R Z3934 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4115,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1528,Z2359,Z3211⟩,⟨Z612,Z1754,(R u57 Z2490 57),Z3425⟩,⟨(R Z894 u84 84),(R u70 Z1944 70),(R (R Z2747 u113 113) u125 125),Z3787⟩,⟨(R u71 Z1139 71),Z2170,Z2883,(R Z3985 u27 27)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4140,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1573,Z2390,Z3266⟩,⟨(R u6 Z653 6),Z1795,Z2583,Z3620⟩,⟨(R u28 (R u20 Z965 20) 28),(R u7 Z1977 7),Z2771,Z3835⟩,⟨Z1198,Z2224,Z2910,(R Z4058 u26 26)⟩⟩,⟨⟨⟨Z391,Z4157,Z391,Z391⟩,(R u1 Z1644 1),Z2416,Z3307⟩,⟨(R u7 Z706 7),Z1849,Z2648,Z3670⟩,⟨Z1048,Z2022,Z2817,Z3881⟩,⟨Z1429,(R Z2271 u76 76),(R u122 (R u121 Z2978 121) 122),(R Z4076 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4102,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1491,Z2336,(R u57 Z3123 57)⟩,⟨(R u12 Z528 12),Z1725,Z2461,Z3372⟩,⟨(R u1 Z795 1),Z1905,(R Z2696 u84 84),Z3758⟩,⟨(R u70 Z1103 70),(R u57 Z2076 57),Z2849,(R Z3948 u26 26)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4119,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1549,Z2363,Z3233⟩,⟨Z619,Z1768,(R u57 Z2499 57),Z3458⟩,⟨(R u20 Z902 20),(R u70 Z1950 70),(R (R Z2752 u113 113) u125 125),Z3803⟩,⟨(R u71 Z1148 71),Z2193,Z2890,(R Z4009 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4145,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1579,Z2395,Z3292⟩,⟨(R u70 Z667 70),Z1820,Z2616,Z3635⟩,⟨Z1019,(R u71 Z1993 71),Z2792,Z3854⟩,⟨(R Z1214 u84 84),(R u12 Z2230 12),(R u57 Z2922 57),(R Z4062 u26 26)⟩⟩,⟨⟨⟨Z421,Z4161,Z421,Z421⟩,Z1661,Z2421,Z3311⟩,⟨(R u71 Z723 71),Z1866,(R u20 Z2657 20),Z3696⟩,⟨Z1057,Z2033,Z2824,Z3885⟩,⟨Z1439,Z2276,(R u122 Z2998 122),Z4082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4087 u60 60),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1454,Z2317,(R u122 Z3090 122)⟩,⟨⟨(R Z473 u76 76),(R Z4166 u60 60),(R Z473 u76 76),(R Z473 u76 76)⟩,Z1693,Z2430,Z3318⟩,⟨(R u71 Z732 71),Z1879,Z2674,Z3713⟩,⟨(R u6 Z1071 6),Z2045,Z2836,(R Z3913 u32 32)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4108,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1511,Z2343,(R Z3179 u58 58)⟩,⟨Z587,Z1743,Z2476,Z3382⟩,⟨(R u65 Z821 65),(R u6 Z1920 6),Z2712,Z3775⟩,⟨(R u7 Z1118 7),(R Z2140 u58 58),Z2856,Z3972⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4126,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1564,Z2382,Z3257⟩,⟨Z633,Z1775,Z2547,Z3531⟩,⟨Z942,(R u7 Z1965 7),Z2759,Z3825⟩,⟨(R u71 Z1156 71),Z2214,Z2901,(R Z4051 u26 26)⟩⟩,⟨⟨⟨Z368,(R Z4150 u60 60),Z368,Z368⟩,Z1627,Z2409,Z3297⟩,⟨(R u70 Z679 70),Z1833,Z2639,Z3653⟩,⟨Z1034,(R u71 Z2002 71),Z2808,Z3874⟩,⟨Z1365,Z2251,(R u57 Z2927 57),(R Z4069 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4095 u32 32),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2327 u105 105) u125 125),(R u57 Z3110 57)⟩,⟨(R Z500 u27 27),Z1707,Z2435,Z3323⟩,⟨Z768,Z1886,Z2679,Z3721⟩,⟨(R u70 Z1086 70),Z2059,Z2840,Z3928⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4112,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1516,Z2356,Z3198⟩,⟨(R Z601 u5 5),Z1748,Z2485,Z3388⟩,⟨Z845,(R u70 Z1938 70),Z2729,Z3782⟩,⟨(R u7 Z1127 7),(R u122 Z2160 122),Z2862,Z3978⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4130,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1569,Z2387,(R Z3261 u125 125)⟩,⟨(R u6 Z647 6),Z1786,(R Z2566 u58 58),Z3591⟩,⟨(R u20 Z952 20),(R u7 Z1973 7),Z2767,Z3829⟩,⟨(R u20 Z1176 20),(R Z2221 u123 123),Z2907,(R Z4055 u26 26)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4154,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1637,Z2413,Z3303⟩,⟨(R u7 Z695 7),Z1846,(R Z2645 u123 123),Z3661⟩,⟨Z1041,Z2011,Z2813,Z3878⟩,⟨(R (R Z1373 u92 92) u123 123),Z2257,(R u122 (R u121 Z2974 121) 122),(R Z4073 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4099 u32 32) u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1480 u89 89) u125 125),Z2332,(R u57 Z3117 57)⟩,⟨(R Z521 u76 76),Z1720,Z2458,Z3335⟩,⟨(R Z786 u76 76),Z1895,Z2687,Z3737⟩,⟨(R u70 Z1099 70),(R u57 Z2070 57),Z2845,Z3936⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z4116,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,Z1529,Z2360,Z3219⟩,⟨Z613,Z1758,(R u57 Z2493 57),Z3434⟩,⟨(R Z895 u84 84),(R u70 Z1946 70),(R (R Z2748 u113 113) u125 125),Z3789⟩,⟨(R u71 Z1142 71),Z2189,Z2884,(R Z3986 u27 27)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4141,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1575,Z2392,Z3267⟩,⟨Z656,Z1798,Z2594,Z3621⟩,⟨Z1004,(R u7 Z1978 7),Z2782,Z3837⟩,⟨Z1204,Z2225,(R u57 Z2919 57),(R Z4059 u26 26)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4158,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u1 Z1647 1),Z2418,Z3308⟩,⟨(R u71 Z714 71),Z1850,Z2650,Z3689⟩,⟨(R Z1051 u69 69),Z2023,Z2820,Z3882⟩,⟨Z1431,(R Z2272 u76 76),(R u122 (R u121 Z2979 121) 122),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4103,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R (R Z1502 u26 26) u32 32),Z2339,(R u57 Z3124 57)⟩,⟨(R u28 (R u12 Z539 12) 28),Z1727,Z2464,Z3373⟩,⟨(R u1 Z798 1),(R u6 Z1909 6),(R Z2697 u84 84),Z3759⟩,⟨Z1105,(R u57 Z2080 57),Z2850,(R Z3950 u27 27)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4120 u60 60),(R u70 Z277 70),(R u70 Z277 70)⟩,Z1550,Z2365,Z3234⟩,⟨Z622,Z1769,(R u57 Z2502 57),Z3481⟩,⟨(R u20 Z905 20),(R u70 Z1951 70),Z2753,Z3805⟩,⟨(R u71 Z1150 71),Z2194,Z2892,(R Z4010 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4146,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1581,Z2396,Z3293⟩,⟨(R u70 Z668 70),Z1823,Z2617,Z3642⟩,⟨Z1022,(R u71 Z1994 71),Z2804,Z3861⟩,⟨(R u57 Z1234 57),Z2234,(R u57 Z2923 57),(R (R Z4064 u27 27) u32 32)⟩⟩,⟨⟨⟨(R u12 Z425 12),(R Z4162 u60 60),(R u12 Z425 12),(R u12 Z425 12)⟩,(R u65 Z1670 65),Z2422,Z3312⟩,⟨(R u71 Z726 71),Z1869,Z2659,Z3707⟩,⟨(R u6 Z1060 6),Z2034,Z2829,(R Z3907 u26 26)⟩,⟨Z1440,Z2297,(R u57 Z3010 57),Z4083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4088,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1457,(R (R Z2323 u105 105) u125 125),(R u122 Z3092 122)⟩,⟨⟨Z474,Z4167,Z474,Z474⟩,Z1698,Z2432,Z3319⟩,⟨Z739,Z1880,Z2675,Z3716⟩,⟨(R u6 Z1074 6),Z2049,Z2837,Z3919⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4109,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1512,Z2345,(R Z3180 u58 58)⟩,⟨Z590,Z1744,Z2482,Z3384⟩,⟨(R u65 Z824 65),(R u6 Z1921 6),Z2721,Z3776⟩,⟨(R u7 Z1122 7),(R Z2142 u58 58),Z2857,(R Z3973 u60 60)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4127,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1565,Z2383,(R (R Z3258 u123 123) u125 125)⟩,⟨(R u6 Z638 6),Z1777,(R Z2562 u58 58),Z3555⟩,⟨(R Z945 u84 84),(R u7 Z1967 7),Z2760,Z3826⟩,⟨Z1158,(R (R Z2217 u105 105) u123 123),Z2902,(R Z4052 u26 26)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4151,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1634 u92 92),Z2410,Z3298⟩,⟨Z682,Z1837,(R (R Z2641 u113 113) u123 123),Z3654⟩,⟨Z1035,(R u71 Z2003 71),Z2809,Z3875⟩,⟨(R (R (R Z1370 u89 89) u92 92) u123 123),Z2252,(R u57 Z2928 57),(R Z4070 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4096 u32 32),(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2328 u105 105) u125 125),(R u57 Z3111 57)⟩,⟨Z512,Z1710,Z2437,Z3327⟩,⟨Z769,Z1889,Z2681,Z3722⟩,⟨(R u70 Z1089 70),Z2060,Z2841,Z3932⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4113,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1518,Z2357,Z3200⟩,⟨Z609,Z1749,Z2486,Z3390⟩,⟨(R u20 Z849 20),(R u70 Z1940 70),Z2736,Z3784⟩,⟨(R u7 Z1129 7),Z2161,Z2880,(R Z3983 u26 26)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4131,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1570,Z2388,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u6 Z648 6),Z1789,(R Z2567 u58 58),Z3602⟩,⟨(R u28 (R u20 Z959 20) 28),(R u7 Z1974 7),Z2768,Z3830⟩,⟨Z1191,(R (R Z2222 u105 105) u123 123),Z2908,(R Z4056 u26 26)⟩⟩,⟨⟨⟨(R u1 Z382 1),(R Z4155 u60 60),(R u1 Z382 1),(R u1 Z382 1)⟩,(R Z1638 u92 92),Z2414,Z3304⟩,⟨(R u7 Z700 7),Z1847,(R (R Z2646 u113 113) u123 123),Z3663⟩,⟨Z1043,Z2016,Z2814,Z3879⟩,⟨(R (R Z1374 u89 89) u123 123),Z2260,(R u122 (R u121 Z2975 121) 122),(R (R Z4074 u27 27) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4100 u32 32),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1481,Z2333,(R u57 Z3118 57)⟩,⟨(R Z522 u76 76),Z1721,Z2459,Z3337⟩,⟨(R Z787 u76 76),(R Z1900 u69 69),Z2690,Z3739⟩,⟨(R u70 Z1100 70),(R u57 Z2072 57),Z2846,Z3938⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4117,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,Z1530,Z2361,Z3231⟩,⟨Z616,Z1760,(R u57 Z2496 57),Z3446⟩,⟨(R Z897 u84 84),(R u70 Z1947 70),(R Z2750 u125 125),Z3791⟩,⟨(R u71 Z1144 71),Z2191,Z2885,Z3993⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4143,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1576,Z2393,Z3272⟩,⟨(R u70 Z661 70),Z1799,Z2600,Z3629⟩,⟨Z1009,(R u71 Z1988 71),Z2783,Z3839⟩,⟨(R Z1210 u84 84),(R u12 Z2227 12),(R u57 Z2920 57),(R (R Z4060 u26 26) u60 60)⟩⟩,⟨⟨⟨(R u65 Z405 65),(R Z4159 u60 60),(R u65 Z405 65),(R u65 Z405 65)⟩,(R u1 Z1653 1),Z2419,Z3309⟩,⟨(R u71 Z717 71),Z1852,(R u20 Z2651 20),Z3690⟩,⟨(R Z1053 u69 69),Z2025,Z2821,Z3883⟩,⟨Z1433,(R Z2273 u76 76),(R u122 (R u121 Z2981 121) 122),Z4079⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4105,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1508,Z2340,Z3158⟩,⟨(R u12 Z549 12),Z1730,Z2465,Z3375⟩,⟨(R u1 Z800 1),(R u6 Z1912 6),(R Z2699 u84 84),Z3760⟩,⟨Z1110,(R u57 Z2081 57),Z2853,Z3965⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4122,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1561,Z2371,Z3237⟩,⟨Z625,Z1772,(R u57 Z2503 57),Z3517⟩,⟨Z935,Z1952,Z2754,Z3806⟩,⟨(R u71 Z1152 71),Z2196,Z2895,(R (R Z4048 u26 26) u27 27)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4147,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1616,Z2398,Z3294⟩,⟨(R u70 Z673 70),Z1824,Z2618,Z3645⟩,⟨(R Z1025 u5 5),(R u71 Z1997 71),Z2805,Z3866⟩,⟨(R u57 Z1235 57),(R u12 Z2236 12),(R u57 Z2924 57),(R Z4065 u27 27)⟩⟩,⟨⟨⟨Z428,Z4163,Z428,Z428⟩,(R u65 Z1673 65),Z2424,Z3313⟩,⟨(R u71 Z727 71),(R Z1874 u5 5),(R u20 Z2660 20),Z3708⟩,⟨(R u6 Z1063 6),Z2035,Z2833,(R Z3908 u26 26)⟩,⟨Z1442,Z2299,(R u57 Z3011 57),Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4089,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1462,(R (R Z2325 u105 105) u125 125),(R (R Z3103 u92 92) u123 123)⟩,⟨(R u12 Z478 12),Z1701,Z2433,Z3320⟩,⟨(R u12 Z746 12),Z1881,Z2676,Z3718⟩,⟨(R u6 Z1077 6),Z2051,Z2838,Z3923⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4110 u60 60),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1513,Z2346,(R Z3181 u58 58)⟩,⟨Z596,Z1745,Z2483,Z3385⟩,⟨(R u65 Z830 65),(R u6 Z1923 6),Z2722,Z3778⟩,⟨(R u7 Z1124 7),(R Z2143 u58 58),Z2858,(R Z3974 u60 60)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4128,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1566,Z2385,(R (R Z3259 u123 123) u125 125)⟩,⟨(R u6 Z641 6),Z1778,(R Z2563 u58 58),Z3559⟩,⟨(R Z947 u84 84),(R u7 Z1968 7),Z2764,Z3827⟩,⟨Z1163,(R (R Z2219 u105 105) u123 123),Z2903,(R Z4053 u26 26)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4152,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1635 u92 92),Z2411,Z3299⟩,⟨Z686,Z1839,(R (R Z2642 u113 113) u123 123),Z3656⟩,⟨Z1037,(R u71 Z2004 71),Z2810,Z3876⟩,⟨(R (R (R Z1371 u89 89) u92 92) u123 123),Z2254,(R (R u57 Z2929 57) u58 58),(R Z4071 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4097 u32 32),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1478 u125 125),Z2329,(R u57 Z3112 57)⟩,⟨Z516,Z1716,Z2444,Z3328⟩,⟨Z775,Z1890,Z2684,Z3733⟩,⟨(R u70 Z1091 70),Z2061,Z2843,(R Z3933 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4114,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1519,Z2358,(R Z3208 u125 125)⟩,⟨Z610,Z1752,Z2487,Z3410⟩,⟨(R u20 Z858 20),(R u70 Z1941 70),Z2742,Z3786⟩,⟨(R u7 Z1130 7),(R u122 Z2163 122),Z2881,(R Z3984 u26 26)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z4137 u60 60),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1571,Z2389,Z3264⟩,⟨(R u6 Z650 6),Z1794,(R u122 Z2581 122),Z3613⟩,⟨(R u28 (R u20 Z962 20) 28),(R u7 Z1976 7),Z2770,Z3833⟩,⟨Z1193,Z2223,Z2909,(R Z4057 u26 26)⟩⟩,⟨⟨⟨(R u1 Z385 1),Z4156,(R u1 Z385 1),(R u1 Z385 1)⟩,(R Z1639 u92 92),Z2415,Z3306⟩,⟨(R u7 Z703 7),Z1848,Z2647,Z3665⟩,⟨Z1045,Z2019,Z2815,Z3880⟩,⟨Z1428,Z2266,(R u122 (R u121 Z2976 121) 122),(R Z4075 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4101 u32 32),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1490,Z2335,(R u57 Z3122 57)⟩,⟨(R Z525 u76 76),Z1722,Z2460,Z3341⟩,⟨(R Z790 u76 76),(R Z1901 u69 69),(R Z2695 u84 84),Z3756⟩,⟨(R u70 Z1102 70),(R u57 Z2074 57),Z2847,(R Z3947 u26 26)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4118,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1534,Z2362,Z3232⟩,⟨Z618,Z1763,(R u57 Z2497 57),Z3456⟩,⟨Z898,(R u70 Z1949 70),(R (R Z2751 u113 113) u125 125),Z3801⟩,⟨(R u71 Z1146 71),Z2192,Z2886,Z3995⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4144 u60 60),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1578,Z2394,Z3278⟩,⟨(R u70 Z664 70),Z1800,Z2615,Z3632⟩,⟨Z1013,(R u71 Z1991 71),Z2791,Z3840⟩,⟨(R Z1212 u84 84),Z2228,(R u57 Z2921 57),(R Z4061 u26 26)⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4160,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u1 Z1659 1),Z2420,Z3310⟩,⟨(R u71 Z721 71),Z1860,Z2653,Z3691⟩,⟨(R Z1056 u69 69),Z2028,Z2823,Z3884⟩,⟨Z1434,(R Z2275 u76 76),(R u122 (R u121 Z2982 121) 122),Z4081⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4106,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1509,Z2341,Z3172⟩,⟨Z580,Z1741,Z2470,Z3376⟩,⟨(R u1 Z809 1),(R u6 Z1915 6),Z2700,Z3762⟩,⟨(R u7 Z1113 7),(R u57 Z2083 57),Z2854,Z3966⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4124,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1562,Z2380,Z3245⟩,⟨(R Z627 u69 69),Z1773,Z2541,Z3519⟩,⟨Z937,Z1958,Z2755,Z3823⟩,⟨(R u71 Z1153 71),Z2203,Z2896,(R Z4049 u26 26)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4148,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1617,Z2399,Z3295⟩,⟨(R u70 Z674 70),Z1825,Z2626,Z3651⟩,⟨(R Z1027 u5 5),(R u71 Z1999 71),Z2806,Z3868⟩,⟨(R (R Z1237 u26 26) u27 27),(R u12 Z2238 12),(R u57 Z2925 57),(R Z4067 u27 27)⟩⟩,⟨⟨⟨(R u12 Z434 12),Z4164,(R u12 Z434 12),(R u12 Z434 12)⟩,(R u65 Z1679 65),Z2425,Z3316⟩,⟨(R u71 Z729 71),(R Z1875 u5 5),(R u20 Z2663 20),Z3710⟩,⟨(R u6 Z1065 6),Z2038,Z2834,(R Z3909 u27 27)⟩,⟨Z1452,Z2304,(R u57 Z3013 57),Z4085⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477974 ok2477974)
