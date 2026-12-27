import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s1874031 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 139651399532616) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 64324987297813) (lf 136903762043033) (lf 3244301)) (node (lf 46732801155093) (lf 68723570860085) (lf 107598382910851810972958756) (lf 3539285)) (node (lf 4228128799) (lf 7822338331541218279556) (lf 59930565189677) (lf 917509)) (node (lf 127005875364007) (lf 16040730831) (lf 7986798647) (lf 11275075624))) (node (node (node (lf 1351813) (lf 14362214486) (lf 1351813) (lf 1351813)) (lf 101717107859607) (lf 53332555817037) (lf 3178785)) (node (lf 47830433718291) (lf 69823350956091) (lf 131407277777063) (lf 3375461)) (node (lf 106113677910169) (lf 127007486189767) (lf 62129856929895) (lf 14630469639)) (node (lf 6789194545579406164104) (lf 6107586579) (lf 2089179) (lf 125356405981236))) (node (node (node (lf 1417373) (lf 16643981408) (lf 1417373) (lf 1417373)) (lf 35737953542169) (lf 69825498701915) (lf 3506485)) (node (lf 7895918115861830975622) (lf 140200551833775) (lf 66528037642341) (lf 3285391)) (node (lf 29140078370853) (lf 119311039013063) (lf 62129856716849) (lf 1187936)) (node (lf 3288719403) (lf 103367511405016791359471638) (lf 140203706269886) (lf 128655075131446))) (node (node (node (lf 1187977) (lf 138554169589866) (lf 1187977) (lf 1187977)) (lf 136901614280873) (lf 53332555735073) (lf 3211591)) (node (lf 7969822186296669536392) (lf 13356277955) (lf 1925227) (lf 3187075)) (node (lf 30239321546787) (lf 7315497035) (lf 8121131061) (lf 119856968712216)) (node (lf 62125695672361) (lf 53332287348809) (lf 8120967233) (lf 12885688384)))) (node (node (node (node (lf 1204359) (lf 125358553464916) (lf 1204359) (lf 1204359)) (lf 103915996881045) (lf 136903761928345) (lf 3211535)) (node (lf 99516339626131) (lf 106115557187765) (lf 130307497435301) (lf 3473751)) (node (lf 10805829783) (lf 47833655337027) (lf 62129722662957) (lf 16912449541)) (node (lf 1384489) (lf 53331750412361) (lf 136904835801273) (lf 11275206696))) (node (node (node (lf 319495) (lf 14630518874) (lf 319495) (lf 319495)) (lf 101167352037526) (lf 68725718605909) (lf 3227943)) (node (lf 47832446984211) (lf 34638576148511) (lf 130857454854310) (lf 3506533)) (node (lf 1335331) (lf 127008023109831) (lf 61030076833871) (lf 15435874311)) (node (lf 58827831877675) (lf 102762974726248130400632852) (lf 1794235) (lf 136351522422836))) (node (node (node (lf 647199) (lf 128658162139236) (lf 647199) (lf 647199)) (lf 101717107974313) (lf 69825364451415) (lf 3424567)) (node (lf 84628054252200188107210772) (lf 4362575921) (lf 66528037642281) (lf 3457393)) (node (lf 88253503491431971867082756) (lf 8560262138234951729288) (lf 958547) (lf 16643981329)) (node (lf 7449600047) (lf 122610110881943) (lf 8523817073) (lf 139650191573046))) (node (node (node (lf 1204243) (lf 17046683760) (lf 1204243) (lf 1204243)) (lf 136902151184537) (lf 7181475939) (lf 3424585)) (node (lf 50029859659795) (lf 55530236715075) (lf 61030076801099) (lf 3416479)) (node (lf 56628540137507) (lf 15906513101) (lf 7852564565) (lf 128653061865496)) (node (lf 106114751766697) (lf 53332287332425) (lf 3195139) (lf 138551351017536)))) (node (node (node (node (lf 1597587) (lf 136353669906516) (lf 1597587) (lf 1597587)) (lf 103366241058964) (lf 51133398278219) (lf 3358995)) (node (lf 117110136316053) (lf 106115557138589) (lf 129757741613220) (lf 3391835)) (node (lf 14966579351) (lf 56630687899719) (lf 139104127639757) (lf 10200743943)) (node (lf 89464347826474012186542088) (lf 114912791199888) (lf 136904768684216) (lf 100067638165556))) (node (node (node (lf 1368199) (lf 14630649946) (lf 1368199) (lf 1368199)) (lf 35737953558581) (lf 68725718556749) (lf 3457321)) (node (lf 100615582834835) (lf 69823216672799) (lf 62129454243941) (lf 3424615)) (node (lf 3422871587) (lf 1646665) (lf 110621361578709332299202606) (lf 16643981319)) (node (lf 3288703013) (lf 120960776315076) (lf 14020088509751603462204) (lf 105565330604086))) (node (node (node (lf 1695879) (lf 139653278580836) (lf 1695879) (lf 1695879)) (lf 136902151184567) (lf 69825364418591) (lf 3359035)) (node (lf 88520954929301) (lf 869299194305118384) (lf 128108608659625) (lf 3424627)) (node (lf 99517413531813) (lf 58829979623499) (lf 974899) (lf 17046839422)) (node (lf 12819226795) (lf 122060287959190) (lf 8523751489) (lf 12483035194))) (node (node (lf 82814444134824463330082835) (lf 33539064422427) (lf 6913024067) (lf 3244363)) (node (lf 1946378261) (lf 55531042086981) (lf 13355929156955920744490) (lf 3441023)) (node (lf 96218610196643) (lf 5436465227) (lf 8523817079) (lf 139648178307096)) (node (lf 3959857203) (lf 48933972287513) (lf 3350935) (lf 119860189937736)))) (node (node (node (node (lf 303109) (lf 14362083414) (lf 303109) (lf 303109)) (lf 93696104730989123407855638) (lf 12765570287955624935450) (lf 3408153)) (node (lf 7822230220957683957892) (lf 139100905971885) (lf 108202919607636519910162470) (lf 3440993)) (node (lf 53328528793625) (lf 113812943986883) (lf 1135037413930598604) (lf 12885426183)) (node (lf 101716168335525) (lf 6107619411) (lf 2072811) (lf 116560312827956))) (node (node (node (lf 6198790635083801870468) (lf 15301640288) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 35737953558553) (lf 1135028616763637916) (lf 3375413)) (node (lf 118209782161559) (lf 140200686117047) (lf 66528037642343) (lf 3359083)) (node (lf 1351717) (lf 99135754527523827993837576) (lf 1144045712696787118) (lf 17046683655)) (node (lf 12684992677) (lf 1761367) (lf 14093884494345342271550) (lf 119858981978166))) (node (node (node (lf 927837191354318982) (lf 138553901154406) (lf 927837191354318982) (lf 927837191354318982)) (lf 106115288703145) (lf 1144036915530023070) (lf 3547567)) (node (lf 119307817394325) (lf 869298094524989600) (lf 136904835899593) (lf 3277173)) (node (lf 8412490009117514285188) (lf 113813212455107) (lf 13651122103079349665842) (lf 105563317338136)) (node (lf 16040583343) (lf 53332287348821) (lf 8389533793) (lf 138550948364346))) (node (node (lf 46730922074131) (lf 1548349) (lf 1876069) (lf 3391829)) (node (lf 12684861589) (lf 117111747289283) (lf 68727060930667) (lf 786437)) (node (lf 127005338443943) (lf 7449731143) (lf 8523800679) (lf 109962437656616)) (node (lf 3959840803) (lf 136903762043093) (lf 3547567) (lf 128656283091016))))) (node (node (node (node (node (lf 1204357) (lf 117661971955796) (lf 1204357) (lf 1204357)) (lf 93091568025198314593337380) (lf 136903762026697) (lf 3293453)) (node (lf 46732801187861) (lf 68723570860077) (lf 107598678058756990325784612) (lf 3359063)) (node (lf 2080595991) (lf 8412634141899923931268) (lf 68726792478797) (lf 1089648)) (node (lf 6715398561535624495238) (lf 14966972615) (lf 7986667575) (lf 125355600674856))) (node (node (node (lf 1613957) (lf 136353804124246) (lf 1613957) (lf 1613957)) (lf 105015642742935) (lf 68725987057755) (lf 3391779)) (node (lf 30238650343447) (lf 35738356211759) (lf 128108608413863) (lf 3391845)) (node (lf 106113677893785) (lf 127008023060679) (lf 69826572574827) (lf 786439)) (node (lf 8560118005452542083208) (lf 1744981) (lf 2089147) (lf 126455917625396))) (node (node (node (lf 1679517) (lf 16912449632) (lf 1679517) (lf 1679517)) (lf 31339638497305) (lf 53332690034719) (lf 3522869)) (node (lf 7896026205551422750854) (lf 140200551833759) (lf 62129454227529) (lf 3309935)) (node (lf 55528357437477) (lf 119311039013061) (lf 111225344864161882050265136) (lf 15704342545)) (node (lf 4228259887) (lf 103367511432038939215052822) (lf 8523849849) (lf 12214730806))) (node (node (node (lf 1319057) (lf 139653681234026) (lf 1319057) (lf 1319057)) (lf 136901614280857) (lf 6510321697) (lf 3227975)) (node (lf 7969822190145161576584) (lf 111063963566275) (lf 61030211084387) (lf 3219847)) (node (lf 56627600613411) (lf 14027432139) (lf 8389566565) (lf 10201333784)) (node (lf 62126769446953) (lf 66526963769431) (lf 7584096321) (lf 125357211287616)))) (node (node (node (node (lf 1335431) (lf 126458065109076) (lf 1335431) (lf 1335431)) (lf 103366442524836) (lf 977398781112287384) (lf 3244303)) (node (lf 117110136283283) (lf 139101174472891) (lf 129757943210180) (lf 3490135)) (node (lf 12819112095) (lf 56629748359235) (lf 68727060930637) (lf 16912523388)) (node (lf 26940786663461) (lf 62128917192777) (lf 16712007896) (lf 136350717116456))) (node (node (node (lf 581639) (lf 125358956118106) (lf 581639) (lf 581639)) (lf 855785096552431766) (lf 51133398294557) (lf 3375401)) (node (lf 47832447049751) (lf 69823216705591) (lf 127558852591782) (lf 3539301)) (node (lf 2885984291) (lf 7896134315035445444742) (lf 61030076833839) (lf 15704342535)) (node (lf 58827831894059) (lf 102762974708232082422267924) (lf 1144052859522465978) (lf 138550545711156))) (node (node (node (lf 9961593105864873607174) (lf 15301738596) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 101717107974297) (lf 52232909938719) (lf 3473719)) (node (lf 84628054252196339615170568) (lf 106115691389089) (lf 62129453998121) (lf 3482023)) (node (lf 99517145063587) (lf 8560262142083443769480) (lf 958515) (lf 16912449553)) (node (lf 11879702695) (lf 119311441649815) (lf 8523817057) (lf 105565599039546))) (node (node (node (lf 1812111379) (lf 138555109113976) (lf 1812111379) (lf 1812111379)) (lf 136901614182553) (lf 6778806339) (lf 3457353)) (node (lf 50031738740763) (lf 46734412161093) (lf 61030076604459) (lf 3441021)) (node (lf 56628540203047) (lf 14832738501) (lf 7852564533) (lf 10201464856)) (node (lf 797232803100295312) (lf 66526963769429) (lf 3219847) (lf 139650862661696)))) (node (node (node (node (lf 1597603) (lf 138552693194836) (lf 1597603) (lf 1597603)) (lf 846777897163456660) (lf 51133398212635) (lf 3473683)) (node (lf 117110136348821) (lf 139101174472885) (lf 1892455) (lf 3440987)) (node (lf 14966841503) (lf 56630687883331) (lf 139104127639725) (lf 11274616839)) (node (lf 89464347826477860678582280) (lf 5839167571) (lf 136904768684216) (lf 102266661453876))) (node (node (node (lf 1630343) (lf 136354072559706) (lf 1630343) (lf 1630343)) (lf 31339772813353) (lf 139103053717709) (lf 3506473)) (node (lf 118207768879251) (lf 106115691405495) (lf 66527500755045) (lf 3457383)) (node (lf 87650737709102135901454371) (lf 44535120453701) (lf 140203773452495) (lf 16644104312)) (node (lf 11879686309) (lf 120960776315028) (lf 139104060407996) (lf 109963377180726))) (node (node (node (lf 1433759) (lf 128658296356966) (lf 1433759) (lf 1433759)) (lf 101717107875993) (lf 140202699579599) (lf 3391803)) (node (lf 119307280507029) (lf 869299194305118368) (lf 136904835915977) (lf 3473779)) (node (lf 125906229469349) (lf 58829979639883) (lf 811091) (lf 92369177608216)) (node (lf 16040452267) (lf 118761685827734) (lf 8523620417) (lf 128655343566906))) (node (node (lf 10134659219) (lf 11584834534455804051498) (lf 6913024035) (lf 3178833)) (node (lf 10805813397) (lf 97926681079912863791333380) (lf 13355938164155175485482) (lf 10200743941)) (node (lf 100616656707747) (lf 5436465223) (lf 8121147495) (lf 98967321215016)) (node (lf 3557187603) (lf 66526426865689) (lf 3416479) (lf 13422559304)))) (node (node (node (node (lf 565253) (lf 125358687682646) (lf 565253) (lf 565253)) (lf 93696104703966975552176150) (lf 14967087323) (lf 3473689)) (node (lf 1237015) (lf 139100905971869) (lf 108203214755541699262988326) (lf 3473761)) (node (lf 35736342732825) (lf 118210990497987) (lf 1135037413930598572) (lf 13422362631)) (node (lf 128104984289447) (lf 5839151171) (lf 2072795) (lf 117659824472116))) (node (node (node (lf 7379382255801213173892) (lf 15435874400) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 31339772715033) (lf 1826911) (lf 3391797)) (node (lf 118209782145171) (lf 140200686117039) (lf 62129454243913) (lf 3391851)) (node (lf 29139809902627) (lf 99135754527527676485877768) (lf 7584211053) (lf 17046757502)) (node (lf 15906218149) (lf 103367511432038939215151174) (lf 17114718431) (lf 12214599734))) (node (node (node (lf 270353) (lf 139653412798566) (lf 270353) (lf 270353)) (lf 106115288703129) (lf 1144036915261587614) (lf 3178821)) (node (lf 101715094446217) (lf 1597507) (lf 136904835899561) (lf 3252619)) (node (lf 8412526040113556504708) (lf 129206509461699) (lf 8389599349) (lf 109961363914776)) (node (lf 1450033) (lf 48934106603593) (lf 8389533761) (lf 139650460008506))) (node (node (lf 46732801122323) (lf 35738222026805) (lf 64328208785445) (lf 3424597)) (node (lf 14832345237) (lf 125908377182403) (lf 62129722712141) (lf 1089632)) (node (lf 127005875314855) (lf 14027448523) (lf 8523800663) (lf 116559507521576)) (node (lf 3959840787) (lf 119311441764505) (lf 3383707) (lf 13422690376))))) (node (node (node (node (node (lf 1335429) (lf 119860995244116) (lf 1335429) (lf 1335429)) (lf 93091568025198314593337364) (lf 119311307448473) (lf 3326221)) (node (lf 99516071190675) (lf 68723570860061) (lf 107598678076773038304034852) (lf 3408215)) (node (lf 4228112411) (lf 8412670172895966150788) (lf 68726792478765) (lf 16643981317)) (node (lf 8486285992611741450374) (lf 16040714439) (lf 2039929) (lf 126455112319016))) (node (node (node (lf 73735) (lf 138552827412566) (lf 73735) (lf 73735)) (lf 104465954168998) (lf 53332555816989) (lf 3227941)) (node (lf 47830836387863) (lf 69823350956087) (lf 131407143297191) (lf 3424613)) (node (lf 725166411895472272) (lf 127007486173379) (lf 69826572574823) (lf 1106016)) (node (lf 8560118009301034123400) (lf 64327135043605) (lf 1925339) (lf 128654940913716))) (node (node (node (lf 1679533) (lf 17046683744) (lf 1679533) (lf 1679533)) (lf 35737953443865) (lf 69825498701911) (lf 3359031)) (node (lf 1253401) (lf 9371806279240076607646) (lf 62129454227497) (lf 3408241)) (node (lf 55528894308389) (lf 7969930299079227113608) (lf 974965) (lf 917521)) (node (lf 4228243495) (lf 103367511432038389123694614) (lf 8523849841) (lf 136351656640566))) (node (node (node (lf 1450129) (lf 16643981424) (lf 1450129) (lf 1450129)) (lf 106115288604825) (lf 106389051217826615441096736) (lf 3375433)) (node (lf 7969822190145161560200) (lf 1613893) (lf 61030211084363) (lf 3375485)) (node (lf 56628003282983) (lf 15906480331) (lf 8389566549) (lf 125354526933016)) (node (lf 91882494649641645491191824) (lf 53332287348761) (lf 3162371) (lf 128655746220096)))) (node (node (node (node (lf 1597575) (lf 128657088397396) (lf 1597575) (lf 1597575)) (lf 103366442524820) (lf 1117012018962432152) (lf 3293455)) (node (lf 99516339658901) (lf 139100906021045) (lf 129757943210148) (lf 3539287)) (node (lf 14966595743) (lf 47834058006599) (lf 68726792429645) (lf 17046683653)) (node (lf 89464347826477860678582308) (lf 101553901350691461298487312) (lf 16712007864) (lf 138549740404776))) (node (node (node (lf 1122439) (lf 126458467762266) (lf 1122439) (lf 1122439)) (lf 104465886920854) (lf 53332555767885) (lf 3408169)) (node (lf 84023517546408279781031942) (lf 69823216705583) (lf 130857387475110) (lf 3359079)) (node (lf 6644080675) (lf 8486430125394151096454) (lf 69826438324303) (lf 917511)) (node (lf 58827831861283) (lf 119311307415701) (lf 2072701) (lf 139650057355316))) (node (node (node (lf 1302663) (lf 136354743648356) (lf 1302663) (lf 1302663)) (lf 136901614297269) (lf 69825364451407) (lf 3506487)) (node (lf 84628054252200188107210760) (lf 106115691323553) (lf 136904835916005) (lf 3359091)) (node (lf 125905424130211) (lf 8560262142083443753096) (lf 974947) (lf 16912621692)) (node (lf 12819243183) (lf 122609976533143) (lf 8523817025) (lf 116560715481146))) (node (node (node (lf 3422724115) (lf 139654620758136) (lf 3422724115) (lf 3422724115)) (lf 7084382990303170461848) (lf 6778806307) (lf 3490121)) (node (lf 50031738707987) (lf 55530505183301) (lf 13355938164705535475786) (lf 3383707)) (node (lf 88858040197222780681601030) (lf 15906480325) (lf 7852433461) (lf 136349643374616)) (node (lf 864788446912544912) (lf 53332287332377) (lf 3227907) (lf 116561655005256)))) (node (node (node (node (lf 873787397950718084) (lf 139652204838996) (lf 873787397950718084) (lf 873787397950718084)) (lf 1499191) (lf 12765570287955625001034) (lf 3162391)) (node (lf 6641530511650192507012) (lf 139101174472877) (lf 108203214782563847118798918) (lf 3473755)) (node (lf 1318945) (lf 98530627489893313900199942) (lf 139104127590605) (lf 12080021511)) (node (lf 89464347826477860678565896) (lf 6107603027) (lf 136904768684216) (lf 105565196386356))) (node (node (node (lf 40134926082057) (lf 138553095848026) (lf 40134926082057) (lf 40134926082057)) (lf 31339772813337) (lf 139103053717661) (lf 3522857)) (node (lf 100615985504407) (lf 106115691372719) (lf 57731273498697) (lf 3506535)) (node (lf 11208532131) (lf 99135754527527676485877828) (lf 140203773452463) (lf 16912449543)) (node (lf 12685025453) (lf 118761551593620) (lf 2089087) (lf 116560447045686))) (node (node (node (lf 1695903) (lf 15435956326) (lf 1695903) (lf 1695903)) (lf 136901614297257) (lf 140202699579551) (lf 3440955)) (node (lf 119307280507017) (lf 869299194305052832) (lf 136904835915945) (lf 3506547)) (node (lf 125906229502117) (lf 58829979607107) (lf 811059) (lf 98966247473176)) (node (lf 12819226791) (lf 122060220711062) (lf 8389599345) (lf 12483166266))) (node (node (lf 1220629) (lf 11584834534455804051482) (lf 7181459523) (lf 3342673)) (node (lf 12684894365) (lf 97926681115943859833552900) (lf 1941613) (lf 11274616837)) (node (lf 127004935774371) (lf 7449731147) (lf 8121147479) (lf 100066832859176)) (node (lf 3959873587) (lf 53332287234073) (lf 3482023) (lf 125357748158536)))) (node (node (node (node (lf 1122437) (lf 126458199326806) (lf 1122437) (lf 1122437)) (lf 93696104730989123407757334) (lf 1810525) (lf 3490073)) (node (lf 17044108140563) (lf 1564735) (lf 108203214782563847118569510) (lf 3514795)) (node (lf 53330676293657) (lf 127007083520195) (lf 1067481769849749676) (lf 14227767303)) (node (lf 128105521160359) (lf 5839151123) (lf 2072763) (lf 119858847760436))) (node (node (node (lf 7379454313395251101828) (lf 15704342624) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 66524279136281) (lf 53332690034775) (lf 3424565)) (node (lf 118209782210711) (lf 140200686117023) (lf 62129454243881) (lf 3441003)) (node (lf 55528088969251) (lf 99135754527527676485861384) (lf 62129856946257) (lf 14227767313)) (node (lf 15906349229) (lf 103366625961301253300994070) (lf 17114718399) (lf 125356540198966))) (node (node (node (lf 401425) (lf 15704391786) (lf 401425) (lf 401425)) (lf 136902151184565) (lf 6510338141) (lf 3260741)) (node (lf 119309428007061) (lf 4765294659) (lf 136904835670185) (lf 3408249)) (node (lf 8412526040113757855876) (lf 1679437) (lf 8121131109) (lf 116558433779736)) (node (lf 62125695688745) (lf 66526426882133) (lf 8389402689) (lf 109964048269376))) (node (node (lf 29139004497941) (lf 33539064504365) (lf 107598678076773038304280644) (lf 3473749)) (node (lf 14832607389) (lf 125908377215173) (lf 68726792478821) (lf 15435874309)) (node (lf 127005338427555) (lf 14027448519) (lf 8523800631) (lf 117659019165736)) (node (lf 1482805) (lf 136903762043081) (lf 3178765) (lf 136352864600136))))) (node (node (node (node (node (lf 1597573) (lf 14227865684) (lf 1597573) (lf 1597573)) (lf 93091568007182266614972436) (lf 136903762026649) (lf 3162383)) (node (lf 117108257235091) (lf 68723839311925) (lf 128108474179749) (lf 3424599)) (node (lf 4228112407) (lf 1630279) (lf 68727060930661) (lf 16644087928)) (node (lf 8486322024707295297670) (lf 16040845519) (lf 113643491687329514818043960) (lf 128654135607336))) (node (node (node (lf 188423) (lf 139652339056726) (lf 188423) (lf 188423)) (lf 104465954168982) (lf 51133398294605) (lf 3162407)) (node (lf 47832447000599) (lf 34638576148527) (lf 130857454854342) (lf 3457381)) (node (lf 864779649745649808) (lf 127008023044291) (lf 69826438324327) (lf 15301640199)) (node (lf 8560118009301034107016) (lf 102762974726248130400632900) (lf 1925307) (lf 12080513076))) (node (node (node (lf 918828892453732484) (lf 126459138850916) (lf 918828892453732484) (lf 918828892453732484)) (lf 106115288719541) (lf 53332690001951) (lf 3408183)) (node (lf 13745439023113) (lf 1581121) (lf 57731139051561) (lf 3441009)) (node (lf 55528894341157) (lf 8560226109437932765320) (lf 958563) (lf 1187952)) (node (lf 7449468967) (lf 122610110881991) (lf 8523849825) (lf 138550679928886))) (node (node (node (lf 1712273) (lf 16912449648) (lf 1712273) (lf 1712273)) (lf 136902151184553) (lf 6913040483) (lf 3408201)) (node (lf 50031738724379) (lf 46734143692867) (lf 61030211084331) (lf 3391869)) (node (lf 56628540153895) (lf 14027432133) (lf 8389566517) (lf 126454038577176)) (node (lf 106114751783081) (lf 48934106505241) (lf 3187075) (lf 12885819456)))) (node (node (node (node (lf 1335443) (lf 14227996756) (lf 1335443) (lf 1335443)) (lf 101167217803412) (lf 1794139) (lf 3326223)) (node (lf 117108525703317) (lf 106115557138605) (lf 127558718357668) (lf 3359067)) (node (lf 12819095703) (lf 56630151028807) (lf 139104127639781) (lf 17046741118)) (node (lf 89464347790445215167578120) (lf 114912858317001) (lf 16711876792) (lf 139649252048936))) (node (node (node (lf 1237127) (lf 128657491050586) (lf 1237127) (lf 1237127)) (lf 1515577) (lf 68725987057749) (lf 3424553)) (node (lf 87421443301523) (lf 69823216705567) (lf 1908841) (lf 3408231)) (node (lf 2886000675) (lf 8486466157489704943750) (lf 69826438324271) (lf 1106032)) (node (lf 3020251173) (lf 121510330671253) (lf 8389500989) (lf 102266795671606))) (node (node (node (lf 1433735) (lf 138553766936676) (lf 1433735) (lf 1433735)) (lf 106115288719529) (lf 69825364451359) (lf 3522871)) (node (lf 84628054252200188107194376) (lf 7121298999747529801888) (lf 128108608659657) (lf 3391859)) (node (lf 125906229436579) (lf 1663051) (lf 974931) (lf 17046683665)) (node (lf 16040468655) (lf 122060287959238) (lf 8523751521) (lf 117660227125306))) (node (node (node (lf 1812127763) (lf 139654889193596) (lf 1812127763) (lf 1812127763)) (lf 1531963) (lf 7181492323) (lf 3539273)) (node (lf 1286173) (lf 55531042054213) (lf 13355938164705535475754) (lf 3408255)) (node (lf 88859811120685952352403462) (lf 15906611405) (lf 112434676557187076642734132) (lf 138548666662936)) (node (lf 3691421747) (lf 66526426865737) (lf 3326211) (lf 117661166649416)))) (node (node (node (node (lf 172037) (lf 119861129461846) (lf 172037) (lf 172037)) (lf 93696104730989123407855654) (lf 12765570287955625000986) (lf 3375385)) (node (lf 7822122132367603810436) (lf 139101174472861) (lf 108203214782563847118798886) (lf 3318163)) (node (lf 35736342749209) (lf 98531217821735768159698950) (lf 139104127590573) (lf 12214255623)) (node (lf 97318121824421) (lf 5704933443) (lf 2089213) (lf 109963242962996))) (node (node (node (lf 110512261243017) (lf 139652607492186) (lf 110512261243017) (lf 110512261243017)) (lf 35737953558569) (lf 995415378645057692) (lf 3178801)) (node (lf 118208171548823) (lf 106115691372703) (lf 57731273498665) (lf 3539303)) (node (lf 93469629776035) (lf 99135164195684672269221896) (lf 1076488969238724782) (lf 16912539772)) (node (lf 15906250925) (lf 120960574849172) (lf 8523800687) (lf 117659958689846))) (node (node (node (lf 1695919) (lf 136354877866086) (lf 1695919) (lf 1695919)) (lf 136901614297241) (lf 1004422578034032798) (lf 3350935)) (node (lf 101715631349909) (lf 869299194036617376) (lf 128108608430249) (lf 3539315)) (node (lf 6641602578041397330052) (lf 12175328513094859710530) (lf 679987) (lf 100065759117336)) (node (lf 16040452263) (lf 1777753) (lf 8389599329) (lf 136351925076026))) (node (node (lf 29138736029715) (lf 11584825526706189451290) (lf 106993846205060452603936802) (lf 3375445)) (node (lf 14832378013) (lf 112713432342723) (lf 62129722712165) (lf 14227767301)) (node (lf 100617059377319) (lf 6375989319) (lf 8121147447) (lf 105564391079976)) (node (lf 3691405347) (lf 66526426767385) (lf 3514795) (lf 126457259802696)))) (node (node (node (node (lf 1220741) (lf 128657222615126) (lf 1220741) (lf 1220741)) (lf 105015777091735) (lf 53332555817045) (lf 3522841)) (node (lf 30238247673875) (lf 35738356244535) (lf 131407277777095) (lf 3342691)) (node (lf 87045020344130017658339344) (lf 118211393167559) (lf 1957999) (lf 14362001415)) (node (lf 128104984289445) (lf 6107586627) (lf 2089195) (lf 12080382004))) (node (node (node (lf 9887797121271134814212) (lf 917600) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 35737953542185) (lf 53332690034767) (lf 3473717)) (node (lf 6715326495144419672198) (lf 105015911309471) (lf 57731273269289) (lf 3457387)) (node (lf 55528894275619) (lf 128106595147973) (lf 7584210993) (lf 786449)) (node (lf 1433647) (lf 103367511432038939215151126) (lf 17114587327) (lf 126456051843126))) (node (node (node (lf 663569) (lf 136355146301546) (lf 663569) (lf 663569)) (lf 101716973658265) (lf 6510321745) (lf 3342661)) (node (lf 6789122479188201341064) (lf 5033730115) (lf 1049465172316979368) (lf 3449251)) (node (lf 1368103) (lf 5167996997) (lf 8121131093) (lf 117657945423896)) (node (lf 35737416605737) (lf 48934106603545) (lf 8121098337) (lf 116561118134336))) (node (node (lf 46731190542357) (lf 33539064504349) (lf 107598678076773038304280612) (lf 3490133)) (node (lf 1302559) (lf 125908377247941) (lf 59930565189709) (lf 15704342533)) (node (lf 127005875298467) (lf 14966989007) (lf 7986798679) (lf 119858042454056)) (node (lf 33538661834789) (lf 119311441666201) (lf 3195149) (lf 138551887888456))))))
set_option maxRecDepth 524288 in
private def p1874031 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x61a0c2c03103090c1601183048607008c181415b8042056a0acc02102b1055e010815693cb136c2c849e3806e038a4f0c38f0689277e19484ac8d9720542e388068d7f1b2c35f49dd806e0392456c15f115918f636f863c8d771ba435d46078c0e012a4bfc31112fd0bd619d833d05ba0bd24edc1c9038e085a301c03f0d2e180a4ecc4231009275e0f78583014e08d410d896b078527562ec881293a7119c40445e98bd200024e8c8150b9e201a4e7c0750409037e01b80de82d316040b48473092d273640385df101d272e26d858c9393201c2e7880e8b2713741fe8592938f0f94403451b8732201228cc519008a146a4e2c17b0449270e4e1857d0b06209a4e1c7b70af61f224e0c85b0af620724dfc17f045926f602180410a3926ee05383e7078126e621a8433008d26de1ec895e936b083c10580f9012d226e44d8023091d25162338944936708dc4d8c1f5053e085a4a1c39507d2250a367c6cf0ab126be4628338920f00c4483496187d20e544b049ad83e207bc3d749ab8ada15ac40449a987f20eca44fc2ef113e11f444586d2934b05144d28978934f043c1ea496788ce11a442946e38b061b8c4b389628c0f1b8430349a59182080a4d1c83308061fc24d0c55912ce0eea4cfc1f1040526761d386a70905265e2bf8996866b12c41778335118a0e9a4cdc1ef111125a6258847c8cf71b7c33d46a58dbe1a92336c9690cd919a636f86688c9f1964327499984ca0b3a4cbc3bb092a265635986888d931b2c364499387160cd2464c15309a2123a33fc67f119208124c8c4f71319263e053823912c60a944b58218931b11a423f460b8c16012a4c5c25105ad26260b3821a930f024407249858bf206524c1c25701c52606290897f88de12524bec1ef040525ee03a897a924f02e4493497b85ca0ed24bcc56b028a22824bbc401123925d6040820692e7059c24b45f382ce156424b85f30d9d25c637886498dbe19224b7c6f10d631b7c358496d855616e24b5c68b12d31a7432649678d0a1ba4367495d8afe0e4c18882ef0776220c1d3491f923e25724b1c58312c5078e0f1819288b7115c2d0845a92cb15b44a74963814e0efa4b0c2ef074d257e1c983a692bb0e4c1d4495b82fe12aa4acc24d0415255e293849692ab0bb423e495388d213fc178847c8c8b191437686168ea301d410746e383ea15622f4c6e30bd117fe2ff804a8e9b029c10d47478e8e1d042ec87510b2e1d324a8c07d040917f62fe803e929f0e4c4a6c0810751252e177847c8bcf233c23e45e58bce17924a4c3110775251e0408204928b0bbc4a1c47d0d4e0e9a4a0c1a9035a105c20a80e701da0d541a8887e927f04d4110820e927b093c112493b8fe624e61fe8818926324c449b8779098a1fd249bc4cb09861e0a498c93110951d463a385cf0ea124d61218035019d24ce41383f9102924c63fd84c70f1124be2ec85cf10d624b62cb886c92570a4c10649298642129a493c3fb07a505c60b881a28cd71b2c335492584c61632491c15f04511a1e36f86869127224c0c8492187ae163a48fc88307751a0e3768682923b098c2c7491b8802163a48cc1e30329183e188849485130a2410545f1809617c43074917850209d2356c6ad0dda199248ac22f0b1d244e170832c8c6b09342c845f98bf218d2317c6df0c5d244646788a291b30ae446c490f88ce1252242c467093512062408547090924361598226921705ec25449098646129a483c1d500b12416126858e920709742c7463b8dd218ea480c25d11a123fe33386a38dd21a8a47ec87d0c55187634e861c91f7137446148f98526091c16948f78d66125a318c24d044d17d62fa863091eb156431c86ed0d9923ce28b804691e3135446346e78dd21b9a477c4cd094d23b61fc859091d705ec11448ab8036005c45548e987f2162a473c4af0b192396266859091c709742c648e187fa162a46fc4d511b5237643e863891b709842c645f38be61aba46cc247044d235e14982590415235612a858c8c8717e432148d3875617de2fb867e91a30fe42c748cf87561a9e35386cb0cf9233610388cb8cfe232634e8640918f099c2c648c58cce19e63748678918709842c848c1911618fa314c6db0c511946128858c8bf717ec32848bf84a2163a45ec8b70c6522ee1fc88b9899a162a45bc5f70cd922d6201858a916716e434386df0de1198e36d86629163100c457c4d90b1522b618384aa91570e541d548a9849a08a2453c1f10502080a452c6ed0d59228e2b482ef09052286233847e913f0e542ac489d87f20f4244dc48f091a0db41804897870a225a44cc46909ee13ba35cc6ed0d71225e0ec8058912b148441d48938d5a1bb431540a9815602a444648918ec602043cf488f8c961ace36586b2911b05a40b5887390e60002445c5f50d4d22260538218910f059c10b488391061a0a442c5f30cf20ea2441c5fb0ced1826257858a8bff18242f5c03f0bd617fa440c521092d01ee2f3807b0bcb1794000487f800200fc2f286e10bf921f6376864490f7144c288804690f30c8c1e7487785de1fca43ac57f092921ce02585e90dc61822438c6090095215e05c83d2896705ec25543eb87d6213442b84b110c90fae1f588470972212a1f5c4b3098221521eec87107ba200c1f1880687bb0fac1ee881890e3204441183d91081) (ReplayFast.packedGroup 6 0x19253ac2a5042d11860a28461040d29ce0d181a703960572523c2ef0ada228c1038553148d29ae135858e90eb0c4423788748e1f160c44446fb8e1e1bec0038005000629aa538c4dd0b2129be34886fb000e001400185d9002929b61ec839312c6220c4a64a6b8b9e00524c6c46f132d25262bf894890eb148443a4147828e2632534c0910419299e2bf83c114cb265424d4a638d5a0cea530c2990536011a2acc64f0ab129160a9848c932315ac2348a451321080e2aa8202913f15a444f4a5f948a11f23a0c7410016002432b4a5d849a0892465c56d050210a410288cb0751071610c81c50435296e1cd830907812206237888094b3002c006802e94af04e40f24a5587a60e0c1804a53872a105a260c4c10f05294630f868c949f06d40324a4d8bee184a525c33f05c20c0a524c4c5132305144c84a4791960eaa522c88b0c09290e01280290e4e05140c848f38a2a23ca520c02b004e0f0251fc46f0d1d020e01f867480f707c45088083040e01ec2fe447784f20b4a000c00108ed0bce1fa82f2947b0bf4245416388e6058c24b4a3b872a0e9a0e1c1c303251b0620486c0928f090c4a3466187260eea18ac66106291b3e20486ce930702e4200898290f30ff443c4a398486254450885ea946f0e0c22c42f3806a0cec179833c931f00ac012898f0e3528d6267890894670c1c19d495183e209fc4a842af855e0ab443849ef87120c3419d49d983ea27ba083c42f13b104060838101019928c617e83b0933f267c5088a2f827621fa516c6b30c0928ae23487a494531e9429187a6943701fc067464185de0ce231fc445141d02b641f8523107901be03780ac88c3190430e85f70c7e19ac445808107da00d41778a1b126a118419e4a2791de0c9c44d48af881222ba512c393104d288e3f5829f0f91288630686a108fd287e20089e6943b05fc1948a0c94370bbc26383a70aa6228a50cc2ef0901285e1fe8978942b212c291884894271f9429187e6923709a448d4a1184fa05044cf4475881225e21cbc39708ea1842507c393077d020e0f8827f01060812506c00d001200c2279c4ef06c213ca505c035067928264608206919b0204466894d87da2532278c3a10bd909c6278827108310bce16e82f2940f0474066497b8d4618ec241897b040d28161fd83d181720f42501c16502c621ca500c48f091606ec0ab49ff8172089a392c1670e4927f63ee82510f65005e00b8019040d27ee32a8693128209ca4fcc2e50272123a4fbc013026a226a4fac9f5100e0f6c3f949f587b20f843f649f38622265a4f8c4cd09b21fda4f7c2ab043127b61c2809493d7258c3e149e9880e279e12b858e937703b443f49a5880e254a4cec11505ad263e1c5833a92f3134c2c5482b9072206c21e882a8037006c4aec0010cbd255e0f8868e92a709a42c7494584ae1632216c15f03250bc621682f1074d24be3ce843d0f351b3613d86cc914f229c497882908922062497c441088a205a453c845104e10f441b489583ea085a446c37f07060d2a39dc093052208320e9c1d303ae04da0bec17d09591cde019802f07a51cce2ec876a8e5f0f9c4b1472588de15e44ab470b907a108c41742a185420aac3d8470788d211f2370c6e110ba13f44254703871600d419d46ed82220302374c96b0435132644a883c80c31314264884c803b018400e4237846e1dd411c8752846f091411b87568dc313e428388488dbf20e4211882a81f70ed407d83b08db702ec11346d3801e1b4a36cc033006212b236bc14503c91b5625887848da7022c368c20f041a06e40ac46cf89a61642366c1f1047e051410146c189b2164234fc569125d1a7625b88a68d2f15a4446438d87b60e3200ac70300291a46385869c8caf1bec34b40598e0e1a42016c70f0cad007600e802c8073007401c403b803a00ea006c00d00b1002e00580588013002402c40158e5e005234ec73700291a5e39280148d231ccc00a46578e760052027c04f002901360268014806700cc00a403180620052028c051002900be0178014807f195c01f40018cae0002025c69700951976360865c8bdb1b6c2f646258db61892313c6e10c4d185637086148c231b7c308468f8dd21b3a099c6e902651a2e37486908ca71ba4329460d8dda1832038c6ed00e11966376868e8c3f196430f46238d3a1a2a2b7c6d90add156636b85588c271b542ac46118da21562306c6cd0ab11816369855888ef1a7c23b41338c4604ca038c61100e11806309807080971834025403f8c0a00fa2f7c601007d00062f780008bdb17b400043358ad20cd2497c469113d244e2c1898e914f15ac4d248978ad22672446c4b5128902a601380a8872300a4446438d8ad22572197c58313750cb626d88c6865712dc4bc43178ad2254a0f2c567114d047e02e81e480b7016c08f414980320522056c027015905b6014816c82df00a40b7431580560c52179c02b062d006e00d82f280bf017c1c6428984ba0a22180c033122507ae2ef892e824b00cc197409580660caa01ec033065900b6016803c80cf019c1c8401f803e025204bc01f012d026600f809880cb01940f54039805a00e201dc02d0075018e031812483db00cc44b40bf805e02fa060c02f0181060e0188182818700bc061402380460c020aec06503d90086010815c824f018c09341878062)) (q (ReplayFast.packedGroup 6 0xb062b98571045b0fcc11682c1058616f445089df04462a1a116c5c1161a08b425281b287e7115422985bf0b761b640c0822d07e60f340be45738ae620ec2ef8854963b107c4a64b13876a03ec00f4a87950e0fcc16085bd162612b258dc32700652c3605e8b0c87e72a1c11681d3161a2c6c01743ef87e60fbc3ad4a8785862a1a58bc329056e0ad458b46638cc617ba58dc3270959286e12788ea805b0024006802c8237046c50d4b19856e241c12382b5143a08a258bc00b1625175e43785d71089189631285ee894b115405e84a507a92c5612489c496270c9c19480090065277e0bf800b0a66277a506c24911d522861ea83290db106ce0c08a0d07a9017e19c805f067905760d281a3036605720acc8a1012e01040ac4b1183660192587c18105820892586c5330a6a28722b8c571108a177c4344b0b83960192148c08d04190a3e148828f008d2c26492891d0812137a583c3f9079d2c1626e840304aa1642581c17b155d2c064bd88c10dad2bfe269858c93db12a44f684aa95fb20842ef88188bff0d442ff4afb8ac6159c3d04a959082107c41947478e8e2a52001c747000523ce3a388f2941b1d1c506400b8e8e002a004c747001100363a3800c936b1d1c4da40398e8e00e201dc747007507b63a381ec808f1d1c023487b8e8e21ea57cc399087a25221fdc3fb07692bde07a8a6889fb11a427e425384a627fa57ac56700ee081207cc74702a62914247836d01f12bce3dd816710750ffe1e783d507fe02fa568c747045212ac56884a895e32bc42ea85d7107d2bc642085d910c92bbe03980be95db0c3c1c4833a8307075c0c14aeb90de173c4214a3187c22522245c74705fa28c4245848f01f60dbc0dd804695d3059c25f849a83a702ec116414d829a074a573c01101812b962ef87a6935f00d44d74ae38bb21e9a0bac17503452b8634786ef0b711e4e3c981f50f212986118823f0ee9264e26182ef07d2264a50ec747001228724b4c46712d10dee3d38a610f45041e0838807085220a21b1c37b06c6019a56fca2d13012a06040824115012b7615c8adb8bc61fa2348c74700160034004869095b30494182c34906960d9c1824ad78bc6219a56ac5d9101d2b4e2ec884a95a3043c0f64acf828a2332566c037034d2b2e01b81a49373075c3a389b8949320ec2ec88548be712f42f9446184861182513c4cd144d266e11a899a8caf12c432b41478a02051a4bdc56b149121fe2b5897a8be716042f946fb898e1bea230c4c708c1006600c887e919b15b44664a038052280a465c1f1119519fe2b6867e94db15b45364a27946a289a1b9c46906e525d62b6897494eb15f453a499b8b06266a32bc5630cad051e2b58146929b15b44a649ef87c227ba4a3c56d128d2b2625d8874929711a44a54a2f8aca28ba541c57b15051b362b586cc80df040c0374ac78bb21eea494c9290db31d1c004800d00161b62483c747120d26e600589b8958b187c3404ac384ae1b02560c2470572089255fc2ab112925f6007814f11410a1e2b38287046225f255ec00f003d2aee4508aa1001e06f255cc0050d6d2ade12f84050122277255ac00f026a2282559c24d0b192ac60f7821a955f0ae449e4aad843623f40c84aab8022007a554c40312f12a9e23384968c7f0f6431f44318aca10c417583a6954b13342c64aa38996246601a8245123112ce26884b29543083c03988a0833b08b40ce822689fb13f423f4a9f872627ca4a5c5690986252a34ec2330d392a7625d8a8c91131a3c323888895371a144b14a9981ca038c03980c2952f02441d9437389ee13b20dec22906e6089a07cc20f041603e40de4a95841e082c246848f01f20db40dec1bd008d2a4e26a88c292cb0f7c4b24a8f83b20b1402a8538951b0f9c4f9494b89ee252a4aac3f9076113c61cf84f089f7151c27d835109d912261db8489042114362b1850d12a9080e2a3820294c314843d24a598f4e1e542f1879e8007000c5304a1d80062962479c00311e528360018a1c9373000c506404f8006013a026c003009900be001802e80a3000c0284031800600c239bc0030e6d00ce00180328db3000c36c49b5800626e2450c0031369011e001804690f7000c43d46578a0e228202cc0150cae097402c8597151d195e546829300060054027820b036601940cf86570b1a07aa546c003006200bc546822900062a54026804f15252a3654680149527165c54942cb85260b2c079820c952b005414982d1151b09745464a938b3a0b12548c0f700c52a3e2e4802c951b01642e485d5005a2a2e2cb869086ef0f041bb83be90ff050c09e887e8193029c06448cf810215ac26382ef119e1bea544c399087a0eea0efc1df02860632543c0bd04592a160e582d695070e6454146fb828a1bec2aa88a29247026c4914a8388920efa540c11d019129fe1cc843d077d18fe2bd863e932b26541e0437383aa061202fc37300bd29f6173887e94f70f7c4b14a2f872a10a41d44141828228ba53cc109018529be26a8590929f11bc309467f81020f7c33f894e88c302042b68460948f032c322821a8df705142638a468563060c25640078afa0ac405182188007000c37d40058c9e086a001c5970006001c0028a6e91970e5446540ab81560efa4c8c4c51321232e04088ca94ef223c44a45f38a4211bc2f941cf839e) (q (ReplayFast.packedGroup 6 0x302e3a38153034e068c0f381869813238c5b34747829e1d1a603c2690b290a7e0fa8239053d233e12188ce980b210c5e18844837306e40234c0384d616425f6c7e30bc620e246ec7890faa215442587a70fce23745e8427b8f121f543d387e704f608fc0f88bec980302ec0de4bff8812279a5fec8bf16e5293652683a697f715ac2b4879897f3173c41d4b85970a21623abc23304861d5a5fbca2d0c1d2fd622383c291bb23743664bf38dce16c25f8c5d910312fbe433852510dd2fb6410880f0cfe1daa5f5c90316cd2fa65be852110c52f9e02982b7030a2972531ca6309292f9640486d097c70bbc4004be195aa201a5efc1390ea12f762da8aea8da7024413184070da52ee619780a704762ee43464bdb8c46184a488c2ef041a082c03a813912212f6609a803097af004405f4bd5814e08ec10d4bd383e215b42bb4bd18fce1f0c4d98788979f207c3878768979b20742908820853f0a7c387427b8fce09ec3d3453780aa014c29b4bcb88de2eea5b4c25916d11a4615d82bd0d212f260f482ce8d3b07d4140869c978f1fa442187c7104a1dbc08e80c896df2dbc5a3428b84f20a2c10281f10fb52dbe2e58b6e978b07541684bc38b8a20fa2b8c4a5177a15c45944bc181e603d41064bbf904217144124bbd880a2a5a5ddc1f10c192ee6327821c8e8300343a041a184b205440d047cf8f9e07c43cd4bb78fa207c43cf4bb5805600a424d43f7828a13f21f7c3ef0eba0fdc3f64bb39632089a5d8c0771405070e14081f104e505960b281c288a311442dc4baf8486032a5d6c1670e4a07bc4478a74975721844c088668523096c1484ba987620edc048840c974f181c31b811e8a4f149c4cb4ba58f0220f439287ba9747097436842a18542288a5d0c80707161fb25cfc77b02ce1ed25cecb33093a0c443fc4b9b88ce183a5ccc83d0bc61f925a1c8670ac6212a4d5c9ab0f3215a43d045cb8b92172a3e5cb430f9620425c9cb930f552e5e12e820a972b0e1c29c4ad395a620e25c9c7ff10261e34427884308c21dba5c8c7b50e9a1d725c7c39312912d6e3d3883f1042203c5aa87c314da1daa5a5cb5b16952e3642885cf10712e2e1c1838709592e260f787c312f61dd25c3c8690f1e1f242f9c1ef0be52e1642a85c510b52dfe5bf878c970707bc4c84b8190ce148c4374b5596aa203a06ec21101ba082a5abc7b50aca1f1a5a5cb571029225e1c983d9112d27d64fa87ef1696200a5aac867085e20fa4d9c167136500f61c1803c9447288c3ed4a25944a2052124c2490415267e238899e967320f4440883a9313202c3da89890ef5189659c8b5510d50526312814894f31f9c14f87c2901301cc01747cb8aba20223d7c15104151ea6426856b0f510a963e582a50f5d09de14082768e6f0f4c0398736935b209442c89490ffd1e4e4d687928da703943698a7901c12dfe0a287aa96fb2df4292852310a52df642a852710b92dee12e820c96f31f0427c87c296e72dcc5bbcb75107e17443f04b758b9e174c3f34b73908a21a45b8c5e30fd517362e68b6f90ca173c42045cd8b9a17243f3424b8422082c1258096858b01541624b6d90c21ffc41288591592219a3efc80f100e178c3ef4b6b83ea17ca5b4c28f04190b1602b82c496cf277c56f4b6595ae1fa25b1c4ad12cd2c9e593884d0ac621aa5b0c8610f8e2164392878c96bf2d7c409856d0f552d7e2b385650f312cf61608b3d10d92d6e5ad8814945328a43d64b5d907e20ec41e87bb16921e025adc80107b6209a5acc4f9103d2d5e431880110d2209c42d8311072611bc290899696ab157c2ad881296a72a841144b4f8a4e16e257dcafb169d23fe47f8a0a92e3266c4b885b896a3091c3684b4f909e15ac3d5409585c202524efc9df169b1f9c2ee883e856313541584b4b87d220625a4c1671101172e2e5883e968f21a442285df10d92d162d08aea968715a42af884c96832cdc3e4858110b52cfe1e38094843f087c2c74b3b8dc22cec42744fd8ac613f259ec2c10afa1f1259dc86109ee219a4b7c96f0e492ce62ad856510212cde2bc857d0f7d2cd626e86d8938f271c42785691025245e2e787a681c707c448b409981c2038c0798098966711bc24b4b31901e0e4c4104b2f95e61e02596c5a10b362bae5908aea96570a3c57ec2470415175e2d0859b0b87170c2eb49c195fa27044134b278ab6157442745c38b862c9c43545c38b86172c4214b2984b629a22ebc5d710d92c9e2e38840963f2c7c4334b2590d22084222883e931b2084434885510ba2c8c293898c8e671ccc3b14b2390aa0c443fd49c18af22702575caeb10cd259e4b3884908de211a590cb0d10d22c7e2e3883e961b17142ec884495fb15fc4e0425f8416084412f809695bf219c543c7e90bc6210a4efc5db0bb21f824e3c5630aca20221efc9df07be271c3ae43df87b20f7c3b149df9032200c1f6875e937726ec2c18581103926ee3db857f0f7d1b66578886710d6177c421436186c2267a2f3c145047e0642153c2a7055221c22dfc6bb0d5d16ee0b2852b092d00b6005802c8aef11bc56f45758ad2179a2b9c95f074e0e5440b4291808e0a3c1484175829605d22b8c36b051d133e17288c88427054410942c18aee0b043e185df0f75129604883fa8917134425443f381ce26ea160c57505822bf2161c4cf0915) (ReplayFast.packedGroup 6 0xbe64e80b10ae202cc05c80b702f2097c092802f06360ffc64e80af016a13742eb80b10ae205e412f80b3024a00bc18d8597016e02e401b845900ae0dfc0c3834503420bdc023417984ca023409189dc816302d464e8265006e05e405881cb04260234068825f05260494125880902a2067c02382cf05ee2c6418c89e084bf2cd405a421382f202d426e82470db1072e64e8091076a2da41b58bbc82f302d426e8c9d04ca00dc0bc8a9901a22f8a0bcc0b509ba0994090810f0db205de14982d282e705c464b83a882e30e541c98816824b052c149825e816b02bc64e8265006e049402a80b7016a04846058ab702e2004c56c4171993a0994092812113ba02bc05a8037021e072c10482d2824b02bc64e8265006e05c44ee821311f6049450e831f111a0c641c28173001e02c44958187034a0b342e085c2824b327410980af04ca00dc0f38acd034a052c0bb812501660c6c1e68c6282e302bc64e8265006e0244042808d01a205c4404817906920c6418d8a1d0186079c62e41718026052c3a38171001605cc18f830482f3202417b828f008e07a464a40af993a099401b84d702f202bc50e832104260d2c04283811216242406140af89ae099401b8175193a02bc0878121009a277418e808d06960d241b3828f1792011a0bcc17903ce06921c7c38f068d327e418883f14fe208264ec2650812034c5f14c9b88121b6264cc2651255325e083841f106932565fa81a5059e088c0c34bf580ae014c0f381a5120e0b3a109c265006e27741a5834902460d9c1478213008d04960c3805700a604925dfcbbf104d05ce01780c3029605cc0d14be392561b6222bc5a108ae1702092c1250022030a57bc25d0e7503960498263080e2bdc0724b47872a20da2e5c5cb168d291640a8be310a126ce2688a4490ef2fd4410478b87ae25e44fa44c1936620ea18bcacd026a061a178c2f10d4e0c5a245c17b0915018603084c10f15111e4038877107102ae22380aa98a711a44d04b0f83ea2c3a5fac5830f852d2623486e2961f160c4d049e3849a2c3a4bfc83d10721e7c4bd878090eb200c40787ed10ea202a25acc53100d035e16a80d705a111c613289e28193047411c80c8873b219c3d382810fa90e6e4308469109d0c4e18e82e2827f11c418940a9896a07d42378311050216c437586a50d0e1ac4308897f09360e6c1ce852901522fd409f45bf88de148427c85bf159104fe25a84fd169204fc295852910e526c63dd89b10fc12666090899899272d344334127880e319a079c12701e603dc1d94087810e0ed2648c40714d5323e20184dd0b1532360ab83110aa60cba381c3e5097a1c0a55cc5d90f01055e188857f02ce08ec0538ab915d1008e44d8a0102ae011401149c582f6095456889c482b305643684c8b8faa22543e14c8984c61b3a643cbc1024d3106620858c990b0e0c1c384a6990721a442884c310013206425876b0f12233c3fd4c7398e6203a5c8cb911005300e40a8c03104d31fe3fd85230ff131f650a885098f7204c42183d9104931e613486ce806726e448381ed095100c6018803309552e0e42788670f8e1e345c187aa98ef1fcc2e787fa98eb205440087ad0f1e1dc44678850981f303c41f4c738a462032056c0ad108926e625589b9094d31c6254838509552b2e26e826b159531be0098a0098db1aec3424c6b841a011c07982d88b7f16fc2764c6990c62e1c3d64c6784d62792632c4dd18a9318e019802f07a9318611a897498bf16745754c498172095c62489fe98bb05dc0d249b38fa21f843dd89b30f011f663ec87e90f1a26cc3e34ba590761e0425f8ba49727204c3b78b930f56213c3c687ff18b7155c4674c59817a287262bcc570fda0fb43ad4c5787d20fd43ae4c5584d6304a61dc4db04c230ea629c839107e1fcc4a5883c98a322a448386308fef303442a878509961fda627c2551395313612a8592989702045234c49920e08a2623c2d101eb03d40314acf8f1e2b3c3b84c458b9e1f0a621c58b188309a42054c3f84d21b0248fc393123d294626d826101f11c0e1888702941f0f645408a51141d30f6323821a9877054c3a381cb834e068c0e581869873029c3744c1f983e1f5261bc4090b1d30d61308c3389ba163214fc96312d60a7a618c26714e130be29285b8985b25ac4cd4c2b90c22174614c5d91079309e40c8c258b9e2082611c7d50fa2173c3ed4c218b9e205260fc7d10bb21f6260ec819104a306e2ec882093ab201c4ea880e980725943b84c018ee2258c3e44bf784d6272a46ac52110190da626e88d480cf0da4033431387360c4c4d04bb9801e30025a4c4b516912bd625e8af4975b13742048c0280f715b403d4ba78afe2fda5cec5831771017602e8ba6973715fc5ce423f847e2eb24bfc57f12fd2d262bf8b9a92e716044b942f18ad20bc257ac5811691233e1f888ce8b7711bc2dd460f8afe183a574c58115d12a061f68a8083e707cc57a4b8f87b62e3a0d0c1e903412fa62498be884ef07c413b49b38b0226ca60cc39516392be61f08af893b315f44ec45878582161a150c26f0541091e123892a967f0e0c59f4acd84ca2b324f5c3df166220843b58b2513d5305e1b2851c982b034c0de4c1388021642608c65116e5303e42587a70ed61fec2308788981b303425f84bb0f1130363fd84bd0ef1)))) (q (q (ReplayFast.packedGroup 6 0x2262b2839507e228bc1d3843100fe01e453e4085857a0aec004407387a60c5c1e740518ee2148c3b4404f990a26e2017c073005e1444289829080672c6c2568051120d00be12c80730526165c017817b141a2c54123824901a202dc568402f809e23c401984d10f962cf412c8073005e0a4c495820b00ea02140dd814b009a147460b836d0b360b8c1838b1b13ea229c2e581251046247c408403391ae0a4c12c859d006501ce149804f04b213d404b892b04160224039887b1436165c2ce8149006703e401982d103ce065c11ec4a918e214e2019c10b058a00ca07cc2d905a6065c54784a8812f0a4c12c820d009e025c2cc80f909a226f207cc29304b2166410680f9137a025a0a4c59b11e22cf40a987cb02720a4c12c8189095e135c0cf82d1053a052411e88510b92212a11ec3ef047a1b74351848108fe291423485c910b908f620685870ee208f43e441498f9607f43a48705109a1db43e2885f106620443eb87fd07e211a40fa814880a3044c4d3404f84b2011c1b6836506de101402882930416052c026831305c60ec458d804f11c62ea2027c259052629a4027440d8b9215743e1876b047a161a202c08b076d0146023836d119223c428c859f0b85013e26a840c809b0134027404784b21cec1478046809f0144027800887ff02041f88145046607bc4ba88c10df50e3e1348c12870b06944138c0311063002157c2af08a221c213cc839098a1e02139c84f098a1e320f6c09b187905261ca869f12220bbc302861109fe140413c8a4d11161954139842b114604ac0a44031891600c40bd84b303da043c114438188aa114c004437f8afe2a2212dc02700522ac438b417784b605da1b3c399174d0d8e22485268697132c2fa866b03c622b419c43478ff61dac5d68788868b2354407434392062dca1a0c25d16e506361cc8416805b1fd427b87f8802b107c1ca88cc801b18b4357818d0a7e2a9a005c14510fd00263a0800b001a002400a85cf0bb22a2c016432184a20ae4115431f82ce08cc0f780a7191a0c764b58ab086370ed41b589a88633075451d8834862f0f3408889b8860b237c18285cf10a10c164bb8317060a173c3b84317942e173c400430587da107c2b48395126e0bbc1c583a70cfa19ac50585cf0f1d0c0617784c707da0e2c47f894a8307098c4c189ff0216321a0a6c8ef030612aa018c4b3064e05ec2688c710916074c01889bf029a316217bc25513c90bc61a9852909d90b362d08830854b111421e87c90b421ee2150c9a9076a0bfc21c429f8b9e1f220adc15b0e050a361b58438833323bc1938a35099a289c09a8199004509960d5827284bf20644128423102d092e368807302b1084e378864913b107ae403844702420e9a0d2ca250b4205c60d28171100507a651182a1054907563ff82ef109d072e1778574834b05c428d41a3958a033a008c3d3079e044400841a180aa2bba023c7af008d061e1fc818682f30fe464788e90b1e324426d84d504c2095401e8179030f295444e417987f2004402ac05502220c04583401195de02fc1d9801108660c0a01ec3b5162601cc008889d007a0f4a0bac0a70b060f9453f4087880e021a0aec7c910b62d040b38ab082b719943418af882a30a7c3e4413d86160c3c43940c783de1a84355887d0bf2190c5588191018e081a092ca951021048e08388351086107c409412198ae1fcc1f8876281af13c430540c993360f9432280c8815f035c057885d01bf167c57540d7815e03562cc885c81a713544e240af877202bc33c80b1123902be2348257073210f41dc87010e5a1d1434280af13ce2ffc49289e907ae02c43fd84af101e19dc33e8af90ad2107c17782f1122219644458855112e0a3420a841708fa13543ea83550a021e2409e83f2815f02bc434825710ce035c2bf885513c6034c4788a6f02f623ac26a80d502b9034e12b847913be279c46c82b901a6297449f86d081af2ffc34280af10d21fec1f08a7f013623645b340af8d0a16d42bd80d7015e2baa06bc257175a1fec57c83e110aa29fc04d88ea815f11a412b839908f202bc5ba82931652203c5ff856907b224443fd40b58ad22442058c40f07ae102420387fb101e0bbc2b4841f0ae502be2578931081218d2046cbdf07550166088845a806f06940d181e902b500be05784090db200bc0588047011a099401b84d702ea02bc06f8c99010a016418e82f7068d02c604684d70161023605780b5011a099449580d90526099410580b7833e0b62046c0b5052600bc05784050812099401b808d03d2079c0238c99010a0364092805901ae2dbc15e82d2811b02d41498265006e06940468247178a02da046c02f159a0544023814b04ca00dc0d280b5052602bc04280d917b22fd404680d681bf0a4c1a1834106c60834171808500b1035e17b800d06320e3a046c19701ae061a017c02f04ca023409180de81af0adc4cc40b784ca00dc18b81a4816b326c05740b182a207a456640af975a1b64057802f006e09940708085012205e4092805908e2048418c800d03ce02c415d890715962dba059c1eb108102c60178471006e09940708085012205e4092805902420c6400681e70526035a057c03704ca00bc0708085012205e40928059052602bc0238151034207a45958acd09ae061c0ea80d6815f0bdc1a2836305c5) (ReplayFast.packedGroup 6 0x54e053823b12c625ac4ec40cf80de15b40678b5f01da1e7c2e785970f59053e134858c819f053c5b380cf09b2238a074c26102a626cc0d381b7048d033e0a78b6711c6053c03785650ffe03b425784cd09b621643c681770ede09d457580e904ba163c421809707162d5c0b380cf15ea045e2cf8860819f08ec01a83f10a96151435a86b70c3a22dc2fc864f1416064c10b83a503b60a744ce80ce81d301bc2b2814f09b61e342668859095e1fa4074862b114a053c257806f0aca133442c84db0f1a1fa407486330c3a18ac43e876f048a2bac01a83f10e961c24076854505ea09345dc897d009a06f416d809b0b3e032c0668861175601e408b8881061e280a17ac06f0aca053c3c680ed16ae1f6457a85a710c103a603785650ede091401a80ed1232078c09c815f02ce03a45ab427580de053c2b287ff02ee1dbc1f884db0f1a133442c84af0a9615242a38545104a055c1888b57049a25f40de809b07821a243598b6d0c1e167c5f7417780de15940a784cd09b61e3442c84af0ffe03b42a3854512ee20941ed831102ee1a24359860f09362ba45f7815f16ae297456e884282ef01bc2b28b2d106a21641bf8842829f053c13a897702ed09d6471826c848f054c539417784ea05dc26d84d9099a12bc2ce80ed0a8e165c2cc826d0526082c09c82470ee2216c400878f0f9200d411d8be912e6059c449424781da15142e787630f761f443c08af316ba08ec1558a7682ef053c26d8597120a025c5b9414f82ee0bd42da8b73049a0a4c3288247117e0cb410584cd09b2053c60a840a82ef0c84131836d01bb0a4c47184db0b1e083406e80d902aa0e140bb436d96ee0bd2190c32107be0bd42da859d0a9215142cd8599114e0db405687630f761f4415588b312c50db62e780ec86430bd4076830b8b9e206217ac2f50b2e209a17ac06f0b2e0b7618b8b7284ff0c444ca427d914e2d2a076c83f00de159443380ed0b3620c422082c881db01bc2b288670ada1e9c2af88650b3a1f542b4884b0a921514076876b07da09f425784cd09b2136c42a8b2d0f1220c420f827f05ba165c2cc8869131a21742c780970f86059c155823b0e4a223c64542dd80de15944338b750593165c434427f89b21fec26d8789006a133442a84af0b3a1f5439687450e02152c2a48545045e097412685990fce1f0c53c8bd110ba059c32586490bea27ec164819284fb01bc2af88650b1a01bc2af88650aca219c2b687a704eb0974136c59716e503b6037856d0f4e157c43282630aca219c2ce87d50e8a1c042b4884b0a92151c2a2859b0b3225dc360883110ba27d441087fb083e272c4928789095e133442a8b23171e2a7c34286890a521a2c3598a53082a126c07580ed06aa280a0b2c0a70dd205d209dc041086d01be4e6880f00de1f7a080ca010b1a09b423a814d00460c9404a40e9849a2d4a038c4cd11c501be4e8881100de027426688e30b2e2d7a037c811165a202c402840d0fbe201c03789c9102a01c41fe8409080a194426c809d8b2e271a038c9030b1613644d5406f9022202c5968805081a203c1b683450fbe201c5d0813b0fda1dec25e880d0dee1cf438e85450b1a163c26f83d708f201bc4c088810b76058c43a830f0616057c5cf891b012e1d743cc8035048601c432d809d01d2026c1908c2081d3090c06680cb02322ec204ec6190c361aec33584fb05e901c62a585490c0e179408c809d00ee03a406680710c2d01be408840d10162cb4402880f06da0d143ef8807174204ec2c684df08f2163c1eb87ed0ef612f440686f70e7a1c742a385450d5e1ad435b86530d76187445b86230bf2193c27d8af90bb2200c48d875d006a282c5318aed05ea0b7432d865f0cba18542b78243081e040403780cb019a01dc100811914060642037c2150dee1cf42a5809b00de24343e6827504fe09f401f410182ca04042f8440f8ef6202c39e871d0a9615143da8989110e028c0b2860682771fb43bd84bd06da203437b871d0a96151c2a2822f04d20974128875d18ae2fec3cc87b5173e00d45318af506161abc35a86b70d7622dc2fc864f09f6064410d82f50276027c4ae44058eba10143bd440d881a271c4e485971029103619687de880b2e7c3da823b0f6a1d742a5854510062e441f7c96b02e90ec6169838585b20734032436f89aa31521b6c59913a90d9600989ec86b731c425589ed012a31ba18bc8450b3620dc21e83b90746166418b8801065a1e3c1ac885b097e2d2a1acc4cd188222e218bc59b106e10f41ec841f07720e8c26c8c3f11c619441c287ac8627223c4b942c583ea156444a42b587320e5441288e91025023e04780fd076503862038263012203820f4c41f106d032626e80c9116a2052064c4dd186a1eb44228c3304aa09ac133858b0f921dc43f583fd0102209c4e180c9014e07a450785a9114d0ace1638b7285230ee44e08b4b077e2df44594259872a20a441885d9106909262c9803a83cf1fec4b0884a83771e7c40c876312ca220c53d41978f86215442e81ef0b02253a0a5c14907ae29ac090414989ba2382092c8290b9e20c207cc599107903460f78c60812f10042c483f912fa13345968bb915762f9c0de804d02aa121c1e582e3016e034415c809681a3297458582d6816f2f04031409785662c6415a835b06b22c442d5800318d5)) (q (ReplayFast.packedGroup 6 0x1bc53a8647147e03520a6c409123902c64f488af03fa09ec0278bad015f167446e404f81622bac0a68257154a212c0278821107e05640578b2d106105660a682570d9e2a9402780b1107e212c3fd89e9101e0bbc41083db166201bc00f87a70b3a1f540f88599026d05363e1814d01622dca0a6c0b110d22c7c1348aa51096013c4d28b31101e01bc058801f15fe163c3fd83d705de20fc2ce85990faa07d409bc85d165a11a416d8830816302c41b7411383de05145104101899a251408040b193be044c3e1804f10ee168441885ad10420e6413489a5154a01bc407883f15a62d541ec80b1123a16543d384af09a613540f787fb03ce1e24177867d0d0208cc0a28a4d1116190c10185af090102c64d2880f009e20fc2d088310b5a09a45528ad300de102405887fb0cfa0bbc445859f10ba2cec47387068227168441885ad04ae27a4552806f101e212c2cf885d167611a44ef883f13ce10243fd82bf16061e22080c8b917ee13344578407124a04044fb835a8177101c2c7404f8086219c01984d50f12133442584af08e200843e18401123a167c3d3885d046605141fb86ab0c8607942d187d48087165c23840338802162a009c013064e053200fc2c110ca21a42bc857b0afa215441087c3003e008612b840107a2215c01086db00650086200885706520f440898c48803f21a42be87c30af620842bc885505822194010801f017613345b98b17056e013a00fc8690afa1f0c0108b73056e15ec410857910aa2c5c1608865003e203c13d87fb0ed60fc402184cd009f12ac02782230365010e160886510d215e442a857d0f86034c126801f101e09ec3fd854f0a9a1514425893112220a4c5754021803e21a42be87c30af620842bc885505822194010824d01a6297436d817f02b21334559402190d215ec41082c110ca20fc010801f101e09ec3fd876b07e215f43e1857910aa15442a785450f4e02ec040825311de13343c4895b095600d41218a0103020b941d586810c3e190c0658935128e026c08e83d50fce2e54128890d0b320e72010c8690afa1f0c2bc88550582219401080430c6a128c52e4043804221a402180bb85822194434827b0f4e007c407857d0f8615e442a854f01a63202021c57910aa0b0445c8864804321a42bc88550af62084193801f101e15f43e1827b058221942a783cb107e26fc3188b1b0f4e1b6c12985890046320200fc8690afa1f0c2bd88210af22154160886507f20d9426680bb0042281458384a3026e29745898a4b00860dac00f83b2826f21a42bd882105822194010857d0f8622741fc821e804321a42bc8855058221942bd882107f215f43e1802117160ca41e982210b1d0086434836501760b04432857910aa133426a857b10420fe42be87c304f6008401983d3017a0b0443288690af620842a8857910aa0d94266884b09aa1e242be87c304f602ec0108009030229743d381450a8a00cc493876b0486153425783f916260b9424186ab0c86081c03a89a908361162019cb1b079a26fa010c3f90226241c00481d903a212b40198327079a314409b8c4900422c4a05dc2c110ca15e442a857b10420fe42be87c301760f4c25181d3162e1f9c2e9883e86cb21a42bd8821058223a4432402186060114010427b84f60d94434427b84f621542bf8821058221942c087c307fa20fc45f87e70bba0dbe2cb886684f70b044328a1704f60b04432836910ed09ee160886504f6100c245427b8582219426985a11062203c1b788770ca2122c204883f083e2acc2d1827a89170b044bc886486df0b0450b886486cb0b0443285790af6215450b8820857f107c17784c71285094e407886904a61dac1b284d509b62154596884b08ce15e44188c19072a17dc1b68c5f0fa9094e5d6880f165a20c41ca841f10d21004633884b00de079c33b85f706de215423385790c1a0db40f787d50f86094c42b83d1057e28da1b2c58d10d2099c5ba403786ca00da152c7bb054a1eda243c40708fb09ac537407380e62422239c2d905a2042c548447192362dca229c7eb0bc62112228c5cf0f3e20e43c0899110790c0640a886310d221143b8880110a20c043c7443790c61eb4434885113221e3a1f7c81f0ed20fbc5e7423f8fce1e9c3c4885d047e0b22206c77111e21e3c63a8243099a194444d8139108a205441b8771081a1f22218c8310ff61dac3d387d507e2232a08dc11b0856221430c43cf879e20f2207c7bb0f0220f42f9883e881b07bc00a43cf879e20320f4c1e910291016418876b002a1e9a124c4db18aa30ec1308248879f1da44178c190f490f063b3882d10762c743d143a5865a09b21c3c3530bfd0e162cc885d0b9e20f21b6c56b03e2184a191c31114ca25220c2c227044a061437641d78182075c0c2c00f030900461e783d30022044457783b48643209c1cc883682a31f6c3b881510fd5051e0a3805c861f0e645a442f587fe051400a87f285b7107c52642758f821f4c3c381530ed1091e51587a0842f20f441487f30d3e201a0decacf0f59069e5a3881482630aac5a7407387fa134c1918879070e01ca076c7890f02173c2ec878f0b2e1e32067c22711f2042405b409d88e61a3c098849a80df02743128597013a01bc2af884101da173c436409d819e03b40378569171a033c04e41778f3624bc22285a10f59) (q (ReplayFast.packedGroup 6 0x3141dc83990dc61eec46c80c102b1070e1218b00828703142d182cd0b820a7415c82bb057a1eec11d81f502860db440c4143801217044508329001e0ac2025c0350a3e168c166849310962d0c418883f04460fd44078143009606ac0e482710f4e0fdc0e185fb0d4109c641f80c50b460b34481825d07f2208421e83990dc61f0c0c2c2b911b203042e0815982222b9c5f2414388460e2421f835306f20cec33386e70d161aec13885b0809720fc111880f08461d14380872d0b460b342da85310d86012c0ac86a10dca13f428685b102860a1430141598b460b34075883f0886108c2fd8659082e10641cc84eb104209dc141411f87321cba073c5d90f1902a65f4885a80bb0f445be83dd03a2217443487fb10aa1684418883f07ea017405484df16ce11bc257851f117e0ae42e0843b033a2abc1e4815f179a0e6411f40a996fa017443480490a3e136c5b388bf04a20ae42e0822702220f2422d8057030901763e18b6710aa16040e883dd0ff62df4434883f07ea0df42d088310846217423787450e021cb425785a3059a07d402e878909b6099c59d884b113e203c157858f06f60fe40548bcc80bb2df443485a3059a07d416388550b021684418885d08de14a429587fb03a21cb41be803502ce08ec0ab88210836047c281850509ce039c1fc8345072a0b1430682a90c5601740c940e796fa21a42d182cd107e1684418885510ba14a402487450e021cb4481837b0862203c01e81590caa070c13b82a701ce17aa20dc06f0ace0a0e1fc89030f4d047e3fd8b7d10d2168c16681f510ba215423781d102ae208411d8167006a0b1c2c0883f06fa168441884230a5214ac02487450e5a047c1ca880f07f2240c1bd839d007a16c40ac86ea823f07d416286110c1a0aa4375862b0c0e16c40c986370506047a1eec4d309b213745be896706fa2cec1ee884b03a221744348b430f1221542d08831107e106c3e18b670b460b3434e87a712060f5c20183fd179a069421e86e288370f742698b7d10d21374024851f16ce016645f825105720ff42e08185044e015c02c43dd89a60f461be83cd8bb213221bec85910ce14844304013899a004a1a6c38b0996173c505877086930a4c02d820a85370fe426684d9007904662ad855d0ac21fa43f182110f29019e17e84d908060d341a4837d00cd01f606580cd00fa04641c342998a3e150421684ac842308440aac9b505320552108c21111e6024e049829b091108461e682110413124410485b2879b0edc108c2ff000616ca0aac9b502aa08444da8155086a23cc1d78490841f223c10743cb9062074460c87a6871b2aac55e873686ff2bbc5eb830307690dbe3528611171207bc3e0436d87320daa158c5bd05610dae2c1888886cb119c17788d306d90d8e3ab875504761e421abc7730efe1dec4658752869720bc40687690f4a1e1c12188ca811310a4044434789420892191c399089602941df41c78936071c24a431f87da232a17cc2570d9d00c612a803082ff121c6448086821f093411288a9021e2b9a060c24d02fe0894454810f01810bc64c286aa85d7091401a85f5069627e455142db874601bc1d58ac501950266200809880cf019c51e42cd9846165c60f42c9880e1642160c4db09190afe261850902862862127c2b9049e0b42132c1f50bda17a430582a704c90abe2d0883103a2098426d858f168620fc1eb83f9104202bc1cc86e28347068c1d4429190860e2c433427b8bc61e02054c56301510266010809884c715ec15741138ad6044a08dc07f023505ce1d18172801b12c400640c78476031a11fc57f064508de237836283d701bc0f542238ad20afa09fc57f027d08860ec86d8843f11bc178420f8b02221a101c56912c102fe2c0831e8157160c055408b8f160f72026c08b009901a6034804c801f003c05f40c1801e03020f3c835108610f441241d9865a2d9a0e9c5d910610746024876a81c3167c070412198ae048440341cd90861fa408e876e837319445b341838bb21fca081c2370eb21ddc11d87b081e31d8c220876080b70b6402d82d281c3143c57540af877210f41668b2480b70734588404f85f20b8a024c0c5009e02bc070818307ae100441081d10ff62cb4418883f087a203c42a841f071a212c196878910aa3034163880f0ff601bc5968831083e0c441bf86850cf226dc17582e70d0e1a6434486b30d1615fc21e891f072a1d14396870114a6105404e80f100d617942f686210ce201240dc8357020a040c07584e10faa168c148404980920e2402d846483a320fc5ba80e510d106e6345839514a6105404e806b0bda280c338860b093a14ac1ab41838306013c42a858b13ce163c535891d095e1f0c1348599047d060e433895313bd02e64a98b66813302e412b801d1772060c04c41b391d220820acc8550b021fec324868715622be404d81871041053604d8ab081c3038443489a501cb165c5b340e1934a2dda061c59d0fa9021e0488263003a039404389770da60bfc53481b9041d021e0708263080e261c0848087094a030a06ac1ef08ce08cc25b800a816309a461b40af8812254c4ef80b1104202bc4bb87a6815f219c058882118ca07f413d804f17fe22bc05740b190ce1f9c13d8331009e215406283b9029a1e9c0588b31175a0d1c5ff8a610f86059c16487a703de) (ReplayFast.packedGroup 6 0x277a03cc01110ba00fc434807900fe165c43387a703a21f0c11a883f0b4220c40e885a3059a23a418f880e80ff165c43387a70ace1684418883f084607444108b6707ca10f41cc85a3059a0e7432887c302ea1b8c34284e317e501e601f88690022165c433805f91c6277a01fc0110b6a00fc0e8801f00a2219c596805f00fe1f0c04180791042029c2248399077e1a34327858d045e27640614079807e16d400880ad01ae01e41298a2911c62dd203ccb7d0022147c48485b5007e0144433801116fa02b459680d718e6147c03f87c3018607443c4823b009207d45ba88e3080a01e460740d7802223a2041c03f03a216d400880ad07da0f940d98c7280ff16d402ec011182101462da8b20809723f40f1403f8a4601741588b2d00be148c5be85b50022147c2c688e30ca2162c478822f04d228a43e083d70f0e01440f7804b18e600fc40f8a17015a0bd400a8a1500f304e4513403f872a112401f404b802219442da8b7d0b160f5c2c6826911e22cb402f88e9114e207c1cc803f8b3a09d2008c1850b6a01e401f807f14262694008805103a100460c2804b0022148c1c24011830a2df403c803f009601fc50989a5165a017c2698c7f0b6a133463e84d5095e217400f878908d200d4056844107ea020c1fc88bf120600443e18a29060e15ac08981ef06de13943478693082a199c12c4083830a2df42698c7f0b6a012c2668b2d00be01e401f807f142613543c480ad07ea00d463e885d08d214b4297801f0e5a26942578821010609440678a290ad60514121859d059a255c5dd862d0d0a1a840ca8323028d020e410818516fa134c63f85b500962cb402f807909aa1e2405683f508821f0c0a980c280ff06142da82b280f306142da807905e2217203cc185165a017c1ca8c730732155c2a98b7d09a631fc2da84cd18fa135425785230a5e14b439687010e8a07443c48821006a0fe4056807914520514121887f0c5a191c0c885d3142622fc3e1800702c2035a03cc185165a017c2da839518e60e6441080ad07f2240c5ba405f9062148c417403f830a31cc03f807905e600fc0418768807f0614639807f00f2012c2da81371452167416681f903ea15545be84cd18fa134c63f82ef00de13542498b2d095e148c29787010e8a074441887890f860fc401a824d016a000c149835d1426091408d808d0c5a199c2e9805f0ce619d401f862702de077a046c6a30cf20234241413780fe01e40f882c50599020e0c285b516fa133463e84d30ff213543c3885d0aaa012c25783f1119e28a42ce82cd03ea1f0412680b505260ac203fc5b7030901e60c28c7300de16d45be84cd18fa134c26a8b2d055e28a4179808310ba1cac37f8743105e1e1c3fc876905de0fc409b86a30cf21a3c15f83ab08d611b403c85ed074e01fc21385ee826f06145be84d50f0e134c3fc82f30ed200d41f885b5099a31f4177804b165a20bc42e84af0a3e18b4333833d0672150429e8307113e2d8c14c815f047609140c787c1142604e4149895881070614639806f0b6a2df42668c7d09a6135459684af0a4611a4380874503a220c43c487fb0d1e227c1f8803505de199c28084ff026e293402f842b01050bce0c280490b6a0bc62e780ac855f06146398b7d099a134c26a81fd055e06145be84cd09aa1142162c59d00950ac62e88a12855f0124640428383a220c441f828310410a9e0e88831107e20843d382838f8630b40ba402d8ff61fc43fc87790fea1fbc01687b30f2e0e64141428590521e0441e88390f761e7c1cc84f7050711a42c1811284f715ac1cc823503de0daa13bc79d0eaa1e44138c17512d61c3a0c1c3f5071615ac4bd86a90d5622dc3218a0b05e628440c14185830a165c025425988be0cea0e4c78904f61dda0c2c18510c621a405484cd18fa11a427b84d3100213543c7804b165a20dc25780ad0446205412c81c90ee1096620388bf16e10726434878f018a00d42f187eb04a2033c3d6897b028a090c35585f90a7e0652067c0cf06920adc05b418590c621a405484cd18fa11a427b84d3100213543c7804b165a20dc25787c90a7e02b45b98223102a05f44d288a7104e0c843b883e1006a08ec0ba86890b3a17d433582cd069a065423d86e282fb20041c5878f07f205f43d6897b0bc61aa43f588b712361dc4008803507ea28ca0bec3f91206114a025cb2d009630aa02ecc2910c1012e5b3805d099a2cec26a83dd095e147c0258835109e219c1cd878d0ffe2e042d1884305220b341118813134a1dbc01a83f50a7e061441281e70732070c0be87c7047605d437186890bea19ac0ca847b1415070e3c687ab16fe25ec12182f0830b26943c683f9120622fc3d58b7f0f260d8c43f862d0329060e4a882ed0cc5050e4d2876f10861e3442786a50d0e25ec3d5890307f220940be81750f8d012e02e84d500962ae43c4404b80ba1334025846915a5012e1ee804b03061fea025cb6715d601742668b3b07ba012c0e885d910721d8c2b189a504d2048c4038447096a096435485f712420e9a025c51f099a1354257804b02861764414417d84ba06120a1c4cd0b460b340be81430ac62b4a0bec3d707ea240c0acc83903861e7a0a1c5a3059a133426a84af0bb220e40a181c30f3e240c0ac881907f20e041e38807088e05f412c857500ea2e8a0acc25d0876))))) (q (q (q (ReplayFast.packedGroup 6 0x36e26c88e081af13642048c0716e5035655a824a8193316c23040a5823a0914066407987f22c1c1e9811106fd00ce019859915d5016e06a86ae807f103c41d403380662bac422881510c621a40168b2d00b6216c2378079007e1e3c06481791002209c19088a70976029201fc86310b611bc596884510d200b425e8471104e0c84453803f1002029618883e1132d01f626c82fd11da036c1fd4079902a016c42d802d10d22cb4431846f0ee201f43c780a512660d0c03c8b72814b00b44348b2d10c611bc3b8807d00721e3c41b884502b60e644008403014a0d0c3d640a58806218c03388510ad62ff45c3407d819205e440088270642229c54e40798ee21eb4121885b102a209c49988e9117e1f2457a86af0d6e0354327885102ba22c414d809b030d016e5968837108a20543a7870d0e72218c434802d00b612bc26a84d3099a1e3c4008851071613dc5b989a50ee20fd401a80790d7a1b1c44c83730a860d541a981db03ba078405687ad048625ec0a286a90d56187445b85f900fa0cec0c8809b060e04bc050882712660f4a050c0a5014221ca056c25d05260b4416c810b0596018a03cc815134a1dc43c7884510d21a94343897b0f5a097448180cf126605d43e4405b96e62cb432880c311e2238c55488e90b161f243b8878f0f5a209c19088a713860f5c0f78c01086e1a34327835b02be035a019c3a3108a00cc59681a703d22bac5b986510f9202b447888e30b1a1eb4117826903de06f4428805b00f20d62056c1a700de216c46387c910c621a4056878e80f3004c206405b862e285c4134033965a218c019885108d221a427b8845074601bc41b81a70bb221bc03c878f00b6088c3e4880109a6216c056cb6b010716741664079874621140f481a710c621a4019885109ee12bc26a84dd10b609f4400814b0d2d016e1d1884503d2069c41b885108d221a427b878f04462004269885b00b61eb41268b730162033a02dc78f10a2211419586a90bee25343b8803f81622dca019c4af108a0e8c0378869099a136c26c885b15d62cb43c78801034e07a413e838b07d200cc3d68c6916e6246c1288771006a090c4a680810cfa1a040d1866b0c86045419e828b00b60ec41728517092100ce25784cd09b22cb413e81a709b61e3c575885b00de218c434859d059a2dac3e48b7309b6025c481402d806600fc016882700f2165c4124079805a00cc40c85d900f100b6016801b0106017647889de805b006c01680330106004402e811b015a1f843c085a10b46238c3288829059a2aa404584750f3e0d8c40388cb0ec5046e03c85d90035017600d85db00f1006e0088b2d0036017432880e480bb2cb402e801b805a00cc01f8011003622d40d2401b8036165c08d802d0066020c03c803f0022218c05687c91386229c0648c7d0f1e11a427b84c502261eb44718c890b3a1dc41f28150823700b4041803f026e165c16e88148037147c0418033005a0cc443087090e6a1f1c41a81e70b06046c23c88ef060e04dc0378c7b1026048c1dd891f0d0a19e4345895f082e10541af806b06aa13a400d81f7134104de20182c2823701e4430803303ce0044041802d1552210c409812302361eac4718ada82371f1c2c181fd14da2e0c5d6876e81cf206c2b5879a815320643dd882910721e7c13d8762805b02a42cb802d16cd02a60168b72812b095c164402d802200cc0168c430b1900b604188f10022020c061803300f200fc28f802d11de12a4183815f01ce08bc128825d023616840a380950706170414e80a910321eec3b187f30f0220a41cc8b9c8153165c06181370151051e2478135140104de45c83d70b420974128822f0a3e12a40af88ef060e0b1c2c281370fde268c4fe81590f2d04de45c83d70a3e12a40af88ef060e0e2c0a381370ef9051e2d0851f0952057c18381470eea1dcc3bf8159887a275a0a3c38b0a3e12a40af8307026f132c01a833b0cde17e429f81928237200405687710f1e209c3e489c314520e2c1fa84cb006a029c558866d0675039e008808301862a9401640c384d20b22016c079007e00b43b887630b2e02a62ec876e805b00b403c803f01521e3c3c0859701cd00b64988033007e004440085a111c6194401640a9806600fc00880a90186238c3d640d7904e1f244e18bd4818716842d188e30ca20b342c5879b048e1e743cf879102ee0f5c2cb839915f61b8a054c079007e07f405488511092168c2cb82cd01ae213a054c0110ca207f4498803300f200fc06180a9165a165c3e489c3064207bc21b40c3815a20642d08284815307f401a893100f21764430853f038500ce00888e9010600cc0618269142e02a4133825d045e01e401f8b2d02420c042cb85a317260b341ab834b01ae17643b140d78bb20562061c0110b1902a628f8011010600cc254858d11c623a40cc4033802216345b38033015208bc0418079007e004428f890901ae093413085970fd61dc40568801018624dc63e817d0601035e2cb851f002200fc041803312122cb4054822f00f21eb43f58771015a030c63e84f708d2200464183f511d220540d380810395030e1d28a3511de1e3c2548801060e057c1fa84cb006a0e2c19d88bd03c500ce008803281532e6403c4083807e01e405480830b2e0df2041c3cd00f300fc00888690b2e219c03c807f8ca2) (ReplayFast.packedGroup 6 0x12fc2bc87390e46287c38883f50b421c8401280270056093412887150e32029430c861b0cf219ac60c83390e3a0b9414d88e8834b05f4096871f027e15e439c85810e2e287c38887230b421c842a8854d0e4e069438984b7036608bc1268715028a290c00a862d0e3a0fe443f41b3834a1c4c25b817d027e15e439c87230b421c84096871f11a2163c38e83fd083e1c6c10188c5039506960be813f0af21ce439185a10e4204b438f85810e2e287c2a7802b04aa313439688d102421c6c1c5871d083e0cd209fc13f036604b438f817d027e12bc474871d0052009401380db0b1a162c38d822f07ae100425f87110e26313c52887170e2a07bc625413f805200ac09f846f08ce1cac39381bd034a127209fc17d025a1c7c0148025176a1adc2fc81bd0e4e070c0e78713027e290c2f382430e320e3c38841cf83862ed40de87270d6e193c35a88b702fa04b438f81cf0b26072c38d41cf845e095412d41cb825a1c7c0be80250056072a0e1cbb5037a1c9c35a88b7025a1c7c0be802500561c540e1814904c21c6c0e5c8d10b1e1c741eb8640838705f438a8bb5037a1c9c35786a30d6e04b438f84930e26070c38b824d120a072c46883fd02721c74451871a838704b438f817d12ee1c4432785f900520094013823b043606440fa8139039d06f635b864f0bf204b438f817d092600a40128027037a1c5452887130386064409c81cb0e2e086c0fa81cf859a0a240d38718839725dc12688d11575070e096871f02fa25dc3888a510e2608bc122823b0b1a163c38c80970e2d06f635b864f0d6a18740be81bd0e3a070c38b825b045e08cc4e58712838705f4096871f01b61c6c0128027143e313c388871301020fc45d741bd8c9e17e40be812d0e3e00a401288e911a2136c117872d0e26096c0f182510e31069e0f1872c82fb05f4398412d834e04b40d9c72709621cb2096cb2d0e420e642bf8027005606cc0cc83c50d1a193c0d3812d037a1c4c25e872c837b16341178c4f11b6096c38a41b3834e1cc425c872c834f2cb439083990afe00a4013802b03320f1434486b309361274237872b034b167c39c85250e59066621e872282fb1c8c0bbc5df0e5905be2e7872c825b1cb4391802b005212bc2bf812d0e4e121435a8623004e05bc1e2843d165a1c820b7c3990e4216842e78738825b04b439884af0afe00a401584d90e5a1c6c39183e102de199445286830936154c520416f8e360f844c7413f8e4e12bc2498029004a1c4c26f85e71486090c38c80b10e2104b609683e30e4504b62c285d70e420e642578029004e00ac533846f0e56166439a85d50e59043601f879e81fb219c3d3818f086103de0bb879e81e7165c4788b6681c70a4c57e40e1880e28144c1810d01e502fe39f816f0e961d142e785970e9d02461498b96811f173c019406b84ce163a028c26b012229a454b8b2d076a023c146400195e2000437382810ace01442d8806b0dc101460288041000218ec35182810ace16b40f881fd083a01ac38580bf04be1b7c23489df0022108c1cc883f0d1e25fc2bf88f1107502fe1fc89a902fa163a035c59f1641014602080010dce19e414085670b5a07f409185b117c22b4c283812e80030004020c5ad16890006000801183a620a2000c011008218ec2b385ad03e20144091842307f2100c20387230df21eec40c87630fe60e642c182350d1e079409c8001107611bc05f870b0f02038416040018732159c0f885830d1e18ec11a81e5025a04e414081f3014e004420183f907ae11e40b786530926133424782fb13da057c558864d0c460ddc1918a5b04ca0002028c63b0dce0a042b385b109ea014455284cd01c50146590806b00a1038e246822f14ad01ae524846f00d6167c42e406b8b3e30a2032cbf11041014637382810ace16c40088b21008207c42cf8b7914921604347839507322f841fc8b5910410106028803300220a040f8804113be18ec2b385ad04a2272c5528a490bb220a43c0806512360fe43b1894713a9019640c83990afe28fc029c59f1079010600883d702de1a2c31d86e70cf20a042b381f103fa2d3412889cb107e0744380872d10622a943c483cb084621541218be10b6225440f983f910420e640578415027e0d82008c011002f22fc4ef401193be014431d82810ace16b40f881fd04de00cc2d0858f0b1608bc13484d9040a00444ea88910bb210c2008c63b0502159c0f8858f045e081403a86e7002216c420e83b2802313d40288195006622e42c58a490c760a042b381f10b1e08bc102807503ca04e426c84af0b4216b424882ff076610e407b80fd01de010400b859f030e00445bc809b00a6059c59780578bb21e22029ca490b022ac432586b316ba2ccc2ec885c802f18ec140856703e2081400b8051006616840b7865300a60a74071828300d614ec2ec850b0e4620a441d87f310321e044cf836680a70b5403281cf00ae014c22b419584ce27920c7c1fd06c61dd411a875282fb08bc4e7416f8e8a176439f415d8b421c820acc5a10066175a0a8caeb04ba02c40a5c0ad026f0a4c1a4820b016e014c588412f879620fa08dc78d10ce1eac43085f30f8d035e575859d01ad04460dd880681af166c26c8033059a035c5b9865101b605c445383df0216173c3dd87810ec6054c40c410b8f121dac3e181531041)) (q (ReplayFast.packedGroup 6 0x211c4788bec80c3323c037404780de12bc2b587a7098622d43cb402f8126000c08c892d005e04642e6402f8126000c08c802f00c22192017c11900de0fac149802f0b6610cc023416b82d6131436a416b8f1212dc42a4119895e01bc304840311b624c2049c4af012604645938afb11b62c9c57d8185095e01bc2c884031261046636c81d90126159c257806f0c12100c0b588e3023105ae4ef809282ab05543f9415d8fe61e04265883e82ab12fc41d41198ee61e5c26587a6812712bc001886b0b16000c435809310b201bc20187ff0976219a049c00310d601bc049884f0232100c3ff84c31685046657d8a9304e62d0a049c00310d6024c00181d910d5024e037878d1172100c3ff84cb10cd009e2a585470a8a276c0b584968007009c0b7806f000604642b0879e8007000c0378155012504660b7806f0bc204640ae856115c9057603781550526024e04985b28007000c17f851502b9024e479809300dd05be2ae88390bbe212a0b4c1ab035a00820aec06f02aa08241db40c98192025205fc79b07321e72046c52517f102264e9880a8107059c01a823b0cf618bc3588191032605a40d88088800b12fc0024073811a01ca002c31102ce029c1f3823b065e299c3468555000901de041807701910286053823b0439008601080bf0141053e05f8182828302fc0108386827f02fc0108262827b02fc0108140825b008405f813c8113008405f8088823b008405f83f28033008405f801880f7008405f807a820302fc51c40e9804217a2064c0210bd9029601080bf10e1025601080bf0c15023605f80210c0d020e05f85ee80e702fc2fe403b804202fc4a04037817e0e42018c0e516e500ae2c6858f07fa137a014c805087a201a013c5850db1009616c81b707610086391802102ee1cc2010c0270056008438f80250d061c8c014871d07260f640394025804a1c6433b812d0e5200c438d84d30e4600dc2d088e30e421c54554871d183231e43884037804a1c64096872900621c6c269803711c61c5201bc0210e3e1c8c39c84450af6009438c812d0e5200c438d84d3005600a438e83d90cc21a34327858d0ca208bc12d4029825a1ca40188aa90e35009630b80310e36008438f812d0e5200a4013803b0e2e160c39180250e22322438a81ef0462086c3268623006e0f64554871c806f009c01583c314fe111401b4025804a009c08e823907ca033201dc03b0e3a185c096872900621c6c010871f004a009c39183d901061c546448711014a237c389408380761c7430b80310e3604b4394802715020be4388403b8c2e04b439480310e36134c010871f004a009c58280950e261c4439183e5014900c6391803102de1ce2018c72d00620cc4010871f025a1ca40128027005616843908723073206641f083bd0d121a34335861f131e130c26587270e2605f409388f10e2a1c4438c8241140d00c6391871d00621c9c010871f00de00ec3964073877a18fc0cc803680770bbc1ed8393004e00ac4c986670cca19e434183a708ba0ef2018c0310e2204b439484cd0076053c38c403b80621c44010812d0e520b1c080403782ba1ce2018c12d0e5200c41178aa5006208bc19880c50076008409687290e4e01cc38a8241048608d438c87130e2e13540bd803680e71c741778031045e008438f83db072601bc012802b010500c6010871f0e3a0f6c1c9806f06620094013802b00621c64039872705de0b6c040871504ba020e39684c30672199c3328683148215340464073818a1c74010871f025a1ca426680830e2a097420588e480630cc4062803b00421c7c38e83db025a1ca40128027058e01cc39384cd01061c54074872d0e260bac30d803081070e4c01280270102032c16d86190c2e0b9431d8683091e290409c855112e901ce06280210e3e1c741ed8393066204b43948025004e0bbc16d80810e2a01cc38984d50816230a039c71d05de008438f83db0052009401584c7067219bc2fc81a680630294391402180421c6439685e30e450086096872911e20084388812d0e52285c38d80310e4e00940158713098e01cc1eb83f90e461c7417780c906721c5433386a30e5a252c395859f0b4a0c143904073825a1ca450b871b00621c9c26380210e22240c38a8243148618b435180730e2e0944468871d07e2020437d4073806204b43948a170e361c9c26380210e22090c521862b10fa18b40a28029004e07bc1ff821b0e3a153443f4021825a1ca450b871b00621c9c0148025004e008420089770e2e1c540f7847d0e2601cc11984c71486051438c862d155a2694351854d11461c72039c9770e2a04b439480210e2e08c450b871b00621c9c38984c714860514316863b050e1b340418734806304fc0d282510e32093438a812d0e52008438880310e261334039871b004e22e447483d70e3a1c8c540861b05d61cb20d2c13f045e04b439484cd005200940d28735074a1cb438980130e46285c45c88e90e360f5c44d84cb0272263c45e8190834b1c8c2ec872c830b09744ef417d825a1ca4012802b0e5a132c1c58713099e0cda09fc12d154a1ca2096c029005604b438f817d027e15342bc85810e721c5c50f87230e22069406d8c4f0e361c4c1fa84bf03661634396898f0cca22942cf8185093106ce0be812d0e3e069406d871b027e160438b8c4f0e26) (q (ReplayFast.packedGroup 6 0x1684008839906222b2419781d081772bc42d182cd05720a940fa858305760af4004829d0b3e1684008843d107a16b429988f10f0220fc27c80e10fe6057406980cf045e08ec26680ef105602ec10b40e189a624a2069c011087a20fc47882a50b0620f41cc87f302ba033c266882b050a11a410b804306d603ba067c011087a23c43c083990b1a129c6388269060e057c5ce80ee81670e64347405197fe137c4a2401180a200442cb883481331b5c46083f6812b171c019409192aa06844d4407d8b3e00b200ecac308020bdc00e80e1013101460928032809f0254314816c80772ccc5cd881e8007001c00180b3000e000c432402f92de04c2013c311046d001e03780071162009c2cc859d0b2e0b340198b7300de100c2a588bf1206163c4bc8c8f00fa04640cc822f02060aac099402780de001c458840317d62bea003c0270066165c01d81930306009c01985970076013c0be806f019e26940ec87ab0486001c4128afb032616840c2859f005e152c2a2802d037a13340b7865102be0594101404f804e00cc2cb817b0077009c019859f0b2e1684003802f00de0244203803b14a207a45a1802d0bb2237c0de403b804e00cc2cb8007183a009c019859716ce009c0198597000e168402881e70b3e024401680d300760f5c01788d9009e026c0718a4881df1d8421e876281cb17640e84051805e009c019859f005a165c04880d307ae0694072885916ce013e003806f0122101c01d80c1049a009c019834f11c623645608051099a128c147804f17c9039601780270066167c01685970122034c1eb81a50076093452480e5154a07a2072c563007609342ec8aa51095034e3f987ff019b17643fd403b80de024420383d7004e00cc2cf85970b4200bc2a485470a8a033c47180d300761ecc3ad81910ef207cc4f8896302ce1a2401688f68077034c0138033019e238c04883d70b3e165c003802f00760a940e184cd005a06943df403b81a6033c0378091080e0f5c01380330b460b342cf85970b42001c2a4854701ca07a40db81b3047600d4053802d16862cec2ec870903ce20d443089630d0a1a3434586bb0c3e13bc066846300750396013803311c601bc048840707ae167c2cb85a1000e00bc266802d037a292407180a70e65038e2a485470a8a09fc30740d3804e00cc2cb80071839033e01380e50065024601380330b2e2faa034c109044d014606080d3049a0d3c0378b7b15fa0eb402682e3021e0c940c08bb3163200245888109059d009e013805115662f74013806f13d216d4013805116e6015612680e3015a067c067405198ee01545ee8599005a166c02880270b6a001c01785490a8e229c5bb88bf07ae26342e7876310322a3441d4055804e2f7409684cd0ca209b2028c02713d201ba013c5b500de009c4d28b728087101c0288086804f001c0138819004e001c0218bdd0fe61d8c2cd854b0a920f9c02a89130ba2112441840558b3a0b341558599005a166c02a85b50a8a1e7c453897080ab1f84056825d0122238c0cf813680871eec013cc4518ee009c5ee83e1088a15242a285990b3a00b416682ab0b721bc434389630b9e0742013cc25000f00bc037854707f2072c021812703ca08040be817703b22bec0e983630406077c01e818700aa0bec04d8aef001e01a400382cd165a009c0198b8513b217145f78312804f061457d806f07f2167c0c982a1039e1764077835106aa1c243d58859027a009a003c20302fa00bc2d185a90b4e00cc0c281cf06a60d54003864b0d662d8439285670f45001e2a58545000e071410d80a502ce058437e80e883bf077c57d42038f8e159c3c8420183ca01bc2cb88e900660804266812c8403165c019859d059a07940938043039601bc1fc854b0a8a00f40c3809b11a208bc1c282030e0207443c487c3107e1fec42a87a707ea009c01a81670402291a101c5cf0f761e0441d81f98556069a0d0c1a1030d079603781e511a107ce3ff85630fe906ce0d9876e83d3210c2b1883883cb09740728340824f01bc093826111a1049e037817907f22bec0ca8b66808701bc1fc804302f2049c0288afa8087246c03781cb010e010c56f856714b1077e45d806e839701bc1fc88bf03962d9a0ecc76f0ace1d520e9c7ff0ace1e5a0e7c8610ace1e920e5c59700de0fe45fe41c38f7a158c3e341bd8a92151c3b788590ffe20940f38a8c80ab01540c341b78f1a158c3c141b38ac61d920d8c26916cd04ce09981a7841e2bd20c8c7f1087a1fca099c8470ad61e8a096c1190b9e024a051c1d10ff60fd44c6404782f2019c0238038804f00d40b3823b005e152c2a38545155a0644051809f0c5a18ac452887d15d225cc01384eb026604b20d2c5490a8e27ca0ccc7a50ad621220c9c8430ace1e7a0c2c8350ace1e720b7c16f00dd060e2ec817682fb1e342b3877282f7088457d417790ce159c3d3416f91620d6a08cc7a70ad6212a081c7830ad61dca057c0af1041024e41c856b0f3d01f63de856b0f21012e081883f0fe626c43b187e10f0200d4025402f805e024c030c59716dd00be017807d065a018203ec06f012612bc017854900c22cb432889a5116223a42c5815d07ae167416685970066229c2e7810a80c309b4049404780fa019a017c4af000601bc01787a9008e22d44984047808e212c03087f50976) (ReplayFast.packedGroup 6 0x119c0b3891503de1a3c0064073880629c202dc46700b625ca036c3f1135e0eaa00ac01515d501660748314802b0164036878d11b61eac00a8c8f1026210c2d0812300220ad45d6876f129a1a0430f83ed010216340a48369045e099c5e3406d80b201b40dc87c680db0054036885900e606c43674073802a285c41285a103ce2aa4409812300b2210c3b78a6d18121eaa036c5a10022016415a801510861c242c081670b1616341eb83fd0806102411781e7104a01bc09188130ede29b40ba80a70f561a14346868711c619e4345864f0d321fa40e68173074e294c20a80a104361194036810505be0a8c0fb83710191016600a88430b42004426984d909ba2164427878d10ce01643e3859f10c22bd435786b50d46188c4bd87ab16ce2c2412e876f0056033a02cc01509a6137426c8b6704a22ffc015801980b2167c15c80ba801f003c5eb8be4802b1ffc42185a1002202bc3b7801507ea213c00c849316ce01cc2cf8b3b0156048c40983950d2d02ae46888e904ce137a039c0af002a213c00c846710ce1ffc261876f0b4200440f388250732008603e8a8c8033034c42c80b30ffe02bc00a8b67022e1dbc478878d006a210c2d0801108421094433884f09860a4438484e109ee00b400c88990d7a1aec33481430d8a14cc29a80e30a86002441281e103ba008200cc84f09ee1dbc478878d006a210c2d0801108421094261870900320dcc35e86bb0cd2050c36285330a6a038c2a18009104a07840e0802181fe27bc039401981c21a2427b88430b4200442108425083a130c3b783f50e12000c1aa83530826104400c86a90d4622dc3628a0b0a860b940ed81e1038225540a0882501fe02ac3e382b904a2311c4c5401989ee11a4384897b0e0e11fc3d582e5027204ac00c85a304ba25541668825035607ec01087510c01038627b8469108616840088425083a130c3b783f50e12222c364866b0d7e25ec2a18a0b11320dcc3d5845d03b607840e082e5000610442d1825d0282255416680ff104a1b8c3e382b9016e262a069c8590166219c3ff80af002a213c3b7859f10c200b459d839b01c2222c35f889906e62d9c00188f1109e130c42183f50b420044384870708fe0bb417481af02562dfc47185a304ba0b34468811d03ce209406983990d261b8c0a187c709422b02070c8590b3e00b443080b310861ffc057876f07ea005414888670b42004434486950d362b7c47880e10a6614d434880e303ce20942328175022a1f1c128898b01df293c16940e38a6a23a41c0849f160d038642c88f10f1a213c26188430b42004438485a302860b3435e889906e606b40d4835106aa0d4c08e80d307720fe44688903045e053c3d540d383ce063441240cf82ea2092059c8670ffe02bc00a884f0986210c3b783f505221684037812310260c640ea867d0cd6282c079878c815f219c3ff88430b4202bc3f489a504d201bc091881307d202cc42c8aa5109e0c6433e888b1296045a059c5a1002202bc3f489a510260e543ff884307d2124c48d81e7135a1a24359859f16d9005600a8ade815f2b5c42140158ede219c057878d0ffe210c2d08011002a1eac47180b30b4609744818859059a056c412859f11a2025c430806f10261f1c1ca8b6a802b210c3ff876f07ea02bc3c6803510ce132c14885a1002207f400a885902b620942cf8861019e23a4468829b04a20b943e38a0b0d5a2bd2067c78d048607f442185a1002201bc0918813072a3064040811b0d02068c15c82510c3e045406582d705a6026c0da8b0b04550056057878d048607f442185a100221334067865110260d642d180130f26226c09c8014819f02bc3c687ff10ce132c14880b30f56133442185a1002222ec412835b07c2057c0a382e5019e1dbc01a82431416199433786830bf205d40f187c70ca21fa2067c9a516cd02ce43384cd11c62a1a057c843065a2d92054c76b107e20843e187a702ea00043424043815e20fa014c445087a00cc2d08010800f277c2d68aeb00ca2bc421d80a90b82001c0148251068e1942014c0a90876001c57885a1002210f4478802902ba1fcc2cf883d107e13e43c085c10a3e0e642d182cd0b5a0a942c181f5019e133441581e9050a11a410b8a5f0166010c30686470d0a1b1407786a1065e08ec05384fd0666086c0c58542819f2bc42d182cd054a07d42c180070b42004421e88f10052057441f859f11c616343cf8285045e09a4000835b01de191c0af874c80532bc42d08011087a001c47887810b460b342d68aa909a631e44ea83df11c61944077879f06c6232a003caf1087602a42e0859f0b42004421e883d0732168c16685ad1076001c0c880bb054a07d406788e30b1a162c3cf822f04d2100c14080ef0052041c33f40cf89ba13643c081e916d620fa05dcbff04a20da411282270a6e075a003c59f0b42004421e883d08de0e641888007054a22fc128865107ae089411384af02be026c533400780220e6421e81f5107e0c442bf85bf0976001c2bb40a995e21684008843d0b460b342d682b9054a07d4054854700de07a40c989a5065a22c447180ef0f021fcc2668157149102a657885a3059a0ae415281f50b060a742cf85a1002210f441e83990b5a02ec41d8a3f0d0a1abc067819108de168441f8af50f022eb411084dd11c602a2067c59f107a)))) (q (q (ReplayFast.packedGroup 6 0x54c071801c819b033400a40738062099c03987fb011e00c4133807301c702dc3fd40e1965a004206dc0d501b61d7a06ac3e101a9036e1fa87ee81ab0f943ad40d393d205fa068c5cf017a0052067c39908d20dcc00186e28193002402940bd8b2e007205dc59f0039012e02580b907f202ec2c782670b2e1e04043878881772d9c0bc81c88173208440c80b78b2e021e2ec80148097167c02580538b2e0052025c189042a025416680b71032012c3b189a5010e13043cf80010c8d012e0aa8167031202541668581042a031402982c70095014e11d80c502aa014c41e40b782ce160460d80e5018a08ec2ee80b9097e02da05cc3f902ce160404a82cd018a08ec2ee80530fca240c3d2803d0002061c323814c816f0fe404a82cd03ea1f74481803d0f2e061c00081ec80a700b41fc81670b02025416681f516661adc327821b0136061c01e890300a502ce2cb808e815f1a1457c40a7802a025e0048be0812b16742d18aea80ff1d8c3f98819014e0c7403f4085854e173c042407f800e047c40c405380a61f8203cc3f900fe0ed418182e100f1021614288188107171c00a408187322f6c1df407f87f20c6a02fc16b1096211c25e878280bb04240314051802a002436540418f3e201c3c087f3119e1d8a015c12f101d0076019886c802320c441480110bbe20ca00cc7c3158e1f1c2cb829f0f75005e1a884270829003e0f7885500921dac4258789028a119c47a80d0801316b4007801d00120ff45f54009802e017c3e1800910aa160400e800f0082168400883950aca00ac12487890fee059c00c82cd03ea167c016885d08de28b4599402b80be1fec01580490ed60fb40048855008216840088395085e212c34b859f0dc100760078009002e010401585650b5a001c00c85d9059a168400883950746215441087c300921dac64983d90dc6238c48184670816136442540198b460102007c019001e002400b80410b4200441ca802b0aca277c48d859f0e6630642fb85d9032d0066571802a8013006400480510746277c471890309a6102a00cc009001f001c028801700560e8c2d685d916b5002602e8009099a0072004c041002e01444ef85a3142e0e8c00c88e304ba003c2998535093e0e0400482bd07aa2a840848b1105ad003e12e8903142e01fc007838108aa0aec25680b71509003e12e85c107aa0af4007407f86520c9c59f80850b81006601580170082168400c401d808216844ef85a300a200ac00b8a1711c600662d685d901f9005e0288017008208b41d1801713be094445f8aff0815005e020801d00a20e8c00b840b0032277a02fc5d9005500661b4801880a300ac2ec8048803b005c1fe8a1f003a01044ef86510572137c0ce893d017a066c12780f513150076028891b0039014602884d900fd0146028802b00be0cb4029405f8056014402085a10e66014c32885a3117e025c2ec87a70862090c3c440538bb21f9a028c5dd0055010604a802b8b5a2bac01585ad0082014c5b340418b4200441ca83a3020e00ac41f8081015e02ca015c081074616b402084dd09a6301402f802b0f762d9c12688d91582014406a402b80be020402084d3165a00441ca88391076119c2d68c0509ba15944ef890304ba168c0158b0907ae24e416680070dc61d8a02fc3a3010201042698b2d00220e5441c883b08ce041c2d68c0509ba1e04257883f0a0e1e7c04187bb0b02044a020c83f1072141c040856507460104596883b0022041c23384b1072a01fc3dd858113be238c3cf811300be1e045d68c310ec6259449c4083907e141c04085650f3e020c05c86eb0b620a0406940b98f3e1a941958c4d0f01020e1ca883f010215942d688190afe017c4b28763081202e202fc4670a0e19dc33e867b0c1a222c375865703fe16c2020c83f1072141c0408565074601040838083127210243b1805f0f3e259433d86eb0b620a040698b0c80bf0e8c020810700220e54040808307fa102402f8ab30f75017e003805f0375020e2d68aeb107e020c2ed87e104a21652041c3a30082041c041881900220e5441f87bb0b3e02ec13c8285120602ca05dc00701022a4c5d681ba8107285c040c081107e17142cf88448103020405d8083019220641d189f50aca16b422384b50d5217dc4af8b2d02450326040840112a602ea041c053178600ca040c5ad019220fc040879f017615941d1839508521714422890311c6168c20582cd0b3e20f406784cd010620ec3dd8b6b065a1e02067c4b50d4e07aa040c76301020e8c0908b210b4200440838a2f0d0219ec32186eb019e034e2d182cc819f20fc2b285ad050207c42d889470a0e1e04110883881932d1400840bb907e02ce2ed87e080a730fc3f98269018a0e8c2d0891b154a27d40b88819000e20ec4a481d10d121acc5648052815f136406d865111c6001c08887ba810716b404182210f01020e04184cd00fd020e3b187f3006a132c0c483a302421be4037883b165a041c41483950bb61f841288b0d0b1e19442cf82b9012e00b441e879f1122020c27c824303461bac08a84770b61020e196878101b61fcc48d876307460484214839500de19ec04183a90f7622444828097156502ae10c8645019502863cd881f10421edc3be881d031e07e202cc4f712f626443508399073e0e8445286b9121e058c10f8058801b) (q (ReplayFast.packedGroup 6 0x16e3cf883f1072024c0a28a0912fd014601e800d066200c401783f9012a0b34590859f11e2163c498822f01da2b4c02385d918522c043cf40478f4e026442e403d806200bc26688e90ca2006401e89c30b0602e201ec00d066200bc01884cd018623a445c83d7154a08bc3288019012a1e4c196835b02be2cb401e82cd00a2191c023800100a6229a028c00d066200bc01884cd018623a445c83d7154a08bc3288019012a1e4c196835b02be2cb401e8011059a161455f801d0b2e0054072807e808f025416686470c92000437880150b32165c016896d006500f63cd80f7017e1d542c18c3912c500be596802e806f00dc56a8014806f02cc407402f805e00dc01e8ad5002a165c017803d101e023c01b403d8b0a014400e8597007a005401b85d90022011c5244051812a0b340288019055600f401b85cf054d01460088037088216d401e800d066200c402885990ca212bc2e788210732028a028c083006d011e0068095059a1e9c4108001015d00f601883f9117e00c44d28037008e00cc59b8019002211041fc800d066200f40c3809b0106025416682ab0b32163c016822f042616e2023c3f9077200341988031117e006402585971492005201bc02f001a0cc40188585006e0ee4403883b07f2011c00e804b117e0062023c3f90062014445f804680a326940184047812a0b3400c82ab107615e41fc8bb70f3e003419880310ec600f40488235030e0ebc04d807904320654323864b00021acc00a8599174900de0088037005e003401880950b0a201c41d8bb7103220f44d283990afe0c443b183e7007e08dc00e883f0aee165c0c9403f9076003425d883e806f00bc008800d0062025416688070f3e20ec40c8599134a0e6400a8763000e00041f38685129100be008800d012a0b340048395002a00bc41f879f107612ec01b88190afe0c445e980f8806f00340048015005e20fc41d84bb012a2edc3cf8031074601bc008839506620b3448d81210ec6224406480330af20d9441c832d0b321e0401f883d006a090c128846f177628fc30b86af0196248c59c402f801200542cb8009002a00cc2cc85cf074601bc0088395012a0b3442a802b003e1e9c42e8bcb0ced00962e7884a801b0034033401b81b20832006c01b001a003e2cb80a6801b006c00680d7065a00c2006c01b001e0da4006802f138200dc5968171006601bc01880510162229c0238025052a0a5c5858045053a01642cc8967005a2b8202cc095059a07c448b8bb6808b00c4128822700ba262a012c03104a201142cc85b3004a26f403182b700d101162398b0b008a04ea023c3df165a05c4008803104a20894114829d0136011c02c8a830616327a02ccb2d0d0a1a1c33c86f1078230bc0154047965a00440378095059a200c044879903e2020201bc03106d20542017c03104a22bfa007c01b001a003c26980190066006c0188095059a2cb405888f10116162c0b888a70216173c49d876302a61e02007c00d00620144058800f0b32259a007cb2d114e05c40198095059a006415581f5138601bc3478ae10d0a02344f5400d806200bc50b8b2d002200cc59b801907fa01bc035890313920e5400785cf0f3e1e0441c8145001a20ea007c00f0f4d00be1fe88bf0061006e018801b00ce100c01b805b1206285c019802f002a171c02c402f8062285c0198403012a0b34596859902f2011c4d2858f117e017c0088059045e00643c98b37088201cc1c285cf005e1e2202dcaa9006e00cc2018031177e240c04a87cf00620b342cc89a5117e01ac0504037880600c445f89a51206006461888b11552162c257803710321e6c410875f0efa206c073881d1376059c0a285d9018e00544bd8599103d00de20180310b1612bc2c7822f155222c46188903012a22fc3c98019134a1684008859f005a01cc01b87891096016c3d34037880600c445f80190b4200444d28903012a1e4c61888b11552163c117859f00e616044b3802d0b1612bc16680770dea040c3c1878709ee02dc172833f12d2297c1e986a107420e7c04d88a50d7221f410c8b33043e0aa401b40b7880600c461889030ee622c43c188bf0032168400889a5012a1e4c554858f045e167c0398581005a162c25782cd01f60ed41c68307121e165c3578001002901de2018031117e00642d08011134a240c04a8793186222c4554858f045e167c0398967005a162c25789730d5e1a8c05b897e80e700b404a82cd0dfa215442387670f461e1442981450ad625ec35086ab0d72190c1b988991422081c4a8835506a206b403b406780ce038c3f9406798ee00ca00dc01b0fe62aa420180310772163c128826704ba09a400c89bb1162162c25780590b4200441cc883f10761e0441c8093165e1e7c3b1810d028a031c2cc86570029016601884030b1e094404a825d0f260064133822f012a0b3401982ab107e20ec3c08c05034e03e200dc0310036016420188be80b3033405987fa807315ec05e401b8062269400c8031012a0b342c280730072035420180f30b5a2cb42cc80671206163c00d8aa9045e017c02c82ab0179016600880190b06025416681f507720a9c13b83ef04e21d4c379876500b21d9a079c4030062025416683b9002a2bac2d08011120603962ec80a881ab00640398095059a00a42c2877901aa1d6c59680110732) (ReplayFast.packedGroup 5 0xe006831107ce00c400083b90b2e005400389490d121acc2bf868511c612bc2d080110d16003c21184150006027404a82cd082e03ac5468b0f047e071c1ba804e801f00c400083b90b2e005400388e3095e00343c0832d1072119c010400b801a0f9c249800b007e16d40068aeb070a2cb40138010801716d42bf800d005228c43438aeb070a1bc45a74009801200c4000825d001a01240538b2d11c6240c149891b02e212bc1eb800f0066002c00d84d5002602d42338bf88027003c0198013002d006e0188001014e0a4c481800904ba006c1a440138012029c018800104ba0372004c031000209740058009002a02b4009832d026d004e0058009002a165c0198013002f009441c4013800200c40058009002a238c0198b2d00220e540068331095e0a4c090825d016a11a41c2400b806e201a000c00d0662000400f80310072246c0908b2d002200bc478800b006601bc04a82cd00b203b44e48395007a16642668aa50ca208bc00c8013055615f444d8023025204d411e84ab037e0c1c00b8441089a113c078815d0df22244052803500da02ac173809f01d1005e017800d0662000400580330062007c4788b2d002200e448d8059139200f426686510026008c094889b027200642be8095059a0aac552822f0b3200b41ca80ed024201bc2dc86f10dde19ec31e868b115600ac1e780170b9e0e5c03d879e807b0e5460785cf008220e201cc02f0062007c4788b2d001600cc000800d06620254166817106b200f400c89c305560a9c2e7879f107200e43c0403d805e00c400f88f1001a0cc40008359165a05c40058033117e102c024805b103220e43c0857b0f3e00e604a82cd03e2264407c401f95d6002e029809700032cb401e858500022bec08c80930b9e02f2000c03d005e00c4478800d066224c4008800b012a0b3400088bf07ae017401680391042074438087a70f12212c021885d0732090c0f8804708d200542cb8033003e314c5708957177618440408309061a0ab437786390d7a05a409f84f3020100e602d803880bb166406f405b8b0a17640684039806200bc47889a5001600f404a82cd0b0a1e7c5db881910721e043b1883d0732090c580899100720052000c03d005e00c4478800d066224c4008800b012a0b3400c80010b32016c01982ab0109016e00885970003006401889a50016003404a82cd002a019400380a9073217643cf876300020f9c54d405181de0b5a005c03107f2014400a88bf0032165c019857d012a0b34155800d066200f44d2807900ea163c117879302f224c42cc802d165a0044076805b070a173c22085b910961bbc234800b0f4d))) (q (ReplayFast.packedGroup 4 0x2d0c18740178002002400180d3006209740a540138002000c0388030801f0004001803104ba2a940188001001220f400388190006034c3b1883f005a20e40078019001723c4005400f965a00441cc800d07ce001404a82cd019e31b44b1400b965a000400480950006034c003803104ba03040078b510b56013446c82b913c62b9c08480508007000c41d8855001602cc00a400b80062922003c031000224040044005801200c4000825d11a2001c0298b2d114d000e002800d0662000c0c484930026137c00b801500620004004825d11a20192002c00d0662000c0c484930026137c00b8015001612fc01880010b0a0ee41f3857f000e006c00e815900220e64002894900321a24560859f0d66057c03e803a8037003419880030312124c00984df17ba005e00482110001004e01888e30001000e001800b801600cc0e88031001226942e78762801707440188009134a165c04387628007000c009800b07320382009c0310002002412e85a10022165c1cc88d11839000e062849300620004004825d001a0cc4001801311c6012c46880190efa2b0415c819b15ee0112009c003001700cc0188001001209744688c268007031404a82cd000600cc00582ab00322bac007c0310002015447140038002165c00a800f0006119c5698a5100ad) (q (ReplayFast.packedGroup 1 0x2f72000c0030062004c00580030002237c00c80130002002404a800301a6001c0068331001e036c5968011000a0b3400b80150bb20744410885d1096) (ReplayFast.packedGroup 0 0x1800100c1000e36c80018b0a000405d80010b32))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1874031 : (runProg 6 (evenMask 217) (s1874031,get4 s1874031 0) p1874031).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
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
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1602 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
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
  intro h64 h112 h120 h122 h123 h125
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1874031 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4112,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1289,Z2259,Z3375⟩,⟨Z437,Z1488,Z2564,Z3715⟩,⟨(R u7 Z694 7),Z1741,Z2760,(R Z3931 u120 120)⟩,⟨Z942,(R u71 Z1994 71),(R u57 Z3014 57),(R Z4040 u112 112)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4128 u120 120),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1356,Z2331,Z3469⟩,⟨Z478,Z1538,Z2627,Z3775⟩,⟨Z771,Z1778,Z2807,Z3961⟩,⟨Z998,(R u57 Z2083 57),(R u125 (R u121 Z3143 121) 125),Z4056⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4144 u112 112),(R u70 Z277 70),(R u70 Z277 70)⟩,Z1387,Z2385,Z3569⟩,⟨Z522,Z1578,Z2658,Z3823⟩,⟨Z856,Z1830,Z2869,(R Z4000 u112 112)⟩,⟨(R u7 Z1113 7),Z2194,(R (R Z3262 u123 123) u128 128),Z4072⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4160,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1416,Z2450,Z3644⟩,⟨Z577,(R u65 Z1670 65),Z2700,Z3866⟩,⟨Z900,(R u6 Z1915 6),(R u57 Z2950 57),Z4023⟩,⟨Z1176,Z2228,(R u64 Z3283 64),(R Z4094 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4116,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1312,Z2269,Z3384⟩,⟨Z453,Z1508,Z2586,Z3721⟩,⟨(R u71 Z717 71),Z1748,Z2766,Z3935⟩,⟨Z951,Z2016,Z3098,(R Z4044 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4132 u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1372 u89 89) u123 123),Z2335,Z3501⟩,⟨Z490,Z1546,(R (R Z2642 u113 113) u123 123),Z3782⟩,⟨Z792,Z1789,Z2818,Z3967⟩,⟨Z1013,Z2140,(R u125 (R u121 Z3150 121) 125),Z4060⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4148,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1403,Z2394,Z3575⟩,⟨Z550,(R u64 Z1602 64),Z2665,Z3829⟩,⟨Z866,Z1849,(R u57 Z2917 57),Z4009⟩,⟨(R u7 Z1130 7),Z2203,(R u64 Z3269 64),Z4076⟩⟩,⟨⟨⟨Z368,(R Z4164 u120 120),Z368,Z368⟩,Z1420,(R u57 Z2493 57),Z3654⟩,⟨Z593,Z1696,Z2712,Z3875⟩,⟨Z913,(R u70 Z1947 70),(R u57 Z2954 57),Z4027⟩,⟨Z1200,Z2234,Z3319,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4120,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1320 u89 89) u122 122),Z2281,Z3401⟩,⟨Z463,Z1519,(R (R Z2592 u113 113) u122 122),Z3735⟩,⟨(R u71 Z730 71),Z1754,Z2787,Z3943⟩,⟨Z975,(R (R Z2061 u112 112) u120 120),(R (R Z3102 u122 122) u123 123),Z4048⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4136 u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1376,Z2346,Z3512⟩,⟨Z503,Z1553,Z2648,Z3787⟩,⟨(R u1 Z806 1),Z1799,Z2831,Z3973⟩,⟨(R u6 Z1069 6),(R (R Z2164 u105 105) u122 122),(R Z3183 u61 61),Z4064⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4152,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1408,Z2401,Z3589⟩,⟨Z554,(R Z1635 u128 128),Z2677,Z3837⟩,⟨Z882,Z1860,(R u57 Z2922 57),Z4014⟩,⟨(R u71 Z1150 71),(R (R Z2219 u105 105) u123 123),(R u64 Z3273 64),(R Z4082 u112 112)⟩⟩,⟨⟨Z391,Z1436,(R u57 Z2502 57),Z3665⟩,⟨(R u6 Z638 6),Z1710,(R Z2725 u61 61),Z3883⟩,⟨Z925,(R u7 Z1962 7),(R u57 Z3000 57),Z4031⟩,⟨(R u57 Z1223 57),Z2238,Z3328,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4124 u112 112),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1345,(R Z2300 u61 61),Z3433⟩,⟨Z472,Z1525,Z2617,Z3760⟩,⟨Z746,Z1773,(R Z2800 u120 120),Z3953⟩,⟨Z979,(R u57 Z2076 57),(R u125 (R u121 Z3136 121) 125),Z4052⟩⟩,⟨⟨⟨Z188,(R Z4140 u112 112),Z188,Z188⟩,Z1381,(R Z2379 u112 112),Z3563⟩,⟨Z510,Z1567,Z2652,Z3801⟩,⟨Z845,Z1823,(R Z2856 u120 120),Z3977⟩,⟨(R u70 Z1100 70),Z2170,(R Z3237 u61 61),Z4068⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4156,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1412,(R Z2432 u112 112),Z3620⟩,⟨Z566,(R Z1639 u128 128),Z2687,Z3847⟩,⟨Z894,Z1879,(R (R u57 Z2929 57) u61 61),Z4019⟩,⟨(R u71 Z1156 71),Z2224,(R u64 Z3278 64),Z4088⟩⟩,⟨⟨Z425,Z1481,Z2541,Z3708⟩,⟨(R u70 Z676 70),Z1724,Z2755,(R Z3923 u112 112)⟩,⟨Z931,(R u7 Z1977 7),(R u57 Z3010 57),Z4036⟩,⟨(R u57 Z1234 57),Z2252,Z3339,Z4108⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4113,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1291,Z2263,Z3378⟩,⟨Z440,Z1490,Z2565,Z3716⟩,⟨(R u7 Z697 7),Z1742,Z2761,(R Z3932 u120 120)⟩,⟨Z945,(R u71 Z2002 71),(R u57 Z3015 57),Z4041⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4129,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1365,Z2332,Z3479⟩,⟨Z480,Z1539,Z2630,Z3776⟩,⟨Z777,Z1780,Z2808,(R Z3963 u112 112)⟩,⟨Z1001,Z2117,(R u125 (R u121 Z3144 121) 125),Z4057⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4145 u112 112),(R u70 Z278 70),(R u70 Z278 70)⟩,Z1389,Z2386,Z3570⟩,⟨Z526,Z1579,Z2659,Z3824⟩,⟨Z858,Z1836,Z2882,Z4005⟩,⟨(R u7 Z1118 7),Z2195,(R u64 Z3265 64),(R Z4073 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4161,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1417,(R u64 Z2451 64),Z3645⟩,⟨Z578,(R (R Z1687 u105 105) u113 113),Z2701,Z3868⟩,⟨Z902,(R u70 Z1935 70),(R u57 Z2951 57),(R Z4024 u112 112)⟩,⟨Z1181,Z2229,(R u64 Z3284 64),Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4117,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1317 u89 89) u122 122),(R Z2271 u112 112),Z3385⟩,⟨Z457,Z1511,(R (R Z2588 u113 113) u122 122),Z3722⟩,⟨(R u71 Z720 71),Z1749,Z2767,Z3936⟩,⟨Z952,Z2028,(R (R (R Z3099 u122 122) u123 123) u128 128),Z4045⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4133,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1373 u123 123),Z2336,Z3508⟩,⟨Z493,Z1547,(R (R Z2644 u113 113) u123 123),Z3783⟩,⟨(R u1 Z798 1),Z1794,Z2819,Z3969⟩,⟨Z1019,Z2141,(R u125 Z3155 125),Z4061⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4149 u120 120),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1404,Z2395,Z3577⟩,⟨Z551,Z1619,Z2666,Z3830⟩,⟨Z873,Z1850,(R u57 Z2918 57),Z4011⟩,⟨(R u71 Z1142 71),Z2205,(R u64 Z3270 64),Z4077⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4165,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1421,(R u57 Z2496 57),Z3656⟩,⟨Z596,Z1704,Z2716,Z3876⟩,⟨Z916,(R u70 Z1949 70),(R u57 Z2955 57),(R Z4028 u120 120)⟩,⟨(R Z1212 u120 120),Z2235,Z3320,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4121,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1321 u122 122),Z2285,Z3407⟩,⟨Z466,Z1520,Z2594,Z3737⟩,⟨(R u71 Z732 71),Z1760,Z2788,Z3945⟩,⟨Z976,(R u57 Z2067 57),(R (R Z3103 u123 123) u128 128),Z4049⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4137,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1377,Z2372,Z3514⟩,⟨Z504,Z1561,Z2649,Z3789⟩,⟨Z814,Z1800,Z2849,Z3974⟩,⟨(R u70 Z1095 70),(R (R Z2166 u105 105) u122 122),(R (R Z3210 u122 122) u128 128),Z4065⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4153,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1409,Z2425,Z3591⟩,⟨Z557,(R Z1636 u128 128),Z2681,Z3839⟩,⟨Z886,Z1866,(R u57 Z2926 57),Z4015⟩,⟨(R u71 Z1152 71),(R (R Z2220 u105 105) u123 123),(R u64 Z3274 64),Z4085⟩⟩,⟨⟨(R u65 Z396 65),(R Z1450 u61 61),(R u57 Z2503 57),Z3689⟩,⟨(R u70 Z670 70),Z1716,(R Z2726 u61 61),Z3903⟩,⟨Z926,(R u7 Z1965 7),(R u57 Z3001 57),Z4032⟩,⟨(R u57 Z1226 57),Z2239,Z3331,(R Z4105 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4125,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1346,(R u125 Z2305 125),Z3436⟩,⟨Z474,Z1526,Z2618,Z3761⟩,⟨Z751,Z1774,(R Z2801 u120 120),Z3955⟩,⟨Z984,(R u57 Z2078 57),(R u125 (R u121 Z3137 121) 125),Z4053⟩⟩,⟨⟨⟨Z189,(R Z4141 u112 112),Z189,Z189⟩,Z1383,Z2382,Z3564⟩,⟨Z516,Z1569,Z2653,Z3803⟩,⟨Z847,Z1824,(R u64 Z2861 64),Z3978⟩,⟨(R u70 Z1102 70),Z2191,(R u125 Z3251 125),(R Z4069 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4157,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1413,(R Z2433 u112 112),Z3632⟩,⟨Z567,Z1640,Z2688,Z3854⟩,⟨Z896,Z1890,(R u57 Z2947 57),Z4020⟩,⟨Z1163,Z2225,(R u64 Z3279 64),Z4089⟩⟩,⟨⟨Z431,Z1482,Z2561,Z3710⟩,⟨(R u70 Z677 70),Z1727,Z2756,(R Z3924 u112 112)⟩,⟨Z933,(R u71 Z1988 71),(R u57 Z3011 57),Z4037⟩,⟨(R u57 Z1235 57),Z2253,Z3341,(R Z4109 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4114,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1292,Z2264,Z3380⟩,⟨Z450,Z1491,Z2567,Z3718⟩,⟨(R u7 Z700 7),Z1744,Z2762,Z3933⟩,⟨Z947,(R u71 Z2003 71),Z3052,Z4042⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4130,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1370 u89 89) u123 123),Z2333,Z3491⟩,⟨Z481,Z1541,Z2639,Z3778⟩,⟨(R Z787 u112 112),Z1784,Z2811,(R Z3964 u112 112)⟩,⟨Z1002,Z2137,(R u125 (R u121 Z3148 121) 125),Z4058⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4146 u112 112),(R u70 Z279 70),(R u70 Z279 70)⟩,Z1392,Z2388,Z3572⟩,⟨Z527,Z1586,Z2660,Z3827⟩,⟨Z860,Z1847,(R u57 Z2914 57),(R Z4007 u120 120)⟩,⟨(R u7 Z1127 7),Z2196,(R u64 Z3266 64),Z4074⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4162 u120 120),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1418,Z2457,Z3652⟩,⟨Z579,Z1693,Z2703,Z3873⟩,⟨Z905,(R u70 Z1941 70),(R u57 Z2952 57),Z4025⟩,⟨Z1187,Z2230,Z3317,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4118,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1318 u89 89) u122 122),(R Z2274 u112 112),Z3388⟩,⟨Z459,Z1514,(R (R Z2589 u113 113) u122 122),Z3724⟩,⟨(R u71 Z721 71),Z1751,Z2770,Z3937⟩,⟨Z973,Z2035,(R (R (R Z3100 u122 122) u123 123) u128 128),Z4046⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4134,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1374 u89 89) u123 123),Z2340,Z3509⟩,⟨Z500,Z1549,(R (R Z2646 u113 113) u123 123),Z3784⟩,⟨(R u1 Z802 1),Z1795,Z2820,(R Z3971 u120 120)⟩,⟨Z1022,Z2158,Z3158,Z4062⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4150,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1405,Z2396,Z3578⟩,⟨Z552,Z1621,Z2675,Z3833⟩,⟨Z875,Z1851,(R u57 Z2920 57),Z4012⟩,⟨(R u71 Z1144 71),Z2214,(R u64 Z3271 64),Z4079⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4166,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1422,(R u57 Z2497 57),Z3658⟩,⟨Z599,Z1705,(R Z2721 u61 61),Z3881⟩,⟨Z919,(R u70 Z1950 70),(R u57 Z2956 57),Z4029⟩,⟨(R Z1213 u120 120),Z2236,Z3321,Z4102⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4122,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1322,(R Z2297 u61 61),Z3422⟩,⟨Z468,Z1522,Z2615,Z3738⟩,⟨Z739,Z1768,Z2796,Z3947⟩,⟨Z977,(R u57 Z2070 57),(R (R Z3104 u122 122) u128 128),Z4050⟩⟩,⟨⟨⟨Z161,Z4138,Z161,Z161⟩,Z1378,Z2374,Z3515⟩,⟨Z506,Z1565,Z2650,Z3791⟩,⟨(R u65 Z821 65),Z1820,Z2850,Z3975⟩,⟨(R u70 Z1097 70),(R (R Z2167 u105 105) u122 122),Z3211,Z4066⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4154 u120 120),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1410,Z2427,Z3593⟩,⟨Z562,(R Z1637 u128 128),Z2682,Z3840⟩,⟨Z889,Z1869,(R u57 Z2927 57),Z4016⟩,⟨(R u71 Z1153 71),(R (R Z2222 u105 105) u123 123),(R u64 Z3275 64),(R Z4086 u120 120)⟩⟩,⟨⟨Z421,(R Z1451 u61 61),(R u57 Z2505 57),Z3696⟩,⟨(R u70 Z673 70),Z1718,Z2753,Z3905⟩,⟨Z928,(R u7 Z1974 7),(R u57 Z3002 57),Z4033⟩,⟨(R u57 Z1229 57),Z2241,Z3335,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4126,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1347,Z2329,Z3437⟩,⟨Z475,Z1534,Z2619,Z3763⟩,⟨Z758,Z1775,(R Z2802 u120 120),Z3957⟩,⟨Z986,(R u57 Z2080 57),(R u125 (R u121 Z3138 121) 125),Z4054⟩⟩,⟨⟨⟨Z190,(R Z4142 u112 112),Z190,Z190⟩,Z1385,Z2383,Z3566⟩,⟨Z519,Z1570,Z2654,Z3805⟩,⟨Z849,Z1825,Z2862,Z3993⟩,⟨(R u70 Z1103 70),Z2192,(R u125 Z3252 125),Z4070⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4158 u120 120),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1414,(R u64 Z2438 64),Z3637⟩,⟨Z569,(R u1 Z1644 1),Z2693,Z3859⟩,⟨Z897,Z1905,(R u57 Z2948 57),Z4021⟩,⟨Z1170,Z2226,(R u64 Z3280 64),Z4090⟩⟩,⟨⟨Z433,Z1486,Z2562,Z3712⟩,⟨(R u70 Z679 70),Z1733,Z2758,Z3927⟩,⟨Z937,(R u71 Z1991 71),(R u57 Z3012 57),Z4038⟩,⟨Z1269,Z2257,Z3372,Z4110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z4115 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1293,Z2265,Z3382⟩,⟨Z451,Z1494,Z2583,Z3719⟩,⟨(R u7 Z703 7),Z1746,Z2764,Z3934⟩,⟨Z950,(R u71 Z2004 71),Z3076,Z4043⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4131,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1371 u89 89) u123 123),Z2334,Z3498⟩,⟨Z484,Z1545,(R (R Z2641 u113 113) u123 123),Z3780⟩,⟨(R Z789 u112 112),Z1786,Z2817,Z3965⟩,⟨Z1003,Z2138,(R u125 (R u121 Z3149 121) 125),(R Z4059 u120 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4147,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1402,Z2389,Z3574⟩,⟨Z529,Z1587,Z2663,Z3828⟩,⟨Z863,Z1848,(R u57 Z2916 57),(R Z4008 u120 120)⟩,⟨(R u7 Z1129 7),Z2201,(R u64 Z3267 64),Z4075⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4163 u120 120),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1419,(R u57 Z2490 57),Z3653⟩,⟨Z590,Z1695,Z2704,Z3874⟩,⟨Z907,(R u70 Z1944 70),(R u57 Z2953 57),Z4026⟩,⟨Z1194,Z2232,Z3318,(R Z4098 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4119 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1319 u89 89) u122 122),Z2276,Z3390⟩,⟨Z460,Z1518,(R (R Z2591 u113 113) u122 122),Z3733⟩,⟨(R u71 Z729 71),Z1752,Z2784,Z3938⟩,⟨Z974,Z2038,(R (R (R Z3101 u122 122) u123 123) u128 128),Z4047⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4135,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1375,Z2341,Z3510⟩,⟨Z501,Z1550,Z2647,Z3786⟩,⟨(R u1 Z804 1),Z1798,Z2821,(R Z3972 u120 120)⟩,⟨(R u6 Z1063 6),Z2161,(R u64 Z3173 64),Z4063⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4151,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1406,Z2398,Z3579⟩,⟨Z553,Z1634,Z2676,Z3835⟩,⟨Z880,Z1852,(R u57 Z2921 57),Z4013⟩,⟨(R u71 Z1146 71),(R (R Z2217 u105 105) u123 123),(R u64 Z3272 64),Z4080⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4167,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1428,(R u57 Z2499 57),Z3660⟩,⟨Z633,Z1707,(R Z2722 u61 61),Z3882⟩,⟨Z924,(R u70 Z1951 70),Z2972,Z4030⟩,⟨(R u57 Z1220 57),Z2237,Z3327,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4123,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1344,(R Z2299 u61 61),Z3432⟩,⟨Z469,Z1523,Z2616,Z3756⟩,⟨Z745,Z1772,Z2797,Z3949⟩,⟨Z978,(R u57 Z2072 57),(R u125 (R u121 Z3132 121) 125),Z4051⟩⟩,⟨⟨⟨Z187,Z4139,Z187,Z187⟩,Z1380,(R Z2377 u112 112),Z3545⟩,⟨Z507,Z1566,Z2651,Z3792⟩,⟨(R (R Z840 u89 89) u113 113),Z1821,(R Z2855 u120 120),Z3976⟩,⟨(R u70 Z1099 70),(R (R Z2168 u105 105) u122 122),(R u64 Z3216 64),Z4067⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4155,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1411,(R Z2430 u112 112),Z3613⟩,⟨Z565,(R Z1638 u128 128),Z2683,Z3841⟩,⟨Z892,(R Z1875 u5 5),(R u57 Z2928 57),Z4017⟩,⟨(R u71 Z1155 71),Z2223,(R u64 Z3276 64),Z4087⟩⟩,⟨⟨Z424,(R Z1453 u61 61),Z2511,Z3707⟩,⟨(R u70 Z674 70),Z1720,Z2754,Z3917⟩,⟨Z929,(R u7 Z1976 7),(R u57 Z3003 57),Z4035⟩,⟨(R u57 Z1231 57),Z2243,Z3337,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4127,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1354,Z2330,Z3439⟩,⟨Z477,Z1535,Z2626,Z3774⟩,⟨Z760,Z1777,Z2806,Z3959⟩,⟨Z990,(R u57 Z2081 57),(R u125 (R u121 Z3142 121) 125),(R Z4055 u112 112)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z4143 u112 112) u120 120),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1386,Z2384,Z3568⟩,⟨Z521,Z1572,Z2657,Z3806⟩,⟨Z854,Z1828,(R u64 Z2868 64),(R Z3999 u112 112)⟩,⟨Z1110,Z2193,(R u125 Z3253 125),Z4071⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4159,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1415,(R u64 Z2449 64),Z3641⟩,⟨Z574,(R u1 Z1647 1),(R Z2696 u120 120),Z3861⟩,⟨Z898,(R u6 Z1912 6),(R u57 Z2949 57),Z4022⟩,⟨Z1174,Z2227,(R u64 Z3281 64),Z4091⟩⟩,⟨⟨Z434,Z1487,Z2563,Z3713⟩,⟨Z686,Z1736,Z2759,Z3929⟩,⟨Z939,(R u71 Z1993 71),(R u57 Z3013 57),Z4039⟩,⟨Z1274,Z2258,Z3373,Z4111⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1874031 ok1874031)
