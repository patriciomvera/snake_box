import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s1831331 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 16040714443) (lf 3449251) (lf 141841429446674)) (node (lf 1008894837821505688) (lf 129757943210148) (lf 123157785346106) (lf 1008894837821505688)) (node (lf 1450033) (lf 1076488969238724782) (lf 1450033) (lf 1450033)) (node (lf 106115557138589) (lf 3244301) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 1695919) (lf 103367511405016791359471638) (lf 117657945423896) (lf 1695919)) (node (lf 1026919682631049378) (lf 62129454227529) (lf 125357748158536) (lf 1026919682631049378)) (node (lf 103915996881045) (lf 811091) (lf 103915996881045) (lf 103915996881045)) (node (lf 864796144299327646) (lf 3375413) (lf 864796144299327646) (lf 864796144299327646))) (node (node (lf 118209782161559) (lf 52233044189259) (lf 128654135607336) (lf 118209782161559)) (node (lf 89464347826477860678565896) (lf 15638012073) (lf 128657222615126) (lf 89464347826477860678565896)) (node (lf 31339772813353) (lf 15571026104) (lf 31339772813353) (lf 31339772813353)) (node (lf 47834058006599) (lf 3408201) (lf 47834058006599) (lf 47834058006599))) (node (node (lf 10805813397) (lf 123710025162911) (lf 105565330604086) (lf 10805813397)) (node (lf 11879686309) (lf 132507057823917) (lf 131957099724906) (lf 11879686309)) (node (lf 12953526441) (lf 1024065) (lf 12953526441) (lf 12953526441)) (node (lf 8560262142083443769480) (lf 3359079) (lf 8560262142083443769480) (lf 8560262142083443769480)))) (node (node (node (lf 13020446866) (lf 53331750412361) (lf 3359103) (lf 13020446866)) (node (lf 11476967587) (lf 108203214755541699262988326) (lf 138550948364346) (lf 11476967587)) (node (lf 864788446912544936) (lf 132507192074449) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 139100905971885) (lf 3326223) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 84672462880915) (lf 1777753) (lf 128653061865496) (lf 84672462880915)) (node (lf 56628003282983) (lf 15638257893) (lf 1753174) (lf 56628003282983)) (node (lf 103366241058964) (lf 8389566565) (lf 103366241058964) (lf 103366241058964)) (node (lf 106115557171377) (lf 3359031) (lf 106115557171377) (lf 106115557171377))) (node (node (lf 963857191877664914) (lf 139103322218701) (lf 102266661453876) (lf 963857191877664914)) (node (lf 101716705222821) (lf 1071986469458493610) (lf 125358956118106) (lf 101716705222821)) (node (lf 31339772715033) (lf 2072795) (lf 31339772715033) (lf 31339772715033)) (node (lf 127008023060679) (lf 3408215) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 14832345237) (lf 123709622460577) (lf 119858981978166) (lf 14832345237)) (node (lf 15906349229) (lf 139104127590573) (lf 15906349229) (lf 15906349229)) (node (lf 34638710399019) (lf 7584096321) (lf 34638710399019) (lf 34638710399019)) (node (lf 1053955576194228418) (lf 3506535) (lf 1053955576194228418) (lf 1053955576194228418)))) (node (node (node (lf 147339658756124) (lf 6107619411) (lf 3473791) (lf 147339658756124)) (node (lf 55528357437477) (lf 130857454854310) (lf 125357211287616) (lf 55528357437477)) (node (lf 3557187603) (lf 8892402629997261095088) (lf 3557187603) (lf 3557187603)) (node (lf 1564735) (lf 3375401) (lf 1564735) (lf 1564735))) (node (node (lf 99516339626131) (lf 15101272279) (lf 102265856147496) (lf 99516339626131)) (node (lf 127005338427555) (lf 15638257865) (lf 1884262) (lf 127005338427555)) (node (lf 93696104703966975552176150) (lf 974935) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 869298094524989600) (lf 3506487) (lf 869298094524989600) (lf 869298094524989600))) (node (node (lf 119307280507029) (lf 53332690034775) (lf 117659824472116) (lf 119307280507029)) (node (lf 8560118009301034123400) (lf 59930565189677) (lf 128657893703776) (lf 8560118009301034123400)) (node (lf 12416639157) (lf 1794235) (lf 12416639157) (lf 12416639157)) (node (lf 1035945575865442498) (lf 3539287) (lf 1035945575865442498) (lf 1035945575865442498))) (node (node (lf 12819095703) (lf 6913040483) (lf 128655075131446) (lf 12819095703)) (node (lf 7449468967) (lf 7584211051) (lf 7449468967) (lf 7449468967)) (node (lf 1548349) (lf 3227907) (lf 1548349) (lf 1548349)) (node (lf 14832738501) (lf 3342701) (lf 14832738501) (lf 14832738501)))) (node (node (node (lf 13691617436) (lf 1761367) (lf 102264782405656) (lf 13691617436)) (node (lf 125906229469349) (lf 57731273498665) (lf 138551351017536) (lf 125906229469349)) (node (lf 93091568025198314593337364) (lf 958563) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 4228341815) (lf 3522857) (lf 4228341815) (lf 4228341815))) (node (node (lf 47830433718291) (lf 15101272265) (lf 117659019165736) (lf 47830433718291)) (node (lf 1035927981531652258) (lf 15638241481) (lf 119861129461846) (lf 1035927981531652258)) (node (lf 104465954168982) (lf 7986667575) (lf 104465954168982) (lf 104465954168982)) (node (lf 125907840344261) (lf 3350935) (lf 125907840344261) (lf 125907840344261))) (node (node (lf 50031738724379) (lf 6376087583) (lf 126455917625396) (lf 50031738724379)) (node (lf 837765199746654370) (lf 132507057873125) (lf 128658162139236) (lf 837765199746654370)) (node (lf 12416639129) (lf 909375) (lf 12416639129) (lf 12416639129)) (node (lf 99135754527527676485877768) (lf 3391845) (lf 99135754527527676485877768) (lf 99135754527527676485877768))) (node (node (lf 123705863954589) (lf 1876069) (lf 109963645616186) (lf 123705863954589)) (node (lf 16040468655) (lf 7449927727) (lf 16040468655) (lf 16040468655)) (node (lf 68723570860085) (lf 3547567) (lf 68723570860085) (lf 68723570860085)) (node (lf 14027448519) (lf 3473779) (lf 14027448519) (lf 14027448519))))) (node (node (node (node (lf 1335443) (lf 14966972615) (lf 3187075) (lf 1335443)) (node (lf 2885984291) (lf 127558718357668) (lf 125356808634426) (lf 2885984291)) (node (lf 11216124835161333678124) (lf 1974385) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 139101174472885) (lf 3326221) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 13825851550) (lf 103367511432038939215052822) (lf 123155503644696) (lf 13825851550)) (node (lf 1368103) (lf 62129454227497) (lf 126457259802696) (lf 1368103)) (node (lf 103366442524836) (lf 811059) (lf 103366442524836) (lf 103366442524836)) (node (lf 1581121) (lf 3391797) (lf 1581121) (lf 1581121))) (node (node (lf 118208171532435) (lf 52232909905995) (lf 131952670539816) (lf 118208171532435)) (node (lf 97318121824421) (lf 8855486620552901755048) (lf 131955757547606) (lf 97318121824421)) (node (lf 31339772813337) (lf 15571026104) (lf 31339772813337) (lf 31339772813337)) (node (lf 56630151028807) (lf 3424585) (lf 56630151028807) (lf 56630151028807))) (node (node (lf 12684894365) (lf 1843297) (lf 109963377180726) (lf 12684894365)) (node (lf 15906250925) (lf 139104396091597) (lf 138554169589866) (lf 15906250925)) (node (lf 12953526425) (lf 925793) (lf 12953526425) (lf 12953526425)) (node (lf 8560262142083443753096) (lf 3408231) (lf 8560262142083443753096) (lf 8560262142083443753096)))) (node (node (node (lf 40134926082057) (lf 132506252353741) (lf 3383707) (lf 40134926082057)) (node (lf 11476983971) (lf 131407277777063) (lf 1572928) (lf 11476983971)) (node (lf 1080961229026328744) (lf 132507057856689) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 139100905971869) (lf 3408153) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 1220629) (lf 53332287348809) (lf 131951596797976) (lf 1220629)) (node (lf 56628540153895) (lf 128108608659657) (lf 1785946) (lf 56628540153895)) (node (lf 846777897163456660) (lf 8389566517) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 869299194305118384) (lf 3408183) (lf 869299194305118384) (lf 869299194305118384))) (node (node (lf 963870386017198226) (lf 139103322218653) (lf 105565196386356) (lf 963870386017198226)) (node (lf 128104984289445) (lf 62129722712165) (lf 128657491050586) (lf 128104984289445)) (node (lf 35737953542185) (lf 2072763) (lf 35737953542185) (lf 35737953542185)) (node (lf 127008023044291) (lf 3424599) (lf 127008023044291) (lf 127008023044291))) (node (node (lf 4228112407) (lf 1013431976714764496) (lf 123157516910646) (lf 4228112407)) (node (lf 3288719399) (lf 8855504637150434525356) (lf 3288719399) (lf 3288719399)) (node (lf 11584834534455804051498) (lf 3162371) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 13758980293) (lf 3539303) (lf 13758980293) (lf 13758980293)))) (node (node (node (lf 1417373) (lf 5839151171) (lf 92369177608216) (lf 1417373)) (node (lf 55528894308389) (lf 127558852591782) (lf 126456722931776) (lf 55528894308389)) (node (lf 3959873587) (lf 1085498367650955440) (lf 3959873587) (lf 3959873587)) (node (lf 35738356244535) (lf 3408169) (lf 35738356244535) (lf 35738356244535))) (node (node (lf 99516339658901) (lf 123709622509721) (lf 105564391079976) (lf 99516339658901)) (node (lf 127005875298467) (lf 15638257833) (lf 1917034) (lf 127005875298467)) (node (lf 93696104730989123407757334) (lf 974903) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 13356277955) (lf 3522871) (lf 13356277955) (lf 13356277955))) (node (node (lf 119307280490633) (lf 6510338139) (lf 119858847760436) (lf 119307280490633)) (node (lf 8560118009301034107016) (lf 68727060930605) (lf 131956428636256) (lf 8560118009301034107016)) (node (lf 106115288719513) (lf 138554170359994) (lf 106115288719513) (lf 106115288719513)) (node (lf 1646665) (lf 3359067) (lf 1646665) (lf 1646665))) (node (node (lf 14966841503) (lf 7181475939) (lf 131953610063926) (lf 14966841503)) (node (lf 11879702699) (lf 7584211047) (lf 11879702699) (lf 11879702699)) (node (lf 35738222026805) (lf 3350935) (lf 35738222026805) (lf 35738222026805)) (node (lf 15906480325) (lf 3482023) (lf 15906480325) (lf 15906480325)))) (node (node (node (lf 148439304618014) (lf 52232641470487) (lf 105563317338136) (lf 148439304618014)) (node (lf 125906229502117) (lf 62129454243913) (lf 1638472) (lf 125906229502117)) (node (lf 93091568007182266614972436) (lf 958547) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 4228309023) (lf 3178801) (lf 4228309023) (lf 4228309023))) (node (node (lf 30238650343447) (lf 15101272217) (lf 123156577386536) (lf 30238650343447)) (node (lf 89464347826477860678582308) (lf 15638241449) (lf 123159664394326) (lf 89464347826477860678582308)) (node (lf 101167352037526) (lf 1900760) (lf 101167352037526) (lf 101167352037526)) (node (lf 112163609419970) (lf 3547567) (lf 112163609419970) (lf 112163609419970))) (node (node (lf 50031738707987) (lf 6376054863) (lf 128654940913716) (lf 50031738707987)) (node (lf 3288703013) (lf 130307900350669) (lf 128658296356966) (lf 3288703013)) (node (lf 12953526453) (lf 1720439936224313406) (lf 12953526453) (lf 12953526453)) (node (lf 119310502125765) (lf 3424613) (lf 119310502125765) (lf 119310502125765))) (node (node (lf 123708011454621) (lf 107598678076773038304280612) (lf 1523770) (lf 123708011454621)) (node (lf 12819226791) (lf 132507192090855) (lf 12819226791) (lf 12819226791)) (node (lf 103916399665325) (lf 3383707) (lf 103916399665325) (lf 103916399665325)) (node (lf 14966989007) (lf 3506547) (lf 14966989007) (lf 14966989007))))) (node (node (node (node (lf 1597587) (lf 16040714439) (lf 3219847) (lf 1597587)) (node (lf 87650737709102135901454371) (lf 108203214782563847118798918) (lf 126456320278586) (lf 87650737709102135901454371)) (node (lf 132504104607917) (lf 7584194609) (lf 132504104607917) (lf 132504104607917)) (node (lf 139101174472877) (lf 3162383) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 10134659219) (lf 122060287959190) (lf 125354526933016) (lf 10134659219)) (node (lf 30239321546787) (lf 57731139051561) (lf 131954818023496) (lf 30239321546787)) (node (lf 103366442524820) (lf 679987) (lf 103366442524820) (lf 103366442524820)) (node (lf 35738356162593) (lf 3424565) (lf 35738356162593) (lf 35738356162593))) (node (node (lf 118209782145171) (lf 12765570287955625001034) (lf 138549740404776) (lf 118209782145171)) (node (lf 101716168335525) (lf 13355938164705535475786) (lf 138552827412566) (lf 101716168335525)) (node (lf 35737953558569) (lf 15571026104) (lf 35737953558569) (lf 35737953558569)) (node (lf 56630687899719) (lf 3457353) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 14832378013) (lf 123709890961617) (lf 1490998) (lf 14832378013)) (node (lf 12684992677) (lf 139104396091565) (lf 138554572243056) (lf 12684992677)) (node (lf 12416524441) (lf 925761) (lf 12416524441) (lf 12416524441)) (node (lf 58829979639883) (lf 3424615) (lf 58829979639883) (lf 58829979639883)))) (node (node (node (lf 110512261243017) (lf 132506252353737) (lf 3408255) (lf 110512261243017)) (node (lf 1351717) (lf 131407143297191) (lf 117660629778496) (lf 1351717)) (node (lf 3691421747) (lf 1085498367919587536) (lf 3691421747) (lf 3691421747)) (node (lf 7084401006900703232156) (lf 3522841) (lf 7084401006900703232156) (lf 7084401006900703232156))) (node (node (lf 29138736029715) (lf 53332287348761) (lf 98967321215016) (lf 29138736029715)) (node (lf 56628540137507) (lf 128108608659625) (lf 1835104) (lf 56628540137507)) (node (lf 93696104730989123407855654) (lf 7852564533) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 869299194305118368) (lf 3424567) (lf 869299194305118368) (lf 869299194305118368))) (node (node (lf 84628054252196339615170568) (lf 1008927827197264028) (lf 109963242962996) (lf 84628054252196339615170568)) (node (lf 101716705222793) (lf 68726792478821) (lf 125359358771296) (lf 101716705222793)) (node (lf 31339638497305) (lf 1925339) (lf 31339638497305) (lf 31339638497305)) (node (lf 127008023109831) (lf 3473751) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 10805829783) (lf 1013431976714698912) (lf 125356540198966) (lf 10805829783)) (node (lf 4228259887) (lf 1957999) (lf 4228259887) (lf 4228259887)) (node (lf 11584834534455804051482) (lf 3195139) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14027432133) (lf 3359083) (lf 14027432133) (lf 14027432133)))) (node (node (node (lf 1679517) (lf 6107586627) (lf 98966247473176) (lf 1679517)) (node (lf 55528894341157) (lf 1908841) (lf 128655746220096) (lf 55528894341157)) (node (lf 1482805) (lf 1085497268139327664) (lf 1482805) (lf 1482805)) (node (lf 4362592315) (lf 3424553) (lf 4362592315) (lf 4362592315))) (node (node (lf 85772108734610) (lf 14564384969) (lf 109962437656616) (lf 85772108734610)) (node (lf 819750800968704162) (lf 16175145189) (lf 1966192) (lf 819750800968704162)) (node (lf 93696104730988573316399126) (lf 7986798679) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 55530236715075) (lf 3359035) (lf 55530236715075) (lf 55530236715075))) (node (node (lf 7969822190145161576596) (lf 6510338135) (lf 123157382692916) (lf 7969822190145161576596)) (node (lf 58827831894059) (lf 68726792429613) (lf 138553498501216) (lf 58827831894059)) (node (lf 12953526455) (lf 2072701) (lf 12953526455) (lf 12953526455)) (node (lf 40136939708425) (lf 3514795) (lf 40136939708425) (lf 40136939708425))) (node (node (lf 8191210140627843104918) (lf 7181492323) (lf 138550679928886) (lf 8191210140627843104918)) (node (lf 11879702695) (lf 7449960551) (lf 11879702695) (lf 11879702695)) (node (lf 33539064504365) (lf 3482023) (lf 33539064504365) (lf 33539064504365)) (node (lf 5302214727) (lf 3359091) (lf 5302214727) (lf 5302214727)))) (node (node (node (lf 1433759) (lf 103367511432038939215151174) (lf 109961363914776) (lf 1433759)) (node (lf 810742502202319010) (lf 62129454243881) (lf 117661166649416) (lf 810742502202319010)) (node (lf 93091568025196665124454420) (lf 958515) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 106115691372703) (lf 3211569) (lf 106115691372703) (lf 106115691372703))) (node (node (lf 47830836387863) (lf 14564270233) (lf 125355600674856) (lf 47830836387863)) (node (lf 89464347826474012186542088) (lf 16175145161) (lf 125358687682646) (lf 89464347826474012186542088)) (node (lf 104465886920854) (lf 1900728) (lf 104465886920854) (lf 104465886920854)) (node (lf 1630279) (lf 3211591) (lf 1630279) (lf 1630279))) (node (node (lf 87421711769747) (lf 6376054815) (lf 131953475846196) (lf 87421711769747)) (node (lf 7315365933) (lf 139104396091621) (lf 131956831289446) (lf 7315365933)) (node (lf 12416622761) (lf 1024113) (lf 12416622761) (lf 12416622761)) (node (lf 119311039013061) (lf 3457381) (lf 119311039013061) (lf 119311039013061))) (node (node (lf 123708011454617) (lf 107598678058756990325784612) (lf 117660227125306) (lf 123708011454617)) (node (lf 16040452263) (lf 132507192058063) (lf 16040452263) (lf 16040452263)) (node (lf 103916399665309) (lf 3178765) (lf 103916399665309) (lf 103916399665309)) (node (lf 16040730831) (lf 3539315) (lf 16040730831) (lf 16040730831))))) (node (node (node (node (lf 1597603) (lf 1712209) (lf 3416479) (lf 1597603)) (node (lf 11208532131) (lf 108203214782563847118798886) (lf 128655343566906) (lf 11208532131)) (node (lf 132504104607913) (lf 132507192107217) (lf 132504104607913) (lf 132504104607913)) (node (lf 139101174472861) (lf 3211535) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 10403094675) (lf 122060220711062) (lf 126454038577176) (lf 10403094675)) (node (lf 56627600613411) (lf 132506789404901) (lf 138551887888456) (lf 56627600613411)) (node (lf 101167217803412) (lf 13651122103079349665842) (lf 101167217803412) (lf 101167217803412)) (node (lf 106115691389089) (lf 3473717) (lf 106115691389089) (lf 106115691389089))) (node (node (lf 118209782210711) (lf 999920078253801626) (lf 100067638165556) (lf 118209782210711)) (node (lf 128104447402149) (lf 13355938164705535475754) (lf 123159932829786) (lf 128104447402149)) (node (lf 35737953558553) (lf 2072811) (lf 35737953558553) (lf 35737953558553)) (node (lf 12027664488512367419458) (lf 3490121) (lf 12027664488512367419458) (lf 12027664488512367419458))) (node (node (lf 12684861589) (lf 123709890961569) (lf 117659958689846) (lf 12684861589)) (node (lf 15906218149) (lf 139104127590605) (lf 15906218149) (lf 15906218149)) (node (lf 7084382990303170461848) (lf 794689) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 58829979607107) (lf 3457383) (lf 58829979607107) (lf 58829979607107)))) (node (node (node (lf 13423018121) (lf 1008921229322191048) (lf 3441023) (lf 13423018121)) (node (lf 29140078370853) (lf 130857454854342) (lf 123158187999296) (lf 29140078370853)) (node (lf 3959857203) (lf 1085498367919587504) (lf 3959857203) (lf 3959857203)) (node (lf 9298023808194401632412) (lf 3391779) (lf 9298023808194401632412) (lf 9298023808194401632412))) (node (node (lf 29139004497941) (lf 48934106505241) (lf 100066832859176) (lf 29139004497941)) (node (lf 56628540203047) (lf 16175145191) (lf 1867876) (lf 56628540203047)) (node (lf 93696104730989123407855638) (lf 974951) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 869299194036617376) (lf 3473719) (lf 869299194036617376) (lf 869299194036617376))) (node (node (lf 84628054252200188107210760) (lf 1826911) (lf 1474612) (lf 84628054252200188107210760)) (node (lf 8560118005452542083208) (lf 59930565189709) (lf 126458870415456) (lf 8560118005452542083208)) (node (lf 106115288719541) (lf 1925307) (lf 106115288719541) (lf 106115288719541)) (node (lf 963883583378350274) (lf 3490135) (lf 963883583378350274) (lf 963883583378350274))) (node (node (lf 12819112095) (lf 1013431976446263456) (lf 126456051843126) (lf 12819112095)) (node (lf 7449485359) (lf 62129856929895) (lf 7449485359) (lf 7449485359)) (node (lf 855787295844155546) (lf 3219847) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15906513101) (lf 3391851) (lf 15906513101) (lf 15906513101)))) (node (node (node (lf 1679533) (lf 6107586579) (lf 100065759117336) (lf 1679533)) (node (lf 125906229436579) (lf 57731273498697) (lf 131954281152576) (lf 125906229436579)) (node (lf 93091568025198314593337380) (lf 974965) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 4362592311) (lf 3457321) (lf 4362592311) (lf 4362592311))) (node (node (lf 1237015) (lf 14564384921) (lf 1376296) (lf 1237015)) (node (lf 1035923583082487970) (lf 132506789388457) (lf 2064508) (lf 1035923583082487970)) (node (lf 104465954168998) (lf 7986798647) (lf 104465954168998) (lf 104465954168998)) (node (lf 55530505183301) (lf 3391803) (lf 55530505183301) (lf 55530505183301))) (node (node (lf 1269787) (lf 6376087639) (lf 125356405981236) (lf 1269787)) (node (lf 58827831861283) (lf 110016824881924623630434348) (lf 126459138850916) (lf 58827831861283)) (node (lf 12416639145) (lf 139104060407996) (lf 12416639145) (lf 12416639145)) (node (lf 99135754527523827993837576) (lf 3375461) (lf 99135754527523827993837576) (lf 99135754527523827993837576))) (node (node (lf 53328528793625) (lf 6913024035) (lf 105565599039546) (lf 53328528793625)) (node (lf 12819243183) (lf 61030076833871) (lf 12819243183) (lf 12819243183)) (node (lf 33539064504349) (lf 3514795) (lf 33539064504349) (lf 33539064504349)) (node (lf 6375989319) (lf 3391859) (lf 6375989319) (lf 6375989319)))) (node (node (node (lf 1695903) (lf 103367511432038939215151126) (lf 1245208) (lf 1695903)) (node (lf 1026915284316102818) (lf 57731273269289) (lf 123158724870216) (lf 1026915284316102818)) (node (lf 103916265447573) (lf 974931) (lf 103916265447573) (lf 103916265447573)) (node (lf 864796144299327662) (lf 3244337) (lf 864796144299327662) (lf 864796144299327662))) (node (node (lf 47832447000599) (lf 1008925627905540248) (lf 126455112319016) (lf 47832447000599)) (node (lf 89464347826477860678582280) (lf 16175145129) (lf 126458199326806) (lf 89464347826477860678582280)) (node (lf 1515577) (lf 1769656) (lf 1515577) (lf 1515577)) (node (lf 47833655337027) (lf 3342663) (lf 47833655337027) (lf 47833655337027))) (node (node (lf 10537361557) (lf 123710025195679) (lf 102266795671606) (lf 10537361557)) (node (lf 11611234469) (lf 132507057823949) (lf 138553901154406) (lf 11611234469)) (node (lf 12416622745) (lf 1024097) (lf 12416622745) (lf 12416622745)) (node (lf 119310502109321) (lf 3539301) (lf 119310502109321) (lf 119310502109321))) (node (node (lf 864779649745649816) (lf 129757943210180) (lf 119859250413626) (lf 864779649745649816)) (node (lf 16040583343) (lf 132507192058031) (lf 16040583343) (lf 16040583343)) (node (lf 106115557138605) (lf 3195149) (lf 106115557138605) (lf 106115557138605)) (node (lf 13893198023) (lf 3252619) (lf 13893198023) (lf 13893198023))))))
set_option maxRecDepth 524288 in
private def p1831331 : Prog := (q (q (ReplayFast.packedGroup 6 0x7460f081d103c5149615280930a4a0fd22d7c2bf0af7055c19e41f385960b1205bc13b016e04e2074c17b02fa0062033c12702460a04141806703e603a400c4529845e15ea000c2150001037e25f847d066e14a206cc0df01b1069e0c181a700c204922d6c065010103be05480ef050d16ae15e85a28b5308e420345a78472066a2d2c2bf0685168e11c833a8443084411045a1833a0122110c257043d03ee1088251043d02de07d80b6843b14d411041c184b6070410e456f815607142b7419b857a0d0a01dc333033600ec097437d876604c2151c2a306f9167e0cb812c8b3b08c428b459782ca0cfa274c1c504ea13a229ec33909d9149e19a852689d30bbc2744095812a14f21c6c3350442150c14441a5815600fc19a81c5053e002c2ab83cd07a20dd41c683b3017e013c0d28132831706240c58018864f0ecc19341d1836607422a0c09905010df619682730b2e150208cc151026d0446016811102310bee13a837c82a70bec148407d84ae12f2020c07d02a601020b4c3d702d20fb4163459b8546150604985408b3308c4254456d847215b22cbc3dd07010ba617382e881d7030405e80eb0205165613a83d28a5302ac101427784ee029c14343bd877a071a28ec2ab0a3905de08781770a51131e08984c685ab09c414c827c85a70b5416984af096a164e15a83b48b230f9c1c0458f847a15b22c6c38307ae09ea0e6c23702b103c60e6802281df03bc07880ba8b170bcc249458984e613022b6c2b9067505d60b1856c811f05d4047854887e30a9c14042d785f60a3a02ac2af0961010602080548003085c000401185ae00441f8408581ae02122c3c0a9014e0e1a2c2c28304fe039c04e45838a46083a2c0c0ab037d15fe05a8007010e13c22bec4ad0456126a2bdc1c50509140615a8280868b058c1a244c7833204ba25cc205039d102e154828e86d70b7413f415982b20cfa02dc05b06d5101e158833a87ff043c1e943fd866212a21fdc163067d0fd60b983f484ab095426382570975095612982550971080e089812c83f707ec10181e0837f09d419781be87f306540cc846087ef049c09280e5013d0fd6087814b0126045a1eac2b90681024604884f487730a64280401187720042000c3ff00010f4e20383f6810b101c04243b7880e0eda1c1c40b07050eee20583d2871b0eec1c643cf87aa0f3a193c3fd064d0e3e1fd832687070fd4193438187f20c9a042c38f010900461c1801086e30e04008400186e2000229fc3390a7d140619685008aaf0ce42ab43cb85320f2a27bc32b09ed15e616d82808aef05842b0857483fb0c3c0fe83148aeb12d41ae8573869612da2b8c35f095910060b0855e874b10041d243ef84ae12aa1c2c40707dd006e1c2801a84d309a418a456f821a0ce401f8143026214d4111456d846e0cfa2b5c2bb06810e7613884ae86db0db4000436f80220dbc1ce4569852212c22b3c2c10679159616584b28ac700fc20f4561857e0cf22afc2bb06791576160834285c3084425542df85c20b7a2adc113033205b22acc3330662119a175c331097d068600a801305d5067e0d0801d033d155e01f822f04410926124824b0031063600a801703191556093812300ce00d20f7c1ef041d154e0a28113032604b22a8c2bf0a5d0fde1fb83268a2708d4289454f821e043422f4501812614041e5453384e209cc26d44058672100e20285330a610e1620183848a03140408b454d864e14cc10e454b865a12ba2a4c10f022d0a1619a82848a8f13bc0964545821a13b21edc40107b50f0e20083c287670eec1d94285843a0a142a1c3e707991506165853c8a7f00fc0a38531032e14d4097453d84e609ea0d7c155035d0f2e196809309e90ea61e583a88a7708dc28a453981560a1a1d6c401075914de20783e588020f9229ac3cf07aa0ec2299c3c9080e0fda298c339007e087a297c15d0679075e0a88122837f0bd414341b5836a06fc0eb452d855e0cf2202c113064d0db6202836c8a5700fc0984529805e0462293c1c504391496280827a8a07061c281452383de07b413f4521839a1482251c1f10375072e00381cb093f0a3c24ec29305fe02d221fc43f093e08c424e443f846a08e425d443585fe0c4a14bc29709460a9421f4297852e0a6421a43f3830604921e2c3f30789148617e828e8a2b057c19f43cb88160f5a1ccc40107950e260e2828486e7006c1b9838885bf0b7c00c437986f20e621cac40107290b8e17185148a3f09c4142451d83920a3a28dc2af067514660a8833e8a2f056c19f43a3880e0e8a1ecc40707b1145617280188a270af419d439782a204e21bac375072d144619383a108160fd2174c2e90031143e159850d82c20cf2285c2310675142611a833a8a0f053c09c450582c2041c0684503830a0062280c3dd074d10262058408876b055419e437b86f60ed227fc155067d0f1e154833a86ef0ddc1e344fd86b60f2c200840e89f7056c19e44f982a204ea27bc10f02f2045a1f0c40b07c113d6138827a89e70a0c14081f305c20062278c283050207cc0dd42c784e60b2c16343ed88160fb2277c3af07cf0fcc1f34387870e00021eec37507b913b601f812e86ff02ac096436f86de0dfa1bec2ef050d0dae000801106d6100c1be44eb88160ea2274c33505090e1e00d836d080a0e1a273c3870035) (q (ReplayFast.packedGroup 6 0xc5418680f902110b3625982cd095d096e0af825a82af055c2af44cf88da11c41658472898f058c11f44a78026026c27943d5857618220a5c437029611942fc810d0b3d017e1a8805e828b05142cf40cf8576150205cc23907a9019e04c806701a6033c07a80b889030f8c119445582ba159a0a3c5310a6a051a189c1610ab903460b080d10a8507be18981ef061d11161b184ac8337058c11e819a82cb05942af43f3858215ea022c003008902a619780a884a30a74128439b858208f426f433186720cc21c4c33507110d3619b860085f70cb42924289866e14e2054c2990151094619b82fa84670cdc144404184660102115c22b04a10d0619984c6829f053c1f9425d8952122c20f814708c9096e11b8340844f12b4109c3630969083e18a81fd041d04d622a83670895017e1a4805e8107158c254405f826a020c28581350676017c2478155010605840ad813f046a175c267854f069a15c423a844509c6129c14f839b02d713bc2c0411185d611ec25884a9083e119410d849b086e17e401f81c5044e12041d783210b81019e04b8066810704d42fa84fb0bea04d41da80df0bea063c25b834d095211ec09a8209078a153c258844f08ca086c2598603083e05e42a2814307560eb41d183b70b2a103c08884f702d6084c1ad808301aa096c12e83868c1708ec26f4609813205740334345847609a60af8340841308ec1a2419382a20cf20a3c113028e064a068c10701a2034c0438209014206c407382688663044c1e983ab0661017e09a833c804f009c02f803489bf05941a04297852e12ba267c4cf09bd04d61a48134808b011405b44cd89220d9c2664607895a0d9c24545918282053420b43898b220e22302c2390a3104d609a8588899f0d7c26744818aae00fc0a4848107a103661d080d8871f0f3c1c745e9845e107a1c0c087001104d61a6813483c3044c2324135896e15c42fa84b1026a0e0409a82b5057e12a42ce84b708f612cc23284af086e113c16681e08703166427f413584320afc15a82bd052a12c41758135096e126c299860307120f8c1ec8155096612bc0f1808d0be217ac2de4135826a086e2f4847a826b0864175853308b2180c24d838907d60f9c1d9841106b611ec23285f9022604d410d83808c070bd42594553892e11cc2a984428327064c29e46018aa613bc14445ff88f617e4101846485a312c42fc852a83c3044c0bc81e081230b4404845f7896212a42fb849a80c7018403181248bfb043c1c14481876604ca172c2e5030a0d5a17cc481021e1152054c0a905f20a1a2f3c09303c5161e01b813a805b00b42c3439b88ea179c1bf416b82f2043c0b5401b80360e6c08145fb85ea0a122fcc437015611922fbc2710711152e2a5844e85df0bbc25945f5896e17ce1b0848a8a571194295841e8be3113c2b7c093086d129625284c308ba10ac117856e8bdf12dc2f6c2b50bc917ae11d85168afb15f425445538156154a2c5c58b092d17061f38288806311f4233848d032600c222fc477032e117a2a7c54f0b8117a60cc84648a6f14dc1ad45e78912066423a45898bc612d226dc58905e60bc426d458989ba0bd427044d58b1212f20acc23b02b1126623e803f08310da625a84ad06d2122a247c48f09aa0d9c24c448f86c20d7c24745e586ba12d2074c0e90251178e1ae84b681bf12dc195844e8063119c06f8438805300c40144223896612a4232849b0962107c11184b482db043c0b9816c8bb306cc0e742fb81560bea0c7c571096d005600a8017031d13962ec84e506ca12622b7c4dd08861294239842b0ade130a111c03f04451786196827c83c70ca40f145d986ba17622efc3650925175e197833308dd11662eb84b6889b1164228845b07ea11322edc4b304ea12c2269c4d30bb517760a781228bb713941b184d48a6714cc26c827509ad134e1ae835f09a517661b0849685d712a419a82ea8baf0ca425745c58952107c11684ac878b0f1419c8337097d0f16233833508dd07b60ee81ed0375089e19985c4840f024c0a580bc80b7010c113405980b2016a023c047033a04f20ecc313061a038c084410186ea0f1405f81d90202081c18945d585be0c422e9c069006917462aa80350026027a2e7c0e1021507e60fc81ce830303d40854033806604920bfc18102fe00622e6c253042208b429f452985620cf2288c0d9065a09c428844b9852212e4149452784ae14a2128c21104a2149a0f1c27303c5082607280a08387070c10481d88b9703f405a45a5800613e40a8802507ed0a26055829f0511150e0b085a484470714117833507ea150c11145c9820a06c22e3c30f061a041410582490a060d5a2e2c199022604d22e1c3d3081a0d6a2e0c4490226111a2a6c2510a9916c607e8022834b08bc0d24331828e0cc22a2c1430a89025616880948b370cb42cd41a5828a0692276c2ef0b610cc619884ec83e709cc0f9403d866200f22cfc3330b3d151619c854483830cc40e04095865a0252048c29901210fd614d84e884430cc411040d9865a0fd2044c08901b10ade15b85408b7f021c14945bd8aaa049c00180b68b770ad427d45b986fa0faa2dbc003010e1552143c271050d16d6043809e8b67084412b8526807b00f412e821e89db065c27645b1853609d42944127824e00942aa41e3859a09ea0f0c1410771) (ReplayFast.packedGroup 6 0x12ac2588239047a08d415e84ad003e0ed4303401f883e026c21b400d801a152c2a8801f001a152c00c84b506ca0d8c24584ad0a2e08e40638598803f00342a584590b5e115428c8193096a0d941b1848b095a14941188024801b055c02d84e300a6003406f805b0736144c16e84650576017c255848b00ce08e410680b9062a033400f4067883e12a418e85cd0959016e02d805280bb0d2c23d405b896a15b42224053801a0aec258816500a612a402d850b08020da202dc4b1001a059402984a90576142c271860680a7107c24d80df08ca0064259831b043207142f48557079a0f9c1fa84b509c60d2c10e400d88ca0aec0ae8067013215ac006800f00b6014c095400d82ba026415d8067001a05f202dc2bb001e016c0c582e7019d016e25b805b0abe15c202dc25b0952126c02f84ab096200642598317096a01fc26983f504120f9c2458411032e016a019c1b300b900661a380df011200640bf85f48033067c00c811104720d1c06f8459057203c42fa4019868e116406f808902be00cc00c81228223067c08884b5068e178a088c34708b2037c16c82b7002a0ad40c9850b069e044204dc5f908ca0524232841f063a0c5c254852b0a6a026a0cfc347031d00ce0af803283130b64280417d8576019c2b5828303be003a085c1ad036203dc0854089868e116416d808903720ae413f408988b202242f78578811311642f7845901be05f416d84b704fe148c0f584b1019e10dc24d829f00be12ac044818909520cec118857083130c6c18c81c504ae06241424089869e0bb417982c9011212d20c4c22904d217a20bec34701be1164004858882f7081414984b90bb215020b9c00700060e041458280824f0aa426383c681cf050408683cb07520dfa065c113064e080a04bc2b3057e025c1a380c780be08ec10c83ef0445025e11d815d0452025c09380c70195025e159821905760bac02f82bf052a0e5c0c8834709b60fbc1ad840f07ca025a065c2190566017c01382bf023213e40c88037068e0fbc10c82eb043e136c27e402582ba060c0a781230196031c0d5802509f1018e0318080813f039c04f40c38196030a012c0250b4105be15984fa826708ec28d4023804e008a094c5350441047e16e82b6816b021c05a40fb84220e2207ac2570bf503c60ad834281d304542a58173022e17c425740978bee12ba045c3090ab901fe17784b480f30ab41494075821e1442039c2bf0a0901960ad81190a0e02cc021405d8816172c149401f83a2007c0fd826b04de019403f405783ca0bdc162404b84720c4a021c3f7004a159a01ac2af002a13ec3034023883e09542e2847b0952122c0a38464802b0abc27d83450a16064c297833b04520054003849f037a008c1a58349004e0872011c2af00b90056157833b047214bc28584fb004600542df82af032614bc27d850b067608e424f8023839e07e40108022802b0abc2978193002a127a013c2e10951005615782d7067a04fc19d852f0326142c1a284fb0006012c147829305da0bf42d880a3011601e404b804304be0d440cf8027025205c400a81e900e6015c01a806187f2117a01ac559006a11841b08474806b00d41d583b70ab60182039c25f048e099c03a406188ee0d842444035840612640994027804e00d4030807480870abc27d83450a5e0cf400180970a16064c09f835301d2009c01a8043032201ca02dc35b04ae016a039c559095601cc1ad840f075a1194041813281d304a4074817b01e1025e04b81290312062c078c20b09bd025e08f8069806a01a41ab4079855e0cec11481930a160d1427d83070bea0d2c1a482e3049601e4136824f09161194254841f08f6044c170853e80e7095c2544009855e00240038097067601cc11c84f080e70abc27d8009012e0fc416e848e80470bf40ec400980120abc2978193004606cc13f82dd00bb13ec2fa405b898a0d84246402987f2080a004c2af07aa00240c9833b004600a411c81db06d6016a014c1f9039e00a405a820480b70abc27d848e805303d421a4023893a0a9a004c2af0012148402e80290402008c2d881c901ea142c0f7404382fa05ba014c2af0a420f5425384fb003a010c084805b01f600a428e85830ba90176157800905220a4c17f80f1008603ec01482df00e500a602e802881f70984118822480e70abc0e4852107aa129c27d858309bd016e021828d016a016c0398396813700fc19c822d01f5006604d801883ff03e41078357067a038406481a9021107a60ff81e88187030c14942ab855609fa07cc4e904fe008407c841b061913a613f81fd062a106e0ee858284bb1184248841b02260972203c229080e15f212ec48d092a0ce429e8273064d0876254847b08ca020c12e833904390a9e153828e86230aa410040f3895212d424d84e90961022618880f30111069613885b9064a06922e8c5b9038a0c842ab45b9838a0cd40558149007e16e411945c1839e08022bdc4f10b0a027400b81ba8acf17441fb44c7898e0cf207ac0f901ea0a422b1c563096914ae29584a88acb115c086846c8ac70bc425945618aca12ba100c2930b620a3a0ffc20103fe0a3a102c291040a0a4a2afc2bf0c15034615f80d10c16003a2aec2650675151607380a08a83001c2c2453980c206c2292c23b0b2e0b0c19d44f38b12138e0b0856089bf))) (q (q (ReplayFast.packedGroup 6 0xf4a018c32d075e0f9c1ba83ab07b209c405582330126081c0ea82d4804712bc23d84370962113c03a848a803f0054157805e802b0cec19e80150476058c303401586760cf400a823100720cec00a8231004608a419e834706960d24002801f0062113c255813f00120c7c19084ad095e12cc21b847b0936107c2f882530c0e0a94005815508ca086c034835b081e0f6c1ca83a5012a178405e8177036e0294000837080d30c9418f82ed0c0612c4148828f014606f40968101075d00c6004813f0c0e05542a78465066612ac10d84ad095e12cc23d825304e6170c06582ed0c06028c2b4401f8a1a181a00ac0150692009c19d800904520cf409f834706960014018850d0b5e153c0308559003e107c2548027001201a412b853f08c901a6265846900d211fa018c41f000a0d24013801509520cf409f83470966002419d8229069611ec01881550a9e1564232806980ce00fc1d583b107a60f3c13982210991019e0cc853c806300142578437002a0d1c259827306960d24013847b0012122c22783fd0bfa036200ac349004e008c19d823f00120cf409f8347069600140a880150aa211940ad80610ab214cc14b801f00ce00c423e8483086211e40d284848063044c19883d3075600c2033c419084210a420e842702260bd41c44023867a16ac011803982b6181a011c5ab067608d4114833d068e0d2c1a48005007216ac19d82350a1a16bc011403984aa009c09f803902aa019c23d84a9083e0024202846480cf009c26a806504e612ba032c471090e110402684288073133401c848b08f604d40138009021e03a41d083fd070500e6139849506ce134200fc25d08ed006e1e9840d04360d6a006c07d0991001615a833b003e08a400282b505ba0a04070827f06920d1c1a5800d067a032404e801b000e05540b181a906ae128c11a803904aa1564013841f001211ec25484650bb6100a00fc005056a0b7414080e104fe09241ab800d067a03240d4809d09be001c0f6400585ba0ad41a38315061e007c00e82ff01fe03f41a4827f0502148c046834b001a0cf419d813f045213a4285823b04ca0bac004802703da0d5c00281710a06012409e854f00ca045c1d085db0705019620a844b08a61124228844704ae051a00fc2dd056a07f41878315068e09fc006833b060207742748265003d006e274801b0501016e12481850b91013e0c18356809b00fc0a485310a6a0d02023c12100d100f60c182e3061614e40924039856a0fc4155851b0b5207740ed84e9061a0a4c06180e102e60272016c0130499007e01682b5067a0cec16e827f05020d2c1ab818d03fe06ec00f81b3018a01e2016c2b5067a0cec16e827f076a00b4286812709d2072c0d484a306ad006e07c80e10211003608f82dd0b760ad419d84a7001a13a407c810880330d1c301400d8492137c1ab820b031500260068019096a006c06f800908b1006e0068019096a0abc28d852d0036138c27d83b50a960b7413f8281005a13a407c8105035202d404e83570526001c0f881db037500b615782dd05020ed427d84e30b8e142c2d482ff016a05ea00dc00d003212d41a5851b045214b4157831b0036005428581330a960b74140801f0b5e031410e81bd00f1007e15782dd050209fc09985a90a160054296816702f602cc2bd809d0366039407082a706ae022c18a401b801a006425a852d0a360abc00d854b05ba13a407c828101c20324084401b801a006401a84b48033011c006801909660c5c178801b095200b4154803909f60ed406f8349069612ac10d801e8073003401682a90072058c19e4039881e0e64006802d0552006c254803901be0d241e383b5095608a42328083044100e6006802d055213ea016c01b0952006425982f1001a0c6c18b8459095e152c1a5815b02de13ec28b847b0a5210dc14a822909360d8c2568349047612ac20f8257001600b41ad840f081a0f0c1cc8385036a070410f803d058e00e406b80d5070d00b60c880650435006e00d854b0b3a111200dc00d0552142c222400d80b60034256801b042500a62c3814d009e013403b802c801b12c40068437003612d414e801900be12ac25983170bc6019c2a5834b0ada126c014833f09fe04fc232821b04a213bc2ff4029896208a4014823107d212a41e785b280cf056c0338239067d019e02f84ab0b3a12a412b801b096a12c400c84b30636126c27685eb083d016e00d8053896a011e1b2848a805308e411880f2804b10dc23285f90289007e12b835a8037006c0068437096200642598317067e0cec09f8295056a11642a581510696056c23285f908f6160427780288037003402f84ab0962014c11b8231095a006c129801f07ce104402d86070b2605542a580450b7a021c2b3401f80a608c400d800d086e007c24d823709620a7c00c84b3037e028c30380250b260ed40aa854b008a053c0c180470ba60d5c031830b0361016e00c8603062e0d6c0c886070232164c2a5401b801a10dc258801f09360a7c00c84b308ca1604006843700a608dc20f8465029212c42fc801f0936002c11884ad053e08a4181831d062e0fa41f5837706f20ecc0e180bf017a0dfc09880ed01b601ac2cf801a80a70c6400c84b300be12ac11484a9001a10dc258801f09360a7c18d81c501e9009606f8459056a064a00fc00d00be) (ReplayFast.packedGroup 6 0xb0419f813f0142145c1a384b10ac60a5401d844108e2136422d80510156024c01c8391060a02ea01dc0050b5208e402f833b05720b0419f813f0bae028428b83470962158c2998295095601bc217842d087a104c048810d059602941ad85c30112103c2068215042e02bc05683ad070a0db401d803109cd029611c833b05720b0421e82cb085e10b408680910b52017c2eb84b10a660a54255807d07ae17c427a407d87da0e0c121807c80df16a411c833b05720cfc09f8517096201bc2b2802f08d901be00285a90472017c19d82b9067e04fc2eb8517068e12c42b18533052a12ac0e982cb014a111c2cd809307ae0f7c20483e107da0eec1bc835b0a3e03bc03e803104ae09641b982430482079c1df806e814b16a411c833f027e145c258802f0696153a050c5a904720cfc09f833b05820a54002834b068e11ec030809d01420d9426e40a180c202742eb836509c2154c221816b08e5027624a849708c2124c2198113005d026e1b683bc80b309c4194814100b101160e28044813301b409c4095833200be0178250812310f4196842c80c70e74258405187c213ac028404b82b6012c2d38062811b10dc20f84a909360a7c046408f86ca1242046c1c5015600fc11781490aae0e341e8832306f9022629b8286810f078c25b400389f204640ac800280e706c4071810a802b034400a406b8306177200ac161020e0afc039855101a6021c00a4033822a01ac21781430825001e2b885f3000e017c08a8033095e16a402dc50f05520ed42858020806717cc003805f0746045413c835d096a0abc104805b0057107c047814d086d001e1b0848b0ae200ac1d18089027e05840aa84f7011a023c25782a9050616a427880070065023e2b784f6811300ac020c35d0a5a12d2015c02b06c20e8c195810f091612bc258832f0bca0ad42c9846506be12b4104850b083e009c0a1859509ee12cc0468188805712c41b0832b021e0d74197827107a6122c01383a302f20cac0878115096a15c411885430be210dc2a4811d0282053401584650082107a037c1c703ea07dc122406389ca007600e82390a2d00762c4815b008e01bc0c180230246018c00e85ce810b16241a5856d06920ae423d858f010a0ed4044802704aa1714045836308d610ec211804d0975022e221842b08e60134261408985721422042c56d0c0d01fe09d85b7016d01be0ad8183035606c403781a7010101f617881f28047060c0118122805f13bc017407988960d9422e405382ea014a03bc365089501d600484b1093612ac2ed844f021e03ea038c4b10966126c14d80f280d7164420a8149088d00860bd806b0042007405885c1062206cc2c2406b8afe05ea034c23109fd019e1ec85e680b7012c0684059853204340498117074e0e841f384eb05120d640174057859a001425b405582a202cc09b84f9000701c40014051805e0c8c1444049856a0cea023c23d07f500661968018808b09d407a403d8226019a01cc33701cd00c613a8056805f0cdc1bf400380060122014c3ad05a1008e0d881ad01ee173a00fc1c504220cdc13a85950901006608680930b1900562a280a1002e083a009c1b1035601bc2d64011896a00161a580130062006427f82290022007c00a82bd055e001400484af093612ac258844f04e211ec087802302b2073425684a9066a07142a64023869611ec0098005095e005415f85f1089e0abc2588437057a126c00480190346004414a8303083e0534005810f04e20cbc1ff838307260f8c1eb83a1018202a42f0808f02ee040c0db836e802700c400c815509fe007c00a82bf000a053c0c1803d06ae075c01480130b6a13e42d28051008d00660188019005e005415784b10696004400a82af057e00141978022803300e40188011003e00541578295000a12bc25584b104e200640ac8606803312a420f80190a4d00e600a82bd093500c601c8055008a005415e82bf052a0014257849b086e1194245827100b212a429d844f0062052a02cc1c5069a017201cc055008a004400f8015057a0abc15f800502ea0f1400484af093612ac21b8465095209c40e2823307c60fa41e7822b095a0d2c1a380250a9e00e202ac0550029011600a82af09620d2c0088015057e001400484af086e119420f847b0bf209c419b81490436032a014c26700b5009611d85148023004400a82af0962001425782bf052a00942458045011a17c40ad8183024500962328437064a0c8401283af07ce00a2022c015057e0abc00f84b1002217e423282bd093610dc0138321052a05d420f8149001602f41c883e1005300641444011803e009c0088029089e00be28c82310c0d00a600a82bf003e10dc01381cd083e053400882af09620af424d8005095e0c9418f832106360a54255848b042a0d2c23d80e9032a0bec1a383a7074212cc30183dd07ce0dec04882cf04ee01640b64011803e009c0e6841f002a0afc21b82bd09360abc2588005095e0a5427f8155045208c40228047089e024c25584ad042a00a400f84ab002a0afc21b8005095e024c0a682af09620af424d832506420c6c14a830306aa0f641d183cb04fa045c08d81b701ba00bc1a5847b064a0c8400883710002029c0424029829a002c1c58393078202f40e180a30051004e00b8013049a0b92023c14f007a011c2aa40398a66)) (q (ReplayFast.packedGroup 6 0x6022800102b6004c008847b001a16742f583fd0952107c00284370006119410d81130106052409783b1079e174402084b080070034000804502b601040018001000a003402285eb09f6056c03f85ed0085000e00080450bd616740ad85b700050016006835509e60112000c005001a00042f24005844e000601e80010026074c022805b000a12dc0228001055e082420f8013001210dc005844f029a004423d8007072612bc2f8802b054a02f41d380a307ba054c04384b28013004c0e9804500020abc104800f08020052000c05f0002002425b8005096a0d8c000400984c615c2000c017095a12c411880450026074c01484b50092150c00d8297083e004423d800d089e001c1c98179021e002419780450956004c0d184b50092150c03184af086e00ac2f8800b029a01641d080bd077211941c180a705a600040194017895a113c25884ab0952004423d800d000e0f2400980450b66006c2f440138936004c15c85a3002e00f4042401788020112009c01f07e601141da801900420bac00e805f004e002402282bd0b120d54023800d04aa00940098185030e060400b819100460d1c29985630b85008e008847b021e0be41b1845c802f01140aa8139004606ba009c355001a01140aa8013068e0d5c03981a10102067404c40138026060400b802c804b17140228155027600dc02f84ab0012004423d84a900c6113c0878024803b01141f9801d057a0ed2010c04502aa14a200fc019003e008425b85710b561792010c2b108ca0114008847b000a0d242d480470a1e101c19d802704aa022c1b1843f0846013421d401f88ca0064022805f005e162402380390b8a095402f80270012004423d84a9083e018c2024019805e011400c8589008e00e41134019846a13fc0224011806a12a401d8437003212c4010801108ca05042ba834b096e0cac022810d003200d41e2834f01560d4401384ab0966176c1e9801f0756126c0cd852a804300fc24580210036113c00683550032004401a83c508ca0d442bb80270962012c0464021807a0082022c48b007f068c01f8061000a123a01fc361001900d601d8035003212c421b84af053215d400284b706c200ec00c834f0022119425984b1086e122c2b885810b3a0f8c033844e807715dc01d85f3001900ee2bb8606806b00d401d803d800a063a01dc021006b003411880490bc900662b985f30062001425b8571003200c4157850a80670e7c0754031896a089c014c35d0019006600c8029005f00142d5818e805300642d480218696134a00cc019069600d42c440198936004423284a906720d440138577086e0d3c259844f021a00842578273054a0a8c00c805709690096108838f043d008e036808080230d3c1a584b700220d842b88069091500461a584b709660d4425580270952063c1b0835d091612d41da84ff00220a54157822909360114258401b84760fea008c23909fd00360068365002212da006c4b7069612dc018848b0036008c2578231067e058409f847b00360034034854f0a160d1c00282a90966119410d8437096200bc25a4023896e0d2401384b7006211ec245801b001a0d2425580250046153c0148457084a128425e846d028600f401f822f025100a62ac8349095600141a38563004a100401d804f04ae1294028819906b6103c1f2802900661132028c471082e118c276846e805310040128028809f114426084c308ce10e425f8033012900ee200802185520082011c4b7006211ec245801b001a0d241a38005076a12bc25482a9052a158c03a400d869212ac1a38025000a145c27d859d02b608a414a80270046128425e84d9001a011404b806b00a2135a011c15b0a2e0014200802304ce01ec174804e801b08a4012846d084a12f4006804d012e10f200dc34909560d1c23d803b0a2e13ec2ce802700a6078400d40538b3a13ec28b815b04f20094002806b0952025c161805180460154133809f009d006e2548559045200240028563004a095c04b806504e6006a01dc279069212ac00283470ac611ec00484b5089e12cc24d85610542043c139803b00a2009c1188069067e086c0b085f104f60f5c204807d06b5014601d8347096609cc00284b500120a8c1e9843707c60584287833f046201c201dc33307fa01a42324025800a08ec012805302b212d42cb833f0ab2058c02e803b069212ac03784610866112c246810d04220a8c028406f800a01861b284b480bb08ec19f8163027e05640028597096a0d2c1e3834708f601841b2809c807708ec19f8163000a023c25a4031896e00140e985a904720cec19f82b9058200ec012816302b212d4047800500be01e421b85d706760a54255836508c2162c249810d006201461a38494807708e419d82c1086e12dc00284b5068e08e401c84ff00760d9424a403b847213fc30280770076043c02e403b847213fc2d485df05e208e419d82950b52017c25581d3065e00c411c833b057212ba018c2cb0b360a8c1eb8211042a085c1f083ed0a3e09dc018809a807308e419f813f06760b0415c85a9000a028428b83470ac612c401c834b08f6153c0cc847308e2133c223846d085e0f2c0b483b8807300142d4823906760b0419f813f0bae028428b834709620a5401c84e1088611cc22e8581015604342a34039800a16a411c833b0572) (ReplayFast.packedGroup 0 0x803d0061))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1831331 : (runProg 5 (evenMask 217) (s1831331,get4 s1831331 0) p1831331).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h42 h60 h63 h64 h106 h123 h125
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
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
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3917 u42 42) u106 106)
  have u66 := (R (R Z3918 u42 42) u106 106)
  have u3 := (R (R Z3957 u42 42) u106 106)
  have u67 := (R (R Z3958 u42 42) u106 106)
  have u8 := (R (R Z3993 u42 42) u106 106)
  have u72 := (R (R Z3994 u42 42) u106 106)
  have u124 := (R (R (R Z4120 u42 42) u60 60) u106 106)
  have good : Claims4 f s1831331 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u71 Z2000 71),Z3861,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R Z787 u72 72),(R (R Z2589 u113 113) u122 122),Z4082,(R Z787 u72 72)⟩,⟨Z1163,(R Z2858 u127 127),Z1163,Z1163⟩,⟨Z1519,Z3375,Z1519,Z1519⟩⟩,⟨⟨(R u71 Z313 71),Z2194,Z4022,(R u71 Z313 71)⟩,⟨(R Z896 u66 66),Z2659,Z4106,(R Z896 u66 66)⟩,⟨Z1312,(R u57 Z2926 57),Z1312,Z1312⟩,⟨(R Z1583 u127 127),Z3563,(R Z1583 u127 127),(R Z1583 u127 127)⟩⟩,⟨⟨Z510,Z2278,Z4043,Z510⟩,⟨Z977,(R u124 Z2693 124),Z4127,Z977⟩,⟨Z1377,(R u124 (R (R Z3102 u122 122) u123 123) 124),Z1377,Z1377⟩,⟨Z1751,Z3653,Z1751,Z1751⟩⟩,⟨⟨(R u70 Z670 70),Z2415,Z4064,(R u70 Z670 70)⟩,⟨(R u70 Z1095 70),Z2792,Z4158,(R u70 Z1095 70)⟩,⟨(R u124 Z1419 124),(R u64 (R u63 Z3268 63) 64),(R u124 Z1419 124),(R u124 Z1419 124)⟩,⟨Z1850,Z3784,Z1850,Z1850⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2016,Z3880,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u65 Z824 65),Z2618,Z4088,(R u65 Z824 65)⟩,⟨(R Z1210 u72 72),Z2891,(R Z1210 u72 72),(R Z1210 u72 72)⟩,⟨Z1525,Z3390,Z1525,Z1525⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z2223,Z4027,(R (R Z417 u89 89) u105 105)⟩,⟨Z905,(R u124 Z2675 124),(R (R Z4113 u42 42) u106 106),Z905⟩,⟨(R (R Z1320 u89 89) u122 122),(R u57 Z2951 57),(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,⟨Z1624,Z3572,Z1624,Z1624⟩⟩,⟨⟨(R Z522 u67 67),Z2369,Z4049,(R Z522 u67 67)⟩,⟨Z988,(R Z2749 u113 113),Z4133,Z988⟩,⟨Z1383,(R u125 (R u121 Z3137 121) 125),Z1383,Z1383⟩,⟨Z1780,Z3718,Z1780,Z1780⟩⟩,⟨⟨(R u70 Z677 70),Z2479,Z4068,(R u70 Z677 70)⟩,⟨(R u70 Z1103 70),Z2797,(R u70 Z1103 70),(R u70 Z1103 70)⟩,⟨Z1430,(R u64 Z3284 64),Z1430,Z1430⟩,⟨(R Z1901 u69 69),Z3791,(R Z1901 u69 69),(R Z1901 u69 69)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u57 Z2076 57),Z3884,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z858,(R (R Z2642 u113 113) u123 123),Z4095,Z858⟩,⟨(R u57 Z1226 57),Z2908,(R u57 Z1226 57),(R u57 Z1226 57)⟩,⟨Z1534,Z3508,Z1534,Z1534⟩⟩,⟨⟨Z453,(R u124 Z2255 124),Z4034,Z453⟩,⟨Z937,(R u124 Z2681 124),(R (R Z4117 u42 42) u106 106),Z937⟩,⟨Z1346,(R u63 (R u57 Z3011 57) 63),Z1346,Z1346⟩,⟨(R Z1639 u128 128),Z3578,(R Z1639 u128 128),(R Z1639 u128 128)⟩⟩,⟨⟨Z557,Z2383,Z4053,Z557⟩,⟨Z1002,Z2760,Z4142,Z1002⟩,⟨(R u124 Z1405 124),(R u125 (R u121 Z3150 121) 125),(R u124 Z1405 124),(R u124 Z1405 124)⟩,⟨(R Z1798 u67 67),Z3724,(R Z1798 u67 67),(R Z1798 u67 67)⟩⟩,⟨⟨(R u71 Z729 71),(R u57 Z2490 57),Z4072,(R u71 Z729 71)⟩,⟨(R u7 Z1129 7),(R u63 Z2808 63),(R u7 Z1129 7),(R u7 Z1129 7)⟩,⟨Z1481,Z3321,Z1481,Z1481⟩,⟨(R u70 Z1949 70),Z3817,(R u70 Z1949 70),(R u70 Z1949 70)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z2170,Z4018,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z886,Z2651,Z4100,Z886⟩,⟨Z1292,(R u57 Z2916 57),Z1292,Z1292⟩,⟨(R u63 Z1547 63),Z3515,(R u63 Z1547 63),(R u63 Z1547 63)⟩⟩,⟨⟨Z478,(R u124 Z2266 124),Z4038,Z478⟩,⟨(R Z950 u67 67),(R u124 Z2687 124),Z4123,(R Z950 u67 67)⟩,⟨(R (R Z1371 u89 89) u123 123),(R u57 Z3015 57),(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,⟨Z1731,Z3613,Z1731,Z1731⟩⟩,⟨⟨Z590,(R u63 Z2398 63),Z4057,Z590⟩,⟨(R Z1051 u69 69),Z2780,Z4148,(R Z1051 u69 69)⟩,⟨(R u124 Z1411 124),(R u64 (R u63 Z3220 63) 64),(R u124 Z1411 124),(R u124 Z1411 124)⟩,⟨Z1824,Z3776,Z1824,Z1824⟩⟩,⟨⟨Z769,Z2541,Z4078,Z769⟩,⟨(R u71 Z1146 71),(R u63 Z2824 63),(R u71 Z1146 71),(R u71 Z1146 71)⟩,⟨Z1488,Z3339,Z1488,Z1488⟩,⟨(R u71 Z1991 71),Z3839,(R u71 Z1991 71),(R u71 Z1991 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u71 Z2002 71),Z3866,(R u65 Z31 65)⟩,⟨(R u1 Z798 1),(R (R Z2591 u113 113) u122 122),Z4083,(R u1 Z798 1)⟩,⟨(R Z1187 u8 8),Z2859,(R Z1187 u8 8),(R Z1187 u8 8)⟩,⟨Z1520,Z3380,Z1520,Z1520⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z2195,Z4024,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z898,Z2660,Z4107,Z898⟩,⟨(R (R Z1317 u89 89) u122 122),(R u57 Z2927 57),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,⟨Z1587,Z3564,Z1587,Z1587⟩⟩,⟨⟨Z513,Z2287,Z4044,Z513⟩,⟨Z978,Z2696,Z4128,Z978⟩,⟨Z1378,(R (R u124 (R Z3103 u123 123) 124) u128 128),Z1378,Z1378⟩,⟨Z1752,Z3654,Z1752,Z1752⟩⟩,⟨⟨(R u70 Z673 70),Z2435,Z4065,(R u70 Z673 70)⟩,⟨(R u70 Z1099 70),Z2793,Z4160,(R u70 Z1099 70)⟩,⟨(R u124 Z1420 124),(R u64 (R u63 Z3272 63) 64),(R u124 Z1420 124),(R u124 Z1420 124)⟩,⟨Z1851,Z3786,Z1851,Z1851⟩⟩⟩,⟨⟨⟨Z161,Z2051,Z3881,Z161⟩,⟨(R u65 Z830 65),Z2627,(R (R Z4091 u42 42) u106 106),(R u65 Z830 65)⟩,⟨(R Z1212 u72 72),Z2898,(R Z1212 u72 72),(R Z1212 u72 72)⟩,⟨Z1526,Z3433,Z1526,Z1526⟩⟩,⟨⟨Z421,Z2228,Z4028,Z421⟩,⟨Z907,Z2676,(R (R Z4114 u42 42) u106 106),Z907⟩,⟨(R Z1321 u122 122),(R u57 Z2953 57),(R Z1321 u122 122),(R Z1321 u122 122)⟩,⟨(R Z1635 u128 128),Z3574,(R Z1635 u128 128),(R Z1635 u128 128)⟩⟩,⟨⟨(R Z524 u67 67),Z2371,Z4050,(R Z524 u67 67)⟩,⟨Z990,Z2754,Z4135,Z990⟩,⟨Z1386,(R u125 (R u121 Z3138 121) 125),Z1386,Z1386⟩,⟨Z1786,Z3719,Z1786,Z1786⟩⟩,⟨⟨(R u7 Z703 7),(R Z2482 u128 128),Z4069,(R u7 Z703 7)⟩,⟨(R u7 Z1116 7),Z2802,(R u7 Z1116 7),(R u7 Z1116 7)⟩,⟨(R Z1450 u61 61),Z3317,(R Z1450 u61 61),(R Z1450 u61 61)⟩,⟨(R u70 Z1938 70),Z3792,(R u70 Z1938 70),(R u70 Z1938 70)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u57 Z2078 57),Z4015,(R u70 Z277 70)⟩,⟨Z860,(R (R Z2644 u113 113) u123 123),Z4096,Z860⟩,⟨(R u57 Z1229 57),(R Z2910 u128 128),(R u57 Z1229 57),(R u57 Z1229 57)⟩,⟨Z1535,Z3509,Z1535,Z1535⟩⟩,⟨⟨Z459,Z2256,Z4035,Z459⟩,⟨Z939,(R u124 Z2682 124),(R (R Z4118 u42 42) u106 106),Z939⟩,⟨Z1347,(R u63 (R u57 Z3012 57) 63),Z1347,Z1347⟩,⟨(R u65 Z1670 65),Z3579,(R u65 Z1670 65),(R u65 Z1670 65)⟩⟩,⟨⟨Z568,(R u63 Z2385 63),Z4054,Z568⟩,⟨Z1003,Z2768,Z4143,Z1003⟩,⟨Z1407,(R (R u125 Z3155 125) u127 127),Z1407,Z1407⟩,⟨Z1799,Z3733,Z1799,Z1799⟩⟩,⟨⟨(R u71 Z732 71),(R u57 Z2493 57),Z4073,(R u71 Z732 71)⟩,⟨(R u71 Z1139 71),(R u63 Z2811 63),(R u71 Z1139 71),(R u71 Z1139 71)⟩,⟨Z1482,Z3328,Z1482,Z1482⟩,⟨(R u70 Z1950 70),Z3830,(R u70 Z1950 70),(R u70 Z1950 70)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z2183,Z4019,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z889,Z2653,(R (R Z4102 u42 42) u106 106),Z889⟩,⟨Z1293,(R u57 Z2917 57),Z1293,Z1293⟩,⟨(R u63 Z1553 63),Z3545,(R u63 Z1553 63),(R u63 Z1553 63)⟩⟩,⟨⟨Z480,(R u124 Z2268 124),Z4040,Z480⟩,⟨Z973,(R u124 Z2688 124),Z4124,Z973⟩,⟨(R (R Z1372 u89 89) u123 123),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,⟨(R (R Z1741 u66 66) u106 106),Z3620,(R (R Z1741 u66 66) u106 106),(R (R Z1741 u66 66) u106 106)⟩⟩,⟨⟨Z599,(R u63 Z2399 63),Z4058,Z599⟩,⟨(R u6 Z1069 6),Z2785,Z4153,(R u6 Z1069 6)⟩,⟨(R u124 Z1414 124),(R u63 (R Z3237 u61 61) 63),(R u124 Z1414 124),(R u124 Z1414 124)⟩,⟨Z1827,Z3778,Z1827,Z1827⟩⟩,⟨⟨Z781,Z2563,(R (R Z4079 u42 42) u106 106),Z781⟩,⟨(R u71 Z1153 71),Z2833,(R u71 Z1153 71),(R u71 Z1153 71)⟩,⟨Z1512,Z3341,Z1512,Z1512⟩,⟨(R u71 Z1993 71),Z3840,(R u71 Z1993 71),(R u71 Z1993 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u71 Z2003 71),Z3868,(R u65 Z32 65)⟩,⟨Z814,Z2615,Z4084,Z814⟩,⟨Z1204,(R u64 Z2874 64),Z1204,Z1204⟩,⟨Z1522,Z3382,Z1522,Z1522⟩⟩,⟨⟨(R u65 Z396 65),(R (R Z2219 u105 105) u123 123),Z4025,(R u65 Z396 65)⟩,⟨Z900,Z2663,Z4109,Z900⟩,⟨(R (R Z1318 u89 89) u122 122),(R u57 Z2928 57),(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,⟨Z1595,Z3566,Z1595,Z1595⟩⟩,⟨⟨Z516,(R Z2297 u61 61),Z4046,Z516⟩,⟨Z979,(R Z2721 u61 61),Z4130,Z979⟩,⟨Z1380,(R (R u124 (R Z3104 u122 122) 124) u128 128),Z1380,Z1380⟩,⟨Z1754,Z3656,Z1754,Z1754⟩⟩,⟨⟨(R u70 Z674 70),Z2472,(R (R Z4066 u42 42) u106 106),(R u70 Z674 70)⟩,⟨(R u70 Z1100 70),Z2794,Z4163,(R u70 Z1100 70)⟩,⟨(R u124 Z1421 124),(R u64 (R u63 Z3273 63) 64),(R u124 Z1421 124),(R u124 Z1421 124)⟩,⟨Z1866,Z3787,Z1866,Z1866⟩⟩⟩,⟨⟨⟨Z187,Z2054,Z3882,Z187⟩,⟨Z845,Z2639,Z4092,Z845⟩,⟨(R u57 Z1220 57),(R Z2906 u128 128),(R u57 Z1220 57),(R u57 Z1220 57)⟩,⟨Z1528,Z3439,Z1528,Z1528⟩⟩,⟨⟨Z424,Z2230,Z4032,Z424⟩,⟨Z913,Z2677,(R (R Z4115 u42 42) u106 106),Z913⟩,⟨Z1344,(R u57 Z2955 57),Z1344,Z1344⟩,⟨(R Z1636 u128 128),Z3575,(R Z1636 u128 128),(R Z1636 u128 128)⟩⟩,⟨⟨Z551,(R Z2377 u106 106),Z4051,Z551⟩,⟨Z994,Z2758,Z4140,Z994⟩,⟨Z1389,(R u125 (R u121 Z3148 121) 125),Z1389,Z1389⟩,⟨Z1789,Z3721,Z1789,Z1789⟩⟩,⟨⟨(R u71 Z717 71),(R Z2485 u128 128),Z4070,(R u71 Z717 71)⟩,⟨(R u7 Z1118 7),Z2806,(R u7 Z1118 7),(R u7 Z1118 7)⟩,⟨(R Z1451 u61 61),Z3319,(R Z1451 u61 61),(R Z1451 u61 61)⟩,⟨(R u70 Z1944 70),Z3801,(R u70 Z1944 70),(R u70 Z1944 70)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u57 Z2081 57),Z4016,(R u70 Z278 70)⟩,⟨Z863,Z2647,Z4097,Z863⟩,⟨Z1269,(R Z2911 u128 128),Z1269,Z1269⟩,⟨(R u63 Z1538 63),Z3510,(R u63 Z1538 63),(R u63 Z1538 63)⟩⟩,⟨⟨(R (R Z469 u66 66) u106 106),(R u124 Z2257 124),Z4036,(R (R Z469 u66 66) u106 106)⟩,⟨(R Z945 u67 67),(R u124 Z2684 124),(R (R Z4119 u42 42) u106 106),(R Z945 u67 67)⟩,⟨Z1348,(R u57 Z3013 57),Z1348,Z1348⟩,⟨Z1696,Z3589,Z1696,Z1696⟩⟩,⟨⟨Z576,(R u63 Z2388 63),Z4055,Z576⟩,⟨Z1019,Z2771,Z4145,Z1019⟩,⟨(R u124 Z1408 124),Z3158,(R u124 Z1408 124),(R u124 Z1408 124)⟩,⟨Z1803,Z3763,Z1803,Z1803⟩⟩,⟨⟨Z735,(R u57 Z2499 57),Z4075,Z735⟩,⟨(R u71 Z1142 71),(R u63 Z2817 63),(R u71 Z1142 71),(R u71 Z1142 71)⟩,⟨Z1486,Z3335,Z1486,Z1486⟩,⟨(R u7 Z1971 7),Z3833,(R u7 Z1971 7),(R u7 Z1971 7)⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2191,Z4020,(R u71 Z311 71)⟩,⟨(R Z892 u66 66),Z2654,Z4103,(R Z892 u66 66)⟩,⟨Z1294,(R u57 Z2918 57),Z1294,Z1294⟩,⟨Z1566,Z3546,Z1566,Z1566⟩⟩,⟨⟨Z481,(R u124 Z2269 124),Z4041,Z481⟩,⟨Z975,(R u124 Z2690 124),Z4125,Z975⟩,⟨(R (R Z1374 u89 89) u123 123),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,⟨Z1746,Z3644,Z1746,Z1746⟩⟩,⟨⟨Z607,(R u63 Z2401 63),Z4059,Z607⟩,⟨(R u6 Z1077 6),Z2790,Z4154,(R u6 Z1077 6)⟩,⟨(R u124 Z1416 124),(R u64 (R u63 Z3266 63) 64),(R u124 Z1416 124),(R u124 Z1416 124)⟩,⟨Z1836,Z3780,Z1836,Z1836⟩⟩,⟨⟨Z784,Z2565,Z4080,Z784⟩,⟨(R u71 Z1155 71),Z2838,(R u71 Z1155 71),(R u71 Z1155 71)⟩,⟨Z1513,Z3372,Z1513,Z1513⟩,⟨(R u71 Z1994 71),Z3841,(R u71 Z1994 71),(R u71 Z1994 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2011,Z3875,(R u65 Z33 65)⟩,⟨(R u65 Z821 65),Z2616,Z4085,(R u65 Z821 65)⟩,⟨Z1207,Z2888,Z1207,Z1207⟩,⟨Z1523,Z3384,Z1523,Z1523⟩⟩,⟨⟨(R u65 Z399 65),(R (R Z2222 u105 105) u123 123),Z4026,(R u65 Z399 65)⟩,⟨Z902,Z2674,Z4111,Z902⟩,⟨(R (R Z1319 u89 89) u122 122),(R (R u57 Z2929 57) u61 61),(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,⟨Z1619,Z3568,Z1619,Z1619⟩⟩,⟨⟨Z519,(R Z2324 u105 105),Z4048,Z519⟩,⟨Z981,(R Z2722 u61 61),Z4132,Z981⟩,⟨Z1381,(R u125 (R u121 Z3136 121) 125),Z1381,Z1381⟩,⟨(R Z1768 u3 3),Z3658,(R Z1768 u3 3),(R Z1768 u3 3)⟩⟩,⟨⟨(R u70 Z676 70),Z2474,Z4067,(R u70 Z676 70)⟩,⟨(R u70 Z1102 70),Z2796,(R u70 Z1102 70),(R u70 Z1102 70)⟩,⟨Z1422,(R u64 (R u63 Z3274 63) 64),Z1422,Z1422⟩,⟨Z1869,Z3789,Z1869,Z1869⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R Z2059 u72 72),Z3883,(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z856,(R (R Z2641 u113 113) u123 123),Z4094,Z856⟩,⟨(R u57 Z1223 57),(R Z2907 u128 128),(R u57 Z1223 57),(R u57 Z1223 57)⟩,⟨Z1531,Z3479,Z1531,Z1531⟩⟩,⟨⟨Z433,Z2232,Z4033,Z433⟩,⟨Z916,(R u124 Z2678 124),(R (R Z4116 u42 42) u106 106),Z916⟩,⟨Z1345,(R u63 (R u57 Z3010 57) 63),Z1345,Z1345⟩,⟨(R Z1638 u128 128),Z3577,(R Z1638 u128 128),(R Z1638 u128 128)⟩⟩,⟨⟨Z552,Z2382,(R (R Z4052 u42 42) u106 106),Z552⟩,⟨Z1001,Z2759,Z4141,Z1001⟩,⟨Z1402,(R u125 (R u121 Z3149 121) 125),Z1402,Z1402⟩,⟨(R Z1794 u67 67),Z3722,(R Z1794 u67 67),(R Z1794 u67 67)⟩⟩,⟨⟨(R u71 Z720 71),(R Z2486 u128 128),Z4071,(R u71 Z720 71)⟩,⟨(R u7 Z1120 7),Z2807,(R u7 Z1120 7),(R u7 Z1120 7)⟩,⟨(R Z1475 u89 89),Z3320,(R Z1475 u89 89),(R Z1475 u89 89)⟩,⟨(R u70 Z1947 70),Z3803,(R u70 Z1947 70),(R u70 Z1947 70)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u57 Z2083 57),Z4017,(R u70 Z279 70)⟩,⟨Z880,Z2650,Z4098,Z880⟩,⟨Z1291,(R u57 Z2914 57),Z1291,Z1291⟩,⟨(R u63 Z1541 63),Z3512,(R u63 Z1541 63),(R u63 Z1541 63)⟩⟩,⟨⟨Z474,(R u124 Z2259 124),(R (R Z4037 u42 42) u106 106),Z474⟩,⟨(R Z947 u67 67),Z2686,(R (R Z4121 u42 42) u106 106),(R Z947 u67 67)⟩,⟨(R (R Z1370 u89 89) u123 123),(R u57 Z3014 57),(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,⟨Z1705,Z3591,Z1705,Z1705⟩⟩,⟨⟨Z580,(R u63 Z2394 63),Z4056,Z580⟩,⟨Z1022,Z2777,Z4147,Z1022⟩,⟨(R u124 Z1410 124),(R (R Z3210 u122 122) u128 128),(R u124 Z1410 124),(R u124 Z1410 124)⟩,⟨Z1823,Z3775,Z1823,Z1823⟩⟩,⟨⟨Z746,(R u57 Z2503 57),Z4077,Z746⟩,⟨(R u71 Z1144 71),Z2818,(R u71 Z1144 71),(R u71 Z1144 71)⟩,⟨Z1487,Z3337,Z1487,Z1487⟩,⟨(R u7 Z1976 7),Z3835,(R u7 Z1976 7),(R u7 Z1976 7)⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2193,(R (R Z4021 u42 42) u106 106),(R u71 Z312 71)⟩,⟨(R Z894 u66 66),Z2657,Z4105,(R Z894 u66 66)⟩,⟨Z1307,(R u57 Z2921 57),Z1307,Z1307⟩,⟨(R Z1582 u127 127),Z3547,(R Z1582 u127 127),(R Z1582 u127 127)⟩⟩,⟨⟨Z484,(R Z2271 u106 106),Z4042,Z484⟩,⟨Z976,(R u124 Z2691 124),Z4126,Z976⟩,⟨Z1375,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),Z1375,Z1375⟩,⟨Z1748,Z3651,Z1748,Z1748⟩⟩,⟨⟨(R u70 Z664 70),Z2412,Z4063,(R u70 Z664 70)⟩,⟨(R u70 Z1089 70),Z2791,Z4156,(R u70 Z1089 70)⟩,⟨(R u124 Z1417 124),(R u64 (R u63 Z3267 63) 64),(R u124 Z1417 124),(R u124 Z1417 124)⟩,⟨Z1840,Z3783,Z1840,Z1840⟩⟩,⟨⟨(R Z786 u72 72),(R (R Z2588 u113 113) u122 122),Z4081,(R Z786 u72 72)⟩,⟨(R u71 Z1156 71),Z2839,(R u71 Z1156 71),(R u71 Z1156 71)⟩,⟨Z1518,Z3373,Z1518,Z1518⟩,⟨(R u71 Z1997 71),Z3854,(R u71 Z1997 71),(R u71 Z1997 71)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1831331 ok1831331)
