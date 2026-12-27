import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s1672699 : Store4 := (node (node (node (node (node (node (lf 141841429446674) (lf 3522857) (lf 141841429446674) (lf 141841429446674)) (lf 16040452263) (lf 15906480325) (lf 1062977070778040516)) (node (node (lf 84628054252200188107210772) (lf 3408241) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 864792845361676440) (lf 121510599237829) (lf 59930565189709)) (node (node (lf 14966841503) (lf 128654940913716) (lf 14966841503) (lf 14966841503)) (lf 1144019871287689374) (lf 122610245066955) (lf 9372026984762097385646)) (node (node (lf 89464347826477860678582308) (lf 131955757547606) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 127007486189767) (lf 140202699612375) (lf 2072701))) (node (node (node (lf 148439304618014) (lf 3375433) (lf 148439304618014) (lf 148439304618014)) (lf 1080969475564880040) (lf 16040714439) (lf 1044962122311188646)) (node (node (lf 7969714099905612644488) (lf 3441021) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 855787295844155546) (lf 122610110881991) (lf 130307900350637)) (node (node (lf 1008911880453079196) (lf 2080894) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 869299194036617376) (lf 68725718605853) (lf 1085498367919587504)) (node (node (lf 1400875) (lf 126459138850916) (lf 1400875) (lf 1400875)) (lf 114912455614661) (lf 106389051217826615441096736) (lf 17114579134))) (node (node (node (lf 14161240211) (lf 3539285) (lf 14161240211) (lf 14161240211)) (lf 93089501971846011145191444) (lf 1008921229322191048) (lf 128108608659657)) (node (node (lf 120409073868947) (lf 123155503644696) (lf 120409073868947) (lf 120409073868947)) (lf 139101174472891) (lf 53332287332425) (lf 1957999)) (node (node (lf 55528088969251) (lf 119859653066816) (lf 55528088969251) (lf 55528088969251)) (lf 55530236715075) (lf 139103322218709) (lf 679987)) (node (lf 1053937981860438178) (lf 8560226109437932765320) (lf 1013430876934635680) (lf 3219847))) (node (node (node (lf 117110136316053) (lf 3391845) (lf 117110136316053) (lf 117110136316053)) (lf 846776247694688404) (lf 14430134467) (lf 1925227)) (node (node (lf 14832345237) (lf 125355600674856) (lf 14832345237) (lf 14832345237)) (lf 9298023808194401632412) (lf 14564368537) (lf 140203907735783)) (node (node (lf 1026915284316102818) (lf 138551887888456) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 125908377247941) (lf 53332690001951) (lf 1900760)) (node (lf 15906349229) (lf 981897982156300482) (lf 15772442787) (lf 3326221)))) (node (node (node (node (lf 13020446866) (lf 3375413) (lf 13020446866) (lf 13020446866)) (lf 11216124835161333678124) (lf 5436465227) (lf 1062977070777794724)) (node (node (lf 101715094462613) (lf 3391859) (lf 101715094462613) (lf 101715094462613)) (lf 94905178124558541550665770) (lf 990910679573217476) (lf 68727060930661)) (node (node (lf 35736342732825) (lf 1523770) (lf 35736342732825) (lf 35736342732825)) (lf 106115691421881) (lf 999920078253867210) (lf 7584210993)) (node (node (lf 101716168335525) (lf 125358956118106) (lf 101716168335525) (lf 101716168335525)) (lf 127008023044291) (lf 140202699579599) (lf 16980476124))) (node (node (node (lf 13825851550) (lf 3539273) (lf 13825851550) (lf 13825851550)) (lf 3557187619) (lf 53331750412361) (lf 62129454243941)) (node (node (lf 1269787) (lf 3383707) (lf 1269787) (lf 1269787)) (lf 35738222026805) (lf 999917878962176198) (lf 132507057823949)) (node (node (lf 2886000675) (lf 117660227125306) (lf 2886000675) (lf 2886000675)) (lf 13356277955) (lf 68725718556749) (lf 1085497268139327664)) (node (node (lf 10994520702001000833058) (lf 139653278580836) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 119311039013063) (lf 123710025179345) (lf 8523849825))) (node (node (node (lf 46730922074131) (lf 3473751) (lf 46730922074131) (lf 46730922074131)) (lf 93091568025196665124454420) (lf 5839167571) (lf 15638257865)) (node (node (lf 2214830107) (lf 131951596797976) (lf 2214830107) (lf 2214830107)) (lf 139100906021037) (lf 123709622509781) (lf 69826572574823)) (node (node (lf 55528894308389) (lf 128655746220096) (lf 55528894308389) (lf 55528894308389)) (lf 55531042054213) (lf 139103053717709) (lf 1728691)) (node (lf 1417261) (lf 1663051) (lf 6778806339) (lf 3416479))) (node (node (node (lf 954862087250813074) (lf 3539301) (lf 954862087250813074) (lf 954862087250813074)) (lf 35737953542169) (lf 8043744303020015894674) (lf 130307900137643)) (node (node (lf 2214846487) (lf 138549740404776) (lf 2214846487) (lf 2214846487)) (lf 69823350956091) (lf 14564270233) (lf 140203907735727)) (node (node (lf 1368103) (lf 123159530176596) (lf 1368103) (lf 1368103)) (lf 1026937276964839618) (lf 69825364451359) (lf 15571026104)) (node (lf 3288719399) (lf 5436448843) (lf 107598678076773038304280612) (lf 3490067)))) (node (node (node (node (lf 11275534473) (lf 3506485) (lf 11275534473) (lf 11275534473)) (lf 132503030849705) (lf 14027448523) (lf 108203214755541699262988326)) (node (node (lf 101715631349909) (lf 3539315) (lf 101715631349909) (lf 101715631349909)) (lf 103916399648923) (lf 990910679573102740) (lf 68726792429645)) (node (node (lf 106113677910169) (lf 1753174) (lf 106113677910169) (lf 106113677910169)) (lf 106115691389089) (lf 999919527894007962) (lf 132507192107185)) (node (node (lf 128105521160357) (lf 138553095848026) (lf 128105521160357) (lf 128105521160357)) (lf 1035945575462789314) (lf 9371954918371161194654) (lf 139104060407996))) (node (node (node (lf 82814444134824463330082835) (lf 3211601) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12550840499) (lf 123709085573325) (lf 62129454243881)) (node (node (lf 10404224882845128286226) (lf 98966247473176) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 68723570860085) (lf 999917328870719638) (lf 139104127590605)) (node (node (lf 11476967587) (lf 126456320278586) (lf 11476967587) (lf 11476967587)) (lf 13624729795) (lf 139103322218715) (lf 958515)) (node (node (lf 102815948431523) (lf 139653412798566) (lf 102815948431523) (lf 102815948431523)) (lf 128107132035269) (lf 123709890961569) (lf 8523620417))) (node (node (node (lf 46732801155093) (lf 3391835) (lf 46732801155093) (lf 46732801155093)) (lf 101716973740181) (lf 6107619411) (lf 132506789388457)) (node (node (lf 10805813403) (lf 1376296) (lf 10805813403) (lf 10805813403)) (lf 139101174472885) (lf 123709622509769) (lf 61030076833839)) (node (node (lf 99517413499043) (lf 116561655005256) (lf 99517413499043) (lf 99517413499043)) (lf 117111478853827) (lf 9298167940976811344028) (lf 8389566517)) (node (lf 11879686315) (lf 12175256455500821782594) (lf 15504023779) (lf 3547567))) (node (node (node (lf 47830433718291) (lf 3457383) (lf 47830433718291) (lf 47830433718291)) (lf 106115288703129) (lf 48933972254741) (lf 1071986469458690218)) (node (node (lf 10805829783) (lf 105565196386356) (lf 10805829783) (lf 10805829783)) (lf 106115691405471) (lf 52232909905995) (lf 140203773485263)) (node (node (lf 127004935774371) (lf 131955623329876) (lf 127004935774371) (lf 127004935774371)) (lf 47834058006599) (lf 140202833862875) (lf 8389615707)) (node (lf 11879702699) (lf 14027432139) (lf 130307766132963) (lf 3162395)))) (node (node (node (node (lf 1417373) (lf 3350935) (lf 1417373) (lf 1417373)) (lf 132504104607917) (lf 13893198023) (lf 131407277777063)) (node (node (lf 119309428007061) (lf 3219847) (lf 119309428007061) (lf 119309428007061)) (lf 105015911211163) (lf 103367511405016791359471638) (lf 132507057873101)) (node (node (lf 123708011454621) (lf 1884262) (lf 123708011454621) (lf 123708011454621)) (lf 106115288670369) (lf 53332555816989) (lf 132507057856689)) (node (node (lf 8560081976655523119240) (lf 128657893703776) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 99135754527527676485877828) (lf 6510338081) (lf 115457101795695841518534718))) (node (node (node (lf 14161191059) (lf 3391829) (lf 14161191059) (lf 14161191059)) (lf 12550824083) (lf 123709085556937) (lf 57731139051561)) (node (node (lf 120409073885339) (lf 109961363914776) (lf 120409073885339) (lf 120409073885339)) (lf 68723570810909) (lf 48934106603545) (lf 8855504637150434525356)) (node (node (lf 12013854883) (lf 139650460008506) (lf 12013854883) (lf 12013854883)) (lf 15235375299) (lf 121510733455517) (lf 1007715)) (node (node (lf 129204361715875) (lf 138554572243056) (lf 129204361715875) (lf 129204361715875)) (lf 119311039013001) (lf 8302034753247350751392) (lf 7584096321))) (node (node (node (lf 117108525670547) (lf 3408225) (lf 117108525670547) (lf 117108525670547)) (lf 103916265447573) (lf 14698586323) (lf 16175145161)) (node (node (lf 10805813397) (lf 116559507521576) (lf 10805813397) (lf 10805813397)) (lf 139100905971869) (lf 15101272277) (lf 132507192090855)) (node (node (lf 125905692598437) (lf 125357748158536) (lf 125905692598437) (lf 125905692598437)) (lf 125908377182403) (lf 53332690034775) (lf 8523800679)) (node (lf 12685025453) (lf 129207314784459) (lf 15772475619) (lf 3178765))) (node (node (node (lf 117658348617879) (lf 3441003) (lf 117658348617879) (lf 117658348617879)) (lf 106115288604825) (lf 102762974708232082422267924) (lf 1941613)) (node (node (lf 12819095707) (lf 119858847760436) (lf 12819095707) (lf 12819095707)) (lf 140200551866543) (lf 122610379350219) (lf 9372026984762366017742)) (node (node (lf 126455515512999) (lf 123159664394326) (lf 126455515512999) (lf 126455515512999)) (lf 56630687948871) (lf 123710025162911) (lf 8523833403)) (node (lf 11745452199) (lf 14027432133) (lf 130307497681061) (lf 3375401))))) (node (node (node (node (node (lf 1335443) (lf 3195179) (lf 1335443) (lf 1335443)) (lf 16040583343) (lf 15906611405) (lf 1062977070778040484)) (node (node (lf 84628054252196339615170568) (lf 3441009) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1531963) (lf 121510599237781) (lf 59930565189677)) (node (node (lf 8191210140627843104918) (lf 131953475846196) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1144019871287591070) (lf 122610245066907) (lf 9372022478413690945710)) (node (node (lf 89464347826474012186542088) (lf 138552827412566) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 127008023060679) (lf 122610245099679) (lf 8389501021))) (node (node (node (lf 1433759) (lf 3408201) (lf 1433759) (lf 1433759)) (lf 1080969475564863656) (lf 16040845519) (lf 1071984270166769830)) (node (node (lf 7969822186296669536392) (lf 3473789) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 846779546229620890) (lf 122610110881943) (lf 139104127639757)) (node (node (lf 1008911880453062808) (lf 105565599039546) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 869298094524989600) (lf 53332555767885) (lf 8892402629997261095088)) (node (node (lf 58827831877675) (lf 128658162139236) (lf 58827831877675) (lf 58827831877675)) (lf 119310502125765) (lf 123710025212121) (lf 140203706269886))) (node (node (node (lf 7748434236364146507923) (lf 3359063) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 93091568025198314593337380) (lf 1080978823360118984) (lf 16175145191)) (node (node (lf 837756402579759250) (lf 125354526933016) (lf 837756402579759250) (lf 837756402579759250)) (lf 103916399665325) (lf 53332287332377) (lf 62129856929895)) (node (node (lf 55528894275619) (lf 123158187999296) (lf 55528894275619) (lf 55528894275619)) (lf 55531042021443) (lf 123709890928797) (lf 111830139851395718072385586)) (node (lf 1053944579064430763) (lf 8560262138234951729288) (lf 1859683) (lf 3227907))) (node (node (node (lf 117110136348821) (lf 3424613) (lf 117110136348821) (lf 117110136348821)) (lf 846777897163456660) (lf 14430134419) (lf 109412288176133265261609034)) (node (node (lf 14832607389) (lf 126455112319016) (lf 14832607389) (lf 14832607389)) (lf 9298023808193998979228) (lf 15101272265) (lf 132507192058063)) (node (node (lf 1026919682362613922) (lf 139651399532616) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 954875284611965122) (lf 52232909938767) (lf 1900728)) (node (lf 8707709976289488486564) (lf 1053955576194228418) (lf 8634112179769926238370) (lf 3162383)))) (node (node (node (node (lf 40134926082057) (lf 3391797) (lf 40134926082057) (lf 40134926082057)) (lf 106114751783085) (lf 7449747535) (lf 1892455)) (node (node (lf 101715631349911) (lf 3424627) (lf 101715631349911) (lf 101715631349911)) (lf 94905178124558541550665754) (lf 990910679573217428) (lf 62129722662989)) (node (node (lf 53330676293657) (lf 1572928) (lf 53330676293657) (lf 53330676293657)) (lf 106115691421873) (lf 999920078253867162) (lf 111225344864161882050265136)) (node (node (lf 101716705222823) (lf 126458467762266) (lf 101716705222823) (lf 101716705222823)) (lf 127008023109831) (lf 140202699579551) (lf 16980476092))) (node (node (node (lf 1812127763) (lf 3162443) (lf 1812127763) (lf 1812127763)) (lf 3557187603) (lf 62128917192777) (lf 57731273498697)) (node (node (lf 50031738724379) (lf 3408255) (lf 50031738724379) (lf 50031738724379)) (lf 68723839311931) (lf 999917878962176150) (lf 132507057823917)) (node (node (lf 3422871587) (lf 119859250413626) (lf 3422871587) (lf 3422871587)) (lf 13624713411) (lf 105181121531399715726917660) (lf 974965)) (node (node (lf 96218878664867) (lf 128658296356966) (lf 96218878664867) (lf 96218878664867)) (lf 128107132035271) (lf 123710025179297) (lf 8523849793))) (node (node (node (lf 46732801122323) (lf 3490135) (lf 46732801122323) (lf 46732801122323)) (lf 93091568025198314593222676) (lf 6107603027) (lf 15638257833)) (node (node (lf 4093878293) (lf 138548666662936) (lf 4093878293) (lf 4093878293)) (lf 139100906021021) (lf 119311441764553) (lf 62129856897071)) (node (node (lf 55528894341157) (lf 131954281152576) (lf 55528894341157) (lf 55528894341157)) (lf 55531042086981) (lf 139103053717661) (lf 15168323762)) (node (lf 3288703019) (lf 58829979623499) (lf 6778806307) (lf 3449251))) (node (node (node (lf 954862087519248530) (lf 3359079) (lf 954862087519248530) (lf 954862087519248530)) (lf 31339638497305) (lf 1744981) (lf 131407411962059)) (node (node (lf 2080595991) (lf 139649252048936) (lf 2080595991) (lf 2080595991)) (lf 69823216705583) (lf 8265118743802991411352) (lf 140203773485287)) (node (node (lf 56627600613411) (lf 125358553464916) (lf 56627600613411) (lf 56627600613411)) (lf 1026937276964864197) (lf 69825364418591) (lf 15571026104)) (node (lf 7449485359) (lf 5167996997) (lf 107598382910851810972958756) (lf 3408153)))) (node (node (node (node (lf 13423018121) (lf 3522869) (lf 13423018121) (lf 13423018121)) (lf 132504104607919) (lf 14027448519) (lf 108203214782563847118569510)) (node (node (lf 119307817394325) (lf 3252619) (lf 119307817394325) (lf 119307817394325)) (lf 103916399583387) (lf 1761367) (lf 68726792429613)) (node (node (lf 123705863954585) (lf 1785946) (lf 123705863954585) (lf 123705863954585)) (lf 106115691323553) (lf 1810525) (lf 132507192074449)) (node (node (lf 101716705222793) (lf 139652607492186) (lf 101716705222793) (lf 101716705222793)) (lf 1035945575865450695) (lf 9371954918370892693662) (lf 2089087))) (node (node (node (lf 10134659219) (lf 3244369) (lf 10134659219) (lf 10134659219)) (lf 12148170915) (lf 123709085573321) (lf 57731273269289)) (node (node (lf 10404368998033204142098) (lf 1245208) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 68723570860077) (lf 1777753) (lf 139104127590573)) (node (node (lf 12013838499) (lf 128655343566906) (lf 12013838499) (lf 12013838499)) (lf 14161600707) (lf 123709890977949) (lf 974947)) (node (node (lf 129204227498147) (lf 131957099724906) (lf 129204227498147) (lf 129204227498147)) (lf 128107668906181) (lf 123709890896033) (lf 8389533793))) (node (node (node (lf 46732801187861) (lf 3440987) (lf 46732801187861) (lf 46732801187861)) (lf 103915996995749) (lf 5839151171) (lf 15638241481)) (node (node (lf 10537361557) (lf 102265856147496) (lf 10537361557) (lf 10537361557)) (lf 139101174472877) (lf 15101272279) (lf 69826438291535)) (node (node (lf 125905692565667) (lf 117661166649416) (lf 125905692565667) (lf 125905692565667)) (lf 125907571876035) (lf 9298154428528259072156) (lf 7852564565)) (node (lf 11611234469) (lf 12175328513094859710530) (lf 15772459235) (lf 3383707))) (node (node (node (lf 47830836387863) (lf 3506535) (lf 47830836387863) (lf 47830836387863)) (lf 12953526453) (lf 102762974726248130400632900) (lf 1071986469458493610)) (node (node (lf 12819112095) (lf 109963242962996) (lf 12819112095) (lf 12819112095)) (lf 140200686117051) (lf 104576584825608357357961290) (lf 140203773485231)) (node (node (lf 127005338427555) (lf 138552693194836) (lf 127005338427555) (lf 127005338427555)) (lf 56630151028807) (lf 123710025195679) (lf 8389615675)) (node (lf 11879702695) (lf 13758980293) (lf 128108474425541) (lf 3277083)))) (node (node (node (node (lf 1679517) (lf 3547567) (lf 1679517) (lf 1679517)) (lf 132504104607913) (lf 14966972619) (lf 128108608413863)) (node (node (lf 101715631349897) (lf 3375485) (lf 101715631349897) (lf 101715631349897)) (lf 102816351084699) (lf 103367511432038939215052822) (lf 132507057873069)) (node (node (lf 123708011454617) (lf 1917034) (lf 123708011454617) (lf 123708011454617)) (lf 869299194305118384) (lf 51133398294605) (lf 132507057660081)) (node (node (lf 8560118005452542083208) (lf 131956428636256) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 99135754527523827993837576) (lf 6510321745) (lf 140203773386943))) (node (node (node (lf 10403111059) (lf 3424597) (lf 10403111059) (lf 10403111059)) (lf 837768498751226002) (lf 132505178579145) (lf 62129453998121)) (node (node (lf 102815008776339) (lf 116558433779736) (lf 102815008776339) (lf 102815008776339)) (lf 106115557187765) (lf 53332287348809) (lf 9298240007368015970476)) (node (node (lf 8338730055520019054755) (lf 109964048269376) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8338874188302428700867) (lf 139103053766861) (lf 1007667)) (node (node (lf 129205167055019) (lf 139654083887216) (lf 129205167055019) (lf 129205167055019)) (lf 128107132035209) (lf 1013431976714764448) (lf 3162371))) (node (node (node (lf 117110136283283) (lf 3490145) (lf 117110136283283) (lf 117110136283283)) (lf 846777897163571364) (lf 14295916739) (lf 16175145129)) (node (node (lf 12684894365) (lf 117659019165736) (lf 12684894365) (lf 12684894365)) (lf 7084401006900703232156) (lf 123709622493337) (lf 140203907735787)) (node (node (lf 125906229469349) (lf 126457259802696) (lf 125906229469349) (lf 125906229469349)) (lf 117111747322053) (lf 69825498701915) (lf 8523800663)) (node (lf 15906250925) (lf 120410416439491) (lf 15504007363) (lf 3195149))) (node (node (node (lf 117658348609682) (lf 3457387) (lf 117658348609682) (lf 117658348609682)) (lf 12953526441) (lf 102762974726248130400518164) (lf 62129722712165)) (node (node (lf 14966579355) (lf 123157382692916) (lf 14966579355) (lf 14966579355)) (lf 140200551866527) (lf 122610379350171) (lf 9372026984762366017710)) (node (node (lf 126455515504802) (lf 125358687682646) (lf 126455515504802) (lf 126455515504802)) (lf 12027664488512367419458) (lf 140202833862863) (lf 8255266907)) (node (lf 12819226795) (lf 14832771277) (lf 130307766132933) (lf 3408169))))) (node (node (node (node (node (lf 1597587) (lf 3211569) (lf 1597587) (lf 1597587)) (lf 8781505959783715651750) (lf 8707854109071898132676) (lf 1044961022799544484)) (node (node (lf 84628054252200188107210760) (lf 3482023) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 34638710399019) (lf 119311307415701) (lf 68726792478797)) (node (node (lf 1318945) (lf 138550545711156) (lf 1318945) (lf 1318945)) (lf 1144019321196232862) (lf 122610245001371) (lf 1974385)) (node (node (lf 89464347826477860678582280) (lf 139652339056726) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 118211393151171) (lf 140202699612367) (lf 114852565098911132447113276))) (node (node (node (lf 1695903) (lf 3457353) (lf 1695903) (lf 1695903)) (lf 1466419) (lf 8781650092566125297862) (lf 1071983720075411622)) (node (node (lf 7969822190145161576584) (lf 3506557) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 855786745484361882) (lf 122609976631495) (lf 139104127639725)) (node (node (lf 1335331) (lf 109963645616186) (lf 1335331) (lf 1335331)) (lf 5033730115) (lf 68725987057749) (lf 1085498367919390896)) (node (node (lf 58827831894059) (lf 131956697071716) (lf 58827831894059) (lf 58827831894059)) (lf 128106595147973) (lf 123710025212113) (lf 140203706269886))) (node (node (node (lf 1220629) (lf 3408215) (lf 1220629) (lf 1220629)) (lf 93091568025198314593337364) (lf 1080987069898670284) (lf 132506789404873)) (node (node (lf 981871590655615122) (lf 126454038577176) (lf 981871590655615122) (lf 981871590655615122)) (lf 103916399665309) (lf 48933972287513) (lf 69826572574827)) (node (node (lf 29140078370853) (lf 125357211287616) (lf 29140078370853) (lf 29140078370853)) (lf 46734412161093) (lf 139103322218701) (lf 1859795)) (node (lf 1053944578930204834) (lf 8560262142083443769480) (lf 6913040483) (lf 3260675))) (node (node (node (lf 810733705035423890) (lf 3457381) (lf 810733705035423890) (lf 810733705035423890)) (lf 1515577) (lf 14698569923) (lf 109412288176133265261609002)) (node (node (lf 8117414157133615939732) (lf 128654135607336) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1564735) (lf 123709622395033) (lf 132507192058031)) (node (node (lf 1026919682631049378) (lf 117661971955796) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1026932878649893058) (lf 69825364451415) (lf 1769656)) (node (lf 1433647) (lf 1053962173398221003) (lf 1876069) (lf 3211535)))) (node (node (node (node (lf 145140366901257) (lf 3424565) (lf 145140366901257) (lf 145140366901257)) (lf 132503030849709) (lf 5302214727) (lf 108203214782563847118798918)) (node (node (lf 101715094462601) (lf 3473779) (lf 101715094462601) (lf 101715094462601)) (lf 105016045559987) (lf 972894631594852500) (lf 62129722662957)) (node (node (lf 10625612834976808796184) (lf 1638472) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 106115691421857) (lf 999920078253801626) (lf 132507192107241)) (node (node (lf 101716168335497) (lf 128657491050586) (lf 101716168335497) (lf 101716168335497)) (lf 963883583378350274) (lf 9371954918371161194702) (lf 16980345020))) (node (node (node (lf 3422740499) (lf 3195211) (lf 3422740499) (lf 3422740499)) (lf 3959840803) (lf 12396716465226540220488) (lf 57731273498665)) (node (node (lf 50031738740763) (lf 3441023) (lf 50031738740763) (lf 50031738740763)) (lf 33539064504365) (lf 972895731106496662) (lf 139104396091597)) (node (node (lf 3422904355) (lf 123157785346106) (lf 3422904355) (lf 3422904355)) (lf 14161584323) (lf 123709890978005) (lf 958563)) (node (node (lf 102816082665643) (lf 131956831289446) (lf 102816082665643) (lf 102816082665643)) (lf 128107668906183) (lf 123710025113761) (lf 8523751521))) (node (node (node (lf 29139004497941) (lf 3539287) (lf 29139004497941) (lf 29139004497941)) (lf 103916265447603) (lf 5704933443) (lf 16175145189)) (node (node (lf 6241361941) (lf 139648178307096) (lf 6241361941) (lf 6241361941)) (lf 106115557138605) (lf 14564384981) (lf 69826438324327)) (node (node (lf 99517145063587) (lf 138551351017536) (lf 99517145063587) (lf 99517145063587)) (lf 11953940565911115702338) (lf 9298167940976811344076) (lf 8389566565)) (node (lf 4094009387) (lf 58829979639883) (lf 7181492323) (lf 3482023))) (node (node (node (lf 954862087519273109) (lf 3408231) (lf 954862087519273109) (lf 954862087519273109)) (lf 35737953443865) (lf 51133264076883) (lf 129207851638955)) (node (node (lf 86441664369572614550798358) (lf 1474612) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 69823216705567) (lf 1794139) (lf 131407411994831)) (node (node (lf 56628003282983) (lf 126458065109076) (lf 56628003282983) (lf 56628003282983)) (lf 1630279) (lf 123710025195735) (lf 8523849851)) (node (lf 3154468903) (lf 5436448837) (lf 107598678058756990325784612) (lf 3490073)))) (node (node (node (node (lf 13423149193) (lf 3440955) (lf 13423149193) (lf 13423149193)) (lf 106114751766697) (lf 14966989007) (lf 128108608643271)) (node (node (lf 101715094446217) (lf 3449251) (lf 101715094446217) (lf 101715094446217)) (lf 105015911276715) (lf 103367511432038939215151174) (lf 132507057873125)) (node (node (lf 123708011454623) (lf 1835104) (lf 123708011454623) (lf 123708011454623)) (lf 106115557171377) (lf 53332555817045) (lf 132507192074417)) (node (node (lf 6789194545579406164104) (lf 125359358771296) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1035945575865442498) (lf 9371950412022486253726) (lf 8523735135))) (node (node (node (lf 10403094675) (lf 3342673) (lf 10403094675) (lf 10403094675)) (lf 12148170899) (lf 132505178595529) (lf 62129454227529)) (node (node (lf 120407194837147) (lf 102264782405656) (lf 120407194837147) (lf 120407194837147)) (lf 35738221977645) (lf 53332287348821) (lf 9298240007368016167116)) (node (node (lf 15235063971) (lf 131953878499386) (lf 15235063971) (lf 15235063971)) (lf 15235342531) (lf 121510733455565) (lf 974931)) (node (node (lf 129205167038635) (lf 138554169589866) (lf 129205167038635) (lf 129205167038635)) (lf 128106595131529) (lf 123709622460577) (lf 8389533761))) (node (node (node (lf 117108257235091) (lf 3342685) (lf 117108257235091) (lf 117108257235091)) (lf 103915996995733) (lf 5839151123) (lf 15638241449)) (node (node (lf 12684861595) (lf 105564391079976) (lf 12684861595) (lf 12684861595)) (lf 139101174472861) (lf 14564384969) (lf 69826438291503)) (node (node (lf 125906229436579) (lf 119860189937736) (lf 125906229436579) (lf 125906229436579)) (lf 117111747289283) (lf 9298167940976408625308) (lf 7852564533)) (node (lf 12684992683) (lf 120410416455883) (lf 15369789635) (lf 3211529))) (node (node (node (lf 86871620378770) (lf 3359083) (lf 86871620378770) (lf 86871620378770)) (lf 12416622761) (lf 102762089264516544363790356) (lf 1062978719843958954)) (node (node (lf 14966595743) (lf 116560312827956) (lf 14966595743) (lf 14966595743)) (lf 140200686117039) (lf 104576584825608357357961242) (lf 140203773452495)) (node (node (lf 95668787273890) (lf 139652204838996) (lf 95668787273890) (lf 95668787273890)) (lf 56630687899719) (lf 123710025162959) (lf 8523833451)) (node (lf 12819243183) (lf 14832738507) (lf 128108474425509) (lf 3522847)))) (node (node (node (node (lf 1679533) (lf 3178821) (lf 1679533) (lf 1679533)) (lf 864788446912544936) (lf 16040714443) (lf 1071984270166999238)) (node (node (lf 119307817394313) (lf 3391869) (lf 119307817394313) (lf 119307817394313)) (lf 855787295844221098) (lf 122610110882003) (lf 139104127639781)) (node (node (lf 864779649745649816) (lf 1966192) (lf 864779649745649816) (lf 864779649745649816)) (lf 869299194305118368) (lf 68725718605909) (lf 132506789224625)) (node (node (lf 8560118009301034123400) (lf 138553498501216) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 99135754527527676485877768) (lf 53332555735073) (lf 17114710238))) (node (node (node (lf 12013723795) (lf 3473749) (lf 12013723795) (lf 12013723795)) (lf 1482805) (lf 132506252353741) (lf 132506789404901)) (node (node (lf 120407194820755) (lf 117657945423896) (lf 120407194820755) (lf 120407194820755)) (lf 106115557187757) (lf 53332287348761) (lf 9298226494919463764140)) (node (node (lf 1351717) (lf 116561118134336) (lf 1351717) (lf 1351717)) (lf 1613893) (lf 139103053766813) (lf 811091)) (node (node (lf 129205167022243) (lf 139654889193596) (lf 129205167022243) (lf 129205167022243)) (lf 8560262142083443769540) (lf 1013431976714698912) (lf 3187075))) (node (node (node (lf 99516339658901) (lf 3514795) (lf 99516339658901) (lf 99516339658901)) (lf 846777897163571348) (lf 14295916691) (lf 15638012073)) (node (node (lf 14832378013) (lf 119858042454056) (lf 14832378013) (lf 14832378013)) (lf 9298023808194401697964) (lf 14564368585) (lf 132507192090831)) (node (node (lf 125906229502117) (lf 128656283091016) (lf 125906229502117) (lf 125906229502117)) (lf 125907840344261) (lf 53332690001999) (lf 7986798679)) (node (lf 12684992677) (lf 129207314800843) (lf 15504007331) (lf 3244301))) (node (node (node (lf 1253401) (lf 3162479) (lf 1253401) (lf 1253401)) (lf 12953526425) (lf 119311307530437) (lf 68727060930667)) (node (node (lf 12819095703) (lf 125356405981236) (lf 12819095703) (lf 12819095703)) (lf 864796144299262110) (lf 121510733439179) (lf 8855513644349823500462)) (node (node (lf 1384489) (lf 126458199326806) (lf 1384489) (lf 1384489)) (lf 127007083520195) (lf 140202833862815) (lf 8255266875)) (node (lf 16040452267) (lf 15906513101) (lf 130307766132901) (lf 3457321))))) (node (node (node (node (node (lf 1597603) (lf 3309873) (lf 1597603) (lf 1597603)) (lf 62126769446953) (lf 1695823) (lf 1062975421309026468)) (node (node (lf 84628054252200188107194376) (lf 3359091) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 34638576115755) (lf 121510330671253) (lf 68726792478765)) (node (node (lf 35736342749209) (lf 139650057355316) (lf 35736342749209) (lf 35736342749209)) (lf 1581121) (lf 120410684874907) (lf 62129856946257)) (node (node (lf 89464347826477860678565896) (lf 123159932829786) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 127007486173379) (lf 140202699612319) (lf 139104127525053))) (node (node (node (lf 1695919) (lf 3490121) (lf 1695919) (lf 1695919)) (lf 3959857203) (lf 1712209) (lf 1908841)) (node (node (lf 7969822190145161560200) (lf 3359103) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1548349) (lf 122609976533143) (lf 139104396091621)) (node (node (lf 2617548835) (lf 116560715481146) (lf 2617548835) (lf 2617548835)) (lf 5570617411) (lf 53332555767837) (lf 1085498367650955440)) (node (node (lf 58827831861283) (lf 138553766936676) (lf 58827831861283) (lf 58827831861283)) (lf 110514274869385) (lf 123710025212065) (lf 8523849841))) (node (node (node (lf 29138736029715) (lf 3424599) (lf 29138736029715) (lf 29138736029715)) (lf 93091568007182266614972436) (lf 1728595) (lf 132506789404841)) (node (node (lf 1286173) (lf 128653061865496) (lf 1286173) (lf 1286173)) (lf 139100906021045) (lf 53332287234073) (lf 62129856929839)) (node (node (lf 55528357437477) (lf 126456722931776) (lf 55528357437477) (lf 55528357437477)) (lf 55530505183301) (lf 139103322218653) (lf 1859763)) (node (lf 1053944579064422562) (lf 8560262142083443753096) (lf 7181475939) (lf 3350935))) (node (node (node (lf 954848893111279762) (lf 3506533) (lf 954848893111279762) (lf 954848893111279762)) (lf 35737953542185) (lf 14698569875) (lf 131407546245323)) (node (node (lf 1302559) (lf 131952670539816) (lf 1302559) (lf 1302559)) (lf 35738356244511) (lf 15101272217) (lf 140203907735759)) (node (node (lf 1026919682631073957) (lf 119860995244116) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 1026937276696404162) (lf 52232909938719) (lf 15571026104)) (node (lf 3288719403) (lf 1679437) (lf 107598678076773038304280644) (lf 3326223)))) (node (node (node (node (lf 145140367032329) (lf 3473717) (lf 145140367032329) (lf 145140367032329)) (lf 106114751783081) (lf 6375989319) (lf 108203214782563847118798886)) (node (node (lf 119309428007063) (lf 3506547) (lf 119309428007063) (lf 119309428007063)) (lf 105016045559963) (lf 990909030104334484) (lf 68727060930605)) (node (node (lf 123705863954589) (lf 1736788) (lf 123705863954589) (lf 123705863954589)) (lf 106115691389105) (lf 990912328639266970) (lf 132507192107217)) (node (node (lf 101716705222821) (lf 131956025983066) (lf 101716705222821) (lf 101716705222821)) (lf 1035941177416278210) (lf 8265145767599913156766) (lf 139104060407996))) (node (node (node (lf 3422773267) (lf 3244363) (lf 3422773267) (lf 3422773267)) (lf 3959840787) (lf 12396716473473078771788) (lf 62129454243913)) (node (node (lf 50031738707987) (lf 92369177608216) (lf 50031738707987) (lf 50031738707987)) (lf 33539064504349) (lf 999917878962077846) (lf 139104396091565)) (node (node (lf 11208532131) (lf 125356808634426) (lf 11208532131) (lf 11208532131)) (lf 15235326147) (lf 123709890977997) (lf 958547)) (node (node (lf 129204361732267) (lf 138553901154406) (lf 129204361732267) (lf 129204361732267)) (lf 119311039013061) (lf 123709890961617) (lf 8523751489))) (node (node (node (lf 46731190542357) (lf 3359067) (lf 46731190542357) (lf 46731190542357)) (lf 101716973740197) (lf 5704933395) (lf 132506789388489)) (node (node (lf 6241624093) (lf 98967321215016) (lf 6241624093) (lf 6241624093)) (lf 106115557138589) (lf 119311441764505) (lf 61030076833871)) (node (node (lf 125905424130211) (lf 139650862661696) (lf 125905424130211) (lf 125905424130211)) (lf 112713432342723) (lf 8265136760400524181660) (lf 8389566549)) (node (lf 7315234853) (lf 58829979607107) (lf 6913024035) (lf 3514795))) (node (node (node (lf 1237015) (lf 3424615) (lf 1237015) (lf 1237015)) (lf 106115288703145) (lf 48933972369429) (lf 1071986469458690250)) (node (node (lf 10805829787) (lf 102266661453876) (lf 10805829787) (lf 10805829787)) (lf 106115691405487) (lf 52233044189259) (lf 131407411994799)) (node (node (lf 96218610196643) (lf 128657088397396) (lf 96218610196643) (lf 96218610196643)) (lf 47833655337027) (lf 123710025195727) (lf 8389615723)) (node (lf 7449468967) (lf 6241787981) (lf 107598678076773038304034852) (lf 3522841)))) (node (node (node (node (lf 147339658756124) (lf 3522875) (lf 147339658756124) (lf 147339658756124)) (lf 132503030833321) (lf 16040730831) (lf 131407277777095)) (node (node (lf 119307280490633) (lf 3187075) (lf 119307280490633) (lf 119307280490633)) (lf 105015911276699) (lf 103367511432038939215151126) (lf 139104396091627)) (node (node (lf 106113677893785) (lf 1867876) (lf 106113677893785) (lf 106113677893785)) (lf 106115557171361) (lf 68725987057755) (lf 132507057856721)) (node (node (lf 8560118009301034123428) (lf 126458870415456) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1646665) (lf 1843297) (lf 8523604031))) (node (node (node (lf 12013707411) (lf 3375445) (lf 12013707411) (lf 12013707411)) (lf 12550824099) (lf 132506252353743) (lf 62129454227497)) (node (node (lf 120407060603027) (lf 105563317338136) (lf 120407060603027) (lf 120407060603027)) (lf 68723839311925) (lf 48934106603593) (lf 9298240007368016167084)) (node (node (lf 11476983971) (lf 138550948364346) (lf 11476983971) (lf 11476983971)) (lf 14161633475) (lf 139103053766869) (lf 974899)) (node (node (lf 102816082649251) (lf 139653681234026) (lf 102816082649251) (lf 102816082649251)) (lf 128107668971721) (lf 1013431976714764496) (lf 8389402689))) (node (node (node (lf 99516339626131) (lf 3318163) (lf 99516339626131) (lf 99516339626131)) (lf 103916265447589) (lf 14430150867) (lf 128108474212521)) (node (node (lf 14832345243) (lf 109962437656616) (lf 14832345243) (lf 14832345243)) (lf 139100905971885) (lf 14564384921) (lf 110621361578709332567638062)) (node (node (lf 99517413531813) (lf 123158724870216) (lf 99517413531813) (lf 99517413531813)) (lf 125907840311491) (lf 1826911) (lf 7852433461)) (node (lf 15906218155) (lf 120410282221763) (lf 15369789603) (lf 3227913))) (node (node (node (lf 117657945956498) (lf 3391851) (lf 117657945956498) (lf 117657945956498)) (lf 12416622745) (lf 102762974726248130400632852) (lf 1071985919098699946)) (node (node (lf 10671579287) (lf 117659824472116) (lf 10671579287) (lf 10671579287)) (lf 140200686117023) (lf 122610379350227) (lf 140203773452463)) (node (node (lf 126455112851618) (lf 119861129461846) (lf 126455112851618) (lf 126455112851618)) (lf 56630687883331) (lf 140202833862871) (lf 8523833435)) (node (lf 16040468655) (lf 15906480331) (lf 130307497681093) (lf 3178785)))) (node (node (node (node (lf 13691617436) (lf 3342663) (lf 13691617436) (lf 13691617436)) (lf 1080961229026328744) (lf 14966972615) (lf 1071984270166999206)) (node (node (lf 6789122479188201341064) (lf 3416479) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 855787295844221082) (lf 119311441748167) (lf 130307900350669)) (node (node (lf 1008894837821505688) (lf 2064508) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 869299194305052832) (lf 51133398294557) (lf 1085498367919587536)) (node (node (lf 8560118009301034107016) (lf 139653010145376) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 99135754527527676485861384) (lf 6510223393) (lf 17114710206))) (node (node (node (lf 12013756563) (lf 3490133) (lf 12013756563) (lf 12013756563)) (lf 33538661834789) (lf 132506252353737) (lf 15638257893)) (node (node (lf 120409073901723) (lf 119856968712216) (lf 120409073901723) (lf 120409073901723)) (lf 106115557187741) (lf 48934106505241) (lf 9298240007367613317292)) (node (node (lf 29139809902627) (lf 117660629778496) (lf 29139809902627) (lf 29139809902627)) (lf 46734143692867) (lf 123709890928845) (lf 811059)) (node (lf 837765199746654370) (lf 7969930299079227113608) (lf 1013431976446263456) (lf 3195139))) (node (node (node (lf 117108525703317) (lf 3375461) (lf 117108525703317) (lf 117108525703317)) (lf 828761849185206420) (lf 14698602707) (lf 8855486620552901755048)) (node (node (lf 12684861589) (lf 123156577386536) (lf 12684861589) (lf 12684861589)) (lf 9298023808194401697948) (lf 119311307448473) (lf 132507192090799)) (node (node (lf 810742502202319010) (lf 131954818023496) (lf 810742502202319010) (lf 810742502202319010)) (lf 125908377215173) (lf 69825498701911) (lf 15638143161)) (node (lf 15906218149) (lf 129207314768067) (lf 15772442819) (lf 3293453))) (node (node (node (lf 13745439023113) (lf 3285391) (lf 13745439023113) (lf 13745439023113)) (lf 12416524441) (lf 121510330785941) (lf 68726792478821)) (node (node (lf 14966579351) (lf 126455917625396) (lf 14966579351) (lf 14966579351)) (lf 1144019871287689390) (lf 121510733439131) (lf 9372026984762365821102)) (node (node (lf 22542605918217) (lf 128657222615126) (lf 22542605918217) (lf 22542605918217)) (lf 118211393167559) (lf 122610245099727) (lf 8255135803)) (node (lf 12819226791) (lf 14832738501) (lf 128108474179749) (lf 3506473))))))
set_option maxRecDepth 524288 in
private def p1672699 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d9611d874a96c70b1c17e4b618c7e187a5afc37508560e625aec2350e952d6e22b84a896b320fc526ca4d04892d4e33d8b5296af000c003846896ab0a9c3c54b538b8e17a242dc85d10b5273e22b89ce963f00140608b1e85371d241ef89df053614425a8c231053d21864308a2c969f1b0c5a6c5cd0c192d2e02d826096932ce43a54b478eaa05245164b4589ae2ac25a1ca33106d2d061c1864909aa0f1259fc051048d1f263e4888890df22544374b3d8ea605241218a47145d2cee04c808f00852ce600180050bc52cde422889f111127663ae844906ea0d2424a89d908e52ab65568b22966b081c0c24b338eae2c42598c34908e52cbe28985bc965b11242394b2b826a1d2a594c46701852a6e54d85e8964f1b043ce4b2584ea1d8a591c44908ed2c86298878c963f0f8c2884b1d8ede1e1258dc5e30e952c66366860c8f971e143e58862962f1b343074b15868e179a1b7c34106de0e6a340c5c70d020d2c2f34b138c861d8a3dfc8990f7d1f063e080208ffb01443fe47d98fb2005a588c449161f014423b4b0d8692179a585ca550bcd2c261ba8494960f01441224b0586922c0e2f38a5308e52bfe0d181a709ea13cc05580af079e0f2c4ed47338e661cac0a48aff1603291c2f44aff8e6e1cac028814904d6091a16fc32b07e60da216ec2df00320b7257ec4590a1529be57d8a590d5a29ba57dc78d0f16152c5494a95887a2a5257cc03d00e9296616a8a5895ef0ff41fc860095eb1b940b9861e95e72bcc2a286b10f112bce53b87890f16151c52c4af1941a0f82577c79d0f420bdc5104ab587162ad2576c403003e151c35e4aeb87fe0d8a574c61d15cf1884372817495cb2654269897a95c72b8c4ab84d312a52b8e26a84e312f12b861ff836895972b2c56f88d70c6e256256fc63b0c6a238256ec6e50e4d2b6e4bd862912f92af655e88e711ae00a431786f511c52af656d863b0c662af44d64adb92be00a431886f512b52b664b1863913512b2e56589a495a72b3c35886b315a52b5e2e8860495ab2b3c35786ad15a727bc00f8ad185aa1e32567c7890f160b4c4f74acd84d6002c0434acb92be18e44734ac9958e256c31c88e2958f18ac31688d6958b03c407e831e93df14f44f74ac3883a10443934ac185a2097255fc3810c392af637a802894331b9450c4abb8c8a187a53ec0dd080629f255cc2110e4d2ade39481f70e3d20964428824956b1b8c30e4ab383ba007a558c2770ec9229e13b87628fa7217c36487d3114e1e62557c6db0f392ab64ec8494908722a44214aab840e061a554ca3310bd10c6218840495470b6416b8aa2954f0dd43064aa58ba61d2a551c6ad003d1f9e11882bb04b51f1e01087c70fcd21ae43588a910412a0e22f8a8295430ca41c74a9f81820a9254ec6a9003d2006168878c8fa31f444004a9b948a217a54cca55145d2a5e1af8600952b1aa43944a938d5a29f22f7c5c50c1917ae2f5872d0bdd1fee53f87fa952310843934a8f8b122a3637a879c95170e0c30e4a5d8f3e29743d04a8983fe00a2543c6430ec12a1613987649017227c4054a838ada12aa540c82314ff227c4304a7d8d5e007a3f6c85d0fd91fc632c876088f7225c3f8447588ea1cbc23d47fd889211e23e6c7cd0ff929ee3a188091152221a53cc3dd0a2129de359801e94eb192c539c27b0ec529c6370879e94df15243c4489d913e2272536c4d30ec129ae266876694d3134c2bb85bf095612bc23084130ec20eac1c74a6789aa1d824e8c2f313a11f263e4886c8993115c2648a658aee12aa530c45914c1298e1ef851094c314b42854a5f8fa2204a52ec58b14b71ba40144a5985a6007a52bc4790f9f1f3c41f4a5588f2294e4328885107929461238a4f907e293642e88109497208c524c89f1071291e4ff880e948b22a44534a438b0212c2125c4d90ec10906120873104951ffe51f87fe948318fc3b04a3f8f9e209a51ec69d0f15211e24a8799108e22544564a3b84e61d8a51cc75d08a2158c1bc8494946f115c26584ac946b089c1588242946722a44354a3187fe007a517c753069217b2516c5c50bd128ae273876494530b3400f4a278ef6112c3a14a0d87ea2832415c457099a12aa40ec82b112e2072512c6050c061004355801e94471814301840106c528862108a12943f06f433b4a1d8b8e19ec3324a1b82e2192c3104a198dc600a250bc6d90ced28562e3867f0cc521d645488749427080c0144a1187ee075c00f4a0f87ee143a506c3f70f11282e0d682a094130bec17c8028940f1b9c3ce4a05910a21c24e3c9c70001280e09181029403030428549ff8f9a21924ecc9d9108527f62c389fb8b0a00a24fcc5d90e9527de3e4883908ed27663e98836829700040a589d893eb143c4f9c46713e3119400449ef8a76007a4f6c2cb13a927ae16582c9003d27a611b89e7847200224f2c6710cee07841fb801e93c702e44ea49e1827a04ea3f2c3d9003d1f6e37880288f831f943dec0170f821f6a3ddc7bd00961eec00049df8bbe0f7c33a49dd80a6276e00089d9802e1eec44b87d893af21ac30649d58d4a1a8c00f49d387ba161428449d184620aec14f49cf870612a24e6c34912ad272e3ae860c93930f6c19d49c780421efc44c87e4938b1f9401047cb8f9622824e1c32f065619ba4e0c46108c600224dfc0d3003d) (ReplayFast.packedGroup 6 0xe3c25784d7096620ac0798a6905ee28244878b9b1752204c43280290b161e7455787c9104e2b240bc89e10e92111c3a28b890ea62eb4386878b01c6153c00e89c1038620e409d4bad95921d8c1408a4b17431e2c39482d70439292e3a989e10f0e1ab42a780e104c220e609e8ba716ed209e28987c98f121e34386876315460a02126c58b0f3a1b0407e882b155e2194504881317522e6c3e484ab096212cc26b836d15420e3c19a874b17421e2c129824d173a1d8c313865b122e1e2428989e114962344459890d121e1d4c1a4800b0736208c413889f10ba20e443984730e6a1832525c96d1316256c46288e308961d4c1a4800b08e6292c1cd4ba18cf21a9c386876304ea245c4f08ac911a2243c48688b30ea60d2400585e7172b2a041cd481390ca160422f87a10f3a2abc374802901f203f42858511096214ec5d040c7975221945cd823d018e160422f87a10f3a2824374802901fa1f22063c86514ba2ea45ca881310ca2e6c50480c70f162eae3538916975321943708b6d150e190c3cf858b174712845448622972b219434b86db0f161e7c5048b949027219440984cd17522e8a409c8651736204c33c878b1752031a409c86510262ea64388a4d8dd220fe17c879e90271d544328b9b1746031c40984b309ae134c3c6878b0cb6144c20187630882099413d8b8f107d21962c48a06907f2e4c11e80290b161e8407e87c9088e243c432890d069218ac2398931118a251c41f805105522932432c9e110ca2e9e1a4890c90cb179c4328885107a11cc23a844b00a222fa5c7c2110dd21c9a409cba309a613345cd80c70f161a9c34b86790f1a144c40986e116da190c3cf84a10c3a2e3631185dd03fe05d2409cb9115922e3c5d287a1140e204c0148ac905ee2e325c7c6e9171e1e7a5d2c58b0b1200a25d1cb9b018e1e2c35386970cf21e342898a870ec2189c32d870d0f3a1e7c2c085770b12162c57d8029171f2e4417a8b93171e2e364f088d1171a05242f48865110a20f45d282a9128224f44a18ba312752e964938925125a24ac5d1c4c108962cc25c7cb91125e25141548227171d2e6e26a87f0818f2e5437486e70db6031c5cd858108be14ec3d0802901f203f428884b117430cc41f14b9b818e038c5ca86e70dd21b845cd801d0052162c3d080f301fa29a4415854e9737031c0718b950dd21b9c11e82db17362e7e2c58028973b19343044b9b8dce1ba45ccc7a116f70bdc01440c7972a1b9c374881309261e24353870d0ec2135c0634813844e2dea063c781018e1b8448b881312312e263878b88972b1e743cf85770b12162c5c28b950ec2135417e81f5172f1c8439386ad08812e563cf879d0b12162c5c285770c4e190c32686590cb62e2c15382fd03ea1c9433c87870d2e2e045bf8b91171e2e4e113890897231d5c3aa896a971f245c5c6c9e111a22e34133890a971b225c4b68b3d12b52dfe22b8b7e944f0d2451385e713fe22325c5c717171311041fd8788970b0bd40144b7b921221c60148a090b161e82409c7890e1a1d8c13287610cf21b8436d89e10eae0a9c409862b0692179c4328885101e091402888b2902712cc3c486ad0eae0a9c37486e70db62b8c45c8a9300a2035412288711026255440d844b0a2a210423b40c7818e243c3c4870d16cf1d842668910912f05245c58b468f932d9c258472f800a001c5b240c78dc21b6c5bd89e10e5e1ba437386c10f9225bc4b680290eba1e2407386790e1a1ab45498761018e0b2c06a84b3124e089c3be887112ce114444b487193fa0cde285850d066e0f8a3e4c6e10db6278437387c910e21e224f0c5c50b8e26aa438cb810d5a11642478b8715261fee06a850e8f931b0437086db0dce1cbc3c48b8917021ba45c6848f09221d143a4845b08ba1f2448c41838ff6060a3e4c4d909ba1d7425981e10cf22a4c16581c310e226344958b850efa089c1ba862b0e861f2430648718eba21c45c883750c562dac2ac8999171e24b2438c75d111a221443288711726183c0b4800913c228b25c9c62b1219225e3a1888d1112221444f887b108a198c3328a390796068c44b4b8d8f121ab43868a9305962e3244bc1a50f811f8e44b87e2972325744928b8f8ef6089c3a14b8d847a1d8426e847d06ca0014003832f16c92e2e523824297132e043568679088e1cd4228848f067a2a4c5c3848b01aa143c5c2898b06ea18ac5c14b8786560f8a5c2c4dd12a92e0e3068aa90bcd2e0606f8a9296f71cbc37486db0dc226844d1896b0b9a1e243868a930ec20b2c06a84b3099a137426c892f12f625644ca877d044e1d741ba8b7b166e111c228898913fa142a59bc743166e1252397c91f0e5e2df63aa891696f7155c2ac8afd13111cbe3c687890e5e1cb45c1875316fa2e045bd4b83954623f25c0c7890e1a1e3437086c10ec212cc26e84d9154623fc47e88f311f62a4c1ba862b01aa2dac2ab855915fa23e25bec7890f1a2dec5be8a9308ae037c5bfc4cd09152df655188f696f72a8c47a487d912e21f2430c89f10c12de6113824296ef11cc52985ec96d71d745b54b758c520d241cc8a4b08e52dce15888a10f09275e45489d69077225441d4863912a218a4e7c4cb139d19b633682a496e300fc0614b6f8b8a1a245864b6d8dc21e725b5c4950c1a2da6502884896cf0e3c0028007066a)) (q (ReplayFast.packedGroup 6 0x296450684010a1e32142474b898f1a1e245c4850a971727543c547fb8a6e1e343c481e108b22e2c3fd869d0d62007c06a80df0a1e123c643c41b170d1fee29b878d0f12078422c8b8b0ff6037c00f8a0d0a1e321601a8c1c8ff7078422c85370916123c26e840106ca007c19587fa99071b6430e45238a4e148c3de4a5180a229445874c4b89ae312a640c27d11652c3e2618b0e98ff1e2c3c6854b13a931f6266876098f705b40b589c698f3181430081df02bd31de57b844098eb244c2ad891495e31a745788b630f112bfe13e890a95e31acc2e9878b03ba075430386710cea0d6420e8af090a71e2c5068c70851320544298aff051131ce19e813d15ad31c6071854e98df05d4003812f144531b66368969096e255a636c4b509762542635c37516d531a632987608ed709f43b54c6788420e32632c5d10c7e1872631c6a70c01318622d83590675317e2e8860098bb0bb417587c098b702bc4ed4c5989c2312a62bc6490ec13156622854b0a92275452c878a98a713a43b24c518ab2244a627c77f1225313611387c8989709f43b240e9903621d457f8664816303a401580c9016131264ba875b12c9311e3bc877f132531163c4878d05aa2752621c5130cf21e22620c34b08e530fe1e9882f8f8620ba449c2a9112530f63bc8777125530ee61d8c3d130e15944bc4c3d8ab6157c4bb4c3b933e26142ac8992835f06bc3394c39891a0ca42564c37882a107c1e249e5837a279261ac91b0cfe245a619c0f5023d30c61b08606985f07f4100813a985b05cc3124c2b8fc619ba614c027083619dc44681be984f191430e4c258ee61dbc4994b178b9a1d6458b4c238eb2246260dcc1b184326dc33f89a8983f1b0c3314c1d81f6030a60dc9b7182e26a260cc9e10cfe179a60bc5c70bcd300660089b30cfe269260ac42b00160e72609c0230b2530462f0859184661d2a2c6c591004a1632607c7730eda24e2606c45b0bbe1d2a605c0ff00f530262ed861c980f0974131823302c130164688c0384da22ca600c67d0d12268a5ffc91713b223b25fec48d01c212225fdc23508ba1d2a454c53511512fe63b8877312552fde10f81db17eb0744338489f800608d444f4b6f8036030a513c66f111a1afa445c131111527660a48a34915313e429c888d003d227e02d889984be09740ee8160912f11641ef83d909f20d9424448958c921d9a449c22704ce0524121489187be0cea447c6530ecd223633781d70ced222e0e9815e9113051c51648878ea6289a43fc62d112d21763a9888890a31d3c5b74819896e276200bc819002d000643f80008f87224c3e147d791261f5a416c8991059200e44c88028fd322543f447c9913e1f22427c89f10a11f8645487e0903722a442740ed903603b240bc81b102d1fbe40d87ee80632174018484b90ba212a3a1c8910e851fd644787428fd3222c3a147e1910e1d0a3eec88d0e8503b63fa80ec80631fa401840178fc2005a3e2c7dd002d00063e280008f871f0c0004bf38806007a50fc5e1143d2bfe3be8afe96eb1d4c5ba4a278b8e289a59ec6391679225e3aa889696ef1d4c5bb4b838b8a2e0a444c62b11112d2601f8b4896df18bc5b74b1f88ce2c7a4ecc75313b12f1613f8bc4976318a45d84bf18caa29ca5a3c62d168d2bd62ee8af48d031d4c3404a358ea228d250bc5d9142d286e2ee8a1a942b1dbc50a47e784e61f9a5c3c3f3170d2fbe32a876697db038c2aa8beb803a0b8a5f4c3dd0a1129f653e832297cf0b045904be5884610543934be38e42105c3944be183b60c8a5efc3dd08492216194862090f7221443d4bdd82d20db4310480d912a203243bc89f10ed2f6e068831c97b306b41024bd7887a16f253ec78b14fa1e323f1c6990d36007a010c7e300412f560eb81c0969b15dc3d0485786ea2d323efc01710ae1f7a5e9c51712cd2f462da8728979f1c841fe8726979b03d41904bcb81ba007a5e4c119063d1f563ea87bf8f7e00025e3c2c10f152f1632e84e90ed12f0e01a80d300d52f0609c813705392efe0e9829c977b06f414e4bbb88be1d2a5dcc0ef01a2047a5dbc115017e040a5dac427077d2ece32a8762953b11444b349e5854a0a7406a89e48d6f1aac54e46b58d6a007435b4b4980822d225d8c5c50eb21b243074baf85d2242a5d6c9110eb624825d5c9b10eb625f25cbc01b00321ae25c5c4590a6e1e3457e8b898a12078406a8a0d003d0c0607e810110550bfe180802305fd2d8e2a58549003d2c162a28547003d2c0e00d801d05b529a625a8b2c94bb097c12d80df00cd292e1fe844091131714582483985a22d8a409c65b1649031e43280c714b909362258838818f2e6c4328ba9018e093437481f50f3a15dc5cb8ba117161c9434b89e10cf2189c409872b0e6a23b4486891515260b643c68afb0a26243c1a4883989822c0a409cb9b10ca2ea40638813049a1ba40fa879d0aee2e5c5d08b8b0e4a1a5c4f086790c4e23b4486891b1226245454982d90f1a2bec289890f0ea6112c2608a27044a292a3e4c8890e8509364328ba9173600a42c582f701e603f43ce8a6917120934230838f095e135c3e488391743193448b4839818e20e43b1828117562e8241cc7450cb61d8c13a88fd13821a9c0a786028f93031c3e4865b104f1d8c13a88ec8f932194014858b175203f45cd824d08c2) (ReplayFast.packedGroup 6 0x210c6754dc984ea09dc0084b3389722cca6e3c4bf18d52c3633d8b0c9b87115c6e14dc58bae181a6e1c4cd0911370620180e3003d36fe06880c49b7b36ec2a38b0515260b243c54dbb8f1a1e241658a929b73275416c878c8e5b218c406872d0bd92c563a6869116291fde3a687f69b6f2a3c6d88db58052162c6d9c2f70f4136c637b82f50f3d03a63bd80e89b5f17542eb80089b5b08cc6d5c2350011350e22c8d4315f934ee1e38d3b078536a601c806897a7037c032472d8e5a2f4a6d3c8f3120623dc317837516d61b0c4804da5854e09226d1c0e301ae0a826d0c40106c9367e1fb83e29b3b03540614d9b85ae2d8a6ccc6891459365e0e981be9b2b0b4406e878c9b27036418f4d9181ba047a6c7c0d7018936362ec862486870974130827502c1052e1a583430295362651688891b1106060b681810c1d362e0a38d898282276a6c3c65905cd36162718c5698d301446344d838cb61da26acc5d90dde35626c0c6eb0f3d1c3e38785bc98d31d5431c834914aa31a2173c4e30ec103b605682e701d90ae6316837506923332120c2a9044e21fa026c2b9009a0902634c14918d21cfc51745c9868217242f64081821602026bfc4d90ec935f62928b2c9af71424211866e9af31bc42c287a4824f04ac09382429aef0cfc4ed4d758ede33ca15ac44b0a3a11da0a2c2b5028a090a323c6470c3d35ce0dd86769ae3080c1814d6f83760be4152413f828a04fa6b6c0f100f535ae325876696b3196c1404b1180a212e45ac8b109ad31d943b08655050132762628c9c83d701443ab81ea9acf19643b44c69829218e46344d6582ea18926b1c459091d358612f830904c12c8e2258b229abf0c442dd4a2b84fa28aa5a9c63716a52c8e0288d1a87df07dc10f40cf87da0fbc59640cb819e032c5914d5d841e08126adc5710f4135660dd86709aaf15ec5034d5589a62a126a9c4d30ec907ae0a481eb048d31a61a48757145e091c39e8c689023135c3f6c27f0ec904161ba800b0c4e014425c8449101e2024408882510861f3c3f6839d161211dc56684270aae144c08285bc93970dd42e689ca99b70f0c66d83c69aa30d240a48b769a9f19241c64d4d85e61e826a5c61100e631ea6a4c65d0ecd351e1a5834313b535162e68b6a9a87106c2874123824604742d580f30f41048607a812097e7077c5f94b098eba2c224e5c6c313953506350869f003d34fe00d80190d792da65b486109a7b19641e34d3b8666104c1ca4d3986ee0de44e34d3785ae0b6400f4a318f161e2416b82d914612ace3c587890c06038c5594d3585920b2c5b1801f1a6710043c44d318ff614dc3c6878905920b2c200801e99db112425c8cec9a5f112425c805116b211e2696c43f078934ae194839483db10fc2e041a9853e0754152412983da04a40d44d2996a20a8c0fd8bd49a4f056c3014d258e9a0adc13381491a492d4e3aa85c719f22d4a692c863101a17a45e9c73f0485225e22c8cfd0a5a2f4c28588970a1d34162a087890f1a0784682801f07fa16dc2e083171a4703d408e4d0581b6037c6824d218ea60d242258d1f99f2179a68ec3f5003d052e0a1814a990717646414d1b8eae0ac428e8a4f848a293c23b4d1981ee01d268bc5db1a2b17740044d138db2187a688c4ad083e2a82687c247148e3322686c219063d342e22584f49927086439240b38166324a684c89b103613ca683c7cf0fe92c1e1348b069a0b150424885c10b7610541fc87610762110a681c44911b134060f082da99ff0e94194836499fb1164296848a850b217c1428875143933ee31b8b5382922d4a634ca4f08f12bce2718c6895a32bcc2a38ad099eb31142a38cf499f327fc3ee4a778d6229da67bc345073133d66228b8b05a62c12679c5cd0f91330611382af19811eee11382ad1922091c3dd87d899e30d2c3458c8899df19ec2f345238ba2148a676c05108f133ae306873d092933a61958ce787e60d9266fccdf07313396274888e99c7180c303865306c533861358b0699bf210c4104cdd8892125244ac4e91129336e209844499b330742874cd789ba331a665cccb0a11335634a860099a7181c667c88b0ce9146628c8cce99a317843a54ccf815613d2666c00b0735332e07d850e97a7034c01a80648a47190454544298a462712176c36d07390bae17682eb13890dc6214837107391fde349888887e30fc4220410d8b8a245a075c52517a5008608680210fed02ce075802b016533262e2862d0bd9331e1af8488827f04fc4ed4cc588aa00ac24b4cc386b21222660c0530491113e227804b08ed32fe50287dc997b171459e4c858a6e1e243c68459190a2e2265dc5c7120132e6549878a996f013c0434cb5854e1e32659c78d0f161acc4f74cb1905a27122cec9970d9a26621cfc99b0d8a26620f5c8110fda1f3c407882513fe0144261800b069207ac566859d073d32be2e88c650712288a656c137037d32ae64d89d5159d32a62748c68994f11244c24ca596b22c8a0f5c3490c7211cc39e8a2e830307ac0f781808bd70d242f54ca389aa315a650c9a50d8a268a64fc5c712fd32761a48474993714f45684c999186312c4bd42ad855a05145bc4c9789d2315a64ac4d5078d324e22484969923089c15780530489323e2e986a10c0d3236005839e9917174431e8602991305242f54c8585aa))) (q (q (ReplayFast.packedGroup 6 0x2f2e13d831b063a08545e540cf819e33da76ac2f70f3d28a61678a288fcb1f942854ed388b22bf43f2c50901721f92768c2c90e921e2c0eb8d8f00820a8a767c7450cee22346564ecd88ce0022765c8a7156213a432f4ec9899a2d6a763c5410f19348e2e08d230b6d3b163be877b12553b0653b85fb01be1242551cafb15463b02761c4dd0fe13b063c58d9b0f113afe37d8a4713b13af61398d7e9d77053c3024eb98f1a2a8c3c44eb791261d542e28a7a98cf187c63386209d6b00441df41b9837200a2759c5410f1139363ce8e4d0f3d3ac62c787a49d5f1d240a882d704c13ab6312861f0c820e32618c6f70f3d11fe23f82d705b230c223fc74904c23ab423f8a770f1d3ab63a4806304c13aae15f82bd003d3aa63c68789059629da3e0c3cb0f8130c63a2801f14ee30c2753c375166d3a960d8829c9d471d343a888fc9d43108c01444df8dba1b7c014405580aa137a6c7c2a3053a03e46c74e9f853a0a7c0da8e9d8172007a322c6450dc63a6e1c086229d331a5c3394e978a7214d400f4e9588a2156458444cf88ae133c2464ddf8b8e377a749c1dd02c93a4606a80c49d1f34dc3c58e8d83be0982023c751008e0912693c15b1a4e181420084549d1716ec2df83fb08850eae2bb8b4d0f3a080c17e8e3701e612bc1d585be9d1315dc5a6879d05f6288425484af08c601d2743c1e103be098a742c05d04e2301a1dec64907820ef427480109d070b2c164828f003e27bc1ec850c9487107422f851114861424710c0d71c413a0601980748307060c6644e7f8e8e18846048a65840205d22a1c4d314c914fe29f8543003d39e673c89bd0ee2264a73cc76d0eee2642739ccc71cf21a743c389d50d4a035c0708e7304620a8c0de83429ce739cc4844e7d8cea19bc0fe81be9cf701dc0814e799ce61e2c16389089cef19bc73b867298571b6c61586730f3e39de2f08e7583f606fa739c77f198e244c6dcc53b0a7a34dc5c54cc79b721e225f9c35f198e18043028bfd17e5360e13d8d829ce3106419883e09cdf0f6400f8533016a142a736c64b0c3d39ae11b80089cd31bdc3d24e2181ee3882733c0d90239399631e861e9cc702e41514e6186fe12a272fc6cd1201397610c8322884f19e4213871e9cb705cc01441938326004272cc4430b6d395e48387a7120539562d681191ca71f8c3924e5189a612a271fc3491c7d393e3e488ab0f31393608082f50af600a2725c3750d9a2e0a724c56f00511e0e1a484b70892171458487831089391e1ee83df071939161a484b70eb611242e283750c561e0c422886d16121e54306478394fe29242f3878308e5390e32c843f09c6359c2db827d04f6004469e83c506522b82720c34906ea38fe3158b829c7b112425b885c96f71ba43738b7a9c770fd41f148d3925e05244694bff97fe234271cc26711a138de07e82fc9c6b00642aa4e33926a1a244974e218076030a4eec7a11c421e72226c62b0c52257a075c0eb12d214744c34143889a050c4ee4e3185be144428480d707fe1552717c77b169f32fc5a7408180a209a40404e2d8b1238ae378879c9c531bcc3cf4cdf896a11243148375069210ac66f8b089c4f080c37e4e2587860f141fc83689c470bdc5c24e2181fa28826f9c14914a1366610080289a371d7448c41eb84d607aa67dc44b1a3532be31f8cae9833198460c4b198c52366237dc75519f51be63ac8b188aa31be401386fa8a9b153400d8550820b1d5c08241eb8c7207aa68dc2271a3529463ab8a509bcb1b0c6f242b989720ae2591c22716452c463ab8b109a5f1d5c6974caf8a4632ba60cc74d183130e622d8c389b97171c6e5456b8eb615aa59fc757167d090613382409b331d346cc414584ce0512678c63719e12c3e3ab8b0e8a331dfc28c437189760dc2670c75719c1222631688889853108c6144b198b9a2c623fbc62d0fed272e31789ca961b171c58642b58e9e0ad2227c757089d32463ab8c90985b177461648938eaa224a675c5e119d536363758d8c98c317546304cad83f232b26ebc4191be517de2fb8dd69b2f04c46cb4d198076346255fcabf0051387e160878c9c3b000c0aa8a5c910b22141b14e1b846e1d2a70cc49f0ec1385e45384ea8d97000c03244298d9610a270ac0050185384e3268a3a9c232d5c3a54e0f827205d2706c13102c1382e163878e89bf137c2454e09808a098a521c45f1485381e001806a9c0b1b6c701c2f30f3d3806003838c95771b8455d4dff98b22a140324dfd800a01926fdcc4b00e937e62e2860e9bef059c09d4df5825e05826f9c331071d37c634b87889bdf11442b28b089bdb1d3c294834508e537ae31f87629bd30c0c09b82a48ad701cc2b584969403119c5004aab8c76002c1368aaa9bcf0f7c284432d865a1d2a6f2c62f0b9a371a19ac335071d378e19a83949bc303041514ddf8cfe17a204cc09900d931ae2248c6a9bbb0cbc1b44b0d8ea618d45864ddb8182143a6ecc32f06c9375e1978da09bab2f040ba4dd3814e0294019807a9ba301842454dcf878a34ac1e34dcd85562422580c63902922c044494dcb8cf6198a673c9c319cd352e002806699d706f433a445584be096c06f8454858b0b0c162801e893708cc2eb825f04b6180c30280df080211560f0801e88a728cc4218ceb092a126c369873d08a611546a54ceb9466) (ReplayFast.packedGroup 6 0x28247ad8029017e04042868b8707b206f41b186710c82193c3804f5b846e07fc789c1b7027537de17d802899b3053411b8221000e0da416f8367003a0fe41d98cd9020200a454481b705de0be432e86591e96382c7898df69e97248479189b90f5e2532791c7a71e453cce4da867b13713c4e3a2878f051e143a66ccf130a1a02fc01482f90cb216dc796476f8ede3cca0a6c007000605343a285f306d20b7c00d8cd90a1105361108f4b0ca605327accc0f0ef224da7abc20303f619c20a6c2211e960ec41d283b3000e0cf41b482df1e92006c7a3801d029a19740b38a8505fd3d564de8f53929e1ed44dd4f339e6626f278bcc231241053600180c30a1a00a40fa820305ea15c42c0850f0e4a30b42238789029a19740b3414d827a189c0a68f169e373c6c4d3875312e53d464dc8f4f92163d363dc89149e97001c1b383630bae17fc00d83f31e8f3d1c7a4c10101f214327a3c00300522a2406181fb0a1e1d2409d4f45804a3d0e01383048c33034c0614221804a088401386190609070e00c81c29e831934796cf291e593cfe47d8f3d920e1eb44814f1f91f61ea448346198c3211642c28f1e9e770ecc2454f3991fe23dc48089cb11e53c9e312865182721d2a30cc0070c32175c2ff865107aa338a785c97108922602328c221004e009432883049a8724a422489268ca318642ff85d70442009400380030b3a030c00d8ce28c3308840138025000e000c1b482df0036030c182859d8b0a1432110c027046e08847858d43053216742eb85ff0ca218f4793459d9e16350c147878f08b2088400382e5067a189c32c864306ca0fcc67586190a12155c2bf856f17563ce409e89211e66247c2ce89e110c621bc790874d0bd93ce622c85090afe190c5d5856f0aae33ac32d86591a860a3c3c782e50c4e3cdc3f3891f0ede248479c859d915a1e643d4859c9e73218c4378f351e413cde013802506053cd64f08ea318313c864d1897b134225641ba86f8983317b460c8901029223925d5cf2117562612799c76d0eea26d2795c30f0e493c964d186cd13413c2e11080070cb219341b346198b0a1b9c7854221846e009c30c8d4308b20a6430d82211e13175c2ff86551e4d088611b861908b2186c6a1828f0f1e02e414c8f0900060cf4795857f083615bc6758f2507660ed432e835b0916088400f4f258c4e3cb47928f2f980226ec4d689b3134a26047988bab0d9a1d345c14f2b846e186422c8d43051e02e414c8007000614241ea841906ca007c76483b3076a1974245822196560882605c9bb1302157c4cd4221804e00940f18221061e0c4c3f38dd300c9186e2ee874a8c333c2401380070c36175c32985ff0c7e19541b1861900360fcc2bf856f19d63cbc22387890aae194c32a80150c7e000c3138f33181612cc6a28f2b0c4e194c31f8f251a8b26044dd89ad13663cc43668d449e673ca44b089b9130626d44d78de511953cc64d6837512bd3cbe11b850f05323c9a30dcf09000e0da416f836707f20e94324861b0ade3ca43c48f2c97571d645d54f2d93723cae4de87ad133927864f089a30b9a2682794cf2513761ea44cd4f258f4e3c92605c027004a0c0c60587e704fa01ac0514f2782f204ea792c7b3133d3c8e4dd87ab12951dbe3b6876f136d3c863ae8baa8c3733ac2a884248c333c842ff85d71e1208dc00383630c360fcc675850d0aa20a6430c813a9e43175c11b8bba9e1308dc01380070b0a3c242eb86530bfe18fc32a874b02f2116409d836305320fcc2864f098b0a3c2422c8f1f8a123c5620e879c9e13001c2c28f1505e608dc013833d0c4e0da416f8367003a0fe4284850d1e160ecc324865d0e8a111c22f82991e1205e409d813d02ce3c5e765891f1e323c5c78ec7b50f66250a78dc74d0e9e25aa78ccf191e3622ec25e89689e3712d425c88c09e3325e44b284c311793c5e4d689a512e2266c2e2852516ed346e68d89109e2b3c4c1ea89eb0f1d3c4e286828f0f1d3c4648e8f0f8f66245230dc5ff0bae08dc003836307e60fe4286842505320e4430d813a9e1b14944a14f0b8a1211641b4836707f20e942124f09996e16da731c3af07f20d8a07bc2c51cc500ee07b803b00f53c1e33d8f058b8e347a781c9af0a3a262a6f3c37508920e6451f87f4969f08e415246d188ca379a340c16d0da2183a23ac3f907fe1702227c5cd169d050e1a48a7f14921a04517844f08ea050c2394f0185ae1abc3c54b0b8ea62c2a77fc4591a862e1c2874efd8a6e116465987890d3a29dc06a80df1a86143c5c3848e9df71c9438f81f103a2194410e4ef9965a11cc22589769def1bac3d24c5b9b5a1d2a598c74704bd1cd60a78a22815702ac62d472b8e6a1cac5984ef58a2a2c3a730c6e90f3d132e2658e6097fb12345fe80649de715ec3ce4e9b8dea3a6a323c6e10c8d33ee028892319f62532778c38900113bbe2e0857508853bb622185c08e6719ec3994eeb83ea1c9265bc4230202284a084c109196d3ba6393871f03b60872773c3df1cf93b961c580289dc703840334ee180220f121b0c01f06c2122276fc5db00113b76209838c9db700540524ed986fe12ba737c5731cdd3b5e224875b166d33de2018cf7063e0c6c06e827d003e075c150829d177203bc11c8531018933de20181db003e035c6d1829f03e208dc10f86970381)) (q (ReplayFast.packedGroup 6 0x1444002814c838f0154320852d196e071c0808f3b00aa32dc32085370a5a3cb40e3857f020201543208029040614b47be8cb71d2e324c17f4eeb84063baa0e3ccb700aa190429b852d1f023e7c02a83ff0c82120465b85371d2e14b41b280071e5a071c32d82ff04321d9454283091ef53ec67d5899d0f6225327d5c7ab0f52250a7cfc0550c8211640138b871f3e00147a94f9f80aa190429683ff196e14dc1b28f818cb23cb265bc0550c8214dc2968cb702021e6c2c28f809eff1d3448b403d8e963dfc5fd803d1ee93dfe004807b04663dd605082809ee3170c31289e0996f190422c8055196e00147b0c32b1ea532de32084591e86015429c83ff06ca32dc7b086490f3a10742888b4901853d867a180289ea70e942884f43804a03e45c38510996f0154320853908b2009c0118b870a22030c3248b488c8301541ff8ae11bba32dc3204f3b9e86164a794caf918960bfa65bc465000e001460dc78b0fa734dc5b2464180aa0ffc1b58ae1051e0b7c19e8641196e155c6128f1b05ca189c32c86491242278478b8f511372306c3e989ae99cf00a407985be996f015457083ff06d60ecc16f828f0c82196448f8f531e5228de2df83110ec9190600283a508ca1444080879b0b0a15c47bf43a581ae053607c80c280ab05343208055074a17cc7ab8a3706b23d847b88f3a946f0e943298ce700aa19047c98a3693a70b1413043a5996e3d8402a8ce7074a3eac320814d13a60d440044f719f5600224e9cce9146d0e9665b845900aa19040a6820305f207ec7ab83a513a61d1c06083d919d20a8c1d9848b00b2007c16486591ed53cee500800899cf0534320805514021b440044cb79ee2015251bccb713a719bc33987450532143a1d2c2031386002202ac3a51ec2190402a85f31eae05341ac8a371eae274c00443a58c8201542f98f57029a0e945f4c101146f30a401443a58c8201542f9814d0da2194c1d249d388ce2fa401443a59f263dd41b1405580aa05343208fb11ec20c140a686411f623d8402a845913a600a2186c4590a12142c67486191e7501560a686411f623d8422c8027040607ec0fa8cef1386339c1ec800907660e941d880550916186402d803300b22bf451b801f1f3e164c32e816303c60c346914f9f80b607d40fd82f50f123e7c32e81629f630b7c7a48cef005227cc2848c290846377400e8e769eeb007473e4cef840606bc73b4641829a19046778f7506b23bfc7d7c0c100113dd60a6864119de17cc3298f931bb600242328f749f5b280475185089f5700a420d8ddb88ce376a677c78919dd2d2e11a8b4a9f33257447289ab12fe3e644634cef99de19043268f6a9f533d444904fa79f4e25cc3ab89049f4f1d443a788f49f4b12c425484d71a313e867ca8fa09f47098c30c850e9f4324e44db897512c6241c4d88985044e17346f34f959f3a25d27c9c3f306560d8a677cf930c82053417a85f313e63e544fd8cee9f273e4c17f4f9f80b6016416e81e3003d3e764b184b713093e6e4db8963137626144d88375089217343618b6a9f330dd46664f938c823e4c2b887890c9a3d927cbc93f1276251c4e5894a9f2b00945c38f489f2705344f9850b0a1203e45c38f89804e0bf2677c74b0a16142401f8ea28c8333bc320814d1dfe030414b8009065e11643a54ea386560022320c78919de3d8422c8641060a3e247c984d91d46122a7c9cf61060a009c2c98b7f1d47186477f4b7d9d462df2469c8d311dd2a065408c8c9cbf397c47f4e4b8cfe392a7c8c9a9137a26144b18c2113623e3e1ba8b829f1b00cc0044f8b80b600227c4ccef004e11647c3cb870a113e16194838c9f0726d436689ae8c8333bc77f80f90c8216143cd85711f033df47bfc02903ea0bd43928f649efb0ec41fc84408c8333bc77f80f90c32116428483f3065619027bdc16303c53de62248b6a9acb192c6b24f77898225e27bac50f1ee70a5c3a54cef99de3dc616f814d13e6143c06082971edf0024197874a96df26dc4dd8b6f130a26c44b1885f1466272a677c14d19de0b7c7a4830505be00a42c289f30a113db61ba8ed6861b0c342e04cef8f1233ba7a3cf470ef21dd44994f4792721df44db4cef85be05344f9850f0a1233bc7a38f6b92423d9e7a8891e9ebf11245a94f518f4e247230cc0350c313d1e6128f1b0046193c4f9862705ea15c42c086491ea20cf46008f5f16923d1c68d89e10e9608947b34f5f9e163d7c7b4c7b512793d9e68f89169ebf3c2c2248f5b8f6a24fa612cc25126e1df44da4f47865e0022677c0230cb2193a66cc9a912ea258c4d887831309306e4d389b519de26e25b7cc1b1379193e1b3836b000a2dba147c3b107f20daa110c3a506520d9a0a6c221029a3d84014864f1e8e33641474f478bae17fc7ad428f8c9e08840a68f6100520be477f828f0f1e0bbc0fa8203000e3d1c7a54f539e463d4a7a3c6590e4a0fe41b2464f844205347b0802903ea07ec101864f0bae17fc3388f5f170e3bfc7a380d501a21e3c326875f09b20c8c7b2c91f1e3b3c7448e4f6389420e327b0c10101f22bf25becb7d12093d7e22c80031dfe18642454f5d89b2164a2f6c7550bd93cce6008f33134d377e3a68dde8c9f193c66cc5e11ead193e011814d08b2001c0018eff0186186400d86419e760d920a6c221000e053466c85d70bfe) (ReplayFast.packedGroup 6 0x33a41b28f9f19960fe42b78009046200a40db829d0576348a752c23106b60b1400f8ea5001140361188fec9d473a8c570865315d54016014816f1e253a8e14c803d1d46376c705900506d20d9c147822100361964324900d0012403c15d8f64a01f08c414e81311fc140366ed8e0b0462356c804800919d615447dc8029036e0a7415d8f4aa017140c1525009817e15cc2865005853200f470585ff0c9a1f9c7b287e71c164012803c90f0e9e247a802cd5b1e95400e362891c9e273c4c01450018b0e00a27ffcceb00113ff633787fd0e013a8e11883f305be0b142ff829d16a20a5406089bf03623a8a14ccff105323d4c3c44fe78c863cb214cc2991fce3fee4908ff7123d304e0138c129fef1ea448a4ff59f6224827f7c4591f6a122a14ccff509b233f47f8829908b23fbc32c8ff69ff3297c5ff89089fef33a47da4ff59fe20d9c32c8fee9fe70ecc5424ff19fe23bf47f8865315d61e227cdcf9b12e93fc63268fef9fce3daa7f6c5f30e953fae60880089fcf3f9c3fd87890f160ffc57089ef03ba17cc6714fe7807a356c7f38fe29fd326844718947112623fa7f3c7a11fcb1e7c2c3858514b53f8e788891e9eef052422484b516ed31b663689531eee25927e0cfc113053f86130825b04ee019a5b8c7490a1e332c5b84fdf871e12ba5afc9af130626e44ce8b5f12c13f2665b8fc911dd3f7622f856d0a113f6e38e83209ba3136c6e84d7d936a25fc4cc8d7d12dd3f6620f838e994f329c4ba4fd78ae63f5c2864efb9df619c27ebc0ef0b793f560688b709af70f746bd4fd38416078a7e8c0d516e13f3e1ee856f0a113f36285850f0b0a2e1a7e5c997154e255a7e4c2b712452f6e06a8bda9f8f1d2c3cf8b710e2a0354068831e9f8b243458489189f871d2461789f29b27037c6c94fc192f214944b24fbf8ffa00a213cc31b063e09e45dc4fbd805230b400447fd8cde07f433a414d930625cc48287fd119502f605e8008814f053477f80a7091539262b98e489f77053477f848b0b0e18627dbc5e1037219c20d9c5e1036619d202cc05900113ed628480a70a1d35b65c988ec913f052446840a781f61862051c0a7113e35b405143b187660ec42db4fb3922e246c61a8c169f3f33a41b283ff0a113dbe0a489049ea714dc57049fb84261c9214cc52d15c10536284830d004a2e1a02ace61005100f602a83ff007a3e7c232832b065e0a6464f814d0bfe0d643268fb31f6a00644fd802906062f1c2aa856f1ea53cee79d86c90d8a26aa79dc9ad0d9a26ca4fdc2ef1ec20b247a5414d807a3e7c14c8465193e0cbc19580551f6e14b429b814d1f663cb20a6c03d1f3e119419780551f6e3a5c2438299193e0ca419580070cb627ec79d8303057a05344e9816304e609720a6c0551f6e3a5c01e8f9f08ca0cbc14c8c9f06560ca44fd8f3b060608640038005029a3dba79dc65b03ea1d2c4e9814c93f70be479d89fb0f3a105c0144fb7807a3e7c14c8465193e0cbc194832b00aa0ffc1b5828f0cb2197432484651f663ed400c85511f6e15547a582ef00523ee62b784249f6f2f1c16483031ec2274c3a54fb593de007c2998f2c9f6711944fd8f529f3f01541ff803d1f3e17cc2ff8ce308b22fa27cfc05507fe3dcc01e83690a5a14dc79682f31ec9274e11889d29ee7193432c83649ec307ec0fa81e29d43144406b855485330cbc19584650cea3d5c4e182990a22040475049fb85f227ea7a9cf730a213d0e0da86749e770be417d80290b0a1b9c2124c9f82023d0a5f4c9e90e9529e664f897a93a708dc0b142958462274a146c0fd0051053614a828d03c500f602a83ff029a17cc2ff803d1eae29e45f4864d19c614b429b8f2c97d3001c5f4812094f300f40a685f31eae17fc02a83ff1e52048432a865319c6005422c8539090e12043a58dab1e760bdc53c4f3b85fa38dc07980a11ad13ca627c879b0cdd3c5612d8263046a019a53ccb7114f200a2090c465024136ae3a58c111b55048600283df1ea500f60a685ff0be601541ff8f15007a0d64090864d1e523cec2988f6a9e77040479d4f29800e001427b856d0e963d847944f819f023e7c4cd87af12853e7e3d687b112953e064cf89bb0f72253a7bdc8eb120e33844664f298aaa0384071823b04c609cc17f4b858a66007a320c1010afe2a2401482030c4904860a6803d000e001478a810100aa13dc2f985710b0a1d2c0148f7d04760bd47758a311ec900f678a810100aa13dc0a685f30c8214b41af8481007a18fc79d81010afe1d2c1c78f29095900f602a86410902121c29c814d06be14b478a810109ee17cc2c085850caa1d9400a8b850202048401e4f6195a60bfa78ac0551e2a00142328f609e83038407182609e2b053402a86410a5a14dc7a080550c8214e40a684590be63d0c3a58b710a223c545c34cef9e72240a5fdc9b512c2260c4d789cb13712f7e101879c8c8305342ff85f300aa0ffc67143b5862216fa0e3c97112d21ee449e414d838e01540a684f919de0404182810113f5053602a814d0c8214b429b8f8100aa071c0a6864106a2121c1d883b507660ffc67f8bfb05ee0bd43ed8bde97f7116432e879d04060bf471b876501e603e405082810a2230443358bfb001132de15882ab11e12f7e5ef80288c830b7c570800508ca3d4a0a6c3ff06d633a41b284590a72)))) (q (q (q (ReplayFast.packedGroup 6 0x3672053c46d00aa0cac197822108ca001401e8279014e356c7e685850b0e30746ce8029003203440e282230cba3d94327c31f07de1e7a111cfcd183a006c2c08d5b067a189c1b58fbb09661d7c6188bd91e3a21aa0e2c58708ca3f340028c1d0036356c1958581000e0cf431385ff06a60d6431f8fed18da21ac11d81c51e39029e13c846d00aa0cac1978221007a029c79641c584e628a47d140a7814e2f6c19584650ada0714327865d1e963fcc111464f8046193a66cc9e119b1088e5d68c25124224746b68dfe838b2f6c1958465000e00141a98357004e110c32a863f1afa15442878c1d003207141118177040935f66be850e9ba309cc12d4d7d983a2f64068875f0b81029e796835908ca029a5edce491e592c7621186fe8cdb15cc014427988da0154195832f0442119401e833d0c4e143c66580b90cda3cb47b2879f0b0a1604360802917b63c1461881f71e662df44f08dd11ef209e432e890f054e31b44358d1b1f2e179c42f886713fe28cc3e788a31afa2c747e085251f953e5e4ca87b313493e564b0897311d2269c4ce81eb11953e467cb89489ef32f6c00381630cbe0d3c5c34dd186a20d5462c865f1d562ee47bc466d80aa0cac232850f0172332c2368557065e088401e86271ab615bc2b680291e9619b46e8865d0c963e526e8c9211e963c143368f4b0ede2eb46e84f0584620aec1398c9c9ba32f6c78d8f33065e0cf4313874b044a37446ffc7a7136a25cc4748983134e3d7c4824dd193663c2c78289a499b3218c43785e71e4132266448c171201322660b8c8911c9327614e81f1063530664ae88e512fe24044b788c70892371c6344bdb8bfe0d5c5c3ceab170e007a336c00509b237fc245446d8f1219b4236805506560cbc110803d1fca3fd419784651ff63f342c38fc697b32f6c60e466d8f1211b402a832b08ca332c7fd8585149a00a2237c29113a6078a236c78900aa0cac19785730ade00a43fe846d065611942b986590c9a11bc327c64f0a1d11be32680a789b2029a236c05506560cbc2b9856f00521ff42b6803d1ab6190c32d86590c9a155c2328007067a189c28780b917b216b42d58dd11e360dac00e816108da11bc66c89bc88df3c6c4f0846f136a25844b989af1f36260a237c7ab128a24f449f89470f0624ea236cf1b0b5a1dbc5d585570426046c3f387250d823e4478d89e1123e11b43a0846f183219b442f8843193a3db66e38953098a22f26e3c4b7097222e264ec9110e823f12237c95912f626846e388c288db3c6c4f08f6d1f32306442f88670fc21f3c336844908da11bc4a98c9d117919b6336896e9f3325644b584c511853db678d89e11eda306442f88670fc228fc7cc866d1f7f11244884f6d92b225ac4bd8f6d134137465d58005067a0d54245801f1bfe083408e87251ba21b045be891f1f223c263d5890a97b30cac232850f017215cc2b780290ada356c32186590c9a0cbc5ec8f1b0e962484148891f1e121eac4a2893d127e251c722893a9f5b20dc4218fc497b3190c32d800709b20d542e0801f02ee1c743898bd89f371b3474e4f79841e0c7a784c56f063e084c0144e9d86ea12dc7bc4e4b91ea052446c4d7b858a0a72643c9d305392ef615e8b87835a3f4a336c97312ca2544725896c87e7112458443b1882a108c392422188ca332c6bd8fbe80ab00f414c82210f12015450085091d3a0fcc7b987a11e5a19b41d88fad170e33a411b861b0362009c784466d85320fcc7b9803d1e96002415e8bbc80ab0a643c48221007a19b46438ccb00aa356c2c28029149a3f8a02ac78900aa3daa7cac91d123e1e9c7aecf951f35015614c822100aa1e243368c871bb6002411b850f0172332c01e864d0cb23dcc1b3801d20260a7417190111eb9404e0db8029202315bc7fd500d9fee24827ffc9a90f5a26527aecc5900ca122c5bf8f5c99d71b3448d466d807a0a646758fff007a0a6467582210cda40164f3874a9fff376c0044ceb99d61414242466d8e8e14143364bbd846e2ef2242c237090927ee37489fa9d3b142428583f31d393dbe05f82a49e27107c21186249cb708dc2ee8e5b1e253b360d8813a84430a6422c84671d9a0b7c7ff878904413a9648e86fb11a1088622c8ecd06ce19647528f2d1d4a119c76684591d460d9c32c80090aa2088416f828f0e920a6401e90091f7200a40db82a50a060ec2752c4591d9a0d9c32e865906d200747518055007a059c23387490e8a3a940044ecd88b2119c14c86531f263ffc3c4874508b217fc67183f908be3a8c32983911f2619343a4829900aa00f419e8ecd1ede15447968f4b1fae3ee401481b7054a140c2de85b7023612cc7d4814d9f4e2fec5a1814c9f6326b43d389b09edf19342ff87490e8a3a92435cb5f10d62fea752c7a10f3e161461786fc9d4718fc32483669c173dbc4744d238e921d148024bbf9f8a2442242c1bd0549015614c803d04623a8c02a83ff090e3a5c1628bbf052901567518459053208c48068055076612143af8ce904be1d2c6ed81350011015675184590916016c00482991d46382c22c900d1a4600f42458ea51f3e33a402a8921201e04d43f38fb0a01f08c43a5405588b2332c245805b046216143a580091c1604d402a87e71ec93a9602d80631d49348e75184d919fa016c031803d08b2374414c900d1d4a) (ReplayFast.packedGroup 6 0x16f430cc0ef0c3140f607982fca0770fd42884afd95fa358c07c8618a0732bf430c8d628a570f742954e9983f63a6427c8df0a0271f8c1d948898efa404a341c683111140de4ac89a112d60fcc4bd503592da25943278950a067009401386e705fa1e8a0a1c92f11de24cc4928143124d40c63ce902f8e1a1e22816c45f0b02408475087a10dd200a4815c58101fa03e428883ad0a7140a62b88533023216f2813c2f913ca0022812caaf0b0a1102615c01b003a30aa811c6710e8e0a92416c019105940862c0879c985730ac00f489188ca2242615c3d91855012e025814aa03f14dc22c878d0f120b1c69b840107ee3ed46b1501d93aa14f44f6878c9fe306d46f04f1593de085418d4c4d8ef23132769c3df0011017e02f8cfc84df09bc16889ef02ae08547f8825b046605ec0ff831a9b7309bc168853713de14f40ab8f1490ab36e4663452b911a3b4a00bc01710aa14aa80dc52f087216da80cc9710f4e25ca80bc9810f4e260a1f8c72507e219ca766c2371d993f3638b8fcd152540560fd829ea027089c3f04bd7857a3aac4358bd6884b0f5421284049cab084c36f8e5496531424594850c884b1c34212501194a62d1a77fc53715f637c43c48a931702035477f8d629ffb1abc1698790835f1f8c36f81ae9fe73aac177831e9fe309bc0ab819496732ce47f3c2390e953f9622c84889fa724a411388f69f7724b411388fa9d3f3aac74f45fb887a3eea1e8c5fb07a1382609e8e089dcf001c2ef8ee68cd302e443586691f9b036c2de4fc78172144207bc23101ee007a4f2c5e1046e27925c2c23917091b4e36983790c193b4e74b8ed29f8334dc3c74fbb8d3200f47dd48918bbe224236ac16d0daa37e27ddc69907b23836297840483a7074c706434b86961a442f34fb981de0346068811c9f4705246ef4f9b8d9a25227cac9310d9a24ca7bec05b1ac535f60128573066d017602e8262875b12c41d684aa905b1164416483593e62d74004482d80c635f21f6c7c7106a0e6c1ce83ed085d17ee41682ea807717ec01d46698fca14343a4866905453de6224890e9ee70f8c6ed4f4386760022750c585140d38d614b83db0a2137fe16489ee9bc308e46f04d7d9d2e123a5d7c4650a16142405c83d7003d2e160608a0103520a7c2888e9710d6038c1fa855496a30af45e08ecc876f16f41db85ba90d714bc5c245399bae12c21d9c3dd0dba19ba1c2c3db00510b7e00e8e34814f2d4415181fb0381015622f8511018206c40d68009070a053201ec0a7007a1e8401d805507fe13dc29685371fcd05362328029017e144201dc0a7007a1e8401d853900aa0ffc14c814c851f1d4c487403b80aa0ffc29c803b06d21194053803d051e356c718428f90d614e402a83ff00760dac1b48465000a0ecc14782df014e38c42888533018603bc2df486b8a7201541ff803b06d6197414c836908ca0a3c6ee82df19fe029c01e8e310a2214cc05f801f1e86154421280291e963c147bc403b814e00f43d08055007614c429c83ff053221aa01dc03b1fe20cac2328539014e01541ff803d175e356c7504d0d804a30e60788e8a975f01541ff80a70a7200ec7f8846506560d4c14c8005007a144406b80c3003e155401280ef1e963a2c3af831d03b20c822ffcbaf124117ce29985b11a1a007a01dc0a7007a1e8432685ff0be614e4053805507fe0cf432a865319c63e4c00284650652144406b80bf003e3d0c4ef803b029b14c4435403b81ae00140358551002a1554728803b1e962e1c01484250b5e16cc050891d029a2ee63d3892093bf0b141188fe0829b25cc0a68dc71305270e3d589488fa710dc7dc4539814e00f43d0853884bf055c12f453980aa14b443580a700aa0ffc3268f73000a1964674852d0a6e3a5c29c8459007a14443e989c3018600940118f7d0e06324c7fa49c39fea0864755831f063609f45dc47d38c9a19646748459014e144402a83ff1bb23dcc29685371d2e00f44e189df0ffa1b7438a81d5005203bc18f8ff48c9f1714553417784323aac0f140a780aa0ffc053817709ef18fc324836a82ef01541ff80a7053213ec27b803d02ee356c2c285870fa637741b583690cba193a3e9c1770b0a161c01e80551ab60ffc053829909f613dc2f985ff0caa338c327c005000e00a432789ef0f1611b43e94c1d92f223ec69788c08c9f15547b2801901ba038c327417780aa0ffc0538299007a21ac60e8ddd06d60da432e8176983b01541ff80a7053221ac01e85f30bfe19540bb8ce290d73cb45678f8082ef001c27c85310a6615bc2d38e491e96007c7fe855102ed0a66326865906d5029e02a83ff007a120424385370a5a0a6405385810b063fd47968f73000a37ec61c42998c8621ac79640a780aa14b429b8e970a72120427d83ff007a30743b28fe51eca029c62c827b1866197c1a8829917b23aac0e8831e983b015429685371d2e13e41ff803d1fea3cb40538c13043219646ec83b11efa164c64980f50e060c7c5edc1d50ce92f6675582a093cf2e4447a875311f9029e02a84fb007a0d6474b8299014e279c0d4417784160c7c0bb81d50409282e0fe81f90c4921ae2c28587186200a2236c2c91415029e11b81b10549015602a800508ca0cac19781c5014e142213cc6ff1ac9088e7ca8904844313642dd41c58f1e143c665874b0522)) (q (ReplayFast.packedGroup 6 0x329c2c8c3491a3d0d5622f850b0a12375c7d24351930225c44d28e3d12bd097e20186be844325d44c28b111199055e4c089711622232202dc22102ae00ec1a8835506a2055c01d822101463a5c0ae8c8f00b609461398a1480b7088474b8157007605746478c250ca641a422c825f105a028c313825100b600242ea80c30c0e0e4c33c8c610792247448d8d1b0b9a307c36188790907412448843518146055c110803b0d15097e2eb859084a305745988e870c0d055e11080a304a2197413a825f06a2055c1aacafd0f41055e051822104a209d46bf85351d2e055c7b287651452120c131435188b20d4212fc2510442028c41a82750cba1164051825f06a333a47cf803d0a120d5435f84871d0d097e32e906904ea116441683511fd63df411a805b04be3a5a1a8c89101860e4a128c2210146197c26e825106a21ad401e85b1150a3d9250ac7a10f3a0d6e1ed8e2686a311646088a15007a0d6c1a886bf03c2077c5a58008942b116460884dd0912123402d800902421e82128c2210146094441ac6b5007a1a2e2d88f2c8beb3cec36189b684a3028c32f845904a200f41ad83510d7e07840ef8b4b1fd50946051865f09ba1164246805b1822002460682510ec916c622c852d09b21222110c91f0ac21a2c01d80a3044241ac6ad879d1c4e40e420b841d07b628548148273150a28a400f8b290bea05742d88be10c0d08862b0868b0ca600ec2e982211506356c3ce86f30de20e4c448883505fa40946d5860708ce3eda41ac307145620d2797c7b312d115862b0891e906b242c41a82731c3b08cc70e4eb580f2010a345c91f0d16158422f80a314271e84521879d205638b45094b6f8692258a345cb6f123d005e224875d069212dc3278f8f10da1a34345801696df41b4051906f0d6a00f475a8b6f122d3ad66ad879d2072389c5108a15082e107475a82750eca0f6c5149029003e2ca410a85b106453ad632f8ecb09c63ad25b7d06f0146189c7aa865d16de1e9c80c895f06923cba5b7cf1b12ea258c1a48b6e9eab028c836865f20e63d447aa507389c62a12837c9171e36028c313906f0cba15843ce86c10de61bc468d8b99123a3da4838c90d0d120d247c78f5aa0df41b4051865f09c62a145afc91d145f1ed4485456181463ea2214c0cd1271073e4ce8983096a11243ae85c5137225841a483750856337c5af8b750aba1584411882114fe28cc51785e70c9e073c214506d923e41ae0518f108443028c11089211eca1f6e3d0879d0c330bd417b87da8443028c7a840cd8f4e24d2051c919019a2abc4908221123d0186030827709c2028a110c61904423fda834c4cd1c6118663268f1b0c322e8432c8a8320d141662e290590eb20dd47228f8d11b223d445d826b13b2203c4048a0508a61e5432750698cb2419e48689111c8a243a082c10519c141964048892a0c7236c49f88f704ce089c59e506190961fd27edc4e715612a661398a291531029632c865b002a09f408d84e7014a16fc6e980fd1fb5416646d8965117a23dc11382b11f5709ac59e4f8d896e12fc45d4e098236139c0528dd301fa0c7254cc349153208943f0885f106e28bc704847895330d2412e825b008a04f454c4ee7825e002230cc64d1e360334557865b0cb22e842e28fab0f52237c4ab8969125a39144bc86191c623c7c7dd84d705622cf413588c09a07340c46d4e3188be4164255461988be09cc60886191bae144428480d705be1f8c0b08ee71cfa002401a8b308c33117c6088e3109623e9444884fd0a163e341ec82df0aaa038c60340cd923e033449086191fed417e2af8818a0bb0aa459e40179492005c596505ba0b6244279ac3491e69298600280748c33033432686590c4e2a0c110891120b62462110c4590a5a298426c82210c32122a82dcf1b175627844908ceb121a247c553886d14fe3ecc4878349122d005e00b84789507134c22f8a8320b312a46eb84fca0af2614366897ea0ab25743668962a09f3c944d44a15804a006c29783d51651033632686590c4e1e848168ea10f3a1b0437480cd209e116401482f701f2346c28883c920a628544885053932e26bc3db8946942b285448f504990de412250ac9e1142a3f2c55390518f6e24ea50ac86d10ee246c50a8916819b1e74386803d019a413e3ce902d0c9a1b0432c86271a36244448c904d9e36243c48f8917121a30d41a48f8ea0971f745029049954e2432823c4590a6e2e22521c79d14861e826b1c6b10a761e22066c79d0e26358a00bc0cd002d38861ba844e9487290c71344fd8a12388428841b393de13f435281b28097014c02548ef8d66054c30348b591c623942e688d911b62394467844911110206496892711de248c04088b4a08b10741f15043800e17545b250418a621e7481c904108ce2c843d08d9d2086389a820c79d0a624102821c41d0a194106284841d1c4e1e827c4c97b1302372c4be86c313010f6e0128f888187009400283db0186144281fc915121e23b458788b29e87108420e8f42a073009401186fca04b35043338533204902f628881b30179409605a850c9487108452145f58e8e17d412d4fb782aa002260fc5cd183d30ae1ee888c861b0c3481c4b858036100c59449fb88ce2e121d9c5d3076506fe2e986db0d2a30ac81286711f6e3bec64989fb037d358e2968a611ac6) (ReplayFast.packedGroup 6 0x5c4a287b91329005e00b87b90c1d07265c8891718da243c00b8fbf12220724486460f9276183c49f4a69933626044af8971134a0d243278b4314d1275e63688ff120623d447e88f711e623ec307c44903930dd42158b748287030c32d825b0cba284c6368b2900b61e843ce86c10c4e2b3c13d8cab05ee35b468d86790eca278471384eb083a275c5c2851313de1e1c6cf81c9042a077c1d283230a220274223819502d2302c5c88143126225b44d0895b13560d243be8f2e8287183c43681430f921df44d1896f10ba2572605c8ff11ea23f447b8e3d11e50d461a889ac8187302c0618f759e9e24727a4c79d0f12199c28640bd817a1d1433a4f3f932e1ee44a34f1591e21ee447d4e3191fa19ec4804d9f96922d52061cc0b0cbe096c02d87a10f3a2b3c5778c9b19560bdc713841d082e275c4f7878703b6367c3af827d00220efc57084650185367e3b2832309d2047a605cb2900b6096c3ce87a1040619640638aaf15aa0054818853b0a7a0bf471b80f301f22d540358c0b0ebe3dd2605c765013e13aa5aac00508ce41142884b2984b6016c0e788551652025c50a4b2980b6096c0e78855020a28524ebc7a10f122e5c2b043b783be1e2a12dc05b04b60edc2988b211ac61e2434e8a7709fb035406d83370a1a10442de43b780b6096c569864d1f010d566598d631a6d096e02d825b06aa14c459087891f9a07841d68b0305b61ae406a80db0a1a16f41ee83b708850eb659085311936296450683fd1fae2ca21aac05b13ae0eb432e865b06aa38c43af84d700263e044f7853b159e296410a81df1e2a06541918f4501e62a221d6c9d708be016c5aa8659075a135427e84a9066210647c08acf1956367a5aac9d704b635b402d865f06aa38c456a853d09ae234c549878b054e2d544b689b11506265a5aac8d31ada171467c8b551506300e483896311d607ac4664b5591be255c47d894318062cf2541c7b11276235447881eb116d275e12d805b0c4e275c32e865b123235b45aa891715063e025aac935137626b44b889a50ef217143a98c0a93af3c5c12d805b13ae19645aa8fff1efa32ac7c04b5596aa26b24ebc05b0cbe275c56a89b1132e1ec44a34a838b8a2a0c5d587050f0213b46558f471e7e17d47a48939130a258c653822706193d267a487ad002f255c00b89789efb3d547a38f5f0f5a24e448388eb194e26dc1138b529ebf3eec46f88fb12f23d7c4cc4f5592ea3d263d689689817257c4cd84c1137626046058f311dad3cbe68384729a873eec11387b111e12d5612d805b1756275c32c8935137625c44d2890311ce3c2c3bc87530b8a089c3f0885f10122d1c4498679159e252a4ebc05b0cbe275c59085311f9a1e224ebc05b0cbe2b545d5825b0c4e234c4eb8b550f1a2e243c482a7088e19e43ca8d43127224b43d889229a873d1c67c8a831756397c1a48d431f42166c4cf4e5f91ae23cc120893a9a8717141a490631f1e347c1138e5e96ab2b5446985130a7a1e545498b5493af234c34b8df10f16144c153879491a726a44a287b113291e5663685c5150633e46dc87951a86249446989d69b73241c4b188eb194e35424ebc34916ed1e563ca89570f6224ea3cac5c50692418c596881906ea20dc3ca89d699f325d44b487b112792a0e3aa875311e9096e02d826f04b6073c04b8f8084df14c459087891a6e0fdc1fe8fd71709025e13a8acf100236e413789ef1562025c74345619e922ca212dc05b039e197c0828f8109c62c8480d8d36820b073c567827319360b4440089ef1d96077c743810504b50a3e1478916839f3c044f78eb8820b00dc033405b9232247c0e7803b00b6028c48e85b11e1d016e48f80a3039e194c2b08a1300b619548368d1b1ada356c3ce82030d823e9c3138105184a285437e9039123a2a0c515841d082e40a4594851311da244467c8e418562242267ccdab121e2c4467c88b8820b284c48e89090caa356c3ce86f111da35b4101865317320bf40798e8b09ce243c46882b10f6a24ec49f8105116d36ae13588b29507340c46b88db1506239267cc627089204141ba844f118d2f86273811b04fa3a2c0128dd295071734186ccbf154d073e48f89170146016c186865d039e137448e8689121235b43b2826511da0ac443f88d0861b247c54181cf061a3c3a541c0a312390c3622c852d0b620c346748cca839f028c2b081cf1427117c50941cf80b62df405181cf123e245c4848d6d123a243c34485c50cba346c3b9891108921f8442f88ed168e23420e7c56100b62df4051862709da2a0c4dc89a712e625844c181cf0b2e2c9c00b4a83922e346c2b0805b16fa028c3138be11506243c630cb2720e12a0e5be8b2715052f8668d856100b62df405186270f3a1b04541868917c224a44938e4112492f8631380a300b62df42b0879d0d822a0c34487a105ee0bd468d8d6d0ee62f845cc841d082e40a45948513181a2dcc47b895305621f2e3e5885096e71dcc2e284491c7a1fa45b988f2981b1dcc47a9035056221b444e878497c32df43ce86c1150617147978be10f6625e25f0c4490f9221b43d98fca96972494598c75d1c812bf63da893a9507171449a89811e16257c48187730eba193c1138cbe906b089c41a87a7135120d62e287a70d1223ac6538cf9168d1a2e60789170b8a1e9c344897512c6))) (q (q (ReplayFast.packedGroup 6 0xf0205ec0bd02af23ec47887b1120d02f667c890b1c72088455e87b1089225e200bc14300b61d8c30c801710aa094200bc14300b61d8430c853909661d8c132879d0f42080c360878109da0e9465582fd01f23d24289853b0a7a27bc29881211716275415381d5017a19ac55989e702ae09fc274891d121e2b2c00b8f3e82af35b40e3876b02ae183c0e4476b9e2a240a1d2c14300b61d8430c85390ec61e843ce9041142a389c81c8ad3159e09ec13e8aef0612105c20e8b85002213ac3c683c11b3e0e947a984650a2118660a18ad5039e2abc063805b0ec21d8c3ce87a1040635b417e80f90c321d142238a430ed6242455ec9e713c2346c487890b11da22cc48d82a911122024583476b93ce099413f84e90ed62422521cd630d4e2aca3b5cd6d13c2243c3b5891711da234482e890c8ed7251c4a2893f129224ec3be876a8f97268c4ae8b3d11c918667508aaf171214443e5853b0a7a367c1f18a93000e0ce460d414380b6050c53681431ff6016c3b0849b0a731e7452187a11c5a1bcc29c449b8f3a1e8475086e90a71109e21386330c5e239a213c95f0c62235a16ec1550935050e02d82dd14763e9c16e84271696247c48881431a563ea20a1cd2b00b61a2c6ad8db30f3a1d843b18bf105ea0c442718265157a186436089091ada389c4768417165e346c158890f1622231446385cd028534ae02d8d2b1a5e2442695c68b0ba61a5445283b30c02138c21f8d2b1b2e3b82697c90912323df44878c0f1ada23b4224805b0d16346c15888b3123617343a18a5f19c22fc44684b4b923e2d2c7968b4b05ba109c02d87a10f3a1d843b18bf115de0bd413e84eb0c3209f40088d6d0dfa23b420b83c1067a24447208265121e34bc6404b4b85ba2d2c8064d979b06086c1d78728997f080c3814b9984fa1d8a5a5cde70f410b7616e891e914b229463042dd884e0b745cc8b4b181931de27382770ed12d2e6ad879d04062d2c0e182fc97332e6463b8f4a993f139c5094c7797320b745a5842681a316f4068850c9697016c3b084e31ab61e741018a1505fa174c81286010c063e4c5a54b9985ba2e642134c618ba61a5430086031f26333a5cccb99181b242c5e1c7ab12412e6602d8d5b155e1e743b087631d421ba427184e705fa0a0407c87cb0e8a119c232873500110b7648f891905ba3fd2452c5d30d2a18043018f9302b2053c73e42dd921222947b2805b114e0b72452c9091a36243c3a788a5084e2e647b28cb70ee635b402d8aaf0f3a1ba437387a10ec60bf413f80f90f961d14223846708ca31dc0048a2302a6087439486790d520cdc289878511421fa45dcc5cd12352e66452842709d635a25b9c15514452d567c987fd8ffa2d2e6cb8674944b09fc3b148a59fea22947b247a587b61e92452c05b0ec213a448482dd8f42109c02d87630ec212cc3ce86e70dd22abc17e80f301f2243c0e1874f05b9070e3d0805b0ec61e7437386e9155e204c0bc88a50e8a1d2423384650012055451281c30275229607c8c9f0a1614441fa83e30baa1d2c127860485bb309416e8cb705021f2c3a2846708ca36a4004814f144a180c30280e50cf20cf42898785114a1f3c22384728f97142c28883f507c62d548214427884e247a3b5c4b708921d742e28cbe8ac3117c214c4d3095627747284427884e2f0c2698ac6884f245c5e18c61084e3c6c02d85611262249c719842912521e747db86c1169515862b089188d17139c3b54561978631842138f1b00b6346c5dc844d0ac21da41398d6d123a1a2c6ad879d05ea0ed420b8b988ac3113468d87730b2e016c48e87a70d1224846ad879d05ea1b045cc841d082e40a42b08513147635b46058c0d16e60ac43e58ae29773346c2e28773178631842138f1b00b6138c3b4826504e609ec6b68fb71f96395c3a18bb914be27644734fb789c61da46ad8db305ea0ed4219802898c3245c48c8fbf1f6e109c78d8d1b123a1e9c3148c6112413f2e78587a7194d3efe5e184e3158d3ede2138f699ed225c2749c97d1b8e25f447f88e3118a3edc4ad44279786016c53689091232245c2138ac780b61d82307cb111165109e68d8bc30c1e243c02d89111e3612cc27187731d263c6c557879d0d82109c6b68275158e41327dbc44918d309ac6344e93922e419c490419d843606740cf812f1d26059419181df17a13e8610d819d033e04bc0bd820103fe1c9c2da8320884f171422487c910da109c4864f7d9ab6379e7508e22997f32fc2134bc3923e2f0c7884c8f92b613a44624bc39ff61e847508e2316eb247c5a1c91516531edc485453988be135401480f901fa14e42884a6989ae1d9a213c4490b8a1f744ff83490c56193c6f385e70d82109a069c03501a6019a509c27f0ecd275e490890d1222417c48b459d88061672307c05b0ec516761fd872884b7247c061c7a91241027e5e1809e80b7016c3fd805b04b6030c326860f1ac632cc3d0879d17121e24232869d14ee411471380d50b39183e061864d04b6016c6598ad3007627bc0ee8c8f142907264bc87b9127d050e113875708922c4445c88c70efa0c32061c05b04b62ca4061853116421e240f08fcd075a0b6c82080d51e91030e594805b04b61e743d082030d821e0431384ed0186197432d8a130286285417e80f91e92144c4eb89191722346c0e48a68802f) (ReplayFast.packedGroup 6 0x33940148c0110fb0bd471446d78b0e161411e86d7193630cc0148861959e32ac56982f50f3e07dc190831f04f62964169814302ce0fdc5a5850f1692367236bc6d70f2b25e44c187b313011b5e48f8915044e1d5c22487730fc220dc2928b330f662322314c92712e200a411382f50f3e1b046cc81f70dae2b4c5678c9b172225ac33c86290f2a047c13e87630eca13a404e90350cbe0654436813d10c11e56190831f04ca09ec153887f11b11b5e4b489710f6625ca293c27d077313a46b3426995aa085c7fd42679666233210bc5850b0e0726014817f85ea3982029cd1b00a63dd205ec9a5089a26944af834907e6206405e8844828b09a445940cf84fe2eca029c053121102f653f8c430bcd014e00b8557044e243c3ab80bd1fea0e940678053044231b40a2893b129e0dd43bc8ed6828b31b422483a50eae089c0a2865b07723d1c3e488451f890516154823d11a622d456485130f29014e0678f1900a5033e0e4898480a73fd43ab82270892033c4a78943116e25143bc8c4d00a21d0c3f0884514be20dc24b805319da2ccc0388513029636943c640cf88921d5c11382a9019e09a45838b111012144c44487e11be21de44db40cf91821ec446640bd802e243c293823d123e0e9410b8221144a3a3c63685870b0a1d5c1138557089232242248c6d074a1e4c3ab82270e0a0aa452d8995206e2564470884510920dd431982671492202c3e48825140a2dac0678611017a0514121877d0fb205b40bf887d06e21b5a10bc0170a4e243c48f89110b0e16142ab890b1e320e9411382a9042e196c32c8a5b1cfd085e2248227047a1d8c14083a5042e2af274ac6951ead3a3e49f897b1d0b254c1549062991300a449d86e91cc20dd474c8b370efa246a52dc8b50a7614f44f7844115261e2c0ec8a5b0e4922d65648757047a1e246f888b50cf2217c72f8349191139fe81b88c3108a202c5834e639012210c1f948b5847a1e246f88679048222d210bcdf10d2e1b6c4f782170e410e9632683a50ec1289632d8a248443196411045278a4e3c7265bc005000e08ea5ffc3fd0889149e484823d0ee6089c3a88557121e149c22487e10f9220dc404884507e632dc71f8e630cb213a45e2876904ca32a43b984490fc220245ff4e63a0a2255a65bc23d196e089c5838f0d166538fe46087b7116d149e4bc87b7127d139649e87b712d10eb61d68ace8227139408985ba80a71d5c029852708ed20d63b988349b1318b46c44e338c5638fa6cfc6951c651e0e31587828f0f1e1c5e342cf859e367a327c62b0c9d1b563ac86d48c830e243204ced8eae33b22fac7050be92bc677e8af09c831bac81085d91b022a3c3ce858b1c81395e7808b051d713916375879d0ae217642bd879f020239065448625005207ec33b8f5707ee39c254cc7531531114e3ae84528f771d5c3dd42898ef60a221d5c4d107550c3613988ec837f1d74186405b80b606fa717c5cd1c5d38fe3ae8f8e8cd300643344e338ba63bea067c4b7019d1e0e3a68782830718b40c14d0589b2341205ec4b5017909462988250814b02943454c9d85de3272053c231014d2d4611b8b508be714bc2f94cf78bba3c9a399c6370e651e1e3c38cf69bcf1d4c71f4dc1803a3a3a6dfc74f1c89367e00c8e848e5b1d543964b018eaa2c02694c2311a512c1e3ab8b0696631d4c59846d38eb61b4a6cbc2ef1e09215e3ae88568c9f1d7432746d58c5a1b521a5c74d069505de00e81768c83176c3204c69898a31a2697c7871d811a062e68680954f1d745534cc1800e39fa023c22b008d136e3ab8cc080bf136c02f41af803206ba1f9c4b707e534ae3799026994b15f46d945f58c1617d2090c1210da1306e2258ef48997115c2654c0389763a522b0c56d0ac123be2eb88ee96ab14dc7f24b4b8e8a3f0a597c7931e452b0e20f8f6295670a447e8476b8f263d62077c0ef1fa90ece0778dbe828707846e040bd8eae014c2938ca480b71a541d9401780b6050c00b80bd0ed632ac7c08cab0a6209bc59087891606275406a80db0ec214342de84e307ba110a521c5d30d3a18045aa8602942b1d142328a2293cf0fdc35c485590aa23b23b5c1430ed613f6298826f16421e240f083ad160613f416d48558eae243a3b5c017017a14e2335c6190f5a19464d289031192257c0f588e68c33300c4d4460f9eaa25c229cc921122a10463d6891c817b050c02d80bd077337c42988251044237c434b878b13de073c298825103b21c8436f872903ba2b543b1876105020ee40cc817b0366178432840bd82862b540e780bd0a622c843c48b031526036c06a85bd086e0cda1d2ccb30d4e290c3c485d513de07740ec8b9d1cc61ca205ec14300b602f41d2822104a10e9656a878917121e3454986ad08ca03543b1850d066e09fc822802708223ba2128c53b0a7a27bc549878b03b2064a110c4e90ec1065e3d8890a817b050c56a81cf00b602f422f8b9b0ec62e24140853b0a7a27bc10b8a9303271ca45f18440817b050c0e78d6d002e016c48480bd19661a9c3c489ef0ec207640ee84eb0e520ebc5ce40bd95aa073c0c985130a7a27bc549878b054e07640ee80bd0e422f8c3818201032e099467c8157157a088422481c9927e1ec44bc41938f122e243c68a930d5a119406a87630ec20da4286833709d62b0c20c84110326)) (q (ReplayFast.packedGroup 6 0x256446182b107e621144058ce10dae2382059c0b31ecd083e13d8d48819b139c6e940bd8ae202f42988789048a03344d689b10f5e251a066c5c50b9a0334107869d13661ebc4a4420f8b8a083a122c3a51be22782107c9450f5e2692066c9a90d3a26da05ec571017a26c44a387ab135d02f62b8823d0b8a173405e8f4b019a091432688a5041d09164d387ab128903364d489b70c9a229205ec5710ade15cc7a585cd0b8a02f408680cd0d2a083e4e189b4819b083c01440bd805226a44db8695041d027600b80530ae22eac2b78573013a25b44be893113621d5c22482270ef21f8442f8809017a03344d7853115a632ac5678ad5164226844d589ad14b22c341fe847b12b503364b6897d08922eac3ab893113621de411387e110121fd43e782b11f621e5405988c512b601446768ce1048a0d2447182651766268205ec22712da08f44a382a9160e1ebc3d588c5135a26bc27383a51fd2196c509409d802e014c2b8856f0ae6155c04e8929124e24e405e80cd0a622b4c6558acf164224bc7ca867914b22cc41fe847b124903364938757125208f43b580cd124a0dd425b8d6d1dad033649b80b3019902f649c8927047a248c05e85310f121e340f082db01b6092449283f31092281417489350d9211c2174c679124e0e9434b892f1f2a2cc2124c93904921ebc49a40bd92461eac49b409d802e014c2b88bab0ade15cc2ab84ed044e027429887890f1a19e41748ad319562b5452c8b911e8e15441f383fd121e11ec05e898512a626044bd8adb20ae25fc58683491bce217c68f832706e6291443a879907a23e2205ec449017a1fd43ee87c90bea212c502887b11560fcc4ae8963005225645a98a1d0f322ec446b81a105ca05a46ae447b89c6170418b876485d314c43c4878d03c20a9c1138bab047a2c0c16d80db05d2243c23d84430b8212cc27387d90bda1de44b18e630c511f664c28783927e1ebc4c045ed8eae089c5d58449166e0dd4798893b0f5e258a23dc90f09c617b423d8ca708923c2c3d7893e8bdb19e43bc8f47129e1a744d4824111d6136e32e876088f7243c3ab82270f9222ac49085ff123a1b243cc44718c5e2a9a174c5310f1a08f43c481e105b6036c33c822717560e9434b8b911e8e243c1248471130a24fc4a9897b20ae0ba41a4862b0f323364456447188921fd43e4884b11560fcc49d896320aa0ba43cc424989c607b204ec01700a6027448f40b38f2a1964444409d847a15cc2b785710aae02744878fa7044e2eac27687730f06296c22487f510960fcc0598a2d12bd02ce3b9822714b611243ee8a050e86205c3f0880910be1fd442582b109c622d431386530cba20d44dd88e7134a1b4c0a487f7069617b412484db0fb23174238847b01660a2a45ac68b116a1da252dc98514971e9c4c04a2d8f4e258a45ac23d04f624743d388b48f071dcc11e809d121e3e9c1138bab0f2a292c313864d0cb619643c18a2d12f51e0e3b982b1044e08f43c1898520b2254a3c1c4490f061f8445c88d710123382525c773044e2eac4448911145b11246e38b3706ea243245acca714f63dea444c4e3087e360c0088dce8f2b1a2c08d827d09ce149c32d80151ba51b5e32d819d84f606746c1409d847a3e9c04e86d7130a1df649f87ab13051b5e5d584491e961b5c3be894d137a269c3bc82e9189a211445583f30f3225843608f83087e367a3bec449044e0ac43b987f50fc2212c40483f30efa3c244b18ca913511df678486288daf3d2c22482270dae1df44a689bd0ef231343f0884510120fcc4498961178a23a23bec4e70892089c15887730f0600a43f088090efa1eac49d8659041e2f143b4867911aa099443f477d929e258c4498bc511d51b5e7a58449044e1b5c4a689bd11960aa43bc8a7b160d1b5e224822705621dcc3c187e1101218a43d5893b116e138c028824504ca359a314c94f160e2332107c659087e2ada04ec93d12ea1eac4b94053802e014c48c820f064202741078f2d15aa3fea107c09d1f0202742e28ff5074a234a04ec5850b0e027410b820f06432b4c65589e0841f173401482f50f3e1bcc4da89b30f66266204ec5870b0a02742e685c30052043448d869d0de63d5c3cf409d9eca161c2c2820f0b9a17142e1809c84d31c9c5258720841f170c1d289e10db637c434b8f290f3d0276014891f123602744a287b71329027674a8e6080a7246400b8053013a09a429c4195924205963d68914813b346c2c3858504d2155c314809d125224d44968029032a09f40b28ad30eca24bc2748cdf1249065611e816510c2326c08f4165925a1ecc49b409d84d216142c386290eae155c11e82270dae01f413e820f130200a417a879f1b3207dc3798321063625fc08b877d0f2a2b4c567876314b20b4c3b28c9915b619e40a183f709d202745b889530cbe0d240ca8d1f02ca111c595420f84fa1d5c22488b515a61d8c3b284e90cbe00a413e876509d212cc3b18627159e19e46558ad3047a0bd4430820f0f3e02743608d99032a2dac09e837512ba2564444885f145922d6224827d044e1d5c11e88b513362674014877305ea1f243cf88450de60fcc4ab8bc519ca3d7c7cb48b5889209f425a88b51c461d8c3b2879f0c4e13a43608b6b06ea258245ac4b5089209f4113875705621dcc29287e1166e1ecc44d8f310f0a) (q (ReplayFast.packedGroup 6 0x19a633487e297ef11240df4a4b930625cc4d38961120a23a452588ca97df24f44a3893f12762cc44a24bd9930625cc4d789a716622582525c44918d128a601285510e051f2e4358bae8e0330844cb46c9887a16bc6be45a78cb61d821ecc1f50e4d0cbe0038c78859b056c05989211b7a05ea10aca01036e06b45d78008833f0cbc1b1415b8166067c029819b11da056c0868097041724e449a87a7126d056e0598053033623b413980170ae615bc2ab8ad30f96004c70e815b084e243c105891f042a292c10a84491b8e1e9c6a2420b8ba6082c16683d903ea3d5c19181191a810f662e9831d063604640fb81f11a8219c2166c3050e022fdc18d420b8ba628a416683d90d3e39f20cfc0b30d9215bc2b9819f17b2169c297886b0052082c7f94bd9833e387c7b547cb8d1609f408d84e71ba6195400a478381b20c8a3b9c27d1c11067e059819f0a623d2a0cfcf6b0d92155c3e58215033e1e2433c8f3b121e245c3b987831662251c3d789ac95ab139c3f6865f0ec11f2e2388f6a8ee7257c3d7893a8e771cec3ba896f0f96240210ac9b112c626ec3178f5c833f3d2c3b9878c82b309ec32a821502b21a2c009819e95073de448849df82ba277a534c86b0fc9265e4d8898512c62cc44d44923939624323c3c60503be1802364c0b30d77126c7b5466b89363d2a2a8c60f017e27ec2a8460f804600942fa44f984fe2fba24dc53116421b2470f82cb13d60ff450685bd0b6e4024273811c816702cc27c8581002e3534307902d09361d82307c0b309f2160400b8f650b021e7423887a1102e389c510841d1951037e48a866b0c1d026611c80c10052010c66a80df013113e627c8ffa8c33100c35d44f9832e2b5429c43a58f5a2482174c025004602fc004814d03820fd45ec42518f0e387a0cbcf8105d202cc65c80170afe3e046b68ff5074a13e45cd89e1124614f41288a930cb61e2c46989150c320a9c26b876504ca33e40ab819711d62cf44b1492388be1e343c48b031526035428783e3000a001c19c823b1775160e32d8a6889f302cc65c80170b0615fc7c08df113de13e40d780288c3333e40ab8923127218644cf492382ae33e44698923125a265c4a188c111be255c7dd82a904da32f2491ca830f62350c4914cd98bae386a66ad01505453346394871f03ee087265ccf8109da3fd2111c9731196088c48289a711d225843a08c689953117c7d28510962f08dc6684aa995522c5a64dcc9b12a2130c45c4c9b8982131c45d4c1588be12a42558dd718290fe61e283c307f2111264cc92d12d2250c46088fb05522c1a534c27f14d1056e32a827502b518661138618884f109c4d688e30c76256a644c5111c76142a62ec3c3065e3892629ce311205313648b891b0cf62472621c0df00d907160e2878f07ae27aa60acd190a212ec60ee81669723117c2548dd70a112d2626a84da95b70784171425f83c2097a238d01d0d91096e6838b0e81672b6c05983f3122a2b6c2388ad504b520d641a88ac9657196c5394adb88e202cc29c8fe3157b0bcc1608e1f0a762ade5e58786882310444904aad91d637cc4664a998ec209f42754a7b87a2247a507c44915591afe0e9816103ba378212fc6bf04be283a516c2751765284e00d80190d75270e32a82751a4d26d6303803d0c0522d652682fb1d4200a2314c6291412161471546298bda18a2452c1a90381223e31988d090c30dd460a4835907640fa082c64d0209205e2c382fb0f4118a66bc862900511f6665987739ac627aa3b5ca090e7f00a42c387a088e311c47ba46d78f722472364c7891bfe1e2a2f6c5ed047203046b746298046161c05f89fb090a00242fac3df029917b637981bb1a56177c1ef86768aa312140044471816611c4276cdbb0a7614f44f58cb888e311c47fa447b87ba3f1c809447181660fce5268ea1200229341f3cdf70f41043600b8571021a025c7b5410d9232243c00b856f0642025c2b882730ae604344bd802912a618ac82d832784261b7c72a8323145217ec5e7410d802e15bc19080971e3615c410b8bab0ae6155c0868449123e245c014890d04260fcc1a4862b096e211454c8c6b14fe006c21e86c11ca63eca190c65909c610fc3b48dc91b9d0c36271888e833723b400b85710336073c16ec921123a1ebc48542178ee61de44de419b802e15c405e417b9e12247a0adc15b05ba067c0cd81f302f504162e98cd48167246402980b3020a0c3410b83211e590c3602980b3020a0c342e28e13122d085e2e68321002e16142c383271c46085c4da4327802e16142c381c91e210c360828321002e23ec19389050f66240a10bce290051041648c830d012e04147968097123e384c48781051476196448a852513ad041604b82171fc5025e569809702090f463d9891c86e713a44614217842e005a186c01711f60c9c481830d0f5a241a186c01711ee0c9c48188f511f612d422485570b0a161c71180290f3e1bcc6d383731936218408f830d18a50dce3d98904864f2b5448282171e3d0ba60e78ff48167014c0598f7484931ee4485424584ea19743b140bd981a247a059cb75039e23b204ec7b71229014e00b8053013a24242b8856f0ae6155c05e891906421cfc2e285cd121e248405982451ecd033608d827d0199091611e8795048a1934452891a848b004c11e89a712f6) (ReplayFast.packedGroup 6 0x2bd401480bf053e1d8c13e83171cf50b8e27689fb0026190c2da800908ca054c16f82e902f200a41be82130dca09a20d4c4ed13f6004c32185b3000e08dc57a825d00521b6405f81a9053e0a9409881370c420e34171801b01c60cda171c2e3077209dc03b8a0287730ee452e45b389da27ec00986430b6a002423281530b660cc40a685110dca02e430f855503e6100c1fd872282a7142428580bf02a605e22dac9fb07221f8c00480b913e6298a2d9c4ed05be004c32186210c3a00243728d9908ca070405f900f17da0a822b0c2370c350ef61c083bc88f70e1c4e4446f80263e04212cf2d080b29d412843d981662f047558405082e104c30e439f92ea258c48388eb119a31a44d443938e721cea1c8c5511ab200a21c2c6210c3a080437f4327861a2792190cfbd061b1bbc01442cd8bb20b3429d8b1f1a2d0b360098a011a2d0a6e1cf899e8533171c6dc425d8c3e05cc09b8f6f0051082e3128fbd026e3dba0cdc9d5053505e63108d990c39056e1c68a1b0011054e1988008807717441c6803b1445034620e84190c3902ce30f84210c4100ee7738620802f1ed448e4013802602cc2b880171ab60bec3ce8a211a9a126c01d84e30ec21d943298659141210cc37885b70b7e1ad4299803d023a026c1df403b8166004c2b8801707e602cc0098571002e126c01d8d5b1a9a158456a85710f3a1b0417d8a090de2107420b8f3301a22fbc5ec85130f6a0d4201dc0b3002615c400b8d5b02a622d401d4153802602cc2b880171ab60bec17c8d4d0f3a3f6c014841d082e0344086852f0a6621ac23389de807702cc0098571002e126c6ad82fb1a9a1e7401d84e714121bc420e841701a221ac086874908ca27cc27f8aeb02a606c46e2815b0545043628880c1052e36bc3a5403b8ae2356c17c879d0ec2195401d81791412105c2db886b021a1d144f981531d99043620e8cd90a2203046d78f42812f104c2df4055a0aa256a029c01d0a5e1f92009c0b3002615b400b80530ada117c26984ab1ca22e6c3b087651722375c326865b10d6144402a8c15011616fc21b87170e3a0cd4237874a80a702cc009856d0d76005a009c0b3002609740298017033623b42b78273012e0c84186810d04150976059801304ba0a642938659111215bc5798e42853302cc12e8be71ed50a4e6b883d906050976059801309c61fc416e42158b9a1992102ccd51bc239aa0d0cc4319a9056e5098ada81cb08e454f40138166056c0098053002e066c47685570ade15cc1398e13021a24a4498892712722494014892f096e18ac2e283271f2a31aa009c0b302b60b3407282310fce0aec139825d1c26068400980d30546074c32d8cbc83431a2c3b9865b00290396166815b016636f407282f105de08140ce8015123e17ec0148e49121e10dc0d086dd0cd20e440bb41a1969e24842d981a0840b02cc3268029086e15bc0bb819f17c61aac35b886b02321c3a0bbc4370ade1c9c10c831310d616f2072c15b016636f416680e500461e541c2819d1496243c0bb86c10dbe2d3c0d0c9e1121a245c7498f3510be28cc553891082ef056c16680e5070a02cc0ce802700461e546de890f14960e4c10984250c4e0a643b781770cf2248410a831b04ca11ec2da82930d5205a40d082048b6b3c943668e92842b248433c8eab02860fdc10a820502d216cc149c90d0526245c7498aa91e6916ce7928ceb1d250a4e4d5897f1662268a10ac1b7052627d20bbc2130e4a10f47558ff3023216b42d9801f042a05da212c213179e1c9c7f985b50ec10e1610980b30c9a2a547f981190d6e2f443b040e582b602cc6de82cd01ca1b041c2819d002a247c2fd8e49145200a421b841d0dba1dbc212870d0e2a00f47068eab063e0c6c08c8265003e11ec0bb81a1121e1c04354c9e10d5221e461a866482ef321c0bb442582b602cc6de80e5059a0e140ce80150bf6392451480290dba1dbc4f0841d086e247c360819f17c619e4212831b04ca11ec35e88790cca068414e87490a1217cc3b046bd975621bc48b8ac9206a265c354c917159232e4486447b9832268a212cbd7062e1d8a1c2c0b30c9a1a2c0098cbd18c21c0c21b856f033e2a545f18eab17921ada0cfc21910d616f418c876281cb056c0598dbd1f4e0b34072819d002a067c313847b0ede17ec72489fb00ee2edc01483910cf21c6469f8a11084a3aac14e831b044a08dc1328009070a1f4c1b6890f124227845d5890d0d5225ec4d0904f17ed1aa67498c190d9a379a212c01d0a5e1aa21c8c437192600f44358baf0b7a0e4408c8425003d17ee0528573019911ee2fd8e9f0e8e1d24724847b0aa200a20cfc0b301ca36f43458e4913f6067c03b8bb7005210dc393871f043221ac35e86a9975e0f54654419f9c92154401484370cd21c7a0cec65b033a327c00940e5816619343458013197a3184354843d1d560394390819f0432222c0af82370539039621e8eab0d561adc38d886b023202e46c980e4833f19345ce819f0c051aa6393871f04321aa435b886b1d56046405c80e50b7a170418e8d7d00d23a046d4856f013132f613d8fa11b052d3e564891691231c9c2d4c5a90ec10a660dd85fb169e0a6481180c111212d3e34c87e306d602e45a788909973218c4378f351e4122464f28891001128465ea8a11000e00a4654c3910fa5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x292c3d38ca7073d05660298013037600a40d9807b02b21d248054159802615840098053037606cc014807b01ca027c0bc806d0012056419881c5063e16ac3b041c580da3aac297850f05221d2a036c053002601b432184ed0376071457a820b00510716009805300da0714276820b8ae63fd20e2c643037606cc0e280090052081603d80e4838b190c0dd800500520564372809f112106ee20f84230c3901b6029801300da0ba40dd8007046e186c5dd8503036a008c08084850dfe09746a7820a83770ba44f88f4b00da014c0dd85731f0107064dd89a90c6a258a0ddc01300a60ba43a581bb001200a410285931de2190450581c508da0a844f781c113d5071600982e909f614140e2833b080213da102c531164227ac55981c187ae143a0ddc00902b205e4298833116422acc28741b5805206dc15281b3040619240d8c38d1859067e6ac86ef037619dc28283df04be08120acc5931de205e20a9c5931dca05e20a8c9e9021b229415240f78dde06ec33b80e51da5027e0fb81f30c3d01ee0fc81fd0c3d01b60298013004e3c4c20f84230c3a192c0368e0f0e9501b601380250e9227cc2818de880a7004c03d849b00a61d142ed85dd0bb201b432180f7021a027c004410d80121b8c0bb89fa81ef17642ee85db0e8a043424d80f680db01ec00980530bb217442ee85db0e8e1d140da8a75021a004c012820d0012030450086bf0a662b843f38159002a2f840368eb4821b027c68b40f7804a009c004830313f5014e03d801300a603dc32186e3086e0344393871f03b621ac2de85b70a1a139c0cf8fb881ef004c03d805302a6009424d810d000e09e4223845f038229d4166863f0c923a8c35a8015019a06c414b82df0fce04c40a880f685bf292c13387a7073d099e1338902836308dc297886b09fe3aac0d842cd846e001c00980b30ec61d84097813709c628541b386b5059a0c2418781e3054621ac05c8297003d0b36059812f01a22d4443583d8852f0f54218427988320432133c9711e1608664d288c911ce31a44af420d871639420acc43307790436009807b00a6054c013849b13e60704086863f0d6a00f423d80090182144420e8336821b27cc01380130166034428485110a5e21ac0608eab00120e1c19d861d082e08341b5810d02b23752106c68b09c60f141078010835b371c596416392ea099c4c2415385c60f743768c2b13e621ac284405380f6004c029864302c6054c0018007046e2bd401480bf1912117c3b1876109c6139c364815b071a188409b82a3054a0c2407982810b7a14bc1624153802601ec02981630c8627cc04f800902a61f2c29781b51d5608640d6802905e22b145db41ad8c8608340d68adc836b01ec24d80bc835b16bc3b041638c861b64641816314d21f2c22f829682c706d434d867080a701ec009805302c6001c0d6845f038229d4166863f0c920e3416f80291cb6365c5d8827885bf08dc003800300460bc437f820a859b0e1414bc76109c60e3213cc237025e04c431281bd053906b620c816393e601ec24d805300260a5c31f86b50c96403c04f8163001207043e58bbd057a00a405f809f0012192c31f900f02c6126c35a85110a160cc44358279035a3d84150429780a601ec24d801313e60e14807809f0012054c19483310a5e21ac0a6802303661e1c35a81c1177a3aac5e58162838319ac03d419b994226a2029c01300a6000c00382970c92158422f838d0642004c03d8053093607040cd4297802601ec24d8053033606cc0e0c2f11e9506a61d085b883371544193405393e6004c0d4863f00f6126c0298a69033607045008ff10052050c6ac41c1861a00241ef8a26835301ec24d801313e6014c53481a9036627ec1c880090d420f7c01486ef144d06a64f9819b8c1e401203dc013033613b403d87450bba176468b80c11402027c28882df004e0f540e0409f81820a5c500407b8026066c32181a907ea000c003823715ea0b3401286e3156a02cc55f861d02e204bc09b8edd002a0c0c03d87e70e4e0c4c187830b0ed20a8c04f84ea8a7b006c5f543f58026066c32189f3059a1b8c068861d0a220e1c7d742cd833613b40d480130c8606cc1788ff48337004c0cd8027059a1d142ed85dd0bb200240608a010a220fd429e82df038315540e080e31bc114f60cd82cd0e8a004c2ee85db001203042888a0107ea17640138025035227ac6f08bd5178e0c0a166c2cd1e5911be13e889485c70f741714419846e186c00942e38dda287a166c2cd046e1d2c1718e1f09fe0ee611b853b13de27ac0d8c1b105450cde20c8d64859b06a4166819a85c706a479b819a859b27cc174874b1c6a002214bd03b163d066e0cd8f2c836705e45448a210c3d066e00982cd0352004c174819b000e08dc30d8bbb036606f41718649071a0a5c7de42e38352004c0cd82370c3606cc0de861f15120a5e1788f80837b080c37f41b3846e3a0c0d981bd0f1e278c151419b85d227c417482e30e960a5c28585110a7a066c004833104f2080c0ff86248337066c00442e988ce3f9a171c00908ca1d2c0a982970a7a14440cd8331070906a6009846f0c8613b44fd81a908be345c55a856105c616ca0d4c46f09da27ec00986431a2e06a437180b30c3a0e1c209800917823fd439383150ec506a627689fb0026190c0d482e3046e) (ReplayFast.packedGroup 6 0xde01b8008824326e448182b1126903961be833a817f29dc00f878f03ba180a051cb971a01026669a878c80b7176c04c403d807a137462b805a80cb224c52386fa807b00f42c0803f90562774764403d80b6072422c803d0bb21bac01f80a30b0a161c03280291f0a282c63280e50ce1028e37585d91dee0c84090838d1b1a187467b81ff1ac9019601e803f00b611644fc86eb0bb216142c388a902b2123c7da80371da500fe02d845913f22c5c2f68239014600244fe85f4807b016c0e48459061a00f42e8863f0e96019405f835902660c846448f85041600fc310802302b6383a099c5850b0e082a05fc4590f0e181474b824f0266123c01b823a80cb116402d85d10e9618fc2b087d9201e08e400483590f0e18143008c791d2e0624108848f0c8e284c032403d80b6072405f8339017e09e4186805b08b200f40a6825f1f3e001400385db0e96330413a823a829b09e401e80bf19d2016c0e485850b0e3e141b18fef00521bdc18140bf80b60ba4543827919d2016c22c803d06ce02fc7cf85db013205321b3c279007a116402d856119d216142c38f8506c6376c1b3403d807a34c435a43679dbe05e21b1c5350a6e376435a803d02f10ba602d827919d20c343af848104ba205c6ed8f851a2e05e213cc05b03920ba413c83398c861b84181876084f30ba42d88278860709743ce879f0b0e0bf40ff830303650cde1988c08861b016c589830c864f0e3430e43218dea1e92189c6f70f390c361748d7f04f10c2e2ed874a85d30ba402d815313f90c0e31185db15850ba602d80bf04ba1daa171c64b0ec50b362e38b0084bf0ca47cf421189c213e2051c4590b0a1bc41ee852b0a22177c7d7405b8146016c238862880b7016c26c8571158d016e0e4805b04bd070e270828080b7028c7508ec30db62abc2c3857100b6196c13482110051016e1f980a3155e15c42c38ec300b61b6c3cf8ea11dfe072417381fb03ea0fc433c87e301ca20b4485891f1232245c2e2890905c6397a072cce90bee19da051c1c908b2028c2c28ea10f3a1074284852d01c903e627087ec81cb411c7b240a381ca028c37e90010f39028e1f981c301f213843b08eff01ca400405141c3a05a31f207cc0e50ed603940e4845905ce070c409873f05fa1e6c07c851119120014003833916c9070e0e480e505ce0b34326876305021cfc17e879b03850b360e480e505ce1b0477f8c251a363b0c166845913c22d3c48f80290b0e1e8407c85110792414c2418879121630d433187b713310b9e3ce879f0b0e0bf2171c7b7132a237c4968b0111f503960e482cd01ca3bfc5ba42df9fd224c2166c4590a5a16c42b88f8681cb0724072879f05f2097a151c91d12361b0c48c40e5839203942708f65052f34c45aa40e5840607f4072829303923d92149c4590a6e407c3c68d3117a6123a072c1c901ca097a148c4dd09b509e60e4825f8ff63d9212ec585151908de6d8820d841a00a20e4c1c9046e3f8c55e8c84846f14b426c85711ab6357c6bf4213897a18c443041c9841a3a840e4420d8b0e36ca105c38d02f108165118c7902be00741b141b581a20cc40bc41a18dde19da07bc053102e03da0acc00700520e3437b8c2c81ef014c07b8585002600a40a9c6f7107d03de0098053017e03065468028817f0be473440998dea0e1c30e4079951a2822029c01300a603dc2ed85dd0bb201e405f810102a101e600980790c8603dc2ee874500a6054c0608b2b14761d8c3b0827d1a2e05642bf84a3013105662c98c1309d605d432240c182a601e427680130c8603dc2ec85dd0bb61d1c3a280531a2e03040e280270dca304c66a81590342188c54481b48343129c250804304b21d9a0acc53d17da3dca046c5d10e8a0e0c26a8c5d095a1d9c046801082a7004c03c864300a6054c0ac8e4882a7004c02980790c8616a42b7829302a600a407281f115b9054e0098d1701ed01e603c82050026014c0a9857f00520bbc2124153802601e410280f70bb217742ed8053182600247968acf05822f546f04079840a004c07b85d10bba1d1c3a280530ada15bc53a81530c92005406680791a2e030435f802900861f9c0d042059f02014c2b7801301ee1d1c68b80c1005233547a5853113d6074e5068dda838b0c0c0864153802603dc2ec85dd0bb6014c2b6856f05ce0e340a98a89037a188a0a9c1530052188c00481b583f203920a9cb1d03fa039400440f780a603dc27681530ae63fea0a8c02302a1054e009805301ee190c0dd815315ea00a20a9c06d002603dc3218053037605e40da8593071206cc0a98205001106d60dd866d02b31b941098add179e16b47f940f780a603dc009810100da10142b98f2c81ef014c009815901ee1194233845f036a00241718592836b140c22f84650e92004c2b781b513e5067e0e982a281ef01b40ac8cab00a6004c07b820b0c7e067c0e282e300510716009805300da056465580f7041618fc0cf8029195618fc0cf864b0389082e0dd81790b260e245f440f7802632ac2b780f70c7e067c01440f78ade06cc193856f01ee19b20acc06d00a6004c0ac84051c3e0bbc27d8029163a0ee420f8d6503750566029801302b21d24232846708be140c00481b50ade3cb20acc1591e5907160ba8f1282b301b400980530ada403c0ac863f0c92192c00a80cd04ce)) (q (ReplayFast.packedGroup 6 0x12063018601031212041ff88848c532c1c48546258896244a30cc2810ec9183e3c68547171514de4a088dd112626221fcc7890ce219cc2a285df07c10b1e1ed879f08461e82098c349117100d6163878d006a04c401e837d8a6e014a01ac2c70f161e3420180a70462000c0eb8b8b003e34a401a8dc083af0064070834282630b1c3c5878d0806029c1188d8f03ae2d8c00f837d01c204c41a14383899a0e0c32489cf186e0fe2053c231058e1e2c3c68a3d14ee1acc06b8f4102aa029a2ffc273121517ee48d8b0d122d017613983d705a22a14400805d0bf62b44271865e80bb0b441eb82731d9629dc2fe805c8bf717dc18e87a101ba30ca2fbc2f705ea364419181db043d17d62bb82e68bdb0b5c3c545b992b219ec4ae45b58ef633ca2d9c69d0ba6334a253c4a7090916b628a844b14a1129e4f684a68b57195434e8485148516561138eb686070cfc3e1830284af18243b182570f15163e27186591a59161e2a0848a8b0b038c2a9432784d20c9c774458190020f5c2bfcb9708b911de02784768ae30d2431c84c308562a04586455f94ca18822aec2d10d4e1e2a2aac5b70b7e154606e811c8a7b0f3436786628657050c07185df0c0e0ffc1958bdb003d128e3b884a28a6b157c2ac84a3924200f448942138946084a299c87d1c5a36d2102cc650712148c2e8863f195e04bc0c482048883136467e43278882007410e40d1866e345406883268a13176c1948ae88a0b145448940eb8a2600f475c80ea88f32e9c48b419f846236ec163878b15263d0406b819e88d301b43218a3b084b245448582c38f62248205ec979089225a2036ce570c862c9403680070bb602f432186e10c3e05d40ff85110b521e8a12ccca7007a0b820e7c917038b171c48d40d39216373448f406d8c86093c5928a3b14da1d8427180d300da07143708e570179071630e86230bba05d46fa81f303be1c82069c38d1dba009c284406d8c861d8426c84e309662c945368c77049e28ec641806d15d2170c3a287471cae3c6c0e780f705c214cc5d6876f0a6a1b0437186e501a604340e282e501fa00240218045121e09641d18837148a11e44b188eb1352141431c842484b311a416140d381a63ee4130825902861c3c07d85948a6b188c0ba81f303fe07e45e78d7a8a67190c3708a4d02ea188a0e7c6431cae28ec05e86e10f3a1e7c311857d03fe0bf205ec643147602f2036c64319061d8c3b084d9164a31dc51d80030466177430e86e100da073c05e452f8bfe2422296cc35123d141661089bc88f31e642b2877c88d326244c8867f13190e8e15a847906d725841a489a685c3116c48742c392ee14144c4896711ba26341708954852b0d24585425984c20a541618258839f073c13082d71a6e096621e8cd0839f096403380e10f2101b637082330c861d8426c84e309662c94536824f147619e403681cf0d5a34dc1308045121e116c48b891b11a22434170c5c7069218e4585406d8bba08cc0018d3f1fc20784170806d08d2186a127c6430ba2093c00381550ec20dac27184d914450dae1d1836b0dc2190c127815519161a9c51d8ff487471744321824f02aa181411989c315ea001c51d87610746288c63e8edd071a14263718ee88a0b116c54e424f8a0a17443218b250ec61424194833315ae093c3a5452b88a2244a282c5d10c86002411a89c30a0a1d84284852d09ba138c1d18c630a5514b676e838d0a2205d4059452b8c8617440048235138614243b088a70a0a28ec27583a90a2205d455d8ff48a23027c56e45098ba22b9c1b545058ba200242318b5c8a0715e426984aa8133150404c44bd88ae12b425480ff097913fe2768e8089ef133427b803289f71dd43bb898c89ef13dc27cc4cd08ae13e207cc4cd08ae0a4463e876501f219543258275006613dc27ccd11105513de2668457097a13b601280ff15423b2225ece8100ea122c002854906c900ce22b848d17fa00cc002882b1fb212b2253c78d0d4a2c12251c8211086300a075c0eb1322267428a89728943326c4ab84c51181126e2ba8ed8890b1e2c3c482c91609120e06883e288f71d1c3a4833a88e3163c01e859288bb100c2a7445b889611244bb4431807a3ac2212c9a9194e25d41068f9d161510663c483fd0b81101620b84230b7d0fd60aa83f388b6117400443f1843a07c40fa829c87b3112c4c943d785a21e2a189c78b0f12097e2a28d3684bb174431f80b304bd04e609c87490e8e02cc30f86ef0cce332c01442378ba63504303815d02aa347473e420d92ea2dbc4d4403d807a08dc2b8801316da24741068a2f07ad083611b8571007a004c12e831304190f5e11b8571007a004c07b8e4509fa247a1e2c69b17ea1c82181c6850d0e1f12173cbdf169908de01e801304ba08dc01e801304ba0f147ba8643150e2db437083030b0e0b9c3cf8a8903ea2b741d4862287ab12cc62b8c6c878b00f407b43b9828a23b21d0c7b712590e463258b2486fb3d047f04379909612621b5c5d10c7a187209bc13702e90d9e30087870c310d8e2ee8898867305544f9432186f2157466e430d8bba05c405942e992d227344ca42798ba2399212fc5d11d5905e631f85d102f108ee74288f68423242c0e4c91711da019446840a38f1a028c3c4415b91d21a24473415982863a320a6c9a70bde26ba099c6571d75) (ReplayFast.packedGroup 6 0xc7c1728ff30d5200a45f28055088e2ce403a84b108262884393405589f63c5c48b88350f32015448c885d121d058e78b8697031e27843b087630d5e2d8c1298a9301ba27bc57681430a261ab433c84d509d20b8461d816300220a042e784fb063e3fcc35482e5005210d439386c10842393c1e082251bba0cb45704163920e23ac4d489b12022058a1d4c999130e255c4438968846b094c3ee89ff0bd208d472543879272089c48342f185e2267c3ad897885e3312417881450eb623dc6f988bc85e32ab448342998532393a0a2c7b111a904d626a8493133223ec46f895715ca250c166892c811f03943b1876101c62a4c06e80d70d5e2d8c4f7818f0d2e2bb40a18513011e0a0418f813509aa051450c82f1047335b40f542358472240446788f9046a23ca11cc23911ca22bc199c5c704b508e60a48a51117e231c45c82358b8e18e469041eb91da245c4688915190224340f5890e828b09a4013838b156a188c2ee8174826b13ac09a872707522e34613413585c20b9436086e1143230ec5d682f10be2248441a8798811f1d84259876304a6135c64b808f05c205143a38749044a04d42b08239065600241b6838704d21b043708a1918762eb42c6810305ca08d414c84fb1c9d0a6639c884714f108d647589a912ea26dc56c8298828b051400385db0e960ccc1954145887605143a285dd167600220a2c74b16ae0caa09ac747196e10ec633861d0402383a072c7610966038c3578b6313de063c34b8aed0286144c54986ad147600d440988a7084a1e4c06382c704b213ac09a83e50e8e1d2411982350012051428480e4828b17c44f081448be33b14499877f1319051668d822504a61fd43e7884b122a24444878ef9028a0cf41b6847a87b3075c487844b12821ec44c341d787b225d209acf4103ae04d470845cf93c2094c7a38d6d0fd21fd43f088ad0f9e202481f85270a5e0b7c49089150f321ec47cd459d8fea1f3c81f4193901a064a1d7c90d0c9e244216dc97d0aca262a0eccd6d032723b448b88d102921d5412140e38f121e2c071876105b6007c52c81d90e5216bc0c984dd0e2e00f421242db8ec6038c00e859d0a8a15241fd831519a2003c40982da831f193435383af0ec61e243c580e303b20c5400f83ff07f62e740c78cd0875f1a9c32687290ec21e243c585af0b3a038c0c9801f075e07745ce455f91e62c3447a454d8aee1e7430b84ae88bb3a2c00d80dd1cb10d5e1ab8b0483db046c0f68eda86af0b4c72e412b8b9e1f240958610826304c445d432b8abe187216cc78d08ba1e2a147c2d90dc909161688c4507ae2e2c352824484bf331c12f860e84a7094c14742e794da134c32982e684a7243c3ab825311d9098e2a6832a84a7401c39f876b168a094a12bc0070bae2dca129c2530bae08cc12ac1550e2a0b6453b8a310c0d094e12b825304e61c0c7a742538e7e354c12b82530be20f5c7a742538e7e27043a58235001208d4129826304aa3b8c3c6426384c60d5c16c8a770f11094e2fe82530f150d5e1318d3702860d5c303473f8e061cfc48a87ad04ad1cfe39f863f0ed71c0c51d8f4f04ad1cfe381803504ae1c1405389210d4628b402e82c70e77389c3ce810108e11c8e2b2891284af247412b828e8e370b4454986af0e321e0c6034257a00e095c42a47178f1231c43c5415f8bae057a12bc6a70c9a28c412b47158f161e3453b85fd1e811c0e38182d705b229dc11bcb050f11029e053869d198e28f451880e3046d1c0e3c5878d0d662c1202bc057001112862bd84a08c7b36145a684d30aee17d43718a8f0c791b765ab8cd88d471e843cf90390847108c23845b3944212ba18ec31d064607d410f424581c209cc1228c068657174c34e8a3d0f12038c00f81dd0656338a2a6c6a30f1228341ff85b2894315f4014443b871a3b74548437986f21fd2197c0b30c42319c7c2832e885b1c4c2e080f50b6d0fa6158887e85871d14230845f0ce219dc1fb83e0858312845cd8f18828b314424a410b93d615246dd408790862efa007c915121e03dc289854d006a0b0436e86ef0e020b8432d870502fa1c0c78c890b122623b445982c3207e01440a2810b0ec220dc4208a4909d6206c3f78859072e10ec04385a1001e246c3eb877b106613cc1f483cd085910ee34b86db0f161c7c21d89ea8e0728943774701818e1092378c95f0f7224ea377c91505821b5a372cb970f151b8e5478a090dbf2a3c3d08c31173d1b762ab82c10dba1e743d0820305f600a45038f748daf1b5c48546dd924203dc63a42c1922a03dc2a68bc708060b045e582f304f6153c06e832304361042367ceab156d016626c83610916330c02c46c991b225ac4b685c50c5a17a235fc74f0896131415a84731bda013c0248d768d7b17740b98c2f0c3d0d8629f83608b4b2c142db8cc70f120ff435c41df95c216941df416183be0582334c5d90dd619a46c646bb9226145448a46b78a3a3be2355c699087a1c7a354ceab05e20c7a345c4e7150d1a162ec8d128cdb22f446d895312ca31a44bd466b8aee1e8a2a8c5510b6d19a665686768caf329443e8645805215ec715464185e6094202ec05d1475161e0a487550a82161c2448045067a343a173c2cb169a15dc1738ad107b618f681e8e8a8597121453b854705961e32318c63b0f9a209459a8bdd0735))) (q (q (ReplayFast.packedGroup 6 0x51606381f301c6003c321865b0c4e063c0438d6d1a36155c3ce8aaf0d8227842f887e1028a20240df82de859b0a4411080c708d6094c0f980e3001e19643218627031e3f6c0758c6d058e10d404786c10db6278448b834908e6244441b82cd1466193c4c542cd922a156463589188523003c32c890c8443088472b8424847723fc4718c691189088600786431232242c0c780e31226021c48b800f0c863c5c0f980e30cb62344476892118ea1ddc6de8595121107ce071862503e6243a00cc01d0032153c7fe41f3888e038c53781f3039e07d6270800f031e2d143b280870aae20ac5ad8089091612342a48cfe83e7003c32c8643031e038c2958911154613da0f8c4a9095a12f407f8e810919073e2958910838727842f887c8832f1a5c73b4163831e245a043c18f122e003c32189191216021c06388ed0b8a003c32d86430cb2243478b80e31c72234448989210eee058c6b68909084a0aa42ca84d3167a111c2c3890e82c7003c32d88d10292038c48985c50c4e36f46dd8055122a144c487844b069213045bb4087831e245c488800f0c8624640438055001e190c68d80e30cb6242c47688d11212244c228877f0b29039647c85371255021e487800f0cb224340c7891701ca36ec289800f0cb236f463680e305c2094c32183491df2021c41b40e581c60b84129800f0c86346c32c865b031e35b448b80e5124e24a44928163126103961708d1b01ca065c4aa810b8efe042a072c9670efe03920cbc2e1122e35b41298d1b123217140b1823b127d058e25b85c506ea206459b85131be217c20abc907135224e44a788eb1362311c2ca414592f624a447b893f11b616544be410b92b223cc49288d7127616544ad40e592d6249c46c896d11ea165449e40e3801e190c77f801281af245c040c8ed11a2243c4598c69121901560858afa808719b447b400f8086003c75c876301c62a4c3c682d50ec20154274828080ab035c3b084b30ec6010c0718a93001e1e3416a8eb91b761a5c33c818f00aa0a0427384d704b2020448389a9136e24e44a78963059a23aa040cd6d031e00f416385f1086a023c370808080ab1d8c3b0804301c62a4c007878d05aa3ae402a84d7050101563b18265001e1e341538eb90086038c34b818f01ae0e4c3c982530ec22a4c06a82d51b761ab433c80e509ce234c6b68bad028a055c02a87e111e6249446b90651275055e223815705c105162e389490f62266202ac793175a094c02a890f0c721642072c763001e1e3475c804301c62a4c16a828081af010c0078eb90ec6038c549878d05aa070c3b04055828a237a021c0e3001e1e345c08eb91b761ab40c78055088e010c14880d68087003c6dd80e315261e3416a8eb901ca010c34b86ad01aa015422383d902af065c287850b08360f8c2ed872e81cb01543b0800f1b76038c34b84d309b20b8427e8573002615bc2d48a19157200a202ac0e31526003c3c682d51b76010c34b8f470ec2289475c8d6d054e063c07284d309b22eb412980551012073c3f040559ada015448740e581c62a4c007878d05aa010c212408193c20382021c761096628940078eb91b7635b40718a930f1a036c5c082d50d5a1a5c0c7803d018e0b1c2f88081086a010c0478ec30dc2278406b844701c3346c4768919122e2454488890d06ea1d5429a8b3681af123c6d08dd90e5d0206040870f0f39020625085a9171d010e3c980c704b200f4163818f086a023c37089e11a36010c4874055916618a447640439ada17c4129874314be32642828d6d0be2094c2ce400f81c61abc34b818f15da2d8c02a87110086031c3cf879d011e1d8c18781f508e2087400782c68087015407186af031e1a5c576804304361092021c18f01c61a5c3578aed13de058c5b180551526035c0a186790086039428980810ec224445d589e118760b840ab8907132626dc3bd80e082af278417084fb11da038612987c9108a12cc070899512d640dc12d837281c3094c3ee89ff01c2392c36440e18fea1f3c3ee89ff09662ccc797834901c22d1c64740e1915e13a446b4081844a35b41f8829f061e1d8a021c18f01c61a5c3578aed13de058c61d8b6305c201543888a9301c2035c2898b13150e11a41ea8265065a08740fa81f303e2027c3118da30b861d143a385db1a2a0db42f88043167601bc11087371fa6125442687ef0102089c0ab422191a6094c178837904410cb6170830f175a09446b685f104a623b448b89151902246c199890e847332ec47e422184a623dc4b28979117a29e412d416381c601543578b63031e1a5c5768b9b0ec603940b18b2b061e094411c416381c61abc0c7869715da1c0202ac0e30d5e063c34b8aed00aa2cac21280e30d2e1abc4f78b63031e2bb402a800f0be203946b68a2504a6144c3c980c702c6096421a808f0dc2278468d859c811f1e7c080879c80ab03943b1818f01c61a5c3578aed00aa031c0b1808f04420cb421ac02908e21ba43ce432d952603740a1828105ee0c7a047c055018e023c07186af16c6063c28986791232245c48789111c7a24320b1cbe5140d01560718697031e023c07287610d5e2d8c54980dd13de2bb40a185130d5a19e40b1805509ae243c134c91913ae245202ac05503ae0e7a02ac76305020c7c1348f450ec213ac2598c7500a909a665f826880ab) (ReplayFast.packedGroup 6 0x29b4269845708be118c2578dfb01e216ec2df843d0e3a1614562407588ae117c23180250aea10dc03a84af0b7e16dc21083190232154c201872482af036c269876504f629b4231816f15a2197c0db81ab0aea055a0d5c11513821d243a2802902e604ec50581ab094a2c1474583170f1906de0b38bb1076d05be26980db022a1d9413d826514da04d422b845f08c627043a48447036e18fc1cf819f03ba15d40b741dd888e115c0cf839f08c6117c4e0874902ae05be014814502de1e9c4b8419f919625cc0cf8960822b009408a85791d1506de22f826508ae118c230874900ea0774257838f08260ed42df831707660a7c0db41dd88be115c23189c10e9215d40148145036f243c490891f02df1e9c4c7895f1192240c49a84c5164505160db82ef054a3a4414e40db94da05142ba85790052134c4e087490e8a036c32a865b02de088c3b281910276348c0dc81ab160a028a06dc4d303ba134c09a81f50cbe036c11041f5828a15d42bc84a502f207d2110c1351e950516269861914da0884269846308c2196c0a284af1a1a01d2111c1351ed50886536863f0c9607d6223845701ad055e012815683e7101420b8550832f065c0f6c0f31d150426084851f13ee1faa0cfc90511d231a44d341979d16117408e4145871e104c0128554826b11840a28135032e067c26985f50aee3a2471b83db1fbd067e0a2819f001e3dd20e3c3b91215067e22f8457028a065c0e388651412077425981f30cb61d8c132819f03da13944b941ed923e38fc3db83a103da261a0f9c1dd09660a043b1864d1226088c2728e3f12160e8460287b703db2c8c47d41dd8ec22d643b241c7828a3d920cbc1970b121e820cbc1970f41067e49e88b711e233ec4a04197828a27043a48745093a162c014879f0ec21d9461781910501058e4e081b90585055e1c58075095d04d60a2815705021d9424e814502ae0a043b284d30ec618fc72086e316da058c09a8995133219ec4cd416388be055c22b82810ec618fc6b68597038e19440b1818f814615fc16f41638b2e1ecc11141579382192c70c8a1a828b36dc072845708be27043a484470e8a24540a28557093a162c2c487650052099443e82f50f3e07f4617813d1226246c476890f0ef6145481f88371082206c52f88b31a162cfc05482a51ad9051622b80e5122a326c129845f08c61d143ce87a11a9a2bbc17b82f51ada00a403a86e71c5a12bc48e8919121e244c45988ed121a10ac3d9862f00a2306c48f883d108227fc4128a5f0bf6021c468826b191a3384123833d054e04f430286070f1a1d7c2fb411b9206157c47e40e588c632945a684d30aee39346fd85b281b703943598a770d62036c085c00f0a71036e0078b050f1a036c77785ba81cb1d143a489c108ae095423080e50f121e2c2a28b0503ba338a072c45708c2111c3a287890eca144c57582650c0e04f40718bc71ada24544878c8114a223b2071c00f1f0103860438af1014f029c13140c78bae1cd2043c65514da24540078bf10dad01861e687c080ab003c26c8d050ec900663aa82270fe900561ba8b691611003e0f980e3001e196432d80150c86063c063801901c201540b18d1b00c2021c4aa810b1249021e0c7891700320384007865b031e196400a80c702c6018404385570c86346c02a811b03e6038c48880e50c9e1b043ce872302ad0396070800f0cb6063c32c8015018e00640b1806100aa038c436880b01ca0064070800f0cb6063c32c8015018e058c03080870aae190c68d805503e6038c2b2855902ae24543ce8541205d0066063801918b2243a08dc0c70032003c321896d18b20064007864312da015432c895b031e2684063865b002a058c030811b11fe26c43aa814482c7031c22b81f482370064007864312da031c07186590cb600540c7806105b6021a063c0c715460382075c4cd03e1038600c890e818f00640638055121d031e007864312320064487816303e6038c00786590c86196c0c784f71a362344489890911da1dfc2ca8a6f121500660f9800f0cb2196c0c780c700320292066c46b0101029623580d680330064075800f0cb2196c00a8c4b023609f406684e7014a0d5c07f81ec80330064007864301d619640c78197189609f407087890a2609a20cbc163018e11ac0f9800f0cb2196c04040c7801e03ac32d818f04e6031a0bfc9a10476256a070c6ad0e32296453e401981d6003c32d818f044209f400c80c78e360f5a00cc00f0cb603ac32080e302fe067c01486e70f3e11ac6ab8019140e106c0cb85f105aa031c32c8c6d0c8607cc0c780e08443003c32d80eb0c82038c0bf819f00521b9c3cf846b1aae0064503841b032e17c416a8415018e190c68d81f30cb2189c2758765150a09941848f2b1ada058c3c686790a2608d41d4419f818e003c321865b01d6190423581f301c619640c7808f194a1c3436d8c6d05aa0f5c2f880e19ada0382075c46b04a607cc0078643031e08840638291059a067c16381451cae03ac1608435122e023c1a486c108e620dc51989110c9e24620cfc2cd0442031c235800f0cb2196c0c78dbd033e13ac30c42cd8442031c007865b031e0b346de819f010e155c3d08a0705f610d2166c291044211ac12982cd02890b7e3c58b030e2d0b56071800f0c86063c2e189e11be21a5c36d88530cdd)) (q (ReplayFast.packedGroup 6 0x18fc03d81a080bf02e401e8d410d3e01a402f823302aa115413b827305fe01dc0098063088101de0aa82330ba61d2c31f86bd177611640b78a1500ee059c087810280d31a8443580b91a821a7c2e989bf016a1104009863f02721d2c28380690dda3b3c059405f8d4221ac6a085d300be116422f80130c7e05bc28683dd0cce03445b08c6501b2138c097802915ae043c0d4416f8ae615bc2808069805206e40d0405f8d4221ac6a0850f0a163f3c73786670ada00a406c801300be01a422040d9800e05cc12e40699a820364350886b1f9e1a7c34a806919ae136477640b981ee350405c86a108b23a5c28783df13d22a920b3c0290dda2afa0b1c4d1093504ce2ec888d0cd1044609a8e7304c503be2dd85c10af6110a071c4e10ec9031e08081b2817f14541a48639049902f648a85351221019e30f818b0e4d014e31a8b0a803f059c033801f0a7614c44f7800f02c6004c01e8053026a2b4c5678a5903b629d404982731ada247405e8ca303d502f66b68bad018d024e191831b01e63642033c01f0a7614c44f78513001e058c009803d00a6019c071816715a62b3c62587630eca29640ed813f0c4e0c8c18d809302223a1c05e80bf0e9203bc1828f45196e304c64440bf807a1d2c23284671e8a04ca05ec13518da02fc2e18d6d175a02f44b8899b12be2694473898112060d247bb40bf92ea26dc4dd825912c60e1c4d48b0d017e294c3954167803e14c40cf40e3803e14c401e800f04fa3e0200fc00f02c6004c01e8053003e038c2738a410eca2ac413e80a282670e340de8fbc81c700f400f81331896038a0a7c94f0f72267a099c163003e004c09f8132817f26ec12981c1017d04ce01e8bad02c6014c0078135033e2b4c4008d6d123a031e05e8259018d02f63d680bd0f5a23ec4ca88df16a6266205fc9a9041a3c1a033c00f02c6004c01e846f1f0100ee4ba89b7017e26ea00fc03b003e00140b180130f1204cc31f85d106aa358c53b87630906019c1404133801e058c009803d003e001401d8053014636b41c884670f121e340f089e71f6a2d741b185ff123a037e3d78920817f267c4668963135215c4475403b803e119c0078163002600f40298ad3159e29d43c688011712004452c8a0d08020ff46658d6d00763f745a080de807729d405f8a75007502fe1de8d850b2500ee54180d6803f003c0b18013007a014c0b38d17003e2b4c5678a75172e1e344008b71054e2ec45dd874b088e1194004803b0c920e7c0998d6d017d04ce3a5846517760eb4724856f185e06c205fc00f04ce13ac3b287ad04ca25a41748c1c8077003c0b180131a2e059c01e8053003e2b4c5678b9716e21d2c223878d14b22eec53a8801054e094c09a87630ec22eb46b68265096600ec1c2836d1212031c0998911017e02a4286855705322cdc48d85c7033504ce129890f0f2e245c48881c51dad031e4db8907137626a45a988ea817f35b41458193102900ee01281bb1709007e0b180131a2e059c01e8053003e18fc01d8a7716e202fc3c786030e960ce4581403b801e058c009801f0c7e345c01e8053007606ec27e8f80807700f4007816302ce007c06380071f02004c31f8fdd1b0a00ea033c00f02c6004c01e8067018f27cc28780d51965019e31f8007018e053c1868171143604cc73683a70dfe027c0cc401f801e058c01e80530146003c00f801b172e3f0200fc16702c6004c01e805316e2007c00484650615007e0b180670026059c01e805316e2186c757801f0bba2eec0038253026a05bc3138649033e0c4c13786790aae15bc2b9838d00523ef45d6852f12422d2c3608917027a1e640e28a9a833f003c01e8f8082df003c0b18013007a014c5b885dd1776001c3c483fd1f0236141378fd70ade082a0b3c789001e058c009803d07ee059c31f86b903c21e320b3c167066e34542414167883a1bfc82280231a2e06d20b1c1570ff504d609a803d0ede3d1c0abc03d06fa03dc14b878d09c227ac0e98292827f09fc171407980f21e8209ac91b0ef6244a070ce1f178e0bcc20186ce80eb2f1456a40018002312c03a40c98c9a1d8203ac07500020324485890d11da24742c188d11c72245422b890f08be244c48f851d0ee20adc1298a6d0c4e193448b834902921cb445087ab0f0a24842968577155d0326007891c80eb00043828811122a01d406482dc81b7003c16e40c994da003c31e82e70cbd02c648e8075921600ae3da891e800301d448a81351242115c487845f02ae00043d6898e8003111c4e08457026a055c79e8c9b02c601d409287770a2a156c06d81671e5a1eb4070895f1192239c4d98051183609ac00588371082206c3f78a5f09e613d45668083079e0f2c064802b000204fc3dd87f30161059e3d6821881b714543bb8457193611844e0844704f6059c06d87cf02de3cb43d6895f134a26b42e2885d0eb2006433c8bc7126905be4e08a1b093e35aa0b3c655018d058e0ab8075026a3e020abc00f123e04d403a900c828b36ac46840db9936094c58784730262230a03ac13508ae094c22f846308c227043a4844709a6036c536876504ca09ec0ab800f0c86193473c8f17033e01d41c7816f0af200a40a28d6d02c6059c00e83e1035e06da0b1cd6d00523c5c22b825313821d242238745185e058c0dbc9e103573fe43a1416f801e) (ReplayFast.packedGroup 6 0x12cc08481b501a6050448481350f26096401e8d1b1ada070c0f081cb0c5e23fc106898a8397078412981cb041623fc106c96d16462312105c2530416246a0e5c98b1c4226320e1cd6d1a361e043828909026a1e4c12c8253007a09940e381f503962ecc4f08c01122e070c3f0884510da226c7e28f390aae0ac43d1878514e61b040348627206a06fc28e895483971c1412988e3084e072c46e88d704170dd471741f59b5623b20bcc781121212cc01e82650ebe05b401e817d039607d40b9c32f03de009c0118173041605e41948c7883eb078431d8253122607d44b58ebf11e907d628e815f11fa2c8c46141ef98de0cba0f0c95511e6254459188b8839726344b788c7120223941358b2283332e9c48740d389ce22cc03b891b03aa12cc26c84d3039606d43c081090e0a01dc09a825309c600f433e89190722078451d890f03de244c46880d3121614740cc88a30f0907be565891702be07ae28e891283c312cc26c84d3036a094c01e86270c7e244c487891703bb14740af41d589c624320e5c1b5021224240788077026a1e4c26984d904b2138c27384b3007a182c3ae81cb1f8a155c3d186c112360754436892283ab21dc52482530b9a19f46ba8665045a068c489890d1166243c28e86be83972124502892310922814422889d14921d74129898d12ba25bc463851d06ea18bc09586bf05661a3c3c241b5923e03c40da875d028201dc09a879309a6136412c825309c612cc3cf87a10d82155c2d187890cf23f14487884503961c0c48b8b311219072e6b68bb90f9106de48085cd1b4d06d60a0891883070e4412b832a8213042448e4121931e14743c0895f136604d461a89a50692057c77c8acb10760e4445081210f09057e1a4867f1df2294c60b41538a3a292444e85b5045a1afc15986870f09042603b891b021229c448c410981e201dc09a84d309b2138c27385970b9a003c484879304b2094c259803d0212057c0a982650ebe05b648f88b31226243c4688b23104d057e6b6881311a1054e3ae860b0fea212c7e285570f461b043b186270cb606fc46b4109801e00f4084875d001e094c48f890d1166244c48786330a3a057c5248ef906922e843b141098b9a1d74484879304b2094c01e8265021209cc6b687e1106e243c48f88ed1902244c02882b48213247c485875d04a60aac48688b31226243c319800b02be14740848a49113a16d477c8785045e08b41814129949a04a20a0cc31025312843d040f189a6244203cc07902a61282071c4e309b5030e0718135186a245c48d874d01e2030c0d084d91232360c00888d10c5a05044908f170d9a04a4486843f0b1e34f41b6833d1705050626c8d8311a2068448c8ebd036e06d46bf41299166030c26c8d8311a2002c1cb81a1123218b400883070e9a1c143668141122206e43b288ed006609940a48fa3067a217c434818310ea1f4452f816d042a061c4ec81cb0252082440188048283068448c86cd097e07847198873067a212c2d88def1225030e48a81410c8629d4589819f14762344132890d11da18e47d1886914be276448481a90185050648c81410c5618b448688d109ba083a0a0c141165623420a0c919122a3b0c4868141108a030c01e89131806244426681bd03721d940dac9091ada23b413283e88283245448c8ec3121a171c3a68a7f109e377c2f38b470d062c543d4813d02820d04476892103721f9c01e8911017a2424489852b0156145c27a40f1922e246c0718135186a242c0ea81dd013a234448585c70e9a22cc3828597034224643d58921007a3b0c489890d01e2244468d852b02be1f2453f889d0bce2c541a081eb149a06d425086e707cd07ae3a687811212034c11787850a4236220afc00b02bd03c626c87611d8606840de84c90aee40cc764838f14c20c04078866b0e2616fa0afc86d02bd078636686f910ae0db42c7890c83bb242c32d87b7049624520eac90b122e3b0c486862b1232068404e40e39d86245c48d85c70e9a138409a8c35121a038c13e827f04ee242c46888ed0c722c0469282b7121222843db87ab0f0a245449087610a2606d4526842d0dce00a20e9c4510ace01cc24b41c58c2207bc30641bd949a219443841b9899a2a120dbca4d094235320daca4d09421e720d8c51d141d06be007891e83531b8470141a189b22a1a0cfc4dd18ad0666136800b0ba21f343188c731555057e3408170803b0d7c5ff8445152e182400e815e832717547c5418b98fe366c6634171897e0dd4228875d1046211424c8a3900e60fb20b7c7fd1369059e270876682ab183c01e823703aa3bcc1fc41478c6a1a340a385ea82a3144c663413987ea11fa099c5c5002904260278108821f1d5c12d40158eba0052081c00f0d4502fe3a980be80b30fcc02c40d98dd604ca068c5cd0a7902ee25a8320801300240a8406b9956007a004c0bb001101060208008807300e40044005800a01aa062c0050189000e00180c481731a5434e8f6b01721a7434a8fe28173195c34e8695016102de00b891e816b09cc18e407b80ee0bec17c864480ef1e843cf86f3094101a6781896c80bf00f434e869500be3cb2031c217181e24da02fc6a110d635042e9805f0006001423380b70a163f3c02c856d0ae6004c31f8d850415017e350886b0ba6017c00484650da20f7c72480590026)))) (q (q (q (ReplayFast.packedGroup 6 0x244c48f891b0a5a030c443890e80eb23b448b80a3005a1d840a8806500f200f4044865b00ea054c2ab8577039e346c3aa85c5007a243448988b3122201fc25f8ea682a71e8c1ed81968113245c051802d0eca09943b0815100ca01e4484803d0cbe0a04007808902a615dc557890b123e30d412088d0811300f403c8913005a1d94223844b08a224442bb8543095240cc0448aa1091a243a0a9c5c50cbe003c48f8bf91a361d540d540a3805a1d840a8806500f2242401e87930cb2038c0a9879f1de61e7404782e50052155c2bb82f51a36055409a89e10146144c2a0825304b21f843f4880911da14dc48d890b05520a220aac02d0eca038c0a9806504ca054448b860f02aa0a9c33c88d1123221fc476415381c600b43b086590eca0994313815100ca01e448b803d16fa05b43ce86570aee2474476817911c623a446e88db02b617145fc845102a505e632b8079121205e40be82b10f6a21fc4a3417d935e09044a641798d12247a0b6cb7d01c600b43b086590eca0994313806500f2242448b89e11e66234447681490bd221a452f8a35123d048609a80e3005a1d8432c876504ca189c4848917007a23b409084931a363ccc4f08b7d08a21f8442f889f0bd1048609088dc82a71d743f0885f0bd22d1c70587b511a905466b680798f3e1e7417c84a080cb00b43b282651b0a2a1c48b815102fa01e44848e45007a23b4489891b123a01940e48ebf08a2242c48f8a2b00aa035a0a8c02d0ec2192c468406580f22424722802d150e048c4bf89811de6023c03280291b6224fa091c5770f3904864c8898f1d7e2632078c2f505ee00a4250802d086e28da069c5411d8e01540168765013202464f584910122106203fc1350efe01ec4844053806a00b454282c70626003c7ed84a10f3a065c2d28d850d4a1bf2016c0f1122e134c26c807f1c8a014c1c880f1005a243c189867900da1e4c12c825309c612cc0a8891101832b2c01e890d1226246c48e88d1069217ec00585c71616219c434804f00921f3c51f87d11df20dbc289851b1b162004555890a805b01fc069802d05ea128417b80c0805b00f425984d309b2138c016807f1c8a014c03680f104a6242c487891f0f6a0482078c07f00a601b4722802d01a6138c26c84d31bd618fc2e8870304e6060c1ed81b3018e03c47c280f306ce16f2029c4e7116601fc0298b1304ca190c0078123005a24243c984d309b2096427184e7096600f4487890d11da05b4634891680a7048c03f8e4509a6136427181510966014a0a8c4e71165014e3c98259123a243c4868c4d123623b448b80510692171c029412380fe391401680d309a6136427184e71bd61744091815107b60a040a9891f02f224720a9c5d10c7e1b843238c6503123e1456b41518ba218fc17a8a7503dd048e03f85d10c7e37ac01680d309c6139c0078ad107b60a040d980c701e603c42de8b050d661202078caf7088501fe269807f1221035652b801880ff00b4484879309a6136412c84e309ce12cc68d807f01aa208c422886d1f8a155c0788fc50aae00f4487890d122622cc48c83750ace158c24c807102462344319800b07360cfc63d8b270c25048e0be8a2d0caa2fc40e3816c81e300b406984e309b2003c3ce8ad1058e03c471340d580fe134c68d802d1212034c3c984d904b2094c27184e7121e2434459891901aa246c05c85d30cae3d5c48584a1155e24743da891f01e316ac05340d5807a244c3bf85b502a635b4065c703123d01fe48b84d309b2094c27184b3007a01fc007891901962924486890f1226247c1a486b68197003c3c98259007a21147e28557155e246c48682530c56244c48781dd123d01fe48c803d09a6139c27184d90f2609640168909123a346c259844d01961714129890f121a244c459834906ea1dfc24c80d5104621b41cc839b0c9e01fc383829481ab0d242e28a7f14921f2442885fb1df235b40a8891e8197171426c825309c612cc422884914fe2094502890f121a0d241ba864f07321c1c2f3402d81a60be417d84a100521e74373891d00f601e406589e1005a034c17d82f9005212843ce86e70d82105c179879309a6136412c84e309ce12cc078891701aa00d42428679172e048c2de85131816243c48683490c6a2cc4585812d80a2231206ac25312e626bc4b08f3306d638ca065c02d0596247a016c0d305f60be401484a10f3a1b9c360807b026a0bcc03c879309a6136412c84e3096600f406a81b510da21cc425891d1eb6227448e81c310ee292468d8253123619f46ba8c1f042a2bf4096891d0cfa346c1298375093200b448984ef079e0f2c3c287c31ed2032c0e687c483871ed44a341b581a60bec17c802909421e74373891d09a6244403c807b03aa246c4e5891881ab12cc06a887310963f1448587b51301035600b8f9081a71e4c26984d904b2138c27384b3007a01dc07880d300f21e7c09487a10d8240e42ab84a10b4607f47e2890f1092281408480350462365c48f82a5053a3e4406a80c5000601043a585c30bc628b421381b51d3a1ed44d641b58f6a257a084c79304b21e842ab8fc5109228144228a49121e01a46778bfb11663aa423c8cec80d31e4c12c8fc5108a2924487803d00d206dc45981eb166501a63c0803d11fe25b446280691f5a2cca069c0f100ee134c26c84e309ce) (ReplayFast.packedGroup 6 0x195c52085770ec2194c0648557123e2a1401e851300a6243c28e897712aa3e340344053805a00c4542805300090166016800514822462029c0590d961242025c657005a00143b28a4101921e743d08e270622101201cc02d000a00c4542865715a21d843298627148215dc250891f05ea1e7c36089191ada04d401e891b11da1d4448885cd0a5606fc48640379a36173433e88ed0ea21e1445081cf0fd100c64858005005a032400b80cb005a35a4002400d81922472002c02d00ca00140068a851fb600c403686f70dea12840cb87a080630034016876504ea1d843138a85000a01d403286c1122e197c00786e90dce1b6c38984a1005204d44f085b70b7e144c07981291212247c61a80c30e9a2fbc15587851142218c0cc85e6801b0014032802d001a1b8437b86f5028200962508029004a07b2006c065005a1d8400687a1040600c4373871319cd00c601687650ec200140328ad50cbe09ec0cb802503e5003601687650ec2001403a80650aae15f4250879b0de61ba410081fd15aa197c13d8031006e003447988ff11ee22c425f81b6801b00b43b0800515aa278409a862700ea0194360891700a6243c006890900f200e40254079869204c44a984b90211014e01687650ec2001432f819115aa2784313807500ca1b0448b80551e66012c19e84890e8a1d24044404b8eaa179c42f8a33009500de01e844705c2122c2448e6708ea03ba018c00500ca12843748ad500ea15f401687650ec2197c0c8827b0de604d40fe81f70f361b0448b851300623ccc35a8b7d123e00dc29f81e3054e1e14450886f00970ebc48c403786a21ed45f7403180ca1bcc09a81fd0dd2001403a8917007a1e0402a8547160a028c0068909059211b414e801b818a27a2006c90f04a6346c4f082831ada24743ee89ff121a2c3448d4005801a23b401687650ec2189c00d8065000a128437986f713c204d4374857b0afa01d448b803d1fb6372468d8b5f0146247c02a8313051e094c33c811d006e1e34582854507ca00c46a581590e8e1d241128d1f067a247448d833b12320db422740379a6e050c20c4031872a077a006c075007a073c01e8913006e019400284a10de61bdc09a86e900ea245c0068909123a089c68d8b531235003601b803110f208f4016876504ca1d8431380e30036019400284a10de61bdc4f081350dd20e5c03a86c1122e346c140807d123a003401cc679090a3cca006c1490eaa17a4485891b10d2081c5a98dcb0fa2061c1158229079e1f54006403781c62342018c91701c6019400284a10de61ba44318ea51235006e016820f150a019400284a10de61bdc4f0813500ea245c01e87610eca28ac31382651a36006c3c080e100aa028c4848d6d04a61f844878809122223b464880310cf21e2c169823680631f744ff87f51a3e17a402581490296237445780af00e200c200dc07500ca001425086f7005a346c3b287610c4e28ac1078a850de604d40fe81f70dd21e6c2be86c1007a1e4c79986b5003635b40908910803700444f080370e9208944f489d30072006c08c8ff280732df40628dfd170e0a8421c834f054e0c5c2e083bf091a144c1b682590fba1f84502889b0f0a053201bc29d054a0afc062800300822c6a002c065005a00143ed87651b0e315c3d083b50866389a002c0650f42080c03c8075005a00f43c987610eca361c62b80e304ca01fc029809b12120d6c30782fd1a360a0415380f3022616fc2a385410776094c12c80a1000a381c01b80390e96170c6278d6d0fc220240ec409b8f420194101807f00a600b43b0862701c6315c6c3876500ea245c01e879300f60bec24280d3026a389c4f08d1b0502288433c825304b210cc20285b701362c142a283bf1da2377419e874b044a347a03fcd87016101e603280790f42080c146407980ca00b40128433080a1554045876480eb019401685770eca01e403a802506fe10cc0b184050952022c072855480eb01e42bb8a6d00ea150c3d080e514120eaa03ac07914da1924016806500ea01fc2fa802880ff40e407e807680f300b40328a6d00ea15dc03c86f70dea153461c802880f300b40328a6d00ea1d942bb85970cbe09d4000842880eb15dc37486e70e2600a42df80f316990196091807500ca00b43b282750ec2189c7ed8a85122e234448580c1123e03b448780790186005a03cc917005a0194060891f0e9a00f4489807f12223f6c4598075121a12fc3b2827511a2002c0e787610c4e01e448485971c8a197c68d89190f3a1c142e283750aae2cdc24a8b6b045e08b4422884914fe209458a836f073a1efc2058831085d03b63a689111166243425f803d12260d2428e81ad02be20f448d88251c8a0ae448c40c1807a00b403289111fb622cc03a890d097e073c3b28275122e003c189805504be19e412980c1121d028e01e82e100aa260c228899080eb01e40168065150a1d84313876504ea361c3248fdb00ea346c48b8b5f0f3a12840f285571b92242401e891912262474468890b1166244448f81cf0b8a01fc103831300aa097c33c8253121e246c25c86c316d60db4051822f045a34e408381d300e603b442640a38fd2347c441833d176a1c2a044c13b07e501d603c83aa80cb019448c80a3005a1d943b0862702a2019448b803d00ea09ec32f800f01e201dc3358d1b121a)) (q (ReplayFast.packedGroup 6 0xfac1a6405b91ce1e9c474404d91da35b45a940478aca0dd42e288d102921d443b681451166002c25f806900b604cc59b8453009a0d1c1a0822b10be1fe46c48047030d02fe3928eeb043902de07d8422816b245448587b90f6e02c60d7891c815f244c48b891511a202fc48640ad807a160204fc2d1063a027c2f640a385a209c405182d90f16045c04f40a38aba0b3c16c40a18eda128a04fc32303b60c7204dc79f0f3a3d5c5d240998db638b4711879e812f0aec1188d4d193a2e92016c01309b200b204ac9111166243c4898051097215940d840938e9a14a4620409180a21314566408f85a23742046c71f0e42187c30e8437087e027c7008174811736043ed81bb018d022618f821f07de009c0118430810f1364064407f833a247203ec37b081a103c279407b85a2091414782d880c739e407b80628077194c05c85d30c061804445835d06a600ea039c65314cd00c61588030808f07a43aa86910d261f143ef880704120adc02381270f8501c62668a87037200ca015c457099a3b2425680ff005501a61ba880f101628140e2817080b718cc5ca8cc8807719c433a841d07c100b614b8012804b194c1af8a6b012a133a010c07300e2271a00fc27305a20c6c19180f31b2a047a00bc4c500fd00160168005007624743da82a3002e29d448540178076008400f82a3004a1b0400b805b0536250c46f803d1c0628ec4c38909033e0f5464b88fb03ea25a459188c080b724743d9803a802f005c01dc6c1004a0a8c00f8021123e00ec034879d0ec21e7c26e81010ec611c4013841f03763a6c02d84150bba05d453a818d058e0f043778d3306d100ee01082a3005a009436085d118ca0e0401d892080ef33744228a49165900ee3ce80c70f3d008648e8f4f004a007c0108a990ec500861518a75004a0a8c01d891d004201ec48a8077190101e6302812f18f101de132890d148212cc3608c6511a210ac36085d10c3e05a41b6863b00160e7441487d10e12061201dc27d02cd00864868025004228ec4764021847a00b448a8a7b12422b2c00f891d0042244200fc02518fa01f4151801f00f609f40128ca300f209ec01686c100ee00ea03ec02d000901ee012876280f3009463e86c1004a0a8c00f85d10c3e1d8c1398204803f00943b180690006007c7b24069805a248200fc07b12360994151891d005a00943608a6d00f2007c13a8077129e233414d896300fa2b7c0cd8069007501de3b0879d0f3e023c5478ba2803f00941518a6d003e1b0404387610f3a1e7c37184cd05be2a3c06380770bf232ba043c6c1004a00b4151807b00f229b400f891b04ca2474483894f119a0a6c03e8087033501e65368b49151601e404640878cf6171c4b181c1098e31f44ba81d700ff014414a407d810e17442918c6511d6187c4b1836d02d2131c31d800b08560e743ff8b3480f7009426b876080f300441c1407594762cba02cc4d90eca150404c8ec701220152012c91d004a0a8c36089210f3a000c3248075174a36c402c86f112ad016602c86c112421e7c3ce8075174a07fc6d886490c7e192c001801f00f22d1403d8c2d1ee22704075807f00fa31344688917122a02fc487407f928a252c46a8949128622dc2b8893c80fb263c3dc898680f70e24252861518b501e636089210f3a01d45d28db1006e2424325863f123a084448d40778006007c0c740758c92243448e8059003e244c49080030c9618fc48a80751236313446889170b8e02fc3dc890f18b2242a03ac62700b22484360879f011e1e74325863f000611c44888075122a008648d891711a2000c360808f0f3a11c400f81350042380c124402183ea1b1c21584bb080e1b043ce855712120b1c6b6830711da1d540a486fb10be219c4348a5f1036216c3e88243054e0abc3c685130b421c240c3800b117e008422880ad09e901d60138003006a0a3c41c82c718661e343c580b504e6076c049406992c610ac4758457099a01a448386fb0f72219c4a78a3f189623340f8800b098e0bb2034c4cd150a053a02cc91b123e016448e87b300cb000c48a4059a0062482029c63f18bd012e40e83d280831dd43628dca803b0d7c32984dd078e0f0c209801c80732d8c16b854b16c629dc0ae803904c21d1c6d683590c0d00e65b1815d0a9629dc243860711de064a01bc79d0f3e0be45d2403181ee2422016c025123900ae7408a6106ca1232012c6c51235006e0018f6a800b2484001c597005a001406487610eca194c0018fdb004a00042a1808b003500960128135000a000c01680c9123a3f6c3b08653148224440188037008224646b686270f261b0c2e6804b007200aa025cd1b04a609648254041800600b457f876480733acc6978ec6806f000c016876504fa242c016800501920b2c05b4031923600960028003005a1d9413e87610ca6032403d80770172174c1638f570049006e2bb84a9012e3a2a001c031005a1d9401e8ca50096128401c82f91c0607f40018119062e0a7400d82a0800700c402584a10072380c0fe81f705f200b40028a410aee2a1406487610ca624745688657123e329409a803d063e0a9c15e82bf00b2246c33e8053006e1cc41128785054a228400180c5107621bc0208cef122222cc1b08b33121d014e01680310096128401c8e0303ee3fcc23a82f9063e0afc15e800515a2) (ReplayFast.packedGroup 6 0xa0201bc009000624843d5802708d61d3c02b80590bb2192c64f82e314ea1d8459788f109a61b646418067006e0db42d485af1dba1b4404a40598012000c49087ab00b209ec485405980ae002400189210f56009c3c0801b033a196c49d8945128e1da46df84d30ef9015e004800312421e9c013878104ea204c1c8876512be26947d884d31b7e405a02ac745095a12ac2ba83348083244c22580808047112c05240078c862a1c26980411626187430f808d1a7e0154003833102ea008c2888e150b5216bc286405589a62b0c1c68edd087605dc18a83190be616f2020c5d90db21a1464183c5195a391c50b403b8ba218fc536807c806f000c5368bac804f002400189211b0e3d4200dc781003600267888009004e196451d8b42804f00242358027006e03243268e16806f01548068009102600f401b8027201a0024409803d122a11ac55786db0f3e040421a841b00761a6c3f18699008201a46148097165101063a385e10bbe058402b8d6101da0f6a01dcaaf082a106c36d879f102619bc33983b10bc2074473a8097017d009e80680270a6602d2013c009201a204c02a803d004e00de4f08036804f03cc004c8ed1e22009c80680b517e20024625814500e624542358c9b007a244c0de8909164622ca013cf1100120154806803d1226112c48a85250e9e009c5cd8b430a662cac01bcc35015d009e01e89130ee2170c4f08533155e1b6c2ab8ba5006e026c3cf81fb1f9219e433b878507923422004c9150f66244404e8009123a009c02a80bd122a149401d89191032245a01dc90d0a4e242a013c91500121ecc48e864d17322ca2004c8ed116611ac78c80551a3602f4806803d12261dc422589150a4a1d3c0288c1b106e28cc421881b123213cc27a87b7079202a44858041028a2c8c4848e0305e6353436080270846039c4888a0f01763314468837718f6002448b862d1bf1002668d803d08d61b7401e89130896283c7e2836d00760434004835301f9010648a87b712162fc448b900d007a244c4598915183614943b887b7121609ec22580551232346c3a785c50082043c48e8b93043602b470182f3179a108a02ac9151652017c02a846b00b23c64806803d12263c3c48e8b130352099448488b3164623b202fc05900aa11ac05a8a3b150a19242754059a01a36dc8068ba916bd015609f8c97201a3c4432187611626135c13e80dc80a723cc02888b8805b004c2e880f7005900ee01e803a808317143448837107a20ec3f089ff11422c6411f8784805b017c0718f9300a5005e00b80410161005e48f802d00aa055c48984850cf2129c1658059006a01c4007891d123623b448b88b3121a243c31a85c7002d015648f802d121601545688916811f246c459890d1bca246203ecbf10c7e092c0b9405580d6244c67a800f0bca015475e8a851476355413982530966189c170807d044a023c560890f121a313409e8045016d01f60018bad0c4e12cc129800f000a2484484877900e2246c48e85c70cf61f243ee80d5115621ec48780d102610156038805500f903562f28779189a347a03ec909121e01c4459800300d6244c22582530bca003c67a800512421de403e895f11e625742dc82270b8e035446b873316a50356225877904f629d43b2895b09661d642da87dd115621ec068407d800601ac489844b04a617940078cf5000a24843bc8349098a036c13d8a750ec61d944f0862709a62eac03e805101a9036e0358913089601c4040407d898a112c12985e5120208e4629811b110e0a5442f822f009e01f2068c7790cc619941e683cf079606940d381a301a21f8441b80db0f7a147c23b40db8ef20bac4e285691c9d03463bc822f050e1efc3cc8569138901f643a87e10cc6199411683cf0796068c4ed40178896005a038c4e70eca09f403840418006037a016c91f09c61d9413287610cba194c0018d85005a040c0078071150a33d4002891900820b9412889091ada247448d8c4d11da245c4688b47050a21fa020c00f123a01c467a891b09c61d8432e807111a2138c3b08653122e003c6c284e3005a000c08187610ca61d941328f17150a33d448c800513c2189c4898397124219ec47686fb0292217c4348a45146621d440d87d10f3217bc0c0804101a215942b487c709e213bc1e7881f00f901c600180da80571334038802b0ec1041e26e8d488123166404840ef83f204da06ec0030dc22db401380ee816f0d2452a85ea815b1e845bd879c803f000c1eb801f01ba02b204bc273000627446a68097016e380a081c921026a39e42538c3c81bb003c13982d1013e331c06e82d881f7370c07d8b7e81ff18fc51d8a410ba22fc46d886df01fe07bc0ba8e0f00f211f430d40ff8ba218fc1978621174a2bba07ec47b13d1009e013802308e101a65ab8c1080970c941f5804b00d103ee27f84f881e7384c05a40f186be0f0c1e384131bc634ec5f9402b87fe33fc01540ef8f3a0c9c20a8ee881db08c450f82c5068500ce65883d2803f316400f4025804a133422b803318fa3fb427c84ed15f1009607c800f15e60074012801081d70b1c0018103001e1cea072c5890995038e02f816e803f007c40081db16c5034e7bf891e8167009c3a58e0f0165032e238802917be1e82063cbf112150096012801c818b245c3aa88ec81831034204839c80d3))) (q (q (ReplayFast.packedGroup 6 0x448f800f123a001c00980170d76244c225801b11a2003426a8029123600c44858a8511da40fc52986fa8063243c000891f001e247400b8f4c8053243c000891f001e247400b89150f72243c000891f001e247400b8915121614cc1d2401f922e243c000891f001e24740038013002e2454489844b0036003432f80810f7228ec4854007801200a400f800f0c86247c63e8006803f00a400f8031122a24743d68db7124100c653684d31b0a190c08a40298052005c000890f034200b601b891c80532454018891d001e190c48f80010f5200b4487892101861b8401440318012245400f801b0e0a00dc3d6891f12420bdc3d080f5006209cc04f4031922a1eb4490801f006e247c0048ed50dd6246c17b87a101ea1b04070890900d6073c4898705017a2444073801b11a2003445988ed03ea35b401889170c7e174407f819f121e1aec2d68b11027a0a9c30186b3011100c63bf86370b8e19ec3aa86fb10be21a453f8875103603a452f8881143a372c28c859b055a1c2c0f38060803f006c468800d006224740048037123e005c019806b122a02f40e789130f5a248406580e10dea2a3420d8909083e0364632891b000a313448b801f0b8e23b40fa80c502921bec42f886901d2297c2898cb516f100de3d387b300ca2482019c0090062247400b8db7032900c600786431432247c000890f034200a4061802d8bb2245405a87a901162482014c00f123e000448786430036093c54385d1033e319413c84cd00f211f40598f84803700a400d8a75016900a600d864b002e0004125890e8037006c0148915002e000c26c85a71f5100a6014891f00122cac1e840298b2e006c00780f90052073c01e806b1f0100a600d80f90b2e02f4004801b01f22444007891d001a09ec62a8107011d006e004890f001a22cc0008017122a130c00986bb123e003c489844b123209ec5f887650ec6245c32e801b121a13ac42e85331899006e32d8410801b003462c8009921602d40048016801b094c4878001123e005c0078915123a003400d89170eca1d8c25984e909ae189c48680bd12222a0c1a48cdf123204fc46887ad016a248403580a301c2244c35d8ef911da242441b883d029235443bf881b13fe17242e584f5028e33c405540279242243c0008023923e003c48e801702c9006e0068ce5121a243c000891f001e005c3b287631bd6033c05384d70c4e246448d8005017a24442e68e9c801b243c000801704fa02d2004c0031785001e4878001800e0034004800312421e9c013800100ae01fa000c02d0012008c259801b0002003400189210f4e009c3a780311226147401982731476189c014890d02be245a014c00d0002002400189210f4e26cc589802880671d3c47988fd1202233c31c815e806311ac009803311d900b6004800d004e006c01184e7005a245c11e80cc805b0024273800d004e165c235874105c200c4235873d0892340c4a98ae51f5622f2011c00d0012009c542802d122628ac011402d8012000c49087a7123a11ac54380128037002400189210f4e11ac269801b00262a1c48e401b8012009c006800312421e9c6aa807f1226112c6aa846b1456035a006c009000624843d3801b09a6003200dc009000624843d5890b000200240018921004e11ac5f8802d0026244c00d80c91c2612cc273891108b615947e288451092292450282b500a600ec01b812d11fd00de1ba80368077240402888c6806f223c37c402d804e002431f803700750006004800312421e9c013878108d6018c3a78661000200b4489844b0a3a010461180431fb628b40228f6d009e384c464895f1f62016c2138a5b00163cc42b28def08a6283c03b8845109220840248345067e213c50284f30256030461f404f804e00240218fdb008a3db4000800312421eac0208c2308d600b4489851d0e9e1e04597893b0efa251c082856506ea0cf403b40458086000400480031242134c6aa80c9165d010e0008009000624843d380430c9a2472021c001017211ac01385d30012000c49087ab0c02180c7c980c7199d010601380010012000c49087ab0c7e00dc01d890a806f0024001892100da01d2000c6610012000c49087a7006e0004014803380da2472014c91708d6004c489851d0012001c6aa845b00062eac51d80270c4e2a1425982731fb61e0403189210b2e00a445c895b11ae2b8c020885f10ce00cc3e78092808315942e2851d0e9e1e043fb834b006620dc1d18473008a01240278d47024a22647e2822520c100ce2b285c51466210c40d84530daa1b4c2b584f306ee00ca014c46b0026244c28e80091aaa116c54284b3004e1d3c1a48ef9106e210c0148003124225f416d8fc4805300246aa8003124236fc48840078012000c60640018012000c4908781000228ac0bd400188d600240018921004e1e9c01b891d000e004c489844b0002020447e40018012000c4908027006e1e043a787a7123a001c23580131226112c0bf8597008225647cc88c311c20144005826b07462c8c41b88411212210c3f78def0106010c572806f0002015425684ab0a06375c2ba84df1ae600a2020c46b00260102003cb130012000c49087a7123a01642ec8037004e002423587810db2190c34286ab0c3a03bc0038e71142d001e36c85d901ee001a02cc0370012000c4908b2f0d16) (ReplayFast.packedGroup 4 0x246400d88d1001a22cc486865f04262d9a008c02300123fdc0038919000a1e047b38d87121a000426c85970186245c3d38c2300362344316800d1d7a23b444b8913002224440e78046802300ac07d400580222484002891f00021ea401b8915010e2472008c001000e003400d801100060054486865309ba0d7c76180f1192a336c1fd8dc2802b001448f8003122a00f4489851701421794000846b000e246400d88d1001a22cc0058633098e004c326876318fa09944888d1b039e02f41ba8c03108a2124427882509e60dc4666804b0c66002c1ba84c718062124412839d06e221343f78a050b9a00540e2816b079e00842cf8084802700b448f40058002001c48c800d0036004446888b30f02003c00b891d122a004c4868005007a244c109891101f600e401240138f02005c007801d09ba0d7c01c8139091100163c080170215000601380071232006400d890f0002247c018890b014e246c2e6800f000a0444468800d1166005c48a84c300261aec489844b04a6017407088ed03ea40fc4848d6d00a220dc4208a4f021e1fbc1538d1b0f1601cc33c890d012203a200cc009000e246448b890f0002247c007891d002e24540068013122600a43d689211a36007c2e286bb089601ec07088ed207e24243e7877f003100a600f8917121e)) (q (ReplayFast.packedGroup 3 0x21240b580c314fe213c4128661162a13cc27a836f06e20f4c017882e8013003c48f80a1000a034c00889210006245401e80071232245c2e28001001a22cc0048a850f66247476180c30132243470289111a3602f40e784c71ada3a9a007c009002224840038919002e000401f8ba50b16005407284dd0eca09940078003000a245c00d88d1001a315454280e11c4631344768d6d0f3e21fc0fb82a7063e36443c6401780222484000801509ba1d94007891d007a001448b8007003623440068d1b039e005c62a8a8501c2246c09a804c802f0a0401a818b01d50056007891d002224840018915007a244c0028001000e) (q (ReplayFast.packedGroup 1 0x400289170b8a18b40088921007a000c4898915001e247c06980a10a2e002425984cd09ba244468d80bd039e24341ba8c030266002c0098b37108a) (ReplayFast.packedGroup 0 0xd1166006c46880071232)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1672699 : (runProg 6 (evenMask 217) (s1672699,get4 s1672699 0) p1672699).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  intro h27 h60 h64 h91 h122 h123 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u124 := (R (R (R Z4074 u27 27) u60 60) u91 91)
  have good : Claims4 f s1672699 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3515,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u71 Z1155 71),(R u70 Z1950 70),(R Z2588 u122 122)⟩,⟨⟨Z550,Z3827,Z550,Z550⟩,(R Z1422 u91 91),Z2154,Z2759⟩,⟨⟨(R u71 Z732 71),Z4058,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1583 u91 91),Z2313,Z2857⟩,⟨⟨Z973,Z4128,Z973,Z973⟩,Z1778,Z2420,Z3158⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3652,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R Z1214 u72 72),(R u71 Z2003 71),(R Z2644 u123 123)⟩,⟨⟨Z575,Z3876,Z575,Z575⟩,(R Z1478 u125 125),Z2201,Z2786⟩,⟨⟨(R Z789 u72 72),(R (R Z4076 u27 27) u91 91),(R Z789 u72 72),(R Z789 u72 72)⟩,(R Z1638 u128 128),Z2339,(R Z2907 u128 128)⟩,⟨⟨Z1004,Z4147,Z1004,Z1004⟩,Z1826,Z2457,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3715,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1290,(R Z2059 u72 72),Z2676⟩,⟨⟨Z625,Z4024,Z625,Z625⟩,Z1511,Z2234,Z2806⟩,⟨⟨Z849,Z4093,Z849,Z849⟩,Z1696,Z2367,(R u57 Z2928 57)⟩,⟨(R Z1053 u69 69),Z1848,(R Z2487 u128 128),Z3320⟩⟩,⟨⟨⟨Z463,Z3776,Z463,Z463⟩,(R Z1320 u122 122),(R u121 Z2104 121),Z2700⟩,⟨⟨(R u70 Z677 70),Z4041,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1531,(R u124 Z2265 124),Z2837⟩,⟨⟨(R Z894 u66 66),Z4111,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1736,Z2389,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨(R u70 Z1103 70),(R Z1900 u69 69),(R u121 Z2532 121),Z3380⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3563,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R Z1187 u8 8),(R u7 Z1962 7),(R Z2593 u122 122)⟩,⟨⟨Z556,Z3835,Z556,Z556⟩,Z1450,(R Z2164 u122 122),Z2764⟩,⟨⟨Z751,(R (R Z4063 u27 27) u91 91),Z751,Z751⟩,Z1614,(R Z2323 u125 125),(R u64 Z2868 64)⟩,⟨⟨Z979,Z4133,Z979,Z979⟩,Z1786,Z2425,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3660,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u57 Z1225 57),Z2016,Z2648⟩,⟨⟨Z580,Z3881,Z580,Z580⟩,Z1482,(R Z2217 u123 123),Z2791⟩,⟨⟨(R u1 Z804 1),Z4080,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u65 Z1670 65),Z2346,(R Z2911 u128 128)⟩,⟨⟨(R Z1025 u5 5),Z4152,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1830,Z2466,(R u64 Z3267 64)⟩⟩,⟨⟨⟨Z425,Z3721,Z425,Z425⟩,Z1294,(R u57 Z2067 57),(R u124 Z2681 124)⟩,⟨⟨(R u6 Z635 6),Z4028,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1516,Z2250,Z2811⟩,⟨⟨Z860,Z4097,Z860,Z860⟩,Z1707,Z2372,(R u121 Z2944 121)⟩,⟨Z1057,Z1852,(R u57 Z2496 57),Z3331⟩⟩,⟨⟨⟨(R Z471 u66 66),Z3783,(R Z471 u66 66),(R Z471 u66 66)⟩,Z1387,Z2112,Z2736⟩,⟨⟨(R u7 Z691 7),Z4046,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1538,(R u124 Z2269 124),Z2841⟩,⟨⟨Z898,Z4115,Z898,Z898⟩,(R Z1744 u66 66),Z2398,(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩,⟨(R u7 Z1116 7),(R u6 Z1909 6),Z2563,Z3408⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3569,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1196,(R u71 Z1988 71),Z2618⟩,⟨⟨Z565,Z3841,Z565,Z565⟩,Z1460,(R Z2169 u122 122),Z2770⟩,⟨⟨Z771,(R (R Z4067 u27 27) u91 91),Z771,Z771⟩,Z1619,(R Z2328 u125 125),Z2889⟩,⟨⟨Z992,Z4138,Z992,Z992⟩,(R Z1796 u67 67),Z2431,(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨⟨Z391,Z3690,Z391,Z391⟩,(R u121 Z1249 121),Z2039,Z2654⟩,⟨⟨(R Z601 u5 5),Z4016,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1488,(R Z2222 u123 123),Z2796⟩,⟨⟨(R u65 Z824 65),Z4084,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u65 Z1679 65),Z2358,(R u57 Z2918 57)⟩,⟨⟨Z1035,Z4157,Z1035,Z1035⟩,Z1837,Z2474,(R u64 Z3274 64)⟩⟩,⟨⟨⟨Z437,Z3735,Z437,Z437⟩,Z1298,(R u57 Z2076 57),Z2686⟩,⟨⟨(R u70 Z661 70),(R (R Z4033 u27 27) u91 91),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1520,Z2254,Z2819⟩,⟨⟨Z876,Z4102,Z876,Z876⟩,Z1721,Z2378,(R u57 Z2953 57)⟩,⟨(R u70 Z1086 70),(R Z1874 u5 5),(R u121 Z2516 121),Z3339⟩⟩,⟨⟨⟨Z478,Z3789,Z478,Z478⟩,Z1413,Z2132,(R Z2748 u125 125)⟩,⟨⟨(R u71 Z717 71),Z4050,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1563,Z2287,Z2846⟩,⟨⟨Z928,Z4119,Z928,Z928⟩,Z1751,Z2411,(R u57 Z3111 57)⟩,⟨(R u71 Z1139 71),(R u70 Z1935 70),Z2568,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3613,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1204,(R u71 Z1997 71),Z2627⟩,⟨⟨Z569,Z3868,Z569,Z569⟩,Z1468,Z2194,Z2782⟩,⟨⟨Z781,(R (R Z4071 u27 27) u91 91),Z781,Z781⟩,Z1630,Z2333,Z2898⟩,⟨⟨Z1000,Z4142,Z1000,Z1000⟩,Z1820,(R u64 Z2445 64),Z3237⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3708,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u121 Z1261 121),Z2048,Z2663⟩,⟨⟨Z616,Z4020,Z616,Z616⟩,Z1500,Z2227,Z2802⟩,⟨⟨(R u65 Z832 65),Z4089,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u65 Z1685 65),Z2362,(R u57 Z2923 57)⟩,⟨⟨Z1043,Z4163,Z1043,Z1043⟩,Z1843,Z2483,(R u64 Z3284 64)⟩⟩,⟨⟨⟨Z454,Z3759,Z454,Z454⟩,Z1307,(R u121 Z2096 121),(R u124 Z2690 124)⟩,⟨⟨(R u70 Z670 70),Z4037,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1526,(R u124 Z2261 124),Z2833⟩,⟨⟨Z884,Z4106,Z884,Z884⟩,Z1727,Z2383,(R u57 Z3010 57)⟩,⟨(R u70 Z1097 70),Z1886,(R u121 Z2525 121),Z3372⟩⟩,⟨⟨⟨(R (R Z525 u67 67) u91 91),Z3805,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,Z1418,Z2141,Z2753⟩,⟨⟨(R u71 Z726 71),Z4054,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1575,Z2304,Z2853⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z4124,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1763,Z2415,(R u57 Z3118 57)⟩,⟨(R u71 Z1148 71),(R u70 Z1944 70),Z2574,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3519,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1156 71),(R u70 Z1951 70),(R Z2589 u122 122)⟩,⟨⟨Z551,Z3828,Z551,Z551⟩,Z1428,Z2156,Z2760⟩,⟨⟨Z735,Z4059,Z735,Z735⟩,(R Z1585 u91 91),Z2315,Z2858⟩,⟨⟨Z975,Z4130,Z975,Z975⟩,Z1780,Z2421,(R u64 Z3172 64)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3653,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1215 u72 72),(R u71 Z2004 71),(R Z2645 u123 123)⟩,⟨⟨Z577,Z3877,Z577,Z577⟩,(R Z1479 u125 125),Z2203,Z2787⟩,⟨⟨(R Z791 u72 72),Z4077,(R Z791 u72 72),(R Z791 u72 72)⟩,(R Z1639 u128 128),Z2340,Z2908⟩,⟨⟨Z1013,Z4148,Z1013,Z1013⟩,Z1827,Z2462,(R (R Z3262 u123 123) u128 128)⟩⟩,⟨⟨⟨Z417,Z3716,Z417,Z417⟩,Z1291,(R Z2060 u72 72),(R u124 Z2678 124)⟩,⟨⟨(R Z627 u69 69),Z4025,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1512,Z2236,Z2807⟩,⟨⟨Z854,Z4094,Z854,Z854⟩,Z1701,Z2368,(R u57 Z2929 57)⟩,⟨(R Z1054 u69 69),Z1849,Z2488,Z3321⟩⟩,⟨⟨⟨Z466,Z3778,Z466,Z466⟩,(R Z1321 u122 122),(R u121 Z2106 121),Z2721⟩,⟨⟨(R u70 Z679 70),Z4042,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1533,(R u124 Z2266 124),Z2838⟩,⟨⟨(R Z895 u66 66),Z4112,(R Z895 u66 66),(R Z895 u66 66)⟩,(R Z1741 u66 66),Z2393,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨Z1105,(R Z1901 u69 69),Z2537,Z3382⟩⟩⟩,⟨⟨⟨⟨Z161,Z3564,Z161,Z161⟩,Z1191,(R u7 Z1968 7),Z2594⟩,⟨⟨Z559,Z3837,Z559,Z559⟩,Z1451,(R Z2166 u122 122),Z2765⟩,⟨⟨Z758,(R (R Z4064 u27 27) u91 91),Z758,Z758⟩,Z1615,(R Z2325 u125 125),Z2882⟩,⟨⟨Z982,Z4134,Z982,Z982⟩,Z1789,Z2427,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3661,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1226 57),Z2028,Z2650⟩,⟨⟨Z590,Z3882,Z590,Z590⟩,Z1485,(R Z2219 u123 123),Z2792⟩,⟨⟨(R u1 Z806 1),Z4081,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u65 Z1673 65),Z2353,(R u57 Z2914 57)⟩,⟨⟨Z1031,Z4153,Z1031,Z1031⟩,Z1831,Z2468,(R u64 Z3268 64)⟩⟩,⟨⟨⟨Z431,Z3722,Z431,Z431⟩,Z1295,(R u57 Z2070 57),(R u124 Z2682 124)⟩,⟨⟨(R u6 Z650 6),Z4030,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1517,Z2251,Z2813⟩,⟨⟨Z863,Z4098,Z863,Z863⟩,Z1710,Z2374,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨(R u6 Z1060 6),Z1860,(R u57 Z2497 57),Z3333⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3784,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1389,Z2117,Z2738⟩,⟨⟨(R u7 Z697 7),Z4047,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1549,Z2271,Z2843⟩,⟨⟨Z902,Z4116,Z902,Z902⟩,(R Z1745 u66 66),Z2401,(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩,⟨(R u7 Z1120 7),(R u6 Z1912 6),Z2564,Z3433⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3570,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1198,(R u71 Z1991 71),Z2619⟩,⟨⟨Z566,Z3854,Z566,Z566⟩,Z1462,Z2170,Z2771⟩,⟨⟨Z772,(R (R Z4068 u27 27) u91 91),Z772,Z772⟩,Z1621,Z2329,Z2891⟩,⟨⟨Z994,Z4139,Z994,Z994⟩,(R Z1797 u67 67),Z2433,Z3211⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3691,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 Z1251 121),Z2042,Z2657⟩,⟨⟨(R Z602 u5 5),(R (R Z4017 u27 27) u91 91),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1490,Z2223,Z2797⟩,⟨⟨(R u65 Z826 65),Z4085,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u65 Z1681 65),Z2359,(R u57 Z2920 57)⟩,⟨⟨Z1037,Z4158,Z1037,Z1037⟩,Z1839,Z2476,(R u64 Z3278 64)⟩⟩,⟨⟨⟨Z440,Z3737,Z440,Z440⟩,Z1300,(R u57 Z2078 57),(R u124 Z2687 124)⟩,⟨⟨(R u70 Z664 70),Z4034,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1522,(R u124 Z2255 124),Z2823⟩,⟨⟨Z878,Z4103,Z878,Z878⟩,Z1722,Z2380,(R u57 Z2954 57)⟩,⟨(R u70 Z1089 70),(R Z1875 u5 5),(R u121 Z2519 121),Z3341⟩⟩,⟨⟨⟨Z481,Z3791,Z481,Z481⟩,(R u124 Z1414 124),Z2138,(R Z2750 u125 125)⟩,⟨⟨(R u71 Z720 71),Z4051,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1564,Z2297,Z2847⟩,⟨⟨Z937,Z4121,Z937,Z937⟩,Z1752,Z2412,(R u57 Z3112 57)⟩,⟨(R u71 Z1142 71),(R u70 Z1938 70),Z2570,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3620,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1207,(R u71 Z1999 71),Z2630⟩,⟨⟨Z570,Z3873,Z570,Z570⟩,Z1471,Z2195,Z2783⟩,⟨⟨Z784,(R (R Z4072 u27 27) u91 91),Z784,Z784⟩,(R Z1635 u128 128),Z2334,Z2901⟩,⟨⟨Z1001,Z4143,Z1001,Z1001⟩,Z1823,(R u64 Z2449 64),Z3257⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3710,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1263 u91 91),Z2049,Z2666⟩,⟨⟨Z618,Z4021,Z618,Z618⟩,Z1508,Z2228,Z2803⟩,⟨⟨Z840,Z4090,Z840,Z840⟩,Z1687,Z2363,(R u57 Z2925 57)⟩,⟨⟨Z1045,Z4164,Z1045,Z1045⟩,Z1844,(R Z2484 u128 128),Z3317⟩⟩,⟨⟨⟨Z457,Z3762,Z457,Z457⟩,(R Z1317 u122 122),(R u121 Z2098 121),(R u124 Z2691 124)⟩,⟨⟨(R u70 Z673 70),Z4038,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1528,Z2262,Z2834⟩,⟨⟨Z886,Z4107,Z886,Z886⟩,Z1730,Z2385,(R u57 Z3011 57)⟩,⟨(R u70 Z1099 70),Z1889,(R u121 Z2528 121),Z3373⟩⟩,⟨⟨⟨(R (R Z526 u67 67) u91 91),Z3806,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,(R u124 Z1419 124),Z2143,Z2754⟩,⟨⟨(R u71 Z727 71),Z4055,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1576,Z2306,Z2854⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z4125,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,(R Z1768 u3 3),Z2416,(R u57 Z3122 57)⟩,⟨(R u71 Z1150 71),(R u70 Z1946 70),Z2579,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3546,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1158,Z1952,(R Z2591 u122 122)⟩,⟨⟨Z552,Z3830,Z552,Z552⟩,Z1430,Z2158,Z2761⟩,⟨⟨Z739,Z4061,Z739,Z739⟩,(R Z1586 u91 91),Z2317,Z2859⟩,⟨⟨Z976,Z4131,Z976,Z976⟩,Z1783,Z2422,Z3183⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3656,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1216,Z2005,(R Z2646 u123 123)⟩,⟨⟨Z578,Z3878,Z578,Z578⟩,(R Z1480 u125 125),Z2207,Z2788⟩,⟨⟨Z792,Z4078,Z792,Z792⟩,(R u1 Z1647 1),Z2341,(R Z2909 u128 128)⟩,⟨⟨Z1019,Z4149,Z1019,Z1019⟩,Z1828,Z2463,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨Z421,Z3718,Z421,Z421⟩,Z1292,(R Z2061 u72 72),Z2679⟩,⟨⟨(R Z628 u69 69),Z4026,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1513,Z2238,Z2808⟩,⟨⟨Z856,Z4095,Z856,Z856⟩,Z1704,Z2369,(R u121 Z2942 121)⟩,⟨(R Z1055 u69 69),Z1850,(R u57 Z2490 57),Z3323⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3780,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1375,(R u121 Z2107 121),Z2722⟩,⟨⟨Z682,Z4043,Z682,Z682⟩,Z1534,Z2267,Z2839⟩,⟨⟨(R Z896 u66 66),Z4113,(R Z896 u66 66),(R Z896 u66 66)⟩,(R Z1742 u66 66),Z2394,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨Z1110,(R Z1902 u69 69),Z2541,Z3384⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3566,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1193,(R u7 Z1971 7),Z2615⟩,⟨⟨Z561,Z3839,Z561,Z561⟩,Z1455,(R Z2167 u122 122),Z2766⟩,⟨⟨(R Z760 u8 8),(R (R Z4065 u27 27) u91 91),(R Z760 u8 8),(R Z760 u8 8)⟩,Z1616,(R Z2326 u125 125),Z2886⟩,⟨⟨Z985,Z4135,Z985,Z985⟩,(R Z1794 u67 67),Z2429,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3663,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u57 Z1234 57),(R Z2034 u8 8),Z2651⟩,⟨⟨Z596,Z3883,Z596,Z596⟩,Z1486,(R Z2220 u123 123),Z2793⟩,⟨⟨(R u1 Z809 1),Z4082,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u65 Z1675 65),Z2356,(R u57 Z2916 57)⟩,⟨⟨Z1032,Z4154,Z1032,Z1032⟩,Z1833,Z2470,(R u64 Z3272 64)⟩⟩,⟨⟨⟨Z433,Z3724,Z433,Z433⟩,Z1296,(R u57 Z2072 57),(R u124 Z2684 124)⟩,⟨⟨(R u6 Z651 6),Z4031,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1518,(R u124 Z2252 124),Z2817⟩,⟨⟨Z873,Z4100,Z873,Z873⟩,(R Z1718 u2 2),Z2376,(R u57 Z2951 57)⟩,⟨(R u6 Z1065 6),Z1866,(R u57 Z2499 57),Z3335⟩⟩,⟨⟨⟨(R Z473 u66 66),Z3786,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1392,Z2118,Z2745⟩,⟨⟨Z709,(R (R Z4048 u27 27) u91 91),Z709,Z709⟩,Z1550,Z2276,Z2844⟩,⟨⟨Z905,Z4117,Z905,Z905⟩,Z1746,Z2409,(R u57 Z3106 57)⟩,⟨(R u7 Z1122 7),(R u6 Z1918 6),Z2565,Z3437⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3593,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1200,(R u71 Z1993 71),Z2623⟩,⟨⟨Z567,Z3861,Z567,Z567⟩,Z1465,Z2191,Z2780⟩,⟨⟨Z775,(R (R Z4069 u27 27) u91 91),Z775,Z775⟩,Z1624,Z2330,Z2892⟩,⟨⟨Z998,Z4140,Z998,Z998⟩,(R Z1798 u67 67),Z2434,(R u64 Z3219 64)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3696,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 Z1252 121),Z2043,Z2659⟩,⟨⟨Z610,Z4018,Z610,Z610⟩,Z1492,Z2224,Z2800⟩,⟨⟨(R u65 Z828 65),Z4086,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u65 Z1682 65),Z2360,(R u57 Z2921 57)⟩,⟨⟨Z1039,Z4160,Z1039,Z1039⟩,Z1841,Z2479,(R u64 Z3279 64)⟩⟩,⟨⟨⟨Z451,Z3749,Z451,Z451⟩,Z1301,(R u57 Z2080 57),(R u124 Z2688 124)⟩,⟨⟨(R u70 Z667 70),Z4035,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1523,(R u124 Z2257 124),Z2824⟩,⟨⟨Z880,Z4104,Z880,Z880⟩,Z1724,Z2381,(R u57 Z2955 57)⟩,⟨(R u70 Z1091 70),Z1880,(R u121 Z2522 121),Z3352⟩⟩,⟨⟨⟨(R (R Z521 u67 67) u91 91),Z3801,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,(R u124 Z1416 124),Z2139,(R Z2751 u125 125)⟩,⟨⟨(R u71 Z721 71),Z4052,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1569,Z2299,Z2849⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z4122,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,Z1754,Z2413,(R u57 Z3116 57)⟩,⟨(R u71 Z1144 71),(R u70 Z1940 70),Z2571,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3632,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1210 u72 72),(R u71 Z2000 71),(R Z2641 u123 123)⟩,⟨⟨Z571,Z3874,Z571,Z571⟩,(R Z1476 u125 125),Z2197,Z2784⟩,⟨⟨(R Z786 u72 72),(R (R Z4073 u27 27) u91 91),(R Z786 u72 72),(R Z786 u72 72)⟩,(R Z1636 u128 128),Z2335,Z2904⟩,⟨⟨Z1002,Z4145,Z1002,Z1002⟩,Z1824,Z2450,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3712,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1269,Z2051,Z2674⟩,⟨⟨Z619,Z4022,Z619,Z619⟩,Z1509,Z2230,Z2804⟩,⟨⟨Z845,Z4091,Z845,Z845⟩,Z1693,Z2365,(R u57 Z2926 57)⟩,⟨⟨Z1048,Z4167,Z1048,Z1048⟩,Z1846,(R Z2485 u128 128),Z3318⟩⟩,⟨⟨⟨Z459,Z3763,Z459,Z459⟩,(R Z1318 u122 122),(R u121 Z2100 121),(R u124 Z2693 124)⟩,⟨⟨(R u70 Z674 70),Z4039,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1529,(R u124 Z2263 124),Z2835⟩,⟨⟨Z889,Z4108,Z889,Z889⟩,Z1731,Z2387,(R u57 Z3013 57)⟩,⟨(R u70 Z1100 70),Z1892,(R u121 Z2529 121),Z3375⟩⟩,⟨⟨⟨Z527,Z3818,Z527,Z527⟩,(R u124 Z1420 124),Z2145,Z2755⟩,⟨⟨(R u71 Z729 71),Z4056,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1581 u91 91),Z2307,Z2855⟩,⟨⟨Z951,Z4126,Z951,Z951⟩,Z1775,Z2418,(R u57 Z3123 57)⟩,⟨(R u71 Z1152 71),(R u70 Z1947 70),Z2580,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),Z3550,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1181,Z1958,(R Z2592 u122 122)⟩,⟨⟨Z553,Z3833,Z553,Z553⟩,Z1439,Z2161,Z2762⟩,⟨⟨Z745,Z4062,Z745,Z745⟩,Z1587,Z2320,Z2862⟩,⟨⟨Z977,Z4132,Z977,Z977⟩,Z1784,Z2424,Z3204⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3658,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1223 57),Z2011,Z2647⟩,⟨⟨Z579,Z3880,Z579,Z579⟩,Z1481,Z2214,Z2790⟩,⟨⟨(R u1 Z795 1),Z4079,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u1 Z1655 1),Z2342,(R Z2910 u128 128)⟩,⟨⟨Z1022,Z4151,Z1022,Z1022⟩,Z1829,Z2465,(R u64 Z3266 64)⟩⟩,⟨⟨⟨Z424,Z3719,Z424,Z424⟩,Z1293,Z2064,Z2680⟩,⟨⟨Z633,Z4027,Z633,Z633⟩,Z1514,Z2241,Z2810⟩,⟨⟨Z858,Z4096,Z858,Z858⟩,Z1705,Z2371,(R u121 Z2943 121)⟩,⟨(R Z1056 u69 69),Z1851,(R u57 Z2493 57),Z3328⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3782,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1386,(R u121 Z2109 121),Z2729⟩,⟨⟨Z686,Z4044,Z686,Z686⟩,Z1537,(R u124 Z2268 124),Z2840⟩,⟨⟨(R Z897 u66 66),Z4114,(R Z897 u66 66),(R Z897 u66 66)⟩,(R Z1743 u66 66),Z2395,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨(R u7 Z1113 7),Z1905,Z2562,Z3390⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3568,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,Z1194,(R u7 Z1976 7),Z2616⟩,⟨⟨Z563,Z3840,Z563,Z563⟩,Z1457,(R Z2168 u122 122),Z2768⟩,⟨⟨Z769,(R (R Z4066 u27 27) u91 91),Z769,Z769⟩,Z1618,(R Z2327 u125 125),Z2888⟩,⟨⟨Z988,Z4136,Z988,Z988⟩,(R Z1795 u67 67),Z2430,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3665,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u57 Z1235 57),(R Z2035 u8 8),Z2653⟩,⟨⟨Z599,Z4015,Z599,Z599⟩,Z1487,(R Z2221 u123 123),Z2794⟩,⟨⟨(R u65 Z821 65),Z4083,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u65 Z1676 65),Z2357,(R u57 Z2917 57)⟩,⟨⟨Z1034,Z4156,Z1034,Z1034⟩,Z1836,Z2472,(R u64 Z3273 64)⟩⟩,⟨⟨⟨Z434,Z3733,Z434,Z434⟩,Z1297,(R u57 Z2074 57),Z2685⟩,⟨⟨(R u6 Z653 6),Z4032,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1519,Z2253,Z2818⟩,⟨⟨Z875,Z4101,Z875,Z875⟩,Z1720,Z2377,(R u57 Z2952 57)⟩,⟨(R u6 Z1076 6),Z1869,(R u57 Z2503 57),Z3337⟩⟩,⟨⟨⟨Z474,Z3787,Z474,Z474⟩,Z1412,Z2121,(R Z2747 u125 125)⟩,⟨⟨(R u71 Z714 71),Z4049,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1562,Z2278,Z2845⟩,⟨⟨Z925,Z4118,Z925,Z925⟩,Z1748,Z2410,(R u57 Z3110 57)⟩,⟨(R u7 Z1129 7),(R u6 Z1920 6),Z2567,Z3439⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3596,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1202,(R u71 Z1994 71),Z2626⟩,⟨⟨Z568,Z3866,Z568,Z568⟩,Z1466,Z2193,Z2781⟩,⟨⟨Z777,(R (R Z4070 u27 27) u91 91),Z777,Z777⟩,Z1625,Z2332,Z2897⟩,⟨⟨Z999,Z4141,Z999,Z999⟩,Z1799,Z2435,(R u64 Z3221 64)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3707,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u121 Z1260 121),Z2045,Z2660⟩,⟨⟨Z613,Z4019,Z613,Z613⟩,Z1494,Z2225,Z2801⟩,⟨⟨(R u65 Z830 65),Z4088,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u65 Z1684 65),Z2361,(R u57 Z2922 57)⟩,⟨⟨Z1041,Z4161,Z1041,Z1041⟩,Z1842,(R Z2482 u128 128),(R u64 Z3280 64)⟩⟩,⟨⟨⟨Z453,Z3756,Z453,Z453⟩,Z1306,(R u121 Z2093 121),Z2689⟩,⟨⟨(R u70 Z668 70),Z4036,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1525,(R u124 Z2259 124),Z2830⟩,⟨⟨Z882,Z4105,Z882,Z882⟩,Z1725,Z2382,(R u57 Z2956 57)⟩,⟨(R u70 Z1093 70),Z1883,(R u121 Z2523 121),Z3353⟩⟩,⟨⟨⟨(R (R Z524 u67 67) u91 91),Z3803,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,(R u124 Z1417 124),Z2140,(R Z2752 u125 125)⟩,⟨⟨(R u71 Z723 71),Z4053,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1570,Z2303,Z2850⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z4123,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,Z1760,Z2414,(R u57 Z3117 57)⟩,⟨(R u71 Z1146 71),(R u70 Z1941 70),Z2573,Z3469⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3651,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R Z1212 u72 72),(R u71 Z2002 71),(R Z2642 u123 123)⟩,⟨⟨Z574,Z3875,Z574,Z574⟩,(R Z1477 u125 125),Z2198,Z2785⟩,⟨⟨(R Z787 u72 72),(R (R Z4075 u27 27) u91 91),(R Z787 u72 72),(R Z787 u72 72)⟩,(R Z1637 u128 128),Z2336,(R Z2906 u128 128)⟩,⟨⟨Z1003,Z4146,Z1003,Z1003⟩,Z1825,(R u64 Z2455 64),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3713,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1274,Z2054,(R u124 Z2675 124)⟩,⟨⟨Z622,Z4023,Z622,Z622⟩,Z1510,Z2232,Z2805⟩,⟨⟨Z847,Z4092,Z847,Z847⟩,Z1695,Z2366,(R u57 Z2927 57)⟩,⟨(R Z1051 u69 69),Z1847,(R Z2486 u128 128),Z3319⟩⟩,⟨⟨⟨Z460,Z3775,Z460,Z460⟩,(R Z1319 u122 122),(R u121 Z2102 121),Z2696⟩,⟨⟨(R u70 Z676 70),Z4040,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1530,Z2264,Z2836⟩,⟨⟨(R Z892 u66 66),Z4109,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1733,Z2388,(R u124 Z3098 124)⟩,⟨(R u70 Z1102 70),Z1895,(R u121 Z2531 121),Z3378⟩⟩,⟨⟨⟨Z529,Z3823,Z529,Z529⟩,(R u124 Z1421 124),Z2150,Z2758⟩,⟨⟨(R u71 Z730 71),Z4057,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1582 u91 91),Z2309,Z2856⟩,⟨⟨Z954,Z4127,Z954,Z954⟩,Z1777,Z2419,(R u57 Z3124 57)⟩,⟨(R u71 Z1153 71),(R u70 Z1949 70),Z2583,Z3514⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1672699 ok1672699)
