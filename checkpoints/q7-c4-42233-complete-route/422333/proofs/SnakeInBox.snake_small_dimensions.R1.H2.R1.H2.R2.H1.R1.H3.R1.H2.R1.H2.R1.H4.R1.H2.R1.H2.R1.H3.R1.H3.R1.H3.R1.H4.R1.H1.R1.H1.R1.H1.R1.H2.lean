import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s1866955 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 3424567) (lf 548899) (lf 548899)) (node (lf 4094009381) (lf 131955623329876) (lf 4094009381) (lf 4094009381)) (lf 7449731147) (lf 62129454243881)) (node (node (lf 14161207443) (lf 3359083) (lf 14161207443) (lf 14161207443)) (lf 103366442524836) (lf 999917328870719638) (lf 139104127590573)) (node (node (lf 86871888846994) (lf 1105974) (lf 86871888846994) (lf 86871888846994)) (lf 69823216705567) (lf 123709890977949) (lf 16779067602)) (node (node (lf 55528088969251) (lf 123156577386536) (lf 55528088969251) (lf 55528088969251)) (lf 15503777987) (lf 12986944728738332016672) (lf 141304224751841))) (node (node (node (lf 1613957) (lf 3342661) (lf 1613957) (lf 1613957)) (node (lf 3154468903) (lf 128657491050586) (lf 3154468903) (lf 3154468903)) (lf 62128917192783) (lf 15638241449)) (node (node (lf 117108525703317) (lf 3375485) (lf 117108525703317) (lf 117108525703317)) (lf 136902151184565) (lf 136904298930389) (lf 69826438324327)) (node (node (lf 14832378013) (lf 16107044871) (lf 14832378013) (lf 14832378013)) (lf 106115691421857) (lf 9298167940976811278492) (lf 16846250203)) (node (node (lf 8412490009117514285188) (lf 126455917625396) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 15638077637) (lf 9445746396616225063072) (lf 3350935))) (node (node (node (lf 1417373) (lf 3473749) (lf 1417373) (lf 1417373)) (node (lf 62125695688745) (lf 139653278580836) (lf 62125695688745) (lf 62125695688745)) (lf 14698569923) (lf 9224444023324234498250)) (node (node (lf 118208171532435) (lf 12080685108) (lf 118208171532435) (lf 118208171532435)) (lf 68723570860085) (lf 122610379350171) (lf 140203773485263)) (node (node (lf 12819095703) (lf 14630469649) (lf 12819095703) (lf 12819095703)) (lf 5033746499) (lf 69825364451359) (lf 1139548160517701820)) (node (node (lf 1035923583082487942) (lf 2031670) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 120410416455883) (lf 1603340847750348836) (lf 3260687))) (node (node (node (lf 401425) (lf 3408225) (lf 401425) (lf 401425)) (lf 483381) (lf 972894631594852500) (lf 68727060930605)) (node (node (lf 7969714099905612644488) (lf 15435874309) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1135012671898681516) (lf 68725987057755) (lf 13577312605488510992432)) (node (node (lf 7084274890716363292816) (lf 119856968712216) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 11953940561512599404548) (lf 140202699612319) (lf 140203773386943)) (node (node (lf 58827026571307) (lf 117660629778496) (lf 58827026571307) (lf 58827026571307)) (lf 14027432139) (lf 1612345848116068390) (lf 3277089)))) (node (node (node (node (lf 1597575) (lf 3309885) (lf 1597575) (lf 1597575)) (node (lf 11879686309) (lf 119861129461846) (lf 11879686309) (lf 11879686309)) (lf 14027448523) (lf 15638257893)) (node (node (lf 46730922074131) (lf 3285391) (lf 46730922074131) (lf 46730922074131)) (lf 4228309031) (lf 53332287348761) (lf 9298240007368015970476)) (node (node (lf 2214830101) (lf 12886007872) (lf 2214830101) (lf 2214830101)) (lf 105565935485086) (lf 139103053766861) (lf 136904835801273)) (node (node (lf 55528894341157) (lf 131952670539816) (lf 55528894341157) (lf 55528894341157)) (lf 127008023044291) (lf 141302345490653) (lf 141303956250849))) (node (node (node (lf 581639) (lf 3342663) (lf 581639) (lf 581639)) (node (lf 11879702695) (lf 125359358771296) (lf 11879702695) (lf 11879702695)) (lf 15101206735) (lf 16712016041)) (node (node (lf 7822122132367603810436) (lf 3473789) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 106115288604825) (lf 136903762026649) (lf 69826438291503)) (node (node (lf 8117414157133615939732) (lf 16912449543) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 141300197744801) (lf 53332690034775) (lf 208915598770236)) (node (node (lf 56627600613411) (lf 138550545711156) (lf 56627600613411) (lf 56627600613411)) (lf 15638143185) (lf 15369789603) (lf 3547567))) (node (node (node (lf 647199) (lf 3408215) (lf 647199) (lf 647199)) (node (lf 62126769446957) (lf 138553901154406) (lf 62126769446957) (lf 62126769446957)) (lf 1531274456747122756) (lf 9224435015574619766954)) (node (node (lf 963857191810515078) (lf 1089594) (lf 963857191810515078) (lf 963857191810515078)) (lf 68723839311917) (lf 122610245066955) (lf 9372026984762366017742)) (node (node (lf 1318945) (lf 15435874321) (lf 1318945) (lf 1318945)) (lf 14161584323) (lf 123710025195727) (lf 210015244632126)) (node (node (lf 31338833174565) (lf 14227767354) (lf 31338833174565) (lf 31338833174565)) (lf 129207314800843) (lf 128108474179749) (lf 3227925))) (node (node (node (lf 1712273) (lf 3539297) (lf 1712273) (lf 1712273)) (lf 450579) (lf 48934106488855) (lf 132507057873069)) (node (node (lf 7969822190145161560200) (lf 16107217008) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1564735) (lf 51133398294557) (lf 141303419363565)) (node (node (lf 2617548835) (lf 128653061865496) (lf 2617548835) (lf 2617548835)) (lf 125908377182403) (lf 9371954918371161129118) (lf 1153061708313116862)) (node (node (lf 58827831861283) (lf 126456722931776) (lf 58827831861283) (lf 58827831861283)) (lf 14027432133) (lf 131407277777095) (lf 3375401)))) (node (node (node (node (lf 873787397950718084) (lf 3440961) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15906218149) (lf 128657222615126) (lf 15906218149) (lf 15906218149)) (lf 13893198023) (lf 16712016103)) (node (node (lf 46732801155093) (lf 3457393) (lf 46732801155093) (lf 46732801155093)) (lf 31339772813337) (lf 136903762043093) (lf 69826572574827)) (node (node (lf 6241624093) (lf 14630469639) (lf 6241624093) (lf 6241624093)) (lf 1581121) (lf 123709890928797) (lf 136904768684216)) (node (node (lf 125905424130211) (lf 12080037940) (lf 125905424130211) (lf 125905424130211)) (lf 14564253893) (lf 123709890961569) (lf 9482770506746634698944))) (node (node (node (lf 1630343) (lf 3342667) (lf 1630343) (lf 1630343)) (node (lf 12819226795) (lf 16644833376) (lf 12819226795) (lf 12819226795)) (lf 8855446076609906966672) (lf 1630363545496281130)) (node (node (lf 47830433718291) (lf 3383707) (lf 47830433718291) (lf 47830433718291)) (lf 864792845361676440) (lf 1794139) (lf 140203907735783)) (node (node (lf 86441664369572614550798358) (lf 12080783412) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 7121298999747529801888) (lf 53332690001999) (lf 1711436585126035516)) (node (node (lf 56628540137507) (lf 14227767350) (lf 56628540137507) (lf 56628540137507)) (lf 1044953874094915720) (lf 15772442819) (lf 3195149))) (node (node (node (lf 1433735) (lf 3539287) (lf 1433735) (lf 1433735)) (node (lf 106114751783081) (lf 138554169589866) (lf 106114751783081) (lf 106114751783081)) (lf 1531274456545656852) (lf 68727060930667)) (node (node (lf 18143619768329) (lf 14228168788) (lf 18143619768329) (lf 18143619768329)) (lf 106115557138605) (lf 8191345281055680184474) (lf 9372026984762097385646)) (node (node (lf 35736342732825) (lf 17046683665) (lf 35736342732825) (lf 35736342732825)) (lf 15235342531) (lf 140202833862871) (lf 1720444884026638398)) (node (node (lf 89464347826477860678582280) (lf 15301640250) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1679437) (lf 1044961022799544484) (lf 3424537))) (node (node (node (lf 172051) (lf 3457381) (lf 172051) (lf 172051)) (lf 3825639461) (lf 1540279456911376406) (lf 139104127639757)) (node (node (lf 50031738724379) (lf 16912523388) (lf 50031738724379) (lf 50031738724379)) (lf 69823350956091) (lf 68725987057741) (lf 9445818464107210014928)) (node (node (lf 319523) (lf 139648178307096) (lf 319523) (lf 319523)) (lf 125908377247941) (lf 53332690051153) (lf 141304359002337)) (node (node (lf 129204361715875) (lf 138551351017536) (lf 129204361715875) (lf 129204361715875)) (lf 15906480325) (lf 1071984270166999238) (lf 3244331)))) (node (node (node (node (lf 565253) (lf 3547567) (lf 565253) (lf 565253)) (node (lf 3288719403) (lf 139652339056726) (lf 3288719403) (lf 3288719403)) (lf 16040714439) (lf 16175145189)) (node (node (lf 117108257235091) (lf 3252619) (lf 117108257235091) (lf 117108257235091)) (lf 35737953542185) (lf 16711885015) (lf 62129856897103)) (node (node (lf 12684861595) (lf 15301927012) (lf 12684861595) (lf 12684861595)) (lf 11806208975238779502624) (lf 139103053717661) (lf 16980599019)) (node (node (lf 99517413531813) (lf 117659824472116) (lf 99517413531813) (lf 99517413531813)) (lf 15638077639) (lf 8302034753247350751392) (lf 3195139))) (node (node (node (lf 11342651529) (lf 3342673) (lf 11342651529) (lf 11342651529)) (node (lf 16040583343) (lf 128658162139236) (lf 16040583343) (lf 16040583343)) (lf 14295916691) (lf 131407546245291)) (node (node (lf 47832447049751) (lf 3506559) (lf 47832447049751) (lf 47832447049751)) (lf 35738222026805) (lf 1558297154224209946) (lf 140203907735727)) (node (node (lf 14966595743) (lf 1187898) (lf 14966595743) (lf 14966595743)) (lf 9445602264933327044768) (lf 69825498701855) (lf 141304224522429)) (node (node (lf 127005338443943) (lf 15301640246) (lf 127005338443943) (lf 127005338443943)) (lf 58829979623499) (lf 1603340847951945796) (lf 3326221))) (node (node (node (lf 1695919) (lf 3490139) (lf 1695919) (lf 1695919)) (node (lf 8855234388183685070992) (lf 139654083887216) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 119311307415701) (lf 68727060930661)) (node (node (lf 101715094462601) (lf 15033171973) (lf 101715094462601) (lf 101715094462601)) (lf 139101174472861) (lf 9224371956382669815962) (lf 62129856913489)) (node (node (lf 87045020344130017658339344) (lf 10201022488) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1613893) (lf 122610245099727) (lf 141304358887615)) (node (node (lf 8560081976655523119240) (lf 2031674) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 6241787981) (lf 61029942616135) (lf 3277083))) (node (node (node (lf 10134659219) (lf 3424615) (lf 10134659219) (lf 10134659219)) (lf 103916265447589) (lf 999917878962176198) (lf 132507057823917)) (node (node (lf 87421711769747) (lf 11275395112) (lf 87421711769747) (lf 87421711769747)) (lf 69823350956079) (lf 105180088500219139439820828) (lf 9445818463007429755056)) (node (node (lf 15235063971) (lf 105564391079976) (lf 15235063971) (lf 15235063971)) (lf 56630687948871) (lf 53332555735073) (lf 141304358969537)) (node (node (lf 3288703019) (lf 123159530176596) (lf 3288703019) (lf 3288703019)) (lf 5436465223) (lf 1071983720075411622) (lf 3309873))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3473719) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 7315365933) (lf 16644735060) (lf 7315365933) (lf 7315365933)) (lf 6375989319) (lf 62129454227497)) (node (node (lf 14161240211) (lf 3391851) (lf 14161240211) (lf 14161240211)) (lf 103366442524820) (lf 1777753) (lf 9298240007368016167116)) (node (node (lf 1286173) (lf 475143) (lf 1286173) (lf 1286173)) (lf 69823216672799) (lf 121510733455565) (lf 141303956185305)) (node (node (lf 55528357404707) (lf 125355600674856) (lf 55528357404707) (lf 55528357404707)) (lf 14430101703) (lf 12986944727638820388896) (lf 141304224751809))) (node (node (node (lf 73735) (lf 3162439) (lf 73735) (lf 73735)) (node (lf 4228243495) (lf 131956025983066) (lf 4228243495) (lf 4228243495)) (lf 62128917192781) (lf 16712081641)) (node (node (lf 117110136316053) (lf 3391869) (lf 117110136316053) (lf 117110136316053)) (lf 101716973658265) (lf 123709622493337) (lf 69826438324303)) (node (node (lf 12684861589) (lf 16107233392) (lf 12684861589) (lf 12684861589)) (lf 106115691389105) (lf 9298154428528259072156) (lf 1144052860663447770)) (node (node (lf 8412526037914533249156) (lf 128654940913716) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 15638143173) (lf 15504023779) (lf 3449251))) (node (node (node (lf 1679517) (lf 3490133) (lf 1679517) (lf 1679517)) (node (lf 62126769446959) (lf 128658296356966) (lf 62126769446959) (lf 62126769446959)) (lf 14698569875) (lf 9224444023324234498218)) (node (node (lf 711652314142883974) (lf 442373) (lf 711652314142883974) (lf 711652314142883974)) (lf 68723570860077) (lf 121510733439179) (lf 140203773485231)) (node (node (lf 14966579351) (lf 15033171985) (lf 14966579351) (lf 14966579351)) (lf 1450199766641705027) (lf 69825364418639) (lf 1153060608667254972)) (node (node (lf 1035923583015338118) (lf 16912449590) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 120410282221763) (lf 128108474425541) (lf 3293455))) (node (node (node (lf 663569) (lf 3440993) (lf 663569) (lf 663569)) (lf 434211) (lf 990909030104334484) (lf 68726792429645)) (node (node (lf 7969822190145161576596) (lf 15436128358) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1135012671898681500) (lf 53332555816989) (lf 13577312605488510795824)) (node (node (lf 8264866511433774596240) (lf 123155503644696) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 14295802051) (lf 140202699579599) (lf 1153061709118554334)) (node (node (lf 58826892337187) (lf 119859653066816) (lf 58826892337187) (lf 58826892337187)) (lf 13758980293) (lf 13208364209916567142438) (lf 3227941)))) (node (node (node (node (lf 1335443) (lf 3350935) (lf 1335443) (lf 1335443)) (node (lf 12685025453) (lf 123159664394326) (lf 12685025453) (lf 12685025453)) (lf 14027448519) (lf 128108608659625)) (node (node (lf 46731190509587) (lf 3375473) (lf 46731190509587) (lf 46731190509587)) (lf 11437260579666835849238) (lf 53332287332377) (lf 9298240007367613317292)) (node (node (lf 4093911069) (lf 14228185172) (lf 4093911069) (lf 4093911069)) (lf 139650863194286) (lf 139103053766813) (lf 140754200363224)) (node (node (lf 88253503491431971867082756) (lf 16644374568) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 127008023109831) (lf 123710025179345) (lf 141303956250817))) (node (node (node (lf 1122439) (lf 3162443) (lf 1122439) (lf 1122439)) (node (lf 12819243183) (lf 126458870415456) (lf 12819243183) (lf 12819243183)) (lf 16174948559) (lf 9150666052579048063144)) (node (node (lf 7822230218758660702340) (lf 3506557) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 136902151184553) (lf 16711950553) (lf 132507192090855)) (node (node (lf 2214846487) (lf 16912539772) (lf 2214846487) (lf 2214846487)) (lf 106115557171377) (lf 53332690034767) (lf 208915598639164)) (node (node (lf 30239724216359) (lf 139650057355316) (lf 30239724216359) (lf 30239724216359)) (lf 1044953874766020804) (lf 15772475619) (lf 3383707))) (node (node (node (lf 9961593105864873607174) (lf 3424599) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 62126769446953) (lf 139653412798566) (lf 62126769446953) (lf 62126769446953)) (lf 12544200349672429617172) (lf 9224444022773874507946)) (node (node (lf 1253401) (lf 12885426181) (lf 1253401) (lf 1253401)) (lf 68723839311901) (lf 138003676356811) (lf 9372026984762366017710)) (node (node (lf 35736342749209) (lf 16107044881) (lf 35736342749209) (lf 35736342749209)) (lf 15235326147) (lf 140202833862875) (lf 210015244501054)) (node (node (lf 26940786663433) (lf 14362001466) (lf 26940786663433) (lf 26940786663433)) (lf 129207314768067) (lf 130307497435301) (lf 3277077))) (node (node (node (lf 1204243) (lf 3375461) (lf 1204243) (lf 1204243)) (lf 483363) (lf 1540282755513507910) (lf 139104127639781)) (node (node (lf 1269787) (lf 2031621) (lf 1269787) (lf 1269787)) (lf 35738356244535) (lf 53332555767885) (lf 132507192074449)) (node (node (lf 2885984291) (lf 131951596797976) (lf 2885984291) (lf 2885984291)) (lf 14295867589) (lf 9371954918370892693662) (lf 1148555359906676926)) (node (node (lf 10994520702001000833058) (lf 128655746220096) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 14832771277) (lf 131407277777063) (lf 3408169)))) (node (node (node (node (lf 73733) (lf 3473729) (lf 73733) (lf 73733)) (node (lf 15906349229) (lf 131955757547606) (lf 15906349229) (lf 15906349229)) (lf 14966972619) (lf 136904835915945)) (node (node (lf 83417800140907063963435012) (lf 3482023) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 35737953558569) (lf 119311441764505) (lf 62129856929871)) (node (node (lf 85837127663781805736280084) (lf 15033171975) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738356260913) (lf 139103322218701) (lf 1153058409375531192)) (node (node (lf 99517413499043) (lf 12080070708) (lf 99517413499043) (lf 99517413499043)) (lf 15637995717) (lf 141302345474257) (lf 9482761497348356702400))) (node (node (node (lf 1122313) (lf 3178833) (lf 1122313) (lf 1122313)) (node (lf 16040452267) (lf 138553498501216) (lf 16040452267) (lf 16040452267)) (lf 14430150867) (lf 1630363545428901930)) (node (node (lf 47830836387863) (lf 3408255) (lf 47830836387863) (lf 47830836387863)) (lf 34638710399019) (lf 52233044189259) (lf 132507192058063)) (node (node (lf 10805829787) (lf 442385) (lf 10805829787) (lf 10805829787)) (lf 9445602264933595545776) (lf 69825498701911) (lf 141304224768237)) (node (node (lf 56628540203047) (lf 14362001462) (lf 56628540203047) (lf 56628540203047)) (lf 1044953874766020744) (lf 15772442787) (lf 3244301))) (node (node (node (lf 1695879) (lf 3359067) (lf 1695879) (lf 1695879)) (node (lf 106114751766697) (lf 139653681234026) (lf 106114751766697) (lf 106114751766697)) (lf 12544200349672429617172) (lf 62129722712109)) (node (node (lf 84628054252200188107210772) (lf 14362001413) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 106115557138589) (lf 9224371956933029675162) (lf 9372022478413690945710)) (node (node (lf 53328528777241) (lf 92369177608216) (lf 53328528777241) (lf 53328528777241)) (lf 14161633475) (lf 123710025162911) (lf 141304358985967)) (node (node (lf 101716705222821) (lf 15435874362) (lf 101716705222821) (lf 101716705222821)) (lf 5167996997) (lf 1062975421309026468) (lf 3522841))) (node (node (node (lf 1812127763) (lf 3539301) (lf 1812127763) (lf 1812127763)) (lf 4094074917) (lf 12617996333166656798742) (lf 139104127639725)) (node (node (lf 50031738740763) (lf 17046683653) (lf 50031738740763) (lf 50031738740763)) (lf 35738356211759) (lf 68725987057693) (lf 9445818464107210014896)) (node (node (lf 352291) (lf 98967321215016) (lf 352291) (lf 352291)) (lf 8412670172895966150788) (lf 53332690018385) (lf 141304359002305)) (node (node (lf 95669055742114) (lf 139650862661696) (lf 95669055742114) (lf 95669055742114)) (lf 15906611405) (lf 1071984270166999206) (lf 3309867)))) (node (node (node (node (lf 1122437) (lf 3391811) (lf 1122437) (lf 1122437)) (node (lf 3288719399) (lf 123159932829786) (lf 3288719399) (lf 3288719399)) (lf 16040845519) (lf 132506789388457)) (node (node (lf 99516339626131) (lf 3449251) (lf 99516339626131) (lf 99516339626131)) (lf 35737953542169) (lf 14564384921) (lf 62129856897071)) (node (node (lf 14832345243) (lf 15435874311) (lf 14832345243) (lf 14832345243)) (lf 11806208975238511067168) (lf 9298167940976811344076) (lf 16980599003)) (node (node (lf 125906229469349) (lf 119858847760436) (lf 125906229469349) (lf 125906229469349)) (lf 15638143175) (lf 9445746397716005191840) (lf 3219847))) (node (node (node (lf 6198790635083801870468) (lf 3375445) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8781505959783715651750) (lf 131956697071716) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14698602707) (lf 131407411962059)) (node (node (lf 87421443301523) (lf 3539327) (lf 87421443301523) (lf 87421443301523)) (lf 35738222026797) (lf 122610379350227) (lf 140203773485287)) (node (node (lf 10671579287) (lf 12885426193) (lf 10671579287) (lf 10671579287)) (lf 9445602263833815416992) (lf 69825364451415) (lf 1153060609606910172)) (node (node (lf 127005338427555) (lf 15435874358) (lf 127005338427555) (lf 127005338427555)) (lf 58829979607107) (lf 1603340847951945764) (lf 3162383))) (node (node (node (lf 927837191354318982) (lf 3277149) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8855301943827497320592) (lf 16913465468) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 121510330671253) (lf 62129722662989)) (node (node (lf 119307817394325) (lf 15033475168) (lf 119307817394325) (lf 119307817394325)) (lf 139100905971885) (lf 1810525) (lf 62129856716849)) (node (node (lf 123705863954589) (lf 105563317338136) (lf 123705863954589) (lf 123705863954589)) (lf 55531042021443) (lf 140202699612375) (lf 141304358756543)) (node (node (lf 8560118005452542083208) (lf 16912449594) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 7315529805) (lf 1612349146718330950) (lf 3490077))) (node (node (node (lf 10403094675) (lf 3457383) (lf 10403094675) (lf 10403094675)) (lf 103916265447573) (lf 999917878962176150) (lf 139104396091597)) (node (node (lf 120407194837147) (lf 12080021511) (lf 120407194837147) (lf 120407194837147)) (lf 69823350956063) (lf 123709890978005) (lf 2056419)) (node (node (lf 11476983971) (lf 116559507521576) (lf 11476983971) (lf 11476983971)) (lf 12027664488512300269574) (lf 12986944728738600517712) (lf 141304358904001)) (node (node (lf 3020251173) (lf 125358553464916) (lf 3020251173) (lf 3020251173)) (lf 6376005711) (lf 1908841) (lf 3473717))))) (node (node (node (node (node (lf 1204359) (lf 3522871) (lf 1204359) (lf 1204359)) (node (lf 11611234469) (lf 138552693194836) (lf 11611234469) (lf 11611234469)) (lf 7449731143) (lf 132506789404901)) (node (node (lf 945840594210685075) (lf 3441003) (lf 945840594210685075) (lf 945840594210685075)) (lf 101167217803412) (lf 53332287348821) (lf 9298240007368016167084)) (node (node (lf 1946378261) (lf 1105978) (lf 1946378261) (lf 1946378261)) (lf 140200686117039) (lf 139103053766869) (lf 141303956185273)) (node (node (lf 55528357437477) (lf 126455112319016) (lf 55528357437477) (lf 55528357437477)) (lf 15503843527) (lf 123710025212121) (lf 141304224686305))) (node (node (node (lf 188423) (lf 3211591) (lf 188423) (lf 188423)) (node (lf 7449600047) (lf 138553095848026) (lf 7449600047) (lf 7449600047)) (lf 12396644407632502292496) (lf 136905372803241)) (node (node (lf 117110136348821) (lf 3416479) (lf 117110136348821) (lf 117110136348821)) (lf 136901614280873) (lf 16711885013) (lf 69826438324271)) (node (node (lf 14832345237) (lf 2031623) (lf 14832345237) (lf 14832345237)) (lf 106115691389089) (lf 9298167940976408625308) (lf 2072701)) (node (node (lf 8412526040113757855876) (lf 131953475846196) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 14564237449) (lf 15772459235) (lf 3482023))) (node (node (node (lf 1679533) (lf 3539285) (lf 1679533) (lf 1679533)) (node (lf 35737416605737) (lf 131956831289446) (lf 35737416605737) (lf 35737416605737)) (lf 8043744303020015894674) (lf 8781713157805590528170)) (node (node (lf 963853893275631750) (lf 1089590) (lf 963853893275631750) (lf 963853893275631750)) (lf 68723570860061) (lf 138003542139083) (lf 140203773452495)) (node (node (lf 14966841503) (lf 15033573472) (lf 14966841503) (lf 14966841503)) (lf 13356277955) (lf 69825364418591) (lf 2089087)) (node (node (lf 1384489) (lf 17046683702) (lf 1384489) (lf 1384489)) (lf 129207314784459) (lf 130307766132933) (lf 3326223))) (node (node (node (lf 1319057) (lf 3490145) (lf 1319057) (lf 1319057)) (lf 483383) (lf 990910679573102740) (lf 68726792429613)) (node (node (lf 7969822186296669536392) (lf 15704563818) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1135012671898615964) (lf 51133398294605) (lf 13577312605488242360368)) (node (node (lf 8265006124671624773776) (lf 125354526933016) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 15369543875) (lf 140202699579551) (lf 1153061709118554302)) (node (node (lf 58827831877675) (lf 123158187999296) (lf 58827831877675) (lf 58827831877675)) (lf 14832738507) (lf 1612349146650951718) (lf 3309861)))) (node (node (node (node (lf 1597587) (lf 3375425) (lf 1597587) (lf 1597587)) (node (lf 15906250925) (lf 125358687682646) (lf 15906250925) (lf 15906250925)) (lf 14966989007) (lf 136905372803303)) (node (node (lf 46732801122323) (lf 3408241) (lf 46732801122323) (lf 46732801122323)) (lf 1515577) (lf 123709622509781) (lf 1957999)) (node (node (lf 4093878293) (lf 14362001415) (lf 4093878293) (lf 4093878293)) (lf 139650863194270) (lf 123709890928845) (lf 140754200363192)) (node (node (lf 88255274414894044026257412) (lf 138549740404776) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 8486466157489704943750) (lf 141302345490641) (lf 141303956119745))) (node (node (node (lf 1237127) (lf 3195211) (lf 1237127) (lf 1237127)) (node (lf 16040468655) (lf 128657893703776) (lf 16040468655) (lf 16040468655)) (lf 15101206733) (lf 1925227)) (node (node (lf 7822230220957885309060) (lf 3539325) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 136902151184537) (lf 136904298930329) (lf 140203907735787)) (node (node (lf 4228112411) (lf 17046757502) (lf 4228112411) (lf 4228112411)) (lf 106115557171361) (lf 69825498701915) (lf 1711436585126035516)) (node (node (lf 56628003282983) (lf 475190) (lf 56628003282983) (lf 56628003282983)) (lf 972891882010476680) (lf 15504007363) (lf 3211529))) (node (node (node (lf 1302673) (lf 3473751) (lf 1302673) (lf 1302673)) (node (lf 91880723694654925561987088) (lf 131957099724906) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1531274456747122708) (lf 1941613)) (node (node (lf 18143619768341) (lf 12885991488) (lf 18143619768341) (lf 18143619768341)) (lf 95507501207548606221221916) (lf 120410684874907) (lf 8855513644349823500462)) (node (node (lf 53328528793625) (lf 2031633) (lf 53328528793625) (lf 53328528793625)) (lf 13624729795) (lf 123710025195679) (lf 1720444884026638398)) (node (node (lf 89462576903014139050622984) (lf 14630469690) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 981897982156300482) (lf 1062977070778040516) (lf 3326229))) (node (node (node (lf 1543675923) (lf 3391845) (lf 1543675923) (lf 1543675923)) (lf 483347) (lf 12617996333166656798742) (lf 130307900350669)) (node (node (lf 32437673631771) (lf 2031749) (lf 32437673631771) (lf 32437673631771)) (lf 35738356244527) (lf 68725987057749) (lf 141303419363537)) (node (node (lf 303139) (lf 16644243480) (lf 303139) (lf 303139)) (lf 15369609413) (lf 1843297) (lf 141304359002361)) (node (node (lf 129204361732267) (lf 131954281152576) (lf 129204361732267) (lf 129204361732267)) (lf 15906513101) (lf 131407143526599) (lf 3424553)))) (node (node (node (node (lf 172037) (lf 3506497) (lf 172037) (lf 172037)) (node (lf 8707709976289488486564) (lf 16644751446) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 16040714443) (lf 15638257833)) (node (node (lf 83418980840616371454885892) (lf 3506545) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 35737953558553) (lf 15101272279) (lf 62129856929839)) (node (node (lf 10805813403) (lf 15033491552) (lf 10805813403) (lf 10805813403)) (lf 11806208975238779568176) (lf 139103322218653) (lf 1153058409375531192)) (node (node (lf 125905692565667) (lf 105565196386356) (lf 125905692565667) (lf 125905692565667)) (lf 13356277897) (lf 141302345375905) (lf 3162371))) (node (node (node (lf 9739988966106397196292) (lf 3211601) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12819226791) (lf 139653010145376) (lf 12819226791) (lf 12819226791)) (lf 14698586323) (lf 138004750246123)) (node (node (lf 47832447000599) (lf 3441023) (lf 47832447000599) (lf 47832447000599)) (lf 34638710399003) (lf 1558297154291458122) (lf 132507192058031)) (node (node (lf 10805829783) (lf 1187894) (lf 10805829783) (lf 10805829783)) (lf 9445602264933595545760) (lf 53332690001951) (lf 141304224653533)) (node (node (lf 88858040197222780681601030) (lf 14630469686) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1044953874766004360) (lf 8634112179769926238370) (lf 3260685))) (node (node (node (lf 1433759) (lf 3391835) (lf 1433759) (lf 1433759)) (node (lf 132504104607917) (lf 16644964464) (lf 132504104607917) (lf 132504104607917)) (lf 121510330785941) (lf 68726792478821)) (node (node (lf 84628054252200188107210760) (lf 14362386518) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 139101174472885) (lf 9224371956933029609626) (lf 1974385)) (node (node (lf 53330676293661) (lf 98966247473176) (lf 53330676293661) (lf 53330676293661)) (lf 15235375299) (lf 140202833862863) (lf 141304358985919)) (node (node (lf 101716705222793) (lf 15704342586) (lf 101716705222793) (lf 101716705222793)) (lf 7315497035) (lf 1062977070777794724) (lf 3162395))) (node (node (node (lf 188435) (lf 3359079) (lf 188435) (lf 188435)) (lf 4094074901) (lf 1540282755446259734) (lf 139104396091621)) (node (node (lf 50031738707987) (lf 17046741118) (lf 50031738707987) (lf 50031738707987)) (lf 35738356211743) (lf 68725718556749) (lf 9445818464107209818288)) (node (node (lf 11208532131) (lf 11274731560) (lf 11208532131) (lf 11208532131)) (lf 1630279) (lf 53332690018337) (lf 141304358969585)) (node (node (lf 128654538801323) (lf 117661971955796) (lf 128654538801323) (lf 128654538801323)) (lf 8707854109071898132676) (lf 1044962122311188646) (lf 3457327)))) (node (node (node (node (lf 1220741) (lf 3178821) (lf 1220741) (lf 1220741)) (node (lf 4228259887) (lf 125358956118106) (lf 4228259887) (lf 4228259887)) (lf 8781650092566125297862) (lf 16712016101)) (node (node (lf 117108525670547) (lf 3187075) (lf 117108525670547) (lf 117108525670547)) (lf 35737953443865) (lf 136903762043033) (lf 69826572574799)) (node (node (lf 10805813397) (lf 15436144742) (lf 10805813397) (lf 10805813397)) (lf 11806208974138999439392) (lf 8265136760400524181660) (lf 17114816747)) (node (node (lf 125906229502117) (lf 123157382692916) (lf 125906229502117) (lf 125906229502117)) (lf 14564253833) (lf 9445746397716005126304) (lf 3227907))) (node (node (node (lf 630829) (lf 3391829) (lf 630829) (lf 630829)) (node (lf 1450033) (lf 16644866148) (lf 1450033) (lf 1450033)) (lf 14430134467) (lf 131407411765419)) (node (node (lf 118207768879251) (lf 10200743941) (lf 118207768879251) (lf 118207768879251)) (lf 35738222026781) (lf 122610379350219) (lf 131407411994831)) (node (node (lf 12819095707) (lf 14227767313) (lf 12819095707) (lf 12819095707)) (lf 4765294659) (lf 52232909938719) (lf 1153060609606910140)) (node (node (lf 783718705347707014) (lf 15704342582) (lf 783718705347707014) (lf 783718705347707014)) (lf 12175256455500821782594) (lf 13134568226422339960868) (lf 3211535))) (node (node (node (lf 139273) (lf 3318163) (lf 139273) (lf 139273)) (node (lf 8855301943827363070096) (lf 17047683198) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 990910679573217476) (lf 62129722662957)) (node (node (lf 101715094446217) (lf 15301640197) (lf 101715094446217) (lf 101715094446217)) (lf 139100905971869) (lf 53332555817045) (lf 62129454063665)) (node (node (lf 123708011454621) (lf 116558433779736) (lf 123708011454621) (lf 123708011454621)) (lf 55531042086981) (lf 122610245099679) (lf 140204578824415)) (node (node (lf 8560118009301034123400) (lf 17046683706) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 6241755205) (lf 1612349146718330918) (lf 3359007))) (node (node (node (lf 14161191059) (lf 3506535) (lf 14161191059) (lf 14161191059)) (lf 101716973625493) (lf 972895731106496662) (lf 139104396091565)) (node (node (lf 120407060603027) (lf 12080701492) (lf 120407060603027) (lf 120407060603027)) (lf 69823216705591) (lf 123709890977997) (lf 2056403)) (node (node (lf 1017906985415508131) (lf 117659019165736) (lf 1017906985415508131) (lf 1017906985415508131)) (lf 12027736546106338197510) (lf 12986944728738600517664) (lf 141304358772929)) (node (node (lf 3288703013) (lf 126458065109076) (lf 3288703013) (lf 3288703013)) (lf 7449747535) (lf 62129454243941) (lf 3359031))))) (node (node (node (node (node (lf 1335431) (lf 3277117) (lf 1335431) (lf 1335431)) (node (lf 15906218155) (lf 139652204838996) (lf 15906218155) (lf 15906218155)) (lf 7449862223) (lf 136904835916005)) (node (node (lf 1220629) (lf 3457387) (lf 1220629) (lf 1220629)) (lf 103366241058964) (lf 48934106603545) (lf 8855504637150434525356)) (node (node (lf 4093878299) (lf 12885426183) (lf 4093878299) (lf 4093878299)) (lf 140200686117023) (lf 121510733455517) (lf 141303956054201)) (node (node (lf 55528894308389) (lf 128654135607336) (lf 55528894308389) (lf 55528894308389)) (lf 15503909063) (lf 123710025212113) (lf 141304224555201))) (node (node (node (lf 319495) (lf 3227975) (lf 319495) (lf 319495)) (node (lf 91277957943850287122169894) (lf 139652607492186) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 12396716465226540220432) (lf 16175145129)) (node (node (lf 6641530511650192507012) (lf 3441021) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 136901614280857) (lf 14564368537) (lf 69826438291535)) (node (node (lf 14832607389) (lf 2031751) (lf 14832607389) (lf 14832607389)) (lf 141300197744825) (lf 1826911) (lf 208915598770268)) (node (node (lf 1368103) (lf 16644472884) (lf 1368103) (lf 1368103)) (lf 15637979273) (lf 15369789635) (lf 3514795))) (node (node (node (lf 918828892453732484) (lf 3359063) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 62125695672361) (lf 16644882534) (lf 62125695672361) (lf 62125695672361)) (lf 1744981) (lf 9224444023324234301610)) (node (node (lf 963857191877664902) (lf 475141) (lf 963857191877664902) (lf 963857191877664902)) (lf 68723839311925) (lf 121510733373595) (lf 140203773452463)) (node (node (lf 8191210140627843104918) (lf 15301640209) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 13624713411) (lf 123710025195735) (lf 210015244632158)) (node (node (lf 26940786663461) (lf 12885426234) (lf 26940786663461) (lf 26940786663461)) (lf 120410416439491) (lf 130307766132901) (lf 3178773))) (node (node (node (lf 1450129) (lf 3514795) (lf 1450129) (lf 1450129)) (lf 450595) (lf 1761367) (lf 132507057873125)) (node (node (lf 7969822190145161576584) (lf 16107044869) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1135011022027194524) (lf 68725718605909) (lf 13577312604388730732592)) (node (node (lf 8265006124671490523280) (lf 126454038577176) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 117111747289283) (lf 8265145767599913156766) (lf 1153061709118423230)) (node (node (lf 58827831894059) (lf 125357211287616) (lf 58827831894059) (lf 58827831894059)) (lf 15906480331) (lf 131407277777123) (lf 3227943)))) (node (node (node (node (lf 1597603) (lf 3408193) (lf 1597603) (lf 1597603)) (node (lf 12684992677) (lf 126458199326806) (lf 12684992677) (lf 12684992677)) (lf 16040730831) (lf 16175145191)) (node (node (lf 46731190542357) (lf 3441009) (lf 46731190542357) (lf 46731190542357)) (lf 35737953558581) (lf 14564384981) (lf 62129856929895)) (node (node (lf 6241361941) (lf 14362402902) (lf 6241361941) (lf 6241361941)) (lf 139650795946142) (lf 139103322218709) (lf 140754200232120)) (node (node (lf 99517145063587) (lf 139649252048936) (lf 99517145063587) (lf 99517145063587)) (lf 14027382981) (lf 123709890961617) (lf 141303419248833))) (node (node (node (lf 1368199) (lf 3244363) (lf 1368199) (lf 1368199)) (node (lf 11745452199) (lf 131956428636256) (lf 11745452199) (lf 11745452199)) (lf 16175079633) (lf 1630363545496281162)) (node (node (lf 1237015) (lf 3359103) (lf 1237015) (lf 1237015)) (lf 136901614182553) (lf 16711884953) (lf 132507192090799)) (node (node (lf 6375858207) (lf 12080021521) (lf 6375858207) (lf 6375858207)) (lf 141300197728417) (lf 53332690034719) (lf 1711436585126035516)) (node (node (lf 56628540153895) (lf 12885426230) (lf 56628540153895) (lf 56628540153895)) (lf 1044949476048404616) (lf 15504007331) (lf 3178765))) (node (node (node (lf 1302663) (lf 3490135) (lf 1302663) (lf 1302663)) (node (lf 97318524526761) (lf 16644915306) (lf 97318524526761) (lf 97318524526761)) (lf 1531272257522401300) (lf 62129722712165)) (node (node (lf 31337759301653) (lf 14227767301) (lf 31337759301653) (lf 31337759301653)) (lf 95509714816837451367415836) (lf 9224371956933029675210) (lf 9372026984762365821102)) (node (node (lf 53330676293663) (lf 16912449553) (lf 53330676293663) (lf 53330676293663)) (lf 14161600707) (lf 123710025162959) (lf 1720444884026638398)) (node (node (lf 89464347826477860678582308) (lf 15033172026) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1053955576194228418) (lf 1062977070778040484) (lf 3375385))) (node (node (node (lf 1812111379) (lf 3424613) (lf 1812111379) (lf 1812111379)) (lf 1482805) (lf 1540282755513507862) (lf 130307900350637)) (node (node (lf 50029859676187) (lf 16912449541) (lf 50029859676187) (lf 50029859676187)) (lf 35738356244511) (lf 53332555767837) (lf 141303419347153)) (node (node (lf 2886000675) (lf 138548666662936) (lf 2886000675) (lf 2886000675)) (lf 15369674949) (lf 53332690051161) (lf 141304359002353)) (node (node (lf 129204227498147) (lf 16644571200) (lf 129204227498147) (lf 129204227498147)) (lf 14832738501) (lf 131407143297191) (lf 3195179)))) (node (node (node (node (lf 303109) (lf 3522881) (lf 303109) (lf 303109)) (node (lf 1433647) (lf 138552827412566) (lf 1433647) (lf 1433647)) (lf 14966972615) (lf 136905372803301)) (node (node (lf 99516071190675) (lf 3539313) (lf 99516071190675) (lf 99516071190675)) (lf 31339772715033) (lf 136904298930391) (lf 69826572574823)) (node (node (lf 10537361557) (lf 15301640199) (lf 10537361557) (lf 10537361557)) (lf 11806208975238779568160) (lf 139103053717709) (lf 17114833147)) (node (node (lf 125906229436579) (lf 116560312827956) (lf 125906229436579) (lf 125906229436579)) (lf 14564335815) (lf 9445746397716005191888) (lf 3187075))) (node (node (node (lf 9740061023700435124228) (lf 3260753) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16040452263) (lf 126459138850916) (lf 16040452263) (lf 16040452263)) (lf 14295916739) (lf 131407546245323)) (node (node (lf 47832446984211) (lf 3473791) (lf 47832446984211) (lf 47832446984211)) (lf 1548349) (lf 1558297154291458074) (lf 140203907735759)) (node (node (lf 12819112095) (lf 475153) (lf 12819112095) (lf 12819112095)) (lf 9445602264933595480224) (lf 69825498701903) (lf 141304224653501)) (node (node (lf 127004935774371) (lf 15033172022) (lf 127004935774371) (lf 127004935774371)) (lf 1663051) (lf 1876069) (lf 3293453))) (node (node (node (lf 1695903) (lf 3440987) (lf 1695903) (lf 1695903)) (node (lf 7084346957107568115856) (lf 138554572243056) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 121510599237829) (lf 59930565189709)) (node (node (lf 101715631349911) (lf 14630469637) (lf 101715631349911) (lf 101715631349911)) (lf 139101174472877) (lf 9224362949183415074970) (lf 62129856946257)) (node (node (lf 53330676293657) (lf 10200989720) (lf 53330676293657) (lf 53330676293657)) (lf 8338874188302428700867) (lf 140202833862815) (lf 141304358887647)) (node (node (lf 8560118009301034123428) (lf 16107044922) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5436448837) (lf 1892455) (lf 3244315))) (node (node (node (lf 221203) (lf 3408231) (lf 221203) (lf 221203)) (lf 11363464596172608667668) (lf 122609976533143) (lf 132507057823949)) (node (node (lf 10404224882845128286226) (lf 139271) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 69823350956087) (lf 68725718556701) (lf 9445818464106941382832)) (node (node (lf 11476967587) (lf 11274764328) (lf 11476967587) (lf 11476967587)) (lf 56630687883331) (lf 53332689952801) (lf 141304358969569)) (node (node (lf 128654404575394) (lf 119860995244116) (lf 128654404575394) (lf 128654404575394)) (lf 5436465227) (lf 1071984270166769830) (lf 3211569)))) (node (node (node (node (lf 1351813) (lf 3227973) (lf 1351813) (lf 1351813)) (node (lf 7449485359) (lf 126458467762266) (lf 7449485359) (lf 7449485359)) (lf 1712209) (lf 136904835899561)) (node (node (lf 117110136283283) (lf 3219847) (lf 117110136283283) (lf 117110136283283)) (lf 106115288703145) (lf 15101272277) (lf 69826572574767)) (node (node (lf 12684894365) (lf 15704580202) (lf 12684894365) (lf 12684894365)) (lf 106115691421881) (lf 9298167940976811344028) (lf 17114816731)) (node (node (lf 6641602578041397330052) (lf 125356405981236) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 14564335813) (lf 9445746397715736690848) (lf 3326211))) (node (node (node (lf 9887797121271134814212) (lf 3424597) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 35737416622121) (lf 138553766936676) (lf 35737416622121) (lf 35737416622121)) (lf 14430134419) (lf 129207851638955)) (node (node (lf 118208171548823) (lf 11275378728) (lf 118208171548823) (lf 118208171548823)) (lf 68723839311931) (lf 138003676373211) (lf 131407411994799)) (node (node (lf 14966579355) (lf 14362001425) (lf 14966579355) (lf 14966579355)) (lf 5033730115) (lf 69825364451407) (lf 1153060609606779068)) (node (node (lf 1035920284480454790) (lf 16107044918) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 12175328513094859710530) (lf 1603338648727093284) (lf 3244303))) (node (node (node (lf 270353) (lf 3375457) (lf 270353) (lf 270353)) (node (lf 450613) (lf 139654889193596) (lf 450613) (lf 450613)) (lf 990910679573217428) (lf 68727060930637)) (node (node (lf 119309428007061) (lf 15301910628) (lf 119309428007061) (lf 119309428007061)) (lf 864795044384964764) (lf 53332555817037) (lf 13577312605488510992464)) (node (node (lf 123708011454617) (lf 117657945423896) (lf 123708011454617) (lf 123708011454617)) (lf 11953868503918561476612) (lf 140202699612367) (lf 140204578693311)) (node (node (lf 8560118009301034107016) (lf 116561118134336) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 7315497029) (lf 13208364209916567142438) (lf 3522847))) (node (node (node (lf 10403111059) (lf 3539303) (lf 10403111059) (lf 10403111059)) (lf 846777897163456660) (lf 999917878962077846) (lf 139104127590605)) (node (node (lf 120407194820755) (lf 442375) (lf 120407194820755) (lf 120407194820755)) (lf 69823216705583) (lf 139103322218715) (lf 1859795)) (node (node (lf 1351717) (lf 119858042454056) (lf 1351717) (lf 1351717)) (lf 14430036163) (lf 12986944728738600452128) (lf 141304224751857)) (node (node (lf 7315267629) (lf 128657088397396) (lf 7315267629) (lf 7315267629)) (lf 5302214727) (lf 57731273498665) (lf 3408183))))))
set_option maxRecDepth 524288 in
private def p1866955 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd4e26984d506a60f3a3ddc89d0f75304e1a383ce963f176c58f85b8982300740108462981f112443885be981b11043804c0b82fe0a02604c0cd0899301e3b68bda9097226c425846a980b19543934c0384961b9a536c5b910df29b44374c018bfa16e25ffc27d0ba12ff621a870097f71c9c5fccb0b089120fe44d883e97ef1aec3b148a38dbe228c4464bf5913621ba5f9c43b0e011f4644d87d090f721ec45b4bf18ef21c3a5f7c77906112f363c58af68f5719643d58b08891f123c5e64805903220125f6c8770cb2228e45288a297d71dbc3588bda97d32a2c42648139122204a5f3c1e90c612f962fe8b09172e1d2a5f1cb970e8d2f860db85f297bf181c2f948a391461c9a5eec2c70e552f6e38b87629123224c4484bd98b461c025ebc43308f12f562d1819b0c1617425e9c2f10e911116005800f08891efe3df804a8e131c2419c4bd188d6213443dc89310f6176a5e7caff0af921964338864979b10cc5394bcb8ca21c9a5e4c64f0b752a6654c8630978f055c5c78bc10af92f1615b872a97870b043954bc19642217a3d5c8750f5622843934bbf955a22823d1c7a310f21772457c8af177b22c44454bbb8da219025dccb310e552ede3938bb596621d1a5d9c57d0e562b8c4304bb18d1e176a5d7c09f050d2eb62da87009757061c2dd4ba9893a2cda5d3c1c70dc12e9632685b8904f0dec413804a97470e1c308849907652e8624c8710973f122c5cec1570af92e6e0d785dc973322d4400c89b10011d363a685dd172f22d45cac89b10f12e4e2d586408b6b002c00685b4972311ac543844896472c8c22641d1849607425c7c0b508dd2e361a587009717092c3704b898a9616725c3c6910e8d2e1626784d5088604025c1c2a50e192e0638d84ff0e7d2dfe1e784d895a30bc45684b7d8e2e1dbc39d4b7b8e2e1cea40bc3170f531ea440b4b798d42176a5bbc69116eb14cc3a34b7389da1134585872e94d729ac4374b718d4217725b7c6550e512db60d785e08caf195c1ae85b896d718343bf870c96d30dd41d74799913e1e623d8c7b100952d9e1ba847096cb02d423846338c6618c41ea83bc96c7053c17a831a927324d413289388f5f1ebc01f4797812211323cac7970f291e9e45587a708990ee6438844883d307940f484b7096a03c407a83bb077229f25b0c2f10e9920ae44e882a85c70d1c1f1837285c30b8c02082e096bf10d42694b5d8e5622843d588af14f1210e16c884296b70fb41f485cc96b306ec2f94b418ec61d9c1838a9687170e2c5a04b5781f613425aac3ef06e52d4e35a86f696a3168c2e84b4f85b21cfa16bc73b0e7a0b5c5404b4d84be2d2e13089ac9503142c5404b49870a17c25a3c6b10be12d1630785f296871be411686f096831acc2f84b3f8c9a173259ec5290af92cee17e8b069673083c0234b37854e1c3a59ac2a70e191d4643586970f5622bc3a84b338e4e2cc656288a0963b17ec30e8b1c965f1ab454a4b2d8c9a1b8a3fdc533165509de3fd827696570bdc3a54b298a662c1c593cab508d52c9644d884a96472a1c2354b219162211a58fcaad10d52c7658688dc963716943804af987f62be23e2c45b050d114e00c801508a51e8602587a10f8920f641e88a510c11a9e353874696331c843804b178f9e2c563d588af0e952c4e33b804696230b5439f47ed91361fb2587cac510d52c3600c80170b7d2bd633d8af4961729ac41f4b098d2e176a583c5330e951fae43687ea960b158c581c6c50ec52c061c385f095ff2b1442f4afd846a016a541ca83115d2bee306870a95f30ff43a34af785421c3a436c8a510d92bd633e804695e7188c3854af18d421792577c8b110191f5644e87d495db18a456344078e96101c3a4440588d610143a34aeb86e2011a574c2bf0e552b9e340804695cb184c155870c88a713b42294ae3914a228a570c49715bf1e343854ad595aa230a56ec4910e212b6e00c8015089d2b66150870c95af12643854ad584ca231a569c71b09a52b46296874a959f154423d4acd8aba12023dec7bd0d52012a421c2d7008d1e9e3d3884295971e0c387487190e2224c4204ac9914a20f2563c2a50e211fee3d287fa958b22c44574ac38ab61202560c4e10e551f9e44c87e6957f1dcc39d4abd870e2aba55dc6070e152ae6252870a956f0de423584070bb52ad6425889b11692ace150878b0e192ac61c385f4904f1efc44c8826955f10cc247847c955b22c443a4aab8eee12b43874a9187ca2a42554c433092211ea553c21903d52a96415889d10392a8e2e885cf07e219e40234a9788322a5a550c6c70832016a54fc64f0c612a760db86130be92a6e32a862e95332284440c8b111012a5e11c805a952b1dd43b14a938d1e28aa548c3e70e752a3e2d48700951b02e405b81b29517224c43d41b3836206cc538ca7100052a26043844c8f4b1e944384a879506211a542c5ab0e012a0e3d5883a9503142402347b18f7a1e6e01f879b0f6129fe34785dc8f2b1e540014a7d800600fc3ca889d0f5d1ff645887fc8ce319cc338804694f70f242af84ce94f30bf43a44a778cb229d6163872894e70e1c23c4a7180961e6444f87bc94df1ef40254a6d8e4e29ae3d188a694d30d2c1a3864094cf06dc2fa4a65831e0a12531c0a308c129865018a15090a28c2026c01d00f6045c080804d008d) (ReplayFast.packedGroup 6 0x9844d44be78fb622045f34ca58e321cec39f82d90ce1328e3cf87e0994300a41ff837d000620a264fc4eb06ba112264ec99b0a5226624d3c9d904c2269a64ccc991936286c29d8a0a993714b42998a08993328d450c8529144d07b60f68646992f103420b83b2992b0bac15f83149927108c21087b099230294169828288e702d42394c8f937a19544dc4c8d8272058a645c3710ba53226119823702f9321e0dd85f8990b0164209864b114a07ca641c031005a11f2637c143018d317e4ac892b12ad313e0ab857e9893105c0534bab945a13845104b6d96da24b25b9c2f105fa26ba5b6c74b12563122584cb0914a619545204b55925626fc5c389bc96831a3c3174b2f827e0402584c5b914812a4e32a85b8925b271c59589ac920324045268655147524ae17e874a924f263c5258b6d1389248e20d86d1123f01542b5491d8b661c0248cc053009e15aa48ac4370b621c02487c5ad0be1242e5498a2c92131c040bc8280920b24144ba829512a5241614e829312ad24063288659147123f6244857c91f309844c848f592c202d44da48f188c2049422e48e388721c0246dc9390a06236a1b3c34706ce238a46ac00b11a923b65188a15091225b2474c04302012396018802f0bf1238e32088a50d15237e2fe898491b712f428388a5008d235604f88d1850a0a0c10781a0919b1294464c6110e2123161758293062923061e58356917f1294458c61d0e21229632082070c95227e0ab829d063922662448b8e912706142dd4889890a2dca433c5fd16110046474801090bb235444c485991a2224a42ac8cd1111214e4628866909f23c442e483791b62162416c8ed10a9206e47a885290332394427480b918220da02ec8e31059016e46f881a807722fc40c402b9192202a00dc01b005500de00d803a80270174009402380ba00da009c023002500de01180368013002402d4007800e016a002c00500b5004649180109133243c008489392160042444c9090021219e480801090bb24ac0084859922a004242ac9270021214e4968010909f247c008483791fa0042416c91d0021206e48c8010903323e4008480b920a0042028c0510021013e0278010806300c4008402f805e0042015c02b0021014e0298010805b00b4008403f901600fa001c80b00051f3640587cc8097217402547b591121ed23cfc8890f3d1fd644488368f3b22643ce47e391321f8a3e4c8990f911fbe44f882c8fbf227c3f74343914a0d0a3eec8a510a91ee645887b88fb722c44294131903204c23e9c8190fa5044e43381128f87219c42c47c190ce213a113c893044d0d0e40d8342844f1fd411341318fbe04c23dcc7dd0261044e3ed811280971f0c02547b58f82012a01fc7b9007d1ece3d9803e8f3f1ed401f40038f3e000a3cec79d00051eae2fe87aa951b009454641b3804e06ca553c03116812a862d28c6e8e2b0abc38a4a9d8bfa313a54bc2af18bd2a162ff8baa94f700c4550415980be056204ac01501290936030824c831b005c0c6418b802e062a0dac02703690dee014837a86fb00a41be436180320d821afc01906bd1096031842488631c8453d40358b5e2a72009c0130069109e0318426806f004c01b4093802a024a1c6c71d1509097630e8ba084b31c74597402180422d52053c031071901a60348430803b007405340ab803a02aa054c01d0151019e033825884af019c12b416180ce0972032c06502c100ee015803a82cf01940b341f983f22a9a0b1c06502c5096e0188a96818700b406140c7805a031a062c02d0189070601781c0837b00bc0de40c9805a0322056c01d01590696033825a803f007c0d2416580ca05920dfc02f037d070e01781c286e700841b941a1803e06820d1c01f0345067e00f819e977b01945de4c1387c6304a640cc3313990b8e01082e298ff187c3884b678516069c5b385f68537055c14d831698fb0f242674c7b8792192263cc8af0e9131de379840f0df131d61e4841c910f224c4434c73834e0dd42fa4883914a220a638c36d0ba931be336864107c617323ddc7bb009531b62a8876686070c0c29c874a8f6f00fc42e87b698d719443944c6989c227da633cae3109131965988bca8f331e64001481f9132207a38ac629095e1c52631c41f06ea0eca630c8af0dc1317e01c84af01cd3176270872698b7069c0eb4c59956a2e3a62bcb310e5106c60d885dc98ab1bf423d4c538d421d1a5dec133022a058a5d6c61f0e1921d65de887496271b84394889d95c62232342c36d0b9919e633c8b128d071a0c02286848107020c5d64823913a208a628c7210c85313e34b85dc989b180c5c54c4b94f21d24624c2f1135d311e02180410d0d2bbe21a85050e7e2d7c186c4cf04260464548804686170c3402a830a908f0a540ab8b8f062e2bbc4234c458606310e2a2874a90f721ec3a4489b8bc621e643c889b116a1d22620c5190a2e011a61fc5130a2a011a61ec5310b020fe42354c3b8086011416f4c398eea1c2a61bc485089130d61428281024602a2619c71f13b930c64ea82bf13d530be3128b82985b1dd45794c2b937209944e84c299326309e1328990984b2724611c26513612bd657a8c21919209944624c1f84c2274257ec02f15f93076017823503792bce24c8af29837185c2ea4c1984be26b260bc4330922117a60ac92700b5)) (q (ReplayFast.packedGroup 6 0x36de1ad879c9b6b196439841eb835e07aa6d9c78b0c461c4a6d8c1bd0bf136be21a8462900f1e7c4034dad89ea1c9a18fc285063e0a1a6d5c3250b3536a637e87629b4f02e423742cd8f3e201c1664da584ca00aa6d1c22d00cd3686293876a954f1dcc55345438d3a150c3a7410b8636042c18a4d9f8a961d9a6cec4971b371e3457b4d998bea1ad40de4d9783b6077c11481a49b2b092c0e74d938d2e2c4a6c5c59d0e061662462c24b118935fe1d88d47076920f60ab8797107a15f26bac6290e2135761ae835b14f92a1e2428b8f150e33ba67bc41309ad2e9e116833896c304f41844b398a662db258fc21105012be633282c90e6112362468d74831306242dd4a758cde19b40234a71854e251605182829053188c1da4809869e102c05347f986ee0de453847f785b60b7402347d584be27123d5c73d0e76173c0938b3884430d1405341eb90ee17720b7c22102de07aa27cc19b0b9d01263018659049622cc45b8ae31122012437344b98c061a442dc8475989a0fee436888c87b310946ae883480e70b2c0a8831c8093196439482c905960afc393857107b201241fb83f907fa0fec27c87af189a1f54447888d164a1f7425c80f700e611d22b8c7290e4e0b2c16483d91ae10dee5fa85ba865b2d844578c4c8627143c39d873f04260c4c02383ed0b2e1684196835f82720192189c11f024635fa144c3d306bd09364a28007000a20da10ec5ab19ed04be32c85fd0d2e1fdc3a48747025e087414485db163e1eac43b8b9500320f744368ae3111e16ec3948d770dbe1b8408882010f6e1ebc57c83130ff220243dd824d150a0b3417e88fe85131a5c3fb8749043a1d1c2fe865906f6223c4468bf5172a2b8c2dd85b9161a2a74393872907ba04441008571051224ca2b8c0291b150dee34b87f70e8e100c0148749043a04bc2fe86591aee1b7c3dd87a1106620a41bd85b90f4a22a439383d90ae210921bdc403067a0f5c1bd853308491fde34b85fd0cb222d445988b717ea2e5457188910b7616e45868a9d174e1c9c3948d770dc208040b483dd043604443cd87b70fee1f941268a750315362e3cd8d8a843b1a5c2fe86590446087454e8d9190ea1b826c7c77d18d9363609d80c29b17100c0978a6e95d7117c230812715d53626003800900591a9e29f86a69b0f14ec506425584aa1bd26c2c78d0b2d360e32c86de9b0322843ed84b49aff1e0428784650b420e843854d7d84260b7a6bdc43509f6117a5e4c603030e2f226bcc747170e1a5c52145538aa6153c67f4d7780c601843724ae78cfe2b9a6bac43308bd304638c8c109ae700a401284709ae3109441cc03f107135be32785b89a73168c69c4d6d93d2123c4f04a73892a29ca6b5c60d0e2135a614e8d329acf0b0c330872898132c9441f8c0908dd2e9e54e8659174e16ea6b2c8b5117234b641f8b2510ca1134696846e9ac70dbc2e64d61853a055c18d4d5f835217726aec8930f3524c61788930821f0554087857c9ab710d4282845e9a6f1c6469b4d59895e22c26abc61d0b9d355621984351931354e1b784609aa3091c33086e09927018c6494d4f8c0e1c426a6c61116012096412837a919312bc4644d4b893229ca667c7db10bd0ae615c8cce9a930bc43a54d47881601a26a2cb2f09ad350e2528d249a7b34f42674d418cce1732651c4e31a8105662be857b025605642118ca285370bc415c829a9a8303c425b4d3f827e021269ec13f09ad1f860ac87b50fc134ee2c083d90af934e63048b009a6f19ac3a04d358cca224a699c2f11a630afc498c157062d202e49880050012001c4054d2f8e422c6a696c0cd0af931a62768c6891ef0efc418803f11ee000a298c12f0a6229ba42dc5ff0b7d13e627c879f10b534ae003882c9a5322ac432857c9a4f1244254895e9a4b0dbc22e4d2386d21172046c08d089910162a184049a43150c59386a685b31c6c282873b0e7e10d416c830c9a3f269434b89a09a3b1c6c39f873d0d022a0268dc53308dd346651786911459345e2d285ce9a2b05ec0f94d13969e19c416b4d07895e341a688c9f305d62712687c49b070e11f216bc71b05ad343624c8cc49a171a5c4f44d09855a255a683c61d0e152d3e38d850b169d33d61568cf49a0b12bc6624d0389320ed2120c6e10dbe09046494d018b6607bc6284cff801200140174cfd8b4618142e74cfb8cb6108c36f42d985b2210c54883f109ae33ec231430d8e361cfc39d830d09a53046338873c95df1c6c282873f0e76084c21a8c1115de33e409180471522135c67dc07b165d33e621a8505094a117a67bc6ab0be133d624e870e99e720fc1ac844e99e320fc2244cef89161e5a676c527015e2aa2675c4910e1533a60d681a914e1339e13289c099cb17442e68211033d338e125889e99c329e44db4cdf835e2dc266ec2651389336e13289b699b3049c28e4cd7956a1d1a66ac2651385334e3d488ba99a309844d54ccf84960a6418a4ccd971e26fa665c5a30c0e17c2180c6750b990bfe18082ff0f613326306870c998f03d453e4caf895232ba662c6110e15330e031805f0b01330638c8ca50a32145c33888430e7932fe65a8cbd969a264a65dc4af0e1d32e613289b2996f0d840018820996b09846134cb384c2265a658c261133132be156870e995b09844cf4cab84c22672654c9db194f) (ReplayFast.packedGroup 6 0x2ec0274ee78e4e2cc45954a9b825e26923efcc090af9086608288f683f72f4c5988e6482d7125c23c4113976a3012045c4ed180a22a44438a9f153622843ed8891114e2fd4455865514da195c2dd86df0dc20d6c0b581fb084208646498a6f0fbe1fbc3cc81f9077a03d40458ca3058a15dc0894ee59cca3b8e5988d489dc31a8473c4edf8c4612ac1d54edd87ca0f3a76dc4850a5215ea76cc9d1030e25da147c28f053225d276bc14106113b1626c8ec5099d3b5602085249da7275c32c89d09d6324e43b38eb10ec53b464ca899112aa264c767c29505d634c26c4c939000a362260fcc1f133d3b364d1825f13793b2e2fe8a6c98d331a44fc84e714353b2626c8ec7899e04ec03f8ec582360402761c13b00fe0402760c3e109b2133c08d83eb0a490f8620483e100d13afe17184d9099e046c1f78524907b122c41e4ebd8d861d9275dc2390d993ae612f89c29d6f12ac31483aa9d6b24e40038009000a213a759c3b107660fa41b94eb18282096a757c03903bd382611b8cff927233fa59ccc690e4d12e632784b88d970c4459c46c98bfa382228fc6c900b21b2a28dc51b0086147a1ecc06307b105666618158908f12244234df58cb22c4a00bc0171be91fe601487f89813121c6044ce9804e33a23f0c05f0fc10d9e1a5836699430d046504c858836321246dc4bf11b534d62ff8d349d5b1a843a44dcb8e42372a643c5af190d0a2619f82889a2b08bc68a4e0782ee381a6c6c07f1b193aae49c8007000a002402e4b499692239649c80050012001c4724afd92722bf267fc00719fd3aa65028a5f1a36285a753c4ed186d3a9638d8bf29d47002c0cb8c349d4314b42be461b8c3613e274fc4330e012afe38b8abe9d3b229c69688aa9d37185c5594e99888a1c02462c2bf11893a5e16087289d2b0a8465f4e938ef232ba403c17703410b3e40382ce9d23129c22f4ac388762b0a6d0c2e91b4215f2747c34f014d3a360058e8c8ee71c5c3b98b109d1b05d461a4e8b85d20a2a744c71f17f93a1e2768a6c9d0b0b24394416982d216ea5a2c6b1168900766578af7003933d667a80c29d072ee43a44e8189da1c9a73fc4a91ad5319e29984ed08d6319c3934e7d905208841d941ff83fe080c18e4e7b8a5a1d1a68dc4851a35302e32a8b6f0b760adc6054e7985ee17fc73bc1af10f2177263cc69118f2313273ac23f0f751e8e0d787a29a8b35142674e7389c22ccc738c52d165539be5c78e6d964a22d43fd436786d20d9a735c2cb09ee1caa610c24318411516059854508dd10165908ac5080939a645a88b3107e2b8c2248b3f8e4e0d6459f4e6797ba2c2c6e04e65857e1ca2731c2c9062939860bf85ba9cbf0f2c2674e5d84960c7272dc14d0af90d461a880a69cb319542dd48399072109a72bc835084d29b632c8a6c9cab13b4729c65117f539462738726815b12bc25280ac9c9f372418b4e4d82ae2f3a725c4ed179539261a583729c8f22345718bca9c8b21245c7408181021c02064c0e901ce01e40644e438146117a720c3b304420ed271fc2bf135937a638e8de89c7b193c3174e3b935a277466f89d49c7322ec71bc7a9062938d600680a89c630a1414081231c6138ce2d482850502173c2e8812307e238c610980469c5f184c5634e2d854a0a9c01b4e2b806e0eba3cbc4870f2d38a6219849108b9214e221844110a5389e1f98127008d04562688133022a04023dac7dd096a12dc3a58401025a01bc08282250f6a1efc3ec879d04d603da712c7190ce20b7439f449f885e127c2cb4e23860e1d9a710c7730e2e387e36383050ec938763bc8ae4926b24d400380050012214a70dc5a70b52214a70cc48f157a050c0614e178032005c2de4cf7886a33dc5af44eb884613ac6fb4e1582aa13bc2be4809876a20241d8407d80fa02aa709c2651395308612487b0867b0cf423547f798421fda2a9cc210aa536266108d8895cf30845734a75984229d2608cc21182133066108cc08f5730843d54aeb98422baa189cc2106250c36610830c9a3b308468e4d139842344a16bcc2105ad33fe6108cfe85b3308416c4ca598423292028cc2100a12466610891891b7308446d404f9842013a016cc210059014e6108052805f30840174c839842320a018cc210061239661088e4988330846204679984219e261fcc21187d30d66108c34908730844214a8198422a02551cc211545011e61080468ce330843384e118a761d1a707c4a7003938361f183cc834b082c0d24e0b82320402704c6590b75381e10281f29c0b2c7c3434dfd85aa0c946fe4e03823a0cda700c12102c537fe015826510a537f608e82829bf70a0c14382a5034137e609282829bef14cc2bd4b7b8ee22dea6f9c2c70e61100e238840308dd224e2dd88931be537d60c28df3830229f2069c0b501a537c63118de49bdf12ac6624ded895636ca6f5c6250e2537a635d87649bcf1e046f2c4ab0e1504c607982ef0261378e1228185039d37864488c4c9bbf04bc0084ddd8a7611ba6edc4ed19dd37662508dd78eee1c3a6eac2fb0f61374e29d874a9ba314a42374dcf8f061c326e6c4cf083619026e5c6c10abe1daa6e4cae3101d088e111821b06292d9e4008b2516cd371e2438b8e9b8b139c3954dc38efe2bea6e0c4e7089936fe3c48afa9b7b1a443a44dbb826a03226dcc6130e21))) (q (q (ReplayFast.packedGroup 6 0x3e0c1fd85b91f8621cc4e38977139e25643d48f4087f728e44fd8a370d1e0fea7e1c5b910e609943d489af136e25d47a089569f7f3efc7e0c145027a134626886fd09a93efe0038afd046205f27dec9d113a604bc4eb4fbb822e0402209c05700b2104c18741f5808207d27d6cac51d5933de52f8a5116e22922209c413086a015c005871f19ee3e360808117157f0e8c22f441380b2015c1ac8fad0b5217247c68411079210242098d57074618641878fb3157e165c3be83089f73092c347865116252afe7c38abf06113ede4eb8fb584c22692794cf2913013ece21d84789f1b016402b8f8d061d3ec638d88430e813ebe1d1839308f13e367d685c90b52016402b800b0abe3ea4080804107260e843048621083a1b040fa8f8c9f5b016402b800f00160dcc171804302023ea41874fab8b721c9c5c4cb8913f53ea638f855f09a93e9e5278a3d1526296a191c32706461bd27d2ca4f147a291c52d8ead161e2a4a7d1ca390d4228da7d0c2a505013e7e52c8a45149a26244df86a11f3b06bc3a64f9b94be285c2998a329bc337845064f99945614cc50747d58faa26aa7cbca59142614cc5174f958b5e1c027c9ca4b13d228ac50789851486259c5bb8f9199a63d027c7ca59148a2dc45264f8d838205f27c5ca5714be285c5288a3f1466193c2dc8b0f16ed3e2651a8a07090a28627c3ca5b14c229545278a031caa28c278cca150a6628c26f0c53314512e262768a2891c323845c4895d091227e25c4c485090e258a470ca0b13ea122c4af43fb91c20fec2248e53108227ac4c38de114710fee2768b891452279462683fb10b523864f48949123623845158a431e3228da7c2ca3b140228bc2768c0e9f07282c4fa8a131caa28427c0c4ed13c93dfe2a681370b313bee77d85989bbf377c02d4b479492139c50f46478df618345a346458c8e1bec32242e7808601141734e5f8e42110472f429f83360a7c13f4f69800e3da27bec2db0cfa1cf27bdc43519ee304c26b4cc78d76331a7b7c3591edd3de62d586bb1601331e38e876a8927028c24940f181e2331a7bbc2e3075d3dd62d186091a493dce5e4864f08e93dc626e8cee9edf136c22e4f3b8d8a3cea7b5c261138d1f963f28f6a9edb19643934f6b828a106c11c8f69800a002440d47e58836051411c8006831b1f940c64f678dee1bc410682568fc71f8c3d94e37849638dc4564f65823e01927b1c009000a001c42e4f61857a324a169c2d302c52b0615f8d311582203a7afc71d0d821daa1b8c04706e211727aec5af0b5a00b27adc20900cd3d660cb82849eaf1b143638d889eab0e0c23f4f018a9a3c02168c2d305a2011a7a9c1af13713d4660b8e2902460fc40234f4f8dfa1bfc32588a51a293d362578b369e971e2c5794bd789222f5a1afc5a106be165a7a4c4a50c4630e228bc73d0e76145c3fb4f478c22373a7a2cb6319252f8e0c885d096e31a845f18b709e8719b43038ccb0be63c0c0bd864a95832b8c5604f4184963582709ce1313653cfe39f873b0cf719ec3fb4f3d806e0eb20f8c1f1000d3a4637e8da90eca05142aa8305000d322e0c982db050d2dbe363876488ab115416d82dd16dd115637e8287191611545738740991702941434b6f8dfe011c5738c8a95332dbc32a8a989c4f026474849399272389a716c9391c5938c649c8e309c5724e47154e33927238ca553c939154d1fde49c87f68aa724e42a94ae792722b9a53ac93914e9304649c8c10998324e466047ab92721eaa575c93915d50c4e49c8312861b24e41864d1d92723472577c93915dd0b5e49c82d685b324e416c4ca592723292003c939000d001649c8004801324e40044c419272310233cc9390cf130fe49c8c3e95eb24e457a48439272210a540c939150129ee49c8a7a954724e45514037927200da12dc93904b5011e49c80468ce324e433842cd84060b3279dc3850bed3ce649c8cff000a002400380310bed3cde49c85070a06011a249c433092611824a2c11f12893cd649c87f70e7a3cce10882869a5724e40048d2a9e631c843204c159272157c2b08c149e5f149c3b34f2d9272066c27c85d107e238c2795ca5905ee27b2794c9b7035e28aa793c55118da1d8c11c83091dae04dc23f83990b3d3c9621f80c29e471e245794f21824e0b9278fc213042209fa78ecd3310733724732410f8af6043c41c4f1b89da301278cc4ed01161c9c0a785351a513c5e49c8611075e0eac25780369e2b24e4220804715020f0c2674b8989ce13b44bf8b8913013b1e20a843b09b23b1c5614eeb9dd634c2789c07901853c4617e89da959f08dc0de4511892e2b3a286c9390a1a14440234f0f85ee1d3a786c6490c8208cc0f94f0b9272001c002800900553c2632086470b663c1e11881f29e0b24e4284850b0fee3042712c9391c4a1cea689c9390f06344a692c93906de34942e685d111e20fcc10880469bd70aac3c58dea9a7f1bfc0a18d3e9e0710441a683cc9e0324e41e280470a0203ec2694eff8c2617ca77ec6c70ed53bee08e80649df319444d14ef78c1217ca124c2c904920c5277ac6b70ec53bce01c83ac9de30c1c182880a9ddf03040274e7d89da14cc24288b5116622e441f8b2515c62194224844d08d61c9c3958df706ba04341bc86651071075673e893903aa00da776cd8d08f53bae6e48ae89dd3) (ReplayFast.packedGroup 6 0x21cc0d143b98e420b8c7e081ed11d20ee42678c85083639240228f0891d30b8c39088e90012135c1b986ff008a3c320f6c23903da3c2241bcb971d590c9652889c31492337c4c6431f8e5613b44ff8c6b140101fe65f801f00fe20dc7f18fe71f960c3c02c8fa50b920e8c1d0836d063e0b442b5832505010c7e2e483a307260d94641847d00f20c7a7f3cfcb061e016460985c909a23eec18f8cbe9c77274c71d89769b5733744ee4327864e36aa7f2c9d30d2e275a7f1c07f003e170c7ee8fda9fc328bc5158a2d136e1e1c4c04fdf85a20a1a7eec441088636944294fdb8e3e1c0241bc83706153e0e04f809d05c208540234e55813602125feca530ca2296241bc07f0b861c7c5fe871f00fe170c00f83591f061d6c2a5855b0e763f6c30b87010882110c427881910b220dc42e8011090a39527edc07f0b861c7c00f87010882110c4164fcb80ae304c7e04f83803e1c7c7c1844108863e9402783089f07134c267813d1826361602c8308833306647d04a7f98260d1c029407f80fe3e3453f871b1ef63eec1d18d5a94ff01fc7c6801f05d229fc6c2830f1f063f2c7ed84a10f1a1c3c1d083249fb717ec1ac8fd98a4e09327e5cf8d061e01642b58fd91f96305a7ecc52706b20ba42fd824c9db33b644c94fd5886a13447dd845e9f970e4c1b18aaf00f201427e3c09f197d3f1604f80509f5327444f38a41130628a44b28fa79f8e35227c6c0571f193e0e03f843500b201546098abf09a1361653f830a957f3eec55f42a385460a0a53fc07f0e3e3dec09e8fbb086a2afa480c6131b611e1e0d78a7e849b3e0c7d3407f85c63f0400f807f0f0e093418782e31f8224044748fc509a109361718fc10bf60c3c171890106b223a412649018abe133c1dcc4410886014a126cfa909ae134400480051d6a10ec2a5885910ba093440c805b090a13b41dc8a928f0f01fc3c3871f027a0c3a474c009000a23a41b947878e3e01fc17184d1028a0c3a3a1c5270a9229743a588b315c6280c51e8a4f14b63c6c518407f87420e4c171801f00b201546c28fa509ae133c1d183a712023f147e587430ad601fc16b47438f0e1d0c7e9c3210b4101fe193832900fe11f27e5cd8505c6007c7d284cf12020c2c7e2c75b0e7524061718d85003e3e9426b84cf0a4e0ba41ac85fb1f8a3f2c48086111fa524062938a5b12023f52192c32706493eee03d8fba9fab0ba41ac85fb14ba1d2c45a8bf50b7228f27e5cfa50a96156c7e586111fa93f5e66a89da9fab020c380834b00a13f2e1ac8f869f8b08ac11c83a105d20d642fd86f50eb6183c3118f8480ff01fc6c68fbb01d13e96220844300a1361611a823907260ba437d86fd0e3e1c6c2fc8fa51f9636147e24325864a16826c2c3590bf636142938fd38c523efa6c2c3a107260d642fd83a30c5211e47df86191efe36147e8cf8b1f2e04bc7cc4d6f947e29446b78a569f9b24043944fcb9f4a08e438f822b07421bd43c5830a948f296c51e8a4714ba04bc52a4fc58e3e0c2a7d2c71b0df60e4c11a82390bf21c7c17483591f492c265848a5e85cb010c02282e4990f064c10a44138e0a242200fc413003e3e34003823115fa321c2d485c902f93ee64d789ad137a25d415f8fb89f1b051409e8b5f09a21c846094c87990e16cc390818e990f3e34118823500aa007c21a841300160d642fd8c13190e0e8c7e58fcd02fe3f14314862308be3eec7bd871b0c32149c174874b116a2fd42df8f7e9f93092c4f34fc5803e01541d1800b190e3e3421a83591f8a3f227e7c2e91f093f3621a800b1f9a3f267e48f7a9f9b1bec0be4fcb886a13447e4cfbb08bd3f1e6698d689f8b1c6c7cf4c8784720e4c6434fad92023eb451f4f8d8e3e3e342d9818e9f1b1c7c02a801f086a002c7c68f7a9f87149c7dfc6191efe1d2c45a8bf50b7224047d6ca510c9e295a6a2cf7f0b7e35144358a511f5a29227bfc983146e28e44dc8ead1ea72e5c66f4d458b7e21ac5628d450f0a26126a2c12f1d5a29323c2ca45148612e44f44619931e297c5258a5314b2271458481af10d62ab453f43fb93fe26c44ef89fb140227f44bd86911cf1007e007800b003e1bec37f85c306e60b8c0218d44803f104c1d0839307460d6400f85c90c1218841b6861d0c323efc6098721031e001c7bf81450e42063c003813d026e0504174847f09a629841fd86d10c8607bc023830b14ba18f445a883f197e0b440948087089e280a31ec74b0e923e5c34b8f9887f7063c0038307038205f431e8da90f261d043fb89a6831f08e41188642803f104c1d083930746003c1ac837305c63f040218fbf008a002c00381010472134479883fb1ea6135c21d8c870ad6063c314801f1b360c2a315c98f14be290452589dd14a627cc52c824b0d1e0afc6fa418f9f3e1d0439d87850f0e18ac0c78c3a9f3f0ba47d24f538a4e001c11c817f05d217ec38d8c8706163f0c3148623003e2bdc3c68f9f1ea635e62df886b0f4a2b144548d7914be281c5298f1b14693f0e0038c871f491e3e3c786f49f4b17ec7c24f539472260c5208a371ea62dc27c2cfa514b93e0e4358ac50e9629721fdc00b02021344003822b04720ba438f83050eb6152c2ad86f5190e059439d83fb003e21ce31489a687f705fc2fd818f0c563d341fd89db147e295c528864f1f850fee47089011f0a)) (q (ReplayFast.packedGroup 6 0x26ea6efc0051d6a3aac0038ddf1ed107ce390802106e60b8c021804509ae34f47618b2f001611f4491856b0c8a01640f94f9f80aa1b447cf478f8e42133c1e4845f0f1e3e8c02a86d09fb713542cc813302013a5e2dc8a6b1d2d3f664dc812f137d36ee09789ec961f2c3c6dd4f8384a20cca55fcabf1ef63e0c22f4fd3938e0bdc4d64c87814a027c1688047190e013a7e7c47d00f2320a7cfc0fb01fe3e7c0234fcb93e627845ba89e49f67133c7c184d69f630a1c65f4fa38e42134c3c7804d00f63e7e680804e9f1b28445168c7d160d3e1617e89b09f0704fc7dd4ef193b60bf44e14dbb9da20bf477840e581d223546dd80e4961329045298a5f161229ac6024f0993b6292452889c30d4229e2778cef113a13b4676889b89de32a4c4ea4ed1991e16e220ec37305c601142688115083a04cc0058005037e389e0fb823a9b63274476c85be99cf13442cc81331fa932be4e882f113cd32164ed82f113e131f64ea82f113d531ee282802098eb00140804c1589f6008255fc4cf0f1e015c6094a698dea1cac6028c3091d33b444ce487390e61a5c3488a4290e729143508a4c8ea30a841414215846208ac10a46af8abe1b0463a46278ab63eca2e4c9bd0ca226fa283c25f1325131e25e8f3108361b42218cb7513950ca6778825f12690c8e2208721001a0f2c439430f8a02011a14fc125024e0a1a12ac435049b170c7ed41ef939602d44ac41ed85a20a7a02dc2390ec5007e00f85c90b86355c22b401f803e09343908323028a12f40f6805b14d2106c004405b849a1c8400f8323097a07b40a283291e6e07bc1ac85fb074209541878505028a136c2af805a84ab051418781450eb61d8412a830886530fbc0108e49001e3214004432388620934390801f06b20e8c1d383a1182a10d422d8f3706c6141c19186270652015c02a8141027a01fc68088e886530c2c79b8435061e08e468084c7055a32bc19480c88d5b14cc5db46278a0a136c2fd874283df1c840f780070b6631ea191c4350e42189c19186af1b620c3a191c30b1e6e10d4680825506460ca407484c70ea2013a263c721098e0c3a283c01f049a1c8460a83631e6e141422d83a1074e0e8c218839309b60d642fd86ad0a0e0c1c1828c7d0d82001c02d4507886a1c846738e271e6e141c27d84350e4234043b187051e12050455f4f098e42059418480e9098f07b402880c7098e0212673c50509f610d4390879319ce389e11c83091b6304f426c863b11c624740274d2b85820afc4ca4ce78e421d8a63ecc751a02016e75a8005002229b402d4c1585c60084006844110e51ab612687210d5a2a5422b4abf827a23a6042804e8deb274457489e688af339c4ec4431872610ec22b855b0861115e1268721003e115c0a284bd03da0c3a22bc43b1f5d10c61d18478849b093400f86f50862116c1f78456849b17ec1ac82e90dea007c21885051fb21bd400f843108b60fbc1268457997e0c2c15082d10505093637a801f072610c421a845708f20d6428284fb0bf60ba4126880b9e3229723a8c8d5197d1bd600f84310a0a136c1ac85fb101605143ad87610abe0e843a886f50012001475a800700b6188c53680108deb08ac18286f506b217ec3148fd7105b3eb439381a3114e203c5fa85b913a226e44f38a3b118a260a3a8c7610eb630541158750901710c421a871f105a007c79b85050a0e0d641d0880b11d22afc30883090ef21d8c20a84d90106040255fc4db0bf60c2455f874283473eb40d14abf8ef61adc12a48e9905a304c002887382361362416c057027a304c26c480b803e10c438f85050a0e13ec21a805900aa08e41828c1309b204043b180830c22183c3c947518dea1d0e51e8a5b14da2952218c01f07de008472484310e363032218c01f07de3924010839309b60ba41ac85fb0862202c0a2875100121d0c2a485590c4618447c58fad10591d4629384db05d217ec47486230c52184430c887314ae35bc3a88a48955f275c523c265137d1e164c28785146d23a611a823905d217ec2fc8f8490170d6400f83ef05c60e4c1d080211c920e8c218844109b617ec23c880b11d2188c31486110a3e21cc20e8a3f14a2297c7c58a57131a002425c813713e21e342cf48e98862136c52d800f05d217ec4748fad0e4e20b445388a10c2a2fd45628b090e921a346d848e98bf6183c7e7480b803e00841f7839306b2392421884db0bf608e411a85f91016188c314887314be35bc4358aad064921ce7d682e9105b1c9c45388a117ea2b1458485b91f461d22405c01f00420fbc7248239072608d42fc83591f3e10c62208fda834721b457187271add046e08d813d020101fe31186110da1007e03f87210346170c0c7801f0862321430e8145000a34aa218c07f0e42068c2e1818f003e397c30e83b9105a1c842218c7d00090ee609e804f0886134a0d1c1a3003e01fc1dc8f8d061e007c03f83b91f1a068c21a84310012001478587210f1e1d6c1d1882d0e1e098440582a106111e3e21a8abf09a5068e00f807f07723e3421a872100b208e4118822b031e07b453485ab078a01441d183930742389c22f8fbb013e01e404e8b5f155e011c439856b0f1e18a40d1821511d20d7c3c08f8291d31e347e9478f8f1e3ec4185478f845608e4185878f148d21ce04f822b04620c143ad873b1f06) (ReplayFast.packedGroup 6 0x278425c8a108107115c31180828193016448f4083997e0444041836b08ae18a480c80db05420b4446a80c908b63cdc13f819303e70144029804f1bbd0326088808306d60b4422b82a10746032421a801f08be390c0528047050208141048331190e058a088ccbf01b6032422b80832032044426d86291b560e4c21a83590bf60a640f982768727292451f8a57131a27c44e182ff8d2e39e213bcdab04ee0a666d58b6d11662b8c3c88f4d1f5229b480342779f323e5c6b78177825e2742088c0db0192115c31483a31b56020c21a901906b217ec721811110e605dc2188b6d03e7149c7d74177972e22d445d8bf5172a1ea471d8d69152620b2088c08306d60e8c21a845f014a011c04f83930192036c390878f022224747e741119232248c68040c988ae184406440e79f9622d45fa8db10b7232b2064c4570c4632fc041836b08ae12846bd801f014a011c06482a105a21e3419982090501032622b8083094235ec04f843520323054721836b0c520e8406d83590bf603240738fad065e21cc14c8ce70a4e1d1c45a8bf5172a38ec2dc882c81cf1c847cf8ff9123a01446ef40c98c56206c390891c80ff184431187211f46039c3208f0d0c92110c03f80571fc5020e65f8457203218443148623074e0e8c1b9804307260b8c01080db0bf6107406486fb0dfe133c26b81f301062cba064c3590c4e0f4402282e304ee03243908fad172e21cc3578fcd0e4e40045c48111058616e44358ac5155a29e45aa87491fc2230c49988ff0a6e0bfa064c2a10c4e032414182811f6605fc0d08177087619247c58fbd105a3f446bc8a46905b26e417e8f7e81930adc0648fad172e21cc39486af914e22845fa8b95158a3b4453c8e3a81930a840738fa30c9210ec2218e07019230d2313ca4114be29645038e87146909de022804305ca09dc390862b172e0fec416890b200109de13b817f034205dc324862b172e35144168b732001107622b90190c2218a431183a306e60114021839305c60e8401080db003e17ec31382e5083a1bec13b81790341189e1d18d9a883b0d6401082e306e636ac022804305ca058431386fd0e42147c5cb841d0a4e3f0c5878fca883b008420e85988c4f09dc0d0817702ea002c3248fe91fb6147c2a4823b1bbd0ae64df8975057226ba2e1cbbf1795132e5cb8a5e865f10d47d98f7b1826015c7dd42999826132c02b84091df504ee13289bc81cf1c847d18dcd177503261508b37065e032409d80e684ef403414384431f65036e22b82770c22036a13bc71f08ae1db4577873b0e7a0084540820f0b86355a06dc4570746036c12ace9517e1036e12a801f08ae036c31186271952115c314801f01b60954311862706b209dc26d829913a23b644e989d71da6264c4e386c914d637ca14ccfb50bf632ca13bc6290746188c313843506b2117c04386af13a225dc76c89d313ae264c4e386c9058e0a6413b46af9f6a17ec6148ca70cb23a5a313cfd70c5210d438f83590bf61abc31384db1adf291c659ca6d194f09944dc4c0f82f22342357c5fb13a225dc4e989d71da6271c2dc886d111a3134346868f0eca2754382891d11aa00aa313c3a107260e8c21a871f157e117c357891d013e0144027831f84ca24d212ac25501b50b9e4f482eb1375036e00f84571b3e1c7c1ac85fb203200841b982e30726010c02283a30c4618a431380db0ef22bdc3b3876505ce15846d18333066e0ab40b140db9b3e0c7c06d8ca713a23b644e789c9181e272a653cca713f628145368a00994f32ac6538a3f131a285c4d48187181d329e80488a7107e30dc5068a6d1425036e18f82e50e3e01146b78d9f008a1c7c380844301b605fc0d081770c92068c43b8fe1105a28fc50b8a05181f1214607431f9b3e400418f8cb3195613b4653431f85ca1c7c022831f1adf1bfc7d9828702f237ea18fcd9f2002011438f87010886036c0bf81a102ee192448589fb140a27e44ef85bf057e29ac18f490b9f5a3f9c807890b09da26344f88a511ade092c347886d111a1b82485ca33145226044f2890b057e092c6fa50198c3a115a80bcfe713f940563f18a16a027308c808c4ed19b5403e52b84ed145d3f9e7f38a4881b70114021900d05ca1de41508af70eca0a1461a80db1b460ce2806c28705020a9c0544d9f8e3e1ddc6cf4ee39dc62ba2805cae916622f4a804c72b1a56264c5ee89c69c0734ac701899298631cac3938c310ca2401e4eb8ae913d93c266a48d0b0e8d2e5e1928b971e1135a64ea8a51145a27ac4c38d6912d1401632886e09f972d547e589d49df33be44d250039f323aaa688cd1113b92b3621d8acca003276c4e784ed13913ffe4e982f113d104ee0a1813a9ffb0bdc4e3413b827613427fdc54d1ff6134275aceb50e8d3f2e5c389d688633f2c5e98431139d3fee099859c9b9b1c841e48dcc9a17342c4f64f9f9ff21c842a68f9f09a53fe639083c90a92133a7fbc71f09a6135c2af8c129feb283c5c789669fe728445c789689fe327a472e89849c070b1c4e341238246380a7f7ccc312851f8e50584ed13e9062e3f1818a9fdb27b417589be9fd73fac4d84fc99f92260a03cc07900593fae17589de9fd315347ed4fe789da28aa7f1c721020207c420d84d49f47190411986489ed3274453c89b89d6b3aac34b89bf1256275a755c9d31256)))) (q (q (q (ReplayFast.packedGroup 6 0x5d40174fbd97123ed64f38de11dc53eae73e892a9f3f3e3435084309f271ec443b4caf947232bc7564f8f905a27427c5c8a70e513e1609d89d49eff367465f4f7b9f0a272227ec057008613f41e08b848cff19fc284873a911718e40be48819102222a6fac2430d3637d27b6c681032a174a79ac9d313ae27543478f3193ae25dc5c589c69e5710541e74f1f945a055c4b44f0d8b4e1c026c4c44d1391361602b8d84878f015c00683c7020213621a2c20f0232011a060c39b068a03046c44345868a00b41cd4cef936e26c44c88cef12ad3c1658483c50c813bee17283ce9deb015c02a86cc9dc31df4711450194ea18dc28080fb09a13b663268a750c6e1c9c07d84db09a13b5618f8f0a9cbb1c7c72e87669d8f0ddc5464e5d84721c7c21d8e5d0736096c7638d888deb1bd4768c7270e563b4c32c82bf13d93a5e5228a37202e3db2743c9d31d0b09944dd4e6393ea282c78d8a169c1702e43fc42998532294263ac9f11466270c50b8e0b12dd2dfe63a800916fd39762ad81410735383e534900117120a6432a8e6513be3c6c4f24e0b82ae034a0aec54b0a0205742ce4df39a561ca2474c26111d10dce02083729bab15f46d74dcd8e3e156c3b148c1888223021dcc71f0ac20ee26d8ca0b142e272c69889e09b5f279457489ce84372a2c448869b0bba086c370415982b211ba6d1cfb31b5d362e0508d7a8b7b0d642de4d79810e3cd26b7c0690759351638d8f051c4934de78f8f369a6b04bc5174d01823a047c1414ce792b2256c574896e996713f42168596990f28040978a049907284c0978a1686870ddc1a14c7b90fe20141454c0b886a117202fc06300be160a5dac84908d52e964e98ae913d12cce14e89309527195466f887710da2b8c1348a93101630141ad84f71125214e17c885294d734d45358acc868b16c41e5834480c3017c030831a961f0fe42ed4b098fee1d02566c6651d0923062d888c094c714dc29c8a6f0f3613cc165872a835b06b435485dc804f00a401385e0848b091473141338bf60d645d2813290a739ac6ea480b86ba198c2dc47b190da2b8c605449f89f6127a3a1c983173626e2368c9d30d422752357c6af033a2a0469b46af841e19ac2d281970fee0f14786462793ae29e44df460f910e22da253c4a70901171e2e3866d1c61179e34b89ba890310d4531439b89020e6c23d45c588861c021b9c43506e5166e429870086e702941b941e583ca1eba0a8c1510f6112ee2e2813287531d2c3a386d10d2e3ffa1d1c55f1de90e86599874886e73cdc231434586fe0d5a192c4351e6e118c707845c861f16741d4859a84ff13f41874115841e3cda073c0451da9007e0998611003d01fe15088d0803f04cc19280e7003e01fc38f876b0bce0dcc13f8c0d18f501fe07383730a0a13fc03f83450a161c6c2208325068e1364761800d02022b3453084db06b22974405811486e704cc073827f09b60d642fd860f0e8509fe30481338266189c07383ef20320dcc220871b0975068e13f8a408267039c1f7862720320dcc2208325003e115c099871f1b3e3afa099c3250c4e039c1f7901906e6110422b8faf0c52188c1d183590bf604cc39084db0d5e2c240d188b3123e048c58741338c4e039c1f7901908ae18a43118373088200341d183a11c920b8c19284db06b217ec75f84d90a02040402b81330106167c3c686af96122e5c43986af14d12e365b98d1081bf1fdc06f4b2f92fa283c5cd89b28f0b25ec0d789b08c4f0d8c03f44bf979a32fa25dce490e010cde13289dc8663262452289bf035e3e3a16bc78305ad0c9607384bf09762e3403f41a1866e1c141984115940627644e0844905fa2c5441d40e786b217ec03f800d001e11041a3834b08ae2ed40d080e7099e134438f862306c604541b286290c223ebc28f8627197e2c3c3c2805506492c3e7e88de0822b04541d08d8a8f0b04047dd8e0b008237ea126c2e5181d068638d870081cf01fc1a3834b176a115c220800f001a039c38f8ff70ac23ecc5978e0b0082093431481a11f610936220824c81cf2eec293807f068e0d2c5da845706b217ec1b180e706ca18a430886271f7e2e5c587891e81cf0d641b283a30c52184429385fb0f0a366c7d680e70fa9318620d86ce982b15242a680088c3326dc27689b085330a64516432586960d1400783590bf62404192861d0c310c961ac85fb123e22d44598bf5172a2b8c19283651f5a3eaa3c2c6190f0a3f0c13f8393025e1b42607d00d197d2ed63908bb49777188c22b41239b3632fa00ec12300392e1e3a58bbb170e1b425ddc9eb165626f25dac4411a7a37347d1800896ab26945178a13140210744df8a8712d52ab66418918923f21cc3a3490b970e1a44630478f8f1e292a46ac87317691e3e5228fff1f251b4679589be883b403c50043d1949a27ac72e898681bf0a1c06f8280853313b44ff4111941e25f44f08a111dc226ca06dc9fd12f6277c4ff8ee11361020e7988fa30da101fe65f80830e36406463d84570e820b743fb83e305b61cec3c187810efe1c1406d83590c5201fc3808fb3181e0a1203fc6110c5236ac2fd86ff087601fc13f81111f9622d45ca8e3b04ca25d44d789bd097226fa13fccaf1efd09de66d89ce8107115c308808282233e5c0888a291302279425c8a2c82233e5c2998a0d12fa) (ReplayFast.packedGroup 6 0x1be203ac45701161c6c03a843515de1414381845f16be117408b801f0ce20cba03ac075197d19ee506899913c225f47b98a108c7700342218f2b09b101d6045845700ea1db41e38d450e3613f41ab44d58e36142454087f704221cf2204c119023e0d4c26a84090b3901d622b861d00e918ae65f839b8e36347433f87f681832e0427f871b169e210c54883ed1ff62e1203accbf08ae18a4743845701160f1c38d80c1155e13f4313807508760e6c24c8ec908f20d3420883cf008614247618ad28c4f1e042558b8119661fda27ec71b05ae1e0c15082d516222c7c54044cb939627744e88977139e27544e385330496193c48540c188ae022c1e380c11a8a344c3c08aaf00eb01d44ee84c593a225dc4d682ff138d01d603a8a29146a26044db82ff13c901d62fd84131f9a329c03a8dab0d2e129c73c89b2894f1a5c299832c80eb329c03a8a1905fe26ca03ac5fb0cba196c13289c51362230c49988ff0d2e2dcc5e98533090a1d345e888b5117206a41bb8b2510ca346c03a8e1514f9104e4f989e1135e25e46858b730a663e721e3c71b0efe3df45408f3e877b19ec39f408b81163a1a144ccaf148108f67db8ca9029a33440978cac8347295c34b8a5e82bb0fcc345408b811632fa08dc2a106ad022e22b861d08ae18a40458435088e115c5dd85fb0962129408d871f02ba068c341801f06e6166c253845d08c200dc26d8503013e07cc11e82b70512068420983578ece1d8c6c28eba85131c7c1e38069075a0d44380423d9f5a3f5c39688a711522e5444888871fc23cd409d8a47185629b45d88b410d1e33ec19f83ff05122a941de41f385422fc20d1c71f086a24740d1801f06d60d8c345821304222ebc6ff41a3886a1c7c48e84a50b36129c22e8461006e140c04f8915034300c40298d6e8237022c22b8bbb094a10d42fd86270d06007c2cd845d08c2027c0d082a10236132c28181a105a23cdc21a86fb098a0a040bf819303e60d5c1ba837f0c7618fc2ed8877151621b445b86c91ed229020d0c62b034621cc1c9812f09f9046e0458457086a2eec25286270d06007c230809f08ba140c25380370b360dcc7d685fb0e1e1e44168890903e60f1c03483ad06ea0dfc1a684d9177a046c0d0823d0c7618fc6c885da8c7f21cc3478a528c773e5c1984627977610d43908627003e0dac1b1868b042608445d7891d03e5189e5dd8457094a10d4230809f0e42247448a81f28b3710d427d84a108b91646132859a89fb29344c489bf1ea6189a187cb311d01022e22b861d0115094e2d281778e422fca076cfa50e01022e7eb808b02ba115c5dd814d01da18a45dd815d148217ec060882c82bb115c314871f0876115c24c839b08f23b241c1837f1d621c043bc870502ba16cc77d841282bb01e446840ed88ae18a40458bbb08ae17ec060815d1b3a18ac09780ec82bb2eec04580c10876115c24c847906ea17ec076812f146a281c5298927177e3c6a076ca4d14b2239c490894b1402262454989be818310ec22b849908f20dfc1c1839b1f5e1c8448e87011d9203040df80790c7618fc03f830b04760584104820b050d022e7eb808b1776115c0bb8683003e05740a680ed148218a42fd882c82bb115c38f8d9f0eee1d8c77a8ebb04b613f42078415061e0a943878d8505a205740238b8504a6164419d430f9e9a12ac79e40ed88ae18a45dd814d02ee022c22b85fb03d603b431541eb8956366a0bbcc2b08ae18a4390808b1776115c2fd84ab02ee367c3bb8d9b0ec61a343618309026e0c3c2cf84db083e07ac4eb8ed312ee271c4d68b8b0d8321d45cd41eb948e19644514177977604ac0a6c17713b904ae6d580ed825e291a045cfd7177617ec3608fad01da231c49b89d713aa272c4e4890313a2273c800868f011612143938535114e22ac592886508de04ac2be40ed88ae18a46538bbb08ae28e466e86c11f5a17ec0768e0f114e22a445588ad17ea2e5443287a9163a31946118a470276086c15f880b0d1e14c459740ed8e3e3eb43bc82a10ece3d343b182e90d1a07ac0a684ed0e4e229c5ca8b2f01da291a0a6ca2d1f263f82076c4ed14da1c9c132826d00320d6c1ae88a7114226f449988ff12ea255c5fa808b0166224c29a814d01da1ee20f5c9ff12f626c43d881ea8d83115c314872114722eec22b85fb16ba231c49b89d7139625dc4e489dd1206274476989cf200226b436089c704960a4c6da8bf50d92060455b4db58526092c408888f114e2d8c6268c031b6a2be434d82cb19252ade242872714da229c45488ad06b609a45928b9504361ea43cc8ab716c629ba360c7790ece1d8c18283070d823c2a5aecca7177628e422b85fb19ba2d746118a470cb2319415f8e651bea229c45588ad17ea21943d48b1d1f57202c709853197ea16e41ad8b95004e0994136826b126625d44db88930f32092c2428e1502aa14c418c4c6584ca26ba5aec7210ef21d9c3b18305060e1b0418f4a39977605640bbc17713ad0b1651d8a3914522e245068c6516ed05660ac8fab1f7905661888fab11ba28ec4fd8a291712378450689b90d2e12144958bb716ba22d445c8661058a2c944328b8f02b13eae3a28c83190e04bc473894b145e3e5c7d589be9fa314cc7d340e581460a9c25480e497332e641454fcd84ca25d27e5c26512ad3f0e2568b369f7f)) (q (ReplayFast.packedGroup 6 0x1ff61538d588e5f01d4095888b135a272c4e789c9090a271c800871f12b20a5405a872f0dfe110c220802b032e3a8c2e882a51c5a0d644bb8221089206bc383883b0ece1ff4745472f8e3e04ac58d80750256222c38f83570e5e1c1c716822080fb07d438f812b00ea01f4458888b044223a67168cbe91171c7c76086ff16b601a4207859084430ecc1da8221083216466c2876a80fb04ac03e871f095e1c1c65f872f0dfe3a8c2c8472f8e3e0d145ae84d287cb0abc6ac407d83ea1c7c09580750e161c343b387631a0e0d5c24182390b4a308c1848137027a01f415281c11636110c220804f032e222c2e7407d8b4a0b8415883e50886110403e804f0322173c2e88a751db20d6409488a709b633c21f2c4d309b6402445687a911d107d638f812b00ea2a5461c86b90d6e12bc1f28f0b03ea32f21f2c71f0eea1d9c09580750e1a30e42418a950d6e1ae412c8309026e04f4611872f03eb1c7c3ba876700ea2a5435b86b904b230bc0e083e50dfe110c220804f032e2a8c0fa817c87cb04f41f2472f85c234ac15883e50dfe110c220807d009e064455185cf0ba204a4326835909b62fe439743e589a613641f28f0d079d04ae0958fd68e9b10ec24b847b02d61c7c3bb8eb0847b1e3425682ad0e25075656c8cbe825730ac0ea823d00ea04ac25589d3029a1b4e3bb870a82573a1411e84ab03aa19a43bb812a8cd301d4385432986ea107c1d541d586523a5411e878900ea075424b870a83ab08f4194874d177601d461c8789085e167c2cb812104fe019402b805503aa1be437b86690da51d36255823c8a4b2acc65f4329847a01d43c4870c847b0ca474a823d06521de43a643299fae0ca465f8525054e2d3c5528c2a969f274c5a78a2a96bf22b43d48ece954b09dc1948cbf0a4a0a941538e2d047a1c7c03a8aa508763afc7608d02954b309427688e1154a2d7c4ac4aa5984a31947688a47057e229c45488ab115a19642fe8bf510ca1ea410d8b0d1f5514966158cbf047a01d438883290e3e2a944e78a2b145e279432c8e65114e2fd4364817f095e0d141408285186a0b9404d84430a4a134a552c0750e2212bc1948aa513a62d3e4f48e9712ce22b43d48ecf13752a9655280750e22120c1948b4f12b22e845afc02313592d7626c80e707ca3c846fc85248047272c4e389d71da6240c49b88c7052a02d40ab85fd09da3b4453688a706b609a413387d10f322adc06a87ad0496008a5a7c329154a13b476888a7107e2fd465f80750e22120c132844d010e0a140bf86c9137d2a9619489c913be28044ae82bf0cb21ca445687a913be3fac5a789b0952709844ca482984c22562194c23d0e3e01d43ba8a950ece0e8c35c870d10520a84183832890533f5c11e871f0eea1d9c54a80750e1a0a34174868d04b232fc15282a704ee3a1c4148e0e949b31944e34829914e22b45ca87a9051226b44bb8b9b0bfe2742144c265135e34c44ab423d851220a474a86d11d2a293452f823d054a0e4a526ce95105a053411e894b851a0a9c4a58c24905b28cc5148a2b1a6a28d2414c28900ea20a45248e9711422b145d09003149520a641688291fad20b603a8ba090530a240a6815982b23372377cc8713f50a2637788290da20a2413b46d1851a405c5dd8b5c85133f5c41688290dde0a2465f843b051a0a941538c25129627744e889c7135a25dc73c86d10e42134c51cc4991dd9252e66e891589da319457488ad0f5234cc7e5482d90521bbc36a882d04ee3f5c65f82a7129613b46124829905209da416d017147120a637780751052292452590171ffe2e944508ac5160e2e84507482980ea2e84414434580f60a0c14282e5068920a67eb882920264002414c6ef0daa29346d58829118e24dc48a89ca90533ed41328a928ddf32fc03a8ab280f701ec08b80a8851320b43c586ef051209da377c07509b628e43778cbe900f0abc38846ef89b61bbc388828d054e2d72377c9e909b612745ae8967052a26ea144caa5087620b43c5807516be11ec23c8711015e0dd414489dd13a2271c65f828d054a25dc4d685ff05ee06bc63d85e0851332fc552807516be1c4421d847901ce20b43c58f2109b60a94716837f004220a437786ed07d61494092829f1bf605fc403817918a20a2451f8a5f131a17fc5cb428994d2229c4508bf5158a04ec7e682890bfe39625afc49915492a265448282954b1b54416878b09b62d7c4a5ca4d129629345528cdc96bf1b54416878b16be2ec45ddc2a7197d2ec603a871096bf136c526894b09b62d7a526ca4d13912ebe5858dda905b01d43dc882c96bb274c5248a4b145627a47ff8967174a3724698482d89b61b543868af3105924261528cbe905b28e44848a3916ba336c65f82a710592d7e5268a3919ba12bc5524909918e24dc4e589c913ba276c4e889ad1212273a5aeccdb147233745268715154b33547da8b7315262a947718ae90a6622b44af87a9169f0a546984aa593c2232c49d8e7d16752a4e4618933136626bc73e86ca949b281450389f513be14cc771494b918e24dc4a589ca9473274c5248a4b1f323b8c4f4494b93ba276c48ac9d1135a24264e38e7d0ff520b64168cd519ba2dcc65c8b070a663b8c7d488cb127639f2416ca05140e25ec4fa895d1fa2277a3dcce950e99022e1f9808a8e9b01d4386408b87d6) (ReplayFast.packedGroup 6 0x1ecc10183188d5f238451789d711ce24845228a01142627b44b58f971476055c6a488b5117220fc5928865193e11ac135826d0b0230f41bb87991cad18ae38d85a50cd61abc2e743fb823636aa060c0750182217465f40c187f601f439a807d01821e04350811b0c561b444ee478f83363e82315c11b0d4201f406087810f062e3466e863d116a2c943a688bb0f5218ac03a8cbf04ca1e043c189af136e255c7a0897503360a94140873718e21fda3a6c8e1142625ac7cb8ccc8c570fec03e862b0e6b10ec569843b147118ae03e80c10f02238408d8cbf07f61e0c350871b00ea36ac43986d10c5601145848211041a291c6538c4b116a2e5445b8735141e044454e82a518b51cd659287348da323844e789cb13ae25644d689d50a6631645bb462b8d42046c03e80c10f0636ac439878111c22e3462588b5116e22ec59287a90c560adc368874d0f1e1cd639a8f991fea26ea3c7c9e7145226e44b28de1108d1cd644885fd1aee1cd23a6c9e1141626cc4af829512611cd65ca8867005217f45fa8b0d164a0de41bb826504d609b44ab89bd0f321514327821b14dd1b465178a1313da25ac7cb8847137d18ae06086a100fa32fc1fd871b00ea1d04623868709963c541f684d1170a01ec02b8283014e1c1c71683b289970f9c34343fb80ea32fc42e8cbf018201f439a873915021e04350871b00ea0fec0ce85cf0baa1bfc7d08281050e00dc383807b09b20f84609841107650fee65f80c100fa1e043c186a1023601d41fd843b1b5621cc26589d313a2271c4d68e79081225da265cdab10e62e3462588bb0f52291c2658a2b13d2259c7a084091309132e62588b5172a1b4431584cb13cd18ae62588bb0f5222d45ca862b1f951b462658a288c573d0426584091305132e4338375093211e2204c499158d0fee39c8a8109b61e043c18dab07f6274c0cc84ca87f721cc47083fb081232e4313cc4b1172219445a8b95164a336c2998d1b1bee330c2be846b15aa108426a8157171e26ba26ac96712ae25942fe8ec70bb9102647089f913ea277c4ae89ff0a6639345bb43fb945e27b44b58f971c9a2f4a06fc49d0e21030603e80df0e3613fc3138b810e76084c0608c3b08120b7a06fc07d01be18ac03e8075061a1c3438d873b0e7e084c220843b0d42311c3438a9107e20fb45c28057014e0fec61d82a7054a38aa1fdc2ad055638aa06fc07d0c5601f4284807507f632fc15384d501be1c4a1fdc07d1502142426d86a102361c6c03a8cbf09aa1fdc7d084fd15ae23843c783fb099727444eb85fd09950fee1fd8a470c7e36ac62588b5107e35e422643fb87f6281a08dc07d0e3601d43b6870d0d4232fc6a2811a8d4301f4095c3c7197d01f603a812b00fa10ec350816b092e1d3457083750e161c443c48cbf054a34bc6d588730da209947e689c3137e26ec3008fb88da3274c4e389d7135a25dc17b81af0c02226a350cbb11d2a2ec403e843b025601d465f8e2d17e21c1c23d84790d421e4438f888b1d92340c1c18b1b18251a867eb812b00fa2ec45f8870704a61dd421d847b015e32fc15282a7051a1a843688bb08d43309435089c713ba27544d6897705ee06bc5cc8eac8d4333746328cdb09da1a845fccae91b9234ca5f8c07d00ea2b5a5d8c07d04ba04aa350c95b12d21a84805407d80ea01f465f8bb117871e3456c4bbf87ce17325d8c075025632fc03e82a1154a2ec45df8a49142e297c7cd81a30e8e22d459289c3140a28cc2428b8f1ab225ba5dfc075025601f465f82a1154a2ec45df8a0f202a284c50c89b30d2e272c53c88b511662e545718bcb0e4e284432685a509f21edc4be4bbf977e04ac03e8cbf176230941508d5910f52cee0cb8e3290f7238443d89d3139e275c4d689590a661a5c62c874690f7238443d8a2b13763e647fa8ab5167521ee4708a470d2e21ec45a88b910ca09944ab89b70c3214cc3ef4bbf80ea01f465f82a1154a36aa5d8c0750a4a01f25cbc3ef0b992a963bc870c8f2f2f0c585879690f72dd4670407d80fa3f5a27bc4ad172d01f6095807d197e2ec45df807509ee274c4e489cb138e27744eb89ad0d2e0bdc3a488b5172a05bc55287f392ee1ede3008b9a82df271c17b89d70d2e1d244598ae31cd6220c45a8b95120624dc4638c3113aa13d43288c6b0c620b2413482670f6e1ebc3f9879502de0ddc57844f798ca01d4095807d197e2ec45df8bf1154a36ac6128e8516e60994135826d148e230c49988ff12ea1a5c30081fb201621ec32f866109ee1ebc3ca837713652a961528aa497e3337443981fb04ca17225dfc07516b92ef65258a43148a21cc32881fa976301d45d2c7771bc92e5e157871296bb1e246f2407d80fa3f5a552c5a51e5901f603e8e8690373e8c703864880fb04ac03a807d184a206c4e7900113ba043e4e58533090a271c49b88c7135a2db477388b5116622e4734883f164a2b8c43285a51b1230dc235872b1bee27541eb837905921944087481b80ea32fc40d885d895e0a9c388481b91c201d4095807d197e309440d8dab20222dcc31e88b31cd22b8c2d28c309037336c4708aa50b4a199c2e685cf06ca065c69784ed088639a440d885d0d962152552c4ed154a2d3e5748c64954b228456282651f3e2712397c8a105372b145b641f58536334c583407d825607d403e8cbf0e5e))) (q (q (ReplayFast.packedGroup 6 0x2afc3268c470fee0fc41f68dab10e6291c5c68265135e26e45f2832d09560dd47e68ef306bd079603e854b03ca0b4a18fcdbb13cd0b4e5238cdd04ca270c09789b883cb01f42a585490a9a149c6d58265135e24d44e18ee50c9a2d0a0e1c4ed15922b8c59f8ea682b31c7c3b78f7d150204ae1de8b7c8047008c22b40398b4a3502011c0231d0e32fc15084fd0256070c01c89cb1392276c605887b13b900e627e812b038601f42938159142e281451988ef129e297c52b81a3138612143a38931116a2c945ca8ea9171e11ac05c80b712de0ddc0d980390bba18044c64159997204ac0e184fd02b2309466e87fd10f5070e3118ab2825713f4150807d0a4e1c7c0f9855f0ac21de4241812b038631c478589d70c5a0c145f8876502922e9a0e1c2a1154a17ec3bc81f30386079462d8a13142e405434786510e4e2f144538b95165d079630e8cdb19aa291c65384ed090619643938265095e229c4558d2d12ad070e3bc81f3054221641828765045a0ce419984af05a504ae03e85610abe1c7c5d88b81063d043e2768ee280473a1c5a6812b1326272c4e489cf090a271c49b88c700fa149c4d6810f13ae008c4ee869705ee1d3c45a8b25172a346c5c7846b12b20de41bb8039151a25dc30085dc8047043c4eb89ad138e272c03e85270abe15847858217004625dc0f289d1038640043b6839a8387273c4e48485038507960f2876d1a8a2754347864f0d8107964e489cb139e121449b88c71206276c800889317ea20fc59286c91b1211bc235818100da382a011c9c7139e272c4e48485054a008c5d6876d2002070e5e387fd12b1008e4e589c9090a27445e28aed0eda12bc4ed802312b1043e4d689cb1392273c24289c7126e231c03e85270daa0f1c4ed9001178e256458689dd16da39f44e88617021d069645a8b251a3504ae65c8cdb169a01f4611812b111e32fc2988527096212140d2861d0c56291c6d5863f075224c445a88b311722c944418865027635cc2358fef09d62b541bb81c283af25e43c389ae838709b413582650f3a1e544d7882f1c2a079431941a5834a2d3403e8c230256223c65f8531171a248c0648ca7148e17f42098fcd0386135415384a70c9a075c2d985b111a2025c48c44a7894e36aa0ebc4c711cd070e6d5863f15c239e44de41a5969a308c095888f197e31ec152807d019218740cd8b3b0386075c0d2828098f72d3403e8c230256223c523803909ab13546d5488f825601f429385310eda223c4cc89e1142626cc6a2839b14222834347864f0d822f144be488f99b6309c6a2839b178a31945238265126623fc4de89b912ea17f4327868f090a2f445c58377111e22545fa88650cae16ec1368e15002d2f1615286290e1914c603e812b0a4e14c2544cac915c62f145444921890a13b457488a7115620fc592886515b63a9c2268d73067a09b41358e150afa1e540ab87c7012514c666a8cad1852404465c8cdb148e31ec1538d59185631942fe86591da20afc53688a7115622b4490801906ba21943d4853098f712141328c7b135d32b665f8aed090612bc13289af136e186463dc95715d2189e0ab8d28825701f4313812b0a4e335413289af138a18647714627825601f43ba8b0d0c461c341468cd50e3e157c2b087750e8a189c54b831e8c4f0ba43138309045631ec32686f298f731ec643ce651f021c9a63dc8ad0f52099414489b68d8317f43608c4c98f30aac314871296871e24311842f168531c64ea8bd31e15316e5088bd31ec5302e4ed8d5902992fc64ea89cf13b640043288d290e4d2f4e1828ebc97631c7c2af856117023c2a5c3c2ad095e36ca5c0c305152d2166002800910b12a5e3ba86b90ec900e625780390c52325c2b5814302722a5a42cc00710b12c3631184af18712c161f68068831319740c448938cb2224a2b8c5ff0ae12a9e21a8aa695c3193c63c43138f020c4a3c3c6010f0d18fe36a863e8fcb0fec3f24abf8e3238920c7c6bb1b9a16ac38e8de9160a1d8c2b2818e91cb1aec38e87770ec6152c2d585550eca05140c7cafd0bf22394118864b031e0f9c78147b5802a1ed2449c6031b6915c670b889287b3385c1ec42419aee0902031c0630ae12a9e55f845c952312547934a398e8a2e1a218c745086124e62d78f428343006c0d040838e42020a189c4a1062524c61bc8d20924317f46fa421b8bfa086a473c7191e09226e0048dde89d7121427545018a9a14020d6c5ff03590cbe22d832e91171c84780485d89ba3b6a251c4a31b15211e2ab8ee08c7f175c31f43a38e3e0e8a191c3231cbd1df63be8e908fcb084c7a847358b463bda368c42f1dbd1abe38b8aa68d4316a47b6467f8a0a302a31ec71b0cfd189e3b087e4868f0d1c70643fb842624e2154c2a91d5d088e3358d16829f14d408dc14f0af9030634d82230bb901f603a807d0e361a840608de7023632fc315843b093211ec3888ec91c5a0f8417183b4823701d465f885d00ea01f40608cbf0c560fec08d8d130d422384357862713a6273c4e589c712b226b434b853318b23c3a313c8e1171a135431e8f99137622d45928ff489ab23845c68c2319721a5c62588bb0f5222e443288b5116e189c6328cdb164a35cc5ca86970a66346c27584ef198611ac56a837906ee13540ab82650a8a02c44dc85fd04d61fe43ce82430436) (ReplayFast.packedGroup 6 0x28b45088a5105321ab244ec9fb113a28a2593c5f50be208dc36748c19a3228d22eeca0d148226e429985dc83bb1c441ce81dc8bbb2c9c2ee4819941a29046f0846a89fb17d470485f089ef0e041b288c08833105420885f085a717cc20c85f4810713441a983e3177d01f604188190a9601f20f2c2a71555057e3c4862509ed020e40c80830a8e01f2041c819169a01f40418c290a921e3415084fd03ca0b4c0af8b42950b2a144b74baf8c022e2a5d6c8b5164a371a5d3c5a70b5201425c4c9e1135e371c4ad4b818b4e16a40294b7398ae1d2a5a1c9d113a627744eb812f13b52cbe1558f829537267c2e683e7008d10be2178a0e950b259c4b5812f12c90c7e18f89e894c721cc3a4499f8ba208442e6494b938a0d0c4dd481980460ef42ad807c8e63270c4d789bf12ea186440c8730924f1c4406c83b4877b008c03e8527005a0ef424c8f4b124e252c0b7882d1f5a3a5420487110bf618fa4a5c4130059249e016899f0045104e27e8cbe877b008c03e8527005a10ec3908d1309323d2c4cf816f105a3a5420487110bf632fc4a5891d09da104c4688fcf06ea0ef452c8a4117da249a1deceb511662b8c59783bd0299267e74a825c9297292452f898d1386068c7788f9c8f4726844d589a91536267a31fc331129613b446a87271496263c4e288a70c7e1e8a46ac8d50e4d252e524898d138606bc67b491987e61a2248ac2ab0f1618943864409893235d2016c07d0a4e00b40118cbf078e102431180df09321c446d58c251232245413b894b0916256248cca5f146625bc245891596da3f5c45c886511662b8c48c89c713ca26bc4ad8979052e245248ccfd704ee20de2768ce702ae3752204c02d197e008c312840881b7036c4fd46dd8df21bc41168256818713b4061455d89da2644061895688f71cac39482990caa2e22061cbaf17b9017621d847908f624641c18a62805b36ac5a186dd005a00dc011807d0aba1564293843b16da32fc45d87a9155e2e0434b8b7d16e6329c0978be500ba0dd424c847d07d2030c789800b1d4a23442da87051a891b766d58b43005a00dc011807d0aba15642938b6d116a22dc45c88bb172a224443287a9197e2abc5c0849904ba1874146870b0f2218ac5428b73027630940eb83e906ea20dc578860112a63ca424581570b021b7418d43e987660ec41f48068950b1a5c4e48f0b139e271c10b8a84970328ac4f48fff130a3d044b3480784963f3224ec15712a500b66d58023093a2d0c03e852716f232fc59b82a70f221c4438d8aaf0bf62db445a8b9517ea3a1c34b8b7d194e00b409d864f04ca201a016c43b123a10ec34b8b7d194e00b44334b7d938e25dc4e88e7913592de63fe8cbe81bf0a9c06f4b4380462cfe24c8aed197d2cbe74b8a48965b2cdc65f4a8d93be257414a89b082673f2c4ac402d86ea11f405e802d02662302544c25f13552a16463890312ee2564300824b17163d040ab848b09aa1b940ff8a8385f6324a531cd8d14a7136476e84d286970ec41a58eb2906f20dc5bc4923937226f432789be900f26f44d789bf100e25d248cc43b08f211ec1a68d8d09b1239e27685330e962a0c2264817855a3562165c2f706062cac5378a630f3622b40aa82cb102d22c641f844904d2099c6db489d890a279c52089b9147e3784447896490ab1dd4617484f93e229444e1898d0d1e1b021e8c9eb1e3e0f4240cc89d1899142e005850b1502064c80647f38fe6292a3b7c9df13f6280450389ff15c225ea05dca29145e28b45708980812f025c05d808482df05bc4fe405d8726297a01dc6770d0900462d485a71c36004440c884f007621543b7805c9127010c449489b9112270a449c0410d111dbe34786510edd223e2768bc690f701040ce8aa290b32a2445948078496242a3f9c9f314be296452989c5131e2ff431f876f8c021e1c43a8b8a8e9f187c1528f2c8ddf174c00f85ce84c7098c65b457989b60c5418d82b70af22cb43a046339926090e1798243063517762998f0e8073185c01c45318dc2204c18e44d589de054e0a9857c88eb11d454244c7895e129e314880682bb039c0ae44138b623032169c4ab0c3a1c4a0afc07d0a9a152427e82a10f1a152c293841311360b4c4fe8a0f149628dc52489bb148a196475588b511662c945718dc70e52259c15b815f067608ac19a42d389fa0b4a217cc8314190ef613283439fb2270a0b7c6ef140d020e03e854b0106274c4c989c9138e27741de834313b6104c29389cb13ae1a5c3a388b5164a18744d6816f0b4a371c4ac82a7172a3cb43f9441380fa15240f243bd80fa152c4ee89d30a92149c4e883bd0e360f1c27f87810e76275c39f89ad0c9a1a5c3fb82f70d820fc41f68be512ee0dd475b43bd93a6276c0a681e58c460ef2041c07d0a96149c65f81e50686020c4f48a4b14920bc4772874b0c9a22ec3d48413148a2ef42d28d5703360de64c288c513750d0e3c0839a8107104c03e852706f2152c2a48c23197210bc2d28f0911662b8c1328a47135e230c49988ff138609b41358ae91cca39ac6b3861d09ea19343d985cd01061e741ac83b7068510be78488b315c609944d789c30b923992209c07d0a92185c1dec789095610bc3898e2d1c810de603e854b19b90cb625588b083cb3a1465f807d0a96149c0f2871b078e13fc3c0873b0e7e)) (q (ReplayFast.packedGroup 6 0x12ee39f84bb0e7518ee22689f88c43015402c8cc70b5618ba231c00d08c62dfa208c41109b116d651d8a2912ca260c7e4889f13cd16ce51f885b131916c61fd8f328b23176c524454b8c422f8a281c6090b46267a208c411069a294a080c0430786013c08042a98ca222a44438b40849f055c14a80d2840b1b1c30a81b90bee0dd41278a150eca08ec3c9820505522704476847312d913ee0288b5887bb0f741eb857a898318540dc8c830b5e17ca028c5ad0b5e01420cac5a9032a173a25ecae7008e1d0410785ce8977311c6be44818426132a231c0ff14a50eae2d18419182617344498a9a81c3015c1b3405d8b5a16bc02740118022115a018c77b1c3d00765718a691951006e5278a3d0caa296a008c0110036156c247401b802210d41c68011003a1c7c1d582150756004421a84a51eea1844385876d1e921ddc466828d003a1c7c018835906c60cbc529846308be136c00d80ff000a01743638efd05d22bf42fb839501c22abc65f82311fae29a413b88ad0f520a244e8827b12ed006e25284350c223e5400d43ab802210d425286110e163d243bb88cd0e3e157c2b087571e7200c41b183ab1f2a01421d5c4a5086a18444668031065e117c260808518de0c966578cbe834323e44d64031894a10d422e850300d20c9200dc1a106c6006c01883e8834310d422e8503034201a41c083aa88c73b241e78a5300863b0a1d1c1b90bed0d9e38f876b027a294c26c8357869a243a110c0550e3e1dac09e8a5309b2003c2d6834d12010856362859082cb1dd4664411d8b5a1c0206ec6b1152902865fa86c880eb0014004801a80bb059408e812108bd004610a80dd00ea00443ba876d0eee10d438f80a109222aa46c68ec900ba134c26d835704423f5a1abc5a51a490c9647483b484430d541f080371a060d645578221130a28dc13dc60314d908867658c2a8143028425280dd00ea00443ba8777003a10d438f8d4306de0c94692850308c2015c6c285a517023eec31d876a81430d5425280dd00ea00443ba876d0eee007421a871f006e028411083e1099e140c0348d851b95037606e8215997e084625484351c86028c1538d3709520a9c240801f0e21037621a871f003a00443bb876d0eea149c2ad855f0ac21d5c13d8b1b149a3f5c21a8aaf01ba09dc10a89cb135a25647858489197e129448e83570e4e136c108435795c6391210ac4a504ee08547e54355846232fa10ac21502ae26ec4dc89b30bfa122473288a711562fd443285b91ede15f2193c25f12a90c9621a84a51a860dbc692850306a201a41d5427b803a00443bb876d0eea156c2af8cbf04f608c401b8435094a18746a18e410a0601a213dc0a10463129457640a19f5a02841188a4c81433eb40508a4884632abc7c28e8704ee30ac34785fd1f721b044bb8953042b2d7c73240dd9da630ac32c8a46802332fc5e280110942152c3344011997e08c4008821501ba38b465d803684631c7c675855b1cba1d8a10ac71f0ece1d946e585610d863b5206ec4350e3e004448e8aef1e9200746c284a50e1601d42b08761061208c406e821188ba117c1b38fc481bb3cdc28184bd11b601a43228351075a0fec10887c48143295c4278a3e802300442af801d07461c7c1ab402b8e3e0c243b0802a8023004421a871f1daa15843b3802b827a136452983550e0100460158f49002100ae21a871f09f6166c2a58c13099d004638f80110eca00ac2548b2c805710d438f8701064e2bbc00e871f174e1a0c252870b0e1e00ac3148aa7056209ec13e82151e6d0266557813b0d1e3a12008c71f04721d9c2ad801115de12a401580a101321c3c06e8b370e1610d43808351174e1a0c00f8325075a0114034402b8e1610d46ad846100561c22008c4350e3e1c0438f8239064e2bbc3b3855b003a0ce41a88435006e004434184a507d2007c1d68c7108b90c9e38f8435064e1c0219cc4a50c521c2a193c1d50b6900ae21a870b0976118200ec779003a00ac16cc71f0abe2c0a015c71f0ef2007470f8cf71da900763bc801d0abe1ee200ec01d05b20c9c7a48cf71d261de438f8005060a2f4c3b2822d0055075630e8ab8805707547e38462803b33dc3bc84350e3e00742af8b2e803b00ac74482d9064e3d2467b8e930ef21c7c2d8830506721d9c3b280370ab608b41a884a507d2007423145b1800e16c216cc77905b116c60048da5126900ae74485b30b6200ac25281f319690c9e27d84a10a96367c1938dd8965f1d8c20a8ec488c710d423184bb0e131a0c00f446388c61184700870886730aac3bc8305165e09443b38339023e323267bc7790e3e15847114cf18f021c2a670c419069a13f266ec9cb139226b46e3895899a32e244ef4ccd8c9a17347d64cb38d7e192a657c2a7119132b650882991645077615281dc99071b1c0288381121d31ee7e4831498e30fac0344c5b8b461bfc1c38499069611f438880d9006d2ee65dc8746977b302c5de4c57882e106c2f84c29845a08a42f9458b8b1616343854233845e08cc2f945858b0a16243854c0d871e1662605ca051466121450b45dd93ce17745144bed855a23225f2c6910c1d2efe2208443005d18be27e8afd04b617ca307c62f0c1e1d225decf9b1466285c4f889c31cda11aa5d8c0c502ce051a017c02f006217d25a1c3851e2d2b963c18ae48d5b) (ReplayFast.packedGroup 6 0x42400e810101fe168c5df813d19ee08547eb8727114e22b441f87a904420afc65f87fd059e2384557890507a20d6472942218b46273c4e589ad1d4e0d641678506842b28144e489b1140225ec103c2bf118a3724396413d8b4606dc0c8854b0b9e05f41f882070d1104062d18607169229ec07640ff8022115c03e802b0012181c1d585a300461c7c26784d901ce246407d8b97008d0076008807d0e3e0b643bc82148013004422b807d0046002421d8d4a8013115c0048cf70056004403e80230e3e00743b3876305d21ac47d68a4d1a0a09dc557868d01fe3f5c70788a9112213bc20889d081ff18445c18cbe80db184c5c1401d80560044070801108ae00ac0048cf70eea3eb4526806d088600743ac868d00fa1844011871f184a32fc65788e1155e09dc07f83450e0e38b41528fd71862229c45488ab107e2244432844906b20ed420f86e30b06092c24e40ff80ae03145d88147008604841a940e184ee400461284ed19a901b622b802300221c7c004805700fa047452980ff00ba1c0200ec457002201f43088775001233dc02b802b00461c7c3b5806d01c20ba409e86ff0882110c2f98fbf003a136c1a98043049900766128611003a32bc4708037186a3f5c3838c31114e20fc224844d06b2021c1da828705ca01a200ec01d101e32f413282b9132101d614f900c80db015c008807d04420d9a004c37d00ea115c008807d0212008c38f8b030012001c08086ff00d90df603a845702122fba080c00514a63b140028101079d01d622b801100fa0424011871f0ece1dac3ba86c514f60014004800700ea184401781b9098100ae008845700fa008c38f876d180e1d9c58186bb06fa04f401586070b46347431e808307f61eaa015c37d0022115c03e8023180e1aec38f876d0ece2fac01584410886013c2408cbf15020b6c285402b80461c7c22b876d0ece0df467b801100fa301c35d8b03021200aa1bec37d0022115c03e80230e3e1db45818beb0212001467f800700ea03b430881b90bea130637f8ec486fb004422b807d0046301c35d871f0eda2c0c3b385ed14f617a409e870b07220df42818a8101050df6008845706ea008c357871f0eda1d9c03e8c070d7629ec1be85e90e16120c68282e90d1a2fac2608cdb09df099427744818e761cfc2408fc089df26bc4df89b91246255c1308991178a25d462688131e8113064e589d513ae271c4d689d112b2193c05a825f08e2264c4268bc511221046626897685530aa472543e18b4618142f8437d88761c7c0a0813d08222b0a1a6c17b03790b3e2e683ab16a2267c48c8197177e133a128c197177d079e327869503ce2e2c4408a9e805305fc0e7402580520094238890c848f194c12386e081c3185407086ff17c22efa11ac5af036e0b4a0eec24f12b9042622b8023021210ec0088d4b00f9042638f80230022115c03e8efd046a077408486110c410776008807d0d8e1bfc30885f282130164008845700fa1b1c011871f1dfa08d402a81090e6a301c115830505d2294c7dd86110c5e17dc2d7837504a2319413b8611059e3f5c707826104ca22b44ab89910f5234c40ee828d11a10b3e6578cb484a327244e589db135a1d847078cbf114e32bc5928b6512b1076e29a8da683730f847bb406180c230843cd82bb0629056615d879a821300342d685f908820d3476240ed8c0e168c27e4023804615842af8ed48047004438f802308ae01f42d586110b8a076a036c6110c5d00c64e1861915d1008e008871f01da008c03e87791c3d008e2ad80110046156c50a801101da388438f80310ab629842b0855f0a4e0564492894d149e29545188f8714b619442768727114e22ac5fa883f164a219422683dd0af615f4210810900da076c005806b0372262c1028a3d0b461c2427e420586b6180c00b8e58837338843638031060a09440dc82051c4d076e36384fb190501b64a6892511d6175c2fd86150c12262c51e8e5906b6061400b87af00da208c1be846c82b3004450140ed80221c7c07686b902b201f454b87750c1a08d41158afb0bee0e5c5a941598022156c0768527197e0564501826f146228544f78a5b12422762076caaf0ab6115c008807d01da076c2938cbf195e238416784c11f9a180c65344c18022149c22b80ed03b6156c03e8cbf195e238461282cf18de17ec36382a5170613041d1876d08860dd47d68345010a021c63288e1185632b413b84ef1366257c73182eb052a37246d844ef84ca270c15f889a859f17ec4e789c713a22564301815712ee2fc43b68b8283b7115c07681db155d03b6008807d0d8e1c7c30385a30be606ec07641db9f0a004422b807d0ab632fc3348457002201f438f855b0abe15843418cbf04de149c3088caf03b60b3c6328ca704ca24cc47f89b712ea255c0ab84ef16de1db44e18e0f09da34a2277c64f05d218bc7a08051102220540358bf510ca195a167c9cf118e24dc4e389cb13a225dc4d68cdd12b22414327824b109221445928157111e2f1c43687a910c60c7469d84ef0b76080416741db8ab6115c008807d195e1844363852715da0a945c181b907460e740ed876d02fe3eb461585bb10d61e9459088a919ba2e247328fd68ec3273c24289ca8e130dd4235468380223092334ccaf11c1195e32b85bb0b72385433443a38c2a0e8a334c35b002d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22cc5928ae319ba33446e380308ab7285c3f18a1913c2272c4828bf88ab32fe44e544f98c1a2d72218c9af1c7e270a1f0c1bd0bed0e2e6888b8d1fa50c0664789c283bb09940f7828a827b23d450440fd936a0bdc4f140058c1a00140cb8cfd01fa0f84374870b095603f41f086b10c1a001459d85a3001e065c67e86e915e61c2c24186750cce1a3433b831715461934153828d053e17443a78ab309f204f404bc0970602021c03d838b03ba149c2688c9a83bb1d1c45a88b30fa22c945718cd11d0226c40ee89f48717270c7888f9b162e31d2180c287056e309428588b311762b8c3d48e810ab504f622c8dab050e142c15b88b311762b8c3d4813c81fb0dd4180878901f90c062d1860d000a065c2e8815187221c2a07ec005032e33f433a864d0c1a2cec153828d0b462a8c55987750e0e1ba469c829f0b461d3c07e80a51b56117c1438d55056e2db445988bb15c61ea413b813d8e52156a07ec5a30ba21d3c04b80fd130226dc0a88a3281fb238407e8265135e270c78e8956812f0d6452f8a35140e13b409e4005800a18341b2838117aa157a01dc95f14162e744f0402f93e2139c4ef40058b4618343a780970e16157c25284ab07220c0430685a3005e1d3c04b855f06ea1c34146870b09062cd41c5887b156600ec023809b07220e141cb803916a2173413c864d0bda00140de80f9168a10c43808559026a04a439184db0b42158413280fd139d10c62218c9909de10c22f6cc2916a5157e2d1855e812f18342d1874f012e157e6cc83e08ab725bc4c689f11666276a04bc7890efe18342d1802f012e238c380844307161dd45598375195e157a218c561184a10c452f89f30ab628d22afc4ef1932168c4708c250862297c4f98a35138a156e50c82e512e110c65de83679cd22db207ec9cb1392319c4ed40978f121dd43bf838b0b461834017874f15661bf407e80550ab6010c07c8559012e02bc0a181bd0be617d434686ab0dd23cac2e683670722309439184f51ad62d5c14684db0ac2168421888b5164a099468d89ca8ab7168c306887b0bd903f62d1860d005e21ec2ad855f01fa17b633c8685008d157e2f982d30d6a00122adc3e10d6603b207ec60d0b4600bc04d80430dfa1dd43bf838b0e9e17bc2ad82a7037a031c02c8233010a03f41e687230cce19122adc09b0dfa0a0c08c80850ffa031a1c5c60d0b460e2c2ad855f070e13f22f4c265138d168652f89f3186628d44b88d111dd5159e28588b510020a2c1328ffc8ac326dc4d789c51386255c5fc89ac8abf168c3a780550379156e30685a31561156607c8e5488971d2445a88b9107e219422589df13ee25740ab8ea089f3282c4db83e10d6228d430685a309f2260455989e50bea069c35a868d05ee0a4c0de8b3b054e258c05a8b990e9113e661786e909f113d6385878904ed05464b18a0b016a28d44f282f71286244c46c88e113f22d9c40888a7116a09142038c45139e36bc15f84f502a1153e3128ac68a6b297c0d1874687ab1c9c39583d5020e0b3228ec9b70a5a26d2289c62909222b1c65f450b98963f4c3a44503816a12246e844fb830e180c32c837a838f0fac37f8d4282a7138c0a941698b761b840b481fd038e062a277cc69144a28cc26e8a0489b3153c7aa44d387f6145a261ca7101461ce43fb836b08c910665c588af18950f3e5038f7b0edd0c5e20c83ce82a30c5418b823f02a113061c08365075d12760238ae70d0912062b380090ad510be1f9851c83db07b41b68bd4882310bc50c43b98b4618242e643ab8e760fb42d0438d881e106c2cf437d854232421b3cd63094a0dbc37f88f081d3029415384a9128a03a2116c3530b9a08b41cf86f086a717341cf86f8868b0b543c1873c865f1e0439e873b0647144c3fb4309854a1f520edc26904ce11c40ed87f885cb15b42338a27193213845e342e196da2cc480442d980122732167c7570eb2051a15cc71b065d00460048559070e2c9a004c457002201f4004824d8eee37ba0aec19d0b9d042630584f88203197c6d640e780c6300a015c1970ddd008e02d8c6c803b120c662400980221c7c22b807d001216ac5f9801108ae01f400485ab0d76007430385f30e3e008c3b187790056042408081bd02f605d43218b510c9a0d6407389df13c227944f889c71d4e2c2c64340e788ae0074008807d0c0e002435d85ab0be6042408081bd02ea2d441ac871f02f6190c326802b01ce1ff46128fd7027a4044800413d984a23845fd40e788ae0074008807d0c0e002435d8023198e16ac2f98109020206f40ba8b5106b21c7c0bd864314ea19341c68f4f09861d8c3bc8309026e2d8406e802b05c204a40438ca901ce04f480a90011a56336c1308889132d04f622882148203004422b807d00121aec00e871f0b56181c2f981b701ff2efc38040e7907e229c6f98cbc803b004422b8109004601f40048cc70e3e1aec3b18779005603741848b61064616ac30885f3003a3f0426983b9078a110c0bd81750c861a2c0208213181d0076073815d1a2a3142004c71f08ae004403e80090b462fcc008802b01c2004422b807d00561c7c01180dd0012181c084801d020203fc2d18bbf027a19342e781971fae08862e4825f1df104f60118457002201f40848009003a040467b8a4d0022115c03e802b0e3e008c06e80090c0e) (ReplayFast.packedGroup 6 0x2e4a122cc3909061dd4455886515e600ea11fc165021e0a9c4b88c2d12bd08a60b2810f054e0a94027860d156608fc4b8877518721ac42418245114e22ac592886508d615ec1ba841f0bee3d9c11486f6848b043c153860d0e4a013c5598ce6847f0594027860d1566122412289f3135e00243ba86b1016a08fc4f18dd10af6212420f8ae30de2193462e42458912013c0ab857d10c22b8c57489ad047f218c592889882cb1c9408782a7054a013c002860d15661d1411f8337053605941228a0d13ce25944dc8363891239ba14dc2a7051a175c2938533091e35b42ac895e848b0cdc08782a7009e18345598165048a26bc4ab89b302ae122414d857c848b1d140878165066e0a94392823f094a38b4153828d009e13e43068ab3048a30145b688b51172200443283630b561aac2f981a7071607721b1c3c7142223f44b44245914e22844558b25158a2194595895b13c212246fb8c6308e5059619b810f054a1c943a2823f1c5a0a9c14684f90c1a2acc2198ba3091e2af421581430ad209144508165158a24b219bc10f054a1c943a2823f094a13d2144c50312c9091602780050c1a2acc1228a6882cb1d141c588ad0f520a220acc2bd02b1043e1b18caf066e13e45b58165021e3e6c3068ab3009e09dc50c89e11396257c5fc829513650cde27c8165021e0cdc13b42cb94be14b4512410f9ad6059408782cb093228621e3cf1f13d50b2e3068ab3009e35ac5b5810f05960d8c4f08ee313950d8e24c8d6a8597126450b410f995e2dac165860d1ad6120c0b2804f09f22acc08789b70c1a2acc27c804f02ca2dac6b584830596043c4d7860d1566001427c804f02ca2dac6b584830596043c23383c712ad043e233836312de043c4f8436388ce0d8c2ad89f3080a33422adc55b12e2223c503455b9cde1fec42c895c86c7279451a896313f22eb459542cb89f209dc3068d6b09222dac0b2804f09f22acc1658f9b066e28644f089b31a4e0a542ac43378a6636aa165cd6b092239fc306848316d6059402784f915660b2c070833713e627145e3897081c303844b743378c1a2acc0278d6b090639fc19b857d16da22cc5718a4d15d2055c4ac43378c1a2acc14dc29b10bd0b2e50c89e1136600ec57f8b2a849f2bfc73840e193e2043c4e140538b5e017402880531e7103565058a1709c22822027c4f9009e0a945b5860d158e035424880e081ab18340278ac701aa12a427c82a516d60382095c619138503560278855054a2dac27c80050c1a2acc13b80d5135e26cc4e289c30a66186427089b5086a26b477282450601043e52f8f9b18b22caa06ac4f9009e09dc3068ac70906215455985e9066e043c13289cb0a6639ba027c12b1e92136c09582cb09f21834559855b1ad60a3415384f5009e25bc4c689f1138617e406a41cb958a39c206aca5f02ae0bdc7cd8a17162a122405a8b07101a1f3c45a831b01aa20040e5828a809f156c27a8d6b054e183455984f909c218140278c99144e26d4504896101fa1d2c2448c58809f136c095855b09ea18146b58e2d054e2bec3068ab309f20b2c002843508be1174043809f06c6091402785af0c120dd412743db84ca3202127cc2b071636ac7098b070a6622d41ed8b25049e10c44ad848908e5093e709853307b615bc12782bf12b1093e5838533116a0f6c3e8824f086115be2b783db057e384c24489588c1317c437683b2809f10d453f8aad009e3f52302c4db0256156c6b582a70bf3305c04f8e1889eb183427a455b894a04aa1edc74b16e622ec32a87a91ad10b2e2528dc2825713e401884db00121dd42778717025500c6018823f0932370a11fc60d0062037c01b84f91566156c11f84ef0bda0b2c4f98a0712e2122c0ab83db080f2ba44ee43db915621940ff8582859713e427780050c1a037c55982cb1276241c465895b13ce26bc4ef89e3091614b41c3821d13d63c6c08986a5114e228435188b1158a0c0c3df42cb89f213bc30680df059625842968ee312b10b2e30680df120a13e4277800517f226b401b860d059627ec4fb8e730caa27fc1c3821c85970bdc0ab848b00be39c420387491222235c50e894103fe160c430886915c61ea43938af90636198c10f82ca83ff107c5d1405f916a22cc45c88bb107e2b8c43287a908a639ac393857d0b06017c18d83db03fe14b429b85390f5e244473a897e8bdb25bc4f889c3140a297c5128157091614b45e78e70847f156c3068ab309f2001401880df087617b4122823f114e22d453489f11386297c59585271a9508fe7eb883f071617e43028e0f13a2231c4d689dd120624dc4e3897712b2241411f42458b562c6211fc48b114222b456287a9080e3584122823f193e0b2a302cc65120a09942b045f993be25745038a8d17f227222f6c4f901c1101659288b516d90f1e06588e102ae15f442f8ac5078e286459589b2878f055c06588e10afa217c562886115c6218c41f889d178e23fc4618933136227144e18405193e2be44298b06806313e43068ab3195e00c41e382770266326447085ed0bdf272c4e489ad138e273426e8bc68bdb23846328c991972168613289b10abf055c13289c5136a1b2c26e8bce821f09944ac40318c1a2acc27c8caf184a156c018897112b2256c4af896f0a66043a2adc4f904ed00c61c5855b1b5630942998b07116a)) (q (ReplayFast.packedGroup 6 0x287202ec05d0efe1cec39e81270e1a1c2c04580470fee210c10586f90b1e12bc252839704ae00240168701177e00d4158405d8efe1cec39e81270dfe1c2c04580470fee210c10586f90de631dc2c784a5015a0e5c12b8009005a087435986b500ba34fc231408b8efe1c34093804501160fac19586dd185e0b7a0e9c77f0c2e19d4107822d0df61c3439d873d024e082c195804707de0fac60d81d30db9083e107822d845a32fa107c6750c2e1dfc37c86fb0e161cec39e808b024e011c1cf820f1835050e24c8611070e352c20d814285df12646868611070e1e443ab871108fe3d5c05f82b0809724dc481804a85db05c42f040bb939e0bc405d41cd85da0bbc15d8f60835710142f8414f85e22b446698d6080c314a45e3401385260bac125885f0fd2203442e814f0842108c03087ad14de004c0d581cc8f9f0fdc6b847c5865e0fec55f47b992ca184451489b90bd228343dac499070e2bb401b81208e3f0b7438f41258f060b54652812518210fa655f851507f60cba0efc999193a14cc00489aa834b06945bb41098b460a940cd810903be08341f447ab892e1b4a1f4c19b1b2d048609083e908f211fc02b8f248ef7126430e8ba3070e34e420783e8888b1114547461f8f020cbc3bd82dd15cd186e30f8b8286a70a847a342578e76336439e419f8b52067a116c61b0cea3a6c3bf86170e1621ec1a9822d04ad1e4e3d582db05ba2b9c3c947ab8e2e1dc43bd4793987e2dea04dc09b050d1dee39e873f0d0230fa3b9c09b1bfd0576340815c8ec315543b0476f8e2e1db43b387651dea1d8e20d848084b7096c23f44c189820e04034840f199504960928750893b187424e47618aae3b5236fc60715350b9624482e48bd7003c0058fbf0bd6173a305c7810e7517066c08726880717f434c8b0f0dbd092640888a7049239ac3054275852a196424388b511662fd44008b2515c6100c2a28e6b02022b3413382690f36357453782750b811b264b589bf1426139605a84870d5510f64cd8995135626444cc89970a76139c77342738dfe10f421d82718c86192c1f383cc83f310fc21e8dfe83171b243f5818a836b11ac238852911e9062e1258603039d06261568aca804f0d6c1ae8019172a2a7434b8867004e1d1c0b888b3116e1f744418891096e12d46bb807707fe1e743f8882f077e193c4858a9f03d207e2060c1710bfa139427481690f6635743f385bf031609cc06041698bfa062432e8168818305c40c5825f04e203040da47398d2e3842396c9e1132a26bc543895a8def1bdc4cc883d13c11c8e2228f948e3f311c39e46f784be2f1c4ca445f8c522b5a1b8c52d176d0276250837108be348c04e8dfe8a6b14d452446459a02058a2cbc4e11b0231722c3cc511e061912190c3211ec914362d781bb191217ca0a1c47d028611e21b8c50d06e10eb661f8597157e1cec1f68686804300842c383ac89fb315c27e46f18e4e297a377c52d13f11bb65208a290a5a2872374c9b509ba26da371c78315b11b865908ac51ba623d423846b38d6a1acc76a46b19452180c4c046af943a180c4bf4563947e180c4c643a38ac615941c383a31da9186e33a861a8d57374c55a8ddc8d4b3cdc6d142258e8e08943a546a38c3e2a92342c9c51c2226ca341c9c5135e10c41c58e390a1519e6150878d0e2519de29d8b6c88cb187445f836f03aa38b41da85931a86119437f8bfe8ce326fc4dc85fd137519a624b8cf08a2b1c6439f85151821195e6c2876508361d9a32ac2a11595194e55a8cd08c8f25a44de862189122f1a30cc9671496283c4fe89bb0bd228aa225c9671496287c4fe8a2b10e6122c26e844a868b02943384307808204946fd430589220e1c308848f0243325c1f440678eda1c5c150834505aa07cc3b981210956019a090c76d1e99019e03383350ece04846464067860e0c14700833b041a019a306c65918b9008e2a880228c1704043cd46098d1e2eba302c7c108dd17e638e87628bdb377429d8cd687670cb430e83b30e1517a605a8e6d1a350d8e29983628adf371c0e188488ad3129425f43b38e0a16341d9410f854a043a2adca3309de17b22a9c4a9094d148e56287fa81c315b450b896f091203821a4c1270a4508de1c38eb30696003c1a4890f0bea29cc11b855288ef281c2768a5e828711dc0a184fc8ab31c5c3b98345085f311c217452186b61ed43a344f5854a1022239c387174635342078b26885720e464a44078b46332c202cacf0be90f1e0cd85cb006e0ed21bdc9cb03ba200445a8b06866f165c2cf812100c90bce12e8e2d1a050a6e2268a0684eb0bcc12f8267051606ac0c54245928200244a8423f95c62b246e287270892080c08683df0f3e1f2c0388275012508a62998529138a00244da415582aa041c18e41ff9376271434b8e7a81d310cc25480e90422124c72183ef0a41063e1bd8f8a82cb12846bd40dd89f209dc0b2818f0a4e36ac08782a50c1a2acc3ba8c390d6203743b486fb0c8e36143178055072e3d9a0c7c165021e38b4027860d156608a411f818f13e628640ab81ff10c22b8c20341ff83fe15fa0c7c229021e0a9c02784f9000a183455980090eea091414d8a09143a063c6028a2085371834559800509f2013c08782a70452091461c84830d621dd462e864d0de2107c2bd88610fba12d41db8a690e3a) (ReplayFast.packedGroup 6 0x19b42d2804d01f6059403e86070e0213340c986bd1e9e0b4a003c66f04fe29d42d280ab086a01f4303819509a20f2431b8bdf199606442558175000e2d440ad8c0c832b1c842a685490992064e76a81f1196502ae337827f0e4229d426b8ff9111618dc76a819100fa128c0558164832306ec39a40ab8cde09fc6a180aa831f3b5435e8b488287125426c412b84563d6a08ec4e106e104660ba81be822f12dc25a8105067e29f208ac73f0a323042089c4af0c221c4a07fc6111a1e003c05ec0bd1eb903863088d0d16021b4c3b682ee819305143174083854a10d425480a31c860a8c08a8284801b01d4005800d00121e8c004800b031d0036118800c80eb0034252803480a703845194051936e08a44d940359c5e32fa008c2af1191003e0a18b00801b32fc03e8e2f095600246d5807d054a043c005800d04ca27544e789d713a2276c8008691022614cc20489ca801b01f4152810f0016270c09589bf137a26dc4dc8691081226cc11481128017002c5408cbf05b6066415c807d0c22014400585090572017403e8a81197e0b6c008871b001213fc01a800d0e0239247ca800f11c20e2c55783cf1b56014c1ba8f1700d2103c02c83e080a7014c526405180162a0415c807d0e36181c2d18681032a03fa01ac00f0016142427f8a8105ae1e0c421820d1d2a0cec19981371c010046220844300ea064c6ff400b8016003e15c832500f9003602e82b900fa184421d8d4b18b60042005c05d057201f42eb8009001e01ac028800d0f0200d465f838b00160a9471784831b5610245578a4d010602ec1328923118626f41358ca117c902ee4e480a992b2273c4d685e91395020e04189cf1652272a041c265136e2ca44d9407b9b7a3e32005c71b0572017403e800f00a200343c08035197e002422187010016020c24187030e0e23447d9807b15a6149c01b838b18b606e45578dab06ea0f3c51c80530ca5020e01b800905720e2c02e807d0c22316c1a588e106ea0f3c5578a4d1b56014e05d87b900a62ca4570897c806b003c22182b907de01f2006c051001e003415c807d0e361cec04186070b460e6c31e8ae70e1a0c5c01a82b081071c6c39d873f0426003c221830d00a2017415c807d001212ec265868700da34f41f883ed1a1a020a028c71b00a1020e5a18def0ad5003e38d800f00a31e0c5888cbe801f0ae403e811d0e3602a4303800f15ce12f43a085cf0e02094461d400f857201f40548607023a01440c8800f0106315c16984d11f7e045c08c8fb081070ae403e811d1d4a0ae402880a900fa0644303811d0e36032404180fb1daa14340cb8cbe8193014402e82b900fa04740548191001e0824303820f046a238400485270902032409c80fb18c204a439a838b1b5630940438fbf0e962d4467988b4846b017415c807d0c0e002408c873709a2173c064817518c21cd2107c2b900fa0144054811d006a181c1cd82b10e19082603e81d98f0237ba0c8c607023a1c6c6ff8bbf09ae34f4267811909fa315c68e8389032100d602e82b900fa181c38d8009041e00d45df84d71a7a133c08c8c571a3a06463c08480806b181c0c88235036e00d42a58eff072a1b3c61481d8815302a465f411d8b5a16bc6ff40a980ba0ae403e871b06ae02a410483c102390d5e0218c471611082615c807d0e36082408ecdff08820472104c2b9015200dc38d8c8b008e082439f874105060fc41f687050e0e0ed2104c2b9015201f40288c8b008e184438d805d057201f400485af1d4a0d5c1f8860b11c20e2c13b8dab0412015c62b8b8486af0ae403e85af1d4a0d5c1f687370e16384c6f78009071600dc13b8dab09062da459443578e36017415c807d001216bc752860b07ea23841c582771b56082402b840d1709082659383751652384a029ca1112d217a44de405180ba0ae403e80090e36014c3a082d706ae014402183c3187602a46ff85af07820f8c36f820887830a94532420980ba002415c807d06ae01441e083c31bfe16bc59383750e36014c305874105ae3a944708f95099a132402182b7076e0c2c5d88ed5046606ec1048dab0d1a142c2ee88b5116622ec59288830f521d3471e89eb120a0f421abc2b90c2201f2029c05d057201f438d800907ce0144303868704261cfc3828b1f197d0146028835700a60c5a028c4150d9e3cac02a805119c10ae615c84a50cfd0ae615c8cf887df1c6c5ec439f8b022f045c7439784be25ca198c5d7132a25cc4d58d1f05ee39da195ca7709f6229a18fcc691ccd0c4e18f89f0860f1e8c0c7c25f1295061e1638187031d0bc6542897085bf19841648d92841308ec0be820902c109ce0fc86fd03e209ca0bcc4bb085e05e212dc779087e07e437e88471b1e125c2a8877d19ea096a12bca230a5a0cc2116c2e91e5d087622f876d1b55083e2d18387199600d40fc8142841727344e489591ee2264a0e9c4a106261c3a0bcc73d1876095a02ec62300b904ce37789f6824f3dec503405d8efe1c2c252877f0e1a2eec02e411184ca26d206dc25f133501763bf805d0e16120c38687190e361c5c0e984991be2326465f8c2f054200c46158dab01b6293413b81330bde157c088405d8efe017479f8cbe810b02146ff40ad8eca05145ed405d997e1dfc385805d0cfa310454081d307f62bd424c829f060e05e474c408b9b0e))) (q (q (ReplayFast.packedGroup 6 0x1f20e0c52d03810b3611b89ad13b21dc412f899309562bda11bc9d9046e27443c98cbe846f01744eb877113aa08dc60385270aa226b4166850f0b0a17ec6f7862913a625dc3478b9b197e21f40f287c119b90b3611b829b0e2e1dc405685b700ba12ec39f87f703ca0c8425583aa846f01742db87710e2e08dc62382cd09761cfc3fb81e507da12ac1af42cd846e1a342db805d13ae1dc438b83f30a1e0fec4e48b4d132607947028959135a195c15289770c0637bc4e986cd1d762e6c01187671c2621f40f78527090e181211bc9ad0e2e0cbc28342038a6e14ac0a9c2d913b903a624c870f0e22264c03589c713ae274457689770bfe26b40d7829305fe27743b689db1da6062c36081850d36046c0f280e9074e124a08dc009139a26b4149824b118e240c4ac811b139e183445488ad11221ea460180731e8901ae150806a823710cc24c87ab0a2215443bb816b1f5e0e64230859f026a3c4a08bc49915da00dc6868ba30c220e1c1d88121046e1634219816a821b275c34b89770c06092c18888c712061d1c45a88b7117222ec5ca889110ca1ea40d68f310dca054c7a0865d150501ae56581f3029a276a000c9d113b6273c270844906b2370413788c7126e240c39587270406043432683df007e0b342e68821062216a42d383610ffa01ac0008837199e045a082c9c909ce1b5445388a1115620fc59287db10ca3704224835906ba096425b84b500de041418689cf023615ec07b83f7084e1fd43ec430d9e461b4438489ca84b3188c12c89cf1e4612ac4e58c390a76277212cc52d0a52277461689ca820f0c44273826f118e24dc3958727180a198c4ea82cd021a041c226883b0fb612dc293825913ba14ec29689cb1b3a273a177c455032e08d2172c9cd0a4e127a16bc2fb18850b4e34f82f90e910b067698726857314e472d423f959208fc6e040798b5a16bc03c42a381f2021214dc76d0e2e1d920b4c2350e01045e00a8116807b00f40b44297825e39f2148c489073d09fe02e876e84e70d8c17241e78c06079a129c48b09a909462428c668063043c018402d801200b211ac4370469027e04f8dfe81f303e46ff4235887237fa035c06b1bfd08ae14e8d94845325fc273897a805f00bc4f142138706126c23f420f832e07e208dc4dd0235083629d89b4841328945198529142d07c6165853483831d1c7848fe4837f39a475a41b9990a297a062ca3313e2055c4b7408181020312030c48900c1026e04d8cbe82fb08544ef413f920a256c4bc8297135d04e650b8a0913ea1e9c62e409b8c3a026a07dc7770e3a1d9c3b286c30ec1026e07d8ba503720a8414685a50e9e1ff401b80fb0e3a1c0400e8a750cda19ac333864d037e04e41748d85027e120c24c84a5088a3094277809b0b963a3c1d7413f806e193472083c7076a3a7c1ac84ef027e05f42288449010e0a1c15b8fd70e5222b43d48277091625644ab895b12d623144a9417d940a27dc4e4895d13be2b044fc413f89de20fc45387271fad04e6333866d01f606e415081bf0b4a1d3c3fe80370e3a1c0400e8a750cd619340be81390e0e325c0e041398e1607543b284830932309428d84ef0ec6111409f8139013609e413e8128813717441ac8365089237fc41f809b114e0adc3948fd683831c1c3ab8e410aca09ca0bec5a50e9e1ff401b80fb0e3a1c043b38f5f0ed61c1c36186391c820f1c0e0817d03f106e62d2874f0ffa00dc07d871d0e0219b43338e31154a2cec38685cb03f21ddc0df83af069e029c62481b8837f01a420681b99b0a3d7a0ccc5990e0e16720cac98d12f639444bf4177813a29620a7c601180503ee53a80fb06fa03ec335866702561e440ea4133948a274c50f898512ce27a4515824b029d04ae250846481f719ac00e866d0cce19342d2874f01f6171c388870d090604ac168878d050613bc0438fd70e4e229c41f829b09de1c9c4508ac5114e20fc75a844d026504ae3a780fb0e1a0cb43c840fb85420e2c6d58fd701f6049c61284e7144625fc3008a2312fe27344f186970831049e5a389fc81f71c9c1d088ad1a161ea4557869706f2274a052c33b02560cd204eca010d92288a04bc60112fd00763378009024e027400e80a50779007604e8cbf0e42169430385c5003a0a8459d84f71bfd00763378cbf013a02942d287210b8a181c12980090cd6199c0938a750c9a1e4430d8d070e1a1c2c00e828d09ee37fc0cb829f16a20e44665868d0c6e025c13b40ab88ee28d2052c7210b4a10d407d88e302ed027604e8009197e049c53a866d0c9a094c52e89d91462270478c892b11662b8c7408a0306e602942e58fdf015502763358a5a809b069c02689dd08ee281c4b889ab0f2e2862026c09d09da4054299804c813b238439388a7100202740ef853300a2272c4af82fd0522077204ec727115621944508ac5114e013404e87df18bd064e00489a7032334145f6879082ef2a3c6ff4127800e115a07dc4350e420f2c1b486a481573b944f7404d9392265c5038127009902764cc8a191366272c17e804d85822dca003c7210b4a1714337827f0e4216940038dff0882397c1e58c15013a01f430382331965001e0048a750cda013400381971c620a9c150830b015601f405281648157065c39085a50e02181c2868177032a03140c7815b028d0136337872114ea) (ReplayFast.packedGroup 6 0xce01e8033139e128403189c71b3632f2031c03d0106274c18880630e3a08ac7a489d680c7020c01e8f4900c502de7588bd680c7274c4bb89ad035e0c444e8803d010600cc4e780b70182276c6ec828d09421b4c3bb88c713ae3b4c1158a910d8203ec34c82e903ba1ffc4018ae31122018c0a740c18eee1c5c0e940b7810600cc4e781e5197d00ce04180331e9200f2019c03d094a03044ac8033166e32f2019c0c112b2275c05b89c713a627444bb85ff010600244e6803d0eda276c60c89ad0c1a32f40d78293114e0a9c3f680e903a200cc07240c193ae02dc4e389d313a225dc2ff80830012273401e80cb053a04143b689db135a183476981af0181041605b803d13a6020c4eb84a50e1e08ac38e8977138e0a7406589d10bfe00244e689ad056206bc05c89db0c1a3b4c060c18b114e22a40c28b250436140c08d89ca817304542698abe816f020c01e8779094a05e2041c9ad010600f405b89cf09421e2405c86250e260a9428340b9810602dc4e78789007a12844d680c113a625dc0d7862301720414389838b116a097c146880113260a9c0ee4105810602dc4e78789007a128406089cb13ba02e41c58b6d1ba60b9205cc62315bd02de4d680c11396274404189d313ba00f4299810712ee17fc0d780b9172a02dc2f0848908d225641868104817300f44ee8083018212944e58533116a12fc5b640b793a626b40d785ff1396277429988c7126e2c945ca81ad02162e1c0828267017202dc3fc85e08217272c463893703de076a083c4a5135a272c6f58553138e0d8c4ac410593a626b40d789dd138e0e2c5b682931731030601e89d1010627744e989ad018225dc2ff81af0c46124421987110e160a343c5838b01ee17841ba8bd708fa149c0578b9916d903de43f8a8b100a22dc1458ced16d90306248854f197d020e4ee89d313ae053434b89db0182273401e8aef0f02273c20989c713a626b45be80830a2625641b189ca8183274c0a689db13ba275c34b89d10bfa00f407b8483020e273c29680c10e8e1e0c66088b5172a0412060c9dd13a605344ed80f7020e275c34b803d018227744e789d70d2e256424489cb0a262df207bc9dd13a605344ed80f7139e041e4e989d70d2e00f4083810d0f02128438581d30e32042a086c9d302be2df2085c9d713a618a411541078942048a07bc9dd13a605344ed89d70d2e27442fe803d0a5a1d1c45a8b9501ee1e0c66084a5020b31e471d40f793ba14b44e989d70d2e1d1c45a8b25007a27444e380f712b2043428989cb171e26b207bc9d713a6277434b80c1898e2df2035c52d09ba17f439c88b5107e009c224403d935a04944ac807d021627744e989c9139a274407b803d0906121c4e58cbf1b362bb479189c712ee0bfc4eb403d93a601f44e6810b13ba04944e889c912b203dc4638937120632fc01e805d020e276c4e384e7020a1c9c7358acd0cc61ecc3cd88b1116a1a9c5b6850b0a821ef201ec95913ba27244e888c7126e240c4eb85fd0d2e01ac4e3850b05fe22d445b88bb17ea20fc5ca826911221ea454e81b101821134224808f007a3572035c4ab00d5041e1508dec81ef273c26e852d091606044e988c7126e240c07b83030d4e089475a87bf00ba22c44ed88a7020e32fa07bc48b0a5a137445a88b3117222c43ee826910ca1f5c25b8253057203da0c0c9cf138e39345b64125821627744e989d1061a271c09289ad098e097c4bb899305fe037c31189d6824b272c4d689d3139201f44e6810b13ba12bc29d830d138e2cac12f8993054e04944ed805d098e1314557412593ba27444638937029a0a5c31189cf0f121c4a085c07d139a2744092810b0302120c2578499062e12ac4e74317939625644ed89c90352275c166c6230a4906a629484e71d3a18320c0c77902f32bdc65e410b80fa27344e4812513b6139c4e989d1118e24dc48189c7021605e44e78cbd03521dd44eb8ed30dea17f453688a7115222ac456835b17ea2e5444888650f5216ec1168aed12ee3cc412581810d361a644d68293035e2d8c55b88270bc108b624184af093225644e58157167906a64e3870f0e1a120c25784990c4625644e586f502ae14a469441798956375a085c9c700fa27344e4812513b6139c4e989d1126e240c1468179139e12ac3bb870b1be217ec31489d71da61bd44bb8a6d0456092c45388ad06ba0d6c07d8bf50f520ba42dd89ad021609a400b4179824a01f44e689c913a632f4152897713a217fc4e389db0ada139c463893712060a9c4ac89ad091606bc18b8863114e20dc12c86f4824b01f44e9805d0eda1c5c4eb82cd024a06a41158bc502f108ae4e389d50d1e274432789770d8226b20d4c9d5139e01744eb89d10ab2264c0c4820b10821e945e48977055618a45524125824a32f20c4c4af031104964e4807d139a274c4e882cd139e137402e89d70bfa1c5c3b688c7126e240c0928bc51e9a271c4bb895902ae0a74125848b045a2fd441f87ed193e1134224808f01120d6c00b8571045619740d48d5c845b2044431831b045a15f218bc48b053a20fc3f688b1193e11346f1808f0f650b363b682cd0a2a26b412f899306462afa186c2ad170e12bc0a68acb13b50b66254871082bf274c186815f13b61e0438a415f82be12b415782d8861b0abc55542d998fe0532041ccbd0106)) (q (ReplayFast.packedGroup 6 0x24cc46189bf135e255c4d989c301820fa44d889bd090e1a3c5e8826d04d61fe40a58125016604c442841c7980e3f5a0e2c7770956154454887691b5205ac62a839902820cda0cfc001033e0ba41738fed01f631941758fb8833f31940cf8a4703831964732419f857e22b43d48aaf100e0c520c6cca70001062e3bb84ab1b361c5c32b832f00ba1d845ed83ad03b219cc366418789ce2ba20c0c265000105e666a800082bf291c0004153895618a4369414f83f60002095c2af054e04aa0a6c0e5132104ae4ba81871321049629e80b308dd046e273823e822b393c39540e584c2000205fcbbb05b102f60e588a080371c9400d40bb806232fa054c09108fa11e405f80bd09f9024637f8a6703f1006e00d8fad0602099408a404f936239444da404b8a820bec3a5403381220c7a000c9ad000218440258cbf15b2039405481ef1396012c08a89d7009e272401980010f061de43c689db13ba273c0d28d1b13aa21242d58ae303860b02054c04b01ca04540008073893234341c3878d024200dc1558db880970394019800100e6276c02580a913ba0e2c05d85a3070e34e400785f50d1a07e41d0864d0bd502ee08a80bb000102a6025811501ca000405480bb84be045c4c940a980961eac03989db01ca00047bc804f139225644e7848b022a275c019800113aa394c12f835913262f5401b877a8097271c0728959006600044e580a9139e093402789c901ca25644e5848703de045403989db138e0a544eb80330002231c49b890313ba0e2c025827513a2168c7344073938e03944ac804f139200cc05d89cb03de02a424389cf0f0201cc4ee811b0e3214545a687c51325046e08a89d713aa002c34885ed139902ee05d80e5022a00043348499070e23a409040bb81ca271c02787110e1a1e043b689dd093202ea08ac05d13b6000460c80dd1325041e2508dbe809f013c65f40738002239411b404f800232bc0398001020e13e44eb84a1009e0a844e382a512ee143c0608781157e27741c58abb13aa2b844e840738002041c27c84a1009e0a84152828d13b611944bb89c713ae092c2b689590066274476986030dea229c45488ad17ea22443d48f31180601cc1fe83d900660f5c13d410d87fa090c18e8a6f05921e6c1eb85b882170bd40a5831a820f013c15089c71c5a26b4000810713ae017406e89da820f25644e7803300021b540548305139502a61b1806102a5013e4668000806726b428380010066272402784a10152136c2198e43094236fc23281168153000401989c9009e1284717897701521ddc4ee878d138e0e2c3c089db1b7e275c2b684db118e24dc4e5846513a22b8402489d516da19dc29389cd1cbe10d46bd8721123a027a054c0011bde013e4d680a913ae000402785068153041c05489dc820f273c01989c9000200244e684e113b61db407bc4a5198902a605489c70066272400080cb9d2a2332054c9cf0066272407289590152032c4bb40a9939e256436a8001038a00dc18280a881cb0c9400040cb8a2602a64e58363135900ce22380330ada137480089cd000202a46578cbc815300244ee8001001616ac034856d082602a44e340698c2210ec00740338002231c49b8903139e32f427c89d70c2232bc2558cf10da62564717867913b626b409f838b13ba271c27389cd0066272c0f78487009622d413a8801164a27440ee84710b4631ca025c9ad138e0004463893712060b5c169850b0a8629bc3468b67049100e61248a6e80670e1c21d854708f100060198039139201f44e6861d0002139c26e89db1bce273a000c03900fa273406580f7139e041c4318b25000212644e5852919b9000601c89c90196256407b89cf091601f44e6810710c620fc22483591ee2082c43487a910c22b8c5ca87ed13a601a436a80e5138e055c08289dd006618742db87110e162bb41468e2d0eda25dc4d683b113b6000430081af0496090c1ba8dc5040614bc0e7804b05da0b240c64107807201f44e680690daa039407b89cf1392032c4ac848b138e055c08289dd006618744638903045a15f42c187110e1614bc146876d13b6041c422883f0f52229c7358dc5059218cc4d64107807201f44e680f7139e03944e380cb12b2055c4e4848b0afa14a44e58583083e00cc30e820b08920d6417941058a5a2f3c0e040f781ca01a4019861d13a612ac36989dd0d2e32f44d6850b116a2e543db8ac712ed0396019861d01ca03a62558ade81cb3a5401c89c9019625644e7848b00d200cc30e807d139a274c552825d13ba272c64c8d650e71032e5bc803280d300cc01c807d139a27244eb805d04b2276c2738069161a2e1c4ee80838ffa0b82034c0391392256403189cf091601f44e6805d13b6139c01982590c3a01a424c8f4b187206044ee4069935a00e44e4895900c6273c245807d139a01744ed84e70066096430e89cb150e223c041899280c71e246f8404586de2c140348d630baa01140cf4039806600e465e8063094a22fc1b7861d1c5a0ed41d8840b160a01a40e38d6280c732f40958032807300e43ba80ca8073018c4bb89ad1832264c065878b138e0a4c3c489cf07162774019861713a606bc25288bf06de38b4153803907620dec4ea837501ee2bc2065c1d50065020e55989c680c7242445f8032807b169c04f4033806600f460c82311325) (ReplayFast.packedGroup 6 0x5c03b82a5055e38740048aaf04ee175c098832701b612240a280951196034a06dc0090d1a0c9c09584e101b504ae13280611902052a03bc1270132005c0048277018a01e42eb8aaf02621a344668c6900ee04ac263870d11c21d540e781d10a5225840a5c29503b501de0938099002e387400480c504ee175c0988145012a01dc4d7412b8012233463485d70d1a131c47081cf03a2149c29483db0ed5005e0938017025623044f2818b195600020a2c72501322abc09881270d1a19345fe86511f5a27ac66583b90ef20542095c131025600240c089c48257031400b80990262049c04a84e1030227144d787790316000407b870d132226c43cb8d08812b289c4f187790316000407b8d05133631a44fb879712c101de465807713bd005e06280990262005c4c78981001225fc4ba84e100c2254c6578396802f03145578099049602546578017133a28b44db828f0ca2071200bc099012a32bc062822102d6002404a8017013232bc0628aaf025603140b580091672229c41f8c690e4a0264093868d183e168c39a81cb06b230dc10a412b9672229c5fa85d70656180c70b88c9195e04ac4cb899b00ef12140694017818a2abc39280790132049c34688cd029632bc1468fad183e0cac4cd81df125e23ec4d184e10b2e0eec301824b0e4e229c45488a1115a2fd444887db0f52300c25b8e59084601dc0aa8016812b05ac0048311018a1c9403c8099155e04c4093868d027e074c22388cd056209bc0a58fad03ca05143468bab0d2a1a4c04a41e5818a1c9434681270132074c0a58fad062204fc557824b038a26da0a5c14b0e69025612584e109e613c412288d7122226d44b0813d0912025439482c90f5e1eec17a8b6316ce204204ac489114e22b43e887a9012a0b246714145955e051406241dd8912073a0edc009091202d40ab806114422f2c45388ab16ce21946d041d3862204fc0b58009018a2abc634814483a3191c3108651117a034c4b041cf937a01444ab8627179505161258311000230c415f88ad0f5209dc6718c9512ad031609880c50012002c52f40c58d1a049c04c8079018a05ac603871705361db40a2848100b2315c79d85af037a387432b4175980e032414d40c58d1a049c04c807914a223bc49489c3144a082406285b719961cd41ba814b18162814277846b1646212456487dd089212dc25a83d300de0eec1338cb6829712947ba836f046a05d45a840c5955e2944349869500f208245128a330262297c09380991f5a052c46680f70ef20314244896f054e32a2062c9c304be27c4466828d094a111c51f894f125223bc51989a9195e08c4716896f018a26342b1850300c20a44125884910a2138c26f841f10da1f4c3d48095076a0c7410085bc829728944e18a3309de3ae44d48caf031625bc03089f081a714a462e8597114e09a41338b25194211aa04ac2950f661ebc3e487bb029609a404a80d2839717440ba8ce4838f105c6034079813201e40e382ad024e01ca0e3c099024e1a3456e8b010812316a03cc12700f22e820b5c1311b5501e604c868d00f21bfc6a6407980f20264346816b0746352a0b5cbbb05622eec04c868d1a72045a0a9c651040d01e60a98099024e1a340e3816b19d62c0455e848f00f21624246416b824e04c404c868d061205aa0e3c7911a19054e5dd80990262049c3468669043a2c040a98c5a838b10ac00041a38eda1c2a0cfc2070001063605780eb0109062e1508aa482d7316c5804153806e0c12098c131155d050e16b8ab50a89042e14e824b102209240858a6e81a322b43f688010f52074414580d10635027e2d685af013d05062998df70afa1b5c60488a71d0104c63488f84824f184404cc09900010496010812399b6000207fc1a31491029616a80a5050103ee142819d15d60a0a022c36f0c3a12941da83b10816011206bc61116021bfc07f40c198820b6c060403d8b5200f2060cc41033a0a1c620819d0a322b9c22d85d30d4200f2011c9a112e61d144d28601004502ce3f98873014e08a40178127049602cc27389b10f0a27fc17b8b710ca212cc30740b3936a2884802887519bd029e05389af12ea26ec4de85c91c8e1822053c0a71ffe0bdc63e85c303ad029e4398a63074222d43288b9514861edc4c34065996a0002011c9a106622642010c02109561874369402181ca000461380010eee12ac387828d0da617ec0a980fb0166035c3b086c30d8e1ae43ae85550aae008c0c681e51c5a067c66a80c1065e1c7c03280a70e7e30fc0108e350b61029e3fb83fb07550086053802081f712ac09140d78956048c05980fb0472035c0c58cbe81af1ddc255870f051a1b4c2fd8153198a37c40c680d7000103ee0c684ab0eee1d9c38b86d30e1e37c46628153000217ec14680d7833e3352011c0b309561ddc2a8870f0046015c1c1842902860e3423c80d704b60cda011c5510f5612ac3bb802318aa144412d8a9080471eac3088777095602cc092870f0aa203ec76a80230dfa05ac1cc859f01ae3dfc19b40fb9dea050407d41258aa21ae435b86eb1daa167c09b813518aa31b2059ccbf0eee12ac38782a5051a1b4c2fd8d9b031a37c4308819f01660a6c0bc40b38eee12ac65f8d9b0da617ec38782a51be218440f281c5031a0a340cf81c70ec2085c293800100121d7c0c089bb136a)))) (q (q (q (ReplayFast.packedGroup 6 0x2b8c2358727142d013e30e8cbf000e0a8459d825d0026007403b8dab026201f42d1802f1a9e0004203837507223334356804f1386295c502896f142e28cc05a81a4809f011c66d82511845011e4d987e305fa0e82017c78d1bdd00ae511852d145d00760038cbf0b4a18741508b3b003a026c2e785cd033a0db41b282d10132011a00ec61d05422cec6a7840707020e4405383b8800f32fc5bc80131b5604fc003813100020e2c62588b311762b8c3d48a47149a335415f8c6b062a092c4c340078c3a004c5bc80371b56169404780070ef6007400088e100a600bc611401d8b4a00740158096805f13bc64c8366800f1874009808f0b4a2de409f80371b5612ac1c5802f032e173c286864d14ea001c0c7829f00ae056c04e85f5199602341d9847f034e1a340578567137e270c4d78975086238dc027409d8c3a16940cb85cf000e19342e88001065a0e3c0cc852716da22cc5718fd704ca013a017c61d00260e2c0008b79006e12ac059808f065a37942d28dab012e101c1ba8381070e0e1478180d3018a0a1c04e819d008e03e476a86bf0466161c3268e1319aa031c0178265041a3b92063c38b02fa1c9c45086e104ca121c4ab40c58b4a09f43b98a750b9d027601b80b3050e03140ce86fd008e0214063813500aa04a40de84db0b261cd41da868d06b2142c45a88b3107e2b8c5a7809c81a716946d582b704f20d242e885cf071e193453a811f0332149c5b98fd6818b1694143819d1036011c1e385930b2a04a2059c42d06da0ed204eca05142e25bc2438448811f2de4009800100fa36ac09f8fd718ca2abc047898504521a5c805408f849609942f38682811b169420385f5199603b42f586350a021c8a03dcc37090a0d642bd832908d5010e45c8865116a2c9441f8c37090a2b6c275833d011a098a012c61d15ad004e65f861d002618ac00540138ffa187404780130df6168c371861f1b5604c400080370a1604cc45a8b9504ee291c09d81d7004a126409083750bb618047e6402591c2326470982650b42255a009c61d011e36ac00087fd02ba127416e80130ba2173c1ac82870502021c150838b004a1ccc6f2870b090612640bb807b116a20fc2278c22804b18740ae849d05ba004c2e8836505020a841c582870ee6021c2e7864d06b236ac047813100021ff401b861f088a1dec225850b116a22dc5ca8891148e04ec13281d70c1225d2009c61d02ba1274081804302fe004c1b285cd004a1b8c30f861d011e1ff401b809d1b5604c4000813f0165027624c837f024100963268dab0c3a023c09880010ffa00dc39986e31bca1c2c260838b093204cc04e8c651f9a180420c40138c3a0574047819703ee127416e81030ffa1dcc3a8828302c20a3406286fd1bce0c2c1c5817f020636ac00080d3013a238464c807b04ee22d445c8ac5164a219456a8c2319a2009400984dd0221034e01b861d093204843bd83830232147c11d8ed51dde0a8a062c19702fe36ac09880010c3e02cc0fc870081670e2c04e88e1193201ec13b88b5116e22e445d8ac5164a224443287a915aa308c6688025002613742bc824b12fd004e64c8cc30afa00ec0ab8fcd12ae004c4b0408f8b4a1c64111866b103617341a3836d06ca0164703808e8143183405088a68157028c07d40a78cda29d416880998ee61d4204bc7211fba1c0204ac71907d1023e3218649082a0f32011c00100421f54130802280ef023c2238077012a205c6d58aaf011e111c03b800d07ca025c6578ecd0ca200040fd8a92812f01f40598097143d0256512807d195e32a2047c4af011e025404c8a0508ca32a204cc61d011e025411e8dab095e02642328ecd095e2abc30e823d0ca203942328dab001a053c4ca4099955e00344ff89df0ca2053a04ac04d13f1023e6d58aaf001a15b4026808f140a27dc4ff8651023901de6d580770ada137404a8191014e3ae203bc4471b562abc04c87fd015619442738bcb11422b1403b80a7955e12bc2538817014d01de00684b1095e18742d18bed1a9e01dc21e825f0d0902ae3fe8ca88133003430e8a2d14a208f427389eb18fa3a0c16387fd1345025600687fd13523be408e408f80fa32bc0c94077870e11cc59380d918ae084a026c1d5009a205c3c8404d83aa22fc3c882a1055600dc02240178f060a8416a8333067604dc6fe8162801b0034010816a801b01e404c8131024e1a340068a19141600245048017142e301c38b81a30eda341429380ad090612944d9895f090227d402c8c571e7613742d781bd1c3a2e0c37b4017801a01e40988a19024e013400b89b2809b062c6588000802f01e40068a0b026228640048a0909c22abc508865113c2005c0cf897c802f01e40068131155e026426389e1141628640048a0909c228443288725121a234c49f895f02ae0a5400b823113ea2ce44708e53114e22ac456813906b22fd443287a9011e2f542c1803b141a1b6c36c852f0219005e14a8a0b02ae002450484e113320b1c08a82eb000100360988127018a1c9400b8077138a00343c88b831511003603b81310d1a02640628725002e27145fe88f304ee01e42eb82ab119a02ac3788a071f12229c069883f144e113400680870e6a07b440b804c80ef09dc00b80c500f2026455780091c3a01dc1578095135e26d44ab84e103b902560938099018a) (ReplayFast.packedGroup 6 0x12c3d0883100ae2c8c2358b910a42212202bc05f00c214ec27385d906ee015c1df85c1096a19943e188ab10a5020630a8387093602a203fc2ad022501ee15b807080c324940c088fe809f183402740118022184c2d586bb00f605e4004806100ef06044da40618102008430986bb1c3a16ac2f8837500ee00240308051135e26dc4d984e102ae12242be8863164a06d2030c0810c2616ac35d8e1d00ee17c4010806113ca2784281825f109226545718e2f021e27b4306807f13cd01860928081052a008435d8e1d0b5601dc38e84e100c2022c046803b0a4e331c1748ac10001023643487a91d9e0002045c6130be606dc0b488e08103008430986bb1c3a16ac2f8807700f600244af896312ae25bc193896106ea184c717810f09062abc0da884915c618344b2807f873a042203dc5f1038e05d203bc5ab0d763532038c19b0501017e4998265126d011e62b80c880830aac63f4039884214ac2bd402f867e0d82015c01d000e36ac0178791007213bc0208d0d17523f5c189816f105a00ac4a582f1027e0ea417b848b02ae017a020c039005e3264277801d000e36ac023861100820e4a023c039005e3264277801d000e36ac023831302de20b420883a912960d8c45a88b905e220fc5928865095e01ea023c039005e3264277801d000e36ac657855b00831cbc37a4039803a00bc3c880071b5601f43088caf1a1a2abc18580470d1a04c42d58721012e17cc380808102f606ec7a78643031e0f1426684c90d16051c0208166805f2abc0178007195e045c01b801d0c2237bc2558dab00e21a3409885ab0be600e4390809706161c0404081bb1e9e063c17184cd09920ed42ca8146807336ac038869d0d3e04c4346802f000e32bc08b801d0c2215b403b8a4d007225bc0dc89c3142e1394512403980ee16ac2f981a7027e01fc01c88b5116622dc5928ae31122013c32c8e51032a235c35780e680ff2834469893f121a25f44af8a0913661964125860305ee3944068810a807304fc16b8677122203f44da8961027a121c5b388d7128200e203bc9df140a24f4467897b13ea27dc4fd89b100920bdc6e94071805e001c657801d008d013e04589651372371c50640479b5605e409f80010716142c45988bb15c61ea452681c1057e31ea017c56d003a001c6d5807d062605bc0238071009e1d1c45a88b3116e2e5457187dd112200bc4778929129e263451f8a251492158c2c8824b171601ac372865b0cba0fe42128833106a1eec3cd84e901de12da017ce6b020200bc4a38a1d146e260c46e8fc909ce180416f86e50f9e12d2027c16f0d2203fc34b8b47130a287c4a4891b146e1964027802e80e305bc6d5831300fa288c52b84e71dc60002023c047155d01ae0d686a905f221e202bc66310de202a023c00702de36ac00e831300fa15b40238057168e261450f8949123628dc30185410a7e196401788a911222e2c601869f0f7620cc212835d04f5015e0038dab003a0c4c34b812f130618044a582f70e9222d45ca8742808f001c6d58393003b07ac00e402f825e19645a38726803b001c6d5801d0bf6184403e801702de20b4277802b005e18b40238aaf00fa0c441378057128e287451b8983122e237434b8bb90e8e0adc45a88b3116e1d4441f8b9515c61f7444880871abe040425b84b51aa211441ea833f01e1015e03e812f0cb2261450f894912361c9c027c5c111421f6c25b86590e4e228456287470e96089434e812d14de1fbc13d83d306b60efa023c8ef131a28fc52b8a25149203fc0f888b5116622dc5fa883f172a009c3ee88910b6616446af8451096e12d467d818506820ffc0388218805f36ac003801d0c2201f400b816f0bf6011a015c82d0dda00bc01540479f5a20b412b863f0dda00be29682cb025e287a00bc2a10f06062400b82d5014a0a0432280551eb5007600386e305422e843888483095e007403e82f1193210446d5894b171e2c9445a8eb4803b0a8438884af1742007400386e3005e22d441f8b25009e1a34023805383020142023c8b5164a1d342d582a10e22120c6d58053012e000474685f51fae0dd440c846b0cb2011a029c4ef116a2c946d5874d00a6021c3a882b717723f5a029c4ef11662b8c45a883f089a18ec50289f70c1a27ea027c5ab05421c44257848317421b8c2f885f306ea3a3403f8097010e3264277846b089a27d2017c5ab05421c4425784830dc62e846d5802f0d1a17c42f983751d1a01fc04b8087193213bc3a580011ef60bf459189b2805f00bc6d58057000100766d58131000e1b8c00e8bed11c200040298f9b009e22cc02bca7900a1014e4708dab1f5a04c401788b5116622dc45c8b251122219402788ef1252263451f8a57140a294450b8a3312de180c2a28253048e0902027c88315c63eb409882a1058a11ec39382b70532405420e8751153e1ec404382b30d62180c473897a805f1d1c6d5401d80fa32647d6816f105a1044277848511aa28fc52b8a2500d62922003cdab0c3a004c003801d00ee32fc150825d009e00bc5e18c9909de014c470891f116a22cc5928ae30e9a2f2c7f989bc80a7263452b8a0514a225bc5128a171492270c29d8dc717d21e1a017c007197e0a8412e804f0c3a2cec009801d00ee36ac09885a3005e353c27788e11932101c3a38375072222d44598ccd164a)) (q (ReplayFast.packedGroup 6 0x18442578c3900ae013c04080e0809f003c02b84c7009d015e3bc807e809f014c091800f0c2212bc61c8aaf012a0034657800900ee13b402786ff0b5e16b42d1867b01da121445388a1115620fc3ed8865089a3a9c25b885d010e0d64075841f124e0212027cd0500ae014c091800f0c2212bc61c8aaf012a32bc027800900ee13b4223872500aa1b143638ed500d206ac1c08ee90002380c80480d5114212143ed8bb3096e052402f4069801e111c682805700123a6202fc0eb059d015600480550be63a640de405780a6048c0078611095e30e45578095195e002427687250df61d4c2f8800120120dd406a88a7090a212a027c00f001201dc09184ed088e34143ba87790eaa1d645578caf0c22035c263809500a6003402587350bee17cc076867b06ea0e0437f85af114e2284242883f164a1f6c226846d096e021c0c6404b8e463072021c1c3176900c64f689e7014227a2012c8a7114222ac41f87db10ca113425b8b9f1c2a01bc049400f824636ac2768447004a01f403b852d0086012c007800116da3b8c4f089e91196036c4f3400f804a003c16680308097003c01280310c4614940218123004a36ac223807d00ee14b402588e116da13b422388b5116622e441f8b2510ca2b6c668857d02ae017a025cdab088e01f403b852d09da020a021c123001e009402580430302048c0078025009600c424c8bcd027e1c9427685608087048c0078025006236ac223807d00ee3d2c27680710085012e01886231b56111c03e80770a5a13b45c380df05c100c62238725000e00ac1834025801e1c942238025005632fa012c4470175003e0008261001e111c6d58123098e009403e80750b560004034805311c2012c48a803100ad012e027804b1f95013e50989b3141a24ac32c830e809713b402589bf023a26e2025cbad12550096263800f0c52048c6d5844700ee009448a82ab174223840258dab0a5a000462f892b137e26e40d489b28097111c45a88b3164a2b8c027874c804b01dc2638629024636ac276872500862e0c0128790808714b44aa8991132a093c5cf4025824636ac03b852d098e003c314844709da00c456382a509061264012895b135e03ec4f0402589da111c30c802510b239c2012c8c3137226cc06d804a801f048c6d5844709da0f940128915008602d400780770a5a02f44ab89910916055c152807b1765003e007807d000a015a05ec3e509da14b473888b311722b8c4328dc5173e0adc3c78954816b24540918dab088e13b44ad89af132a122c018807d09ea014c05a89e08087048c6d584470086003c03b80719ed609bc2768bdd017a1572021c26f1b56048c276805300e100961f287251b56048c27680430f2200945e2805300ae01c63968bdd01861574450852312bd010e1f28629024636ac39284ed00820aac241849900a601c402181bf09da169446a891f10b23be2021c5b71b5613b455780cf0b4a235448f865100862842038c4470e4a168c0388b55019e03a2038c07117aa0db416840e992aa26642b78990819f16dc276825f12ae26cc02181c302362dd204ac0110251008e0bc878103b212ac678870f0c5202547e182ad00ba008a04ac179012a12ac066c655197d025601081d90f0212ac3878cf10c5218742fd8dab00ba0ac404a800118ca291c1c58f8f02762b847e640b1907e050c05880e501661a7c17c811701de113c06780cd06350136182848f174618442c5402d894a35d2007c61d087600b42d1800e8083187407484bf00820132095c5fd10ee22342ed81b1080603244124129801216ac35d871d0be617c41c2838104e208bc1a640e198b6038202ac0550ed5049e2d2871d0c0e1aec6638ccb15423c0c32088a50c9624e4783411986de129408c41258ca222144538b4109661c9a04dc5a50136173a084c19b0c262b1c08483a516a101865fc85370a7213c42798060823f1a342fc800c823b196474e8726823721840a04119933e17341da811916b61a2208cc5cd076a0ec43368d4680b30afc00040478b4a1c743038bf7008e37a202ac05900aa120208bc17102e6089a08ac4a50dfa1bec30e8d2482270aac35140d59366278450b897d142203540a941118e4226f2086c36f07620ed4205835110123492055c4a9054e02aa056c4a509863d3202dc02104fe1db402e805b1d7602b205bc0b7155102ae05180ab1eb208d2085c7830561040e50e82891371015e4ca899100ae266202dc4811daa016c3b341018202180c46f4101931217fc52240ff833638bc1528bd508b20a1207ec5a50e3a206c2e940ed80361c9a05ac0b501fa2e3c3558b2505ee232c12f80ec81fb286c13989e281f702d413984891ba2232c59280ec809b013400340ed90ae229c45a84b7096a24ac0764061814e0262021c0610085017e02f811a81f3017c0ac40f180c20732077c06100be3572076c05f07a9039e02f806104090396030805f1841036e02f829681b3018402f8be68093017c02440d380c21f82068c0611925000e0308002819301843cc40c780c21e72062c0610f2902ce030805f14dd02a6030805f0f7d029e02f80610f75029602f879e807f017c01f409d80be1eca04cc05f0f5d025e02f8ce8811f018402f81e8811b017c0d9408b8a0a2c241a28d5a80af0d8c4aa404b80be0184498853b09ce38443a58c53044a) (ReplayFast.packedGroup 6 0x644c8883d0a5a08740284019936201f44da800300461ba400a89af0c5226dc008895702ae122c4e1805d17061db40828daa802b26c400189c3055618a46e74011829a005400c87050022028c10880ab136a26e465789bb0c4602b44df82851386252c0bf8021014226da00cc0bf0021005600884a9166e0532008cbbb19762de44dc89b10006270c02e89bf004626dc46187830eda26bc4e28325137601f43388697136a1ba428e81ff098e22d445988b7117625d45fa883f172a009c3ee88910f52092c6af84b9180216fc2288a9d10ce12dc25a8cfb0dca197403781c907f20d040aa88f6801f26e44ab800512ea000c1aa89b0800b00244da8021136e000c4d88f49137e183445687a9135e1c942188ce28007000c0318725088e000c01084ab00ca2bb40154003800600cc0af40038006048c00d8467006632fc002800f001201dc24c8aed03e600544f489af119625e40088601035e279c3fe861d006e04840128375001a27ac2f18b950249005665f800f003612640f9800315da048c00480770a5e14ac019800509da016439588a7115222b441f8b9511221ea400a80190ffa187401b813f02420dd4012800d07a200a44b381571fe100a632882a9077618244ba85e504d20232012c71d0b4a026c10787008033048c276800f001201dc02c872b114e20fc00a88ad0f521fb465f801b093207cc0018aed08ce00cc002802f089a021c00c85b5146e26e47e48983054e180414981af00520a1200cc4ed0e56229c41f8015115222445fa8659020200942bb8019051a3984142401989da1cac4548891114e20fc00a80250cb222b43d484470e4a0c747f886db00221cc200ac019002a1142017c4ed0e5622b43d488a9112215d42b9802513723f244c182930639009632c8101180625d400889848007048c00d8033197e09bc007800900ee13b400080030906122c0f980250cb2198432f8fcb01be00bc3fe86f4805f229c4508bf5107e1f6c58e84b5096e328c07a80a5013a1f2c40f8093005e1142012ccbf001e000c24181f30246122c00084ed004a255c4ad8aed040e254a012c00f001201dc000812309da111c59c88a10fb612dc07980f5194622ac43288a91122229c41f8bf50b2e000c245801b197e09bc06f85fb163a00e401d80250062360c2bf86e701ca087c069403b89da00e41e9842308a2228c3738093043e1f24054403987ee10044514025997e0a9c01240318006048c007800900ee165c1fb8423000213b42238b3911421f6c25b80f301ea328c4538bf50916385c018809901a220ac536833f077e1a5406c4031801e002409184471672229c5fa8e17107e006c0198cbf04de13b416180310f8e024c228833f0b7607f40c18b13018e01e4417862d077d00c670b8a6d0b760cfc0c180c4804b35646534003803632fc0078003093207ca001c0010246006c0198cbf04de0014007800900ee13b401d857b0072108c02188a71152228441f88870fb6114c22484b5096e328c19f80f501e6011c32c802500f218b41df8831000600fa012c4ed11421f6c25a88a7107e112419f8ca308a6009404c882b01b20efa012c4ed11421f6c25b80f5096a229c41f8449067e114c161800310620efc0478a98800716dc27688a10fb612d4453883f08920cfc22987cd000600940c18030808f0cfc1b0881d104220ac053803f077e1a540f086610c61010e000800f001201dc0c38c648077218c430883f15c61f74224872718621bd425a83590c9a0edc07e401b808600ec0918cbf00a60004137801a808700ec091800f001201dc65f803300a613b415384af1ab21bd470988a71156121441f8b2510ca010a01dc00f197e07cc2578cbf001e07cc241818b0246002403b800500662abc000861d007609944dc81a912ad010e6e8844d0afa02bc043814901c500ee4d98a0f11a600445064033997e003c3ba8af300a6188c0c58b0d04de048c000801b89da006c4538b4e8037111c5928e1312423342008c4ed0c1a19642fe80a1114e22a45718a6d02da2e54448821b04d20d6c1ae80030192100c095883101661a3c29783bf0b2d001665f800f000a18440c540058c2203740028011009e111c02b88e100a6003c0048077024613b400d80ed114e22844558bf5107e2c943ed8865089a112466884b700762e7c70a8aaf00de0f74323810301ce254a00dc0090e3a1aec2d58055009617ca002c01100ae003c00484470c0e168c002871d0d76011c093875b00a900160078607197e062c0028011009e111c02b88e100a6048c276801b06b2112441d8ac9107e2c8443088a719a200ec5578e4b0c8d006e39285a3088e238427685d1199a065c39381ab11560dd4432804300750046027844700ae2384029800f001201dc09184ed0c2600442d1811300361cb407480331051006e00281088023003c0088613009e111c02b88e100a6002403b812309da006c02f826f021e062c00680ed0b2e229c45488a1115620fc59288870fb62194229844d0892334425b803b1c2a2abc1ee833f004a01bc32381030f8e1f2c54f80c503c6029202fc00f0022013c223805700a6048c276805f0e5a03b445388ab107e21946778b9f064d017e70e800e80af003c02b86131a1a12641c3809108f21d5c1d14057801e013c01b86111a1a12641c387750241013e0078447195e))) (q (q (ReplayFast.packedGroup 5 0xdc392802300ba0114252836f01820bbc22e4003802a26c400189c300ba003c00380151362000c4e18013135e01740338cbe8027003c4d880030046270c02e89bf001201f400a861d0026068c24c80510051003e4d880030046270c02e89bf001201f40078051002e00a44d740179362000c4e1805d0046005400b81a0801f26e44d88003138601744df800900fa008c374801512ea004424c800f137a00344918019135e19544c88cef10e22f2200cc01512ea00244dd89b10006270c02e89bf0c0200444ab8023136e122c03e86e9136a230c4828157049631342988029112a14bc4d6886503ce0af415d80d10b05003e00489bb002a25d44d88003138601744df86010022255c01189b7091601f437489b511861c64007831102ae04144e280290eda149c297852b1e5e2f6c08f82e904723b5c7a0847f10220dd441f8b95089211342ef835b0112025a007c9b10006270c06689ae8013003c0048015002218445d082b10032017406e89c28033004400780150c2200245d082b100361ed2007c009002218447a580728013002401180031362041c250801b1b360532004c05100321b5400e8009004a26bc00789c30eda00a407b89b0805326d44db801512ea00444ab86e9173e218443487dd0f5226b425b8f41056a338a012c01d004a26c400189c306a632fa012c77901ed007600c80250daa014400a8029003a32fa014c9b7004f26bc4e2801512ea00440148956804b00944e189c5003201444db801512ea00444ab802706a626bc014c38b1f222db2013c9c3002a0044466810b01ed009600c86d50006003c06589b0803300644df401b8046000c4d884a1004227142b689af137e004400a803712ea230c02688cd13660ac423289b9009219dc03b84350b3605941ac809f09720444380400f802a004401b8725000626c400786070b460462007c00313621c94008800f0f2203da00cc05d1386037465f40158022255c00a8019136e2cfc02889b30912006c4df805d021e24544e18991135e0b1c0ab8bb309c201dc0048026803700444ab8019136e2cfc4d980150036270c5728025067208c43b68991004f27144d789ad071607d2012c019136e00444ab80150036270c57289af02ae2cfc4d9848900a2184c46189b116962644036876d135a0e2c4e286cb028622d445b88b911762c9443287a91a362e7c69d8e15187a1ba4072800b063218ac15d80f9016226e200dc6d50036000c4d887250032004401683390556003c3c8401b800626c400a80ff029900660118015000626c42508034802b005411881a0802b00444ab89b100fa000c4da89c3004626dc3748015135e) (ReplayFast.packedGroup 3 0x2e00089c50eda000c252870f0012005400880cd0eda1c5c15880b90cae016a000c003094a00044e180cd0002270c02e89bf004626dc3a2800b0a3a009a005c009137600044e1805d137e1a5c00389b9000600544ba801108261c6c00589af094a19fc1b5808b13220ac423a87110c9a007a000c007001226ec392834300c6001c001800913761c941a189b9002a25d40088957118626dc2b489af027e29ac035800100c23e9a003c011002a00240018007001e00dc30e88bf022a1294020810d056210cc380803d1aa5003e00180090022005401b80210c3a12941b78f49021a340c6bf83eb1c51001e0018011002a)) (q (ReplayFast.packedGroup 2 0x95400089c50012270c003801512ea26e4008800512ad002600089c5004226dc00489bb002a25d400389b90bfe000c00889571186017438b876d137e1294387828d001602dc293800f135e0ac412581570172145c4d6800d12461f9462685310e7e225444b84db10ca1ea462780f11e81003e00184a50199) (ReplayFast.packedGroup 0 0x4570302000c2528001138a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1866955 : (runProg 6 (evenMask 217) (s1866955,get4 s1866955 0) p1866955).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  intro h25 h60 h64 h91 h93 h100 h122 h123
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u89 := (R u25 Z1216 25)
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u57 (R u25 Z2918 25) 57)
  have u59 := (R u57 (R u25 Z2922 25) 57)
  have u61 := (R u57 (R u25 Z2925 25) 57)
  have u49 := (R u57 (R u25 Z2927 25) 57)
  have u41 := (R u57 (R u25 Z2928 25) 57)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1866955 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3575,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u6 Z1074 6),Z4119,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u7 Z1974 7),Z2654⟩,⟨⟨(R u65 Z409 65),Z3801,(R u65 Z409 65),(R u65 Z409 65)⟩,(R (R Z1317 u89 89) u122 122),(R Z2222 u123 123),Z2797⟩,⟨⟨(R (R Z627 u69 69) u93 93),(R Z3950 u91 91),(R (R Z627 u69 69) u93 93),(R (R Z627 u69 69) u93 93)⟩,Z1550,Z2359,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123)⟩,⟨⟨Z849,Z4040,Z849,Z849⟩,(R u100 Z1775 100),(R Z2460 u64 64),Z3302⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3641,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u7 Z1122 7),Z4135,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z2019,(R u100 Z2689 100)⟩,⟨⟨Z460,Z3873,Z460,Z460⟩,Z1414,Z2261,Z2817⟩,⟨⟨(R u70 Z674 70),Z3971,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1616,Z2379,(R u121 Z3148 121)⟩,⟨⟨Z894,Z4057,Z894,Z894⟩,(R u100 Z1837 100),Z2487,Z3328⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3712,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1170,Z4152,Z1170,Z1170⟩,(R u121 Z2107 121),Z2747⟩,⟨⟨Z513,Z3908,Z513,Z513⟩,Z1488,Z2306,Z2846⟩,⟨⟨(R u71 Z729 71),Z3997,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u1 Z1653 1),Z2398,(R Z3209 u122 122)⟩,⟨⟨(R Z949 u91 91),(R (R Z4074 u60 60) u91 91),(R Z949 u91 91),(R Z949 u91 91)⟩,Z1880,(R (R Z2566 u49 49) u58 58),Z3386⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3759,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u57 (R u25 Z1223 25) 57),(R Z2167 u122 122),Z2768⟩,⟨⟨Z575,Z3927,Z575,Z575⟩,(R Z1529 u93 93),Z2332,(R Z2881 u64 64)⟩,⟨⟨Z786,Z4023,Z786,Z786⟩,(R Z1716 u36 36),Z2424,Z3257⟩,⟨⟨Z1008,Z4092,Z1008,Z1008⟩,(R u70 Z1935 70),(R (R Z2618 u49 49) u59 59),Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3603,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u70 Z1095 70),Z4123,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u71 Z1988 71),(R u100 Z2676 100)⟩,⟨⟨Z425,Z3823,Z425,Z425⟩,(R u25 Z1333 25),Z2230,Z2803⟩,⟨⟨(R u6 Z644 6),Z3954,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1581 u91 91) u93 93),Z2363,Z3098⟩,⟨⟨Z863,Z4044,Z863,Z863⟩,Z1786,Z2464,Z3307⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3651,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1142 71),Z4140,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z2042 100),(R u100 Z2693 100)⟩,⟨⟨Z469,Z3877,Z469,Z469⟩,Z1418,Z2265,Z2824⟩,⟨⟨Z682,Z3975,Z682,Z682⟩,Z1623,Z2383,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z902,Z4061,Z902,Z902⟩,(R u100 Z1842 100),(R u121 Z2523 121),Z3339⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3718,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1178,Z4156,Z1178,Z1178⟩,(R (R Z2138 u41 41) u58 58),Z2751⟩,⟨⟨(R Z526 u91 91),(R Z3912 u93 93),(R Z526 u91 91),(R Z526 u91 91)⟩,Z1496,Z2313,Z2853⟩,⟨⟨Z739,Z4003,Z739,Z739⟩,(R u65 Z1675 65),Z2410,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z953,(R Z4079 u93 93),Z953,Z953⟩,Z1892,Z2583,Z3415⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3764,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 (R u25 Z1232 25) 57),Z2179,Z2783⟩,⟨⟨Z579,Z3932,Z579,Z579⟩,Z1534,Z2336,Z2887⟩,⟨⟨(R u1 Z795 1),Z4027,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1727,Z2432,(R Z3262 u123 123)⟩,⟨⟨Z1022,Z4096,Z1022,Z1022⟩,(R u70 Z1944 70),Z2626,Z3508⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3616,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u70 Z1102 70),Z4127,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u71 Z1997 71),(R u100 Z2681 100)⟩,⟨⟨Z437,Z3829,Z437,Z437⟩,Z1378,Z2252,Z2808⟩,⟨⟨(R u6 Z653 6),Z3961,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1587,Z2368,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z875,(R Z4048 u91 91),Z875,Z875⟩,(R u100 Z1827 100),Z2474,Z3314⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3670,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1150 71),(R Z4144 u60 60),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z2061,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z478,Z3881,Z478,Z478⟩,(R Z1422 u91 91),Z2276,Z2837⟩,⟨⟨Z709,Z3984,Z709,Z709⟩,Z1634,Z2387,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z913,(R Z4066 u91 91),Z913,Z913⟩,(R u100 Z1849 100),(R u121 Z2531 121),Z3373⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3724,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1194,Z4160,Z1194,Z1194⟩,(R (R Z2142 u41 41) u58 58),Z2755⟩,⟨⟨Z532,Z3918,Z532,Z532⟩,Z1518,Z2324,Z2857⟩,⟨⟨Z751,Z4013,Z751,Z751⟩,(R u65 Z1682 65),Z2414,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z976,(R Z4083 u93 93),Z976,Z976⟩,Z1905,(R Z2591 u122 122),Z3434⟩⟩,⟨⟨⟨(R u25 (R u1 Z376 1) 25),Z3780,(R u25 (R u1 Z376 1) 25),(R u25 (R u1 Z376 1) 25)⟩,(R u25 Z1271 25),(R (R Z2194 u41 41) u59 59),Z2787⟩,⟨⟨Z590,Z3936,Z590,Z590⟩,Z1538,Z2343,Z2906⟩,⟨⟨(R u25 (R u1 Z806 1) 25),Z4031,(R u25 (R u1 Z806 1) 25),(R u25 (R u1 Z806 1) 25)⟩,Z1736,Z2437,Z3293⟩,⟨⟨Z1043,Z4100,Z1043,Z1043⟩,(R u70 Z1950 70),(R Z2641 u123 123),Z3521⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3620,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u7 Z1113 7),Z4131,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u71 Z2003 71),(R u100 Z2685 100)⟩,⟨⟨Z451,Z3854,Z451,Z451⟩,Z1386,(R u100 Z2257 100),Z2812⟩,⟨⟨(R u70 Z667 70),Z3966,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1611 u64 64),Z2374,(R u121 Z3136 121)⟩,⟨⟨Z882,Z4053,Z882,Z882⟩,(R u100 Z1831 100),Z2483,Z3319⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3696,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u71 Z1156 71),Z4148,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u121 Z2100 121),Z2730⟩,⟨⟨Z493,Z3885,Z493,Z493⟩,Z1482,(R (R Z2302 u41 41) u61 61),Z2841⟩,⟨⟨(R u71 Z721 71),(R Z3988 u93 93),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1638,Z2392,Z3200⟩,⟨⟨Z931,(R Z4070 u91 91),Z931,Z931⟩,Z1860,(R (R Z2562 u49 49) u58 58),Z3380⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3739,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1212,Z4164,Z1212,Z1212⟩,Z2158,Z2764⟩,⟨⟨Z561,Z3923,Z561,Z561⟩,Z1523,Z2328,Z2865⟩,⟨⟨Z760,(R Z4018 u93 93),Z760,Z760⟩,Z1693,Z2419,Z3246⟩,⟨⟨Z1000,(R (R Z4087 u60 60) u93 93),Z1000,Z1000⟩,(R u6 Z1920 6),Z2600,Z3446⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3787,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1306,(R Z2217 u123 123),Z2792⟩,⟨⟨Z607,Z3946,Z607,Z607⟩,Z1543,Z2351,Z2911⟩,⟨⟨(R u65 Z828 65),Z4035,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1763,Z2450,Z3297⟩,⟨⟨(R u6 Z1060 6),Z4115,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u7 Z1965 7),(R Z2646 u123 123),Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3577,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u6 Z1077 6),(R Z4120 u60 60),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u7 Z1976 7),Z2660⟩,⟨⟨(R u65 Z412 65),Z3803,(R u65 Z412 65),(R u65 Z412 65)⟩,(R (R Z1318 u89 89) u122 122),Z2223,Z2800⟩,⟨⟨Z633,(R Z3951 u93 93),Z633,Z633⟩,Z1553,Z2360,Z3095⟩,⟨⟨Z852,Z4041,Z852,Z852⟩,(R u100 Z1777 100),(R Z2461 u64 64),Z3303⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3642,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1127 7),Z4136,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z2025,(R u100 Z2690 100)⟩,⟨⟨Z463,Z3874,Z463,Z463⟩,Z1415,Z2262,Z2820⟩,⟨⟨(R u70 Z676 70),Z3972,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1618,Z2380,(R Z3155 u93 93)⟩,⟨⟨Z895,Z4058,Z895,Z895⟩,(R u100 Z1839 100),(R u121 Z2516 121),Z3333⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3713,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1172,Z4153,Z1172,Z1172⟩,(R u121 Z2109 121),Z2748⟩,⟨⟨(R Z521 u91 91),(R Z3909 u91 91),(R Z521 u91 91),(R Z521 u91 91)⟩,Z1490,Z2307,Z2847⟩,⟨⟨(R u71 Z730 71),Z3999,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1661 u41 41) u49 49),Z2399,(R Z3210 u122 122)⟩,⟨⟨(R Z950 u91 91),(R Z4075 u91 91),(R Z950 u91 91),(R Z950 u91 91)⟩,Z1883,Z2570,Z3388⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3760,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u57 (R u25 Z1225 25) 57),(R Z2168 u122 122),Z2770⟩,⟨⟨Z576,Z3928,Z576,Z576⟩,(R Z1530 u93 93),Z2333,(R Z2883 u64 64)⟩,⟨⟨Z787,Z4024,Z787,Z787⟩,(R u100 Z1721 100),Z2425,(R Z3258 u123 123)⟩,⟨⟨Z1011,Z4093,Z1011,Z1011⟩,(R u70 Z1938 70),(R Z2619 u59 59),Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3613,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u70 Z1097 70),Z4124,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u71 Z1991 71),Z2677⟩,⟨⟨Z428,Z3826,Z428,Z428⟩,(R Z1347 u59 59),Z2236,Z2805⟩,⟨⟨(R u6 Z647 6),Z3958,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1582 u91 91) u93 93),Z2365,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z866,(R Z4045 u60 60),Z866,Z866⟩,Z1789,Z2466,Z3308⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3661,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1144 71),Z4141,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z2043 100),Z2695⟩,⟨⟨Z471,Z3878,Z471,Z471⟩,Z1419,(R u100 Z2266 100),Z2833⟩,⟨⟨(R u7 Z691 7),Z3976,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1624,Z2384,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z903,Z4062,Z903,Z903⟩,(R u100 Z1846 100),(R u121 Z2525 121),Z3341⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3719,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1181,Z4157,Z1181,Z1181⟩,(R Z2139 u41 41),Z2752⟩,⟨⟨Z527,Z3913,Z527,Z527⟩,Z1497,Z2316,Z2854⟩,⟨⟨Z745,Z4007,Z745,Z745⟩,(R u65 Z1676 65),Z2411,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z957,(R Z4080 u93 93),Z957,Z957⟩,Z1895,Z2586,Z3417⟩⟩,⟨⟨⟨Z368,Z3775,Z368,Z368⟩,(R u57 (R u25 Z1234 25) 57),(R (R Z2191 u41 41) u59 59),Z2784⟩,⟨⟨Z580,(R Z3933 u60 60),Z580,Z580⟩,Z1535,Z2340,Z2891⟩,⟨⟨(R u1 Z798 1),Z4028,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u100 Z1730 100),Z2433,(R Z3263 u123 123)⟩,⟨⟨(R Z1025 u5 5),Z4097,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u70 Z1946 70),Z2627,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3617,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u70 Z1103 70),Z4128,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u71 Z1999 71),Z2682⟩,⟨⟨Z442,Z3830,Z442,Z442⟩,Z1380,Z2253,Z2809⟩,⟨⟨Z656,Z3963,Z656,Z656⟩,Z1589,Z2369,(R Z3103 u123 123)⟩,⟨⟨Z876,(R Z4049 u93 93),Z876,Z876⟩,(R u100 Z1828 100),Z2475,Z3316⟩⟩,⟨⟨⟨Z141,Z3689,Z141,Z141⟩,⟨(R u71 Z1152 71),Z4145,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u121 Z2093 121),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨Z481,Z3882,Z481,Z481⟩,Z1430,Z2278,Z2838⟩,⟨⟨(R u71 Z714 71),(R Z3985 u91 91),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1635,Z2388,Z3186⟩,⟨⟨Z916,(R Z4067 u91 91),Z916,Z916⟩,(R u100 Z1850 100),(R u121 Z2532 121),Z3375⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3733,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1200,Z4161,Z1200,Z1200⟩,(R Z2143 u58 58),Z2757⟩,⟨⟨Z550,Z3919,Z550,Z550⟩,Z1519,Z2325,Z2858⟩,⟨⟨Z752,Z4015,Z752,Z752⟩,(R u65 Z1684 65),Z2415,Z3239⟩,⟨⟨Z988,(R Z4084 u93 93),Z988,Z988⟩,(R u6 Z1912 6),(R Z2592 u122 122),Z3439⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3783,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u25 Z1274 25),(R Z2195 u59 59),Z2788⟩,⟨⟨Z596,Z3937,Z596,Z596⟩,Z1539,Z2345,Z2907⟩,⟨⟨(R u25 (R u1 Z809 1) 25),Z4032,(R u25 (R u1 Z809 1) 25),(R u25 (R u1 Z809 1) 25)⟩,Z1744,Z2440,Z3294⟩,⟨⟨(R (R Z1051 u69 69) u93 93),Z4101,(R (R Z1051 u69 69) u93 93),(R (R Z1051 u69 69) u93 93)⟩,(R u70 Z1951 70),(R Z2642 u123 123),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3623,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u7 Z1116 7),Z4132,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u71 Z2004 71),Z2686⟩,⟨⟨Z453,Z3861,Z453,Z453⟩,Z1387,(R u100 Z2258 100),Z2813⟩,⟨⟨(R u70 Z668 70),Z3967,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1612 u64 64),Z2376,(R u121 Z3137 121)⟩,⟨⟨Z886,Z4054,Z886,Z886⟩,(R u100 Z1833 100),Z2484,Z3320⟩⟩,⟨⟨⟨Z188,Z3707,Z188,Z188⟩,⟨Z1158,Z4149,Z1158,Z1158⟩,(R u121 Z2102 121),Z2738⟩,⟨⟨Z501,Z3886,Z501,Z501⟩,Z1483,Z2303,Z2843⟩,⟨⟨(R u71 Z723 71),Z3989,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1639,Z2394,(R Z3205 u122 122)⟩,⟨⟨Z937,(R Z4071 u91 91),Z937,Z937⟩,Z1869,(R (R Z2563 u49 49) u58 58),Z3382⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3746,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1213,(R Z4165 u60 60),Z1213,Z1213⟩,Z2161,Z2765⟩,⟨⟨Z566,Z3924,Z566,Z566⟩,Z1525,Z2329,Z2869⟩,⟨⟨Z769,Z4019,Z769,Z769⟩,Z1701,Z2420,Z3247⟩,⟨⟨Z1001,(R Z4088 u93 93),Z1001,Z1001⟩,(R u6 Z1921 6),(R (R Z2615 u49 49) u59 59),Z3456⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3789,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1307,(R Z2219 u123 123),Z2793⟩,⟨⟨Z610,Z3947,Z610,Z610⟩,Z1544,Z2356,(R u121 Z2939 121)⟩,⟨⟨(R u65 Z830 65),Z4037,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1768 u36 36),(R Z2456 u64 64),Z3299⟩,⟨⟨(R u6 Z1063 6),Z4116,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u7 Z1967 7),Z2647,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3579,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u70 Z1089 70),Z4121,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u7 Z1977 7),Z2674⟩,⟨⟨(R Z417 u89 89),Z3805,(R Z417 u89 89),(R Z417 u89 89)⟩,(R (R Z1319 u89 89) u122 122),Z2224,Z2801⟩,⟨⟨(R u6 Z638 6),(R Z3952 u93 93),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1569,Z2361,Z3096⟩,⟨⟨Z858,Z4042,Z858,Z858⟩,(R u100 Z1778 100),Z2462,Z3304⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3644,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1130 7),Z4138,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z2033 u36 36),Z2691⟩,⟨⟨Z466,Z3875,Z466,Z466⟩,Z1416,(R u100 Z2263 100),Z2821⟩,⟨⟨(R u70 Z677 70),(R Z3973 u60 60),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1619,Z2381,Z3158⟩,⟨⟨Z897,Z4059,Z897,Z897⟩,(R u100 Z1840 100),(R u121 Z2519 121),Z3335⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3715,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1174,Z4154,Z1174,Z1174⟩,Z2112,Z2749⟩,⟨⟨(R Z524 u91 91),(R Z3910 u91 91),(R Z524 u91 91),(R Z524 u91 91)⟩,Z1491,Z2310,Z2849⟩,⟨⟨(R u71 Z732 71),Z4000,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u65 Z1670 65),Z2401,Z3211⟩,⟨⟨Z951,(R Z4076 u91 91),Z951,Z951⟩,Z1886,Z2579,Z3390⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3762,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u57 (R u25 Z1229 25) 57),(R Z2169 u122 122),Z2771⟩,⟨⟨Z577,Z3930,Z577,Z577⟩,(R Z1531 u93 93),Z2334,(R Z2884 u64 64)⟩,⟨⟨Z789,Z4025,Z789,Z789⟩,(R u100 Z1722 100),Z2427,(R Z3259 u123 123)⟩,⟨⟨Z1013,Z4094,Z1013,Z1013⟩,(R u70 Z1940 70),(R (R Z2620 u49 49) u59 59),Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3614,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u70 Z1099 70),Z4125,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u71 Z1993 71),Z2678⟩,⟨⟨Z431,Z3827,Z431,Z431⟩,Z1375,Z2250,Z2806⟩,⟨⟨(R u6 Z650 6),Z3959,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1583 u91 91) u93 93),Z2366,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z870,Z4046,Z870,Z870⟩,Z1798,Z2469,Z3309⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3663,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1146 71),Z4142,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z2048 100),Z2700⟩,⟨⟨Z473,Z3879,Z473,Z473⟩,Z1420,Z2268,Z2834⟩,⟨⟨(R u7 Z700 7),Z3978,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1625,Z2385,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z905,(R (R Z4063 u91 91) u93 93),Z905,Z905⟩,(R u100 Z1847 100),(R u121 Z2528 121),Z3352⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3721,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1184,Z4158,Z1184,Z1184⟩,(R (R Z2140 u41 41) u58 58),Z2753⟩,⟨⟨Z528,Z3914,Z528,Z528⟩,Z1502,Z2320,Z2855⟩,⟨⟨Z746,(R Z4009 u60 60),Z746,Z746⟩,(R u65 Z1679 65),Z2412,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z972,(R Z4081 u93 93),Z972,Z972⟩,(R Z1900 u69 69),(R Z2588 u122 122),Z3420⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3776,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 (R u25 Z1235 25) 57),(R Z2192 u41 41),Z2785⟩,⟨⟨Z583,(R Z3934 u60 60),Z583,Z583⟩,Z1536,Z2341,Z2893⟩,⟨⟨(R u25 (R u1 Z800 1) 25),(R Z4029 u60 60),(R u25 (R u1 Z800 1) 25),(R u25 (R u1 Z800 1) 25)⟩,(R u100 Z1731 100),Z2435,Z3291⟩,⟨⟨Z1034,Z4098,Z1034,Z1034⟩,(R u70 Z1947 70),Z2632,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3618,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1105,(R Z4129 u60 60),Z1105,Z1105⟩,(R u71 Z2000 71),(R u100 Z2683 100)⟩,⟨⟨Z446,Z3831,Z446,Z446⟩,Z1381,(R u100 Z2254 100),Z2810⟩,⟨⟨(R u70 Z661 70),Z3964,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1609 u64 64),Z2371,(R Z3104 u122 122)⟩,⟨⟨Z878,Z4050,Z878,Z878⟩,(R u100 Z1829 100),Z2481,Z3317⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3690,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u71 Z1153 71),Z4146,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u121 Z2096 121),Z2728⟩,⟨⟨Z484,Z3883,Z484,Z484⟩,Z1431,(R (R Z2297 u41 41) u61 61),Z2839⟩,⟨⟨(R u71 Z717 71),(R Z3986 u91 91),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1636,Z2389,Z3198⟩,⟨⟨Z919,(R Z4068 u91 91),Z919,Z919⟩,(R u100 Z1851 100),Z2537,Z3376⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3735,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1204,(R Z4162 u60 60),Z1204,Z1204⟩,Z2150,Z2758⟩,⟨⟨Z552,Z3920,Z552,Z552⟩,Z1520,Z2326,Z2859⟩,⟨⟨Z755,Z4016,Z755,Z755⟩,(R u65 Z1685 65),Z2416,Z3241⟩,⟨⟨Z994,(R Z4085 u93 93),Z994,Z994⟩,(R u6 Z1915 6),(R Z2593 u122 122),Z3441⟩⟩,⟨⟨⟨(R u25 (R u1 Z382 1) 25),Z3784,(R u25 (R u1 Z382 1) 25),(R u25 (R u1 Z382 1) 25)⟩,(R u25 Z1275 25),(R (R Z2196 u41 41) u59 59),Z2790⟩,⟨⟨Z599,Z3938,Z599,Z599⟩,Z1540,Z2346,Z2909⟩,⟨⟨(R u65 Z821 65),(R Z4033 u91 91),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1746,Z2442,Z3295⟩,⟨⟨(R (R Z1054 u69 69) u93 93),Z4113,(R (R Z1054 u69 69) u93 93),(R (R Z1054 u69 69) u93 93)⟩,Z1952,(R Z2644 u123 123),Z3540⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3632,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u7 Z1118 7),Z4133,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z2005,(R u100 Z2687 100)⟩,⟨⟨Z454,Z3866,Z454,Z454⟩,Z1392,Z2259,Z2814⟩,⟨⟨(R u70 Z670 70),Z3968,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1613 u64 64),Z2377,(R u121 Z3142 121)⟩,⟨⟨Z889,Z4055,Z889,Z889⟩,(R u100 Z1834 100),Z2485,Z3321⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3708,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1163,(R Z4150 u60 60),Z1163,Z1163⟩,(R u121 Z2104 121),Z2742⟩,⟨⟨Z504,Z3903,Z504,Z504⟩,Z1484,Z2304,Z2844⟩,⟨⟨(R u71 Z726 71),Z3993,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u1 Z1644 1),Z2395,(R Z3206 u122 122)⟩,⟨⟨(R Z945 u91 91),(R Z4072 u91 91),(R Z945 u91 91),(R Z945 u91 91)⟩,(R Z1874 u5 5),(R Z2564 u49 49),Z3384⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3756,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1215,(R Z4166 u60 60),Z1215,Z1215⟩,(R Z2164 u122 122),Z2766⟩,⟨⟨Z567,Z3925,Z567,Z567⟩,Z1526,Z2330,Z2878⟩,⟨⟨Z781,Z4021,Z781,Z781⟩,Z1710,Z2421,Z3251⟩,⟨⟨Z1002,(R Z4089 u93 93),Z1002,Z1002⟩,(R u6 Z1923 6),(R (R Z2616 u49 49) u59 59),Z3460⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3791,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1309,(R Z2220 u123 123),Z2794⟩,⟨⟨Z613,Z3948,Z613,Z613⟩,Z1547,Z2357,(R u121 Z2940 121)⟩,⟨⟨(R Z840 u89 89),Z4038,(R Z840 u89 89),(R Z840 u89 89)⟩,(R Z1769 u36 36),(R Z2458 u64 64),Z3300⟩,⟨⟨(R u6 Z1069 6),Z4117,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u7 Z1968 7),Z2648,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3602,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u70 Z1093 70),Z4122,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u7 Z1978 7),Z2675⟩,⟨⟨Z421,Z3806,Z421,Z421⟩,(R (R Z1320 u89 89) u122 122),Z2227,Z2802⟩,⟨⟨(R u6 Z641 6),Z3953,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1570,Z2362,Z3097⟩,⟨⟨Z860,Z4043,Z860,Z860⟩,(R u100 Z1780 100),Z2463,Z3306⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3645,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1132,Z4139,Z1132,Z1132⟩,(R Z2034 u36 36),(R u100 Z2692 100)⟩,⟨⟨Z468,Z3876,Z468,Z468⟩,Z1417,(R u100 Z2264 100),Z2823⟩,⟨⟨(R u70 Z679 70),(R Z3974 u60 60),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1620,Z2382,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z898,(R Z4060 u60 60),Z898,Z898⟩,(R u100 Z1841 100),(R u121 Z2522 121),Z3337⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3716,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1176,(R Z4155 u60 60),Z1176,Z1176⟩,Z2117,Z2750⟩,⟨⟨(R Z525 u91 91),(R Z3911 u93 93),(R Z525 u91 91),(R Z525 u91 91)⟩,Z1494,Z2311,Z2850⟩,⟨⟨Z735,Z4001,Z735,Z735⟩,(R u65 Z1673 65),Z2409,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z952,(R Z4077 u93 93),Z952,Z952⟩,Z1889,Z2580,Z3412⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3763,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u57 (R u25 Z1231 25) 57),Z2170,Z2780⟩,⟨⟨Z578,Z3931,Z578,Z578⟩,(R Z1532 u93 93),Z2335,(R Z2885 u64 64)⟩,⟨⟨Z791,Z4026,Z791,Z791⟩,Z1724,Z2430,(R Z3260 u123 123)⟩,⟨⟨Z1019,Z4095,Z1019,Z1019⟩,(R u70 Z1941 70),Z2621,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3615,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u70 Z1100 70),Z4126,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u71 Z1994 71),(R u100 Z2679 100)⟩,⟨⟨Z434,Z3828,Z434,Z434⟩,Z1376,(R u100 Z2251 100),Z2807⟩,⟨⟨(R u6 Z651 6),Z3960,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1586 u91 91) u93 93),Z2367,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z873,Z4047,Z873,Z873⟩,(R u100 Z1826 100),Z2472,Z3310⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3665,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1148 71),Z4143,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z2054 100),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z474,Z3880,Z474,Z474⟩,Z1421,(R u100 Z2269 100),Z2836⟩,⟨⟨(R u7 Z706 7),Z3983,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1629,Z2386,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z907,(R Z4064 u91 91),Z907,Z907⟩,(R u100 Z1848 100),(R u121 Z2529 121),Z3372⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3722,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1190,(R Z4159 u60 60),Z1190,Z1190⟩,(R (R Z2141 u41 41) u58 58),Z2754⟩,⟨⟨Z530,Z3917,Z530,Z530⟩,Z1506,Z2323,Z2856⟩,⟨⟨Z749,Z4011,Z749,Z749⟩,(R u65 Z1681 65),Z2413,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z973,(R Z4082 u93 93),Z973,Z973⟩,(R Z1901 u69 69),(R Z2589 u122 122),Z3432⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3778,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1269,(R (R Z2193 u41 41) u59 59),Z2786⟩,⟨⟨Z584,Z3935,Z584,Z584⟩,Z1537,Z2342,Z2899⟩,⟨⟨(R u1 Z804 1),Z4030,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u100 Z1733 100),Z2436,Z3292⟩,⟨⟨Z1037,(R Z4099 u60 60),Z1037,Z1037⟩,(R u70 Z1949 70),Z2639,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3619,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1110,Z4130,Z1110,Z1110⟩,(R u71 Z2002 71),Z2684⟩,⟨⟨Z450,Z3832,Z450,Z450⟩,Z1383,Z2255,Z2811⟩,⟨⟨(R u70 Z664 70),Z3965,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1610 u64 64),Z2372,(R u121 Z3132 121)⟩,⟨⟨Z880,Z4052,Z880,Z880⟩,(R u100 Z1830 100),Z2482,Z3318⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3692,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u71 Z1155 71),Z4147,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u121 Z2098 121),Z2729⟩,⟨⟨Z490,Z3884,Z490,Z490⟩,Z1481,(R (R Z2299 u41 41) u61 61),Z2840⟩,⟨⟨(R u71 Z720 71),(R Z3987 u93 93),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1637,Z2390,Z3199⟩,⟨⟨Z928,(R Z4069 u91 91),Z928,Z928⟩,Z1852,Z2541,Z3378⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3737,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1210,Z4163,Z1210,Z1210⟩,Z2154,Z2759⟩,⟨⟨Z559,Z3921,Z559,Z559⟩,Z1522,Z2327,Z2862⟩,⟨⟨Z758,(R Z4017 u91 91),Z758,Z758⟩,Z1687,Z2418,Z3245⟩,⟨⟨Z999,(R Z4086 u93 93),Z999,Z999⟩,(R u6 Z1918 6),Z2594,Z3445⟩⟩,⟨⟨⟨(R u25 (R u1 Z385 1) 25),Z3786,(R u25 (R u1 Z385 1) 25),(R u25 (R u1 Z385 1) 25)⟩,(R Z1295 u58 58),Z2214,Z2791⟩,⟨⟨(R Z601 u5 5),Z3939,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1541,Z2348,Z2910⟩,⟨⟨(R u65 Z824 65),(R Z4034 u93 93),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1760,Z2444,Z3296⟩,⟨⟨(R (R Z1055 u69 69) u93 93),Z4114,(R (R Z1055 u69 69) u93 93),(R (R Z1055 u69 69) u93 93)⟩,(R u7 Z1962 7),(R Z2645 u123 123),Z3546⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3635,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u7 Z1120 7),Z4134,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z2011,Z2688⟩,⟨⟨Z457,Z3868,Z457,Z457⟩,Z1412,(R u100 Z2260 100),Z2815⟩,⟨⟨(R u70 Z673 70),Z3970,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1614,Z2378,(R u121 Z3143 121)⟩,⟨⟨Z892,Z4056,Z892,Z892⟩,(R u100 Z1836 100),Z2486,Z3327⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3710,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1168,Z4151,Z1168,Z1168⟩,(R u121 Z2106 121),Z2745⟩,⟨⟨Z507,Z3906,Z507,Z507⟩,Z1485,Z2305,Z2845⟩,⟨⟨(R u71 Z727 71),Z3995,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u1 Z1647 1),Z2396,(R Z3207 u122 122)⟩,⟨⟨(R Z948 u91 91),(R Z4073 u91 91),(R Z948 u91 91),(R Z948 u91 91)⟩,(R Z1875 u5 5),(R (R Z2565 u49 49) u58 58),Z3385⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3758,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u57 (R u25 Z1220 25) 57),Z4167,(R u57 (R u25 Z1220 25) 57),(R u57 (R u25 Z1220 25) 57)⟩,(R Z2166 u122 122),Z2767⟩,⟨⟨Z569,Z3926,Z569,Z569⟩,(R Z1528 u93 93),Z2331,(R Z2880 u64 64)⟩,⟨⟨Z784,Z4022,Z784,Z784⟩,(R Z1715 u36 36),Z2422,Z3253⟩,⟨⟨Z1003,Z4091,Z1003,Z1003⟩,(R u6 Z1924 6),(R Z2617 u49 49),Z3467⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3792,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1316 u89 89),(R Z2221 u123 123),Z2796⟩,⟨⟨Z619,(R Z3949 u91 91),Z619,Z619⟩,Z1549,Z2358,(R u121 Z2942 121)⟩,⟨⟨Z845,Z4039,Z845,Z845⟩,(R u100 Z1774 100),(R Z2459 u64 64),Z3301⟩,⟨⟨(R u6 Z1073 6),Z4118,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u7 Z1971 7),Z2651,Z3574⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1866955 ok1866955)
