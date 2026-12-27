import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1095578 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1859763) (lf 155653) (lf 155653)) (node (lf 127005875314855) (lf 1187975) (lf 127005875314855) (lf 127005875314855)) (lf 69823216705567) (lf 121510733439131)) (node (node (lf 401425) (lf 3211529) (lf 401425) (lf 401425)) (node (lf 11611234469) (lf 126454038577176) (lf 11611234469) (lf 11611234469)) (lf 47833655337027) (lf 12986944728738600452128)) (node (node (lf 84628054252200188107194376) (lf 3440961) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 103916265447573) (lf 125357211287616) (lf 103916265447573) (lf 103916265447573)) (lf 129206375243971) (lf 57731273498665)) (node (node (lf 12819095703) (lf 3482023) (lf 12819095703) (lf 12819095703)) (lf 9150449853405433594024) (lf 5973385285) (lf 16175177963))) (node (node (node (lf 303109) (lf 136904835801273) (lf 303109) (lf 303109)) (node (lf 92919941079177) (lf 15301640199) (lf 92919941079177) (lf 92919941079177)) (lf 7084410014100092207262) (lf 53332555767885)) (node (node (lf 14161207443) (lf 3195157) (lf 14161207443) (lf 14161207443)) (node (lf 91277957943850287122169894) (lf 128654135607336) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 127007486189767) (lf 15504007363)) (node (node (lf 32437673631771) (lf 3342667) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015777091735) (lf 14362001492) (lf 105015777091735) (lf 105015777091735)) (lf 7315628109) (lf 136904835916005)) (node (node (lf 8265006124671624741008) (lf 3383707) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 103916399583387) (lf 999917878962176150) (lf 62129856929839))) (node (node (node (lf 79790579942186610048679940) (lf 2089209) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8560118009301034123400) (lf 12482723857) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 12953575613) (lf 69825498701911)) (node (node (lf 1237015) (lf 3227941) (lf 1237015) (lf 1237015)) (node (lf 35737416605737) (lf 136351522422836) (lf 35737416605737) (lf 35737416605737)) (lf 99135754527527676485877828) (lf 128108474179749)) (node (node (lf 981871590655615122) (lf 3473755) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 66524816023607) (lf 139652339056726) (lf 66524816023607) (lf 66524816023607)) (lf 7449862223) (lf 9150666052579048063144)) (node (node (lf 88255274414894044026257412) (lf 11275378728) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 35738221977629) (lf 66526963769429) (lf 140203773485287))) (node (node (node (lf 918828892453732484) (lf 1144050660901912768) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129205167022243) (lf 16107315312) (lf 129205167022243) (lf 129205167022243)) (lf 15235375299) (lf 122610245099679)) (node (node (lf 100615985504407) (lf 3408183) (lf 100615985504407) (lf 100615985504407)) (node (lf 12148170915) (lf 109963645616186) (lf 12148170915) (lf 12148170915)) (lf 128106595131529) (lf 128108608643239)) (node (node (lf 14832345237) (lf 3506535) (lf 14832345237) (lf 14832345237)) (node (lf 136901614297269) (lf 136354743648356) (lf 136901614297269) (lf 136901614297269)) (lf 62127843418185) (lf 131407411765419)) (node (node (lf 1368103) (lf 14630821978) (lf 1368103) (lf 1368103)) (lf 12953559197) (lf 136904298930329) (lf 62129856716849)))) (node (node (node (node (lf 1335429) (lf 991317) (lf 1335429) (lf 1335429)) (node (lf 127005875364007) (lf 12080701492) (lf 127005875364007) (lf 127005875364007)) (lf 106115691405471) (lf 122610245001371)) (node (node (lf 1450129) (lf 3244301) (lf 1450129) (lf 1450129)) (node (lf 12685025453) (lf 139648178307096) (lf 12685025453) (lf 12685025453)) (lf 56630687899719) (lf 15101321433)) (node (node (lf 119307280507017) (lf 3547567) (lf 119307280507017) (lf 119307280507017)) (node (lf 846777897163571348) (lf 136352327729216) (lf 846777897163571348) (lf 846777897163571348)) (lf 129207314768067) (lf 66527500755017)) (node (node (lf 1318945) (lf 3252619) (lf 1318945) (lf 1318945)) (lf 34638710399003) (lf 1761367) (lf 15906726093))) (node (node (node (lf 1351813) (lf 1810621) (lf 1351813) (lf 1351813)) (node (lf 128105521160359) (lf 15704580202) (lf 128105521160359) (lf 128105521160359)) (lf 9371810785588483047582) (lf 123709890977949)) (node (node (lf 1220629) (lf 3408153) (lf 1220629) (lf 1220629)) (node (lf 16040468655) (lf 100067638165556) (lf 16040468655) (lf 16040468655)) (lf 127008023044291) (lf 8634112179769926238370)) (node (node (lf 50031738707987) (lf 3424597) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015642742935) (lf 15435874388) (lf 105015642742935) (lf 105015642742935)) (lf 15906480331) (lf 136904835915977)) (node (node (lf 1306066984232058915) (lf 3506559) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 102816351084699) (lf 1777753) (lf 69826572574799))) (node (node (node (lf 6198790635083801870468) (lf 17114800369) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 58827831877675) (lf 688145) (lf 58827831877675) (lf 58827831877675)) (lf 1597507) (lf 69825364451415)) (node (node (lf 30238650343447) (lf 3424553) (lf 30238650343447) (lf 30238650343447)) (node (lf 91880723694654925561987088) (lf 109963377180726) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 99135754527527676485861384) (lf 1044961022799544484)) (node (node (lf 4093878299) (lf 3375457) (lf 4093878299) (lf 4093878299)) (node (lf 35737953542185) (lf 131956025983066) (lf 35737953542185) (lf 35737953542185)) (lf 16040730831) (lf 61030211084363)) (node (node (lf 99517413499043) (lf 12214902838) (lf 99517413499043) (lf 99517413499043)) (lf 106115557187757) (lf 66526426865689) (lf 140203773485231))) (node (node (node (lf 1433745) (lf 3219847) (lf 1433745) (lf 1433745)) (node (lf 1053944578930204834) (lf 17046839422) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 55530236715075) (lf 140202699579551)) (node (node (lf 118208171532435) (lf 3522871) (lf 118208171532435) (lf 118208171532435)) (node (lf 12282388627) (lf 123157785346106) (lf 12282388627) (lf 12282388627)) (lf 8560262138234951729288) (lf 131407143526599)) (node (node (lf 2214846491) (lf 3441003) (lf 2214846491) (lf 2214846491)) (node (lf 136901614297257) (lf 136354877866086) (lf 136901614297257) (lf 136901614297257)) (lf 132505178595529) (lf 1071986469458493610)) (node (node (lf 56628003282983) (lf 15301910628) (lf 56628003282983) (lf 56628003282983)) (lf 1564735) (lf 1117015867454570648) (lf 13577312605488510992464)))) (node (node (node (node (lf 1597575) (lf 696373) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 12886007872) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 140200686117023) (lf 999920078253801626)) (node (node (lf 1812127763) (lf 3162383) (lf 1812127763) (lf 1812127763)) (node (lf 15906349229) (lf 105564391079976) (lf 15906349229) (lf 15906349229)) (lf 56630687948871) (lf 15101305041)) (node (node (lf 119307280490633) (lf 3342663) (lf 119307280490633) (lf 119307280490633)) (node (lf 1499191) (lf 119860189937736) (lf 1499191) (lf 1499191)) (lf 1053962173263995074) (lf 62129454227529)) (node (node (lf 53328528777241) (lf 3449251) (lf 53328528777241) (lf 53328528777241)) (lf 1414164371881811994) (lf 12617996333166656798742) (lf 16175177933))) (node (node (node (lf 319495) (lf 210015244632126) (lf 319495) (lf 319495)) (node (lf 128104447385737) (lf 16644104312) (lf 128104447385737) (lf 128104447385737)) (lf 35738356162593) (lf 15101304989)) (node (node (lf 83417800140907063963435012) (lf 3522841) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819226791) (lf 12080283700) (lf 12819226791) (lf 12819226791)) (lf 8486466154191170060422) (lf 130307766132963)) (node (node (lf 120407194837147) (lf 3408215) (lf 120407194837147) (lf 120407194837147)) (node (lf 855785096552431766) (lf 17046683732) (lf 855785096552431766) (lf 855785096552431766)) (lf 14832738501) (lf 132506789388489)) (node (node (lf 15235063971) (lf 1089543) (lf 15235063971) (lf 15235063971)) (lf 846779546229620890) (lf 48934106603545) (lf 61030076833839))) (node (node (node (lf 1286289) (lf 2040033) (lf 1286289) (lf 1286289)) (node (lf 102816082665643) (lf 15033171985) (lf 102816082665643) (lf 102816082665643)) (lf 13356277955) (lf 69825364418639)) (node (node (lf 47830836371475) (lf 3309867) (lf 47830836371475) (lf 47830836371475)) (node (lf 106114751766697) (lf 123157516910646) (lf 106114751766697) (lf 106114751766697)) (lf 110514274869385) (lf 57731273252903)) (node (node (lf 10805813403) (lf 3490145) (lf 10805813403) (lf 10805813403)) (node (lf 66524279119913) (lf 126458870415456) (lf 66524279119913) (lf 66524279119913)) (lf 14966972615) (lf 13355938164705535279146)) (node (node (lf 125905692598437) (lf 12885991488) (lf 125905692598437) (lf 125905692598437)) (lf 103916399665309) (lf 66526426767385) (lf 9372026984762366017710))) (node (node (node (lf 1695879) (lf 3350935) (lf 1695879) (lf 1695879)) (node (lf 4094009387) (lf 102264782405656) (lf 4094009387) (lf 4094009387)) (lf 125907840311491) (lf 9371954918371161129118)) (node (node (lf 7895918115861830975622) (lf 3473723) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1482805) (lf 131953878499386) (lf 1482805) (lf 1482805)) (lf 58829979623499) (lf 1071984270166999206)) (node (node (lf 86441664369572614550798358) (lf 3178861) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 136902151184565) (lf 139653681234026) (lf 136902151184565) (lf 136902151184565)) (lf 8855446076609906933904) (lf 62129722712165)) (node (node (lf 56628540203047) (lf 16107044869) (lf 56628540203047) (lf 56628540203047)) (lf 69823350956091) (lf 1558297154291458122) (lf 13577312604388730732592)))) (node (node (node (node (lf 873787397950718084) (lf 1693419987324829752) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 89464347826477860678582308) (lf 14362001415) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 140200551866543) (lf 53332555817045)) (node (node (lf 12013707411) (lf 3293455) (lf 12013707411) (lf 12013707411)) (node (lf 7449485359) (lf 119858042454056) (lf 7449485359) (lf 7449485359)) (lf 113812943986883) (lf 15772459235)) (node (node (lf 7969822186296669536392) (lf 3457353) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11437260579666835849238) (lf 128656283091016) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 5436448837) (lf 66528037642281)) (node (node (lf 87046200935750735069642768) (lf 3187075) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 105016045559979) (lf 122610110881943) (lf 1957999))) (node (node (node (lf 1368199) (lf 17114718399) (lf 1368199) (lf 1368199)) (node (lf 6789194545579406164104) (lf 11275477032) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 11806208975238779568160) (lf 53332690034767)) (node (node (lf 702645114753925252) (lf 3522847) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1450033) (lf 125356405981236) (lf 1450033) (lf 1450033)) (lf 48933166964805) (lf 130307497681061)) (node (node (lf 120407194820755) (lf 3539287) (lf 120407194820755) (lf 120407194820755)) (node (lf 31339772813337) (lf 126458199326806) (lf 31339772813337) (lf 31339772813337)) (lf 5436465227) (lf 128108474212521)) (node (node (lf 12013887651) (lf 1187973) (lf 12013887651) (lf 12013887651)) (lf 35738222026797) (lf 66526426882121) (lf 140203907735783))) (node (node (node (lf 1417349) (lf 1843393) (lf 1417349) (lf 1417349)) (node (lf 129205167038635) (lf 15435874321) (lf 129205167038635) (lf 129205167038635)) (lf 13624729795) (lf 123710025195679)) (node (node (lf 84023517438318590189256710) (lf 3211569) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8855301943827497287824) (lf 131953610063926) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 119311039013061) (lf 1612345848116068390)) (node (node (lf 10805813397) (lf 3359079) (lf 10805813397) (lf 10805813397)) (node (lf 66524279021593) (lf 139653010145376) (lf 66524279021593) (lf 66524279021593)) (lf 1712209) (lf 130307900334251)) (node (node (lf 8412490009117514285188) (lf 1089620) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115557138605) (lf 119311441666201) (lf 9372022478413690945710))) (node (node (node (lf 927837191354318982) (lf 3514795) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4094009381) (lf 117657945423896) (lf 4094009381) (lf 4094009381)) (lf 1026932878448541828) (lf 53332555735073)) (node (node (lf 31338296188951) (lf 3309885) (lf 31338296188951) (lf 31338296188951)) (node (lf 103915996995749) (lf 12885590080) (lf 103915996995749) (lf 103915996995749)) (lf 113813212455107) (lf 1908841)) (node (node (lf 14966595743) (lf 3375473) (lf 14966595743) (lf 14966595743)) (lf 106115288604825) (lf 14430134419) (lf 62129722662957)) (node (node (lf 100616656707747) (lf 17046683653) (lf 100616656707747) (lf 100616656707747)) (lf 69823350956079) (lf 122610379350227) (lf 16175145169))))) (node (node (node (node (node (lf 286725) (lf 1728691) (lf 286725) (lf 286725)) (node (lf 100617059360931) (lf 10201653272) (lf 100617059360931) (lf 100617059360931)) (lf 69823216672799) (lf 121510733373595)) (node (node (lf 663569) (lf 3227913) (lf 663569) (lf 663569)) (node (lf 12684992683) (lf 128653061865496) (lf 12684992683) (lf 12684992683)) (lf 56629748359235) (lf 12986944728738332016672)) (node (node (lf 84122774184073) (lf 3473729) (lf 84122774184073) (lf 84122774184073)) (node (lf 101716973625493) (lf 126456722931776) (lf 101716973625493) (lf 101716973625493)) (lf 129207314784459) (lf 66528037642343)) (node (node (lf 14966579351) (lf 3506545) (lf 14966579351) (lf 14966579351)) (lf 9150449853405433495704) (lf 51132995510293) (lf 15906726117))) (node (node (node (lf 565253) (lf 136904768684216) (lf 565253) (lf 565253)) (node (lf 128104447402149) (lf 15301927012) (lf 128104447402149) (lf 128104447402149)) (lf 9371810785588751548590) (lf 53332555767837)) (node (node (lf 12013756563) (lf 3211543) (lf 12013756563) (lf 12013756563)) (node (lf 11879702699) (lf 131952670539816) (lf 11879702699) (lf 11879702699)) (lf 127008023060679) (lf 15504007331)) (node (node (lf 50031738724379) (lf 3342673) (lf 50031738724379) (lf 50031738724379)) (node (lf 101717107859607) (lf 14630469716) (lf 101717107859607) (lf 101717107859607)) (lf 14027432139) (lf 128108608659657)) (node (node (lf 8265006124671490523280) (lf 3408255) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 105015911276715) (lf 972895731106496662) (lf 69826572574823))) (node (node (node (lf 79791760533807327459983364) (lf 2089201) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8560118009301034107016) (lf 12483436602) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 12953575609) (lf 53332690001951)) (node (node (lf 17044108140563) (lf 3162407) (lf 17044108140563) (lf 17044108140563)) (node (lf 62125695672361) (lf 139650057355316) (lf 62125695672361) (lf 62125695672361)) (lf 99135164195684672269221896) (lf 130307497435301)) (node (node (lf 981886983952629915) (lf 3490139) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 31339772715033) (lf 123159932829786) (lf 31339772715033) (lf 31339772715033)) (lf 14027448523) (lf 8855486620552901755048)) (node (node (lf 95119098552483) (lf 12080021509) (lf 95119098552483) (lf 95119098552483)) (lf 11658617006051033448476) (lf 53332287332377) (lf 131407411994831))) (node (node (node (lf 647215) (lf 3162371) (lf 647215) (lf 647215)) (node (lf 837765199746654370) (lf 16643981329) (lf 837765199746654370) (lf 837765199746654370)) (lf 8338874188302428700867) (lf 140202699612367)) (node (node (lf 118208171548823) (lf 3424567) (lf 118208171548823) (lf 118208171548823)) (node (lf 12148170899) (lf 12482936890) (lf 12148170899) (lf 12148170899)) (lf 8560262142083443769540) (lf 131407277777095)) (node (node (lf 14832607389) (lf 3539303) (lf 14832607389) (lf 14832607389)) (node (lf 106115288719513) (lf 139653278580836) (lf 106115288719513) (lf 106115288719513)) (lf 62128917192781) (lf 129207851638955)) (node (node (lf 30239321546787) (lf 15033171973) (lf 30239321546787) (lf 30239321546787)) (lf 12685058221) (lf 136903761928345) (lf 62129722695761)))) (node (node (node (node (lf 1597573) (lf 991285) (lf 1597573) (lf 1597573)) (node (lf 6715398561535624495238) (lf 12214919222) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200686117051) (lf 120410684874907)) (node (node (lf 1712273) (lf 3260685) (lf 1712273) (lf 1712273)) (node (lf 15906250925) (lf 98967321215016) (lf 15906250925) (lf 15906250925)) (lf 47834057990211) (lf 15101321425)) (node (node (lf 119309428007063) (lf 3391811) (lf 119309428007063) (lf 119309428007063)) (node (lf 828761849185206420) (lf 139650862661696) (lf 828761849185206420) (lf 828761849185206420)) (lf 981897982156300482) (lf 66527500754985)) (node (node (lf 35736342749209) (lf 3375481) (lf 35736342749209) (lf 35736342749209)) (lf 33539064422427) (lf 1540282755513507910) (lf 15906726061))) (node (node (node (lf 1613957) (lf 15839494332) (lf 1613957) (lf 1613957)) (node (lf 128104447402121) (lf 16107044871) (lf 128104447402121) (lf 128104447402121)) (lf 9371806279240076607646) (lf 14832853197)) (node (node (lf 46730922074131) (lf 3424537) (lf 46730922074131) (lf 46730922074131)) (node (lf 11745452199) (lf 102266661453876) (lf 11745452199) (lf 11745452199)) (lf 127008023109831) (lf 1876069)) (node (node (lf 10404224882845128286226) (lf 3473749) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 855785096552530086) (lf 15704342612) (lf 855785096552530086) (lf 855785096552530086)) (lf 14027432133) (lf 136904835915945)) (node (node (lf 11208532131) (lf 3539327) (lf 11208532131) (lf 11208532131)) (lf 855787295844221098) (lf 53332287348821) (lf 69826572574767))) (node (node (node (lf 7379382255801213173892) (lf 17114800353) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 58827831894059) (lf 1187924) (lf 58827831894059) (lf 58827831894059)) (lf 4765294659) (lf 52232909938719)) (node (node (lf 47830836387863) (lf 3457321) (lf 47830836387863) (lf 47830836387863)) (node (lf 97318524526761) (lf 12214501430) (lf 97318524526761) (lf 97318524526761)) (lf 114912455614661) (lf 1062975421309026468)) (node (node (lf 4093911069) (lf 3408225) (lf 4093911069) (lf 4093911069)) (node (lf 35737953542169) (lf 136354072559706) (lf 35737953542169) (lf 35737953542169)) (lf 13893198023) (lf 61030211084331)) (node (node (lf 125905692565667) (lf 12482723845) (lf 125905692565667) (lf 125905692565667)) (lf 106115557187741) (lf 66526963769417) (lf 140203773452495))) (node (node (node (lf 1695889) (lf 3227907) (lf 1695889) (lf 1695889)) (node (lf 1053944579064422562) (lf 92369177608216) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 46734412161093) (lf 9371954918371161194702)) (node (node (lf 118209782145171) (lf 3359035) (lf 118209782145171) (lf 118209782145171)) (node (lf 12550824099) (lf 125356808634426) (lf 12550824099) (lf 12550824099)) (lf 8560262142083443769480) (lf 127008828350631)) (node (node (lf 4228128799) (lf 3457387) (lf 4228128799) (lf 4228128799)) (node (lf 136901614297241) (lf 139653412798566) (lf 136901614297241) (lf 136901614297241)) (lf 123709085556937) (lf 1062978719843958954)) (node (node (lf 56628540153895) (lf 15435874309) (lf 56628540153895) (lf 56628540153895)) (lf 35738356244535) (lf 1117015867454455960) (lf 13577312605488510992432)))) (node (node (node (node (lf 1335443) (lf 1675405038791065652) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 13422878792) (lf 1384489) (lf 1384489)) (lf 105015911309487) (lf 990912328639266970)) (node (node (lf 1234000593027235859) (lf 3211535) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 8707709976289488486564) (lf 109962437656616) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 98530627489893313900199942) (lf 15101272225)) (node (node (lf 6789122479188201341064) (lf 3375433) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1396149973103861798) (lf 123158724870216) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 1679437) (lf 62129454227497)) (node (node (lf 53330676293661) (lf 3473785) (lf 53330676293661) (lf 53330676293661)) (lf 1414163272302936090) (lf 1540282755446259734) (lf 15906676941))) (node (node (node (lf 581639) (lf 210015244501054) (lf 581639) (lf 581639)) (node (lf 101716705222793) (lf 17046683655) (lf 101716705222793) (lf 101716705222793)) (lf 35738222010401) (lf 1008927827197264028)) (node (node (lf 99516071190675) (lf 3244315) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040452263) (lf 117659824472116) (lf 16040452263) (lf 16040452263)) (lf 8486466157489704943750) (lf 128108474425541)) (node (node (lf 102814874558611) (lf 3424599) (lf 102814874558611) (lf 102814874558611)) (node (lf 855784546461073558) (lf 119861129461846) (lf 855784546461073558) (lf 855784546461073558)) (lf 15906480325) (lf 132506789388457)) (node (node (lf 11476983971) (lf 139269) (lf 11476983971) (lf 11476983971)) (lf 855786745484361882) (lf 53332287348809) (lf 69826438291535))) (node (node (node (lf 1417361) (lf 2040001) (lf 1417361) (lf 1417361)) (node (lf 129204361732267) (lf 15033573472) (lf 129204361732267) (lf 129204361732267)) (lf 13624713411) (lf 69825364418591)) (node (node (lf 47832446984211) (lf 3326251) (lf 47832446984211) (lf 47832446984211)) (node (lf 132503030833321) (lf 125356540198966) (lf 132503030833321) (lf 132503030833321)) (lf 128107668906183) (lf 61029808136231)) (node (node (lf 10537361557) (lf 3514795) (lf 10537361557) (lf 10537361557)) (node (lf 35737953443865) (lf 128657893703776) (lf 35737953443865) (lf 35737953443865)) (lf 16040714439) (lf 1630363545428901930)) (node (node (lf 125906229469349) (lf 13422362629) (lf 125906229469349) (lf 125906229469349)) (lf 12685107381) (lf 136904298930391) (lf 8855513644349823500462))) (node (node (node (lf 1433759) (lf 3416479) (lf 1433759) (lf 1433759)) (node (lf 7315234859) (lf 105563317338136) (lf 7315234859) (lf 7315234859)) (lf 125907840344261) (lf 9371954918370892693662)) (node (node (lf 7896026205551422750854) (lf 3506491) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11363464596172608667668) (lf 136351925076026) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 58829979639883) (lf 1044962122311188646)) (node (node (lf 10805829787) (lf 3309933) (lf 10805829787) (lf 10805829787)) (node (lf 101716973658265) (lf 136355548954736) (lf 101716973658265) (lf 101716973658265)) (lf 8855446076609772716176) (lf 62129722712141)) (node (node (lf 88858040197222780681601030) (lf 16107217008) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 35738356211759) (lf 1558297154291458074) (lf 16175194345)))) (node (node (node (node (lf 1089541) (lf 16712016089) (lf 1089541) (lf 1089541)) (node (lf 89464347826474012186542088) (lf 14362402902) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 140200551866527) (lf 53332555817037)) (node (node (lf 14161191059) (lf 3326223) (lf 14161191059) (lf 14161191059)) (node (lf 3154468903) (lf 123156577386536) (lf 3154468903) (lf 3154468903)) (lf 118210990497987) (lf 15369789635)) (node (node (lf 7969822190145161576584) (lf 3490121) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1396149973036613654) (lf 131954818023496) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 6241787981) (lf 62129453998121)) (node (node (lf 106113677893785) (lf 3219847) (lf 106113677893785) (lf 106113677893785)) (lf 105016045559963) (lf 119311441649815) (lf 62129856929895))) (node (node (node (lf 1630343) (lf 17114587327) (lf 1630343) (lf 1630343)) (node (lf 8560118009301034123428) (lf 12080021521) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 11806208975238779502624) (lf 69825498701915)) (node (node (lf 810731505810817156) (lf 3211553) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 35737416622121) (lf 126455917625396) (lf 35737416622121) (lf 35737416622121)) (lf 40136939708425) (lf 125909316706469)) (node (node (lf 120409073901723) (lf 3359067) (lf 120409073901723) (lf 120409073901723)) (node (lf 66524279136309) (lf 128657222615126) (lf 66524279136309) (lf 66524279136309)) (lf 5436465223) (lf 136905372803273)) (node (node (lf 15235113123) (lf 10200743941) (lf 15235113123) (lf 15235113123)) (lf 35738222026781) (lf 48934106505241) (lf 132507192058063))) (node (node (node (lf 1417373) (lf 16712081633) (lf 1417373) (lf 1417373)) (node (lf 102816082649251) (lf 15436226662) (lf 102816082649251) (lf 102816082649251)) (lf 14161600707) (lf 140202833862871)) (node (node (lf 84023517546408279781031942) (lf 3375413) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8855301943827363070096) (lf 136351656640566) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 128107132035269) (lf 13208364209916567142438)) (node (node (lf 12684894365) (lf 3408231) (lf 12684894365) (lf 12684894365)) (node (lf 106115288719541) (lf 126459138850916) (lf 106115288719541) (lf 106115288719541)) (lf 53331750412361) (lf 130307900137643)) (node (node (lf 8412526037914533249156) (lf 14362001413) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115557138589) (lf 136903762043033) (lf 1974385))) (node (node (node (lf 1187857) (lf 3547567) (lf 1187857) (lf 1187857)) (node (lf 7315234853) (lf 119856968712216) (lf 7315234853) (lf 7315234853)) (lf 1026932878649892996) (lf 53332287299617)) (node (node (lf 84628054252200188107210772) (lf 3350935) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 103915996995733) (lf 117660629778496) (lf 103915996995733) (lf 103915996995733)) (lf 120410416455883) (lf 62129454243941)) (node (node (lf 10671579287) (lf 3408241) (lf 10671579287) (lf 10671579287)) (lf 136902151184537) (lf 14698569923) (lf 13429720636300764741676)) (node (node (lf 127004935774371) (lf 17046741118) (lf 127004935774371) (lf 127004935774371)) (lf 69823350956063) (lf 122610379350219) (lf 16175145137))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15168323762) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005338427555) (lf 11275395112) (lf 127005338427555) (lf 127005338427555)) (lf 106115691405495) (lf 122610245066955)) (node (node (lf 1187977) (lf 3178765) (lf 1187977) (lf 1187977)) (node (lf 15906218155) (lf 131951596797976) (lf 15906218155) (lf 15906218155)) (lf 47834058006599) (lf 12986944727638820388896)) (node (node (lf 119307280507029) (lf 3506497) (lf 119307280507029) (lf 119307280507029)) (node (lf 103915996881045) (lf 128655746220096) (lf 103915996881045) (lf 103915996881045)) (lf 120410416439491) (lf 62129454243913)) (node (node (lf 14966841503) (lf 3539313) (lf 14966841503) (lf 14966841503)) (lf 9150449853405299277976) (lf 6241820693) (lf 130307900350669))) (node (node (node (lf 1122437) (lf 1941725) (lf 1122437) (lf 1122437)) (node (lf 128104984289447) (lf 15435874311) (lf 128104984289447) (lf 128104984289447)) (lf 9371810785588751548574) (lf 12839352759550854397980)) (node (node (lf 14161240211) (lf 3227927) (lf 14161240211) (lf 14161240211)) (node (lf 11879702695) (lf 136350717116456) (lf 11879702695) (lf 11879702695)) (lf 118211393151171) (lf 15772442819)) (node (node (lf 32437673615379) (lf 3375445) (lf 32437673615379) (lf 32437673615379)) (node (lf 105015642841239) (lf 15033172052) (lf 105015642841239) (lf 105015642841239)) (lf 13758980293) (lf 128108608659625)) (node (node (lf 1335331) (lf 3441023) (lf 1335331) (lf 1335331)) (lf 105015911276699) (lf 999917878962077846) (lf 62129856897103))) (node (node (node (lf 79791760605864921497911300) (lf 2089185) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1400875) (lf 12886089792) (lf 1400875) (lf 1400875)) (lf 12953575601) (lf 69825498701903)) (node (node (lf 30238247673875) (lf 3227943) (lf 30238247673875) (lf 30238247673875)) (node (lf 62126769446957) (lf 102266795671606) (lf 62126769446957) (lf 62126769446957)) (lf 99135754527523827993837576) (lf 1062977070778040516)) (node (node (lf 1286173) (lf 3342685) (lf 1286173) (lf 1286173)) (node (lf 66524279136297) (lf 125358956118106) (lf 66524279136297) (lf 66524279136297)) (lf 14027448519) (lf 9150666052579047833768)) (node (node (lf 99517145063587) (lf 12080685108) (lf 99517145063587) (lf 99517145063587)) (lf 11658630518499183001628) (lf 66526426865737) (lf 131407411994799))) (node (node (node (lf 9961593105864873607174) (lf 3187075) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1053937981860438178) (lf 16644186232) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1613893) (lf 140202699612319)) (node (node (lf 118209782161559) (lf 3473719) (lf 118209782161559) (lf 118209782161559)) (node (lf 12550856883) (lf 117660227125306) (lf 12550856883) (lf 12550856883)) (lf 7969930299079227113608) (lf 131407277777063)) (node (node (lf 8117414157133615939732) (lf 3359083) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 136902151184567) (lf 128658296356966) (lf 136902151184567) (lf 136902151184567)) (lf 62128917192777) (lf 1071986469458690250)) (node (node (lf 56627600613411) (lf 15033475168) (lf 56627600613411) (lf 56627600613411)) (lf 12685058205) (lf 1117015867454570696) (lf 62129722695729)))) (node (node (node (node (lf 1204359) (lf 827477) (lf 1204359) (lf 1204359)) (node (lf 8486285992611741450374) (lf 12482723847) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115691372703) (lf 999920078253867210)) (node (node (lf 1204243) (lf 3293453) (lf 1204243) (lf 1204243)) (node (lf 12684992677) (lf 100066832859176) (lf 12684992677) (lf 12684992677)) (lf 56630151012419) (lf 15101321377)) (node (node (lf 88520954912905) (lf 3211591) (lf 88520954912905) (lf 88520954912905)) (node (lf 846776247694688404) (lf 13422461000) (lf 846776247694688404) (lf 846776247694688404)) (lf 1053955576194228418) (lf 57731273269289)) (node (node (lf 53328528793625) (lf 3408249) (lf 53328528793625) (lf 53328528793625)) (lf 11584834534455803985946) (lf 1540282755513507862) (lf 16175177957))) (node (node (node (lf 73735) (lf 2089087) (lf 73735) (lf 73735)) (node (lf 101716168319113) (lf 16107233392) (lf 101716168319113) (lf 101716168319113)) (lf 1581121) (lf 14832853149)) (node (node (lf 46731190542357) (lf 3473689) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819226795) (lf 105565196386356) (lf 12819226795) (lf 12819226795)) (lf 7896134315035445444742) (lf 59930162274341)) (node (node (lf 10404368998033204142098) (lf 3539285) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 855785096552530070) (lf 16107044948) (lf 855785096552530070) (lf 855785096552530070)) (lf 14832771277) (lf 128108608430249)) (node (node (lf 11476967587) (lf 57349) (lf 11476967587) (lf 11476967587)) (lf 855787295844221082) (lf 48934106603593) (lf 69826438324327))) (node (node (node (lf 7379454313395251101828) (lf 17114800321) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 58827831861283) (lf 14362484822) (lf 58827831861283) (lf 58827831861283)) (lf 5033746499) (lf 69825364451407)) (node (node (lf 47832447000599) (lf 3506473) (lf 47832447000599) (lf 47832447000599)) (node (lf 106114751783085) (lf 117659958689846) (lf 106114751783085) (lf 106114751783085)) (lf 119310502125765) (lf 1062977070777794724)) (node (node (lf 6241394717) (lf 3440993) (lf 6241394717) (lf 6241394717)) (node (lf 66524816023605) (lf 139652607492186) (lf 66524816023605) (lf 66524816023605)) (lf 14966972619) (lf 1630363545496281162)) (node (node (lf 125906229436579) (lf 12483338298) (lf 125906229436579) (lf 125906229436579)) (lf 12953559227) (lf 53332287234073) (lf 140203773452463))) (node (node (node (lf 1302663) (lf 3252619) (lf 1302663) (lf 1302663)) (node (lf 1417261) (lf 98966247473176) (lf 1417261) (lf 1417261)) (lf 55531042054213) (lf 8265145767599913156766)) (node (node (lf 118209782210711) (lf 3391803) (lf 118209782210711) (lf 118209782210711)) (node (lf 12550824083) (lf 126456320278586) (lf 12550824083) (lf 12550824083)) (lf 8560262142083443753096) (lf 131407143297191)) (node (node (lf 2080595991) (lf 3506539) (lf 2080595991) (lf 2080595991)) (node (lf 106115288703145) (lf 131957099724906) (lf 106115288703145) (lf 106115288703145)) (lf 132506252353737) (lf 1071985919098699946)) (node (node (lf 56628003266595) (lf 15436128358) (lf 56628003266595) (lf 56628003266595)) (lf 35738356244527) (lf 1794139) (lf 13577312605488510795824)))) (node (node (node (node (lf 1597587) (lf 2039929) (lf 1597587) (lf 1597587)) (node (lf 26940786663433) (lf 688135) (lf 26940786663433) (lf 26940786663433)) (lf 105015911309471) (lf 999919527894007962)) (node (node (lf 10134659219) (lf 3244303) (lf 10134659219) (lf 10134659219)) (node (lf 1433647) (lf 11274977320) (lf 1433647) (lf 1433647)) (lf 98531217785703672605851654) (lf 8302034753247350751392)) (node (node (lf 7969714099905612644488) (lf 3408201) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1396149973103861782) (lf 125357748158536) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 5436448843) (lf 57731139051561)) (node (node (lf 53330676293657) (lf 3506553) (lf 53330676293657) (lf 53330676293657)) (lf 1414164371814563866) (lf 119311441748119) (lf 15906676909))) (node (node (node (lf 1122439) (lf 1720444884026638398) (lf 1122439) (lf 1122439)) (node (lf 128105521225897) (lf 17046757502) (lf 128105521225897) (lf 128105521225897)) (lf 35737953509409) (lf 1826911)) (node (node (lf 99516339626131) (lf 3277083) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040583343) (lf 119858847760436) (lf 16040583343) (lf 16040583343)) (lf 1646665) (lf 128108474425509)) (node (node (lf 120407060603027) (lf 3473751) (lf 120407060603027) (lf 120407060603027)) (node (lf 1515577) (lf 123159664394326) (lf 1515577) (lf 1515577)) (lf 8707854109071898132676) (lf 136904835899593)) (node (node (lf 12013854883) (lf 1187845) (lf 12013854883) (lf 12013854883)) (lf 1548349) (lf 66526963769431) (lf 132507192090855))) (node (node (node (lf 1679505) (lf 1974497) (lf 1679505) (lf 1679505)) (node (lf 102815948431523) (lf 15301640209) (lf 102815948431523) (lf 102815948431523)) (lf 14161584323) (lf 123710025195735)) (node (node (lf 47832447049751) (lf 3522863) (lf 47832447049751) (lf 47832447049751)) (node (lf 7084346957107568115856) (lf 126456051843126) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 119310502125705) (lf 1612349146718330950)) (node (node (lf 12684861595) (lf 3539297) (lf 12684861595) (lf 12684861595)) (node (lf 66524816023593) (lf 131956428636256) (lf 66524816023593) (lf 66524816023593)) (lf 16040845519) (lf 131407546245323)) (node (node (lf 125906229502117) (lf 13422862408) (lf 125906229502117) (lf 125906229502117)) (lf 12685107373) (lf 123709622509721) (lf 9372026984762365821102))) (node (node (node (lf 1695903) (lf 3449251) (lf 1695903) (lf 1695903)) (node (lf 3288703013) (lf 109961363914776) (lf 3288703013) (lf 3288703013)) (lf 918844288368394372) (lf 1843297)) (node (node (lf 1253401) (lf 3522875) (lf 1253401) (lf 1253401)) (node (lf 101716973740197) (lf 139650460008506) (lf 101716973740197) (lf 101716973740197)) (lf 58829979607107) (lf 1071984270166769830)) (node (node (lf 10805829783) (lf 3342701) (lf 10805829783) (lf 10805829783)) (node (lf 136901614280873) (lf 139654083887216) (lf 136901614280873) (lf 136901614280873)) (lf 14698602707) (lf 62129722712109)) (node (node (lf 88859811120685952352403462) (lf 16643981317) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 35738356211743) (lf 1558296054712582170) (lf 16175194321)))) (node (node (node (node (lf 73733) (lf 16712016057) (lf 73733) (lf 73733)) (node (lf 89464347826477860678582280) (lf 14630838362) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 140200551833775) (lf 53332555816989)) (node (node (lf 10403111059) (lf 3391763) (lf 10403111059) (lf 10403111059)) (node (lf 7449468967) (lf 125355600674856) (lf 7449468967) (lf 7449468967)) (lf 127007083520195) (lf 15369789603)) (node (node (lf 7969822190145161560200) (lf 3195211) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 101717107957911) (lf 136352864600136) (lf 101717107957911) (lf 101717107957911)) (lf 7315529805) (lf 66527500509225)) (node (node (lf 123708011454617) (lf 3416479) (lf 123708011454617) (lf 123708011454617)) (lf 103916399648939) (lf 122609976533143) (lf 69826572574827))) (node (node (node (lf 1122313) (lf 140203773386943) (lf 1122313) (lf 1122313)) (node (lf 8560081976655523119240) (lf 12080783412) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 11806208975238511067168) (lf 53332690034719)) (node (node (lf 810733704834072708) (lf 3277089) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 62125695688745) (lf 128654940913716) (lf 62125695688745) (lf 62125695688745)) (lf 48933703852103) (lf 130307766132933)) (node (node (lf 120409073868947) (lf 3391835) (lf 120409073868947) (lf 120409073868947)) (node (lf 35737953558569) (lf 131955757547606) (lf 35737953558569) (lf 35737953558569)) (lf 5302214727) (lf 132506789159081)) (node (node (lf 8338730055520019054755) (lf 10201636888) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 33539064504349) (lf 66526426882073) (lf 132507192058031))) (node (node (node (lf 1679517) (lf 16712081601) (lf 1679517) (lf 1679517)) (node (lf 129204361715875) (lf 15704662122) (lf 129204361715875) (lf 129204361715875)) (lf 15235342531) (lf 122610245099727)) (node (node (lf 100615582834835) (lf 3391797) (lf 100615582834835) (lf 100615582834835)) (node (lf 12282405043) (lf 139650191573046) (lf 12282405043) (lf 12282405043)) (lf 128107668906181) (lf 1612349146650951718)) (node (node (lf 14832378013) (lf 3424615) (lf 14832378013) (lf 14832378013)) (node (lf 101717107974313) (lf 128658162139236) (lf 101717107974313) (lf 101717107974313)) (lf 62128917192783) (lf 131407411962059)) (node (node (lf 8412526040113556504708) (lf 14362386518) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12953559221) (lf 136904298930377) (lf 62129856946225))) (node (node (node (lf 139273) (lf 3383707) (lf 139273) (lf 139273)) (node (lf 7315365933) (lf 123155503644696) (lf 7315365933) (lf 7315365933)) (lf 1630279) (lf 12986944728738600517712)) (node (node (lf 84628054252196339615170568) (lf 3375425) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 99517816152213) (lf 119859653066816) (lf 99517816152213) (lf 99517816152213)) (lf 129206509478091) (lf 66527500755045)) (node (node (lf 12819095707) (lf 3441009) (lf 12819095707) (lf 12819095707)) (lf 136901614182553) (lf 14698569875) (lf 13429734148748914294828)) (node (node (lf 100617059377319) (lf 1187847) (lf 100617059377319) (lf 100617059377319)) (lf 69823216705591) (lf 122610379350171) (lf 8892402629997261095088))))) (node (node (node (node (node (lf 1204357) (lf 991333) (lf 1204357) (lf 1204357)) (node (lf 127005875298467) (lf 12080021511) (lf 127005875298467) (lf 127005875298467)) (lf 106115691405487) (lf 122610245066907)) (node (node (lf 1319057) (lf 3195149) (lf 1319057) (lf 1319057)) (node (lf 11879686309) (lf 136349643374616) (lf 11879686309) (lf 11879686309)) (lf 56630151028807) (lf 15101321437)) (node (node (lf 101715094462601) (lf 3522881) (lf 101715094462601) (lf 101715094462601)) (node (lf 846777897163571364) (lf 131954281152576) (lf 846777897163571364) (lf 846777897163571364)) (lf 129207314800843) (lf 62129454243881)) (node (node (lf 8191210140627843104918) (lf 3342709) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1531963) (lf 12544200349672429617172) (lf 130307900350637))) (node (node (node (lf 1220741) (lf 1941693) (lf 1220741) (lf 1220741)) (node (lf 101716168335497) (lf 15436144742) (lf 101716168335497) (lf 101716168335497)) (lf 9371810785588751483038) (lf 15101305051)) (node (node (lf 7748434236364146507923) (lf 3375385) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819243183) (lf 139649252048936) (lf 12819243183) (lf 12819243183)) (lf 127007486173379) (lf 15772442787)) (node (node (lf 50031738740763) (lf 3391829) (lf 50031738740763) (lf 50031738740763)) (node (lf 100617327796375) (lf 15301640276) (lf 100617327796375) (lf 100617327796375)) (lf 14832738507) (lf 132506789404873)) (node (node (lf 2886000675) (lf 3473791) (lf 2886000675) (lf 2886000675)) (lf 105015911211163) (lf 999917328870719638) (lf 62129856897071))) (node (node (node (lf 110512261243017) (lf 2089153) (lf 110512261243017) (lf 110512261243017)) (node (lf 32438613270563) (lf 13422960712) (lf 32438613270563) (lf 32438613270563)) (lf 7121298999747529801888) (lf 69825498701855)) (node (node (lf 47830433718291) (lf 3375401) (lf 47830433718291) (lf 47830433718291)) (node (lf 62126769446953) (lf 105565330604086) (lf 62126769446953) (lf 62126769446953)) (lf 99135754527527676485877768) (lf 1062977070778040484)) (node (node (lf 2214830107) (lf 3318163) (lf 2214830107) (lf 2214830107)) (node (lf 66524279136281) (lf 126458467762266) (lf 66524279136281) (lf 66524279136281)) (lf 14966989007) (lf 1925227)) (node (node (lf 125905424130211) (lf 12214255621) (lf 125905424130211) (lf 125905424130211)) (lf 106115557187765) (lf 48933972287513) (lf 140203773485263))) (node (node (node (lf 1302673) (lf 3195139) (lf 1302673) (lf 1302673)) (node (lf 1053944579064430763) (lf 17046683665) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 46734143692867) (lf 140202699579599)) (node (node (lf 100615985488019) (lf 3506487) (lf 100615985488019) (lf 100615985488019)) (node (lf 12282388643) (lf 119859250413626) (lf 12282388643) (lf 12282388643)) (lf 8560226109437932765320) (lf 128108608413863)) (node (node (lf 1302559) (lf 3391851) (lf 1302559) (lf 1302559)) (node (lf 101717107875993) (lf 131956831289446) (lf 101717107875993) (lf 101717107875993)) (lf 101553310987325458780586000) (lf 1071986469458690218)) (node (node (lf 30239724216359) (lf 15301640197) (lf 30239724216359) (lf 30239724216359)) (lf 7084401006900703232156) (lf 1008925627905540248) (lf 62129454063665)))) (node (node (node (node (lf 1335431) (lf 827445) (lf 1335431) (lf 1335431)) (node (lf 8486322021408760414342) (lf 12483354682) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 140200686117047) (lf 999920078253867162)) (node (node (lf 1543675923) (lf 3326221) (lf 1543675923) (lf 1543675923)) (node (lf 15906218149) (lf 102265856147496) (lf 15906218149) (lf 15906218149)) (lf 56630687883331) (lf 15101305049)) (node (node (lf 101715094446217) (lf 3227975) (lf 101715094446217) (lf 101715094446217)) (node (lf 846777897163456660) (lf 117661166649416) (lf 846777897163456660) (lf 846777897163456660)) (lf 1053962173398221003) (lf 66528037642341)) (node (node (lf 53330676293663) (lf 3424633) (lf 53330676293663) (lf 53330676293663)) (lf 1414164371881812010) (lf 1540279456911376406) (lf 132507057823917))) (node (node (node (lf 188423) (lf 210015244632158) (lf 188423) (lf 188423)) (node (lf 128105521160357) (lf 16643981319) (lf 128105521160357) (lf 128105521160357)) (lf 35738356260913) (lf 15101305037)) (node (node (lf 46732801155093) (lf 3490073) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040452267) (lf 109963242962996) (lf 16040452267) (lf 16040452267)) (lf 8486430125394151096454) (lf 13134568226422339960868)) (node (node (lf 87421711769747) (lf 3359063) (lf 87421711769747) (lf 87421711769747)) (node (lf 828762948696850582) (lf 16643981396) (lf 828762948696850582) (lf 828762948696850582)) (lf 15906513101) (lf 136905372803301)) (node (node (lf 12013838499) (lf 1105925) (lf 12013838499) (lf 12013838499)) (lf 855787295844155546) (lf 66526426882133) (lf 61030076833871))) (node (node (node (lf 9887797121271134814212) (lf 2040049) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10994520702001000833058) (lf 14630920282) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1450199766641705027) (lf 69825364451359)) (node (node (lf 30238650327059) (lf 3522857) (lf 30238650327059) (lf 30238650327059)) (node (lf 106114751783081) (lf 119858981978166) (lf 106114751783081) (lf 106114751783081)) (lf 128106595147973) (lf 1892455)) (node (node (lf 4093878293) (lf 3473761) (lf 4093878293) (lf 4093878293)) (node (lf 31339638497305) (lf 125359358771296) (lf 31339638497305) (lf 31339638497305)) (lf 16040714443) (lf 1630363545496281130)) (node (node (lf 99517413531813) (lf 12885426181) (lf 99517413531813) (lf 99517413531813)) (lf 103916399665325) (lf 66526963769369) (lf 9372026984762366017742))) (node (node (node (lf 1433735) (lf 3326211) (lf 1433735) (lf 1433735)) (node (lf 3288703019) (lf 100065759117336) (lf 3288703019) (lf 3288703019)) (lf 125907571876035) (lf 9371954918371161194654)) (node (node (lf 6715326495144419672198) (lf 3440955) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 6863008549520194945170) (lf 128655343566906) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1663051) (lf 1071984270166999238)) (node (node (lf 4228112407) (lf 3539307) (lf 4228112407) (lf 4228112407)) (node (lf 106115288703129) (lf 136355146301546) (lf 106115288703129) (lf 106115288703129)) (lf 8855446076609906966672) (lf 1941613)) (node (node (lf 56628540137507) (lf 15704563818) (lf 56628540137507) (lf 56628540137507)) (lf 35738356244511) (lf 51133398212635) (lf 13577312605488242360368)))) (node (node (node (node (lf 1597603) (lf 8121032793) (lf 1597603) (lf 1597603)) (node (lf 89462576903014139050622984) (lf 1106004) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 140200551866551) (lf 1810525)) (node (node (lf 10403094675) (lf 3260687) (lf 10403094675) (lf 10403094675)) (node (lf 3288719399) (lf 117659019165736) (lf 3288719399) (lf 3288719399)) (lf 98531217821735768159698950) (lf 15504023779)) (node (node (lf 7969822190145161576596) (lf 3424585) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1396146674501730326) (lf 126457259802696) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 7315497035) (lf 66528037642313)) (node (node (lf 87045020344130017658339344) (lf 3539321) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 105016045559987) (lf 122610110881991) (lf 8855504637150434525356))) (node (node (node (lf 1237127) (lf 17114718431) (lf 1237127) (lf 1237127)) (node (lf 128104984289417) (lf 10201735192) (lf 128104984289417) (lf 128104984289417)) (lf 11806208975238779568176) (lf 53332690034775)) (node (node (lf 99516339658901) (lf 3440927) (lf 99516339658901) (lf 99516339658901)) (node (lf 8781505959783715651750) (lf 123157382692916) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 44535120453701) (lf 130307497681093)) (node (node (lf 120409073885339) (lf 3490135) (lf 120409073885339) (lf 120409073885339)) (node (lf 35737953558581) (lf 125358687682646) (lf 35737953558581) (lf 35737953558581)) (lf 1695823) (lf 136904835899561)) (node (node (lf 15235080355) (lf 1089553) (lf 15235080355) (lf 15235080355)) (lf 35738222026805) (lf 53332287348761) (lf 132507192090831))) (node (node (node (lf 1286277) (lf 1974465) (lf 1286277) (lf 1286277)) (node (lf 129204227498147) (lf 15302008932) (lf 129204227498147) (lf 129204227498147)) (lf 15235326147) (lf 123710025195727)) (node (node (lf 84022336846697872777953286) (lf 3178801) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8855301943827497320592) (lf 128655075131446) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 128106595147913) (lf 1612349146718330918)) (node (node (lf 14832345243) (lf 3391845) (lf 14832345243) (lf 14832345243)) (node (lf 66524816023577) (lf 136354475212896) (lf 66524816023577) (lf 66524816023577)) (lf 8781650092566125297862) (lf 131407546245291)) (node (node (lf 6641602578041397330052) (lf 688133) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12685107357) (lf 136903762043081) (lf 9372026984762097385646))) (node (node (node (lf 1695919) (lf 3482023) (lf 1695919) (lf 1695919)) (node (lf 7315267629) (lf 10201235480) (lf 7315267629) (lf 7315267629)) (lf 1026930679425286276) (lf 53332555800657)) (node (node (lf 18143619768341) (lf 3277117) (lf 18143619768341) (lf 18143619768341)) (node (lf 101716973740181) (lf 109964048269376) (lf 101716973740181) (lf 101716973740181)) (lf 12175256455500821782594) (lf 1071983720075411622)) (node (node (lf 12819112095) (lf 3285391) (lf 12819112095) (lf 12819112095)) (node (lf 136901614280857) (lf 139654620758136) (lf 136901614280857) (lf 136901614280857)) (lf 14430134467) (lf 62129722662989)) (node (node (lf 96218610196643) (lf 16644087928) (lf 96218610196643) (lf 96218610196643)) (lf 69823350956087) (lf 1558297154224209946) (lf 16175177961)))) (node (node (node (node (lf 172037) (lf 16711884985) (lf 172037) (lf 172037)) (node (lf 89464347826477860678565896) (lf 15033491552) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 140200551833759) (lf 51133398294557)) (node (node (lf 12013723795) (lf 3424531) (lf 12013723795) (lf 12013723795)) (node (lf 7449600047) (lf 126455112319016) (lf 7449600047) (lf 7449600047)) (lf 118211393167559) (lf 15772475619)) (node (node (lf 1269787) (lf 3244363) (lf 1269787) (lf 1269787)) (node (lf 105015777091751) (lf 139651399532616) (lf 105015777091751) (lf 105015777091751)) (lf 7315497029) (lf 132506789404901)) (node (node (lf 8265006124671624773776) (lf 3359103) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 103916399648923) (lf 999917878962176198) (lf 62129856929871))) (node (node (node (lf 40134926082057) (lf 140203706269886) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118005452542083208) (lf 12215001142) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 11806208974138999439392) (lf 53332690001999)) (node (node (lf 810733705035423876) (lf 3391779) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 62126769446959) (lf 131953475846196) (lf 62126769446959) (lf 62126769446959)) (lf 57729259986953) (lf 130307766132901)) (node (node (lf 837756402579759250) (lf 3440987) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35737953558553) (lf 136353804124246) (lf 35737953558553) (lf 35737953558553)) (lf 7449731143) (lf 136904835670185)) (node (node (lf 1351717) (lf 11274616837) (lf 1351717) (lf 1351717)) (lf 35738221977645) (lf 53332287332425) (lf 140203907735759))) (node (node (node (lf 1679533) (lf 16711950529) (lf 1679533) (lf 1679533)) (node (lf 129205167055019) (lf 16107044881) (lf 129205167055019) (lf 129205167055019)) (lf 14161633475) (lf 140202699612375)) (node (node (lf 118207768879251) (lf 3359031) (lf 118207768879251) (lf 118207768879251)) (node (lf 12550840499) (lf 105565599039546) (lf 12550840499) (lf 12550840499)) (lf 119310502109321) (lf 128108608643271)) (node (node (lf 12684861589) (lf 3457383) (lf 12684861589) (lf 12684861589)) (node (lf 101717107974297) (lf 131956697071716) (lf 101717107974297) (lf 101717107974297)) (lf 53331750395977) (lf 131407411962027)) (node (node (lf 8412526040113757855876) (lf 14630469637) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 12953559213) (lf 123709622395033) (lf 62129856913489))) (node (node (node (lf 270353) (lf 3178761) (lf 270353) (lf 270353)) (node (lf 11879686315) (lf 125354526933016) (lf 11879686315) (lf 11879686315)) (lf 43435608825923) (lf 12986944728738600517664)) (node (node (lf 84628054252200188107210760) (lf 3408193) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 103916265447589) (lf 123158187999296) (lf 103916265447589) (lf 103916265447589)) (lf 120410282221763) (lf 57731273498697)) (node (node (lf 14966579355) (lf 3457393) (lf 14966579355) (lf 14966579355)) (lf 7084382990303170461848) (lf 981902380672499858) (lf 132507057873125)) (node (node (lf 127005338443943) (lf 1105937) (lf 127005338443943) (lf 127005338443943)) (lf 69823216705583) (lf 121510733439179) (lf 1859795))))))
set_option maxRecDepth 524288 in
private def p1095578 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32c61389c70006207c6088c0f003a007c08088a710fa267c1b28c43065a270c17288dd076e272a1b2c3e9190e31da001cc11003a007c08088ad10ee232c4558875129a229c43e899f138e1bac4e7884d10ba0d944fc89f11046322c32089cb10661a0c4178c3907fe15943d18003188e274a375c01d003e04044568877119622ac43a894d1202229c43e899f138e008437589c311ba0edc4e5884f10820b944f889f90c8220cc341882f07d20fe4217855d0f460cb40018c4e8dd7008400e8c4317fe0b741b083e903c2208c21c86f9076a086c1838223137d05be09e86148003276c62f80c10002214c4e7833f069605bc4e389c307d2310a0b7c16f0ba6278c2eb89d3108227e419f8353138e26fc5d686eb13d521b663d85868dd70bcc42789f085e7008c00e85650e0a30aa0b7cc0f136a26bc00d833f06960d4c4e389c3137e310c5ff81fd03f22e7c2d185a10aa2061403c40db88a212ba000c0c110e6000440f8c0f07d221044fc83f107ee272c62589c68003303c63b887302de0fa44ed80c1135e26cc00d8001135a0fc41fb83f91396271c06d82e518860cb4452833313860da443681e1137e2254179806510fa236c4cf892713d6081c5cf85a30dd62012493c7b3105d21ce60789db18be0304011801f003a32742e985d713c6275c4e98195020222a445588ad10e621d443b8927129a24642c3861913be213c2ba89f10aca1a0c261863508fa169a64ecc9d18ed328e4e98ca18aca132264ec9db18be03044eb8c9d184d327e1b08822993b008c00f801d032a040445388a910fa21cc4cf89270b0e18644ef85750b4218d44194c99827a0eca467c997043621ec46748c99322232246dc6350c9a32642d042f38042007c00e88c711b6085c21782f2993706141588426993315d44ef4c9787ba0c1a649cc930912246e48d8960992b1e8c36a4c938df20784100873f13d6274c648c4890db1323e3d186fb0dad3236244858a991710146254c8985ca105c1d64c878c8220ca642c4a30ddd320e1a58c0e990320bc63fcc1d12912376010801f003a040417988dd115131f6158807898f724a43428c7990ea253263bc84113f131d60f08bfe988f008400e86f90e7e311a46ec99d11b9255e4ce8956915f254c4574c7397f62522638c7a3106131be4d2887511c60c4a636c7ad0db931ae46f8c69934223f2633c875131d318e4c789911201317e62f8c6313e931964d1887312ce1d4a631c85113c6170c4eb4c618e7e30a262fc5c913ad317618989c68a8320cc2a0883098b70fdc1894c5985be0eb262bc2e5079a0eb262ac5090c25314e60f883298a321f44cf8832989f0da410b89be989b0f4c1d64c4b85ca0cb2624c30706160f9405c4c47843626fa622c99317ae1b5a621c2dd06c20cb2620c877119530fe32e85070c2930f632a860e98771e540304c3990ba20bc3d489f0986f1a5c39086ee982306546074bad86d20804395832f182212a45d64c358c7620ca619c2dd06b60cb2618c6610b4d0f7e1ef8060985f0b741ae832e985b26744934c2b8f4613244188c1d122530a61ba8822984f21444f14c2586da308e0e9823a98431e8c40c8831183f262c60ec9a1133d306e4d7801b03a60c1c40082e305c21b2423780189833263c4c8897c982f20041834c158cbe169a609c993103130464d7801b03eb0ba41738018800726cc00189ad00ca07d444a88c593122312475c87d11d5303e42989ce9237131443cc87912353036248858b0a821b52605c93313222692604c4a30de5243e4c4890e980b30144e14c0788fa1b52602c81113ad300e4fa8c019012275a5ffc2dd06c20cba5fec4a30e52175c37987ff0b452fee4d089588f1f1b2436385330f1e01825fcc6c90d8e14cc23a4bef8aa62fba5fbc7cd0aa601e25fac2610ed92fce3b8874e97e307ec39586f292cb26844b24bef856a01e25f6c1e103792fae12d83b297d31e6c5a84be78dae2f9610c89591342231a5f1c803073e183a5f0c251075d2f7e34e880497bb03540698bd497b70c4c36b8bd991ca2f5e4c0895e97ab07bc0f88ba5974a00125e9c97d0fd12f4609e860e979f11f42ab4bcd819a0c525e5c1eb06252f2636586c50e6e075a5e3c57d0af600625e2c62b00c12f0e17582ed00312f063b3876d052214a40304887809e0664443899b1175224e4498bbf809e21a64348886977b1e6c36b486390c600125ddc6a50a121daa5dcc6a50d4e00625dbc005009e218c4cc8884976b262c5d9c9a111bd2ec63c5878900c12ebe28386630c192eb64008b9c97570ff44184ba98946167a24cc499174f14142314ba580ca219c4cd88929747224c0324ba188ae114c3b24b9f8aee15e400c4b9d84021bca5cdc80916492e565ca8b9990122be25cacb9515b20d0440c8b9790122e2a5cacb95068220245654b9590322e4e3818b9190122ca25c7cabb0e062afa5c2cb8517052e261a68ac6970b2e145c481d3158e2e361aa8a8c97172ca43818b2c97132e141a2834103a62a425c3cb87166a172c5874b878b6a16e45894b85866a0c1c5c1cb81158e0d345544b8186760d0455646fd8dfa2d845b486fb16e51bf637e8b5b0e062d7a37ec6fd0e1e2d9a5becb7d16ff2dfc59085b516492dfe2e085af16692df65978b3f0b562d5a5bdc80710122c9a5bcc027012e054c09f806700c1) (ReplayFast.packedGroup 6 0x2f0c1314d4f9a56162a6a6c2e31009352e34b81d30e4a1b226a4c3f11061351e3d184891a8b271c4174d43819a0cfc66e83f719e60c526a0c013002e15fa69fc31517ba0c4a44ac89500c934f638f86c49a7703040894d398e3a206269bcc7f0cfd34d64a68684931f065433f898f103125464a989509a67005409e8cc49a6328044dc875f0eae20141d48bc29a5f33ec53243a9900614245dd83a90c2934b60ca8cdd0cfe34ae4d989489a531e8c4174d278fd234964cf8d23934225e2690c7d70ec9347e043808501ca34361b5811a99b31e6c36a4c798aca172c33e495f8182168a43eccf1100921de4af887711ca0c4a32dc05500a231e443e865b0cbe18ca43eca4b10fa33645304ceb8116022441287fc99b320244278a6490fb015402886870c6617ec63c857514a629a452586350c2e343451f887d148e33645348a4b0c6a175c68b8ceb14b521d64ae8875134a20ba675c7a3105e269443a895d19d6022c04284eb104611f41b48d1d8daa1c1c51c487d9a12252443e899f101a20bc52b879d14ba01a402987830d321dac40282e505ce098a686ca69149618d46864d1b97f62492686ccd91a1a296c68b8a471a12252443e899f175a34664298a449a2f022c0428d1389461ca42eb84ea9a1b1e8c417899f134a21f443a894912ba34245238d13101229946868d158bae208a689c7a3105e267c43e8949102228f466c837706e228dc5228d118b86343e0ca867e9a1b1be439f8a391a1707ac36b4d098b7e341e2b2867c9a0b0fdc6378bac9a072694471c99111c534064d28cff9322257267ec72119d133ee4048a4a99f31e8c3ce8a5b14ba33de34f876499eb01444dc80e501d602e2679c93712a6239a678c013002a1aa263cca4b19e233624c7cc79131d33c603580670d0e21043394cef8df21c843978a5b14c207ac676c2c7043933ae39a8ce9901a295a673c81114953396422863299c726cc4c54ce1815202bc1848a3c99bf1b1452b4cdd819a163266dc4eb148d33664048a6499af204451e4cd5858e1faa669c79d105d33462be813e999f0e7c09f4ccd86d20cba665c3b51055332610386f6998f081c3794cc58a1a1852661c3f11869241e4d5843910f721ec4834cc1891232fe3d686d4997b19044174cbb8aca1fa265cc5650fe132de3d686d6996b0d6440c4cb3819a32c61f58314995f0b84171801891bf237c4d088a6815727f44da807b015602b45db4cad8bae291c2368a4a90cf266c4334cab8326224e4498064995320345254ca78dd6130228bc7530e9e145c27b48dd8f5a2372652c18f07ea10f2651c375048532761db84389927078436b4885910a013a432c6350c762192645c0170a1921963068a4e90c721944314c8389ce291a61fc575187d31ee124824d0be617c4091812909ea13c45db4c7788a6149423c4c5f83560c8c18543e1813e03ba1efc3e107bd31762988474989f14c423c4c2b9856313c54987131629313e38d87111539312e59b86fb167130ae6158b5e988f1be4014802b13aa1c3438a89ed13d230e634b86c8869f0d3c01f810098572c6c38a8aa2984f15d430a860d0b4e0274316813e978b18b45e24c1b87ba0c22608c4a10ddd301623786c893e307e419749e390060cb24edc9811231274e3b786c4939f078437b49bf88fa1bda48dc3eb03c20c4a46ec3f71061232e34f86ee8987246c36a42f383c20cba011c8cb13ea008c17989c3101e279c39b8853137e0d244e742f38182275c40689e7109e210442888530e6a1c844f889f913c6273c4e989eb11ba16fc1794023866a00044dd80c10046007441185a90bc617842ed89d713a6278c4ed8811101a270c4f3884f1082214c4f889f9139e159446e82f30c82321c4f5899f0d2e21f4489894912f2132426186830e3611f421a89bf0dde074c3cc8c0f0d8d232e4fa88cb1809303e3b787ec980719045d6c3f710652e7e3208c87138f302c2c549ad932224ca465c8cb000226ec0608023003a271c4d685e30bc2206c4eb89d313c620344f3884f1082214c4f889f9139e159432088dd10660bcc4cf89a513d621f443a86971226238c26484c30e3611f44df86f303c2080462e49ad984e232c4e38001137603044ef89d7101a279c427884110a61cd439089f113f226b44e749df86ee208a4e3c9d70b56309a4d9c9a1125d232e00089bb06ee03044ed85db1046232c427884110a2214c4f889f913c6273c4eb880d13ce1cd439089ad93a627ac17988dd87d20fdc62189c691b70b1c10f48cb93b600044dd83770bb6208c42889e313ae16fc40689d30e6a279a44dc1d30e661b1a3c8c3e507c61e42438c70310bf122436a485d8d3220123c8c79100c11f8616f83c7060d00060008c0281f30194438889a800720d421e87e10d05000600080cd138e317c060800301f2217442f48738aca1a0a42ec85d18862ffc60781e1066a0d4c4df820113d6309c1f4881b109e21044f889f90f46190464382f3133e26944e9887d10ea23f44a4895d13ae1a0c36b880d0fce279c21d83b51835217642e885f9906270a42ec33510461be44d78023003a310c5ff82dd07d20ac443989bf06a6273c42f884d10ba11044f189f913e20c1c64381ab133e083443e87291226328a439c6f900460074630872b13a6324c4f546eb92b20d964d089128007000406680c118be)) (q (ReplayFast.packedGroup 6 0x21a6164804f10d223626ebc25f075537563b88b2a9ba7025c0a980bc83bb06b40ee4da590a636926e8c55908fa13aa6e7c1b503660eaa6e6c8010d321a7413283aa9b9711f43774dc99a4a1faa6e3c0470bc6046a6e2c0cd14ed370e6058cdc9b83178c4114dbf83de1b5a6deccd3165536ee3d6882e9b7309841d54db7857207841204d7385da35ca6dac49b0b3d36ce32f883e9b6315d44024daf90162ac26d2cda5165d36b66568ab092672644499858c9a471fa44accd2312b136ae39f8d149b531cfc4114da78ab213aa6d2c80710162c9c5588da383a61f826d0c4730d89367e1d983ab02aa2f026cec3c7088d366e032889110fd36663c1876690fb029443e4d9784020caa6c9c71319a9363e1fe83909b172eac4188d8787e22b1a634c2070665109602e805b0f2d108e2128073084524be19f819519ba10e4634892e9b0b349c5d54cc78d46331a6bec0cd0b76163a6bacc71106125764ae8991134a20c26b8c0fd01f6065454d803f162508be317863100c108b6117822d09d9354e31f86830a76162a6a7c05d00be0f9a4f1c36b01ca278c08d84d71a9d278e0ac819f02f205dc4f185a09a9f168c2d28803065a0cbc41d8c9a9a6306142134cfd881a03841964bf997f233ae01586c899c30cf466fc3eb0625336e4068ab0997b2034594487783d621dc36a4c7d807231f2657c72f0d9932b6408880f164d320e5188078977306042d34b798c1e184422f850c91232664448499f88a614323c8c9e90f222ae2494cab910222c9a474c4170665014e5258ce911d2213c0fa8d531496189c52985ab00a6296c2c4808b010a2804035861716f2291c244884114d22ee43208d4e91d3210430b81f500a6354c3138a531496213c6418a610b5601a44dc806b00aa29a43eb8641104a206c65689a5133e23a44c889a108ca2e8423a8929126625242c385e30b1a19fc07b8a36995b014c52d884f14c21e8c6a9862714a632f40fa4c8394c216ac52d8a5d0f3621045348641105e267c4d08949177219fc52385e3146e065468c4bc7858e1fc25bcc73509da13ac23784b291d3022c04289a5133e26444d089331292162c683847d1905014e0298d708f0326e45008cae80a723a43c08bc70d3e354c32d806900a626e450080550f061b14363847516f2005c2bd8bbb1a62098a5e3c8e90f021a7c6a989b91402292c4088783147a1b1436381cd08de2f1c6ba4b798d3e1bc45bc8cea978726444944bb994c229a43208d088f0323a43c0491985ca20123c0ca5d0f0224625bcc1ab178d24660fa8d530116021430b862714a6292c2d58841109e29a4530879d0c8220bc4d2899f1322268449989490b16341c23e8cda8f031e0434b8d7091d333f45254781909e07d46a98a4b19fa189c52985a914ba01a40358a61108229a43ea86410f3a1bbc417847d138d07d66a98a4b149a33ec53288e90bb615d43c088051402196c0fa85a700ce0f8416e8cd68f03293432d8cfb14ca354c0fa88e9149624643c0869b19d12466525869919d11e062ba85a70bb6292c0338a0100d601546c680ef1b1e33a20faca4d19f6299447485d71496280403581f508ba12bc34b8ce883eb354c52685750cb620140fa86151b020b7c1b2cce7147907d632d8d53149a15d467d8a65100a07d451f88e90bae189c529806900a626e4500806b00aa116428684af178611d43c08a4306ca209467543658bae291c5308565140201ac22c84af00aa143423e85a90f321b8c3e0875514d21b1452b8bab195a1c444cf8365098123a667d8a651082293432d8cfb14ca354c2ba85a111d203ac2cf81f5100a189c5298a4b1a3e28dc2e18cf514d20304414884f10a62984522819516f20fa4190830919c228f41a58d8b01f62694455c991115507d66be891903e92de60338051137228040358055100236145dc83ab027d23a6534865b1aa6293467d8a650c4e294c2ba859f08fa1684043808500ce014c02889b91402015451f8853148a0fdc412884f14c223a441186f916f2201436f8d8b1b0e296c638cd93134d2de604f83e1023a02f416f82e116f2006448cc4590c2923a65308a69147e030419a881d062a23a448489ab123231c452d491991d224244d58d8b08fa292c4dc80551a2e12a452384750b7e159448c871119bd246647288e91302242448c89ab0982362c2368cde97732ee44024d958ec618525dccbb908ba331248bc991122d36160348053137228046c24d51921223a2675c8050eca1d9c28481b91aa11e066a985750cb601a402989b9140201ac02a84a919d620145e18d810c2a14343c087b50ece06e41314ceb8dbe1ba46754d9397ae1b526c8c0c10b4d363e4dc8a01003207d45ef4d8d802a02746624d8b9b0e20c26c4c7630765361e3d1879d14b61a7c52e4d8583762ee41324d8383a608e26c0c06700a235fe051813e83eb26e450081f49afb019c02882e505d204fa6bdc6971aed35e600a84a901de169a6bbc2dd100935d64dc8a01195e20126b9c09d075935c66548a569adf162c36a8d6d97ae24d26b5c2ef100935a66ac89029acf1bec64a8d011065341e2d98d0699f31e6467c4d6598ce20626b1c5d11031358635a880499c7338c40c4d539aa634ba6afc47d0b1535764d38d5b8fde35664c0897e9aa7014402a8d529aaf12246aac5650981354e42886329aa3) (q (ReplayFast.packedGroup 6 0x1c8439a8b169c830ff418a4e3f8aa612b271eccdd15b138ee15e87ee9c7310041ff8892976f04a45db4e37810601fc3414a4f949e0044006800f11d938d616389ae9be326cc0ca8df0922322dc4b28c7b0e9d22964528894800b00cc29e8495000a2442719cab50c6e2aca718c63716410d367188355069a2a2a718ca9106a22ab219dc33b068a0d44554433b95160cec5464e2f9c5e38c45a18649166938c631d8641166538be5ac8b410c6e2d32716c2530ed138ae33386690021151e2a3855109d538a670b845d0b45367e1308d9e9c4f158c2ae88929c4b3894546835914dd38961a3834514d5388e0bf81409c430abc15981bc9c3f081437b4e1d80ee15343b689ff04c5386e39386ee9c3315442a684629c2f00ec01b85a29c2b151c2b84e13832a1a02704cd871c1138461f883fd158d361e4198e031b0d383e7018ad919a62b5a706c79b0e99382e0bf813e9c132b7c5d68ac499d700a46754e0387fa20ca6f5c5550fae35e60398672992b00a4013830a98af1a9c337c2e1100919ae33780750cd53086038806d0ce52fa63f987f70ec928d60c180f0946328c451a85cb0ba229f251acb130b9e29d2518cb57150e173458e4a2d830603ca514c6a10ddd289e5f48b5294470b8440281b1060d012e042804a943f287c546833f14d5287e1a9833d14dd2876075832c94370bbc01b80390661285e02e813e942700a4013830e942300ec01c86f693c306b44f04a0f94da0dac5544a0b86160c2414681d894131ca44114a0587d60cf421b4a038a12118a500c735104527fe3b282850ed927be0ca8353087d278614081d6935f0fac19e81eb062631ac21b49a1867a07ac10e802d0b6e33724cec7031841266e2bb8d7893331bec64a401993e600624c8c9dd133926264ec899a930f27444cc4977939226424a9c9e51311251e4fb8986928727ec4bb493d93de254a49dc9d5128d24de4e28942923b26f449e490b93da24ea484c9e9126d23ee4e0891c91eb273448548ed93c22422151c40518ad07764dc88fa80fb26dc47a4035804a00d200dc01b11d901e601481dc809b0a8c701404b804a0132024c02500910116012804a805b01f4016404180fa0102021c07d008900b60168042808300b40204045805a0112008c01100f1003e0078078801b003403c4019945a00624ceca1b0031266e50b80189333284400c4991941600624c4ca1f0031261e518801892ef28d400c4953945200624a3ca130031250e5048018927b280c00c493b944e006249bca230031247650280189217283c00c4909943a006247dca01003123d64ff801880df01bc00c406d80da006201dc03b003100e601c8018806b00d400c48ed935e0062038c071003100de01b8018809f23ec027400591f60012469c8fb11a501964a38064911725dc445486f92ee21ba435c98910d523064c488c0914b262445248839312220a46ac99b123922864cd88a091872664461488f9322223a227c99d089d06a64ce81a88127267404948bf933a24f245cc99d11d922de4d0893a854324241504171921205c2458c90911e9227e48488b0913b254c4a1489992a624da409c9871025113e485844e8543235415041a9917e06a20b8c8b902e1225e45b817081272274049488f913e024a032c89900c9222e44b8064809f223c02748899112013a437c88b009d0016437800490d721ac0024bf58d4e2fd2677c33d19dd2f760178bdc97ab00c45ea4dc797362d5a43ec0a310f936362be8d8c9af300446bc4d338afa34ca67ec6991bd51e463c6879098bf0b9c62f48718f3621c2634c2e718d131361be8dc686c70d8c67e4bf785be3132164c03b17ed036601780d8832f01fc0cb419980fe06620e0c0810591008601081c081af00bc06b41f3806207ca249c0330925125e0198496892b00cc24a45678106159a5f8c6a317e1010e00e8042808300740204045803a0112058c01f0161345639a8d1483bb0a040ee4e038112380a6d1c36d1b45347e2ed8d1e81b700ec06d4c5d80563172627c02b189d0f8601b83e08ae3022c2b844b3807612ca256c03b095912c601d84b0895f00ec2574477805611da026c035009915ce04585728adf022c2b740bb804e02ea05cc027017102f601380bc85ab022416a42d981120b6216dc08905b5068604381a0809300d402441a3810e068a025c03500952fbe01d8bee81df00dc07740f1806e03c2105c039041503ce01b80f288eb00ac23a40bf804e02fa16bc08905ad077e01481de833f021c0cf420f8072083a108c0390421083601c820c88f300ac23c447b805611ea0ecc02903b1076e01481da83af00a40eb4dd3804e374a4cfc525133d31de0158c769c0f1cdc4114e05838a073c1324e0384fe0b5a700c2e51b2d37fe0ca834b087137f6283860c9bf72c9c4038b2e9bf334944184df78a0e1d923e1c5070d3e1f0c3b24df58b4e2c826f9c4510de5260663f868292d726044b54ddf8eb6184a6d2c853165e377c6d24df1929219fa4b3c99d12cd37be2e78a769bdb11cc3664deb8f0a1d9429286c49bd305fc1d64de784b20eaa448c89100c9379614282649bc714c4365429f853e0a741894de18806191c4194ddf86da36ba446c04f128e22326eec8030759376e01e82b9048525fe4bf8981129d37660668339062e33cc2c8486790ce00126d3cda70d05) (ReplayFast.packedGroup 6 0x240038029092e27dc7b5830b061a27941bb83b51d6224727b5c9bd138a27ec4e88025004e002c004800700520c2c1868375076a23ec21b82c710b627ca7b4c2c71ecf15943f74f6588320eaa13ac275086d3bb677680409ec70aac3b34f61856a10a27afc25f08320eca7aec26507613d6e0c48114993b0cdc1f58c9c9eb31e744184f578e56208a7aac0fd11be0c5a6ecc1eb091237627a9cbb312913d4610586f69e9f0aac132440388063d3606483149e9718ec41985f307d2047c1d64f4990de23da7a3c9af128d3d1606a858c9e872ecc18b4f27891235f24fdc00b000e00244fd8de1926e20444c44a13901a26224fdc025004e00a41ee830c829710f40a58436939b17642d049c18ede332a4dbc799106919461ce8262890b194424249b18c6e341a4d7c80b126d15064a38497901227621ffc18502fe0eba012c00b0012001c0128059928e015e4048988804b213c4de89c500b2284c0058009000e00941ee8986804b009442889e4804b0164216800b0012001c00c89d900ae270401287371e4d015e4de89c505ba272402c8a1305be21044fd89cd07d60ed402b89d90b1226dc4d8833d058e10dc4d7890111fe23f44f688e3122e22e460e8313062a0e445d585411bc20ffc0f080c10122036444a8bfd0b86243c4ea8c470aca125a7a0c6ef19d71bcc3de820a80b3207467589d8804b016401280291e7f08fc12182a505ad3cf60f582189e770b1c502405790a2015a79cc48919b13cde2d88d429e6b32346958d089e6331fc683405780ae2004015802913b220943658f2699d720046758f2693bb24dc4dec81113b123b639484ac80af214c798884113f627644ee800b0012001c79789e513b216ac4e4864113a2350c4de8057004e00940058009000e0b7c1bb8e09134a26a44d689510b1a030408981891e6619fc30c88ec9e67200c0cf81731e52183a798c9d90016002400382dd1e5f204449b4f2d82fa1082795cee708713ca60bc819e9e4f20344f44f258c8238223c3c7870f0a0182375c6eb098d10c60f580cd09121c3401f8d7d126a24e4620889f1aa2087407f84310631151622d854509653c8e247849117493c861f183e500c13c7e1f483ac9e3b04dc309456d8ada13aa78dc45109653c661d682830765093e14d81a7049d3c5e62c83b1055a379278ac1d30d8d3c4e16387190fdd3c461b08bff0656025420a80f09e1f105c1d54f0d83a61e1c3c283070616057c0304f0b94a6003c00689529e130d841954f0786de1f82782c17b01dd3c0e39c804709d13c0635f86c10a6935160078011006d12163d484851a893bfe67f885e987720bc66987a316c9020e04180810fdd0ffe1ff87ab1061248e3c98c3a8acf159c02789229d771a5c75d435186a20d245844ebf85ce3afa77ec2c30fe13bee1a9819508793be61fe899c9def15d42ec8e6a9deb1de43f54ef383ca1b5a769c69f0f061c8c76987669de30fc47584eef89121302776c88311113b9e43d89549bc73b9c260488b8d32378c4454eeb837e3a6a445c6990d961b1c3f98731174211d2240c4810b15066644581989dd3178c5004ead8d8e1b2c39a847498e33ab459149278f66121c63889269c4f020c7134ee79366244a772c119023605640cf4497807e125a771c729190928262f18a089a1b03942ed8d0c892f3a1c2638467092d3b863b28edf904a18325d4c5d717513b761f88e45876e39126afcd5f0de53b6e1f888329c17382c3094ed98096047245ec8bd0c193b5e3bf86c49dab27843b54ed393c21b1a768c4a9128d3b3e2be8ecd85d22012761c61d1d853b2e1f88ec9876e37fa763c5b31d8b1594683814d0d0515862b087730fd13b0e09185f2937f07844df4ec182fe029a45ec17f0c25222e44588bc8a371a0c28d867e9d7f080c19548cb9676232c59c4ebd917223fa75dc72319093ae63c1882a9d6f39dc5d14eb58f061b2a759c5751cd5100620083ff17453ac60ca84389d5f28f40068011001e24da45dc15d0239156e00788fa832f003c4a3408f811e163200fc8bb1746065c2ad86828003007c00e800101f93ab65658a771d522c82755c0910b193aa62ba85db1cd53a9e32889c7124d3a9655f87a315753a8e55e879d157d3a860f58aa89d3f19042c64e9d8d321b1a637c697186e12a45fc48a598de20c214fc1b304c50a7658583eb15b90a6614c829d0431036618a829f114a036274dc4650d953a6651f8a371a3e293274bc7a316053a565af879d16b93a4e582879d160d3a462eb84ec9d1f1a9c12b87669d1b063c21c4e8b8022003401c4e898d321e1c3654e87807e1322742c6970e3e1b1a741c7770ac61fa2740c04f128a189273fc54d133d39f60f58d049cf71c8c61c4e79916226aa73bc6230c422efa2afc6210abd39d65808721160539ce30c8c7a9ce315942e6867c9cdf013c4ba4e6d8aca1e743f444b994b2289444944b7897212dc33e4e6b81ca1682734c1e903ca2e92733c61b0abf157c33e4e65830619c2731c6c90d8a0a3c0eb4e61858e10da72fc0e50659397616389ee9cb707ac65b4e5996da159458c4e438e421cbc721856516cd395e4a8867c9cab31ec1c74e538f4632046844e518b1634ac6834e4f9c9e2c942d68b129c9f16ac2d98b0c9c9b302c4174e4b90f626aa724c4891add391e1fe8bca9c8b0b1c1a484369c87)))) (q (q (ReplayFast.packedGroup 6 0x9dc13e843e8a43148428e8684a0232204016500f83be06f2806c63b105d402e16e8f08a01315d448c4e9f8b563a7a803c1ab03b1401619e870103d61b5c801c9631aa2316a800cfff100937e63ce8df91b253ffe2be857b03b93ff631d8bac9ff711642574ff98af22012001c3f7127226b443d894d134a000a7fbc64919193fd63eb87669e430afc7904ff3885206cc1d94ff197fe10a27f7c57b1009194e06586530b192f462be8bd091b700fc1a988da93a711944e94d818fb2183c40282df1b013fb640185791eed3fae4288d2e9fd30fdc5e64fe78a1218325cec72517393f96163843e9fc720447574fe188aa20127efc30b012a31227edc45d095d1f763b787dd10560ed421b4229866608a419647d98fb234ba51ec13d076121962dc8e488fb33f6c6548a570d2e296c34c8a5d10ca291c39a808b010a1a6c0358a3d0bae12cc27386b70fb229843cd86bb00a6177452985e3146e0224420882b14d2207c42983b5105e090c52289ab147221ec72e4fdb947a219452385dd14a6175c526805500d632a452b86990d36143402987ff00d2019c739c6350c6e3f4a432c8651a3b21045344865909e298468e8a530aca32a452b869714b61a6452e879b0e0a0154035869b0a1a28f42d4805313fa01ec4da8865105e249c4d289a7135233fc6ac89511e7232dc2b087e90fde19f43418a4d0eea0a5c0a685db10a62efc51b8a4503162e8a68ecca914ae1a5c52d869914ba213c530879b0e0a0154035869b0a1a28f42d480530ffe01a403385d3149a12246b78689109618347ed8a688fb3022c044806900d61ff442487d8947b28f45254ce9832a34da51eca3d19d132ee22b8478947b014c3ff89fd00f601a403389b500d6015434c869b14ba14344088a3d109e214c428884114c229145298a6910ca334c4d289a3134e33fc45c88bf1ab232ec3b7882b076a0f4c52183f107220e3c08f86131ce6293a65dc69714b61a6452e879b1a3a291c3828cba9a3b1a5c52d869914ba1e6c04580850e6a13ac630847d1a3921963ff88649fbb04f43094faf8e0a3eba7edc649149d3f666e7820a9faf047408d809501e53f561f488329fa718345274fd189d63c6c2764d9d8112021c6ce4fcf8f0a11c43b2855308c53f361e982df07553f2e3b8874c9f932b1457a8e5b15dd0026197800906593f1e0b08c5d002a02e275ec3eb140a3af41c74fc584c21daa7dfc30b060e057c7df4fc385be0c1c1e8c3cf07a201827e0c2e10d3a0c2c18386c70d92057c2998fbf852201827dec2eb05da25da7ddcbfb0da93ee61ba83770091059609b81649f6f179c02484e69f6b20445544fb3913a26a27d8cc190fd53ebe2dd8e489f5b15f42bd89769f571dcc278874c9f5307fc3784fa7947e003c006801112ed3e9634d869d12ed3e8e37886ef093a081c01d4fa1900620fc2d3818101dd273e1fe8bab06261e644e74f9f814228d27ceca37001e0044006891c9f370cdc1894f998ac6188464a4f978326188c33f4f9590060cac197818101e11516276854509d13e4e5578abf15661c142448d6f0f362af27c8ca8b15762aa455f8aad1c6a2aaa7c7c4dd18b93e36185809b1891208611e882104713c861628892800f001c7904d45800e3512491c00712451e1e00387869e1b001c7864e8b800e3a2a6cfc0071b3d01be003806e9843001c610406d800e01b201bc007006d286e0038a1a80e3001c0384039800e00e270bc0071c2d00ee003803a9423001c5084e29800e38a2117c007045d31260038c4887bf001c1ef4bc5800e2f123c7c0070f1d2f260038bc880c3001c0304bc1800e2f025d8c0071761196e40186130cb618527c5c79b1c913e26324882e9f0f14a42864f858a4a142a328c2830ca13e0e14482d69f03055409f4e55917222fc72a4f7f84d60a4a7bec28104c53dee42980589ef3058405c4f7781720c327b1cf63128d3dd640689089ee7055c0a04d8386da360a7b8c69f0ded3dbe184830d06ea07627b6c6410b56350a7b5c7831427284c4844f63900e242275ac44317ed3256320867c853307a414c86d6988f033407d49fb82f603c24fbc64919a527ce31b858a93db12bc2d3461f9746187c5df464b8196192a0b8c12707de05c2325c64b0b1927a6076833293bb277410649e584c61d9a4eec2b31ec5276606082f293ab078411f49d18c9216324e4c19501f527160c78892937b03041f4832c919b192441944978c6e16321a7c60d005715543b240298f8e198c41f4025854e0b5a005c7f3107d0026158820c800f002c0038009092e27dc01289dc804f0d3c45788cc804b00ac012802700520d8418549b986ba0caa3c8c6991d6900ae4de89c513f627444e48025004e002c0048007005200ac1f588f50a830f4c186402b8a8200aa2c1c5b119b915064de89c5004a0cd464a402b937a27144fd89d1004a009c0058009000e00a42a088e31202125c4fb830b061a0dd41da88fb086e0b1c4f989c5004a009c014830d137200ac4ec880d13d21e4465745418016002400385411ed6272418981e1062a03044de89c513f62744012802700160024003802906160dd41bb88fb123a07ac06689ed13222ff44ea8c4713b2214401f85c7120a254448089171156002c004800713ca0654080884f0032159474385830d093dae4de89c513f6274401280270016) (q (ReplayFast.packedGroup 6 0x6545e688df01f5294e27484eb0a5611e2526c2a70481292e0c08bee948f011c1204a458566014e0018052886316ec2184a3f885a3c9227cc6a509f1287619f8fe893fb1c844fe498f8b9e263a497c2e914391f46001815300c11f3e3e780770fa1222e2db892e88630cf4218486580663c8a3bfc77f111500c60188e6886cb16e41b247098e12219251cc79b1f5d13e627c8fce946f0b9478849fd9d7631ba25cc9eb0971263e1ab898e8c9716c4325455f8b7e157a002c44d000927ee2aa8e1c93b31ffc71449bd8e0a3ce24dac7ad106121c63518e1e8fb31a9c7e247818f823dc232dc2e51e1d0a7e155829e8ca3152c7fd41b9837219420eec1ad1ef903f604e8f048117000c007800d0022242a044c003001e00340088986810b3044035407b813a27ea035c003001a00440078a1080d32a941008b6880cf000c63e4053801e3a2a028c36b1dd1000e035806900ce03f46978d19011228e4001887100f60cf451f40039a5e000c68c401f81520c22001c8710cb6269463389b5135a32a452b801f148e1f640288cfb14ca26f44ec846f0f02000c68a880506ee07740e686c7104e3fb2001ccfb14ca26f4438807b003e291c029865b134a319c4da89ad011602145268e7309d6178c00149d9803e291c029808b010a13b427385d71ce526f6438807b1952295c00f8a471a2e26f24dac01f148e32a452b86f90e6a2064532465b9a5e196c6548a57003e291c4da89bd949a26f47748002937b29341bb8003946e292c51f88711fd6294c4278a611a3a03340ca864100063a7a4dacca914ae007c52387350cb628fc7f58a530fb2022c042806900ce01ac2eb84ed08de1e046d88841149e3ff45344871803e291c6548a571fd6294c8098a65149616ac2e18a4d146e0ddc68a465b803e291c6548a570cb616a48098a6506c2280232dcd2f00f70b746548a57003e291c7f58a5300a602241b08a4b147234547748a4d146e065428f807b129a25544d6887b109e21045308a69058e3a7c4de8efa8a3f004c0e68c4880f73fac52987d900d2019c035807b0cfe18648008a4e88d718ec33f421b9156232407f89d90435007e00f884f1a5d10d621a8682858716cc0fac48909823eec489405585d6201200fc01f00aa12d423a845308aa00547f58a53149616fc2358a69058607d453085650fb201a4033806b19f2147c5278871100a019c0288ccf0cb521c67f5882b00a6218228fc63b0c32320433e446b908234ba1b2c71710e2122465342c39a5e11ac52e80550ede3fac5298a610aca007c25a8ca914ae01a4035805310821f5423a845508a230dc52d87050a3d07d64298d2e82d71fa4055cc191031007e6978feb14a61f646548a57003e1b140558a610aca11ac52e876f0d9205ac0fa8a4d0586296c38288410a3e07740e683648a3f29843cd8feb14a601a4033806b14d21fa44bd897912ce30743a68cd309de18d431d8fd28587292c034806700d63f8c3ec8ca914ae007c36280ab14c21dbc36481bf02d629347f58a531a96214c51c8a450e360b1c65c897d1192085451b82bd8bb6277a10ac03f06a6087a0b5c01f1952295c7f58a530fb205ac52d86c50ede02ac2358a6114ba159469783651a9628e438d884114c23fac5298a690f3a349c521416b803e32a452b8feb14a61f64362876f015611ac5308a5d010f1594382879b1a463ce203dcfeb14a601a4033806b0c6a18dc5278fff1b01007e67d8a650df2021c5268ca914ae1cbc530873714721c8452d8d1d09123fac52985650b6627f403d89b50c821e8c7dd894912f2244c76286830fde1fa426384c1057a0b1c161851f007e08545df86db003e2f5c0b589a71069290e3208cd288d732a43c18a56862f16cc6464087810e29846548a570e5e34ba0f2c2dd01ca0d7c19740ab99521e3452b40878df232a452b8cfb14ca1cdc3908a4b015624044a6897d134a021c66b40fd99ce3aba043ca5b147232a452b8069010e28fc07e82dd06c2347c67781cd041a00241958cf507d20c241da88531cc22912043cfeb14a6292c2df8565010e28dc68c83431fd6294c4fe807b136a0b1c0ca8bc70fde3294342827d0f4a1e9c75b40879952295c3ec8087010a0ddc2ed811d03ca29145e3876f0d96073417e902683cb0ddc4268a690f4620c45d583e91b3a290a055ccfb14ca32a452b8737147202ac07e833d1a3103f651c85891d320d4c68c40ab8df233ec5328ca914ae1cdc390858906ca245c47188c911563fac5298a4b0b7e296c51c8565062e28fc74c82dd06c2347c01f8e8708d6119c67781bf039a087c10d80090586079406080ab01f933be16e8c491fbe004c00443179952295c39b8a39062e28dc01f8cef1a310c5e6548a570e6e28e43908a5b03d6021c04283770bb6046c0608316a04f07744024e6d8e3639b2651c4590c1902266548a570e6e02240428ca2a04b0dcc1854ca383a6328a811c36d060d3e6e1fb8f9aa04306d4105501f8e42208a80ec1ad03b13d261e9882a87873d241e140419b360102809cfeb2026294a80dc0c1182b15d460a501983f20caa80bc3551031405639f84ec9ce711f47f58a5300d2019c0358a4d0966162c22d84591ce507762bc857703b91c5668088348d5b1c5401f8353032a0b1c2b28683129a253c46489171ab2087c74386ad1971404e2e08a4a84fb) (ReplayFast.packedGroup 6 0x2d5a87ac82b079a2182879c641169d43c6183830d06e602e2877c66321cd43b687690ef14ee16dc59250ef8b5616c453e50ed966a2c842e18a78a1d72d7c874c80d1659439e87284fb2091439630890e3873620aa870c8091561437e360869d05d6005c23a85250a5618442ab83a709621b9c0de50db995a436c56050dd88f211dc29584cf0aad436e4038ab8a1b30f5c03050d78cb205dc34a44d989b243562958474a1a72f541894d8187a23602868c17b013a03ca867c11d1c0e012a866c5c10b5e2d6432a8b409fcf15ec7f350cb83a60db418750c992ce256a863c7ff0d2e168c2d085511fb543160f487b10dad0b0600782c08a830b7c2a0507980c20f6483c45b58c6e16d42c550c38f8220fa860c80505c20b8c01d50bf90020c2a850c69703f6428285ec6970dde1bdc392820aa177259445350b98af203a42d350b78d2e1c940e38bf881571c5c1aa82c70155274e6ac89db0fd2274c2604eed8326065477640ab8b9602ac65c50b58d2e1c943784bb782462eda730c3551cc142ce63b84e6a0971a5c82550b181ba0e12857c80f121142b6173806ca1570aac19950a983fa0cca6f2c1bb1bc9199e84e86690ccd429e20f80e706654296254803aa10703b48414667a13a199c00650a38b92171453a49e9883e27a25cec6971739428639286f2a13f2544341450f9c32143a160c00d0022250a13ac2750582087a84ec0eb0af2169a84dc5790aee250a715c66901da107c0398c690dda38ac2d3857900d942662848f04a12f347c1d5509585ba0d746cb418b8316224a849c011001a003c4c8509185ba0d743fd508f8b9e1c6483f9062a11b090411f828705ad422e16e835d14d1422662490878172016c0ec48cf86b200fc4678818a10b073418550838f961f3463e50818096179408c4e2b9c5615dc2d3507f98c62062349c04b0232044c34985e4a0fb046408981510d26067a640c417107d1a066408680a0f70b8c17089428e131eb43845079816e0c223fdc201065d0f6e3fd87f705250f661ed83d900c141de307860d026e140c03050758ffe1db44ff829ea0e715ec2be890aa0e30dac1b480489bcf0f546f3506f86ba0b747df506da0da29cc1a08a6ea0db0d5c1a38ac691172cfc5438b4b16122bcc56d8b5707d618dc445506b9f2a07e401c5069837a0c1c833c28304cd41963d68875196d418e1638efaa0c30714183505f9de2392c7fe4e3f8de238fc379505d8092139212ec25d001d416e1f483eb159a0cac1ae835f152e29e4163884513de2cd282cc8030392415e1f1830ca0ab06cc13380771c42414e37b86f10e4612b2828c20703f21d12827c3b1209b05f40a043cb8c6a154441786f70f5a2ce21e4c3cb07920182825c723010941264158d9987ae0f5403042798ffe366213ac27904e9411e19e81e318b541164d188b91b1d410e1d38ec486770cd4185833a9f732d5c30c8b4a8007000c7dc4fbf80063efa7e1c0031f853ede0018fb69f83000c7e040078006001a6a2c0031a89248e00189228f0f000c3c34f0d80063c326cfc0031b3d003e001800e801b000c006401180060042715c0031c55278e00189e2845f000c11743df80060f7a5e2c00317890b2600182c88f1f000c3c7404980060122022c00300892fbe0018bee80c3000c0304bc180062f025d8c003176141061d883ab1ee705f47b9503f8006014c0068011001e00ec37a503d86ae16f440c41219112048444a503b8d361a744a35039851e0c320cbc0030022065a641c0030cc6199464150378006074c78a86c90a663efa81acb7507ee2c1a2ddcbfb0b7540ce56881eb16a140c61fb83149aeb1e8c3828d74a05f15e407743d180060f42148c291051e0c3a816c8010ffe2f7c34d88faa057000c39484e709c6178c024502980062ec43b350278b3e169c2ec80eea027000c2bd8061178a13fc306500180060f5c1ea839b00c22f1428186108ab7000c008855a9fff000c0038ffb8f1a3682525c003065e1bcc52586f09fd7153c7f4c5750c2a30543068fd382ae333a7e7c80915b53f1620c83ab055e20fa6f4c1851bd13ebe40086f314523df6159820a9bc7378c2c74f7185d2004c5ff8361012a282a792c8351e47340436b47158f461c546474f1187ee20d2787c6411a853c163b58765055e098a451c003001e003400888f491431d94782876881af0fac1a08d3e8163035c05888a111453c163538ec5855a098a760ccdb15713a664b088990b6619046464d6d8c82351a2ddc1eb0e1a1b622c8c4890b7626f46b685909d1720043ff81831d8139ce36286cd09da1a7402381d69813152c22c850a8e5b1cb46044e6981d60cca714c2ed05d624da70fc7cd107d333e0bd8cce9b3b06146ce4e1d8e461bc26cec17d0c1d360609b83b09aab011c2f44233800608cc0244d2f831e389a68fc2450e9d34762eb86509a331eb48024d178a4e143267dc5ab0c6e19f267cc337196133d619b83491519339e0c0842099af18543068157027d333e04e813e99531c4423685bf1aa91bfe37f86fb163531f6001800d1a8931be5948c1990222aea380c6d50e021bec55145238a86148c2b74c1183123132534c1fd06552726057834b139129960cf81a102b2011c08c4a61989a011c0cf8159023129762d586fb091211b42b28de31919296e15a87d294af0cdc2d580cd015e))) (q (ReplayFast.packedGroup 6 0x2cb28c4cafb15ee2c0c4de8b06a30f01d44cf913ea30b0edc1c8518390122dda8c0c115064204721c2c40d070a46042bd857d22ae01b421051818c1e18340be899f22ff01dc210438590fa1b04359840d083e45fc401857b0afa00e401a803722fa0cbc30890f9027e01740aa815108ea3ab418684dd0e7204541c2517f900a183c30680a322fb267c2298070a2f70b7418551798cba00440068e16a2ef03ac252803aa2e7133c8b1c4510959438e04e80f09ec70dcc184487d881a31dc43e90e510763d8c42890e29ec721f463b9163081a45cc7b183cd10553d8e872883b227e218432b8f62a2e721f463b90e51076103442a90e3a2e615ec87151758f5a39228b9cc7708ee13748b885750afa30828b8c613027a45be70b8c20a2db1cac7a8516b801a00628b4c5bf1669459e01b8008a2cb07ac5de516390fa31dc206915721c52e265c48adb066e2c225c4cb811711451e57c8341159521f663b913f081a21f48a3842722c3214c8ad515f85ba306a8a3cc77227e457450b9146a2bb198c8aac60d21df15ec2be8070942f00440068a1708f13d8e008800d1ec521f663b840d22ae184c039915522b61ca443e90eea2b737ec8acc80d10122d8287cc09721f1455e2bd857d00dd455623b847b002a285a807c4cf08a211da6eccb6715462c6c56c8a851bb22cf22c8c0cd0b211c9e1638b00881b1c9c00b840d201e1a74360914122a2003c09d81850c22267c281826108ea1d9c39187310fad454617582b12293096c0de51418832106c007500f881a0bac393801708f231dc23b805f21ca0614007806704b6452439f8f492282403a8a4cf4921b545063ff90e2a1cf2a745ad8b5d15a626d486bcd011cb5382e5958acb15f22c9c5968b29152a1e74802440d802e004c20687ff0d6611e463b805d1c161832206c7272282136c26e91490d821c8c39c84730e6a1cc4873899f227a003c86b913d001e4544206912f084510362068860a2a720cc41891010f46441a8a8d13d001e44e4208882b229f001c1da8f919f22202c8a6c811165d452e4088ae2a27b0ad41568766a1cf44f48a58185001e019c15681bd1006439c309514b8c2204c40078067055a06f4401860ca2931c9c8a084cf002e11e463b913f00ba44f4009800f027e0ad430891490c2615d4438867310a220ac42a88590e8207146a750cda19a2cc28a4c013027e451e41d8610a28b21ec8315143951a418c5375141802e11dc23a869d0d820174292913da27a44fe0c2817d0c2144f6009800f00ce04fc1568613100606f289cc41f083a003a87cc153027d419e55d8ab3156e2b0c55f8aaf1d3233025c3cb87163a2cfc2d98b5699232d045b58c91163d0d962b2836499832aec5598abd137a2aba393c72700ee01d400b86f919821a7436090f909f6152c283854d1d5a11d426e84e10e461ce43989067225e109a833d123108a419a89aca9f15da2c0c7228abaa0cf004c1f48b7d1056001c423842105ce419c0de81e106520c7c89d9139165a2cbc89a90dea277046408d8159017944e6894913521be44de4088ac0a26b264c4cb8bd710f644cc5de8b05157a2a847228aeea2672d445768b0315763b24540513190162aca894c811157d40ce8198a9aa24715d42cf50f98e4e01dc03a90f9084e214c89151259656419459451238e4e330403a807721f210ac21386c10d3a448c89485550eca4494239912f87be20aa896c3d922570d6c183512585ce005c23a9051224944a603a801321de1842893c4dd099e167a892c1bd00be099a891c0750e4e01dc87c8857084d44864048b2aa1f31c9c03a801318a643be09f90e782aa20aa660c72700ee01d463b8013002e11e402e813f18a6109c220c4411055314e33186108e7b2d7459b8b5b19822c52393d0ef002e1c9c39d872f08ed1c9e87782eb002e0fa437c87270d3a1cc436087330e3e11d429287d90e7a439c31a865d0cae2df47a4885710560e640de81e121ba314c88f90df20ca2dba86fc34d103143765bb87bf90122cc239ec7310cc61efc87c90de8e4f43bc00b86f908f231dc23b805f0fb21c9c39e90e30ffe437487391211e92077a890c82b0c6a0bac1cc81bd03c244845bd8b6f20ca2da286ec6630f7e4372890cb77100e2d8a88fcb9116d144764058ac2a0c30dd4830511b86ea0c1a879d0f3166d441e5a88641167144065ba8b3d0c822d5287dc6a3100943be88090ef05d6005c00983e90df2441c34e87350d821c8439b847521f6012c02e85250c6a197432b87d910a63d244158f29017a0e6440d881d023a06f487681e12222445c51c87a3106a269467f8cb70db62c6488cc489167528e651c8b40a22f2dac5818b5116722a7c5b28a81148644567259062a2273a644de5111967a443e5ba8b6716da44243d68d6ea21b2dd45b3906516d944265b38489163528e658f8b7516e22dac51c8a88a20f440487782eb002e0fa437c847918ee11dc02f852b0fb2133c394873f21fa18d487187ff1e9220ac0ef8399037a078488291072212442e5ae906516b5442638a8c6ea20f2d9c5b687ad1e4944165b1880f1585438e8718612a2072d6459885ab1681440687790e70cae43d287fcb2d10122dca87ec7d90f9e155a87dd0f90d821a7487782eb002e11d486f85250fb218443e783a70dca06f287cc69d05d636c287bcb3f0c82) (q (ReplayFast.packedGroup 6 0x37f632f9122907b0b7c6fe440b870a104437c8c4f18ba1acc36084cf09b61c8c39c87310816189c41e51b3a27a09648c3c7670ed6141c3eb483d989e339c41e88030afa18042ff85f9230e44f43ec876500e21f5a8c3c7cf0aae2f141ea83b110c20ab412a840923ad20f641e913d23aa461c283876b074e18528c3d13d0fae461c3b3483d87d220f487091af96ee2dbc5528b6916e646cc56d4ce78a623f0c2218860907b1014430440b870a313c62e87310e721c8c27086c10d663e3c20886f910fa339c20c840b05b220f45e2900104b20a4a673c62719cd346e12a8058872f0e8c1cb829299cf105c20c840b05b2106c1f48ce70afa18040798d1b070244ec5e291b907aa0a4c8c9c255128d346e4018b7d0a620f440b183b100c209548dd894699cf106420582d9178a0f5414983a3100921f632f91d088570b7c4024411870a14c443e86b30d82346c89e842b1d5a10424fdcac3157e2aec5579193156510ae00b839913f6061400844118822346c43e86b3227a1b041c28531085617fc62e87650ed61c8c39887d721de46bc12b80610c52339a215c3850822346c43e86b3227a189c21551d58bf61d942aa87d6a27315940fa442b8d821acc2988c5d0e62339c21591d3229d339e8a7900f10c1104668d887d0d661b041c28531107a0e64756841098d731ac831483d8bf620f43b24411870a189c1c28d1b08220e662bd83988823346c43e86b3227a0e1462e8f8f09c21ce439891d523b215f42ff87650f8e44e4673841123b7003c8eb5139883e44e48eb51d9a27a47644238ce787d20e042108ce702ee046c8dc912ca3b3107c402919905ce0ba48ebc057032d47568ea85ff10721d928eac80518ae0b8c02c51d3900a315c171806c873300542848398a3a331747c784cf2245473e7388a76a38f2cc48e2c8111585346e8e3887d238a005c68d8185070a1b0429891cf178a189c3398077084e09ac1ef84450525473e43e91c51a3606141c286c10cba004415682a7178a20a414951cda1c2472e5978b77163a2dcc5ab883318fe34228e4c1850cba019c00882b50ded471e41d8d1aa38b346c0c2838510fa1b04359853118ba3ab4398883b178a189c8a7800710c2403c222842b055a0a4a8e1c2e105c6385a68dc3851a3600542bd8453073146fe59591bf16614706186830706be02e28dfc9b51651058e0b08163061946be03a91aea37b0d748bd4cc199822afa1ecc3d92195346e43e86c10d660e1429886f918ba3e3c75684e1099e1c8c39c87311a362f14313886107be11142218293229e0c1c15682e104d5453e870912da26e2cba870c80b21c141664048ae2a01f0b7489645af8b9216bc53c4d1b8a623ab430b846522462f143138b7d201e211c82c80a923762cbc5b78aa516d22b6c5b985871a36459282ccb7d229e15f482c91bb972a4606404899316562cb45948a9515962f5c8b2514f9ad6108415682a7229e0a4a807c6270c5a2f14298841f081e10740cf900f100615f48c080bd0172001c1af8306a3030fa48c091b920b32cbc4a39059226d46e64048b2d164a2a5453b8af9211f0d5c84751b786be45ea807d00f233220128dac555002146be03b842aa3330b9c1748070a01f35ac4cf800d07330e6430a4d6b80ea05f44cf861490fb0e142988c77201e313c65d847b002a15ec26e83990c4e18540c2883b22b621f4339807710a6109a43ec5a3100a0c944298422881b001c6b5439982ae05f409f4385870a21f420686b31d720f541eb839900c214943b55187874621726fec3d10619103643e8385081a31dc89f8fdd1bfa461c8cc883d0aaa004423b807100b246a639d87290fad46663b287690ffe0e9c3095187856a2e840374dfd8c1a18443ff83a70ed521f61c2887d0d6644f42068dfd030a27ec0088a170e6a06148d751798aea45e26fec38510fa1acc89e840d07d21be47f38a1709ba133c39c84730e6a1cc48728dfd131200dc47d8947003216944c885af1d7244bc1da8007130e437c631cc631cc137f62be8dfd001943960be806d0afa183a50bd19f21ca11d243ec385081a21f2450cc1d1c0521f663b913f10fa285c877860d13f6155465d805f1141285e63b8a170022184c23c87ff21cb017c782487d856a38b44504385881a21f43609187070a466441583d507ae0e5c1e680610a4a11cc2388fdd21ca00e401b8635107610a4197881d235146ce8b291b19a0226d28d7c011001a01628d6cbd122fa18328ccc077055a0a9c8ab899f1fba184c037839b026e11c48cc51ab801a15347ee51a98d6640248cf8fdd128e01c4220871f2345469e1728fee9fbb15f47ee44419286264449e893b0e12242a1c2c4410709130e5b78b1d16d22a9459f8a870f5a122401f84c2a34b169c2cf85db01f93f265768fc9151d468e3ea806aa34316e42d78b0ca32f465c5984ea39d462b0a8cfc52508a611d28bbc5a122ee448a8cecb5516a22d4c568916515353b361ec830c870b461c43e86b3081a0e14211842700ee455c4cf882b0c260554766813ea3370e445795199852601828cbcb1f0b5a2d028cacb31161a2cb45908b29232712246ba519196e22c7c5ba8b411f162daa8c7c0b5014d463616e8fdf065d462e5bb8b6f163a2cfc5b489b50912340465f49bb800226ea1c2c83b070916465958b2115962c345948a770b22) (ReplayFast.packedGroup 6 0x8a4070906a9e4f15d432a860c8d2b456c4158e5d0d66076c90f871f0e4a1a545528b731e4e0f748964f2790560ed458482c715e6467c793876b15b6091475e4695a43e456c392871f071a20ac72e86b303b61be434a8a1790c20f74870469590560ed442c86948f870fc473046958f86467c23a8a171e4e48243b2805d0a56004c32c87990d2a16a43df92231012451c40c52239316265c60e887b1b162a3c5788adf158a0fdc730521fa2b60e344158e5d0d66487c3998914a4433b6c74b882ea43f20ac72e86b30e8a467c5f4521d9a922ab2208cb5115d2104457f521b85ba397c6775213a2322dda384c6410e1147b657083f115ed4776419840b0f5a438a7c5c5a10aa212ba707ce0f1f162bba898cd65134935ae5798d6b235d0a7614e8af4a2332bcc88c918a986315d4618511987e22c22871caed07e22c0a7c8c1831f21416e1fb8adea0ab43dc5bb4f9182f618427c5ccd315e105460a88d7e869f141c1a742cd859a0a4a77cc3451df13c9e3e1919f142e48243b582e718d247b40c186108057141c0154eb18c822b9274bce97160d35f616e835d060d24568cf8475142e1d943b591ff00ba004c12e80750fad18160aa8d7e871b456c35981db1056210c1c6860520aa24540aa8d7f100933064c98bd7101633025d7cb651632396488c84c0922b183c3098663133d18161c6915b10560ed442188470d66076c5d789150cca197c41b9173100a47c43b2876721c614940dc800700de0ba43028474922b0e345d7915b10560ed44228843108e1acc0ed84650df2183c861860d023e05542928ccf00c2001c1298283070a40a43cc8805215a18142578c151afa2e1c5798b1d16ae2da459f8b7316122b6c2b2848907d6130448a88b9233535f65c38b811032264c5eb91dd103244c44c989db10162e526abcb5110be2c4a5cacaaf156e355c55d46058e723e421c6d15b108a210c41588470d66076c37c88030aea15f45be838d0c0a3e0448986350cc620dc8b98a111cba11d43a28d4f23ce2e545b78b1d16d22cfc7c58b72972b2e544c589b310124842650cb3919ba2a02489c83f23ee1842302c3b522b6211c36086b303b600a490487230e7211cc00389130eca181441f49138afa200c9068a45001e228c04580890ab600648589212871b456c422857516fa15f4401882b076a210c42386c10d66076c23286f900e6199482a806d1f06430c90d84750e8a467c6a7876b0c2209140d9811f23da32845798b1d16ae2da459f8b7316122b6c2b2848907d613041c688eb122532865ca898d1326262c4cb88b913b626cc43d921d1afa0dcc11c8809007a2c346508b2c9afb41b46be8ae5167a2bec53c905b1d6135f67938b1b150a2b648848d7c9e4f3bbc4048b0d16523c9c53b521d95d22bfc56883eb0719486e4158e5d88e6001c8a742778fde09dc3f445bd94ee2a5472e8af88b5f16bc59f8b2f0b622a1a2d7c5af164216f453b4ca7970e2c745ab8b69167e2dcc2b284890db7329c36d50558cca01cc03a86c10d66267c30688030aea15f441f806d0fa61c8c3728475037a017c82a5219801a04d412980609ddf2b245688acd0aca3bba90bc381022522c64588962a42b2b246468ad49ddf2b247778ad4a42738d47d6521196522c8459283171619483e5a98bbd16a148364018e2122ad482e05a8ecc94a338dc5285209a33e285c8ff800ea40f452c5555201a4022b2a393c7271539479e1ae91e6a40b45645974a1180d621c45085203812a00da900c3eb15f1097609f825d0aaa18428ffc765055e1daa8fecaeb17562b4a8fdd1f90f462b647018af0a3f32bb47018ad49c5b1f2471651cd80e61f5a129c7c904a61d9a856c2e92159438e861869f0f86199441b87810ece0aac03546958c221a540b9813e86cf47340fe832b06660d9c87151f78a9e267a8facadf07ee2b1273cce79071d47ce2d180951c2d47c6353825d0ecd47be35382570ed547b60bd8139066606cc03650b186660cac8588036a3d7168c40280eb0d4e00da8f1c60d23c6184a8f4d0f906193e7e401833306560d7c7cf51e7865a0cac01b820318f947961fe8acaa3c705fc87c51e1891e162a8e6c00d1a8a014c19951b596ae2a1c2e18b2e97032e045c48aa89ad70ff456d4ce7841e09a415b444595d60fc458044118f5a3522205caef07e22c121c2c00d027d076e1c28411081611142bd845308ae46d46b581db0d8224646738bc5239a214c21451dfa3b220c468091dea3b347643d1879d16c9477e41889a71ab21fbc8eecb671636217c59e51d996ce1eb45b651cd87aa0a9a0edc411088a46d42bd8d6b08ae114c20583850a6211ec39f857b19ce076c5e251a78cae155a0edc91910a60f5421482a703b62012673c57b23ba4762222c3850a62102c22286b30d823ab2222cc4f0709076e16f81da881710441c285310c2e0fa4205857b08a611448da8d6b22b61b042378bc50c4e0f541538011234e15cc8ef8ce710c2111414983a70c2a18d48e651dfa3ba20e42ab51a7881610442bd91b51ad6456c3608385178a0f54153845710ae210c8d38428854f0ab415382929ebb104c1728f5ca36b115c229857b0ed644f45d083a70c2a06148da51dd8832198c00851d98c2a0e9440251d784b21daa8e8c557002146ee59d864116a546e62148d6b830a35aa0edc2eb03b5))))) (q (q (q (ReplayFast.packedGroup 6 0x2ebc4d24eef9bde067c86780f1065a10c48ec8f23175e26944da882f09b218d487e8f7703c22ef44b088791dde0fdc4088af89e472d9c629911688632dac5538b1f16822b74585843115113c1e2ba8def0afa24ec8398991003224f44a9879b227135b658c8b6d1ada2d4a6a2c223056d0f2e68d83cb21b5244e85789368dcf01bc038806d23450f2e37383ca89b340d456c43cb80ae0f2c26e919f0aea179426c86c11a36244a629cb0307ee2b52489c5750962314c2be87ff10aa21146a243cb87961b9e2be805900ae20ac39184750a56467c38f86c10afa200c3ff81db0fb2244c87a8c531e46195c30883a1037a1b9c37291a69227200c3ff8913076606f430386e5107d0f2e90d84750a5615d4258919f0d8215f43ff80571a360f2c42a884518a635163a2838d0f9e469c7a383cd90061ffc86643cb8afa01642ba8b7d00ae20ac1e68d1b0afa486c23a805d017a14ac8cf86c110061ffc0ed84650df21f6491788430e661fcc0258f070c6a181c79483b304b606cc918811501823e446a283cb1316437c88f8b1d167e2ddc8ba8b6e879718d460e89b30b1a2cec1e58b40a4632df49185233a42a2b32783c04b0aea2df42be80bd0962200c3ff86110aae04ec783819f01e60454918d0e10987130c5bb522fa33e015c3ec85751056346c40187ff03b6119437c90f512260ecc0de860703c220fc3cc90e1194d486e02b904988e641227f2cb6d160a3f94550517384c20eca873cad316020fdc873514985be1a8c0e281fb1eed346e02b82df03b645242988c4f18ba0f44360873507563164186813d1a361f428a4cf4900ad433600781f71eed3c1e00782031eed34665948a9515f22cac68c8aca98a704ec32c861092270e8412d891318a63c1a791c5750d821acc8b98f229eef45240074f23942248348d14f078cca003a220c441128d30ee56d8b0907ee462a1e3c2df078e3c1c7bb438d8fb201c412ec76523fe1f5a02bc05707ce313c415885304ba353c23c425d87ce313c02b882b07ca001c292838d07c60ed44298851109e207486681db0df211dc39f87291876097440291e31e4642fa12ec7290e7e48a437c87ff04ba483e705880d20eb11148734c3b871a310c78480c1199e078480386110c26486c31a8deb20ea443491691d9224a30ec4d289ad19fe1b5c9078e9f167148b65b1922b901a2cc26bcc0771af1489e3d19004922b480c004425d8e521cec8ff8d210eca3c143b5857d235201d412e43e780ae1cd439b87210e5e1b0435990cd03b6119437c8ead18ba467c02e805f10a62454415838d10a20ed41f38db11bde489c914922b15c22ba45768fc91d322b92915d1d91b1626944d5887b175e2d9c54f8b031e762b525d7c91719fe46745d78cbf196e48ac8848b3ca45733fc48b8eef1df207ac2448a96a4532bd45b58b75154e2c2c71a8adca44f310c78480c1199e078430886352322476441789a5135a33fc2c686d7167148965458d0b155146065458aad19c22aa2690d1ff069e34828b4c7210e5211da866c84100ad42a64078aba9f1f0b741b0917b100a3c8e0d88a0a9bb32c6c5aa8b3d157e16cc6ec4ef99632459454947618bf620fc8fb87c90ec20b641494e4f95d620345714def9c9e2c3c8b48b2090fb0c34183837701710e364018613117a35fa02bc6f922b61acc360838d1f1e317426787230e721cc402b887d165e44dc5b98b7716d21e8c5528af30c4e14c4430900f15b607ac7918baa90fb453c313862d178a14c41f18861201e21f42ba91c321520c1c19a836f017202542d2865d0cc217ec00691ff1df218d48668e0f134a33fc4048def23393be68c0881890fb403c5be905910122cc45948b2d152a3be45654057a2b60e3462e87310e721c8c25a86270c5a2f1436086b308ca1be4423887d16fa015c5178a6315e62da45b98aa516ae2cbc5848b3f24122b6c89b922387c6285a904c2c703d60cf41f58ce111ca239c4718c4117ae2264480821d194a3bec0168c0d0dae21fe43f87a71121015e423862d178a185c5cc9059243e43841f18a1700ae02a4904521fa02e1a52904c98d131630b45d9858716522a546708aca80af015c18651e790f639128a3cb57163a2ddc5c38b3f20aa321c6058c8ca153470c76650459006470a670c1eb19c13d0e171894680af0b8417180569cbb3d0c4924a1785ba35dc2be91c08d2b202454a438da2b60e344158a170e3e1a5443083dd229d1a568ad8a17071a1a544158e5d03b62164392871f076a1b0423a8d4f208a2bcc5b78b7716e62a94584879d058e0fc46a489ab10f63cec21b8adb066a0b74196917b065641449015045a0b21efc4048b2b15f22cb454a83f10f3a39847258d48942f0e3434a915b105639740ed86f9142e451c5ab8b7716de2c7435984650df2467c23a8b2f00ba16fc8228857223215d430988bd0c0a36c2822cb690f5a2c7457983b50df21d145b9856503ea2cfc2ba86130c1a22f408f8ccf0c6a197430283852152334c8228adaa28f2ddc42c9119233e3c9a50bc38d0d2a456c41591471cba1be450b873310ae1efc4048ae3161a2a545928af907e20d542e59131237d1c2657d8b030e122bda8a3c38d0d2a456c4158e5d03b6215442c87450f9e1b048cf84750a56353c79384b1234e451c4048ae3240246528a3c2dd237a0d748f1857d23ce) (q (ReplayFast.packedGroup 6 0x342454a8b29159607ac8924b9595462d9c56c81eb22190f261e483ae859b00ac42082cc945b20345af44e18df21cdc39a8def145a138490888111f262aea270cdef09c224d44d689db17ae25345ca8d571022341c5864a2d967a2c8459a8b0f152e2bec6848565058e356c4a744e196ce44246b7436590d60482166c283005607d42fe85f90c6a14c40ed86f9178a18b431382cd1af2005c22b836508f612d426e84e10e7e1ca48ea8a2d04d6214c79482d9195a001c40e880505260bf416e811d21da3bbc7a3920f16ea299c5198b4116162a9c57a920915b932b66568ec09b4b203455c4a2d8df23c645fb82e510a63c1a1b2c1f50c4e2f141668457002e35e4141802b0c6a14c437c86c10e421cdc39a91d51a3647641b2826b105e26944d6885305b20a4c0039067102248421b2c1f5050600ac39086350e6a1be43138bc5059a115c6bc91d51a3637bc39b804b002a18b42fe81db08ca3c645fb82e510a602f4516881b103a04647778baf134a4332166c1f50bfa076c02b92411e320bb46104283805607d4298810d8e5e1cec23d405995c22a4c58b8ac919c22bda015c02b06ca197c0ed81f5178a016491e82830c4e18b431a85310c2e456c22b8451002a1b04237810d1b06453c00382cd10c1360e15782ab0ded04363608745021a43845ab8b2f16e62c745bb8d0918fe4332086c86105960f7c14982ab21960db46c180b9021a111a4e2c80916590d968ad828303ea189c5e2802b00b2115c22886350c2e1194360846f138a198c332801106ca1f3437b882917c30aac8c8436596fa0d945ab8b2f167e2da45b98f3516390d964048b2d16562c345928b2106ca2ca24e2c1f50c4e0a0c430802b050607d43138d792476076c2988059002e114423789c504d61b045e285f907be0a4c1688745229e35ec85e49c58c4e2f142fe83d51e3231645cc82e52476218485e874520ce20446d24283a2b600ac42181db03ea17f45e28059050648f45cc829504da189c31a86170df211bc38f885717c227d45178a6316ae2cbc5bb8b69163a2c248ee85bf124e26a44a8855f1f2e271433f4be18e3e215c399805908de00ac0ed81f50bfa2f14141923d1732189c31a86f917c247744d2880918ce2a545868b2515f2172c80b4be190861efa5ccc3d517c10a0e42181f50c4e18b45e2802b00b217f40ed828322b5130e16e91c085072df400a863508ca1be423787330e3e215c2f28f290506465c4c59213243e2e62141c04b07aa3c6462c82e5017a0e04870811d098500ae02c8457002e07d42fd86350c2e076c5d08bbb005647fc3cc9239247a0044332817924863c14141827f17d2456c6e3cb7d0df211bc4308447066a437441789a51352319c4a888191b8e19f45b985651639490e12c8bc480b307d42fe85f903b6015c6278bc51fea0164920c2eb04aa0eca02cc2ed00b107d60fa80150af6114c22b839ea47f04fc87c8f8100b63dba1cfc82b0c2622f4402839f1f0148f632e8661002148ee2aa87d4a473195c32c8010a31346245825173879245cc03052379f0247a291acb0d0b962c928cbcc1d1366477458f8b4116d6465c64651dda3ba20ba918cb2f167e48be24485ad1add486e4068b2ea34f2af45958b0516a627245415191854a0a4a8bac3d1075542be41990af19a613628b9c251059945c656d83f7161145a65808bad15a544e62e28b129a8b09446a28292a23f0d041a28a90a15f2c145d68ad69dff2cfc6e4ceff13490d3e2bd88bd069e47fc0084d89957e20445964d1ba32e46420fac1f500ae20ac68d83d5215d346e4158dc91b1207d402b8d1b03b639fc7ee8613073e214c420881b103a213c42888051fea45bc8b481b70656447a6aecd5d105d447e37c84770e7e3c1a39ecb37162a2d8c39e8e99169d445e5b28b7116322cec5a991d921b73a6442f4ff58d6620127d6cac31576419455e4f4796a62d6481990649b9337244158d8903ea015c0ed8f4707ae0f5403088411036214429291709b1320ac0ed80571f5a436c7a38ff503ea346c6c44f478fb2182487e4d89a22e3d1c40086091b11445e63b91169b730bac6dc4ff59f5a07d402b86b31d72445c2928d98873b0bb41ce806f1fe9445e309910587421daa87ec2eb22e5436e6e48fac83ef07dc15b50cda3b220ba7d6cfad1a36436a7d6c05703ea1acc02a8faca15f18343078525026e018281acad707ee2c127d6c1f500ae346c8d68e7f1e8f3f747a34f9182760eca7bbc2ed100937260fa805720ee0f54415491399a61e746e446db8aa2155437b43cb85d61b9a0fac0571a3615f40fa8c7707961f6448943cb83ea11e468d83cb08ee1cfc39d84e109ba017463b91690afa15d440181db0df21b6c429881d10a23eb47c88f769f5b02f40cf811d01e23dde1968f079e0e4412791c80f15793c1e705880d21cd3bbe7918b6a8db721041e541f5879645a42be857510061ffc02b81db08ca1be439787370e6a467c0fa87d90eca0e344c48039127600dc8398991003223ec3cc884b0b5a0ccc24489531f5a15940f586da83eb1ffc1e586c11d5a14ac02e857522d21cd4258919f0e6e1cbc2be880300ae346c0ed84650df2214c420881b103a21446f78f071dde2c645b28b3b16e22d4c72c91d903e93bbe8338def017a012c777813b1f22184489d832d0c6a10c48888f2319a6) (ReplayFast.packedGroup 6 0xfa4328909d18a10d366e486b50d3a1a6c400885510ae1cc4399800b0df20d3431a839b088e20ac3fc83d707aa018429a8609135e37847508415194d3a861d98f4f216137864058abb15163a847d64447978a17f41ea8f191bd20a9c0068de0873701d403b80710cba46ac09e8b87178a3c6486f83e923750d361a6869d0d3620043ff900308822f44415860f03ea40b449e890b0072261c1cd8e5b06663e92220cfdb0ffe18ac69984470881400e03a807700e204f45e88615178a194478c84e107d210a486f909d237537266e48b7700161b2c8b9911c9b93002c365917310aa215c39887330df246445b48b6f154a2c745848ac10f5a0d4472d8adb201243dc59f8dc9105d396e0f590031cb546ee4c58c51983a314488389b52375465e17583b3056e04ec007519180161b2c8b990e0947b0bb451e51739e9207545e24f7f83ae0a3414389e107560f1c172813b1efd44e62bd850908c61d942a9825ca0f3126c23150758af63ef6307860d026e13fc0304f7f841e0adc0084499893201c2202c3e9080a46ba1e3c9e1078e075a783c36f20f1065e00681969bc7200c1d94dd785ca3ef26e3d13d1bad34661f483ae997719442d349ed802231f44f64ca7882600320b7d0090d361a740b78be1a13a111a4c8c50500e122c6282801089c348d42e0913888831a6c34e8441132219044a944db82c64702223c1f50b4d0f9e62c83b1055a09921efd03b100a1b2c2bd81cd128d05be328816f00750f1e14683ae83eb1a6c34e803683b72da465f8b6e801707d4298810d09ba002a02bc371141500ae8798b628017456c02b802b03b6043442381f510522f14861883f23ee1f2c0058e1f0d821c8c3928c5d05b2005c7bf827f8af6004409d861480af456c0fa8627021a0f1c02b84510c5a15ec01584530c2a333c00a813f18622df40b9807300ea005c5e285310c2e076c37c871f229e35ec0038861217a1e643ea8bbb04fe111c6e3833520aa206486e9059131630744048bab15950f1e8ad81f50c4e18b408685310d821c7c391847510c200541e3914e85a32c7c5ac8f6716e904361ef884107be214c01581f50a620b4423d84790af61cfc0868c770c2a18b400a8cbb03b61be41f38ccf027e01d412e8cad1886136c4068d191661136e83a8b6287cf07d429882d108f611e42bd83df021a214c39f8c77178a32ec37c91d71232201416f8f0687bf456c168c2d1108207d431384db07ce11bc015857b08a20b4431684530c2a333c2d38531021a214c39b8015027e01cc16c801700ea2f1436086b30c2e119412e826b0526001c83391c723b213844088b250c822c821edcbe104190b4626d83e708de1144229857b08920054359802b03ea185c0ed84650df218b43138615023e04fc03a807305a23fa44238b7d108620fc3cc87d321fe2eec122914f1aee0f6c4fa8a6316d22cbc58e8b3f15b62d5c65384890aca3cd46f1863f17b90f6e82c880916522c84586920110be22c41ca42d189b60f9c00a81f50c5a114c2bd802b0c2a04fc03980750c4e2f1423780170d821acc29882d110c207d426d83e708de0f7c29886b30d82005c2298bc5002a18b42bd802b0c2a04fc03a807305a21dfc36086b30df209ac1ed8d7721c2484a1edc531081a0f6a892c00723810f7e0fa84db07ce114c316857b0056185466784510b4d0b4642b83df0e8a09741688f7e9feb384414e4d5795de2bd45768adf11ba2b1269ac04b242d1d8654b8b391a162b3226dc4db1082136c6ab86c10d6607d40ed8bc5108e0f5469a87391fea1d848eb4ff583b607d45e28601005617e43018ff48c03200c3008f189feb136c69a846f1aae00ac0ed8615027a3fd4175883f00e2376603787d29a6b07d4359853108ea15ec40282df229d2ebe59285651619136e6ab86c10d6600ac0fa85310c2e119437c84db0e6e1cd4756804b233e00542bd8451123218540ab813b00c2475c886862710a6067c40d881d234a3f5c6f790671dde376469a8431175e20445924baf975e19044d290ae9a6b3bbc5a08b35161e2bec53c8baf0aca065469a4dd9a2023762886c3d105be21f226dcd570d821acc01581f50a62076c5e2862d0c4e21848b99191099e136c237839d0f9e44942378d33221946468cf84750ae6475c2bd84510f9e18542ab813b002145d603691daa24b155c2ff86030bf144368ed813b248201b26abc6c1005607d42988731233e11d42bd84510c2a055c09d806107aa1fe43f98d5707b53e4e54a81eb159512c63e784b10aae0b04007808b1e16424c8ec90db12753d1e41e82df050245d21ced1d704b2180c28392411e320e741d74e719632172c5a94d5784a247425cac03b006e16922fcc61524823c64176917c89bb1c84394847a859b2044556428390222ada015c02b03ea17f42fd85f90c6a14c40ed86f905060b3432f865d0cc2355c26e84cf0e6a1cfc39485a3197631f412e8e7110a636c465682dd172a483c6ad4e7197322f126abc2cd0cc2197432f865500560a0c0fa85fd0bf617e431a85310c2e076c37c847b08ea1acc3908737002209740258bc50c5a214c5cc8f291aae35dc68691c7219a26a44a88d891d82204455b8aaf1ce229b2760cb25239e2c326abcb951aae356e5b58aa716e22c2c56e8af522ca2f646704d57972a42bc4d289a911c633fc4a88059233a))) (q (ReplayFast.packedGroup 6 0x1f0e13a816f0fc20ed44048a95165a2b8c3e18af8918705bc13a91d910122b8c6a48af88ff326344c9870992ce35643a683c996da2d4c72c87e8877b487455541c184ea47640b7810d0df20f245b48b7315e635ac5b78adb07fa084c39c8bab163a462c4d289a3134e238c67f88b912ce35640ed86d71b7e1584241848703e207041de876f124636143a6862d0aca13bc1eccf2716ad0ef60e98b7314c628bc4fa85ed0d96200481d808d10d6247c27b874d0eea04841c883b520461f820e0c1f115e6298c51789f515820f64584885916ae15943f782770382235c46c889110c62efc09283bd23350f668c28cf902da02445ea43c984ea47640b7810d0df24384384873903a61fe43b789230f2618b41e483d910b20db40a98fbf1006183c31a8e0f138a269c6ac8809097b2ebc3f443c9a3b20f244d28cff10122ca45968ae3161a2b2c57c92010daa36141a084bd13391fe60e986cb10021fe41b68c968ff3074c365869d0d3647641e489a51346238c67f88b90fc20ed44048b290daa1b5c4048ae3161a2b2c57c8a4913ae26246c78483090e0d04818808d02da2f523f0c82b0c4e2182384c27523b205bc37c880915c62b2c54a8b290e1234046854751866a3acc7124709a3b22eac7e78aca89b32bc45d58ad88793362c6ab416f84ea05bc3b787830d62248c3c986bf23b204dc31683d707920b7c7e18bf71e2e0ec41f4844322a209144308709001e195c30884ef09b22da45b789b50c521d42384c0750cb22de21e4c16f12460f5c316813704ea1e0c3ca86b10ede1be41e487390e120b94151900907620eb44308245055a0fa420a8f5d2316003c32b861109de13668ec84d91346259c3a891208e1347648708b73163a2dbc384885916ae15943f4897b12f2259c60e874f1062091468c470990c230ec2ba8c3c89b3110426c90cc879305bc49183d7026e09d43c191d90f261dbc37c90e116d22dbc1e482e507620eb412283e90e9e26d4314c96b134d0f265b48b6f154a2dcc56d91af22ca0fa4202895b0792259c68f44d98c6a0fa46ee860e84eb04343c6816f229e09d434c86cb03aa07345e28f051d72140c0034275a29e21543c6816f10ae1cc439986f904ea20245948bb50c5213643d68b2a89b31be4399873110ae136418888550f1a1f6c08686ab1efe206419a87e1122a07545e2882b0ff2001c2898f0109de1c24550835516091c2660389a5134633fc4b386d70e9a1d4c139824b049a1df44b888c303e60d543848afe980f47746a484110c822bea26cca8f15be136480b4bb59e9e301c3d68aa115ae2c14738911f19c22ed440c4c079b16269467f8f930dad09d68a788550f1a05bc42b87310e66043437c89f5145e298c5b48af3154a2c745848b6f16ae44641f887ad136a26944d489ab1192238c67f895110f633840ed8cb71de62b6c24181e105ba18a43f08c0703ca0f7c19a8635150e023401f8ef1032a21ac13a83bb0a362222314c629170d3dfe4c9898b17ae30746a491dd15fe18d43208c0715f53d3e7e48d011aad3c3606388649463342c55246298b5215d46e486291462431c34d869d01d645ba77fc1d30d323c34365491585ba1b2c185869b0d3a2452603c5751b92301c5f04eb3816e0c3a750c9dd135e080c8c34de18b4e134e26985a094631954314c5a90aea448c75985a10ca228c430686150c52333a6e4c5751aed329e8398d4d121531462ba86990d9620144f081af05d22eec4a349af836627724c8cb3f0fe716b459747e185ba15d46bb869b0d3a1ad448a90be89b3262c60e899317ae2b845768aef0f5a32fc42f882f08fa2b9431a857517c235da086c6bd0219111e419882f09b21e8c6294441a3b220c2202d17116ed0e764c8915c86a30e94282861482df002c0b786990d9645cc1a8913907362f1475c83d700c2140c7ee838c87371a6414691b3073a3ae21a8c6990e661fcc1a6c9e10ecd05be86e816f0df247641a687ff10021a6c34e839b16d22dcc5b7903b027a0d4439c8b1d080a43d430b8bc507aa3c6451e83e9048a20c48e589a30c6a259c30a84ef0ea510163138bd10c6a195477f8cd286a304f45b78b69080a189c7a48350880b43d45e28f19080a21821a8cac1154a189c5e888590c6a195c32c8b0906a241940068e5b03c22b6c20990b087370d3435a869d0d3620040b7839b21ea2f1443090e11ef61f8409e84431e310e6e3138f4921c10d360b791d900161be4365919116d20d3439c81c703a22c745e290f510560f5c030839b128e2f4431a865524610d368c88b6f16d2002c365917302de1f3c37c874513c2110487a8bc5051a072c51e8861069a251a220caa522e627845608627105621641eb83d505b62c241a8806103ae396c2b581ab15b614d427d9197080f1054209800e873715ec7de84ff0d163c021a6c9e103ae0a3451e857b09323dfc2048407002105be86e8dc90d6a1a7434d88010ffe215442b87310e661be41a6903b027a05bc2a08bf7240602cc1f485eb218e462a0b7cb6f16122a945b48ac106a2396c56d816f0c6a41940f090b107d21054209918b0cba00320b7c13d17a205bc5e2918b07d23c621a6cdc90d6a200442a88570e621ccc37c834d1e920f4c2a0830709c20cd440c898b183a0e6c31a85fd1faa2fda1cdc69d0d361ffc2208071027a02cc5fb86150706) (q (ReplayFast.packedGroup 6 0x2e042f281d321a20fa46ce842121f2358440082e105c61814365806f02321dbc224906d1032264c4c5899517ae2ecc4578cc1137628ac84c8ad69457262c5d9899317ae1fe49188a2b1a7f202469f509996762f345414d61a04a0c3483683b5103226344c988b917ae0e446604cc596a606545414cc195da2bc45708aef1e722b925c0cb81198220625f0d21d21f243841c2c1d3237908d68b887410242456c423810d178a1e5411a826b21c20f8c0ea86cb10021a6c34e91bb107e0c341c19209016601b2135cbc50f2a18b43158847243a48d41c282d91052486413591991ac108d65e28795021a0744365883f10520a9c135823523764382112c121108e36cc84c82250c1e183487c8cbb17c2333c04e8d8d01fa01740aa81f5246e143441588050ca2005c35f8dfd05de042c1874225824242646d988470c5618b411287451bc2333c30a8be11b1a33125f0cdb3246a03ac19288b117be00da112c829104a18ac5e28db3108e043439c81d10d9645fc15388010d3a470c5f0826b22ee08d4112859b065d37662be857b21de3762834d23520d200dc01c8c2ea0d30d7440187ff038a07e483452379bc2333c04e805d204e126c2864a5f966e2cf49188fca9457297c5158b67160e2b643d780d6a4632ce43cd8b3c8f872c9c3e18b289a7f2ca459092311a7d45fe5e28db3213220949044d3f965228545248b211a7e2b2a6c6c07522fd33166f08cc50bb236340775235883a20fa918c49119b1426684c8db2a43b107c41f521980ea0054282813f0c291f0e3cd8fca8e8345c43e187410f061a6408686cb02de438290bceb90c1e0a340aa80608f87456c08687830d321f0c3654c3b9bc230ec0748c7c987730ec01b8de0a427280c2818764a41f1ffc5e285ff13fd48261538420a3d32f1441481cf1af9479e1af80f0a3b715f4401854f21de18440e69236a3a3154c2a7846300e1473e03a80730fa537de3e38df69fd7154c7f551cb813a363430a85270c1d470e34d8fdb0a1a3fa282ec5e920b947060e88e88a377200435a8306a2331a6488c51afa3e24864037426b9d121b2c1358292a323123c5ee518782ee060408d4cc59bc237f4667849b198943d687a8b68a2e3210c090516f8a4e18528a8cf9306262b2a88fc7ff0d6a47a4307426b8d3a09aa88ec699227a44663b381dd0d9543d66708adaa1bf003c0088908a1b3436458a507996022d3c59b8ad320f229fa86ccb5b191a2cda858caed15ca323457050a396522c8442f8b0c870b0e140088cc4a133197c0c0817d1976185283cc195188d32ee6f08cbaa0d7106464b806e9b2b1ffc09e8d9514790c665d9831882330dcc8358118a0ef0dcc08e906b84620c3a816cfbf20470c3405b8382923f15ec48f501d88364504008800d1311241e64483828b9f241c4da45c98b9e172459250198aea183c6f0809d1f01400e291856f0a921d927eac25914790fe61fc8e269d6315d47854ddf826e377c65b44119d6210427e7c4fb09fe12ca7d6cfad10553ef616f83d31e923eb67b180b717613e961f48fcc9eff15d416e8e6b03ca397c32e866100cd3d3e2ac87ee9e1715ec2be906a82b705640ad83089b6b36d48e14d1983b206c40d68d188fef1fdc4154f01855a0eb277bc4ef0c2133463068cd10c213a3612883aa9ce300447854e2599e23dda6eecbc50bf617f41ea825923ae20041d84d9f85ce40626c7caab1db62ab26c0c1fd00a535ae038850c84af005c35290988387070c12b82929aaf1a9428489fe9a3f140c3ec4d19996e140c3b54cb785be36040304c978d4e0bac6cf47b38f66124436a4c3d882a104c0cb4c3b8d4a142483c408180fe020421e455b801a156a5dac53b0da9236646c8de721b1280e003882a91b30eb41d5813711b125c631a8aff158e29cc3208ef715f5247e3528a0291b3096403044d381d6134c84e48c5978a41da3f9c5030a691f865df83c31d1a2e8a13ac28120390486090915a8453030407f41f381d6126c01d41dba14629dc2e88b0c83832d9c65b8b6c8243048486e416f838207ca090c10d04ea05bc09086990f0644e436581db16d22dcc57987a304521ce40e381d1163a251c7828bc50afa140c75c912f00c2218458481551a92183c4d286350caa26b459f87f3191908a655287e1045244b23f0caf316e61e0c58487e11a920fc40e089ab23ce2b023e1c1d321c1076e08681210f061a64365827502de076c870822987ba07ce0ea8bc51d71076e3c187e121c2070614687830d32073400385031e09048611481c102422364896412184522dbc0b78af304ea2dcc5b481c10622476437c8b0907e235244d289a3134e26ac67f88b91ab221ec0ed8cb703c2048456082dd03e61ce40e9918b237a15d46e48bdf185e1a6c90141f396122dcc08686f90e8a2a9416387eb0fde1dbc2ac87e1076a001c21b843b0c5614d419a8353031213fc48a8a8710c2073418285df022e03744a3412194c628bc4fa86f9230a0edc722838f154a0a6c0d382490e7207cc58e88c50ac2121c0904229838205bc08690e105ba23643e1835d03a60c2c6be83e5000e248c31586cb0ffe1a6c34e91e3240613ec1148c2f1b3a019a46cc2dd06b60f7418386bf11af0754461cbc510551f0e0e090e105ba1be446189a51356319c43d87c30d621e4c35f8db11f7e0cd41af85af1031) (ReplayFast.packedGroup 6 0x2bfa887cb6321e62b4c0f590df867a341274bcb0b15f62b1c5488e971c2219040f58f2497a7214c42782dd12c21ffc2be857b17a63dac3c48bb1104e3efc18481ab016e3e5286bc73706c21ac46bb4099813202e2868cc7d001a44ea83bcbc30b0d41a62ba860f0c1a19448d250579fce15d430688050ca21a9c2d3909d006d406615882109fa72d7c3d18b62827f18544ff80a3027e01d48e6423999fe08e43b04f0992ce3832337c69d0cdd3ade8ec879b16e11ac635a86b112293a86007916a9bb32b2c5d78d8489b32db45518ad921ae1362375c6eb0da935fe5ff8c4303c20fa48d88bbc9a9f37bc59e9101221d3306170851e99771a64365913903aa073478285071976455c6a6806e99771f5c88c4c5199fe217c5904c3b9bde2bc459e8b1b15b22d541fe8a5a90f300dc5ff475d86c221e2143c81b07bd083e9018a0a80af1d0c2ba81190bae167c24d849f1b6a3784893896118ae20141128c3b041e480c3ae876300ae108c15b82db050e0a241864bd385ba3a845ff8f09030244f42134b9f801a437a5c3c1ab0071296e2448b9e87bf15d41ef85a092c30d8462b82dd1f1e201400486a5240521e67548cee8c0b479457143df8b3e1944112426b96561eb4598423991c633fc42f8058844b18347e98614823304646288b6f22b604348b88b7302421be4422884716ae2c2413582130e722c742b28225239e2cbc1ef85431fd61f4c52282af055208e45e28829104a074414945438b7e15945b4879b14c628bc4fa8b3f10be12244b08cff1ade21e44a8897d0c8618fc26387ef0ac209dc77682bf1d6e1a121efcb6916e62dbc3cd87ff0aea376459f81c710be1b2c67f876f17a5089608c812122e231444228b5716e6456c1358739163a1594109884716122da45b7879b14c627d437c8cc107be089459f8b8710be12244ad896119fe22e443c895112fa131c3f4856104ee3bb43b786850c2e183c415811f076a466a1efc11922b609ac0908c51021a1814896426b8232456c090917118a2043437c8745154a0f7c13591cf165e150c7f58de1239640ec4088ac1067632ea2a1d1cf165e2a944238b09108a2bcc5b78b731f02150c52d8a4510222b046bb82dd2076472c1994543965e154c2a785490c1a185482e862d199e04fc6bf801300120d7c89b426b82322a941ef91710e8a456c0908847161231444228af316de04345b986f9044a3e0490e826b0e82183c306850523322cbc87c85430a96201482e86b5102246dc56043dfa2e204645b9915b0242211c5848c5115e62dbc08686f90ffe200c2be857b128e2cbc3fc8d4f107e3e0491a826710222b040e683df037a1e4c18f8fbe9f032da456d90f517b245926a7d15b021a1ffc2bd81190afa251c3fc8bc5165e200c090884722e231448e78d4f23b644da6a7d1cf021a1fe45e287d31c421afc0e6882b1a9e3e045bc4c51a2b6043408c8af322e22dcc5b481210d321e0c4238df70d962c240b78ac1076e40643a28aa513c238d45dd87670ed62b6c3e4850318a2065c259841f215a2014422857d2006251c82e81ab01c20cca80cc6990f061b2c8e081c7178a095c4a38f050afa140c90b45ff978a17fc3c591ee9ac32fec47e4cc187d220fa5c0c7eb0ea325944bc4741a43a48d40cb4119a2e21d048ad810d02321ffc3a891cf1bb21fe45e290e123b6073490687d28ff31e540e586ca8ea304642ba88030ffe04848b88741108a456c423810d107e438419d86050e8a1d4449186bf0f26209c515830d0c222de405b85230a9641723a8c57d0af6200c3ff882b0d96073417f90e522ae00dc00484208c0b1ffc19d883f0afa15ec401884720d2074c6c686cb0f26209c5158b7886772f1441281d50d95046609091710e8221148ad88470df204643cc91cf0ff21d145c0860f0c1a20e4277854f148a438465d8b7d067620ac515876f12461afc16e875120b220644c6898b12ce2ecc3a68be0867743e408f860502aa333c199905920ae0cea65dc60d0c1e406491b82dd14552e068b8874122b6043408c91cf178a18ac3ca90e103aa0f8c36588010d360c3411a90f90c292dfe1668af88ff304848b88741108a456c0868119239e1e6442386f90e7213845bf860f0c1a20e408f90f909de153c3e98a45055208e42f28cbb1702074c66088010c0a054436590770ede41b43fc8818998313846b0902520da20644c98bd71982415e40492009977422c87042398e72048430686510c1e32ec6fe8ccf0bd6042c08481550472300635f882a96ff45c43a0915b021a04648e78bc50c561e540e886cb10021a6c11a861521f2415c87042358a9e143208cc12122e21d048ad8225046a04648688b7f21c128ae41589230d7e28aa5bfc60f023e21145bf88470df220fc1f48d9d084243e419d82e105c618146bf806f1056112435f87511032264c4c58bd7176641645f08c01223f2d9c69fcb0715b233845514c01980234fa5f0cb65160a2b5c6708aa086771be440286b5223e0cec1da8819131a265c45c887b07222f82673c01719ce22c2868c2350c1e04843a0915b0c1a487491a88b121322014358882b1f02003427d800721c142666bf919900ba14325f0caf1151e398456f4119824208d430684ef0c1e45c43a0884522b608945f08119107d28ae0a9830c82331ce408686f922e204844238b7f023e)))) (q (q (ReplayFast.packedGroup 6 0x20345a7526b832a418c342856524ce2a7458a85d71851499e647899903c211f42cf881f0bae011402c81cf047d496e4068a7ea32347645948b2b164e382c37d87711852175c6ec4f0f905218b430b885110a62054916926724b647648768f0f23223eea933c36105ba3124402830919e202e28c8d19124c7203459b51919b1626a44a889a519fe26b4471919115fe47968f28ad0a323190474f8c951c6e19fc2c580230aba44540ca8cdd158d44565408a6f14fe1bec8c886d69f7743b45928b2115f229dc595864119d2290a787cb55160e2a148808ce91a91009e4128bc50c562144429884f1082015c7878cad004e3aa4028926720ce471c6c481f315da495c7dd41f3a1d2459a013ccad1e1e0c444128bc50c2e2144429884f1082015c2f6926b0b1215d493181bf039607448e391d9222a2bb45718ae915be2aac5788a71151e170c0ca80af058e1c1c0f98ae1004e08520f9c5d70b4207cc2cf51159b1231c44088ab714da2ab41de8a8b07e24452935d0ed238e4764935914b21da471c9358811246d49ae5598ab714da2ab41de864119d13c3e5e288250c56214c427884100ae3c3c6569267238e49a66c49181a3b244d69038ff51b1626944d588e310f644d467a8811230133d657c8ab119ea4542933c37d03a21b1c366869b1dd211d2932c5db10453c3e4208825178a2144429884f00ae32b4787926303a20dfc8e38d1524ca2bb456f8ac5151e2bbc92b8a1f1cb549968e391d91b123fd46c589a51356238c67f887b17c244cc92b8bbd244a20447c952638aea1b1c366869b18ba175c2d0859f093e4962787d0ed24b648dc86b91c710222adc5368aad1e1e2aa2930c3f10b9d497e4068b62980f2ca4598826b164e1bfc60344d996ea2d9c8ec84d8a21f2034580910f153949767058b30a4b72b8c5748ae515be2bd45388f6d158937166e28b20a4b308948e5899f0a1a07d49275257a4ae1c343828aa2a4af2c6c3838a92a4ab3f040e98243047e0b3c108525395a2338454d5251895e3052927c5290d893f060e68fc098a31e8c3828c50a49b467c76a433986720cfc536524b83d649264728c410431491e1f88a5aa48b07345fc5243a33e48e68ff81dd0ed5277e2f189dea46f2c945908af916622ac453b83f11d96392c643523186ee3ba2913c6991aed48767138684a433363441f52098d361b128f7c1af0d8d47966598a7ca3bf0df47744cb3867e32ca19cc337067229ca8e6c7051629470e2eb80fd0b41312616e857d0af63e545c38c48a383025c0a980b8a3370d8441185d7233546f61be8822a3772a9c7208a8ca3370b7418481610172005484e80eb125e12bc5ff82b100ea109a8bfc80d15a5459e4088b28850f37bc5868a9516422ebc53b8489050d44e62448565050f00fc375423595721dc455e4119802a15f411a861480af015c420811880af0464428811900ae1cd41438410a22f03ac004441190a61cbc39b87350df210446c48c6f1f77471c3d190e915ca2a3c5708ae915be12242b282c71f7625e43f750e99bde353c72190d7956620445904e439a8e12243208d7507e22bfa6a7ce971619104639a88530e5e1cdc08686f90a3e32ec6a78d5b0472314c54f8b511606390c16391de8473476488b8239134a42bc6c5841099771e0c65d4915867620a48dd451f8e6e04341b082dd21ae15f42bd916705ba073428f9085122a428e05b89229d2f20445574c7195c62ac45928af918e235247258eca980f2c345908b251d32428a02bccad00ae297e5948933901a2d6a39ec73d10a621446f78933162a2d8c8798d47166d24ce91587a30eba2b9457090db15d11d763d18a5f1b151cf642790ea83833adc39e922b1266301c87440578382015c3ae811910a61cfc4288def1d2e2c545b18445169e296c59b4e978232214439f86f924563a5c874cae515c62b845748a5d8c82297274bc85110a61e8c4998c079a92297e4d28cff101a428a3f9c7f3140524ce3d18af715f6436c57f41c18232213c0e08b5e8ebb046439f82868383046442790e880af0464427874300ae0704875885310a23a5c2ba8de10bae08942cf84590a960a46286805d0c56333c3074099851e0a4404c83068383015c08c88510eba1f0c0e0475d85ba04641b0884f0e8615d46d8875d1bc208940d88461041d1f0e4278eb710a61d0c37c917f227203d4499922d109e1d0c2f182dd06c21be46a489a51346269c4d68cff12ce356436a86d708fa07845ff80c112e21f0c54a8a9b1d3e2a5a3e1c0c10df20b1c66a87ef0ede156400584e502060c2441480070a6a13bc3b887c314be3a7c5a7497196562cec74f8b5292670c445858afb15f22bfc5828971180e16ac6bf89a5018224ca89cd13922ff2b9457a8aeb151e2ba45778adf0c820b1c3b88912a27345c489c917f16c611145a78a7f222a35228bfd22b07e245fc5a98df98ee237e28bfc3f11a92269c4d58d5910f633548318771150545c6580916b901a2be20e0c11910a6015c42787430df22bc45ba8b2d160e2db48ec8d49134a26b467f81c1197e078423e8bff22d615d42eb859ea2d7030459e8e9f224f21445aa40578232213c02b8853103a21448758bd31d2f3a5c57a8aeb151e2b149138ade9d2f446437c8e97224e44e654a880d1539449e887880d1662489c5655119969e2d6454d8ad1244e) (q (ReplayFast.packedGroup 6 0x2b7c5388ac50f4619046e18f1085a343b47fa823922a6441c56a89a5135a328213cc057004e07cc420836105ba31245e991e90c1e18348e08503000e0c2211cc7a321da362c4d288e313aa498c3d18d8b135225444d289ad11c608e45399283158d08e647191e5135a33fc47187a30c823a7c71b858b0046124488a8cb322fd05560e08841004e214c4278057195a1a643c186c7047205546c489e10ece1e64028913484731a643c186c508e6400c4299207047248dc4088ea484731e0c34c86c50d8e11bc429923704723b3c5c382d1100a3e548388369103e278427582790aa63c6a168c2e71e5d08e691b8d8b134a49dc86b41c19082009c02b8b310382497c0f9c6990f0605bc36341c19082471a0aac37d1b81009e02b8155004e15d42ed92650b42167c1ef83770936127c92c8cac804f055407a802710a2214c427884100ae08e41b588230b52178c02081f305a2297c4fd81c109710b4616e8fc11bb6074c00480dd006e07d42bd8d768383301c93189fb05a247646a489a519fe35b44de8b150df607024fdcb5515e22cf45839247163507ce427884110a621440aa80f504720dac02b88230b52178c020906713f62bb40f98b6693f7055411c836b00ae208c2f18851109e210442980f50b5201046c490e909732ba45728aef22262b82168caff15f6462474c8af680832d045b58a3314ce2dc45858b5916ea2c7c3cd8705091226f42b28d1b0dd633fc31f864312fa0b4416382bf008108e64208155004e2144429884f00ae27ec1bb8c1723b208e457689eb144a29645948b5116062ce45b390e3220e2d9456a8d8b0b5626944d189a9135a22e44a88e9f0b163e647cb80d501a624cc7e090730c1e047c1c883950772092c126848b911212e4245886a847305544fd837718763ba461d80571082213c429885102aa27ec60b8377004e376c0e992570471376e67c860d233e1b2468ec6cd10021e4c7df4cf98ffe15ec5fc4ccf8ede36845014c7186ee31447748b0c9877015c427884110a621440aa89fb182e30ec1bb919a98770ddc6e08c3a982f0ddc5a08b6b16e22d648818b750f3648b460b897d18de074c9188b1f0e0a12242b282d11bb61baa637cb6b1ab61c1c5534c1786ee33fc4de8ee9163d27ee90389fb18dd2e064088ab293f7214c0aa8841109e471c7fa91d91b1626944d5887b1b120c9c65691351022477c4fd432791c62be45588acb19ea314467c8c9d161a03046084155804e21444298841109e1f3c02b85ed1e1e305c2c485750c1e18348e184ef062234740608ccf013a03b402d815503ea20ac6d88d770ede0c741738325064e42644118d1504d222c42d482b70572393c8ec8c711b12476460c8b81106226944d188ab12ce38348d34b81881647b470687051701393e5988b6b15122dc45858b5916ea2b0c70690bb139134762d08d1d0b4d305e787802710a2213c02b8c171e16393c9034f0b86c20b7462488230c1e18346bb91c10a4645ec18481d30d76001c7e78fb69c9f213c42988511c9e36244209237182e009c90a927922a6268c4d5887b1e1644ca93cc3f105993c2e785836910222adc5569273a0c62a2a785c9671172204455b8aad157a418c5458f0b0c1e183408f84ef072227047065215902229b2727cc1710823c3c0138057238e0d8416e8c491f822014307869b2382250c8bd809d1c87074c0044c1790a2213c4208c171c9e2bd260bc8411e1e009c4288853109e3fd49399153134a26ac4d6887b1c7a390c57d8b3514f2435c60b9063076a2a5c0e9837524f9390e420884f10a2214c7fa927322a626944d68e3d11c627544d5887b21da3c3c013805724f2390c4288853158e2b4453790630c822a3493f92149c8726b4471885110a64a0c5408e4325014a0e65980cd1d3e2bfa940c85314e629d46708a6b24ff074c1ba927d1bdb209c6f68006a4fb0c1c187880324f7470430752799fea49cc8a989a511c6275493bc9ad102249d655b8a6d1552033474f4e3da1da2cf454291011c7949ce8768b41166227e45198a8916162d645ba8add015b0654659833f11ce238c457889912a224046238cdd087210f42c280ad0c860ee415f921c9e1f009c6568f0f0aea183c30691c123860d8416e8f8f22f636c40e2927188c21aa28e1c575238641a2787ccad004e3c3c1b082dd1892183c30688052382118435481b106153c3e428884110a6213c91691d91c9e362c4d288e313aa20345808ad314fe32cc59b4e4fa1da2ba45728af114e22b1457786411b86290a60bcafb166a2b3453c833f1de127565908af914ee32cc565402790a2214c427884100ae2f144148825004e3c3c1bb91cd24ca27540ea8c170d8d27564ea8e4ea39b0ddc4148bc523d20b74411830706120724082800893ab0ddc91690eb23b2362c4d28cff13aa24cc1bb90eb2337370439e86fb239927565948b27180e382c64781cf008e2752787c027104a20a45e2862b10a2213c02b8f0f03aa1b1c36687ff10021a6c88d8307061a11d4024881f23821854291899f2323152c2754f0f804e20a45e2861710a2214c427884100ae3c3c2ba919b2322393a933c80d15d5464691691d91fea362c4d288e319fe43ac8c8893324da49c42df85c324ce29fa938d26d24d749ac937c80d160149ae6c589ab10f626a44a889a519fe238c935925aa4db) (ReplayFast.packedGroup 6 0x269438a8cff166e1b5c37c87050e0e3f045878a9721de1042110c01f108235e4698884f1bd618d416882210e7a0d848058c43041a004c0db81b318be28d405b81051046147c81487c28e7b2b0c55b8aad15160fc46c790e9195a26ac028887b20c629b2110c84f1082007c6bc8d3105a218d41b48d9f0442402c62181e10182060c63e90ef0e7a2d6457f83f11db61c544d28b4f135a381c2d4858c8e7b030431a85ab0b1a24d44d68bd7134a48842088b1f0e0a3242208c1831af231f42a6817923d201ec30942219af234c41b48d9f0c6a2b0c55b8aad07e2363c2d985ab134a26a455789ad12a205e439f8e9f0b1629b4060847d032a0cc4196868303c2200417485590e2a286c494846f09ce088436442d1957e2c1c5aa8b7518860fc464380c1134a26b474f4239864e213c420801f0c6a08e45598b4115f62cf45668447134a238c6708a970516312c16881790e7908e6420801f0c6a08e42088b5915fe2b4454d903321bd104611c8327003e31c442788411fd21fe431a85ab0eba10440f98d3f18de111c2d98e5b134a26a44d588e3135a33fc4a8887b00b22f8474f858b14a2008c2478fff24623fd27ffca911e162b1a7faca1f1d6e450a69fcb751a7e340c223475d847231c4420910e84730c9c00f8c71109e21047f4823905170dd400f8d790822074c7e0821104763e0c16b83070516200478a4239803e31c44278841145a08e439e87050eba2c7a11cc1790472497a7f4c7f90c6a2b0c55b8aad1d4a2afc55485b30b56350c5578a6d02f244d26cdc0c7006133ce53f8ad3181b33746798cb293431c1c1638ce1067a239447388e318822f5c44c8901181a26846528d9a98e3007c31a832715f22ac44208d7916623b6c4d2884f165a31445868d311fd22c9c2088c7106c20b74028900b18863f0410681d31fbd31c64718c7113a93fa66bc8d31165a2be459883f10c6a1c547f481e120153fa657c8b3107e22cb431a87150d563b6c4d28c51161a0b440bc8f929f9f1bec6c989591a150c9e193914c9f6f2d8c3c18b70864f21441934faf8f0607047cac1dd0ecd0c9e8b38853064d3cd600680111f293c262778f08864f452c4278f3510220c9a0bcc5e3008e1cfc2a38673030605e46264f998f064472722c00d0022003c49d43278c6a0bc457c8b2d10822cc41f89221246e26944d58c5110f62c341938e450bc60dac6d48a949f2b003c4c44f858f362caa7bfc52f0add3d1e71386829e6b007c8a64f2f905a454a78bc2dd22491ab62e686ac989315d46244e4f8026393a358c6b30d610f2e17683ca80ff19848bc401d80fe00722e8c71d0ba13c3e3988ffe9adb0b8c6b64cfb895233ea785c70722c929763ed8a5c869f14241a74eed85d2429a734c2e91cd13ade18a80d501a6434a3f0c0810fc1268618b89a09d5b43e483e440d9b321032753c05b24453a7603a91da9bbf377c0304a5b905a42ba4f1c5e313c516ce2d98a5a9d3316fc79a4e5b89223a9a727c2e9222d1ac634b86b09c6f0d2472d44db85ba136a1e5c80107950f9e16f83e6919f43bc8bb401d803a3bb22e8c5d1119d38a677490ce9c3b16ac7cc4dc185be3c5a24cd0ef093136d602f8f469adb01749054cfb8d424722668c18521c9332600b90b69393170c4e44ca7802e3eba650c61919f530ee32f8fe8947f0e1c51f4c17900636d25e9c35f1efd2e262d68c8c95df1f248354a5d8d9e3ada1a7c6a5069d27ee8d58bd087330e647f349df85c241824dec6a3199123d634b8e1c8ff30e1c7fa4339885a0ce23d8c69d0ff11e9e1788b888ec71ffc906431d86b6457a0b9c2e1210905460b9815084670b7c714422d88a63e1209fcbbf110a2e8c09f886283831e0c74e41558c86063c33f413f8f4e07b436b409f8f6207c436b40278c8236ea00fc0571082213c013885310a205542ba809f03e6315c11683df0b52176c40f823320d2185c5e28829104a04fc18e89df03822b8c56f8a7115c22bac47a819508da1594171801e83832104013885300ae213c428809f03e605542ba8c57045a0f7c40f823320d22f144148825027e0c744ef86170382176c2d48ff5137a1d8a4efcb512232254c0e782e3060d26f6834861707be207c2ed85a9137a2c0c58b8b5b194e2a0423685651002065400fc01f10d926f62ba80570f4649aa3b1cb29164a2be453b8baf0f4606543428c7f1a910c760138057109e027c0f990ea846715d416e896123d2415a116c5750bae168441182250006148c63b84ec827f15d43528fe70a12095c6d8862d027d027e427802700ae21440aa809f097232b20e1cb1315ee2abc7658a74813f15d442888530bae16842cf8823044a126c2918503063a31dc7489071020e0dfc07e8233045a183c5e28829104a070c1498b950ec6027c6d8431d8d321e0c7568db1013e0c7413cc1af05dd0556013805702aa12e452f884f004e214c42081c102aa26f402b84b9195a277c13c837713f6473416e8bd31fce3eb423b8827000e0f943f9850319a201d42b849fb90a626f44ef875d0e0a1cf23aecb150dfe1d7213cc84f004e214c42081c102aa26f402b84b9195a205413c82d093bf2b8c5748ae515c2297457549bd9bde27ec5b344b98d321e0c36292430d8d055602b815513be015c013815503e607044208853109e205487690eb04f20b445768ae915ca))) (q (ReplayFast.packedGroup 6 0x2aa434c878305ca3b3c46c835b1a3e24da51dce730d8a1b34276828d05021ec434d8a3d0069270e1f982bf08790c5e2b28316928b0b9419543179e421fba063c9ad077e32b440a807b15de1f6c4208a17156e2b0c2d586411d3e0c5c2c580c1155e11f439a80c70e0e2a2c6b4927505ca0da45128eb118be0cb40fe81f90d3610546668936818f26b455b8641062e2abc4e18a3b0fb633fc4a28a8b018e29b40289224818f33fc2d589ad0c82162c24784911d3e031c32980310dad25164d68ab70c820c5c55787350b56162c23e8e9f018233fc6b4894524e935a61be80470bc6313478184eb14ca11cc03a856e9a7f2c7c0288adc999b27ec09e862d017e029a649c48f0da907a60f48ba295df285c4278abe942f20441dfccad102a01ec5948c4b15de24044be89a519262be45928c4b142e2a5438382c70fde2ebc1df80511596210459886258c823c421dfcb2515f22a5416387ef0ac6335455886ab0bda16f442083bf078218945984a17964a285c6284aef9652312c5778c938f4631464208b3095df238c40a807b195a2ca462587db15622be4592884116623144586873515de1c1c54a8a17135226ac4a8887b192616a4876837d00a2011c565833718b640c40f080c1211a313464bc07314c9324e32089ad11c6285452489d707f2162c72d8a77091e014450d8aca87f30d2c0ca86830fce10fc21e83bf07820fec1fc4a178c82290c50b8b2a95df32b45948c4b10822cc46288b0d164a190467f89ad11c62be45588a4913ae2bbc54a8ef31922014453b90ed0dae1b54329858d03d23c32648ca9506922b2c7c98c5a95df32b440a807b1652312c4208b3118a22c34592864119fe26b457c8c9114ee43b436b858d19ba07840608aee928b324c51246259492275c446804f12e625143bd86250e8e3eea648cb3119fe238c5948ab11492275c0288acb0f661b542478a1a98e31fac6b4843e98bf24641b48eb09897213c5964aef944a2b2a52ccf2110f610f2520c6230323064433f4779858a1de465c4a2585ca333250dc3f7066e3ada50bcf11106a2b2c1f482e506d2379c46c835b065a367c5e285031fba00da4f5ccf11d9d268655083491fc9097e12f82ed027a3d7a46bc5e30e7e46f246ac50904fd097e3e4825f15de1a9444bc5090ed90e9e1d387689077106480e475d906620bc1f48799192d0d6e3528fee864f0cf462d42218e6e3c5203dc2210eba2ddc59f8b69165e2bcc5be8327158201ec72d905502422d5c8ad885707ba07cc5b98b6f219a351c4d28b1d11c626b467f8e9f018220ec16e835b060e3f04721483b96d2162c2478a6313ea2b6c1fe8cdd1e162f741898a87154a0cd402392548ebb211c03d473d83a61ce43648fc1206e11bc7a1407b84420c9c579807b15822cfc5848b77024241545b48b2f16fa396c1f891471db6269447189ad0b16123c24582dd08fa2d5c74f80c1135225448ad88610f1a1cf43a0869d0eba0d7c004475d96fa2d5c54385e9009206546d347418f1a1b1c78788d68e7b47a40e98ded1055122e1f88b2f16d2298c4fa8adb21ea3cdc75b8aa5150e0cd4023915b024b074c7e0873c815b1e0c0b781f3021a1b2a03dc22116122df45ab832715822bcc5b48a2f14c627d459f8b2f0bda210c5b9848b015a1d74552807b0c6a320c41d8837052a1d041af8a87024a2dbc34c878305a2484a092c7070f3604946b780cb018e12442478ba310ca23541268ef32192145a3a0c2dd145e298c4fa8ebf065a455c0609227024a2dba03dc221064e2b045978b7d10862dcc5b4848b161202b43ae8aa50e0e2d5c59f805703e62dbc3cd807b06be2a1c024874122722c723a0c35f0bd22dbc16e8b0910862dcc5b48741112e0bfc41586b90d86151440248978f361c1c6f6882b061a1dbc8e08cd50c223c244bd474185ba210c315862d178a20a40ea8a1709860c343ff8097023218543a08523232101ee16e8fc1001201ec06e81f51fde251a03dccef189201ec0ea87f3978a183a092c79b058e1c1c6b7858d091e24d44d68d5917ae253466a87ef218a3bcc7cb851d0eea22147138863031e0fbc09288968ebb074c1ae91e91afa001c413875d19061f0e41d908a8ebb015c36684731bb502b65ab8b73167e2bcc5b48a2f14c62b6c05686f900ae043431a8c83181a0a5454389a1154a1ce41b98b1d1c2a24542a18b6f0f061fca056caf315b60fac59f8a2f13ea07cc5b787c3154a1d740568a868f872da43838f808ebb2da410981d306e63f0439e8047163a1c142a1473d848608fc1528210891708848ad4411832a0cfc65988df188d0b462fd8bc5104a38b2145c6991dad0886429801f0c6a0c9c1108a2516a22ca44f58a5916722bb45818abb0b56213c5b388411af22dac69883f11db626944d489ab11c626b44a8887b1d3e162c70e8f970182310c56a80d501a620345ad828b153e0cf48238f3b06260ee40f3848a8443007c31a832704422b945558ae315d20b444278af1108235e457a8d310f46310c0608e4d1d3d0b465728ae315d216ac56f8a411396007c31a8ac5109e2bc44208af50f460fdc41a89a5135a33fc74f8cdd2162162c5388491091e05e45ee8a8f0e0e1b5a11cc7711f9d088600f8635064e31c442788411af234c411c822115662d0457d8b3d06c2402c62183f11db61e8c0f0818318fa) (q (ReplayFast.packedGroup 6 0x334431a839f0c2e2f142fe8b9907d247146f58a3b1352495c4a88b5116ce342458b423385da0bac49e82331bae006447d8943130e242c3838e3689f3175c2ba90690c56206c731917d08ea185422891a4859b059401385751232201417682eb15de05e470b8d1f0c6a197491e82cd0c2e2f142fe8b9909f20fa41bf8a0110461be48e28a3b9bd626944d48cff12a246747da8a911dae289e6848ef9162d13e6013817902ca2bbc2ba8919100a0bac1768d1f0c6a1974166862d124618ac2b78e17144e1cd42378a3a859b15d440282ed05d6385c48c8aef0d560e7c3b78923026e184c4cf84591cc6168c37c80c11d622dac5858b7515ba2a9c7db82cd09f13ac68ec8d2115223ac476bcb67157e2a8c71b8b6c95232c0c5488b051d7f07ac8324eb19e220fdc4d289a711c6356418a8cd5066e2a2a690cad7158e2b646908a8c944f059402580270aea201417682eb1c2e2bbc48c8d1f247a18d40bc86170c5618b45e2840d0bfa02f47948251075e38a408a83e9066a03047588b5516b2289c568903311493ac65778eb11bd62dac5858b7515ba2a9c58f82cd24ae0c547b48d5911c93ac64d289a911c6254418a8ad91a122b221cfc39f105613fc6cc4d1f8aea385c2cf85a1180e114422c80e31cc6183430a862d1ba6067c40e8e2882cb009c2ba880505da246457787371a32176c2eb80bb1a3e369c83486610342377449183d702c93776362882b08e236626d3c62d178a248c0e886c69a3f20441194d198e6e15d440282ed05d624647038e1706fa02ec6038661034203bc2d184510d8a33464918827104a0592603c5750b3e168422c89f181fa18520bcc0270aea05e416f8c5706b634620bcc179195924de14781de921315d42cf86510c1921e607289f08f0b0b9475480e506d6397c32e8407001114be4148d990a063f72258c03700720cba1a7c57505d60bb470b8509069e2ec44128f1c869f0d3c6ee83a88743176c2ba8ea901ca402432e8fdb0b4505e60bc86990f06366449b882a871b23a48eb41c99d5e204479a402790a6009a0bcc1790d321e14281838d21de09720bcc7851a3d00ae0e9911a804f00ac590881500f6009c57792628057213c420802a808309941d091570c2649c4402402b9b4e00ac013881500f60f4c4ef804110f239ca020c02b004e205403d83d313be21e43e78da705be0d845118307061231240e481ad03562f1465b8fcd07622ffc7a4852907d2101c30380c1020a14bc07a88230aae05e437c847d0b1e24d44d68bd7134a01045b58b7519b22dc2020d1d91bd643cc3809106805721e46d3881500f6009c16f83d3096233c40208cd1026e21f413a8fcd07d203d47218da710f2010440a807b004e0b7c2588cf107a6334409b887d04ea3f341f480f503b20a3c7a485fd0c2e04ec354845d08c21f3c1b080090826030463e85570ab200aa07acaf9164e2cb45988b2b1bf22a52015c17901ea203401541798b56440c57f8b4f16aa2d4c6fc8a9a81eb16344d6894d0cfa49b2020c8791b4e12c4354881500f6009c1e982df06ea446c18481cf178a0f9c83a91c10c6a35e40bc80f51c0a37bc0208fcd23b20fa441a89a5135a43644068c068963205403d802705be12c42be88048963205403d802710f2369c25889091ce74974721c80d1c3138b65a8911916a938665ad8b5f16c62a7438390e69bd7476441a4cd185be0f9c1d8805f00b609d4886490985be0d8448c80090af6083a258c81500f60f4c16f837522360c240e78bc51ad20f9c7a485330a5204ec8e0852f096218346688c208963205403d813b0af6455c83986070032242437d88d70961039e20a80e7188521e6427884110f1379e1ba873f211921e640a807b004e21e43ff86a50d4e34626efc27503b20a3451e4d1985be0f4c68c8fd51bce00e4037806d006e3fc268ccbc51e921e246ef4879902a01ec0138da710f2098400982df07a63f344ef83b1026e2ec443e91b31a3121e640a807b10f2009a668ce190ce521e616f887907a633442a0830706ee4704402835b17ee15f48ab806d0851334616f887919a2076414791b31bcd33461e982df06ea073c1848bc51f7a3d248e087891bbe2fdc2bd915719a210a243ccecf06b600e443c4da7902a01ec57780268f1f016c0ea878e9ad30f44030813707cd3486163891289f33c2c4ac8cd4871b1a643c2850323fe097469091d509f2185409e838c999b1cdc1ba903698bf0b7c1e88fc30612075405b806095df0b7c1e98841142e2bbc60788250c5618b45e2917310fa3f0c2be813d147a20745fb825123721b32607c3d31e92248c3c98795026e32dc5fb8dc104b610a40c2807516f12bbe50b83d305be0d8428f8fc1060e45cc49181371b81285e34c878322e61b2c00586c6804f009c86b4937978a09648eb91b311d3180c1d748c38e0a3d9a1dfcdef00a243b2013c3bf004e306233cc617086e10f41da8679181e20aa013ccad102a01ec16680268737014c0088c7d1f4e375c47442cd8f32213c420839b16ea476434c878305990e6e420884f0f321aac3cd87a314ba3edc34c82cd87361d943b3919f04b209845e44027877e009c166439b8f061a64420873503821b142378473073636644614027877e009c14140c79e320992013c841018e2694656881500f6285c5618641004e20d43128abd07d2) (ReplayFast.packedGroup 6 0x2d7c5ae8a7f162a06542b2837e809b009c2eb85db0b5215d471290690c2e18ac3168bc500f2366405c847d009901e611a91d900f245ac65e86ff0daa31cc0db83f7047108d68bf8aca836f2d4c6628e590d0901e68ec8b5b16022d7c5698b1507ee1c1411b404d8bb6175c02291a50b4e03bc0398181075e49046da8079009a084441041658aea24641b4831b036e059432e86610b32014c51241b78bae166c7ed845d144a07e4038416586d20c6c2ba89190bb6175c02285a701da31f405f846100e207e440d908c817f18342ab862b0ae501060bc80bb004e15d405f8041036e18d433080ef0b4611f41448e19046a47640d089a5134e33fc6ac8701160605945b24289a45a47640d089a5135226ac67f895110f606ec614828916522c9c4cc8b2c851347644068b5b13ce28845808b4f16be2ae453f86d50b860fe20ddc6f90daa297a0dbc5750b42301c07e80ef0c2a183c03a8d16808302fc05d81790f9e009c2ba82e512320a9c144863500fe104c0db859d245a06ec02083611b590106013807f0c6a01242ba8919008206ec40e8232836f27640db8332846713a422b8a528377104c1728823128a1be40f082ab1f9a0eac1da910b03762c0c8328b04837706ec83290a8837747645b28abd198a1b5c6b089a080834764013807f0826197431a857512320b943a1926f1fb6208c2d1823306460c841cb882f1346259c1d0882b07aa0b6c15b81bb00810e863b78827212d0e5e5a98b6d16322a0c3568aa0864330ac5a78b5f16ba2c5454e8cd31a4a3da2144c57512320b94891845d1c2e06dc0dd8321093e101c8cb83ab05120b6a190c5750b420b943a18909104620a419083aa854f009c2ba8919017605e41b488230df20c6c03f912308fa117470b8d9f07d20a9c5948b3104722caa153c2a724bd01fe32e8661001e01fa18dc2e5082629a2153d1d90aea448c23e845d1c2e367c1f4880d046d08e68d88cbe846f2d6c5ae895d197d02fe05d8179004e02fc5948af9164e2cb45988b2b04d61dc437d82371596382c1fb837d237e49944d3873f1ab212f211bc7851d5203941d0836b0cc2298205fc1790176009c05f87851c8508d65b58b0b16ea2b745538b7114ba08e20b2cb67153e1dc46c9410f901e2aa205fc17901760e1c01385750bda0df493286f90e7e0e8492f91d924de02fc16f83d314463d8c402911b1c2e276405b81cf089203045e28d6920263d2428986350ede068408789a51346269c47189671ab20f243a7917f07ee28b43f587e9058a14e427b892111a6093c18d40bf82f202ec013837d24ca1cfc92f926f07421f3c2ba80bf02ca005c22e89d90b3e030431a81a1134a238c8bf83f7046908ce5e285fd105209441d841f7905614d46cc41659002497c93786f90f9e15d435481b10376059431a865d0cc206840078fdb134a168c47180c1046607dc5e285fd105220941538f1883ef49bc3098dd3026e067c08e823703ee0fa48bf823585963692119c6350342269447184ef0c12043c1d98233046a0fa41654235846a2afa165c337062908ce5698ad70ee22b620b2c5750b3e168448484af01c620a403b8429075502fe8ec802706fa499439f83a10df215d440282eb1c2e02fc31a8661247a06844d189a712ce35640b2876f084a209408783c9017a3ccc277874f023a184c122823704560e9415b416586fa0e7c3168bc50bfa02f40cf8b9905960e5c118811c821f47640d089a30e12269a05fc57505d6385c2cf85a11212116425280e318fa18ac5e2840d104a185416583a51a8902ee0bc80270aea2bbc05d88010d361a7405f8e17021e08cc09e8b29164a2be45588b3104d6059431a865d0cc220bc79a89a51356238c43d84f91476324227cc13d02ca19743308f35156229dc48e8acb09f20fdc7ee8dff0a1a0ed43c9882a817f02ec34e869b10022bbc0bc80270aea16a42ed85d7121602fc315862d178a31746cc8923147a206c14086cc817f04f42ba8bd11fba19742cc850d014e017405f492f8c5a2f1462e892303a21b3248ec13d0aea0da4075892f014e104c20a80bf0c5a27ea485c93d12a600644a18987121601c4037806d123a24ec4f681950aca18d41bfc68318fe36ea119c0bb0d3a1a6c4008aef02f2009c2ba8e17027a059431a865d0cc200341198a3b021e0dfc5008823218e1be40608a9115862dac5858b5915ba2a9c58f8a89066e07ac2df803f015e3d52548c1a1134a22ac47182cd15220fdc50f8314821f1a6c2ba869d1c2e04f40b2865d0cc2003440080df218e029c68a8735021e13e47ee899f0a463a4251dc13d0aea1e140758413014e0eb40af80be8467009c0bc80bb0d3615d434e8e17027a059432e8661001a18d44008aef1c0e0cd41b4837d09f23f747c3823289f32f144148251147908ce09e882b07ae02fc05380c1238a068411989a4859b2aa45638ad1139229ba119c2331f6906866f581a118a508ce471903116fd06866f58dbb206905962ba859f0b42472c2a5861481772bbc0bc80270aea201448c82eb05da02ec59489d7142a2c9457c8ab1165a2cc44c4826b15960fdc19b8831114a269c4d489ab1f2635644a8887b0e6e34646d38ddd0b52176c2eb90690ede29dc5d7863507f21fa205dc0270aea201417682eb12322bbc0bc8165059a176c2eb80bb09f219840d08233247a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7046d8825d035e075c2fd817882bf009c2ed800100fe01040af91c716ea31bc1bb88230e860a2634c80ac82bf0004013815f0e860af4656415f80fe0104000801f0c6a08a44d288e300b2269c6ac8cff02ca012c70a80270bb6108c330857502be0ddc411810d0cde32ec48a84d90f9e47648ce85650fd21fbc3b782b91056280c1f283e30a6a067c673811d2406046a0afc07f0082000400f86350452269447180591352254402580270cba3624209823524d2176c0af881d097108d6594860519e9057e2b285751a1216fc30b86830312047408d91e301be07d405e8db100ba057c1778eb91915000603f8041003e18d401385750002175c39f8c61037636248e38229134a26ac45588e319fe21ec209823512520a2419a8822846b010403f80270002175c63081bb238e007c330865d0c6a345419a823485130a2460c899908fa168c06082cd054f0c54720905a846b104c11489ab10f626a44a889a51b1208d4144c60515f229dc5588ec915c508d611a85c3242908d647188ab137620445038aab155a29b47578aa9046a3e5c0ca829508060ee47a34229a3f608a211acaab1de229b2114cd8723ea20d20ddc73f015f0df4932400180fe010400f8635015e08d42d480010386010400f863500fe02bc11a85a9000248b40dd880d1652181457c8b2d14ee2ebc3d18835032a26020ddcb5b1fa62d7c1148a7e8003011439b81bb052e104c1098001054e47141098001054e383c14489a912a206da153caf914ee0cfc56542978e6e0dd409242899c1e269c6ac91d9008a084c6c4800118323a5c19a8705118636dc8324235815e01fc0138041003e198431a8575046a0a5c144847d0b4603bc1f08cf11b610a5e1098e07066a0dd420980019b12471c70789ab10f6000457c8a7715962ac457181951939000670789a912a2269c6ac89a51156476460c92150b8600045208a51036e3a5c38285650ac2230c832837f04ee0a5c0ca8868836f06dc5824235808206ec0e18041037602bc00f807f0c6a48b411a8af9165a29dc5658baf161a2b8c0ca8e030b9a260211ac235160647e45b38b17150206544d485bf0aca427a11aca2d0f46496c2e1880d04532c0458a91fd032a15944c041bb8e6e12e2057c041003e01fc31a80270aea176c1be92651c0e1be4057922d034208d48ec89a514be33fc0dd847d0b460304153822924d90a9e5938b2d16562b8c3b88dd8845349bc51691d9034226944d48951134e356447192671c82203458a85bf0aca10d446141fd95f20b2c55840af842615d46568c57245a02bc0e1d26d164902be8b886f9015e2ca45ad91f916ce2c5c4d289a7135216fc2368565122e35644a886830992157c3bc801c815f1be42ba80af0c0a2c9c5968acb175e2b8c3d18d850ede359c005847d0b46247c06f8988815f28b43a386f90f46499c6c389a7135235644a8880d0106279c5698b150b7e15942af8f971b0a09dc737877a80ff010400f8635004e15d411481fd015e175c03f8295054e0edc16e836119de070c6d88e4f1f1e06c484343b7a38e104c1db8335140232b21dbcb7f1b120fec5948b2b14ee2ac45718195076e49821fdd1d9183243344d389a9135635644a8887b04fa0fc4408927314d909f64e58a0d151e29c438382c719aa418c0ca85c314821fbc13e83fb1c4d0a9e2eb857501ca0dac93282a709ae168a057c1fd0452009c020801f0cc2197431a84570bb61664057833186622ffa22bc1fd009608a4020801f0c6a009c15380af06c2070c3a1882283870d8428f8822815f05940e18b6b16622c2c5ac8b75154e2a2458f8ac314ba00fc0ca85c3015e3da44c2889f069204020e1cb7f0386104e1418b24838736240e18b29165629dc5d78b0d032a17341bf41c3a3b2059486689a71356356443d840d038620447b48a8a881b2b847b48a8e854f2f4c072836b1c9e44ea0fec02703fa175c11b41fd86d2009c020801f0cc2197415385db0b3201140fe8737195a30bc198c067188507f617481fd149a0cc2174c05321190a9e1b480410452009c00f86610c6a15d403f8e07104607f491686f923b2297c86689a519fe1b5423e85a301d6039465691e905ba463440281c50d5248fc23086128453009c2ba82290bae08dc020801f0cba0a9c2ba86990f0636c4767825d05ce142470b423786d236a2114c041004e15d41148237054f2584656428d86d6499211bc0270082007c330865d06d208dc2cc8d81065e0cc440082e705d2109c15682b5112e01ba11bc369004e0104114801f0aea01fc0fe8cad18ae0b74617835b01d612c2114c01f0cba15d491386990f0612e46d8825d021a0b9c2fd86cb179205e61468eb882cb495c5b38a9f0e362c5a05dc3f7114901e607e804d8c2a345c307404182f2009c2ba80bb1c4a010491680791ce6009c2eb8a5f0bb616a40268635034226a44a8823680f305e405d80270aea389402085d7245a297c2ed85a90f9e0b9448c816518560a9c114926f0c6a19742cc8079072e41940f08333080e104c91e86a88453009c2ba91d914be203411443c987d226d2153c2e501ea36b41f483d31f1e47041d6422998562c045a78b5f153a29fc58a803f032a0d4c2b28f690dd625f423e88ab0452169a11bc07922d606dc4068b25165a29dc5d7819506fd06de5a98cc51cb21a0a03ccb01169e) (ReplayFast.packedGroup 6 0x40ac23c85331e9232b223dc1df00f213dc05fc1b7071a01dc03a862b178a11ec300880505d60bb41e591d1094e22c405f44f783be13dc410c07700ea15ec458860c89ef077c5e8807900e232b41e989df09ed1f9e5668ad10c8234823b8c79d1b5a49bc3b180bb021d1d8e87983208c171bcc37782b30fa9180e39581ff0de5077e03c81b703be09fe34f827f0c5634cc451427f836e2f4445141df83be18ac03c827f1b3213dc6564571978a18041c684630c062e6426cc7d522d907de3ce8b2a83bf09fc03c81b717a223540fb87290ee2200c2bd86e708ee1f54128876307560f547e681de88ef1bc410281b31f2240fa0fbc1b711aa2f4413f80790ae22084401857b095a11dc37383cd0faa136412887630c1607dc7e68936879b1bdc50881b31f210a0e8e2879d225109fe03c81b70e560f3413f87ff0d421a8c34f82830c56313c2b78d33007600d4273428397a218348d6803b006a148c273427f879a06dc3958283178a1804402838d079612743f386f303fe09fa1c6c62b1b322f143168bb104b20e32141c1b711a60f343958bd111aa1dc42bd86e717e207ec23e86f10f321f5403982a922921aa48768b7f11b20a0c7da91c70c4a2e0246ccb21164a2cc456586258c82189226ac82309aa09023b8c8050c1a183c3b883ca91ab235440188d90f12140c41591050c21235640288c517c61e2c41548d386d238021e6c079036e0f3434f88a31a6618ac5e848a38d461a8450943cd836e01e41e68897978a1804410c80505be32b23f3cbc508b2180c3778b990fa918964e386248ef332a458c43a997620ea21e6c72b17a20f342bd860d0c1e1dc622c813b0dff1bcc52286ee879b1cac2568bf10dfd01e60db86970e420f342ba900900aa20141768229214a1bcc3778079194e07fc2a785090fa9126634b84ad0ee22fe21e6c1b70e421a5c1e6807500ee1c0440787790942412c2a488210fce40ac5e88473093236646e748218d2e369c0fd91548ef301dc34b845d0fce1de2407c54f0a961bba3f3c62b178a366430089191fb11de65e8860d0af62e1c67c47018de2154c379445d8d2e33246d390ef17a2183c30681370a0e45f422e43cd836e1c8434b8701079a1f9c50b87788fcf1c8434b8785178a115c300846f079620123c2c743026e248c82486c48ef31e0c0e0877910522784474876a879b1a5c6d387790e8604ec09b91a312460f34362805523591de63c18eb90d8a11cc6cc4701836e1c8434b87010f0a1de450b87088f0b06dc39086970c562f143008919100a115c23a9163194d1de634b8bd10e8604dc49186c70d8a37748b18771970e1bca3a1c61116f2149492747098f06070492686c48e0306dc39086971992369c5e886ff20ea1e546ee46ff895a00e437946eb901a2e7a356c615027a0e9428f88048d531cfc1be8a4688c30c6c63e846086370da418d45fba3820ec22ccc74f16d915ce5828aa10abf1c1c66a43cd80e601dc8ab81c7079906de42881b68a571a6c34e806e8a532bec563858314e5147e34d869d00e1126624c846f00e114361768c988423423410881c71b9e3e0c12144f99e462d7227bc2df18b20eac09b813d04ea21f226cc2511bc6183a25ec0171cc509465e8825b04a241d4037446185ca0da451280670659117622b86c50a52018222bc6c9051e1b1221ac07300ea23521fdc37d1c0d06de42081b6805315d442e8029074a30fa144c04708fa08d212ec9e7144229544494229807600dc2d341b790a600020bccae924a62bfa02ac69d00a9057e78083b0821b33a4419407f8d361a744c440798aea469430a40418aea167c2d08c07093e01e2013c027161a170c53a40278b7e173453b401f8aea167c2d0865113e10006427804100fe00040af80271c5a007c57a829d16d62c2c5ba8add154e2a246358ce0803f000403f802702be010400f8635045226944d588e310f6104c12e83fa804f000403f8041004e471c5ba828918dd009e000815f009201fc0138041003e198432e8635045226944d389a91356238c67f8d5912a221ec0bc841307f604342eb8d150e6a0cd40f981b71c222f848a88fff046a11f411c8c6d0e0e29ac819827d8b86065434187e7087908d627584e90a5615ba0dbc7a315c6228c5748adf052a09f2086c07f0082007c31a8229134a238c000802702be269c6ac8179135621ec67f83fb036e0cd421a810d046910d6020800102be007c31a807f045226ac43d83fb103e06da11ac7a300b205942ba81f3233a3f245f088c3197e3ffc163847d04690fee5a88b0321c62a7c8318a80836f057c013804100fe000400f86350452269447189a71ab205e402c89a912a233fc3d181b7021b04343d1805902ca15d465d881b233a3f245f088c3197e3ffc163847d143e08d64af91ba836f059441185a903e606dc8ce8fff0aca1a0c7b4819514d505e66c4823518321e8c89a415f82be05e48e38b312462497a0bcc15f004e176c000807f0082007c31a8229134a238c0bc8cad06ee208c1fd8413a23e2bc21fdc229135621ec4d288e30aea0fec12ec7a304ba104c40683b6882718145938f930e290fee58190e3153e2b54576833d058e390421e80c10312168c26b811a876f2c045698ce11539097656f8a8f15d6401456241798082007c03f815f0002009c39a92311b12460432e86990f06)) (q (ReplayFast.packedGroup 6 0x2c3479c8b2891d32d445928b1317122cd2458c8b10c2923660ff804704790b9e20e820305ce0cca22bc7230d2e115a458c54b08b20132451d1cf02fa20fa44bc4191d1909461288f6490e3065419f8c4690431a5c4024779970620644058b8e831b0634713477189a208f23b1c41d06651b86501800720711b7e40286a10d4601ba36dc69908ad1af606e860986be0cb22ffc04b0225072e34e81cb0d8d17f60c78f208ae30dcc81b4087963a2cfc5b78b5716e6021c5b445558ea21fa21ebc65f00ee12ac27c909d07ad154635e800a8a5301d40be841f009a185400b86a108b23d42256c7cd03fe1bc425686f4821f1a840874291852208921e7c2df107a0f3c14083b089f31f2c90c44ad8d4212b21ebccd711620f5c6b544f79e3608d226ec2e717bd1366331866500210bbe34c813102721e1c8f782ee89ab25647b444778f8a3ea20ebcbf91cc6075c02f8474881308041b48a4b1b2d101e8448a0a87ff2b945718ac50b0629c21e6c52915f100e601d803900de17e437a869f0fa90e5e00b800f095a1f34438432186ee282218fc37509a9056e0ad819e86031bac79a42eb8832387a157c841006d0a0e59285bd1659043e3e584a70ddd00de0db803705d61a84351869f021e04ec0c283a4846716742cb80a70602208a083c6970ffe128c2eb82330b46208c0838048821f213c42982af021e0bac0db8697080e228a087c1b7055e0bac34b8851114604f434f86a3100200dc18f8d7902be06dc39482eb0d2e228c36f872b0d3e1ffc01b863507a60e5c1f480f51036168c06080df238a03d4190810f05063a4a087c32101ea49bc0878835134a336c1d4c8e305950e5e0db872905d61a5c451850d048a04f44008f190dbe1cac34f87ff006e18d45e28fdd09de206c2d180df238e0c841d48e9303ee0a0e1418396875336b4937810f072e0fdc632883086432c041978320863f10a406342af836e0bac34b86a30d4220043ff803710a20abc3748551007640fc339813d0b3a165c0af80a710460c0465642af836e0bac34b869f0d461a844008037055e01dc2aa80710dea04f44fd80c7085208046ef8829063d0abe157806707521bd2157c2af207e1bd403782ab0a190abe91d82af0a1a01ba1d2c07300da0bb406342eb90a6213c175434f8aa2155437742eb806e06dc1d28779069e005c17590fb1b62181c2048073030a43f43ea847711da0f321a7c779006e0d3c2bd857510a230821a7c1b70ef20e9401b8635085624641a780730cb2198409d818500da13dc3ea84dd22da1c84394847d08b222f43158d9907fe091426c922c89ef0e3462a44dd923200dc1d2834f0cc219640db877900da01cc21586350faa182c378847d093a11641058def117a369c30b862b1b320ffc12284d916822d645ba8e51163d13666f78a5b125226944d18917135a259c1cf84d90f3a2fca26cc4f716550e7e2c58b3c869f06dc4028779006e13641cf88510ce6206c1a7439f836e00dc3bc84d90dce468c4288673214a33ec6c1839f17320ebc5e284f91b310e7e0db87790bfa18241cf84630a66137227cc4ff0c25136642882a88813003c12d83b3017a0ad439484ad10e10aa633990a50dfd031e06383b2854b0aa415286f0874b00dc0db80770db615442aa86ef0e560e94402891920410e9603b8075100643bc30382071fe500de428803683ef07dc596432f9d2a2d8a01bc84f006d01e609e83a517a100de01b832f0ffe06dc35186a100e204f430a854b0a9e1a5c5e88527100201dc03a8079178a366451e828110a610a418f84078e561b847b88cac863f1bd418f830719590d461bd8a08865f214c03c8351036e0bac402832f1b6200dc03b807507d210a410387010e561c84394840701ea497c4068e94880f48b407a926f101a1d8a12ac2550c210f5e2a7854b13790956175862b178a366412a83b086a301e401b90ef0ef220141a88070874b45bc699427f8af615f42fc40bd8dfe019c5f786f0806f06dc01b869704fd00de03c83e9036e1de401b801705d6101c87d8db1065e0ea41d2872b0e421ca402584ad14221bdc204813b030205dc0f081b3076203d41eb83d3017a206c08a84f916fe362450f877123890e9603c81b7006e0bac87d832f07521bc4033813b07490ea615a87d4874b06dc03c803705d643ec19781b307620f4c6cc862b0e8632b21d1c74d0c5220c2197c2eb200217fc130882b076204dc5d840378ef215c41d188030af6455c01b803900da214c214881d065d0e8e3bc8571100a24641d2860f0c2a18b41d186e708b2136415a82b10ded0e8e1d18853075240a40368f608ef315f47bb45718bf215ec4028571074a18b430a83a908b2182a03cc84f00f1068e0d181868bf300e401d86f28ae31834307813b0dfe116401d407990a601e227bcb5316da1de45ae447b894240aa0efc4a7174d02fe008800f045101e60db81df104215d403c862b1b3211ec255859f0b4e175c6b984f7017d11ee315857508f61a7c69984f688f72f143158575071a24646d88d3305d60f2c23d90a50bf215c430548218aea2f44307847b09ef1a84351822888f7201448c82eb08f342948d241df836e077c23c88010d421a8c038813d17a23c645e2447988f201e444b4339867202ea23cc1df036e01dc03a847b0e5202142a484a100f22f44410807117e2) (q (ReplayFast.packedGroup 6 0x2be49008acb068243840e588190df21c6454a8d4b1b4e3c544cf861104a304c449141cb95f20d04571869702a2264c4c589971ab22ecc43d831303c20944401857b0afa26240e681bd04ce1e540e585510f6109460f08af90682059c5928a1513ae1a5c402866f05c626240ac8799033e2a541638e6103ce3c4c0a584b6833f1a5c3928df31a9505660a88115107e42d429440f3822a054407983111902105c17287cb073604ec64483b3018e366441381ad0d46095429286cb22b503ce08a815104a20fa420d915b0d2e20e4035904b05d60ebc1c080f321c22d5c1298b2e81e7012c2f28fd7033e18b40ac8bd101e61a4a1d7c2df07a610ac2bd90ef039a2fe42a083070aa20e0c85186ca874b065453a42eb8e4a1172158cf210879097e2a0830701520dcc4388a7684a72cfc5848adb1582295c5434251822a20fc3e582510ffe094c8ad87230f0a18045e2425384a215f42bd88030ffe045441f87cb02a2456c24c8551040a04ec1d283b3075a06b441386ca84a3045441f87cb02a2456c02a8697040a04ec1d2860f0c2a198c229882510521b2c14083ae840b0d6c0cb41519082211c0a88251022a210c1028b3f0aea2cbc039807704be48d420e87c90f9a291402b8e6919ae094c291899f08b230542cf80e50bd6139c024908b226d097e1028151167e097c3e48db322b61a643c1913c84bf05441288af316122b6c1f5811510862dcc1028b3f0aea2cbc5ab807300ee2dbc902825f00ae2da43cd82b105ce0a440268c150b4211f426685d9150e0cfc4088ac1218240ec09a89230d9a074c552870710ed0ac65b4805716de15d403b8b1d0e0a1594158829124a10ac63cd807300ee005434d8cd709de267c362876f0aaa383212fc57500e601dc70f87cd04be1a5c15886f70cbe42d4148804d21820e0402585a11d5a17aa173c01505d5097e2ba807300ee387c3e684a30562305432f829084a3054408a8251165d094e03b829105ce01ba0a8c25f022a210c0a8866500ae094c8ad46eb978a280a271cc770a4610646aa84e28ccb045442181510f92387c34f82ad0ece14ae3c1915a82a301dc03981150cca054420e9235148a39a45bd90e10a5637220a8c9c52242045403b825f0cca1c3c0a8884710122ca45718af924022e2c56583410dd62062387c5750b5213846fe85a109360a42375c99313162f5c5d98cd9062a11f480d41518cca15d412f807300ee045470f87cd108e1074158865f0522013460a85a121f2128c2f5915b0d2e42d440290c102a234d2332c2050959198e5e2907485d7126c81342878c863d1212bc34117190816102858905d60a1c404807a84a701cc03b87c90d321e0c67e91f104a6095c8d791570fe5136616e832b23ce0cca143c205022a0a1c128c251226d0a562b08316850f2024102c36710860a5457182eb022a015c59282050c7e2ca450a8a4913ae2cbc2c48b7d17162cb46fd84d916560a1c3cd841d01ae2b2a26cc1f31b5d0a1e5968b2f17162b8c08a80571652285452489d70b122df40398077165643843cd80d7159648d416e908b148a0ccc195835f0bd203c4024828709ee15148e540d7868220644c9898b17ae2ecc64980d68833148c8594295965e097e08a90e104a30b7c1e98251112e2f12102c36704be0bac5948b2f0b122df414a8115085a210c5c58b2d040648d420e87990f922cac8708d6f211612442478205243d097e12f8367908e2be212fc2eb165216245be8b2f0832210c5c58b2d04be2cac3cd8d6f091e12440398077085a456c870820505be0f4c62c8819243e0d9c5c242eb8b1201cc03b81151c3e0bac3e682b10cbe1362040c0811e422efc1dc84368cbf005435086f70af6116466b44d9a2b60bde34b9052822b198c33281151e6a1364006800f00760bdc0db86eb0c0f1c8434b86fe85ef045417b435b90123cd217bc6650cc63cd44048c82822b2104423811484072c845c586df15c5045642182f704be197c08a807b1012080a168c78303821544365420385ee097c32f811500f62df45948b8b04061a645bd42038c6a0a5432f8b2104be2b8c36f90e105a210743e4865f24260b743038ecf06b6080c7b546df95f229244eb8acb24020d0440c898b176626cc189831503de034c06a88650b15045642181148c0f3e7c6bb44b78772389a17bc84710860bda1cbca6b181a2a3217bc841022a197c17b807b0832181c8a7915b05be20141cb903a85ef197c17b84ad90122c8217bc115172e44844e2880905ed0e5e09e8bf685ef197c08a914f16fa18d457c8b290f3635bc248848f040a487c40c83410f862b2a102ca4913ae2df44c9898b17ae26cc5de81e10b1a03045ee8acb05ba1d8a08ad14f096e1b7c5798b7316122cbc8ac865f167e2d5c3e68b7d0cca198c31a8697040a17941cb8b1d22ae15946bd880515b60fac6068a8705ee2a9402582c7067a04540c486831dce10f217bc7250959045617180f3022a0bdc7eb46dfa29e1b7c40487cd0cca198c59687170e1e2c341028b268dbf453c25b865f16fa1f3433286630cbe18d4404915b16422be45718697040a0e5c8ab8d7b159648041a0881913162ecc4d98313137e162a102c69711ea1c8c10286ff22ae127486044b788320b7c3038bf7027a1b7a1cfcb1b096e0e7a484cbaf1659181e401860717d6455a476cb21165a) (ReplayFast.packedGroup 6 0x1a7c1cc91d321c101ae08a802102a215d405f806b052315d40c0817d11623052035c11502a200842ba80bf1b66210c3e9806b210638ac60a8c691cd24292035c80900d509561708db080d705440108db3022a210c3e988470f3201ac3878575017e2b8c5658af924022cb41a082550522305423e86e309461ba44848b0d0e2e20646fd89d31325095659587990aea12a461d8c310b3e13bc8fb84ff0182038c0bd8b79062a17ac5e288e108ae259c7e58b26817f003405f42038aea23143c5825907aa28f45dd82031b7208a2035c0210aea054408a807900d6080e20d9141002208a2035c151004236cc42187d300d604ec5fb90e080d731f41648c1480cb115c2f540218042019408a806b00f605440f7c69f21861f04597880d06322d82035c02100d6456c34c87831bed04665928af915623b2453b406b895a008408a806502a204640f790c30f821a7c20f806a8233008403281190f8207be8ad8699015a438208cc809022a008412a884702a201942108f2d070213bc0b3839907d2210c5be89d714922c9457c8ae315960d041ad805709662ca45c58819131a262c5d98cdf062a45440f881ef01a6080c432863f17ba113c2328f9902310e0689f920f0c290d6e34f915b06331e0c88e85511f5d095608a883e82332c9c2718469161901960108151022a0194079c119032e10d420d825501e50196010880900c904663e3811884ab04ec87e825500da1d7c2864255871a235208cc50717ea43bc8ae88c5104a09643b4406582a2045403287c710763cd421a813b21fa01b45e8852f1b2a0e32032c11502a203cc41f8f350a0e2fd4877915d0c2a20941d34063816601fa010c84702320544031802100f604546408843239e105c032912c8233046412a41f986ba47a41ce81c503f235f47c1823a85d7320442187d2823312b44048118850f02cc85f411996fa00840318287172204540a8805706322e6c5958af921c2456c08c883f07d20bac19a8355152a47a40e982f71bb50bae3cd8a1513ae1c0c3ed88191326262c4cb8d5917ae26cc43d8293177a23b40f082eb05ee2a541638f13218a052c71342eb8c86063c2c6843d01820b1c6178a9482330b741758bc50c5a18ac41481d51e2e0c3404b811886331f6c3e9883f083e0d6a17bc1d31bda35f2175c54f1d3a1832143c15100c6105c01087db022a32048e7806521c1097e40282eb0c2901961e98fcd17ee04dc09e84d9098606cc140826480c7018c032884316e50196010806300f62b6c5848151022a1f6c16c8065066a1e9c19f833d15822a1c55282df07a63d8c0598307039e07145e2839c80cb04540a8802100c601ec3ed82d90a6e2cfc5b48adb16122dbc5ab8a63145e27d45be806511522384498895b12f60a1c7858aa5229a2b0416f83d304be0f4c16f879b19b2027c6df8c93049e21940a2808d21e23adc7028fa485d704f428f424f8f360a4c04f8e2717461fa43b98bbe80cb14dc3ed807b16d22c2459f8b5716fa259c8a68ac105be0f4c1278935127226b45eb889f10f625347858aa500ca097e37e81d30a820c1c054837310e22a1a032c38716122cbc5ab8a2f13ea019404f8643031e0fd47cb825e849f2b041e982df0fb62da45848b57050e019438386fd154a074c2a0830701520dcc54391c1019a21c45fb858f114e0fa4368831880cb1e6c1c38b0914c628bc2f682eb11ca35645eb8293177a027c64980f900ca2484468824f0a2d0bae56083d305be1e6c5848b2f22b20bac5e68313150e07ac55281d306e60c1a175c2df14c628bc2f683e907e63f345fb83a101f2091409e8f491242145c5e2844923250b663e980f3032d018e03182559012035e4218b2c80c744840108b7d04aa12b440487db13ae292450a8b2516522b8c57c8acb17161e6c06b80630c7e1b7a12ac25509590a4e16287750fd509563ed8021172e43841e982df00422df48ad8b851032264c4ca8bd7115e202412a425f8a3610f416287e084ab0f4c16f8b2516522be45658bbd1f26074c12f40f3883620fa010c84701e6456c010912c84a3389c3f741cb82960202019c2dd00650346068888e834b1e8471d40f3a2b64384010c0210d2e3b3c07981511af615ec0d290ef22e9069616e8697040e07340de8ea704cd00ce0708608805f00cc017858f1431056621e814b0f4234ba010c84321fe04540a880f309f2456c10281cb16122b6c01087a7067a2b041288aa48043072c5b780f315e62c2456d83eb165e2d5c5318a2f13ea04540a8884309f2456c1028b7d226e0bc412882d9154a0b1c01081a512fa25ec4c288e3117221ec66f8315086e10f40f080c1076a06240ac8839030e047c0988395124609144158bc503aa0a4a0d2caa5058e2bcc34b81a504a6159458e87230de61274860880304fe07340de86c70f2a099a129c7ef0fda1be438d876f0d8a2c74363847303aa1baa0d2caa5058e2b6c1f581e1041606d40d5831311c2238c6168901086e418c33c83b5150e0c3405480b704a6161a010c2c707d6054410281670d561e643d0879f02b222545d181e10416220c4608313034a23944718d591882240421b9063029602041dc85630ee600843f882170e3600b20e5c8090395094e4918e9a82b30bdc2bd815884a31a5c3928da71e2a09443a141cba2b61a5c079811509f22df40a88f3515c6)))) (q (q (ReplayFast.packedGroup 6 0x2c7407e812116d23c2c65f8289154904e600f8b7716e618d45b78cd3135225444d38d59134a33fc4d688590f3a2b6c09c8b1d0277204456083dd02762da47858aa503a60db418388010e7904ee56d8635003e1a5c39180fd1af22cfc91d858b0b0611f454386f506de04f47e0820a82732d5c5b985651a121fa430b876f10560f7489b4115803e19742cb860a81072714032885922b6019440490e101061be438c8b8b152a042e1b6810a8107007c032915b10122cc431a8b2b19a626a44a889a71ab2269463381f71492275c59290e10bda020c586811510322df4330865d01fa3cd40908b2920ca07847c982cf184904565658335068e0d1453b8a95008e1ce4092810b8d2e0f746a58da32196369c81b8e7f1006478a07ec6970e46035600f813a8107172c2b28c790fd21a0c0a687730eea3a02032c635003e0194090915b01062dbc5bb8adb16e62da40d089a5135a33fc7858aa501aa1c1458e81510caa195c59f8b2f0b062a1c2ef80470d163f4206ac01f0c6a2ddc0d089a519fe238c5b78b691612101456d8a6313ea048411c81510caa189c8c58b3f0f66123c50d8ac1181e122c5794083938a01945c9863502a2195440480d523b206844d289a711c633fc6ac808313ae2be45658b2916420fdc1a08c930f663ada06ac01f1661019687f915b0d2e18d400f80fd021606645178a63165e2dbc5bb8adb080a2c243ce8e0f134a268c4d389ab11c626b44b38d5910f6218434686890cea195432b8659167e160c5438115114a0c5406a8811158204e455282c70296094c03287e30a721d3209cc697027a352c8b181388333042c37c801f0c6a1c6438b81510caa195c32c8809102e2cc457c8acb1642350c53b8f35152a2c340ff804710162ac40e98373047d054600f886082771974251860a8217007c34b863502162cbc5b78b7715b610145848af30f3a383c4d289a71356238c4d68d5910f6218434686890d0e19d432a86570cb22cfc50e8a87022a316c18a80d510222b0409d858b13222c7409e8aa519aa270479d413d86e61cf209dca63145e11f409c8aa5058e052c3f7853b00c904e634b87250dfd04565848adb0d2e0cd43d3833d1fae2b045528725008e352c8b186fe82171a5c31a801f21c2218434386550cae19640858e0f134a269c4718c671ab244844048af915962c8479a8ae30682275440c85b9161a1c8c66787230f3a244c66a82b90d2a074c46c410b803e1efa07ed15b003e21843438c0f229d03ce0ea86c681db004475040df8f9248d2063c7251e2902fe0b48147033101e6649803080cb0b1c0f381990879007e422801e80af1a5c860405582c621f200fc841003d00a63038300804322642c7401f804200a400f8151022a07bc02b8b2f22b607cc89b4021803e00a45978b57004215d40a8811500aa01d44218feb1b66211c06381af00ae019460a8c270cce0c940728505128e02fc5ef881108322b040fc804880cb210c5b98b6f1fd6211c0d78b690f36015c0638b091b660fa403a8af30aea127c2a584a5163a183430a81cb0e0a2f144128c5d125e047c3668aa503aa3da4560897b1172461202ac01f0042054408a8197052236cc42187d300aa03b47158c1518d23bb47684055803e04540108151032e0a446d988430fa600a42ba921b16c21a5c6d88055182a167c61d80e301fa267c2f5860f08ae2f1202ac697052236cc2ba86e3094612a40268bf9218204e413c4029803e00840a8811500aa03cc032802922b501961728c81032e0bac71589e880ab007c56d8b2f16ae00842ba8151022a03cc4238b6f1612210c5b9920500aa019410181fd182a2da4060879b00f213ec282854f1b3235ac9018db3147a04f406f83e904ca2a1c1e78ac10596237c4e440798aea01540fe8b690406167c60a807516e62c2456d86150d5a097c09e80fd1b66200481381090216474458e85510e0a084455284d51a150196010857500aa04540a8801f108603cc0cb807905b204ec85289470c2a30542cf8663133e038c032406b8d2e1c7c377401f80d600842ba811522b6007c0148feb0592141c34c8ee085930454010806b22b6007c014857509ba01d40a882c9184e199c27d85051ad50b2608a802100d6456c00f8029108e06bc02b857509ba233c24f854b094a166c05f860d233224bc004835f21c106be03a857509560f5c27d8c26805315d464082e50a9e097a00fd15b108e01ac0108115018e00a400f40c79fd636346d9401fa2b6211c0358021022a210c03a857502a201540fe8203182a167c06085a9003e0b9c2ec9027240641b407e83e117a2031c5e2862b07d20f3c3bc898b132a2ecc45781af062a0b3200fc021022a15d4035915b040630540a8805503fa007c06f851f08564382114cb03162e3da454f42038aea154c2a586ad1b6507f625587cb2179072e4f58cd6803f17ac00f41af83fa2b2a074c5c914ee170453e40bf8bd60f7a035c06b022a05440108575017e080c164805701d20e640c08d9d182a16845e284af099a1b6c8ad41a383962e8a074c11502a2008403582030592015c2ba80bf1b66211c1ad915b0d32070405684b90d8a36c41c0846f08e606bc856921704520bbc31680e903450e0607189cc86b71d5476f417982f22d4211dc37304750c6636a8b28859304540a8802100d6080c2ba80bf2186) (q (ReplayFast.packedGroup 6 0x3401d803518fa014c4c480ed212616ac2d685b11ce239147ce84ab003212bc08d90d1031206741988de7064202247d381b71096156c1638a4f05820cf432483f7175a392c21e44af801e00340088205131203b484985b1095d12b63248d0489571cec2b640ed840a12ac076885b002216a4006800f040a385c2ba8b95109219c2255c0110b5200340078205007600d43ed84ab095a39c42df8e45103a08d2256c205095612b472285c7095f3e741bb8fe2895b00442d4800d001e08145ca803b006a207434584ea8957081442880110b52003400782051c2e15d45ca803518fa39c433885c3109a3b947ce425980b6096481444a590121e345c54499846a1524275449385ba40da245c59d03061bfa235c7751df911a61bb82dd1a1a397c0bb815a88bb1a5c61b84579efa1bca1e8c80107a220f43e883b102be1d646f244358a62058c3194397886a0e5c22b85b1152a39f45944457950239f45354435952e39f459c43979a860e5c73e8a8088432b745a08b3115122c2c57a85b11819106658f85cd16ea2dac553835307da1864598440b86d2381a203c4f30f5e1d320a4c193029210fa1fac2570b9620621f9ce5713510fb616387050aca00fc0ca8685129a253c46489171ab233b426386d311850f861f48c5887bf2bfc5688a7d19662ba21eacaff15360f5453e43d794f62bf454c83d586a635c21e7c7ff0af609fc1038e3e8767282c04a8406841f0b741b08d791a62402c6218207041e005451a43af8ffe15ec2be85f903f638fa1d4c6ef0fea13aa1d3c6a108a23d021cecaf9159629dc5988ae320be2c8a1cdcb37101a2c821ccc6191a590e366068acb032a303456e8acf147e0e0630c8d3686f319242c5435b87620eac0be8f60853b0a743fc91f4868f2d14192c80d16450c0653c8b351a1e2bea177c69719d601aa175c3770642056c2ff412f85c604bc8c742e7906226944d48bc312a2161c57c8b2314ee065423542d98de21ff4152820a859f2eb41fb83a913490b36568863b159d03be07781830b3d0b2e6c591f510610b26832840b1e4909be100872c8323120c2438ba481a318740c8408f8aca14ec33b89ad0c3a186c5f98e0d034e09bc22685ef177e2224713890d10d6124c04780d085773ee459742a996aa2d446948b5885232c9c5a28619169d0a264018577170e0c1a13cc0271626171c53e425f89ae012a120c69f0e561022084cf5704021fec3958109211908fe37c8c2b0bc6327a108c931134616347018c871db6030456d83e918662c22101c5310c6507fe24e846f09cd07f603089231b4107e6400880308c507be59085b51645077e336801f0ce5072e5b98b69177a2dba0d7c01f024106665978b4b167e125c6958ca082eb0aec1f68efa82771a5c39186c4823b2c2c5ba80b701522a9c5ac819921ba48ac5b181af02ea0474491813a835f0c840288c6e823b2d645858b75016e2a9c0008321029a248c232811c83332cc48c18b3124be00dc58580a9154e48c40bacb3116b22d3430c8e2f22062d045ba8b1f02ea341c2329077129905d65ba871b16b22cc45a68e2f0c32053c68d410b867a07ac5f28d0a81ff07340df842d0cea00045b586f90e6a1cbc35f8b1f16ea15941638b3101fe04ec0cb909b021619f43428635032a2a240ba85db1cd6231c56e833d1e79042e3978b75058e19d439a8b1f0df225344a788c91ab208547b48a890f3229742ed810b0eca167c2d1854d1cc9065e33a8b411c5e3a620bac42d16ea426c2ed8b310276342431a859f1cd611f42dd8adc829f0b1c38d86750d2e1c8461c86c5037e1dbc65c897d130623244a882151a122a2415e8e2e829b000434b872118720cec0e6827f100a35346bd907b194e11640ef860d117a0aa209dcb310cea185c30c8b4d1056218400086970e421b1c0e682f904fe201208ec213009603fc58f8b310cea10b48c1811d00021a5c39086c7039a075413f8bc5100a0be4415411d8cea460c38d8565027625344a78bc3122e35642c38e8709823da40548a8908fa1e641bb8c3702e62dac2448a5d16821a642ed909b0eca04742d1859f0a9a05d4338413b8aca19d468486851c5e06240ca8a8906ee34342ed8add023a046c80f833d015203045b5858703d6397200ec92b185a276c4a584c9003a1a1207fcb1f166217142df8b7710a22d62021cadd16162a2419f8195019a299c51989f9109e2dd409d803715ea32cc2088c0d11c2239c47180a90c7e190c4ab88af1132254448080ff0b1e270c8318439112a2e8c55383b5029e220c1ba808100860c3c29084bf097606fc0e986af16c504ee01b829c82731a643c184b90216154c37187d70ca247fa085c6990eca1d9c22c8651233e1c9436581ad13c242942bc90c081fb1a643c386cb03aa0734782852700c1020e04189a50f7e47645d5905881072e4467f88091e162a52032c635003e01948ad808316de2ddc56d8b730f3a334c42c89a516ae33fc59781390df2042c5be85c30b7e198432e8a87163a065c07e8b691e162a94167814c821704e4597801f16ee2dcc31a8b6f19a6269467f89ad10b22b6c09d810a829b17640238379046a090423e81e10db9042e37c8b2f16e62c74382871b16d22a94408810b158104e6597801f16ee2dcc31a8b6f19a6269467f885916ae2b6c09c85a916fa170c2df865d150e) (ReplayFast.packedGroup 6 0x17421284290eda01dc28540e385be0f4c0ce8309103e038a0cec0551e921e543c183d305be00ac157876f109e2104429885101c202a48e083b102be31641f3824507d2005c34e8cc1039a06cc1b0881d0d9210a45fc8bdf08ca06042bf8bfd01ca053c5858b7516e22a9c52e874f0ea200a20a7d1d91062268c4d389671ab21d3c2b9859881cb2a045b58b4716522d448ec85c30c320b9a071c0e107a60b7c015804900aa3d243c182af0ede213c420885310a20c242a08361103a073436186b9001a20142bb845b21da38bc22e84e902ca3bbc51c91d903421f9c88889a519fe3be442f876080ab210407082df07a6209401b904100aa06b4140800d01ca058407183090d36207407fcfe10d89039600680b900c20c247b78531103a4822071c05b02c23dba070c2df07a60ddc18480b3060e0abc05b80f5035a0034140806110a2214c42080e101ca038c71780ff00e609945d885010d4a1d943cc882f05be0f4c1bb8309016e0abc05980f5060e06b414088531082038407f807304ca2ec400686a500c23d242988075109e14043b287d7023a206c362885103860b7c1e98377061202dc15780b301ea0c1c0d6828110a6210407080ff00e609945d8800d0d4a01847a4853100ea213c28087650fae047440d86c50c2e21440718e2f068e0814875411d9eae407c13a40ff85be05040af842918b10036038806f00da0032071c2df06ee0c2405980b7055e176c071807100da19c45ca40e385be15dc40289d90d4a038c0a083e681cb210416f83d306ee0c1c1578309016e02cc07a81ad01ca250c84d88050d3648b207ac2df07a60672072c84107a62cc416f80e510a62104585885116b2213c16f83d306ee0c2405980b7055e0c1c08e8aa717623d2482086330a6206b413a89430d361b1439080fe81c3213c420885310a20b7c1e98377061202cc05b82af060e0c4411581ad050212c403080e116622d645a68b0b16ea18640728275154e248c34d84711a7e1b140a780fe81cb00ac92f40e185be0f4c1bb8309016e0c1c15780b304560a0403081ad09622144420885301ca38bc07a80e104ea0c6c13286a517623eb428087650f3208c462c83e9106908c67b98033028108ae16f83d31f9a0ec420a814081c30b7c1e98377061202cc05b82af060e317c01581cd03aa248c2588f490d3611c429386c50e420024070814118b23d741f489b70ec903d61bb83d3055e214442982df060e0c2405980e5108238bc42780b7015226944d48bc3135a254407a8c5f246200ac0e68923077e12c47a4869b08e2185c362872111d24844004858701820e7c2c68d09161d03d642881c3109e43ac1bb83d3055e214442982df060e0c2405980e5108238bc07a8205068d03d642882af05220c9442882af0522213c07a8619047e1c4410ac8d7161903d631d82df07a60ddc18480b3016e0c1c0e4884f10a6214411586170c323d243b78bb103ee2cac07a82151f12244c4d382c71ab22a543f488d7121103d6157861905be0f4c1bb8309016e185c7a48bb11656213c0fb80b3039221044298ffd07ee268c07a896713be0e848268dc0845718ec16f83d306ee0c2405980b7060e0abc0e4885310a208145d6822b119a0fa47a58fcd17ee22fc13a81411296235c0198d07159108ae10a822b01ca0e6a115c63b101a45a2072c2bd0bb60ddc072421586ee2c8456585db057a039623481e501ca08c412f82890b4508164d48951134622fc16f83d306ee0c2405b8307109e210442988510be6047c1d8815f18b209d40d6828104ca3eb403085310a5a085433e85650456178c102422b9212203458a421586ee16a41028def057a088c11881e5230e10a2102c047202907264299170833b413c7e640ed84ca3f32045c5470469022649186bf1d6501f610a8eeb1d0d014e0ca85cd0d0900ee15e85db08d20794072822b04be169201ccdd5164d00d61a28e4680531e6c2af401b8e4a1a5c3794019840a003600688511ce100464e886491c99003e3248d46801b00640148e450cea213c0078011001a00ec01a8039046a006c4268088807300a47228011001e003439a8a128037006400f8a4f001e004400680291c8a262430c85e31f3a0ba4849863701da31f40298d2d033900660148e45001e0034008884f00320b0401c808b0f460ba433a82c1001a003c008884f0052391401c808b21261904076803b006a006c41786f9134a08d44d685e303923e7466e8fa680731ca401c401b85d2424c1608641105e269467f82e92126324c320800f001a0044076807d003620bc72d89a5135a163436b8bdd039225da014c2e92126003c0068011109e0064014808b0e0a210416087a321b50ba6007800d002200ec4c482e90c0e3dd2174c2e9001e00340088989068612bc47d43438956174c738800f002200344c481b7149e18640e48fa70116176c7ce85d71c8a213c00c80ed06860fb425b42e983923e9c25585d31ce2176c7ce85d71c8a003c008800d1312213c00c80ed0052022c0db8a4f0c320ba42ad834307da214c04442e9801e004400684bb109e00d442982e88977207c2554029801a003c008803b005112de7bd8088895f1cdc7ba44ab908212aa0cec19d12ed12ae008800d001e385c2ba803b18fa16944288670839331f40298bff039106765ff8fe281db08142d4800f0022))) (q (ReplayFast.packedGroup 6 0x82c10280e9030615e42bb806d22b61c8c66090a1198e21641c1422b8d2220aa0c1c2050b5e082c2d485a30b3e060c115915a81d303a48da422b8d2e1c8c1a786fe8447200c7c6420b8b5e128c102c1db150e2cbc2e38b1c83932d8c5a7863b1689070e58e85ad0b7e0f6459f4185921219f2038c85307ba01c4865915a80e301c442980b71246456a05cd0a50dde47443054099a14a1bdc04c806680e3214c038872522b501c642b884707ba0db403881850172288c0e1880105ba0b8c03790a50c1601d41a7899a8387214c410915a81730db43ff88030af240dc60d8425017106163c19160813306145dc407190a614ac038885910ae211c42983dd06da1dbc04c81c30d2e40da0e1cd4b03a6200416f82dd05c601bc0e1846f22c6182a0e1c803100216bc03a880f069e129c66b86ef03f238bc0d9879908de011412182b90f7e383c4d289a7135a35644048e3d12121fb204cc42501321e5a038c8530f26456a037c80105c20b8c373406d80da01c4037801883672ddc5438b4b15b62bcc59f86491b86380a0d6c7bd0f7600620d5c69d03ea27620d0caed16062b546598a8082fb0d7c72f412b8f1a226a08ec1ab0415039e324922e81c73e1459640e1966e2c046798aea80ab31bc5ba400d834204741f481c900aa1b3c157800d0026213c420885310a2038416f83d301c6470404d80b5012a0ec40af819d025601845d88f490c2e149c29688050ebe039c0be842900ea37a485c85a10bae3f6a0bec3d301c22144420884f001a0abc02a81a1039204741f480e30152026c04a80132382067405a8bb11e92185c16f83b102560184293852d0d9e20143af80e706c22ffc4b0830703c2088c6148dab0b52070c916817d0c760d1a0bec833134a26a45e1895102fa2d5438a8b4e82fb19f433f8909032a161c53f846d14e9039e16f86cf1c5e19ac876839b035a039c5ff833103c2155c23e817d0b1624c449a89ad117e2f5c4d286dd0db20aa43ef83471e962dd20d0c0550d9e0abc0068013109e2104429885101c20b7c1e9802b009206cc0d0815f18b2067475c87830d322174009802b041a005404d80a106122ffc40e881f08521b1403a84f718b9068615781b310a20384876884100aa1b3c71783d305be00ac024800d109e214c0998097014a248c1848f4906c2207440f86170c6614b429884ed10ba10c42c88165034244444d289a9135a33fc4a888e9144e48ca0d9c0e107a60b7c0158049055e003400988510af2201442e819d0266027404b8923061215047a4881d103e1aec319852d09da431a0cec2df07a60ec41f3805b02550156157800d109e2104429885101c20b7c1e980550af220140ce869710ba2c0c5408b6b16522d445a391d9032a170c30c863b0cfe252c4a488bf183a17cc41a811f07c1067602a82df001a15e440282af0026214407083d301c6470405a83b102560f9c34f8a5e8257017c14286331e91038e157800d0026214416f83d31ede017c02d86330dc1015602a8b390736038453c885315f60abc599884f167a214459a88411c5e003416f83d300561a5c54b90ed1642353430c80a5060231644aa83e9228901564288841055e38bc006885301c20b7c1e980e30256015457e8b030d2e3534052809b18b20c241f48361119a302c1e6405587a60b7c070800d01c6004c02a8307061207548e0809b10ba0f9a02ac3d305be03844288853108200341578e2f01c604ac015808d002a004c427838706c220740ce805508ba0fa402b80a517ed04ae5ac8b4d16162a245b585b70d2e3534598809b0c320c24696836115b9038e4288841055e003442780e107a6072408e83e901c648b208ec00d00260b7c1e98bf7012e36d47b740e39c5e023416f838700aa0d841848a3703c2038a02ad0ed00aa2d0c53e8ad11b86233202ac05514f62c8c7b68ace81eb37e48318a7e81c70b7c87680e3168629f45aa8b4f16a223344d288c9135a163466e80c115a20d848488307153606fc163871306a60862071c2df070e015453d8b23168e3db4567836106524244183830904ea17ea02ac8cd134a268c4d489ab135a22fc4a8887b0b161634060805514ee2cb46e28b2920c62b2c8488a9480ab3e5c30c8ca102aa17cc2f8867f0a7604ac226819511662a1448789b109290036427884110a6214407082df07a601547a482af01c6072407a8307061202e48e084250762057c62c87470eb21d5c130875b04ea0fa4006811d082a118448c857708b628dc335855703c2088c100855902fa2dac5a38b29119606cc5a8417d9c5e05f4916820516922d5459681b383662332102c7a30e2a20d45938b4f168a06ce4d48951194105f659e8b410e2a2cda08ec2af085237a40c0811d103620142bb845b145206ca08ec11d02fa06ce1cd81ad833a38bc87681b3035a2b745988b4d07322a220d6c1ad036106ce53e8ad11b860aa20d8cb23165a2b2c6e287a3002106b68bf8f6d24b50676540819d16d505f62bb85a081eb038c15780551e92213c420885310a2038416f83d3066a0dd41b08003103a207c07a830d10fa02a48e0805d00b610941d8815f07a21d5c130820b100a1bc4006857708aa15140be8430833b2ce45948ad51eda2d420bece2f088e43b44d288ab135a41e4406921081eb0b7c1e9828f04ea07647e683b106b603d400b81b102fa) (q (ReplayFast.packedGroup 6 0x6c491c85270a0220ac420884f05da0bfc17c8b31165a4884411880507e226942eb85e30afe1c5447180a103c22ffc4ea41b180ba017c0dc8cad10a2004c59481b704ea0dd46d588d71082213c1cd90ed04462cc46bb81b084eb004c02e805f037232b40ec8851164a214c57c800d15c606dc5918b29152a09d45658ce10617238c4d28ffd18a109d61b08c9f0bc633ba0ecc78910a22c940068ae310a6017402f81b9096a2ca428986f90e7e1cec596821d12c209040ec873f001a017402f81b90f1248e413a900709fa40a48058841227a46a2120c01708be3c1210ecaf9152a0b1c4eb8a4915963e4c9008ce1067a38d447288e307720eec6208901177e0874831901083b31cfc0db896106c245ec677809b13c615fa0dcc73503f9061e31d85f11f6620ba05dc85f1a023e22009c69f00be01743c481870e4233f436281fd0d8e1e643e287c10a4a11c429884b910a62cc43ec876b002620ac57c806d037227845588285048238fc56581e1066e02ea0c3c7890d3e017c02e8cad001a214c4288ae315f22c9400984ef0a4e140427e850310562c8c420884f076a0bb45988b2d1db60fc44d289a3135226ac19888e31172254443d811f071e091481487c50032474c401834300fa01b433580a10136061c185833506c20ddc1ce4187964a2b8c0ec82ff21223d5c21189d50b52061c5048189175e1a0a1a1c803165a2be46a08343037a071454a8283058e28140f28aca86871b940fd82bd0505004e3c4885315f20034571869f00be017478292390ed61d9400982e110fa09143cc87c1076a2cc41f88e7910610cc61c885f70653227447943258e021bcc71f9163097900ee16e836b1cbe079464d803a863f004c6638fa30aa61f5218dc1cd07ba07544158617178a19f4717831780fa2082152c6fb0f4a2ed43f4420f85be0ec203ec5790aee01b2000c675008601f43958c290002179a03ec361189235ec0068f8f041e49ea026caa71586003457a8a890b8619d403e804306c20b740838c49100a35ec87d8f8f0d421a7c10783b323820134621807500ee109a083cb0b058e06542e18675169a38bc33f894b12aa22fc43d85f313de0e2483140439682003433a804280fb2b0c3ed867500fa2c7c00087290642175c2518049020e1264377407d958601f418b82bc80fb16fc2b284b5161601145448281129a253c46489171ab2497c5618b0b0fb61c8434b807d154e031c1ba81d30f2a090c15282d680fb0b1c38d8bc70ede01f2021c421008638ba18bc72124bd0ad638d8b0b058e2d042b286370c3232844a5894f117e35643f78bc70ede1e642f884ef0e9233dc5b84197832e18645a64001a38e2cc44288b5910a60dd46d58b41001a16ac15a8e2f000228240c08042856b0dd46d58853001a1cfc46b842105ee497a0e7c5e3008e1cfc89d8c4d002a299403a84b30469060642783210e7e0b74848909504023f7c0c081cf084e009415a831f0de90b9e4998b6316be394c58a4193836e185c50a8a4913ae2c8c5968b0d164e2ca4006885110a621041768ae3164a242457c8b310f46249c91089a70d0235640c7819305cd0bb64288841164a18ec5984185830a2c9210ac215001a0ba64208ac2850b0bb47fc421590a60abc14282150c76003455a4285801a2ab210ac00d157e0a144a48c1d175a2aa441788331d4a0fa44694109855e185c0068853109e2104414810915622afc55b8ab5155a2b0c31d82851296252445f8c1d175a085455442859a122abc46b8d1114d904264088109055e210442788530c2e285452489d715f22c945918b2d166218ec142837d0376176c9328b0d1212381c7ab86f9164e2ca43d189270d0220bc0c78193134e3564173ce83062d0a1659282af16462104598884f165a214c57c81091052185c1738a7706962c940ca863b13ae292450a8ec11c26175c2b1855d046e2b2c1fb8ffd059e26ac064887b1bfe0a1421e42e7855e2c8c57c894b129222fc60e8ffd159608561728f4a82130abc414884110a6003430b8e2f021243b48e3828910222be45928b23164229dc6968195042a2b2a144d0ed156229b455b8ab5155a2acc7b681951552085633f82e51296252445f8c1d1e95042615788411c5e213c429800d0c2e0df40848ab1157e2adc55a8aad15662b0c2d5811b1ffa3e244668aa91d4a0fa4700411b934a26a44d689510b1a341c33f80c118222aba084c37d055e2104717884f0c2e08540848a0910222c945968b2116622c347988a42821304241578841109e214c30b881106fa38bc57c8b23165a2b2c5908b3116520cdc14484ad059e1cfc02385e303c2030408d8c972119042615788411c5e213c429861705ca0c6c46b810910222cb41448b2885531d1c7178b3516822c3c8668c7f0551085615788411c5e213c30b821505ca235c40882e682130df408442e7965a2cac14482411651085615788411c5e213c429861710222be45928b23165a2b2c5908b311ffa26a44a88d0704290b064d28ffc8553342459e428f91c224c48f08eb685132c345918b25164237bc4d88d2b19190a161e08f2085031594029426182ae018212fc3611f82074c10682dd0012327c07885951aed083616e8361001201cc0c0820d201508c67e082dd22f6082c00481051fbd082e34b8c390d8e14cc7df42058b46122c2cf41838b5e) (ReplayFast.packedGroup 6 0x3c843b78406804f004c5958b0d050e213c4288b25004e214c57c8b2914ee06dc5918b251212065462882c38c760dfa143cacb0e6e2ca41be92651642122439b837d24ca2c840098e0710a6213c2d485e110822be40718b250c4a2cc2142c73706ea04940e98e07050e011414282a582220c3a143c3751c0e074c39b8125008e137c68e8170850b074c1ba8045000e1e4c110828700fd09d61fb88a5095a1e647718b2083a301f442e419383fe12742b78549186d061616f82e31e0a114c03641718e6e049470386c909be0112065c0c91e41004e0098841109e214c4288b31165a2be40c280cb0f321e8c594869f0e523b8c37886ef08fa12740b88cad1da607043c181d104ea0a7c3b34171964a2c84320800d06422b8c87689c71db5032e0c28851164a214c57c884f165a210459889d7149228540c9876f17621e0c0a28b27195a00345718d49134a269c4d588e319fe356443d83471b2606dc5948a951646323c37d82a506ea0bb40f087eb1d0636ac15c8f2116421aa40c78171019629da0c9c18510a62be44278b2d10822cc44288193050a00dc5718d4905860464656428583261be40c28841166221440098b2305da20bc1618cad0d320704362828508de08b413a80770a9e3e52161c9ab10f6268c45f89a511c606144288b25109e2cb44298841001a0d0c1a38b270df62ca20c9c18510a22c944298af9109e2cb44208b310026275c5248a15032615742b182c3001a280c57186171a9226944d189a71356238c67f88bf1ab221ec1a18b27068e06dc594831916460bb476185f3066204a4093844d1e423bd409f434796622be457183f1064229dc8318a9506ea06046d589d48687004c5018617001a061434c8735038207cc91c8b2309de0cc617685f0858721444278b2d030a214c4208b31002632b434c873503821b14237827502322b8a13ac2850d320abc6cc850b1d72153c084834c832706144298af9109e2cb44208b3110a2004c0c98cad15621a6439a81c10d8a11bc13a82850232203c285803715c504665588af907e235244d5887b1dba04648ef8a94850b1a643b5923913c236640848eb884eb06144288b2510a62be44278b2d10822cc400981b716522c8c176882f134a269c4d489ab19fe35644a8887b0dae1fbc0f082b9058e2a543548a771d96384c57186171b323ae20c9cb25001a280c57186171a92269c4d48d5912a21fbc1638a9506ea36ac5908c950b5231820c2c851164a214c57c884f165a21045988013161a24240c981b1164e32b4388800d15c60614591827514060b0c14280271bde1e640e28237152909d60c28b2310822cc44298af9002621440c981b1195a003457183f1000e213c5968b0d164e1c4434f8909164a1dbc412830b0f320cc454a8bc712f2307476d8c870c6a2c847f382550aea09d2198c78b001a1a7c395847713be1bbc131827f0eda353422c8f6a8617349c6a442c3801a2b8c4288b2510a62be44278b2d10822cc45018617050a1e646a4823713522a544a8872b00a632546148a770bb62c82142cbc50d3e483c6ab8e8f04eb353403642379ed234946a44185802621440c981b1046e06120d8c69f0e4212e40e08783001a3664362882b233e042476a418585da213c4288909161a2c944298af9165a21045988b27195a1c44006800715c63b6c4d389a91ab225440c2861710561dbc65c87e90f5206c211bc2ed0026064c34f884f10a22424592885315f22cb44208b3113ae292450a80271bde071454a804b058e071c3908b27195a00342348ae30c0a382456589a3134e26ac19e8d05117e356443d81e71d86329461587ef0fe21ea43bb80811745071e15e87091959071639580ae8327213c4288909161a2c944298af9165a210459881b716522c8c3d1870505da086c4178927152a269c4d48d5912a2230c3f4876f036216a401383fb195a064c50141b192122c345928b2d13ae292450a81850d06399c30e85fc802706c400981b716462ca40e28cad038e2a544208b3104372c34386884f10a621441768b2d12122be416387a31ab9071e34c8b0d0f12214439b8b250d8a1b1c67e84b908ca11c40e3884f0f3201b45968909050a1c141618b20838b06c45868013036e2c8c594851313ae292450a800d10a621445718af9164a0714565920110822cc431d8e09134a268c4d389ab19fe22fc6ac8ec3109e2cb448487050f4635d43f78277124e36fc2418f21110a063c0b880cf10c507667958280838b2144429800d0362004c0db8b2316520b7411b8805038a2a544208b0d0e1a0b741b08b2515f22b8c59883f1198616cc4d28b21007629dc0138223007e06541a981bf0435071602f8789046e003416e880504820d844288b2510a62be457181b1002606dc666884f164e21040ec806d0afe071443c8222846f2144592885315f2003457181b100261a6435286a7164e01b4427884103b32cb40db8b2316522cc431d83f1232a1c540758c748363004c0db8b23165206c43ff8699164e32b4006885315c62be40ec896106c2213c11b8dab165a16a442082ed07362cc41f887a30e2a00440f080c1185d07660d88699195a2144592885315f200345718013036e2c8c5948acb06162b2c57c8ce1152a0dd46d588d713a906c6009805d00be06e465681d90f12214c57c800d15c62c9c0db8b231652))))) (q (q (q (ReplayFast.packedGroup 6 0x2be41aa8845166203e44158627045e18c4343868f164607543658c5d002a115422884c30b3e2b2c59083f7234244c4466406f811e2a54422800f21c220548ad8697018e01c457c879303a641bc5658341004e2cb43c18b2b0ede2cc40fb83f7114a3d640f089a51346238c4b390310e9e091408c819f00dd04660e986970ae206f418b8dc4811f003c870881522b61a5c079822f011e216457c40f38f2a03ca047c027011e03e44228b3081f3003c40a915b0f062cac3b78b2d0e3243840fb8cd512f625e44b38c1d0e9e352441882451f4a2b8a047c027001e20548ad869721c21b144228f49166201ae571882b07e22cb400790e1076a001c730852511fe23f445c8c1d071e352412287990ed207da013c855001e215c57c90e1102a456c34b812b152a0d5438f878d0d8e07340df86c5004e023c58684e11a72262c60e80f900d61bcc3cc87b9035a078459885d1106229dc1f4803281f3003c870881522b604ac54a8b25161a0d542708d39131630744c989db0e3a0b74232878d08fa1144262806d18ba00fc4218f4914ee2cc4571835f0166037466190811b622c8a047c00f21c2009c16e8b2510ae2be440a915b0d2e1c7c3c686c7039a1b143c7812b0e8211bc0fe8f0f164601b405a884306122cc41af863b030629dc0248195011e00e44d6894d134a19fc66186171e922b8a047c2dd016a0c241af8e1b0de606b4191812f00fa17a41d4403988fa128c0474027801e2c9442b8af9102a456c87086970e3e1e3436381cd02562a543628acb05de0e9c23e802705b2210c3cc8b3107ee20c44d289ad18ce00e45868741094607ba047c5b5164100e638e83f4804f132c86a400f965e003c62540138d2e01f42bb92450bae3aec25187cb0469003e0078b3110822cba007c02715f2003c597801316561e7404789a71ab203e4390872b164e00e46c98a9481f3023c4d5887b134e35644d288e3004e2cbc0098b2b0f3a20b40078851164a03e45938cad007200341a38b0d175e1c443f440f9965e003c07c8851164a023c4d48951004e2be40098b2b0f3a1a5c08c81c514ee094458685d70e5a09bc61481e106722b2a128c1950d2e20b43ed84b50b9a15941408cc90d06185c03e86350c762c8c6d8860f0c1a028c8cf80b882332cbc00780f910a22c9404789ab10f6269c6ac89a511c6009c57c801316561e7454a811915960fdc19e9031114a03040f08bfd161a086e38d8f6882330a3454a869710a22c9457c882d0fb629dc2de9063076a0fa41f88ae3001a246417283ab00fa15dc4f0825b063e2fe207ccb2f10a2003c07c8cad0d2e2ac4590808f135621ec4d289ad11c6009c57c8b2f00262cac3ce882d0fb62c94320821b02322b8c1578251152a0b1c1a4827508fa12742c58593079616a41df90ed018220145658d410afe0fdc731809b087a13447ad427581f22ac40138af9011e269447189ad195a086c1288a9506922cbc0098b2b0f3a003c08c8ae3055e2c8c5928697135621ec41687db186e182c379854908f60784237847304ea0f2c6cc8acb100a01442bf8a77014a3c7c831425196422c943208b2f001e235c53b90ed143a162c565847d1739086e5908b250c82003c07c8cad0d2e2ac404789a912a2269c6ac89a5135a238c0138af9165e004c595879d13ae292450a8b0d1bde2ebc2428ec70b161a0c23e818f0de60a540f0871b152a2e747cd8aca81f32c8404789ab10f626a44a889a71ab2268c4b389a511c6009c57c8b2f00262cac3ce882d001e275c5248a1505e200345718851164a19041a38b0d1bde2ebc2428ec70d06063c14a87110e362c9c4098a950d2e03e4063824b0ede1d3a047c02715f22cbc0098b2b0f3a35246698ae3055e023c591402790a62cba007cb2f10a62cbc4278b2d004e2a54594801316562be40078acb1e16258c6a880af18a104260f08bbc801f2cbc420800e81a30244432400f909e2cb400981b716462cac598800f134a334c047c63b10a22c92007c027152a213c5968af9058e2cc4594870700262cac67f8cd908fa003c427808f1652009c54a8b2d0e0e004c07181b716462cac10d82ed14021cd46699071134e13ac6ac8f4e801f2ca40138a95109e2cb43838013165633fc86289ad15f22cc416380e3036e2c8c4eb8a150b52003c592863b0436334c48985e30bae269c4d4877514ee2c846ac895101a2194c12840af952a2b2c7c98326804f009c427808f96522c9c59686fb002600e40718cad001a2b8c0db8b231656275c5248a151082214c42882ed16622be49108b250592244c1f8830b134a268c15f8239117e259c5f9808f18f5009e0db8b231652009c205884f165a003c42980ae801f16a42ee884b0ba62c34598800f164102be57c80131652213c0718b2d004e102c2d48369036e2c8c5958b2510820bb45988cd3134a26a44d589ad12a221ec084828520ca07840578b212422004408c80c1144a2b8a057cb250e6e06dc5918b291a2a02bc4848a77032a0b0a142cab113ae285438283f91a9e014453b410990822cc41b48737070a124c17b807f161a02543828d7e804f213c01388d7050a2ac40138b2d10a62be44288b2515960cdc0098b2901c606dc5918b2b13ae292450a8a77032a210417691c702323c4416783f715c6268c4d580c90b9e04244b3887b076a0f047d5843d1056) (q (ReplayFast.packedGroup 6 0x205c3858b8b152a21546be82d3164a2b2c0ca83f711ba22944d281e1115608f401e81008107007c6724039965600e459288550c4e1a1c3478b2d16461684590903d183e27da01cc6170cea263c31986350c8222c46fa40278036003c40a915b21c20f740138859164a215c4158b2d1716211c59880390d3201fc34e8b2b011a02ac02f81d5201e3b341838acb012e0db42218f19010502ae595801b16521e8c30b800f21c2275c5248a15178a2c8c31d882f134a268c67f88bf12ce32fc2f885f31f56113429e811f07ce2b8c7618c7b024e01be3a78775027d00e6007881522b6438400d8b29004e215c59683dd108e2cc43d18b8b1056216459280f31e2a1b145e28a950a622c8c783863b14ee03a441783592261009e42c800f21c220548ad87950f263c1c53b878300362ca43c680e3165a2cac25289230ede03a401381d30d862a541ac88191326262c5fd804919b211f46ac87e90ab2139c4844027965a2cac1ee900f1d9a0c1c565815306da211c75a80828037003c40a915b21c21a5c0138b2d00de2c9400d8af907ba02ac3b7878300e21e4c491879516562a5438c81191326262c6ac89db183a0504783818314ee01240cd81a503f600e403681cd1f82403c7668153108e110c5988bf70c0a3d6201cc697165a2c943b7878300e22a5438c83dd0f26248c3ca8119132635644ed8815030629dc0d28049131626cc6b680b50d860c740fb803909422c8c19d813500ca2de20fbc1f709cd07ee34b846f093a07fc0fbc4e91efe17a42a48c84834b2c345d7803f0fd2131c3cc8dca833701c454a878316561dbc3918b0d1cda059a0a0c00f21c220548ad806f004e2cb400d8af907ba02ac038879312461e5454a87190232262c5d98c1d0d2e0b7c16e8ae315960d140a089cf02cf211c5984141801e2054870915b00de006c57c83dd015601c4491814103060b7456582e305c2009c59687930f2a2a5438c8119131626cc23e90a5164237142c7414185c20b8c03682dd06de066c05b830f0d7e329c852849d0bca3b6208cca95102a04641b78f07016e0b8416e82e3061e2b2c03686bf068a329c40c90a516f902ae0a0800f102a456c055813b161a438400d8af907ba009c596806f164a1a5c4ca89511056211c30b833b166231e431d8b228283003c8708027165a01bc592881522b61a5c0638a950e32046400d8af9015604ec2708819068a2b2c18e80b3016e0b741b186cb039a2ebc1ee882b1af6211c19d807d16620c6c0a08e2f12920a8c60e80fd1b7902ae0138b2d001e20548ad90e100362be403780aa829311c40364119902a060c65a8a7681571a5c0638a950e320f7459288151056211c2988b3101561c8c23780f30d8e01845e281cd02c2055c591806d063a18ec1718acb1e0e306c1a28183088620645fb898b11422b8a055c5310c2e119438c8b25161a2ebc270919f18ba11542288d7b15960d1440c8993132a276c4a88e8718f2325453b86350c762c841b78b230b4e317c112401b804e2cb4007806f164a20548ad869721c2275c5248a1502322cc400f8b2300362a5438c8355058e059c3918b0d175e138405588190ede264c4c589951ab231044ed89b312a23c4c3cc81f70dee078410c81bf04f61b2c232919f098233dc29f8b2b0ee606940a4861718f21a1431e8caa8293009c596806f001e20548ad81670e462ebc00d8a9506aa1c6459284e11032264c6ac8f13161a02ac3cc811916621dbc34b8c41058e438400f8b2313b6262c4d981f70dee078410c81bf0d96467c67b8b2b0e9606943b98465098214fc13d899710f6263445c89d7149228547a4882b0fba2b8c1da83ef072622440a4888483ef1a5c23e84c10b6a119459086cb0952073403e90c082cf003c00d8a9506aa009c596871902322cc400f8b2300de2c9440a915b0d2e43840b386f30de211f43cc81ad039a07dc3b786c508a2430403e8b2116fa338c2da41f78e3202ac66a8b0d12fa26b401c41ad803e1a5c3638c390f26248c228800717f243040f784a30afd059e0138b2d00362a54163800f06aa1c6408c8b31085a01bc592881522b61a5c87081e102ce2b8c0d686c718721dbc3c989230156001c586846f03de01b41708fc1040e408a0f7c2e3016a0c320d6c027165a006c54a82c7001e0d5438c806f102a456c34b90e1037e073410c88c718822ecc4c98cdf10322b2c5be819f80fa35da0b3c81505be20840b381bf039a086403e8c4116fa304a0b3c2df07a61a5c36385410416248c05b8153120d006e08c8b31003e10b40378027001e20548ad869721c21c9406381d301e61e0c00d81fb02ce2b8c16f819d0a8215c48e04167801e438440a915b004e10b408c8b310d2e1c94079801b03c2031c3c981d320de2b2c1a08923028a1e0c595876f1a96007c591806f164a2cb44eb8a49142a337c47088e712ce22640b386ef08a200e45fc41678f321f2c376874f0e9a3eac37f824b049213cc0b388928037074c6a587250d2e006c85a819f0f9a2fe416b8770823310b4013800f00de20544168860811f1c641aa82c71e26206433d843c80df009c596800f102a456c34b90e100de1c9454a808f076a0f4c1ee83e515c62be44228b3107e2398447f88fd117230741c78d49048a1e6481481f6811f003c40a915b00de1c9454a87230df2009c34b90e110b2) (ReplayFast.packedGroup 6 0x3c8708027102a456c035885915f200f4186830706be470453b8d7d152a0cd400d8b2901062cc437c8855165a02ac31786311ef2026c04a88050d3200e2055c2c7001e006c40a81af16461be4594915b21c2275c5248a151e923ae45718b2b07e2352411c89a51346269c4d58cff12ce356443d90c51f563c4c149814b087a14ec0c5403d9662003c870801b1652020c37c881522b606fc0e986bf03aa1b0454a822f06aa3d2475c8ae310aa2cac1f88d49165a1d1411c89a5134e2674163847d119235642d487ef043e156401e84e480d7006c594808316622164035408396621e8c42a8b2c80d72b2c57c83f7001e20548ad8b85004e1be400d8b2921c222944188f93134a074c39c8c67060e20641b981da804f006c594800f102a456c87089d71492009c57c806b0ede1e0c3c68793094a2cac07180070106211459880f9152a074c8378fbf15962e141b98a7711ba0fdc45289a504720e8c471844d0a7a0c5420180c517a9020e007881522b601ac3c6801b16521e0c07184a5004e2be404180af15c604641f4841701562b2c12b8f9317b5046600790e1102a456c0578ae3004e2be4035878d165a1e4c003801b16521e0c0718b2b0f2a1dbc1d08c5912ce1f444bd85410abe04d2057c02715f2003c40a915b00d61e3459690e10f26001c00d8b290f06038c59584a512461dbc05783e92402046409f8a77034a0d5c2178fb1103104fe05b8182823303a40be8b7c815f2c940138af9001e20548ad806b0f1a2cb48708793000e1e0c59589230ede006c59480ab152a0d54014908f12fa29dc47180b703064542055c083003e2c8c592802715f2003c40a915b00d61e345968923028a43843c980070f062cac00d84a50ede2ca44eb8a49142a074c8378fbf15962e141b98a7701d220644c689931316259c6ac8bd71766101c7a6824e8107003c40a915b00d61e34013886080d7009c57c801b1652003c40a915b21c2020c0798f150d8a2a54385806b10862cc442a8b25011e2b8c1e98f490c2e2f142988b2300c218ec0b08157131e0c245fb8a7707d20d7c61a8d03015d023e007801b16522be4870881522b63c5454a80f31086215459883550e161b1c0e686c5070e0fc404781f3097248e47fd846f0a16153c03b89e4811f003c598801b102a456c87080ab237e280c4d2847318ce138440c406b801e438440a915b01063c5454a86c501e6009c0478b3115f2003c870881510c208bc7a4806a811f009c57c800f21c220548ad80831e2a2a5459682c706aa006c594870b0d8e07340df86c5108a2c94047908f14ee04645658f9324922f2a08cc01f1aee0d7c03e8455001203742bf408f801e438440a915b010603cc422801f00362ca478a8a950e161b1c0e681bf0d8a009c1f4808f1aee01f422a857f03ee028459589dd0665023e1f48af9165a0b1c007801b16521c2c40a915b21c22b2c900810b15c61e6407183d31e92316467e82608107009c00d800f0106046459888431716003c870881522b6009c04181191662210c04783e90d32006c59480e3165a2be40fd9201027e2b8a0fdc00f0106009c08c8b31108a20548ad8699165601fc0fb83e91086023a0fbc843001e438435e8af900362ca459681a5076a04220d2caf9165a205453b80e906ae20644c9899717ae21ec5de828303c226e2084c00f003e2c8c00d8b2921c2205441588450c2e2c940cd8a7701d20d5c4c788190c6e264c5908bd7021239a209fc07f07a63f3462c8d731b9a025c1558541066606fc0e98acb152a0b1c085408f804e020c08c8b31003e2c8c007881522b61a645958af921c2023c0d283b5000e144c09f83d315c504fe1c8838f049204fa0d2c00f102a456c34c801b1652038c5c58b2d004e020c08c8b31003e01fc57c90e11056211459281a5086a1b320d2c01b1652003c40a915b21c206fc0e98a95058e423c0858a771596066e059818386be0c22047c02715f2003c596881522b61a6400d8b2901c62e2c041811916622cac87088ef11e222e448b8cff18ce356447f8bbd03c2060c0e98a95011e21145924183965a007c3668465108a2c940478a95028237b458684e11212230c26482b9007a08f20a0c435105504fe125824d001e006c5c58b2d165220548ad90e113ae292450a812702460e2c5db888509ea22442468cd912b6258c227887b08ca3984366813583a62a5208cc00f102a456c34c8b2b0ffe2be400d8b2921c2275c5248a150f5a046442a822f165a2e2c7a48a0310562b8c28983b507e2352411c89a3134e26ac45c8d5910f60e3c1c882931cc2093408f8a9503a61b346f68525161a184c2418bb71645046600d8b29001e20548ad869916561eb457c882d0d3a01fc3ff90e1100e275c5248a1501563d24501882b15c6144c1da886107e235243ed89a51346238c45c838f07220934124811f009e2c8c30786130a9a39fc36681d3060a0bfc0578e8b1c9e077a027c123176e013c27a89750efa0e8a055cb2500362ca459587ad15f2003c41690e1100e20544eb8a49142a185c5e28b230c7620bc4d188b9117e259c2f885f309e2047c0ce8ae307e23b0c63d838f0e9e0ee4027886112ea1f6c3be4083801e20548ad8699165601fc3ff802715f2006c59490e100be016c0ea83e314060c1c1868335015202cc04b809514ee020c598826b0072))) (q (ReplayFast.packedGroup 6 0x2d2c15d814116de18ec1da83d31b762bcc4d183f11ca9006e3c68e8510aa003c4048caf0d9a1e443658b5716d21be40d787330e622dbc81d8b4b154a2c744218b770c761eb405d9065167e07840f58adb03ca03ac2f590c6801f00d459880d7001e438440a915b006a2cc4422801f004e0b84171806d05ba2b2c400801b16521f6c381803915f20d0401e81d300c6020c3b7808f0e723012047c7db09c224240b5408383a62c9478a86cb0e7211c458684e11212001c50186331032185c0b08995061e25441b9805314ed018e3cc80e30f062e843c8403d801e438401382dd159600e457c834105be2b8c900803516622114592801b16521c0c5248a15152a3e4c8a882c7211e23944718d5118822f5c480899719da342c65283f5005a1e9443f403982ce00d600790e1004e0b84171806d05ba2b2c16f8ae31006200400d8b29102a456c4eb8a49105a181401c8b2d17161e8c41889a51346269c4718cff12ce356401a86d50dae2a5423e81f103a6018c36386c903821dbc491846f16561fac0a28b0d232a01fc2b0803d10d1018e00d8b29001e438401382dd159600e45c58b2d0f460b7c3028831134a33fc36b81f10daa11f457188e3006a2a544d48951134e35644d188bf105a200c40a915b13ae29240d7873916462c348ca803d15f2216459284e1121218ec4618e6704ee3b0c434403d8f4620c44d288e3085a0d04153899d018216a42d14039801e438401382dd15960b7c571880100362ca440a915b0f1a21540958857011e2c9454a8af9035e00d459188e30581009e00d800f102a456c87080270df206bc5918039164a00f4598863b00c60f4c1ee8ae315f23b6c4d28c6701062cb43998731152a138480b40838036003c40a8027035e2c8c870806307a62b8c01e8b3107ba2be41f883b500722c9431d8edb134622e41c88129024e0e3c4d5887b134a33fc37c8b2922b6275c5248a150f46398436a86d7152a0a6c0d3873903222c32031c039164a003c01e8b310036205401381af164618ec37c8b2922b643840318b2d0f4620bc4d289a319fe22fc36b886101062b8c6d18f930546047c51586170be5020e007881500c600f401c915b004e2184216801b16521be45988b2d0f462c940d78b230c7620bc4d28cff0dae1b544d489511346259c45f88b91016275c5248a151d86020c5958eb90c2e17cc2f88c79024e04a429e844d161a00c439c8a9481071e8c7d5807f0106026e5df8401111a23e41e28391024e01ba041c4f3091a1d4c2fb81a7176d01fe3ba82490e9d01be442888d1c72224447c824b078a0e3a035cfab0daa17cc2f88c7b024e04a429e84f500dd018e0078039004e20548ad873109c22c343998a95164a00f4598801b035e2c8c42b87f715f2185c1aa8d39131a262c45f8c1d19863d2c571403d908600f401c8b250036003c40a8027035e2c8c37c8b2922b643844eb8a49142a2cb44238af900c6074c6be8739060e2b2c5c28b0d09c20dcc40c8a77132626540ca8d5917ae254443982810c7218f430b861d049e3ae45954063801e438440a915b0036009c01c803d108e2be459681af16522a543a2806b15963e4c163807f1056020c31984730a4e026c183830d0d96018c1c1409b965a0b1c37c81bf0d6a042c3cc876501c5020e0078345004e1be400d8b2921c2058c0ab81bf0432231c5d98ce117962b8c1f48bf680ff1e4c49186bf205901ae013801b001e20543a28b2d007a00e40d78b2922b643840358367152a00e4007803d004e1be440a915b21c20d54163807f0ede248c3f5813f12fa03a46b2407f952a00f40078039164a006c40a8027035e2c8c37c915b21c220ac30b807f0c6611cc041830709861e441af8b2b14ee04241f4908e81072a54007835500722c9400d8815004e06bc59186f91652456c87089d7149206fc35a81cd1aee01f45908b7d243e18dc4c68993131626546b788bf18822f5c4d989510be63bcc14c849702aa034203fc6170df2058c09f86b5039a29dc6bb807d1c62263a035c79901c61e0c34c8eb90ece1d946bb852708be142c2a6863300ee32040ee8162807b003c00d8b29102a456c87083b507a60f741f183e5000e2b8c57c8923007a1e644218b2d01c61a648148765053e14943c8911d03a60bfc54a8e3506562b2a01ec843001e00e401e84e1161a43841ee8af9000e144c1e98ae3076a006c40a8027035e2c8c37c8b2913ae292450a8b2d0e8a24240358acb24020d0440c898d132622e46ac8bd7072209dc36a8dbf09062eda035c00f21c220548ad81d3007a2c341ee8af907ca248c00d8027035e1be4594835d00d629dc8c6835703c231146b1406b86ba0e140e980b300fe35dc36584550afe21e4036403d801e00e459290e107ba2be40038513102a456c1f2892307a62b8c1da80270df2006c59484b50e721cc42398a95165a0d54163821d007a0d7c35886cb037e01ac0f08be680d70d7c1aa881503ca0cac5be83e918c6206201ecaf9152a0d5440a80e920fe0a0a01cc8450036003c40a8027035e2c8c37c8b2922b643844eb8a49142a2cc40418039076a0f4c1ee8ae315f20fc441889a5134626ac67f88b910f61b5c36a8391071e04a4093829b034e064458687390e622a547308b2c80732cc4013800f102a456c870806b10b22be401e8d7d152a00e43c680f88073) (q (ReplayFast.packedGroup 6 0x2cec3c181c103e61b1491c880f045900f619f81950f3a3d6445289ab03c221ec831843d152e0ae41ba8c2280032144009800f102200f434b872100860b7420483bf10a621045ac8063009a185c30c80011699018e16e87210d2e10244208aa710a60c440288d3f056a2d341e78d76808700f4390869710a2004c007885310822d64881804306ee48c47e08b1f009e2a9c22e82b5169a053413f845100ad013e34b81d3018e248c4138eb2804329f41ef8ad111ce0334010403f9a8219ba01ec8510026003c01e81b710a621045ac910316d6065c0219231163d00f60db885100261f6c01f873703a60bdc0e08841007a2c7c3828b6a807f214c18881b710a20034009800f10822bd45ac8aa7169a2dac0cb86191a7e041c544403d9c5e346a00dca1f072d004e007880900362dcc893800f003620345af8811157e20245b98675002600fc01e8b48807f18d4006801f036e440434b87211b6215d412a80f303e60b8c5d48bc50172467c306403d8c7600fa009c01b001e20245b98853007a003c406801b16be204455f880916e62a142e180130e4206dc5a48619001a013c5784013801e006c01e8a850b86204455f880916e600345788013036e2d2430c8853009f013c01fc84116e9004e007880d00362d7c4088abf10122dcc0068063097200f454285c30cea2bc434b80131982214c41185e7108201f45ba804f0c2e18645a481151b92183c6a684788027003c406801b16be1a5c4048b73007a018c0228b1b150a170c33a8811157e0034578833506e20d841ba8b0715b22a8c606803f167a020c009866f011f3534852845c81072c1c0ca85c310222afc4048b73001a2bc45ba804f1db616144d288ab0201018e007801b007a2a142e1867510222afc4048b73001a2bc44068b5f10822dd40318853160e013c76d81950c3226944d48b49135a254434185590106000c1b08d131c79020e34b8cc11a2a09fc6bb8e3c80c7006c007880916e6204455f803d150a170c42081b716921864542800d15e22dd4429804f960e33a476d403d8cea006c0078811157e20245b9800d15e220345af885310822c1c5ba8edb134a238c4d6803d057a2cf42d5858d0b160304918847d057a2cf41bb8fc11082214c00691090d2e407c61b86f301e60acc16b84b90c1601d42138c4308ba031c0e98243104e0a9201ec7210e6a1cdc5b38b1b08262e2401d8b3c8037003c40688090036213c5b0403596021114086401b8036003c4048811109e2b02013cf79002a02547c591f28037213c3c6800f101200d400d8b690d2e34f200dc00f1012006c0e681d3154a00d40138b6f10ae2c240ea81bf10aa1e34367804f2076210c5bb803d0f5a2f144158f4905fe2bcc03d8d491c9e269447190f4809f1b3c0078809003607340e98aa5006a009c42b8855037e1e3436281af108600f60078809161200f45bb402790ae003c4048b0910aa2d5c34c828b10861c7c0d7873117d22ddc5b48b4b05762c7427780270c7616fc2f8893f117e26b44d18ff71db62cfc579803980fa246201ac01b03aa074c00788090d821aec01c8b69009e1ed401a404f801e20243c6885703aa1b044218b770d76074c5528b09039a21545b7804f15b610140318bc51056280c17c847100da15f44104063867a003c4048b57145e27d45318b4b057618ec7fe89a51346238c45f904718b60c542f885f303ce05b404884f509e62e92027c00f10122ddc2328b5710220c446bd827f08aa01f45a582bb00da2cfc82a8b7d011a02940ce8af3198608444d289a9185a22fc4d689510b0e3b0c4e881550cfe03dc0584039801e20243c68857003607544218b770d76074c5528b0910aa2d5c0e681bf0d9e009c16e8039007a2f146d88f4900f500f6007880916de1eb45ab8a2f13ea298c4068b4b057618ec6dd89a3117222fc2f885f309e213d4279811f033a2bcc1f88c7b0252049c1c78031077206a402740398d761b040ea81d30f1a00d43db803903e608b491c403985ba0f4c7a48c3d075a14c4130403590ae1e3467e8ba10eca280c62e8bc5045a01dc2b482d50ff9009e3678b7716122b6c20281eb067a316c45288e30f5a26945b78ffd1696285c056401b90ae21543c6800f10123a1400d8465109e2da44218b77006a2b6c20280271056185c3bf8b6f0f5a26d44d28bc319fe00e4363880120760c3405480b301d2161a01cc6f90e6628c2013c857001e20243c6801b1086213c01a840516ee3a145b483b507a6001c4148af30a2611c42928039004e0b84171806c8073202451789f514c6203436381c10ffe2dbc3d689b5134622e41c8838f023e09341248613009e2d2a01ac00f10121e3400d884f10862ddc7428b6910ae2c2442a82dd00722c748cf8035004e1c343638aa50d3a1a6c81d8d7d070a0f4c90180b315e617ac1f890c7228d00e616e878d109e210c5bb8e8516d2119442a87311bda11bc36381c105ee0c1c186882b02821a745b7835f0152480c30b8bc501d2161c1ed8925066630741e4403585ba003c404878d0036213c4218b771d0a2da442b8b0910aa2d5c8cf80270d8e070434d903b16de31743d6882b1e920ed457983f11a92462c4d289ab01d633fc43d86d705e60cd41af8ef1150d009e00788090f1a006c427884316ee3a145b48857161221545ab8a2f13ea298c0d786b317d2) (ReplayFast.packedGroup 6 0x400788111566006c6a7871b0fb6008455d81b71d4a039c55a4021801e20440008ab30036084c34b8721064a078401085e1156e190486f885315590086000800f1022407c428833506f62adc55686411a09006e000800f10221cd44208ac300361a5c1a88a0910a22ab419a8ab70b56300c32089a51a0a26b40f08d5e8037084c009800f10222aec383800f102206dc55a8abb0622004c3ed8ea50c9221d491240039ea63422000c013001a0004001803d0df21c8439b801b036e012c1bb85db10a6214442084690042010475c8059040603f202cc0b71175010634c8783053a1f6c1da80072452010429285010f2241140e681d080831d943b58799048a0b2c4d289a3134e238c45c8d5902f20e3c2068ade807b000c00080130fb60af40228853007a0d8402081d31afa0f8c02a4041808200f464f82dd06c200040018017057a08c4727800903ea097a020c03d0002000c00b807d1af500f600088530006005c03e82bd008a004c3ed803d00821a5c079808f00ab074c79f404180020af400188531082011400684b910a206dc14b80208007000400680130fb61cd49188d150bae214419a837100060d841ba88410082013402b847d093e126c822805910ba015406085a10ce205fc86081ab1d1608cc0978303124605043664055853a004c3ed800f00aa476422089a5135226ac4718cff12a221ec0bc82a714de0b3456a8ac704fa1b5202cc29d00261f6c3ff807d039a07046f686c70d920c3402a876f08ca02a48ec844101ca26940a78cff048a2fb436e4057811608d42cf85a500ea40ba026c5d70e6a344c2518ebb0a9208d2020cd1506c2175c9188735001a06dc0f9869701aa010201ec3750036000400b807d009a00f40db404d8002006c00b807d10a2003425c884106ea008401ec697011d00be25490c0805719fc4a6894b19fe22fc4b38ec300d5008600987db001e05940178d5b23b2008430c802a802f005c34e92448037006c40e8cc08037207400d402f82f22f648ce4027813e0324062819080372144000873500361a6c35a90bf2406206c8634021905a0a7401e401b800201f439081b70e6e1cd437c800d00261f6c017880505c601b442988411036008414e801b009a009c30b803d027203bc2d1403d80261f6c00791d9088226944d389a911c633fc6ac895102f201641148d09007a342c166404d800e0be4413804c804f3004187401b80fa004c3ed80a905f6009c75c801b23b2110406089a5134e168c4718cff1ab211f40bc86d50451013623886ca807b004c0078a9f15322a4c31d8e52805f067c000402b95ce2bf458882371531008e30c863b23ba3ecc2f840218e6e1cd43908a89169a2d6420c8b0a8037003c13c80130fb6476400d86350b3e11f401088ad114e2f5c60e86d521c61102010c3d50c760f5a00dc0130fb64764007827923ba26944d389a9115635644a883d507ae08a430c8e530cfe0e9457b400180360d8416e80211982000439087370d62083400480f101422012000c01b06c20084660885110a60b7400080130fb6327c2f382f7046201240ea8023037201741f28309016a01b40c9825e804720b400987db077e003c34b8699036e47640048e2f105e03044d289a9135a25442c68301166a1864599402190a2006c429836100423f0401180b70166248c036869b01e61b14238806080470d847e0805105ba0e14184804b104e008c0048c43022605dc175402381ba07d407f806c8043006c428885305ba0d843908737004205cc106815b103638a2010c00d10a2000400d8361077e214c02887210e6e06dc01083e51246001c358830501661b2c238803f00d900864168e2f0d62004c3ed82dd001e0c1c0cd808903aa073403680090182201441582410c2e47744d289ad0b1a0aa44b8401b90a6008400d92310002214457d8aff15ee003c2d58641105a003414e8c87134a26b42c5847d06ee004c4068d47160639d47e0804f08b90086000882d001a0a7442880130fb6003c01081b71e5e38bc4d289a911c626b44a880230e6a1cdc6f7923311d242c402c8d090c322a646708b4680472144000882d00261f6c006829d1e5e269c6ac89a519fe26b447181b71c5e006c1bb8023246212e447491d90056074c1fd8125022242fc1878827044100ae00987db02ca01641148e490ec1008e1bb85a91045008600d8377000220b4428800d00261a5c390832101e63f046f784b9009e117423e80210c6a38bc5e2827f1946015a010ce09134a269c4d68d590b162cd45878b3b152e1e7410d401b800220b4428800d00261f6c007880921da00f4429829d0042190464389a5135226ac4d6895110f600bc74f83cd0b1638747cb8a51004611f400d86970e4230dc37980f303c20acc16b802b1a0a29bc32981951aa60ac2015c721066a287c80f81d31a96090c26f85e68037000401e8013001a2144876885300421904416829d190e26944d6858b07fe0f3447181b703420e342448a6f14ea006c39a837503a637b40b8880100550086416829d0fb62bfc1ef8ae90042238c23e89a51e5e35243cc8c36807b2b34429803c8087268c45c88bf12ce3b0c2f8807f1f5613cc04d403d801a2b9400083fd0026214459a8a7921da20b43ed800f15f600f40db8f2f1c5e2ccc4d4861912a20c0201ec00d15ca0ff434b8721007a)))) (q (q (ReplayFast.packedGroup 6 0x2c244088ac122b621145bb83d315e60fc441483e5076a1a643c18013001a004456d8021154a074c1b9804f0f222da4011d19f0f461dac6a482451cf100861da82c71e763af447e8245183a2f043cc8d48802300048ad800f1012204456083d3002621145bb8859161220a400684b907c61a643c187db06be00445b480c71af6090400d807d00da02cc06e869280371a640e6905105a2079401f4011801e2024408800115820d7c16e915b07a6004c4228b7710b22c24414800d09722c7457983f1000e1f6c3678d750e8a11f42448eff167e11c443c85d500fa47aa006c3d315e60fc400383e507c60ed434c87830bbe07f4239856b027a1c8c3c88535154a2da40e682ff060a14041638e350f4601b456d8d4901ba26ac08b887b031210ea000c8510002003c40688531602004458a8cad001a2bac5a7801b16b606dc5a2829110822d8c0e48cc3134a26a447189ad12a2008453f85e300460edc39f81bb008e0e6c2d583791ba23282011c00f101a0004656800d10a62d3c00d81b70522004c0088b1510822d8c0e4802114fe2d145758b011986268c45f85f30252049c4d28cff16b61f6c7e98a5513ce00ec46b823f07362a7436b87b300f1008640685c30069006e007880d0002006c0078001101a2d3c0088b15195a0c8453f85c300421a7c39488531602003400987db00460d8416e8c9f100a175c62490f3052200d2011ca7f0e522d3c5698f6d166e175c2518c610092015a010c001001e20344298b0100222c54656800d15d6004c3ed8b5d10822d8c19784451a9226ac43d8851169e00841908a7f01ea170c54e83751b56060487980e080430004007880d169e004c3ed8841065e32b40068aeb16ba214c5808b631a92268c4b3807f117e269467f89ab088a295451089e716b606dc5a281c905223eac0118ec318f617cc44284f509e601ac3a78127176e22443f281ed054100460078001101a004400dc84116c500464288001001e203400d8cad001a214c2228b01002600441cd85ad090a2bac52a8a2113ce2d3c8798565190e00844d289a3134e26a44d586210c4626b445c8d5912a221ec2408683031e3c8401b83b9086609743d58678806f0e441c78eab025a22cc45a886b048e21ba00dc00f101a0004656800d10a611140098011073617b446689a912a221445a78291136100464298001001e20340088851169d00460098001001e20344208b63160232b40068445096a2bac3ed86750aca16fc008801b168a15d401e86170c42188c01b8edb134e26a44d58d5912a221ec341819514fe0af401d81c50df22b4c54e872719720cf43ee821a806f0004009800f101a2c04656800d088a2bac52a8a2113ce1f6c31a86450c8e00dc3078f211062047c4d189a7117235641c889c10fd900f6007880d000232b40068aeb10822d8c58080130aca16fc00d8b450aea1f6c25a8011088a008431a80371062269c4d48d5912a2086c1408a9d038a29fa01bc7991d2a1a7c62b8d4d1dc21424036402187e63b6a00dccc30c7618641f940118cea06dc0e4829105cd00064208001001e20444298aad0042004c007881100022b0c01e89a71ab201040088037003629b42ed83fb1516354410d8d4f00a23ba4554833507ee40c44528bcb018207845fe8aba807b0104008800f1022000401b801b14da176c5618851156e00f4418901f06f6283c1fb8aac808300440078811000200dc00d8a6d0bb60fec56180130fb61e647518ea51d761a6439081c6806f003c40880011586004400987db1356214455b803d0e4200dc3cc8ea31d7633f40d84037801e20440008ac310a22adc4d5882f0c762ad401b8853077900f600987db001e20440db8ea5201a2ad200dc87b0082003c40880011586004400987db003618d44288ab70c762ad401b81b70aea00f434b872110422ea454584b91992369c306860f101e267c05180b88083000400788110b86008200dc87b001e20440008ac30022004c3ed801b156a00dc0db88530d2e2ab46c7885113522adc4a8803d032a2a2c34185651a9e345402682270e59006e00788110002006c30c802190a22ada00dc85310a200040078811155a2b0c00880130fb62adc0ca867f1296252445f8c1d0be620bc4198d8f023e1e647518ea507d208543ae83c713f900460008013001e2044559801114da16c400d8a8b10a22adc010885310822ab456182c7032a010443d803d20c627bc55a83f1076a18641448aaa808325544d5867f1b1e18641578ab4807b2b0c01b885315562ab416383f11df500865598e330c82007c561401b801e20440008ab3002229b42d880130fb6214c4288841155a2adc56181951eda19045548021036e3a9455a8381105d0046000800f1022006c5458851156e2104561803d001e204455981b7156a192400987db1d4a2aec1be86750b5600446a380c11a9e214c0e7403d801e20440008ac300362a2c1be87371566004c3ed869714123d5c42988510b522ab455b864100422aa460189a5023626b430b86190b162ad423e8037075e30dc30184b90faa48ec407860c80431a5c39b8409173a0b9423e89c71b1d006e007881100022acc009821300362aa44288051156e37bc6a785650e36210456186411a8e2aec34b8721064a214c1038aad03ae398c163845114521e646ae401b801e204400082e90026) (q (ReplayFast.packedGroup 6 0x20244088ac122b6004457988251246216416f83d3001a2dbc4228b77002600844b589a71eb20fa42028bf7026e28ac5a586c913ee073401c8b3e804300048ad8923028a003c40488111582004457988250f2a1e4c3b7885916120b7c1e98013108a2ddc0068b6f0f3a27d453183a10e9e0fa41228f59196e083c4d58b4b14561f4443d8fab0d920c240e98335154a0b1c21b827107850046009800f101200044228b77001a2dbc3ce8011134a00f2008c0110026003c404800110222b048ad884516ee00345b7879d0cea008401886c50d961be402781d303aa2a941178f591346269c4d588b912ce356443d807f10b22c2466a87731996004c163800f101200044fa8a63072210dc21d8353028e05a444340318002003c404884516ee00c4026800f101200044088ac122b6074c5528923028a1dbc009800f101200044228b77001a2dbc3ce867513ea298c7ac83a31346269c4b38d5900fe00d466a82c70e3600dc3f640358002003c404803a806300048ad876f00420044009800f10122044560884516ee00345b7879d0d921be402780311a962a947ac89a71ab2335401d4031801e2024000804f108a2da40908b4b0002456c491876f0026003c404884516ee00345b7879d136a0e8c01a89a28043003c404881100022b048ad903b00421e4c49186b9000e07ba010c00f101200044088ac122b621145bb885916120fc4009903b011a1a5c5b4869b0d3a20043ff8cff135a238c0088387001a2dbc4fa8a630fb6008c11c81cb08fa0104313822f169607541f18021061a0c1c2c0844b0d1e02cc8f98a87167e06cc325849106ba00c45524041801e202400088111582456c4228b7710b22c241f8800d16de004c34b8b690022008c11c879d1a92268c4b3807f135621ec45c903b10021ffc51789f514c6280c4158513076a0e441c7811f049a092c02086cd02422d2c0938123176e2214246889080830ed40e98305154a029c16390f501ba10dc1a98a8680471be438386cd03a62a92008c013001e202400088111582456c4228b77001a2dbc3ce8a2f13ea298c3ed8011045e013c011869720761adc501882b16d202347ac851308e60ed44d289a3163a33fc45c89670e0a35d40e58391071e01fc2418487034e0a6c1b24023801e2024000804f00820004007880900462d2c232803b0026003c4048001108a2ddc0068b6f0f3a28bc4fa8a631a920e8c4d187750ee622fc4b387530496011c2fb85f50c9e193430f40478002003c404800d16de004c8ad884516ee1e744b387530496093451789f514c61f6c0938123176e2214227889108fa14dc246847f16d22c74391860a80830004007880900462d2c020800d16de13c427a8011045e004c4228b770f3a28bc4fa8a63009e3d644d188b912ce01fc023824d176e332c1c8404f908a2ddc026c3f10075011e665838e808300040078809001a2dbc009915b108a2ddc3ce876f12461b0c01a89a3007b352401dc859161100d60a28001001e20240068b6f09e213cc27a801310222b044228b770f3a28bc4fa8a63117e259c03f874f110a09341258863176e224432785f30b0a024c06180cf150e2b6c05b91b680470004008822f0026003c40488111582456c4228b77001a2dbc3ce867513ea298c42c8551161235244d289a3134e238c4b38d5900fe008c3b78923104e1b0c3a6814509de00d455282c719aa094c38d80378a2a14e42b34035801e20240008f27167e456c42c8b09001a2044560884516ee004c3ed8d7d15b6019450e860d150e04f467c40238026003c404800110222b048ad884516ee00345b7879d10b22c246a489ab10f6268c45c89a511920fc42a88011045e19d45178a63140620ac78a86c708e614941da8aa5037e2c740e18f2707220e3c163871b11b62cfc125843b090a02fa008c465001e202440880011582456c3ca802101e600440058b4a8043003c404881100022b041f1915b03aa1e5402f8013108a2ddc0068b6f0f3a1ffc400869d0d3640ec42c8a03061a480c0598b090c2e1a3c34380a91a9216844d285af20ed004600788091022000456083e322b61e54008882a802b1ce41b98fc68023185c007880910220004560915b01e60f8c0ea879500be1194009884516ee00345b7879d10b22c24347868707e235244d289a31786238c45f89671f56004455280150e46133c87a82dd09b60c340cd909d015216bc2c34015801e20240008aa50c2e204456083e322b6075402f826d145e27d45318475002a112422a845109b6167c56d8b3f208e19245db85f280231be40638739231611d42bb84510b3d0036007880900022044560915b108a2ddc00987470f061a6442c8b09001a3ae4313868f0d0e08bc3178b4b04da07540798e890df200440118af300422a94063873916d22c7423a80e708aa11442cf8b3e8047475c12c854f0459008600982c7001e202400089f514c620341f88d491346269c45c8d5919aa1fbc28e877b12e622341dd81230721004634c87990f4627fc5b48723233d0036000800f1012216458488111582456c34c884516ee004c1da83d307ca2bcc1f8800d150e004455282c706a610dc47f88fd117230741c78d49048a1e645e04011801e2024000881115820f4c57983f1076a456c34c87830026074c0638f150f222da439c8022801b0004007880910b2) (ReplayFast.packedGroup 6 0x20fc4238f9f161207840118b1d0e460214377803308fa2a1c6f8858a80470b1c59f8b4b0e3615944d88199129a0304464832d066a0862001c00122b6003c40480130f3200c45b7879b16d21a5c00c8811158207340018adb1aee48d420e82090045000e007880900022044560915b03a62a94009879900622dbc3cd8b690032211c58482c7001a01cc03b86970f421e7c00f82bb1696004457981cd16ae28bc4fa8a6307d60cf400180bd00ce1be439186f7163a11f401a831303c600dc481894f194a3bec4d880d9167e02348524037801e0004404800d16ae16fc009856510222b048ad81d3154a2c24163879900622dbc00c801f05762d2c0088af3145e27d45318d5913b632e423584c10ee61d243a58467176e0e5419485f4806b0fac47288e31ab2240465c8ca50ee6068a001c00f101200044088ac122b6074c55280130f3200c45b7879b16d200644238b09067a1f6c0ea82db001a01cc03b81cd002209a400f82bb15e62d5c41f82b70c6a077c0f08ebb19be000c58e40318002006400f800f1012004457988111582456c0e98aa5039a07540df80130f061a6491c8767108e091414f8ec504c62c2403b82c7045a1b1437c803115b60cf475e83b51d72149c604878116d2492c87a40319aee037c011c07d1f3d0066008800122b6003c4048811158207340ea800d16ae004c5bb80190f321e8c3ce8b6916de1a5c3c1816f24721d9c5a582bb09de098c31d85f100ee22fc116894b0276342458e40198002003c404800d16ae2ddc00888111582456c00c8b6f0f061a640b7923916960aec277818680331d1c0098001001e20245bb801115e62044560915b03aa1f6c010842d07ba006400a880305ba2d2c56d8065178a0ff4306882b09de1dbc1d140218002003400987db10c10066000800f1012003400888111582456c0ea842d07ba00545a58bc510561ae400c8db121ed0066000800d001e20244088ac122b607541ee8011085a00545a58bc510561e4c78380e9150e248c0a2876f00262d5c5798a2f13ea298c66989a5134626a44d688b912ce254403f874d0e9e13bc12580190c4239dc43788f7078a0084200806f0722194c08f8b3f0aea184a010c001001a03a48ad86b9001e202429e858b1b622cfa00cc67f031a19f200ac0130002003c404800d16ae2bcc51789f514c6204430c863b008620ba008c00122b6003c4048811158207340ea800d16ae004c3ed83d305be00443c187931b822dbc6b487d1023e2d2c15d8309002a21845bb84430c761e741d085f3113a25b200ac001001e20248ad80110f062dbc35c881115820b7c0e98aa5037e004c4238b09058e00544108d7716d22b6c3cd870702150056000800f10122044560915b108e2c240ea81cd00221e0c01183d31b82248c099806d001a1e4c6b482bb1696047c5b786bf0ede074c5528b57002601f422d8b3f145218dc5b485f30f36157c6ac89408023003c404881100022b0416f83d322b6074c55281cd03aa06fc00680130fb63d245e28011002a2c2443082c70042055c03085310a4e1b1437c8019004600c40528f731c4620fa018c001001e20240df88111582456c0e981d5039a0f4c16f8013001a004400a8b090fb6218455282c700423d240ab80610a4e14c436286f900322dbc4108d7716d22b6c3cd810a80470b7c1e9883710723f140764019954a371c3b5876520861e643e087c716d226bc00c810b02f60ccc56d40218002004c3ed800f10122044560915b001a00544308b09002207547a48bc51696185c16f83d303a62a940e68b5713ea298c5fb8c8907ce057c1f4883908362b6c08e8019100a1d9419e853700fa13bc2938c09167e2df43c0863716d217c445f828e802b003c40480130002456c4088ac1001a00440ea8f49178a2d2c30b82df07a6074c55281cd16ae211c5bb863b002a2fdc1f383e9088620cc18489a51352058467f895100c234242988527163a1b143b287230df21e645b48d0b05462b6a00ac001001e20240068b5710222b047a48bc5169618ec30b8013023e055c2f98061117e149c4d1882f19a61e643b28b6e802307547a48bc516960b7c1e981d3154a07340df8b570d2e1a6481d86bb16d22dbc1f38023013a025c0088847063a2ddc56d863b1d7d00465b7879b0fb62c2443082c702162b6c32d841721560992006c00f101220440008ac122b600445798015001a075435c822f1e91003600987db001e202440880011582456c422800d002a1a5c3e7903b0d361a743ff801115e6216458482df07a62dbc5bb81ef061a248c90180b3012e3d241158a8717ee189c317868f0d0e00d45a585110b423d6459f85af134a19246a189ad15b60de45e78c3c802b0004007880910222b048ad801115e6216458482df07a6004c4228b77001a2dbc3ce89f514c600847a48627045e2d2c13681d501e61b2c1868307066a005455282c70062268c4d5896710f63eac01a843702960f0a01ac2df07a60c341f4840517ee025c26d4031801e202440880011582004457983d305be456c0108f49045e07541838627169618c442c800d16de21145bb80131eb227dc2028b3f06be3fb448c40218002003c40488111582456c0088af305be0f4c009884516ee00345b7879d0ede1e4c3ca80210d860c343e88bf7041e0fa41228f590c521d3a010c001001e))) (q (ReplayFast.packedGroup 6 0x2044560800307ca07bc81d800500422dbc00c8af300461f6c006815116962d5c40182e100da00940638d4b0e4a06b43b7846f021e00442f582050c6e2cfa012c00f101220440008ac100060f940f782e100da200c009915b207600140108b6f00322bcc0118a8715b600343ed8b69003e3c5436480090ede11bc2288837010e17ac2cf401f8002456c00788090df21ce400f8b1c80470dcc759401f801e2024006800100261f6c0a882bb16122d5c51789f514c60cfc140894d11c633fc6588dbf004e1b52004c001001e20248ad88111582000c1f281ef20760014010800916d2004c00c8adb16122bcc1f5805b028a00343ed815105762d2c5ab8f150d921dbc23280110c6a18e431b863d107e2cfc0128d8d00462a1c00f833f08fa036c268823d03c21b745ec8cde804708ec2b881b52031007e56d8b57145e27d45318a8701d23e840ca833f061a02a42c3886d125a158c52c4011801e2024006800100261f6c8ad88111582054415d8b4b16122d5c51789f514c624444a48d09163a04f454380e9032a004200cc7990f362da4004c725035a1bba002c00100261f6c006800500122182002c0050f32000400788091612004c55282c722b62044560800307ca07bc81d805d15b600345ab8a87070633047e1806d15e600641f588fd1df5002600080050f32003c4048adb16122a9419e8013058e456c4088ac100060f940f7903b001a1f6c0a882bb16962d5c51789f5016e15041868af310060b841f5806d003225244bc88fd1e760ee400f8b1d001211bc59f8791194205645b7401f96122a94163903b0fb612d438d89b11a1232e459f86350ede20fc3638d8d01321d1200cc001001e202456d8b09067a004c3ed915b001a05445a58b57176626cc87a8cdf03c223d437b8b1d08fa12a42df89f3167d0016000800f10122b6c5848aa5067a2044560800307ca07bc00680130fb6054415d8b4b16ae001458e871b0aca086c017897d13062cfc4718cff12a2342c684805316d218d454380b70a820c34579880305c232c48528d90800b000400788091612004c55282c722b62044560800307ca07bc81d805d15b600345ab85ed000a2cfc0048a8707063304111830f00da05847e1849b08de3ae44158af308c62dbc3b783eb09de3bec3a6896511f90046000800f101200345ab8a2f13ea298c33f8911129100261f2805d0bb202dc1868803182e411424d846f08c61e4428740058002003c404915b10222b0400183e503de40ec584800d00262d5c51789f514c616ac31b8d2d150e02dc2a0830d15e60b84036846f0f221b2c3648b6f0ede1be4488897919a9000e000800f101200345ab8a2f13ea298c4088ac122b6004c0df81d303aa2a940088af30032007c5a582bb0006008c59f8b7d0c6e0024367869700622b6c4238b091a5a0fac19e802f163a1c8c0fe8145005a2ecc4d988b719be0c542c585f103c6034c002402d867a0fac1638949118e23f465081550aba158c0408881174600b40f3821680630064423800f101220440008ac105ba456c0048697001a2d5c00c801f1696008c59f863716fa000c15d801115e6074c55281d500262c24163802f163a1c8c0fe83e5027e2a1c0ca867f1296255445f887b0be627bc1c48efa805f26c44bf821a801300040078809001a2d5c00c801f1696008c59f863716fa000c4088ac122b6074c552801316d200bc3838e4905ba2c74004803112461ae435f86c3027e35dc02485e90a89002600788090002008c59f8b69001a2d5c00c801f169618dc00188111582456c0e98aa500261c1c5be8d6f091e124401782dd0576004457981cd145e27d453183dd05fe2c2400480c1092e24c449a89ad117e2f5c4a685f31de61b5c0aa812910ce07a2018c001001e2024006802316fa000c59f88111582456c0e98aa500262da43838b570032007c5a586371c922c746b7848f092211f401782dd057607340df89f514c620ac4238b09058e00c4319813f150e06541a9867f129a23244d682190b1a192c6cd403185ba14c4296905d06be0c240048103020a1392011c0010032007c008915b001e20244088ac1039a074c00987db00fa008c01782dd1aee217481d86b91c9e03ac17f83031056029c0ab81430cd2228a017c00f101200044088ac122b6074c552801316d21c1c001801900222bcc56d8d0b12c6354487a88471611008e000915b001e20244088ac1039a01f40018019003e004457981d3154a06fc0068b57002620846bd82e305ea0be417e8adb00da429465386f90d821afc39181f910562c7402588470a4e2c2431983eb067a086c0ae897d1192238c46d83151a762a1a001c00122b6003c404881115820734009879900622dbc3cd8b690d2e000c01190bd00662cfc03e802e8067003c0008809001a2d5c3cc915b0032004c0188b6f0f362da400188111582074c011811d11ea2c742df81cd217a11f400f82bb169618dc2c589ad129a26c2011c00300320004007880900261e640188b6f0f362da48ad8697001a007c15d8b4b10222b040e98aa5039a2d5c6bb807d167e18dc011840f083e2c2482582c7163a1c6c4d8894b129e22fc6ac85f10e9232e2011c001001e20240068b570032007c5a5915b10222b040e680130f3200c45b7879b16d21a5c6bb807d167e18dc5be82dd00060aec0e98aa5037e) (q (ReplayFast.packedGroup 6 0x44aa003c0070002003c4048811158200141ee842d000600348ad801300121e4c00587910d962dbc40086970d3a40ec1868b69035e025c423879b1696067400a8b76801700048ad80090f260174003800f10122044560800507ba000c006855100220502004c001001e20244088ac1000a0f74001800d22b6005c40080091d720b4401086328013003c404800110222b0400b82df15e60b8c4018adb000a456c00987db16de002c3b789230036211c0048b770f3a0ff400c83a3169613bc032813119ad006e412800a8033001421680130f3a005200bc001001e20244088ac1000a0f74001800d22b63b34183836f2382006475a801680331e0c34c879105a2050200bc005001e202440880011582000c76683dd060e0dbc8e0915b16de002c3b7892302c60022005c005108e001c002842d001e202440880011582456c0098b770f3a00545a5912f0016048434b833a800f0004007880910222b0400283dd000600345ab915b00261f6c0e08007002e1b1c36687ff10021a5c81d847302823b341838097012a403c221806517ee22c42d3807a802f003c40480130002456c4088ac1001a2d5c0018005000e07041ee876f0f26248c3ca900f03de40ec364846f00da0b847e08ecd02c63c1c8e08eb50013004c000800f10122dbc002884716ee1e7456d842d0fb62bcc00a83fd16960e8c0328ef6800f07045b783dd163a005c2b280090ede1e4c49181ef207601b43648451201e001c00c8aa4800f0f740118045000d006656d82130e3600645b4879b1a463c2a00cc4570ddd002636386cd0d363174415400787ba0db46be8307024a200403886c6800b000c000800f101200345ab88111582456c00987db161205445a582bb000a00641da83d307c60f94003892300362a1c00e8aa506ba0024366805508e60112004c001001e20248ad88111582001416e8013001a000c3ed8151057600641f2892307a60f8c003801b16ae2c245a583b5150e0074552835d044621745b7918d040201a47ef8af30df21ce40048b1d0bd618d42d0854280370b741af91b7016640ec36586c708e611c40369051003606f419582ad04cd007616385c3032a27bc4828951050219fc58e86350c6e11cc59f86cb0d9a1ffc269903a8033003c404881100022b0400282dd001a004c3ed915b02a20aec584800316ae28bc4fa8d7d061a0c1c55280a9066a0d7c1638a8701d247040ca801f15e60094831843f02ea0fbc1dc83bb1c4e21b43428465129e006400e8d590ede2da43f886f91871009600788090002004c3ed915b10222b04006800500060b74186830706be470400f8af301d22a1c054815105762c245ab8901120a2f0c4a885870502119458e801d1cf62da200fcc8910c10076000915b0006003c40488111582006449181ef20761b2437c81450ede1e445b78b09001a2d5c00282dd060e0d7c543819501d2004c6be8aa5058e0cd43ed815105762d2c51789f50f3600a40048c7112fa260c31e83b919fe2544862921c80330004007880922b6000c3c88b6f10222b0400282dd061a0c1c1af91c11afa003400987db02a22d2c5ab86cb0d9a1ffc34b869d0d361be45b487452406067457980090c6a18dc6f08b3e8013004c3cd8001001e2024584800d16ae2a1c0ca80e90fb6054415d8b4b145e27d4531802a800b004c3ed800122b6003c4048811158200340a8800315b60014491800900220c3418381410f221b2c3668b6f0d2e1a7481d8b69012e02cc3cd819d150e0e0c00f8af28023248c40086cb040620aa004c00122b600144918003001e20244088ac1000e002440082e105c605243654009801e20240008adb0022003c404800100122cfc56d8b0910222b041e98af307d6001c28983b50026456c00680030fb6054415d800512462d5c36586c7100a119423986f900fa2c7400c8a87003a2a94163833d1d7a3cec1228901037a238c48d401d801e0004404800d16ae16fc00985650fb62044560815105762c240018213204a02a42c38925125600744758d59058a0e3c13987f08033065419f81d88023000400788091612204456083d315e60fac1da800d00261f6c8ad81510576000c5ab86970d3240ec5b48b6f0f3638d45528011150e065419f801f087237b44828b1d12a20a02008c0b320490026000800f10122b6c584881115820f4c57983eb000e0f8c1da915b000a248c00987db001a054400185891116002434b903b16d202cc71a902515490026000915b001e20244088ac100261f6c006815100060aec2c4803f16ae2d2c31b8af3145e27d453186cb08e6149458e8f051a122dbc72a894a800b0004007880922b62044560800307ca07bc81d802116de004c0068b5716121f6c0a88b4b05762b6c0028023150e03a40088b3f067e06540a28a2f13ea298c00482df0a8210ac43081630152054c03e80191e922fdc10791410ede0fa412285370e9e25a44b6896f178622ac4a8887b0b0e03ec342843d0a32032a010c3e500b61e0c75c879102c60b840c240118c6e34b2004c00f1012004c000915b10222b0400183e503de40ec002802116de00645798b0915b6008c543833f001a03a402d87db02a20aec5ab8011100a0c340548411167e01f40128b69003e1b2400484651c42161c1338925037a2ecc48d40258e4a06b48504011801e2024009800122b6) (ReplayFast.packedGroup 0 0xf102220240008ac1000600141ee800705ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1095578 : (runProg 6 (evenMask 217) (s1095578,get4 s1095578 0) p1095578).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h58 h106 h123 h125 h126 h128
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u126 Z3158 126)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1095578 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z2943 121),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z933,Z3942,Z933,Z933⟩,Z1550,Z2309⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3352,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1089 70),Z4026,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1748,(R Z2459 u64 64)⟩,⟨⟨Z553,Z3616,Z553,Z553⟩,⟨Z1307,Z4095,Z1307,Z1307⟩,Z1884,Z2651⟩,⟨⟨(R u71 Z729 71),Z3830,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1423,(R u58 Z2131 58),(R u126 Z2781 126)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3098,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z980,Z3965,Z980,Z980⟩,Z1581,Z2340⟩,⟨⟨(R u65 Z409 65),Z3413,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1132,Z4043,Z1132,Z1132⟩,Z1778,(R u121 Z2528 121)⟩,⟨⟨Z583,Z3670,Z583,Z583⟩,⟨Z1354,(R Z4113 u106 106),Z1354,Z1354⟩,(R u6 Z1925 6),Z2675⟩,⟨⟨Z790,Z3881,Z790,Z790⟩,Z1462,(R Z2219 u123 123),Z2810⟩⟩,⟨⟨⟨Z162,(R u128 (R u126 Z3291 126) 128),Z162,Z162⟩,⟨Z1002,Z3987,Z1002,Z1002⟩,(R u128 Z1617 128),Z2388⟩,⟨⟨Z474,Z3491,Z474,Z474⟩,⟨Z1174,Z4060,Z1174,Z1174⟩,Z1820,Z2583⟩,⟨⟨(R Z628 u69 69),Z3738,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1382,Z4131,Z1382,Z1382⟩,(R u7 Z1978 7),Z2695⟩,⟨⟨Z870,Z3906,Z870,Z870⟩,Z1493,Z2235,Z2843⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u128 Z3315 128),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1048,Z4008,Z1048,Z1048⟩,(R u65 Z1685 65),Z2421⟩,⟨⟨Z506,Z3574,Z506,Z506⟩,⟨(R u121 Z1251 121),Z4078,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1841,Z2624⟩,⟨⟨(R u70 Z677 70),Z3791,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1405,Z4150,Z1405,Z1405⟩,Z2023,Z2742⟩,⟨⟨Z898,Z3922,Z898,Z898⟩,(R u126 Z1523 126),Z2268,Z2869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u58 (R u57 Z2949 57) 58),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z942,Z3948,Z942,Z942⟩,Z1563,Z2317⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3375,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1097 70),Z4031,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1754,(R u128 Z2467 128)⟩,⟨⟨Z562,Z3620,Z562,Z562⟩,⟨(R Z1318 u122 122),Z4099,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1895,Z2655⟩,⟨⟨Z739,Z3854,Z739,Z739⟩,Z1431,Z2170,(R u126 Z2787 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u128 (R u126 Z3200 126) 128),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z986,Z3970,Z986,Z986⟩,Z1585,Z2359⟩,⟨⟨Z421,Z3433,Z421,Z421⟩,⟨(R u71 Z1146 71),Z4048,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1786,Z2537⟩,⟨⟨Z599,Z3710,Z599,Z599⟩,⟨Z1365,(R Z4117 u106 106),Z1365,Z1365⟩,(R u70 Z1941 70),Z2681⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3885,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1471,Z2223,Z2814⟩⟩,⟨⟨⟨Z188,(R u128 Z3295 128),Z188,Z188⟩,⟨Z1013,(R Z3993 u106 106),Z1013,Z1013⟩,Z1640,Z2394⟩,⟨⟨Z480,Z3510,Z480,Z480⟩,⟨Z1184,Z4065,Z1184,Z1184⟩,Z1825,(R Z2591 u122 122)⟩,⟨⟨(R u6 Z641 6),Z3758,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1386,Z4136,Z1386,Z1386⟩,(R u71 Z1994 71),Z2703⟩,⟨⟨Z876,Z3910,Z876,Z876⟩,Z1509,Z2239,Z2847⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3320,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1055 u69 69),Z4014,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1696,Z2427⟩,⟨⟨Z513,Z3579,Z513,Z513⟩,⟨(R u121 Z1258 121),Z4082,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1849,Z2632⟩,⟨⟨(R u7 Z688 7),Z3805,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1410,Z4155,Z1410,Z1410⟩,Z2043,(R Z2750 u125 125)⟩,⟨⟨Z905,Z3926,Z905,Z905⟩,Z1534,(R Z2272 u106 106),(R Z2880 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u58 (R u57 Z2956 57) 58),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z950,Z3954,Z950,Z950⟩,Z1570,(R Z2326 u125 125)⟩,⟨⟨(R u1 Z379 1),Z3382,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1103 70),Z4035,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1763,(R u128 Z2475 128)⟩,⟨⟨Z568,Z3651,Z568,Z568⟩,⟨Z1322,Z4104,Z1322,Z1322⟩,(R Z1903 u69 69),Z2659⟩,⟨⟨Z752,Z3861,Z752,Z752⟩,(R (R Z1451 u25 25) u61 61),(R Z2195 u59 59),(R u126 Z2793 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z993,Z3974,Z993,Z993⟩,Z1595,(R u126 Z2371 126)⟩,⟨⟨Z442,Z3439,Z442,Z442⟩,⟨(R u71 Z1153 71),(R Z4052 u106 106),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1796,Z2568⟩,⟨⟨Z610,Z3718,Z610,Z610⟩,⟨(R Z1373 u123 123),(R Z4122 u106 106),(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1949 70),Z2685⟩,⟨⟨(R u65 Z828 65),Z3897,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1479 u125 125),Z2227,Z2819⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u128 (R u126 Z3302 126) 128),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1032,Z3999,Z1032,Z1032⟩,(R u65 Z1670 65),Z2399⟩,⟨⟨Z487,Z3524,Z487,Z487⟩,⟨Z1200,Z4069,Z1200,Z1200⟩,Z1829,Z2604⟩,⟨⟨(R u70 Z661 70),Z3762,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1390,Z4141,Z1390,Z1390⟩,(R u71 Z2002 71),(R Z2724 u61 61)⟩,⟨⟨Z884,Z3914,Z884,Z884⟩,Z1513,Z2243,Z2854⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3328,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1065 6),Z4018,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1725,Z2432⟩,⟨⟨Z522,Z3594,Z522,Z522⟩,⟨Z1269,Z4086,Z1269,Z1269⟩,Z1860,(R Z2642 u123 123)⟩,⟨⟨Z709,Z3810,Z709,Z709⟩,⟨Z1414,Z4161,Z1414,Z1414⟩,Z2062,Z2754⟩,⟨⟨Z916,Z3931,Z916,Z916⟩,Z1538,(R (R Z2297 u41 41) u61 61),(R Z2885 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3077 u59 59) u64 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z973,Z3959,Z973,Z973⟩,Z1575,Z2330⟩,⟨⟨(R u65 Z402 65),Z3388,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1120 7),Z4039,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1773,(R u121 Z2519 121)⟩,⟨⟨Z577,Z3656,Z577,Z577⟩,⟨(R Z1347 u59 59),Z4108,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u6 Z1918 6),Z2665⟩,⟨⟨Z761,Z3866,Z761,Z761⟩,Z1456,Z2203,Z2806⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u128 Z3246 128),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z998,Z3982,Z998,Z998⟩,(R Z1610 u64 64),Z2384⟩,⟨⟨(R Z469 u106 106),Z3467,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨Z1163,Z4056,Z1163,Z1163⟩,Z1801,Z2574⟩,⟨⟨Z619,Z3724,Z619,Z619⟩,⟨Z1378,Z4126,Z1378,Z1378⟩,(R u7 Z1962 7),Z2689⟩,⟨⟨(R u65 Z835 65),Z3902,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1483,Z2231,Z2837⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u128 (R u126 Z3306 126) 128),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1039,Z4003,Z1039,Z1039⟩,(R u65 Z1679 65),Z2412⟩,⟨⟨Z496,Z3546,Z496,Z496⟩,⟨Z1214,Z4073,Z1214,Z1214⟩,Z1836,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R u70 Z670 70),Z3784,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1395,Z4146,Z1395,Z1395⟩,Z2011,Z2733⟩,⟨⟨Z894,(R Z3918 u106 106),Z894,Z894⟩,Z1518,Z2258,Z2858⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3337,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1074 6),Z4022,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1744 u106 106),Z2450⟩,⟨⟨Z533,Z3603,Z533,Z533⟩,⟨Z1300,(R Z4091 u106 106),Z1300,Z1300⟩,Z1879,Z2647⟩,⟨⟨(R u71 Z721 71),Z3826,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1418,(R u121 Z2106 121),Z2766⟩,⟨⟨Z926,Z3937,Z926,Z926⟩,Z1543,Z2303,(R u128 Z2902 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u121 Z2944 121),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z935,Z3944,Z935,Z935⟩,Z1553,Z2311⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3353,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1091 70),Z4027,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1749,(R Z2460 u64 64)⟩,⟨⟨Z555,Z3617,Z555,Z555⟩,⟨Z1309,Z4096,Z1309,Z1309⟩,Z1886,Z2652⟩,⟨⟨(R u71 Z730 71),Z3831,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1426,Z2135,(R u126 Z2784 126)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3102 u122 122) u123 123),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z981,Z3966,Z981,Z981⟩,Z1582,Z2342⟩,⟨⟨(R u65 Z411 65),Z3424,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1139 71),Z4044,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1780,(R u121 Z2529 121)⟩,⟨⟨Z590,Z3696,Z590,Z590⟩,⟨Z1356,(R Z4114 u106 106),Z1356,Z1356⟩,(R u70 Z1935 70),Z2676⟩,⟨⟨Z791,Z3882,Z791,Z791⟩,Z1465,(R Z2220 u123 123),Z2811⟩⟩,⟨⟨⟨Z163,(R u128 (R u126 Z3292 126) 128),Z163,Z163⟩,⟨Z1003,Z3988,Z1003,Z1003⟩,(R u128 Z1620 128),Z2389⟩,⟨⟨Z475,Z3498,Z475,Z475⟩,⟨Z1176,Z4062,Z1176,Z1176⟩,Z1821,Z2586⟩,⟨⟨(R Z630 u69 69),Z3739,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1383,Z4132,Z1383,Z1383⟩,(R u71 Z1988 71),Z2696⟩,⟨⟨Z872,Z3907,Z872,Z872⟩,(R Z1506 u62 62),Z2236,Z2844⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3317,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1051 u69 69),Z4009,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1687,Z2422⟩,⟨⟨Z507,Z3575,Z507,Z507⟩,⟨(R u121 Z1252 121),(R Z4079 u106 106),(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1846,Z2626⟩,⟨⟨(R u70 Z679 70),Z3792,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1407,Z4152,Z1407,Z1407⟩,Z2025,Z2745⟩,⟨⟨Z900,Z3923,Z900,Z900⟩,(R u126 Z1525 126),Z2269,Z2871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u58 (R u57 Z2950 57) 58),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z945,Z3950,Z945,Z945⟩,Z1564,Z2320⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3376,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1099 70),Z4032,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1757,(R u128 Z2469 128)⟩,⟨⟨Z563,Z3623,Z563,Z563⟩,⟨(R Z1319 u122 122),Z4101,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R Z1900 u69 69),Z2656⟩,⟨⟨Z745,Z3858,Z745,Z745⟩,Z1436,(R (R Z2191 u41 41) u59 59),(R u126 Z2788 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u126 (R (R Z3209 u122 122) u125 125) 126),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z987,Z3971,Z987,Z987⟩,Z1586,(R u126 Z2363 126)⟩,⟨⟨Z425,Z3434,Z425,Z425⟩,⟨(R u71 Z1148 71),Z4049,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1789,Z2541⟩,⟨⟨(R Z601 u5 5),Z3712,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1370 u123 123),(R Z4118 u106 106),(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u70 Z1944 70),Z2682⟩,⟨⟨(R u65 Z821 65),Z3886,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1476 u125 125),Z2224,Z2815⟩⟩,⟨⟨⟨Z189,(R u128 Z3296 128),Z189,Z189⟩,⟨Z1019,(R Z3994 u106 106),Z1019,Z1019⟩,(R u1 Z1644 1),Z2395⟩,⟨⟨Z481,Z3512,Z481,Z481⟩,⟨Z1190,(R Z4066 u106 106),Z1190,Z1190⟩,Z1826,(R Z2592 u122 122)⟩,⟨⟨(R u6 Z647 6),Z3759,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1387,Z4137,Z1387,Z1387⟩,(R u71 Z1997 71),Z2704⟩,⟨⟨Z878,Z3911,Z878,Z878⟩,Z1510,Z2240,Z2849⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3321,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1056 u69 69),Z4015,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1704,Z2429⟩,⟨⟨Z516,Z3589,Z516,Z516⟩,⟨(R u121 Z1260 121),Z4083,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1850,Z2636⟩,⟨⟨(R u7 Z694 7),Z3806,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1411,Z4157,Z1411,Z1411⟩,Z2048,(R Z2751 u125 125)⟩,⟨⟨Z907,Z3927,Z907,Z907⟩,Z1535,(R Z2275 u106 106),(R Z2881 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R u58 Z2972 58) u62 62),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z951,Z3956,Z951,Z951⟩,Z1571,(R Z2327 u125 125)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3384,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z1105,Z4036,Z1105,Z1105⟩,Z1768,(R u128 Z2480 128)⟩,⟨⟨Z574,Z3652,Z574,Z574⟩,⟨(R (R Z1344 u25 25) u59 59),Z4105,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,Z1905,Z2660⟩,⟨⟨Z755,Z3862,Z755,Z755⟩,(R (R Z1453 u25 25) u61 61),(R (R Z2196 u41 41) u59 59),(R u126 Z2796 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z994,Z3977,Z994,Z994⟩,Z1599,(R Z2377 u106 106)⟩,⟨⟨Z450,Z3445,Z450,Z450⟩,⟨(R u71 Z1155 71),Z4053,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1798,Z2570⟩,⟨⟨Z612,Z3719,Z612,Z612⟩,⟨(R Z1374 u123 123),Z4123,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u70 Z1950 70),Z2686⟩,⟨⟨(R u65 Z830 65),Z3899,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1480 u125 125),Z2228,Z2823⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u128 (R u126 Z3303 126) 128),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1034,Z4000,Z1034,Z1034⟩,(R u65 Z1673 65),Z2401⟩,⟨⟨Z490,Z3525,Z490,Z490⟩,⟨Z1202,Z4070,Z1202,Z1202⟩,Z1833,Z2613⟩,⟨⟨(R u70 Z664 70),Z3763,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1392,Z4142,Z1392,Z1392⟩,(R u71 Z2003 71),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨Z886,Z3915,Z886,Z886⟩,(R u126 Z1514 126),Z2255,Z2855⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3331,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1067 6),Z4019,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1731,Z2433⟩,⟨⟨Z526,Z3595,Z526,Z526⟩,⟨(R Z1290 u25 25),Z4087,(R Z1290 u25 25),(R Z1290 u25 25)⟩,Z1866,(R Z2644 u123 123)⟩,⟨⟨(R u71 Z714 71),Z3816,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1415,Z4162,Z1415,Z1415⟩,Z2063,Z2756⟩,⟨⟨Z919,Z3932,Z919,Z919⟩,Z1539,(R (R Z2299 u41 41) u61 61),(R u128 Z2890 128)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u128 Z3095 128),Z35,Z35⟩,⟨Z975,Z3960,Z975,Z975⟩,Z1576,Z2331⟩,⟨⟨(R u65 Z403 65),Z3390,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1122 7),Z4040,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1774,(R u121 Z2522 121)⟩,⟨⟨Z578,Z3658,Z578,Z578⟩,⟨(R (R Z1348 u25 25) u59 59),Z4109,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R u6 Z1920 6),Z2666⟩,⟨⟨Z777,Z3868,Z777,Z777⟩,Z1457,Z2205,Z2807⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u128 Z3247 128),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z999,Z3983,Z999,Z999⟩,(R Z1611 u64 64),Z2385⟩,⟨⟨(R Z471 u106 106),Z3470,(R Z471 u106 106),(R Z471 u106 106)⟩,⟨Z1168,Z4057,Z1168,Z1168⟩,Z1803,Z2577⟩,⟨⟨Z622,Z3733,Z622,Z622⟩,⟨Z1379,Z4127,Z1379,Z1379⟩,(R u7 Z1965 7),Z2690⟩,⟨⟨(R u65 Z837 65),Z3903,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1484,Z2232,Z2838⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u128 Z3307 128),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1041,Z4004,Z1041,Z1041⟩,(R u65 Z1681 65),Z2414⟩,⟨⟨Z500,Z3563,Z500,Z500⟩,⟨Z1215,Z4074,Z1215,Z1215⟩,Z1837,(R Z2619 u59 59)⟩,⟨⟨(R u70 Z673 70),Z3786,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1402,Z4147,Z1402,Z1402⟩,Z2016,Z2736⟩,⟨⟨Z895,Z3919,Z895,Z895⟩,Z1519,Z2259,Z2859⟩⟩,⟨⟨⟨Z315,Z3339,Z315,Z315⟩,⟨(R u6 Z1076 6),Z4023,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1745 u106 106),Z2453⟩,⟨⟨Z550,Z3613,Z550,Z550⟩,⟨Z1301,Z4092,Z1301,Z1301⟩,Z1880,Z2648⟩,⟨⟨(R u71 Z723 71),Z3827,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1420,(R u121 Z2107 121),(R Z2778 u62 62)⟩,⟨⟨Z928,Z3938,Z928,Z928⟩,Z1544,Z2304,(R u128 Z2903 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z937,Z3946,Z937,Z937⟩,Z1561,Z2313⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3372,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1093 70),Z4028,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1751,(R Z2461 u64 64)⟩,⟨⟨Z557,Z3618,Z557,Z557⟩,⟨Z1312,Z4097,Z1312,Z1312⟩,Z1889,Z2653⟩,⟨⟨(R u71 Z732 71),Z3832,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1427,(R u58 Z2136 58),Z2785⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u128 (R u126 Z3198 126) 128),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z984,Z3967,Z984,Z984⟩,Z1583,(R Z2354 u62 62)⟩,⟨⟨(R u65 Z412 65),Z3425,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1142 71),Z4045,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1783,(R u121 Z2531 121)⟩,⟨⟨Z592,Z3707,Z592,Z592⟩,⟨Z1360,(R Z4115 u106 106),Z1360,Z1360⟩,(R u70 Z1938 70),Z2677⟩,⟨⟨Z792,Z3883,Z792,Z792⟩,Z1466,(R Z2221 u123 123),Z2812⟩⟩,⟨⟨⟨Z164,(R u128 (R u126 Z3293 126) 128),Z164,Z164⟩,⟨Z1004,Z3990,Z1004,Z1004⟩,(R u128 Z1622 128),Z2390⟩,⟨⟨Z477,Z3501,Z477,Z477⟩,⟨Z1178,Z4063,Z1178,Z1178⟩,Z1823,(R Z2588 u122 122)⟩,⟨⟨Z633,Z3749,Z633,Z633⟩,⟨Z1384,Z4133,Z1384,Z1384⟩,(R u71 Z1991 71),Z2698⟩,⟨⟨Z873,Z3908,Z873,Z873⟩,(R Z1507 u62 62),Z2237,Z2845⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3318,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1053 u69 69),Z4010,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1693,Z2424⟩,⟨⟨Z510,Z3577,Z510,Z510⟩,⟨(R u121 Z1255 121),Z4080,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1847,Z2627⟩,⟨⟨Z682,Z3801,Z682,Z682⟩,⟨Z1408,Z4153,Z1408,Z1408⟩,Z2028,(R Z2747 u125 125)⟩,⟨⟨Z902,Z3924,Z902,Z902⟩,(R u126 Z1526 126),(R Z2270 u106 106),Z2872⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u58 (R u57 Z2954 57) 58),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z947,Z3951,Z947,Z947⟩,Z1566,(R Z2323 u125 125)⟩,⟨⟨Z368,Z3378,Z368,Z368⟩,⟨(R u70 Z1100 70),Z4033,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1758,(R u128 Z2471 128)⟩,⟨⟨Z564,Z3644,Z564,Z564⟩,⟨(R Z1320 u122 122),(R Z4102 u106 106),(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R Z1901 u69 69),Z2657⟩,⟨⟨Z746,Z3859,Z746,Z746⟩,(R Z1449 u25 25),(R (R Z2193 u41 41) u59 59),(R u126 Z2790 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3211,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z991,Z3972,Z991,Z991⟩,Z1587,(R u126 Z2365 126)⟩,⟨⟨Z434,Z3436,Z434,Z434⟩,⟨(R u71 Z1150 71),Z4050,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1794,Z2560⟩,⟨⟨(R Z602 u5 5),Z3715,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1371 u123 123),(R Z4119 u106 106),(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u70 Z1946 70),Z2683⟩,⟨⟨(R u65 Z824 65),Z3895,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1477 u125 125),Z2225,Z2817⟩⟩,⟨⟨⟨Z190,(R u128 Z3297 128),Z190,Z190⟩,⟨Z1022,Z3996,Z1022,Z1022⟩,(R u1 Z1653 1),Z2396⟩,⟨⟨Z484,Z3514,Z484,Z484⟩,⟨Z1191,Z4067,Z1191,Z1191⟩,Z1827,(R Z2593 u122 122)⟩,⟨⟨(R u6 Z648 6),Z3760,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1388,Z4139,Z1388,Z1388⟩,(R u71 Z1999 71),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z880,Z3912,Z880,Z880⟩,(R u126 Z1511 126),Z2241,Z2850⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3322,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1057,Z4016,Z1057,Z1057⟩,Z1707,Z2430⟩,⟨⟨Z519,Z3591,Z519,Z519⟩,⟨(R u121 Z1261 121),Z4084,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1851,Z2639⟩,⟨⟨(R u7 Z697 7),Z3808,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1412,Z4158,Z1412,Z1412⟩,Z2054,(R Z2752 u125 125)⟩,⟨⟨Z911,Z3928,Z911,Z911⟩,Z1536,Z2276,(R Z2883 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3052,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z957,(R Z3957 u106 106),Z957,Z957⟩,Z1572,(R Z2328 u125 125)⟩,⟨⟨(R u65 Z396 65),Z3385,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1110,(R Z4037 u106 106),Z1110,Z1110⟩,Z1769,Z2483⟩,⟨⟨Z575,Z3653,Z575,Z575⟩,⟨(R (R Z1345 u25 25) u59 59),Z4106,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u6 Z1909 6),Z2663⟩,⟨⟨Z758,Z3863,Z758,Z758⟩,(R (R Z1454 u25 25) u61 61),Z2200,(R u126 Z2797 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3236 u59 59) u64 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z995,Z3978,Z995,Z995⟩,Z1604,Z2382⟩,⟨⟨Z453,Z3446,Z453,Z453⟩,⟨(R u71 Z1156 71),Z4054,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1799,Z2571⟩,⟨⟨Z613,Z3721,Z613,Z613⟩,⟨Z1375,Z4124,Z1375,Z1375⟩,Z1952,Z2687⟩,⟨⟨(R u65 Z832 65),Z3900,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1481,Z2229,Z2833⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u128 (R u126 Z3304 126) 128),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1035,Z4001,Z1035,Z1035⟩,(R u65 Z1675 65),Z2409⟩,⟨⟨Z493,Z3543,Z493,Z493⟩,⟨Z1210,Z4071,Z1210,Z1210⟩,Z1834,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u70 Z667 70),Z3764,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1393,Z4143,Z1393,Z1393⟩,(R u71 Z2004 71),Z2729⟩,⟨⟨Z889,Z3916,Z889,Z889⟩,(R u126 Z1516 126),Z2256,Z2856⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3333,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1069 6),Z4020,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1741 u106 106),Z2435⟩,⟨⟨Z527,Z3596,Z527,Z527⟩,⟨Z1297,Z4089,Z1297,Z1297⟩,Z1869,(R Z2645 u123 123)⟩,⟨⟨(R u71 Z717 71),Z3817,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1416,Z4164,Z1416,Z1416⟩,(R u121 Z2102 121),Z2757⟩,⟨⟨Z924,Z3933,Z924,Z924⟩,Z1540,(R (R Z2301 u41 41) u61 61),(R u128 Z2893 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u128 Z3096 128),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z976,Z3962,Z976,Z976⟩,Z1578,Z2333⟩,⟨⟨(R u65 Z405 65),Z3403,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1129 7),Z4041,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1775,(R u121 Z2523 121)⟩,⟨⟨Z579,Z3663,Z579,Z579⟩,⟨Z1351,Z4110,Z1351,Z1351⟩,(R u6 Z1921 6),Z2667⟩,⟨⟨Z784,Z3875,Z784,Z784⟩,Z1459,Z2214,Z2808⟩⟩,⟨⟨⟨Z141,Z3257,Z141,Z141⟩,⟨Z1000,Z3984,Z1000,Z1000⟩,(R Z1612 u64 64),Z2386⟩,⟨⟨(R Z472 u106 106),Z3472,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨Z1170,Z4058,Z1170,Z1170⟩,Z1804,Z2579⟩,⟨⟨Z625,Z3735,Z625,Z625⟩,⟨Z1380,Z4128,Z1380,Z1380⟩,(R u7 Z1971 7),Z2692⟩,⟨⟨Z840,Z3904,Z840,Z840⟩,Z1487,Z2233,Z2839⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u128 Z3308 128),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1043,Z4006,Z1043,Z1043⟩,(R u65 Z1682 65),Z2419⟩,⟨⟨Z503,Z3564,Z503,Z503⟩,⟨(R u121 Z1246 121),Z4076,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1839,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u70 Z674 70),Z3787,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1403,Z4148,Z1403,Z1403⟩,Z2019,Z2738⟩,⟨⟨Z896,Z3920,Z896,Z896⟩,(R u126 Z1520 126),Z2266,Z2863⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3341,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1077 6),Z4024,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1746,(R Z2456 u64 64)⟩,⟨⟨Z551,Z3614,Z551,Z551⟩,⟨Z1303,Z4093,Z1303,Z1303⟩,Z1881,Z2649⟩,⟨⟨(R u71 Z726 71),Z3828,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1421,(R u121 Z2109 121),(R Z2779 u62 62)⟩,⟨⟨Z929,Z3940,Z929,Z929⟩,Z1547,Z2306,Z2908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u58 (R u57 Z2948 57) 58),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z939,Z3947,Z939,Z939⟩,Z1562,Z2315⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3373,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1095 70),Z4029,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1752,(R u128 Z2464 128)⟩,⟨⟨Z561,Z3619,Z561,Z561⟩,⟨(R Z1317 u122 122),Z4098,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1892,Z2654⟩,⟨⟨Z735,Z3849,Z735,Z735⟩,Z1428,(R Z2139 u41 41),Z2786⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u128 (R u126 Z3199 126) 128),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z985,Z3968,Z985,Z985⟩,Z1584,(R u126 Z2358 126)⟩,⟨⟨Z417,Z3432,Z417,Z417⟩,⟨(R u71 Z1144 71),Z4047,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1784,(R u121 Z2532 121)⟩,⟨⟨Z596,Z3708,Z596,Z596⟩,⟨Z1362,(R Z4116 u106 106),Z1362,Z1362⟩,(R u70 Z1940 70),Z2679⟩,⟨⟨(R u1 Z804 1),Z3884,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1468,(R Z2222 u123 123),Z2813⟩⟩,⟨⟨⟨Z187,(R u128 (R u126 Z3294 126) 128),Z187,Z187⟩,⟨Z1009,Z3992,Z1009,Z1009⟩,Z1634,Z2392⟩,⟨⟨Z478,Z3508,Z478,Z478⟩,⟨Z1181,Z4064,Z1181,Z1181⟩,Z1824,(R Z2589 u122 122)⟩,⟨⟨(R u6 Z635 6),Z3756,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1385,Z4134,Z1385,Z1385⟩,(R u71 Z1993 71),Z2700⟩,⟨⟨Z875,Z3909,Z875,Z875⟩,Z1508,Z2238,Z2846⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3319,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1054 u69 69),Z4013,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1695,Z2425⟩,⟨⟨Z512,Z3578,Z512,Z512⟩,⟨(R u121 Z1257 121),Z4081,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1848,Z2630⟩,⟨⟨Z686,Z3803,Z686,Z686⟩,⟨Z1409,Z4154,Z1409,Z1409⟩,Z2033,(R Z2748 u125 125)⟩,⟨⟨Z903,Z3925,Z903,Z903⟩,Z1528,(R Z2271 u106 106),Z2878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u58 (R u57 Z2955 57) 58),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z948,Z3952,Z948,Z948⟩,Z1567,(R Z2325 u125 125)⟩,⟨⟨(R u1 Z370 1),Z3380,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1102 70),Z4034,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1760,(R u128 Z2473 128)⟩,⟨⟨Z567,Z3645,Z567,Z567⟩,⟨(R Z1321 u122 122),Z4103,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R Z1902 u69 69),Z2658⟩,⟨⟨Z749,Z3860,Z749,Z749⟩,(R (R Z1450 u25 25) u61 61),(R (R Z2194 u41 41) u59 59),Z2792⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z992,Z3973,Z992,Z992⟩,Z1589,(R u126 Z2369 126)⟩,⟨⟨Z437,Z3437,Z437,Z437⟩,⟨(R u71 Z1152 71),Z4051,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1795,(R Z2564 u49 49)⟩,⟨⟨Z607,Z3716,Z607,Z607⟩,⟨(R Z1372 u123 123),(R Z4120 u106 106),(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u70 Z1947 70),Z2684⟩,⟨⟨(R u65 Z826 65),Z3896,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1478 u125 125),Z2226,Z2818⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u128 (R u126 Z3301 126) 128),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1025 u5 5),Z3998,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R (R Z1661 u41 41) u49 49),Z2398⟩,⟨⟨Z486,Z3515,Z486,Z486⟩,⟨Z1194,Z4068,Z1194,Z1194⟩,Z1828,Z2594⟩,⟨⟨(R u6 Z650 6),Z3761,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1389,Z4140,Z1389,Z1389⟩,(R u71 Z2000 71),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z882,Z3913,Z882,Z882⟩,Z1512,Z2242,Z2853⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3327,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1060 6),Z4017,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1722,Z2431⟩,⟨⟨Z521,Z3593,Z521,Z521⟩,⟨Z1263,Z4085,Z1263,Z1263⟩,Z1852,(R Z2641 u123 123)⟩,⟨⟨(R u7 Z703 7),Z3809,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1413,Z4159,Z1413,Z1413⟩,Z2061,Z2753⟩,⟨⟨Z913,Z3930,Z913,Z913⟩,Z1537,Z2285,(R Z2884 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u58 Z3066 58),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z972,(R Z3958 u106 106),Z972,Z972⟩,Z1573,Z2329⟩,⟨⟨(R u65 Z399 65),Z3386,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1116 7),Z4038,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1772,(R u121 Z2516 121)⟩,⟨⟨Z576,Z3654,Z576,Z576⟩,⟨(R (R Z1346 u25 25) u59 59),Z4107,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u6 Z1915 6),Z2664⟩,⟨⟨Z760,Z3864,Z760,Z760⟩,Z1455,Z2201,Z2802⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u128 Z3245 128),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z996,Z3980,Z996,Z996⟩,(R Z1609 u64 64),Z2383⟩,⟨⟨Z459,Z3463,Z459,Z459⟩,⟨Z1158,Z4055,Z1158,Z1158⟩,Z1800,Z2573⟩,⟨⟨Z616,Z3722,Z616,Z616⟩,⟨Z1376,Z4125,Z1376,Z1376⟩,Z1958,Z2688⟩,⟨⟨(R u65 Z834 65),Z3901,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1482,Z2230,Z2835⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u128 (R u126 Z3305 126) 128),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1037,Z4002,Z1037,Z1037⟩,(R u65 Z1676 65),Z2410⟩,⟨⟨Z495,Z3545,Z495,Z495⟩,⟨Z1213,Z4072,Z1213,Z1213⟩,Z1835,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R u70 Z668 70),Z3776,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1394,Z4144,Z1394,Z1394⟩,Z2005,Z2730⟩,⟨⟨Z892,(R Z3917 u106 106),Z892,Z892⟩,(R u126 Z1517 126),Z2257,Z2857⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3335,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1073 6),(R Z4021 u106 106),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1743 u106 106),Z2446⟩,⟨⟨Z528,Z3602,Z528,Z528⟩,⟨Z1298,Z4090,Z1298,Z1298⟩,(R Z1874 u5 5),(R Z2646 u123 123)⟩,⟨⟨(R u71 Z720 71),Z3823,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1417,Z4166,Z1417,Z1417⟩,(R u121 Z2104 121),Z2765⟩,⟨⟨Z925,Z3934,Z925,Z925⟩,Z1541,(R (R Z2302 u41 41) u61 61),(R u128 Z2896 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u128 Z3097 128),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z977,Z3964,Z977,Z977⟩,Z1579,Z2336⟩,⟨⟨(R u65 Z408 65),Z3405,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1130 7),Z4042,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1777,(R u121 Z2525 121)⟩,⟨⟨Z580,Z3665,Z580,Z580⟩,⟨Z1353,Z4112,Z1353,Z1353⟩,(R u6 Z1924 6),Z2674⟩,⟨⟨Z789,Z3880,Z789,Z789⟩,Z1460,(R Z2217 u123 123),Z2809⟩⟩,⟨⟨⟨Z161,(R (R Z3263 u123 123) u125 125),Z161,Z161⟩,⟨Z1001,Z3986,Z1001,Z1001⟩,(R Z1613 u64 64),Z2387⟩,⟨⟨(R Z473 u106 106),Z3479,(R Z473 u106 106),(R Z473 u106 106)⟩,⟨Z1172,Z4059,Z1172,Z1172⟩,Z1809,Z2580⟩,⟨⟨(R Z627 u69 69),Z3737,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1381,Z4129,Z1381,Z1381⟩,(R u7 Z1977 7),Z2693⟩,⟨⟨Z845,Z3905,Z845,Z845⟩,Z1492,Z2234,Z2840⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u128 Z3309 128),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1045,Z4007,Z1045,Z1045⟩,(R u65 Z1684 65),Z2420⟩,⟨⟨Z504,Z3572,Z504,Z504⟩,⟨(R u121 Z1249 121),Z4077,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1840,Z2623⟩,⟨⟨(R u70 Z676 70),Z3789,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1404,Z4149,Z1404,Z1404⟩,Z2022,Z2739⟩,⟨⟨Z897,Z3921,Z897,Z897⟩,(R u126 Z1522 126),Z2267,Z2865⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3351,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1086 70),Z4025,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1747,(R Z2458 u64 64)⟩,⟨⟨Z552,Z3615,Z552,Z552⟩,⟨Z1306,Z4094,Z1306,Z1306⟩,Z1883,Z2650⟩,⟨⟨(R u71 Z727 71),Z3829,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1422,(R Z2112 u106 106),Z2780⟩,⟨⟨Z931,Z3941,Z931,Z931⟩,Z1549,Z2307,(R u121 Z2942 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1095578 ok1095578)
