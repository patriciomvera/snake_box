import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
import Mathlib
namespace Q7.Orbit013446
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 6 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 6, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 6, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 6 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit013446
namespace Q7.Orbit013446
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
    (ports : Ports p a b c d e len = [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit013446
namespace Cert013446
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
end Cert013446
namespace Cert013446
open Q7.Orbit013446
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 6, 36, 56]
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
end Cert013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 6 36 56 = [0, 1, 3, 4, 4, 6] := by decide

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
end Q7.Orbit013446

namespace Q7.Orbit013446
open Cert013446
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit013446


open Q7.Orbit013446 Cert013446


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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2189202 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 92369446043676) (lf 286725) (lf 286725)) (lf 106113677910173) (lf 35738356162593) (lf 136904835801273)) (node (node (lf 24740957921293) (lf 126456320278586) (lf 24740957921293) (lf 24740957921293)) (lf 6912598055) (lf 876635) (lf 3424537)) (node (lf 29138736029701) (lf 7449485359) (lf 118211594469526) (lf 3539273)) (node (lf 102814874558611) (lf 169328347856916) (lf 195719646969892) (lf 3408249))) (node (node (node (lf 4630585349) (lf 94569274638376) (lf 4630585349) (lf 4630585349)) (lf 8264866511433774596240) (lf 565315) (lf 25502392442)) (node (node (lf 647215) (lf 13423370312) (lf 647215) (lf 647215)) (lf 1333091880732491784) (lf 14832738445) (lf 3326245)) (node (lf 810731505810817156) (lf 16040583343) (lf 6376087635) (lf 3408215)) (node (lf 121506572230805) (lf 170427658059798) (lf 1071983720075411622) (lf 3383707))) (node (node (node (lf 1105927) (lf 102266124582956) (lf 1105927) (lf 1105927)) (lf 29139809902627) (lf 112163609419970) (lf 3252619)) (node (node (lf 3288604689) (lf 123158724870216) (lf 3288604689) (lf 3288604689)) (lf 10994736874783114616866) (lf 6510223377) (lf 3391797)) (node (lf 13745439023113) (lf 4362477609) (lf 1008927827197264028) (lf 3375461)) (node (lf 4228112407) (lf 1116998273120665752) (lf 7449960551) (lf 1105987))) (node (node (node (lf 79790579942186610048679940) (lf 12080242740) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 95119098552483) (lf 1477224663142154308) (lf 3195149)) (node (node (lf 82814444134824463330082835) (lf 17047404630) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 97318390292621) (lf 22817685572) (lf 3350935)) (node (lf 101715094446217) (lf 434227) (lf 123709890961617) (lf 3309935)) (node (lf 53330676293663) (lf 4362592303) (lf 1007699) (lf 2080903)))) (node (node (node (node (lf 1335429) (lf 105563585773596) (lf 1335429) (lf 1335429)) (lf 123708011454623) (lf 1441187619047604256) (lf 136904768684216)) (node (node (lf 9887797121270329483268) (lf 12885450816) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 127005338443943) (lf 1794243) (lf 3195163)) (node (lf 1946329093) (lf 4228243495) (lf 136903762043081) (lf 3293515)) (node (lf 120409073868947) (lf 101716973740197) (lf 61029808136231) (lf 3506553))) (node (node (node (lf 4630683653) (lf 11274838056) (lf 4630683653) (lf 4630683653)) (lf 2886000675) (lf 1614019) (lf 2072812)) (node (node (lf 1433745) (lf 15033172035) (lf 1433745) (lf 1433745)) (lf 8560118009301034123428) (lf 647239) (lf 3424553)) (node (lf 2080579607) (lf 35737416622125) (lf 14832853203) (lf 3162463)) (node (lf 720662262378037388) (lf 106115288703129) (lf 136904835670185) (lf 10470088732))) (node (node (node (lf 581639) (lf 109962706092076) (lf 581639) (lf 581639)) (lf 3557072931) (lf 56630687899719) (lf 3326211)) (node (node (lf 10805715085) (lf 14362001487) (lf 10805715085) (lf 10805715085)) (lf 102816082665643) (lf 1008921229322190992) (lf 3522869)) (node (lf 10330320810210796666888) (lf 97318524526761) (lf 53332690034719) (lf 3506533)) (node (lf 10805829783) (lf 11585104749883086422042) (lf 140203773452463) (lf 1105999))) (node (node (node (lf 92918464454789) (lf 126455917625396) (lf 92918464454789) (lf 92918464454789)) (lf 95119098552453) (lf 128107132035271) (lf 3244303)) (node (node (lf 14161191059) (lf 17047486560) (lf 14161191059) (lf 14161191059)) (lf 130304007577765) (lf 22817570836) (lf 3473729)) (node (lf 7969822190145161576596) (lf 483379) (lf 123709823778976) (lf 3441009)) (node (lf 35736342732817) (lf 11732417495893935505438) (lf 679987) (lf 98966247473176)))) (node (node (node (node (lf 1335443) (lf 10469629980) (lf 1335443) (lf 1335443)) (lf 106113677893777) (lf 106115691389089) (lf 8389615707)) (node (node (lf 112710479126669) (lf 13893107776) (lf 112710479126669) (lf 112710479126669)) (lf 1035923583015338118) (lf 5436448781) (lf 3522845)) (node (lf 86321931657363) (lf 11879702695) (lf 123709622395033) (lf 3342673)) (node (lf 18143888187405) (lf 101167217918116) (lf 131407277777123) (lf 3277179))) (node (node (node (lf 13221568645) (lf 13892911144) (lf 13221568645) (lf 13221568645)) (lf 11208532131) (lf 1613893) (lf 2089198)) (node (node (lf 1695903) (lf 16643981379) (lf 1695903) (lf 1695903)) (lf 8560118009301034107016) (lf 1695943) (lf 3195179)) (node (lf 84023517438318590189256710) (lf 4362477615) (lf 139103322218715) (lf 3318163)) (node (lf 990879889489035404) (lf 136901614280857) (lf 8255299691) (lf 11543830572))) (node (node (node (lf 1630343) (lf 136350985551916) (lf 1630343) (lf 1630343)) (lf 29139809902597) (lf 127008023060679) (lf 3482023)) (node (node (lf 11879456905) (lf 16912449615) (lf 11879456905) (lf 11879456905)) (lf 102266259726498) (lf 679955) (lf 3506487)) (node (lf 1261025489527668744) (lf 97318390276241) (lf 12913148743045081579550) (lf 3457383)) (node (lf 12819095703) (lf 104466155454634) (lf 7449747505) (lf 15033171975))) (node (node (node (lf 92919001391241) (lf 105565599039546) (lf 92919001391241) (lf 92919001391241)) (lf 810740302977712260) (lf 8560226109437932765320) (lf 3358995)) (node (node (lf 15944596496403) (lf 17047683192) (lf 15944596496403) (lf 15944596496403)) (lf 1062946280693907620) (lf 1540282755446358038) (lf 3211591)) (node (lf 1269787) (lf 12550840499) (lf 843875) (lf 3539313)) (node (lf 53328528744465) (lf 140200686117039) (lf 1728691) (lf 13087473688)))) (node (node (node (node (lf 1089541) (lf 126454307012636) (lf 1089541) (lf 1089541)) (lf 123705863905425) (lf 106115624206496) (lf 13946297033705294348346)) (node (node (lf 918828892453707908) (lf 136352327729216) (lf 918828892453707908) (lf 918828892453707908)) (lf 26940786647049) (lf 15906513101) (lf 3391779)) (node (lf 99516339658901) (lf 12819226795) (lf 1117015867454570648) (lf 3473749)) (node (lf 88521223397525) (lf 101167217803412) (lf 1071984270166999238) (lf 3441021))) (node (node (node (lf 11074183301) (lf 136350717116456) (lf 11074183301) (lf 11074183301)) (lf 11476983971) (lf 4899512325) (lf 17114710206)) (node (node (lf 2214731789) (lf 2080835) (lf 2214731789) (lf 2214731789)) (lf 32438613270563) (lf 6510223437) (lf 3457325)) (node (lf 963853893275631750) (lf 35737416605713) (lf 123709890863261) (lf 3440993)) (node (lf 4228128799) (lf 136901614182553) (lf 16913375436) (lf 12483354682))) (node (node (node (lf 22541666230281) (lf 105565196386356) (lf 22541666230281) (lf 22541666230281)) (lf 3557138469) (lf 1646665) (lf 3211529)) (node (node (lf 7674638256168252833928) (lf 123159664394326) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1351106279510458380) (lf 14430134419) (lf 3440955)) (node (lf 119307817394327) (lf 864788446912544912) (lf 1585320401457250336) (lf 3162479)) (node (lf 35736342749213) (lf 1564735) (lf 202317522141232) (lf 16644104312))) (node (node (node (lf 7379382255801213173892) (lf 12482895930) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3154452519) (lf 647245) (lf 3227927)) (node (lf 3556941843) (lf 1433647) (lf 118761685926086) (lf 3408201)) (node (lf 10404368998033204142098) (lf 12550824083) (lf 15504007331) (lf 3473779)) (node (lf 87046200935750735069642768) (lf 864796144299262110) (lf 3080313) (lf 123155503644696))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 94568469331996) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123705863954589) (lf 1441187619047604256) (lf 16712007896)) (node (node (lf 24740957888517) (lf 136351925076026) (lf 24740957888517) (lf 24740957888517)) (lf 88859811084653856798556166) (lf 12175328519692063703106) (lf 3473689)) (node (lf 1677893637) (lf 3154468903) (lf 123709622509769) (lf 3195211)) (node (lf 120407060603027) (lf 1387137825643986964) (lf 195719646969892) (lf 3424633))) (node (node (node (lf 1409392645) (lf 98967321215016) (lf 1409392645) (lf 1409392645)) (lf 8265006124671624773776) (lf 581699) (lf 25502392442)) (node (node (lf 9961593105864873607174) (lf 1597519) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 101716705222823) (lf 15906480269) (lf 3309863)) (node (lf 810733704834072708) (lf 8781505959783715651750) (lf 8255168603) (lf 3473751)) (node (lf 88521223348365) (lf 170428463366166) (lf 136904835915977) (lf 10200743943))) (node (node (node (lf 73735) (lf 105564659515436) (lf 73735) (lf 73735)) (lf 2751766563) (lf 109964384813188) (lf 3260675)) (node (node (lf 5436088337) (lf 136352864600136) (lf 5436088337) (lf 5436088337)) (lf 10994736881380318609451) (lf 101553310987325458780586000) (lf 3424565)) (node (lf 18143619768329) (lf 3288670225) (lf 1135030266232520860) (lf 3391845)) (node (lf 6375596055) (lf 1531963) (lf 7449960495) (lf 1597575))) (node (node (node (lf 79791760533807327459983364) (lf 13893009460) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 99517145063587) (lf 1477220814650114056) (lf 3244301)) (node (node (lf 10134659219) (lf 126458870415456) (lf 10134659219) (lf 10134659219)) (lf 130303739125925) (lf 22817685524) (lf 3375425)) (node (lf 119309428072601) (lf 3959857203) (lf 123709890961569) (lf 3342703)) (node (lf 18143888220177) (lf 4362592287) (lf 1007667) (lf 85772107743256)))) (node (node (node (node (lf 1597573) (lf 10469531676) (lf 1597573) (lf 1597573)) (lf 88521223381137) (lf 1441187619047604256) (lf 136904768684216)) (node (node (lf 86321394720901) (lf 13087801408) (lf 86321394720901) (lf 86321394720901)) (lf 127005338427555) (lf 119860593524930) (lf 3277083)) (node (lf 3557007381) (lf 7449468967) (lf 119311441666201) (lf 3342667)) (node (lf 981871590655615122) (lf 101716973740181) (lf 1612349146651181126) (lf 3539321))) (node (node (node (lf 4630814725) (lf 13087604776) (lf 4630814725) (lf 4630814725)) (lf 6644097059) (lf 1630403) (lf 2072796)) (node (node (lf 1302663) (lf 15033983072) (lf 1302663) (lf 1302663)) (lf 8560081976655523119240) (lf 778319) (lf 3457321)) (node (lf 5838675991) (lf 3288719405) (lf 14832853147) (lf 3211615)) (node (lf 990879889489084564) (lf 136902151184565) (lf 136355080093896) (lf 11274616839))) (node (node (node (lf 1122439) (lf 13892943916) (lf 1122439) (lf 1122439)) (lf 29140078370853) (lf 98530627489893313900199942) (lf 3350935)) (node (node (lf 11879456909) (lf 15033172047) (lf 11879456909) (lf 11879456909)) (lf 102815948431523) (lf 1728595) (lf 3359031)) (node (lf 1261025489527685140) (lf 106114751783085) (lf 53332690001951) (lf 3539301)) (node (lf 12819112095) (lf 105015911276699) (lf 139654017630414) (lf 1695879))) (node (node (node (lf 92919001325701) (lf 136351522422836) (lf 92919001325701) (lf 92919001325701)) (lf 99517145063557) (lf 128107668906183) (lf 3260687)) (node (node (lf 10403111059) (lf 138553901154406) (lf 10403111059) (lf 10403111059)) (lf 130304007577741) (lf 1761367) (lf 3506497)) (node (lf 7969822186296669536392) (lf 417827) (lf 123709555343520) (lf 3457393)) (node (lf 53328528777233) (lf 106115691405487) (lf 1666398938913718322) (lf 102264782405656)))) (node (node (node (node (lf 1597587) (lf 13892812828) (lf 1597587) (lf 1597587)) (lf 123705863938193) (lf 869299194036617376) (lf 8389615675)) (node (node (lf 95118293049477) (lf 117660629778496) (lf 95118293049477) (lf 95118293049477)) (lf 1384489) (lf 5167947789) (lf 3178785)) (node (lf 99516071190675) (lf 12819243183) (lf 136904298930329) (lf 3375445)) (node (lf 1279039888305635348) (lf 101167217918100) (lf 131407277777095) (lf 3375485))) (node (node (node (lf 10000375941) (lf 117659019165736) (lf 10000375941) (lf 10000375941)) (lf 11476967587) (lf 5167980613) (lf 17114710206)) (node (node (lf 927837191354318982) (lf 16644595832) (lf 927837191354318982) (lf 927837191354318982)) (lf 1400875) (lf 1958095) (lf 3244331)) (node (lf 118207768879251) (lf 35737416605737) (lf 123709890977949) (lf 3342687)) (node (lf 1302559) (lf 106115288604825) (lf 7449960491) (lf 12080021511))) (node (node (node (lf 1122313) (lf 138550008840236) (lf 1122313) (lf 1122313)) (lf 3557105701) (lf 7896134315035445444742) (lf 3514795)) (node (node (lf 11879587985) (lf 16913129596) (lf 11879587985) (lf 11879587985)) (lf 1417261) (lf 6107619411) (lf 3522871)) (node (lf 88520954929301) (lf 106114751766673) (lf 1843297) (lf 3539303)) (node (lf 855771900802187414) (lf 104466155454618) (lf 24696963152) (lf 15033491552))) (node (node (node (lf 110511187435657) (lf 12482797626) (lf 110511187435657) (lf 110511187435657)) (lf 810742502000967812) (lf 8560262138234951729288) (lf 3227925)) (node (node (lf 1677893651) (lf 17047715964) (lf 1677893651) (lf 1677893651)) (lf 1062946280693907596) (lf 1540278906820018198) (lf 3227975)) (node (lf 32437673631771) (lf 12148170915) (lf 876643) (lf 3359091)) (node (lf 53330676293657) (lf 140200686117023) (lf 15168323762) (lf 109961363914776)))) (node (node (node (node (lf 872488965) (lf 136349911810076) (lf 872488965) (lf 872488965)) (lf 123708011454617) (lf 869299194036617376) (lf 2072701)) (node (node (lf 385041) (lf 138551351017536) (lf 385041) (lf 385041)) (lf 1333091880732508196) (lf 14832738501) (lf 3457315)) (node (lf 99516071190661) (lf 16040452267) (lf 1117012018962432152) (lf 3490133)) (node (lf 88521223397517) (lf 4228177943) (lf 1071984270166999206) (lf 3473789))) (node (node (node (lf 13221666949) (lf 138549740404776) (lf 13221666949) (lf 13221666949)) (lf 15235113123) (lf 630853) (lf 3162371)) (node (node (lf 2214731785) (lf 2080963) (lf 2214731785) (lf 2214731785)) (lf 58827831877675) (lf 6510223433) (lf 3522861)) (node (lf 963857191810515078) (lf 4362477613) (lf 139103322218653) (lf 3490145)) (node (lf 6375612447) (lf 864792845361676440) (lf 16913375404) (lf 12885426183))) (node (node (node (lf 40133852274697) (lf 12080144436) (lf 40133852274697) (lf 40133852274697)) (lf 3020201989) (lf 40136939708425) (lf 3227913)) (node (node (lf 1204243) (lf 126458199326806) (lf 1204243) (lf 1204243)) (lf 1351104630041640972) (lf 14698569875) (lf 3522875)) (node (lf 88520954912905) (lf 864788446912512144) (lf 193520556818464) (lf 3211631)) (node (lf 53328528793629) (lf 4362592315) (lf 202317522141232) (lf 16912449543))) (node (node (node (lf 7379454313395251101828) (lf 13893058618) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 6912548903) (lf 876621) (lf 3277079)) (node (lf 15944596496389) (lf 3288719403) (lf 118761685926038) (lf 3424585)) (node (lf 10404369013426501148690) (lf 837768498751226002) (lf 126459072495778) (lf 3539315)) (node (lf 87046201075363972919820304) (lf 1144019871287591070) (lf 3080313) (lf 136349643374616))))) (node (node (node (node (node (lf 1106053) (lf 98966515908636) (lf 1106053) (lf 1106053)) (lf 106113677910169) (lf 175926223028272) (lf 16712007864)) (node (node (lf 42334217805837) (lf 138550948364346) (lf 42334217805837) (lf 42334217805837)) (lf 96218610196643) (lf 1679555) (lf 3490073)) (node (lf 3556974613) (lf 4228243499) (lf 136904298930391) (lf 3244363)) (node (lf 120409073885339) (lf 1387137825643986964) (lf 23891312676) (lf 3449251))) (node (node (node (lf 2483134469) (lf 102265856147496) (lf 2483134469) (lf 2483134469)) (lf 1335331) (lf 680003) (lf 3113085)) (node (node (lf 1187975) (lf 14362001475) (lf 1187975) (lf 1187975)) (lf 101716168319113) (lf 8707854109071898083468) (lf 3375401)) (node (lf 1237015) (lf 1450033) (lf 6376087579) (lf 3490135)) (node (lf 121506840682645) (lf 1396149972701069334) (lf 136904835915945) (lf 10201653272))) (node (node (node (lf 188423) (lf 11543273516) (lf 188423) (lf 188423)) (lf 29140078338083) (lf 112163408068740) (lf 3285391)) (node (node (lf 5436219409) (lf 138551887888456) (lf 5436219409) (lf 5436219409)) (lf 10994736881380318601250) (lf 123709085524113) (lf 3473717)) (node (lf 18143619751945) (lf 4362477585) (lf 1135030266232406172) (lf 3424613)) (node (lf 6375858207) (lf 11585104751532957909034) (lf 7449927727) (lf 13422362631))) (node (node (node (lf 79791760605864921497911300) (lf 117659824472116) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 99517413499043) (lf 1477224663142154248) (lf 3162383)) (node (node (lf 10403094675) (lf 136354475212896) (lf 10403094675) (lf 10403094675)) (lf 130303739125901) (lf 186922480205844) (lf 3408193)) (node (lf 6789122479188201341064) (lf 3557187619) (lf 123709823844560) (lf 3375473)) (node (lf 35736342732825) (lf 4228341807) (lf 811091) (lf 92369177608216)))) (node (node (node (node (lf 1204359) (lf 13087506460) (lf 1204359) (lf 1204359)) (lf 106113677893785) (lf 175926222913568) (lf 136904768684216)) (node (node (lf 95117487743109) (lf 109964048269376) (lf 95117487743109) (lf 95117487743109)) (lf 783718705347707014) (lf 1679437) (lf 3391773)) (node (lf 3556941829) (lf 7449600047) (lf 136903762043033) (lf 3178833)) (node (lf 981886983952621714) (lf 99517816152213) (lf 1612349146651181094) (lf 3187075))) (node (node (node (lf 10000343173) (lf 109962437656616) (lf 10000343173) (lf 10000343173)) (lf 6644129827) (lf 1728707) (lf 16980476124)) (node (node (lf 1433735) (lf 15435874371) (lf 1433735) (lf 1433735)) (lf 8560118005452542083208) (lf 909391) (lf 3506473)) (node (lf 5838659603) (lf 35737416622121) (lf 14698569883) (lf 3244383)) (node (lf 990879889489084556) (lf 101716973658265) (lf 128108541313192) (lf 11275395112))) (node (node (node (lf 1237127) (lf 117659287601196) (lf 1237127) (lf 1237127)) (lf 24741763391493) (lf 98531217785703672605851654) (lf 3416479)) (node (node (lf 14026940557) (lf 16643981391) (lf 14026940557) (lf 14026940557)) (lf 102816082649251) (lf 712787) (lf 3408183)) (node (lf 1261021641035644936) (lf 106114751783081) (lf 105784551419033653416149022) (lf 3359079)) (node (lf 10671579287) (lf 105015911211163) (lf 131407076245678) (lf 14362001415))) (node (node (node (lf 110511187370117) (lf 138550545711156) (lf 110511187370117) (lf 110511187370117)) (lf 99517413499013) (lf 128107132035209) (lf 3293455)) (node (node (lf 7748434236364146507923) (lf 17047535718) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 130303739076749) (lf 52232641372183) (lf 3522881)) (node (lf 7969822190145161576584) (lf 417811) (lf 1013430876934635680) (lf 3482023)) (node (lf 53330676293661) (lf 106115691405471) (lf 1859795) (lf 105563317338136)))) (node (node (node (node (lf 1597603) (lf 117658213859356) (lf 1597603) (lf 1597603)) (lf 123708011454621) (lf 106115624272048) (lf 8255266875)) (node (node (lf 112710479093893) (lf 123158187999296) (lf 112710479093893) (lf 112710479093893)) (lf 26940786663461) (lf 14027432133) (lf 3277089)) (node (lf 99516339626131) (lf 16040468655) (lf 136903761928345) (lf 3391829)) (node (lf 1279039888305635340) (lf 828761849185206420) (lf 131407143526599) (lf 3391869))) (node (node (node (lf 11074117765) (lf 123156577386536) (lf 11074117765) (lf 11074117765)) (lf 12013838499) (lf 598085) (lf 2089150)) (node (node (lf 1187857) (lf 16912449603) (lf 1187857) (lf 1187857)) (lf 32438747504683) (lf 1712209) (lf 3309867)) (node (lf 118208171548823) (lf 26941055115281) (lf 139103053766813) (lf 3375457)) (node (lf 2214846491) (lf 136902151184553) (lf 13355992209000575549482) (lf 12080701492))) (node (node (node (lf 22541666164741) (lf 17047060524) (lf 22541666164741) (lf 22541666164741)) (lf 2751766533) (lf 8486430125394151096454) (lf 3547567)) (node (node (lf 14027071633) (lf 2080847) (lf 14027071633) (lf 14027071633)) (lf 26941055131685) (lf 5839151123) (lf 3359035)) (node (lf 84122774184073) (lf 106114751733905) (lf 53332689952801) (lf 3359083)) (node (lf 1318945) (lf 104466155389082) (lf 24696963120) (lf 15436144742))) (node (node (node (lf 110512261177481) (lf 13087752250) (lf 110512261177481) (lf 110512261177481)) (lf 1368103) (lf 8560262142083443769480) (lf 3277077)) (node (lf 29139004465171) (lf 1062944631225090188) (lf 1540282755446259734) (lf 3342663)) (node (lf 32437539397651) (lf 12148170899) (lf 811043) (lf 3391859)) (node (lf 53330676293649) (lf 140200551866543) (lf 2039929) (lf 10201194520)))) (node (node (node (node (lf 1409359877) (lf 138548935098396) (lf 1409359877) (lf 1409359877)) (lf 123708011454609) (lf 106115221553312) (lf 25502392442)) (node (node (lf 647185) (lf 17047224384) (lf 647185) (lf 647185)) (lf 1333088032240467976) (lf 15906480325) (lf 3178789)) (node (lf 99516339626117) (lf 12819226791) (lf 1117015867454455960) (lf 3539285)) (node (lf 121506840682651) (lf 170428463464486) (lf 1044962122311188646) (lf 3506557))) (node (node (node (lf 13221798021) (lf 17047027752) (lf 13221798021) (lf 13221798021)) (lf 8338730055520019054755) (lf 565253) (lf 3195139)) (node (node (lf 3288473609) (lf 13422420040) (lf 3288473609) (lf 3288473609)) (lf 58827026554915) (lf 53331750363153) (lf 3178801)) (node (lf 1253401) (lf 3288702993) (lf 139103053652125) (lf 3514795)) (node (lf 4228112411) (lf 1116998273120764072) (lf 15906472108) (lf 12886007872))) (node (node (node (lf 40134926016521) (lf 13087703092) (lf 40134926016521) (lf 40134926016521)) (lf 3557072901) (lf 44535120453641) (lf 3326217)) (node (node (lf 1543675923) (lf 136353804124246) (lf 1543675923) (lf 1543675923)) (lf 1351106279510409228) (lf 981902380672499858) (lf 3244351)) (node (lf 101715631349909) (lf 864788446778294416) (lf 1585320401457250336) (lf 3244399)) (node (lf 35736342749209) (lf 35738356244527) (lf 24696717360) (lf 16912539772))) (node (node (node (lf 7379454317793297612932) (lf 117660227125306) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 3154436131) (lf 745551) (lf 3375385)) (node (lf 29139004497941) (lf 3288719399) (lf 972895731106496662) (lf 3457353)) (node (lf 102815008792731) (lf 1482805) (lf 23891558468) (lf 3252619)) (node (lf 87046201075363972919787536) (lf 1144019321196232862) (lf 3080313) (lf 138548666662936))))) (node (node (node (node (node (lf 1204357) (lf 102265050841116) (lf 1204357) (lf 1204357)) (lf 123705863954585) (lf 175926223028256) (lf 16711876792)) (node (node (lf 9887797112474236461060) (lf 17047175226) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 127004935774371) (lf 1794253) (lf 3522841)) (node (lf 29139004465157) (lf 7449468971) (lf 123709622509721) (lf 3260747)) (node (lf 102815008776339) (lf 169328347742228) (lf 1892455) (lf 3473785))) (node (node (node (lf 2483200005) (lf 105564391079976) (lf 2483200005) (lf 2483200005)) (lf 2617548835) (lf 811075) (lf 16980476124)) (node (node (lf 1302673) (lf 14362894422) (lf 1302673) (lf 1302673)) (lf 6789194545579406164104) (lf 663631) (lf 3408169)) (node (lf 1677910035) (lf 26941189365801) (lf 6107586587) (lf 3539287)) (node (lf 121506572181645) (lf 106115288703145) (lf 128108608430249) (lf 10469212167))) (node (node (node (lf 319495) (lf 13087637548) (lf 319495) (lf 319495)) (lf 3020202019) (lf 1630279) (lf 3293443)) (node (node (lf 9731940489) (lf 17047289928) (lf 9731940489) (lf 9731940489)) (lf 96218878664867) (lf 941365585509941392) (lf 3506485)) (node (lf 10330320810210796666888) (lf 91880723694654925561987088) (lf 53332690034775) (lf 3457381)) (node (lf 10805829787) (lf 11585104751532957909018) (lf 13503516619794991923246) (lf 13422878792))) (node (node (node (lf 84122371432581) (lf 123157382692916) (lf 84122371432581) (lf 84122371432581)) (lf 99517413531813) (lf 1477224663142137864) (lf 3211535)) (node (node (lf 12013707411) (lf 138553498501216) (lf 12013707411) (lf 12013707411)) (lf 97318390243469) (lf 186922480205844) (lf 3440961)) (node (lf 7969714099905612644488) (lf 3557187603) (lf 123709823844512) (lf 3408241)) (node (lf 53328528777241) (lf 4228341791) (lf 811059) (lf 94568200896536)))) (node (node (node (node (lf 1335431) (lf 109961632350236) (lf 1335431) (lf 1335431)) (lf 123705863938201) (lf 106115691389105) (lf 8389615723)) (node (node (lf 95118293082253) (lf 12885549120) (lf 95118293082253) (lf 95118293082253)) (lf 1035923583082487942) (lf 5436448837) (lf 3490077)) (node (lf 83417800140907063963435012) (lf 11879702699) (lf 136904298930377) (lf 3211601)) (node (lf 1286173) (lf 101716973625493) (lf 1612345298024710182) (lf 3219847))) (node (node (node (lf 11074084997) (lf 11274936360) (lf 11074084997) (lf 11074084997)) (lf 87650737709102135901454371) (lf 1859779) (lf 16980476124)) (node (node (lf 1433759) (lf 15436636262) (lf 1433759) (lf 1433759)) (lf 8560118009301034123400) (lf 1712335) (lf 3522857)) (node (lf 5838725143) (lf 3288719401) (lf 120960977617050) (lf 3277151)) (node (lf 990878240020267148) (lf 136901614280873) (lf 7449960547) (lf 11543085063))) (node (node (node (lf 1368199) (lf 123156845821996) (lf 1368199) (lf 1368199)) (lf 3020234789) (lf 98531217821735768159698950) (lf 3449251)) (node (node (lf 10805715081) (lf 16644694136) (lf 10805715081) (lf 10805715081)) (lf 95669055742114) (lf 745555) (lf 3473719)) (node (lf 1261025489527685128) (lf 106114751766697) (lf 12913153249393756454942) (lf 3408231)) (node (lf 12819095707) (lf 102816351084699) (lf 139654017433774) (lf 14362402902))) (node (node (node (lf 110512261111941) (lf 17047126068) (lf 110512261111941) (lf 110512261111941)) (lf 774711505958748292) (lf 7969930299079227113608) (lf 3326223)) (node (node (lf 1220629) (lf 138555109113976) (lf 1220629) (lf 1220629)) (lf 792728653582860428) (lf 1540282755446358086) (lf 3547567)) (node (lf 7969822190145161560200) (lf 3959840803) (lf 1859683) (lf 3506545)) (node (lf 35736342700049) (lf 140200686117051) (lf 1859763) (lf 10201096216)))) (node (node (node (node (lf 873787397950718084) (lf 123155772080156) (lf 873787397950718084) (lf 873787397950718084)) (lf 106113677861009) (lf 106115624272032) (lf 8255135803)) (node (node (lf 112711552966797) (lf 126456722931776) (lf 112711552966797) (lf 112711552966797)) (lf 22542605918217) (lf 14832771277) (lf 3359011)) (node (lf 86321931657349) (lf 11745452199) (lf 1008925627905540248) (lf 3424597)) (node (lf 1279039888305586188) (lf 99517749035156) (lf 131407143297191) (lf 3416479))) (node (node (node (lf 13221601413) (lf 126455112319016) (lf 13221601413) (lf 13221601413)) (lf 15235063971) (lf 4899512325) (lf 17114710206)) (node (node (lf 1140957193) (lf 16913031292) (lf 1140957193) (lf 1140957193)) (lf 58827026571307) (lf 5436448841) (lf 3440941)) (node (lf 711652314142883974) (lf 3288703017) (lf 139103322218701) (lf 3408225)) (node (lf 2214846487) (lf 136902151184537) (lf 139104127393965) (lf 12482723847))) (node (node (node (lf 40133852209157) (lf 102266661453876) (lf 40133852209157) (lf 40133852209157)) (lf 29140078338053) (lf 8486466157489704943750) (lf 3178761)) (node (node (lf 14027202705) (lf 2080975) (lf 14027202705) (lf 14027202705)) (lf 1351106279510458404) (lf 14698602707) (lf 3391803)) (node (lf 101715631349911) (lf 864788446912544936) (lf 193520556818512) (lf 3457387)) (node (lf 18144022470681) (lf 102816283967642) (lf 202317522141232) (lf 16643981319))) (node (node (node (lf 110512261243017) (lf 109963645616186) (lf 110512261243017) (lf 110512261243017)) (lf 2751782947) (lf 8560262142083443753096) (lf 3211543)) (node (lf 1946329107) (lf 1062946280693858444) (lf 119311441748167) (lf 3375433)) (node (lf 50031738724379) (lf 12550824099) (lf 7181492323) (lf 3424627)) (node (lf 87045020344130017658339344) (lf 140200551866527) (lf 3080313) (lf 117657945423896)))) (node (node (node (node (lf 2483101701) (lf 17046929436) (lf 2483101701) (lf 2483101701)) (lf 7084274890716363292816) (lf 1597507) (lf 25502392442)) (node (node (lf 647199) (lf 13422362691) (lf 647199) (lf 647199)) (lf 1333091880732508168) (lf 15906611405) (lf 3309861)) (node (lf 702645114753925252) (lf 16040452263) (lf 1794139) (lf 3359063)) (node (lf 86322065875085) (lf 170428463464470) (lf 1071984270166769830) (lf 3539325))) (node (node (node (lf 7231862348606289805445) (lf 98967589650476) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1351717) (lf 112713432342661) (lf 3227907)) (node (node (lf 5435957257) (lf 117661166649416) (lf 5435957257) (lf 5435957257)) (lf 10994520702001000833058) (lf 5436416017) (lf 3375413)) (node (lf 18143619768341) (lf 35737416572945) (lf 1135030266232520908) (lf 3539297)) (node (lf 6375596059) (lf 1116994424494424216) (lf 1957999) (lf 1597447))) (node (node (node (lf 40134926082057) (lf 109963242962996) (lf 40134926082057) (lf 40134926082057)) (lf 88253503491431971867082756) (lf 44535120437257) (lf 3178765)) (node (node (lf 1812127763) (lf 138552827412566) (lf 1812127763) (lf 1812127763)) (lf 97318390292645) (lf 5570600981) (lf 3277119)) (node (lf 119307817394325) (lf 1466419) (lf 193520556703776) (lf 3285391)) (node (lf 53328528793625) (lf 35738356244511) (lf 1007715) (lf 2080775))) (node (node (node (lf 1155085) (lf 123157785346106) (lf 1155085) (lf 1155085)) (lf 6912532515) (lf 876623) (lf 3408153)) (node (lf 1946361877) (lf 4228259887) (lf 118761685827734) (lf 3490121)) (node (lf 120407194837147) (lf 169328347856932) (lf 23891558436) (lf 3375481)) (node (lf 88521357631641) (lf 1581121) (lf 3080313) (lf 17046896664))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x156a47ac33b0809 0x12e42af48f78a8e 0x13c42f4839e91f3 0x23ee097854b07c6) (w 0x23f614085c50b19 0xb3a47fc12b09e5 0x10d427049018466 0x85420c490390ee)) (q (w 0x84c10180b2920b 0x241e1e682f28407 0x1af6332878d0d79 0x1e04484c7970d81) (w 0x24363cb87809217 0x187c487c5f90f2a 0x244e309861e9223 0x1c1248ac64f0d85))) (q (q (w 0xc241863f0efa 0x24660778396922f 0x246e05380a907f1 0x247629885370915) (w 0x1b9448fc7970e29 0x1404092839e9243 0x249632a86ec9247 0x1402493c3610701)) (q (w 0xd8c1bf492989ae 0x24b63b687469257 0x24c62bf892f8d8a 0x190600186410c7d) (w 0x64c04481750cc6 0x1e3c3334933832e 0x24d600180a30c7a 0x64c041817502e6)))) (q (q (q (w 0x1e143734937832e 0x101c49dc7831273 0x44137493d8bfa 0x1e84365493f800e) (w 0x1d324a1c6e31283 0x251e3a089458f42 0x10524a4c3af0c09 0x25043bf494b874e)) (q (w 0x253e3cb8794929b 0x254e31089518dca 0x255e0f98955880e 0xe024acc05301b1) (w 0x194c38d495b86c6 0x257e48a879892bb 0xd8c4b0c6230702 0x259628688be92c7))) (q (q (w 0xe4a4b3c25306fd 0x2484271496981de 0x17f432a878a9243 0x2ca4b6c6c912d7) (w 0xdfa4b7c209043a 0x92c1bf497184b2 0x28c325866e92e7 0xe62337c6f50c97)) (q (w 0x23c17b4975875a 0x19943c6865692ef 0x17aa4bcc0a300ca 0x257436347738ee6) (w 0x25f63d0879292f7 0x1b044bfc7970cfd 0x1b224c0c14d0d83 0x3ac09b49838caa))))) (q (q (q (q (w 0x25143bf4985839a 0x26263c28782930f 0x1b4a4c5c1ed0ab5 0x253c3b346d38caa) (w 0x263e3cb8736931b 0x1bac39dc73d0e75 0x264e4a8840c9323 0x1c0a4cac3d90c69)) (q (w 0x28c24186670f1e 0x26662e285c1132f 0x52c36587a10cf9 0x266e3d087648d97) (w 0xe824cec9410d49 0x23724cfc1250d96 0x20e24d0c5150a16 0x209a4d1c3b1075a))) (q (q (w 0x5a4d2c3a9075a 0x1d1243ac8750f72 0xecc44c47458f0a 0xeb443549a78772) (w 0x145430649a98772 0x26b62d4860c9357 0x26be1d683b310b1 0xa9a4d8c91f0f01)) (q (w 0x1ac24d9c3b3069e 0x242437246b18f1e 0x26de3c085fc936b 0x26ee3a189b98c9a) (w 0x1d0c32686e50805 0x99c1d382a6937b 0x26c42fe49bf869e 0x157c4c787149383)))) (q (q (q (w 0x270e0898392931f 0x16a44d549c586ea 0x1a263c78688938f 0x102c376c96b0dd9) (w 0x193439b855e92d7 0x272626684e48c9b 0x272e2af864f0e71 0x11d423984950889)) (q (w 0x273e1d689c6939b 0xf4a4e8c3ef0c69 0x98c1c849d387de 0x27064e084e893ab) (w 0x1d9c4ebc7970e85 0x276e2ee858513b3 0x1d0a4eec34d0165 0x1db435c490d921a))) (q (q (w 0x1d9a4efc79b0d73 0x27862ee87150f2e 0x1b12348c6550d21 0x72c05949e38ca2) (w 0x1cf43ce49e58626 0x27a63b385dc93cf 0x27ae3a3876d0e31 0xe724f6c3ed0165)) (q (w 0x24bc2c049ef86c2 0x11ca4f9c38313e3 0x5c4fac4290856 0x27e62b889f293ef) (w 0x1d1c32886c50709 0x86c289816c93f7 0x27fe1b0838293fb 0x187a500c76d0f35)))))) (q (q (q (q (q (w 0x18324efc2dd13be 0x1784310460d8a1e 0x1032502c4e71407 0x251c2c74a078dda) (w 0x282622884fc928f 0x1e1a505c3db0805 0x18d44744a0d8ca2 0x1a363cb868c941f)) (q (w 0xe5a508c2650721 0x242c4ff4a1384ca 0xc640594a158bf2 0xde41bb8016942f) (w 0x286e1ec83d29433 0x139250ec2cb05e1 0x266c3a64a1f92f6 0xfc41f980b28e9b))) (q (q (w 0x18aa510c4171337 0xee44e34a238a76 0x28961a480b2938f 0xf4c1eb81cb142d) (w 0x1052513c1c7142f 0xfac4f64a29869a 0x28ae16583d693db 0xa9a516c17d07ad)) (q (w 0xfdc0594a2f84c2 0xd8c1c24a3187ea 0x81c0e58a0e9467 0x283e2d48948840f) (w 0xf1a347c6530d1d 0x120a51ac36907b6 0x27642ee47038e06 0x28e62d48604946f)))) (q (q (q (w 0x181a51dc4510a01 0x178c3104a3d876e 0x290616583d0947f 0x2812517c34f145d) (w 0x194e32987990e36 0x1e6438bc7850e2d 0x18844a88408940b 0x2252521c61307b6)) (q (w 0x21aa522c20d041e 0x24bc1bf4a4784a6 0x178c525c5811493 0x17a42724a4d8bbe) (w 0x13c2527c1050702 0x17b42ce4a51899a 0xf42529c4511412 0x29562e783210636))) (q (q (w 0xd8c1c2895f0c3d 0x115c2d3845294af 0x296e26085dc94b3 0x15c42bf4a5d868a) (w 0x34c18a80b294bf 0x298e4a0879294c3 0x13e24bec97d0da9 0x34c0594a6589ae)) (q (w 0x19ac3af86de94cf 0x29a61b883908dbf 0x29ae072852b0315 0x1c7a536c49f0915) (w 0x4141c3471f8f42 0x17fc485837e94df 0x7cc4c9861e94e3 0x29d613d829c94e7))))) (q (q (q (q (w 0x187a53bc27b0535 0x29ee2bf8a798bbe 0xe8253ec7430f2a 0x101253fc045008e) (w 0xf6c4a8c61f12a2 0x242c1c04a818c26 0x2a161b08a838bee 0x2a41a983fd0835)) (q (w 0x2a2619d8a80950f 0x294a545c27b0739 0xd8c4b94a538b46 0x16fc22385a0951b) (w 0x29ea547c5db08c2 0x193c32887990e8e 0x1a02327c6c30d8a 0x1cf434246c39272))) (q (q (w 0x52c549c7891523 0x7340c64a958bfe 0xc5c11c82d0952f 0x2a6604b82f6862f) (w 0x191624186450e0d 0x1392126c24d0541 0x8fc1c14707820a 0x2a7628986069537)) (q (w 0x79c54fc05f02a1 0x2a8e28686069543 0xcec2064aa5876e 0x2aa621a84e8954f) (w 0x13924e4c4351391 0x2aa2555c5810bca 0x3ac54b4aad8216 0x2abe0f9814a952f)))) (q (q (q (w 0x15f2558c4350b09 0x275c3534ab38ae2 0x25fe4bf8714956b 0x1db43414ab782a2) (w 0x1d0c5554ab98d56 0x1c1424147438e2a 0x1d0e4dc87428e0b 0x1bea4dcc4bb0abd)) (q (w 0x24e43544abb9272 0x267414f49398816 0xda41ed827b1516 0x2afe4c8855e957b) (w 0x1aa2550c0ff1541 0x26c427146a98f0a 0x1812560c4cd0bfa 0x243452f4ac38756))) (q (q (w 0x2b1e0f68a06958b 0x2a62564c94d0bf9 0x1e343324acb8b6e 0x1aaa386c0a30e1a) (w 0x145430346518ca2 0x17fc50686aa959b 0x2b3e2d18602941b 0x2b1a568c5710b15)) (q (w 0x199c0514ad38676 0x2b5619d8a068ccf 0x1a0232ac6550d0d 0x279c34246878f0a) (w 0x2b6639c89b895af 0x1d1a340c6810f0a 0x280630e87479402 0x15f256dc1e70abd))))))) (q (q (q (q (q (q (w 0x1af40514add8e8e 0xd2c0594347868e 0x4ac1cf46bd86a6 0x2b864c685dc95bf) (w 0x1d142be4ae38c3e 0x2b9e282860695cb 0x2ba63118a0509c5 0x1402355c9e30d55)) (q (w 0x17a427149e3824a 0x119a576c38315d7 0x10d45594aef8976 0x2bc613d829e9567) (w 0x24d2579c25313fd 0x7ea57ac129024e 0x18fc349800301e2 0x19a4332877d0f1a))) (q (q (w 0xd841bf463f8146 0x2be62f084e295ef 0x100c57dc94315bd 0x11ca57ec3db06d2) (w 0x14542d48aff80ee 0x2c0e4f5857c9603 0x2c16266843509ca 0x2c1e31187470afd)) (q (w 0x542584c5e30bce 0x272c3c14b0b820a 0x221a4e5c4bb0bfe 0xd045034b0d9226) (w 0x2c463098910961f 0xe02589c0fd0701 0x1a16342873d0d8e 0x22ec46b891d0c55)))) (q (q (q (w 0x2c561b083a0923b 0x29f2342c68502a1 0x2ad42bf4a7d8f2e 0xa8258bc57114ee) (w 0xdc41cb4b1984a6 0x2c7608286849637 0x51e1c086c1028d 0xe62385c70b0905)) (q (w 0x2bac5414b1f874e 0x1e043cb87150216 0x25ec2714b218bf6 0x1a92592c3811647) (w 0x1e2593c58f128a 0x1e6067802d02b6 0x1e520adc34f0829 0x1694302464d8c9a))) (q (q (w 0x2ca61d783988f2b 0x51e0958361028d 0x18ac314852914d9 0x1c7c37b4a6d885a) (w 0x17ca595c46109de 0x26c42704b2d8af2 0x196e3be865a9363 0x2cbe3c187850ed1)) (q (w 0x157a598c12b0299 0x18ec0014b3383aa 0x82c0d8463b8f1a 0x151c2774b35811e) (w 0x6040d54b3789a6 0x2cee165823c9673 0x2cf613082cb05dd 0x13ea59fc4350e85))))) (q (q (q (q (w 0x1ee40594b41824a 0x2d162f48a829687 0x150e2a284870a85 0x17722a2c96d15ed) (w 0x13342794b478976 0x2d2e48786249693 0x2d3631085e109c1 0x1e143cb87990e2a)) (q (w 0x18925a7c7830f02 0x36238dc71b13ce 0x3bc54249e780e2 0x2d4e38f877e96a3) (w 0x27725aac99b0c69 0x92c2a24b5786aa 0x2d6e1b0897296b3 0x2c245aec64f06fd))) (q (q (w 0x2d8629484f896bf 0x167a5b1c1d10165 0x138a5b2c4b30962 0x3bc2734b67899a) (w 0x13ea5b5c43116d3 0x137c2c04b6d8266 0x1e6431244df8bca 0x2dc63c1878516df)) (q (w 0x2dce1c186ab0535 0x26c626689b10bf5 0x29c25bac45109f1 0x10725bbc36104a6) (w 0x10a42224b798766 0x2dee04781a8888b 0x28625bec52b07a5 0x14ac5be81a90126)))) (q (q (q (w 0x2dfe1b08a8a9433 0x19aa501ca0309c5 0x1b7c051466b8ebe 0x1c5450146df87d2) (w 0x1e043c287970f32 0x235c4f64b818f06 0x114427f4b8387de 0x1f0c3e5848a970b)) (q (w 0x1f2e09a84fe8f87 0x200a4b0c10b12c1 0x2e042fd4b879642 0x1e143cc8b0c9703) (w 0x28523c1c5fb0f06 0x2e260828b0d84a6 0xff605480a707f9 0x1a4e332878d0d25))) (q (q (w 0x1f3a0fbc0a303ee 0x2e2e27184cd09fe 0x18e2349c6930145 0x2e3e2ed8b8d8b7e) (w 0x18da5c8c4df09c1 0x4145414b9387de 0x2e5e12987e4972b 0x2d0a5ccc07702dd)) (q (w 0x12841794b4390f6 0x2bac1c04b9b893e 0x1e5c364871515d7 0x1b263c587810dde) (w 0x1dca38ac96d12b5 0x6041e947738f42 0x2e7e2f3857e973b 0x1b524f2c0d313c9)))))) (q (q (q (q (q (w 0x25341ce46d58f42 0xf1c37786da929b 0x1b6e48981710f3e 0x2e863c3892d0b09) (w 0x3625d1c5bf0b19 0x10d42314ba582c2 0x2e9e16882ee88c7 0x28a31ec63d0005)) (q (w 0x114457f466b8cd6 0x133409584f095ff 0x2eae2b8858c9753 0x29aa4c2c04d1309) (w 0x12c03c41a18342 0xb3e18d82ce80f3 0x4e203ec04b00f9 0x10ac22a4139809a))) (q (q (w 0x114e215845288ab 0x15ea22bc42b08ad 0x12cc2e7457b885e 0x172e25985ca8b9f) (w 0x1102221c4290885 0x10b426e44418852 0xa46027829089bb 0x1732146c04f0519)) (q (w 0x13c14745cd8966 0x4de0268136851f 0x132209dc04d0275 0x12bc26344c9895e) (w 0x1ee025807a895f 0x2982263c3731421 0x1140984a118966 0x130e25384c28263)))) (q (q (q (w 0x1132225c0490895 0x124227444d8092 0x1860218060889f 0x192031c04300c5) (w 0x12ac2a740658086 0x1536255854c8a9f 0x171a2a8c4ab0aa1 0x11c14145c7895a)) (q (w 0x27f61db89fc8507 0x2962509c3731425 0x14245294a598856 0x29861db89aa94a7) (w 0x27324bcc04312f1 0x2c451349cd93ea 0x27d62598a548163 0x2bd2513c0a7150d))) (q (q (w 0x122450c4a55808a 0x192632480029433 0xa321c6430005 0x19a405140038c8e) (w 0x199633280a28c8f 0x382051c66d0145 0x1a6411740e18ce2 0x19b634d822e8cd3)) (q (w 0x120a117c697045d 0x1d5c2da44838e12 0x16d63aa85b48ce3 0x17aa34bc7750bd5) (w 0x1dec2f546998eee 0x17ae3bc85ea8d37 0x38230cc7910c31 0x1e8411740e18f42))))) (q (q (q (q (w 0x16d63d085b4845f 0x1d4237ec76d0df9 0x1db43b547098eda 0x19b63b6866c8ea3) (w 0x1bfa338c76d0ce1 0x1cf439246ff8e7a 0x1b5e3cb86d68e4b 0x1a5a334c7970cd1)) (q (w 0x1e1437d46978f2e 0x1a663c286988df7 0x1aba35dc6ef0d75 0x1e3439446af8dde) (w 0x1ca63c687588ddf 0x1982332c78d0cc9 0x1e3c31e46618f1e 0x1c0e3c787028c7b))) (q (q (w 0x19ca379c77d0de5 0x1df433c46738efa 0x190e3af86428cf3 0x28a001c7310005) (w 0x1cc424140a38e62 0x1976370865c8907 0x1922350c6e10d41 0x10bc00b46498dc2)) (q (w 0x10a62148016885f 0x5a242c485002d 0x107c00b442d885a 0x10ae2158016883f) (w 0x5a244c489002d 0x228c00b46e18f7e 0x1cf645080168e63 0x5a3aac847002d)))) (q (q (q (w 0x22ec00b47579056 0x1d7e40680168eb3 0x5a3b5c8af002d 0x217400b476d914e) (w 0x1dde44580168eeb 0x5a3bcc8b3002d 0x22dc00b477b8fe2 0x5e45580168efb)) (q (w 0x122a009c0130915 0x54245400b8016 0x112e211844a802b 0x113a226c4230899) (w 0x12a422544238846 0x1136254844c8897 0x1152211c4a90845 0x12c4229444f8962))) (q (q (w 0x1156258845688a7 0x10aa20fc7c1083d 0x104370442b80a2 0x122e3e4873088af) (w 0x1cf2258c4b114b1 0x1ec43aa46e18f8e 0x1cf63d687568e63 0x1d7a3aac7e10eb1)) (q (w 0x1f543b547578f52 0x1d7e3e7876c8eb3 0x1dda3b5c7b50ee9 0x1f643bc476d8f7a) (w 0x1dde3d2877a8eeb 0x5a3bcc7dd0ef9 0x2ac05840178fa6 0x1dee3098a568163)))))))) (q (q (q (q (q (q (q (w 0xf5a0c4c1890911 0x1df6244818906f2 0x20023c2c361073d 0xddc1eb478d84a6) (w 0xf523bec52b0efa 0x1e3e4f680b302fa 0x1e3a3c8c5730ee5 0x19021a5c34b06a6)) (q (w 0x12223cbc36506ce 0x1b323d0c37906ee 0x1e141c087a99212 0xecc20947bf86c2) (w 0x122c49a47d3869e 0x192c399448b883e 0x232c3e889348fe3 0x23c177480d9152))) (q (q (w 0x734075813a9057 0x21761d58392908f 0x222e1b482790739 0x26e2450c24f0541) (w 0xcec2ee48a383da 0x22ae1278a5e914f 0x22be254866f0845 0x2272459c3370bb9)) (q (w 0xeac30348b78756 0x13a252bc86d1177 0x93c58b4a59886e 0x2a1e13b8a5494d7) (w 0x2bd600a80130ee9 0x2b7a445c3e51115 0x18d44374bad932a 0x2a1e13c8a86975f)))) (q (q (q (w 0x2ec600a80130ead 0x2ece00a801310e9 0x23125dac45108dd 0x2a825dbc8df0a12) (w 0x1012340c1e70d02 0x8fc48c4aa18666 0x2ee61dd86069233 0x11442cc85ed09f1)) (q (w 0x4c00a87309777 0x2efe0f989b8977b 0xb025e0c73b1371 0x2f0e2d980030d6a) (w 0xe4a5e2c4b9132d 0x5c5e3c375022a 0x2f2e08e81b09793 0x102a5e6c3730ef1))) (q (q (w 0x119a5e7c1f30682 0x14243014abb9576 0x23145e9c5a317a3 0x10125eac8df11d6) (w 0x4141c04bd78682 0x47408a877497b3 0x6c4176862e97b7 0x4c005876c97bb)) (q (w 0x2c3b54bdf802a 0x138a5f0c0150026 0x2c5de4be389a2 0x2f962828566977b) (w 0xb725f3c5c70bb1 0x3825f4c3350102 0xa72070c4d1024e 0x16452a4beb80aa))))) (q (q (q (q (w 0xa825f6c1510296 0x7c40a84bef80be 0x1ea41c14bf180b2 0x2bd60058af48f53) (w 0x2fce20e83531441 0x2eca5fac5a30b35 0x10d45554bb38016 0x2fe62b8858e97ef)) (q (w 0x2c8a5fdc6fb0ed1 0x9ec5fc4bfd899a 0x191c379844c97f3 0x9ec02f805917ff) (w 0x13cc0a683e707ca 0x1c7c5488adf0742 0xda435f86c71282 0x247c2714c018256))) (q (q (w 0x182a601c4cd0d9a 0x301e2848c058b46 0x1602604c5bf0ba9 0xc542e64c0b886a) (w 0xcdc25d89da981b 0x3e4086891693b7 0x167418f85ce981f 0x1cec5df45cf8b32)) (q (w 0x3fc2714bbf8dd6 0x304e39d876e9823 0x1dba60ac9d90ba9 0x1dbe25d85db1782) (w 0xd040f98bbf0815 0x7cc0f288169783 0x30662df8630982f 0x93c2bf4c1b8baa)))) (q (q (q (w 0x218e4318be0983b 0x15fa5f0c9eb0afd 0x24b42c04c1f925a 0x275c37c4c218e32) (w 0x309638486c49847 0x18ca613c9b5080d 0x10c0a64c299812 0x2c5d84c2b808a)) (q (w 0x22342d188969763 0x15fc5588571185b 0x22464488bde985f 0x2f7e2d185711101) (w 0x25741c185e90e0d 0x16043a587491306 0x2e361ec8b8c9863 0xd6a619c4050baa))) (q (q (w 0x166a61ac0af014e 0x15fc14d856f04ea 0x30e626784e2986f 0x15fa61dc1250295) (w 0x11442d04c3d8ae6 0x31061b18bd8987f 0x1032602c50f1809 0x2efe1a081f3177e)) (q (w 0x1cf2621c25317ed 0x311600580150026 0x3112623c26d0731 0x10ec38148319062) (w 0x1dca622cc3d0b0a 0xdbc121857509be 0x109421387729893 0x7ee34981fa9897)))))) (q (q (q (q (q (w 0x31360ee81c30295 0x313e19f81ef0815 0x31460ee83df080d 0x314e212842109c9) (w 0x19ac3978b670a99 0x9dc334454d9872 0x3156185839c8cd3 0x315e25384ab0ab9)) (q (w 0xcbc62cc30d0ba9 0x10b421785f298b7 0x26264c485fe98bb 0x171a62fc34112d5) (w 0xf6c2024c618ec2 0x319624784e898c7 0x319e25384ad0bb5 0x156a634c3c10731))) (q (q (w 0x170c3824c6b8a92 0x31b631e86410cce 0x31be08a811d0eed 0x31c614d801f053d) (w 0x2a661328a990029 0x157a639c1ed080d 0x47443a4c7583d6 0x31e6121857e98ef)) (q (w 0x31ee19b83411085 0x306a63ec3d90c65 0xc9420c4c7f8ea2 0xf6431a88d49903) (w 0x1640f181509907 0x321e0f98406990b 0x5400580130ef1 0x1c342614c8991a6)))) (q (q (q (w 0x1c362ea85dd0616 0x322e26880f309c5 0xe7a646c75b0b8d 0x170c2ea4c8f87ce) (w 0xa84113829e9923 0x15412a82a09927 0x325e0f78646992b 0xe7a64cc129191d)) (q (w 0x93264dc39d150e 0x17042c5424d80aa 0x327e26b85f2993b 0x31e249dc93b0809) (w 0x12b42e94c798aea 0x10842704ca1894e 0x50414e4ca3884a 0x12ac2ab4ca58742))) (q (q (w 0x47400b4ca7894e 0x53a654c817022a 0x1dda655c1df0252 0x9545554cad86ea) (w 0x275c48f8caf887a 0xdd41b98c769963 0xa7a63bc3910732 0x253c4894cb38736)) (q (w 0x15d43204cb58f02 0xcbc6484cb78e0a 0x32661b48c989923 0xf1a65cc5730af9) (w 0xc0414d4cbb836a 0x32ec2034cbd8616 0x70c2ad4cbb87be 0x15cc60e4cbf836e))))) (q (q (q (q (w 0x330e26884e49983 0x25da662c94f0c49 0x1c5c2704cc786a6 0x1c5c2744cc98f32) (w 0xdd42f94ccb8f32 0xf943234ccd89b6 0x2da41cc4ccf87ce 0x16142be823f0bca)) (q (w 0x21a25b4c7170e8a 0x1072668c85f0b46 0x1bec3cc4cd386a6 0x10d425d861d08ce) (w 0x12e44cc4cd580be 0x26662ee85d50982 0x335e0b981d70325 0x157a2d7c5af0ee5))) (q (q (w 0x1dd266cc4c103e2 0x1c6266dc37506e6 0x332c30e4cdd8dfa 0x338608a839699bf) (w 0x1cc2671c11d0dc1 0x1b42672c803178e 0xcdc5714ce78e4a 0x33a6664862095c7)) (q (w 0x33ae07f81e5153d 0x33b62be85e509c1 0x25fc0a64cef886a 0x180a679c4e519e3) (w 0xc7c1464cf58a0a 0x33de2ce8599063f 0x3106620895f1225 0x332e07f8ccb1225)))) (q (q (q (w 0x1e643a2871719dd 0x257c1bf4cf98c42 0x33f61298cfb8c3e 0x162a67fc79b0c3d) (w 0x1d442ee4d018b7e 0x278625d89e09a07 0x2d9a682c6870e71 0x2fca502c621140a)) (q (w 0x31f41ce4d078756 0x342613d858d0b7e 0x177c2be8c2308cd 0x12ec02f8cd5086a) (w 0x342e4c18bd899ab 0x1c2a4c9c9930c49 0x343630e860f0c22 0x343e1b5836d0c79))) (q (q (w 0x34461278337162d 0x134e26984d5122d 0x135602a80fb02a1 0x2eda689c7090d9d) (w 0x4da5dbcb671552 0x26e44624d158392 0x4ac46f85091a2f 0x79c0a587170e72)) (q (w 0x2aa268cc71d0caa 0x34645db498f931e 0x237a5dbc8e701fe 0x52c092812b09fe) (w 0x113c554871d0caa 0x1f742d485a5118a 0x4a4337844a9a33 0x163c0a58c850256))))))) (q (q (q (q (q (q (w 0x1c744a2865511fa 0x13ea337c27b0e26 0x132c2f488df133e 0x9ec3378c1116ce) (w 0x23142d188eb0ae2 0x1f6c68c883b0d02 0x239c0f38bb711a2 0x2d040a5499f81fe)) (q (w 0x94c6184b419522 0x30c61d58ae6976f 0x15c407f866f09d1 0x2edc52b889b03ca) (w 0x15c407f88d10fb6 0x29be4978a6e8cdf 0x34662c68c1911e5 0x31f42054d1b928a))) (q (q (w 0x199a63ec5bf11e6 0x65c0de80890cc2 0x31f42c641bd8326 0x1a9435489450dce) (w 0xd0413d857114ee 0x1c4426185d698fb 0x49c4a286490eca 0x32140a588fd0b8a)) (q (w 0xf8c3334bed97da 0x29541d083a31a1e 0x194447e829f00b2 0x19f43418941128a) (w 0x90c5f6834104f6 0x1f6c0f2834118fa 0x154c07f88d1116a 0x19bc21d843d0ae2)))) (q (q (q (w 0x21b2337c50f08b2 0x24c45794bed9862 0x226c52b8c3184a6 0x15c42d6850f0cde) (w 0xa4c4cf80ff0b0e 0x295e50f83828cdf 0x94c5db85e70bca 0x31f607f84e8976f)) (q (w 0x17c5984d1d886a 0x33ac44d8bed11be 0x2edc68e871d0caa 0x23ac2d188c5086a) (w 0x19be4cf80ff0cde 0x2d9a598c12b1691 0x19fc48f8bed81fe 0x348628284fe9a3f))) (q (q (w 0x293e484891f149d 0x15f2691c26714d1 0x15c45824c15982a 0x18d40e881369a4b) (w 0x349e27c84ff09b2 0x237c4798d298a0a 0x2314475844f1a4a 0x19bc41d85a90b4a)) (q (w 0x4f43ee80ff133e 0x2b7c6738ba88cdf 0x2e761bc8b9c933f 0x1de4520c3771481) (w 0x8452b4ce7973a 0x9741c14a57803e 0x2aa44f585849a57 0x1bc42254d2d886a))))) (q (q (q (q (w 0x34c61d78d229a5f 0x2c72699c7510dd1 0x25ec1c04d3583e6 0x34e60f084069a6f) (w 0x250c4f74d3b87c6 0x1a643cc4d3d9a76 0x8e01180888d33 0x18c269fc87b1765)) (q (w 0x1bdc680c9451a02 0x2fba6a0c461110e 0x304c2ee4d438682 0x98c43a4c138abe) (w 0x2ae40a74d4584d6 0x351e02f8ab98542 0x102a54ec3b11539 0x52a4a1ca8b1286))) (q (q (w 0x23f452a4d4983ce 0x21fc67a887c9a97 0x25044a28d089a9b 0x12ec0f68c129a13) (w 0x353e69985d49827 0x354608d811310e9 0x52a6a9c4cd1205 0x7942718d5592fe)) (q (w 0x356628786029aaf 0x2eca5dbc105176d 0x2fba6adc5370a62 0x356a6aec74b0d5e) (w 0x2bda6adc62b10f6 0x2f7c43b4d5f84b2 0x24bc5efcab10afe 0x13826b0c253070e)))) (q (q (q (w 0x10d42be8d6393d6 0x29aa6b2c571099a 0x4143df4a6b8666 0x18c419085cc8f7f) (w 0x35a64438d678c6a 0x2eda6b5c95d0da1 0x2ff45794d6d886a 0x247c3904d6f820a)) (q (w 0x35ce1da86049ae3 0x215a6bacac310ad 0xedc3f58ac31ade 0x35de30283b5104a) (w 0x21f42848d6d10ed 0xed43f588251aee 0x215c3018605076e 0x10e45434d779586))) (q (q (w 0x5345f88467053a 0x1b1454886ff0ca2 0x94c25d805f0d8e 0x21e42d1887715e6) (w 0x15c4618443990e6 0x21fc21c88811863 0x10e60828d771ab6 0x21ec29a853d1765)) (q (w 0x1a044034bb38c56 0x181c28488771766 0x21fc21c88570756 0xd5420e44399ab6) (w 0x10526bdc2111af3 0x263a4eec20113ba 0x263e25d80ff03ce 0x221c510899b13b9)))))) (q (q (q (q (q (w 0x21dc4c788071af6 0x10e441285a9076a 0x356c43f887b0f72 0xfc42e644399aee) (w 0x1faa43dc6350c62 0x350221cc439154a 0x15c421a84bb0892 0x356c43f85a51102)) (q (w 0x28f428a88771aee 0x16b24eec43910fa 0x354c43e4d418b0e 0x28f428a84391aa7) (w 0x131c6a883989afb 0x94c12788571082 0x1c644968bdf047e 0x20941db8d771afa))) (q (q (w 0x22ec42b49dd93ba 0x10d428b8bb71aa3 0x221a5dbc7eb08b2 0x25a26bec5bf0c62) (w 0x247c1d08b6706be 0x16343a9874f0da6 0xeac13d812b1afa 0x22042b8887d0fd6)) (q (w 0x27745db88770b46 0x2ede6bb8d5b0872 0x35dc38c892d17bd 0x215c129810516ce) (w 0x1fac21c887d176e 0x145c3034bb793ba 0x2edc41285a9076a 0x10e46ad89dd1aee)))) (q (q (q (w 0x15fc2f38ade8873 0x105c4a089d707b2 0xa840ea86a50d4e 0x102a4eec12b1572) (w 0x2ecc4034bb783e6 0xd046ad887f1826 0x18aa5efc43910e2 0x18a42de8d77893e)) (q (w 0x35fe28a86029afb 0x3fc608897f155d 0x13346bf87eb0256 0x35a26bfcbd110fa) (w 0x2ecc4038d7f0b46 0x356c43f8bdf10ee 0x259a5d9c43910e2 0x26d41c0496786c2))) (q (q (w 0x2f7e0f6810b081a 0x249a6bfc4bb0bb5 0x360e3728d819212 0x2f626b4c7951ad1) (w 0x36161b0810517fa 0x25243f5887d10ae 0x20942d489c717a2 0x1cec2af4d879766)) (q (w 0x7cc1b08bd90d8e 0xee41d787eb10ae 0x10e44388bb3104a 0x21fc6c388770976) (w 0x2ecc4128d691ab6 0x2ece2f48c9a8873 0x160a6adc25314bd 0x13045e245838bca))))) (q (q (q (q (w 0x35a62f2858a978b 0x1bda6c3c1190725 0x3626230858b128a 0x4ea6c5c4cd09dd) (w 0x21a6c6c16f01c6 0xe426c7c6650cbe 0x92c1504d9184ce 0x36562aa85da9b27)) (q (w 0x1572365c6cb0f09 0x1e4c30e4d978976 0x10c42be4d998ee6 0x143c6cec46f1b37) (w 0x14c25a845d10ee 0x34ec332445d888e 0x1e7c12f89250d3a 0x18941a083450662))) (q (q (w 0x4146b0469d9326 0xeac41287eb10ae 0x181c30183b5076e 0x367e51f83a09ac3) (w 0x1c4c38b89410f32 0xdd413688749b43 0x3bc1c9839906e6 0x35bc42b8da109c6)) (q (w 0x9ec688812b1082 0x177c4884da1899a 0x26ae1d889aa9b47 0x119a4d6c5091359) (w 0x132c2714cdd99ba 0x369e0f3855a9b4b 0x36a61348093174d 0xc6018803d0559)))) (q (q (q (w 0x36ae01680390559 0x1b0e20386c3029d 0x36b6266810509c5 0xa6a6d7c60f0c3d) (w 0x29345004db184a6 0x2202526c2530b0a 0x16a42d288771aca 0x2f642f08b229acb)) (q (w 0x2c8e0828a3f0c42 0x1e644c1871715d5 0x2bae0828b230f3e 0x1e6453cca790af9) (w 0x240c38c8717125a 0x1892481c43508b2 0x2e7c1bf4ae195c2 0x2e7e19b8ae09647))) (q (q (w 0x265a6d9c9eb09d1 0x2caa6dac54b0a8e 0x13344814b2b886a 0x259a6dbc439110a) (w 0x36ee3a58db99306 0x1fac6db8aa310f9 0x1b144968ab09b6f 0xa6a6dec25312ce)) (q (w 0x370613d8dbf8682 0x215a6e1c91f09c1 0x36dc1d88dc59b7a 0xa541bf4db78fd6) (w 0x18443104dc7873a 0x354e2868d529b93 0x181a6e5c5a50c15 0x1e6438b83b91aa6))))))))) (q (q (q (q (q (q (q (q (w 0xee43024d5388b2 0x22146a986249b9b 0x179456e4d538872 0x10d44818add8c4a) (w 0x15f461184609b9f 0x36dc6a988249847 0x271c43b4d538fd6 0x28f26dbc7eb1aa6)) (q (w 0x354c43b8dd18a2a 0x2b3443b4dd38fd6 0x94c42b83b11aa6 0x21c41a087eb162e) (w 0x22046db88251ba6 0x374e6a988770b46 0x33f436285df183d 0x307e1b0825312ce))) (q (q (w 0x22146e989ab10ae 0x354c43b87eb0872 0x10126a9cdb7104a 0x24944c186d31b8e) (w 0x29cc43f4db786c2 0xa7c2c785dd08ba 0x194449687090ea2 0x22141a0827b1aa6)) (q (w 0x33fc539c5710872 0x177267fc439110a 0x21fc14f858f08ba 0x275c32887090ea2) (w 0x250c36686cf03e6 0x354c67f85e31516 0x11762b8834104f6 0x184402c848f132d)))) (q (q (q (w 0xa7c2be85dd0c1e 0x1944496875114e6 0x354c3db887310f2 0x10e4442834104f6) (w 0x11741f183e10ae2 0xa7c2258b2694e7 0x295431e80590de2 0x367c13d81270256)) (q (w 0xf8453986cf0f36 0x2c5c12a824308ba 0x21cc43c84590ae2 0x354c21c88850f6e) (w 0x101222ec34104f6 0x16342df863707b2 0x251444386a90dce 0x21dc02f829f0d4a))) (q (q (w 0x354c1a0827b08ba 0x35fc690887e94e7 0x4ac43e86370b7e 0x2a2c1d083d9024a) (w 0x1da44438a730bce 0xa7c35286a91282 0x117443b844f00be 0x161c6a987b90682)) (q (w 0x3c4320445d84f6 0x247c4eb8cee94e7 0x21dc5eb86e5164f 0x33fe22e88810b46) (w 0x19543578cb3029d 0x17745fd84669967 0x1c743a58cee9b8f 0x3756079814c9ba7))))) (q (q (q (q (w 0x324c64a839b0c7a 0x374c32a86af053e 0x10d46e384bf0cce 0xd0467f83e107c6) (w 0x22042d1887700be 0x1edc439887908ba 0x40c31e445d9aa6 0x374e0a68cff81e6)) (q (w 0x324c0f7839b0cce 0x19543578cb3053e 0x18f26ebc3e307c2 0x19446a18be304aa) (w 0xe6c67f814d0d06 0x17c6eb871d04ee 0x21e443987b71aa6 0x354c0818a589a87))) (q (q (w 0x376667a887e94b3 0x2a7c09581f31a99 0x35366a9805f029a 0x4fc43e89b91bb1) (w 0x35341d08d530256 0x25045488a591a1e 0x350c14f86a50d5a 0x375c39f871d08ba)) (q (w 0x21cc3db8d5300be 0x12fc5c74a5990f2 0x375c3b88a590cce 0xf641f083e3110e) (w 0x17c3db887310f2 0x26741d14a599aa6 0x10d460a4d43853e 0x16742cf856f0b7e)))) (q (q (q (w 0x350c13a827b1102 0x141443e84530256 0x17c22c87b90c06 0x29645e0887f1aa6) (w 0x2d2252ccd5308ba 0x13ca6a6c12b0892 0xd0452c4dd78bd2 0x3766687866694b3)) (q (w 0x313c2058c9503ba 0x17543b889250d5e 0x22042cf85bf0682 0xe8c13a827b04f2) (w 0x1edc439887915be 0x313e6a9812b08ba 0x1b8c6ac8bcf10fd 0x11746a98c4f1282))) (q (q (w 0x21f25e7ca5910ee 0x11745e78c4f97a2 0x21f25e7ca5910ee 0x1bac48f8b4116ce) (w 0x354c0f98bb70dca 0x2edc372891f1b4a 0x14c5784ddb9aa6 0x10c422884771102)) (q (w 0x2ecc47f84e110fa 0x157c25a8ddb0206 0x247c354873b19b2 0x1b9c37589410e3e) (w 0x7cc5db86e30dca 0x11746a9887310f2 0x2f3c2238a5910ee 0x2cc443e4af18682)))))) (q (q (q (q (q (w 0x2bc437185090e3e 0xd046ac887f176e 0x296443b845d1aa6 0x138a578cbcf088e) (w 0x343c67f8055156e 0x343255bc5e906d6 0x1b344a7864b0972 0x7cc368873b0abe)) (q (w 0x21e4368873b19b2 0x10e444287b710e6 0x356443f83e307c2 0x117452c887715e2) (w 0x32cc39f4bcf9aa6 0x7cc19f805919b2 0x21dc5788d5910fe 0x1cfe6a9845d14b2))) (q (q (w 0x117452c8c4f10ed 0x2d246b88b66989f 0x9ec13b844d19fe 0x2f3c627812b0742) (w 0x21fc0f98667156e 0x117452c88771ab2 0x192c37a88731aa6 0x2bc41f183e10e7e)) (q (w 0x21d222ec7b710f2 0x163a39fc37306ea 0x1b4c38483a10bce 0x163a52cc7270e46) (w 0x17a42f283a11a26 0x4ac2248a5909e6 0x11746b0887094b3 0x141466a887e956f)))) (q (q (q (w 0x21f421c8885156e 0x354c13d887714b2 0x49422384fc956f 0x25044a283a10b1e) (w 0x2f3e0828c3095e3 0x11744388d511aa6 0x36b46b583a09863 0x3682627c12b06c2)) (q (w 0x21f462788570756 0x9ec6188ab70a12 0x21c421c88851aa6 0x168c28b4ab788ba) (w 0x220409e86051176 0xd8442b83ab156e 0x354c275845d10e2 0x10d44b48cf29863))) (q (q (w 0x30c4602887700be 0x2adc4408d530256 0x215c1d585e906be 0x25a622e887106c2) (w 0x22145e9890310ed 0x17a44b4887d0872 0x2212481cab71102 0x21dc6a9843919aa)) (q (w 0x2b9c43f8c0712d3 0x301643e8ab71102 0x21c460283ab1b89 0x2f4c43b4c0588ba) (w 0x21f455b8881180a 0x301e14b814c980b 0x2ff438e83830caa 0x133409584e3189e))))) (q (q (q (q (w 0x354c6028903020a 0x9e413b89349863 0x21c46188d74989f 0x168c4b44c3188ba) (w 0x25a66188ab71102 0x9dc31f80fb03f5 0xe840a6814f04f2 0x18fe367868301f7)) (q (w 0x1bf4341c43508cd 0x1edc43988790c7e 0x301402f812b1206 0x30c42d188771aa6) (w 0x11744b48ab71102 0x17c21a8dc68c7f 0x30c42d188771aa6 0x2b7a659cab71102))) (q (q (w 0x1b4c6a8c14f0372 0x1a0a6b0c12b0caa 0xd0c31f8d610e02 0x301402f89031966) (w 0x30c42d188771aa6 0x21da31fcab71102 0x220461885a3086a 0xfc44b74cb3956e)) (q (w 0x1e7c6598a7892df 0x29e621c88850e96 0x19543698d6101f5 0x21e431f84bf14f2) (w 0x240c22e87b710e6 0x168c43b805f0256 0x301455b88811862 0x354207dc9691aa6)))) (q (q (q (w 0x1a9435689411522 0xed4305445d8256 0x35343ca88808c7f 0x51e082814690e7) (w 0x16a415482751b3d 0x354c0958439110a 0x240e07d8825075e 0x99c481887310ed)) (q (w 0x253c0a38857075e 0x19f433f89410e3e 0x3ec4128401029e 0x21046a9812b064a) (w 0x35944a441478676 0x1b0a439c0fb104a 0x99c63b880703ca 0x51c3df8857075e))) (q (q (w 0x3ec412833b1082 0x2f620a3cd530256 0x4ac1b081051302 0xe4c1ba8d448d87) (w 0x20941da80ef0732 0x85420e490381f6 0x33c44818b6692d3 0x21c436188571206)) (q (w 0x51e6a9812b028e 0x280a4c0c1d50839 0x21da53cc94f123e 0x26b421c88851b9e) (w 0x3ec41283af156f 0x22120a3c14710fa 0x51c42b843915d6 0x2acc43b41479aa6))))))) (q (q (q (q (q (q (w 0x20942d285a91102 0xd545aa4c0581f6 0x19f438f8d4c9863 0x240c3ca814d1102) (w 0x21dc09586c310ae 0x18fc282850f10fa 0x3ec41283b51aa6 0x20941da8ab69967)) (q (w 0x2fec2ee4ab781f6 0x21dc22484bb08ca 0x20942d285a91102 0x2adc43e860501f6) (w 0x20941da814710fe 0x359443e488181f6 0x16942d4844f1a52 0x1ee444388811966))) (q (q (w 0x3ec4128d53027a 0x51c0f989929103 0x2204438887f1aa6 0x215a0a3c439110a) (w 0x1b0e6a986c310e6 0x180c2d285a9089d 0x221c440c5051a52 0x1ee40a386c310fa)) (q (w 0x3ec4128d53027a 0x7bc22d8978828f 0x25745a4814b0e0e 0x1afc363871f1522) (w 0x2f6452b83e107c6 0x215c1b081050f7e 0x21f409584cd10e6 0x4f43dc88791102)))) (q (q (q (w 0x51c07d88251aa6 0x1ee60f9840c8d87 0x1ee4439c6c310fd 0x117c4bc4a579aa6) (w 0x2fc27083e107c6 0x40c0a085e1073e 0x29e43108a3f0abe 0x1cec361887f03e6)) (q (w 0x1bac4a0891f129e 0x21e452b86e30dca 0x3ec6a98439110a 0x1894442445f828e) (w 0x26e44bc46c38872 0x1cec69d840707c2 0x1b0c3cf879d124a 0x117c05e80fb10f2))) (q (q (w 0x51c00e8d5303e6 0x295e53c86e48d87 0x22146a981f3080e 0x23e40444ab78872) (w 0x16a443b819700ae 0x99c63b82b1100e 0x215c1d7833b1082 0x260c348873b0702)) (q (w 0x199c3cf879d0cc2 0x2adc1f083e30c4a 0xc9402988250d86 0x51c05e8d5303e6) (w 0x10e444280fb08be 0x1a72361c8790f6e 0x16a443b8b0900ae 0xcec42082670562))))) (q (q (q (q (w 0xd841b58857075e 0x1edc43c81f30d86 0x20946a98439110a 0xc940a3805301f6) (w 0x18120a3c87308be 0x2f64362892d180a 0x3ec41283b51aa6 0x10e61b0814710e2)) (q (w 0x240c60284351b65 0x215c4a485a910ee 0x20940a388710872 0xe0207dc88701f6) (w 0x51e0a08143184e 0x1e41f88291054d 0xe44594841506e6 0x1e541a78d0704ce))) (q (q (w 0x189203cc6050b52 0x179c2c644398c9a 0x14ba22fca8b04f6 0x2ec2ae417f82fe) (w 0x8345bc464d817e 0x2f405f85dc8d3b 0x2eb23dbc0650d87 0x804059487386c2)) (q (w 0x94c2c248798422 0x29c612c8a709207 0xe0255bc2490c81 0x1e5c31e80f581ea) (w 0x13925fdc24904ba 0xbf42c64c05886a 0x25b4441458d8602 0x7143234c2781f6)))) (q (q (q (w 0xbfc2af855b018a 0x5bc0e4816a98ef 0x33c61a2840c9967 0x309c1c04d5183d2) (w 0x18ca613c10b06c2 0x15fa6a9c5c907e2 0x283414d4d61921a 0x35960858386941b)) (q (w 0xe026b5c25916bd 0x260c6bac3610216 0x32de2b98cb69b3f 0x29c26d0c275054d) (w 0x35842fe4db386c2 0x17942be4dc58bce 0xe826e7c4e51b8f 0x42c5604c07980e))) (q (q (w 0x377625986309bb7 0x2c3e1837b18b9 0x9ec52c437b8026 0xdee00a837a94b3) (w 0x1d7c215804d1251 0xea44e14ddf8912 0xc7411e49c386ea 0x71c533431d8632)) (q (w 0x204e4098bb0838f 0x21ba533c37107a5 0x2aaa5d8c8c7155a 0x176c3b3891f13ae) (w 0x1e645014de1886a 0x1b1c48a8de392ba 0x5a4016816c9bcb 0x37a603d816c9bcf)))))) (q (q (q (q (q (w 0x2a2c531ca630c41 0x17442da4deb86d2 0x1dc15845d1978a 0xdd43b64bc58b52) (w 0x104c19188789bdb 0x1d243a28de29bdf 0x12742224de394be 0x37ce1358b289be3)) (q (w 0x37d607f871b09c5 0x37ca6fbc50f0c7d 0xdcc4ea4df9823a 0x37e46fdc75f13ab) (w 0x16a46fb4dfd978e 0x98c13587549bef 0x17544c6861c9bff 0x1d363a685d4931b))) (q (q (w 0x297a700c2690561 0x79c21c4e039402 0xdd408a83948873 0x247c4a78b4c9c0b) (w 0x34066808712969b 0x30c420a896f0839 0x22e04581a892df 0x33b2618c5930c61)) (q (w 0x188c3cc87170e8a 0x382625d84389c0f 0x297a705c0ff1a49 0x18c2706c25913f6) (w 0x26fc2de4e0f8b9a 0x384e39287489c23 0x10d425d8cdd1551 0x133407f8ae89c2b)))) (q (q (q (w 0x10541f888789c2f 0x384c2c04e19883a 0x386e2b884351a9a 0x157a70ec181035d) (w 0x2ac225ec4bd03ea 0xd3443c4e1f93d6 0x297a710c415082e 0x17c427c4e2384b2)) (q (w 0x389e29e862c9c4b 0x114a66eccdd09c1 0xcac2ea445380a2 0x140423584fa8657) (w 0x25146b484f288d7 0x3042ec4d698e3e 0x11246b44e298186 0xfac48083d69ad3))) (q (q (w 0x12940ce818a9203 0xb7c17183d301b2 0x234003803d005e 0x27546fc8754807b) (w 0x1d520c5c3af178e 0x38ae46b80150026 0x29c038813b02d9 0x257e4af86249c5b)) (q (w 0x37aa717c2650ea9 0x35226f5c61307b6 0x94c5254e318256 0x12dc2694a4b86c2) (w 0x1bfc27985c108c2 0x1d043a4871f1ad2 0x370c37c44d38892 0x46c13583949ad3))))) (q (q (q (q (w 0x1aae355837e9c67 0x2b7c71ac6d30d35 0x4143d483a09c6f 0x1546ec47a986c2) (w 0x112c64e4dd980b2 0x134432486f50e16 0x2c715470b899e 0x7d43234c9d91ae)) (q (w 0xf76202840d07ba 0x6ac04981810ea9 0x3ec4414e2b8362 0x113e028844e9107) (w 0x12c222ac05108a9 0xdc439f44b180a2 0x233e4678af48e7f 0x31ba425c84b1779))) (q (q (w 0x29c0584af58232 0x22be02488ae8163 0x2f125dec37519c1 0xdb40704bc58772) (w 0x2c4e1b18b1281c3 0x122a637c0091b51 0x10945d9448b88ae 0x2ece0238c4e884b)) (q (w 0x1e2627c4ab1b69 0x10c6ec4079874e 0x315e62b8c7699c3 0x31b25aacddd16a9) (w 0x319c4cc4c6d895a 0x1536255854c9333 0x1742386cc670e19 0x2a41ae45d1894e)))) (q (q (q (w 0x3cc070435786ae 0xd7612789da81c3 0x17324edc0ff1aad 0x11c3864c678152) (w 0x31de0c2852e8e1b 0x355e08584cd1649 0x1d2c27289190b01 0x30942c749198e3a)) (q (w 0x30962b8827b15e6 0xa7a6d4c6d30e95 0x98459d49399272 0x221259dc3770af2) (w 0x3bc0a28b1b1416 0x8fc1a0829f0dc6 0x1a946df825310da 0x23ac13d85711a36))) (q (q (w 0x1c2468c4a0b8b46 0x15c41b48a8b0d9e 0x6842b64d1984f6 0x28c41eb8203098a) (w 0x339c16583f707ea 0x234c5de811d0ef2 0x36d658d83710fba 0x143c6da866f1039)) (q (w 0x22141ed8d189b6b 0x93c43688531b6a 0x1afc6df8af3047e 0x9ec5058d1b0d4a) (w 0x16a4475883b0ae2 0x7745d94a0b8b46 0x29540a6814f01e6 0xa7c2338279097e)))))))) (q (q (q (q (q (q (q (w 0x17c33e86a50dee 0x194413b8c95086a 0xd0436789411a86 0x234445a805f15be) (w 0x1bde46f812b118a 0x16943928d4d11d5 0x2b7c41d86d11292 0x1ff446283db0dee)) (q (w 0x1bde1b488df153a 0xe6408e8bcd0721 0x1814337881d1c0a 0x18041c84c958756) (w 0x2ad45584d1986e2 0x17c199824f1142 0x228644d88c51076 0xebc4a48d190c0d))) (q (q (w 0x226c37b88831142 0x2a743fe85f5192a 0x98c5e38778956b 0x2ad445083af04d6) (w 0x2ad6337881d07fe 0x3466132826d0ef1 0x7bc1ec8bb31a85 0x9b455c8ce703ba)) (q (w 0x40c58d881d047e 0x33cc07780f301fe 0x20ec02f8341086a 0x133446888b51a62) (w 0x220c46f812b118a 0x228237bc5f50dee 0x1bdc4298ab51292 0x282c30146f787fe)))) (q (q (q (w 0x4946a148a18a1e 0x23ac227827b09fe 0x282c6188d269417 0x20ec02f8341132a) (w 0x1bdc67a88810a0a 0x4f43ee88a1118a 0x9e422e81fa8def 0x350c55c83690542)) (q (w 0x4ac05a888500be 0xf644cd83ef1076 0x107420b896f064a 0x19bc462881d042a) (w 0x1814287823f11be 0xeac45d8c9515ce 0x234c2a986f71136 0x11763ee88d10fb6))) (q (q (w 0x2f1c4ea8df90ef1 0x16fc31c88f28def 0x7cc5e0876f07b2 0x35b4436476f8682) (w 0x1dbc47388f308ba 0x1a4c0fc476f918a 0x15c44dd8c1c83f3 0x15e46a9828c8d27)) (q (w 0x1902450c59f0b32 0x2db2120c2510482 0x3445b1425189b2 0x12c20e84170626) (w 0x282e0c283d292df 0x2bb255ac2c905dd 0x1640a74ab9923e 0x277a5b6c1f116c7))))) (q (q (q (q (w 0x6140d64c95849e 0x346e21a8dce99cf 0xd72693c2c705dd 0xfac1ea435d886a) (w 0x37661f783d09b6b 0x28aa6eec1031961 0x1e5a515c1850f42 0xdc41c94107820e)) (q (w 0x18f41a08c709c0b 0x18a271cc4ad0cce 0xebc3ca4d779aee 0x10144da89669c77) (w 0x143428a8452936b 0xa2c415878e9c7b 0xfea11cc2310472 0x36a4545482b8696))) (q (q (w 0xc4c4154da986c2 0x38fe2db80149057 0x3c0048a2b0029 0x28ac04b80149c83) (w 0x26d2721c00f0012 0x217c4468e458682 0x39261b08ade9c8f 0x208a725c3411069)) (q (w 0x168c22a4e4d8682 0x356a22ac47708de 0x393e42c8da99b52 0x225a728cd330809) (w 0x2b142fc4e4f9c9e 0x1e2c4928bd6958b 0x6dc71c4e538bf2 0x23f413d836d0746)))) (q (q (q (w 0x25143578a8b08be 0x25ac3bf878b1282 0x216443485f90ae2 0xf6412987b310b6) (w 0x395e37684049cab 0x39561ec8e55104e 0x396641c8a151045 0xbbc72dc23f0afd)) (q (w 0x2cf41a88a249cbb 0xf6472b4a25801e 0x2cee1438b3a9cbf 0x39865eb8a7d0dc9) (w 0x23ca731cdd911e5 0x399e1798e659c7e 0xb2c7218e6505e9 0x399600780091456))) (q (q (w 0xba44798e270029 0x3c0048a2b1cca 0x28ac1658e431cce 0x2562713c00f0012) (w 0x8fc2ee82a1096a 0x15e411e495985de 0x226c729883a9ccb 0x39a65bb88589ccf)) (q (w 0x4943c24e5f9cbe 0x1dfc3f2894102ca 0x39642fd80ef020a 0x3441de8e5f1046) (w 0x8fc132832513ca 0x399c71f82f505e6 0x37642fa80091456 0x390c1fb8a2507b2)))))) (q (q (q (q (q (w 0xddc16583d11462 0x2dfa713c00f1c4e 0x1fea72cca77133a 0x18ec32b4e5f820a) (w 0x328c07c863c9ccf 0x2ed62848bb49cd7 0x1fa442f8bc110cd 0x28ac29e80149cdb)) (q (w 0x39be316800f0012 0x39c63f68d6d1119 0x39ce48f89d71721 0x16fc6bf8de10ece) (w 0x14e447384bb0c62 0xd6c053882b002a 0xd2c192823f0626 0x28ac462843505e6))) (q (q (w 0xbd4130800f0012 0x29047378e430596 0x378425280149bc3 0x3c0048a2b0886) (w 0xc4c52044439c86 0xd2c22180d706b6 0xbd4130800f05e6 0x1ff2221ce430596)) (q (w 0x2bca252c83b1ade 0x10c46f0c4e512f6 0x14540b3845501de 0x13341eb8847094a) (w 0x237c06980d101ae 0x167418a845106b6 0xddc22185a30b36 0xbcc1a582370462)))) (q (q (q (w 0x21b471388ef001e 0x984737883b04ca 0x110e72182cb05ea 0x23ac1e883d91cb1) (w 0x21b441d844308ab 0x99413083251cde 0xddc17a82f3047e 0x2902221c2cb1c86)) (q (w 0x9d44f744a587b2 0x275c2bf856f047a 0x94c35286a71282 0x8f42bc84549cdf) (w 0x1294737829b04ea 0x39be165837704a6 0x15fc73ac5e70739 0x1a94353894113ae))) (q (q (w 0x15e411e82750536 0x23fa73bcb1711d6 0x2ed423888df088e 0x109473a857d0862) (w 0xd6c05a80d101ae 0x168c11e82750622 0x95414988d10af2 0x1c7c4a083251cee)) (q (w 0x39e635389d70d4a 0xe8c687812b1a5d 0x15c413d8a8b0b1e 0x25044a28e7911d6) (w 0x116445a87db0d4a 0x34be1928e7704aa 0x352c2188bb511d5 0x1b8c49289451232))))) (q (q (q (q (w 0x237c1ad80d70806 0x2954095814305f2 0x22d446884250746 0x21b4149889b064a) (w 0x2cc248cc05900a6 0x2ed423888df088e 0x8f4188835b01ae 0x239a73cc5790b46)) (q (w 0x352c55788f308ba 0x15f42188e7911d6 0x275c3848a910e4a 0x246436686cf0da2) (w 0xa4c45a88d1044a 0x1640298e7704aa 0x1dbc6978325053e 0x11761bb886d1136))) (q (q (w 0x19540958aaf11cd 0x11dc39388df0a1e 0x34406b8e79176a 0x168c11e831106b6) (w 0x1172384c89b0af2 0x1c24475857104f6 0x226c3b783770526 0x3bc08c87fd094a)) (q (w 0xb2c737886d1636 0x127c0d6445d864a 0x20ec5168a248e13 0xddc1a582e908ba) (w 0x37c47138e3f11de 0x28ac1658e430886 0x256222ec009001e 0x2bcc36286510ea2)))) (q (q (q (w 0x226c1a088f31462 0x3bc1e8883b10da 0x28ac2218e3f0362 0x99459e800f0012) (w 0xb2c721845d05de 0x2e6c00a491986ee 0x28ac22e8919145b 0x2466165800f0012)) (q (w 0x168c46289bd1561 0x20ec44d83410b36 0x237a4dec1d507b2 0x1ff43b78d6f176a) (w 0x28c424c820b019e 0x23bc4de89f5002a 0x2cf441d8df11c4e 0x21b411b8231047e))) (q (q (w 0x390c22e82ef04ca 0x28ac2218e3f1136 0x24641e8800f0012 0xd0422a83770596) (w 0x2cf441d83771136 0xbbc132886d047e 0x38fc1658e4308ba 0x3c0048a2b0886)) (q (w 0xddc2218e3f1cc6 0x3c0048a2b0596 0x1156132886e8887 0x217c22eca011561) (w 0x166c2df898c8edf 0x171a2cdc76f0b46 0x1da41ce85d504f2 0x1d043a2875b1282))))))) (q (q (q (q (q (q (w 0x1844307857f0e06 0x12342cd85e30bbe 0x21841e8801507b2 0x8dc11f837710b6) (w 0xc942c380091456 0xb2c0078e4305e6 0x2bca2cdc44304ca 0x1eec4478889181e)) (q (w 0xf643a58e611306 0x184430783d10afe 0x1374596476f8bbe 0x2ac4218888d176a) (w 0x34406b8a010b0a 0xf641898e6106b6 0x1dbc130801107a2 0x390c179834b091a))) (q (q (w 0x8fc00780091456 0x8941bb82cb0886 0x15fa2cdce410b36 0x1294730476f8e8a) (w 0x22724dece711233 0x34b47234aaf9232 0x8fc10581b101de 0x39b442c4c0f87b2)) (q (w 0x4840d88203137a 0xfd45188a2d181e 0x4455783d107b2 0xb2c2cd82e906ee) (w 0x99400780091456 0x26f67218443047e 0x4426e83771659 0x114400780091456)))) (q (q (q (w 0x8dc4de85a30b3a 0x1b06360814a937b 0x1e644c1871715d9 0x2abe082861d0f3e) (w 0x3c43c83eb1481 0x303e5cd853e95db 0x106420e8ba513d9 0xbcc7208499174b)) (q (w 0x186c60781b10242 0xbbc1328a2b0886 0x441658e430696 0x303e576800f0012) (w 0x2bb40778a2d0361 0x3c0048a2b0696 0x231a516c2cb1c86 0x34be362892d1562))) (q (q (w 0x217c02f843519b9 0x132c69789ff0fd2 0x1f406c85f3096a 0xedc4f689f517ea) (w 0x37642bc8969120a 0x303c576823f0472 0x2cec1a582ef04ca 0xb2c721800f0012)) (q (w 0x23c211cca2d06ee 0x376411c886f142a 0xd2c1778265047e 0xddc1658e43001e) (w 0x2cec6ec883d145a 0xe7211cc3770596 0x9d420286e31282 0x2416177823d064a))))) (q (q (q (q (w 0xf64482823f16b9 0x15e4165837707a2 0x390c221882706c2 0x26f2482c2391676) (w 0x32324dec2310472 0x175431e8c3d197a 0x43407c86af13ae 0x28543c587810ed2)) (q (w 0x11da4fac5f91312 0x14fc446850f0b46 0x275c0d88ab1093e 0x3bc06980d101ae) (w 0x36c45b9835b0d4e 0x8f46f882750622 0x22644de82ef05ea 0x186c1bb822513ea))) (q (q (w 0x1eec59d85790b0e 0x241422183611112 0x28ac1658e430472 0x226223bc00f0012) (w 0xc9417789bd1696 0xb2c721844308ee 0x166a23bc9050472 0x390c16582f50462)) (q (w 0x1b9c2528bd68b37 0x11dc1b0837f122a 0x11de4828253120a 0x373a482c94d0bf5) (w 0x1a9c4a6c91f13ae 0x27d602f8435053e 0x2a405383fb1481 0xc441ad4a2d8472)))) (q (q (q (w 0x1154576c2ef047a 0x390c1658377145a 0x11dc11c8b3b0af2 0x9d451f890488ab) (w 0x1d444ac82e9047a 0x1e1c0ea86af129e 0x17ec4b5878b0f02 0x10f42c249058682)) (q (w 0x26f4435495984aa 0x1ab24dec47704ca 0x17c14f84e512ba 0x132c26e8be50ff2) (w 0x3bc0088119165a 0x484289856c8d5b 0x28b600480110342 0x2d760d8849f0029))) (q (q (w 0x2c9c3b34a2d945a 0x28b443384bb0bba 0x165c3184a2d8682 0x28b442f8cd108e2) (w 0x34c0048df10b0e 0x2eda5fac0d701a2 0xd043f988c11242 0x1ab44f084e6976f)) (q (w 0x132c13a8341086a 0x2f945db80ef165a 0x3bc0d08119176a 0x2cb458d84cb09ba) (w 0x37c423b801117ea 0x34c11e83d707ee 0x26f417780d701a2 0x28ac2218579120a)))))) (q (q (q (q (q (w 0xf445188e430012 0x3c22a83770596 0xe8c0a1829e8d5b 0x1b9436686a70816) (w 0x3bc08c87fb14f2 0x34c13a890516ba 0xbbc17a823d15da 0xb2c721837704ca)) (q (w 0x15e400780091456 0x110c1a082391676 0x27861298868937b 0xddc11e831d051d) (w 0x178c1bf428f8596 0x208c3a589831c06 0xa3c11f826514be 0x29e44f4428f906e))) (q (q (w 0x2ed441a882d0976 0x20e42f984dd17ca 0x4407781a11702 0xd2c12988588343) (w 0xe724f4c23f05de 0x25044a7861d0bc6 0x22642fc877f0f02 0x2e062528e4e96bb)) (q (w 0x9ec1b086ab1b7d 0x110c48c8b808d57 0x163c53c874e9233 0x217c28a846f088e) (w 0x48472a886b145a 0x6c405a80d101de 0xf441eb89e51462 0x30d41a082250022)))) (q (q (q (w 0x127c6f8829305de 0x390411f82f50932 0x27a4129827b0ae2 0x24644f083770886) (w 0x2451582cb1c86 0x2464129886f001e 0xc4c707882a9233 0x9941778c3507a2)) (q (w 0xb2c72183771232 0xa3a415c293001e 0xb2c59e82ef046e 0x27866c184049233) (w 0xac12f86a11a19 0x275c4a78a5f0afa 0x1a862b88829105e 0x2f942618b051065))) (q (q (w 0x77432588350e22 0x102c47e85dd03e6 0x1a84372874f0ece 0x4641c887e50782) (w 0x6c407789e11046 0x2d411b82f5093e 0xddc112835b051e 0xf6424682cb05a6)) (q (w 0x20bc48c8313064a 0x20dc2b888270f56 0x3904415891913ca 0x3c5208e430886) (w 0xbd40be8708846f 0x279411b8261144a 0x390c4158a411232 0x3904221800f0596))))) (q (q (q (q (w 0x6c40b08120846f 0xc8c3c7887901b2 0x2e6c00480111bde 0x8c472082f30932) (w 0x3c1a582ef04ca 0x4820b0c2cb1c86 0x27b410881b1174a 0x126413285cb02c2)) (q (w 0x376417982ef1736 0xddc00882370696 0x3c00482cb1c86 0x7040a541219c82) (w 0x8de22a812082c3 0x37c424f81a10361 0xc944f280d101ae 0x208c13282ef05ea))) (q (q (w 0x98600785790012 0x26f411e827516b9 0x9841ec857904ca 0xf441eb8a3107ee) (w 0x2cec11c8477046e 0xb2c7218e410242 0xddc00780091456 0x30fc42f428f8886)) (q (w 0x8c42ea8ab10b7e 0x13744eb8751047e 0x2cb43c0878705ea 0x21642fd8e4d120a) (w 0xf642bc8011051e 0xf5c51883f704c2 0x8e423b823707a2 0x390c72081211676)))) (q (q (q (w 0x3c0048a2b0596 0x2262147c44306ee 0xf64147886b137a 0xf5c51883f704c2) (w 0x8e423b823707a2 0x110c72081211676 0x2451582cb1c86 0x1ab211bc377001e)) (q (w 0x8dc2cd8261894a 0x35c447f428f8242 0x224c22384cd09c6 0x22342d18bb508e2) (w 0x3bc14787ed13ea 0xc9413a80d10762 0x8f457683911636 0x8e42bc826505de))) (q (w 0x390c6f883771676 0x166c24c80090596 0xa3e7208121046e 0x166c147826110b1) (w 0x8dc09084770472 0x46f 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14942159955973048942596),(5,119860593524869),(9,119860593524883),(10,119860593524899),(11,1008895386771816544),(17,9887797121270665052173),(24,8560176560494236450949),(30,2431064375634437656085536154981390103377748101),(48,9740061028098951421956),(49,9740205143287027277828),(50,9740205152083120300036),(60,631424683268742803478510116998),(61,900812294115631236),(62,900812294652502148),(69,5903665253400882323589),(81,14942214005766452543494),(88,102816283893919),(112,227050896171027),(122,1387137825643929619),(125,16711630906),(131,119988322805688494993874950),(144,8486430118245580431517),(152,10256777031044749778962),(155,86871620378770),(156,117657945956498),(157,117658348609682),(163,19647332203721133792616457),(173,869299194036592809),(176,10330460425648139870228),(191,990912328638914717),(196,8080516166485946712196),(197,1144051206697853085),(208,11601469546109497274423195074302562101430828460030387735101480),(222,3166811998918771684564186394409444109461798916),(227,7600855791170697257094),(251,1582186419313723367543556622385158),(252,1947304454500553425822304321011718),(253,1947304459941199242945950717706246),(257,8301962670360853979270),(259,88521357598816),(279,124825206662251983023669283),(283,7600900826617349382185),(284,69823067010600747205419165),(288,119988322805682997972582406),(294,10920688689159931633669),(296,118761685459091),(321,10847144907794660253730),(326,95668787273890),(328,126455515504802),(359,131403183644834),(395,12483649703),(398,8338788606713825362083),(399,131402915176610),(405,202317521870893),(419,1582186420220897410657437207363590),(421,510089633756252594936701231238),(427,105564995944616),(430,53331213262889),(445,981897982156161204),(494,8032626513990533241755717719015430),(510,139650796044433),(527,89070240825411),(529,179227241136199),(530,767547912445664095210085416964),(532,887298196832829572),(533,109412279795844),(534,950348591616016516),(535,1022406185653944452),(540,563003285104205849),(544,13691846853),(545,7600900826617349382268),(546,13691822212),(549,179226167279687),(550,179227241021511),(551,15436677319),(553,14362935495),(555,89070240825351),(558,68727664615460),(559,13209264933140576059433),(561,180324806475784),(565,1049456924771819670),(571,69823066983571452188663861),(577,14942340130748496445506),(578,923326993851793540),(580,986377388634980484),(581,3286111874179291240596150509764612),(599,114912656949392),(600,128107467563177),(606,1585320400047841297),(609,12396644407632368042000),(611,101167217877155),(612,123159329734800),(617,485940335538308632846791684552036758634500),(618,10330361346456203501573),(622,119861130453138),(623,195718640074773),(673,138553499295900),(674,8120606756),(678,841828244438817894113287995398),(679,1576312652513886238),(680,1576312102422495262),(701,15436898466),(705,195718640336932),(710,1612345298024538159),(727,15237560105068705497138),(730,15237560104518949814314),(739,1648378493627318318),(742,16040902830),(743,1144041864204927174),(744,4605269957576641661647759859619637851299495942),(757,1909593318791725106),(774,1121523865665216696),(780,14757953772948514619450),(797,14351864145614343290884),(798,14499438098204019703812),(799,1121523865061171369),(800,14647012050793696116740),(801,14794586003383372529668),(802,14794766178158820032578),(803,14610172612439680614406),(804,15089733908562725355524),(805,15089787958356128956422),(806,1585320401456734217),(807,20737663012),(808,3481897),(809,1932275145972940820),(810,3547417),(813,3252489),(814,3350793),(816,3219725),(818,14351918195407746891782),(819,14462598659850004201478),(820,126034132481866612399702051),(821,14794640053176776130566),(822,128451984121095870547787811),(823,9298280537558255640601),(824,15680281962287979053098),(825,3252501),(828,3252503),(832,436889298781052953),(833,180325276262408),(834,1955580069388444925960),(835,3449113),(836,3219739),(838,3416349),(839,3514653),(840,3547421),(841,66527366062121),(843,1878068121400131634),(844,1715938534814793778),(845,1945622115810689074),(846,869291496448434329),(852,3449129),(853,463906499304169508),(855,3547433),(856,3219755),(860,3481901),(861,3547437),(862,7600927850414807957638),(864,1391629878721429524),(865,24696201225),(868,25300475924),(869,2287634973514098982932),(873,3547447),(874,3383611),(875,3416379),(877,5719053679877752840242),(879,193137991266184144307630505990),(880,900808995714924616),(886,2629753),(887,3187039),(889,3252551),(891,76171513943032193944363132),(893,3449161),(894,3481929),(895,3514697),(897,14499618272979467206722),(898,14610298737421724516418),(899,1531268957846544409),(901,3991973603156940410094597346955420115467812868),(902,911152885937940018193867456528),(906,66524413337620),(907,3449173),(909,2793597),(911,3383639),(914,3514711),(916,3187055),(920,774708206148550700),(925,3514721),(926,756693807639068712),(927,99517815881786),(929,66525017178132),(930,3449189),(931,3121509),(934,24092983344),(936,3481969),(938,139648849559684),(939,729668911339962396),(940,1035916984536039526),(943,963859390498111574),(949,810737003167514676),(950,864780198695960640),(951,28253634596),(953,1860053722890649650),(954,1116981777828708472),(955,729666712316706840),(956,1134996176338190460),(957,562982392571396116),(958,8154447271713762754692),(961,139650460000377),(962,170428463489046),(966,756690502862282780),(968,1860053723494629426),(970,136904701313193),(971,14647012061241271173124),(976,986391134744920196),(980,238711673387687958),(987,13577992628136958828548),(988,1441205211434975257),(991,34088417435670),(993,14631403655),(997,972895730300870809),(1001,7121298991500185829529),(1016,12949965645805820968966),(1030,554626153516774707917492453380),(1033,119860458913820),(1048,119860459012136),(1059,14362566807),(1061,119860459044908),(1070,1121502422235496596),(1073,119860459110452),(1081,1396256078056300569),(1082,837758600931737658),(1084,7600927848764735201414),(1085,17114644673),(1088,77078208492409442245214342),(1089,12483231802),(1093,170428262113321),(1096,119860459208768),(1104,77077802695573816066187432),(1105,1585320400047841309),(1107,202315508752429),(1109,195719982325801),(1111,3763523139640452431888),(1113,202315508588585),(1115,1144051206966386752),(1117,136903694753973),(1127,136354073247864),(1146,175926223028269),(1147,1585320401255981088),(1148,193520556679200),(1149,12618969115633971109919),(1150,196819494387759),(1151,1540278906820018201),(1152,58337718294913013125521562),(1153,195717633581097),(1155,71333670855769177309012108),(1156,3416373),(1157,3088693),(1158,3088741),(1159,3121273),(1160,8389607545),(1161,25502392379),(1162,3449141),(1163,2150158270771006118228631549427716),(1165,105565935583377),(1166,17047724257),(1167,3416405),(1168,21542617108),(1169,11437949715081815638066),(1170,3547457),(1171,20669964308),(1172,120410953269398),(1173,169328750534692),(1174,3481957),(1175,2924853),(1176,20737441828),(1177,3166809274998220187732136767910572368427270148),(1178,1582191371073917402547305542893572),(1179,3166811997257155560194929251853385194191060998),(1180,19647332181198188725927944),(1181,207262304419888),(1182,66524816064544),(1183,94569275629715),(1184,3383607),(1185,31132238211056951399620640),(1186,3383655),(1187,1607841698397339686),(1188,136904768397481),(1189,869299193835290793),(1190,27984953364),(1191,3416445),(1192,563017027993190448),(1193,21542969466),(1194,563017027993190432),(1195,4612235510912603635737),(1196,23891091461),(1197,169328750534676),(1198,3514709),(1199,2531453),(1200,563017027187785757),(1201,563017027590463508),(1202,9187455939787927240776),(1203,20669964329),(1204,1013416031379914909),(1205,544971293200875552),(1206,2531449),(1207,7600927854262226182281),(1208,169328347856941),(1209,1387137825644060713),(1210,815244452293714068),(1211,8707655931444088512657),(1212,193140408490553001469529890820),(1213,2793781),(1214,3121467),(1215,2793753),(1216,106115221553185),(1217,3547445),(1218,10403119255),(1219,3088743),(1220,3448953),(1221,1585320401457127453),(1222,68727664918576),(1223,53331213131801),(1224,2892097),(1225,68723839205408),(1226,2089023),(1227,2150158270771006118235229424582662),(1228,911155002332968669580225658886),(1229,9408767325230800699526),(1230,2548009),(1231,423386197889794073),(1232,977391630326628438),(1233,833265447134494760),(1234,833265447134036008),(1235,833258850064728128),(1236,833258850064728116),(1237,1121523864054440089),(1238,1121514518205628585),(1239,833258850064269364),(1240,8120885316),(1241,58337054131054968682258568),(1242,292768064196706345),(1243,3407993),(1244,193520556646432),(1245,2924665),(1247,7121258459103539544200),(1248,8120729620),(1249,106115020038291),(1250,101167217713299),(1251,136902687924377),(1252,186922815791124),(1253,66526963638304),(1254,8560262138234951237764),(1255,1121506820281933977),(1256,17114341563),(1257,1148524020402372762),(1258,101167217844387),(1259,3416421),(1260,3023205),(1261,369330905518645270),(1262,477900468961808723203078692872),(1263,4612235483973226364940),(1265,118211594469399),(1266,927846538478362758),(1267,62870636635070971071570060),(1269,2924885),(1271,170428463489062),(1272,169881123717156),(1273,3615868112362147184660),(1275,574469467638996418572978274436),(1276,3800335553099242700820),(1277,1607814207385141268),(1278,9187491964736656031880),(1279,169328347742228),(1280,23958888570),(1281,208930027315220),(1282,68727664730132),(1283,66524815949856),(1284,8523368657784919367830),(1285,986392784549593245),(1286,544961945942671396),(1287,136902688022697),(1288,1076457628526428294),(1289,99517413482644),(1290,66524010545172),(1291,62266579594166224563601542),(1292,4482954797575102453441908524089478),(1293,102816283836479),(1294,8707705472689861066915),(1295,169880049975316),(1296,77076621928286872113643654),(1297,16980385949),(1299,76773910826512101852577937),(1300,869299194036609193),(1301,66195588485396870957416580),(1303,58337459977440638203617416),(1304,9408767324131020636294),(1305,1387141124380196884),(1306,1414197357566189594),(1307,23958519856),(1308,136902688047273),(1309,1040449725517078678),(1310,136903694753945),(1311,25502392371),(1312,104466155413667),(1313,562985691509030944),(1314,725165861937872960),(1315,1116991671687782437),(1316,196266382737444),(1317,53880633597993),(1318,68724040572969),(1319,229252738228249),(1320,188022797295638),(1321,9187518998432269516950),(1322,193138595101796555179694358532),(1323,21542969364),(1324,463918595274252313),(1325,202316649463825),(1326,202316649603089),(1327,23891599396),(1328,1121523864054538393),(1329,20871880826),(1330,120411020517574),(1331,104466155479194),(1332,102816686710948),(1333,56629211275305),(1334,16980271310),(1335,196266382622745),(1336,66524010659885),(1337,982944339723124794798035222532),(1338,1333122117302255624),(1339,1333122117772058660),(1340,27985420308),(1341,208931101057060),(1342,27985420324),(1343,20804157447),(1344,68723839295536),(1345,66524010659860),(1346,8120606740),(1347,193138594917351632440735694852),(1348,68723839295533),(1349,1396172513494843433),(1350,1387141124380270633),(1351,7464738892633390684180597363474480),(1352,3514649),(1353,3088665),(1354,544953148775776276),(1355,119859250946199),(1356,584373592600742293711931859101),(1357,1387199398496583700),(1358,136904298635417),(1359,10330505466592283009044),(1360,1441187619047579689),(1361,136903627571353),(1362,136903627645081),(1363,175926222888992),(1364,22817611796),(1365,1603468388884316180),(1366,186921876103197),(1367,563017027187671065),(1368,23891353636),(1369,23891599433),(1370,6899875013320668119180),(1371,119988322805680797674160132),(1372,1878170372961239060),(1373,1445699465750544392),(1374,3800322045598761295880),(1375,176478126473248),(1376,8120885268),(1377,136904768495797),(1378,8121016356),(1379,544988885588246557),(1380,2547833),(1381,9334975835989278490781),(1382,136902688047257),(1383,136904701575369),(1384,196819964190790),(1385,544988885588221981),(1386,66524815925280),(1387,3121433),(1388,230903951990816),(1389,1585320400517308441),(1390,8389288004),(1391,1396163717401821209),(1392,8389263408),(1393,563017028999684137),(1394,28253634628),(1395,136904298913976),(1396,68727664689172),(1397,8389042201),(1398,37554585544326720830197337870600110220),(1399,1477234008990973960),(1400,1022603762377029061290391650342),(1401,169328347783188),(1402,815240603533221912),(1403,20669964324),(1404,22818021396),(1405,1445703313302896665),(1406,3210026235240055570457),(1407,574474001664461016664517189785),(1408,9187383881097264046233),(1409,22884925508),(1411,68727664820260),(1412,8389025828),(1413,1261037034869563400),(1414,66524010586132),(1415,66524815892512),(1416,8389599291),(1417,1387141124380139545),(1418,170427859386390),(1419,56628070391844),(1420,1333094629981364232),(1421,102816485245076),(1422,238718270189019144),(1423,869294245227561108),(1424,8120606749),(1425,195733739708452),(1426,45083533918228),(1427,3416137),(1428,1121495824360308884),(1429,3468379744110322982982),(1430,127007687327907),(1431,3088753),(1432,188022327394329),(1433,193524851810384),(1434,8117346601489669456017),(1435,1540284404982276166),(1436,8117409653533988520083),(1437,1040434329870999715),(1439,66525352722452),(1440,129665264115498192266797076),(1441,837765198806908986),(1442,66526023950356),(1443,202316649668656),(1444,188022327394326),(1445,1024121),(1446,27985420356),(1447,25301065796),(1448,10000212021),(1449,3088727),(1450,140200685731974),(1451,7600927850414539522182),(1452,66524010618921),(1453,169328347815977),(1455,8389042212),(1456,995415928669397190),(1457,10330361346455935041553),(1458,127558852665510),(1459,22817726484),(1460,231459547160644),(1461,186930198388818),(1462,10330613552982870114321),(1463,3440765),(1464,3088509),(1465,16020112000496532172603412),(1466,1040450275608510665),(1467,8120606761),(1468,869291496448458905),(1469,6383294111765882896529),(1470,995415926924337330),(1471,1396172513494868009),(1473,869299743993495686),(1474,1040450275608436886),(1475,774704905935298604),(1476,66524010586137),(1477,12544758856503725711380),(1478,17113669695),(1479,1657464863356223536),(1480,1603468388884316181),(1481,140203706032315),(1482,66524010659865),(1483,756688303839027224),(1484,65289410679062857581273236),(1485,995408229403304106),(1486,104466155282579),(1487,68724845813801),(1488,25300598820),(1489,1612420065151172646),(1491,56221544649715656311455884),(1492,188022797295641),(1493,196819964190758),(1494,1396256078056275993),(1495,12752158772),(1496,1531363524705943581),(1497,193138594917351635189179219972),(1500,9187451431792065970328),(1501,8781695141207386808521),(1502,99516809453715),(1503,436889300391763993),(1504,3578997148810740047897),(1505,2251510887994791519974630409420804),(1506,9187383869000824160409),(1507,101167217746067),(1508,67706635115478962431623264),(1509,8117382631936224231557),(1510,9297974263098257735804),(1511,56628405936153),(1512,136904768676041),(1513,136904701567177),(1514,9298280477633395998792),(1515,175926223028265),(1516,169328347856921),(1517,9150400301163470823544),(1518,76472675437231183485968532),(1519,3578961113415846068253),(1520,22884925476),(1521,22817177619),(1523,111234678898645480428142638),(1524,11068249128751367168017),(1525,10920657160113913798661),(1526,186922815430681),(1527,10920801280799883427865),(1528,10330613552982870097937),(1529,77076621928286872986189958),(1531,1603468389219860500),(1532,196819494158377),(1533,983043179517860691706351165446),(1534,20737351700),(1535,252563344724350988826827685894),(1536,6267479993881059077077849547636742),(1537,20871569428),(1538,186922480246804),(1539,767607451009167869778006818836),(1540,24698019888),(1541,195719647010852),(1542,16040902833),(1544,186922479886361),(1545,436889300391821341),(1546,60479716753456),(1547,1008892082800304153),(1548,2089071),(1549,24698150960),(1550,195719646781481),(1551,8389042217),(1552,187473309761572),(1553,441396748846940228),(1554,463909248083238932),(1555,102258474131485),(1556,202327253827632),(1557,153933305774087),(1558,9187527992980495990848),(1559,13135203304894406066212),(1560,140203370799303),(1561,1657500601846079536),(1562,105564995911839),(1563,881502777263537379483215798308),(1564,22817759252),(1565,1261090910939324436),(1566,23891632164),(1568,68723436593177),(1569,13135613044490238238740),(1570,14500744172886309748772),(1571,828761848849531013),(1572,124834725506462536373133333),(1573,227057338966066),(1574,10330604558978157584404),(1575,2150175607069896720337866078683142),(1576,1441187618846138393),(1577,22817562644),(1578,1396176911541354543),(1579,119696643086559981580058630),(1580,202314367762479),(1581,202314367754281),(1582,801729803912790148),(1583,544971293200818208),(1584,1819515279467397166),(1585,175926223003696),(1586,186922413170708),(1587,16040902801),(1588,74960485181075215837495444),(1589,1585320401255530527),(1590,18444864046566870888793636277804122116),(1591,56221544649715656646959237),(1592,1333091880732508165),(1593,1441205211435089949),(1594,1585320400517308433),(1595,990912328639144093),(1596,23891091491),(1597,105564659392553),(1598,186921540362265),(1599,28523356208),(1600,106115624075313),(1601,647231),(1602,10330361344806667583505),(1603,1441205211435089945),(1604,138553096503420),(1605,22817218579),(1607,1396148323433570326),(1608,202317320544297),(1609,1333091880732483592),(1610,4612235483973226405900),(1611,980472087565787576298069237766),(1612,170428261982233),(1613,6287740115727709995855576563843076),(1614,17047437516),(1615,124259512541362),(1616,3014735),(1617,2785347),(1618,767612286712446328845199679509),(1619,23623114831),(1620,8264956585624875040796),(1621,1261061224058265608),(1622,6678527588086800482328),(1623,1603468387072245765),(1624,229250926018565),(1625,7969822189595405746312),(1626,25301065787),(1627,245139331487481008941919420420),(1628,23891632196),(1629,96725650673923516201844767),(1631,193520556302359),(1632,195720250761257),(1633,186921540288531),(1634,3416189),(1635,8707732492637753811089),(1636,25569148996),(1637,562987340776316953),(1638,124259512262803),(1639,14610172621787475607558),(1640,9187527986383426224180),(1641,869295894763405457),(1642,563003284634542105),(1643,10478016363289416769556),(1644,193520556253201),(1645,1116992225403764856),(1646,369339154808995848),(1647,68727664574484),(1648,193138595286318047908881178633),(1649,60452969431755602890211400),(1650,55617266198335830102474780),(1651,8117553783565672751244),(1652,68727664689220),(1653,10330505479787026554905),(1654,23893540932),(1655,23893540937),(1656,175926222782481),(1657,3025572286608399564808),(1658,136904768757975),(1659,8560329705973257404578),(1660,8389607497),(1661,563017027187785764),(1662,563017027187785769),(1663,14499438098204489588742),(1664,1535867667578896454),(1665,28521922608),(1666,2892057),(1667,631424683268742803478510043270),(1668,15238159079420495020073),(1669,238047824592921),(1671,1769950940862922756),(1672,6912581673),(1673,2941239),(1674,88520887820434),(1675,12987642844957106774048),(1676,9297974259800998035580),(1677,195735887355924),(1678,186921875906585),(1679,154487222411289),(1680,1121520016703406230),(1681,842274297536159913),(1682,56630687899668),(1683,6494042138999314997388),(1684,9408960997608574730392),(1685,1387137825643855877),(1686,4899242004),(1688,1121499123700572329),(1689,3023169),(1690,3578961113415845879816),(1691,187470289715220),(1692,1441205211435089951),(1693,175928370536479),(1694,3578961118363849637919),(1695,119860459159610),(1696,128106527785063),(1697,2287612460464636870664),(1698,6863004039872313966650),(1699,22064667280065436634521622),(1700,10330613546385800347668),(1701,59485042142223985623039405525993390084),(1702,1540287703248609305),(1703,21542846512),(1704,175926222757905),(1705,140203236270255),(1706,1535745066797285396),(1707,47832312987677),(1708,136904768757961),(1709,195719982391337),(1710,13171304057792448725017),(1711,20669964333),(1712,25300844580),(1713,23958536260),(1714,169328347742237),(1715,2089190),(1716,22079488068),(1717,8389042221),(1718,40135731519513),(1719,47832312913945),(1721,136904768495785),(1722,20669964317),(1723,2072781),(1724,869295894494970001),(1725,869295894494945425),(1726,2072748),(1727,1657385142522028080),(1728,27984830484),(1729,21542379540),(1730,5838905369),(1731,828761849185149081),(1732,33249260510078235318992964),(1733,188022797295686),(1734,534854781291756143354450206856),(1735,1582216129874555527191914881269764),(1736,828761849185280169),(1737,10920711208807604494344),(1738,13577299087541930426401),(1739,1585320401457192992),(1740,563017030207946802),(1741,23892369506),(1742,107602367876001075775471714),(1743,29058572317),(1744,6789194545579271716903),(1745,8389599331),(1746,22818742292),(1747,1585320401456832537),(1748,56629010014249),(1749,8560118005452541960325),(1750,186922815627289),(1751,25502392427),(1752,1333094629981364262),(1753,8120606765),(1754,869297544165146778),(1755,1950094376940511273),(1756,29058572329),(1757,23958298665),(1758,4899381289),(1759,1333101226581344292),(1760,1333122118912909348),(1761,27985068100),(1762,8120590372),(1763,23891435588),(1764,25502392411),(1765,1121523315305283753),(1766,136904768299161),(1767,195735887314964),(1768,136902688120985),(1769,973105498120805273975304290310),(1770,1261021641035636744),(1771,1540278906014556182),(1772,1148524020402372778),(1773,66526292385821),(1774,229250926059525),(1775,986377388634964054),(1776,369332556396830740),(1777,68726389243924),(1778,20737662996),(1779,7969822190145161576581),(1780,4381495706021261492624337459609732),(1781,563006582632701993),(1782,7084364974254185283648),(1784,15906414724),(1785,1121495824360177797),(1786,68724979900441),(1787,1121520015763841193),(1788,1121495824360251525),(1789,64684320566446237047357526),(1790,75263528306236062394720342),(1791,1144013822497169554),(1792,70124486732196270763475077),(1793,68727664861220),(1794,102816686710932),(1795,8389607492),(1796,563003284634443801),(1797,463918595274154009),(1798,463899902033109012),(1799,17114644654),(1800,71636381953043097325977736),(1801,2924887),(1802,53331213058056),(1803,563017029469315097),(1804,77076621928286873187491974),(1805,463918595274211353),(1806,8117409651884117090444),(1807,22884720676),(1808,62266801009150949997125766),(1809,195719982391341),(1810,118761685827763),(1812,202317521756177),(1813,628940037776913479627451900052),(1814,534854781291796676850608128145),(1815,9371761236095836242052),(1816,10330613578271906013204),(1817,6789217068525546578053),(1818,1400686560898859058),(1819,36875853451942888619786265),(1820,3300661385720894557377733858723345749516615686),(1821,136904701288617),(1822,136903761911961),(1823,9335119974269313196195),(1824,7600977395508267212957),(1825,7600900826617349382285),(1826,35738289086505),(1828,1396163717401845785),(1829,1008898681950707761),(1830,810740296265924657),(1832,202864257908784),(1833,66524816064553),(1835,66524816064560),(1836,3800308531501344301092),(1837,23892107362),(1838,13134874509134783414370),(1839,1116976278525091861),(1840,562985691710300196),(1842,8523197496257114570915),(1843,9777071615334374490116),(1844,864790092622331945),(1845,118789505801816912267624452),(1849,229252738088981),(1850,170430946590758)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2189202,get4 s2189202 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2189202 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6b42bc83770341 0x2bb461a80d101a6 0xc946f8849f0932 0x99417782f51636) (w 0x8e423b82371046 0x390409085791676 0x28ac1658e430886 0x4861bb800f0012)) (q (w 0x174a0d0c3af13a9 0x2ac43a287690976 0xddc53685f2846f 0x361446f42398af2) (w 0xddc2f9860309ee 0xee411c886d0ffa 0x2d942ce8795075e 0x8e62bc82870b4a))) (q (q (w 0x1d2c130c9831abd 0x484429828f9c46 0x23ac0d0886d11a6 0x35dc64e42398472) (w 0x12cc31888d68647 0x11de29a801488ab 0x129622a8d770c56 0x12ec51b42398472)) (q (w 0x13de4dd8e228967 0x11da2cdc3a713a9 0x24bc49544778a7a 0xdb409383a08b97) (w 0x1ab61d583908d43 0x1c26199824b05ad 0x15c422489471565 0x20ae129829c8f1f)))) (q (q (q (w 0x20de21a8ba10bf9 0xe8a469c267163d 0x7d432548d784f6 0x246619987b8920b) (w 0x191a497c33314ed 0x31ca4a3c0630cb6 0x34cc2ed49bd87b6 0x27a62ba822e93c3)) (q (w 0x33a24f6c1190731 0x46c1cc49f5886a 0x28ae32d8062944b 0xe1a2a6ccff0a99) (w 0x24041e94107820e 0x28b65d983a09203 0x24d251bc093035d 0x67c17a4935844e))) (q (q (w 0xc34f825e833f 0x1a7e09587be84bf 0x2892536c1370a01 0x8343e94aed84d6) (w 0x2c1632486f48fa7 0x33c259ec4c118e9 0x10c42384b5d83ea 0x2e060f98ad496cb)) (q (w 0x174a4f0c9e10815 0x1c1a5d0cab313b2 0x135c63b4707886a 0x20b25dac533174b) (w 0x15f25dbc5a50b46 0x14d464e4be5925a 0x14c44094bf59aee 0x2e6c01c81b0981f))))) (q (q (q (q (w 0x63261fc09705de 0x31d60d481b10a56 0x212a646cbf50c55 0x24c41bf4cbd8a6a) (w 0x33a62988c9c9263 0x11541014cf18a6e 0x2ce22a80b28407 0x285a510c4551441)) (q (w 0x11544cd4a1788aa 0x28c622a8a309337 0x524f2c45513c9 0x11541a5401588aa) (w 0x1af622a86bc8697 0x2a009c4550025 0x115454c400b88aa 0x341e22a8d069533))) (q (q (w 0x21e25f9c45517e5 0x115403c487988aa 0xdee22a837a80f3 0x71a686c4551c41) (w 0x115422141c788aa 0x34be22a8e188887 0x2d5a699c4551c7d 0x11544b74b5788aa)) (q (w 0x48622a812092df 0x154222ac45508ed 0x543af44778e66 0x100e4ca84029ae3) (w 0x23026f7c33b0f71 0x18ac4624e199ada 0x389e29a88309c43 0x20f2471cab311c5)))) (q (q (q (w 0x20d271fc8c70b52 0x319c0594e199c32 0x390600a86e098cf 0x390e29e8535119d) (w 0x5400b4e479036 0x35c2727c0130016 0x18aa6b8c00b0026 0x278c0a54e558a6a)) (q (w 0x39b62db88ce9cc7 0x39be2d285a9089d 0x2ca738c3411afd 0x168c6ac4e7780e6) (w 0x1bbe377865e9cf3 0x39ee08b81110ee9 0x200256cc71715b1 0x10d44244e279c4e))) (q (q (w 0x39fe6bb837a9cfb 0x2ca50cca1918ed 0xcc42024e818416 0x1c40594e8387c2) (w 0x3a160b4816f026a 0x220a743c0130eed 0x10d46114e8987b6 0x176660c85d89847)) (q (w 0x206c745ce430c55 0x3a3e1db86049d1b 0x3a4610b82050165 0xb72749c49b0a7d) (w 0x2e346bf4085810a 0x35fe29e800a971b 0x3a5629a853d1121 0x547434e979012)))))) (q (q (q (q (q (w 0x2440d84e878016 0x16dc17b4e998a7a 0x3a760c080ec9d37 0x3a7e131826b0ee9) (w 0x3a86132826d0ea9 0x6c401f853d0881 0x44408b87789d47 0x44c08d87749d4b)) (q (w 0x1ee017807a9d4f 0x3aa605381cb02ca 0x247c755cb911551 0x94c756c43513ae) (w 0x3ac612186409d5f 0x1f32083c10706fd 0x3ace02280491692 0x41a5ffc4a917fd))) (q (q (w 0x7a432342418482 0x45c3b54eb583b2 0x3ae60858b669d6f 0x3aee089811b18b9) (w 0x5a75ec3330819 0x73c0d44ebf84da 0x14d40d54ec198ea 0x6045bd80b29d87)) (q (w 0x12c73b4b7b801a 0x3b1605d81f89cef 0xa826bfc5351afd 0x178c502464d8c9a) (w 0x393a763c10b1aae 0x358c2c04ec98a6a 0x17ea765c571086a 0x3b365288b5396a6)))) (q (q (q (w 0x592740c1ff1d01 0x2ca767c0710416 0x1cec3c44ed183fe 0x98c135876c9da7) (w 0x3b5e08880169dab 0x3b5a767cecf1da1 0x9ac00b4ed1822e 0x2b645564ed784c6)) (q (w 0x3b66711885495b3 0x191a5a7cb4f0bed 0x3142ae4edb867e 0xcd619a864c9dbb) (w 0x3d6120836701e9 0x90619f81f5140d 0x19362f185df1261 0x5aa2f5c66d0bd5))) (q (q (w 0x7b456c466d8096 0x2b6612c83869263 0x3a7276fc5890bb5 0x10f40314e9d89b2) (w 0x14ac7494ee18cb6 0x24c0d881a9007e 0x3b8e21e85809d27 0xa0a751c0931d45)) (q (w 0x30476e4ee58616 0x1c642ef8be49dbb 0x4c00586e097cb 0x3ba61b885f29dcf) (w 0xc7a775c0c303f1 0x8c62ce85990462 0x26c218fc1851d85 0x358c48145998876))))) (q (q (q (q (w 0xfee0e583fa9d87 0x3a72582cb050899 0x358274ec3790266 0x7844824d618bbe) (w 0xcfc0f4840a920b 0xdc475d8392867f 0x3a760888e9c9d77 0xe5a51bc117146d)) (q (w 0x31c40314eed84da 0x3b8e12a8ee298e3 0x101a777c3390815 0x3bc60858d839b06) (w 0x32da50ec2651439 0x137c27086970876 0x94c57980f9021a 0x137e4eb891f06c2))) (q (q (w 0x2c92779c27b1755 0xec47024b2589a2 0x14d40094ef58232 0x6a40d580971def) (w 0x2e741eb82c907f6 0xfee08883790302 0xe4a4d5c5a31355 0x361a77cc1190762)) (q (w 0x10f46f04efb86e2 0xec43034de1821a 0x311e08d8c469dfb 0x3bfe218806d007d) (w 0x4c25f1c0f917c5 0x1182780c4cd09a2 0x2eca6b4c4351ad2 0x3afc1cc4f0386da)))) (q (q (q (w 0x1e5c122837e9d7f 0x3c161a48ab48f2f 0x26b41a48e9b0881 0xfc105813b0166) (w 0x24c659816f02d6 0x3a6e1dc806b022e 0x13f2783c2870b39 0x136409986091cde)) (q (w 0x12cc5584f098772 0x964785c33b0967 0x3c3e13482aa9e1b 0x3b3c22083491595) (w 0x3e4661444182c6 0x142208ea29597 0x9a40358093007e 0x330e1d68d868883))) (q (q (w 0x361e4dc89910811 0xe641c983751d3d 0x1db2767c9d51d4e 0x2bb64ea89c515da) (w 0x157a788c10d1a55 0x3c4e0fa840b018a 0x13a2592c0f91649 0x43421e8f1112f6)) (q (w 0x1ac1348ea29e2b 0x10f450f8f109d47 0x89c1414a1f821a 0x61429a8a369e2f) (w 0x110608b8440946f 0x13e274dc2691d35 0x186c2218e9b085a 0x39bc27f804d1e12))))))) (q (q (q (q (q (q (w 0x37ca304c3b90c12 0x12ec4534df38236 0x3a8c0ac8440914f 0x3bc1cc4159822e) (w 0x1c5c2c184e08883 0x2fec08345838e8a 0x206a083c6670c8e 0x14540ac4bfb927a)) (q (w 0x3a8e4e280169d37 0x37ce1dc81a11be6 0x3c261ba81130729 0x41a78cced70731) (w 0x101c74180c103b2 0x1bc42264f1b880a 0x103407a8eda9e3b 0x18b276dc9251306))) (q (q (w 0x3c8629e8f1f8b6e 0x28de3aa8a37193a 0x27bc06082fd1269 0x281a49ac405080e) (w 0x18f433381f50672 0x10fc01f4f23848a 0x110c51b443f80ee 0x221c5ce8f2310aa)) (q (w 0x24d41ec83e107b6 0x34ec57b810d01f2 0x250449289831506 0x17ec40f877f0f16) (w 0x235445c87df1642 0x227447483610c36 0x10d47614a3791e2 0x231c41e84cd1e4b)))) (q (q (q (w 0x143428a815911c2 0xa6c02e8bb282b3 0x94c75786a70542 0x3c7678e8b4880bb) (w 0x172793ce451079 0x25746f084351596 0x22e419989730d8e 0x1334463836111aa)) (q (w 0x1d5202ec83d11c2 0x17442a844302b2 0xf8c1ed8887173a 0x145430d8f2707b2) (w 0x14344708d57103e 0x3c34463405d86c2 0x8e43aa41598a2a 0x138211cc61b07f6))) (q (q (w 0x378657b86c712ba 0x35a626684491ad1 0x15e47834f0d8976 0x3b942ed4f078b4a) (w 0x1ba44a0875113de 0x199a772c4050dc6 0xcc41a282831a7a 0x18f435183db1dca)) (q (w 0x3c1c3aa80db0006 0x37841248d6911da 0x287c21a8239110e 0x12ec0ac88551d36) (w 0x355c40f805d0526 0x38f447088c7099a 0x22e43ef850d0a2a 0x17644e836111aa))))) (q (q (q (q (w 0x330438486b50589 0x3a0c13b80a307b6 0x36c45ae88f51a76 0x194419988d50fbe) (w 0x1b9c362892d0d72 0x21541b08973122a 0x56641e889d11d2 0x642e38e7100c5)) (q (w 0x28c3aa86570ec2 0x2d741fd84430cca 0x221c6e08b19187a 0x194449687510dce) (w 0x24541f183e107b6 0x259c12989b50d8a 0x23543ef813d0682 0x2f7a11cc89d0c36))) (q (q (w 0x56411c881f0682 0x22741b088e9107a 0x8e64f88af682b3 0x1d444f78edf08c1) (w 0x1b9c37489410df6 0x34ea1fdc4050dc6 0x196432380611576 0x2b2a221c6410c7a)) (q (w 0x110a384c0f91a6e 0x110e25d8331068a 0x207c1ed8609110d 0x23842218bdf07f6) (w 0x97438482491e1a 0x15c414788550472 0x38fc47684bb086a 0xa4c1dc860b1b96)))) (q (q (q (w 0x1f7c09e805d02b2 0xd8447488d51172 0x1d5202eca37113a 0x8a0acc1130236) (w 0x15040ca8193091a 0xdc45338b7d02e2 0x18ac33388870cc2 0x101c19683d907b6)) (q (w 0x207c0f68ebd140e 0x1a441208d3b191a 0x1f7c2fd878b124a 0x23a402e886f11aa) (w 0x8e41e889d11e2 0x27146ff8a250ea9 0x8c120c3ad13aa 0x231a011c05d10de))) (q (q (w 0x494785816b0a2a 0x1b8c1fdc941073e 0x9b401788551542 0xdcc11f83db0eaa) (w 0x3be41cc888706be 0xec44e281191dea 0x1b8c1fd88548887 0x1d54639802f04da)) (q (w 0x221c1af837307b6 0xe647028393047e 0x110c40f83b1138a 0x231c4d588ec87f7) (w 0x1aa45548a770c13 0x103437286e7123e 0xe4442a823f0666 0x46c3aa8373098e)))))) (q (q (q (q (q (w 0x207c0f683fb01de 0xfee1d889c50886 0x8c1fd82411079 0x2274474805d10de) (w 0x1765a588f28047 0x37449a43fb8046 0x25c2221c0270f0a 0x315c206476192be)) (q (w 0x19041f0864703ea 0x2bdc49382490886 0x1e744a089830e76 0x34ec31287930f3e) (w 0x2c9446a88b90fbe 0x1b9247ac3611e2a 0x227447a8935998a 0x23d601188f311d2))) (q (q (w 0x207c4b9c1ed154d 0x3a824dac8871dea 0x38ba4f8c9ed138a 0x27141c983910236) (w 0x31cc1ed888706e2 0x160a4f8c9f1103e 0xb5406f8641087a 0xf1c19486470572)) (q (w 0x2a041cf8f13078a 0x34ec1ed861306d2 0x1f7c4f88855136a 0x25041d888d51172) (w 0x1e7c49287930daa 0x18943ce873b0f32 0xfec47888f510de 0x23a444e802311e6)))) (q (q (q (w 0x37e1b38b248047 0x3a1a16ac9091571 0x13a2194c53d0a6a 0x2df42a043fb8876) (w 0x23d629a8ce68b07 0x160e3158d770b05 0x5e626784d102f1 0x5424dac4d10ee5)) (q (w 0x12e4636405580aa 0x287e32e871093e3 0x2242512cbef1119 0x275457a4a378b6e) (w 0x2ae629a8ba49543 0x15fa4c8c991080d 0xdc41e84abb884e 0x2e9600d8d8e964b))) (q (q (w 0x1cc262bcd0f1935 0x9ac1338ce786ea 0x6841d78b290726 0x130455f840a9a6f) (w 0x47439e4abf868a 0x208409081151a7b 0x294c4564db19002 0x315a456c8a5113e)) (q (w 0x1a9435389411bba 0xebc6fc8bc898af 0x4743bc4bc98342 0x3786346867e9b97) (w 0x1525edc12117b5 0x142430340558206 0x21445ed881a9c5f 0x372e6e5881c97b7))))) (q (q (q (q (w 0xf5271ec02b09d1 0x7bc33342e585ca 0x9b4132873c9d37 0x9ac3984ea19042) (w 0x3a86750826704c6 0x5ee29384d102f5 0x149e400826b0ead 0x381407480390859)) (q (w 0x110275ecee914d2 0x99c4f64441847e 0x131c75383929dbf 0x3ba60f48eee9dcb) (w 0x1de2777c43b09c1 0x27543704f0784c6 0x8fc52f4f27938a 0x15e47198c5c9e53))) (q (q (w 0x9b413287749e57 0x3ade0888eb69e5b 0x52a797c33b0ba9 0xdcc69e4ad795ae) (w 0x2f1c75083910732 0x14cc29c80129a7b 0x3cce0478a169e63 0x3cc40d54f358356)) (q (w 0x6043b54f378302 0x4840d881ab0126 0x1084213857c9e73 0x3cee6d88b1a8843) (w 0x372e40e81151b95 0x188264bc1dd192d 0x18860f280ff15ae 0x3cc470e80970025)))) (q (q (q (w 0x208479d8db11d42 0x136c63b4ad79002 0x3cec56b8ea10a66 0x315c14e4c779002) (w 0x325a62bcbb30cce 0x350c1968c571d62 0xcb60ee81ef1766 0x18aa62bc5371e3d)) (q (w 0x34cc7734c0f981e 0x2c7204db19092 0x287c2614e418026 0xb4c2de4a1f80c6) (w 0x24944c18f1a9d63 0x3c6e1b08bd89dcf 0x1fa274dc1dd1d35 0x183279ec3b9075e))) (q (q (w 0x35544e4460d8b52 0x1c1a6aac1e501fe 0x272279fc4fd0996 0x1dd27a0c92712f6) (w 0x3b127a1c1b10126 0xeb476f4ec58086 0x3d160928b489dbf 0x3d1e0f783450815)) (q (w 0x52a7a4c6f31d69 0xe027a5c1e501fe 0x38121c0c0f906ce 0xea44f64aa19542) (w 0x3ade08c8eb693db 0x2ffa719c3ad1c65 0x142c57f4bff8092 0x389e24f8e2695ff)))))))) (q (q (q (q (q (q (q (w 0x2bb2767c3ad1d9d 0xd9c3844aed875a 0x1bde1d786f686cf 0x3aa2384c1211c55) (w 0x109c65b4e2b83a2 0x2e9605b8ba4996f 0xf2754c4a71dd5 0x1264316403d814e)) (q (w 0x169c57f4eeb892e 0x2e960218ba495ff 0x3caa55fc1f5157d 0x4347354f2b875a) (w 0xf6243803c9cd7 0x3c8a385c4cd0e15 0x3b3c4354f2384ae 0x1cc27a6c8390ff6))) (q (q (w 0x38cc69189c513aa 0x373a719c371075a 0x89c12f4f4f8876 0x3d0e73d8f429ea3) (w 0xe627a9c3711985 0x3a841cc4d459a8a 0x4641d683751eab 0x7b46c34cc39986)) (q (w 0x2c00a8c5c9b0f 0x33ac4a6867e98bb 0x2ffa4a6c0ff086a 0x2d240a7805f00b2) (w 0x3d5e163823c99d7 0x2c6a7acccff1d35 0x21445ed8f5b84ce 0x1cb432d80649ebb)))) (q (q (q (w 0x3d8611d857a9ebf 0x163a796cf371e59 0x3c1a7b1c049008e 0x38d45454f0784d6) (w 0x144c0114e358ae2 0x1841248e669ecb 0x375e6eb8ade9ccf 0x52a68ccd1910a5)) (q (w 0x3f46c14f678cfa 0x1c7c6eb4d8383ca 0x162a6ebc12b1282 0x15bc72d45778aee) (w 0x3da62678ae88b17 0x261628089850a5d 0x206640a8a591031 0xf027b5c5a50c05))) (q (q (w 0x93c4974f6d84ce 0xa0413f8a54925f 0x13927b7c39d073e 0x18c1504b45968a) (w 0x3400287769ee3 0x3dd621a89b09ee7 0x3c9c43b811b1c09 0x11444324877875a)) (q (w 0x149c534486990d2 0x4646a24f27900e 0x27144ea8f271ea6 0x1e5c3204d45875a) (w 0x43412b83868f2f 0x3d4e0ea8a9e84af 0x3cda79acf35035d 0x3408a8e1d1e66))))) (q (q (q (q (w 0x3ce441f4e1d86e2 0x2d3621d8b4c9e67 0x20045ce8ea11e75 0x22b645688b09e6f) (w 0x1f7a79ccd371eb9 0xb0c4f44f3b8c6a 0x33946fc88028587 0x2f6c69883af0342)) (q (w 0xd044c94ce59e72 0x2d2c6728f371e73 0x17844ed4ce587b2 0x124c0de46218c42) (w 0x65c27480bd0036 0x1954348871702a2 0x3fc312879f0f32 0x1032310c621008a))) (q (q (w 0x339407f862114ae 0x64c0b88a668c43 0x10324edc0ff0d1a 0x276c372862105fe) (w 0x188619d83d919ca 0x22e24edcbc91069 0x18844c94a578c6a 0xb6401282d68c43)) (q (w 0x1e7c07086bb0c82 0x2b825e4c6250f26 0x1aec16c8d8f0922 0x2f2431280010f3e) (w 0xf4c1e881710566 0x325c79d837114ae 0x7940f781dd1e76 0x188420083d907c2)))) (q (q (q (w 0xb5c01280868923 0x8ec2f9402585b2 0x14e404b8bca8477 0x282c5ce8c9d0eaa) (w 0x23a442a881f1482 0x12441ec83710c6a 0x18840ea81e503e6 0x22943e689968923)) (q (w 0x282e08e8eec8c43 0x124252bcb531b15 0x33fc27144919906 0x3a225e4c2b916a7) (w 0x362c46444918922 0x2d2c2484bcb8952 0x25fe4bf8b668923 0x1c7c5d48f1b10c9))) (q (q (w 0x320e3cf89830f26 0x41478d812b0d81 0x188646486208d83 0x58264bcdc9122d) (w 0x12ac5e541618372 0x1244575886e9797 0x17942e84491932a 0x25e401084e50bc2)) (q (w 0x314c2a8855d1b2e 0x19ac3978c3902a2 0x365c000806489cb 0x30e42728551057e) (w 0x1cbc323865b02a2 0x605186b50cd6 0xafe40e853911cd 0x3172272c24f0535)))))) (q (q (q (q (q (w 0x64a2aec7c30026 0x7cc07f8f4b1bc2 0x314e6bb88ce8ba3 0x157262ec31b0b99) (w 0x1da47974ce59aee 0xe5c7b683929b17 0x365e2658c109b1f 0x21fa6f0c4c10abd)) (q (w 0x3fc5604e8987b6 0x61a080009ddb 0x3c6c35f894110e5 0x3cde2d48bd090e7) (w 0x2654248891d11e5 0x160c0c283229e77 0x2191c37114ce 0x1f7c6f787b916ba))) (q (q (w 0x1cec37381f311aa 0x1b1c48a8a9112ba 0xf8c1f08f1b0d7e 0xc8c437810511d2) (w 0x23cc1ed88871e76 0x64ca83d90922 0xc8e2fe890d1a35 0x23a22c1ca23103d)) (q (w 0x14c5b2490d99e2 0x33c61ed888696cb 0x207c2488c8d11e5 0x1b044374def932a) (w 0x5c409585d08d83 0x37bc00083d914ce 0x23a22e8c99519e2 0x265447985d1123a)))) (q (q (q (w 0x44ca86c10922 0xe5a000cdef03ca 0xdc44288bdb1e5a 0x24d420244919036) (w 0x80c248833b0ba3 0x101a248c81b0fb2 0x24760f986c1926a 0x23bc000849111ca)) (q (w 0x2f6e5a5849187ea 0x214c56b826712ed 0x28c45da833b0682 0x2f6c3ee88df11ce) (w 0x1014192840703e6 0x12442fd878b124a 0x189440e49778002 0x1e044a7897715af))) (q (q (w 0x2472248c4910bf6 0x124431a491d8002 0x22145a588828923 0x126424f856892ef) (w 0x80e1018bb50aba 0x80c47381f31279 0x1f7440e88ef11be 0xfd41b8800117b6)) (q (w 0x80e4bb86350922 0x1246309800112a9 0x39922aec61312a1 0x2ef466d8775050e) (w 0xd0441c826718de 0x5e45e488510b9a 0xacc17d86670d12 0x1b5438b83c7078a))))) (q (q (q (q (w 0xc9430f87930f32 0x424881ef0aba 0x23341b486130786 0x206c31887d71162) (w 0x18c419083f90366 0x184c48883c307fe 0x138a0d9c2030c6a 0x1a2457c83c702f2)) (q (w 0x101409f82fd1d36 0xe7c1ce8c99080e 0x250436a8925123e 0x17ec3bf878b0f02) (w 0x234447783690002 0x6ce10181b30fb6 0x1c82101c7930c49 0x3da42a74491998a))) (q (q (w 0x3a6c3258cff0e66 0x10141b581dd05fa 0x249456f83a3080e 0x43c9879f1282) (w 0x233430f855d8256 0x2d42a987d71162 0x2b7c66286cc92a3 0x18d451889510bc6)) (q (w 0x1f6400084911752 0x101c2f18afa8923 0x254600081f312ae 0x1e7c2ae89251e8d) (w 0x220a2aec9510002 0x12464a888e50922 0x184c1b48a6315bd 0x6cc000849112af)))) (q (q (q (w 0x153c17e87f08923 0x375c5d483a30952 0x1c7c75989410256 0x7740f781f309d6) (w 0x253c20384051b92 0x1dfc3c58781124a 0x6cc00084910bf6 0x153c5a9872a8923)) (q (w 0x8b629281bf045a 0x7bc0f9854d1d35 0x10141b582fd03ba 0x247c56f83a3080e) (w 0x1e2c3c08941124a 0x42fd8ecd0efe 0x234445a88ef0256 0x6ce0d984910fb6))) (q (q (w 0x319a248c33b1cad 0xfd431880510b26 0x18d467a8d2907ee 0x20cc1d78dfc8a9b) (w 0x20b40a284648fe3 0x11a437d817915d2 0x15ac3cc8689096a 0x3a0c0ea86251d36)) (q (w 0x111c282840718a2 0x1eac10186d5078e 0x184c1b48001105e 0x220c1d7861312a6) (w 0x153467a8ae71a52 0x5e60d985f5027a 0x1fc40bc891d13b5 0x8fc70d42038366))))))) (q (q (q (q (q (q (w 0x2f1c1c887590dc2 0x25240d08df90b52 0x2b7a3acc3af1c76 0x1b944a0894f147e) (w 0x1fc619d84050dc6 0x41b8875918ee 0x1d644ab88828eb3 0x276a3acc5f50002)) (q (w 0x8b23acc75912a2 0x1c941e283c71d66 0x1b4421386d7123e 0xe7c4cf8e370d9a) (w 0x1334275812b06d2 0x6cc3ac8202845b 0x5e448e88168407 0x8b20bcc203102a))) (q (q (w 0x34c4441822d8c26 0x5e44a887f11006 0x6cc40085f50002 0x26444dc41798406) (w 0x2a2c6898bf88407 0x17461a085d0884f 0x5e60bc86d78002 0x25043acc6e317ad)) (q (w 0xcb411f8d4692a3 0x3bc0798103072e 0x231402f843519e6 0x22d446887db0002) (w 0x4ac266883b0682 0x6047988e1c865b 0x214c0908a0b0ef2 0x35642d188eb1a22)))) (q (q (q (w 0xdc42a688df065a 0xcb637b883b027a 0x111c2138c3111d5 0x20ec09e8cf51a52) (w 0x53413c8f58884f 0x402f8d431926 0x5145b3454d8682 0x143c56788eb157a)) (q (w 0x1944548854d118a 0x1b3436786d1123e 0x237c0958afd15be 0xcb44428369084e) (w 0x437b883b0682 0xcb645a88d10fb6 0x6cc40e86f71075 0x16471c442782f2))) (q (q (w 0xdb41b581290b8a 0x2a2c46b845f1272 0x117e1a0800104f6 0x23ec1d18b6d1e05) (w 0x237a2a6c12b15be 0x23ac2d1854d17a2 0x1a1c354805508be 0x1b9c4a0871f128a)) (q (w 0x2f0420388c50dc6 0xcb447381f3084e 0x23443ed81b30002 0x5e60bc881d116a) (w 0x250402d80571edd 0x15e1b086bf0d0a 0x6ce5a58aeb10d5 0xcb648e8aeb10cd))))) (q (q (q (q (w 0x180c30385a90775 0x22041dd44278a1e 0x4360468595ce 0x153c308855c8def) (w 0x192c31287331906 0x1bdc0f789351d06 0x7bc0ee86c083df 0x1ecc42d868510ca)) (q (w 0xffc09e87b510c2 0xeea0eec5530002 0x7be57385051ed6 0x6cc1968aeb03b9) (w 0x293c4db41b382f2 0x1a1454188ee83bb 0x4f41b0869f11be 0x4143ee800107fe))) (q (q (w 0x51c69a432d90da 0x239c00083610f7e 0x5e40d9886d065a 0x288c6bb8c0e828f) (w 0x38ec6b34179828e 0x1ee463f86e88367 0x6cc41883411c9e 0x18ac6bb85351d16)) (q (w 0x72c1fc432d828e 0xcb60bc832c8abb 0x1bde20381f31c9d 0x14d42ff878b124a) (w 0x51c000862b1aee 0x1532196c179065a 0x2f4c400881500aa 0x26e44078d671c76)))) (q (q (q (w 0x305c408880b0002 0x1c7c343873b102e 0x1b8c37386eb1282 0x305c49e881b080e) (w 0x5e60bc832d0002 0x2ee2196c4d71309 0x218a399c5091e6e 0x18ac29e88118a6a)) (q (w 0x5e60bc8805028e 0x3c6a440c5ff10d5 0x2ac2468c81b12da 0x1a7c46c48d784b2) (w 0x360437286f691d7 0x14f451181050002 0x34a237bc62b0a6a 0x321c40b868500a2))) (q (q (w 0x1a7c48a88150dce 0x4f437b88d11e36 0xdf40a3800107fe 0x17ec472414782f2) (w 0x1a16764862a82f3 0x239237bc84f1e42 0x449e48d1950a 0x24e6298862a923b)) (q (w 0x79400086c111dd 0x314a360c1e5123a 0x24f40a386c11272 0x1b060a381e50002) (w 0x24e6095897f1e95 0x14024a9c0ff11ba 0x17a460849578996 0x9f412189e892ef)))))) (q (q (q (q (q (w 0x1c0c3358065057a 0x1cbc32d86411a1e 0x14942a8872d0e56 0x32fc47c801b024e) (w 0x3d2c0a889b90ab6 0x1a1c39d8193032e 0x1b9437386eb0d1a 0x13ac55f84070dc6)) (q (w 0x3fc0f2800112a6 0x239445888cd0fae 0x79448e81470d82 0x15c6ba427d828e) (w 0x229443288bf11b6 0x217a02bc0ff1192 0x4095869f1aaa 0x6842bd8ebc857b))) (q (q (w 0x30c467a46c1875e 0x253441948db9a52 0x3fc49c4953917e 0x39e446d89531273) (w 0x51c09e8d671c76 0xaf402b48db84fa 0x113c694800103ca 0x9f446d8427028e)) (q (w 0x219202bc13d07fe 0x7bc15e80011b06 0x4f446d842700ae 0x15e13e814707fe) (w 0x7be42485b71b61 0x38c215ec8eb10cd 0x253441a442792fe 0x24e446c48db9182)))) (q (q (q (w 0x2f4c71d88da91d7 0x359c02b827d028e 0x359c71d827c91b7 0x794000820292a7) (w 0x304402a84248407 0x1b9c4a0891f0d0e 0x2afc20386e30dca 0x80c41688bd12ff)) (q (w 0x254c5e981e50002 0x359c13e814711b6 0x46c188668407 0x1cec4dc885e91b7) (w 0x101c37286eb1b02 0x4f4101873311b6 0x3fc0f2800107fe 0x80e02b827d028e))) (q (q (w 0x24e4464897f1065 0x23ac71d81e50002 0x80c6b3827d028e 0x38c4432427d80ae) (w 0x1b943738d810d0e 0x80c13e82bd080e 0x51c07f81e50002 0x8fc558405780ae)) (q (w 0x261c2fe41478722 0x253c51f839e8407 0x9f637186e51282 0x247215ec74516dd) (w 0xbf4202473383e6 0x23ae2c385cc91b7 0x207c51185d111e5 0x253602b8001129a))))) (q (q (q (q (w 0x49c21d8daf192d 0x31e42be8ee3129e 0x2f5c15e86e504fa 0x22e446a87df0002) (w 0x315c674427d80ae 0x215413e88f30c56 0x39e447685711a22 0x15c478894d118e)) (q (w 0x23c457383af107a 0x3cfc71f427d80ae 0x33d41dd82931cde 0x1b1c092895d15ce) (w 0xffc09e8f1b0f7e 0x21bc47885050002 0x215213ec27d00ae 0x8b43f888871a46))) (q (q (w 0x23842a980570002 0x15c47883af04fa 0x231c70588ec857b 0x288c3068e3b103e) (w 0x23c41d782bd11e6 0xaf602b827d11c2 0x15c15e86d71079 0x288c49c881e857b)) (q (w 0x9f447082bd11e6 0x1a7c43742bd80ae 0x413e88e1057a 0x170c2da427d80ae) (w 0x1c0c0448573056e 0x1944bc86590cc2 0x26e457c85250036 0x262c0a88c4d157e)))) (q (q (q (w 0x235407f8193032e 0x1a3437180571172 0x1b9c34386e5123e 0x101c375873b11f2) (w 0x21ba00dc1f30002 0x6c40f818b1e36 0x1b9448488f10526 0x23a40f98001080e)) (q (w 0x173a00dc05704fa 0x11442848b750bda 0x153447688e10b46 0x22e446a87df08be) (w 0x251438f894111e2 0x1a1c02a86a90dc6 0x7cc00084070dce 0x6c41e8bbf118e))) (q (q (w 0x602b827d11d2 0x7942c1401b9696 0x4399891d11d2 0x602b801b11e6) (w 0xfa00dc43503b9 0x1cda02ac06904d2 0x10d467940579d5a 0x77660c8ef28317)) (q (w 0x7960d780c90355 0x130c1ce8d0f0e1d 0x1f3a13ec70d087a 0x319413e42b78a02) (w 0x1dfc4a083231b9e 0x17743c089d7123e 0x22a42fd87870ea2 0x14f4764427d8fa2))))))))) (q (q (q (q (q (q (q (q (w 0x47408a8754857b 0x15365b388e088bf 0x153a2c1c25d156d 0x13d627984f50a42) (w 0x148612c85cb1c45 0x2a9a2a7c27f0c81 0x18d22dac9150dce 0x184c44145cb87f2)) (q (w 0x18360e187848b9f 0x1a1e2ff8d611221 0x210c34fc24f104d 0x19b6026866c8daf) (w 0x15e0f680571371 0x2ffa272c33709c9 0x1bae27884ef025e 0x2944277812d1609))) (q (q (w 0x27ac4e444ef899a 0x1cce2fc88988e1f 0x24423dfc4870b79 0x43ff47f18c9a) (w 0x24e607f8e30923b 0x1b5c21a8d631561 0x43fd46d78f2a 0x254e0f6840c929b)) (q (w 0x25fe43c82c91b69 0x15da4c2c36312e1 0x2cbc2fb45778b82 0xd1419881f8930f) (w 0xf4462e86329323 0x27a62c38d66933f 0x13ec28484bb1119 0x30ec44984cb0abe)))) (q (q (q (w 0x79c39b867f01fe 0x30445f687810e66 0x1cce38d80ff14f2 0x133436b8ab3112d) (w 0x131c303850d1126 0x1db45548719125a 0xec407781130236 0xe64136876c912f)) (q (w 0x359a4f5c4c7138a 0x224c26689eb0dae 0x22341d886070a1a 0x2b344468897113a) (w 0xcbc4cb46d78762 0x72c76048978686 0x288e399880893d7 0x224a51fcd1f1271))) (q (q (w 0x116c2c04a4f884e 0x94c2b88c2514ea 0x2bcc362892d0ca2 0x298e61089c888b7) (w 0x1a6e34d86d30741 0x28b61b48c991459 0x113402c8dd30de1 0x9ec13c81c517fe)) (q (w 0x25041d08adf04ee 0x13cc5d4878b0caa 0x4ac266877f0e3e 0x15c413d869a94eb) (w 0x8de2df82368d37 0x3c5a553c343053d 0x124c2c24ab7852e 0x2cbc2ee449385ba))))) (q (q (q (q (w 0x210a55ec33b0bfe 0x26442034acd946e 0x1b544928ee71976 0x2a0430f87930f3e) (w 0x345257dc3610c26 0x4c20a9c15301c6 0x4c61d0839d0382 0x2e0a57ecde71bd1)) (q (w 0x2c1620e8415042e 0x4ce26c813309f9 0x13f619783430cd5 0x28c22486a3156d) (w 0x301c00f80bb12f2 0x5340a581610612 0x39241d08b490706 0x250438f89830caa))) (q (q (w 0x4141b087130e3a 0xc3c1684ab78256 0x1dc2d382ac861f 0x2d4e6d1857e965f) (w 0x1642af80c50541 0x28ac3ae4b7583e2 0x2ed65a5889a9457 0x253c4eb824f14f5)) (q (w 0x6e41848ec49773 0x2494202829b0542 0x25fc0d64bbf8d5e 0xf1c4be861e9783) (w 0xf6c69d844292fb 0x1e2c492877f1282 0x23b66b388ec9793 0x156a5edcbb9136d)))) (q (q (q (w 0xae41174bf983b6 0x16b2117c57504ee 0xae677e86050a2a 0x2ac22d6ce1f1a39) (w 0x75c0a5470f8e1e 0x78c5b141d78252 0x303e197829e96c7 0x19ac5ff872f09e9)) (q (w 0x305e0ba80e089eb 0x250444586470c82 0x30c61b88dd89843 0x1d8a61dc02f01b1) (w 0x46c1cb465d8cba 0xf261b183c8989b 0x25fc164819b05e5 0xd8c53842f390f2))) (q (q (w 0x31461d98b0494e3 0x1ee2629c17d07a5 0x18447b447b98682 0x105c1a98b8298af) (w 0x6644bf4c65883a 0x319e2c18c3c8333 0x31be03b83b30561 0x4345a2802b070d)) (q (w 0x191c6338996968b 0x31de1348f0498cf 0xecc03b850b02dd 0x257457c4c7f841a) (w 0x1e743a48a7a9907 0x321e60c8e7094f7 0x36dc649c79f0c49 0x24945df840c992f)))))) (q (q (q (q (q (w 0x2e0a5dfc5f90f16 0xecc582841706aa 0x1a60348f0e9977 0x1f3a178c2d105e1) (w 0x14d43e14ce9899a 0x33d6790862b19e3 0x340028b0f0ed9 0x3adc33683ad0f5a)) (q (w 0x754111800f06fa 0x2e2a587c0ab014a 0x247c587816701de 0x12c02685fb0f02) (w 0x247c5c54b0f80a2 0x17ec028804d0f02 0x2c3c1d4866d01de 0x2e2e0778926961f))) (q (q (w 0x1114264c4c908dd 0x11bc4e587c69a1f 0x13fc3e789b10862 0x1340ea855f096a) (w 0x1cec00b80510096 0x3400285fb0f12 0x2e2c0b34d13801e 0x17ec3c589831a26)) (q (w 0x12c0268b0f0f6a 0x4a40ef8a94961f 0x14402684fe9a27 0x3431a87549a2b) (w 0x347e00783d9000a 0x2d0c00089d10f79 0x29456f83690eaa 0x343e780ad0156)))) (q (q (q (w 0x345468f800f000a 0x3dcc2fd877f1282 0x33c2587c00f161e 0x4046954cf18a7a) (w 0x53c00e86408203 0xfa40f886dd0296 0x1f043e480410dbe 0x2b14015857c87d3)) (q (w 0x1b7631587dc8057 0x2c3c2fa84eb0a31 0x250468f839e8a33 0x2a1236fc5fb0efe) (w 0x3c7b986df027e 0x169c4cc88ec9a2b 0x32da68fc7c10082 0x15fc2ee848f087a))) (q (q (w 0x347c156823f1556 0x30e43e48041064a 0x347e025804f074e 0xabc2d38f2911d9) (w 0x12c1d38d1f054e 0x37745434d1f809e 0x34ae3e087c9053a 0xa7a698c5e509c5)) (q (w 0x2ecc64d8a5505fe 0x1eb46958ddd0486 0x25043e087c91a3e 0x247c3c586af0efe) (w 0x1e1c3a8878113ae 0x1ef40ef81f10bf6 0x14006801703e6 0x1b7c0a1813f024e))))) (q (q (q (q (w 0x34543da800f1ee6 0x4fe58785f50a3a 0x33920a1cbb31949 0x346ef85010be2) (w 0x1440078005009a 0x7140a141f38f9e 0xe9c3d68b751936 0x40c1cb8393047e)) (q (w 0x17c426584e301de 0x1342ad8c8b0a02 0x250402887c10f92 0x1cec48f86af0efe) (w 0x4fc28c87cf0f12 0x1e2c3c080010f7a 0x3400b8f730bf6 0x140209fc00f000a))) (q (q (w 0x1f3c028804d1b4a 0x17ec0828781123e 0x3c7b9813f0f6a 0x24443ee413f8a32) (w 0x4fc28c85e303e6 0x191430c84de827f 0x1f043e480410a8e 0x2ecc1938a0c8287)) (q (w 0x156c19a812f03ee 0x33042cc81431d9a 0x92c4ff810d01f2 0x5941d987ad151a) (w 0x1f043e48041009a 0x186c09e80170096 0x1d5c09f820d07fe 0x260c002800d001e)))) (q (q (q (w 0x1e044eb878b0d5e 0x1ec42fd87890e76 0x7ce0778b668287 0x17ec3c0891f0286) (w 0x13c02589b28287 0xa7405e8062864f 0x196c3208277141a 0x1e2c35787c10082)) (q (w 0x2ddc3d643358bf6 0x50e0a1813f064e 0x3bc0b283b304e1 0x260c0a1823f13fe) (w 0x1341be85fb0f16 0x3c3ab820d0096 0x50e09f8005001a 0x1ed475b83a902c9))) (q (q (w 0x834025800f009a 0x1345c58164864f 0x1e2c4c1820d0096 0x137e09f83270bf6) (w 0x137c1d98eaf0f59 0x50c3e7850b0f8e 0x2c3c19385fb0f02 0x340078757027e)) (q (w 0x14d45ee4143800a 0x141378f210f86 0x2bdc3da4327801e 0x260c11f8327075a) (w 0x1340b285fb0f16 0x24aa193c13f0096 0x1f2402087151792 0x17ec3c589830f82))))))) (q (q (q (q (q (q (w 0x3c00680050eda 0x2d0c18f87c289bf 0x33c40d8809709be 0x5c05680ab014a) (w 0x1ed40078005001a 0x12c0268165075a 0xf84791431f827e 0xe041bf8d3b0886)) (q (w 0xd8418f87b11506 0x1f2402083ad0f6a 0x24943bf89410f82 0x1db42fd878b1306) (w 0x3c002800d002e 0x4fc025804d02ca 0x16fc1a085d4863f 0xf6c54587d50b42))) (q (q (w 0xe5c2f7835f0e7e 0xc9c18f87ad077a 0x13c025804d02ca 0x1dfc4a0813f00a2) (w 0x1db42fd87870ea2 0x17d40078005001a 0x18bc17281ae863f 0x3c843e18535030a)) (q (w 0xb961ec83db1686 0x2ac05287ad18be 0x14006876d015a 0xc9e18f81d5001e) (w 0x142c2608c4f0f9d 0x20dc3e3855f0ab6 0x2c3c3e08041187a 0x23e43c089d7027e)))) (q (q (q (w 0x5c2fd87890e76 0x137e007800d000a 0x2b405580a505c9 0x3c002800d0eda) (w 0xa9c11f84de85cb 0x27bc20582fd064a 0xc9c76f87b505ca 0x1dfc4a0804f0096)) (q (w 0x1db42fd878b124a 0x7540078005001a 0x2c3c09f831f02c6 0xe04791837e85cb) (w 0x2d0c70287b506c2 0x101c1ed83e107c6 0x7540b182e50f62 0x1f043e48041063e))) (q (q (w 0x2c3c05680ab014a 0x260c4928757027e 0x5c3b685fb0f16 0x50c0078005001a) (w 0x3bc4938eb68287 0x17ec3c589830286 0x340078757027e 0x33143ee4143800a)) (q (w 0x50e2fd87810286 0x1f3c48f895709c1 0x1342fd89b10f02 0x133415b416380a2) (w 0xade028804d0996 0xb9628584350f8d 0x32dc4eb8e5b072d 0x1f3c2a380f70082))))) (q (q (q (q (w 0x2c843da80ef05ca 0x7b42af848f161e 0x262c15b84e30052 0x247c09f87890e76) (w 0x50c3b685fb0f02 0x3c0068005002e 0x26f439f87c902c6 0x2c843c587b5124a)) (q (w 0x5c0a1876d0bf6 0xade007800d000a 0xadc09f83a90725 0x142c55487c685cb) (w 0xb940778b670f9e 0x1e0448f813f161e 0x142c67442e58bf6 0x10d42b987c70ee6))) (q (q (w 0x58c09f8b0f0c2a 0x1439f835f0efe 0x147c19a8704863f 0x18a424f8541047e) (w 0x3bc07b862b0732 0x1f1c28587cf16ce 0x1f2421a843b087a 0x63c09e8b0f0f82)) (q (w 0x4fc1d4891f02c6 0x1cfc48987dd056e 0x50c3c0894f000a 0x4fe2fd82e5063e) (w 0x127c09f8e110f59 0x244c3ee862b0c52 0x13c02582e50e7e 0x1e044a782b7000a)))) (q (q (q (w 0x35d43da413f8bf6 0x17ec3c58983027e 0x14c43e1413f8286 0x4fc31581439aee) (w 0x101a09fcb4b0fba 0xdc44e94163836e 0x1440268d20856f 0x1ed2172c13f0fb2)) (q (w 0x35b43da431f9496 0x4fc3ec88bb064f 0x103c1788730866b 0x6c4173826e85e3) (w 0x14e410a839912d2 0x3bc07f83ab0eae 0x35b42668cf30f6a 0x1f3c0958517086a))) (q (q (w 0x1f640078005001a 0x116409e8293027e 0x1f7219ac33500be 0x34a400b8cd50c52) (w 0x3c002800d066a 0x4fc3ec87e100a2 0xbc43194335827a 0x181c1388d111726)) (q (w 0x294c45d88ed0b9a 0x14026800d0a12 0xa4c056804f001e 0x383a138c13f0fb2) (w 0x1ed41d586050b46 0x4fc3ec80ad1ade 0xcd43e382710f9e 0x184c4fa42718fc2)))))) (q (q (q (q (q (w 0x35dc3ee42f1899a 0x18d41f7887505e2 0x1f3c0078005001a 0x22ec106812285e3) (w 0x340b6866d066b 0xedc0258005009a 0x1f1a26fc13f0fb2 0x137c28a850d05e2)) (q (w 0x1f643f082710f4a 0x2a3c3ea4271827e 0x15bc2b886f90ece 0x13c3da831f1d5e) (w 0x34002876d0682 0xbc621a84bb001e 0x2ac2f983710b95 0x340028755015a))) (q (q (w 0x2ac2e5431f801e 0x140068755015a 0x8fc02b4501801e 0x140477a83910eae) (w 0x34002876d0bde 0x4fc3ec83b1001e 0x143426e82f1063e 0x1f642898017090e)) (q (w 0x3c0068005027e 0x144f48754863f 0x1d5226ec00f001a 0x3c002800d0c62) (w 0xc7c3e345018b9a 0x5c1298056863f 0x189c29e81430eae 0x1400682710eda)))) (q (q (q (w 0x10d45264057801e 0x1ed402b87dd0f8e 0x2bd411140578f8e 0x2a741d8816d0cda) (w 0x1343d2831f00ae 0x1f6405580a50096 0x4007813f04e2 0x3400282710eda)) (q (w 0x168c2804057801e 0x2b4028804b139a 0x1db400087a50a2a 0x1f64007800d000a) (w 0x15e1388057027e 0x5b4336820f0245 0x43d283b9153a 0x4fc3ec804b009a))) (q (q (w 0x1ed2091c00d000a 0x3bc082823f0732 0x16944768d251c36 0x37dc31f8f730f8e) (w 0x48c3de83b513fa 0x4fc3ec804b009a 0x134c5594271801e 0x386c21a825b048e)) (q (w 0x38ec4df88ed0f62 0x12c3e087c90082 0x1f1c09f87d9009e 0x134e00087bd0256) (w 0x1ed40828ab71391 0x1e543ec450189a6 0x1f8428cce0f027e 0x4fc3ec83b5015a))))) (q (q (q (q (w 0x9ca28ec0570f5a 0xab400780051292 0x1f641da82af069e 0x9ce027804b027e) (w 0xab609f8dcd0fb1 0x1e9415685a51c1d 0x14743b687550002 0x1400680570f5a)) (q (w 0x4fc3ec80ad001e 0xabe707875480af 0x1f641dc80ad0a31 0x19b228cc7e1027e) (w 0x1d5c17883b115ea 0x116418f83411826 0x4fc3b687a50fb2 0xbc60078005001a))) (q (q (w 0x144025851508dd 0x126424e813f0fb2 0x137c178431f80ae 0x14643d6831f0f8e) (w 0x3c002800d002e 0x2f9427042f18f4a 0x1b7426fc43513ea 0x1f1c2668057093e)) (q (w 0xbc428687cf063e 0xbc609f87d90f4a 0x26fc66f81050f69 0x137c2dd87ad0bc2) (w 0x13c025861b19aa 0x1b7421a80010f7a 0x3400b8057093e 0x13e178800f000a)))) (q (q (q (w 0x1f1c23885a3055d 0x3c002800d009e 0x1f6405680510096 0x15c24c849d027e) (w 0x12c287846e809f 0x127409f87d900a2 0xabe02780570932 0x15c24c849f0ac9)) (q (w 0x2b9c3ec42f1809e 0x9c43e7431f827e 0x1eb2138c3b5063e 0x1f641da83ab064e) (w 0xc7e00087bd027e 0x3fc3ab82150361 0x17c21a8cf301de 0x1f1c02b84a3093e))) (q (q (w 0x1f3c266812b055e 0x1400087bd0a0a 0x1f642898f73001a 0x15e007804f027e) (w 0x1f3c02b85010f59 0xbc428985051ee6 0x1f643e48041001e 0xabc3e3804f027e)) (q (w 0x15e2c3844e809f 0x15ea157c5870b55 0x164447642f18b0e 0x113e2ce88ec864f) (w 0x23b2251c59f11d9 0x161c14845018b42 0x14662d188ec8523 0x23b228ec5a711d9)))))))) (q (q (q (q (q (q (q (w 0x164c476457b8b4a 0x15e62bc88ec8b23 0x23b22c9c59511d9 0x114447645958b92) (w 0xa1e14388ec88a3 0x23b22cbc59711d9 0xa2c47642898512 0x166650488ec8517)) (q (w 0x23b22cecb2d11d9 0x30dc476459f97a6 0x168e67b88ec8b43 0x21ea2d2c79511d9) (w 0x354c47645a78b0e 0x16ee71d88ec8b57 0x23b22e4cb3b11d9 0x228447645cb9476))) (q (q (w 0x17865c288ec8b9b 0x23b230ccbb711d9 0x161c471463f95fe 0x8c611888ec8c8b) (w 0x23b2336cf2b11d9 0x2eec47646dd959e 0x1c567b588ec8dbf 0x1b023cac5871031)) (q (w 0x2cbc47646c18b0e 0x1eb62c3899e8f4b 0x31723d8c9ab11d9 0x161c7b047b58b0e) (w 0xae62c382b88f7b 0x1f622c3c5871819 0x264c3bc47c1827e 0x15942b5814303aa)))) (q (q (q (w 0x116402780a5095e 0x34002876d0682 0x14644e64143801e 0x12c0a186e109ba) (w 0x3439e87c100a2 0x14620a1c005001e 0x94c4e687a904f6 0x22ec3af876b0256)) (q (w 0x1ddc39e805105ca 0x134025814313fa 0x3c00680050f82 0x22ec6b6876a85cb) (w 0x1cf417286e1095f 0x12c0a189fd0eee 0x3400287c1009a 0x9c43e04143801e))) (q (q (w 0x48c3b642718286 0x14006814304e2 0x2adc3834123801e 0x1f2402084d30ed6) (w 0x1b84282875f099a 0x48c28987770a1e 0x1f04007800d000a 0xdc41738ec08083)) (q (w 0x9bc1c98969082e 0x3fc3ab8399042a 0x35b4679876b01de 0x10439e805f086a) (w 0x4266831f0eda 0x1d7c37087770256 0x48c282850f0a26 0x1f040078005001a))))) (q (q (q (q (w 0x116428b84ae8083 0x4f439e80410f82 0x3400280010eda 0x1322091c4eb001e) (w 0x13c05280510096 0x184c3bc41438082 0xd7c39f869b19ea 0x9c60078005001a)) (q (w 0xdb41b4816107d1 0xe841d188fd06d6 0x1c744a089450caa 0xe4c07784e30e26) (w 0x28fc398875704e2 0x146413d85711a22 0x1dac266812b0002 0x3c02080171ade))) (q (q (w 0x18143e0800d000a 0x48c370873d0f82 0x48e0078005001a 0x48c1d58d850ed5) (w 0x14000876d0f82 0x50a091c00f001a 0x1cc20b0c7c10a12 0x1be4756824f19ea)) (q (w 0x12ec66a84670ef2 0x1a043ab843500be 0x340078041002e 0x11140b086e1000a) (w 0x3c0068005009e 0x3439e81230ebe 0x50a091c005001e 0x13c0028515088a)))) (q (q (q (w 0xcd40b541438f82 0x1f04025804d02da 0x2cca0b0c005001a 0x3402080170976) (w 0x17620b5c00f000a 0x1d540b5841d064a 0x1c5c3a887390976 0x10400b84e10e32)) (q (w 0x14343af84cd086a 0x584007800d000a 0x340a186e10f82 0x48c3bb800f000a) (w 0x5860078005001a 0x140068f250e79 0x27820b5c4cd001e 0x7541ed86330b7e))) (q (q (w 0x3bec0b2888307f2 0x2ac025804d0232 0x1db409f8755015a 0x136007800d000a) (w 0xd040268c130ead 0x1cf402080170976 0x3c002800d0eda 0x34002816b0ed6)) (q (w 0x2a8c3af404d801e 0x50c3708161009a 0x1409187770f82 0x321a026c00f001a) (w 0x3402080170ece 0x1cf4757800f000a 0xedc02080230eda 0x1f0402683b10ed6)))))) (q (q (q (q (q (w 0x1400781230eee 0x14546874023801a 0x48c3bb80230dc2 0x12c0078005001a) (w 0x1f0402780a500a2 0xf6c4a140238082 0x43bb404b86d2 0x13e3b682ad009b)) (q (w 0x343e0857b04e6 0x146011800f000a 0x3c002800d009d 0x13e01182730046) (w 0x1b8425d8ba100a1 0x13c2d48041002e 0x1d5460c80230f82 0x160078005001a))) (q (q (w 0x3621a8add09bd 0x3e2f185e915d1 0x42c0078de50709 0x8e07e8d48801f) (w 0xb241e7803d0165 0x1af461f82f7120e 0x127c049817d033a 0x20da01ec005092e)) (q (w 0x140594041849e 0x1460028b82809f 0x285a052c0051441 0x1450840ab800a) (w 0x2ce002899a815b 0x2792091c0051461 0x14242413f800a 0x586002834a8287)))) (q (q (q (w 0x10b20b5c0050ef9 0x144fb419d800a 0x9ce002848884e3 0x10a2156c005085d) (w 0x1435e42e5800a 0xcd600287a0863f 0x341a0c4c0050311 0x145f9434b800a)) (q (w 0xfa60028878879f 0x2d5203cc00500f1 0x146864429800a 0x71e00281c6885b) (w 0x2d5a217c0051a5d 0x147424445800a 0x12260028e90890b 0x3aea257c0051431))) (q (q (w 0x1475e44c9800a 0x1376002866c89a7 0x1b02336c0051e69 0x1458246bd800a) (w 0x1cc60028e808d83 0x2f0239fc00512fd 0x14179477d800a 0x1e860028c5085e7)) (q (w 0x6623e0c00518c9 0x1465d4199800a 0x1f0e1b886ac800b 0xc7a3e3c35513cd) (w 0x8163e086c1040a 0x163441580590c95 0x112c4a286510dea 0x4ac09486bf0d8a))))) (q (q (q (q (w 0x1ea44ff8c2516e6 0x9ec2b88361020a 0xbfc05e89468253 0x2dfc0e08a771056) (w 0x2f613d83610742 0x11245a48e131565 0x1ea6144804e8b1b 0x260c76d80f51d69)) (q (w 0x325c1f183e11926 0x2a2c4ce8dbe81eb 0xed42d247c984f6 0x1c6449686448f9f) (w 0x10d470c87cf09d2 0x1f56082889508b2 0x23a43fc887311b1 0x3cdc3ea88c08fb3))) (q (q (w 0x169c2cf8e188fab 0x22543fc87d90faa 0x1f3c41a47d591d2 0x1f6621a85a71d86) (w 0x1f623eec10b13f5 0x145446c88c1099a 0x1f541db86071546 0x1b723eac89511d2)) (q (w 0x2ac446087d98a2a 0x194400087f9125e 0x357c12c86c5125a 0xee414785a48fc3) (w 0x43fc87e1106a 0x34044e447e18faa 0x230446c85710892 0xee44e38aa30b4a)))) (q (q (q (w 0x160421a80bc9033 0x1f4446585711dc6 0x2fdc460458184a6 0x194449685810fb2) (w 0x1b1c362894112ba 0x1fe41298d650d7e 0x206441a810b0002 0x1f8437b88170216)) (q (w 0x1f5400088e90ff2 0x58c221458191ce 0xf44164804e82c7 0x2cd4336812302fa) (w 0x13a221c1211da2 0x10f405e466d816a 0x1f564b683848def 0x10623f0c05107a5))) (q (q (w 0x4de09b81d10392 0x72647385b70d09 0x23940e48db3109d 0x72608588170b02) (w 0x42c40b82bd0c4d 0x1eb20e4c8e70392 0x724468468587b2 0x78c52a41c98b02)) (q (w 0x3b5a0f1c151029a 0xe9c1c9839906ea 0x15fa2c0c1c910ce 0x206611f87ad9a62) (w 0xf14415c99511d1 0x245c12f8af90576 0x7243e888a91196 0x305c3c0891f0daa))))))) (q (q (q (q (w 0xbba15dc7f90efe 0x213c4df834f062e 0x32dc2bf82bb048e 0x47c0168033182e) (w 0x21fc1af83751872 0x10f440c8a690722 0x1f444658dcf0876 0x32a40c780ef0526)) (q (w 0x275c48f877f0b02 0x166c3fc85fd0f02 0xaee0e48867074e 0x724433811b1d45) (w 0x166c2c082bb1033 0xaee0e48867074e 0x160619883e10815 0xaec44a80010ff1))) (q (q (w 0x271440c8f188577 0x72443383ad13aa 0x35f447342bb8576 0x3a24729487385a6) (w 0x9f243ac2bb106a 0xf64205833f03b2 0x5c631887f1482 0x46408d8113102e)) (q (w 0x219c725883501de 0x43fc82bb0392 0x13d213ec873109e 0x317c05a83e30736) (w 0x232c0ea80b10446 0x88e13c83ff0fa2 0x286c2268f490815 0x59c09288471692)))) (q (q (q (w 0x1f4446588d90446 0xdc43bf871f08b2 0x1fe414d82791b82 0x2c6c11f82a100a6) (w 0x4725892504fa 0x1e2c35781c910ce 0x205c15d88350bfe 0x4ce22881328447)) (q (w 0x88c7908ef70885 0x9b46e080170266 0x20d41b88b1b047e 0x1fe447486af0576) (w 0x249413e8a130002 0x21cc42785ff0f16 0x88e0e4886711ce 0x24941118c6310fd))) (q (q (w 0xaec72585ff0f16 0x13d40c3866c8447 0xa6c6e082790736 0x232c0898b1b047e) (w 0xdc450d83e30fa2 0x31320c3c1c910ce 0x290400b433f84da 0xf441648187067e)) (q (w 0x21d41b8893b07b2 0x392c111850b11b2 0xaec41a80010ff2 0x7244338873109e) (w 0x1abc3bf871f08b2 0xc3c5ff0f16 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,532505),(1,14942159955973048942596),(2,869297543762411673),(5,14631403653),(6,1024073),(7,68723033800733),(9,14631403667),(10,14631403683),(11,1008895386771816544),(13,66525352861721),(17,10330613559580208341014),(18,742845024405263641821975904272),(21,1603347994710392837),(24,8560176560494236450949),(30,547231461933678811951114969221),(32,66525352796201),(37,3800322045598761295904),(38,729666712316706881),(39,11678236816),(40,106115691405456),(42,59243748495756043683463301),(43,13423403111),(46,17047715961),(48,9740061028098951421956),(49,9740205143287027277828),(50,9740205152083120300036),(52,70124191570778093304029317),(60,9408960980014106779817),(61,900812295524974729),(62,900812294652502148),(66,11068393247788337758237),(69,5903665253400882323589),(81,14942214005766452543494),(82,1148524020200898704),(85,842270997658943632),(86,131403519107230),(88,102816283893919),(89,140200686117008),(94,421999318507089066166752819668590000128004),(111,434195),(112,227050896171027),(122,309508586310090534838937559046),(125,16711630906),(128,1387137825643896837),(131,6247175296520074595593909734342662),(144,102815948365981),(145,140200551866512),(148,255039224802840681834956922886),(152,93702007797175801845317650),(153,7969961824273598406758),(155,869291495307534482),(156,117657945956498),(157,117658348609682),(159,12819243169),(161,112710814679172),(163,1603382634561814601),(169,10805764245),(172,1144013822027309205),(173,869299194036592809),(176,7121285482900595490973),(177,435612938825829275540542687014408291524614),(181,995415926722871428),(188,206724830855264),(189,1270060728543592475),(191,990912328638914717),(195,8265046636724822474817),(196,986391133604241540),(197,3025594804606536417288),(204,7121285480700766822549),(206,116009349562500),(207,71333006696414731956347029),(208,136901345747107),(217,140204444131497),(222,3166811998918771684564186394409444109461798916),(227,97318457319579),(228,123153624596533),(235,1261024940040331284),(238,196829694976041),(241,46524562043843129469031294664286732292),(242,990878240020267153),(247,9335119974268909715500),(249,22818234455),(251,1582186419313723367543556622385158),(252,1947304454500553425822304321011718),(253,1947304459941199242945950717706246),(257,2941049),(258,869297544769151129),(259,88521357598816),(278,4612118411824532512793),(279,124823767816215883147411491),(280,8560307172579944472678),(283,131398149677092),(284,53880633597988),(285,115460667695267),(288,139650124816537),(294,10920688689159931633669),(296,118761685459091),(299,169328347815941),(303,1338767792904755849467804898082820),(304,29058572333),(312,70125667436400930001584260),(313,120407396073604),(318,96722330381619878175703105),(321,10847144907794660253730),(323,92919941062758),(324,96218610196582),(325,96218475946086),(326,95668787273890),(327,6912647213),(328,95668720124007),(342,124805442584708),(343,136355079848039),(347,1148524020402397338),(348,9187307310555870732391),(349,1008899233586028640),(350,1139533865859391584),(351,9298154421375527026716),(353,68627439702918989734212003315124043811),(359,131403183644834),(362,229251731456020),(370,108312768168068),(376,15235039335),(377,71333744642745472147267741),(391,102266461053090),(395,12483649703),(398,8338788606713825362083),(399,106114751766686),(401,186925097492500),(403,131407277744230),(404,1139532212296941592),(405,202317521870893),(406,990912328974778520),(410,120409074065540),(415,815249400700018821),(419,1582186420220897410657437207363590),(421,9408960980014106779808),(427,105564995944616),(430,53331213262889),(435,4563836947),(445,119860459159732),(448,20669964307),(484,11585104749883287748634),(487,1148524020201005216),(494,8032626513990533241755717719015430),(500,106114550341789),(509,22817644564),(510,139650796044433),(513,1441292072853569568),(527,89070240825411),(528,2916419),(529,179227241136199),(530,767547912445664095210085416964),(531,436896994557108244),(532,17114341520),(533,109412279795844),(534,869299194036560029),(535,1148524020201029789),(540,563003285104205849),(543,507616170865179719199959908485),(544,101167216762901),(546,106114751733918),(549,179226167279687),(550,179227241021511),(551,1044959371652808806),(552,118210990497894),(553,14362935495),(554,139103053308061),(555,89070240825351),(557,463910897350680596),(558,68727664615460),(559,1144013822027341973),(561,180324806475784),(565,1049456924771819670),(571,1837520880809984030),(577,14942340130748496445506),(578,534855083523274103454310801556),(580,106114550341785),(581,3286111874179291240596150509764612),(584,66524816064557),(585,13135432902703831162916),(593,1071984267951915110),(594,16979878045),(599,542281212823131344695930888340),(600,128107467563177),(601,53331213287460),(606,1585320400047841297),(609,12396644407632368042000),(611,101167217877155),(612,842274297536069785),(617,1017916332472443042),(618,10330361346456203501573),(622,68613218786218541195608166),(623,8389279817),(626,162730741145638),(631,6936836652629852321274109764878340),(635,66527366127661),(638,14794640054826781884422),(640,1071980969417031782),(652,136904835670118),(654,128106594902118),(656,56628808687661),(659,54709981492775205646696476),(673,138553499295900),(674,8120606756),(678,186934024126484),(679,119989687923290146848423940),(680,1576312102422495262),(686,864796144299262113),(699,196819762864198),(700,15235047526),(701,136904835407974),(704,175926222905376),(705,14647012061240331747334),(707,16040468583),(709,23892615333),(710,56630687899670),(712,131407277514854),(713,131406874861670),(714,140203772993638),(715,131404995551334),(716,7969961829224621981798),(717,106115020169379),(718,115460667629670),(719,136903627710566),(720,881502777263537308564715806756),(721,8560307172579944448102),(722,136901547073638),(723,17114341479),(725,140200685985894),(726,40134590570521),(727,15237560105068705497138),(730,169878908936224),(733,136901345747046),(739,1648378493627318318),(740,842268249416818790),(741,968389382095683686),(742,77077802695555673788579942),(743,102262970998904),(744,68723839320105),(748,202327252926512),(752,972895730502123622),(757,302086991293704576652196216867),(772,9372067485267738280008),(774,1396168115448356895),(780,1121524407165583400),(784,529870376669163829950157144080),(797,14351864145614343290884),(798,14499438098204019703812),(799,7933005282983690838118),(800,14647012050793696116740),(801,14794586003383372529668),(802,1603404619559206985),(803,14610172612439680614406),(804,15089733908562725355524),(805,15089787958356128956422),(806,8254824484),(807,20737663012),(808,3481897),(809,1932275145972940820),(810,3547417),(813,3252489),(814,3006729),(816,3219725),(818,14351918195407746891782),(819,14462598659850004201478),(820,126034132481866612399702051),(821,14794640053176776130566),(823,9298280537558255640601),(824,15680281962287979053098),(825,3252501),(828,3252503),(832,436889298781052953),(833,180325276262408),(834,1148520721262895167),(835,8389599268),(836,3219739),(838,3416349),(839,3514653),(840,3547421),(841,66527366062121),(843,1878068121400131634),(844,1715938534814793778),(845,4501469469830082273302),(846,869291496448434329),(847,864783491727204389),(848,170426852646931),(852,3449129),(853,463906499304169508),(854,1121502422235496612),(855,3547433),(856,3219755),(860,3481901),(861,3547437),(862,1121499123700539495),(864,869297544769175705),(865,24696201225),(868,25300475924),(869,2287634973514098982932),(873,3547447),(874,3383611),(875,1121501872479477824),(877,5719053679877752840242),(878,136903694819430),(879,8781695132960982376550),(880,900808995714924616),(885,846781817947980025184741867536),(886,2629753),(887,2875661),(889,3252551),(891,421999318507089066167343169524893818748934),(893,3449161),(894,3481929),(895,3514697),(897,14499618272979467206722),(898,14610298737421724516418),(899,1531268958182088729),(900,76774906955189633609343124),(901,487301465229111273252658860910589163651076),(902,911152885937940018193867456528),(903,47833655050260),(906,136903694557286),(907,3449173),(909,2793597),(911,3383639),(914,3514711),(916,3187055),(920,95668317429913),(921,7084112727588498284569),(925,3514721),(926,756693807639068712),(927,7121285480700766822554),(929,66525017178132),(930,3449189),(931,3121509),(934,24092983344),(936,3481969),(938,139648849559684),(939,729668911339962396),(940,226503757905961),(943,963859390498111574),(944,68723033915437),(949,810737003167514676),(950,864780198695960640),(951,28253634596),(953,1860053722890649650),(954,1116981777828708472),(955,729666712316706840),(956,1134996176338190460),(957,562982392571396116),(958,66498041364285305107202188),(961,139650460000377),(962,170428463489046),(966,756690502862282780),(967,56630687899686),(968,1860053723494629426),(970,64683287197444554772152345),(971,983017480915911197966488092676),(976,869297544232247449),(978,60755311598653848641806438),(980,761200156850913382),(982,195735887052820),(984,1121506820281802854),(986,16040419431),(987,13577992628136958828548),(988,1441205211434917913),(990,15235113063),(991,15906594988),(992,869297544769151136),(993,1121502422638174372),(995,62871263824369477196325004),(996,3800322047248162955300),(997,972895730300870809),(999,136902151053414),(1001,7121298991500185804953),(1002,544964695325704212),(1004,136902687793254),(1006,1607814207385141277),(1008,869297544366342288),(1016,68727597342756),(1030,554626153516774707917492453380),(1032,9335047908976948912180),(1033,119860458913820),(1036,67706635029905621172322400),(1045,15033172031),(1048,119860459012136),(1051,8120770596),(1061,119860459044908),(1070,1121502422235496596),(1073,119860459110452),(1076,7416487432919978786868),(1081,123153624596525),(1083,7379512873935375499322),(1088,206724830494772),(1089,12483231802),(1093,170428262113321),(1096,119860459208768),(1099,2150158270771006118236879430336518),(1105,1585320400047841309),(1107,1657377994085769261),(1109,195719982325801),(1110,50175956077717259765219395),(1111,3763523139640452431888),(1113,202315508588585),(1115,1144051206966386752),(1117,136903694753973),(1127,136354073247864),(1129,869294245496037524),(1131,195717969125421),(1133,1441187619047596071),(1141,16040444007),(1146,9335038892430503157900),(1147,1585320401255981088),(1148,193520556679200),(1149,12618969115633971109919),(1150,196819494387759),(1151,1540278906820018201),(1152,7121285483450284155034),(1153,195717633581097),(1154,123616244075262640916799494),(1156,3416373),(1157,3088693),(1158,139654957080672),(1159,3121273),(1160,8389607545),(1161,25502392379),(1162,3449141),(1163,2150158270771006118228631549427716),(1164,11806353092075116109849),(1165,105565935583377),(1166,17046896705),(1167,3416405),(1168,21542617108),(1169,11437949715081815638066),(1170,3547457),(1171,20669964308),(1172,120410953269398),(1173,169328750534692),(1174,3481957),(1176,436889300391862301),(1177,3166809274998220187732136767910572368427270148),(1178,2629757),(1179,3166811997257155560194929251853385194191060998),(1180,1261061227816394777),(1182,66524816064544),(1183,94569275629715),(1184,3383607),(1186,3383655),(1189,869299193835290793),(1190,136349643374657),(1191,3416445),(1192,170978420703273),(1193,1441205211434975261),(1194,563017027993190432),(1196,23891091461),(1197,169328750534676),(1198,3514709),(1199,2531453),(1200,563017027187785757),(1201,563017027590463508),(1202,9187455939787927240776),(1203,20669964329),(1205,544971293200875552),(1206,2531449),(1207,869295893890916489),(1208,169328347856941),(1209,1441205211434950685),(1210,815244452293714068),(1211,186920399511577),(1212,193140408490553001469529890820),(1213,2793781),(1214,4612235491670747398170),(1216,106115221553185),(1217,3547445),(1218,169328750534701),(1219,3022969),(1220,3448953),(1221,1585320401457127453),(1222,68727664918576),(1223,53331213131801),(1224,1947304460243541378314050268758022),(1225,68723839205408),(1226,2089023),(1227,2150158270771006118235229424582662),(1228,911155002332968669580225658886),(1232,977391630326628438),(1233,833265447134494760),(1234,833265447134036008),(1235,833258850064728128),(1236,833258850064728116),(1238,1121514518205628585),(1239,833258850064269364),(1240,8120885316),(1242,1860053722890387475),(1243,3407993),(1244,193520556646432),(1245,2924665),(1246,1441205211435065373),(1247,7121258459103539544200),(1248,8120729620),(1249,106115020038291),(1250,101167217713299),(1251,136902687924377),(1252,186922815791124),(1253,66526963638304),(1254,8560262138234951237764),(1255,1121506820281933977),(1256,17114341563),(1257,1148524020402372762),(1258,101167217844387),(1259,3416421),(1260,3023205),(1261,9187487454540226887720),(1262,477900468961808723203078692872),(1263,4612235483973226364940),(1265,118211594469399),(1268,2089063),(1269,57733070791552625393418380),(1270,869294244891959449),(1271,170428463489062),(1272,151101489627963000446242391476376390647812),(1273,3615868112362147184660),(1276,3800335553099242700820),(1279,169328347742228),(1280,23958888570),(1281,208930027315220),(1282,68727664730132),(1283,66524815949856),(1285,815249400700051589),(1286,544961945942671396),(1287,136902688022697),(1289,99517413482644),(1290,66524010545172),(1294,8707705475438841536675),(1295,237708971094869580593655521284),(1297,7084252354572324438041),(1298,732920956631763835270667206681),(1299,76773910826512101852577937),(1300,869299194036609193),(1301,13540234422471194910724),(1302,51509167028040493259570719669178466308),(1303,58337459977440638203617416),(1305,1387141124380196884),(1306,1414197357566189594),(1307,9335119974268373672000),(1308,136902688047273),(1310,136903694753945),(1311,53332152655897),(1312,104466155413667),(1313,562985691509030944),(1314,725165861937872960),(1315,1116991671687782437),(1316,196266382737444),(1319,64684615335991315487989780),(1320,188022797295638),(1322,193138595101796555179694358532),(1323,66526762426438),(1324,463918595274252313),(1325,202316649463825),(1326,202316649603089),(1327,23891599396),(1328,1121523864054538393),(1329,3615953691751391461396),(1330,120411020517574),(1331,104466155479194),(1332,102816686710948),(1333,56629211275305),(1334,7933045816479110594706),(1335,196266382622745),(1336,66524413337645),(1337,982944339723124794798035222532),(1338,933433086414381757138613772294),(1339,1333122117772058660),(1340,27985420308),(1341,28723617828),(1342,27985420324),(1343,20804157447),(1344,68723839295536),(1345,66524010659860),(1346,8120606740),(1347,193138594917351632440735694852),(1348,68723839295533),(1349,1396172513494843433),(1352,3514649),(1353,3088665),(1354,544953148775776276),(1355,119859250946199),(1356,71334666952927559860641949),(1357,1387199398496583700),(1359,10330505466592283009044),(1360,6899911045415953473560),(1361,136903627571353),(1362,136903627645081),(1363,1333088032240312328),(1364,22817611796),(1365,1603468388884316180),(1366,186921876103197),(1367,563017027187671065),(1368,23891353636),(1369,23891599433),(1370,6899875013320668119180),(1371,12581071314322005893126),(1372,1139531116677914781),(1373,23891304484),(1374,66525822722093),(1375,53330676531217),(1376,8120885268),(1377,136904768495797),(1378,8121016356),(1379,544988885588246557),(1380,2547833),(1381,186921540558867),(1382,9335119974268372779052),(1384,196819964190790),(1385,544988885588221981),(1386,66524815925280),(1387,208924121989148),(1388,169328347815956),(1389,1585320400517308441),(1391,1396163717401821209),(1392,8389263408),(1393,563017028999684137),(1394,28253634628),(1396,68727664689172),(1397,8389042201),(1398,864790645600100416),(1399,1477234008990973960),(1400,1022603762377029061290391650342),(1401,169328347783188),(1402,815240603533221912),(1403,20669964324),(1404,22818021396),(1405,20771134738599856877381633716938539014),(1406,534850550051423522048869318800),(1408,9187383881097264046233),(1409,22884925508),(1411,68727664820260),(1412,8389025828),(1413,1261037034869563400),(1414,66524010586132),(1416,8389599291),(1417,1387141124380139545),(1418,170427859386390),(1419,56628070391844),(1420,1333094629981364232),(1421,102816485245076),(1422,238718270189019144),(1423,869294245227561108),(1424,8120606749),(1425,195733739708452),(1426,104466155479210),(1427,3416137),(1428,1121495824360308884),(1429,3468379744110322982982),(1432,188022327394329),(1434,8117346601489669456017),(1435,1540284404982276166),(1436,8117409653533988520083),(1438,193520556285969),(1439,66525352722452),(1440,129665264115498192266797076),(1442,1531393206217252869),(1443,202316649668656),(1444,188022327394326),(1445,1024121),(1446,27985420365),(1447,8389599300),(1448,10000212021),(1449,195721459343396),(1452,66524010618921),(1453,169328347815977),(1454,175928370536465),(1455,8389042212),(1456,995415928669397190),(1457,10330361344806667599889),(1458,8560226109437931724809),(1459,22817726484),(1460,231459547160644),(1461,186930198388818),(1462,10330613552982870114321),(1463,3440765),(1464,3088509),(1467,8120606761),(1468,869291496448458905),(1469,463042169349179571497212215443),(1470,995415926924337330),(1472,544988885588221977),(1475,774704905935298604),(1476,66524010586137),(1478,13577952109486422876208),(1479,1657464863356223536),(1480,1603468388884316181),(1481,140203706032315),(1482,66524010659865),(1483,756688303839027224),(1484,65289410679062857581273236),(1485,995408229403304106),(1486,104466155282579),(1487,68724845813801),(1488,60480052396105),(1489,1612420065151172646),(1490,23576857594766550171230217),(1491,56221544649715656311455884),(1492,188022797295641),(1493,196819964190758),(1494,1396256078056275993),(1495,12752158772),(1496,1531363524705943581),(1497,193138594917351635189179219972),(1498,138551350992960),(1500,229256563367977),(1502,99516809453715),(1503,2454409270105846689720573704241176),(1505,2251510887994791519974630409420804),(1506,9187383869000824160409),(1507,101167217746067),(1509,22952984655),(1510,9297974263098257735804),(1511,56628405936153),(1512,136904768676041),(1514,9298280477633395998792),(1515,175926223028265),(1516,169328347856921),(1517,68727597277225),(1519,3578961113415846068253),(1520,22884925476),(1521,22817447955),(1523,111234678898645480428142638),(1524,11068249128751367168017),(1525,10920657160113913798661),(1526,186922815430681),(1527,10920801280799883427865),(1528,10330613552982870097937),(1530,139654957080733),(1531,1603468389219860500),(1532,1585320401456848925),(1533,9150287657840096313372),(1534,20737351700),(1535,3763460089245669244944),(1536,6267479993881059077077849547636742),(1537,20871569428),(1538,186922480246804),(1539,767607451009167869778006818836),(1540,24698019888),(1541,195719647010852),(1543,1333091330976694280),(1544,186922479886361),(1545,436889300391821341),(1546,60479716753456),(1547,1860019083643396115),(1548,2089071),(1549,24698150960),(1550,195719646781481),(1551,8389042217),(1552,4605210062562380740441257993993995944254816260),(1553,53881439068230),(1554,463909248083238932),(1555,102258474131485),(1556,202327253827632),(1557,153933305774087),(1558,9187527992980495990848),(1559,13135203304894406066212),(1560,1148524020402397354),(1561,1657500601846079536),(1562,105564995911839),(1564,22817759252),(1565,62870636617056572025176197),(1566,23891632164),(1567,61963942288379895728021637),(1568,68723436593177),(1569,13135613044490238238740),(1570,14500744172886309748772),(1571,828761848849571973),(1572,124834725506462536373133333),(1573,227057338966066),(1575,2150175607069896720337866078683142),(1577,855786745484271773),(1578,1396176911541354543),(1579,8389353492),(1580,202314367762479),(1581,202314367754281),(1583,544971293200818208),(1584,1819515279467397166),(1585,175926223003696),(1587,484577045892585088195448865377207690854406),(1588,74960485181075215837495444),(1589,1585320401255530527),(1590,18444864046566870888793636277804122116),(1591,70125113998057619821199513),(1592,6004246896784072951436411433779209),(1593,1441205211435089949),(1594,56220954281838906400981132),(1595,6899870508621260488837),(1596,23891091491),(1597,105564659392553),(1598,186921540362265),(1599,64987179264691596732604564),(1600,106115624075313),(1601,28790710292),(1602,10330361344806667583505),(1603,13577952109486422892585),(1604,138553096503420),(1605,22817218579),(1606,17047724189),(1607,1396148323433570326),(1608,202317320544297),(1609,3539069),(1610,4612235483973226405900),(1612,170428261982233),(1613,6287740115727709995855576563843076),(1614,17047437516),(1615,124259512541362),(1616,3014735),(1617,2785347),(1619,23623114831),(1620,8264956585624875040796),(1621,1261061224058265608),(1622,6678527588086800482328),(1623,1603468387072245765),(1624,229250926018565),(1625,7969822189595405746312),(1626,25301065787),(1627,29924234800717893378031620),(1628,23891632196),(1630,9335047908976412041260),(1631,193520556302359),(1632,195720250761257),(1633,6678482549341814095912),(1634,3416189),(1635,8707732492637753811089),(1636,25569148996),(1637,562987340776316953),(1638,124259512262803),(1639,14610172621787475607558),(1640,9187527986383426224180),(1641,869295894763405457),(1643,10478016363289416769556),(1644,193520556253201),(1645,1116992225403764856),(1646,369339154808995848),(1648,193138595286318047908881178633),(1649,60452969431755602890211400),(1651,6678527593585029709868),(1653,56830176147060239882435771281516470294),(1654,23893540932),(1655,23893540937),(1657,3025572286608399564808),(1660,8389607497),(1661,563017027187785764),(1662,563017027187785769),(1663,14499438098204489588742),(1665,28521922608),(1666,2892057),(1668,15238159079420495020073),(1669,238047824592921),(1672,6912581673),(1673,544988883306356756),(1675,12987642844957106774048),(1676,9297974255401676275756),(1677,195735887355924),(1678,186921875906585),(1681,842274297536159913),(1683,6494042138999314997388),(1686,4899242004),(1689,1139541012483776675),(1691,1121495824360177708),(1692,1441205211435089951),(1693,175928370536479),(1694,6789217063027182239784),(1695,119860459159610),(1696,128106527785063),(1698,6678482547136415465500),(1701,59485042142223985623039405525993390084),(1702,1540287703248609305),(1703,21542846512),(1704,175926222757905),(1707,47832312987677),(1709,195719982391337),(1710,13171304057792448725017),(1711,20669964333),(1713,23958536260),(1714,169328347742237),(1716,56630687957065),(1717,8389042221),(1718,40135731519513),(1719,47832312913945),(1720,119861130395734),(1721,136904768495785),(1722,20669964317),(1723,2072781),(1724,869295894494970001),(1725,869295894494945425),(1726,2072748),(1727,139103053258885),(1730,5838905369),(1731,3578997148810740105245),(1732,33249260510078235318992964),(1733,230904824340525),(1734,534854781291756143354450206856),(1735,74960485181080713999614100),(1736,828761849185280169),(1737,10920711208807604494344),(1738,13577299087541930426401),(1739,186931136929817),(1740,563017030207946802),(1741,23892369506),(1742,107602367876001075775471714),(1743,29058572317),(1744,6789194545579271716903),(1747,1585320401456832537),(1748,56629010014249),(1749,8560118005452541960325),(1750,186922815627289),(1751,25502392427),(1753,8120606765),(1756,29058572329),(1757,23958298665),(1758,4899381289),(1761,27985068100),(1762,8120590372),(1763,23891435588),(1765,9297974253752610160668),(1767,195735887314964),(1768,136902688120985),(1769,973105498120805273975304290310),(1770,1261021641035636744),(1773,66526292385821),(1774,229250926059525),(1776,193520556310545),(1777,68726389243924),(1781,563006582632701993),(1782,7084364974254185283648),(1784,15906414724),(1785,9187487454541032661088),(1786,68724979900441),(1789,64684320566446237047357526),(1791,1144013822497169554),(1792,70124486732196270763475077),(1793,68727664861220),(1794,102816686710932),(1795,8389607492),(1796,563003284634443801),(1798,463899902033109012),(1802,53331213058056),(1803,563017029469315097),(1808,120959701844040),(1809,195719982391341),(1810,118761685827763),(1811,9335119975916029411356),(1812,202317521756177),(1813,495233748711197223085636001940),(1814,534854781291796676850608128145),(1815,136903627710648),(1816,10330613578271906013204),(1817,842272647463247916),(1818,4501469469830887653417),(1819,36875853451942888619786265),(1822,186919459913733),(1823,1144051210186719272),(1824,119860459274312),(1825,1139547059998924920),(1826,35738289086505),(1827,1139547059998621724),(1828,1396163717401845785),(1829,1008898681950707761),(1830,810740296265924657),(1832,202864257908784),(1833,66524816064553),(1834,16980336797),(1835,66524816064560),(1836,3800308531501344301092),(1838,13134874509134783414370),(1839,1116976278525091861),(1840,562985691710300196),(1841,84632740418840512883269652),(1843,10967206031980936082175523891475169284),(1844,864790092622331945),(1845,14500672094948353548294),(1846,9335169524311380041848),(1847,136904835653801),(1849,229252738088981),(1850,170430946590758),(1851,905319193217540233),(1853,9150314730021503279224),(1854,109962706067500),(1855,139102852169908),(1857,21475369007),(1859,119860458881048),(1860,1008908577555357759),(1862,139104864895004),(1863,136904768495769),(1865,5111721869549913748249012645986437),(1866,1139532214645792832),(1867,1139532214645030940),(1868,9334975827192111595665),(1870,968376734759198867),(1871,9150400305012298367096),(1872,815242252061605928),(1874,9297888682611179692156),(1875,9150400301163202388088),(1876,237708969987889299084955287558),(1877,1603468389220122660),(1878,27984994340),(1879,229253073772585),(1880,15906471981),(1883,729669461565677620),(1884,186922815627293),(1887,554652754866053202585612075104),(1888,57733070796056225020788876),(1889,45084540575785),(1890,237708063293524588113074257929),(1891,68725315641373),(1893,56630352355364),(1895,1116992224732848248),(1896,8264871014483444801632),(1897,3088737),(1898,7084364968756828586048),(1900,1603421116864192565),(1902,1585320401456996369),(1904,14647039091633316560905),(1905,195719646748677),(1906,74960190033175534646796408),(1907,1072079650509884789125405712390),(1908,11806208975237772714001),(1909,16980254925),(1910,66526292189209),(1911,22817685581),(1912,292768064196575261),(1913,196819964190761),(1914,1121499123700441241),(1916,1121495824964231321),(1918,136903694655641),(1919,60754573656823409006387269),(1920,1252046328155013143),(1922,6899870508621260685452),(1923,9297974257601974780028),(1924,828761848245592211),(1925,436889300391796772),(1926,56631359103049),(1928,169328347856901),(1929,12987949033102959427601),(1930,3557179397),(1934,14463787640941781254166),(1935,139102986543277),(1936,139101979648157),(1937,1349327127030779783071730587415475434436050950),(1939,455616644327805224825039159324),(1943,202317522018349),(1945,544750141209182833666945351724),(1947,136903627710633),(1948,68723839148064),(1950,1121498023382646808),(1952,47833655189524),(1953,5030582327614918996534729945268344),(1954,188026622500934),(1958,1116958681775538200),(1959,195735887388692),(1960,1338767792904755858476653420265476),(1961,10330901800952281636884),(1962,6789217052031327764520),(1963,68310876637341842658328739),(1965,842272647731814548),(1967,12949938620908582281220),(1969,196819494387719),(1970,1144051209113960601),(1971,1855500640340590612),(1975,6287802016356599351713942051356676),(1976,6004246896784072951435311922151428),(1978,8120885321)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2189202 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x88e15d8e4b18c5 0x2c6c11f84351d55 0x61c46081c910ce 0x1e0448f89d704fa) (w 0x1bb4111887f0bfa 0x88e31588e6830f 0x35f213ec8191d7d 0x131c13e444385a6)) (q (w 0x270c439827d909e 0x219c0c388950752 0x20ac21241878392 0x3fc64284f589c6) (w 0x1dfc4a088cb102e 0x1e0448f878b0caa 0x20d40c387f90bf6 0x239c15e80190576))) (q (q (w 0x115408f466d8446 0x219c33680171426 0x61c11188e70392 0xaf44734455909e) (w 0x225c50642238446 0x75c61c8c3d1766 0x195448f89d7190a 0x10f42fd878b0f02)) (q (w 0xaf607f87430876 0x232c11f8223102e 0x61c3fc87d11152 0x115406d82bb106a) (w 0x245c18286708cdb 0x90c64d880d18da 0x232c15e8ddd1e9e 0x25043c387d11152)))) (q (q (q (w 0x75c64289d70efe 0x2be461c878b0caa 0x247c27185e50bd2 0x205c07785fb0f02) (w 0xdd43368bbd072e 0x724433845501b6 0xaec41a81870ff2 0x321412684f4857b)) (q (w 0x250432a86af123e 0x17ec3bf878b0f02 0xcdc111881701fe 0x232c0c387f9057a) (w 0x2ac20c3c2bb106a 0x9b42de424d9aba 0xdd43148d77002e 0x239c42e839906e6))) (q (q (w 0x219c0c388e50756 0x24b40a342bb8392 0xe3421a84e90e32 0xaec111881701fe) (w 0x23940e488670756 0x51e3fc88c1030e 0x24b44458c7903c5 0x1c7438c89410caa)) (q (w 0x3fc21a84e90e26 0x3ec08f801900be 0x51c35687c306ea 0x22a446588350576) (w 0x1fe44608223102e 0x61c47281c910ce 0x1c644968ab2828f 0x51c2bd843509d2))))) (q (q (q (q (w 0x23941d588c10c0a 0x3fc0e48867030e 0x51e11188170ff2 0x23920f1c3ab1471) (w 0x72443381871586 0x305c5b18a2c8577 0x134c07d89410256 0x22ac42784c705e2)) (q (w 0xaec28c85711dc6 0x1c7438c8655125a 0x22a44658b670e26 0x38bc46c881701fe) (w 0x51c0f188350756 0x61c47282230ff2 0xae20a3c1c910ce 0x219c1d581471be6))) (q (q (w 0x78e0c388e50392 0x9f4111c24f1561 0x13342708719125a 0x78c3ec88c1086a) (w 0x270c551883511b2 0x219c1d581471be6 0x51e0c388e50392 0x13241cc8e2b07f1)) (q (w 0xec43ec84c71032 0xc8400085bb0ff2 0x219c31a89e90c62 0x51c44a88e90392) (w 0x88a0f1c18711ca 0x13340f1884f1ac6 0x10d41d88aa311b2 0x219c77e85151182)))) (q (q (q (w 0x225400087f90392 0x51e0c388e5028e 0x219c0a381b31069 0x61c47288e90392) (w 0xdcc1ba8016828f 0xe6411f89dc830f 0x276c63e88168367 0x10d4322874912ba)) (q (w 0xeac30285a91182 0x16ec41a8001112a 0x33e446041c9906a 0x22541d586050a32) (w 0x105a0f1c1470002 0xfbc4e98415038e 0x23a444185ab06e2 0x17d40a381e30c26))) (q (q (w 0x71e00088950756 0x18cc11982df059d 0x1f0c1f78c31082a 0x17d4309888303c7) (w 0xeac0f142338756 0x38bc55988c083c7 0x133436688d913ae 0xf641b48e351516)) (q (w 0xeac0f180fb0c6a 0x23a411981c9038e 0x71e0a38001112a 0xae20e4c61f028d) (w 0x71c3fc827d8762 0xaee28a8efc8573 0x10d45b487990391 0x184c30385151182)))))) (q (q (q (q (q (w 0x46c1c9837101f6 0x71c3fc83b1028e 0x1d243a286528393 0x1ec215ec4350b0a) (w 0x3bc15e88c10572 0x8fc0e481870726 0x1fe46f983b1028e 0x46c0c341c9838e)) (q (w 0xec40e483910732 0x1df20c3c1c70ff2 0x58418f82e102fa 0x726489887e838f) (w 0xae60a38d6b109d 0x243c15ec625028d 0xe3613a844e860b 0x5e21fcc6ed18c5))) (q (q (w 0x85c0594179830e 0x13261ec8b9c88ab 0x134e0c38b4b11c9 0xae60a382b910ce) (w 0x236227ac45109f1 0x7240a345bd9aae 0x23942fd8781129e 0x25540da89908393)) (q (w 0x6d63098a8112fa 0x232c45487d115f5 0x61c43381470002 0x726744887f0392) (w 0x25044928163073d 0x1514541877f0f16 0x51a0b1c3610bf2 0x3c1439844d389a6)))) (q (q (q (w 0x187e03580931d26 0x133421a8cc90579 0x5c134861e857b 0x230415e88d91d3a) (w 0x186c0908ed1138e 0x1fe40e482b9028e 0x72618288e50002 0xaf63128d9f0f3d)) (q (w 0x219c0a381c9102e 0x2ac0d541c989a6 0x1b6c0d440ab83ca 0x23a20f2c3630c26) (w 0x794269c08f0166 0x7960a383d90572 0x72444a834f0d39 0x68c693461f8572))) (q (q (w 0x134c177464587d2 0x32a4322841309a7 0xe9c13388d3031e 0xae40e48895069e) (w 0x256c07781e48c8b 0x219c1e286d9122a 0xc641f4841d074e 0x51c309834f0566)) (q (w 0x72444a82b906d2 0xd3c26941e587b2 0x7940e488950572 0x219c11f87f089a7) (w 0x134c0a381e50c8a 0xed421788e883cb 0xae41a781e511ca 0x219a0f2c1c9112a))))) (q (q (q (q (w 0xed41d388e5172a 0x22541b481e5085a 0x79630f87f90392 0x6040cd8c77002d) (w 0xae409083e90e7e 0x23941da841c802f 0x79443f8017060a 0xae40e48895069e)) (q (w 0x1fe407e8a84802f 0xd3c3d08017102e 0x7960e488950572 0x134e20a83ef11d1) (w 0xd3c0f288e5076a 0x7960e488950572 0x79443383a709a5 0x72444a82b9069e))) (q (q (w 0x134e1a7894a83cb 0x51c0f28b1110fd 0x182c28485bc8c3f 0xed400b88170b52) (w 0x219c1b181c9112a 0x21fc30f88e5030e 0x25ec4ad41c983ca 0x205c085843509d2)) (q (w 0x219c0f2887f002e 0x230430f88e5030e 0xd2402740178392 0x10d411c41c986a2) (w 0x8e20f2c57104a6 0x94c2b881e50dee 0x1b1432886bf1282 0x32d40bc41e592ce)))) (q (q (q (w 0x31044334179828e 0x2921a4c14702f2 0x205c44a8a45076e 0x16f41db8cd28b7b) (w 0x205c15c8895148a 0xd243fc8a810573 0x219c1b1861312c2 0xae4725814702f2)) (q (w 0xd243fc8b1111ca 0x51c309801712c2 0x23a40bc886706c6 0xc7c1f5841482f3) (w 0xae63e0820107d2 0x2ad20b0c2df02c1 0xb7e10083e9063e 0x5e443f89d111d1))) (q (q (w 0xd261d48c4682f3 0x3a0c1f18ec51631 0x1b943538bd7081a 0x61c43380f5198a) (w 0x4725830511ca 0x22a43e88179112a 0x5c41a81471196 0x3d64f488d4802f)) (q (w 0x129c2b884351b11 0x56a0a3c4ad0952 0x4447417987b2 0x18141dc87f5076a) (w 0x2caa0c3c0f50af6 0x36e43804305899a 0x129c21a8460895b 0x1f6445e84ad0952))))))) (q (q (q (q (q (q (w 0x12b60c3882f01ea 0x301a287c50f002d 0x1c9c1c186550da6 0x23245e5812b17fa) (w 0x4141b08187105e 0x3d42cf84ad0fea 0x1fd46b688bc8b7b 0x61c2de882f095a)) (q (w 0x12b6228844e830f 0x5a10ac215002d 0x144c00b45058a0a 0x14ee29d80168a27) (w 0x5a109c213002d 0x14dc00b420f841e 0x14e629c80168a6f 0x5a262c4c5002d))) (q (q (w 0x144400b45618ac2 0x140e28180168a23 0x5a283c507002d 0x158c00b421b8436) (w 0x14c629880168ac7 0x5a299c533002d 0x87400b42098412 0x86610c8016843b)) (q (w 0x5a2b6c56d002d 0x159c00b45658aca 0x15a62b480168acf 0x150a00bc56b002d) (w 0x154c28b45438aa6 0x14fe2a9853e8a2f 0x8822a0c5530a81 0x85c3e342218aa6)))) (q (q (q (w 0x4ce28581328aa7 0x35122b5c2931985 0x91c11745bd8526 0x187e3098cfc845f) (w 0x3162322c61312f9 0x1af42dd465385fe 0x19c628c8ac28cdb 0x260235ec0010fe9)) (q (w 0x1af444746d9864a 0x12a425383048d7b 0x144c30343058956 0x1b6e28286068957) (w 0xc8447546f78756 0x159c06a85648e03 0xebc0a385a48acb 0x1af20a3c18710c2))) (q (q (w 0x61c43083ab0762 0x146235ec605030f 0x188207ac6bd01ea 0x27c04e83050db6) (w 0x11fc23e84790142 0x27607a88bd030e 0x1194551805f0fe9 0x1ce438f86fb1796)) (q (w 0x20bc04e8ca70e6a 0x61c25484a7028e 0x13e204ec0f5117a 0x261c650409f8a06) (w 0x5a04ec09d119a 0x156a050c4c5043a 0x112c2bb40f59da6 0x1cb439586f30e06))))) (q (q (q (q (w 0x210a0a3c551013a 0xc163f381878002 0xacc1e286d50eb1 0x1196309836907b6) (w 0x13a23cc4a50ff9 0x24443fd42c7858e 0x11f630980010342 0x15e411e82750739)) (q (w 0x25441b483db1516 0xdcc13283db08ca 0x4843f5847d0fca 0x408e81150eee) (w 0x43bb84790232 0x4641828115023a 0x474252876c847b 0x11e611e8465822a))) (q (q (w 0x226c0908b1110e1 0x1db423c81a11132 0x8f41828115023a 0x34c16341a18232) (w 0x8ec17a40d3986a 0xbd20d3c1a70a52 0x34e0d182f701a6 0x2b7a0d1c52d0be5)) (q (w 0x21c41b483d91806 0x13c1458f568477 0x6b4047823b03a6 0x69c2bc80d30346) (w 0xda409585b90d36 0x4643f680ef0272 0x121c413837304ca 0x226c30984cd09d6)))) (q (q (q (w 0x1db4090887108ca 0x327a09cc115023a 0x45408e876d06e6 0x16e40cf41a39126) (w 0x68c2bc87bd0a5e 0x45408e876d04ca 0x224c29984d7090e 0x18f20cfc5330c56)) (q (w 0x222c5f8866712b2 0x1b3433f87451932 0x134430e8a790f32 0x226c30981a395d2) (w 0x1eec077819f094a 0x89444481190fda 0x4743b6812110e2 0x27409c8827022a))) (q (q (w 0x224c2848b408273 0x132c266888d0f3a 0x2ba400688990c3a 0x28dc44d8bb50c26) (w 0x48443880ef01a6 0x99408c87ed03aa 0x4e408a811d0eda 0x67e29c889081a7)) (q (w 0x69e61a818d0359 0x74e00a84990ad1 0x5454c8097034d 0x4e40cf81d30242) (w 0x45408e876d01a6 0x129444d86130346 0x4643f687bb01de 0x48443882251112)))))) (q (q (q (q (q (w 0x209c08a811d0eda 0xc1411e81a1013a 0x23c02840d38232 0x67e262846e8273) (w 0x17fc4858bd90fc5 0x68e10d85668343 0x24da0d3c1050fa9 0x2744bc41d3813a)) (q (w 0x8f604e8a548477 0x1c12145c09d0c8d 0x27454342c7813a 0x11be04e8c0088cb) (w 0x28a23cc09d0cc9 0x27433340a3813a 0x11fe04e866a88fb 0x1c0a252c09d0c95))) (q (q (w 0x27424144a7813a 0x12a604e8c448907 0x326a297c09d132d 0x2740fd4621813a) (w 0x191e04e8cce83f7 0x6f2325c09d1a95 0x27421241bd813a 0x199604e8bb2884b)) (q (w 0xd1a1eec09d07b9 0x2746704347813a 0x19ae04e870a8ccf 0x7da0fcc09d03f1) (w 0x27448241f7813a 0x1c0e04e8cb68d7b 0x3c8a382c09d1749 0x274083470b813a)))) (q (q (q (w 0x1cd604e8ec4820f 0x3dba39cc09d1dcd 0x27448b4759813a 0x1f0e04e8a2c8f7b) (w 0x13f23e3c09d112d 0x27455b44fd813a 0x1f5604e8bbe8fa3 0x30823f8c09d18cd)) (q (w 0x27409447f5813a 0x2f604e80bc8253 0x58a0dac09d0369 0x2740f24163813a) (w 0x79629b8890813b 0xa2a05dc0bb03f5 0x144c77e47f98c82 0x205e4b6892a901b))) (q (q (w 0x3c60ba80f10325 0x1502055c1850155 0x1414229481996fa 0x144c30544538a1e) (w 0x1d603a82aa9057 0x18d2417c61312c5 0x3d42ff48358246 0x211e298862a81eb)) (q (w 0x16e2427c3a90409 0x4fc5d34487890e 0x105209fc34b07e2 0x82410e831f0166) (w 0xf7e1ef8d3890bb 0x1114065893f1d81 0x10bc20b83f30166 0xea4106811913da))))) (q (q (q (q (w 0x5d40bb87bc90c3 0x219e25a801682eb 0x105420b80b10889 0x100a058c3a706e2) (w 0x143c305440383da 0x125c00b48738b52 0x2d43ac48758ace 0x21ee2b7850090f3)) (q (w 0x13e243fc3db02c5 0x2d84196488f8a0a 0x11d424a8472865b 0x45c0888754892b) (w 0x247c4eb8cec912b 0x22861ed893c912f 0xe62454c4b51b39 0x2f1c4ea8dff08be))) (q (q (w 0x444e88bd874e 0x207a460c2410ffe 0x247c460c8c118fa 0x1ffa464c2410ffe) (w 0x38fa460c2411182 0x23c430285bb1566 0x1e041d382930bf6 0x230438c892d1192)) (q (w 0x9043ff8001113a 0x232607f8a789183 0x114404f81e71cc5 0xac41888290813f) (w 0x39c3aa802d1b56 0x297c11f8b1f0722 0x275c2cd83a7013e 0x1e2c32a84e30996)))) (q (q (q (w 0x238479b88f10bf6 0x207c07f891f16ce 0x230421a88c7117a 0x9043ff8001113a) (w 0x21540bc839c813f 0x15fc3358247044e 0x25044a2809f0a3a 0x3cdc47885fb0efe)) (q (w 0x2d9c38185e911c2 0x275c6458c3909c6 0xe9c45c87df123e 0x10d4463843d0876) (w 0x22f440f80ff1182 0x9043ff8001113a 0x23c471f8604813f 0xa4c04f87810bf6))) (q (q (w 0x1ffc000889d074e 0x27e46084350482 0x172073c5311939 0x14f402e417991ea) (w 0x22743be8179193a 0x1d5461f8c9c82f3 0x5e41e68181030a 0xfac1f483ed063e)) (q (w 0x48444e8051011e 0x8f46ea866482f3 0xa74197834304ee 0x322a120ccab0542) (w 0xa462ff8781123e 0x156c47c85490f79 0x9dc148866503be 0x77e2ff87890e76)))))))) (q (q (q (q (q (q (q (w 0x32ac0a680f318d9 0x30f414a82970baa 0x11940ef848108f6 0x1d444eb878b0caa) (w 0x17fc3c08ddd0f0e 0x16455341df84ee 0x8f46e9847c80b3 0xa7c121832f0523)) (q (w 0x377432a8cab0482 0x1e2c35780590f02 0x156c0e286668483 0x5040a283a10746) (w 0xfec68987c6828b 0xa6461e81451872 0x247c3bf8941065e 0x1e2439d878113ae))) (q (q (w 0x17520a2c5fb0482 0xe8a14bc5dd13e2 0xa5c61c814118b6 0x1e1c3a8891f0516) (w 0x9043c586af00b2 0x1dfc4a086a10c82 0x37740a28a0d0486 0x1d520a0c5fb0f02)) (q (w 0x5164e28c47098e 0x1532120c25517d5 0x41409488c70b3e 0x1f7c2fc88f11ada) (w 0x1e04363895d04a6 0x37443ff89671212 0x42c1298d2d118e 0x23cc3158bf5103e)))) (q (q (q (w 0x38bc21388e08253 0x14c4094886f0756 0x207c07f8d77193a 0x4a6479862b17ea) (w 0xa5e41e8e3f1ae5 0x2aba094c4590252 0x4141298a7b1906 0x24c5ce87548623)) (q (w 0x1d521f5c12105ee 0xf60908181007a 0x5860b082f30831 0xf60c2803d1939) (w 0x13ec2848aa9118d 0x25044ae8e4911c2 0x1ffc4ff86bf0d8e 0x1d5408880e901c6))) (q (q (w 0x3bc22f803910de 0x144478808f0352 0x8fc0b083d902f2 0xf439f812107fe) (w 0x225457587fe81d3 0x6a40b0c45f10de 0x1441f583d505c2 0x23cc09080e9198e)) (q (w 0x3a601e873f17ea 0x2fd4479812102c1 0x12bc09c81a882c3 0x127c64e852902c2) (w 0xf601e873f01d2 0x21bc41e831111e5 0x327413682690b6e 0x6040c282df0eaa))))) (q (q (q (q (w 0x1cfc179819b0ffe 0x71c0908709041a 0x36402740e9807a 0xb417b82c90932) (w 0x5f43aa8039187e 0x48404b81ad0302 0x24c19a87e08073 0x32740c2877d011e)) (q (w 0x71c07481990072 0x10ec3de4039807a 0x177c2be8ee3007b 0x25e6d78c790c3a) (w 0x1c0c121836b0cd1 0x42465740e98c82 0x33406384708213 0x3362d58488818f))) (q (q (w 0x53209cc51914c1 0x155a05dc14b0176 0xad429741618186 0x1f8c55087ea82f3) (w 0x5842ad41998b7a 0x1fb41d387e482c3 0xd34244419b934a 0x5840fb855a838f)) (q (w 0xb7e2888b9883ef 0x1d5c293811b163d 0xea44e288010b36 0x15e414384ac85c3) (w 0xfdc1058b7a85e7 0x4445ce812307ea 0xfb6380863487d7 0x5a213c4c50ad9)))) (q (q (q (w 0x1572232c219098a 0x18c431a81230642 0x11ee28385650ace 0x12be10c8207009d) (w 0x5b227dc10b0e1d 0x230a293c0770a22 0x302a2a6c9a112ca 0xd8c706455d8ae2)) (q (w 0x199e76c886e8b7b 0x14ba334c06b1c01 0x3d12384c17702e6 0x8640cf816d088e) (w 0x18c20cfc04f1cee 0xec0b742198b22 0x14c429b88ce8077 0x1cfe76e83468e1f))) (q (q (w 0x144a3bec50f0db9 0x2a8c303884d1e1a 0x16944e388490772 0x20fa3e3c8510772) (w 0x20844288efd183e 0x212428a88530f8e 0x21443f38853001a 0x14c429b884a8f8f)) (q (w 0x18ac6bb8cbc8fc3 0x1f1e6be87c6917b 0x1f1a460c9e90f61 0x35b441f4187830e) (w 0x233630188509197 0xed43e388cb1041 0x232e42881870756 0x356c42a8d090e81)))))) (q (q (q (q (q (w 0x232c42485190ae2 0xd841da8821119a 0x21440c383ab107e 0x143c6b688489197) (w 0xeac410883f1196 0x21440c387c7076a 0x107419281b29197 0x3bc07f8803042a)) (q (w 0x20fc266812b19e6 0x61c3e3805f1ada 0x39f4282884d1196 0x61e428850f1092) (w 0x20fc0d9c7d10e0d 0x2084095858d0b76 0x21243e387af030e 0x141442684cd0a1e))) (q (q (w 0x232c428860710a2 0x35ec0598854830f 0x3fc70a442d885a 0x233600087c69197) (w 0x23466be800d10a5 0x61e0c38a3f0f8d 0x21340c3842d1005 0x21442d4860b0a12)) (q (w 0x234442488cd1086 0x10b63028850830f 0x78c34d83691081 0x214409588550466) (w 0x13346be88530f8e 0xc4441f842d0a32 0x233442187c710a2 0x61c41088d11092)))) (q (q (q (w 0x61e4268d7d10a6 0x23444248e2f10a1 0x1f446d64187830e 0x2084188883e8467) (w 0x210c0c383b50756 0x214c3e38851119a 0x341466c41879afa 0x1444232431197e2)) (q (w 0xbce28e82f2885b 0x5ba062c0c5068d 0x2a4039819f16d6 0x26d2039c4cd0a22) (w 0x4bc1d0419f86da 0xd0c14a847d0262 0x3142e943438cee 0x2d2c0c340c58baa))) (q (q (w 0x74013829c868f 0x183c30882c6803b 0xdb62fd8186858f 0x1e12307c37319cd) (w 0x19de0b281251592 0x18aa3e3c53b0c55 0x89c40b47d18fc2 0xa406e8641021e)) (q (w 0x19e478084e109c6 0x3c4c65f828b0ce6 0xd0441040dd8002 0xa2a2b5c83f0ad6) (w 0x34ec20385830182 0xf6c1b4838106fe 0x260c1ce82fd0ad6 0x17ec3bf878b1282))))) (q (q (q (q (w 0xffc42287af060a 0x200c63183db06d2 0x3060c387d1137a 0x61c0608b1110a5) (w 0x41a060c1870dda 0x1ce46a88e8307c6 0x58a083c983124a 0x9fc2e344018802)) (q (w 0x31c414f44078ec6 0x15ae0fa8de0853f 0x1ac431e85830585 0x27bc0e0847d0516) (w 0xb0e4a08361162a 0x32fc358c3e3073d 0xa041f08e748ddb 0x1f864a2894111fa))) (q (q (w 0x18f47358e3d13fd 0x48c5c7481797c6 0x214605a83450982 0x112c2e0812d0585) (w 0x250458a858f1756 0x1ef2466c571128a 0x313c37548d18aee 0xe741b584ee8dd7)) (q (w 0x17542ee830b0aaa 0x1bac2c083e10662 0x133452e843b087a 0x18a43df884a91a7) (w 0x129c0778c389097 0xa7c11f8659072e 0x1af463548d5941a 0x1d6c3b184a7094a)))) (q (q (q (w 0x235413d830b0b8e 0x1ebc1b88e331042 0xffc1828001108a 0x1cec3c0891f0d5e) (w 0x304420878b0f12 0x212c24687d114ba 0x1e1c3a881870baa 0x129420346bd86da)) (q (w 0x129c61c86ed1cd6 0x25aa203c30b06c2 0x315246ac1e107c6 0x23342e348d987c2) (w 0x129420386f50ec6 0x3c4446a88d908fa 0x175435e883f06c2 0x250406088450f5e))) (q (q (w 0x247c3c589830efe 0x29743c4873b0f02 0xdb43c38751030e 0x101e425848d0fa2) (w 0x39ac34b822b0585 0x133c61c852301f2 0xd8448f84a70ab6 0x8ac376847c8457)) (q (w 0x20fc1b08f110802 0xd0419888211c66 0xc1442287af080e 0x1dfc4a0878107fe) (w 0x1e2c4c187890e76 0x61c52e80c11082 0x1f441b687870ea2 0x18fa115c84b091a))))))) (q (q (q (q (q (q (w 0x23ec426844b0aee 0xc143d786f108fa 0x251438f894107fe 0x1e1c3a88a5d0efe) (w 0x212c24e87d106da 0xcc411588490c52 0x18f2161c3411042 0x20fc12482c30702)) (q (w 0x1ebc1a088211c66 0x260c1ff8305108a 0x30f406088410f16 0x275c1158cb9087a) (w 0x20fa161c36d0f02 0x3a43f888211c66 0x170c2d9828b033e 0xb0c2ea88d50b62))) (q (q (w 0x12042b98cb9087a 0xc1442287af0456 0x1e044eb877f07fe 0x61c52e80c11082) (w 0x1f441b687870ea2 0x182060c84b091a 0x119c2e985c70cba 0x9c1a083311972)) (q (w 0x2acc5a384350976 0x297406088370646 0x1e044eb891f0002 0x1e1c3a887890dfe) (w 0x3060c387d106da 0x48a074c5b10b5d 0xd1c429419f88ca 0x272a060c0c10457)))) (q (q (q (w 0x46c30742c383ce 0x210c1d483990722 0x39cc3c043058182 0x8fc2fe8e7d0e86) (w 0x15021a3c305030e 0x21543158861093e 0x210c1d48e050f7e 0xdb63f386290182)) (q (w 0x1006288821b02dd 0xe4c307806d06da 0x210c3f383470752 0x275c3d6406d8182) (w 0x61c2fe8781123e 0xc1411f806d01de 0x39f44e0406d8fce 0x90c0324305830e))) (q (q (w 0x198c2bf865b0c82 0x304405b80890bca 0x275c0a881971916 0x10f432a8691123e) (w 0x27043c587810876 0x1ebc0f380ff0bf6 0x3fc1828459108a 0x1b43e888bd1006)) (q (w 0x20fa036c22b030e 0x8ae0c3806d16ee 0x4144018c7f0fcd 0x30442180ef0216) (w 0x2084541806d107e 0x1b441f83610456 0x6c3f34305830e 0x20fc06088430d3a))))) (q (q (q (q (w 0x8ac410818700da 0x18d41f98445170e 0xc14424822b1042 0x1b441f80c11086) (w 0x1f9a115c855030e 0x17f41d9878b1a16 0xd341aa83e9014a 0x21545bb882106c2)) (q (w 0x20fc0c380c11086 0x36143f340a580da 0x2ddc41080a50d3a 0x8ac426806d107e) (w 0x2e1c0608843030e 0x1b60c3806d107e 0x12052c73f1331 0x19941d04005838e))) (q (q (w 0x61e28881a28183 0x2c7c1c983751d41 0x13ba0d1c293074e 0x30e43de41c78a8e) (w 0xc1612c85848457 0x296a1a3c6931045 0x1b0c030433d867a 0x79629881e4869b)) (q (w 0x11f21b6c4a508ed 0x2b620fac1e103ea 0x2c4c61343e981fa 0x56c22a841c880f) (w 0x20144c2806d069e 0xb8614983b305c2 0x49c31e86590f6d 0x195400d8b0b0296)))) (q (q (q (w 0x202c08087870ea2 0x17fc3c589830f4e 0x11560d38249020a 0x9d43ac851d00e9) (w 0xf64059839d016a 0x6c0ea880f0832 0xd3c0d3823f08aa 0x202c4c2810100da)) (q (w 0xb843f1894106d2 0x1e2c4c1877f103e 0x111203ac2930bfe 0x69e20b841d07e6) (w 0x11143df85410411 0x26fc3df42e1869e 0x87406782750a82 0x10541ec80b3073a))) (q (q (w 0x35dc1d381a705c2 0x1d4402862b0c52 0x1dfc4a08369103e 0x2c4440e40758bfe) (w 0x10ec335407580ea 0x207a170c571086a 0x11963e784558b4e 0x203a03ac0751036)) (q (w 0xc4c02744779472 0x105c20e83fd03a2 0x12241f88a288903 0x25a0d3c3b3034e) (w 0x3bca04bc61d0c22 0x18cc2df85950e9a 0x67c31a449d87ea 0x129e0f68992833f)))))) (q (q (q (q (q (w 0xea267c3f507a1 0x11d44e6847301aa 0x356318886e8077 0x11ce74187e10dc5) (w 0x1b7443783ed01a9 0x174441140d590be 0x181c1ec813d1e7a 0xfb451e885887db)) (q (w 0x11d6298886287db 0x2d1a277cd770c56 0xf6406a84ef1ca2 0x14dc23a44ef90b2) (w 0x216472684ee88eb 0x21b430383b71e7a 0xfb65d7813d07da 0xfb226fc4cd09bd))) (q (q (w 0x43f444ef8a26 0x136409b84fe8a47 0x15c52c8865111e 0x4de06a84590fd2) (w 0x2162291c50d0a45 0x1bec34145778002 0x16be02f84bb0ed2 0x16be2d784bb0bb1)) (q (w 0x1d9c2d8c9d71565 0x208c2ec85770f9e 0x15da2d7c4bb0b5e 0xda442b45c38b4e) (w 0x17461ec83ef073e 0x201479088110c55 0x1b400688cb10da 0x208c02f83370bb3)))) (q (q (q (w 0x16bc2bb85c30f9e 0x184c1b486988b5f 0xcbc2a58cea8c1f 0x174c2ea84f10aaa) (w 0x1b443a88a910e4a 0xda45d684cd0d9e 0x17342df89d110ae 0x4ac2bb8d731046)) (q (w 0x174431a455599a2 0x1b4c09585770b9b 0x155422388ff0e4e 0x142443284cd0b86) (w 0x13822aac5af10be 0x170e21a85af899a 0x6ec25f85e70181 0x13c40a784670afa))) (q (q (w 0x1c7c32a86fd125a 0x170c389871d0e32 0x17c679810301e6 0x10d409584cd10b6) (w 0x219409585cc8183 0x13c62bb85550a0a 0x173621a84cd1b85 0x217c2e686cd09e1)) (q (w 0x155428288650a1e 0x30636680c089e3 0x3022aac4f10c0d 0x15541da88230b9a) (w 0x30627880d50aee 0x4dc2c8832d10c5 0x180c30383b51046 0x159424b8631027a))))) (q (q (q (q (w 0x13c410e801701ae 0x30443286350166 0x88c2ec40c18aee 0x119c37c89d700be) (w 0xed4411805f086a 0x35406084bb0c0e 0x1b2060c57709e2 0x1c644968223079e)) (q (w 0x3343e7882309c2 0x10d425d84cd1ad2 0x1454286885f10ca 0x1fa41db83ed09de) (w 0x145406a40cd8182 0x26a42d240d590be 0x1d4464340d78bea 0x35c41184e10e32))) (q (q (w 0x144c43284cd086a 0x21644f483ed0a46 0x3043f480d5019a 0x1be44eb8dc68183) (w 0x17c21a8cdd08ce 0x356060886e819b 0x220206bc5050c05 0xcb65b8813781aa)) (q (w 0xfb6644853b1025 0xafe1f68537057d 0x2bf400b846d0c15 0xd3c3ff851302da) (w 0xf3c2408a27083a 0xe621f6c3ab0f82 0x2f1c57a89eb05ce 0xfb2236c31f098e)))) (q (q (q (w 0x10743e0846d0a86 0x23821f6c3ab082e 0x11b647980fb045a 0x12061cc82e70351) (w 0x1f041e786f708d9 0xeac1f6841707b2 0x50c139853e87db 0x2f1c240811d08db)) (q (w 0x73c26383ed0a86 0xeac20b841d063e 0xe64136846c839f 0x131c10a8bc7034a) (w 0x150c2b18606834b 0x6961d581cf034a 0x1f920e7c6d70fd9 0x17142ea43ed8002))) (q (q (w 0x16463c823d065e 0x1fda240c27b0482 0x260c5ad44ef8002 0x14362bc82ac89e3) (w 0x5400580130855 0xe6e1cd84048a47 0x3b229dc5110acd 0x220a2a1c4db01de)) (q (w 0x14cc15f45559c0a 0x4ac67f8f1c8ac7 0x11fc34a81fc8aef 0x177418085d283fb) (w 0xa5e14b889c8603 0x1fda2e2c3290c55 0x14142e8c7f309be 0x24d463945d98a1e))))))))) (q (q (q (q (q (q (q (q (w 0x41c79e465d8bb2 0x264c3cf83410fca 0x1a0e3d187ef0c4a 0x362a34ac4c700d9) (w 0x14dc74346999312 0x24b446b469d8a62 0x18aa35ec9850d8a 0x114443d469d8d3a)) (q (w 0xf74198828a8d9f 0x32c21eecb5d07be 0xcdc2ea43df821a 0x1cfe254847c8df7) (w 0x100e3b889250805 0x1d363158d770a81 0xc9c110863107f9 0x107466681cb05e2))) (q (q (w 0x9b41748777082a 0x181472a86290d3a 0x1ffa0e5c3ab098e 0x32409f42218b4e) (w 0x18d426381cb079e 0x10a42e2874d1afa 0x1ffc0f183ab0d3a 0x72e6bb8e86827f)) (q (w 0xade29582b70ffd 0x15f472e8431018d 0x15bc193859305a2 0xbba063c5f30b3a) (w 0x1ddc168826d011a 0x1fcc063837506e6 0x1e0448f89d719de 0x1efc05983530bee)))) (q (q (q (w 0x1ffc31a86310b56 0x18a409f87fb0442 0x72c31582b70a52 0x31e1018ef28167) (w 0x72e26184a50e21 0x80e2fe8a9309a9 0x1abc579801d0179 0x94c3a989830da6)) (q (w 0x28da00ec27b1de6 0x886314862b0a62 0x5ba15bc3a9079d 0x582071c16d01c6) (w 0x19e423f872d0aa2 0x30e42718f010cf6 0x81403643cf9582 0xbbe177806c840b))) (q (q (w 0x27ba1fec1c50c19 0xaba252c30b061a 0xaa615382a900ee 0x1b2002c0050f41) (w 0x17bc26e42c98592 0x86c28385668987 0x137650e806c898f 0x1b04058835500a1)) (q (w 0xe9c7024051875a 0x17162128c108b57 0x3072055c5350155 0x247c4eb84e30bca) (w 0x33342c583968c1b 0x18da33cc3750226 0x213c03646c18b2a 0xd4e1a9806c8e23))))) (q (q (q (q (w 0x1b2133c26700d9 0x9b4036435186a2 0x996132806c84db 0x1b2134c26900d9) (w 0x16dc03642f785ee 0xbd617a806c8b6f 0x9ba1acc2d306b1 0xd3c036426f85a6)) (q (w 0xb2e165806c869f 0x1b2049c09300d9 0xba403642e385c6 0xbb6176806c85d3) (w 0x1b204cc2d30131 0xbac03642e785ce 0x236046806c85d7 0x1b2047c08f00d9))) (q (q (w 0x284c0364759937e 0x1e86517806c8ec7 0xb3a3d6cb3500d9 0x2e6c03642cf85a6) (w 0xc7e18f806c8f5f 0x1b23dbc2d318f5 0xd2c03647c19a46 0x1e603c806c8697)) (q (w 0x1b23e8cd9100d9 0xb4c1ab415b82b6 0x1f86169890086af 0x1b23f3ca4100d9) (w 0x48403648039a66 0x2046772806c8243 0x1b2410cf4300d9 0x39b4036483f9416)))) (q (q (q (w 0x15602a806c9083 0x24fa421cd8f00d9 0x1724036484585a6 0x1a6034806c8b93) (w 0x1b2269c4d300d9 0xd2403641c98392 0x2126623806c8693 0x1b219fc33f00d9)) (q (w 0x51403642b98572 0x212e78f806c828b 0x1b21f5c3eb00d9 0x3d6c03640398072) (w 0x213e42e806c909b 0x1efa333c2d30ccd 0x19a403642d385a6 0x6960d2806c8cd3))) (q (q (w 0x1b2110c22100d9 0x1f4c03642b7856e 0x18a4169854080db 0x224a3dfc62b1aee) (w 0x247445b47d388a2 0x144c48e48538762 0x9b43aa48558c0e 0x1a541c9839906ea)) (q (w 0x1334095818a90bb 0x1ffc42e80ef00be 0x181c37b851311c2 0x27c44e883d118e) (w 0x298a0c5c85310aa 0x143c3034861886a 0x372a0c5c8530316 0xd2a429c7fd0cde)))))) (q (q (q (q (q (w 0x213e0c583ab109e 0x133443085df15d1 0xbba430c7f70fe6 0xbba189c3190626) (w 0xc4c31983150636 0xd6c2c385a4862b 0x18c448d82d105de 0xc541b886950c6a)) (q (w 0x34c1ba811f0066 0xe643038513109e 0x88208fc18b0722 0x213c18ac69d0002) (w 0x2fb218cc6070a26 0x2f1c3a4880912ba 0x224c446876d1562 0x3bc430431b8002))) (q (q (w 0x1ddc3fe83750726 0x8fc13683190636 0x14142878513023e 0x47e42786070d2a) (w 0x8c4496856f0af9 0xebc2708ecb0e32 0x1fcc2668435047e 0x143c22986010fee)) (q (w 0x306a18cc3b10a0a 0x1fcc55887450ed2 0xc641a08b170dba 0x213c3f6818b047e) (w 0x47c1d883af0fca 0x2b840ea88668633 0x2c6c06987e30d06 0x17d41a08a811106)))) (q (q (q (w 0xebc3f2884f0fda 0xec43fe811f0762 0x1ff42ec8319023e 0x303a18cc11f0762) (w 0x6ec25f81fb0cca 0x40c5d4814f08ce 0x1a9c37c80ff01e6 0x173467987210cfe)) (q (w 0x17c00084cd0256 0x2c9c35340f3886a 0x6ee10c8e24829f 0x223c37f844708c5) (w 0x1db455884d90e92 0x1d8c1cb883f047e 0x5a0fdc84f01a6 0x2c9c25a867f1ea6))) (q (q (w 0x7ec40480ff019a 0x224c06b85050376 0x1df4446805f01e6 0x209c3dd88890316) (w 0x213c000811f075e 0xe8c342888281e7 0x16412084810f86 0x1abc3b286a113ae)) (q (w 0x1d4c3a789450da6 0x16613d85f503ba 0x275c3b284810741 0x25141af86d30d5e) (w 0x77402c87530e9e 0x3cc13d88890316 0xebc4278001104e 0xec418a8319023e))))) (q (q (q (q (w 0x1f8a02cc84f023e 0x132079c80f0f2a 0x226a08fc0130016 0x4947b3418b9446) (w 0x28fc449846b15e2 0x223428c857104f6 0x202407f81e70d02 0x6ee300862b1d2a)) (q (w 0x1a044468bd1149d 0x18ac74a880901fe 0xda441381bb03bb 0x146422885a283f7) (w 0x191c56f8a8b1126 0x1d146458c790c82 0x1cdc3cc8cd90e2e 0x2234662861d0d9a))) (q (q (w 0x7ec44d800d0c26 0xdd43b680190732 0xda41cb85ef0be2 0x22242fa8b1b1106) (w 0x34dc41387630f76 0x220a0fdc059039e 0x184c40486210992 0x187407f81030bc6)) (q (w 0x222466286cd1406 0x345e8888c8433 0x1e64381876e8483 0x40c2a382190876) (w 0x13345b38ba909c2 0x1c944ae80db0f76 0xc5653d873b19b2 0x146452f87470431)))) (q (q (q (w 0x336418a88930482 0x29ec446895d0e76 0x34dc41385f5001a 0x7ec136876d047e) (w 0x86602c81cf0ec6 0x40e21e81031555 0x14a440489770375 0x18ac5668e9503ba)) (q (w 0x6ee02c81cf0c52 0x1640e78c2f03b9 0x226c0dd8719125a 0x1db41ba83930432) (w 0x209c0fd823f04da 0x5120ddc7631a6e 0x12ca0fdc91d0762 0x181c28a86e10682))) (q (q (w 0x27144248399047e 0x8663b180590762 0x16fc120cd4f0815 0x1f8c318899503da) (w 0x1ff431583410652 0x7ec00080590432 0xf6432e87e283f7 0x8661eb83d10302)) (q (w 0x17aa18ac1ed0d05 0xb1c13b857506d6 0x43c33a86730c86 0xa421d82190566) (w 0x1fdc26684e309c2 0x1fbc3d186dd0b3e 0x220c000800d0fe6 0xd0458b85f51502))))))) (q (q (q (q (q (q (w 0xc5406d8a7b12ba 0x381411f826d009a 0x2a0444183711636 0x42fa837d0682) (w 0xa602c81fb0ec6 0x37ac67c87b10dc1 0x212470288830c26 0x7ec01483b1138a)) (q (w 0x3d52014c5f50ec6 0x34dc3f283b1138a 0x7ee006882c821f 0xb8210cc00d0fe5) (w 0xa408742c7887a 0x297a014c1bb0002 0x18743d887990e8a 0x1de4309800d0dc2))) (q (q (w 0x834174841c821f 0x164087874d0c52 0x8fc2fa8e051106 0x9b41c9837504e6) (w 0xa43b183ab0732 0x6ee217885c821f 0xba63a6862905d2 0x9b43b1827300b2)) (q (w 0xeac1c983750732 0xeac0dd43198052 0x8040d841bb8052 0xe640dd82e7063e) (w 0xa418c81a50756 0x1b84717875e834b 0x6943ab8681147e 0x1cf4087877700b2)))) (q (q (q (w 0xe4c1ba87630346 0xa41d5839904da 0x43e3098ae88053 0xa408986950ef1) (w 0x22fc4518814834b 0x2be453c8a050e6e 0xec45518efd0a2a 0x1fcc51c87e48377)) (q (w 0x1e6438b81bb062a 0x40068f390c4a 0xa406980ef03da 0x173c57441bb80b2) (w 0x205413284cd14d2 0x46c0898aa30eae 0xa407787e30762 0x34c0dd85f50002))) (q (q (w 0xd0412041bb8052 0xc8447585bb0fca 0x18d431889950b7e 0x34c48e87e303da) (w 0x90602c80010052 0x35dc31582730a81 0x46c1d880590d2a 0x46c0d280290226)) (q (w 0x34c0dd82410762 0xc9c0ee41a58052 0x209c294838b0be6 0x18c419088eb0b76) (w 0x34c6bb85410c6a 0x73c315889d0052 0x22320ddc1a500b2 0x6ec30285190d02))))) (q (q (q (q (w 0xc8447585bb104e 0x202444e86350c62 0x1640e7802901a6 0x6940e7818b034a) (w 0x34e014805901a6 0x20f440f8681118d 0xeac02c82b903c6 0x117c40f418b81a6)) (q (w 0x1a0454f81d50696 0x1a5401480ef00b2 0x1c7432a80d30756 0x69601480ef1552) (w 0x69469e898f1001 0x69606983ab00b2 0x1094348888b0379 0x10ec3cf86cd0982))) (q (q (w 0x244c53c8439087a 0x24a2087c10f1996 0x18a20ddc6310b22 0x2f1c67141dd83de) (w 0x774429810f101e 0x7540a98d410376 0x231c3e2882d0696 0x17d40c58883034a)) (q (w 0x1a5401480ef00b2 0xeac7178605027a 0x1e404f410f81a6 0x28fc40f407981a6) (w 0x14620a9c45f11c2 0x145c0a986050b4e 0x16409e83ab0c0e 0x34c1d586950052)))) (q (q (q (w 0x16403c810e80b3 0x1fcc71787f680b3 0x1ff4309800d140a 0x9b45348883027e) (w 0xeac02c80ef0bea 0x1ff203cc02901a6 0x181409f85191bc6 0x8fc01483ab01de)) (q (w 0x1e43bb83750d5a 0x16406983ab0d2a 0x4fc00687fc80f3 0x34c02c80790fe6) (w 0x1a541a5815880b3 0xa402c80d30756 0x1e40af860680f3 0xa402c80d30756))) (q (q (w 0xa456087748053 0x22a42ee405981de 0x1664648834302aa 0x15fc33587bd0c7a) (w 0x17a42f284d118f2 0x275c3a88c3909c6 0x1e1c4a08945123e 0x10f421d877f0f02)) (q (w 0x116409e89c10bfa 0xe4203cc50b01de 0x20c475083ad1c4a 0x1643af850b00f2) (w 0x107c139842b033a 0xa43ba814308ae 0x20c4750897480b3 0xe7406e839e80f3)))))) (q (q (q (q (q (w 0x1db44de83db01a7 0xea41af888b021f 0x2c6c1cc83971a7e 0x1dfc4a08457083e) (w 0x1e0448f878b124a 0x1e42fe87890e76 0xa43ba82730286 0xab41c485f2827f)) (q (w 0xba40874153833a 0xe4c69f835f1116 0x1cec09f81531c0a 0x1e244a08925123e) (w 0x17f43bf878b0f02 0x50c03c8457083e 0xa43ba805904e6 0x2c6c5888d3e80f3))) (q (q (w 0x1de402c814304e6 0x166014877500f2 0x8fc03c86870ef1 0x16602c80290eea) (w 0x3dc27140798dc2 0x32fc647410f89a2 0x794315413f86d2 0x47e00a811e8287)) (q (w 0x3b2a0a9c4cd0365 0x5742b64155899a 0x57600087f282b3 0x1ff4266871b09c1) (w 0x62e00087fc82bf 0x16ea0d2c12f0d61 0x1c4c06a871f1a9a 0x20ec07f89c902a6)))) (q (q (q (w 0x6ce3fe87db11be 0x6520ddc531057d 0x70c2a84195837e 0x39ec59c882083df) (w 0x12ac3f142418242 0x99623288090002 0x12ec5518d691029 0x99400087e308ee)) (q (w 0xa2a132c4651012 0x9942d242ad8b06 0xae6000880884cb 0x9941dc83b50fc6) (w 0xdf42d383ba84cb 0xae2173c81f04ca 0x1f8c17380c10756 0x2d9c40a40c1903e))) (q (q (w 0x203c363859f12ba 0x3540828d6d15e6 0x1f8c00088090756 0x30613288010182) (w 0x9944008c1f1039 0xb9e0dd862a8573 0xc8425742e98c36 0x35417482b8862b)) (q (w 0x202218cc0c10762 0x1e3440083b70d56 0x3041d880d504ca 0x2d1c75787668637) (w 0xc6418d87d9101e 0x35413288010682 0x3041db88090762 0xae630d82b88183))))) (q (q (q (q (w 0x181428c800d101d 0x144c07943198182 0x2d1c6a080d70c16 0x1da419b80c108b2) (w 0x93c18c8a5f0e8a 0x200415c80d50052 0x78c40340f384ca 0x1f8c48c89131012)) (q (w 0x304303827d0a1e 0x1d143cc874b124a 0x3cc407824f14be 0x3540148319103e) (w 0x3ce13288010572 0x1abc19b8bef0fc5 0x14644078ab10e96 0x304014824f0c0a))) (q (q (w 0x203215cc2651002 0x207401482b90f7e 0x133476140f381e6 0x35b43f18aa3102a) (w 0x35428c880f086a 0x994400860501e6 0x30640f89e90182 0x105a079c3a714d1)) (q (w 0x2d2c40d426587de 0x1cc02742b98182 0x1e0448f877f0e3e 0xb9e173881c80e7) (w 0x206c4008c19018d 0x204a063c81f0182 0xae440e85b7108e 0x14c429b88128633)))) (q (q (q (w 0xae440e83190c4e 0x1e2c4c1836112e2 0xae6060881b0bfe 0x2fec1a281b703f1) (w 0xf6c1b48c63073e 0x24943bf89410f4e 0x30440d85ff0f16 0x20141d684730332)) (q (w 0x43f180c70572 0x662063c4551012 0x160c57b4199875a 0x202c0cc88050702) (w 0xa2c4c180010fc6 0x34ec23987a716ba 0x17fc3c58925018e 0x30440d84551012))) (q (q (w 0x394c5c6829e836f 0x207c000827b0682 0x196c3c387510d5e 0x11cc3d38b5d0516) (w 0x1e2c49280c71a76 0x206c22a88090bfe 0xda406941f98182 0x7e440081b707b6)) (q (w 0x250440587a708e6 0x247c3c589250efe 0x17fc3c4873b0f02 0x2024060881b018e) (w 0x3a0c06e40c788aa 0x247c39d839d073e 0x1e043c48941124a 0xda42fd877f0f16)))))))) (q (q (q (q (q (q (w 0x18d41ec88130a62 0x202c3d3862b1aee 0x207c40380c11036 0x1d603a880081a7) (w 0x175423e82950951 0x1d441ce888b027e 0x1e1c4a089d70e76 0x17ec3bf87810f12)) (q (w 0xf642df836900ea 0x10a431a80b50c62 0x202c3d385410a3e 0x186c0dd80c11036) (w 0x6de30d81ba80eb 0x207c3158d7700e9 0x1d640380d31012 0x1f82069c6150f21))) (q (q (w 0x166c3e08f2701ca 0xdc42d580f3074e 0x206a079c8010786 0x20141b080c10342) (w 0x3ce03a880901e6 0x3ca0d0c4310c7d 0x200403a8809000a 0x299424a881281e7)) (q (w 0x147403b850b08a2 0x20dc733846683f3 0x10d400088510976 0x9ec0dd847a84f7) (w 0x7e440784351596 0x247c30d880b0f4e 0x1d443c486ff0f02 0x30440d85ff0f0e)))) (q (q (q (w 0x1f8c0cc880507fe 0x440080750786 0x206a0ddc0c7103e 0x6ec40a80c11eea) (w 0x1d4288819e83f3 0xcc46ca8580833f 0x2cdc3f888d904f7 0x2f8c238844714ae)) (q (w 0x3bac2db862d0936 0xae61b081a5091a 0xcd40c485430705 0xaac034823f0eae) (w 0x18d42cb812306a2 0x111c5a481250c62 0x1e2c4c1877f0e3e 0x1724060881b0bfe))) (q (q (w 0x113a034c0c700ea 0xd4413a82ab0b16 0x18d41ec812313de 0x214415c881300d2) (w 0x250440587a7033e 0x247c492877f0e3e 0x1e1c3a8878113ae 0x147440f81bb102a)) (q (w 0x7e44078077018e 0x20146af83611e22 0x260c03a83c30332 0x30440d85ff0f16) (w 0x3cc00087e31002 0x28e0518c6080d3 0x20542f484511245 0x2c6c0778b6709c6))))) (q (q (q (q (w 0x203c1eb83d905c6 0xb4c294852b16fa 0x35dc173854119de 0x31c1b8862b0c52) (w 0x1dfc4a080750c36 0x17fc3c089d7123e 0x1ef203ac0c11036 0x259c03440c7838e)) (q (w 0x206c2ff878b1306 0x1a603a88050182 0x5ba03accbf0cc9 0x9c2035c11b00d6) (w 0x147403b82f30266 0x2ac42208d1a81e7 0xada0ccc9d7123e 0x1a456b419f8436))) (q (q (w 0x206c2ff8781129e 0xbfc4f740698182 0x30625285d505fa 0xffc1d989a51045) (w 0x22ac5a386088377 0xa404f883d066e 0x1e643cd87450ea2 0x1efc47941c78c4a)) (q (w 0x71e0c78029038e 0x6a463a81cd02c9 0x8d41378035005e 0x83408c89ed1df2) (w 0x71c0348bc71dea 0xeac014809f101a 0x73628c88c6838f 0x184c5718e030976)))) (q (q (q (w 0x93446341f9849e 0x155430281f90252 0xeac014824f066e 0x7e6478809f107a) (w 0x186c0948d2d118d 0x378c0e6423581de 0x181411a88f3001a 0x20f412781f901de)) (q (w 0x23c41d58029013e 0x73448e889c839b 0x357411141cd827a 0xeac303850f118e) (w 0xcdc1278001113a 0x23c4014809f107a 0x3c2c42a41cd839a 0x71c36b83b1118e))) (q (q (w 0xa412781cd0ffe 0x7e604f883d11e2 0x1b5c0fc8a6b0f61 0xa40e687ff038e) (w 0x71e04f883d11e2 0x1b0c2e3843d1455 0x93c00086990b0a 0x29dc15082791982)) (q (w 0x1abc4eb87510536 0x17ec3c587810f0e 0xccc12781c708b2 0x71a0e6c09f107a) (w 0x14dc42541f98bf6 0xf5a073c0e7046b 0x1d8c58d818905c6 0x12d40ac818986e2)))))) (q (q (q (q (w 0x39c31785dd193a 0x1e1c3a88511046a 0x5144438371067e 0x24941a08c6311e6) (w 0x20f40fc8b710f16 0x73400087ff013e 0x35dc1ec881881cf 0x39c0f68c5f0c56)) (q (w 0x318c479888706e2 0x1e2c492818f16e2 0x27c41e834103f2 0x189447940e7838e) (w 0x253c0738069191a 0x1a2073c1f90f02 0x1e0c0e34159842a 0x1a40878096839b))) (q (q (w 0x22e43ef81cd0072 0x1e044a789d7123e 0x71c04f883d0bfe 0x5161d48144812f) (w 0x138a04bc09711e5 0x32720e6c3d9084a 0x19940a08235108e 0x734533817101c2)) (q (w 0x195448f81d7190a 0x1e2c3c08ddd1282 0x1f7c2fd80ff0efe 0x1ffc04f883d1172) (w 0x38604b81c7028a 0x1fd423e82430951 0x222c64c8c851872 0x250432a891f13ae)))) (q (q (q (w 0x1dfc3c587811bba 0x22e43ef85fb01fe 0x1ffc04f883d038e 0x22740708887028a) (w 0x50466c81de81c3 0x1e244a0873b1932 0x1f1c0e6c5ff0efe 0x20f40e388b90fbe)) (q (w 0x1a401c8887013e 0x25c0a287ff01c2 0x25bc0b44039913a 0x71a04bc5110802) (w 0x27c41e824f0d0e 0x27c22188f2813f 0x1e0201cc0e70072 0x71c04fc5ff164e))) (q (q (w 0x21201cc039118e 0x30e2042c3370496 0xcdc5a340e18216 0xd8c3098cfa81cf) (w 0x4a630d8128828b 0x10c412482e10c7d 0x2ec450a84e311c2 0x1f7c0858ddb1382)) (q (w 0x247c3bf89451172 0x1e2c4c18f110f02 0xe443783610bf2 0x9d43d0889482d3) (w 0x1b41ec89ef0cee 0x8341d9803910de 0xdb 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,532505),(1,14942159955973048942596),(2,106115422822553),(5,14631403653),(6,1024073),(7,68723033800733),(9,14631403667),(10,14631403683),(11,118761215754336),(13,66525352861721),(14,33249260392969799452524550),(17,10330613559580208341014),(18,742845024405263641821975904272),(20,16711589932),(21,1603347994710392837),(24,8560176560494236450949),(28,2080949),(29,574469467639158569051425480840),(30,262470491705389885875275481092),(32,66525352796201),(37,3800322045598761295904),(38,729666712316706881),(39,11678236816),(40,869297544567791769),(42,59243600827226212229226540),(43,13423403111),(44,497706605663494643377693794348),(46,17047715961),(48,9740061028098951421956),(49,9740205143287027277828),(50,9740205152083120300036),(52,1277980),(53,65288783476253552574406789),(54,6288175909008881307655331426279468),(57,7646966128089480362572028209528919),(58,7139648360801798185311219507920900),(60,448183261362363336670055039020),(61,900812295524974729),(62,900812294652502148),(66,11068393250537116868637),(69,5903665253400882323589),(70,79724056453164),(71,86321394720812),(73,86321126219820),(75,60755643707597870551171168),(76,918820095353978925),(78,463899901428957190),(79,991305),(80,972888033383817312),(81,33551602663442038795665414),(82,33618462729978162476002552390725594859320371298310),(85,9335038892431711117460),(86,131403519107230),(88,869299194237984937),(89,1139516820744765464),(93,46524927122264234894378948426043916294),(94,51513588684945581682548951117362937860),(96,202330943692847),(98,911157116735469715837681909766),(99,3813571725621935590524886969868332458448044036),(102,43985364394009),(105,1860045475479511090),(106,16711581748),(107,136904768675936),(110,263428731564401873766070409333077412315464628483317766),(111,434195),(112,186923084062749),(113,7969822190145161552008),(115,1657377994085605417),(116,1860047676180676658),(120,10478016363839172583443),(121,65289927264458114644082790),(122,66526963810336),(125,16711630906),(128,1387137825643896837),(129,1603468386736742405),(131,15975177641145563062278),(132,1603468387072319493),(135,22817251347),(143,119860458881089),(144,102815277228076),(145,140200551866512),(148,9372085537052865077273),(152,93702007797175801845317650),(153,968384431072108646),(155,25234407476),(156,1121506821087109222),(157,117658348609682),(159,1585437499646763039),(160,299610808393342567490192089094),(161,139101106602048),(162,68723436593188),(163,7261357682470699817241810026643486),(167,2433097),(169,391853303312621574),(170,56630687899684),(172,106113677393948),(173,869299194036559916),(174,109961363914817),(175,1134990674820104216),(176,193520556818449),(177,4464409339151407030278),(180,1144007224353300509),(181,995415926722871428),(186,2150123604822501335320604474130436),(188,17614096549201299390633528289851998214),(189,1270060728543592475),(191,990912328638914717),(195,990902431893364832),(196,71636935328343709438738476),(197,138548666662977),(202,10478178493425892171788),(204,229260523905097),(205,833265441161150488),(206,116009349562500),(207,9408708771836024586284),(208,7933005268139209703493),(209,869294245227429932),(210,1396163717603147807),(211,140200685936793),(217,623997043327993748080952672285),(218,2535538904591333826748918800777222),(219,139103052759068),(221,869296443176157224),(222,386573397766051760008220369900552618819588),(228,97318121750572),(229,237708971094869592689223008262),(230,36573585008962845939015686),(231,1121501872478748696),(233,386571736149927390751077813841637348081670),(235,1261024940040331284),(238,1139530565914525740),(241,1148554807130677429),(242,1139532214645293120),(247,1576312102422495255),(249,22818234455),(250,14462684238689358585862),(251,7139648369265127504370060723683334),(253,109962438090792),(254,237703832053155936910694285318),(257,4464296731016566087685),(258,869297544768987180),(259,88521357598816),(260,106113677910112),(263,88521223381088),(265,88521223315552),(266,106113677893728),(268,109961364348952),(269,106113677860960),(270,106113677795424),(272,1139516265283977260),(273,195717969059881),(277,6896281731501922140789411686694916),(278,4612118411824532512793),(279,15237276344752915423267),(280,8560307172579944472678),(281,47832312782854),(282,139101979017260),(283,131398149677092),(284,53880633597988),(285,21762362033678585266511876),(286,19948973277232295430979588),(288,614084757305430366784257458220),(294,328789163828871193),(296,118761685459091),(299,169328347815941),(303,1338767792904755849467804898082820),(304,29058572333),(306,1148524020402421920),(307,99517145063468),(308,92919806599212),(310,99516876365868),(311,756695457980252205),(312,70125667436400930001584260),(313,120407396073604),(317,111232981816202349886578735),(318,1121495824293109863),(321,10847144907794660253730),(323,92919941062758),(324,96218610196582),(325,1783450743219552262),(326,95668787273890),(327,6912647213),(328,46524318605406657152520180476988669956),(331,1144051199382126632),(335,732940295017587030204640067600),(340,614073876567266002845262094439),(342,163424105150047194584623218694),(343,136355079848039),(349,136902688022681),(350,8389042205),(351,995415372738592796),(353,544988886124961817),(355,108202661258625201956208646),(356,102816082649132),(357,102815814148140),(359,131403116462125),(361,15906594861),(362,229251731456020),(367,60755311598650549368684640),(369,130303604858924),(370,108312768168068),(372,16979329052),(373,130304007315500),(374,130303202009132),(375,792727003912568876),(376,15235039335),(377,968384432145981542),(378,1062942981554798636),(379,1062946280089681964),(384,24696717359),(386,195717633581101),(391,102266461053090),(392,436871705521192977),(393,860283747102195756),(394,1076465325107781728),(395,12483649703),(398,8338788606713825362083),(399,106114751643692),(401,186925097492500),(403,131407277744230),(405,202317521870893),(406,12080619572),(414,202316649439249),(415,815249399357677612),(419,6641584537800202944557),(420,869294244153565228),(422,13577992610543699042308),(423,106114751733804),(425,106114751537196),(427,105564995911725),(428,864788446912315437),(430,53331213262889),(435,4563836947),(438,28715309017115569353261062),(445,119860459159732),(448,20669964307),(454,1044959371652284455),(461,1441187618108006423),(484,11585104749883287748634),(487,58492928133412347631134909966630158342),(494,14611262511589399945222),(495,229251731496965),(500,1387137825308385305),(501,9408681737044121247788),(502,92369177813032),(508,66524816039984),(509,22817644564),(510,170430678081567),(513,13614845597633304985629),(515,1387210943368503321),(527,89070240825411),(528,2916419),(529,179227241136199),(530,93694813458895715388489732),(531,8117540280463371935840),(533,109412279795844),(534,110511187435616),(535,1148524020201029789),(543,507616170865179719199959908485),(545,2072621),(546,106114751733918),(549,179226167279687),(550,179227241021511),(551,1044959371652808806),(552,118210990497894),(555,89070240825351),(557,463910897350680596),(558,68727664615460),(566,9298154397737503719521),(567,765073241440473391080256208902),(569,6912745519),(570,1139532213839986740),(572,1751925545827958790),(574,1765436344710070278),(575,1805968741356404742),(577,1824016129241743426),(578,534855083523274103454310801556),(579,16913375451),(580,106114550341785),(581,3286111874179291240596150509764612),(584,66524816064557),(585,13135432902703831162916),(590,1148520721061117993),(593,1071984267951915110),(594,170431751823407),(595,563003284097728541),(596,1770110372666687524),(597,136901546942560),(598,8560307181928007909478),(599,95668317397088),(600,128107467563177),(606,1585320400047841297),(609,8375637053915691892838),(610,114912455172192),(611,990910128474759264),(615,1148520721263485098),(617,869299193835233324),(618,10330361346456203501573),(622,8707705475438841454636),(623,8389320777),(626,162730741145638),(631,117657945423937),(632,238047824551977),(634,972895731106521190),(635,66527366127661),(637,391853303312711709),(638,1805970391362158598),(640,1071980969417031782),(641,119311441666144),(642,136903762042976),(643,119311441272928),(646,124804368728166),(647,136903761928288),(648,119310501748832),(649,136903761535072),(652,136904835670118),(654,128106594902118),(656,56628808687661),(657,14631403719),(659,60755311598650549368701024),(663,262470491963644309505084358662),(664,139103053766752),(665,121510732996704),(667,139103053652064),(668,121509793472608),(669,990902429678772320),(671,1135028616763637857),(672,995415378107793505),(674,8120606756),(678,977365239832690760),(679,119989687923290146848423940),(680,1576312102422495262),(681,7674714822310257369228),(686,195719982555172),(688,121510599204960),(689,995381837633945628),(690,120960775757920),(691,120960775880800),(692,120960239009888),(693,193520556580881),(694,990910679237263456),(699,6936836650513678707587106868469766),(700,15235047526),(701,136904835407974),(704,175926222905376),(705,14647012061240331747334),(710,56630687899670),(713,131406874861670),(714,140203772993638),(718,115460667629670),(719,136903627710566),(720,881502777263537308564715806756),(721,8560307172579944448102),(722,136901547073638),(726,40134590570521),(727,22817726532),(728,27985240137),(730,169878908936224),(731,139104127393836),(733,136901345747046),(734,463903200769318932),(737,22817726537),(738,841892920752659649361747247108),(739,1648378493627318318),(740,842266049990410284),(741,968389382095683686),(742,27985109065),(744,963880281621635096),(752,972895730502123622),(774,229251194626068),(775,1715940184082235451),(780,1121524407165583400),(783,562982392571510825),(784,767542773920580879481858818052),(797,14351864145614343290884),(798,14499438098204019703812),(799,7933005282983690838118),(800,14647012050793696116740),(801,14794586003383372529668),(802,562984042241605658),(803,1783460091014545414),(804,15089733908562725355524),(805,7261357683376508504022022390677508),(806,8254824484),(807,20737663012),(808,3481897),(809,24696578095),(810,3547417),(813,3252489),(816,3219725),(818,19948788832312304915841028),(819,1603421117401063469),(820,70124486732194070666453036),(821,59485042142225497149419964613219368964),(822,136901748498601),(823,9298280537558255640601),(824,1121506821087338598),(827,455610297135174820404750958645),(828,1603401876015095955),(832,436889298781052953),(835,8389599268),(836,3219739),(838,3416349),(839,3514653),(840,3547421),(841,66527366062121),(842,101167217795116),(843,1878068121400131634),(844,66527835988013),(845,4501469469830082273302),(846,139098422247448),(847,864783491727204389),(848,170426852646931),(852,3449129),(855,3547433),(860,3481901),(861,3547437),(862,40136134271021),(864,140200484659302),(865,24696201225),(868,25300475924),(869,2287634973514098982932),(871,8781618563517690724451),(873,3547447),(874,3383611),(876,106115220512801),(877,136903627571296),(879,8781695132960982376550),(880,900808995714924616),(885,3813571725621935590526700506198746183715913734),(886,12987903997106685624351),(887,2875661),(889,3252551),(891,1121514517668733024),(893,202317521854505),(894,3481929),(895,3514697),(896,16040583271),(897,3652860692343604428804),(898,2804112281281264459785),(899,1531268958182088729),(900,2150123604822501389363800002658310),(901,164712783817983090487314029104781238353926),(902,911152885937940018193867456528),(903,1139547059998621792),(904,869297544567660588),(906,136903694557286),(907,3449173),(911,3383639),(914,3514711),(916,3187055),(920,95668317429913),(921,7084112727588498284569),(922,29015916919841163728584713),(924,130868655236269402019307526),(925,3514721),(926,756693807639068712),(927,881440511237309487990349889542),(929,66525017178132),(930,3449189),(936,3481969),(938,139648849559684),(940,7121258456904314716204),(943,963859390498111574),(944,68723033915437),(945,99516742271020),(949,810737003167514676),(950,864780198695960640),(953,1860053722890649650),(954,1116981777828708472),(956,1134996176338190460),(957,562982392571396116),(958,136902687375456),(962,170428463489046),(967,56630687899686),(971,983017480915911197966488092676),(978,60755311598653848641806438),(980,761200156850913382),(982,8117274541696272703532),(983,995408229403279404),(986,16040419431),(987,105556404969513),(988,1441205211434917913),(990,262470491963644302907209203716),(991,139098690691117),(993,6287710403050372086551845613469700),(996,3800322047248162955300),(997,972895730300870809),(999,136902151053414),(1000,828761849185247276),(1001,7416487439517048553536),(1002,299610506125025702532541022232),(1004,136902687793254),(1006,1607814207385141277),(1011,104466155331628),(1016,59152471417479920197521066491094630406),(1020,163421989087109479419942584324),(1025,1139541012483694636),(1030,136901345615968),(1032,74960190033175533304348716),(1035,118789506950252411580858374),(1040,5030582324290299192105206501277740),(1045,1121523862913359968),(1047,68723436593172),(1048,119860459012136),(1050,17114292368),(1051,8120770596),(1056,9335169524311379607596),(1057,74960485181080712590295084),(1058,92370050900013),(1059,16980336736),(1060,828761847507230764),(1062,842272647463206956),(1064,13577952158966056755217),(1073,119860459110452),(1075,118757994004561),(1076,7416487432919978786868),(1081,1121506820483260512),(1082,118761014427744),(1083,7379512873935375499322),(1084,767566651718223351592830312452),(1087,4464409339151205703686),(1089,12483231802),(1093,170428262113321),(1095,1121514518809722976),(1096,119860459208768),(1098,1144003376331301013),(1099,3416132),(1104,66524816039968),(1105,1585320400047841309),(1107,1657377994085769261),(1108,107602367844474224955375697),(1109,195719982325801),(1110,50175956077717259765219395),(1111,3763523139640452431888),(1113,202315508588585),(1117,136903694753973),(1120,1148554807667499161),(1124,229256563236889),(1125,436889297975713800),(1127,136354073247864),(1128,59485042122416340679281586538239016964),(1129,33618351521652655249067839558246118293334902972422),(1130,544988885588246559),(1131,195717969125421),(1132,1396176911742681135),(1133,1441187619047596071),(1146,9335038892430503157900),(1147,1585320401255981088),(1148,193520556679200),(1149,12618969115633971109919),(1150,196819494387759),(1153,195717633581097),(1158,139654957080672),(1161,25502392379),(1162,3449141),(1167,3416405),(1168,21542617108),(1170,3547457),(1171,20669964308),(1173,169328750534692),(1174,3481957),(1176,436889300391862301),(1177,3166809274998220187732136767910572368427270148),(1180,1261061227816394777),(1182,66524816064544),(1184,3383607),(1186,3383655),(1190,136349643374657),(1191,3416445),(1193,1441205211434975261),(1196,23891091461),(1198,3514709),(1199,2531453),(1203,20669964329),(1206,2531449),(1209,1441205211434950685),(1217,3547445),(1218,169328750534701),(1220,3448953),(1221,1585320401457127453),(1222,68727664918576),(1223,53331213131801),(1226,2089023),(1228,911155002332968669580225658886),(1232,977391630326628438),(1233,833265447134494760),(1235,833258850064728128),(1236,833258850064728116),(1238,1121514518205628585),(1239,833258850064269364),(1240,8120885316),(1243,3407993),(1244,193520556646432),(1245,2924665),(1246,1441205211435065373),(1248,8120729620),(1249,106115020038291),(1250,101167217713299),(1251,136902687924377),(1252,186922815791124),(1253,66526963638304),(1255,1121506820281933977),(1256,17114341563),(1258,101167217844387),(1259,3416421),(1260,3023205),(1263,4612235483973226364940),(1265,118211594469399),(1271,170428463489062),(1273,3615868112362147184660),(1276,3800335553099242700820),(1279,169328347742228),(1280,23958888570),(1281,208930027315220),(1282,68727664730132),(1283,66524815949856),(1286,544961945942671396),(1287,136902688022697),(1290,66524010545172),(1295,237708971094869580593655521284),(1298,732920956631763835270667206681),(1305,1387141124380196884),(1306,1414197357566189594),(1311,53332152655897),(1313,562985691509030944),(1315,1116991671687782437),(1316,196266382737444),(1320,188022797295638),(1326,202316649603089),(1327,23891599396),(1330,120411020517574),(1332,102816686710948),(1334,7933045816479110594706),(1335,196266382622745),(1336,66524413337645),(1337,982944339723124794798035222532),(1338,933433086414381757138613772294),(1340,27985420308),(1341,28723617828),(1342,27985420324),(1343,20804157447),(1344,68723839295536),(1345,66524010659860),(1346,8120606740),(1348,68723839295533),(1352,3514649),(1354,544953148775776276),(1355,119859250946199),(1357,1387199398496583700),(1361,136903627571353),(1362,136903627645081),(1364,22817611796),(1366,186921876103197),(1368,23891353636),(1369,23891599433),(1372,1139531116677914781),(1373,23891304484),(1374,66525822722093),(1375,53330676531217),(1376,8120885268),(1378,8121016356),(1379,544988885588246557),(1381,186921540558867),(1382,9335119974268372779052),(1384,196819964190790),(1385,544988885588221981),(1386,66524815925280),(1389,1585320400517308441),(1391,1396163717401821209),(1392,8389263408),(1394,28253634628),(1396,68727664689172),(1397,8389042201),(1398,864790645600100416),(1399,1477234008990973960),(1401,169328347783188),(1403,20669964324),(1408,9187383881097264046233),(1409,22884925508),(1411,68727664820260),(1412,8389025828),(1413,1261037034869563400),(1414,66524010586132),(1416,8389599291),(1418,170427859386390),(1420,1333094629981364232),(1421,102816485245076),(1422,238718270189019144),(1423,869294245227561108),(1424,8120606749),(1425,195733739708452),(1426,104466155479210),(1427,3416137),(1428,1121495824360308884),(1432,188022327394329),(1435,1540284404982276166),(1438,193520556285969),(1439,66525352722452),(1442,1531393206217252869),(1443,202316649668656),(1445,1024121),(1446,27985420365),(1447,8389599300),(1448,10000212021),(1449,195721459343396),(1452,66524010618921),(1454,175928370536465),(1455,8389042212),(1458,8560226109437931724809),(1459,22817726484),(1462,10330613552982870114321),(1463,3440765),(1467,8120606761),(1468,869291496448458905),(1472,544988885588221977),(1476,66524010586137),(1480,1603468388884316181),(1481,140203706032315),(1483,756688303839027224),(1486,104466155282579),(1487,68724845813801),(1488,60480052396105),(1489,1612420065151172646),(1492,188022797295641),(1493,196819964190758),(1498,138551350992960),(1500,229256563367977),(1505,2251510887994791519974630409420804),(1506,9187383869000824160409),(1510,9297974263098257735804),(1511,56628405936153),(1512,136904768676041),(1514,9298280477633395998792),(1515,175926223028265),(1517,68727597277225),(1519,3578961113415846068253),(1520,22884925476),(1521,22817447955),(1523,111234678898645480428142638),(1524,11068249128751367168017),(1526,186922815430681),(1527,10920801280799883427865),(1528,10330613552982870097937),(1530,139654957080733),(1531,1603468389219860500),(1532,1585320401456848925),(1534,20737351700),(1535,3763460089245669244944),(1537,20871569428),(1538,186922480246804),(1540,24698019888),(1544,186922479886361),(1545,436889300391821341),(1546,60479716753456),(1550,195719646781481),(1551,8389042217),(1553,53881439068230),(1554,463909248083238932),(1555,102258474131485),(1556,202327253827632),(1557,153933305774087),(1558,9187527992980495990848),(1561,1657500601846079536),(1564,22817759252),(1565,62870636617056572025176197),(1566,23891632164),(1568,68723436593177),(1569,13135613044490238238740),(1572,124834725506462536373133333),(1573,227057338966066),(1577,855786745484271773),(1579,8389353492),(1583,544971293200818208),(1585,175926223003696),(1588,74960485181075215837495444),(1590,18444864046566870888793636277804122116),(1591,70125113998057619821199513),(1593,1441205211435089949),(1596,23891091491),(1600,106115624075313),(1602,10330361344806667583505),(1605,22817218579),(1606,17047724189),(1609,3539069),(1610,4612235483973226405900),(1612,170428261982233),(1614,17047437516),(1617,2785347),(1621,1261061224058265608),(1622,6678527588086800482328),(1625,7969822189595405746312),(1631,193520556302359),(1632,195720250761257),(1634,3416189),(1637,562987340776316953),(1643,10478016363289416769556),(1644,193520556253201),(1645,1116992225403764856),(1655,23893540937),(1663,14499438098204489588742),(1665,28521922608),(1672,6912581673),(1673,544988883306356756),(1675,12987642844957106774048),(1676,9297974255401676275756),(1677,195735887355924),(1678,186921875906585),(1686,4899242004),(1693,175928370536479),(1695,119860459159610),(1696,128106527785063),(1704,175926222757905),(1707,47832312987677),(1709,195719982391337),(1711,20669964333),(1714,169328347742237),(1716,56630687957065),(1717,8389042221),(1718,40135731519513),(1719,47832312913945),(1720,119861130395734),(1722,20669964317),(1723,2072781),(1724,869295894494970001),(1727,139103053258885),(1730,5838905369),(1731,3578997148810740105245),(1734,534854781291756143354450206856),(1737,10920711208807604494344),(1739,186931136929817),(1740,563017030207946802),(1741,23892369506),(1744,6789194545579271716903),(1747,1585320401456832537),(1748,56629010014249),(1751,25502392427),(1753,8120606765),(1757,23958298665),(1758,4899381289),(1762,8120590372),(1767,195735887314964),(1768,136902688120985),(1773,66526292385821),(1774,229250926059525),(1782,7084364974254185283648),(1784,15906414724),(1786,68724979900441),(1789,64684320566446237047357526),(1793,68727664861220),(1794,102816686710932),(1795,8389607492),(1796,563003284634443801),(1802,53331213058056),(1803,563017029469315097),(1808,120959701844040),(1809,195719982391341),(1811,9335119975916029411356),(1812,202317521756177),(1813,495233748711197223085636001940),(1814,534854781291796676850608128145),(1815,136903627710648),(1816,10330613578271906013204),(1817,842272647463247916),(1819,36875853451942888619786265),(1824,119860459274312),(1825,1139547059998924920),(1826,35738289086505),(1827,1139547059998621724),(1830,810740296265924657),(1834,16980336797),(1835,66524816064560),(1836,3800308531501344301092),(1839,1116976278525091861),(1840,562985691710300196),(1844,864790092622331945),(1847,136904835653801),(1850,170430946590758),(1851,905319193217540233),(1855,139102852169908),(1857,21475369007),(1859,119860458881048),(1862,139104864895004),(1863,136904768495769),(1867,1139532214645030940),(1868,9334975827192111595665),(1871,9150400305012298367096),(1874,9297888682611179692156),(1875,9150400301163202388088),(1876,237708969987889299084955287558),(1878,27984994340),(1880,15906471981),(1883,729669461565677620),(1884,186922815627293),(1891,68725315641373),(1895,1116992224732848248),(1898,7084364968756828586048),(1904,14647039091633316560905),(1905,195719646748677),(1908,11806208975237772714001),(1909,16980254925),(1910,66526292189209),(1911,22817685581),(1912,292768064196575261),(1918,136903694655641),(1919,60754573656823409006387269),(1920,1252046328155013143),(1923,9297974257601974780028),(1924,828761848245592211),(1925,436889300391796772),(1928,169328347856901),(1930,3557179397),(1943,202317522018349),(1945,544750141209182833666945351724),(1947,136903627710633),(1948,68723839148064),(1950,1121498023382646808),(1952,47833655189524),(1958,1116958681775538200),(1959,195735887388692),(1960,1338767792904755858476653420265476),(1967,12949938620908582281220),(1969,196819494387719),(1970,1144051209113960601),(1976,6004246896784072951435311922151428),(1978,8120885321)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2189202 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15d431f80c711c1 0x15fc218843b01f2 0x199c1828383187a 0x116403b806d04b2) (w 0x1c7c4a088b90fbe 0x3c443c089d70efe 0xd842fc878b1306 0x5a4034803910de)) (q (w 0x2bbc029806c838f 0x71c463843511ae 0x1e044eb877f1282 0x21bc2fc87890dfe) (w 0x1b60b480690072 0x18f432c84bd00c1 0x20dc5778acb0492 0x1bfc3c0891f086a))) (q (q (w 0x1862fc87890e76 0x3040e3cd3b0515 0x2b2c2c2858314ba 0x247c492877f1282) (w 0x1e1c3a8878113ae 0xa2a0efc5f90f16 0x7e61b085830dda 0x36c3aa8093007d)) (q (w 0x8fc52e80c103f2 0xe443788b90fbe 0x18fc470424b8862 0x10c44928ac511a6) (w 0x1dc0ef824b187a 0x225409e8061118e 0x22e443f88870242 0x1b444e8d5f0fbe)))) (q (q (q (w 0x260c788816900d2 0x1e1c3a883610f16 0x250438f87890e76 0x17e43c089d70efe) (w 0x18601c886f0526 0xdfc69d8e830e15 0x1e2c4c1892506c2 0x184486406d8bf6)) (q (w 0x5a628580f280c3 0x1a2030c0610c55 0x18402e41df8242 0x1745ac883c80bb) (w 0x240a030c03910de 0x275c61e8c79007a 0x17ec08680f90f02 0x94c45c87df142a))) (q (q (w 0x17441e803910de 0x18b42db8c9d0a3e 0x1845a588f317ea 0x174586883c80c3) (w 0x21bc03080690216 0x2a14437405d8072 0x4143ff40618072 0x18401c886f00ba)) (q (w 0x7c4361815080bb 0x7c43618b0a80c3 0x53611d814c83e3 0x92406081f1047a) (w 0x192080c1010036 0xb0c32c855f0982 0x1e2439d82490c7a 0x54400f8023024e))))) (q (q (q (q (w 0xd841c1865503ce 0x7e2fd878b1306 0x8e01c892710dd 0x23c414b8ab30f9d) (w 0x7c641e889d00ba 0x4a40f88c43118d 0x1744788a0311e6 0x227401c886f020a)) (q (w 0x24b43cc895d0002 0x8c36386c5122a 0x8e01c886f020a 0x23846468d5700d1) (w 0x21bc1b083b71546 0x4a602e88f10072 0xd045ef8c8d00d1 0xd8430383b9107a))) (q (q (w 0x174478803910de 0x23cc094889d1eca 0x8c3ff805d11e2 0x20f20f8c00d0253) (w 0x7c44638c1f138e 0x23c401c886f0252 0x4a601187ff00ba 0x271c3be809d1079)) (q (w 0x23c401c886f0fbe 0x4a401187ff00ba 0x36f443741f1918e 0x181c1dc883d0072) (w 0x1ffc094851303e2 0x8e02e88f10046 0x38b201cc34f0839 0x1a202ec07101c6)))) (q (q (q (w 0xedc1024129841e 0x92e24186b483e3 0x1b1c2f2895d1809 0xa5e21a838513e6) (w 0xaae41c88a70051 0x1f9215bc5151175 0xae641c8001101a 0x8a161c3ed104d)) (q (w 0xeac16142e18806 0x6fc292817885cf 0x2ea432283c501d2 0xf6425f84b706d2) (w 0xc9420b85d50bba 0x385c034842f042a 0x20cc3f2882d099a 0x20a437b85130a1e))) (q (q (w 0x1b5430988bb0f56 0x1e6c3a887930e3e 0x8c0f188831226 0x1862074c0290bea) (w 0xe6411f845d1c06 0x26e436c8b4682f3 0x28144198e2f105a 0x1cec074817901de)) (q (w 0x244c3cd879d0ea2 0x78c44186130c0a 0x20c2074c5f50046 0x395441841798a62) (w 0x18ac0bc81bf8f7e 0x3a40f1c83b1aee 0x35dc0df40e98052 0x209c2fa82b90052)))))) (q (q (q (q (q (w 0x230441641bf81d2 0x18943cd87510556 0x8c3f281bf1076 0x3a441380010572) (w 0xec417340e98bea 0x23243c040e981d2 0x7ec41d41bf8bf6 0x8565da889883f7)) (q (w 0x20d2155c32d10d9 0x8a15cc0230416 0x9a417742fd906a 0x18cc01141c98392) (w 0xc1631a802285ff 0x18d409183cb0115 0x22e08b82b90046 0xae64368d931075))) (q (q (w 0xc6629985390015 0x1b218dc18f0ac5 0x3a0c0fc406d8702 0x1dfc4a0837f0702) (w 0x1cec3c58983124a 0x1d4442885fb0f12 0x69c3b685fb0f0e 0x1dac1af8457083e)) (q (w 0xde41bb808b06e2 0x320460443298046 0x1d4401183ef0c66 0xcd610685fb0f0e) (w 0x43407c88d50cc9 0x21441298383141a 0x1e1c3a88341083e 0x1db42fc878b1306)))) (q (q (q (w 0xd7c1b8876b066a 0x22c1bc83290e7a 0x1402086c02306ee 0x1f6414686e1046e) (w 0x4f4129809d093a 0xd0414984570856 0xdc43b585ef0046 0xddc1bc810d0eea)) (q (w 0xedc13242378116 0x1d7a132c023041a 0x12ec55185a51ad2 0x1cf41dc8b010dc2) (w 0x1dd4132876d046e 0x22c172842b021a 0x18aa086c37906ee 0x9cc0c78779057e))) (q (q (w 0xee439e8c1f046f 0x4341b8876b0956 0x9961bc83770116 0xde41328b4b0ee9) (w 0xddc11b83770116 0x22e086808b06f2 0x1e7a086c0d510d5 0xb1211bc62509e2)) (q (w 0xb6412285b31512 0x26c71480b905ba 0x3314372840d0ece 0x1e5c35986bb0676) (w 0x95c3f787a30702 0x2e6312879f1306 0x1d9c05c86530515 0x1b94202840d0372))))) (q (q (q (q (w 0xe043cb833b198a 0x260c12b87ef0f46 0x2e63fe86250f3e 0x91629885371ae1) (w 0x308a12bcddb10c5 0x441342658ae2 0x91412b88ce851b 0x95e30d8531057e)) (q (w 0xf141e382b50e11 0xb1610d8b78857f 0x121216cc96d080d 0x92a172c4af0a0e) (w 0xf141e382c102ee 0x90418c877482ef 0x1a4090820f07d6 0x324c3eb88b1020e))) (q (q (w 0x83e44c8023129a 0x244c0da87390f3d 0x83a0dac36107b6 0x40da88830ec2) (w 0xd843eb88b11132 0x9061d48416841f 0x215a125c18b1135 0x13e2160c86d1622)) (q (w 0x2654011405780ae 0xca62ca80228633 0x1d641a7831705dd 0x68c0168033062f) (w 0xc6c034402d84da 0x68e29a80688067 0x1a20d5c1ab00d1 0x67c011431b8362)))) (q (q (q (w 0x20444248cda833f 0xc3e18782f6866b 0xd043148a8111dd 0xea444c88831346) (w 0x32c0914343866a 0xb2c3f384dd05ea 0xd2e61480228197 0xd0c0658ea71635)) (q (w 0x398444c40cb8046 0xcd44d1823f0752 0x256455880628687 0x1aa43a286570542) (w 0x2dbc79c80c308f2 0xd0c57083e307c2 0x268c3eb813d0682 0xcd41d48899047e))) (q (q (w 0x30e065862911de 0xa6c46e88fb0cc9 0x275c35481330212 0x230c4a0871f123e) (w 0x361c37186e50dce 0xd0406d88b118e6 0x32e1ed83690f92 0x1e6c49287511865)) (q (w 0x268c1a086250f3e 0xea401188ef1132 0x5ac3154343866a 0xcfc0c48ea70596) (w 0xd0c061884106e2 0x12c0f6806882d7 0x6263b1859d0232 0x31cc37289d70cf1))))))) (q (q (q (q (q (q (w 0x6243ba818300d2 0xd0406188410a5a 0x5ac44183db1346 0xcfc19a83a91132) (w 0x2afc06541838686 0x3b40ab81a900d2 0xe5c26d823f05da 0x30c4208ea70eea)) (q (w 0x5ac44183db1346 0xcfc19a83a91132 0x31ca065c1830686 0x46426580691242) (w 0x32c3b1818901de 0x220c1ed89a30682 0xcd41d4889902d6 0x18540b98a348197))) (q (q (w 0x24cc07b87bd18da 0x29742ea85dd0972 0x1a344eb875118f2 0x1b8c37286e90daa) (w 0xf6c1a08c7303da 0xc4c02586c081db 0x24c410804f03aa 0x1a472187ad02fe)) (q (w 0xe2c1ba801901da 0x17c41c4837319b6 0x147c3eb88b10196 0x8c1a080c31082) (w 0xea444c89a30686 0x211c0b58883066a 0x12e06183431082 0xccc5dc86e50809)))) (q (q (q (w 0x32e33080868187 0xec07987a90061 0xeb44d0863f1966 0x114428e8ea700ee) (w 0x1532018c8dd05e6 0x8a01dceb9155a 0x274401140ed9726 0x55e0d3802281e7)) (q (w 0x5ae30983631895 0x8a0bfc48f0b09 0xb2426741838c62 0x1cc46bf8f328313) (w 0x22c08b80230312 0x21b20d3c0010fd2 0x18da164cb4b1afe 0x82c09183d1059e))) (q (q (w 0x22c00482c90362 0x45c5a5886d034e 0x2601180010fd2 0x2ac004809510c5) (w 0x22c5a5886d022e 0x2192004c0010fd2 0x218c55c80ab03e6 0x21b409b8781123e)) (q (w 0x43f4808b1696 0x1daa048c04f0122 0x2561e88b9d059a 0x22c05480230246) (w 0x8a054c0010fd2 0x29c0be83d30246 0x1fa404580a90122 0x314a048c0090002))))) (q (q (q (q (w 0x21b2054c04f0246 0x1402055cb4b0c5a 0xd5c434850d050e 0x3644cc85bf16ce) (w 0xcec73b88d51e5e 0x2ac24c832310be 0x3bc75b81111872 0x216c1ff853d1d32)) (q (w 0x247c5a5886d0f66 0x4dc3c387510f02 0x29c00087e90e62 0x1cc447a800910c6) (w 0x1fa404580a90122 0x40118b4b10da 0x4841f5876a8123 0x2441fa80948153))) (q (q (w 0x1fa404580230152 0xa2a004c0090002 0x642b58bab0a9e 0x18e43b585bf0b2a) (w 0x1f9c1af83790dda 0x216c17c83f50312 0x1dfc4a289410f66 0x1a43c0891f021e)) (q (w 0x4dc3c4873b0012 0xc9c23840918046 0x199414f40958b26 0x18a443640a98212) (w 0xbc404a40ab9696 0x136c6f885f30c62 0x218c003801106f2 0x3bc1e740078b6e)))) (q (q (q (w 0x89c02a86ed0742 0x15f412f843106d6 0x6404687030afe 0x97a008c2930002) (w 0x17242b88a5f0056 0x1daa015c293044a 0x1604008802b000e 0x1dfc4a087b310b6)) (q (w 0x43c4eb878b124a 0x157c25a8781123e 0x217c73b81ed11f2 0x1e2439d80231146) (w 0x29c0048069026e 0x43f4809105fa 0x2ac2db88630a3e 0x31b2003cb4b10da))) (q (q (w 0x42463c85d5038a 0x1c4118e4d18be 0x2ac2db88630a3e 0x216c17e80b511f2) (w 0x275c5a5886d0f66 0x247c08787870ea2 0x1a44c581ed0f02 0x4dc3c4873b0012)) (q (w 0x2494004806912e6 0x1752003c1370f16 0xda43c3875111b2 0x37409b877f1282) (w 0x1e0448f87b310b6 0xe7c4de87890e76 0x1dfc4a08369073a 0xf6c09b878b124a)))))) (q (q (q (q (q (w 0x2419880dc8013 0x1e0448f87b310b6 0xe741cf87890e76 0x1dfc4a083db06d2) (w 0x4dc3c58925137a 0xe72003c00710ae 0x1904113800987b6 0x260c124837e8023)) (q (w 0xae2fd83650f16 0x11f202ac4a504f5 0x249402a856b102e 0x1e0448f878b1306) (w 0x1e1c3a887890e76 0x17ec3bf894107fa 0xac1b08a7f1946 0x1e0448f877f1282))) (q (q (w 0xef2015c0070bf6 0x6a433b83cd0392 0xfdc398809300ce 0x3a943bc83d90246) (w 0x4841f586350312 0x1b202ac08b0bea 0x1f6c2fd878b1306 0x1540114067916a)) (q (w 0xe045a2801080ab 0x22141b1892b07ba 0x2504590806900aa 0x1e2c4c189250efe) (w 0x1ff42fd8781123e 0x19c45a87db0002 0x465a5800707fe 0x328a02ac545000d)))) (q (q (q (w 0x19e2fd8781123e 0x205c0fa83e111b5 0x1e0448f8925044e 0x1b62fd878b1306) (w 0x1b44f783e10559 0x1dfc4a0836114fe 0x1e0448f8be302c2 0x1e2439d855b03c2)) (q (w 0x1c01580670bf6 0x11c58a400780aa 0x79c0cb402b808a 0x13b4211404781fe) (w 0x19e0c4802280ab 0x396441c406d809e 0x2462df82fe8117 0x2f0a04ace83038d))) (q (q (w 0x10ec0e540a7860e 0x2acc2be85dd03b2 0x2ae2b8833b15aa 0x18ac06ecd7704ad) (w 0x48e1dc84aa8243 0x12a09bcb111049 0xebc173404b8052 0x1ae1d6806a82c3)) (q (w 0x220c4c36f045d 0xd8c30f400986d2 0x69e0008732832f 0x13d20d8c0010139) (w 0xa442141c78a12 0x2ee61580ba8393 0x2f20e5c5e50cd5 0x12bc03940bd84a6))))) (q (q (q (q (w 0x89e19d82e080e7 0x8a117c3ef0045 0xfcc011425787e2 0x8e1fb802284bf) (w 0x1a20c0c18100d1 0x614034417d82fa 0x9ee29e8068830b 0x1a208cc11900d1)) (q (w 0x4440344115822a 0x83610680688223 0x1a2105c20b00d1 0x47403442118422) (w 0x45e08b8068823b 0x1a2049c09300d1 0x804034408f811e 0x7fe0ff80688403))) (q (q (w 0x1a214fc53300d1 0x84c03442c98a72 0x6be0d780688427 0x1a20d6c1ad00d1) (w 0x63c04c40698352 0x6a60c7821e8133 0x60a0c7c18f0a81 0x1db210fc5d30b7e)) (q (w 0x168208bc1170222 0x19444968bef185a 0x11445988892859b 0xdd476a42cf888e) (w 0x1c0418242e18726 0x4543b642e78306 0xebc17042ed823a 0x1abc1678a2485c3)))) (q (q (q (w 0xbc63b287710e3e 0xb3c60e856f0461 0x1a94353871f13ae 0x16fc16642f9904e) (w 0xbc416786fb0e46 0x1edc126888d05ce 0x1bea166c1cf0052 0x15bc2df8c1d13b2)) (q (w 0x9d416682310946 0x223428c82f909ca 0xb9c11f87b7049a 0xb8441381cf0052) (w 0x2db464587c28463 0x1954369891f0efa 0xb3c09587270e42 0x14640e385a31126))) (q (q (w 0x222434f824d111a 0x209c3db81cf05ce 0x21c43b680190052 0x17c41ba837106e6) (w 0x8c459483970bde 0x13942bc838c8463 0x33140d386a705da 0x69c221889a834f)) (q (w 0x8c417381cf0052 0x223428c877d059a 0x209c3db869f049a 0x16ec0e782e70052) (w 0x2ffc27941a785ce 0x361444941cf899a 0x21644e38bd10fda 0x1692118c5a9034e)))))))) (q (q (q (q (q (q (q (w 0x12fc15642cd85ce 0x994096812f0502 0x554224858d0f1e 0x18f413a86a0825f) (w 0x108c2b786f1089e 0x10d4559857d0af6 0x27fc2308249088e 0x25044c186fd125a)) (q (w 0x3c54389871d0e32 0xd8421a88891552 0x269c3f68153020a 0x12ec3dd85f5059a) (w 0x69c42c8231111a 0x1414559871482ab 0x1eec0a9889302aa 0x269c3f68231111a))) (q (q (w 0x69c42c82cd0bea 0x35c737888e8503 0x1d244ae87070996 0x54c44981550502) (w 0x17d416689a70fda 0x22340d388590f76 0x88444d40d78462 0x224c5fe838282a7)) (q (w 0x356c2bf859f0bce 0x2234082825314de 0x216406b88271ada 0xf6417f4155834e) (w 0x746d482318b7e 0x209c12987bb0aba 0x69c42c815501ae 0x209c0d388591b76)))) (q (q (q (w 0x36f4446401d81ae 0x5543f6801d0fb2 0x35c41381a710b2 0x35e1928da0803b) (w 0x5561298a491205 0x172a0d3c01d0429 0x23c0d64281824a 0x745a78898835b)) (q (w 0x83420e42ad886a 0x18343c042cd8766 0xbc608f889085c3 0x5bc0b285070275) (w 0x97c12b804e8277 0x95e0ac841c82df 0x10641d80411189 0x1d1459142f991de))) (q (q (w 0x1e7c3cc8983064f 0xc9e48a8326866b 0xd0e1b98263072d 0x127c24b8c3b05ed) (w 0xf6c442408d811a 0x191c53981d286a3 0x185c1e3435787ca 0x2f321adc7bd02ea)) (q (w 0x8fc562436586ea 0xdbe08c839886d7 0x64c271868b02f5 0xce4348891f08fe) (w 0x1e2c3c083e307c2 0x17ec49e88a1140e 0x1f6c077811903da 0xdde28387ca8673))))) (q (q (q (q (w 0xa1c19187a51189 0x275c3a88e830156 0x1e043c38925123e 0x281c2fc81e90f16) (w 0x3bc3ed83390676 0x44c783811b0ef2 0xc8a19cc119075a 0x3bc2fe8781123e)) (q (w 0x12842b64323918a 0x13c26285530132 0x4d422282a9050a 0xeb42fa852705e6) (w 0x46419185070436 0x44c783811b0ef2 0x174a04cc3391136 0x10cc21b81db18da))) (q (q (w 0xbca142c9cb0976 0x2cf414288c5058e 0x1d4461c84e3021e 0x237c4a2891f0e76) (w 0x1dfc3c087890f0e 0x1f6c4e085fd1582 0x237a112c225116a 0x3bc11280991582)) (q (w 0x44c08d87790232 0x3d60f380f48133 0xf4a112c08f009d 0x63a0bec02302fa) (w 0x18a4169862b1aee 0xaa61aa816e850b 0x5ba169c21d1af1 0x14c0a4432386a6)))) (q (q (q (w 0x13c10884188293 0xdc4033817d063e 0xdfe1b880668673 0x1ea04bc21b012d) (w 0x3cc441407b81a2 0xe0e0b7830481a3 0x131a1c2c16f0831 0xff45fc43898a62)) (q (w 0xe3618f841c8717 0x1b9c5eb83d90695 0xd0436289150ea2 0x1e1c7548d028747) (w 0x17ec50383e107c6 0x14ea1d7c00102c6 0x14ba1d8c1b70252 0x2442ed43bb8c2e))) (q (q (w 0xc8e1918416877b 0xf0e10683b7083a 0x1ebc04682cb08d9 0x1a40c281810a7e) (w 0x105a046c08f0636 0xe0a1e2c159045e 0xed443940a18142 0xa7c164800a878f)) (q (w 0x20cc12885670e7a 0x6d441281df09be 0x307c41487ab105a 0x38a21e5c129027a) (w 0xd1420684050462 0x1d440d28e830516 0x1e7c3cd8941124a 0xe042c186250f26)))))) (q (q (q (q (q (w 0x8c65af895f06c2 0xc841e6c023009d 0x20940c18305085a 0x307c41487ab036a) (w 0x7428983cb027a 0x307c41c43cb9ad6 0x1cd21e5c3cb07a3 0xa842ea81b90616)) (q (w 0x1a9c3b3840d09ca 0x93c5dc80c30dca 0x226441c83d38666 0xf2c086804b101a) (w 0xc6a1e5cb4b027a 0x8960be8067044a 0xf761bf817d009d 0xc6a1f5c01d1131))) (q (q (w 0x3bc027808f0066 0x220c1c3806702fa 0x1d2c1af83631306 0x94c21a8ab102aa) (w 0xe1e17488c480cf 0x4a4025810d00ce 0xfb6019856680cf 0xf2c09480670a22)) (q (w 0xfbe174883a80cf 0x3882033c3cb00ce 0xcc130874b11ae 0x203417488ee84c3) (w 0x4a42b343f1821a 0x98428883f38066 0x19e1e5806707e2 0x4f412983410fa9)))) (q (q (q (w 0x9861e5806702a6 0xfc621a8b910e85 0xc6c0498365072d 0xfc41fac23f0066) (w 0x17fc3c0891f13ae 0xfc608c8129118a 0xa842ee86c3143d 0x1e2c3c386af0ea2)) (q (w 0x161421d843d0bf2 0x34641cb43f78682 0x59c04980eb06ca 0xcc029831b0356) (w 0x4641a081290542 0x17ec3c583f50d5e 0x21b408c83f10a22 0x19c0a982e90252))) (q (q (w 0xf2c1f782610796 0x11644dd83f681d7 0x226c127813d0082 0xba407580670796) (w 0x432020c3cb07de 0x1fec0148067983e 0x3ae1f580010496 0x3ac0a9c0010d39)) (q (w 0x2eaa0b3c04107d6 0x16fc19485d5052a 0x226c5a5816684c3 0xb2408f429585d2) (w 0x474026411f853e 0x6b418d80e5009b 0x23c109811f03be 0x244c3f5837107ba))))) (q (q (q (q (w 0x1fa42fd8781129e 0x434e824b183e 0x47634e87fc81cb 0x1040b380e50529) (w 0x39400083d281cb 0xfac0a9818b07d6 0x2f6c072411f8082 0xba444d4153823e)) (q (w 0x408e415382a6 0x104072811f17b6 0x10416140e582a6 0x2d2c1f5404181ca) (w 0x159c18a830481cb 0x2234288811f8306 0x94c1f5810b167e 0x39444d885903ca))) (q (q (w 0x1a7407e8b0c82a7 0x2164072889b02a6 0xf3418240e587d6 0x2234438842d06fe) (w 0x1a1c1568b110d3e 0x39602080e507d6 0x3943f681bf07d5 0x15940d440e58082)) (q (w 0x2fc5f341538ace 0x19643ad80630136 0x18f407b8c388137 0x31e4010809b0952) (w 0x1d441508cc10b0a 0x1e1c357891f13ae 0x20dc349878b0f02 0x4f40b3c24f0bfa)))) (q (q (q (w 0x1edc1f588890f76 0x29d42fd418b8442 0x6a61278dc5049a 0x13fc0f281d102a5) (w 0x224c2288503060a 0x934349888d0352 0x22243dd818b0d3a 0x8843db824f07d6)) (q (w 0x39602080e51136 0x22fa033cb4b00cd 0x1f340d8877d1562 0x7720a9c25311ba) (w 0x6a6462818b908e 0x1b144968d5b0ef9 0x23ba0d8c2531aca 0x27240d481b10242))) (q (q (w 0x2574085892d02a6 0x94c6b286c50d8e 0x6c60728041021a 0x5545f48ee10515) (w 0x41b081a504f2 0x272435c86bf1282 0xa6c363895d0216 0x19441998b190086)) (q (w 0x6c41298d650d8a 0x3594362892d02a6 0x394020810d04a6 0x54e1298d648087) (w 0xc6472b41b192da 0x10c0d88e4d037f 0x10e072804100ce 0x1b1c4ae810b17ed))))))) (q (q (q (q (q (q (w 0x54c362892d04a6 0x14dc2988e4082a7 0x141c0a988c5023e 0x180c0454153821a) (w 0x4d41bb84690bc2 0xc84257804f002e 0x141c0c1830507b2 0x54c1a0842d04a6)) (q (w 0x22e0728041021a 0x6c44368475023d 0x10c28380670116 0x88c38640438082) (w 0x1aec3a2829b0926 0x1e7c3cc86a70ece 0x18945dc81e903b2 0x19e199824f1e72))) (q (q (w 0x3940208b4b0096 0x12bc433408b8086 0xc142df83210bae 0x170c46e85070306) (w 0x1d243a2895d0ed2 0x1c3c21341358446 0x144419484af009e 0x47e387811e82a7)) (q (w 0xccc09a88c30a22 0x2034072804b11de 0x6fa021c08b0086 0x394021808b8682) (w 0x19c5a580ea8087 0x10c000811d0d3a 0x1e7a021c0e50082 0x1eac4148625020e)))) (q (q (q (w 0x5e2033c0e901aa 0x39641d862b046a 0x10c413804100ce 0x19e5a588388083) (w 0x10c07280430082 0x3a46b580d48083 0x78c020804300ce 0x2132020c0410086)) (q (w 0x2b2021c1df05da 0x1b7c158806b06ee 0x144428e816908a2 0x96427d40e580ee) (w 0x91c30887bc81d7 0x2d4c6d7861d087a 0x275c48f8c8b112e 0x69a09acb4d129e))) (q (q (w 0x48c46e41438286 0x1f1444f823082f3 0x5e410789c709be 0x15ea0bcc04b021a) (w 0x271c3058387025e 0x237c47783b90a26 0x4340bc87db116a 0xee441541798096)) (q (w 0x74610788ee837f 0xaf446f8f411189 0x7444e381790216 0xdba0bcc04b021a) (w 0x1b20eec267075a 0x3aa41de406d82fa 0x1d441458345140e 0x160c1ec83e107c6))))) (q (q (q (q (w 0x15140b1878701f2 0x1f6c00085fb1506 0x7744368361116a 0x78e719888482fb) (w 0xdfc03980230609 0xfe406b80088047 0x1dc0118073910a 0x99c1d68f750352)) (q (w 0x1e2c4a0810710da 0x22d43ed85fb0efe 0x5e45a588df02fa 0xa4118810c8047) (w 0x1e8c3f7811d0ff6 0x2d2c08e40d78002 0x13bc06b81798002 0x83c08640238046))) (q (q (w 0xeba06bc04b11de 0x6942c1828b068a 0x41c2a283811d06 0x24943bf894106c2) (w 0x5f62fd878b1306 0x35a072c3ad01c9 0x1ca0d4c1231696 0x231403b842d05fa)) (q (w 0x21b413383ad013e 0x1e2c4a083f3020e 0x1f6c28385fb0efe 0x48c06b81a9116a) (w 0x1ce02081430046 0x159414f82c91d0d 0x6d415e888305fa 0x1fec28287a30fde)))) (q (q (q (w 0xa40868001023a 0x8c0bc80010ff6 0x8e03981430082 0x7440df828f0af5) (w 0x14446c6852680e7 0x22a457040d780ee 0xac414384b10ae2 0x3a7c0578359054e)) (q (w 0x38c06b8ea71c5a 0x1dc288880d05be 0x1d440488f2e815f 0x10241ec86250f36) (w 0x24943a280af03aa 0x137c3cf87991186 0x26a440688dd0c4a 0x10419d8073021a))) (q (q (w 0x48c47740738286 0x2d2c039c04100e6 0x35e6d982aa815f 0x38e2fe81990f01) (w 0x231416f81d515a9 0x35c1d6809901c6 0x50c0208073015e 0x26342ef8c1480e7)) (q (w 0x336c18e87748133 0x754077806b05ca 0x1c5c3a284091a36 0x18943cf8799124a) (w 0xf6419d8e9f0a0e 0x17b402b84c280d7 0x24404c405784a2 0x944091833b00d6)))))) (q (q (q (q (q (w 0x141c22c8057086a 0x4a408c82de80af 0x3ba40ec870c80d7 0x111c1ec858f0812) (w 0x10ec2df88a905fe 0x1d143a8857d1e5e 0x1e643cd8945124a 0x189457087930f3e)) (q (w 0x1dc03585710676 0x26a402b88c30062 0x50c47781d1021a 0x141c02084eb0246) (w 0x2aa02bc02300e6 0x1ac0728e831aa2 0x3c1c49289d70ea2 0x1e2c3c08787075a))) (q (q (w 0x23146d985fb0556 0x15c5a587db013e 0x104039850704a2 0xe6a02bc0230286) (w 0x1d2c3c7858d124a 0x5742828ab309de 0x16ec507833b0c0e 0x1fa414987fb02c2)) (q (w 0x15c05c81790002 0x50c00080410046 0x81c38785668047 0x1444091818302a6) (w 0x23747a088c305ce 0x12c08681230216 0x15e000869d05d2 0x15c035c507023d)))) (q (q (q (w 0x15e000869d0246 0x1f9c04981810ebd 0xf6443e831b0356 0x21fc09481b701de) (w 0x22946ba8a8502c6 0x1e2c4c180010d3a 0x17e43bf89410056 0x275c210817c80e7)) (q (w 0xac03985f90f02 0x1ce2fc877f1282 0xeb442489c51bf5 0x3742b3409190ca) (w 0x60c1828321095e 0x3dd40c585110246 0x1a7402080570122 0x2660a180010046))) (q (q (w 0x275413882e70a39 0x2641d68849138a 0x3dd40c5851100ee 0x434e80730122) (w 0x1040a1802300ae 0x1e1c3a885d280e7 0x12bc00b84b50b7e 0x141c0c183050642)) (q (w 0x434e80730bf6 0x104011814300ae 0x1ce1d8869c80af 0xc0c114812d0ff1) (w 0xc141ec839d073e 0x230c03980830102 0x69416b82dd11ae 0x1b144a086b9125a))))) (q (q (q (q (w 0x9646af83610d7e 0x1f5c458833b0002 0xa4c02b88dd1e9a 0x50c000869d0246) (w 0x48c03580410046 0x8c0a180010d3a 0xf6424840238082 0x50c02b8023060a)) (q (w 0x291c5af88ee8047 0x43401183c31072 0x2e5c5af87fc8083 0x1fea020c10d0082) (w 0x10402bc0290096 0x3cc62088828083 0x282035c10d0046 0x222c05d40738a06))) (q (q (w 0x2504548812b1932 0x167c35f86c711be 0x35b408288c515e6 0x1ac41d88ef179e) (w 0xffc08680f31106 0x119a035c0410046 0x10d42e686f910ce 0x4f4461851b00be)) (q (w 0x8bc19c408191ba 0x15d439285768123 0x2b7c71b86d11806 0xc64266812b0d36) (w 0x2043eb88b108b2 0x20e4011815911ba 0x5c25a80cc8103 0x1f400c8620802f)))) (q (q (q (w 0x158459380d90d9a 0xbda00cc0b5027a 0x4541c7818d090e 0x95c00c831b035a) (w 0x97c0b7831f011e 0x8c048815907b2 0x5644618017060a 0x24444183691162)) (q (w 0xa441c80410046 0x184c040807300d6 0x23bc048888306d2 0x104011806b0052) (w 0x1fcc21a8154802f 0x186200cc3610fca 0x220c6a082370d7a 0x641db83c51056))) (q (q (w 0x280200cc10d0046 0x15c4441857f0c26 0x8c1db8139078a 0x1f92020c10d04b2) (w 0x43400c8041183e 0x220c35e88c48033 0xedc68883c50272 0x8c00c883b023a)) (q (w 0x5a00cc10d002e 0xfb2020c10d1ad6 0x20ec6b688c50a1e 0x8c0ac80190082) (w 0x8dc4774019821a 0x5c08680191072 0x93411688be8033 0x10619b824f0ba2))))))))) (q (q (q (q (q (q (q (q (w 0x10408e824d1189 0xcdc44183d90a1e 0xf1420b824f0c0e 0xeac074880d0dee) (w 0x1ec09d404182b2 0x25c20b88451c56 0x4641d4839904ae 0xcdc150406b82b2)) (q (w 0x93c461805f029e 0x25742bb84e280bf 0x1d043a4871f0312 0x29f4390407b899a) (w 0x1ec63c8ae90aee 0x344407988830c26 0x23bc12787d71162 0x116403988dd099a))) (q (q (w 0x20e403587fb00be 0x5c01180190082 0x3e129800e802f 0x20bc0684019821a) (w 0x10608680230216 0x23145528f4111bd 0x3b8c05e405f8046 0x17c22c81390ae2)) (q (w 0x25043ed80230ffa 0x1b1449686510d7e 0x20ec00b810b15e6 0x237c266846e80bf) (w 0x3cc46288830b3e 0x2bcc02f8bcf1ada 0x42c3ed883b0046 0x43400b8041002e)))) (q (q (q (w 0x2fb42ef8be08083 0x343f988bf1c2e 0x17c337811c80bf 0x93c30386050a1e) (w 0xeac074880d0dee 0x5c01180410052 0x6600c88388083 0x74a02fc22f0481)) (q (w 0xf940fe864101ee 0xafc0c483e70c8e 0x42461e85850876 0x1aec38b874517d2) (w 0x1e7c3cc86d50d22 0x220c30986230f26 0x93c10d8b0900be 0x8c1ff80570ff6))) (q (q (w 0x230a035c7d71162 0x1d1446e8d1b00e6 0x385c31187990e2e 0x3cc441861301fe) (w 0x23bc00c806b0046 0x5e00b80411072 0xd2a00cc17107a9 0x2d2c00b4041864a)) (q (w 0x67c5bb886c80d7 0x8c035883b023a 0x2f6c00b4073802e 0x36cc411407b80e6) (w 0x1f402f813680fb 0x8c03d87e50436 0xbe202fc073002e 0x5c2fa8033030e))))) (q (q (q (q (w 0x1f6c0b340338046 0xcdc08e8033116a 0x5c02f883b00e6 0x17e0ac84188067) (w 0x275c31082550205 0x1dfc3c08941123e 0x221405a83690bfa 0x22d41ec822f02de)) (q (w 0x1ac41d8023060a 0x17200bc033002e 0xb4c0b740338766 0xca035c3b500bb) (w 0xc12019c21d0a26 0xb143fd406b80d6 0x5c12f844500d6 0x3104086406b8046))) (q (q (w 0x1ac44182d3074e 0x5c011822f02de 0x824056406b860a 0x215a039c417082a) (w 0x309a03dcb111ad6 0x87a03ec2c11622 0x16e417b4081896a 0x15a406c82c9054a)) (q (w 0x1d440408097811e 0x87422285f90f0e 0x1ac12f816f05a6 0x1ea040c023002e) (w 0x2042228257074e 0x5c12f822f00d6 0xe9c03e407b8046 0x8bc035801705a6)))) (q (q (q (w 0x1ae03d802302de 0xc1203dcc2710ad 0x6cc12b406b80d6 0x97c0b78033088a) (w 0x1b6c1e388c50526 0x6ca019c8ef076a 0xd3c02f841b0436 0xf1c46283b50526)) (q (w 0xed40ac841680bf 0x2034086407d91de 0x17c03e81b301d6 0x237c1e388c50526) (w 0xcc47783b50db6 0x131400d88c48067 0xecc3fe8033012e 0x1ac00b83a710da))) (q (q (w 0x8c207841102de 0x17e53888848037 0x8bc02f82d90035 0x1ff41d3886d0066) (w 0x1ac01180170766 0x17400b401b860a 0x5e182801b0046 0x6e11788471cfd)) (q (w 0x211c01488410c51 0x8c00b84430036 0xce2fa81208037 0xe24283887506f5) (w 0x6c208822f0066 0xce01183a9002e 0x2c009819d14d9 0x3ac44018523048a)))))) (q (q (q (q (q (w 0x35dc0db80ff1582 0x1a7442386290c56 0x8c12f801b0066 0x43200dc305002e) (w 0xce3eb88dd0466 0x10741a98443002d 0x8c0b7821d0036 0x5c03982fe802f)) (q (w 0x7e200bc01b0046 0x1d4439d8b5f0182 0x1e4c3cd879d1282 0x20ec3128abf01be) (w 0x35472288290f56 0x6e00e80170632 0x85400883d111dd 0x43200dc0170036))) (q (q (w 0x5c00d88590022 0xc2438282dc8037 0x12e427282a10d76 0x2e7c353879f03c2) (w 0x30c3128f39094e 0x231200ec24f1772 0xd7400e824b0576 0x8e07480290676)) (q (w 0x7402ecb4b00ad 0x22c477401d8682 0x760d38023003a 0x8c00e80671075) (w 0x6e00b801b034e 0x1b200ec5bf0df5 0x92416340238416 0x19e0c281ae80bf)))) (q (q (q (w 0x6e00d8001034d 0x892035ce6907d5 0x1f674b80738046 0x10f409980c71125) (w 0x31e42c2888d0876 0xfac44487bb106e 0x8fc52f8c3d01b6 0x1d8c19f83970eda)) (q (w 0x1e044eb877f0e3e 0x2061f581190bf6 0x20dc2c28eff1119 0xc3c17a408b87d6) (w 0xc4c17f40978ec6 0x82c0ff804f04c2 0x2b3404581a30636 0x1db4049826d012e))) (q (q (w 0x1d8c040837506e2 0x1e044eb877f128a 0x4642fd87870ea2 0x6c00b806b07d6) (w 0x1f4c280404f8fda 0x9e426085bf0dd6 0x139445986fb04ea 0x1dfc38f88890f76)) (q (w 0x1e1c3a8878b0d5e 0x17f43c089d71982 0x15bc2f2888d07d6 0x22ac5588c1d02fe) (w 0x1e1c4eb87511166 0x1ae1f585fd0f02 0x13e00b804f0d3e 0xa74332854917f1))))) (q (q (q (q (w 0x18f43de865900c6 0x2cf43c586af18f2 0x30f475687890e76 0x42408785850876) (w 0x17fc3c0891f13ae 0xfac44487bb00c7 0x76c0ca8bf88103 0xa2c19780a88117)) (q (w 0x225c21d80890116 0x1e2c3578691013e 0x275c48f8109021e 0x1e2439d8b3d0f02) (w 0x190432c86630bfe 0x204045c2430c7a 0x247c4eb810f0212 0x22243dd85ff0f02))) (q (q (w 0x25e027801707d6 0x13c04b869f0101 0xe8c4b3404f802e 0x5c0278007021a) (w 0x2c00980788103 0x18ac6bb81a319de 0x275c48f81190ec6 0x6c00b85ff0f02)) (q (w 0x13203cc08100ae 0x9b4656404d822a 0x1a540268c690392 0xa402780790782) (w 0xc3423e40798102 0x25e63c85d50c7a 0x15c1a08ac700f1 0x110c02780170102)))) (q (q (q (w 0x30f4051404f8036 0x275c53f88d511b2 0x37143bf87811282 0x2b1434c83330bfe) (w 0x26243b48a5d049e 0xfac000804e80f3 0x18a40d18acc8103 0x172a04cc01b0c56)) (q (w 0x132c0928cbf028e 0x52c446889301ea 0x1a047768c111872 0x2640f388f901fe) (w 0x1e2c32a877f128a 0x1e2439d8781123e 0x20402780170bfe 0x1e2c49287b91112))) (q (q (w 0x13c00b80810bfe 0x93c03c806a809f 0x13e00b8081009e 0x1ae3148e270c55) (w 0x20940c987b50031 0xf641ed868f05fe 0x1f646ba8ef10d8e 0x354498810b105a)) (q (w 0x6603581ed01d2 0x1f9203cc5b71061 0x209c00b801b0032 0x2c6a00cc04f1072) (w 0xb2c171873d0226 0x14ac1b883d7067e 0x18ac4de8079104a 0x1e2c492806b0c52))))))) (q (q (q (q (q (q (w 0x6c3f280070bfe 0x640278827002e 0x371446c80a28037 0xe5c11f8c3d14be) (w 0x318c46a882506e2 0x1d444a98f2f0232 0x13044a0892513ae 0x1dfc3c587810f0e)) (q (w 0x1eac19d85ff157a 0x6c3f28db31046 0x13c41380170032 0x87a00cc04f051a) (w 0x37b41cb401b8976 0x160c04a404f8686 0x25045af83810056 0x1e7c4c189250f26))) (q (q (w 0x29743cc87450842 0x434312879b0ea2 0x1e60d3801700ae 0x2063c387510035) (w 0x2b9203ccb4b00f1 0x189470387990bbe 0x8c046806c8133 0x77c3bc811106f2)) (q (w 0x155c37980548047 0x1cdc04a878508c2 0x2afc37286cd0df2 0xd4425d8435112e) (w 0x8e3ed86690046 0xc942ee88970ecd 0x8e21a84bb0046 0x231202ac9c711dd)))) (q (q (q (w 0xee42bd80550046 0x2504098402391de 0x4bc5d087410b12 0x19ec1b08ab304ca) (w 0x8e412e82490c86 0x15c421a84bb06ce 0x1b402a88c480db 0x1ff445a87db0046)) (q (w 0x8e02b88ef01aa 0x8fc0b4843d13f1 0x1a3c5e28669037a 0xcc41a28f4f0b52) (w 0x231436388df064a 0x2f7c778871d0e96 0x24c40858d751aae 0xd8401181ed020e))) (q (q (w 0x1ff41dc88b50fb6 0x5c02b88ef01aa 0x8e0d380790032 0x1e2c49289bd03c5) (w 0xeb4133836f0bee 0x6401181a70022 0x400b80790ffa 0x24c0334011834e)) (q (w 0xde4317876d159a 0x77c08b8e9700e6 0x18ec32b834c8047 0x20dc5658aef0492) (w 0x10ec44b4055886a 0x3c0459b80d30f7a 0x2c541ce81310382 0x19ec1b0871f1282))))) (q (q (q (q (w 0x304141406d8c86 0x1bd4351844d00da 0x151412486490006 0x1543bf89410702) (w 0x1e2c4c183611e22 0x1e2437f87870ea2 0x21c42fb8781123e 0x22241f587ed0046)) (q (w 0x224a001c2930f76 0x3ae408584e90342 0x3c4402a888d0006 0x1d443c5898306c2) (w 0x247c3c486ff0f0e 0xfac3f685f70f02 0xe14987bb1112 0x19a011c37900f9))) (q (q (w 0x9a421f88911d2e 0x77c011876d0126 0x149430b83c88047 0x29c09f81f70aa2) (w 0x1b544a0844b15a2 0x15c447e87890e76 0x160c396877f128a 0x151412486490dea)) (q (w 0x260c1b08f110702 0x26c2033c5f70f16 0x34c34b8617007a 0x15141248067099a) (w 0x1dfc01188710702 0xd847888055111a 0x1e1c3a8878b1306 0x1e0448f87890dfe)))) (q (q (q (w 0x1eec44483eb0bee 0xc2b887ed0526 0x2852011c3eb16a2 0x42c27184e900be) (w 0x22243dd80030046 0x1e0448f877f128a 0x2942001c3eb0bee 0x2162011ccbf0a96)) (q (w 0x643f68aed0006 0x402001c0170022 0x4141b08a151a26 0x19544c1877f1282) (w 0x17e43c387510f16 0xfac4448293007b 0x16c18088ae80ab 0x10d425d8aef08c2))) (q (q (w 0xa2416882ee80b7 0x17bc04984ad0546 0xbb41cb804f0732 0x16c446851d05e6) (w 0xfa02dc89304ce 0x13c049806f1b36 0x223442c857104ce 0xfec0a380a4807f)) (q (w 0x2acc01f80ef1872 0xa4c02d857111fa 0x247c4a288890f76 0x1cec37f878113ae) (w 0x32643c387510f12 0x1dfc4a0804310e2 0x15442c83eb0bfe 0xbfc2df80c4807f)))))) (q (q (q (q (q (w 0x2b7c1ec83e50f76 0x21c41b48c99007e 0x1dfc4a082930086 0x21642ff87870ea2) (w 0x278a01fc3eb00aa 0x224c2658147059e 0x3d461c888d0296 0x38c460881d711f2)) (q (w 0xfc0f3898f01fe 0x251432a891f0e76 0x1e2c3c087890e3e 0x6400185ff0efe) (w 0xe1f580171112 0x169200fc0fd003d 0x64746803f8772 0x68c17840438022))) (q (q (w 0x10c6bb862b009f 0x13458d40438022 0x135c2e5404d83be 0x16140138f5080ab) (w 0x4b406988d31b9e 0xbc402a84ef099a 0x1c7c003837d0b6e 0x275c48f878b124a)) (q (w 0x243c387510f02 0xda41ed839f024a 0x262fd877f1282 0x24317827b009d) (w 0x1343f58b270fe6 0x99c0ee87ef0f46 0x10c2fd80070f02 0xc00c8293002e)))) (q (q (q (w 0xc00082e70022 0x299442082f68013 0x114431f8269006e 0x2374461832502d2) (w 0x3ae45568bdf0076 0x1c74025810d007e 0xfc45887d7020e 0x5c00480110032)) (q (w 0x12c08683610006 0x10f40bd84e68023 0x3d3c23e81bd0d12 0x2574496802b0326) (w 0x1b141a289410d1e 0xf6c1f186bf0d8e 0x42c7788d7517be 0x44239836103da))) (q (q (w 0x5c004804b021a 0x3cdc27740118006 0xd844988d570fe6 0x402b87fb0fd2) (w 0x5c00480190022 0x3c2402c40118006 0xeb443b86951092 0x1cec00388a304ce)) (q (w 0x1e2c49289bd0f12 0x1bb41b640278bf6 0x2d9c61c84e30bd2 0x1e8c3f58b1b01de) (w 0x4133898b167a 0x16044de8027000e 0x2504492891f0e76 0x1dfc3c587810f12))))) (q (q (q (q (w 0x7b400c80110bf6 0xe00180170012 0x231447789c70ff9 0x1b143a888a716be) (w 0x9641f580011abe 0xc00c8017021a 0x273c4e286e0800f 0x75403f80688013)) (q (w 0x191452189df02e2 0xda400488ef0c26 0x3c2c702888307b6 0xe6411f826b04c6) (w 0x268c08c833b002e 0xfac00380190526 0xacc01240098006 0x220c21d8661164a))) (q (q (w 0x2a040af81f507b2 0x3a0c5ae8405081a 0x26b449286bb09de 0x3479e879f02ba) (w 0x1ff43fd87a30c4a 0x5c00c80010012 0xdf41f580030676 0x9d41d24007800e)) (q (w 0x4657688588013 0x234c46f40259b66 0xdac61e858502d2 0x4641cc823f04d6) (w 0x250445a87db075a 0x1e2c492877f0e3e 0x229c462878113ae 0x2d2c2fb87870ea2)))) (q (q (q (w 0x640128db30556 0x9600b80070006 0x1eec013c135136d 0xc44d87ed1112) (w 0x1ff201bc025000e 0x9401b8b4b1702 0x1e0038003002e 0x1e00384430005)) (q (w 0x32aa012cd130299 0x33fc32c847d00ca 0xcf447e864b004a 0x15fc559824704b6) (w 0xde11d8290804b 0x9640f685b515ed 0x1c0018017021a 0x1c001801715a6))) (q (q (w 0x74c07b835a8077 0x3cbc19e843b0b82 0x23f42be824704b6 0x1b541b4857114be) (w 0x275c34686e3128a 0x102437487510dca 0xfe19d81ed07b6 0xec00c89cf1d9d)) (q (w 0x12e60988c28087 0x304c3e2889f007d 0x12c2d2866d1106 0x641d68007002e) (w 0x10c001833b0076 0xfc507894c807f 0x229a01dc03b0032 0xec00087f3044e)))))))) (q (q (q (q (q (w 0x1c0018017007e 0x1c56980028003 0x73a000c0170002 0xb7416d812505f6) (w 0x7540f5819102ca 0x154405f85588077 0xfe32c872b00ca 0x461f584f70021)) (q (w 0x275c2be82c71821 0x1e041238945123e 0x15c42fc8ac50efe 0x10c00887ec8087) (w 0x461f588890f76 0x15fc01d88f70e05 0x31a01dc0ef0046 0x91c1ca835f01a6))) (q (q (w 0x3814438803b047e 0x2d9c42c89af01de 0x18fc4498eb9099a 0x43c218843b087a) (w 0x247c4eb88970e76 0x1e043c4871f0d76 0x1eec2fb877f0f16 0x1dc22c83eb1112)) (q (w 0x247c6cb40438022 0x224c3c081250b96 0xfac77685ff152a 0x1fb400880ff03ce) (w 0xc00c80170086 0x2c0a001c001000e 0x1e2b88d1d086a 0x17f2008c1250291)))) (q (q (q (w 0xc44683eb0102 0xb32000c0170002 0x8341d984170552 0x388c1b087dc8007) (w 0x4f47a6800304b2 0x661498001138e 0x8c2a4844b11a1 0x18f4378847d17f2)) (q (w 0x23f4087843b167a 0x251448f88970e76 0x96c3ed88b50e3e 0x1dfc3c08789048e) (w 0x15c42fc8ac51696 0x2609280088047 0xc00c84430045 0x6622c8001002e))) (q (q (w 0x20e2011c4f7068d 0x8c68880439ba2 0x9ca011c0190002 0xe641c8811b06e6) (w 0x3b2025c9c30752 0x244c37d88830b7e 0x297c3a287990ed2 0x20e4127844311de)) (q (w 0x401182b70032 0x110c5a5883a8047 0x1a4c0118019009b 0x350474740198046) (w 0xc027c8390047 0x16f202cc0190002 0x164002807b0216 0x40278001021a))))) (q (w 0x8c000404f8032 0x13e688804e8047 0xc9415880710705 0x208c0dd823f0bba) (w 0x1e1c3498ac50ea2 0xabc42f85fd0976 0x64000801709ee 0x27c04f0bea)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,192),(1,106114214731804),(2,106115422822553),(3,56629748015129),(4,1396207703839719474),(5,14631403653),(6,1024073),(7,68723033841693),(8,10330856800139776040980),(9,14631403667),(10,14631403683),(11,96),(12,110511187091501),(13,24696856649),(14,202326178897961),(15,299610808393396611785165053958),(17,1121506269653573735),(18,33618529976609920029922537385648843544021925306374),(19,4612230990269203554310),(20,16711589932),(21,20804182023),(22,7121280981499722637356),(24,614079014686466798606571323478),(25,1117010367412633625),(27,381128215342166079736972907417970011062276),(28,869295894494969900),(29,9829273176188823284617321028086924835868129555062034849799308327490994180),(30,4464548951289007243289),(31,533621239331462633764824184558750833647620),(32,24697618609),(33,7416460404728567627816),(35,1279075622433529868),(37,986394433414267033),(38,92367097274408),(39,98966314999853),(40,869297544567791769),(42,986406529384235110),(43,99513855737880),(46,99514191282200),(47,886396201030657654426536550406),(48,13578064699473885560849),(49,299610808393342566390613344262),(50,9740205152083120300036),(52,720660612707876892),(53,139099495530524),(58,7139648360801798185311219507920900),(61,102266661453853),(66,11068393250537116868637),(69,164712783817931093378554470831279510175748),(71,79724055724060),(72,869297544566767644),(75,500954796092228875769014450956380936388612),(76,1024068),(77,7951615720540666525933921198219268),(78,463899901428957190),(88,869299194237984937),(89,1139516820744765464),(94,6288279868767771201483025453989892),(96,202330943692847),(99,3813571725621935590524886969868332458448044036),(101,14499483130901624365060),(104,12952993850),(105,1860045475479511090),(112,186923084062749),(115,1657377994085605417),(116,136901345738792),(118,15973490875),(120,10478016363839172583443),(121,1581243),(122,544988887534247961),(125,16711630906),(129,1603468386736742405),(132,1603468387072319493),(134,12080578612),(135,22817251347),(140,99516071190556),(156,1121506821087109222),(159,1585437499646763039),(160,299610808393342567490192089094),(162,68723436593188),(170,37386952523817),(171,12953395353),(173,869299194036559916),(181,1860055370077528117),(183,12953575568),(186,2150123604822501335320604474130436),(187,3501383071578177821898116451357112008846884893),(193,238),(199,995415378107310109),(203,68723436593193),(204,229260523905097),(205,833265441161150488),(206,116009349562500),(209,139103053766684),(216,66524010586141),(221,869296443176157224),(227,1121514518809747558),(229,7261357678843405786507963743125508),(230,36573585008962845939015686),(235,1261024940040331284),(247,1576312102422495255),(248,1121502422637944876),(249,22818234455),(253,138551888248872),(256,106113677910044),(257,4464296731016566087685),(258,869297544768987180),(262,106113677860892),(264,106113677795356),(268,109961364348952),(277,6896281731501922140789411686694916),(279,12953575611),(281,47832312782854),(286,19948973277232295430979588),(294,328789163828871193),(303,12953575583),(307,99517145063468),(311,756695457980252205),(317,139103053651996),(318,1121495824293109863),(320,968389382095290391),(322,139094730842141),(325,1783450743219552262),(331,328791913211920404),(348,732936672225165383824067371016),(351,3501383071578177821898116451357111458084290566),(355,108202661258625201956208646),(358,869291496448401436),(362,229251731456020),(368,207260962070548),(371,103),(373,130304007315500),(383,1949886),(386,190),(392,436871705521192977),(395,477901076893251419556918919212),(397,990879888884989980),(399,106114751643692),(401,869295895031840812),(403,28253265956),(404,16040452198),(405,202317521870893),(406,12080619572),(410,25568911396),(414,202316649439249),(420,869294244153565228),(423,106114751733804),(425,106114751537196),(427,3166795663205082854250134859158110748671000580),(430,53331213262889),(445,119860459159732),(450,106114684551312),(453,12987903997105880162333),(454,869295893890973740),(477,2494998847509509771397143298441222),(481,1121502420355350556),(487,58492928133412347631134909966630158342),(495,229251731496965),(500,1387137825308385305),(528,2916419),(530,93694813458895715388489732),(545,2072621),(546,106114751733918),(552,118210990497894),(557,463910897350680596),(574,1765436344710070278),(580,106114550341785),(581,3286111874179291240596150509764612),(585,13135432902703831162916),(596,1770110372666687524),(617,869299193835233324),(618,10330361346456203501573),(635,66527366127661),(638,1805970391362158598),(654,128106594902118),(656,56628808687661),(678,977365239832690760),(680,1576312102422495262),(701,136904835407974),(719,136903627710566),(726,40134590570521),(727,22817726532),(728,27985240137),(731,139104127393836),(733,136901345747046),(738,841892920752659649361747247108),(739,1648378493627318318),(741,968389382095683686),(774,229251194626068),(775,1715940184082235451),(780,1121524407165583400),(784,767542773920580879481858818052),(797,14351864145614343290884),(798,14499438098204019703812),(799,7933005282983690838118),(800,14647012050793696116740),(802,562984042241605658),(806,8254824484),(807,20737663012),(808,3481897),(810,3547417),(813,3252489),(818,19948788832312304915841028),(823,9298280537558255640601),(824,1121506821087338598),(832,436889298781052953),(839,3514653),(840,3547421),(841,66527366062121),(842,101167217795116),(861,3547437),(862,40136134271021),(868,25300475924),(869,2287634973514098982932),(871,8781618563517690724451),(874,3383611),(880,900808995714924616),(885,3813571725621935590526700506198746183715913734),(887,2875661),(893,202317521854505),(897,3652860692343604428804),(898,2804112281281264459785),(904,869297544567660588),(907,3449173),(911,3383639),(916,3187055),(925,3514721),(926,756693807639068712),(927,881440511237309487990349889542),(930,3449189),(936,3481969),(953,1860053722890649650),(957,562982392571396116),(962,170428463489046),(986,16040419431),(999,136902151053414),(1000,828761849185247276),(1016,59152471417479920197521066491094630406),(1025,1139541012483694636),(1051,8120770596),(1073,119860459110452),(1076,7416487432919978786868),(1084,767566651718223351592830312452),(1089,12483231802),(1093,170428262113321),(1099,3416132),(1109,195719982325801),(1110,50175956077717259765219395),(1113,202315508588585),(1125,436889297975713800),(1127,136354073247864),(1148,193520556679200),(1150,196819494387759),(1161,25502392379),(1167,3416405),(1174,3481957),(1177,3166809274998220187732136767910572368427270148),(1180,1261061227816394777),(1184,3383607),(1186,3383655),(1191,3416445),(1196,23891091461),(1198,3514709),(1217,3547445),(1218,169328750534701),(1220,3448953),(1248,8120729620),(1249,106115020038291),(1251,136902687924377),(1253,66526963638304),(1259,3416421),(1271,170428463489062),(1279,169328347742228),(1282,68727664730132),(1286,544961945942671396),(1287,136902688022697),(1305,1387141124380196884),(1311,53332152655897),(1332,102816686710948),(1338,933433086414381757138613772294),(1340,27985420308),(1341,28723617828),(1343,20804157447),(1352,3514649),(1354,544953148775776276),(1355,119859250946199),(1357,1387199398496583700),(1362,136903627645081),(1366,186921876103197),(1368,23891353636),(1369,23891599433),(1373,23891304484),(1378,8121016356),(1389,1585320400517308441),(1392,8389263408),(1397,8389042201),(1401,169328347783188),(1403,20669964324),(1411,68727664820260),(1414,66524010586132),(1420,1333094629981364232),(1422,238718270189019144),(1423,869294245227561108),(1424,8120606749),(1426,104466155479210),(1427,3416137),(1438,193520556285969),(1445,1024121),(1458,8560226109437931724809),(1459,22817726484),(1476,66524010586137),(1489,1612420065151172646),(1500,229256563367977),(1511,56628405936153),(1514,9298280477633395998792),(1517,68727597277225),(1521,22817447955),(1526,186922815430681),(1528,10330613552982870097937),(1544,186922479886361),(1554,463909248083238932),(1564,22817759252),(1566,23891632164),(1572,124834725506462536373133333),(1579,8389353492),(1591,70125113998057619821199513),(1596,23891091491),(1602,10330361344806667583505),(1605,22817218579),(1610,4612235483973226405900),(1612,170428261982233),(1617,2785347),(1632,195720250761257),(1634,3416189),(1637,562987340776316953),(1643,10478016363289416769556),(1644,193520556253201),(1645,1116992225403764856),(1672,6912581673),(1673,544988883306356756),(1675,12987642844957106774048),(1678,186921875906585),(1686,4899242004),(1695,119860459159610),(1716,56630687957065),(1718,40135731519513),(1719,47832312913945),(1720,119861130395734),(1722,20669964317),(1723,2072781),(1740,563017030207946802),(1747,1585320401456832537),(1753,8120606765),(1762,8120590372),(1774,229250926059525),(1786,68724979900441),(1793,68727664861220),(1794,102816686710932),(1796,563003284634443801),(1802,53331213058056),(1803,563017029469315097),(1827,1139547059998621724),(1839,1116976278525091861),(1850,170430946590758),(1859,119860458881048),(1862,139104864895004),(1884,186922815627293),(1891,68725315641373),(1909,16980254925),(1910,66526292189209),(1911,22817685581),(1918,136903694655641),(1930,3557179397),(1959,195735887388692),(1967,12949938620908582281220),(1969,196819494387719),(1976,6004246896784072951435311922151428)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2189202 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x3ec48984cd0c1d 0x231477e80510a9a 0x35a446f40599186 0x3425d88ef154a) (w 0x13c221857100b2 0x16600b80010032 0x16402dc0e91071 0x2d2c4624059809e)) (q (w 0x19e02c84430032 0x19c2fe85b10f01 0x1da4073405980b2 0x1a4c46188ab0e8a) (w 0x13c02c829304fa 0x43200cc0170032 0x1484441404f95ee 0x166000810d01e6))) (q (q (w 0x19544eb87510049 0x1e2c3c08787128a 0x216c3f485fd0efe 0x962b884f70f66) (w 0x5a033c63d007d 0x9602c8019004a 0x1b607f810f0455 0x9602c86930049)) (q (w 0x105420e821102dd 0x220c11780b080b3 0x5bc100841680df 0x1641aa844500e7) (w 0x91c1634079874e 0x1e4c7018773128a 0x244c30983690132 0x1e402d407d8ae2)))) (q (q (q (w 0x1ff4507821880ff 0x5cc23e40818ff6 0xcf41ab863d0c8a 0x91c12d88fd01e2) (w 0x380c4a286910ea2 0xda43c9879f0f36 0x1f5c47786250c26 0x2360f385711162)) (q (w 0x1c33787c500f9 0x382444f4007941e 0x18145078007116a 0xe9c03f8081011a) (w 0x344402d806f00b6 0x400c80250886 0x344c01b4007802e 0xcf4077819911fa))) (q (q (w 0x251432a8751163e 0x1e1c11f824704b6 0x2b143bf878b0f02 0x22d441d83a70bf2) (w 0x2d2c2b887db0ffa 0x400c80250886 0x1c3498017000e 0xecc1db8838800f)) (q (w 0x23bc327804e8033 0x96221810d04b2 0x13e00380010f9e 0x1be000813903f5) (w 0x20ec07981451105 0x43412c8001009e 0x32c04d404f8886 0xb7458c8cc1016e))))) (q (q (q (q (w 0x10ec21e8651125a 0x55436287690d6e 0x9644c286bd064e 0x220c1b1813d066e) (w 0x434003800101e6 0x3264382407d809e 0xb5c24982b9056a 0x2504328892d05ba)) (q (w 0xc9c35f86c50d6e 0xa4c12c87fd130a 0x110c03e8197066e 0x4068810d009e) (w 0x42c69688c480fb 0x1c0008139001e 0x3304036400f84b2 0x1b144ae892d18f2))) (q (q (w 0xb741f480830d8e 0x1f6c45a87fd010a 0xcd419386250d6e 0x110c007833704b2) (w 0x434027807d004a 0x156a012cdb3001f 0xdc1cf81b9038a 0xc3473a4037847a)) (q (w 0x15d401b832b0616 0x371441b857f0206 0x1042094037867a 0x1d444898857045e) (w 0x17e43c08787129e 0x1fa2020c20d0376 0x216c3d98041004e 0x94221886d0002)))) (q (q (q (w 0x110c4368bdb001e 0x31a013c025001e 0x2d9c069803b048e 0x10ec31f8865099a) (w 0x43c44b8431087a 0x1c7c1b4885b0f66 0x217c03b89d7123e 0x1d4400d800500f6)) (q (w 0x1e243c386bb0e76 0x17e43bf878b0f02 0x2d92002c8230376 0x225c0a884b510d2) (w 0x79c07f8adb1dda 0x1cec3c586550f02 0x217c28e85ff0f12 0x17fc3c387510036))) (q (q (w 0x400b80050fd2 0x208c013800f000e 0x3fc3064005804a 0x1ecc2fd878100c6) (w 0x5c002824f10b6 0x160138025001e 0x3e002807f0001 0x34c37583e5057d)) (q (w 0xc42668b3d1dde 0x14003800d1186 0xda430987d71162 0x1c5c3c9871f0daa) (w 0x18943ce873b0f32 0x1444778883002e 0x16c22180070b76 0x6e00780050002)))))) (q (q (q (q (q (w 0x11442e5801108e1 0x132c25a88dd0862 0x37d42af8bed09d2 0x382446181e701fe) (w 0x195438b873b0a3a 0x1e7c3cc879d1186 0x23bc3fd86251c12 0x3c00d805b0b76)) (q (w 0x110c0028007002e 0x403c8004801f 0xec11f8b1e8023 0x231403b87db074e) (w 0x18fc46f81f316ce 0x2314218843d0876 0x2c9c44b873b021e 0x1c7c35d891f13ae))) (q (q (w 0x1dfc3c587810f12 0x110c00b8b4b0bee 0x40038005001e 0x96c033401b8022) (w 0x30e46898151048e 0x3fc776810f006e 0x19543bf894103ce 0x1e044eb891f0f16)) (q (w 0x1e1c3a887890e76 0x22d43ed84590bf6 0x17ec3c4873b1a2e 0x6c5a587fd03ce) (w 0x110c0078011002e 0x23ba007c00f009a 0x400381390886 0x1a42958a968023)))) (q (q (q (w 0xbc01a81650636 0x38141cc837304de 0xea410681190726 0x1d244ae85ae8037) (w 0x2a9446f8ab1086a 0x4422188ef118a 0x46007824f0002 0x1c221867111dd)) (q (w 0x1ff2012c0050002 0x93c22188c5049a 0x94008800f066e 0x9614280168023) (w 0x21c2e387290cbd 0x1d1416b8959056a 0x1e7c3cc85730d76 0x184c4898b07192a))) (q (q (w 0x7425c80ed1106 0x1d9c459833d0df6 0x93c00380011772 0x5c008800f066e) (w 0x196c6088f70804f 0x20c2f285c70eba 0xb742bf8c3d060e 0x1aec3a286fb05ae)) (q (w 0x1d9c25d84c112ba 0x29ec3cf87990d4e 0x9c3128bb915c2 0x93c00380170022) (w 0x2008c00f066e 0x3c14980050036 0x237c367857e800b 0x29d413a89d7003a))))) (q (q (q (q (w 0x371450687810ed2 0x22d43fe85fb1312 0x116419b824f0fb6 0x3c00380050886) (w 0xd7446240058022 0x5c00780050886 0x1e09e8062800b 0x6e45a87db049e)) (q (w 0x1ff407f82e10bfd 0x4400780250036 0x3c5ed8005002e 0xed402c40058022) (w 0x18ac1a78e47001f 0xd3c007401180d6 0x14008883b11de 0x1f5c04e400f8002))) (q (q (w 0x14000813d0786 0x68c5e78e868023 0x460088d770c56 0x400283c31d19) (w 0x2fc461c873e8037 0x24b4441888b1932 0x3cc4a08a9112ba 0x2bcc35f86c70d8a)) (q (w 0x4343eb88b104a6 0x760868e5f0ff6 0x67437081c71ae1 0x4c0058d6f1ada) (w 0x18ac0d18e871006 0x6c00e86290b6e 0x1400080170022 0x167c46f4011821a)))) (q (q (q (w 0x2f3c6b78bd48037 0x23bc1e187fd1ada 0x4086800f0022 0xc035400f800a) (w 0xf443140038002 0x18ac21081a31d0e 0x17f43c089d71aee 0xe12001c0170006)) (q (w 0x18b418d808f05d6 0x68c117837a8023 0x4002801104f6 0x4658680ef060a) (w 0x18ac0d1827b10c5 0xc000820d0022 0xd4c039831e8023 0x441df801d80b2))) (q (q (w 0x1400080030526 0xd3c16640038bea 0x1e1405a80748023 0xc141ec816f13de) (w 0x1e2439d877f1282 0x2c341ef80f90bf2 0x4441d85f90f02 0x21e40b74011916a)) (q (w 0x22d401e402587b2 0x1ff45c4886d0ffa 0x3c001886d0022 0xe0028001002e) (w 0xe40ad821702dd 0x97c244838c801f 0x8c0c183050652 0x6400788390086))))))) (q (q (q (q (q (q (w 0x2f2007c0050002 0x2574328892d0212 0x1b1c36280491282 0x2bcc22d8c250d7e) (w 0x3c09e80118216 0x5dc0ed83ba8047 0x9e409288ad1266 0x220c05a827504ee)) (q (w 0x8bc0b789ef0f0a 0xc141b0810b07b2 0x3ae40848f4f187a 0x2574496802b155a) (w 0x1b144a086d50d1e 0x94c57986bf0d8e 0x43400780230216 0x40028003002e))) (q (q (w 0x8e02f84e2801f 0x2cf4060838b0fe1 0x1cec3a880e117c6 0x1e1c4a0891f13ae) (w 0x10ec3bf87810f12 0x1eac08589c10bfa 0x55c00b88231052 0xae0d880278002)) (q (w 0x22c42d87b3000d 0x247c4eb8109021e 0x1ecc42d85fd0f02 0x4f400780270056) (w 0x1e0028003002e 0x1542388eeb119d 0x230c218851d08a2 0x2ab42748053024a)))) (q (q (q (w 0x19fc4ae81510296 0x79c4ff82d50d8e 0x25745568064801f 0x18ec58e86c70cae) (w 0x1b2c05a81271aea 0x3c540f383d902de 0x924182802786c2 0x1f5c3fd8033001e)) (q (w 0x1f3c086810b1162 0x9c12485ac801f 0x20cc2cf8305105a 0x20a43d587e50466) (w 0x434085800f1072 0x15cc0bb400f85ce 0x5542bf864d0876 0x94c4f7888b04ee))) (q (q (w 0x250436a892d1576 0xd8451986bf0d8a 0xc141ec822f1106 0x4129810b000a) (w 0xc00b810d001e 0x2702007c0070002 0x3d8c08582d50046 0x328c2b8877f128a)) (q (w 0x8e2fe8781123e 0x18f417f827f1745 0x842f4803f004a 0x30440eb89c11872) (w 0x79c77681511a3a 0x43c01187e901fe 0x247c39d8f631946 0x1e244a089450caa))))) (q (q (q (q (w 0x17f43bf878b0f02 0x42c36440218ae2 0x217c26582808047 0x3474608814b10ca) (w 0x1fa407f81e71dda 0x1e0432a891f0046 0x401085fd0f16 0x19940a04021802e)) (q (w 0x3fc011cc8503ae 0x4240d887b30fd2 0x247c4eb8ca3021e 0x17f43c587810caa) (w 0xc00380170042 0x2acc2bd4007801e 0x14c11f892d0562 0x2ab470a82970e32))) (q (q (w 0x42c1a789c7118a 0x4e2007c363076e 0x257455688c50022 0x20ec1298a330d8e) (w 0x23bc0f88883001e 0x21b4590813d0216 0x260c54d82b0801f 0x2ab4465871d00a6)) (q (w 0x8cc46f8509118a 0x19bc08587db06c2 0xed430587fd11de 0x1ff4477866f069e) (w 0x2f3c119801a8023 0x231441d87fd0fb6 0x23bc008883b1ada 0x5c3fe80050002)))) (q (q (q (w 0x22d43ed801e8023 0x1ff400881b1002e 0xc003886d001e 0xe0028001002e) (w 0x336a003c51d18dd 0x99c3e88a69005a 0x3e014805b074e 0x37142bf8a7f0e05)) (q (w 0x8fc02580b28023 0x43c21e843b0022 0x250448f89d7112e 0x147c2ff877f0f02) (w 0x270c39e4011831e 0x1a5405981570692 0x1aa00dc3ff0336 0x3d7c0f7401f80f2))) (q (q (w 0x30e40a58151087a 0x79c07f8eed112e 0x3d459e89cb123e 0x1e043c486550e76) (w 0x79c00785ff0f16 0x400b801b003e 0x49402a401b800a 0x79c49c814b11ba)) (q (w 0x37742e2401f81fe 0x19f433f8941123e 0xf640b780b5003e 0x1a0446182e7060a) (w 0x5c46780571d1a 0x40028d770052 0xea4743401f8036 0x35dc315801d0346)))))) (q (q (q (q (q (w 0x18ac6bb8010803b 0x7c0008017003a 0x33642454011800a 0x222c64c8c8b18f2) (w 0x247c4eb8ddd0e76 0x1dfc3c087891282 0x5400580130bf6 0x35dc04881a31a7e)) (q (w 0x25c212400b8c56 0x1846458c111946 0x247c4eb875109fa 0x1e1c39789410caa) (w 0x70c3bf878b0f02 0x17fc10181ef008a 0x3bb428f80f5152a 0x2c0f3818f01fe))) (q (q (w 0x35dc00d801f0022 0x400280170c56 0x32406783168017 0x134c20e822f02de) (w 0x20ec133834f074e 0x14001800b0002 0x16410683228023 0x312430b84a88027)) (q (w 0xe8432083cf0486 0x4fc332828b08fa 0x4c084810f167a 0x247c4eb873b1116) (w 0x1dfc3c087891282 0x1c4444283690bfa 0x1ff41d488b50fb6 0x400b802911de)))) (q (q (q (w 0x14001800b0022 0x2440e68884802b 0xa447788b50fb6 0x3fc64580228037) (w 0x1e0448f88b50fb6 0x17ec3c5865509aa 0xa4477801b03ce 0xc0058011002a)) (q (w 0xe0028001002e 0x643f283b50ff5 0x1641a787e48017 0x14000800b0026) (w 0x5b2008c0031696 0x5bc03882a70012 0x3662004c41b07b2 0x1c3eb85710396))) (q (q (w 0x72c0694007938e 0x1f14305861902ea 0x64c7a780071186 0x9741b1800903aa) (w 0x184c502854d0492 0x1e4c0b589451282 0x1d1438b879f0d22 0x8fc00686250f32)) (q (w 0x1e1a7810b0ef6 0x15c46cc82c70af9 0x1c41c87ab00de 0x9244a2816b0e8a) (w 0x18943bd87930f32 0x14000861306c6 0x1e08580030c36 0x400382051105))))) (q (q (q (q (w 0x14243fb4007800a 0x1fcc2d4860b1d8e 0x1c3f287fb001a 0x434000800b0006) (w 0x2d2c00140078022 0x342003c0070013 0x1c0018001032e 0x1e0018b4b021a)) (q (w 0xcb40038aeb0005 0x1402e80078006 0x1bbc044400b8006 0x1a4466b80470aa2) (w 0x315c70b879f087a 0x369c30989131996 0x1a008ca790e6e 0x2d2c0008005001e))) (q (q (w 0x2564310400f8006 0x33143cc86cd0e8a 0x2d41b486130c3a 0x220c45883d902de) (w 0x3c18280290122 0xc00380010016 0x25746084013800a 0x172c14c84cb14f6)) (q (w 0xbfc2df87b50baa 0x44441822f164a 0x52c0a888f9024a 0x237433f87370ece) (w 0x28fc1888cc51186 0x79c01480ff001a 0x14003800f0002 0x5c00580130006)))) (w 0x12 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h30 h42 h44 h46 h50 h52 h54 h56 h58 h59 h63 h64 h94 h111 h117 h120 h122 h123 h125 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2189202 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3960,(R u1 Z6 1),(R u1 Z6 1)⟩,Z787,Z1614,Z3098⟩,⟨⟨Z261,Z4060,Z261,Z261⟩,(R u27 Z935 27),(R u37 Z1885 37),Z3434⟩,⟨Z454,(R u7 Z1139 7),(R (R Z2222 u111 111) u123 123),Z3660⟩,⟨Z631,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3859⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3980,(R u1 Z39 1),(R u1 Z39 1)⟩,Z806,(R u37 (R u1 Z1666 1) 37),(R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64)⟩,⟨⟨(R u7 Z316 7),Z4080,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z996 u28 28) u52 52),(R u101 Z1940 101),Z3496⟩,⟨(R Z490 u106 106),(R u71 Z1175 71),(R u37 Z2287 37),Z3718⟩,⟨Z685,(R (R (R u27 Z1365 27) u28 28) u59 59),(R Z2646 u123 123),Z3881⟩⟩,⟨⟨⟨Z88,Z4001,Z88,Z88⟩,Z866,(R (R Z1759 u106 106) u114 114),Z3322⟩,⟨⟨(R u7 Z342 7),Z4107,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1046 u5 5),(R u56 Z2031 56),Z3564⟩,⟨Z548,(R u56 Z1200 56),(R Z2377 u106 106),Z3775⟩,⟨(R u7 Z722 7),(R Z1445 u91 91),(R u56 Z2807 56),Z3913⟩⟩,⟨⟨⟨Z162,Z4023,Z162,Z162⟩,Z891,(R (R Z1839 u44 44) u52 52),Z3373⟩,⟨⟨Z410,(R Z4146 u63 63),Z410,Z410⟩,Z1105,(R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58),Z3613⟩,⟨Z586,(R u57 (R u27 Z1239 27) 57),Z2472,Z3824⟩,⟨Z768,(R u27 Z1558 27),(R u57 Z2924 57),(R Z3938 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3965,(R u65 Z22 65),(R u65 Z22 65)⟩,Z794,(R (R Z1630 u30 30) u64 64),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R Z270 u5 5),Z4065,(R Z270 u5 5),(R Z270 u5 5)⟩,Z950,(R u101 Z1898 101),Z3443⟩,⟨(R u42 Z458 42),(R u7 Z1146 7),Z2257,Z3668⟩,⟨Z644,Z1316,Z2613,Z3863⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3985,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u1 Z823 1),(R u101 (R u65 Z1692 65) 101),(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128)⟩,⟨⟨(R u71 Z321 71),Z4089,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1018,(R u37 (R u7 Z1971 7) 37),Z3510⟩,⟨(R u27 Z499 27),Z1184,(R u101 Z2307 101),Z3750⟩,⟨(R Z699 u94 94),Z1432,Z2693,Z3898⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4005,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u50 Z873 50),Z1773,Z3327⟩,⟨⟨(R u71 Z362 71),Z4116,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1051,(R Z2061 u120 120),Z3570⟩,⟨(R Z568 u44 44),Z1209,Z2386,Z3782⟩,⟨(R u71 Z736 71),(R Z1472 u30 30),Z2850,Z3919⟩⟩,⟨⟨⟨Z179,Z4029,Z179,Z179⟩,Z902,Z1850,Z3385⟩,⟨⟨(R u65 Z422 65),(R Z4152 u63 63),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1115,(R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58),Z3617⟩,⟨Z595,(R u57 (R u27 Z1248 27) 57),(R (R Z2485 u111 111) u128 128),Z3828⟩,⟨Z772,(R Z1577 u63 63),(R u57 Z2928 57),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3969,(R u65 Z31 65),(R u65 Z31 65)⟩,Z798,Z1638,(R u57 Z3111 57)⟩,⟨⟨Z288,Z4069,Z288,Z288⟩,(R Z969 u91 91),(R u37 Z1909 37),Z3458⟩,⟨Z467,(R u71 Z1161 71),Z2267,Z3696⟩,⟨Z663,(R (R Z1336 u94 94) u122 122),Z2621,Z3870⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3989,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u65 Z840 65),Z1712,(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨(R u71 Z331 71),Z4097,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1022,(R u101 (R u71 Z1997 71) 101),Z3519⟩,⟨Z515,(R u56 Z1191 56),Z2358,Z3756⟩,⟨(R Z704 u94 94),Z1436,(R u37 Z2714 37),Z3902⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4014,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z878,Z1799,Z3335⟩,⟨⟨(R u71 Z366 71),Z4128,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z1075 u69 69) u117 117),(R u57 (R u42 Z2074 42) 57),Z3578⟩,⟨(R (R Z572 u28 28) u44 44),Z1220,(R Z2408 u63 63),Z3789⟩,⟨(R u71 Z748 71),(R (R Z1495 u94 94) u125 125),(R u56 Z2869 56),Z3925⟩⟩,⟨⟨⟨Z184,Z4050,Z184,Z184⟩,(R Z914 u114 114),Z1867,Z3401⟩,⟨⟨Z441,(R Z4166 u63 63),Z441,Z441⟩,(R Z1124 u94 94),(R (R Z2193 u44 44) u59 59),Z3644⟩,⟨Z599,(R u121 Z1268 121),(R u57 (R u50 Z2490 50) 57),Z3832⟩,⟨Z776,Z1588,(R u121 Z2944 121),Z3947⟩⟩⟩,⟨⟨⟨⟨Z35,Z3975,Z35,Z35⟩,Z802,(R (R Z1656 u94 94) u128 128),(R Z3129 u63 63)⟩,⟨⟨(R Z298 u69 69),Z4076,(R Z298 u69 69),(R Z298 u69 69)⟩,Z982,(R u101 Z1934 101),Z3479⟩,⟨Z478,(R u71 Z1169 71),(R Z2272 u106 106),Z3712⟩,⟨Z679,(R (R Z1340 u94 94) u122 122),(R Z2641 u123 123),Z3876⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3996,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u65 Z849 65),(R u50 Z1728 50),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨(R u7 Z336 7),(R Z4101 u63 63),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1028,(R u56 Z2025 56),Z3531⟩,⟨(R Z543 u91 91),Z1196,Z2370,Z3760⟩,⟨(R u7 Z713 7),Z1440,(R (R (R Z2800 u114 114) u117 117) u120 120),Z3908⟩⟩,⟨⟨⟨Z158,Z4019,Z158,Z158⟩,(R u50 Z882 50),Z1818,Z3352⟩,⟨⟨Z386,Z4140,Z386,Z386⟩,(R (R Z1100 u30 30) u54 54),(R u121 Z2106 121),Z3593⟩,⟨Z579,(R Z1232 u120 120),(R (R Z2457 u44 44) u46 46),Z3818⟩,⟨Z761,Z1553,(R (R u56 (R Z2883 u54 54) 56) u64 64),Z3934⟩⟩,⟨⟨⟨Z189,Z4054,Z189,Z189⟩,(R u27 Z922 27),(R u37 Z1873 37),Z3425⟩,⟨(R u42 Z450 42),Z1129,(R (R Z2217 u111 111) u123 123),Z3653⟩,⟨(R Z621 u5 5),(R u121 Z1280 121),(R u121 Z2529 121),Z3839⟩,⟨Z780,(R Z1600 u91 91),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3961,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z788,(R (R Z1627 u28 28) u30 30),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z264,Z4062,Z264,Z264⟩,Z940,(R u37 (R Z1888 u5 5) 37),Z3436⟩,⟨(R u42 Z455 42),(R u7 Z1141 7),Z2254,Z3663⟩,⟨Z632,(R (R Z1312 u28 28) u58 58),(R (R (R u50 Z2566 50) u54 54) u58 58),Z3860⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3981,(R u1 Z40 1),(R u1 Z40 1)⟩,Z808,(R u37 (R u1 Z1672 1) 37),(R (R (R (R Z3183 u30 30) u46 46) u54 54) u58 58)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4083,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1001,(R u101 Z1941 101),Z3505⟩,⟨(R Z491 u106 106),Z1177,(R u37 Z2290 37),Z3721⟩,⟨Z689,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2681,Z3895⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4002,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u50 Z868 50),(R (R Z1762 u106 106) u114 114),Z3323⟩,⟨⟨(R u7 Z343 7),Z4111,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1047 u5 5),Z2033,Z3566⟩,⟨Z551,(R u56 Z1201 56),(R Z2378 u106 106),Z3776⟩,⟨(R u7 Z723 7),Z1447,(R u56 Z2810 56),Z3914⟩⟩,⟨⟨⟨Z163,Z4024,Z163,Z163⟩,Z892,(R (R Z1842 u44 44) u52 52),Z3375⟩,⟨⟨(R u65 Z415 65),Z4148,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1109,(R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58),Z3614⟩,⟨Z591,(R u57 Z1242 57),Z2474,Z3825⟩,⟨Z769,(R u27 Z1559 27),(R u57 Z2925 57),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3966,(R u65 Z23 65),(R u65 Z23 65)⟩,Z795,(R (R Z1631 u28 28) u64 64),(R (R Z3103 u123 123) u128 128)⟩,⟨⟨Z284,Z4066,Z284,Z284⟩,Z956,(R (R u101 (R Z1904 u69 69) 101) u117 117),Z3446⟩,⟨(R u42 Z459 42),(R u7 Z1148 7),Z2258,Z3670⟩,⟨(R Z647 u69 69),Z1317,(R (R Z2615 u52 52) u59 59),Z3864⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3986,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u1 Z827 1),(R u101 (R u65 Z1698 65) 101),(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128)⟩,⟨⟨(R u71 Z327 71),Z4090,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1019,(R u37 (R u7 Z1973 7) 37),Z3512⟩,⟨(R u27 Z503 27),(R u56 Z1186 56),(R u101 Z2311 101),Z3752⟩,⟨(R Z701 u94 94),Z1433,(R (R Z2694 u114 114) u120 120),Z3899⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4007,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z875,Z1787,Z3328⟩,⟨⟨(R u71 Z363 71),Z4118,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1054,Z2064,Z3572⟩,⟨(R (R Z569 u28 28) u44 44),Z1210,Z2389,Z3783⟩,⟨(R u71 Z739 71),Z1485,(R (R Z2853 u117 117) u120 120),Z3920⟩⟩,⟨⟨⟨Z181,Z4031,Z181,Z181⟩,Z904,Z1852,Z3386⟩,⟨⟨(R u65 Z424 65),Z4160,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1118,Z2170,Z3618⟩,⟨Z596,(R u57 (R u27 Z1250 27) 57),(R (R Z2486 u111 111) u128 128),Z3829⟩,⟨Z773,Z1581,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3970,(R u65 Z32 65),(R u65 Z32 65)⟩,Z799,(R Z1653 u94 94),(R u57 Z3112 57)⟩,⟨⟨Z290,Z4071,Z290,Z290⟩,Z970,(R u37 Z1912 37),Z3469⟩,⟨Z469,(R u71 Z1163 71),Z2268,Z3707⟩,⟨(R (R Z675 u30 30) u46 46),(R (R Z1337 u94 94) u122 122),Z2626,Z3873⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3991,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u65 Z843 65),(R u42 Z1723 42),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4098,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1023,(R u101 (R u71 Z2000 71) 101),Z3521⟩,⟨Z523,Z1193,Z2359,Z3757⟩,⟨Z705,Z1437,(R u37 Z2716 37),Z3903⟩⟩,⟨⟨⟨Z141,Z4015,Z141,Z141⟩,(R u50 Z879 50),Z1813,Z3337⟩,⟨⟨(R u71 Z368 71),Z4129,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1076,(R u57 Z2076 57),Z3579⟩,⟨Z573,Z1222,Z2435,Z3792⟩,⟨(R Z754 u111 111),(R (R Z1496 u94 94) u125 125),(R (R u56 (R (R Z2880 u52 52) u54 54) 56) u64 64),Z3926⟩⟩,⟨⟨⟨Z185,Z4051,Z185,Z185⟩,(R Z915 u114 114),Z1868,Z3415⟩,⟨⟨(R u42 Z444 42),(R Z4167 u63 63),(R u42 Z444 42),(R u42 Z444 42)⟩,(R Z1126 u94 94),(R (R Z2194 u44 44) u59 59),Z3645⟩,⟨Z602,(R u121 Z1270 121),(R u57 (R u50 Z2493 50) 57),Z3833⟩,⟨Z777,Z1589,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3977,(R u1 Z36 1),(R u1 Z36 1)⟩,Z803,(R Z1657 u128 128),Z3158⟩,⟨⟨(R u7 Z305 7),Z4077,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R Z992 u28 28) u52 52),(R u101 Z1936 101),Z3483⟩,⟨Z480,(R u71 Z1171 71),(R Z2273 u106 106),Z3713⟩,⟨Z680,(R u27 Z1358 27),(R Z2642 u123 123),Z3877⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3997,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u65 Z856 65),(R u50 (R u42 Z1729 42) 50),Z3317⟩,⟨⟨(R u7 Z339 7),(R Z4102 u63 63),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1032,(R u56 Z2028 56),Z3534⟩,⟨(R Z545 u91 91),(R u56 Z1197 56),Z2371,Z3762⟩,⟨(R u7 Z714 7),(R Z1441 u91 91),(R (R (R Z2801 u114 114) u117 117) u120 120),Z3909⟩⟩,⟨⟨⟨Z159,Z4020,Z159,Z159⟩,(R u50 Z883 50),Z1822,Z3353⟩,⟨⟨Z387,Z4142,Z387,Z387⟩,(R (R Z1101 u30 30) u54 54),(R u121 Z2109 121),Z3596⟩,⟨Z583,(R Z1233 u120 120),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3820⟩,⟨Z762,(R u27 Z1554 27),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3935⟩⟩,⟨⟨⟨Z190,Z4055,Z190,Z190⟩,(R u27 Z926 27),(R u37 Z1876 37),Z3427⟩,⟨Z451,(R u7 Z1132 7),(R (R Z2219 u111 111) u123 123),Z3654⟩,⟨(R Z625 u5 5),(R Z1282 u91 91),(R (R Z2537 u114 114) u117 117),Z3841⟩,⟨Z782,(R Z1604 u91 91),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3962,(R u65 Z19 65),(R u65 Z19 65)⟩,Z790,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨Z267,Z4063,Z267,Z267⟩,Z944,(R u101 Z1890 101),Z3437⟩,⟨(R u42 Z456 42),(R u7 Z1143 7),Z2255,Z3665⟩,⟨Z635,(R (R Z1313 u30 30) u58 58),(R (R (R (R u50 Z2567 50) u52 52) u54 54) u58 58),Z3861⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3983,(R u1 Z41 1),(R u1 Z41 1)⟩,Z811,(R u37 (R u1 Z1677 1) 37),(R (R (R (R (R Z3184 u30 30) u46 46) u54 54) u58 58) u64 64)⟩,⟨⟨(R u71 Z319 71),Z4087,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1010,Z1957,Z3508⟩,⟨Z493,Z1182,(R u37 Z2291 37),Z3722⟩,⟨Z691,(R (R u27 Z1367 27) u59 59),Z2682,Z3896⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4003,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z869,(R (R Z1763 u106 106) u114 114),Z3324⟩,⟨⟨(R u7 Z344 7),Z4112,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1049 u5 5),Z2055,Z3568⟩,⟨Z557,(R u56 Z1202 56),(R Z2381 u106 106),Z3778⟩,⟨(R u7 Z725 7),(R Z1469 u30 30),(R u56 Z2813 56),Z3915⟩⟩,⟨⟨⟨Z164,Z4026,Z164,Z164⟩,Z895,(R (R Z1843 u44 44) u52 52),Z3382⟩,⟨⟨(R u65 Z418 65),Z4150,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1112,(R (R (R u42 Z2141 42) u44 44) u58 58),Z3615⟩,⟨Z593,(R u57 Z1244 57),(R (R Z2482 u111 111) u128 128),Z3826⟩,⟨Z770,(R u27 Z1564 27),(R u57 Z2926 57),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3967,(R u65 Z25 65),(R u65 Z25 65)⟩,Z796,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z285,Z4067,Z285,Z285⟩,(R Z964 u91 91),Z1905,Z3452⟩,⟨(R u42 Z460 42),(R u7 Z1149 7),Z2259,Z3689⟩,⟨(R Z651 u69 69),Z1322,(R (R Z2616 u52 52) u59 59),Z3866⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3987,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u1 Z830 1),(R u101 (R u65 Z1703 65) 101),(R (R (R Z3208 u94 94) u125 125) u128 128)⟩,⟨⟨(R u71 Z328 71),Z4093,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1020,(R u37 (R u7 Z1974 7) 37),Z3514⟩,⟨(R u27 Z509 27),Z1187,(R u101 Z2320 101),Z3753⟩,⟨(R Z702 u94 94),Z1434,(R (R Z2696 u114 114) u120 120),Z3900⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4009,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z876,Z1788,Z3331⟩,⟨⟨(R u71 Z364 71),Z4126,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1060,(R u57 (R u42 Z2067 42) 57),Z3574⟩,⟨(R (R Z570 u28 28) u44 44),Z1213,Z2404,Z3784⟩,⟨(R u71 Z742 71),Z1487,(R (R Z2855 u117 117) u120 120),Z3923⟩⟩,⟨⟨⟨Z182,Z4032,Z182,Z182⟩,Z907,Z1863,Z3388⟩,⟨⟨Z436,(R Z4161 u63 63),Z436,Z436⟩,Z1121,Z2188,Z3619⟩,⟨Z597,(R u57 (R u27 Z1251 27) 57),(R Z2487 u128 128),Z3830⟩,⟨Z774,Z1582,(R u121 Z2942 121),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3972,(R u65 Z33 65),(R u65 Z33 65)⟩,Z800,(R (R Z1654 u94 94) u128 128),(R u57 Z3123 57)⟩,⟨⟨Z291,Z4072,Z291,Z291⟩,Z971,(R u101 Z1932 101),Z3472⟩,⟨Z472,(R u71 Z1165 71),Z2269,Z3708⟩,⟨(R (R Z676 u30 30) u46 46),(R Z1338 u122 122),Z2632,Z3874⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3992,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u65 Z845 65),(R u50 (R u42 Z1726 42) 50),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨Z334,Z4099,Z334,Z334⟩,Z1025,Z2011,Z3524⟩,⟨Z526,Z1194,Z2365,Z3758⟩,⟨(R u7 Z707 7),Z1438,(R Z2722 u54 54),Z3904⟩⟩,⟨⟨⟨Z155,(R Z4016 u63 63),Z155,Z155⟩,(R u50 Z880 50),Z1814,Z3339⟩,⟨⟨(R u71 Z369 71),(R Z4130 u63 63),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1077,(R u57 Z2080 57),Z3589⟩,⟨Z574,Z1225,Z2444,Z3801⟩,⟨Z758,(R (R Z1497 u94 94) u125 125),(R (R u56 (R (R Z2881 u52 52) u54 54) 56) u64 64),Z3930⟩⟩,⟨⟨⟨Z186,Z4052,Z186,Z186⟩,Z917,Z1869,Z3417⟩,⟨Z446,(R Z1127 u94 94),(R (R Z2195 u44 44) u59 59),Z3651⟩,⟨Z605,(R u121 Z1271 121),(R u57 (R u50 Z2497 50) 57),Z3835⟩,⟨Z778,Z1594,Z3052,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3978,(R u1 Z37 1),(R u1 Z37 1)⟩,Z804,(R (R Z1658 u94 94) u128 128),(R (R (R (R Z3179 u46 46) u54 54) u58 58) u64 64)⟩,⟨⟨(R u7 Z306 7),(R Z4078 u63 63),(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z994 u28 28) u52 52),(R u101 Z1937 101),Z3488⟩,⟨Z483,(R u71 Z1172 71),(R Z2275 u106 106),Z3715⟩,⟨Z682,(R (R (R u27 Z1363 27) u28 28) u59 59),(R Z2644 u123 123),Z3878⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3998 u63 63),(R u65 Z71 65),(R u65 Z71 65)⟩,Z859,(R u50 (R u42 Z1732 42) 50),Z3319⟩,⟨⟨(R u7 Z340 7),Z4103,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1036,Z2029,Z3545⟩,⟨Z546,(R u56 Z1198 56),Z2375,Z3763⟩,⟨(R u7 Z719 7),(R Z1442 u91 91),(R (R (R Z2802 u114 114) u117 117) u120 120),Z3910⟩⟩,⟨⟨⟨Z160,Z4021,Z160,Z160⟩,(R u50 Z884 50),Z1825,Z3359⟩,⟨⟨(R u1 Z389 1),Z4144,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1102 u30 30) u54 54),(R Z2112 u106 106),Z3609⟩,⟨Z584,(R Z1234 u120 120),(R (R Z2460 u44 44) u64 64),Z3821⟩,⟨Z764,Z1555,(R (R u56 (R (R Z2885 u52 52) u54 54) 56) u64 64),Z3936⟩⟩,⟨⟨⟨Z191,Z4057,Z191,Z191⟩,(R u27 Z928 27),(R u37 Z1879 37),Z3432⟩,⟨Z452,(R u7 Z1135 7),(R Z2220 u123 123),Z3656⟩,⟨Z628,Z1288,(R (R (R (R u50 Z2562 50) u52 52) u54 54) u58 58),Z3854⟩,⟨Z783,(R Z1605 u91 91),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3964,(R u65 Z21 65),(R u65 Z21 65)⟩,Z791,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨(R Z269 u5 5),(R Z4064 u63 63),(R Z269 u5 5),(R Z269 u5 5)⟩,Z947,(R u101 Z1891 101),Z3439⟩,⟨Z457,(R u7 Z1145 7),Z2256,Z3666⟩,⟨Z637,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2594,Z3862⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3984,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u1 Z814 1),(R u37 (R u1 Z1678 1) 37),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨(R u71 Z320 71),Z4088,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1017,(R u37 (R u7 Z1962 7) 37),Z3509⟩,⟨(R u27 Z496 27),Z1183,(R u37 Z2294 37),Z3724⟩,⟨Z696,Z1431,Z2683,Z3897⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4004,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u50 Z871 50),Z1765,Z3325⟩,⟨⟨(R u71 Z361 71),(R Z4113 u63 63),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1050,(R Z2060 u120 120),Z3569⟩,⟨(R Z567 u28 28),Z1203,Z2383,Z3780⟩,⟨(R u71 Z733 71),(R Z1470 u30 30),(R Z2832 u63 63),Z3916⟩⟩,⟨⟨⟨Z178,Z4027,Z178,Z178⟩,Z901,(R (R Z1844 u44 44) u52 52),Z3384⟩,⟨⟨(R u65 Z421 65),Z4151,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1114,(R (R (R u42 Z2142 42) u46 46) u58 58),Z3616⟩,⟨Z594,(R u57 Z1245 57),(R (R Z2484 u111 111) u128 128),Z3827⟩,⟨Z771,(R u27 Z1565 27),(R u57 Z2927 57),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3968,(R u65 Z26 65),(R u65 Z26 65)⟩,Z797,Z1637,(R u57 Z3110 57)⟩,⟨⟨Z287,Z4068,Z287,Z287⟩,(R Z968 u91 91),(R u37 Z1906 37),Z3456⟩,⟨Z461,(R u71 Z1158 71),Z2266,Z3690⟩,⟨Z652,Z1328,(R (R Z2618 u52 52) u59 59),Z3868⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3988,(R u65 Z64 65),(R u65 Z64 65)⟩,Z833,(R u101 (R u65 Z1704 65) 101),(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨(R u71 Z330 71),Z4094,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1021,(R u101 (R u71 Z1988 71) 101),Z3515⟩,⟨(R u27 Z512 27),(R u56 Z1189 56),(R (R Z2325 u111 111) u125 125),Z3754⟩,⟨(R Z703 u94 94),Z1435,(R u37 Z2712 37),Z3901⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4010,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u50 Z877 50),Z1791,Z3333⟩,⟨⟨(R u71 Z365 71),Z4127,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1072 u69 69) u117 117),(R u57 (R u42 Z2070 42) 57),Z3577⟩,⟨(R (R Z571 u28 28) u44 44),Z1219,(R Z2406 u63 63),Z3786⟩,⟨(R u71 Z745 71),Z1490,(R (R Z2856 u117 117) u120 120),Z3924⟩⟩,⟨⟨⟨Z183,(R Z4033 u63 63),Z183,Z183⟩,(R Z913 u114 114),Z1866,Z3390⟩,⟨⟨Z440,Z4165,Z440,Z440⟩,(R Z1123 u94 94),(R (R Z2191 u44 44) u59 59),Z3620⟩,⟨Z598,(R u57 Z1253 57),Z2488,Z3831⟩,⟨Z775,Z1583,(R u121 Z2943 121),Z3946⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3973,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z801,(R (R Z1655 u94 94) u128 128),(R u57 Z3124 57)⟩,⟨⟨Z293,Z4074,Z293,Z293⟩,Z973,(R u101 Z1933 101),Z3477⟩,⟨Z477,(R u71 Z1167 71),(R Z2271 u106 106),Z3710⟩,⟨(R (R Z678 u30 30) u46 46),(R (R Z1339 u94 94) u122 122),Z2639,Z3875⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3994,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u65 Z847 65),(R u42 Z1727 42),(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨⟨(R u7 Z335 7),Z4100,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1027,(R u56 Z2023 56),Z3530⟩,⟨(R Z540 u91 91),(R u56 Z1195 56),Z2369,Z3759⟩,⟨(R u7 Z710 7),Z1439,Z2799,Z3907⟩⟩,⟨⟨⟨Z156,Z4018,Z156,Z156⟩,Z881,Z1817,Z3351⟩,⟨⟨(R u71 Z370 71),(R Z4131 u63 63),(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1098 u30 30) u54 54),(R u121 Z2102 121),Z3591⟩,⟨Z578,(R Z1230 u120 120),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3806⟩,⟨Z759,(R (R Z1498 u94 94) u125 125),(R u56 (R (R Z2882 u52 52) u54 54) 56),Z3933⟩⟩,⟨⟨⟨Z187,Z4053,Z187,Z187⟩,(R u27 Z919 27),Z1870,Z3424⟩,⟨(R u42 Z447 42),(R Z1128 u94 94),Z2198,Z3652⟩,⟨Z609,(R u121 Z1279 121),(R u57 Z2499 57),Z3837⟩,⟨Z779,Z1595,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3979 u63 63),(R u1 Z38 1),(R u1 Z38 1)⟩,Z805,Z1659,(R (R (R (R Z3180 u30 30) u54 54) u58 58) u64 64)⟩,⟨⟨(R u7 Z315 7),Z4079,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R Z995 u28 28) u52 52),(R u101 Z1939 101),Z3495⟩,⟨(R Z488 u106 106),(R u71 Z1174 71),Z2276,Z3716⟩,⟨Z683,(R (R (R u27 Z1364 27) u28 28) u59 59),(R Z2645 u123 123),Z3879⟩⟩,⟨⟨⟨Z87,Z3999,Z87,Z87⟩,Z864,Z1751,Z3321⟩,⟨⟨(R u7 Z341 7),Z4106,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1044 u5 5),(R u56 Z2030 56),Z3563⟩,⟨Z547,Z1199,(R Z2376 u106 106),Z3764⟩,⟨(R u7 Z720 7),(R Z1444 u91 91),Z2806,Z3912⟩⟩,⟨⟨⟨Z161,Z4022,Z161,Z161⟩,Z885,Z1831,Z3372⟩,⟨⟨(R u1 Z398 1),Z4145,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1103,(R u42 Z2126 42),Z3610⟩,⟨Z585,Z1235,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3823⟩,⟨Z765,Z1556,(R u57 Z2923 57),(R Z3937 u63 63)⟩⟩,⟨⟨⟨Z247,Z4058,Z247,Z247⟩,(R u27 Z932 27),(R u37 Z1880 37),Z3433⟩,⟨(R u42 Z453 42),(R u7 Z1137 7),(R (R Z2221 u111 111) u123 123),Z3658⟩,⟨Z629,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R (R u50 Z2563 50) u52 52) u54 54) u58 58),Z3858⟩,⟨Z785,Z1606,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z3959 u63 63)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
